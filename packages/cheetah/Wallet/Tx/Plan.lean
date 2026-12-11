import NockchainTx.CurrentV1

set_option autoImplicit false
set_option linter.dupNamespace false

/-! # `planTx`, a total transcription of Hoon `build` (v1 and v0 paths)

Source: `hoon/apps/wallet/lib/tx-builder.hoon` at nockchain ed1edfcc (read-only).
Each `~|(.. !!)`, `!!` and `?>` site of the source is `none` in the model.

## Labels
Everything here is kernel-checked Lean; the CLAIM that it matches the Hoon is by reading only
(covered later, if at all, by a differential).  Modelling choices are marked `[MODEL]`:

* `[MODEL-1]` Hashing, signing, lock-merkle proofs, `sig-hash`, `pin-deposit-sources`
  (:389-391), and `sign-spends` (:412-446) are out of scope.  The plan is the UNSIGNED spends: for each
  spent note, its seeds (lock root, note-data, gift, parent hash) and fee.  `planTx` therefore
  does not model `pin-deposit-sources`;
  every theorem is of the form `planTx .. = some p → ..`, so this is sound for them.
* `[MODEL-2]` Notes arrive ALREADY SORTED (:41, :52-55, :65-68; a pure pre-step).
  Note-data parsing, `pull:locks`, `supplied-input-lock` and `multisig-lock-from-notes` (:69-90) are
  abstracted into the note's `lock` field and the two refund-root fields.
* `[MODEL-3]` An `Order` carries its precomputed lock root, note-data and gift (`extract-metadata`,
  :596-615, `seeds-from-specs`, :484-508 compute these from the order's kind; the lock hash is abstract).
* `[MODEL-4]` `allocate-orders` is a `roll`; its accumulator starts with `rem = assets`
  (:455 `rem=_assets`).  If the initial `rem` were the bunt `0`, every order would be deferred and the
  builder could never succeed; so the model takes the intended reading.  Both accumulators are
  prepended to, so `specs` and `pending` come out in REVERSE order (faithfully kept; irrelevant to sums).
* `[MODEL-5]` `z-map` keyed by note name: `put` replaces an existing key (`putSpend`).  Seeds are a `z-set`
  (:477 `z-silt`): we keep the raw list (`rawSeeds`, whose sum was asserted at :474) and define the
  deduplicated set `PSpend.seeds := rawSeeds.dedup`.  Two equal seeds merge and a gift is lost
  from the SET (see `PlanCons`: this is a real false case of the naive per-note conjunct).
* `[MODEL-6]` `estimate-fee` (:95) is an abstract function `minFee` of the planned spends.
* `[MODEL-7]` Public keys are `Digest` stand-ins and `pkh` is the abstract `pkhOf`.
* `[MODEL-8]` The `%bridge-deposit` minimum (:557) is the parameter `minBridge` (already multiplied by
  nicks-per-nock). -/

namespace Wallet.Tx.Plan
open NockchainTx.V1

/-! ## Data -/

/-- Order kinds (`order:wt`), with only the fields the validity check (:522-570) reads. -/
inductive OrderKind where
  | pkh
  | multisig (threshold : Nat) (participants : List Digest)
  | lockRoot
  | bridgeDeposit
  | bridgeWithdrawal
deriving DecidableEq

/-- An order, with its precomputed seed data `[MODEL-3]`. -/
structure Order where
  kind : OrderKind
  root : Digest
  gift : Nat
  nd : NoteData
deriving DecidableEq

/-- A lock primitive; only `%pkh` matters (:288-295). -/
inductive Prim where
  | pkh (m : Nat) (h : List Digest)
  | other
deriving DecidableEq

/-- How a spendable input note is locked.  `v0`: legacy `sig` = (m, pubkeys).  `v1 none`: note-data
malformed or lock unresolved (:277-287).  `v1 (some cond)`: the resolved spend condition. -/
inductive NoteLock where
  | v0 (m : Nat) (pubkeys : List Digest)
  | v1 (cond : Option (List Prim))

structure PNote where
  name : Name
  hash : Digest
  assets : Nat
  lock : NoteLock

def PNote.isV0 (n : PNote) : Bool := match n.lock with | .v0 .. => true | .v1 _ => false
def PNote.isV1 (n : PNote) : Bool := !n.isV0

/-- One planned (unsigned) spend: the input note name, the seeds in construction order, and the fee. -/
structure PSpend where
  input : Name
  rawSeeds : List Seed
  fee : Nat
deriving DecidableEq

/-- The Hoon `z-set` of seeds `[MODEL-5]`. -/
def PSpend.seeds (sp : PSpend) : List Seed := sp.rawSeeds.dedup

structure PlanArgs where
  notes : List PNote
  orders : List Order
  fee : Nat
  allowLowFee : Bool
  signerPks : List Digest
  pkhOf : Digest → Digest
  /-- refund lock root for v1 notes; `none` = unsupported refund lock (:324-327, `build-refund-order`) -/
  refundV1 : Option Digest
  /-- refund lock root for v0 notes; `none` = no `--refund-pkh` (:45-46) -/
  refundV0 : Option Digest
  refundND : NoteData
  minBridge : Nat
  minFee : List PSpend → Nat

/-- The result: unsigned spends, plus the total refund (bookkeeping, never read by control flow). -/
structure Plan where
  spends : List PSpend
  refund : Nat
deriving DecidableEq

/-- Hoon `spend-build-state:wt` (fee left, orders left, spends so far) plus the ghost refund total. -/
structure BState where
  spends : List PSpend
  fee : Nat
  orders : List Order
  refund : Nat

/-! ## Validation of orders (:522-570) -/

def orderOk (a : PlanArgs) (o : Order) : Bool :=
  match o.kind with
  | .pkh | .lockRoot | .bridgeWithdrawal => decide (o.gift ≠ 0)
  | .multisig t ps =>
      decide (ps ≠ []) && decide (0 < t) && decide (t ≤ ps.length) && decide ps.Nodup && decide (o.gift ≠ 0)
  | .bridgeDeposit => decide (a.minBridge ≤ o.gift)

def isBridge (o : Order) : Bool := match o.kind with | .bridgeDeposit => true | _ => false

/-- `orders-valid`: non-empty, each order well formed, at most one bridge deposit (:525-570). -/
def ordersValid (a : PlanArgs) : Bool :=
  decide (a.orders ≠ []) && a.orders.all (orderOk a) && decide ((a.orders.filter isBridge).length ≤ 1)

/-! ## `allocate-orders` (:448-465) -/

def allocStep (st : List Order × List Order × Nat) (ord : Order) : List Order × List Order × Nat :=
  match st with
  | (next, out, rem) =>
    if rem = 0 then (ord :: next, out, rem)
    else
      let take := min ord.gift rem
      ( if take < ord.gift then { ord with gift := ord.gift - take } :: next else next,
        { ord with gift := take } :: out,
        rem - take )

/-- returns `(pending-orders, specs, remainder)` `[MODEL-4]` -/
def allocate (orders : List Order) (assets : Nat) : List Order × List Order × Nat :=
  orders.foldl allocStep ([], [], assets)

/-! ## `seeds-from-specs` (:467-520) -/

def seedOf (n : PNote) (o : Order) : Seed :=
  { outputSource := none, lockRoot := o.root, noteData := o.nd, gift := o.gift, parentHash := n.hash }

def gsum (l : List Order) : Nat := (l.map (·.gift)).sum

/-- Asserts `assets = Σ gifts + fee-portion` (:474-476) and that there is at least one seed (:330-331,
:210-211).  Seeds are prepended one by one (:516), hence the reverse. -/
def seedsFromSpecs (n : PNote) (specs : List Order) (fp : Nat) : Option (List Seed) :=
  if n.assets = gsum specs + fp ∧ specs ≠ [] then some ((specs.map (seedOf n)).reverse) else none

/-- `build-refund-order` (:630-635) with the refund lock root as given. -/
def refundOrder (a : PlanArgs) (rr : Option Digest) (amt : Nat) : Option Order :=
  rr.map fun r => { kind := .pkh, root := r, gift := amt, nd := a.refundND }

/-- `z-by put` `[MODEL-5]`. -/
def putSpend (l : List PSpend) (sp : PSpend) : List PSpend :=
  if l.any (fun x => x.input == sp.input) then
    l.map (fun x => if x.input = sp.input then sp else x)
  else l ++ [sp]

/-- The common tail of `process-spends-0/1`: build the seeds and update the state. -/
def commit (n : PNote) (sw : List Order) (fp : Nat) (pending : List Order) (refundAmt : Nat)
    (st : BState) : Option BState :=
  match seedsFromSpecs n sw fp with
  | none => none
  | some seeds =>
    some { spends := putSpend st.spends { input := n.name, rawSeeds := seeds, fee := fp }
           fee := st.fee - fp, orders := pending, refund := st.refund + refundAmt }

/-! ## `process-spends-1` (:265-353) -/

/-- Signing-key check (:288-311): the first `%pkh` primitive's hash set must contain every signer's pkh. -/
def signable (a : PlanArgs) (cond : List Prim) : Bool :=
  match cond.findSome? (fun p => match p with | .pkh _ h => some h | .other => none) with
  | none => true
  | some h => a.signerPks.all (fun pk => decide (a.pkhOf pk ∈ h))

def processV1 (a : PlanArgs) (rr : Option Digest) (fpn : Nat) : List PNote → BState → Option BState
  | [], st => some st
  | n :: ns, st =>
    match n.lock with
    | .v0 .. => none
    | .v1 none => none
    | .v1 (some cond) =>
      if signable a cond = false then none
      else if n.assets = 0 then none  -- `none` for `(dec 0)` (:318)
      else
        let fp := min st.fee (min fpn (n.assets - 1))
        match allocate st.orders (n.assets - fp) with
        | (pending, specs, refund) =>
          let sw? : Option (List Order) :=
            if refund = 0 then some specs else (refundOrder a rr refund).map (· :: specs)
          match sw? with
          | none => none
          | some sw =>
            match commit n sw fp pending refund st with
            | none => none
            | some st' => processV1 a rr fpn ns st'

/-! ## `process-spends-0` (:181-223) -/

def processV0 (a : PlanArgs) (rr : Option Digest) (pk : Digest) : List PNote → BState → Option BState
  | [], st => some st
  | n :: ns, st =>
    match n.lock with
    | .v1 _ => none
    | .v0 m pks =>
      if ¬ (pks = [pk] ∨ (m = 1 ∧ pk ∈ pks)) then none
      else
        match allocate st.orders n.assets with
        | (pending, specs, remainder) =>
          let fp := min st.fee remainder
          let refund := remainder - fp
          let sw? : Option (List Order) :=
            if refund = 0 then some specs else (refundOrder a rr refund).map (· :: specs)
          match sw? with
          | none => none
          | some sw =>
            if sw = [] then processV0 a rr pk ns st  -- skipped note: fee NOT credited (:204-207)
            else
              match commit n sw fp pending refund st with
              | none => none
              | some st' => processV0 a rr pk ns st'

/-! ## `build` -/

/-- `fee-per-note = ceil(fee / #notes)` (:247-251). -/
def feePerNote (fee n : Nat) : Nat :=
  if n = 0 then 0 else if fee % n = 0 then fee / n else fee / n + 1

/-- The refund root `build` uses: v0 path iff all notes are v0 (:44), else v1. -/
def refundRootOf (a : PlanArgs) : Option Digest :=
  if a.notes.all PNote.isV0 then a.refundV0 else a.refundV1

/-- The note loops of `build` (:43-93) and the post-checks of `create-spends-0/1` are split:
this is the part up to the end of `process-spends-*`. -/
def runLoops (a : PlanArgs) (pk : Digest) : Option BState :=
  let st0 : BState := { spends := [], fee := a.fee, orders := a.orders, refund := 0 }
  if a.notes.all PNote.isV0 then
    match a.refundV0 with
    | none => none
    | some _ => processV0 a a.refundV0 pk a.notes st0
  else if a.notes.all PNote.isV1 then
    processV1 a a.refundV1 (feePerNote a.fee a.notes.length) a.notes st0
  else none  -- mixed versions (:93)

/-- Hoon `build` (:11-114), v0 and v1 paths. -/
def planTx (a : PlanArgs) : Option Plan :=
  if ordersValid a = false then none
  else match a.signerPks with
  | [] => none
  | pk :: _ =>
    match runLoops a pk with
    | none => none
    | some fs =>
      if fs.orders = [] ∧ fs.fee = 0 then  -- :174-177 / :258-261
        let p : Plan := { spends := fs.spends, refund := fs.refund }
        if a.fee < a.minFee fs.spends ∧ a.allowLowFee = false then none  -- :100-102
        else some p
      else none

end Wallet.Tx.Plan
