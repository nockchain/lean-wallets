/-
# Bridge withdrawal settlement

A transcription of how the release bridge recognises a withdrawal payout on Nockchain:
`+is-bridge-withdrawal-tx`, `+extract-withdrawal-info`, the deposit-first dispatch in
`+process-nock-txs`, and `+check-withdrawal-settlement`.  Current source: upstream `73877be29bd1fafeeade1be7b95aebb0f64d8382`,
`hoon/apps/bridge/nock.hoon` (`c80598071f91d9c3b6cc04cdf132b2a8b372c89a`).
The withdrawal arms retain the historical all-input, deposit-first release behavior;
deposit activation height is 154,500.

The bridge pays a Base withdrawal with a Nockchain transaction that spends bridge notes, each spend
signed by a quorum of bridge nodes.  A `%1` signature covers its spend's seeds and fee, not the set
of spends, so anyone can re-assemble signed spends into a different transaction.  The theorems below
state what the kernel records for any accepted transaction, which bounds what such a re-assembly
can make the bridge believe.
-/

import NockchainTx.BridgeCredit

namespace NockchainTx
namespace BridgeWithdrawal

open V1

/-- The cord `%lock`. -/
def lockKey : NoteDataKey := 0x6b636f6c

/-! ## Transcription -/

/-- The cord `%bridge-w`. -/
def withdrawKey : NoteDataKey := 0x772d656764697262

/-- `withdraw-info`: `[%0 =beid =base-hash lock-root=nock-lock-root base-batch-end=@]`. -/
structure WithdrawInfo where
  beid : List Nat
  baseHash : Digest
  lockRoot : Digest
  batchEnd : Nat
deriving Repr, DecidableEq

/-- `(list @)` as a mold under `soft`: a null-terminated list of atoms. -/
def atomList? : Nock.Noun → Option (List Nat)
  | .atom 0 => some []
  | .atom _ => none
  | .cell (.atom head) tail => (atomList? tail).map (head :: ·)
  | .cell (.cell _ _) _ => none

/-- `((soft withdraw-info) noun)`. -/
def withdrawInfo? : Nock.Noun → Option WithdrawInfo
  | .cell (.atom 0) (.cell beidNoun (.cell hashNoun (.cell rootNoun (.atom batchEnd)))) => do
      let beid ← atomList? beidNoun
      let baseHash ← Canonical.V1.digest? hashNoun
      let lockRoot ← Canonical.V1.digest? rootNoun
      some { beid, baseHash, lockRoot, batchEnd }
  | _ => none

/-- An output carries a `%bridge-w` entry. -/
def carriesWithdrawal (output : Output) : Bool :=
  (WalletPin.entry? output.note.noteData withdrawKey).isSome

/-- `+is-bridge-deposit-tx`: some output carries a `%bridge` entry. -/
def isDepositTx (outputs : List Output) : Bool :=
  outputs.any fun output => (WalletPin.entry? output.note.noteData WalletPin.bridgeKey).isSome

/-- `+is-bridge-withdrawal-tx`: every input is a bridge note and some output carries `%bridge-w`. -/
def isWithdrawalTx (bridgeFirstName : Digest) (tx : RawTx) (outputs : List Output) : Bool :=
  tx.spends.all (fun spend => spend.input.lockRoot == bridgeFirstName) &&
    outputs.any carriesWithdrawal

/-- `withdrawal-settlement`, without the transaction id. -/
structure Settlement where
  name : Name
  counterpart : List Nat
  batchEnd : Nat
  asOf : Digest
  dest : Digest
  amount : Nat
deriving Repr, DecidableEq

/-- `+extract-withdrawal-info`: the first output carrying `%bridge-w`, decoded; its assets are the
    settled amount and the destination is the lock root written in the note data. -/
def extract? (outputs : List Output) : Option Settlement :=
  match outputs.find? carriesWithdrawal with
  | none => none
  | some output =>
      match (WalletPin.entry? output.note.noteData withdrawKey).bind withdrawInfo? with
      | none => none
      | some info =>
          if 0 < output.note.assets then
            some { name := output.note.name, counterpart := info.beid, batchEnd := info.batchEnd,
                   asOf := info.baseHash, dest := info.lockRoot, amount := output.note.assets }
          else
            none

/-- What `+process-nock-txs` records as a withdrawal settlement for one transaction.  Deposit
    detection runs first. -/
def settlementOf? (bridgeFirstName : Digest) (tx : RawTx) (outputs : List Output) :
    Option Settlement :=
  if isDepositTx outputs then none
  else if isWithdrawalTx bridgeFirstName tx outputs then extract? outputs
  else none

/-- `withdrawal`: a Base burn event as the bridge tracks it. -/
structure Withdrawal where
  beid : List Nat
  dest : Digest
  amountBurned : Nat
deriving Repr, DecidableEq

/-- `+check-withdrawal-settlement`: the destinations agree and the settled amount is positive and
    below the amount burned. -/
def checkSettlement (withdrawal : Withdrawal) (settlement : Settlement) : Bool :=
  settlement.dest == withdrawal.dest && decide (0 < settlement.amount) &&
    decide (settlement.amount < withdrawal.amountBurned)

/-- The kernel's whole amount check: positive and below the amount burned.  Nothing ties the
    settled amount to what the payout was meant to be. -/
theorem checkSettlement_iff (withdrawal : Withdrawal) (settlement : Settlement) :
    checkSettlement withdrawal settlement = true ↔
      settlement.dest = withdrawal.dest ∧ 0 < settlement.amount ∧
        settlement.amount < withdrawal.amountBurned := by
  simp [checkSettlement, and_assoc]

/-! ## What a recorded settlement says -/

theorem extract?_some {outputs : List Output} {settlement : Settlement}
    (h : extract? outputs = some settlement) :
    ∃ output ∈ outputs, carriesWithdrawal output = true ∧ settlement.name = output.note.name ∧
      settlement.amount = output.note.assets ∧ 0 < output.note.assets := by
  unfold extract? at h
  cases hfind : outputs.find? carriesWithdrawal with
  | none => rw [hfind] at h; cases h
  | some output =>
      rw [hfind] at h
      dsimp only at h
      cases hinfo : (WalletPin.entry? output.note.noteData withdrawKey).bind withdrawInfo? with
      | none => rw [hinfo] at h; cases h
      | some info =>
          rw [hinfo] at h
          dsimp only at h
          by_cases hpos : 0 < output.note.assets
          · rw [if_pos hpos, Option.some.injEq] at h
            subst h
            exact ⟨output, List.mem_of_find?_eq_some hfind, List.find?_some hfind, rfl, rfl, hpos⟩
          · rw [if_neg hpos] at h
            cases h

/-- **Only all-bridge transactions settle.**  A recorded settlement comes from a transaction every
    input of which is a bridge note, and from an output carrying `%bridge-w`. -/
theorem settlementOf?_some {bridgeFirstName : Digest} {tx : RawTx} {outputs : List Output}
    {settlement : Settlement} (h : settlementOf? bridgeFirstName tx outputs = some settlement) :
    (∀ spend ∈ tx.spends, spend.input.lockRoot = bridgeFirstName) ∧
      isDepositTx outputs = false ∧ extract? outputs = some settlement := by
  unfold settlementOf? at h
  by_cases hdeposit : isDepositTx outputs = true
  · rw [if_pos hdeposit] at h; cases h
  · rw [if_neg hdeposit] at h
    by_cases hwithdrawal : isWithdrawalTx bridgeFirstName tx outputs = true
    · rw [if_pos hwithdrawal] at h
      unfold isWithdrawalTx at hwithdrawal
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwithdrawal
      exact ⟨hwithdrawal.1, by simpa using hdeposit, h⟩
    · rw [if_neg hwithdrawal] at h; cases h

/-- **Adding any other spend hides a payout.**  If some input is not a bridge note, nothing is
    recorded, whatever the transaction pays. -/
theorem settlementOf?_none_of_foreign {bridgeFirstName : Digest} {tx : RawTx}
    {outputs : List Output} {spend : Spend} (hspend : spend ∈ tx.spends)
    (hforeign : spend.input.lockRoot ≠ bridgeFirstName) :
    settlementOf? bridgeFirstName tx outputs = none := by
  cases h : settlementOf? bridgeFirstName tx outputs with
  | none => rfl
  | some settlement => exact absurd ((settlementOf?_some h).1 spend hspend) hforeign

/-! ## Where a merged entry comes from -/

theorem mem_of_entry? {data : NoteData} {key : NoteDataKey} {value : Nock.Noun}
    (h : WalletPin.entry? data key = some value) :
    ∃ entry ∈ data, entry.key = key ∧ entry.value = value := by
  unfold WalletPin.entry? at h
  cases hfind : data.find? (fun entry => entry.key == key) with
  | none => rw [hfind] at h; cases h
  | some entry =>
      rw [hfind] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact ⟨entry, List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind, h⟩

theorem mem_put {data : NoteData} {added entry : NoteDataEntry} (h : entry ∈ data.put added) :
    entry = added ∨ entry ∈ data := by
  unfold NoteData.put at h
  rcases List.mem_cons.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_filter.1 h).1

theorem mem_merge {entry : NoteDataEntry} :
    ∀ {left : NoteData} (right : NoteData), entry ∈ left.merge right → entry ∈ left ∨ entry ∈ right
  | _, [], h => Or.inl h
  | left, added :: rest, h => by
      change entry ∈ (left.put added).merge rest at h
      rcases mem_merge rest h with h | h
      · rcases mem_put h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_foldl_merge {entry : NoteDataEntry} :
    ∀ (seeds : List Seed) (data : NoteData),
      entry ∈ seeds.foldl (fun data next => data.merge next.noteData) data →
        entry ∈ data ∨ ∃ seed ∈ seeds, entry ∈ seed.noteData
  | [], _, h => Or.inl h
  | seed :: rest, data, h => by
      rcases mem_foldl_merge rest _ h with h | ⟨other, hother, hentry⟩
      · rcases mem_merge _ h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨seed, List.mem_cons_self .., h⟩
      · exact Or.inr ⟨other, List.mem_cons_of_mem _ hother, hentry⟩

/-- Every entry of an output's merged note data is an entry of one of its seeds. -/
theorem mem_aggregate {seeds : List Seed} {entry : NoteDataEntry}
    (h : entry ∈ aggregateSeedNoteData seeds) : ∃ seed ∈ seeds, entry ∈ seed.noteData := by
  cases seeds with
  | nil => cases h
  | cons head rest =>
      rcases mem_foldl_merge rest head.noteData h with h | ⟨seed, hseed, hentry⟩
      · exact ⟨head, List.mem_cons_self .., h⟩
      · exact ⟨seed, List.mem_cons_of_mem _ hseed, hentry⟩

/-! ## What an accepted transaction's settlement means -/

/-- The signer-side invariant: every `%bridge-w` entry on a seed names that seed's own lock root.
    The wallet builds withdrawal seeds this way (`tx-builder.hoon`, `%bridge-withdrawal`). -/
def NamesOwnRoot (seed : Seed) : Prop :=
  ∀ entry ∈ seed.noteData, entry.key = withdrawKey →
    ∀ info, withdrawInfo? entry.value = some info → info.lockRoot = seed.lockRoot

/-- **A recorded settlement pays its recorded destination.**  If the kernel records a settlement
    for an accepted transaction, every input is a bridge note.  If moreover every seed carrying
    `%bridge-w` names its own lock root, the recorded destination is a lock root the transaction
    actually pays, the recorded amount is exactly what this transaction pays there, and that output
    is in the resulting ledger.  The amount is what *this* transaction pays: a transaction holding
    only some of a payout's signed spends records only their part. -/
theorem process_ok_settlement (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next) (bridgeFirstName : Digest)
    {settlement : Settlement}
    (hsettled : settlementOf? bridgeFirstName tx (buildOutputs params state.height tx) =
      some settlement)
    (hnames : ∀ seed ∈ tx.allSeeds, NamesOwnRoot seed) :
    (∀ spend ∈ tx.spends, spend.input.lockRoot = bridgeFirstName) ∧
      ∃ output ∈ buildOutputs params state.height tx,
        output.rawLockRoot = settlement.dest ∧
        settlement.amount =
          ((tx.allSeeds.filter (·.lockRoot == settlement.dest)).map (·.gift)).sum ∧
        settlement.name = output.note.name ∧
        next.ledger.lookup output.note.name = some output.note := by
  obtain ⟨hbridge, -, hextract⟩ := settlementOf?_some hsettled
  refine ⟨hbridge, ?_⟩
  unfold extract? at hextract
  cases hfind : (buildOutputs params state.height tx).find? carriesWithdrawal with
  | none => rw [hfind] at hextract; cases hextract
  | some output =>
      rw [hfind] at hextract
      dsimp only at hextract
      have houtput := List.mem_of_find?_eq_some hfind
      cases hvalue : WalletPin.entry? output.note.noteData withdrawKey with
      | none => rw [hvalue] at hextract; cases hextract
      | some value =>
          rw [hvalue] at hextract
          cases hinfo : withdrawInfo? value with
          | none => simp [hinfo] at hextract
          | some info =>
              simp only [Option.bind_some, hinfo] at hextract
              by_cases hpos : 0 < output.note.assets
              · rw [if_pos hpos, Option.some.injEq] at hextract
                subst hextract
                have haggregate := buildOutputs_per_root_aggregates params state.height tx output
                  houtput
                have hseeds := buildOutputs_output_seeds_eq_filter params state.height tx output
                  houtput
                -- The merged entry is some seed's entry at this output's root.
                obtain ⟨entry, hentry, hkey, hentryValue⟩ := mem_of_entry? hvalue
                rw [haggregate.2] at hentry
                obtain ⟨seed, hseed, hseedEntry⟩ := mem_aggregate hentry
                obtain ⟨hseedAll, hseedRoot⟩ := List.mem_filter.1 hseed
                have hroot : info.lockRoot = seed.lockRoot :=
                  hnames seed hseedAll entry hseedEntry hkey info (hentryValue ▸ hinfo)
                have hdest : output.rawLockRoot = info.lockRoot := by
                  rw [hroot]
                  exact (by simpa using hseedRoot : seed.lockRoot = output.rawLockRoot).symm
                refine ⟨output, houtput, hdest, ?_, rfl,
                  process_ok_output_present params state next tx output houtput hprocess⟩
                dsimp only
                rw [haggregate.1, ← hdest]
              · rw [if_neg hpos] at hextract
                cases hextract

/-- A transaction holding some of a payout's spends pays that payout's destination no more than all
    of them would. -/
theorem paid_le_of_sublist {part whole : List Spend} (hsub : part.Sublist whole) (root : Digest) :
    ((BridgeCredit.paidTo part root).map (·.gift)).sum ≤
      ((BridgeCredit.paidTo whole root).map (·.gift)).sum :=
  (((hsub.flatMap _).filter _).map _).sum_le_sum fun _ _ => Nat.zero_le _

/-! ## A `%bridge` entry on the bridge's own refund -/

theorem settlementOf?_none_of_deposit {bridgeFirstName : Digest} {tx : RawTx}
    {outputs : List Output} (hdeposit : isDepositTx outputs = true) :
    settlementOf? bridgeFirstName tx outputs = none := by
  simp [settlementOf?, hdeposit]

/-- **A tagged refund is minted as a deposit.**  Suppose an accepted transaction spends only bridge
    notes and every seed it pays back to the bridge lock root carries the `%bridge` entry `entry`,
    as the release's pre-signing validation permits on refund seeds.  Then no withdrawal settlement
    is recorded, and from the credit height extraction either records the refund as a deposit,
    at least the minimum, to `entry`'s recipient or stops. Executing an unbacked Base mint from
    that intent is a separate signer/protocol boundary, not a conclusion of this theorem. -/
theorem process_ok_tagged_refund_mints (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next)
    (config : BridgeCredit.Config) (hsane : config.FeeSane)
    (hheight : config.creditHeight ≤ state.height)
    (bridgeRoot : Digest) (hfirstName : config.bridgeFirstName = params.nameFirstHash bridgeRoot)
    (hname : BridgeCredit.RootNameCollisionFree params tx bridgeRoot)
    (entry : Nock.Noun) (recipient : Nat)
    (hrecipient : BridgeCredit.parseRecipient config.fieldPrime entry = some recipient)
    (htagged : ∀ spend ∈ tx.spends, ∀ seed ∈ spend.seeds, seed.lockRoot = bridgeRoot →
      BridgeCredit.entry? seed = some entry)
    (hmin : config.minimumNicks ≤
      ((BridgeCredit.paidTo tx.spends bridgeRoot).map (·.gift)).sum) :
    let outputs := buildOutputs params state.height tx
    (settlementOf? config.bridgeFirstName tx outputs = none) ∧
      ((∃ total, ((BridgeCredit.paidTo tx.spends bridgeRoot).map (·.gift)).sum ≤ total ∧
          0 < total - BridgeCredit.fee config total ∧
          BridgeCredit.extract config state.height outputs =
            .mint recipient (total - BridgeCredit.fee config total)
              (BridgeCredit.fee config total)) ∨
        ∃ qualifying, 2 ≤ qualifying ∧
          BridgeCredit.extract config state.height outputs = .hung qualifying) := by
  intro outputs
  have hmint := BridgeCredit.process_ok_honest_deposit params state next tx hprocess config hsane
    hheight bridgeRoot hfirstName hname tx.spends (List.Sublist.refl _) entry recipient hrecipient
    (fun spend hspend seed hseed hroot => Or.inl (htagged spend hspend seed hseed hroot)) hmin
    (Or.inl fun seed hseed => by
      obtain ⟨⟨spend, hspend, hseedSpend⟩, hroot⟩ :=
        (by simpa [BridgeCredit.paidTo, List.mem_filter, List.mem_flatMap] using hseed :
          (∃ spend ∈ tx.spends, seed ∈ spend.seeds) ∧ seed.lockRoot = bridgeRoot)
      exact htagged spend hspend seed hseedSpend hroot)
  refine ⟨settlementOf?_none_of_deposit ?_, hmint⟩
  -- Some seed pays the bridge lock root, since the refund meets the minimum.
  have hnonempty : BridgeCredit.paidTo tx.spends bridgeRoot ≠ [] := by
    intro hnil
    rw [hnil] at hmin
    have := hsane.1
    simp at hmin
    omega
  obtain ⟨seed, hseed⟩ := List.exists_mem_of_ne_nil _ hnonempty
  obtain ⟨⟨spend, hspend, hseedSpend⟩, hroot⟩ :=
    (by simpa [BridgeCredit.paidTo, List.mem_filter, List.mem_flatMap] using hseed :
      (∃ spend ∈ tx.spends, seed ∈ spend.seeds) ∧ seed.lockRoot = bridgeRoot)
  obtain ⟨output, houtput, -, hin, -, -, -⟩ :=
    process_ok_seed_delivered params state next tx hprocess hspend hseedSpend
  unfold isDepositTx
  rw [List.any_eq_true]
  refine ⟨output, houtput, ?_⟩
  rw [BridgeCredit.entry?_isSome_iff,
    (buildOutputs_aggregates params state.height tx output houtput).2]
  apply BridgeCredit.hasKey_aggregate hin
  rw [← BridgeCredit.entry?_isSome_iff]
  change (BridgeCredit.entry? seed).isSome = true
  rw [htagged spend hspend seed hseedSpend hroot]
  rfl

/-- The refund-credit result, or a first-name collision among this transaction's roots. No
    global or scoped collision-freedom premise is required. -/
theorem process_ok_tagged_refund_mints_or_collision (params : Parameters) (state next : State)
    (tx : RawTx) (hprocess : process params state tx = .ok next)
    (config : BridgeCredit.Config) (hsane : config.FeeSane)
    (hheight : config.creditHeight ≤ state.height)
    (bridgeRoot : Digest) (hfirstName : config.bridgeFirstName = params.nameFirstHash bridgeRoot)
    (entry : Nock.Noun) (recipient : Nat)
    (hrecipient : BridgeCredit.parseRecipient config.fieldPrime entry = some recipient)
    (htagged : ∀ spend ∈ tx.spends, ∀ seed ∈ spend.seeds, seed.lockRoot = bridgeRoot →
      BridgeCredit.entry? seed = some entry)
    (hmin : config.minimumNicks ≤
      ((BridgeCredit.paidTo tx.spends bridgeRoot).map (·.gift)).sum) :
    let outputs := buildOutputs params state.height tx
    ((settlementOf? config.bridgeFirstName tx outputs = none) ∧
      ((∃ total, ((BridgeCredit.paidTo tx.spends bridgeRoot).map (·.gift)).sum ≤ total ∧
          0 < total - BridgeCredit.fee config total ∧
          BridgeCredit.extract config state.height outputs =
            .mint recipient (total - BridgeCredit.fee config total)
              (BridgeCredit.fee config total)) ∨
        ∃ qualifying, 2 ≤ qualifying ∧
          BridgeCredit.extract config state.height outputs = .hung qualifying)) ∨
    BridgeCredit.RootNameCollision params tx bridgeRoot := by
  classical
  by_cases hname : BridgeCredit.RootNameCollisionFree params tx bridgeRoot
  · exact Or.inl (process_ok_tagged_refund_mints params state next tx hprocess config hsane
      hheight bridgeRoot hfirstName hname entry recipient hrecipient htagged hmin)
  · exact Or.inr ((BridgeCredit.rootNameCollision_iff_not_collisionFree params tx bridgeRoot).mpr hname)

end BridgeWithdrawal
end NockchainTx
