-- Split from Wallet/Tx/Valid.lean: executable definitions only (Mathlib-free; same names and namespace). The Props and theorems stay in Wallet/Tx/Valid.lean, which imports this module.

import Wallet.Tx.Exec.Sem

set_option autoImplicit false

/-! # The `Valid` predicate for a transaction

`Valid c tx` = "the tx passes the ledger-free part of the block-path validation (consensus rules from
ed1edfcc), relative to the context `c`".  It is the reference `V1.process` with the two ledger-global steps
removed (`add-outputs`, `consume-inputs`), plus an overlay (`Ed1Overlay`, rules D1-D3) of three consensus
rules from ed1edfcc, added to the reference anchor.

## LIMIT (read before quoting a theorem about `Valid`)
`Valid` says nothing about (a) whether the supplied notes EXIST on chain / are unspent, and
(b) cross-transaction double spends or output-name collisions.  Those are the ledger-global steps
(`add-outputs` / `consume-inputs`, tx-engine.hoon:1509-1536), which `Valid` does not model.  The context's
notes are whatever the caller supplies with the tx.

## Context
`TxCtx` is exactly the input list of `validate-with-context` (tx-engine-1.hoon:1219-1228): the input notes
restricted to the tx, the page number, `max-size`, `bythos-phase`, `parent-hash-phase`, `fund-minimum`.
The `V1.Parameters` are DERIVED from the context (`ed1Params`) plus fixed hash/ops fields.

[Labels: everything in this file is kernel-checked Lean except what is marked `[Hoon-transcribed]` -
those definitions are transcribed from the Hoon and match it by reading.] -/

namespace Wallet.Tx
open NockchainTx

/-! ## Context and parameters -/

/-- Inputs of Hoon `validate-with-context` (tx-engine-1.hoon:1219-1228; wrapper tx-engine.hoon:1102-1118).
`notes` are the CANONICAL parent notes (v0 or v1) because the parent-hash check needs `hash:nnote`, which
a semantic note cannot supply for v0 notes (so the field is not a `List V1.Note`;
`semNotes` is the projection the reference `validateContext` reads). -/
structure TxCtx where
  height : Nat
  notes : List Canonical.V1.VersionedNote
  maxNoteDataSize : Nat
  bythosPhase : Nat
  parentHashPhase : Nat
  /-- Hoon `fund-minimum=(unit page-number)`. -/
  fundMinimum : Option Nat

def TxCtx.semNotes (c : TxCtx) : V1.Ledger := c.notes.map Canonical.V1.versionedNoteToSemantic

/-- Hoon `fund-minimum-at` (tx-engine.hoon:1089-1095): `consensus-batch-phase` = `[~ 170.000]`
(tx-engine.hoon:476-478), value `coinbase-timelock-min` = 100 (tx-engine-0.hoon:70). -/
def fundMinimumAt (h : Nat) : Option Nat := if 170000 ≤ h then some 100 else none

/-- Mainnet context at ed1edfcc.  bythos-phase 54.000 (tx-engine-1.hoon:492), `data=[max-size=2.048 ..]`
(:496), parent-hash-phase = `ai-pow-activation-height` 126.000 (:512, passed at tx-engine.hoon:1116),
fund-minimum via `fundMinimumAt`. -/
def ed1Ctx (height : Nat) (notes : List Canonical.V1.VersionedNote) : TxCtx :=
  { height, notes, maxNoteDataSize := 2048, bythosPhase := 54000, parentHashPhase := 126000
    fundMinimum := fundMinimumAt height }

/-- Parameters derived from the context.  Fixed fields: field modulus (Tip5 prime), `min-fee=256`
(tx-engine-1.hoon:496), `base-fee=(bex 14)` (:498), `input-fee-divisor=4` (:500); hashes
and lock operations are the reference concrete Tip5 / Cheetah (`Wallet.Tx.Sem`, `Cheetah.lockOperations`). -/
def ed1Params (c : TxCtx) : V1.Parameters :=
  { fieldModulus := Tip5.prime
    bythosPhase := c.bythosPhase
    parentHashPhase := c.parentHashPhase
    maxNoteDataSize := c.maxNoteDataSize
    minimumFeeFloor := 256
    baseFee := 2 ^ 14
    inputFeeDivisor := 4
    noteHash := noteHashSem c.notes
    nameFirstHash := Tip5Tx.nameFirstDigest
    derivedSourceHash := Tip5Tx.semanticDerivedSourceHash
    sourceHash := Tip5Tx.semanticSourceHash
    txId := txIdSem
    signatureHash := sigHashSem
    lockOperations := Cheetah.lockOperations }

/-! ## Reference part -/

/-! ## Ed1 overlay (D1-D3) and definedness -/

/-- Arity tag selected by the axis range (tx-engine-1.hoon:1952-1957). [Hoon-transcribed] -/
def authArity (axis : Nat) : Nat :=
  if 6 ≤ axis ∧ axis ≤ 7 then 2
  else if 12 ≤ axis ∧ axis ≤ 15 then 4
  else if 24 ≤ axis ∧ axis ≤ 31 then 8
  else if 48 ≤ axis ∧ axis ≤ 63 then 16
  else 0

def authorizationLeafB (ops : V1.LockOperations) (axis : Nat) (path : List V1.Digest) : Bool :=
  axis == 1 || (authArity axis != 0 && path.getLast? == some (V1.hashLeaf ops (authArity axis)))

/-! ## Bool twins (total, computable) -/

def okB {ε : Type} : Except ε Unit → Bool
  | .ok _ => true
  | .error _ => false

def refValidB (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) : Bool :=
  okB (V1.validateStructure P tx) &&
  (V1.buildOutputs P c.height tx).all (V1.Output.sourceConstraintsHold P) &&
  okB (V1.validateContext P ⟨c.semNotes, c.height, 0⟩ tx) &&
  decide (V1.minimumFee P c.height tx ≤ tx.totalFees)

def spendOverlayB (P : V1.Parameters) (c : TxCtx) (sp : V1.Spend) : Bool :=
  match sp.authorization with
  | .legacy _ => true
  | .witness w =>
      !w.spendCondition.isEmpty &&
      match c.semNotes.lookup sp.input with
      | none => true
      | some n =>
          if n.name.lockRoot = V1.fundNoteFirstName then
            (match c.fundMinimum with
              | none => true
              | some k => decide (n.originPage + k ≤ c.height))
          else
            decide (w.proofKind ≠ .full) ||
              authorizationLeafB P.lockOperations w.axis w.merkleProof.path

def hashesDefinedB (c : TxCtx) (tx : V1.RawTx) : Bool :=
  (noteTable? c.notes).isSome && (txIdSem? tx.spends).isSome &&
    tx.spends.all fun sp => (sigHashSem? sp).isSome

def ed1ExtraB (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) : Bool :=
  hashesDefinedB c tx && tx.spends.all (spendOverlayB P c)

def validB (c : TxCtx) (tx : V1.RawTx) : Bool :=
  refValidB (ed1Params c) c tx && ed1ExtraB (ed1Params c) c tx

def validWithB (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) : Bool :=
  refValidB P c tx && ed1ExtraB P c tx

/-! ## Bridge to the reference `process` -/

/-! ## Vacuity: `Valid` is not trivially true, and the pieces are satisfiable -/

end Wallet.Tx

