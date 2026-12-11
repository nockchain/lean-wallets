import Wallet.Tx.Exec.Valid
import Wallet.Tx.Sem
import NockchainTx.Commutation
import NockchainTx.Examples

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

/-! ## Reference part -/

/-- The ledger-free prefix of `V1.process` (CurrentV1.lean:2671-2693), conjuncts in `process`'s order:
`validate:raw-tx` (tx-engine-1.hoon:1515; based, id, raw signatures), output source constraints,
`validate-with-context` (:1219), `meets-min-fee:spends` (tx-engine.hoon:1213). -/
def RefValid (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) : Prop :=
  V1.validateStructure P tx = .ok () ∧
  (V1.buildOutputs P c.height tx).all (V1.Output.sourceConstraintsHold P) = true ∧
  V1.validateContext P ⟨c.semNotes, c.height, 0⟩ tx = .ok () ∧
  V1.minimumFee P c.height tx ≤ tx.totalFees

/-! ## Ed1 overlay (D1-D3) and definedness -/

/-- Transcription of `authorization-leaf` (tx-engine-1.hoon:1949-1970; used by `check:lock-merkle-proof-full` :1982-1983):
the model passes axis 1; otherwise the axis must lie in an arity range and the LAST path sibling must be the hash of
`leaf+arity`.  (`?~ path %.n`; the `$` loop walks to the last element.) [Hoon-transcribed] -/
def AuthorizationLeaf (ops : V1.LockOperations) (axis : Nat) (path : List V1.Digest) : Prop :=
  axis = 1 ∨ (authArity axis ≠ 0 ∧ path.getLast? = some (V1.hashLeaf ops (authArity axis)))

/-- Per-spend overlay for ed1edfcc drift, for a `%1` (witness) spend:
D1 the revealed spend-condition is non-empty on every path (stub/full: `check:lock-merkle-proof` :1975 and
stub form :2059; fund: `check-multisig-lock` :2340);
D2 a full proof on an ordinary note satisfies `authorization-leaf` (:1982-1983);
D3 a fund note (first name = `fund-note-firstname`) is mature: `now ≥ since + fund-minimum` when
`fund-minimum` is set (`check-fund-lock` :2311-2318).  D4 (`valid-stub-axes`) is not part of the model. -/
def SpendOverlay (P : V1.Parameters) (c : TxCtx) (sp : V1.Spend) : Prop :=
  ∀ w, sp.authorization = .witness w →
    w.spendCondition ≠ [] ∧
    ∀ n, c.semNotes.lookup sp.input = some n →
      (n.name.lockRoot ≠ V1.fundNoteFirstName → w.proofKind = .full →
        AuthorizationLeaf P.lockOperations w.axis w.merkleProof.path) ∧
      (n.name.lockRoot = V1.fundNoteFirstName → ∀ k, c.fundMinimum = some k →
        n.originPage + k ≤ c.height)

def Ed1Overlay (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) : Prop :=
  ∀ sp ∈ tx.spends, SpendOverlay P c sp

/-- The semantic hash functions of `ed1Params` are total with default `0`; `Valid` therefore also
requires that the `Option` forms are defined, so a `0` fallback can never be what is checked.  (On `based`
transactions these are expected to be always defined; that "based ⇒ defined" lemma is NOT proved here.) -/
def HashesDefined (c : TxCtx) (tx : V1.RawTx) : Prop :=
  (noteTable? c.notes).isSome = true ∧ (txIdSem? tx.spends).isSome = true ∧
    ∀ sp ∈ tx.spends, (sigHashSem? sp).isSome = true

/-- Everything `Valid` adds to the reference model: definedness of the semantic hashes, plus D1 ∧ D2 ∧ D3.
The rules of 73877be2→ed1edfcc that the model includes are exactly D1-D3, each of which adds a
condition to `Valid`; D4 (`valid-stub-axes`, inner.hoon:1556) is not modelled.  Refs at ed1edfcc: D1
tx-engine-1.hoon:1890,1975,2059,2340; D2 :1946-1970,1982-1984; D3 `fund-minimum-at` tx-engine.hoon:1088-1096,1117. -/
def Ed1Extra (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) : Prop :=
  HashesDefined c tx ∧ Ed1Overlay P c tx

/-- Parametric form (toy parameters can be plugged in for kernel witnesses). -/
def ValidWith (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) : Prop :=
  RefValid P c tx ∧ Ed1Extra P c tx

/-- Ledger-free validity at ed1edfcc.  See the LIMIT in the file header. -/
def Valid (c : TxCtx) (tx : V1.RawTx) : Prop :=
  RefValid (ed1Params c) c tx ∧ Ed1Extra (ed1Params c) c tx

theorem valid_refValid {c : TxCtx} {tx : V1.RawTx} (h : Valid c tx) : RefValid (ed1Params c) c tx :=
  h.1

theorem valid_ed1Extra {c : TxCtx} {tx : V1.RawTx} (h : Valid c tx) : Ed1Extra (ed1Params c) c tx :=
  h.2

/-! ## Bool twins (total, computable) -/

theorem okB_iff {ε : Type} (e : Except ε Unit) : okB e = true ↔ e = .ok () := by
  cases e with
  | error r => simp [okB]
  | ok u => cases u; simp [okB]

theorem refValidB_iff (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) :
    refValidB P c tx = true ↔ RefValid P c tx := by
  simp [refValidB, RefValid, okB_iff, Bool.and_eq_true, and_assoc]

theorem authorizationLeafB_iff (ops : V1.LockOperations) (axis : Nat) (path : List V1.Digest) :
    authorizationLeafB ops axis path = true ↔ AuthorizationLeaf ops axis path := by
  simp [authorizationLeafB, AuthorizationLeaf]

theorem spendOverlayB_iff (P : V1.Parameters) (c : TxCtx) (sp : V1.Spend) :
    spendOverlayB P c sp = true ↔ SpendOverlay P c sp := by
  unfold spendOverlayB SpendOverlay
  cases hauth : sp.authorization with
  | legacy s => simp
  | witness w =>
      cases hl : c.semNotes.lookup sp.input with
      | none =>
          simp [Bool.and_eq_true, List.isEmpty_iff]
      | some n =>
          by_cases hf : n.name.lockRoot = V1.fundNoteFirstName
          · cases hk : c.fundMinimum with
            | none => simp [hf, List.isEmpty_iff]
            | some k => simp [hf, hk, List.isEmpty_iff]
          · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, hf, ite_false,
              Bool.or_eq_true, decide_eq_true_eq, authorizationLeafB_iff]
            constructor
            · rintro ⟨h1, h2⟩
              refine fun w' hw => ?_
              cases hw
              refine ⟨h1, fun n' hn' => ?_⟩
              cases hn'
              refine ⟨fun _ hfull => ?_, fun h => absurd h hf⟩
              rcases h2 with h2 | h2
              · exact absurd hfull h2
              · exact h2
            · intro H
              obtain ⟨h1, H2⟩ := H w rfl
              obtain ⟨H3, -⟩ := H2 n rfl
              refine ⟨h1, ?_⟩
              by_cases hfull : w.proofKind = .full
              · exact Or.inr (H3 hf hfull)
              · exact Or.inl hfull

theorem hashesDefinedB_iff (c : TxCtx) (tx : V1.RawTx) :
    hashesDefinedB c tx = true ↔ HashesDefined c tx := by
  simp [hashesDefinedB, HashesDefined, Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem ed1ExtraB_iff (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) :
    ed1ExtraB P c tx = true ↔ Ed1Extra P c tx := by
  simp [ed1ExtraB, Ed1Extra, Ed1Overlay, Bool.and_eq_true, List.all_eq_true, hashesDefinedB_iff,
    spendOverlayB_iff]

theorem validB_iff (c : TxCtx) (tx : V1.RawTx) : validB c tx = true ↔ Valid c tx := by
  simp [validB, Valid, Bool.and_eq_true, refValidB_iff, ed1ExtraB_iff]

theorem validWithB_iff (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) :
    validWithB P c tx = true ↔ ValidWith P c tx := by
  simp [validWithB, ValidWith, Bool.and_eq_true, refValidB_iff, ed1ExtraB_iff]

/-! ## Bridge to the reference `process` -/

/-- If `process` accepts on a ledger `L` at height `h`, and the context supplies, for every spent input,
exactly the note `L` holds (and the same height), then the ledger-free prefix holds.  Hypothesis
`hl` is the "lookups agree" form of the reference `validateSpends_ext` (Commutation.lean:170): `validateContext`
reads the ledger only through `lookup spend.input`.  (The parameter `P` is the same on both sides, so no
relation between `P` and `c` is needed here.) -/
theorem process_ok_refValid (P : V1.Parameters) (L : V1.Ledger) (h f : Nat) (c : TxCtx)
    (tx : V1.RawTx) (s' : V1.State) (hh : c.height = h)
    (hl : ∀ sp ∈ tx.spends, c.semNotes.lookup sp.input = L.lookup sp.input)
    (hp : V1.process P ⟨L, h, f⟩ tx = .ok s') : RefValid P c tx := by
  unfold V1.process at hp
  cases hs : V1.validateStructure P tx with
  | error r => simp [hs] at hp
  | ok u =>
    cases u
    simp only [hs] at hp
    by_cases hout : (V1.buildOutputs P h tx).all (V1.Output.sourceConstraintsHold P) = true
    · have hout' : (V1.buildOutputs P h tx).all (V1.Output.sourceConstraintsHold P) = true := hout
      simp only [hout', Bool.not_true, Bool.false_eq_true, ite_false] at hp
      cases hc : V1.validateContext P ⟨L, h, f⟩ tx with
      | error r => simp [hc] at hp
      | ok u2 =>
        cases u2
        simp only [hc] at hp
        by_cases hfee : tx.totalFees < V1.minimumFee P h tx
        · simp [hfee] at hp
        · refine ⟨hs, ?_, ?_, ?_⟩
          · rw [hh]; exact hout'
          · have := V1.validateContext_ext P (state := ⟨L, h, f⟩)
              (state' := ⟨c.semNotes, c.height, 0⟩) tx hh hl
            rw [this]; exact hc
          · rw [hh]; exact Nat.not_lt.mp hfee
    · simp [Bool.not_eq_true] at hout
      simp [hout] at hp

/-! ## Vacuity: `Valid` is not trivially true, and the pieces are satisfiable -/

/-- D1 is real: any witness spend with an empty spend-condition makes `Valid` fail, whatever the context. -/
theorem not_valid_of_empty_condition (c : TxCtx) (tx : V1.RawTx) (sp : V1.Spend) (w : V1.Witness)
    (hsp : sp ∈ tx.spends) (hauth : sp.authorization = .witness w) (hempty : w.spendCondition = []) :
    ¬ Valid c tx := fun hv =>
  (hv.2.2 sp hsp w hauth).1 hempty

/-- The reference's `process` fixture (`V1.Examples.tx`) has an EMPTY spend condition (accepted by the reference, rejected
by `Valid` through D1), so it is a concrete non-`Valid` transaction, for every context. -/
theorem examples_tx_not_valid (c : TxCtx) : ¬ Valid c V1.Examples.tx :=
  not_valid_of_empty_condition c _ V1.Examples.spend V1.Witness.empty (by simp [V1.Examples.tx])
    rfl rfl

/-- Toy context: the single parent note of the reference `Examples`, as a canonical v1 note. -/
def toyNote : Canonical.V1.VersionedNote :=
  .witness { version := 1, originPage := 10, name := V1.Examples.inputName, noteData := .empty,
             assets := 10 }

def toyCtx : TxCtx :=
  { height := 100, notes := [toyNote], maxNoteDataSize := 16, bythosPhase := 0, parentHashPhase := 0
    fundMinimum := none }

example : toyCtx.semNotes = [V1.Examples.inputNote] := rfl

/-- A `%1` spend of the toy note with a NON-empty spend-condition (`%pkh`) whose Merkle root matches the
toy lock (toy `hashPair` is constant 1). -/
def toySpend : V1.Spend :=
  { V1.Examples.spend with
    authorization := .witness
      { V1.Witness.empty with
        spendCondition := [.pkh ⟨1, .empty⟩]
        merkleProof := { root := 1 } } }

def toyTx : V1.RawTx := { id := 7, spends := [toySpend] }

/-- Kernel witness: the reference part is satisfiable under toy parameters (`decide`/`rfl` on the Bool twin). -/
theorem toy_refValid : RefValid V1.Examples.params toyCtx toyTx :=
  (refValidB_iff _ _ _).mp (by decide)

/-- Kernel witness: the D1-D3 overlay is satisfiable on the same toy tx. -/
theorem toy_overlay : Ed1Overlay V1.Examples.params toyCtx toyTx :=
  fun sp hsp => (spendOverlayB_iff _ _ _).mp (by simp [toyTx] at hsp; subst hsp; decide)

/-- The overlay is not vacuous: the reference fixture (empty condition) fails it. -/
theorem toy_overlay_rejects_empty : ¬ Ed1Overlay V1.Examples.params toyCtx V1.Examples.tx :=
  fun h => (h V1.Examples.spend (by simp [V1.Examples.tx]) V1.Witness.empty rfl).1 rfl

/-- The reference's part is not vacuous either: a one-off gift (gifts + fee ≠ assets) is rejected. -/
theorem toy_refValid_rejects_unbalanced :
    ¬ RefValid V1.Examples.params toyCtx
        { id := 7, spends := [V1.Examples.unbalancedSpend] } :=
  fun h => by
    have := (refValidB_iff _ _ _).mpr h
    revert this; decide

end Wallet.Tx

