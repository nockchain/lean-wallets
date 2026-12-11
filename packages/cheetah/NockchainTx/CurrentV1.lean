/-
# Current Nockchain V1 transaction semantics

Source anchor: `nockchain/nockchain@ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`.

This is an executable model of the value-flow and state-transition core in
`hoon/common/tx-engine-1.hoon` and `hoon/common/tx-engine.hoon`.  It models V1 notes, seeds, spends,
the legacy-note-to-V1 `%0` bridge, lock-root output aggregation, contextual validation, minimum
fees, and atomic UTXO-set updates.

Transaction-wide hashes and cryptographic checks remain explicit parameters of this semantic
module; the companion canonical, TIP5, and Cheetah layers supply their exact implementations.
Fee sizing and lock control are concrete; the companion `Dispatch` layer supplies the outer
V0/V1 activation and common accumulator. Note-data values reuse `Nock.Noun`
and the modular `BoundedBy` predicate from the full-Nock research: current consensus requires every
noun leaf used in transaction hashing to be a field element.
-/
-- Modified from the original: definitions moved into NockchainTx/CurrentV1Defs.lean, which this file imports (`private` dropped on helper defs the proof module also uses); ported from Lean/Mathlib v4.31 to v4.35 (proof scripts only).

import NockchainTx.CurrentV1Defs
import Nock.ModularEval

namespace NockchainTx
namespace V1

namespace Digest

end Digest

namespace NoteData

theorem nounIsBased_eq_true_iff (fieldModulus : Nat) (noun : Nock.Noun) :
    nounIsBased fieldModulus noun = true ↔
      Nock.FieldEmbedding.BoundedBy fieldModulus noun := by
  induction noun with
  | atom value => simp [nounIsBased, Nock.FieldEmbedding.BoundedBy]
  | cell left right left_ih right_ih =>
      simp [nounIsBased, Nock.FieldEmbedding.BoundedBy, left_ih, right_ih]

theorem basedNounWithBudget_spec (fieldModulus : Nat) (noun : Nock.Noun) (budget : Nat) :
    (basedNounWithBudget fieldModulus noun budget).1 =
        (nounIsBased fieldModulus noun && decide (noun.size ≤ budget)) ∧
      ((nounIsBased fieldModulus noun && decide (noun.size ≤ budget)) = true →
        (basedNounWithBudget fieldModulus noun budget).2 = budget - noun.size) := by
  induction noun generalizing budget with
  | atom value =>
      cases budget with
      | zero => simp [basedNounWithBudget, nounIsBased, Nock.Noun.size]
      | succ remaining => simp [basedNounWithBudget, nounIsBased, Nock.Noun.size]
  | cell left right left_ih right_ih =>
      cases budget with
      | zero =>
          simp [basedNounWithBudget, nounIsBased, Nock.Noun.size]
      | succ remaining =>
          obtain ⟨hleft, hleft_rest⟩ := left_ih remaining
          simp only [basedNounWithBudget]
          by_cases hhead : (basedNounWithBudget fieldModulus left remaining).1 = true
          · rw [if_pos hhead]
            have hleft_ok : nounIsBased fieldModulus left = true ∧ left.size ≤ remaining := by
              rw [hleft] at hhead
              simpa using hhead
            have hrem := hleft_rest (by simp [hleft_ok.1, hleft_ok.2])
            obtain ⟨hright, hright_rest⟩ := right_ih (remaining - left.size)
            rw [hrem]
            constructor
            · rw [hright]
              simp only [nounIsBased, Nock.Noun.size, hleft_ok.1, Bool.true_and]
              cases nounIsBased fieldModulus right <;> simp
              have hiff : (right.size ≤ remaining - left.size) ↔ (1 + left.size + right.size ≤ remaining + 1) := by omega
              exact decide_eq_decide.mpr hiff
            · intro hall
              rw [hright_rest]
              · simp [Nock.Noun.size]; omega
              · simp [nounIsBased, Nock.Noun.size] at hall ⊢
                exact ⟨hall.1.2, by have h2 := of_decide_eq_true hall.2; omega⟩
          · rw [if_neg hhead]
            have hleft_bad : ¬ (nounIsBased fieldModulus left = true ∧ left.size ≤ remaining) := by
              intro h
              apply hhead
              rw [hleft]
              simp [h.1, h.2]
            constructor
            · simp only [nounIsBased, Nock.Noun.size]
              by_cases hb : nounIsBased fieldModulus left = true
              · have : ¬ left.size ≤ remaining := fun h => hleft_bad ⟨hb, h⟩
                simp [hb]; intro _; exact decide_eq_false (by omega)
              · simp [hb]
            · intro hall
              exfalso
              simp only [nounIsBased, Nock.Noun.size, Bool.and_eq_true, decide_eq_true_eq] at hall
              exact hleft_bad ⟨hall.1.1, by have h2 := of_decide_eq_true hall.2; omega⟩

/-- The budget only rejects nouns larger than `maxNounLogicalNodes` nodes. -/
theorem basedNoun_eq (fieldModulus : Nat) (noun : Nock.Noun) :
    basedNoun fieldModulus noun =
      (nounIsBased fieldModulus noun && decide (noun.size ≤ maxNounLogicalNodes)) :=
  (basedNounWithBudget_spec fieldModulus noun maxNounLogicalNodes).1

/-- A singleton right map replaces every occurrence of its key and becomes the canonical value
    observed for that key.  Canonical note-data inputs have unique keys, but this stronger list
    statement also records the collision policy without relying on that invariant. -/
theorem merge_singleton (left : NoteData) (entry : NoteDataEntry) :
    merge left [entry] = entry :: left.filter fun existing => existing.key != entry.key := by
  rfl

theorem wordCount_nil : wordCount [] = 1 := rfl

theorem wordCount_cons (entry : NoteDataEntry) (data : NoteData) :
    wordCount (entry :: data) = 1 + entry.value.leaves + wordCount data := by
  simp [wordCount]
  omega

end NoteData

namespace LegacyLock

end LegacyLock

namespace Seed

end Seed

/-! ## V1 lock semantics

The Hoon lock checker receives the current page, the input note's origin page, a spend signature
hash, and the witness. TIP5 compression, recursive noun hashing, and PKH/Schnorr verification are
supplied operations; Merkle traversal, condition hashing, first-name binding, protocol-fund
routing, primitive dispatch, conjunction, timelock arithmetic, hashlock lookup, burn rejection,
and the Bythos full-proof gate are concrete.
-/

namespace TimRange

end TimRange

namespace Tim

/-- Proposition-level statement of Hoon `check:tim`.  All four bounds are inclusive. -/
def Satisfied (now since : PageNumber) (tim : Tim) : Prop :=
  (match tim.relative.min with
    | none => True
    | some value => since + value ≤ now) ∧
  (match tim.relative.max with
    | none => True
    | some value => now ≤ since + value) ∧
  (match tim.absolute.min with
    | none => True
    | some value => value ≤ now) ∧
  (match tim.absolute.max with
    | none => True
    | some value => now ≤ value)

theorem satisfied_eq_true_iff (now since : PageNumber) (tim : Tim) :
    satisfied now since tim = true ↔ Satisfied now since tim := by
  rcases tim with ⟨⟨relativeMin, relativeMax⟩, ⟨absoluteMin, absoluteMax⟩⟩
  cases relativeMin <;> cases relativeMax <;> cases absoluteMin <;> cases absoluteMax <;>
    simp [satisfied, Satisfied]

theorem unconstrained_satisfied (now since : PageNumber) :
    satisfied now since {} = true := by
  simp [satisfied]

theorem relative_min_exact (since delay : PageNumber) :
    satisfied (since + delay) since (relativeOnly (some delay) none) = true := by
  simp [satisfied, relativeOnly]

theorem relative_min_rejects_before (now since delay : PageNumber)
    (hbefore : now < since + delay) :
    satisfied now since (relativeOnly (some delay) none) = false := by
  simp [satisfied, relativeOnly, Nat.not_le.mpr hbefore]

theorem relative_max_exact (since delay : PageNumber) :
    satisfied (since + delay) since (relativeOnly none (some delay)) = true := by
  simp [satisfied, relativeOnly]

theorem relative_max_rejects_after (now since delay : PageNumber)
    (hafter : since + delay < now) :
    satisfied now since (relativeOnly none (some delay)) = false := by
  simp [satisfied, relativeOnly, Nat.not_le.mpr hafter]

theorem absolute_min_exact (height since : PageNumber) :
    satisfied height since (absoluteOnly (some height) none) = true := by
  simp [satisfied, absoluteOnly]

theorem absolute_min_rejects_before (now since height : PageNumber)
    (hbefore : now < height) :
    satisfied now since (absoluteOnly (some height) none) = false := by
  simp [satisfied, absoluteOnly, Nat.not_le.mpr hbefore]

theorem absolute_max_exact (height since : PageNumber) :
    satisfied height since (absoluteOnly none (some height)) = true := by
  simp [satisfied, absoluteOnly]

theorem absolute_max_rejects_after (now since height : PageNumber)
    (hafter : height < now) :
    satisfied now since (absoluteOnly none (some height)) = false := by
  simp [satisfied, absoluteOnly, Nat.not_le.mpr hafter]

theorem contradictory_relative_rejected (now since min max : PageNumber)
    (hcontradictory : max < min) :
    satisfied now since (relativeOnly (some min) (some max)) = false := by
  cases hvalue : satisfied now since (relativeOnly (some min) (some max)) with
  | false => rfl
  | true =>
      have hsatisfied :=
        (satisfied_eq_true_iff now since (relativeOnly (some min) (some max))).1 hvalue
      have bounds : since + min ≤ now ∧ now ≤ since + max := by
        simpa [Satisfied, relativeOnly] using hsatisfied
      have himpossible : since + min ≤ since + max := bounds.1.trans bounds.2
      exact (Nat.not_le_of_gt (Nat.add_lt_add_left hcontradictory since) himpossible).elim

/-- Without upper bounds, advancing the current page cannot make a satisfied timelock fail. -/
theorem lower_only_monotone (tim : Tim) (now later since : PageNumber)
    (hrelativeMax : tim.relative.max = none) (habsoluteMax : tim.absolute.max = none)
    (hadvance : now ≤ later) (hsatisfied : satisfied now since tim = true) :
    satisfied later since tim = true := by
  have hsatisfiedProp := (satisfied_eq_true_iff now since tim).1 hsatisfied
  rcases hsatisfiedProp with ⟨hrelativeMin, _, habsoluteMin, _⟩
  apply (satisfied_eq_true_iff later since tim).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hmin : tim.relative.min with
    | none => simp
    | some value =>
        simp only [hmin] at hrelativeMin ⊢
        exact hrelativeMin.trans hadvance
  · simp [hrelativeMax]
  · cases hmin : tim.absolute.min with
    | none => simp
    | some value =>
        simp only [hmin] at habsoluteMin ⊢
        exact habsoluteMin.trans hadvance
  · simp [habsoluteMax]

end Tim

namespace DigestTree

end DigestTree

namespace Pkh

end Pkh

namespace LockPrimitive

end LockPrimitive

namespace SpendCondition

end SpendCondition

namespace MerkleProof

/-- A successful verifier run has consumed the complete path, reached axis one, and reconstructed
    exactly the claimed root. -/
theorem verify_eq_true_iff (hashPair : Digest → Digest → Digest) (leaf : Digest) (axis : Nat)
    (proof : MerkleProof) :
    verify hashPair leaf axis proof = true ↔
      climb hashPair axis leaf proof.path = some (1, proof.root) := by
  unfold verify
  cases climbResult : climb hashPair axis leaf proof.path with
  | none => simp
  | some result =>
      rcases result with ⟨remainingAxis, computedRoot⟩
      cases remainingAxis with
      | zero => simp
      | succ remainingAxis =>
          cases remainingAxis with
          | zero => simp
          | succ remainingAxis => simp

theorem verify_axis_zero (hashPair : Digest → Digest → Digest) (leaf : Digest)
    (proof : MerkleProof) :
    verify hashPair leaf 0 proof = false := by
  rcases proof with ⟨root, path⟩
  cases path <;> simp [verify, climb]

theorem verify_axis_one (hashPair : Digest → Digest → Digest) (leaf root : Digest) :
    verify hashPair leaf 1 { root, path := [] } = true ↔ leaf = root := by
  simp [verify, climb]

theorem verify_axis_one_rejects_path (hashPair : Digest → Digest → Digest)
    (leaf root sibling : Digest) (path : List Digest) :
    verify hashPair leaf 1 { root, path := sibling :: path } = false := by
  simp [verify, climb]

theorem verify_left_child (hashPair : Digest → Digest → Digest)
    (leaf root sibling : Digest) :
    verify hashPair leaf 2 { root, path := [sibling] } = true ↔
      hashPair leaf sibling = root := by
  simp [verify, climb]

theorem verify_right_child (hashPair : Digest → Digest → Digest)
    (leaf root sibling : Digest) :
    verify hashPair leaf 3 { root, path := [sibling] } = true ↔
      hashPair sibling leaf = root := by
  simp [verify, climb]

end MerkleProof

namespace Witness

end Witness

namespace DigestTree

end DigestTree

theorem haxSatisfied_empty_required (hashNoun : Nock.Noun → Digest)
    (witness : List HaxPreimage) :
    haxSatisfied hashNoun witness [] = true := by
  rfl

theorem haxSatisfied_empty_witness (hashNoun : Nock.Noun → Digest)
    (required : List Digest) :
    haxSatisfied hashNoun [] required = required.isEmpty := by
  cases required <;> simp [haxSatisfied]

theorem haxSatisfied_singleton_match (hashNoun : Nock.Noun → Digest)
    (hash : Digest) (value : Nock.Noun) (hhash : hashNoun value = hash) :
    haxSatisfied hashNoun [{ hash, value }] [hash] = true := by
  simp [haxSatisfied, hhash]

theorem haxSatisfied_singleton_mismatch (hashNoun : Nock.Noun → Digest)
    (hash : Digest) (value : Nock.Noun) (hhash : hashNoun value ≠ hash) :
    haxSatisfied hashNoun [{ hash, value }] [hash] = false := by
  simp [haxSatisfied, hhash]

namespace LockPrimitive

theorem burn_unsatisfied (operations : LockOperations) (ctx : LockContext) :
    satisfied operations ctx .burn = false := by
  rfl

end LockPrimitive

namespace SpendCondition

theorem empty_satisfied (operations : LockOperations) (ctx : LockContext) :
    satisfied operations ctx [] = true := by
  rfl

theorem cons_satisfied (operations : LockOperations) (ctx : LockContext)
    (primitive : LockPrimitive) (condition : SpendCondition) :
    satisfied operations ctx (primitive :: condition) = true ↔
      primitive.satisfied operations ctx = true ∧
        satisfied operations ctx condition = true := by
  simp [satisfied]

end SpendCondition

theorem LockContext.ordinary_full_before_bythos_rejected (operations : LockOperations)
    (lockRoot : Digest) (ctx : LockContext) (hfull : ctx.witness.proofKind = .full)
    (hordinary : lockRoot ≠ fundNoteFirstName)
    (hbefore : ctx.now < ctx.bythosPhase) :
    ctx.satisfied operations lockRoot = false := by
  simp [LockContext.satisfied, hordinary, hfull, Nat.not_le.mpr hbefore]

theorem LockContext.protocol_fund_bypasses_bythos (operations : LockOperations)
    (lockRoot : Digest) (ctx : LockContext)
    (hfund : lockRoot = fundNoteFirstName)
    (hbinding : ctx.witness.spendCondition.hash operations = protocolFundAddress)
    (hprimitives : ctx.witness.spendCondition.satisfied operations ctx = true) :
    ctx.satisfied operations lockRoot = true := by
  simp [LockContext.satisfied, hfund, hbinding, hprimitives]

theorem LockContext.protocol_fund_wrong_binding_rejected (operations : LockOperations)
    (ctx : LockContext)
    (hbinding : ctx.witness.spendCondition.hash operations ≠ protocolFundAddress) :
    ctx.satisfied operations fundNoteFirstName = false := by
  simp [LockContext.satisfied, hbinding]

theorem LockContext.stub_wrong_axis_rejected (operations : LockOperations)
    (lockRoot : Digest) (ctx : LockContext) (hstub : ctx.witness.proofKind = .stub)
    (hordinary : lockRoot ≠ fundNoteFirstName) (haxis : ctx.witness.axis ≠ 1) :
    ctx.satisfied operations lockRoot = false := by
  simp [LockContext.satisfied, hordinary, hstub, haxis]

namespace SpendAuthorization

end SpendAuthorization

namespace Spend

end Spend

namespace RawTx

end RawTx

namespace Output

/-- Every contribution retained by an output belongs to the output's raw lock-root class. -/
def WellGrouped (output : Output) : Prop :=
  output.seeds ≠ [] ∧ ∀ seed ∈ output.seeds, seed.lockRoot = output.rawLockRoot

end Output

namespace Ledger

def WellFormed (ledger : Ledger) : Prop := ledger.names.Nodup

theorem contains_eq_true_iff (ledger : Ledger) (name : Name) :
    ledger.contains name = true ↔ name ∈ ledger.names := by
  induction ledger with
  | nil => simp [contains, lookup, names]
  | cons note ledger ih =>
      by_cases hname : note.name = name
      · subst name
        simp [contains, lookup, names]
      · have hname' : name ≠ note.name := Ne.symm hname
        simp [contains, lookup, names, hname, hname']

theorem contains_eq_false_iff (ledger : Ledger) (name : Name) :
    ledger.contains name = false ↔ name ∉ ledger.names := by
  constructor
  · intro hfalse hmem
    have htrue := (contains_eq_true_iff ledger name).2 hmem
    simp [hfalse] at htrue
  · intro hnot
    cases hcontains : ledger.contains name with
    | false => rfl
    | true => exact (hnot ((contains_eq_true_iff ledger name).1 hcontains)).elim

theorem names_erase (ledger : Ledger) (name : Name) :
    (ledger.erase name).names = ledger.names.filter fun candidate => candidate != name := by
  change (ledger.filter fun note => note.name != name).map (·.name) =
    (ledger.map (·.name)).filter fun candidate => candidate != name
  induction ledger with
  | nil => rfl
  | cons note ledger ih =>
      by_cases hname : note.name != name <;> simp [hname, ih]

theorem erase_wellFormed (ledger : Ledger) (name : Name) (hledger : ledger.WellFormed) :
    (ledger.erase name).WellFormed := by
  have hnames : (ledger.names.filter fun candidate => candidate != name).Nodup :=
    hledger.filter _
  simpa only [WellFormed, names_erase ledger name] using hnames

theorem erase_contains_self (ledger : Ledger) (name : Name) :
    (ledger.erase name).contains name = false := by
  apply (contains_eq_false_iff (ledger.erase name) name).2
  rw [names_erase]
  simp

theorem erase_preserves_absence (ledger : Ledger) (erased name : Name)
    (habsent : ledger.contains name = false) :
    (ledger.erase erased).contains name = false := by
  apply (contains_eq_false_iff (ledger.erase erased) name).2
  rw [names_erase]
  intro hmem
  exact ((contains_eq_false_iff ledger name).1 habsent) (List.mem_of_mem_filter hmem)

/-- Membership in an erased ledger implies membership in the original ledger. -/
theorem contains_of_erase_contains (ledger : Ledger) (erased name : Name)
    (hcontains : (ledger.erase erased).contains name = true) :
    ledger.contains name = true := by
  apply (contains_eq_true_iff ledger name).2
  have hmem := (contains_eq_true_iff (ledger.erase erased) name).1 hcontains
  rw [names_erase] at hmem
  exact List.mem_of_mem_filter hmem

theorem erase_eq_self_of_not_mem (ledger : Ledger) (name : Name)
    (hnot : name ∉ ledger.names) : ledger.erase name = ledger := by
  unfold erase
  apply List.filter_eq_self.2
  intro note hmem
  have hne : note.name ≠ name := by
    intro heq
    apply hnot
    exact List.mem_map.2 ⟨note, hmem, heq⟩
  simp [hne]

/-- Erasing a different name cannot change a lookup. -/
theorem lookup_erase_ne (ledger : Ledger) (erased name : Name) (hne : erased ≠ name) :
    (ledger.erase erased).lookup name = ledger.lookup name := by
  simp only [erase, lookup, List.find?_filter]
  congr 1
  funext note
  by_cases hname : note.name = name
  · simp [hname, Ne.symm hne]
  · simp [hname]

theorem lookup_cons (note : Note) (ledger : Ledger) (name : Name) :
    lookup (note :: ledger) name =
      if note.name = name then some note else ledger.lookup name := by
  unfold lookup
  by_cases h : note.name = name
  · simp [h]
  · simp [h]

theorem lookup_erase_self (ledger : Ledger) (name : Name) :
    (ledger.erase name).lookup name = none := by
  have h := erase_contains_self ledger name
  cases hl : (ledger.erase name).lookup name with
  | none => rfl
  | some note => simp [contains, hl] at h

theorem lookup_erase (ledger : Ledger) (erased name : Name) :
    (ledger.erase erased).lookup name = if erased = name then none else ledger.lookup name := by
  by_cases h : erased = name
  · subst h
    simp [lookup_erase_self]
  · simp [h, lookup_erase_ne ledger erased name h]

theorem contains_eq (ledger : Ledger) (name : Name) :
    ledger.contains name = (ledger.lookup name).isSome := rfl

/-- In a map-like ledger, deleting a successfully looked-up note removes exactly its assets. -/
theorem totalAssets_erase_lookup (ledger : Ledger) (name : Name) (note : Note)
    (hledger : ledger.WellFormed) (hlookup : ledger.lookup name = some note) :
    Ledger.totalAssets (ledger.erase name) + note.assets = ledger.totalAssets := by
  induction ledger generalizing name note with
  | nil => simp [lookup] at hlookup
  | cons head ledger ih =>
      have hnodup : (head.name :: Ledger.names ledger).Nodup := by
        simpa [WellFormed, names] using hledger
      have hheadNot : head.name ∉ Ledger.names ledger := (List.nodup_cons.mp hnodup).1
      have htailWellFormed : Ledger.WellFormed ledger := (List.nodup_cons.mp hnodup).2
      by_cases hname : head.name = name
      · subst name
        have hnote : head = note := by simpa [lookup] using hlookup
        subst note
        have herase : Ledger.erase ledger head.name = ledger :=
          erase_eq_self_of_not_mem ledger head.name hheadNot
        have heraseAll : Ledger.erase (head :: ledger) head.name = ledger := by
          rw [show Ledger.erase (head :: ledger) head.name = Ledger.erase ledger head.name by
            simp [Ledger.erase]]
          exact herase
        rw [heraseAll]
        simp only [totalAssets, List.map_cons, List.sum_cons]
        exact Nat.add_comm _ _
      · have hlookup' : Ledger.lookup ledger name = some note := by
          simpa [lookup, hname] using hlookup
        have ih' := ih name note htailWellFormed hlookup'
        have heraseAll : Ledger.erase (head :: ledger) name =
            head :: Ledger.erase ledger name := by
          simp [Ledger.erase, hname]
        rw [heraseAll]
        change head.assets + Ledger.totalAssets (Ledger.erase ledger name) + note.assets =
          head.assets + Ledger.totalAssets ledger
        rw [Nat.add_assoc, ih']

end Ledger

namespace RejectReason

end RejectReason

namespace State

/-- Hoon's balance is a map, so correspondence claims assume this list projection has unique names. -/
def WellFormed (state : State) : Prop := state.ledger.WellFormed

end State

private theorem aggregateSeedNoteData_append (seeds : List Seed) (seed : Seed)
    (hnonempty : seeds ≠ []) :
    aggregateSeedNoteData (seeds ++ [seed]) =
      (aggregateSeedNoteData seeds).merge seed.noteData := by
  cases seeds with
  | nil => simp at hnonempty
  | cons first rest => simp [aggregateSeedNoteData, List.foldl_append]

private theorem appendSeed_rawLockRoot (params : Parameters) (output : Output) (seed : Seed)
    (hnonempty : output.seeds ≠ []) :
    (appendSeed params output seed).rawLockRoot = output.rawLockRoot := by
  cases hseeds : output.seeds with
  | nil => simp [hseeds] at hnonempty
  | cons first rest => simp [appendSeed, Output.rawLockRoot, hseeds]

namespace Output

/-- The stored asset and note-data aggregates are exactly the folds of the retained semantic
    contribution trace.  Root partition and trace-order refinement are stated separately. -/
def Aggregates (output : Output) : Prop :=
  output.note.assets = (output.seeds.map (·.gift)).sum ∧
    output.note.noteData = aggregateSeedNoteData output.seeds

end Output

/-- Internal construction invariant for the output fields derived from height, raw root, and the
    complete retained contribution trace. -/
private def outputDerived (params : Parameters) (height : PageNumber) (output : Output) : Prop :=
  output.note.originPage = height ∧
    output.note.name = outputName params output.rawLockRoot output.seeds

/-- Parent-note hashing is independent of seed grouping, metadata merging, and output naming.
    Changing only this input-validation operation leaves every constructed output unchanged. -/
theorem buildOutputs_noteHash (params : Parameters) (noteHash : Note → Digest)
    (height : PageNumber) (tx : RawTx) :
    buildOutputs { params with noteHash } height tx = buildOutputs params height tx := by
  have step (seed : Seed) (outputs : List Output) :
      insertSeed { params with noteHash } height seed outputs = insertSeed params height seed outputs := by
    induction outputs with
    | nil => rfl
    | cons output outputs ih =>
      simp only [insertSeed]
      split
      · rfl
      · rw [ih]
  simp only [buildOutputs, step]

/-- Output construction always creates the current note family and preserves it while merging. -/
theorem buildOutputs_witness (params : Parameters) (height : PageNumber) (tx : RawTx) :
    ∀ output ∈ buildOutputs params height tx, output.note.kind = .witness := by
  have step (seed : Seed) (outputs : List Output)
      (h : ∀ output ∈ outputs, output.note.kind = .witness) :
      ∀ output ∈ insertSeed params height seed outputs, output.note.kind = .witness := by
    induction outputs with
    | nil => simp [insertSeed, singletonOutput]
    | cons first rest ih =>
      have hf := h first (by simp)
      have hr := ih (fun output ho => h output (by simp [ho]))
      simp only [insertSeed]
      split
      · intro output ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact hf
        · exact h output (by simp [ho])
      · intro output ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact hf
        · exact hr output ho
  have fold (seeds : List Seed) (outputs : List Output)
      (h : ∀ output ∈ outputs, output.note.kind = .witness) :
      ∀ output ∈ seeds.foldl (fun current seed => insertSeed params height seed current) outputs,
        output.note.kind = .witness := by
    induction seeds generalizing outputs with
    | nil => exact h
    | cons seed seeds ih => exact ih _ (step seed outputs h)
  exact fold tx.allSeeds [] (by simp)

private theorem contributionsAt_eq_nil_of_not_mem (root : Digest) (outputs : List Output)
    (hnot : root ∉ outputs.map Output.rawLockRoot) : contributionsAt root outputs = [] := by
  induction outputs with
  | nil => rfl
  | cons output outputs ih =>
      have hroot : output.rawLockRoot ≠ root := by
        intro heq
        exact hnot (by simp [heq])
      have htail : root ∉ outputs.map Output.rawLockRoot := by
        intro hmem
        exact hnot (by simp [hmem])
      simp [contributionsAt, hroot, ih htail]

private theorem contributionsAt_member_eq_seeds (root : Digest) (output : Output)
    (outputs : List Output) (hnodup : (outputs.map Output.rawLockRoot).Nodup)
    (houtput : output ∈ outputs) (hroot : output.rawLockRoot = root) :
    contributionsAt root outputs = output.seeds := by
  induction outputs with
  | nil => simp at houtput
  | cons first outputs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hfirstNot, htailNodup⟩
      rcases List.mem_cons.mp houtput with rfl | houtput
      · simp [contributionsAt, hroot,
          contributionsAt_eq_nil_of_not_mem root outputs (hroot ▸ hfirstNot)]
      · have hfirst : first.rawLockRoot ≠ root := by
          intro heq
          apply hfirstNot
          exact List.mem_map.mpr ⟨output, houtput, hroot.trans heq.symm⟩
        simp [contributionsAt, hfirst, ih htailNodup houtput]

private theorem singletonOutput_aggregates (params : Parameters) (height : PageNumber)
    (seed : Seed) : (singletonOutput params height seed).Aggregates := by
  simp [Output.Aggregates, singletonOutput, aggregateSeedNoteData]

private theorem singletonOutput_derived (params : Parameters) (height : PageNumber)
    (seed : Seed) : outputDerived params height (singletonOutput params height seed) := by
  simp [outputDerived, singletonOutput, Output.rawLockRoot]

private theorem appendSeed_aggregates (params : Parameters) (output : Output) (seed : Seed)
    (haggregate : output.Aggregates) (hnonempty : output.seeds ≠ []) :
    (appendSeed params output seed).Aggregates := by
  rcases haggregate with ⟨hassets, hdata⟩
  constructor
  · simp [appendSeed, hassets, List.sum_append, Nat.add_comm]
  · simp only [appendSeed]
    rw [aggregateSeedNoteData_append output.seeds seed hnonempty, hdata]

private theorem appendSeed_derived (params : Parameters) (height : PageNumber)
    (output : Output) (seed : Seed) (hderived : outputDerived params height output)
    (hnonempty : output.seeds ≠ []) (hroot : seed.lockRoot = output.rawLockRoot) :
    outputDerived params height (appendSeed params output seed) := by
  rcases hderived with ⟨horigin, hname⟩
  constructor
  · simpa [appendSeed] using horigin
  · have hraw := appendSeed_rawLockRoot params output seed hnonempty
    change outputName params seed.lockRoot (output.seeds ++ [seed]) =
      outputName params (appendSeed params output seed).rawLockRoot (output.seeds ++ [seed])
    rw [hraw, hroot]

private theorem insertSeed_aggregates (params : Parameters) (height : PageNumber) (seed : Seed)
    (outputs : List Output) (haggregate : ∀ output ∈ outputs, output.Aggregates)
    (hnonempty : ∀ output ∈ outputs, output.seeds ≠ []) :
    ∀ output ∈ insertSeed params height seed outputs, output.Aggregates := by
  induction outputs with
  | nil => simp [insertSeed, singletonOutput_aggregates]
  | cons output outputs ih =>
      have houtput := haggregate output (by simp)
      have houtputNonempty := hnonempty output (by simp)
      have houtputs : ∀ candidate ∈ outputs, candidate.Aggregates := by
        intro candidate hmem
        exact haggregate candidate (by simp [hmem])
      have houtputsNonempty : ∀ candidate ∈ outputs, candidate.seeds ≠ [] := by
        intro candidate hmem
        exact hnonempty candidate (by simp [hmem])
      simp only [insertSeed]
      split
      · intro candidate hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact appendSeed_aggregates params output seed houtput houtputNonempty
        · exact houtputs candidate hmem
      · intro candidate hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact houtput
        · exact ih houtputs houtputsNonempty candidate hmem

private theorem insertSeed_nonempty (params : Parameters) (height : PageNumber) (seed : Seed)
    (outputs : List Output) (hnonempty : ∀ output ∈ outputs, output.seeds ≠ []) :
    ∀ output ∈ insertSeed params height seed outputs, output.seeds ≠ [] := by
  induction outputs with
  | nil => simp [insertSeed, singletonOutput]
  | cons output outputs ih =>
      have houtput := hnonempty output (by simp)
      have houtputs : ∀ candidate ∈ outputs, candidate.seeds ≠ [] := by
        intro candidate hmem
        exact hnonempty candidate (by simp [hmem])
      simp only [insertSeed]
      split
      · intro candidate hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · simp [appendSeed, houtput]
        · exact houtputs candidate hmem
      · intro candidate hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact houtput
        · exact ih houtputs candidate hmem

private theorem foldl_insertSeed_aggregates (params : Parameters) (height : PageNumber)
    (seeds : List Seed) (outputs : List Output)
    (haggregate : ∀ output ∈ outputs, output.Aggregates)
    (hnonempty : ∀ output ∈ outputs, output.seeds ≠ []) :
    ∀ output ∈ seeds.foldl (fun current seed => insertSeed params height seed current) outputs,
      output.Aggregates := by
  induction seeds generalizing outputs with
  | nil => exact haggregate
  | cons seed seeds ih =>
      simp only [List.foldl_cons]
      exact ih (outputs := insertSeed params height seed outputs)
        (insertSeed_aggregates params height seed outputs haggregate hnonempty)
        (insertSeed_nonempty params height seed outputs hnonempty)

private theorem singletonOutput_wellGrouped (params : Parameters) (height : PageNumber)
    (seed : Seed) : (singletonOutput params height seed).WellGrouped := by
  simp [Output.WellGrouped, singletonOutput, Output.rawLockRoot]

private theorem appendSeed_wellGrouped (params : Parameters) (output : Output) (seed : Seed)
    (hgrouped : output.WellGrouped) (hroot : seed.lockRoot = output.rawLockRoot) :
    (appendSeed params output seed).WellGrouped := by
  rcases hgrouped with ⟨hnonempty, hroots⟩
  have hrawRoot := appendSeed_rawLockRoot params output seed hnonempty
  constructor
  · simp [appendSeed, hnonempty]
  · intro candidate hcandidate
    rw [hrawRoot]
    simp only [appendSeed] at hcandidate
    rw [List.mem_append] at hcandidate
    rcases hcandidate with hcandidate | hcandidate
    · exact hroots candidate hcandidate
    · simp only [List.mem_singleton] at hcandidate
      subst candidate
      exact hroot

private theorem any_lockRoot_eq_decide (output : Output) (seed : Seed)
    (hgrouped : output.WellGrouped) :
    (output.seeds.any fun existing => existing.lockRoot == seed.lockRoot) =
      decide (output.rawLockRoot = seed.lockRoot) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨existing, hmem, heq⟩
    have hexisting := hgrouped.2 existing hmem
    have heq' : existing.lockRoot = seed.lockRoot := by simpa using heq
    exact hexisting.symm.trans heq'
  · intro hroot
    cases hseeds : output.seeds with
    | nil => exact (hgrouped.1 hseeds).elim
    | cons first rest =>
        refine ⟨first, by simp, ?_⟩
        have hfirst := hgrouped.2 first (by simp [hseeds])
        simpa using hfirst.trans hroot

private theorem insertSeed_rawLockRoots (params : Parameters) (height : PageNumber) (seed : Seed)
    (outputs : List Output) (hgrouped : ∀ output ∈ outputs, output.WellGrouped) :
    (insertSeed params height seed outputs).map Output.rawLockRoot =
      if seed.lockRoot ∈ outputs.map Output.rawLockRoot then
        outputs.map Output.rawLockRoot
      else
        outputs.map Output.rawLockRoot ++ [seed.lockRoot] := by
  induction outputs with
  | nil => simp [insertSeed, singletonOutput, Output.rawLockRoot]
  | cons output outputs ih =>
      have houtput : output.WellGrouped := hgrouped output (by simp)
      have houtputs : ∀ candidate ∈ outputs, candidate.WellGrouped := by
        intro candidate hmem
        exact hgrouped candidate (by simp [hmem])
      rw [insertSeed, any_lockRoot_eq_decide output seed houtput]
      by_cases hroot : output.rawLockRoot = seed.lockRoot
      · simp [hroot, appendSeed_rawLockRoot params output seed houtput.1]
      · have hroot' : seed.lockRoot ≠ output.rawLockRoot := Ne.symm hroot
        by_cases htail : seed.lockRoot ∈ outputs.map Output.rawLockRoot
        · simp [hroot, hroot', htail, ih houtputs]
        · simp [hroot, hroot', htail, ih houtputs]

private theorem insertSeed_wellGrouped (params : Parameters) (height : PageNumber) (seed : Seed)
    (outputs : List Output) (hgrouped : ∀ output ∈ outputs, output.WellGrouped) :
    ∀ output ∈ insertSeed params height seed outputs, output.WellGrouped := by
  induction outputs with
  | nil => simp [insertSeed, singletonOutput_wellGrouped]
  | cons output outputs ih =>
      have houtput : output.WellGrouped := hgrouped output (by simp)
      have houtputs : ∀ candidate ∈ outputs, candidate.WellGrouped := by
        intro candidate hmem
        exact hgrouped candidate (by simp [hmem])
      rw [insertSeed, any_lockRoot_eq_decide output seed houtput]
      by_cases hroot : output.rawLockRoot = seed.lockRoot
      · simp only [hroot, decide_true, if_true]
        intro candidate hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact appendSeed_wellGrouped params output seed houtput hroot.symm
        · exact houtputs candidate hmem
      · simp only [hroot, decide_false]
        intro candidate hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact houtput
        · exact ih houtputs candidate hmem

private theorem insertSeed_derived (params : Parameters) (height : PageNumber) (seed : Seed)
    (outputs : List Output) (hgrouped : ∀ output ∈ outputs, output.WellGrouped)
    (hderived : ∀ output ∈ outputs, outputDerived params height output) :
    ∀ output ∈ insertSeed params height seed outputs, outputDerived params height output := by
  induction outputs with
  | nil => simp [insertSeed, singletonOutput_derived]
  | cons output outputs ih =>
      have houtputGrouped := hgrouped output (by simp)
      have houtputDerived := hderived output (by simp)
      have houtputsGrouped : ∀ candidate ∈ outputs, candidate.WellGrouped := by
        intro candidate hmem
        exact hgrouped candidate (by simp [hmem])
      have houtputsDerived : ∀ candidate ∈ outputs, outputDerived params height candidate := by
        intro candidate hmem
        exact hderived candidate (by simp [hmem])
      rw [insertSeed, any_lockRoot_eq_decide output seed houtputGrouped]
      by_cases hroot : output.rawLockRoot = seed.lockRoot
      · simp only [hroot, decide_true, if_true]
        intro candidate hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact appendSeed_derived params height output seed houtputDerived houtputGrouped.1 hroot.symm
        · exact houtputsDerived candidate hmem
      · simp only [hroot, decide_false]
        intro candidate hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact houtputDerived
        · exact ih houtputsGrouped houtputsDerived candidate hmem

private theorem insertSeed_rawLockRoots_nodup (params : Parameters) (height : PageNumber)
    (seed : Seed) (outputs : List Output)
    (hgrouped : ∀ output ∈ outputs, output.WellGrouped)
    (hnodup : (outputs.map Output.rawLockRoot).Nodup) :
    ((insertSeed params height seed outputs).map Output.rawLockRoot).Nodup := by
  rw [insertSeed_rawLockRoots params height seed outputs hgrouped]
  by_cases hmem : seed.lockRoot ∈ outputs.map Output.rawLockRoot
  · simpa [hmem] using hnodup
  · rw [if_neg hmem]
    exact hnodup.append (by simp) (List.disjoint_singleton.mpr hmem)

private theorem contributionsAt_insertSeed (params : Parameters) (height : PageNumber)
    (root : Digest) (seed : Seed) (outputs : List Output)
    (hgrouped : ∀ output ∈ outputs, output.WellGrouped)
    (hnodup : (outputs.map Output.rawLockRoot).Nodup) :
    contributionsAt root (insertSeed params height seed outputs) =
      contributionsAt root outputs ++ if seed.lockRoot = root then [seed] else [] := by
  induction outputs with
  | nil => simp [contributionsAt, insertSeed, singletonOutput, Output.rawLockRoot]; congr
  | cons output outputs ih =>
      have houtput := hgrouped output (by simp)
      have houtputs : ∀ candidate ∈ outputs, candidate.WellGrouped := by
        intro candidate hmem
        exact hgrouped candidate (by simp [hmem])
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases hnodup with ⟨hrootNotTail, htailNodup⟩
      rw [insertSeed, any_lockRoot_eq_decide output seed houtput]
      by_cases hmatch : output.rawLockRoot = seed.lockRoot
      · simp only [hmatch, decide_true, if_true]
        by_cases htarget : output.rawLockRoot = root
        · have hseed : seed.lockRoot = root := hmatch.symm.trans htarget
          have htail : contributionsAt root outputs = [] :=
            contributionsAt_eq_nil_of_not_mem root outputs (htarget ▸ hrootNotTail)
          rw [contributionsAt,
            if_pos ((appendSeed_rawLockRoot params output seed houtput.1).trans htarget),
            htail, contributionsAt, if_pos htarget, htail, if_pos hseed]
          simp [appendSeed]
        · have hseed : seed.lockRoot ≠ root := by
            intro heq
            exact htarget (hmatch.trans heq)
          simp [contributionsAt, appendSeed_rawLockRoot params output seed houtput.1,
            htarget, hseed]
      · simp only [hmatch, decide_false]
        have hstep := ih houtputs htailNodup
        by_cases htarget : output.rawLockRoot = root
        · have hseed : seed.lockRoot ≠ root := by
            intro heq
            exact hmatch (htarget.trans heq.symm)
          simp [contributionsAt, htarget, hseed, hstep]
        · simp [contributionsAt, htarget, hstep]

private theorem contributionsAt_foldl_insertSeed (params : Parameters) (height : PageNumber)
    (root : Digest) (seeds : List Seed) (outputs : List Output)
    (hgrouped : ∀ output ∈ outputs, output.WellGrouped)
    (hnodup : (outputs.map Output.rawLockRoot).Nodup) :
    contributionsAt root
        (seeds.foldl (fun current seed => insertSeed params height seed current) outputs) =
      contributionsAt root outputs ++ seeds.filter fun seed => seed.lockRoot == root := by
  induction seeds generalizing outputs with
  | nil => simp
  | cons seed seeds ih =>
      simp only [List.foldl_cons, List.filter_cons]
      rw [ih (outputs := insertSeed params height seed outputs)
        (insertSeed_wellGrouped params height seed outputs hgrouped)
        (insertSeed_rawLockRoots_nodup params height seed outputs hgrouped hnodup)]
      rw [contributionsAt_insertSeed params height root seed outputs hgrouped hnodup]
      by_cases hroot : seed.lockRoot = root <;> simp [hroot, List.append_assoc]

private theorem insertSeed_flatten_perm (params : Parameters) (height : PageNumber) (seed : Seed)
    (outputs : List Output) :
    List.Perm ((insertSeed params height seed outputs).flatMap (·.seeds))
      (seed :: outputs.flatMap (·.seeds)) := by
  induction outputs with
  | nil => simp [insertSeed, singletonOutput]
  | cons output outputs ih =>
      cases hmatch : output.seeds.any fun existing => existing.lockRoot == seed.lockRoot
      · simp only [insertSeed, hmatch, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
        exact (ih.append_left output.seeds).trans List.perm_middle
      · simp only [insertSeed, hmatch, ↓reduceIte, List.flatMap_cons, appendSeed]
        have hrewrite :
            output.seeds ++ [seed] ++ outputs.flatMap (·.seeds) =
              output.seeds ++ seed :: outputs.flatMap (·.seeds) := by
          simp [List.append_assoc]
        rw [hrewrite]
        exact List.perm_middle

private theorem foldl_insertSeed_partitioned (params : Parameters) (height : PageNumber)
    (seeds : List Seed) (outputs : List Output)
    (hgrouped : ∀ output ∈ outputs, output.WellGrouped)
    (hnodup : (outputs.map Output.rawLockRoot).Nodup) :
    let result := seeds.foldl (fun current seed => insertSeed params height seed current) outputs
    (∀ output ∈ result, output.WellGrouped) ∧
      (result.map Output.rawLockRoot).Nodup := by
  induction seeds generalizing outputs with
  | nil => exact ⟨hgrouped, hnodup⟩
  | cons seed seeds ih =>
      simp only [List.foldl_cons]
      exact ih (outputs := insertSeed params height seed outputs)
        (insertSeed_wellGrouped params height seed outputs hgrouped)
        (insertSeed_rawLockRoots_nodup params height seed outputs hgrouped hnodup)

private theorem foldl_insertSeed_derived (params : Parameters) (height : PageNumber)
    (seeds : List Seed) (outputs : List Output)
    (hgrouped : ∀ output ∈ outputs, output.WellGrouped)
    (hderived : ∀ output ∈ outputs, outputDerived params height output) :
    ∀ output ∈ seeds.foldl (fun current seed => insertSeed params height seed current) outputs,
      outputDerived params height output := by
  induction seeds generalizing outputs with
  | nil => exact hderived
  | cons seed seeds ih =>
      simp only [List.foldl_cons]
      exact ih (outputs := insertSeed params height seed outputs)
        (insertSeed_wellGrouped params height seed outputs hgrouped)
        (insertSeed_derived params height seed outputs hgrouped hderived)

private theorem foldl_insertSeed_flatten_perm (params : Parameters) (height : PageNumber)
    (seeds : List Seed) (outputs : List Output) :
    List.Perm
      ((seeds.foldl (fun current seed => insertSeed params height seed current) outputs).flatMap
        (·.seeds))
      (seeds ++ outputs.flatMap (·.seeds)) := by
  induction seeds generalizing outputs with
  | nil => simp
  | cons seed seeds ih =>
      simp only [List.foldl_cons, List.cons_append]
      refine (ih (outputs := insertSeed params height seed outputs)).trans ?_
      exact ((insertSeed_flatten_perm params height seed outputs).append_left seeds).trans
        List.perm_middle

/-- Every constructed output stores exactly the asset sum and transaction-order right-biased
    note-data fold of its retained seed contribution trace. -/
theorem buildOutputs_aggregates (params : Parameters) (height : PageNumber) (tx : RawTx) :
    ∀ output ∈ buildOutputs params height tx, output.Aggregates := by
  unfold buildOutputs
  exact foldl_insertSeed_aggregates params height tx.allSeeds [] (by simp) (by simp)

/-- `buildOutputs` is a genuine partition by raw lock root for every transaction: every output is
    nonempty and internally single-root, and no two outputs represent the same root. -/
theorem buildOutputs_partitioned (params : Parameters) (height : PageNumber) (tx : RawTx) :
    (∀ output ∈ buildOutputs params height tx, output.WellGrouped) ∧
      ((buildOutputs params height tx).map Output.rawLockRoot).Nodup := by
  unfold buildOutputs
  exact foldl_insertSeed_partitioned params height tx.allSeeds [] (by simp) (by simp)

/-- Each output retains exactly its root class from the full transaction seed traversal, in the
    original traversal order.  Equal-root contributions need not be adjacent. -/
theorem buildOutputs_output_seeds_eq_filter (params : Parameters) (height : PageNumber)
    (tx : RawTx) (output : Output) (houtput : output ∈ buildOutputs params height tx) :
    output.seeds = tx.allSeeds.filter fun seed => seed.lockRoot == output.rawLockRoot := by
  have hpartitioned := buildOutputs_partitioned params height tx
  have hmember := contributionsAt_member_eq_seeds output.rawLockRoot output
    (buildOutputs params height tx) hpartitioned.2 houtput rfl
  have hfold :
      contributionsAt output.rawLockRoot (buildOutputs params height tx) =
        tx.allSeeds.filter fun seed => seed.lockRoot == output.rawLockRoot := by
    unfold buildOutputs
    simpa [contributionsAt] using
      contributionsAt_foldl_insertSeed params height output.rawLockRoot tx.allSeeds []
        (by simp) (by simp)
  exact hmember.symm.trans hfold

/-- Per output class, stored assets are exactly the class gift sum and stored note data is exactly
    the transaction-order right-biased fold of that class. -/
theorem buildOutputs_per_root_aggregates (params : Parameters) (height : PageNumber)
    (tx : RawTx) (output : Output) (houtput : output ∈ buildOutputs params height tx) :
    let contributions := tx.allSeeds.filter fun seed => seed.lockRoot == output.rawLockRoot
    output.note.assets = (contributions.map (·.gift)).sum ∧
      output.note.noteData = aggregateSeedNoteData contributions := by
  have htrace := buildOutputs_output_seeds_eq_filter params height tx output houtput
  have haggregate := buildOutputs_aggregates params height tx output houtput
  simpa [Output.Aggregates, htrace] using haggregate

/-- Every output's page and name are derived from that output's universal root-class trace.  The
    semantic trace is supplied in transaction order; the concrete `derivedSourceHash` operation is
    separately responsible for Hoon-compatible canonicalization and deduplication before hashing. -/
theorem buildOutputs_per_root_derivation (params : Parameters) (height : PageNumber)
    (tx : RawTx) (output : Output) (houtput : output ∈ buildOutputs params height tx) :
    let contributions := tx.allSeeds.filter fun seed => seed.lockRoot == output.rawLockRoot
    output.note.originPage = height ∧
      output.note.name.lockRoot = params.nameFirstHash output.rawLockRoot ∧
      output.note.name.sourceHash =
        params.derivedSourceHash (contributions.map Seed.normalized) := by
  have htrace := buildOutputs_output_seeds_eq_filter params height tx output houtput
  have hderived : outputDerived params height output := by
    simpa [buildOutputs] using
      foldl_insertSeed_derived params height tx.allSeeds [] (by simp) (by simp) output houtput
  rcases hderived with ⟨horigin, hname⟩
  refine ⟨horigin, ?_, ?_⟩
  · rw [hname]
    rfl
  · rw [hname]
    simp [outputName, htrace]

/-- Grouping neither loses nor fabricates seed contributions.  It only permutes the transaction
    traversal into lock-root classes, retaining multiplicity even when equal seeds recur. -/
theorem buildOutputs_seed_contributions_perm (params : Parameters) (height : PageNumber)
    (tx : RawTx) :
    List.Perm ((buildOutputs params height tx).flatMap (·.seeds)) tx.allSeeds := by
  unfold buildOutputs
  simpa using foldl_insertSeed_flatten_perm params height tx.allSeeds []

/-- A raw lock root occurs among the constructed outputs exactly when some transaction seed names
    that root.  Together with `buildOutputs_partitioned`, this rules out both missing root classes
    and empty or fabricated output classes. -/
theorem buildOutputs_rawLockRoot_mem_iff (params : Parameters) (height : PageNumber) (tx : RawTx)
    (root : Digest) :
    root ∈ (buildOutputs params height tx).map Output.rawLockRoot ↔
      root ∈ tx.allSeeds.map (·.lockRoot) := by
  have hgrouped := (buildOutputs_partitioned params height tx).1
  have hperm := buildOutputs_seed_contributions_perm params height tx
  constructor
  · intro hroot
    rcases List.mem_map.mp hroot with ⟨output, houtput, houtputRoot⟩
    have hwell := hgrouped output houtput
    cases hseeds : output.seeds with
    | nil => exact (hwell.1 hseeds).elim
    | cons seed seeds =>
        have hseedOutput : seed ∈ output.seeds := by simp [hseeds]
        have hseedFlat : seed ∈ (buildOutputs params height tx).flatMap (·.seeds) :=
          List.mem_flatMap.mpr ⟨output, houtput, hseedOutput⟩
        have hseedTx : seed ∈ tx.allSeeds := hperm.mem_iff.mp hseedFlat
        refine List.mem_map.mpr ⟨seed, hseedTx, ?_⟩
        exact (hwell.2 seed hseedOutput).trans houtputRoot
  · intro hroot
    rcases List.mem_map.mp hroot with ⟨seed, hseedTx, hseedRoot⟩
    have hseedFlat : seed ∈ (buildOutputs params height tx).flatMap (·.seeds) :=
      hperm.mem_iff.mpr hseedTx
    rcases List.mem_flatMap.mp hseedFlat with ⟨output, houtput, hseedOutput⟩
    have hwell := hgrouped output houtput
    refine List.mem_map.mpr ⟨output, houtput, ?_⟩
    exact (hwell.2 seed hseedOutput).symm.trans hseedRoot

/-- The output count is exactly the number of distinct raw lock roots named by transaction seeds,
    for arbitrary spends and arbitrary interleaving of equal-root contributions. -/
theorem buildOutputs_length_eq_distinct_lockRoots (params : Parameters) (height : PageNumber)
    (tx : RawTx) :
    (buildOutputs params height tx).length =
      (tx.allSeeds.map (·.lockRoot)).dedup.length := by
  have houtputsNodup := (buildOutputs_partitioned params height tx).2
  have hseedsNodup := List.nodup_dedup (tx.allSeeds.map (·.lockRoot))
  have hrootsPerm :
      List.Perm ((buildOutputs params height tx).map Output.rawLockRoot)
        (tx.allSeeds.map (·.lockRoot)).dedup := by
    rw [List.perm_ext_iff_of_nodup houtputsNodup hseedsNodup]
    intro root
    rw [List.mem_dedup, buildOutputs_rawLockRoot_mem_iff]
  simpa using hrootsPerm.length_eq

/-- Even for an arbitrary cryptographic implementation, a singleton output stores the
    domain-separated first-name digest rather than the raw seed lock root. -/
theorem buildOutputs_one_seed_nameFirstHash (params : Parameters) (height : PageNumber)
    (id : Digest) (input : Name) (authorization : SpendAuthorization) (seed : Seed) (fee : Coins) :
    (buildOutputs params height {
      id := id
      spends := [{ input := input, authorization := authorization, seeds := [seed], fee := fee }]
    }).map (·.note.name.lockRoot) = [params.nameFirstHash seed.lockRoot] := by
  rfl

/-- A declared output-source never participates in deriving the output name.  Hoon strips that
    optional constraint from every seed before hashing the seed collection, then checks the
    declaration against the independently derived `last:nname`. -/
theorem buildOutputs_one_seed_sourceHash_normalized (params : Parameters) (height : PageNumber)
    (id : Digest) (input : Name) (authorization : SpendAuthorization) (seed : Seed) (fee : Coins) :
    (buildOutputs params height {
      id := id
      spends := [{ input := input, authorization := authorization, seeds := [seed], fee := fee }]
    }).map (·.note.name.sourceHash) = [params.derivedSourceHash [seed.normalized]] := by
  rfl

/-- Output grouping compares the retained raw lock roots, so a nonidentity `nameFirstHash` cannot
    split two seeds that Hoon groups under the same lock. -/
theorem buildOutputs_two_same_lock_grouped (params : Parameters) (height : PageNumber)
    (id : Digest) (input : Name) (authorization : SpendAuthorization) (first second : Seed)
    (fee : Coins) (hlock : first.lockRoot = second.lockRoot) :
    (buildOutputs params height {
      id := id
      spends := [{
        input := input, authorization := authorization, seeds := [first, second], fee := fee }]
    }).length = 1 := by
  simp [buildOutputs, RawTx.allSeeds, insertSeed, singletonOutput, hlock]

/-- Complete two-seed aggregation law.  Canonical seed order determines the normalized source
    digest and right-biased note-data winner; sharing a raw lock root produces exactly one output
    whose assets are the sum of both gifts. -/
theorem buildOutputs_two_same_lock_exact (params : Parameters) (height : PageNumber)
    (id : Digest) (input : Name) (authorization : SpendAuthorization) (first second : Seed)
    (fee : Coins) (hlock : first.lockRoot = second.lockRoot) :
    buildOutputs params height {
      id := id
      spends := [{
        input := input, authorization := authorization, seeds := [first, second], fee := fee }]
    } =
      [{ note :=
          { originPage := height
            name :=
              { lockRoot := params.nameFirstHash first.lockRoot
                sourceHash := params.derivedSourceHash [first.normalized, second.normalized] }
            noteData := first.noteData.merge second.noteData
            assets := first.gift + second.gift }
         seeds := [first, second] }] := by
  simp [buildOutputs, RawTx.allSeeds, insertSeed, singletonOutput, appendSeed, outputName, hlock]

/-- Duplicate singleton note-data keys select the later canonical seed's entry in the sole
    same-lock-root output. -/
theorem buildOutputs_two_same_lock_duplicate_key_right_bias
    (params : Parameters) (height : PageNumber) (id : Digest) (input : Name)
    (authorization : SpendAuthorization) (first second : Seed) (firstEntry secondEntry : NoteDataEntry)
    (fee : Coins) (hlock : first.lockRoot = second.lockRoot)
    (hfirst : first.noteData = [firstEntry]) (hsecond : second.noteData = [secondEntry])
    (hkey : firstEntry.key = secondEntry.key) :
    (buildOutputs params height {
      id := id
      spends := [{
        input := input, authorization := authorization, seeds := [first, second], fee := fee }]
    }).map (·.note.noteData) = [[secondEntry]] := by
  rw [buildOutputs_two_same_lock_exact params height id input authorization first second fee hlock]
  simp [hfirst, hsecond, NoteData.merge, NoteData.put, hkey]

/-- Complete cross-spend aggregation law for the semantic traversal order.  The first singleton
    seed comes from the first spend and the second from the second spend; a shared raw lock root
    still produces one output, with collision precedence following that outer spend order. -/
theorem buildOutputs_two_spends_same_lock_exact (params : Parameters) (height : PageNumber)
    (id : Digest) (firstInput secondInput : Name)
    (firstAuthorization secondAuthorization : SpendAuthorization) (first second : Seed)
    (firstFee secondFee : Coins) (hlock : first.lockRoot = second.lockRoot) :
    buildOutputs params height {
      id := id
      spends :=
        [{ input := firstInput, authorization := firstAuthorization, seeds := [first], fee := firstFee },
         { input := secondInput, authorization := secondAuthorization, seeds := [second], fee := secondFee }]
    } =
      [{ note :=
          { originPage := height
            name :=
              { lockRoot := params.nameFirstHash first.lockRoot
                sourceHash := params.derivedSourceHash [first.normalized, second.normalized] }
            noteData := first.noteData.merge second.noteData
            assets := first.gift + second.gift }
         seeds := [first, second] }] := by
  simp [buildOutputs, RawTx.allSeeds, insertSeed, singletonOutput, appendSeed, outputName, hlock]

/-- For two singleton spends, duplicate note-data precedence follows semantic spend traversal,
    independently of the canonical order used to serialize the output seed set. -/
theorem buildOutputs_two_spends_duplicate_key_right_bias
    (params : Parameters) (height : PageNumber) (id : Digest)
    (firstInput secondInput : Name) (firstAuthorization secondAuthorization : SpendAuthorization)
    (first second : Seed) (firstEntry secondEntry : NoteDataEntry) (firstFee secondFee : Coins)
    (hlock : first.lockRoot = second.lockRoot) (hfirst : first.noteData = [firstEntry])
    (hsecond : second.noteData = [secondEntry]) (hkey : firstEntry.key = secondEntry.key) :
    (buildOutputs params height {
      id := id
      spends :=
        [{ input := firstInput, authorization := firstAuthorization, seeds := [first], fee := firstFee },
         { input := secondInput, authorization := secondAuthorization, seeds := [second], fee := secondFee }]
    }).map (·.note.noteData) = [[secondEntry]] := by
  rw [buildOutputs_two_spends_same_lock_exact params height id firstInput secondInput
    firstAuthorization secondAuthorization first second firstFee secondFee hlock]
  simp [hfirst, hsecond, NoteData.merge, NoteData.put, hkey]

theorem seedWordCount_before_bythos (params : Parameters) (height : PageNumber) (tx : RawTx)
    (hbefore : height < params.bythosPhase) :
    seedWordCount params height tx = legacySeedWordCount tx := by
  simp [seedWordCount, Nat.not_le.mpr hbefore]

theorem seedWordCount_at_or_after_bythos (params : Parameters) (height : PageNumber) (tx : RawTx)
    (hactive : params.bythosPhase ≤ height) :
    seedWordCount params height tx = mergedSeedWordCount params height tx := by
  simp [seedWordCount, hactive]

theorem minimumFee_before_bythos (params : Parameters) (height : PageNumber) (tx : RawTx)
    (hbefore : height < params.bythosPhase) :
    minimumFee params height tx =
      max ((legacySeedWordCount tx + witnessWordCount tx) * (2 * params.baseFee))
        params.minimumFeeFloor := by
  simp [minimumFee, effectiveBaseFee, witnessFeeDivisor, seedWordCount,
    Nat.not_le.mpr hbefore, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]

theorem minimumFee_at_or_after_bythos (params : Parameters) (height : PageNumber) (tx : RawTx)
    (hactive : params.bythosPhase ≤ height) :
    minimumFee params height tx =
      max (mergedSeedWordCount params height tx * params.baseFee +
        witnessWordCount tx * params.baseFee / params.inputFeeDivisor)
        params.minimumFeeFloor := by
  simp [minimumFee, effectiveBaseFee, witnessFeeDivisor, seedWordCount, hactive]

private theorem totalOutputAssets_insertSeed (params : Parameters) (height : PageNumber)
    (seed : Seed) (outputs : List Output) :
    totalOutputAssets (insertSeed params height seed outputs) =
      totalOutputAssets outputs + seed.gift := by
  induction outputs with
  | nil => simp [insertSeed, totalOutputAssets, singletonOutput]
  | cons output outputs ih =>
      simp only [insertSeed]
      split
      · simp only [totalOutputAssets, appendSeed, List.map_cons, List.sum_cons]
        ac_rfl
      · change output.note.assets + totalOutputAssets (insertSeed params height seed outputs) =
          output.note.assets + totalOutputAssets outputs + seed.gift
        rw [ih]
        ac_rfl

private theorem allSeeds_gifts_eq_totalGifts (tx : RawTx) :
    (tx.allSeeds.map (·.gift)).sum = tx.totalGifts := by
  have aux : ∀ spends : List Spend,
      ((spends.flatMap (·.seeds)).map (·.gift)).sum =
        (spends.map Spend.gifts).sum := by
    intro spends
    induction spends with
    | nil => rfl
    | cons spend spends ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, Spend.gifts]
        rw [ih]
  exact aux tx.spends

/-- Output aggregation changes granularity but not value: the sum of output-note assets is exactly
    the sum of every seed gift in the transaction. -/
theorem buildOutputs_total_assets (params : Parameters) (height : PageNumber) (tx : RawTx) :
    totalOutputAssets (buildOutputs params height tx) = tx.totalGifts := by
  have fold_assets : ∀ (seeds : List Seed) (outputs : List Output),
      totalOutputAssets (seeds.foldl (fun acc seed => insertSeed params height seed acc) outputs) =
        totalOutputAssets outputs + (seeds.map (·.gift)).sum := by
    intro seeds
    induction seeds with
    | nil => intro outputs; simp
    | cons seed seeds ih =>
        intro outputs
        rw [List.foldl_cons, ih, totalOutputAssets_insertSeed]
        simp only [List.map_cons, List.sum_cons]
        ac_rfl
  rw [buildOutputs, fold_assets]
  simp only [totalOutputAssets, List.map_nil, List.sum_nil, Nat.zero_add]
  exact allSeeds_gifts_eq_totalGifts tx

namespace Output

end Output

theorem legacyParentHashesHold_rejects_mismatch (params : Parameters) (note : Note)
    (spend : Spend) (seed : Seed) (hmem : seed ∈ spend.seeds)
    (hmismatch : seed.parentHash ≠ params.noteHash note) :
    legacyParentHashesHold params note spend = false := by
  rw [legacyParentHashesHold, List.all_eq_false]
  exact ⟨seed, hmem, by simp [hmismatch]⟩

/-- Before the scheduled replay-guard phase, a V1 spend is accepted independently of the seed
    parent hashes.  This is the legacy side of Nockchain's Logos activation boundary. -/
theorem parentHashesHold_before_phase (params : Parameters) (height : PageNumber) (note : Note)
    (spend : Spend) (hlegacy : height < params.parentHashPhase) :
    parentHashesHold params height note spend = true := by
  simp [parentHashesHold, hlegacy]

/-- At and after the scheduled replay-guard phase, every seed must bind to the input note hash. -/
theorem parentHashesHold_at_or_after_phase (params : Parameters) (height : PageNumber)
    (note : Note) (spend : Spend) (hactive : params.parentHashPhase ≤ height) :
    parentHashesHold params height note spend =
      spend.seeds.all (fun seed => seed.parentHash == params.noteHash note) := by
  simp [parentHashesHold, Nat.not_lt_of_ge hactive]

def valueConserved (note : Note) (spend : Spend) : Prop := spend.gifts + spend.fee = note.assets

/-- Complete acceptance characterization of the `%0` contextual branch.  In particular, the
    parent commitment is unconditional and precedes both signature policy and value conservation. -/
theorem validateSpend_legacy_ok_iff (params : Parameters) (height : PageNumber)
    (ledger : Ledger) (spend : Spend) (note : Note) (lock : LegacyLock)
    (signature : Nock.Noun) (hlookup : ledger.lookup spend.input = some note)
    (hnote : note.kind = .legacy lock) (hauth : spend.authorization = .legacy signature) :
    validateSpend params height ledger spend = .ok () ↔
      legacyParentHashesHold params note spend = true ∧
      params.lockOperations.verifyLegacy lock (params.signatureHash spend) signature = true ∧
      spend.gifts + spend.fee = note.assets := by
  cases hp : legacyParentHashesHold params note spend <;>
    cases hv : params.lockOperations.verifyLegacy lock (params.signatureHash spend) signature <;>
      simp [validateSpend, hlookup, hnote, hauth, hp, hv]

theorem validateSpend_rejects_legacy_note_witness_spend (params : Parameters)
    (height : PageNumber) (ledger : Ledger) (spend : Spend) (note : Note)
    (lock : LegacyLock) (witness : Witness)
    (hlookup : ledger.lookup spend.input = some { note with kind := .legacy lock })
    (hauth : spend.authorization = .witness witness) :
    validateSpend params height ledger spend = .error .spendVersionMismatch := by
  simp [validateSpend, hlookup, hauth]

theorem validateSpend_rejects_witness_note_legacy_spend (params : Parameters)
    (height : PageNumber) (ledger : Ledger) (spend : Spend) (note : Note) (signature : Nock.Noun)
    (hlookup : ledger.lookup spend.input = some { note with kind := .witness })
    (hauth : spend.authorization = .legacy signature) :
    validateSpend params height ledger spend = .error .spendVersionMismatch := by
  simp [validateSpend, hlookup, hauth]

theorem validateSpend_ok_conserves_value (params : Parameters) (height : PageNumber)
    (ledger : Ledger) (spend : Spend)
    (hvalid : validateSpend params height ledger spend = .ok ()) :
    ∃ note, ledger.lookup spend.input = some note ∧ valueConserved note spend := by
  cases hlookup : ledger.lookup spend.input with
  | none => simp [validateSpend, hlookup] at hvalid
  | some note =>
      refine ⟨note, rfl, ?_⟩
      unfold valueConserved
      by_contra hne
      cases hk : note.kind with
      | legacy lock =>
          cases ha : spend.authorization with
          | legacy signature =>
              cases hp : legacyParentHashesHold params note spend <;>
                cases hv : params.lockOperations.verifyLegacy lock
                    (params.signatureHash spend) signature <;>
                  simp [validateSpend, hlookup, hk, ha, hp, hv, hne] at hvalid
          | witness witness =>
              simp [validateSpend, hlookup, hk, ha] at hvalid
      | witness =>
          cases ha : spend.authorization with
          | legacy signature =>
              simp [validateSpend, hlookup, hk, ha] at hvalid
          | witness witness =>
              cases hp : parentHashesHold params height note spend <;>
                cases hl : lockSatisfied params height note spend witness <;>
                  simp [validateSpend, hlookup, hk, ha, hp, hl, hne] at hvalid

private theorem validateSpends_ok_lookup_input (params : Parameters) (height : PageNumber)
    (ledger : Ledger) (spends : List Spend) (spend : Spend) (hmem : spend ∈ spends)
    (hvalid : validateSpends params height ledger spends = .ok ()) :
    ∃ note, ledger.lookup spend.input = some note := by
  induction spends with
  | nil => simp at hmem
  | cons head spends ih =>
      cases hhead : validateSpend params height ledger head with
      | error reason =>
          rw [validateSpends, hhead] at hvalid
          contradiction
      | ok value =>
          have hvalue : value = () := Subsingleton.elim _ _
          subst value
          have htail : validateSpends params height ledger spends = .ok () := by
            rw [validateSpends, hhead] at hvalid
            exact hvalid
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · obtain ⟨note, hlookup, _⟩ :=
              validateSpend_ok_conserves_value params height ledger spend hhead
            exact ⟨note, hlookup⟩
          · exact ih hmem htail

private theorem validateSpends_ok_member (params : Parameters) (height : PageNumber)
    (ledger : Ledger) (spends : List Spend) (spend : Spend) (hmem : spend ∈ spends)
    (hvalid : validateSpends params height ledger spends = .ok ()) :
    validateSpend params height ledger spend = .ok () := by
  induction spends with
  | nil => simp at hmem
  | cons head spends ih =>
      cases hhead : validateSpend params height ledger head with
      | error reason =>
          rw [validateSpends, hhead] at hvalid
          contradiction
      | ok value =>
          have hvalue : value = () := Subsingleton.elim _ _
          subst value
          have htail : validateSpends params height ledger spends = .ok () := by
            rw [validateSpends, hhead] at hvalid
            exact hvalid
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact hhead
          · exact ih hmem htail

private theorem validateSpends_missing_head (params : Parameters) (height : PageNumber)
    (ledger : Ledger) (spend : Spend) (spends : List Spend)
    (hlookup : ledger.lookup spend.input = none) :
    validateSpends params height ledger (spend :: spends) = .error .inputMissing := by
  rw [validateSpends, validateSpend, hlookup]
  rfl

private theorem validateSpends_ok_conserves_total (params : Parameters) (height : PageNumber)
    (ledger : Ledger) (spends : List Spend)
    (hvalid : validateSpends params height ledger spends = .ok ()) :
    totalInputAssets ledger spends =
      (spends.map Spend.gifts).sum + (spends.map (·.fee)).sum := by
  induction spends with
  | nil => rfl
  | cons spend spends ih =>
      cases hhead : validateSpend params height ledger spend with
      | error reason =>
          rw [validateSpends, hhead] at hvalid
          contradiction
      | ok result =>
          have hresult : result = () := Subsingleton.elim _ _
          subst result
          have htail : validateSpends params height ledger spends = .ok () := by
            rw [validateSpends, hhead] at hvalid
            exact hvalid
          obtain ⟨note, hlookup, hvalue⟩ :=
            validateSpend_ok_conserves_value params height ledger spend hhead
          rw [totalInputAssets, hlookup, ih htail]
          simp only [Option.map_some, Option.getD_some, List.map_cons, List.sum_cons,
            valueConserved] at hvalue ⊢
          rw [← hvalue]
          ac_rfl

/-- Contextual success is pointwise: no spend can hide behind the success of the surrounding
    transaction or the order of the list-backed semantic projection. -/
theorem validateContext_ok_spend (params : Parameters) (state : State) (tx : RawTx)
    (spend : Spend) (hmem : spend ∈ tx.spends)
    (hvalid : validateContext params state tx = .ok ()) :
    validateSpend params state.height state.ledger spend = .ok () := by
  have hspends : validateSpends params state.height state.ledger tx.spends = .ok () := by
    cases hlimit : mergedNoteDataWithinLimit params state.height tx with
    | false =>
        rw [validateContext, hlimit] at hvalid
        contradiction
    | true =>
        rw [validateContext, hlimit] at hvalid
        exact hvalid
  exact validateSpends_ok_member params state.height state.ledger tx.spends spend hmem hspends

private theorem validateContext_ok_noteDataWithinLimit (params : Parameters) (state : State)
    (tx : RawTx) (hvalid : validateContext params state tx = .ok ()) :
    mergedNoteDataWithinLimit params state.height tx = true := by
  cases hlimit : mergedNoteDataWithinLimit params state.height tx with
  | false =>
      rw [validateContext, hlimit] at hvalid
      contradiction
  | true => rfl

private theorem validateContext_missing_head (params : Parameters) (state : State) (tx : RawTx)
    (spend : Spend) (spends : List Spend)
    (hlimit : mergedNoteDataWithinLimit params state.height tx = true)
    (hspends : tx.spends = spend :: spends)
    (hlookup : state.ledger.lookup spend.input = none) :
    validateContext params state tx = .error .inputMissing := by
  simp [validateContext, hlimit, hspends,
    validateSpends_missing_head params state.height state.ledger spend spends hlookup]

/-- Contextual validation accounts for all input value: every consumed note's assets equal its
    seeds' gifts plus its fee, summed across the transaction. -/
theorem validateContext_ok_conserves_total (params : Parameters) (state : State) (tx : RawTx)
    (hvalid : validateContext params state tx = .ok ()) :
    totalInputAssets state.ledger tx.spends = tx.totalGifts + tx.totalFees := by
  have hspends : validateSpends params state.height state.ledger tx.spends = .ok () := by
    cases hlimit : mergedNoteDataWithinLimit params state.height tx with
    | false =>
        rw [validateContext, hlimit] at hvalid
        contradiction
    | true =>
        rw [validateContext, hlimit] at hvalid
        exact hvalid
  exact validateSpends_ok_conserves_total params state.height state.ledger tx.spends hspends

private theorem validateContext_ok_lookup_input (params : Parameters) (state : State) (tx : RawTx)
    (spend : Spend) (hmem : spend ∈ tx.spends)
    (hvalid : validateContext params state tx = .ok ()) :
    ∃ note, state.ledger.lookup spend.input = some note := by
  have hspends : validateSpends params state.height state.ledger tx.spends = .ok () := by
    cases hlimit : mergedNoteDataWithinLimit params state.height tx with
    | false =>
        rw [validateContext, hlimit] at hvalid
        contradiction
    | true =>
        rw [validateContext, hlimit] at hvalid
        exact hvalid
  exact validateSpends_ok_lookup_input params state.height state.ledger tx.spends spend hmem hspends

/-- Complete acceptance characterization of the raw stage. -/
theorem validateStructure_ok_iff (params : Parameters) (tx : RawTx) :
    validateStructure params tx = .ok () ↔
      tx.based params.fieldModulus = true ∧ tx.id = params.txId tx.spends ∧
        tx.rawSignaturesValid params = true := by
  cases hbased : tx.based params.fieldModulus <;>
    cases hsig : tx.rawSignaturesValid params <;>
      by_cases hid : tx.id = params.txId tx.spends <;>
        simp [validateStructure, hbased, hsig, hid]

/-- The raw signature stage is reached exactly when boundedness and the ID binding pass. -/
theorem validateStructure_rawSignatureInvalid_iff (params : Parameters) (tx : RawTx) :
    validateStructure params tx = .error .rawSignatureInvalid ↔
      tx.based params.fieldModulus = true ∧ tx.id = params.txId tx.spends ∧
        tx.rawSignaturesValid params = false := by
  cases hbased : tx.based params.fieldModulus <;>
    cases hsig : tx.rawSignaturesValid params <;>
      by_cases hid : tx.id = params.txId tx.spends <;>
        simp [validateStructure, hbased, hsig, hid]

/-- Structural acceptance implies every raw signature verified. -/
theorem validateStructure_ok_rawSignaturesValid (params : Parameters) (tx : RawTx)
    (hvalid : validateStructure params tx = .ok ()) :
    tx.rawSignaturesValid params = true :=
  ((validateStructure_ok_iff params tx).1 hvalid).2.2

/-- A structural rejection other than the raw signature stage is independent of signatures:
    it is exactly boundedness or ID failure. -/
theorem validateStructure_error_ne_raw (params : Parameters) (tx : RawTx)
    (reason : RejectReason) (herror : validateStructure params tx = .error reason)
    (hne : reason ≠ .rawSignatureInvalid) :
    reason = .malformedTransaction ∨ reason = .transactionIdMismatch := by
  cases hbased : tx.based params.fieldModulus with
  | false =>
      have hstructure : validateStructure params tx = .error .malformedTransaction := by
        simp [validateStructure, hbased]
      rw [hstructure] at herror
      exact Or.inl (Except.error.inj herror).symm
  | true =>
      by_cases hid : tx.id = params.txId tx.spends
      · cases hsig : tx.rawSignaturesValid params with
        | false =>
            have hstructure : validateStructure params tx = .error .rawSignatureInvalid :=
              (validateStructure_rawSignatureInvalid_iff params tx).2 ⟨hbased, hid, hsig⟩
            rw [hstructure] at herror
            exact absurd (Except.error.inj herror).symm hne
        | true =>
            have hstructure : validateStructure params tx = .ok () :=
              (validateStructure_ok_iff params tx).2 ⟨hbased, hid, hsig⟩
            rw [hstructure] at herror
            cases herror
      · have hstructure : validateStructure params tx = .error .transactionIdMismatch := by
          simp [validateStructure, hbased, hid]
        rw [hstructure] at herror
        exact Or.inr (Except.error.inj herror).symm

/-- Structural acceptance binds the carried transaction identifier to the identifier recomputed
    from the complete spend collection. -/
theorem validateStructure_ok_transactionId (params : Parameters) (tx : RawTx)
    (hvalid : validateStructure params tx = .ok ()) :
    tx.id = params.txId tx.spends := by
  by_contra hid
  have hidBool : (tx.id != params.txId tx.spends) = true := by
    simp [hid]
  cases hbased : tx.based params.fieldModulus <;>
    simp [validateStructure, hbased, hidBool] at hvalid

/-- Successful output insertion increases live ledger value by exactly the output value. -/
private theorem addOutputs_totalAssets (ledger result : Ledger) (outputs : List Output)
    (hadd : addOutputs ledger outputs = .ok result) :
    result.totalAssets = ledger.totalAssets + totalOutputAssets outputs := by
  induction outputs generalizing ledger result with
  | nil =>
      simp only [addOutputs, Except.ok.injEq] at hadd
      subst result
      simp [totalOutputAssets]
  | cons output outputs ih =>
      simp only [addOutputs] at hadd
      split at hadd
      · contradiction
      · rw [ih (ledger := output.note :: ledger) (result := result) hadd]
        simp only [Ledger.totalAssets, totalOutputAssets, List.map_cons, List.sum_cons]
        ac_rfl

/-- Output insertion cannot shadow a note that was already present: such a name collision rejects. -/
private theorem addOutputs_preserves_lookup (ledger result : Ledger) (outputs : List Output)
    (name : Name) (note : Note) (hlookup : ledger.lookup name = some note)
    (hadd : addOutputs ledger outputs = .ok result) :
    result.lookup name = some note := by
  induction outputs generalizing ledger result with
  | nil =>
      simp only [addOutputs, Except.ok.injEq] at hadd
      subst result
      exact hlookup
  | cons output outputs ih =>
      simp only [addOutputs] at hadd
      split at hadd <;> rename_i hcontains
      · contradiction
      · have hne : output.note.name ≠ name := by
          intro heq
          subst name
          have hpresent : ledger.contains output.note.name = true := by
            simp [Ledger.contains, hlookup]
          exact hcontains hpresent
        have hlookup' : Ledger.lookup (output.note :: ledger) name = some note := by
          rw [show Ledger.lookup (output.note :: ledger) name = ledger.lookup name by
            simp [Ledger.lookup, hne]]
          exact hlookup
        exact ih (ledger := output.note :: ledger) (result := result) hlookup' hadd

/-- Every successfully inserted output is retrievable as exactly the note that was built. -/
private theorem addOutputs_ok_lookup_output (ledger result : Ledger) (outputs : List Output)
    (output : Output) (hmem : output ∈ outputs)
    (hadd : addOutputs ledger outputs = .ok result) :
    result.lookup output.note.name = some output.note := by
  induction outputs generalizing ledger result with
  | nil => simp at hmem
  | cons head outputs ih =>
      simp only [addOutputs] at hadd
      split at hadd
      · contradiction
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · have hlookup : Ledger.lookup (output.note :: ledger) output.note.name =
              some output.note := by simp [Ledger.lookup]
          exact addOutputs_preserves_lookup (output.note :: ledger) result outputs
            output.note.name output.note hlookup hadd
        · exact ih (ledger := head.note :: ledger) (result := result) htail hadd

/-- Successful insertion means every output name was absent from the original ledger. -/
private theorem addOutputs_ok_initial_absent (ledger result : Ledger) (outputs : List Output)
    (output : Output) (hmem : output ∈ outputs)
    (hadd : addOutputs ledger outputs = .ok result) :
    ledger.contains output.note.name = false := by
  induction outputs generalizing ledger result with
  | nil => simp at hmem
  | cons head outputs ih =>
      simp only [addOutputs] at hadd
      split at hadd <;> rename_i hheadAbsent
      · contradiction
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · cases hcontains : ledger.contains output.note.name with
          | false => rfl
          | true => exact (hheadAbsent hcontains).elim
        · have haugmented := ih (ledger := head.note :: ledger) (result := result) htail hadd
          cases horiginal : ledger.contains output.note.name with
          | false => rfl
          | true =>
              have hmemLedger := (Ledger.contains_eq_true_iff ledger output.note.name).1 horiginal
              have hmemAugmented : output.note.name ∈ Ledger.names (head.note :: ledger) := by
                simp only [Ledger.names, List.map_cons, List.mem_cons]
                exact Or.inr hmemLedger
              have hpresent :=
                (Ledger.contains_eq_true_iff (head.note :: ledger) output.note.name).2 hmemAugmented
              simp [haugmented] at hpresent

private theorem addOutputs_preserves_totalInputAssets (ledger result : Ledger)
    (outputs : List Output) (spends : List Spend)
    (hpresent : ∀ spend, spend ∈ spends → ∃ note, ledger.lookup spend.input = some note)
    (hadd : addOutputs ledger outputs = .ok result) :
    totalInputAssets result spends = totalInputAssets ledger spends := by
  induction spends with
  | nil => rfl
  | cons spend spends ih =>
      obtain ⟨note, hlookup⟩ := hpresent spend (by simp)
      have hlookup' := addOutputs_preserves_lookup ledger result outputs spend.input note
        hlookup hadd
      have htail : ∀ tailSpend, tailSpend ∈ spends →
          ∃ tailNote, ledger.lookup tailSpend.input = some tailNote := by
        intro tailSpend hmem
        exact hpresent tailSpend (by simp [hmem])
      simp [totalInputAssets, hlookup, hlookup', ih htail]

private theorem consumeInputs_ok_contains_input (ledger result : Ledger) (spends : List Spend)
    (name : Name) (hmem : name ∈ spends.map Spend.input)
    (hconsume : consumeInputs ledger spends = .ok result) :
    ledger.contains name = true := by
  induction spends generalizing ledger result with
  | nil => simp at hmem
  | cons spend spends ih =>
      simp only [consumeInputs] at hconsume
      split at hconsume <;> rename_i hpresent
      · simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with heq | htail
        · subst name
          exact hpresent
        · exact Ledger.contains_of_erase_contains ledger spend.input name
            (ih (ledger := ledger.erase spend.input) (result := result) htail hconsume)
      · contradiction

private theorem consumeInputs_ok_head_not_mem_tail (ledger result : Ledger) (spend : Spend)
    (spends : List Spend) (hconsume : consumeInputs ledger (spend :: spends) = .ok result) :
    spend.input ∉ spends.map Spend.input := by
  simp only [consumeInputs] at hconsume
  split at hconsume
  · intro hmem
    have hpresent := consumeInputs_ok_contains_input (ledger.erase spend.input) result spends
      spend.input hmem hconsume
    rw [Ledger.erase_contains_self] at hpresent
    contradiction
  · contradiction

private theorem totalInputAssets_erase_of_not_mem (ledger : Ledger) (spends : List Spend)
    (name : Name) (hnot : name ∉ spends.map Spend.input) :
    totalInputAssets (ledger.erase name) spends = totalInputAssets ledger spends := by
  induction spends with
  | nil => rfl
  | cons spend spends ih =>
      have hne : name ≠ spend.input := by
        intro heq
        apply hnot
        simp [heq]
      have htail : name ∉ spends.map Spend.input := by
        intro hmem
        exact hnot (by simp [hmem])
      simp [totalInputAssets, Ledger.lookup_erase_ne ledger name spend.input hne, ih htail]

/-- Successful input consumption removes exactly the value named by the original spend list. -/
private theorem consumeInputs_totalAssets (ledger result : Ledger) (spends : List Spend)
    (hledger : ledger.WellFormed) (hconsume : consumeInputs ledger spends = .ok result) :
    result.totalAssets + totalInputAssets ledger spends = ledger.totalAssets := by
  induction spends generalizing ledger result with
  | nil =>
      simp only [consumeInputs, Except.ok.injEq] at hconsume
      subst result
      simp [totalInputAssets]
  | cons spend spends ih =>
      have horiginal := hconsume
      simp only [consumeInputs] at hconsume
      split at hconsume <;> rename_i hpresent
      · cases hlookup : ledger.lookup spend.input with
        | none => simp [Ledger.contains, hlookup] at hpresent
        | some note =>
            have htailNot := consumeInputs_ok_head_not_mem_tail ledger result spend spends horiginal
            have htailAssets := totalInputAssets_erase_of_not_mem ledger spends spend.input htailNot
            have hinduction := ih (ledger := ledger.erase spend.input) (result := result)
              (Ledger.erase_wellFormed ledger spend.input hledger) hconsume
            have herase := Ledger.totalAssets_erase_lookup ledger spend.input note hledger hlookup
            rw [htailAssets] at hinduction
            simp only [totalInputAssets, hlookup, Option.map_some, Option.getD_some]
            calc
              result.totalAssets + (note.assets + totalInputAssets ledger spends) =
                  (result.totalAssets + totalInputAssets ledger spends) + note.assets := by
                ac_rfl
              _ = (ledger.erase spend.input).totalAssets + note.assets := by
                rw [hinduction]
              _ = ledger.totalAssets := herase
      · contradiction

private theorem addOutputs_preserves_wellFormed (ledger result : Ledger) (outputs : List Output)
    (hledger : ledger.WellFormed) (hadd : addOutputs ledger outputs = .ok result) :
    result.WellFormed := by
  induction outputs generalizing ledger result with
  | nil =>
      simp only [addOutputs, Except.ok.injEq] at hadd
      subst result
      exact hledger
  | cons output outputs ih =>
      simp only [addOutputs] at hadd
      split at hadd
      · contradiction
      · apply ih (hadd := hadd)
        unfold Ledger.WellFormed Ledger.names at hledger ⊢
        simp only [List.map_cons, List.nodup_cons]
        constructor
        · intro hmem
          have hcontains : ledger.contains output.note.name = true :=
            (Ledger.contains_eq_true_iff ledger output.note.name).2 hmem
          contradiction
        · exact hledger

private theorem consumeInputs_preserves_wellFormed (ledger result : Ledger)
    (spends : List Spend) (hledger : ledger.WellFormed)
    (hconsume : consumeInputs ledger spends = .ok result) : result.WellFormed := by
  induction spends generalizing ledger result with
  | nil =>
      simp only [consumeInputs, Except.ok.injEq] at hconsume
      subst result
      exact hledger
  | cons spend spends ih =>
      simp only [consumeInputs] at hconsume
      split at hconsume
      · exact ih (ledger := ledger.erase spend.input) (result := result)
          (Ledger.erase_wellFormed ledger spend.input hledger) hconsume
      · contradiction

private theorem consumeInputs_preserves_absence (ledger result : Ledger) (spends : List Spend)
    (name : Name) (habsent : ledger.contains name = false)
    (hconsume : consumeInputs ledger spends = .ok result) :
    result.contains name = false := by
  induction spends generalizing ledger result with
  | nil =>
      simp only [consumeInputs, Except.ok.injEq] at hconsume
      subst result
      exact habsent
  | cons spend spends ih =>
      simp only [consumeInputs] at hconsume
      split at hconsume
      · exact ih (ledger := ledger.erase spend.input) (result := result)
          (Ledger.erase_preserves_absence ledger spend.input name habsent) hconsume
      · contradiction

private theorem consumeInputs_ok_absent_head (ledger result : Ledger) (spend : Spend)
    (spends : List Spend) (hconsume : consumeInputs ledger (spend :: spends) = .ok result) :
    result.contains spend.input = false := by
  simp only [consumeInputs] at hconsume
  split at hconsume
  · exact consumeInputs_preserves_absence (ledger.erase spend.input) result spends spend.input
      (Ledger.erase_contains_self ledger spend.input) hconsume
  · contradiction

/-- Every named input, not merely the head, is absent after successful consumption. -/
private theorem consumeInputs_ok_absent_input (ledger result : Ledger) (spends : List Spend)
    (spend : Spend) (hmem : spend ∈ spends)
    (hconsume : consumeInputs ledger spends = .ok result) :
    result.contains spend.input = false := by
  induction spends generalizing ledger result with
  | nil => simp at hmem
  | cons head spends ih =>
      have horiginal := hconsume
      simp only [consumeInputs] at hconsume
      split at hconsume
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · exact consumeInputs_ok_absent_head ledger result spend spends horiginal
        · exact ih (ledger := ledger.erase head.input) (result := result) htail hconsume
      · contradiction

/-- Consuming other inputs leaves an unrelated lookup byte-for-byte unchanged. -/
private theorem consumeInputs_preserves_lookup (ledger result : Ledger) (spends : List Spend)
    (name : Name) (hnot : name ∉ spends.map Spend.input)
    (hconsume : consumeInputs ledger spends = .ok result) :
    result.lookup name = ledger.lookup name := by
  induction spends generalizing ledger result with
  | nil =>
      simp only [consumeInputs, Except.ok.injEq] at hconsume
      subst result
      rfl
  | cons spend spends ih =>
      have hne : spend.input ≠ name := by
        intro heq
        apply hnot
        simp [heq]
      have htail : name ∉ spends.map Spend.input := by
        intro hmem
        exact hnot (by simp [hmem])
      simp only [consumeInputs] at hconsume
      split at hconsume
      · rw [ih (ledger := ledger.erase spend.input) (result := result) htail hconsume]
        exact Ledger.lookup_erase_ne ledger spend.input name hne
      · contradiction

private theorem validateSpend_ne_rawSignatureInvalid (params : Parameters) (height : PageNumber)
    (ledger : Ledger) (spend : Spend) :
    validateSpend params height ledger spend ≠ .error .rawSignatureInvalid := by
  intro h
  unfold validateSpend at h
  split at h
  · simp at h
  · split at h <;> (try split_ifs at h) <;> simp at h

private theorem validateSpends_ne_rawSignatureInvalid (params : Parameters) (height : PageNumber)
    (ledger : Ledger) (spends : List Spend) :
    validateSpends params height ledger spends ≠ .error .rawSignatureInvalid := by
  induction spends with
  | nil =>
      intro h
      have h' : (Except.ok () : Except RejectReason Unit) = .error .rawSignatureInvalid := h
      cases h'
  | cons spend spends ih =>
      intro h
      simp only [validateSpends] at h
      cases hspend : validateSpend params height ledger spend with
      | error reason =>
          rw [hspend] at h
          have h' : (Except.error reason : Except RejectReason Unit) =
              .error .rawSignatureInvalid := h
          cases Except.error.inj h'
          exact validateSpend_ne_rawSignatureInvalid params height ledger spend hspend
      | ok _ =>
          rw [hspend] at h
          exact ih h

private theorem validateContext_ne_rawSignatureInvalid (params : Parameters) (state : State)
    (tx : RawTx) : validateContext params state tx ≠ .error .rawSignatureInvalid := by
  intro h
  cases hlimit : mergedNoteDataWithinLimit params state.height tx with
  | false =>
      rw [validateContext, hlimit] at h
      have h' : (Except.error RejectReason.noteDataExceedsMaxSize : Except RejectReason Unit) =
          .error .rawSignatureInvalid := h
      cases Except.error.inj h'
  | true =>
      rw [validateContext, hlimit] at h
      exact validateSpends_ne_rawSignatureInvalid params state.height state.ledger tx.spends h

private theorem addOutputs_ne_rawSignatureInvalid (ledger : Ledger) (outputs : List Output) :
    addOutputs ledger outputs ≠ .error .rawSignatureInvalid := by
  induction outputs generalizing ledger with
  | nil => simp [addOutputs]
  | cons output outputs ih =>
      intro h
      simp only [addOutputs] at h
      split at h
      · simp at h
      · exact ih _ h

private theorem consumeInputs_ne_rawSignatureInvalid (ledger : Ledger) (spends : List Spend) :
    consumeInputs ledger spends ≠ .error .rawSignatureInvalid := by
  induction spends generalizing ledger with
  | nil => simp [consumeInputs]
  | cons spend spends ih =>
      intro h
      simp only [consumeInputs] at h
      split at h
      · exact ih _ h
      · simp at h

/-- The raw signature stage has an exact preimage: it is reached iff boundedness and the ID
    binding pass, and no later stage can report it.  This is the source `validate:raw-tx`
    ordering rather than an accident of the Lean transcription. -/
theorem process_rawSignatureInvalid_iff (params : Parameters) (state : State) (tx : RawTx) :
    process params state tx = .error .rawSignatureInvalid ↔
      tx.based params.fieldModulus = true ∧ tx.id = params.txId tx.spends ∧
        tx.rawSignaturesValid params = false := by
  rw [← validateStructure_rawSignatureInvalid_iff]
  constructor
  · intro h
    unfold process at h
    cases hstructure : validateStructure params tx with
    | error reason =>
        have hreason : reason = .rawSignatureInvalid := by
          rw [hstructure] at h
          simpa using h
        rw [hreason]
    | ok _ =>
        simp only [hstructure] at h
        exfalso
        split at h
        · simp at h
        · cases hcontext : validateContext params state tx with
          | error reason =>
              simp only [hcontext] at h
              simp at h
              subst h
              exact validateContext_ne_rawSignatureInvalid params state tx hcontext
          | ok _ =>
              simp only [hcontext] at h
              split at h
              · simp at h
              · cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
                | error reason =>
                    simp only [hadd] at h
                    simp at h
                    subst h
                    exact addOutputs_ne_rawSignatureInvalid _ _ hadd
                | ok withOutputs =>
                    simp only [hadd] at h
                    cases hconsume : consumeInputs withOutputs tx.spends with
                    | error reason =>
                        simp only [hconsume] at h
                        simp at h
                        subst h
                        exact consumeInputs_ne_rawSignatureInvalid _ _ hconsume
                    | ok _ =>
                        simp only [hconsume] at h
                        simp at h
  · intro h
    simp [process, h]

/-- Every successful transition verified all raw signatures before any contextual check. -/
theorem process_ok_rawSignaturesValid (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next) : tx.rawSignaturesValid params = true := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ => exact validateStructure_ok_rawSignaturesValid params tx (by simpa using hstructure)

/-- Stage retention: any rejection that is not one of the three raw-stage reasons was reached
    only after every raw signature verified. -/
theorem process_error_raw_or_rawSignaturesValid (params : Parameters) (state : State)
    (tx : RawTx) (reason : RejectReason) (hprocess : process params state tx = .error reason) :
    (reason = .malformedTransaction ∨ reason = .transactionIdMismatch ∨
      reason = .rawSignatureInvalid) ∨ tx.rawSignaturesValid params = true := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error structural =>
      rw [hstructure] at hprocess
      simp at hprocess
      subst hprocess
      by_cases hraw : structural = .rawSignatureInvalid
      · exact Or.inl (Or.inr (Or.inr hraw))
      · rcases validateStructure_error_ne_raw params tx structural hstructure hraw with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
  | ok _ =>
      exact Or.inr (validateStructure_ok_rawSignaturesValid params tx (by simpa using hstructure))

/-- A contextual `%1` lock failure is only reported after the raw batch verifier accepted every
    witness signature, so Hoon's `check:check-context` (whose own batch check therefore passes)
    fails in its Merkle, timelock, hashlock, burn, or PKH-policy conjuncts and returns the
    specific `%v1-spend-1-lock-failed` cord rather than `%v1-tx-invalid`. -/
theorem process_lockFailed_rawSignaturesValid (params : Parameters) (state : State) (tx : RawTx)
    (hprocess : process params state tx = .error .lockFailed) :
    tx.rawSignaturesValid params = true := by
  rcases process_error_raw_or_rawSignaturesValid params state tx _ hprocess with
    (h | h | h) | h
  · cases h
  · cases h
  · cases h
  · exact h

/-- The analogous retention for contextual `%0` verification failure and
    `%v1-spend-0-verify-failed`. -/
theorem process_legacyVerifyFailed_rawSignaturesValid (params : Parameters) (state : State)
    (tx : RawTx) (hprocess : process params state tx = .error .legacyVerifyFailed) :
    tx.rawSignaturesValid params = true := by
  rcases process_error_raw_or_rawSignaturesValid params state tx _ hprocess with
    (h | h | h) | h
  · cases h
  · cases h
  · cases h
  · exact h

/-- Under signature coherence, a `%0` spend that passes contextual verification also passes the
    raw batch stage: `verify:spend-0` contains `verify-signatures`.  The `%1` arm has no such
    implication because `check:check-context` only invokes PKH checking for `%pkh` primitives;
    that is exactly the gap the raw stage closes (see `Examples.unsignedHashlockGap`). -/
theorem validateSpend_legacy_ok_rawSignaturesValid (params : Parameters) (height : PageNumber)
    (ledger : Ledger) (spend : Spend) (signature : Nock.Noun)
    (coherent : params.lockOperations.SignatureCoherent)
    (hauth : spend.authorization = .legacy signature)
    (hvalid : validateSpend params height ledger spend = .ok ()) :
    spend.rawSignaturesValid params = true := by
  cases hlookup : ledger.lookup spend.input with
  | none => simp [validateSpend, hlookup] at hvalid
  | some note =>
      cases hkind : note.kind with
      | witness => simp [validateSpend, hlookup, hkind, hauth] at hvalid
      | legacy lock =>
          have hchar := (validateSpend_legacy_ok_iff params height ledger spend note lock signature
            hlookup hkind hauth).1 hvalid
          simp only [Spend.rawSignaturesValid, hauth]
          exact coherent.legacy lock _ signature hchar.2.1

/-- An independently derived output name that disagrees with any seed's declared source rejects
    immediately after structural validation.  In particular, contextual validity, signatures,
    value conservation, fees, and ledger mutation cannot mask or override the source binding. -/
theorem process_output_source_mismatch_rejected (params : Parameters) (state : State) (tx : RawTx)
    (hstructure : validateStructure params tx = .ok ())
    (hmismatch : (buildOutputs params state.height tx).all
      (Output.sourceConstraintsHold params) = false) :
    process params state tx = .error .outputSourceMismatch := by
  simp [process, hstructure, hmismatch]

/-- A transaction that has passed every validation stage before fees but pays exactly one nick
    below its independently computed minimum is rejected at the fee boundary.  The equality form
    pins the sharp threshold rather than merely assuming that some arbitrary underpayment exists. -/
theorem process_one_below_minimum_fee_rejected (params : Parameters) (state : State) (tx : RawTx)
    (hstructure : validateStructure params tx = .ok ())
    (hsource : (buildOutputs params state.height tx).all
      (Output.sourceConstraintsHold params) = true)
    (hcontext : validateContext params state tx = .ok ())
    (hthreshold : minimumFee params state.height tx = tx.totalFees + 1) :
    process params state tx = .error .insufficientFee := by
  have hfee : tx.totalFees < minimumFee params state.height tx := by
    rw [hthreshold]
    exact Nat.lt_add_one_iff.mpr (Nat.le_refl _)
  simp [process, hstructure, hsource, hcontext, hfee]

/-- If the first derived output name is already live, a transaction that reaches the mutation
    phase rejects before consuming any input.  This exposes Hoon's add-before-consume collision
    boundary without weakening the earlier structural, source, contextual, or fee checks. -/
theorem process_head_output_collision_rejected (params : Parameters) (state : State) (tx : RawTx)
    (output : Output)
    (hstructure : validateStructure params tx = .ok ())
    (hsource : (buildOutputs params state.height tx).all
      (Output.sourceConstraintsHold params) = true)
    (hcontext : validateContext params state tx = .ok ())
    (hfee : minimumFee params state.height tx ≤ tx.totalFees)
    (hhead : (buildOutputs params state.height tx).head? = some output)
    (hcollision : state.ledger.contains output.note.name = true) :
    process params state tx = .error .outputAlreadyExists := by
  cases houtputs : buildOutputs params state.height tx with
  | nil => simp [houtputs] at hhead
  | cons first rest =>
      simp only [houtputs, List.head?_cons, Option.some.injEq] at hhead
      subst first
      have hsource' :
          Output.sourceConstraintsHold params output = true ∧
            rest.all (Output.sourceConstraintsHold params) = true := by
        simpa [houtputs] using hsource
      have hnotfee : ¬tx.totalFees < minimumFee params state.height tx :=
        Nat.not_lt_of_ge hfee
      simp [process, hstructure, houtputs, hsource'.1, hsource'.2, hcontext, hnotfee,
        addOutputs, hcollision]

/-- The full successful processor cannot bypass the structural transaction-ID binding. -/
theorem process_ok_transactionId (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next) :
    tx.id = params.txId tx.spends := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok value =>
      have hstructure' : validateStructure params tx = .ok () := by
        simpa using hstructure
      exact validateStructure_ok_transactionId params tx hstructure'

/-- Every member spend of a successful transaction passed the concrete contextual validator. -/
theorem process_ok_validates_spend (params : Parameters) (state next : State) (tx : RawTx)
    (spend : Spend) (hmem : spend ∈ tx.spends)
    (hprocess : process params state tx = .ok next) :
    validateSpend params state.height state.ledger spend = .ok () := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
      simp only [hstructure] at hprocess
      split at hprocess
      · contradiction
      · cases hcontext : validateContext params state tx with
        | error reason => simp [hcontext] at hprocess
        | ok _ => exact validateContext_ok_spend params state tx spend hmem hcontext

/-- A successful `%0` member cannot cross note versions or bypass any legacy authorization check.
    This lifts the branch-local acceptance characterization to the complete V1 processor. -/
theorem process_ok_legacy_spend_authorized (params : Parameters) (state next : State)
    (tx : RawTx) (spend : Spend) (signature : Nock.Noun)
    (hmem : spend ∈ tx.spends) (hauth : spend.authorization = .legacy signature)
    (hprocess : process params state tx = .ok next) :
    ∃ note lock,
      state.ledger.lookup spend.input = some note ∧
      note.kind = .legacy lock ∧
      legacyParentHashesHold params note spend = true ∧
      params.lockOperations.verifyLegacy lock (params.signatureHash spend) signature = true ∧
      spend.gifts + spend.fee = note.assets := by
  have hvalid := process_ok_validates_spend params state next tx spend hmem hprocess
  cases hlookup : state.ledger.lookup spend.input with
  | none => simp [validateSpend, hlookup] at hvalid
  | some note =>
      cases hkind : note.kind with
      | legacy lock =>
          obtain ⟨hparent, hverify, hvalue⟩ :=
            (validateSpend_legacy_ok_iff params state.height state.ledger spend note lock
              signature hlookup hkind hauth).1 hvalid
          exact ⟨note, lock, rfl, hkind, hparent, hverify, hvalue⟩
      | witness => simp [validateSpend, hlookup, hkind, hauth] at hvalid

/-- A successful accumulator transition preserves the map invariant represented by the list-backed
    ledger: no two live notes have the same name.  Both output insertion and input consumption are
    covered, including add-before-consume collisions. -/
theorem process_ok_preserves_wellFormed (params : Parameters) (state next : State) (tx : RawTx)
    (hstate : state.WellFormed) (hprocess : process params state tx = .ok next) :
    next.WellFormed := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
      simp only [hstructure] at hprocess
      split at hprocess
      · contradiction
      · cases hcontext : validateContext params state tx with
        | error reason => simp [hcontext] at hprocess
        | ok _ =>
            simp only [hcontext] at hprocess
            split at hprocess
            · contradiction
            · cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
              | error reason => simp [hadd] at hprocess
              | ok withOutputs =>
                  simp only [hadd] at hprocess
                  cases hconsume : consumeInputs withOutputs tx.spends with
                  | error reason => simp [hconsume] at hprocess
                  | ok finalLedger =>
                      simp only [hconsume, Except.ok.injEq] at hprocess
                      subst next
                      exact consumeInputs_preserves_wellFormed withOutputs finalLedger tx.spends
                        (addOutputs_preserves_wellFormed state.ledger withOutputs
                          (buildOutputs params state.height tx) hstate hadd)
                        hconsume

/-- Fee accumulation on a successful transaction is exact. -/
theorem process_ok_fees (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next) :
    next.fees = state.fees + tx.totalFees := by
  cases hstructure : validateStructure params tx with
  | error reason => simp [process, hstructure] at hprocess
  | ok _ =>
      simp only [process, hstructure] at hprocess
      split at hprocess
      · contradiction
      · cases hcontext : validateContext params state tx with
        | error reason => simp [hcontext] at hprocess
        | ok _ =>
            simp only [hcontext] at hprocess
            split at hprocess
            · contradiction
            · cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
              | error reason => simp [hadd] at hprocess
              | ok withOutputs =>
                  simp only [hadd] at hprocess
                  cases hconsume : consumeInputs withOutputs tx.spends with
                  | error reason => simp [hconsume] at hprocess
                  | ok finalLedger =>
                      simp only [hconsume, Except.ok.injEq] at hprocess
                      subst next
                      rfl

/-- A successful transition creates exactly the value its inputs authorize: consumed assets are
    partitioned into aggregated output assets and transaction fees. -/
theorem process_ok_conserves_value (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next) :
    totalInputAssets state.ledger tx.spends =
      totalOutputAssets (buildOutputs params state.height tx) + tx.totalFees := by
  have hcontext : validateContext params state tx = .ok () := by
    unfold process at hprocess
    cases hstructure : validateStructure params tx with
    | error reason => simp [hstructure] at hprocess
    | ok _ =>
        simp only [hstructure] at hprocess
        split at hprocess
        · contradiction
        · cases hvalid : validateContext params state tx with
          | error reason => simp [hvalid] at hprocess
          | ok value =>
              have hvalue : value = () := Subsingleton.elim _ _
              subst value
              rfl
  rw [validateContext_ok_conserves_total params state tx hcontext]
  rw [buildOutputs_total_assets]

/-- A successful transition neither mints nor burns value at the state boundary: value removed
    from live notes is exactly split between newly live notes and accumulated engine fees. -/
theorem process_ok_preserves_accountedAssets (params : Parameters) (state next : State) (tx : RawTx)
    (hstate : state.WellFormed) (hprocess : process params state tx = .ok next) :
    next.accountedAssets = state.accountedAssets := by
  have horiginal := hprocess
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
      simp only [hstructure] at hprocess
      split at hprocess
      · contradiction
      · cases hcontext : validateContext params state tx with
        | error reason => simp [hcontext] at hprocess
        | ok _ =>
            simp only [hcontext] at hprocess
            split at hprocess
            · contradiction
            · cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
              | error reason => simp [hadd] at hprocess
              | ok withOutputs =>
                  simp only [hadd] at hprocess
                  cases hconsume : consumeInputs withOutputs tx.spends with
                  | error reason => simp [hconsume] at hprocess
                  | ok finalLedger =>
                      simp only [hconsume, Except.ok.injEq] at hprocess
                      have hpresent : ∀ spend, spend ∈ tx.spends →
                          ∃ note, state.ledger.lookup spend.input = some note := by
                        intro spend hmem
                        exact validateContext_ok_lookup_input params state tx spend hmem hcontext
                      have haddAssets := addOutputs_totalAssets state.ledger withOutputs
                        (buildOutputs params state.height tx) hadd
                      have hinputs := addOutputs_preserves_totalInputAssets state.ledger withOutputs
                        (buildOutputs params state.height tx) tx.spends hpresent hadd
                      have hwithWellFormed := addOutputs_preserves_wellFormed state.ledger withOutputs
                        (buildOutputs params state.height tx) hstate hadd
                      have hconsumeAssets := consumeInputs_totalAssets withOutputs finalLedger
                        tx.spends hwithWellFormed hconsume
                      have hvalue := process_ok_conserves_value params state next tx horiginal
                      rw [hinputs, hvalue, haddAssets] at hconsumeAssets
                      have hcancel :
                          finalLedger.totalAssets + tx.totalFees +
                              totalOutputAssets (buildOutputs params state.height tx) =
                            state.ledger.totalAssets +
                              totalOutputAssets (buildOutputs params state.height tx) := by
                        calc
                          _ = finalLedger.totalAssets +
                              (totalOutputAssets (buildOutputs params state.height tx) +
                                tx.totalFees) := by ac_rfl
                          _ = _ := hconsumeAssets
                      have hlive : finalLedger.totalAssets + tx.totalFees =
                          state.ledger.totalAssets := Nat.add_right_cancel hcancel
                      subst next
                      simp only [State.accountedAssets]
                      calc
                        finalLedger.totalAssets + (state.fees + tx.totalFees) =
                            (finalLedger.totalAssets + tx.totalFees) + state.fees := by ac_rfl
                        _ = state.ledger.totalAssets + state.fees := by rw [hlive]

/-- Every input of a successful transaction is absent from the successor ledger. -/
theorem process_ok_input_absent (params : Parameters) (state next : State) (tx : RawTx)
    (spend : Spend) (hmem : spend ∈ tx.spends)
    (hprocess : process params state tx = .ok next) :
    next.ledger.contains spend.input = false := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
      simp only [hstructure] at hprocess
      split at hprocess
      · contradiction
      · cases hcontext : validateContext params state tx with
        | error reason => simp [hcontext] at hprocess
        | ok _ =>
            simp only [hcontext] at hprocess
            split at hprocess
            · contradiction
            · cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
              | error reason => simp [hadd] at hprocess
              | ok withOutputs =>
                  simp only [hadd] at hprocess
                  cases hconsume : consumeInputs withOutputs tx.spends with
                  | error reason => simp [hconsume] at hprocess
                  | ok finalLedger =>
                      simp only [hconsume, Except.ok.injEq] at hprocess
                      subst next
                      exact consumeInputs_ok_absent_input withOutputs finalLedger tx.spends
                        spend hmem hconsume

/-- Every output built by a successful transaction is present as exactly that note in the
    successor ledger.  Contextual validation and add-before-consume collision rejection ensure an
    output cannot be removed again as one of the same transaction's inputs. -/
theorem process_ok_output_present (params : Parameters) (state next : State) (tx : RawTx)
    (output : Output) (hmem : output ∈ buildOutputs params state.height tx)
    (hprocess : process params state tx = .ok next) :
    next.ledger.lookup output.note.name = some output.note := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
      simp only [hstructure] at hprocess
      split at hprocess
      · contradiction
      · cases hcontext : validateContext params state tx with
        | error reason => simp [hcontext] at hprocess
        | ok _ =>
            simp only [hcontext] at hprocess
            split at hprocess
            · contradiction
            · cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
              | error reason => simp [hadd] at hprocess
              | ok withOutputs =>
                  simp only [hadd] at hprocess
                  cases hconsume : consumeInputs withOutputs tx.spends with
                  | error reason => simp [hconsume] at hprocess
                  | ok finalLedger =>
                      simp only [hconsume, Except.ok.injEq] at hprocess
                      have hinitialAbsent := addOutputs_ok_initial_absent state.ledger withOutputs
                        (buildOutputs params state.height tx) output hmem hadd
                      have hnot : output.note.name ∉ tx.spends.map Spend.input := by
                        intro hinput
                        obtain ⟨spend, hspend, heq⟩ := List.mem_map.1 hinput
                        obtain ⟨note, hlookup⟩ := validateContext_ok_lookup_input params state tx
                          spend hspend hcontext
                        have hpresent : state.ledger.contains spend.input = true := by
                          simp [Ledger.contains, hlookup]
                        have hpresent' : state.ledger.contains output.note.name = true := by
                          rw [← heq]
                          exact hpresent
                        simp [hinitialAbsent] at hpresent'
                      have hadded := addOutputs_ok_lookup_output state.ledger withOutputs
                        (buildOutputs params state.height tx) output hmem hadd
                      have hfinal := consumeInputs_preserves_lookup withOutputs finalLedger
                        tx.spends output.note.name hnot hconsume
                      subst next
                      rw [hfinal]
                      exact hadded

/-- A live note whose name is not spent survives a successful transition unchanged, including its
    full note data and asset amount. -/
theorem process_ok_preserves_unspent_lookup (params : Parameters) (state next : State) (tx : RawTx)
    (name : Name) (note : Note) (hlookup : state.ledger.lookup name = some note)
    (hnot : name ∉ tx.spends.map Spend.input)
    (hprocess : process params state tx = .ok next) :
    next.ledger.lookup name = some note := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
      simp only [hstructure] at hprocess
      split at hprocess
      · contradiction
      · cases hcontext : validateContext params state tx with
        | error reason => simp [hcontext] at hprocess
        | ok _ =>
            simp only [hcontext] at hprocess
            split at hprocess
            · contradiction
            · cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
              | error reason => simp [hadd] at hprocess
              | ok withOutputs =>
                  simp only [hadd] at hprocess
                  cases hconsume : consumeInputs withOutputs tx.spends with
                  | error reason => simp [hconsume] at hprocess
                  | ok finalLedger =>
                      simp only [hconsume, Except.ok.injEq] at hprocess
                      have hlookup' := addOutputs_preserves_lookup state.ledger withOutputs
                        (buildOutputs params state.height tx) name note hlookup hadd
                      have hfinal := consumeInputs_preserves_lookup withOutputs finalLedger
                        tx.spends name hnot hconsume
                      subst next
                      rw [hfinal]
                      exact hlookup'

/-- Every successful nonempty transaction consumes its first input.  Replaying the identical
    transaction against the resulting state therefore fails deterministically at contextual
    validation with `inputMissing`; it cannot spend the same UTXO twice. -/
theorem process_ok_replay_rejected (params : Parameters) (state next : State) (tx : RawTx)
    (first : Spend) (rest : List Spend) (hspends : tx.spends = first :: rest)
    (hprocess : process params state tx = .ok next) :
    process params next tx = .error .inputMissing := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
      simp only [hstructure] at hprocess
      split at hprocess <;> rename_i hsource
      · contradiction
      · cases hcontext : validateContext params state tx with
        | error reason => simp [hcontext] at hprocess
        | ok _ =>
            simp only [hcontext] at hprocess
            split at hprocess <;> rename_i hfee
            · contradiction
            · cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
              | error reason => simp [hadd] at hprocess
              | ok withOutputs =>
                  simp only [hadd] at hprocess
                  cases hconsume : consumeInputs withOutputs tx.spends with
                  | error reason => simp [hconsume] at hprocess
                  | ok finalLedger =>
                      simp only [hconsume, Except.ok.injEq] at hprocess
                      subst next
                      have hconsume' :
                          consumeInputs withOutputs (first :: rest) = .ok finalLedger := by
                        simpa [hspends] using hconsume
                      have habsent : finalLedger.contains first.input = false :=
                        consumeInputs_ok_absent_head withOutputs finalLedger first rest hconsume'
                      have hlookup : finalLedger.lookup first.input = none := by
                        cases hfound : finalLedger.lookup first.input with
                        | none => rfl
                        | some note =>
                            have hcontains : finalLedger.contains first.input = true := by
                              simp [Ledger.contains, hfound]
                            simp [habsent] at hcontains
                      have hlimit : mergedNoteDataWithinLimit params state.height tx = true :=
                        validateContext_ok_noteDataWithinLimit params state tx hcontext
                      have hcontext' :
                          validateContext params
                              { state with
                                ledger := finalLedger
                                fees := state.fees + tx.totalFees }
                              tx = .error .inputMissing := by
                        apply validateContext_missing_head params _ tx first rest
                        · exact hlimit
                        · exact hspends
                        · exact hlookup
                      simp only [process, hstructure]
                      simp [hsource, hcontext']

/-- Every input of a successful transaction was live in the pre-state ledger. -/
theorem process_ok_inputs_present (params : Parameters) (state next : State) (tx : RawTx)
    (spend : Spend) (hmem : spend ∈ tx.spends) (hprocess : process params state tx = .ok next) :
    ∃ note, state.ledger.lookup spend.input = some note := by
  have hvalid := process_ok_validates_spend params state next tx spend hmem hprocess
  cases hlookup : state.ledger.lookup spend.input with
  | none => simp [validateSpend, hlookup] at hvalid
  | some note => exact ⟨note, rfl⟩

/-- A transaction whose first spend names an input absent from the ledger is rejected at
    contextual validation with `inputMissing` once every earlier stage passes.  This is the exact
    reason a dependent transaction produces when it is applied before the transaction that creates
    its input. -/
theorem process_head_input_missing_rejected (params : Parameters) (state : State) (tx : RawTx)
    (first : Spend) (rest : List Spend) (hspends : tx.spends = first :: rest)
    (hstructure : validateStructure params tx = .ok ())
    (hsource : (buildOutputs params state.height tx).all
      (Output.sourceConstraintsHold params) = true)
    (hlimit : mergedNoteDataWithinLimit params state.height tx = true)
    (hlookup : state.ledger.lookup first.input = none) :
    process params state tx = .error .inputMissing := by
  have hcontext : validateContext params state tx = .error .inputMissing :=
    validateContext_missing_head params state tx first rest hlimit hspends hlookup
  simp only [process, hstructure]
  simp [hsource, hcontext]

end V1
end NockchainTx

