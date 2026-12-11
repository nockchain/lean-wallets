/-
Contextual validation across canonical metadata normalization. Parent-hash agreement is scoped
to actual reads; the concrete adapter exposes failed normalization or coverage before totalizing.
Exact hash tables, raw transactions, and the existing processor remain unchanged.
-/
import NockchainTx.CanonicalLedgerCorrespondence

namespace NockchainTx.CanonicalLedger
open Canonical.V1

theorem NoteRepresents.kind {canonical : VersionedNote} {semantic : V1.Note}
    (h : NoteRepresents canonical semantic) : (versionedNoteToSemantic canonical).kind = semantic.kind := by
  cases canonical with
  | legacy note => exact congrArg V1.Note.kind h
  | witness note => exact h.2.1.symm

theorem NoteRepresents.originPage {canonical : VersionedNote} {semantic : V1.Note}
    (h : NoteRepresents canonical semantic) :
    (versionedNoteToSemantic canonical).originPage = semantic.originPage := by
  cases canonical with
  | legacy note => exact congrArg V1.Note.originPage h
  | witness note => exact h.2.2.1

/-- Agreement only for parent notes actually looked up by these spends. It does not constrain
    arbitrary notes, assert coverage, or identify canonical payloads from semantic equality. -/
def ParentHashesAgree (canonicalHash semanticHash : V1.Note → V1.Digest)
    (notes : Notes) (ledger : V1.Ledger) (spends : List V1.Spend) : Prop :=
  ∀ spend ∈ spends, ∀ canonical semantic,
    lookup notes spend.input = some canonical → ledger.lookup spend.input = some semantic →
    canonicalHash (versionedNoteToSemantic canonical) = semanticHash semantic

/-- Authorization inputs and value checks are preserved; only the parent hash needs an
    additional premise. This covers both note versions and all contextual rejection branches. -/
theorem Represents.validateSpend (params : V1.Parameters) (semanticHash : V1.Note → V1.Digest)
    (height : V1.PageNumber) {notes : Notes} {ledger : V1.Ledger}
    (h : Represents notes ledger) (spend : V1.Spend)
    (hh : ParentHashesAgree params.noteHash semanticHash notes ledger [spend]) :
    V1.validateSpend params height (project notes) spend =
      V1.validateSpend { params with noteHash := semanticHash } height ledger spend := by
  have hr := h.lookup spend.input
  cases hc : CanonicalLedger.lookup notes spend.input with
  | none =>
    cases hs : ledger.lookup spend.input with
    | none => simp [V1.validateSpend, project_lookup, hc, hs]
    | some semantic => rw [hc, hs] at hr; cases hr
  | some canonical =>
    cases hs : ledger.lookup spend.input with
    | none => rw [hc, hs] at hr; cases hr
    | some semantic =>
      rw [hc, hs] at hr
      have hn : NoteRepresents canonical semantic := by cases hr; assumption
      have hash := hh spend (by simp) canonical semantic hc hs
      have name := hn.name
      change (versionedNoteToSemantic canonical).name = semantic.name at name
      simp only [V1.validateSpend, project_lookup, hc, Option.map_some, hs,
        hn.kind, V1.parentHashesHold, V1.legacyParentHashesHold, V1.lockSatisfied,
        hn.originPage, name, hn.assets, hash]
      rfl

/-- The first contextual error and successful completion are identical for the entire spend
    list. Repeated reads and missing inputs do not require a ledger-uniqueness premise. -/
theorem Represents.validateSpends (params : V1.Parameters) (semanticHash : V1.Note → V1.Digest)
    (height : V1.PageNumber) {notes : Notes} {ledger : V1.Ledger}
    (h : Represents notes ledger) (spends : List V1.Spend)
    (hh : ParentHashesAgree params.noteHash semanticHash notes ledger spends) :
    V1.validateSpends params height (project notes) spends =
      V1.validateSpends { params with noteHash := semanticHash } height ledger spends := by
  induction spends with
  | nil => rfl
  | cons spend spends ih =>
    have head := h.validateSpend params semanticHash height spend
      (fun item hi => hh item (by simp only [List.mem_singleton] at hi; subst item; simp))
    have tail := ih (fun item hi => hh item (List.mem_cons_of_mem _ hi))
    simp only [V1.validateSpends, head, tail]

/-- Metadata size is computed from this unchanged transaction, while contextual input checks
    consume related ledgers. All other parameters, state scalars, and raw data stay fixed. -/
theorem Represents.validateContext (params : V1.Parameters) (semanticHash : V1.Note → V1.Digest)
    (state : V1.State) (tx : V1.RawTx) (notes : Notes) (h : Represents notes state.ledger)
    (hh : ParentHashesAgree params.noteHash semanticHash notes state.ledger tx.spends) :
    V1.validateContext params { state with ledger := project notes } tx =
      V1.validateContext { params with noteHash := semanticHash } state tx := by
  have he := h.validateSpends params semanticHash state.height tx.spends hh
  have hlimit : V1.mergedNoteDataWithinLimit params state.height tx =
      V1.mergedNoteDataWithinLimit { params with noteHash := semanticHash } state.height tx := by
    simp only [V1.mergedNoteDataWithinLimit, V1.buildOutputs_noteHash]
  simp only [V1.validateContext, hlimit, he]

end NockchainTx.CanonicalLedger

namespace NockchainTx.Tip5Tx
open Canonical.V1 CanonicalLedger

/-- Current notes may be normalized; legacy projection is retained exactly because it cannot
    reconstruct the canonical timelock, source, or public-key tree. -/
def normalizeNoteForHash? (note : V1.Note) : Option V1.Note :=
  match note.kind with
  | .legacy _ => some note
  | .witness => normalizeCurrentNote? note

/-- Normalize a current semantic note before the existing exact checked lookup. An absent
    table entry or failed constructor remains `none`; no semantic hash is invented. -/
def normalizedMixedNoteHash? (table : List (V1.Note × V1.Digest)) (note : V1.Note) : Option V1.Digest := do
  let projected ← normalizeNoteForHash? note
  mixedNoteHash? table projected

/-- Total adapter only for the semantic parameter interface. Covered-note theorems below supply
    a real checked digest, excluding this default; no binding theorem for raw list equality is added. -/
def normalizedMixedNoteHash (table : List (V1.Note × V1.Digest)) (note : V1.Note) : V1.Digest :=
  (normalizedMixedNoteHash? table note).getD 0

/-- Only current notes need reconstruction premises. Legacy notes use their retained projection;
    canonical table construction and coverage remain independent requirements. -/
def HashNormalizationReady (canonical : VersionedNote) (semantic : V1.Note) : Prop :=
  match canonical with
  | .legacy _ => True
  | .witness note => note.noteData.ValidTreap (fun entry => .atom entry.1) ∧
      semantic.noteData.keys.Nodup ∧ NoteFieldBounds semantic

theorem normalizeNoteForHash?_of_represents {canonical : VersionedNote} {semantic : V1.Note}
    (hr : NoteRepresents canonical semantic) (hn : HashNormalizationReady canonical semantic) :
    normalizeNoteForHash? semantic = some (versionedNoteToSemantic canonical) := by
  cases canonical with
  | legacy note => rw [← hr]; rfl
  | witness note =>
    have hc := currentNoteFromSemantic?_of_represents note semantic hr hn.1 hn.2.1 hn.2.2
    simp only [normalizeNoteForHash?, hr.2.1, normalizeCurrentNote?, hc, Option.map_some,
      versionedNoteToSemantic]

/-- Normalization makes the same exact lookup, including absence. -/
theorem normalizedMixedNoteHash?_of_represents (table : List (V1.Note × V1.Digest))
    {canonical : VersionedNote} {semantic : V1.Note}
    (hr : NoteRepresents canonical semantic) (hn : HashNormalizationReady canonical semantic) :
    normalizedMixedNoteHash? table semantic = mixedNoteHash? table (versionedNoteToSemantic canonical) := by
  simp [normalizedMixedNoteHash?, normalizeNoteForHash?_of_represents hr hn]

/-- Checked coverage supplies a real common digest for every supplied corresponding parent.
    The two semantic metadata lists may differ; no hash-injectivity assumption is used. -/
theorem normalizedMixedNoteHash?_agrees {notes : Notes} {table : List (V1.Note × V1.Digest)}
    (ht : mixedNoteHashes? notes = some table) {canonical : VersionedNote} (hc : canonical ∈ notes)
    {semantic : V1.Note} (hr : NoteRepresents canonical semantic)
    (hn : HashNormalizationReady canonical semantic) :
    ∃ digest, mixedNoteDigest? canonical = some digest ∧
      mixedNoteHash? table (versionedNoteToSemantic canonical) = some digest ∧
      normalizedMixedNoteHash? table semantic = some digest := by
  obtain ⟨digest, hd, he⟩ := mixedNoteHashes?_agrees ht hc
  exact ⟨digest, hd, he, (normalizedMixedNoteHash?_of_represents table hr hn).trans he⟩

/-- Supply the parent-hash agreement from a checked table covering the retained canonical list.
    Reconstruction premises are required only for parents actually read by this spend list. -/
theorem normalizedMixedNoteHash_parentHashesAgree {notes : Notes} {ledger : V1.Ledger}
    {table : List (V1.Note × V1.Digest)} (ht : mixedNoteHashes? notes = some table)
    (hr : Represents notes ledger) (spends : List V1.Spend)
    (hn : ∀ spend ∈ spends, ∀ canonical semantic,
      CanonicalLedger.lookup notes spend.input = some canonical → ledger.lookup spend.input = some semantic →
      HashNormalizationReady canonical semantic) :
    ParentHashesAgree (mixedNoteHash table) (normalizedMixedNoteHash table) notes ledger spends := by
  intro spend hs canonical semantic hc he
  have hrel := hr.lookup spend.input
  rw [hc, he] at hrel
  have hrep : NoteRepresents canonical semantic := by cases hrel; assumption
  have hmem : canonical ∈ notes := List.mem_of_find?_eq_some hc
  obtain ⟨digest, _, hf, hg⟩ := normalizedMixedNoteHash?_agrees ht hmem hrep (hn spend hs _ _ hc he)
  simp only [mixedNoteHash, normalizedMixedNoteHash, hf, hg]

/-- Concrete contextual-validation correspondence: exact canonical table lookup on the projected
    ledger agrees with normalized checked lookup on its semantic counterpart, for both versions.
    This does not prove complete processor or Hoon treap refinement, nor reconstruct legacy notes. -/
theorem validateContext_normalizedMixedNoteHash (params : V1.Parameters) (state : V1.State)
    (tx : V1.RawTx) (notes : Notes) (table : List (V1.Note × V1.Digest))
    (ht : mixedNoteHashes? notes = some table) (hr : Represents notes state.ledger)
    (hn : ∀ spend ∈ tx.spends, ∀ canonical semantic,
      CanonicalLedger.lookup notes spend.input = some canonical → state.ledger.lookup spend.input = some semantic →
      HashNormalizationReady canonical semantic) :
    V1.validateContext { params with noteHash := mixedNoteHash table }
      { state with ledger := project notes } tx =
    V1.validateContext { params with noteHash := normalizedMixedNoteHash table } state tx := by
  exact hr.validateContext { params with noteHash := mixedNoteHash table }
    (normalizedMixedNoteHash table) state tx notes
    (normalizedMixedNoteHash_parentHashesAgree ht hr tx.spends hn)

end NockchainTx.Tip5Tx
