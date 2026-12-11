/-
Mixed-note correspondence through canonical payload mutation. Metadata order may differ inside
current notes; complete canonical values, exact hash-table contracts, and rejection categories
remain unchanged. Validation invariance and runtime balance-treap refinement are separate.
-/
import NockchainTx.CanonicalMetadataNormalization
import NockchainTx.CanonicalNoteRetention

namespace NockchainTx.CanonicalLedger
open Canonical.V1

/-- Current notes agree up to metadata-entry permutation. Legacy notes agree with their existing
    projection; this relation never recovers legacy fields omitted by that projection. -/
def NoteRepresents (canonical : VersionedNote) (semantic : V1.Note) : Prop :=
  match canonical with
  | .legacy note => legacyNoteToSemantic note = semantic
  | .witness note => Tip5Tx.CurrentNoteRepresents note semantic

instance (canonical : VersionedNote) (semantic : V1.Note) :
    Decidable (NoteRepresents canonical semantic) := by
  cases canonical <;> simp only [NoteRepresents, Tip5Tx.CurrentNoteRepresents] <;> infer_instance

/-- The payload list has the same note order and scalar fields as the semantic ledger, allowing
    canonical metadata traversal within each current note. Outer balance-tree order is separate. -/
def Represents (canonical : Notes) (semantic : V1.Ledger) : Prop :=
  List.Forall₂ NoteRepresents canonical semantic

instance (canonical : Notes) (semantic : V1.Ledger) : Decidable (Represents canonical semantic) := by
  unfold Represents
  infer_instance

def OutputsRepresent (canonical : Notes) (semantic : List V1.Output) : Prop :=
  List.Forall₂ (fun note output => NoteRepresents note output.note) canonical semantic

instance (canonical : Notes) (semantic : List V1.Output) : Decidable (OutputsRepresent canonical semantic) := by
  unfold OutputsRepresent
  infer_instance

/-- Mutation compares identical failure categories, or related successful payload lists. -/
def ResultRepresents : Except V1.RejectReason Notes → Except V1.RejectReason V1.Ledger → Prop
  | .ok canonical, .ok semantic => Represents canonical semantic
  | .error first, .error second => first = second
  | _, _ => False

instance (first : Except V1.RejectReason Notes) (second : Except V1.RejectReason V1.Ledger) :
    Decidable (ResultRepresents first second) := by
  cases first <;> cases second <;> simp only [ResultRepresents] <;> infer_instance

theorem NoteRepresents.name {canonical : VersionedNote} {semantic : V1.Note}
    (h : NoteRepresents canonical semantic) : name canonical = semantic.name := by
  cases canonical with
  | legacy note => exact congrArg V1.Note.name h
  | witness note => exact h.2.2.2.1

theorem NoteRepresents.assets {canonical : VersionedNote} {semantic : V1.Note}
    (h : NoteRepresents canonical semantic) : (versionedNoteToSemantic canonical).assets = semantic.assets := by
  cases canonical with
  | legacy note => exact congrArg V1.Note.assets h
  | witness note => exact h.2.2.2.2.1

/-- A hash-domain-valid canonical list is related to its own semantic projection, including
    the independent version-1 check for current notes. -/
theorem represents_project (notes : Notes) (hd : notes.all Tip5Tx.mixedNoteHashDomain = true) :
    Represents notes (project notes) := by
  induction notes with
  | nil => exact .nil
  | cons note notes ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hd
    refine List.Forall₂.cons ?_ (ih hd.2)
    cases note with
    | legacy note => rfl
    | witness note =>
      have hv : note.version = 1 := by
        have hcheck := hd.1
        simp only [Tip5Tx.mixedNoteHashDomain, Bool.and_eq_true, beq_iff_eq] at hcheck
        exact hcheck.2
      exact ⟨hv, rfl, rfl, rfl, rfl, List.Perm.refl _⟩

/-- Both ledgers return corresponding first matches, including identical absence. -/
theorem Represents.lookup {notes : Notes} {ledger : V1.Ledger} (h : Represents notes ledger)
    (key : V1.Name) : Option.Rel NoteRepresents (CanonicalLedger.lookup notes key) (ledger.lookup key) := by
  induction h with
  | nil => exact .none
  | @cons note semantic notes ledger hn ht ih =>
    simp only [CanonicalLedger.lookup, V1.Ledger.lookup, List.find?_cons] at ih ⊢
    rw [hn.name]
    split
    · exact .some hn
    · exact ih

theorem Represents.contains {notes : Notes} {ledger : V1.Ledger} (h : Represents notes ledger)
    (key : V1.Name) : (CanonicalLedger.lookup notes key).isSome = ledger.contains key := by
  have fact {first : Option VersionedNote} {second : Option V1.Note}
      (hr : Option.Rel NoteRepresents first second) : first.isSome = second.isSome := by
    cases hr <;> rfl
  exact fact (h.lookup key)

theorem Represents.erase {notes : Notes} {ledger : V1.Ledger} (h : Represents notes ledger)
    (key : V1.Name) : Represents (CanonicalLedger.erase notes key) (ledger.erase key) := by
  induction h with
  | nil => exact .nil
  | @cons note semantic notes ledger hn ht ih =>
    simp only [CanonicalLedger.erase, V1.Ledger.erase, List.filter_cons] at ih ⊢
    rw [hn.name]
    split
    · exact .cons hn ih
    · exact ih

theorem Represents.names {notes : Notes} {ledger : V1.Ledger} (h : Represents notes ledger) :
    notes.map name = ledger.names := by
  induction h with
  | nil => rfl
  | @cons note semantic notes ledger hn ht ih =>
    simp only [List.map_cons, V1.Ledger.names] at ih ⊢
    rw [hn.name, ih]

theorem Represents.totalAssets {notes : Notes} {ledger : V1.Ledger} (h : Represents notes ledger) :
    (project notes).totalAssets = ledger.totalAssets := by
  induction h with
  | nil => rfl
  | @cons note semantic notes ledger hn ht ih =>
    simp only [project, V1.Ledger.totalAssets, List.map_cons, List.sum_cons] at ih ⊢
    rw [hn.assets, ih]

/-- Output freshness is tested at the same name before insertion. Only the note payload is
    inserted; the output contribution trace is not part of the ledger value. -/
theorem addOutputs_represents {notes : Notes} {ledger : V1.Ledger}
    {outputs : Notes} {semantic : List V1.Output}
    (hi : Represents notes ledger) (ho : OutputsRepresent outputs semantic) :
    ResultRepresents (addOutputs notes outputs) (V1.addOutputs ledger semantic) := by
  induction ho generalizing notes ledger with
  | nil => exact hi
  | @cons output item outputs semantic hn ht ih =>
    simp only [addOutputs, V1.addOutputs, hi.contains, hn.name]
    split
    · rfl
    · exact ih (List.Forall₂.cons hn hi)

/-- Input presence, erasure, and repeated/missing-input rejection agree under correspondence. -/
theorem consumeInputs_represents {notes : Notes} {ledger : V1.Ledger}
    (hi : Represents notes ledger) (spends : List V1.Spend) :
    ResultRepresents (consumeInputs notes (spends.map (·.input))) (V1.consumeInputs ledger spends) := by
  induction spends generalizing notes ledger with
  | nil => exact hi
  | cons spend spends ih =>
    simp only [consumeInputs, V1.consumeInputs, List.map_cons, hi.contains]
    split
    · exact ih (hi.erase spend.input)
    · rfl

/-- The complete payload mutation has the same success/failure branch and preserves the
    mixed-note relation. This does not invoke or modify transaction validation. -/
theorem mutate_represents {notes : Notes} {ledger : V1.Ledger}
    {outputs : Notes} {semantic : List V1.Output}
    (hi : Represents notes ledger) (ho : OutputsRepresent outputs semantic) (spends : List V1.Spend) :
    ResultRepresents (mutate notes outputs (spends.map (·.input)))
      (do let added ← V1.addOutputs ledger semantic; V1.consumeInputs added spends) := by
  have ha := addOutputs_represents hi ho
  cases hc : addOutputs notes outputs with
  | error reason =>
    cases hs : V1.addOutputs ledger semantic with
    | error other =>
      have he : reason = other := by simpa only [hc, hs, ResultRepresents] using ha
      simp only [mutate, hc]
      exact he
    | ok added => simp [hc, hs, ResultRepresents] at ha
  | ok added =>
    cases hs : V1.addOutputs ledger semantic with
    | error reason => simp [hc, hs, ResultRepresents] at ha
    | ok semanticAdded =>
      have hr : Represents added semanticAdded := by simpa only [hc, hs, ResultRepresents] using ha
      simp only [mutate, hc]
      exact consumeInputs_represents hr spends

/-- Semantic acceptance lifts through the correspondence without assuming equality of
    canonical metadata traversal and semantic merge order. Acceptance is a premise. -/
theorem process_ok_represents (params : V1.Parameters) (state next : V1.State) (tx : V1.RawTx)
    (notes outputs : Notes) (hi : Represents notes state.ledger)
    (ho : OutputsRepresent outputs (V1.buildOutputs params state.height tx))
    (hp : V1.process params state tx = .ok next) :
    ∃ result, mutate notes outputs tx.inputs = .ok result ∧ Represents result next.ledger := by
  obtain ⟨added, hadd, hconsume, _, _⟩ := V1.process_ok_mutation params hp
  have hr := mutate_represents hi ho tx.spends
  rw [hadd] at hr
  change ResultRepresents (mutate notes outputs tx.inputs) (V1.consumeInputs added tx.spends) at hr
  rw [hconsume] at hr
  cases hm : mutate notes outputs tx.inputs with
  | error reason => simp [hm, ResultRepresents] at hr
  | ok result => exact ⟨result, rfl, by simpa only [hm, ResultRepresents] using hr⟩

/-- Build just the canonical note payloads used by ledger mutation, in semantic output order.
    Construction of the outer output set and retained seed sets is a separate boundary. -/
def outputNotesFromSemantic? : List V1.Output → Option Notes
  | [] => some []
  | output :: outputs => do
    let note ← Tip5Tx.currentNoteFromSemantic? output.note
    let rest ← outputNotesFromSemantic? outputs
    return .witness note :: rest

/-- Checked construction supplies corresponding output values and every new note's hash domain. -/
theorem outputNotesFromSemantic?_defined (outputs : List V1.Output)
    (h : ∀ output ∈ outputs, output.note.kind = .witness ∧ output.note.noteData.keys.Nodup ∧
      Tip5Tx.NoteFieldBounds output.note) :
    ∃ notes, outputNotesFromSemantic? outputs = some notes ∧ OutputsRepresent notes outputs ∧
      notes.all Tip5Tx.mixedNoteHashDomain = true := by
  induction outputs with
  | nil => exact ⟨[], rfl, .nil, rfl⟩
  | cons output outputs ih =>
    obtain ⟨hk, hu, hb⟩ := h output (by simp)
    obtain ⟨note, hn, hr, hd, _⟩ := Tip5Tx.currentNoteFromSemantic?_defined output.note hk hu hb
    obtain ⟨rest, ht, hrel, hdom⟩ := ih (fun item hi => h item (List.mem_cons_of_mem _ hi))
    refine ⟨.witness note :: rest, ?_, .cons hr hrel, ?_⟩
    · simp [outputNotesFromSemantic?, hn, ht]
    · simp only [List.all_cons, hd, hdom, Bool.and_self]

end NockchainTx.CanonicalLedger

namespace NockchainTx.Tip5Tx
open CanonicalLedger

/-- Construct and mutate complete canonical payloads for an accepted V1 step. The successor
    agrees up to current-note metadata order and retains the hash domain on exact values.
    This neither revalidates a normalized state nor identifies arbitrary related canonical states. -/
theorem process_ok_constructed_canonical_mutation (params : V1.Parameters) (hc : SourceHashConfig params)
    (hn : params.nameFirstHash = nameFirstDigest)
    (hs : params.derivedSourceHash = semanticDerivedSourceHash)
    (state next : V1.State) (tx : V1.RawTx) (hwf : state.WellFormed)
    (ha : state.accountedAssets < Tip5.prime) (hh : state.height < Tip5.prime)
    (notes : Notes) (hi : Represents notes state.ledger)
    (hd : notes.all mixedNoteHashDomain = true)
    (hp : V1.process params state tx = .ok next) :
    ∃ outputs result,
      outputNotesFromSemantic? (V1.buildOutputs params state.height tx) = some outputs ∧
      OutputsRepresent outputs (V1.buildOutputs params state.height tx) ∧
      mutate notes outputs tx.inputs = .ok result ∧ Represents result next.ledger ∧
      outputs.all mixedNoteHashDomain = true ∧ result.all mixedNoteHashDomain = true := by
  obtain ⟨outputs, hout, hrel, hdom⟩ := outputNotesFromSemantic?_defined
    (V1.buildOutputs params state.height tx) (fun output ho =>
      ⟨V1.buildOutputs_witness params state.height tx output ho,
        V1.process_ok_output_metadata_keys params state next tx hp output ho,
        process_ok_output_fields params hc hn hs state next tx hwf ha hh hp output ho⟩)
  obtain ⟨result, hm, hr⟩ := process_ok_represents params state next tx notes outputs hi hrel hp
  refine ⟨outputs, result, hout, hrel, hm, hr, hdom, ?_⟩
  exact List.all_eq_true.mpr (mutate_preserves (fun note => mixedNoteHashDomain note = true) hm
    (List.all_eq_true.mp hd) (List.all_eq_true.mp hdom))

end NockchainTx.Tip5Tx
