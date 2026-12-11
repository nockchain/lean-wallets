/-
Canonical metadata reconstruction is independent of entry order. Payload uniqueness is scoped
to supplied keys; exact tree identity and hash equality still require canonical tree validity.
-/
import NockchainTx.CanonicalOutputConstruction

namespace NockchainTx.Canonical.V1.ZTree

/-- Key-only tree encodings determine full payloads when keys are unique on their common finite
    support. The key function need not be injective outside that support. -/
theorem toNoun_injective_on (key : α → Nock.Noun) (values : List α)
    (hu : (values.map key).Nodup) (first second : ZTree α)
    (hf : first.tap ⊆ values) (hs : second.tap ⊆ values)
    (he : first.toNoun key = second.toNoun key) : first = second := by
  induction first generalizing second with
  | empty =>
    cases second with
    | empty => rfl
    | node value left right => simp [toNoun] at he
  | node value left right ihl ihr =>
    cases second with
    | empty => simp [toNoun] at he
    | node other otherLeft otherRight =>
      simp only [toNoun] at he
      injection he with hk ht
      injection ht with hl hr
      have hv := List.inj_on_of_nodup_map hu
        (hf (by simp [tap_node, tapAcc_eq_tap_append]))
        (hs (by simp [tap_node, tapAcc_eq_tap_append])) hk
      have hleft := ihl otherLeft
        (fun _ hm => hf (by simp [tap_node, tapAcc_eq_tap_append, hm]))
        (fun _ hm => hs (by simp [tap_node, tapAcc_eq_tap_append, hm])) hl
      have hright := ihr otherRight
        (fun _ hm => hf (by simp [tap_node, tapAcc_eq_tap_append, hm]))
        (fun _ hm => hs (by simp [tap_node, tapAcc_eq_tap_append, hm])) hr
      rw [hv, hleft, hright]

/-- Valid trees containing the same complete payloads are equal if keys are unique on that
    payload list. This upgrades key-tree canonicality without global key-function injectivity. -/
theorem ValidTreap.eq_of_tap_perm (key : α → Nock.Noun) (first second : ZTree α)
    (hf : first.ValidTreap key) (hs : second.ValidTreap key)
    (hu : (first.tap.map key).Nodup) (hp : first.tap.Perm second.tap) : first = second := by
  apply toNoun_injective_on key first.tap hu first second (fun _ h => h)
    (fun _ h => hp.mem_iff.mpr h)
  apply ValidTreap.toNoun_eq_of_hasKey_iff key first second hf hs
  intro query
  rw [hasKey_iff_mem_tap_map, hasKey_iff_mem_tap_map]
  exact (hp.map key).mem_iff

end NockchainTx.Canonical.V1.ZTree

namespace NockchainTx.Tip5Tx
open Nock Tip5 Canonical.V1

/-- Canonical metadata trees with the same unique key/value entries are exactly equal,
    including payloads and shape. Arbitrary noncanonical trees are excluded. -/
theorem noteData_eq_of_semantic_perm (first second : NoteData)
    (hf : first.ValidTreap (fun entry => .atom entry.1))
    (hs : second.ValidTreap (fun entry => .atom entry.1))
    (hu : (noteDataToSemantic first).keys.Nodup)
    (hp : (noteDataToSemantic first).Perm (noteDataToSemantic second)) : first = second := by
  have hk : (first.tap.map fun entry => Noun.atom entry.1).Nodup := by
    simpa only [noteDataToSemantic, V1.NoteData.keys, List.map_map, Function.comp_def] using
      hu.map (fun _ _ h => Noun.atom.inj h)
  have ht : first.tap.Perm second.tap := by
    have h := hp.map (fun entry => (entry.key, entry.value))
    simp only [noteDataToSemantic, List.map_map] at h
    change (first.tap.map id).Perm (second.tap.map id) at h
    simpa only [List.map_id] using h
  exact ZTree.ValidTreap.eq_of_tap_perm _ first second hf hs hk ht

/-- Reordering unique field-bounded metadata entries does not change checked reconstruction. -/
theorem noteDataFromSemantic?_eq_of_perm (first second : V1.NoteData)
    (hu : first.keys.Nodup) (hb : ∀ entry ∈ first, entry.key < prime)
    (hp : first.Perm second) : noteDataFromSemantic? first = noteDataFromSemantic? second := by
  have hkeys := hp.map V1.NoteDataEntry.key
  have hu' : second.keys.Nodup := hkeys.nodup_iff.mp hu
  obtain ⟨a, ha, hpa, hva⟩ := noteDataFromSemantic?_defined_perm first hu hb
  obtain ⟨b, hb', hpb, hvb⟩ := noteDataFromSemantic?_defined_perm second hu'
    (fun entry he => hb entry (hp.mem_iff.mpr he))
  have hae : a = b := noteData_eq_of_semantic_perm a b hva hvb
    ((hpa.map V1.NoteDataEntry.key).nodup_iff.mpr hu) (hpa.trans (hp.trans hpb.symm))
  rw [ha, hb', hae]

/-- Projecting a valid, unique-key, key-bounded metadata tree and rebuilding it retains its
    exact original payloads and shape. -/
theorem noteDataFromSemantic?_roundtrip (tree : NoteData)
    (hv : tree.ValidTreap (fun entry => .atom entry.1))
    (hu : (noteDataToSemantic tree).keys.Nodup)
    (hb : ∀ entry ∈ noteDataToSemantic tree, entry.key < prime) :
    noteDataFromSemantic? (noteDataToSemantic tree) = some tree := by
  obtain ⟨result, hr, hp, hvr⟩ := noteDataFromSemantic?_defined_perm _ hu hb
  have he := noteData_eq_of_semantic_perm tree result hv hvr hu hp.symm
  simpa only [← he] using hr

/-- Two valid canonical current notes representing the same unique-key semantic note have
    identical complete payloads. Scalar/version agreement is part of the representation relation. -/
theorem CurrentNoteRepresents.unique {first second : Note} {semantic : V1.Note}
    (hf : CurrentNoteRepresents first semantic) (hs : CurrentNoteRepresents second semantic)
    (hvf : first.noteData.ValidTreap (fun entry => .atom entry.1))
    (hvs : second.noteData.ValidTreap (fun entry => .atom entry.1))
    (hu : semantic.noteData.keys.Nodup) : first = second := by
  have hp := hf.2.2.2.2.2
  have hq := hs.2.2.2.2.2
  have hd := noteData_eq_of_semantic_perm first.noteData second.noteData hvf hvs
    ((hp.map V1.NoteDataEntry.key).nodup_iff.mpr hu) (hp.trans hq.symm)
  cases first
  cases second
  simp_all [CurrentNoteRepresents]

/-- Metadata normalization preserves the field bounds needed for checked note hashing. -/
theorem CurrentNoteRepresents.fieldBounds {canonical : Note} {semantic : V1.Note}
    (hr : CurrentNoteRepresents canonical semantic) (hb : NoteFieldBounds semantic) :
    NoteFieldBounds (noteToSemantic canonical) := by
  obtain ⟨ho, hn, hs, hd, ha⟩ := hb
  obtain ⟨_, _, heo, hen, hea, hp⟩ := hr
  refine ⟨?_, ?_, ?_, fun entry he => hd entry (hp.mem_iff.mp he), ?_⟩
  · simpa only [noteToSemantic, heo] using ho
  · simpa only [noteToSemantic, hen] using hn
  · simpa only [noteToSemantic, hen] using hs
  · simpa only [noteToSemantic, hea] using ha

/-- Reordering complete metadata entries preserves the semantic storage-word charge. -/
theorem CurrentNoteRepresents.wordCount {canonical : Note} {semantic : V1.Note}
    (hr : CurrentNoteRepresents canonical semantic) :
    V1.NoteData.wordCount (noteDataToSemantic canonical.noteData) =
      V1.NoteData.wordCount semantic.noteData := by
  have he := (hr.2.2.2.2.2.map (fun entry => 1 + entry.value.leaves)).sum_eq
  exact congrArg (· + 1) he

/-- The checked constructor recovers any valid canonical representative, even when its
    traversal order differs from the supplied semantic metadata order. -/
theorem currentNoteFromSemantic?_of_represents (canonical : Note) (semantic : V1.Note)
    (hr : CurrentNoteRepresents canonical semantic)
    (hv : canonical.noteData.ValidTreap (fun entry => .atom entry.1))
    (hu : semantic.noteData.keys.Nodup) (hb : NoteFieldBounds semantic) :
    currentNoteFromSemantic? semantic = some canonical := by
  obtain ⟨other, ho, hr', _, hv'⟩ := currentNoteFromSemantic?_defined semantic hr.2.1 hu hb
  exact ho.trans (congrArg some (hr'.unique hr hv' hv hu))

/-- Projection and checked reconstruction retain a valid canonical V1 note exactly. In
    particular, arbitrary metadata tree shapes and discarded legacy fields are not covered. -/
theorem currentNoteFromSemantic?_roundtrip (canonical : Note) (hver : canonical.version = 1)
    (hv : canonical.noteData.ValidTreap (fun entry => .atom entry.1))
    (hu : (noteDataToSemantic canonical.noteData).keys.Nodup)
    (hb : NoteFieldBounds (noteToSemantic canonical)) :
    currentNoteFromSemantic? (noteToSemantic canonical) = some canonical := by
  apply currentNoteFromSemantic?_of_represents canonical (noteToSemantic canonical) _ hv hu hb
  exact ⟨hver, rfl, rfl, rfl, rfl, List.Perm.refl _⟩

/-- Reordering metadata entries preserves the whole checked note, not just the key-tree noun. -/
theorem currentNoteFromSemantic?_metadata_perm (note : V1.Note) (data : V1.NoteData)
    (hu : note.noteData.keys.Nodup) (hb : ∀ entry ∈ note.noteData, entry.key < prime)
    (hp : note.noteData.Perm data) :
    currentNoteFromSemantic? note = currentNoteFromSemantic? { note with noteData := data } := by
  simp only [currentNoteFromSemantic?, noteDataFromSemantic?_eq_of_perm _ _ hu hb hp]

/-- Put current semantic metadata in canonical traversal order through the checked constructor.
    This is an explicit normalization boundary, not a change to V1 transaction processing. -/
def normalizeCurrentNote? (note : V1.Note) : Option V1.Note :=
  (currentNoteFromSemantic? note).map noteToSemantic

/-- Construction gives a canonical fixed point whose reconstructed payload is exactly the
    original constructed note. The semantic list before normalization need not equal it. -/
theorem currentNoteFromSemantic?_fixed_point (note : V1.Note) (hk : note.kind = .witness)
    (hu : note.noteData.keys.Nodup) (hb : NoteFieldBounds note) :
    ∃ canonical, currentNoteFromSemantic? note = some canonical ∧
      CurrentNoteRepresents canonical note ∧
      currentNoteFromSemantic? (noteToSemantic canonical) = some canonical := by
  obtain ⟨canonical, hc, hr, _, hv⟩ := currentNoteFromSemantic?_defined note hk hu hb
  have hp := hr.2.2.2.2.2
  have hu' := (hp.map V1.NoteDataEntry.key).nodup_iff.mpr hu
  exact ⟨canonical, hc, hr,
    currentNoteFromSemantic?_roundtrip canonical hr.1 hv hu' (hr.fieldBounds hb)⟩

theorem normalizeCurrentNote?_idempotent (note : V1.Note) (hk : note.kind = .witness)
    (hu : note.noteData.keys.Nodup) (hb : NoteFieldBounds note) :
    (normalizeCurrentNote? note >>= normalizeCurrentNote?) = normalizeCurrentNote? note := by
  obtain ⟨canonical, hc, _, hr⟩ := currentNoteFromSemantic?_fixed_point note hk hu hb
  simp [normalizeCurrentNote?, hc, hr]

/-- Accepted output reconstruction has an exact canonical projection/reconstruction fixed
    point. This does not equate the original semantic merge order with canonical traversal. -/
theorem process_ok_output_roundtrip (params : V1.Parameters) (hc : SourceHashConfig params)
    (hn : params.nameFirstHash = nameFirstDigest)
    (hs : params.derivedSourceHash = semanticDerivedSourceHash)
    (state next : V1.State) (tx : V1.RawTx) (hwf : state.WellFormed)
    (ha : state.accountedAssets < prime) (hh : state.height < prime)
    (hp : V1.process params state tx = .ok next)
    (output : V1.Output) (ho : output ∈ V1.buildOutputs params state.height tx) :
    ∃ canonical, currentNoteFromSemantic? output.note = some canonical ∧
      CurrentNoteRepresents canonical output.note ∧
      currentNoteFromSemantic? (noteToSemantic canonical) = some canonical := by
  exact currentNoteFromSemantic?_fixed_point output.note
    (V1.buildOutputs_witness params state.height tx output ho)
    (V1.process_ok_output_metadata_keys params state next tx hp output ho)
    (process_ok_output_fields params hc hn hs state next tx hwf ha hh hp output ho)

end NockchainTx.Tip5Tx
