/-
Checked V1 note construction preserves metadata entries up to permutation. Canonical metadata
traversal need not equal semantic merge order, so exact projection is a separate condition.
-/
import NockchainTx.OutputNoteHashDomain

namespace NockchainTx.Canonical.V1.ZTree

private theorem allValues_mem {P : α → Prop} {tree : ZTree α}
    (h : tree.AllValues P) {value : α} (hm : value ∈ tree.tap) : P value := by
  induction tree with
  | empty => cases hm
  | node root left right ihl ihr =>
    simp only [tap_node, tapAcc_eq_tap_append, List.mem_append, List.mem_cons] at hm
    rcases hm with hm | rfl | hm
    · exact ihr h.2.2 hm
    · exact h.1
    · exact ihl h.2.1 hm

/-- Unique noun keys prevent set insertion from discarding distinct payloads. The resulting
    canonical traversal is a permutation, rather than necessarily the original list order. -/
theorem gasSet?_empty_payloads (key : α → Nock.Noun) (values : List α)
    (hu : (values.map key).Nodup)
    (hb : ∀ value ∈ values, Tip5.nounHashInputBased (key value) = true) :
    ∃ result, gasSet? key .empty values = some result ∧ result.tap.Perm values ∧
      result.ValidTreap key := by
  obtain ⟨result, hr, hp, hs⟩ := gasSet?_defined key (fun v => v ∈ values)
    (fun v hv => hb v hv) .empty trivial values (fun _ h => h)
  have hout : result.tap ⊆ values := fun _ h => allValues_mem hp h
  have hin : values ⊆ result.tap := by
    intro value hv
    have hk := (gasSet?_empty_hasKey key values (key value) result hr).mpr
      (List.mem_map.mpr ⟨value, hv, rfl⟩)
    obtain ⟨other, hm, he⟩ := List.mem_map.mp ((hasKey_iff_mem_tap_map key _ result).mp hk)
    have heq := List.inj_on_of_nodup_map hu (hout hm) hv he
    simpa only [heq] using hm
  have hsub := List.subperm_of_subset (List.Nodup.of_map key hu) hin
  have hlen : result.tap.length ≤ values.length := by simpa only [tap_length, size, Nat.zero_add] using hs
  exact ⟨result, hr, (hsub.perm_of_length_le hlen).symm, gasSet?_empty_validTreap key values result hr⟩

end NockchainTx.Canonical.V1.ZTree

namespace NockchainTx.V1

/-- Right-biased replacement preserves unique metadata keys. -/
theorem NoteData.keys_put_nodup (data : NoteData) (entry : NoteDataEntry)
    (h : data.keys.Nodup) : (data.put entry).keys.Nodup := by
  simp only [NoteData.put, NoteData.keys, List.map_cons, List.nodup_cons]
  constructor
  · intro hm
    obtain ⟨other, ho, he⟩ := List.mem_map.mp hm
    have hn := (List.mem_filter.mp ho).2
    simp [he] at hn
  · exact h.sublist (List.filter_sublist.map NoteDataEntry.key)

theorem NoteData.keys_merge_nodup (left right : NoteData) (h : left.keys.Nodup) :
    (left.merge right).keys.Nodup := by
  induction right generalizing left with
  | nil => exact h
  | cons entry rest ih => exact ih _ (left.keys_put_nodup entry h)

theorem aggregateSeedNoteData_keys_nodup (seeds : List Seed)
    (h : ∀ seed ∈ seeds, seed.noteData.keys.Nodup) :
    (aggregateSeedNoteData seeds).keys.Nodup := by
  have fold (rest : List Seed) (data : NoteData) (hd : data.keys.Nodup) :
      (rest.foldl (fun current seed => current.merge seed.noteData) data).keys.Nodup := by
    induction rest generalizing data with
    | nil => exact hd
    | cons seed rest ih => exact ih _ (data.keys_merge_nodup seed.noteData hd)
  cases seeds with
  | nil => simp [aggregateSeedNoteData, NoteData.keys]
  | cons seed seeds => exact fold seeds seed.noteData (h seed (by simp))

/-- Accepted seed metadata has unique keys, and output merging preserves this invariant. -/
theorem process_ok_output_metadata_keys (params : Parameters) (state next : State) (tx : RawTx)
    (hp : process params state tx = .ok next)
    (output : Output) (ho : output ∈ buildOutputs params state.height tx) :
    output.note.noteData.keys.Nodup := by
  rw [(buildOutputs_per_root_aggregates params state.height tx output ho).2]
  apply aggregateSeedNoteData_keys_nodup
  intro seed he
  have hb := (process_ok_seed_hashing_bounds params state next tx hp (List.mem_filter.mp he).1).1
  simp only [Seed.based, NoteData.isBased, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact hb.1.1.2.1

end NockchainTx.V1

namespace NockchainTx.Tip5Tx
open Nock Tip5 Canonical.V1

/-- Metadata reconstruction keeps every key/value pair and admits the canonical key order.
    Only keys are hashed by the tree comparators; value field bounds are a separate hash domain. -/
theorem noteDataFromSemantic?_defined_perm (data : V1.NoteData)
    (hu : data.keys.Nodup) (hb : ∀ entry ∈ data, entry.key < prime) :
    ∃ tree, noteDataFromSemantic? data = some tree ∧
      (noteDataToSemantic tree).Perm data ∧
      tree.ValidTreap (fun entry => .atom entry.1) := by
  let entries := data.map fun entry => (entry.key, entry.value)
  have hunique : (entries.map fun entry => Noun.atom entry.1).Nodup := by
    simpa only [entries, List.map_map, Function.comp_def, V1.NoteData.keys] using
      hu.map (fun _ _ h => Noun.atom.inj h)
  have hbounded : ∀ entry ∈ entries, nounHashInputBased (.atom entry.1) = true := by
    intro entry he
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp he
    exact nounHashInputBased_atom (hb original ho)
  obtain ⟨tree, ht, hp, hv⟩ := ZTree.gasSet?_empty_payloads
    (fun entry : Nat × Noun => .atom entry.1) entries hunique hbounded
  refine ⟨tree, by simp only [noteDataFromSemantic?, hu, ↓reduceIte]; exact ht, ?_, hv⟩
  have hm := hp.map (fun entry : Nat × Noun => (⟨entry.1, entry.2⟩ : V1.NoteDataEntry))
  have heta : (fun x : V1.NoteDataEntry => (⟨x.key, x.value⟩ : V1.NoteDataEntry)) = id := by
    funext x; cases x; rfl
  simpa only [noteDataToSemantic, entries, List.map_map, Function.comp_def, heta,
    List.map_id] using hm

/-- Checked current-note constructor. It preserves scalar fields, canonicalizes metadata, and
    rejects legacy semantic notes and values outside the checked note-hash domain. -/
def currentNoteFromSemantic? (note : V1.Note) : Option Note := do
  if note.kind != .witness then none else do
    let data ← noteDataFromSemantic? note.noteData
    let canonical : Note :=
      { version := 1
        originPage := note.originPage
        name := note.name
        noteData := data
        assets := note.assets }
    if mixedNoteHashDomain (.witness canonical) then some canonical else none

/-- Scalar equality and entry permutation express the construction boundary without silently
    replacing exact semantic note equality in existing transaction or hash-table theorems. -/
def CurrentNoteRepresents (canonical : Note) (semantic : V1.Note) : Prop :=
  canonical.version = 1 ∧ semantic.kind = .witness ∧
    canonical.originPage = semantic.originPage ∧ canonical.name = semantic.name ∧
    canonical.assets = semantic.assets ∧ (noteDataToSemantic canonical.noteData).Perm semantic.noteData

theorem currentNoteFromSemantic?_defined (note : V1.Note) (hk : note.kind = .witness)
    (hu : note.noteData.keys.Nodup) (hb : NoteFieldBounds note) :
    ∃ canonical, currentNoteFromSemantic? note = some canonical ∧
      CurrentNoteRepresents canonical note ∧ mixedNoteHashDomain (.witness canonical) = true ∧
      canonical.noteData.ValidTreap (fun entry => .atom entry.1) := by
  obtain ⟨ho, hn, hs, hd, ha⟩ := hb
  obtain ⟨tree, ht, hp, hv⟩ := noteDataFromSemantic?_defined_perm note.noteData hu
    (fun entry he => (hd entry he).1)
  let canonical : Note :=
    { version := 1
      originPage := note.originPage
      name := note.name
      noteData := tree
      assets := note.assets }
  have hfields : NoteFieldBounds (noteToSemantic canonical) :=
    ⟨ho, hn, hs, fun entry he => hd entry (hp.mem_iff.mp he), ha⟩
  have hdom := currentNoteHashDomain_of_fields canonical rfl hfields
  refine ⟨canonical, ?_, ⟨rfl, hk, rfl, rfl, rfl, hp⟩, hdom, hv⟩
  simp only [currentNoteFromSemantic?, hk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ht]
  change (if mixedNoteHashDomain (.witness canonical) then some canonical else none) = some canonical
  rw [if_pos hdom]

/-- Exact projection requires exactly the additional metadata traversal-order equality. -/
theorem CurrentNoteRepresents.exact_iff {canonical : Note} {semantic : V1.Note}
    (h : CurrentNoteRepresents canonical semantic) :
    noteToSemantic canonical = semantic ↔ noteDataToSemantic canonical.noteData = semantic.noteData := by
  obtain ⟨_, hk, ho, hn, ha, _⟩ := h
  constructor
  · intro he
    exact congrArg V1.Note.noteData he
  · intro hd
    cases semantic
    simp_all [noteToSemantic]

/-- Every accepted output has a checked canonical current-note representative under the
    explicit source-hash configuration and ledger/page field bounds. Metadata correspondence
    is a permutation; exact projection additionally requires the traversal equality above. -/
theorem process_ok_output_constructible (params : V1.Parameters) (hc : SourceHashConfig params)
    (hn : params.nameFirstHash = nameFirstDigest)
    (hs : params.derivedSourceHash = semanticDerivedSourceHash)
    (state next : V1.State) (tx : V1.RawTx) (hwf : state.WellFormed)
    (ha : state.accountedAssets < prime) (hh : state.height < prime)
    (hp : V1.process params state tx = .ok next)
    (output : V1.Output) (ho : output ∈ V1.buildOutputs params state.height tx) :
    ∃ canonical, currentNoteFromSemantic? output.note = some canonical ∧
      CurrentNoteRepresents canonical output.note ∧
      mixedNoteHashDomain (.witness canonical) = true ∧
      canonical.noteData.ValidTreap (fun entry => .atom entry.1) := by
  exact currentNoteFromSemantic?_defined output.note
    (V1.buildOutputs_witness params state.height tx output ho)
    (V1.process_ok_output_metadata_keys params state next tx hp output ho)
    (process_ok_output_fields params hc hn hs state next tx hwf ha hh hp output ho)

end NockchainTx.Tip5Tx
