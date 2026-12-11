/-
Field-domain preservation for V1 outputs and semantic ledger fields. Height and total
accounted assets remain explicit reachability premises. Canonical V0-only fields and
cross-state canonical identity are outside this invariant.
-/
import NockchainTx.LedgerNoteHashBinding
import NockchainTx.Invariants

namespace NockchainTx.Tip5Tx
open Nock Tip5

/-- Exactly the entry bounds needed by recursive metadata hashing, without a tree shape. -/
def NoteDataFieldBounds (data : V1.NoteData) : Prop :=
  ∀ entry ∈ data, entry.key < prime ∧ V1.NoteData.nounIsBased prime entry.value = true

/-- Bounds on fields retained by the semantic note projection. This does not cover omitted
    legacy fields or assert a canonical version tag. -/
def NoteFieldBounds (note : V1.Note) : Prop :=
  note.originPage < prime ∧ note.name.lockRoot.based prime = true ∧
    note.name.sourceHash.based prime = true ∧ NoteDataFieldBounds note.noteData ∧
    note.assets < prime

instance (data : V1.NoteData) : Decidable (NoteDataFieldBounds data) := by
  unfold NoteDataFieldBounds
  infer_instance

instance (note : V1.Note) : Decidable (NoteFieldBounds note) := by
  unfold NoteFieldBounds
  infer_instance

/-- An inductive invariant for V1 transaction steps at a fixed page. Establishing it at
    initialization or after page/coinbase processing is a separate obligation. -/
def NoteFieldState (state : V1.State) : Prop :=
  state.WellFormed ∧ state.accountedAssets < prime ∧ state.height < prime ∧
    ∀ note ∈ state.ledger, NoteFieldBounds note

instance (state : V1.State) : Decidable (NoteFieldState state) := by
  unfold NoteFieldState V1.State.WellFormed V1.Ledger.WellFormed
  infer_instance

theorem noteDataFieldBounds_of_isBased {data : V1.NoteData}
    (h : data.isBased prime = true) : NoteDataFieldBounds data := by
  simp only [V1.NoteData.isBased, Bool.and_eq_true, decide_eq_true_eq] at h
  intro entry he
  have hb := List.all_eq_true.mp h.2 entry he
  simp only [Bool.and_eq_true, decide_eq_true_eq, V1.NoteData.basedNoun_eq] at hb
  exact ⟨hb.1, hb.2.1⟩

theorem noteDataFieldBounds_aggregate (seeds : List V1.Seed)
    (h : ∀ seed ∈ seeds, NoteDataFieldBounds seed.noteData) :
    NoteDataFieldBounds (V1.aggregateSeedNoteData seeds) := by
  intro entry he
  obtain ⟨seed, hs, he⟩ := BridgeWithdrawal.mem_aggregate he
  exact h seed hs entry he

/-- Field validity does not depend on metadata treap shape or traversal order. -/
theorem noteDataHashable_based_of_fields (data : Canonical.V1.NoteData)
    (h : NoteDataFieldBounds (Canonical.V1.noteDataToSemantic data)) :
    (noteDataHashable data).based = true := by
  have hz := nounHashInputBased_atom (value := 0) prime_pos
  induction data with
  | empty => exact hz
  | node entry left right ihl ihr =>
    have hm : ∀ e ∈ Canonical.V1.noteDataToSemantic (.node entry left right),
        e.key < prime ∧ V1.NoteData.nounIsBased prime e.value = true := h
    simp only [Canonical.V1.noteDataToSemantic, Canonical.V1.ZTree.tap_node,
      Canonical.V1.ZTree.tapAcc_eq_tap_append, List.map_append, List.map_cons,
      List.mem_append, List.mem_cons] at hm
    have he := hm ⟨entry.1, entry.2⟩ (Or.inr (Or.inl rfl))
    have hl := ihl (fun e he => hm e (Or.inr (Or.inr he)))
    have hr := ihr (fun e he => hm e (Or.inl he))
    rcases entry with ⟨key, value⟩
    simp only [noteDataHashable, Hashable.tuple, Hashable.based, hl, hr,
      nounHashInputBased_atom he.1, Hashable.ofNoun_based value he.2, Bool.and_self]

theorem currentNoteHashDomain_of_fields (note : Canonical.V1.Note)
    (hv : note.version = 1) (h : NoteFieldBounds (Canonical.V1.noteToSemantic note)) :
    mixedNoteHashDomain (.witness note) = true := by
  obtain ⟨ho, hn, hs, hd, ha⟩ := h
  have hz := nounHashInputBased_atom (value := 0) prime_pos
  have hone := nounHashInputBased_atom (value := 1) (by unfold prime; omega)
  have hdata := noteDataHashable_based_of_fields note.noteData hd
  have horigin := nounHashInputBased_atom ho
  have hassets := nounHashInputBased_atom ha
  simp only [Canonical.V1.noteToSemantic] at hn hs horigin hassets
  simp only [mixedNoteHashDomain, mixedNoteBindingTree, currentNoteBindingTree,
    nameHashable, Hashable.tuple, Hashable.based, hv, hn, hs, hdata, horigin,
    hassets, hz, hone, BEq.rfl, Bool.and_self]

private theorem checkedHash_based {tree : Hashable} {digest : V1.Digest}
    (h : tree.hash? = some digest) : digest.based prime = true := by
  unfold Hashable.hash? at h
  split at h
  · cases h
    exact tree.hash_based (by assumption)
  · cases h

private theorem checkedSourceHash_based {seeds : List V1.Seed} {digest : V1.Digest}
    (h : semanticDerivedSourceHash? seeds = some digest) : digest.based prime = true := by
  rw [semanticDerivedSourceHash?_eq_bind] at h
  cases hs : seedSetDigest? seeds with
  | none => simp [hs] at h
  | some source =>
    simp only [hs, Option.bind_some] at h
    exact checkedHash_based h

private theorem assets_le_total {ledger : V1.Ledger} {note : V1.Note}
    (h : note ∈ ledger) : note.assets ≤ ledger.totalAssets := by
  induction ledger with
  | nil => cases h
  | cons head tail ih =>
    simp only [V1.Ledger.totalAssets, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

/-- Acceptance supplies metadata bounds. Conservation supplies the aggregate asset bound,
    while the page bound and initial accounted-assets bound remain explicit. -/
theorem process_ok_output_fields (params : V1.Parameters) (hc : SourceHashConfig params)
    (hn : params.nameFirstHash = nameFirstDigest)
    (hs : params.derivedSourceHash = semanticDerivedSourceHash)
    (state next : V1.State) (tx : V1.RawTx) (hwf : state.WellFormed)
    (ha : state.accountedAssets < prime) (hh : state.height < prime)
    (hp : V1.process params state tx = .ok next)
    (output : V1.Output) (ho : output ∈ V1.buildOutputs params state.height tx) :
    NoteFieldBounds output.note := by
  obtain ⟨horigin, hname, hsource⟩ := V1.buildOutputs_per_root_derivation params state.height tx output ho
  obtain ⟨_, hdata⟩ := V1.buildOutputs_per_root_aggregates params state.height tx output ho
  obtain ⟨digest, hdigest⟩ := process_ok_sourceHash_defined params hc state next tx hp output.rawLockRoot
  refine ⟨by simpa [horigin] using hh, ?_, ?_, ?_, ?_⟩
  · rw [hname, hn]
    exact hashTenDigest_based _ _
  · rw [hsource, hs, semanticDerivedSourceHash, hdigest]
    exact checkedSourceHash_based hdigest
  · rw [hdata]
    apply noteDataFieldBounds_aggregate
    intro seed hseed
    have hb := (V1.process_ok_seed_hashing_bounds params state next tx hp
      (List.mem_filter.mp hseed).1).1
    rw [hc.1] at hb
    simp only [V1.Seed.based, Bool.and_eq_true] at hb
    exact noteDataFieldBounds_of_isBased hb.1.1.2
  · have hmem := V1.process_ok_output_present params state next tx output ho hp
    have hle := assets_le_total (List.mem_of_find?_eq_some hmem)
    have heq := V1.process_ok_preserves_accountedAssets params state next tx hwf hp
    have htotal : next.ledger.totalAssets ≤ next.accountedAssets := Nat.le_add_right _ _
    exact lt_of_le_of_lt (hle.trans htotal) (heq ▸ ha)

/-- Any exact canonical V1 representative of a successful output is in the checked hash
    domain. This is independent of the metadata tree shape, and needs no collision premise. -/
theorem process_ok_output_hashDomain (params : V1.Parameters) (hc : SourceHashConfig params)
    (hn : params.nameFirstHash = nameFirstDigest)
    (hs : params.derivedSourceHash = semanticDerivedSourceHash)
    (state next : V1.State) (tx : V1.RawTx) (hwf : state.WellFormed)
    (ha : state.accountedAssets < prime) (hh : state.height < prime)
    (hp : V1.process params state tx = .ok next)
    (output : V1.Output) (ho : output ∈ V1.buildOutputs params state.height tx)
    (canonical : Canonical.V1.Note) (hv : canonical.version = 1)
    (he : Canonical.V1.noteToSemantic canonical = output.note) :
    mixedNoteHashDomain (.witness canonical) = true := by
  apply currentNoteHashDomain_of_fields canonical hv
  rw [he]
  exact process_ok_output_fields params hc hn hs state next tx hwf ha hh hp output ho

private theorem addOutputs_preserves_fields {ledger result : V1.Ledger} {outputs : List V1.Output}
    (h : V1.addOutputs ledger outputs = .ok result)
    (hl : ∀ note ∈ ledger, NoteFieldBounds note)
    (ho : ∀ output ∈ outputs, NoteFieldBounds output.note) :
    ∀ note ∈ result, NoteFieldBounds note := by
  induction outputs generalizing ledger with
  | nil =>
    simp only [V1.addOutputs, Except.ok.injEq] at h
    subst result
    exact hl
  | cons output outputs ih =>
    simp only [V1.addOutputs] at h
    split at h
    · cases h
    · apply ih h
      · intro note hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ho output (by simp)
        · exact hl note hm
      · intro o hm
        exact ho o (List.mem_cons_of_mem _ hm)

private theorem consumeInputs_preserves_fields {ledger result : V1.Ledger} {spends : List V1.Spend}
    (h : V1.consumeInputs ledger spends = .ok result)
    (hl : ∀ note ∈ ledger, NoteFieldBounds note) :
    ∀ note ∈ result, NoteFieldBounds note := by
  induction spends generalizing ledger with
  | nil =>
    simp only [V1.consumeInputs, Except.ok.injEq] at h
    subst result
    exact hl
  | cons spend spends ih =>
    simp only [V1.consumeInputs] at h
    split at h
    · exact ih h (fun note hm => hl note (List.mem_filter.mp hm).1)
    · cases h

/-- Successful V1 processing preserves bounds on every retained semantic note field.
    Legacy-only canonical fields require their own invariant. -/
theorem process_ok_preserves_note_fields (params : V1.Parameters) (hc : SourceHashConfig params)
    (hn : params.nameFirstHash = nameFirstDigest)
    (hs : params.derivedSourceHash = semanticDerivedSourceHash)
    (state next : V1.State) (tx : V1.RawTx) (hwf : state.WellFormed)
    (ha : state.accountedAssets < prime) (hh : state.height < prime)
    (hl : ∀ note ∈ state.ledger, NoteFieldBounds note)
    (hp : V1.process params state tx = .ok next) :
    ∀ note ∈ next.ledger, NoteFieldBounds note := by
  obtain ⟨_, hadd, hconsume, _, _⟩ := V1.process_ok_mutation params hp
  apply consumeInputs_preserves_fields hconsume
  exact addOutputs_preserves_fields hadd hl
    (process_ok_output_fields params hc hn hs state next tx hwf ha hh hp)

/-- All premises needed for the next V1 step are preserved, not just the new output bounds. -/
theorem process_ok_preserves_noteFieldState (params : V1.Parameters) (hc : SourceHashConfig params)
    (hn : params.nameFirstHash = nameFirstDigest)
    (hs : params.derivedSourceHash = semanticDerivedSourceHash)
    (state next : V1.State) (tx : V1.RawTx) (hstate : NoteFieldState state)
    (hp : V1.process params state tx = .ok next) : NoteFieldState next := by
  obtain ⟨hwf, ha, hh, hl⟩ := hstate
  refine ⟨V1.process_ok_preserves_wellFormed params state next tx hwf hp, ?_, ?_,
    process_ok_preserves_note_fields params hc hn hs state next tx hwf ha hh hl hp⟩
  · rw [V1.process_ok_preserves_accountedAssets params state next tx hwf hp]
    exact ha
  · rw [(V1.process_ok_mutation params hp).choose_spec.2.2.1]
    exact hh

end NockchainTx.Tip5Tx
