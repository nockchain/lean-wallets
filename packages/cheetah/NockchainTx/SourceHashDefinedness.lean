/-
Concrete source hashing is defined on the input domain supplied by transaction validation.
This module proves domain preservation; it changes no hashing or validation computation.
-/
import NockchainTx.Tip5Tx

namespace NockchainTx
open Nock V1

namespace Tip5

theorem prime_pos : 0 < prime := by unfold prime; omega

private theorem getD_demont_lt (values : List Nat) (index : Nat) :
    (values.map demont).getD index 0 < prime := by
  induction values generalizing index with
  | nil =>
      simp only [List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_nil, Option.getD_none]
      exact prime_pos
  | cons value values ih =>
      cases index with
      | zero =>
          rw [List.map_cons, List.getD_cons_zero]
          exact Nat.mod_lt _ prime_pos
      | succ index =>
          rw [List.map_cons, List.getD_cons_succ]
          exact ih index

private theorem digestOfLimbs_demont_based (values : List Nat) :
    (digestOfLimbs (values.map demont)).based prime = true := by
  simp only [Digest.based, Digest.limbs, digestOfLimbs, List.all_cons, List.all_nil,
    Bool.and_eq_true, decide_eq_true_eq, and_true]
  exact ⟨getD_demont_lt values 0, getD_demont_lt values 1, getD_demont_lt values 2,
    getD_demont_lt values 3, getD_demont_lt values 4⟩

theorem hashNoun_based (noun : Noun) : (hashNoun noun).based prime = true := by
  unfold hashNoun hashVarlen
  exact digestOfLimbs_demont_based _

theorem hashTenDigest_based (left right : Digest) :
    (hashTenDigest left right).based prime = true := by
  unfold hashTenDigest hashTen
  exact digestOfLimbs_demont_based _

theorem Hashable.hash_based (value : Hashable) (h : value.based = true) :
    value.hash.based prime = true := by
  cases value with
  | leaf noun => exact hashNoun_based noun
  | digest digest => exact h
  | pair left right => exact hashTenDigest_based left.hash right.hash

theorem nounHashInputBased_atom {value : Nat} (h : value < prime) :
    nounHashInputBased (.atom value) = true := by
  have hone : 1 < prime := by unfold prime; omega
  simp [nounHashInputBased, V1.NoteData.nounIsBased, nounLeaves, h, hone]

theorem Hashable.ofNoun_based (noun : Noun)
    (h : V1.NoteData.nounIsBased prime noun = true) : (Hashable.ofNoun noun).based = true := by
  induction noun with
  | atom value => exact nounHashInputBased_atom (by simpa [V1.NoteData.nounIsBased] using h)
  | cell left right ihLeft ihRight =>
      simp only [V1.NoteData.nounIsBased, Bool.and_eq_true] at h
      simpa only [Hashable.ofNoun, Hashable.based, Bool.and_eq_true] using
        And.intro (ihLeft h.1) (ihRight h.2)

end Tip5

namespace Canonical.V1.ZTree

/-- A payload invariant independent of canonical search and heap ordering. -/
def AllValues (P : α → Prop) : ZTree α → Prop
  | .empty => True
  | .node value left right => P value ∧ AllValues P left ∧ AllValues P right

/-- Based comparison keys make insertion total; rotations retain payload invariants and add
    at most one node. No collision-freedom or ordering hypothesis is needed. -/
theorem putSet?_defined (valueNoun : α → Noun) (P : α → Prop)
    (hkeys : ∀ value, P value → Tip5.nounHashInputBased (valueNoun value) = true)
    (tree : ZTree α) (htree : tree.AllValues P) (value : α) (hvalue : P value) :
    ∃ result, tree.putSet? valueNoun value = some result ∧ result ≠ .empty ∧
      result.AllValues P ∧ result.size ≤ tree.size + 1 := by
  induction tree with
  | empty => exact ⟨.node value .empty .empty, rfl, by simp, ⟨hvalue, trivial, trivial⟩, by simp [size]⟩
  | node current left right ihLeft ihRight =>
      rcases htree with ⟨hcurrent, hleft, hright⟩
      by_cases heq : valueNoun value = valueNoun current
      · exact ⟨.node current left right, by simp [putSet?, heq], by simp,
          ⟨hcurrent, hleft, hright⟩, Nat.le_succ _⟩
      · obtain ⟨gor, hgor⟩ : ∃ b, Tip5.gorTip? (valueNoun value) (valueNoun current) = some b := by
          simp [Tip5.gorTip?, Tip5.hashNoun?, hkeys value hvalue, hkeys current hcurrent]
        cases gor with
        | false =>
            obtain ⟨next, hnext, hnonempty, hp, hs⟩ := ihRight hright
            cases next with
            | empty => exact False.elim (hnonempty rfl)
            | node child childLeft childRight =>
                obtain ⟨mor, hmor⟩ : ∃ b,
                    Tip5.morTip? (valueNoun current) (valueNoun child) = some b := by
                  simp [Tip5.morTip?, Tip5.hashNoun?, hkeys current hcurrent, hkeys child hp.1]
                cases mor
                · refine ⟨.node child (.node current left childLeft) childRight, by simp [putSet?, heq, hgor, hnext, hmor],
                    by simp, ⟨hp.1, ⟨hcurrent, hleft, hp.2.1⟩, hp.2.2⟩, ?_⟩
                  simp only [size] at hs ⊢
                  omega
                · exact ⟨.node current left (.node child childLeft childRight), by simp [putSet?, heq, hgor, hnext, hmor],
                    by simp, ⟨hcurrent, hleft, hp⟩, by simp only [size] at hs ⊢; omega⟩
        | true =>
            obtain ⟨next, hnext, hnonempty, hp, hs⟩ := ihLeft hleft
            cases next with
            | empty => exact False.elim (hnonempty rfl)
            | node child childLeft childRight =>
                obtain ⟨mor, hmor⟩ : ∃ b,
                    Tip5.morTip? (valueNoun current) (valueNoun child) = some b := by
                  simp [Tip5.morTip?, Tip5.hashNoun?, hkeys current hcurrent, hkeys child hp.1]
                cases mor
                · refine ⟨.node child childLeft (.node current childRight right), by simp [putSet?, heq, hgor, hnext, hmor],
                    by simp, ⟨hp.1, hp.2.1, hcurrent, hp.2.2, hright⟩, ?_⟩
                  simp only [size] at hs ⊢
                  omega
                · exact ⟨.node current (.node child childLeft childRight) right, by simp [putSet?, heq, hgor, hnext, hmor],
                    by simp, ⟨hcurrent, hp, hright⟩, by simp only [size] at hs ⊢; omega⟩

theorem gasSet?_defined (valueNoun : α → Noun) (P : α → Prop)
    (hkeys : ∀ value, P value → Tip5.nounHashInputBased (valueNoun value) = true)
    (tree : ZTree α) (htree : tree.AllValues P) (values : List α)
    (hvalues : ∀ value ∈ values, P value) :
    ∃ result, tree.gasSet? valueNoun values = some result ∧
      result.AllValues P ∧ result.size ≤ tree.size + values.length := by
  induction values generalizing tree with
  | nil => exact ⟨tree, rfl, htree, by simp⟩
  | cons value values ih =>
      obtain ⟨next, hnext, _, hp, hs⟩ := putSet?_defined valueNoun P hkeys tree htree value
        (hvalues value (by simp))
      obtain ⟨result, hr, hall, hsize⟩ := ih next hp (fun v hv => hvalues v (by simp [hv]))
      exact ⟨result, by simp [gasSet?, hnext, hr], hall, by simp only [List.length_cons]; omega⟩

end Canonical.V1.ZTree

namespace V1

private theorem NoteData.mem_keys_put (data : NoteData) (entry : NoteDataEntry) (key : Nat) :
    key ∈ (data.put entry).keys ↔ key = entry.key ∨ key ∈ data.keys := by
  simp only [NoteData.keys, NoteData.put, List.map_cons, List.mem_cons, List.mem_map,
    List.mem_filter, bne_iff_ne]
  constructor
  · rintro (h | ⟨e, ⟨hm, _⟩, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, hm, he⟩
  · rintro (h | ⟨e, hm, he⟩)
    · exact Or.inl h
    · by_cases hc : e.key = entry.key
      · exact Or.inl (he.symm.trans hc)
      · exact Or.inr ⟨e, ⟨hm, hc⟩, he⟩

private theorem NoteData.mem_keys_merge (left right : NoteData) (key : Nat) :
    key ∈ (left.merge right).keys ↔ key ∈ left.keys ∨ key ∈ right.keys := by
  induction right generalizing left with
  | nil => simp [NoteData.merge, NoteData.keys]
  | cons entry rest ih =>
      change key ∈ ((left.put entry).merge rest).keys ↔ _
      rw [ih, NoteData.mem_keys_put]
      simp only [NoteData.keys, List.map_cons, List.mem_cons]
      tauto

private theorem keys_aggregate (seeds : List Seed) (seed : Seed) (hseed : seed ∈ seeds) :
    seed.noteData.keys ⊆ (aggregateSeedNoteData seeds).keys := by
  have fold (rest : List Seed) (data : NoteData) (key : Nat) :
      key ∈ (rest.foldl (fun data next => data.merge next.noteData) data).keys ↔
        key ∈ data.keys ∨ ∃ s ∈ rest, key ∈ s.noteData.keys := by
    induction rest generalizing data with
    | nil => simp
    | cons first rest ih =>
        simp only [List.foldl_cons, ih, NoteData.mem_keys_merge, List.mem_cons]
        aesop
  cases seeds with
  | nil => simp at hseed
  | cons first rest =>
      intro key hkey
      rw [aggregateSeedNoteData, fold]
      rcases List.mem_cons.mp hseed with rfl | hrest
      · exact Or.inl hkey
      · exact Or.inr ⟨seed, hrest, hkey⟩

private theorem NoteData.length_le_wordCount (data : NoteData) :
    data.length ≤ data.wordCount := by
  induction data with
  | nil => simp [NoteData.wordCount]
  | cons entry rest ih => rw [NoteData.wordCount_cons, List.length_cons]; omega

theorem process_ok_hashing_bounds (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next) :
    tx.based params.fieldModulus = true ∧
      mergedNoteDataWithinLimit params state.height tx = true := by
  cases hs : validateStructure params tx with
  | error reason => simp [process, hs] at hprocess
  | ok u =>
      cases u
      refine ⟨(validateStructure_ok_iff params tx).mp hs |>.1, ?_⟩
      cases hlimit : mergedNoteDataWithinLimit params state.height tx with
      | true => rfl
      | false =>
          have hc : validateContext params state tx = .error .noteDataExceedsMaxSize := by
            rw [validateContext, hlimit]
            rfl
          simp only [process, hs, hc] at hprocess
          split at hprocess <;> contradiction

theorem process_ok_seed_hashing_bounds (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next) {seed : Seed} (hseed : seed ∈ tx.allSeeds) :
    seed.based params.fieldModulus = true ∧ seed.noteData.length ≤ params.maxNoteDataSize := by
  obtain ⟨hbased, hlimit⟩ := process_ok_hashing_bounds params state next tx hprocess
  obtain ⟨spend, hspend, hmem⟩ := List.mem_flatMap.mp hseed
  simp only [RawTx.based, Bool.and_eq_true] at hbased
  have hspendBased := List.all_eq_true.mp hbased.2 spend hspend
  have hb : seed.based params.fieldModulus = true := by
    simp only [Spend.based, Bool.and_eq_true, decide_eq_true_eq] at hspendBased
    exact List.all_eq_true.mp hspendBased.2 seed hmem
  refine ⟨hb, ?_⟩
  have hnodup : seed.noteData.keys.Nodup := by
    have hb' := hb
    simp only [Seed.based, NoteData.isBased, Bool.and_eq_true, decide_eq_true_eq] at hb'
    exact hb'.1.1.2.1
  obtain ⟨output, houtput, hin⟩ : ∃ output ∈ buildOutputs params state.height tx,
      seed ∈ output.seeds := by
    exact List.mem_flatMap.mp
      ((buildOutputs_seed_contributions_perm params state.height tx).mem_iff.mpr hseed)
  have hkeys : seed.noteData.keys ⊆ output.note.noteData.keys := by
    rw [(buildOutputs_aggregates params state.height tx output houtput).2]
    exact keys_aggregate output.seeds seed hin
  have hl := (List.subperm_of_subset hnodup hkeys).length_le
  have hout := List.all_eq_true.mp hlimit output houtput
  have hw := NoteData.length_le_wordCount output.note.noteData
  simp only [NoteData.keys, List.length_map] at hl
  exact hl.trans (hw.trans (of_decide_eq_true hout))

end V1

namespace Tip5Tx
open Tip5 Canonical.V1

/-- Configuration bounds needed by the checked concrete hash, independently of any transaction.
    The source's 2,048-word metadata limit is far below this comparator-input bound. -/
def SourceHashConfig (params : V1.Parameters) : Prop :=
  params.fieldModulus = prime ∧
    params.maxNoteDataSize * (V1.NoteData.maxNounLogicalNodes + 2) + 13 < prime

private def EntryBounds (entry : Nat × Noun) : Prop :=
  entry.1 < prime ∧ V1.NoteData.nounIsBased prime entry.2 = true ∧
    entry.2.leaves ≤ V1.NoteData.maxNounLogicalNodes

private theorem noteDataFromSemantic?_defined (data : V1.NoteData)
    (hdata : data.isBased prime = true) :
    ∃ canonical, noteDataFromSemantic? data = some canonical ∧
      canonical.AllValues EntryBounds ∧ canonical.size ≤ data.length := by
  simp only [V1.NoteData.isBased, Bool.and_eq_true, decide_eq_true_eq] at hdata
  have hentries : ∀ entry ∈ data.map (fun e => (e.key, e.value)), EntryBounds entry := by
    intro entry hentry
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hentry
    have hb := List.all_eq_true.mp hdata.2 e he
    simp only [V1.NoteData.basedNoun_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
    have hs := Noun.size_add_one e.value
    exact ⟨hb.1, hb.2.1, by change e.value.leaves ≤ V1.NoteData.maxNounLogicalNodes; omega⟩
  obtain ⟨canonical, hc, hp, hs⟩ := ZTree.gasSet?_defined
    (fun e : Nat × Noun => .atom e.1) EntryBounds
    (fun _ h => nounHashInputBased_atom h.1) .empty trivial _ hentries
  exact ⟨canonical, by simp [noteDataFromSemantic?, hdata.1, hc], hp,
    by simpa [ZTree.size] using hs⟩

private theorem noteData_bounds (data : NoteData) (hdata : data.AllValues EntryBounds) :
    V1.NoteData.nounIsBased prime (noteDataNoun data) = true ∧
    (noteDataNoun data).leaves ≤ data.size * (V1.NoteData.maxNounLogicalNodes + 2) + 1 ∧
    (noteDataHashable data).based = true := by
  induction data with
  | empty =>
      exact ⟨by simpa [noteDataNoun, ZTree.toNoun, V1.NoteData.nounIsBased] using prime_pos,
        by simp [noteDataNoun, ZTree.toNoun, Noun.leaves, ZTree.size],
        nounHashInputBased_atom prime_pos⟩
  | node entry left right ihLeft ihRight =>
      obtain ⟨he, hl, hr⟩ := hdata
      obtain ⟨hlb, hls, hlh⟩ := ihLeft hl
      obtain ⟨hrb, hrs, hrh⟩ := ihRight hr
      refine ⟨?_, ?_, ?_⟩
      · simpa only [noteDataNoun, ZTree.toNoun, V1.NoteData.nounIsBased, Bool.and_eq_true,
          decide_eq_true_eq] using And.intro (And.intro he.1 he.2.1) (And.intro hlb hrb)
      · have hs := he.2.2
        simp only [noteDataNoun, ZTree.toNoun, Noun.leaves, ZTree.size] at hls hrs ⊢
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      · have hk := nounHashInputBased_atom he.1
        have hv := Hashable.ofNoun_based entry.2 he.2.1
        simp only [noteDataHashable, Hashable.tuple, Hashable.based, hk, hv, hlh, hrh,
          Bool.true_and]

private structure SeedBounds (limit : Nat) (seed : Seed) : Prop where
  normalized : seed.outputSource = none
  root : seed.lockRoot.based prime = true
  data : seed.noteData.AllValues EntryBounds
  size : seed.noteData.size ≤ limit
  gift : seed.gift < prime
  parent : seed.parentHash.based prime = true

private theorem seedFromSemantic?_defined (limit : Nat) (seed : V1.Seed)
    (hb : seed.based prime = true) (hs : seed.noteData.length ≤ limit)
    (hn : seed.outputSource = none) :
    ∃ canonical, seedFromSemantic? seed = some canonical ∧ SeedBounds limit canonical := by
  simp only [V1.Seed.based, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨data, hd, hp, hsize⟩ := noteDataFromSemantic?_defined seed.noteData hb.1.1.2
  exact ⟨⟨seed.outputSource, seed.lockRoot, data, seed.gift, seed.parentHash⟩,
    by simp [seedFromSemantic?, hd],
    ⟨hn, hb.1.1.1.2, hp, hsize.trans hs, hb.1.2, hb.2⟩⟩

private theorem digestNoun_based (digest : Digest) (h : digest.based prime = true) :
    V1.NoteData.nounIsBased prime (digestNoun digest) = true := by
  simpa only [Digest.based, Digest.limbs, List.all_cons, List.all_nil,
    digestNoun, V1.NoteData.nounIsBased, Bool.and_eq_true, and_true] using h

private theorem seed_comparator_based (limit : Nat)
    (hlimit : limit * (V1.NoteData.maxNounLogicalNodes + 2) + 13 < prime)
    (seed : Seed) (h : SeedBounds limit seed) :
    nounHashInputBased (seedNoun seed) = true := by
  obtain ⟨hdata, hsize, _⟩ := noteData_bounds seed.noteData h.data
  have hroot := digestNoun_based seed.lockRoot h.root
  have hparent := digestNoun_based seed.parentHash h.parent
  have hb : V1.NoteData.nounIsBased prime (seedNoun seed) = true := by
    simp only [seedNoun, h.normalized, optionalSourceNoun, V1.NoteData.nounIsBased,
      hroot, hparent, hdata, prime_pos, h.gift, decide_true, Bool.true_and]
  have hn : (seedNoun seed).leaves < prime := by
    have hs := Nat.mul_le_mul_right (V1.NoteData.maxNounLogicalNodes + 2) h.size
    simp only [seedNoun, h.normalized, optionalSourceNoun, digestNoun, Noun.leaves]
    omega
  simp only [nounHashInputBased, hb, nounLeaves_length, hn, decide_true, Bool.true_and]

private theorem seedHashable?_defined (limit : Nat) (seed : Seed) (h : SeedBounds limit seed) :
    ∃ hashable, seedHashable? seed = some hashable ∧ hashable.based = true := by
  have hd := (noteData_bounds seed.noteData h.data).2.2
  refine ⟨.tuple [.digest seed.lockRoot, .digest (noteDataHashable seed.noteData).hash,
      .leaf (.atom seed.gift), .digest seed.parentHash], ?_, ?_⟩
  · simp [seedHashable?, Hashable.hash?, hd]
  · simp only [Hashable.tuple, Hashable.based, h.root, h.parent,
      Hashable.hash_based _ hd, nounHashInputBased_atom h.gift, Bool.true_and]

private theorem seedsHashable?_defined (limit : Nat) (seeds : Seeds)
    (h : seeds.AllValues (SeedBounds limit)) :
    ∃ hashable, seedsHashable? seeds = some hashable ∧ hashable.based = true := by
  induction seeds with
  | empty => exact ⟨.leaf (.atom 0), rfl, nounHashInputBased_atom prime_pos⟩
  | node seed left right ihLeft ihRight =>
      obtain ⟨seedH, hs, hsb⟩ := seedHashable?_defined limit seed h.1
      obtain ⟨leftH, hl, hlb⟩ := ihLeft h.2.1
      obtain ⟨rightH, hr, hrb⟩ := ihRight h.2.2
      exact ⟨.tuple [seedH, leftH, rightH], by simp [seedsHashable?, hs, hl, hr],
        by simp [Hashable.tuple, Hashable.based, hsb, hlb, hrb]⟩

private theorem derivedSourceHash?_defined (limit : Nat)
    (hlimit : limit * (V1.NoteData.maxNounLogicalNodes + 2) + 13 < prime)
    (seeds : List Seed) (h : ∀ seed ∈ seeds, SeedBounds limit seed) :
    ∃ digest, derivedSourceHash? seeds = some digest := by
  have hnorm : ∀ seed ∈ seeds.map Canonical.V1.Seed.normalized, SeedBounds limit seed := by
    intro seed hseed
    obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hseed
    have hb := h original ho
    exact ⟨rfl, hb.root, hb.data, hb.size, hb.gift, hb.parent⟩
  obtain ⟨tree, ht, hp, _⟩ := ZTree.gasSet?_defined seedNoun (SeedBounds limit)
    (seed_comparator_based limit hlimit) .empty trivial _ hnorm
  obtain ⟨hashable, hh, hb⟩ := seedsHashable?_defined limit tree hp
  have hhbased := Hashable.hash_based _ hb
  have hone := nounHashInputBased_atom (value := 1) (by unfold prime; omega)
  have hzero := nounHashInputBased_atom prime_pos
  simp [derivedSourceHash?, canonicalNormalizedSeeds?, ht, hh, Hashable.hash?, hb,
    derivedSourceNameDigest?, sourceNameDigest?, sourceHashable, Hashable.tuple,
    Hashable.based, hhbased, hone, hzero]

/-- Bounded normalized semantic seeds always cross conversion, canonicalization, and hashing.
    No collision premise is needed for definedness. -/
theorem semanticDerivedSourceHash?_defined (limit : Nat)
    (hlimit : limit * (V1.NoteData.maxNounLogicalNodes + 2) + 13 < prime)
    (seeds : List V1.Seed)
    (h : ∀ seed ∈ seeds, seed.based prime = true ∧ seed.noteData.length ≤ limit ∧
      seed.outputSource = none) :
    ∃ digest, semanticDerivedSourceHash? seeds = some digest := by
  have convert : ∃ canonical, seeds.mapM seedFromSemantic? = some canonical ∧
      ∀ seed ∈ canonical, SeedBounds limit seed := by
    induction seeds with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons seed rest ih =>
        obtain ⟨hb, hs, hn⟩ := h seed (by simp)
        obtain ⟨canonicalSeed, hc, hp⟩ := seedFromSemantic?_defined limit seed hb hs hn
        obtain ⟨canonicalRest, hr, hpr⟩ := ih (fun s hs => h s (by simp [hs]))
        exact ⟨canonicalSeed :: canonicalRest, by simp [List.mapM_cons, hc, hr],
          by intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hp; exact hpr s hs⟩
  obtain ⟨canonical, hc, hp⟩ := convert
  obtain ⟨digest, hd⟩ := derivedSourceHash?_defined limit hlimit canonical hp
  exact ⟨digest, by simp [semanticDerivedSourceHash?, hc, hd]⟩

/-- Acceptance under the concrete source configuration supplies all source-hash domain facts.
    This includes the whole-noun size needed by seed-set ordering, even when metadata values
    were overwritten during merging. -/
theorem process_ok_sourceHash_defined (params : V1.Parameters) (hconfig : SourceHashConfig params)
    (state next : V1.State) (tx : V1.RawTx) (hprocess : V1.process params state tx = .ok next)
    (root : Digest) :
    ∃ digest, semanticDerivedSourceHash?
      ((tx.allSeeds.filter fun seed => seed.lockRoot == root).map V1.Seed.normalized) =
        some digest := by
  apply semanticDerivedSourceHash?_defined params.maxNoteDataSize hconfig.2
  intro seed hseed
  obtain ⟨original, ho, rfl⟩ := List.mem_map.mp hseed
  have hall := (List.mem_filter.mp ho).1
  obtain ⟨hb, hs⟩ := V1.process_ok_seed_hashing_bounds params state next tx hprocess hall
  rw [hconfig.1] at hb
  refine ⟨?_, hs, rfl⟩
  simp only [V1.Seed.based, V1.Seed.normalized, Bool.and_eq_true] at hb ⊢
  exact ⟨⟨⟨⟨trivial, hb.1.1.1.2⟩, hb.1.1.2⟩, hb.1.2⟩, hb.2⟩

end Tip5Tx
end NockchainTx
