/-
Checked V0/V1 note hashing and finite collision reduction. Legacy canonical representatives
retain timelock/source and the public-key tree until hashing; no reconstruction from the
lossy semantic projection or global TIP5 injectivity is assumed.
-/
-- Modified from the original: definitions moved into NockchainTx/MixedNoteHashBindingDefs.lean, which this file imports (`private` dropped on helper defs the proof module also uses).
import NockchainTx.MixedNoteHashBindingDefs
import NockchainTx.NoteHashBinding

namespace NockchainTx.Tip5Tx
open Nock Tip5

theorem legacyPubkeysBindingTree_hash {keys : ZSet Canonical.V1.SchnorrPubkey} {tree : Hashable}
    (h : legacyPubkeysHashable? keys = some tree) :
    (legacyPubkeysBindingTree keys).hash = tree.hash := by
  induction keys generalizing tree with
  | empty => simp [legacyPubkeysHashable?] at h; subst tree; rfl
  | node key left right ihl ihr =>
    cases hk : hashNoun? key.noun with
    | none => simp [legacyPubkeysHashable?, hk] at h
    | some digest =>
      cases hl : legacyPubkeysHashable? left with
      | none => simp [legacyPubkeysHashable?, hk, hl] at h
      | some lt =>
        cases hr : legacyPubkeysHashable? right with
        | none => simp [legacyPubkeysHashable?, hk, hl, hr] at h
        | some rt =>
          simp [legacyPubkeysHashable?, hk, hl, hr] at h
          subst tree
          have hkey := Hashable.hash?_eq_some (value := .leaf key.noun) hk
          simpa only [legacyPubkeysBindingTree, tuple_three, hash_pair, hash_leaf, hash_digest,
            ihl hl, ihr hr] using congrArg (fun d => hashTenDigest d (hashTenDigest lt.hash rt.hash)) hkey

theorem legacyLockBindingTree_hash {lock : LegacyLock} {tree : Hashable}
    (h : legacyLockHashable? lock = some tree) : (legacyLockBindingTree lock).hash = tree.hash := by
  cases hk : legacyPubkeysHashable? lock.pubkeys with
  | none => simp [legacyLockHashable?, hk] at h
  | some keys =>
    simp [legacyLockHashable?, hk] at h
    subst tree
    simp only [legacyLockBindingTree, hash_pair, legacyPubkeysBindingTree_hash hk]

theorem legacyNoteBindingTree_hash {note : LegacyNote} {digest : V1.Digest}
    (h : legacyNoteDigest? note = some digest) : (legacyNoteBindingTree note).hash = digest := by
  cases ht : (legacyTimelockHashable note.timelock).hash? with
  | none => simp [legacyNoteDigest?, legacyNoteHashable?, ht] at h
  | some timelock =>
    cases hn : (nameHashable note.name).hash? with
    | none => simp [legacyNoteDigest?, legacyNoteHashable?, ht, hn] at h
    | some name =>
      cases hl : legacyLockHashable? note.lock with
      | none => simp [legacyNoteDigest?, legacyNoteHashable?, ht, hn, hl] at h
      | some lock =>
        cases hd : lock.hash? with
        | none => simp [legacyNoteDigest?, legacyNoteHashable?, ht, hn, hl, hd] at h
        | some lockDigest =>
          cases hs : (sourceHashable note.source).hash? with
          | none => simp [legacyNoteDigest?, legacyNoteHashable?, ht, hn, hl, hd, hs] at h
          | some source =>
            simp [legacyNoteDigest?, legacyNoteHashable?, ht, hn, hl, hd, hs] at h
            have he := Hashable.hash?_eq_some h
            simpa only [legacyNoteBindingTree, tuple_three, tuple_four, hash_pair, hash_leaf,
              hash_digest, legacyLockBindingTree_hash hl, Hashable.hash?_eq_some ht,
              Hashable.hash?_eq_some hn, Hashable.hash?_eq_some hd,
              Hashable.hash?_eq_some hs, Canonical.V1.LegacyNote.version] using he

theorem legacyPubkeysBindingTree_injective (first second : ZSet Canonical.V1.SchnorrPubkey)
    (hcf : NoCollisionBetween (legacyPubkeysBindingTree first) (legacyPubkeysBindingTree second))
    (he : (legacyPubkeysBindingTree first).hash = (legacyPubkeysBindingTree second).hash) :
    first = second := by
  induction first generalizing second with
  | empty =>
    cases second with
    | empty => rfl
    | node key left right => exact (hcf.leaf_ne_pair he).elim
  | node key left right ihl ihr =>
    cases second with
    | empty => exact (hcf.symm.leaf_ne_pair he.symm).elim
    | node key' left' right' =>
      obtain ⟨hk, hchildren⟩ := hcf.pair_injective he
      obtain ⟨hl, hr⟩ := hcf.right.pair_injective hchildren
      have hn := congrArg Canonical.V1.schnorrPubkey? (hcf.left.leaf_injective hk)
      have hkey : key = key' := by
        simpa only [Canonical.V1.schnorrPubkey_noun_roundtrip, Option.some.injEq] using hn
      rw [hkey, ihl left' hcf.right.left hl, ihr right' hcf.right.right hr]

theorem legacyLockBindingTree_injective (first second : LegacyLock)
    (hcf : NoCollisionBetween (legacyLockBindingTree first) (legacyLockBindingTree second))
    (he : (legacyLockBindingTree first).hash = (legacyLockBindingTree second).hash) :
    first = second := by
  obtain ⟨ht, hk⟩ := hcf.pair_injective he
  have hthreshold := Noun.atom.inj (hcf.left.leaf_injective ht)
  have hkeys := legacyPubkeysBindingTree_injective _ _ hcf.right hk
  exact congrArg₂ Canonical.V1.LegacyLock.mk hthreshold hkeys

/-- Legacy projected-note binding includes the retained lock. The omitted timelock/source
    still affect the checked digest; equality of their original representations is not needed. -/
theorem legacyNoteDigest?_binding {first second : LegacyNote} {digest : V1.Digest}
    (hf : legacyNoteDigest? first = some digest) (hs : legacyNoteDigest? second = some digest)
    (hcf : NoCollisionBetween (legacyNoteBindingTree first) (legacyNoteBindingTree second)) :
    Canonical.V1.legacyNoteToSemantic first = Canonical.V1.legacyNoteToSemantic second := by
  have he := (legacyNoteBindingTree_hash hf).trans (legacyNoteBindingTree_hash hs).symm
  obtain ⟨hhead, htail⟩ := hcf.pair_injective he
  have horigin := (hcf.left.right.pair_injective (hcf.left.pair_injective hhead).2).1
  have ho := Noun.atom.inj (hcf.left.right.left.leaf_injective horigin)
  obtain ⟨hname, hrest⟩ := hcf.right.pair_injective htail
  obtain ⟨hlock, hlast⟩ := hcf.right.right.pair_injective hrest
  have hassets := (hcf.right.right.right.pair_injective hlast).2
  have ha := Noun.atom.inj (hcf.right.right.right.right.leaf_injective hassets)
  have hl := legacyLockBindingTree_injective _ _ hcf.right.right.left hlock
  obtain ⟨hfirst, hsecond⟩ := hcf.right.left.pair_injective hname
  have hsecond := (hcf.right.left.right.pair_injective hsecond).1
  have hn : first.name = second.name := congrArg₂ V1.Name.mk hfirst hsecond
  simp only [Canonical.V1.legacyNoteToSemantic, ho, ha, hl, hn]

theorem mixedNoteBindingTree_hash {note : Canonical.V1.VersionedNote} {digest : V1.Digest}
    (h : mixedNoteDigest? note = some digest) : (mixedNoteBindingTree note).hash = digest := by
  cases note with
  | legacy note => exact legacyNoteBindingTree_hash h
  | witness note => exact currentNoteBindingTree_hash h

private theorem legacyPubkeysHashable?_defined_of_based (keys : ZSet Canonical.V1.SchnorrPubkey)
    (hb : (legacyPubkeysBindingTree keys).based = true) :
    ∃ tree, legacyPubkeysHashable? keys = some tree ∧ tree.based = true := by
  induction keys with
  | empty => exact ⟨.leaf (.atom 0), rfl, hb⟩
  | node key left right ihl ihr =>
    have h : nounHashInputBased key.noun = true ∧
        (legacyPubkeysBindingTree left).based = true ∧
        (legacyPubkeysBindingTree right).based = true := by
      simpa [legacyPubkeysBindingTree, Hashable.tuple, Hashable.based] using hb
    obtain ⟨lt, hl, hbl⟩ := ihl h.2.1
    obtain ⟨rt, hr, hbr⟩ := ihr h.2.2
    refine ⟨.tuple [.digest (hashNoun key.noun), lt, rt], ?_, ?_⟩
    · simp [legacyPubkeysHashable?, hashNoun?, h.1, hl, hr]
    · simp [Hashable.tuple, Hashable.based, hashNoun_based, hbl, hbr]

private theorem legacyNoteDigest?_defined_of_based (note : LegacyNote)
    (hb : (legacyNoteBindingTree note).based = true) : ∃ digest, legacyNoteDigest? note = some digest := by
  have h : (nounHashInputBased (.atom 0) = true ∧
      nounHashInputBased (.atom note.originPage) = true ∧
      (legacyTimelockHashable note.timelock).based = true) ∧
      (nameHashable note.name).based = true ∧
      (nounHashInputBased (.atom note.lock.threshold) = true ∧
        (legacyPubkeysBindingTree note.lock.pubkeys).based = true) ∧
      (sourceHashable note.source).based = true ∧
      nounHashInputBased (.atom note.assets) = true := by
    simpa only [legacyNoteBindingTree, legacyLockBindingTree, Hashable.tuple, Hashable.based,
      Bool.and_eq_true] using hb
  obtain ⟨keys, hk, hkeys⟩ := legacyPubkeysHashable?_defined_of_based note.lock.pubkeys h.2.2.1.2
  have hlock : (Hashable.pair (.leaf (.atom note.lock.threshold)) keys).based = true := by
    simp [Hashable.based, h.2.2.1.1, hkeys]
  let lock := Hashable.pair (.leaf (.atom note.lock.threshold)) keys
  have hld : (legacyLockHashable? note.lock >>= Hashable.hash?) = some lock.hash := by
    simp [legacyLockHashable?, hk, Hashable.hash?, hlock, lock]
  let tree := Hashable.pair
    (.tuple [.leaf (.atom 0), .leaf (.atom note.originPage), .digest (legacyTimelockHashable note.timelock).hash])
    (.tuple [.digest (nameHashable note.name).hash, .digest lock.hash,
      .digest (sourceHashable note.source).hash, .leaf (.atom note.assets)])
  have ht : legacyNoteHashable? note = some tree := by
    simp [legacyNoteHashable?, hld, Hashable.hash?, h.1.2.2, h.2.1, h.2.2.2.1,
      Canonical.V1.LegacyNote.version, tree]
  have hlb : lock.hash.based prime = true := Hashable.hash_based lock hlock
  have hb : tree.based = true := by
    simp only [tree, Hashable.based, Hashable.tuple, h.1.1, h.1.2.1, h.2.2.2.2,
      Hashable.hash_based _ h.1.2.2, Hashable.hash_based _ h.2.1,
      hlb, Hashable.hash_based _ h.2.2.2.1, Bool.and_self]
  exact ⟨tree.hash, by simp [legacyNoteDigest?, ht, Hashable.hash?, hb]⟩

/-- The structural hash-domain check supplies definedness without requiring successful hash
    outputs as premises. Ledger reachability/preservation of this invariant is separate. -/
theorem mixedNoteDigest?_defined_of_domain {note : Canonical.V1.VersionedNote}
    (h : mixedNoteHashDomain note = true) : ∃ digest, mixedNoteDigest? note = some digest := by
  cases note with
  | legacy note =>
    exact legacyNoteDigest?_defined_of_based note (by simpa [mixedNoteHashDomain, mixedNoteBindingTree] using h)
  | witness note =>
    have h : (currentNoteBindingTree note).based = true ∧ note.version = 1 := by
      simpa only [mixedNoteHashDomain, mixedNoteBindingTree, Bool.and_eq_true, beq_iff_eq] using h
    obtain ⟨hb, hv⟩ := h
    have hb : nounHashInputBased (.atom 1) = true ∧
        nounHashInputBased (.atom note.originPage) = true ∧
        (nameHashable note.name).based = true ∧ (noteDataHashable note.noteData).based = true ∧
        nounHashInputBased (.atom note.assets) = true := by
      simpa only [currentNoteBindingTree, Hashable.tuple, Hashable.based, Bool.and_eq_true] using hb
    have hn : (nameHashable note.name).hash? = some (nameHashable note.name).hash := by
      simp only [Hashable.hash?, hb.2.2.1, ↓reduceIte]
    have hd : (noteDataHashable note.noteData).hash? = some (noteDataHashable note.noteData).hash := by
      simp only [Hashable.hash?, hb.2.2.2.1, ↓reduceIte]
    let tree := Hashable.tuple [.leaf (.atom 1), .leaf (.atom note.originPage),
      .digest (nameHashable note.name).hash, .digest (noteDataHashable note.noteData).hash,
      .leaf (.atom note.assets)]
    have ht : mixedNoteDigest? (.witness note) = tree.hash? := by
      simp only [mixedNoteDigest?, currentNoteDigest?, hv, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, hn, hd]
      rfl
    have htBased : tree.based = true := by
      simp only [tree, Hashable.tuple, Hashable.based, hb.1, hb.2.1, hb.2.2.2.2,
        Hashable.hash_based _ hb.2.2.1, Hashable.hash_based _ hb.2.2.2.1, Bool.and_self]
    exact ⟨tree.hash, by rw [ht]; simp only [Hashable.hash?, htBased, ↓reduceIte]⟩

/-- The V0 head is a pair, while the V1 head is a leaf. A cross-version equality of note
    hashes therefore exposes a leaf/pair collision in the two actual encodings. -/
theorem mixedNoteDigest?_binding {first second : Canonical.V1.VersionedNote} {digest : V1.Digest}
    (hf : mixedNoteDigest? first = some digest) (hs : mixedNoteDigest? second = some digest)
    (hcf : NoCollisionBetween (mixedNoteBindingTree first) (mixedNoteBindingTree second)) :
    Canonical.V1.versionedNoteToSemantic first = Canonical.V1.versionedNoteToSemantic second := by
  cases first with
  | legacy first =>
    cases second with
    | legacy second => exact legacyNoteDigest?_binding hf hs hcf
    | witness second =>
      have he := (legacyNoteBindingTree_hash hf).trans (currentNoteBindingTree_hash hs).symm
      exact (hcf.left.symm.leaf_ne_pair (hcf.pair_injective he).1.symm).elim
  | witness first =>
    cases second with
    | witness second => exact currentNoteDigest?_binding hf hs hcf
    | legacy second =>
      have he := (currentNoteBindingTree_hash hf).trans (legacyNoteBindingTree_hash hs).symm
      exact (hcf.left.leaf_ne_pair (hcf.pair_injective he).1).elim

/-- Exact computation parity for every V1-only input list, not just the replay corpus. -/
theorem mixedNoteHashes?_witnesses (notes : List Canonical.V1.Note) :
    mixedNoteHashes? (notes.map Canonical.V1.VersionedNote.witness) = currentNoteHashes? notes := by
  unfold mixedNoteHashes? currentNoteHashes?
  rw [NoteHashTable.build?_map]
  rfl

theorem mixedNoteHashes?_agrees {notes : List Canonical.V1.VersionedNote}
    {table : List (V1.Note × V1.Digest)} (ht : mixedNoteHashes? notes = some table)
    {note : Canonical.V1.VersionedNote} (hm : note ∈ notes) :
    ∃ digest, mixedNoteDigest? note = some digest ∧
      mixedNoteHash? table (Canonical.V1.versionedNoteToSemantic note) = some digest :=
  NoteHashTable.build?_agrees Canonical.V1.versionedNoteToSemantic mixedNoteDigest? ht hm

theorem mixedNoteHashes?_covers {notes : List Canonical.V1.VersionedNote}
    {table : List (V1.Note × V1.Digest)} (ht : mixedNoteHashes? notes = some table) :
    mixedNoteHashesCover table (notes.map Canonical.V1.versionedNoteToSemantic) = true :=
  NoteHashTable.build?_covers Canonical.V1.versionedNoteToSemantic mixedNoteDigest? ht

theorem mixedNoteHash?_witness {notes : List Canonical.V1.VersionedNote}
    {table : List (V1.Note × V1.Digest)} (ht : mixedNoteHashes? notes = some table)
    {note : V1.Note} {digest : V1.Digest} (h : mixedNoteHash? table note = some digest) :
    ∃ canonical ∈ notes, Canonical.V1.versionedNoteToSemantic canonical = note ∧
      mixedNoteDigest? canonical = some digest :=
  NoteHashTable.lookup?_witness Canonical.V1.versionedNoteToSemantic mixedNoteDigest? ht h

/-- The primitive-call scope includes only the supplied canonical V0/V1 representatives. -/
def mixedNoteQueries (notes : List Canonical.V1.VersionedNote) : List HashQuery :=
  notes.flatMap fun note => (mixedNoteBindingTree note).queries

private theorem mixedNoteQueries_between {notes : List Canonical.V1.VersionedNote}
    (hcf : NoCollisionOn (mixedNoteQueries notes)) {first second : Canonical.V1.VersionedNote}
    (hf : first ∈ notes) (hs : second ∈ notes) :
    NoCollisionBetween (mixedNoteBindingTree first) (mixedNoteBindingTree second) := by
  have hmem : ∀ q ∈ (mixedNoteBindingTree first).queries ++
      (mixedNoteBindingTree second).queries, q ∈ mixedNoteQueries notes := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_flatMap.mpr ⟨first, hf, hq⟩
    · exact List.mem_flatMap.mpr ⟨second, hs, hq⟩
  intro q hq r hr he
  exact hcf q (hmem q hq) r (hmem r hr) he

/-- Concrete finite binding. Table construction and coverage prevent zero/default values or
    failed checked hashes from satisfying this theorem as if they were real note hashes. -/
theorem mixedNoteHash_binding {notes : List Canonical.V1.VersionedNote}
    {table : List (V1.Note × V1.Digest)} (ht : mixedNoteHashes? notes = some table)
    {scope : List V1.Note} (hcover : mixedNoteHashesCover table scope = true)
    (hcf : NoCollisionOn (mixedNoteQueries notes))
    {first second : V1.Note} (hf : first ∈ scope) (hs : second ∈ scope)
    (he : mixedNoteHash table first = mixedNoteHash table second) : first = second := by
  have hfirst := List.all_eq_true.mp hcover first hf
  have hsecond := List.all_eq_true.mp hcover second hs
  cases hd : mixedNoteHash? table first with
  | none => simp [hd] at hfirst
  | some digest =>
    cases he' : mixedNoteHash? table second with
    | none => simp [he'] at hsecond
    | some other =>
      have heq : digest = other := by simpa [mixedNoteHash, hd, he'] using he
      subst other
      obtain ⟨a, ha, hap, hah⟩ := mixedNoteHash?_witness ht hd
      obtain ⟨b, hb, hbp, hbh⟩ := mixedNoteHash?_witness ht he'
      exact hap.symm.trans ((mixedNoteDigest?_binding hah hbh
        (mixedNoteQueries_between hcf ha hb)).trans hbp)

/-- Instantiate the transaction-local parameter contract with the concrete adapter. -/
theorem mixedNoteHash_collisionFree (params : V1.Parameters) (state : V1.State) (tx : V1.RawTx)
    {notes : List Canonical.V1.VersionedNote} {table : List (V1.Note × V1.Digest)}
    (ht : mixedNoteHashes? notes = some table)
    (hcover : mixedNoteHashesCover table (BridgeCredit.spentNotes state tx) = true)
    (hcf : NoCollisionOn (mixedNoteQueries notes)) :
    BridgeCredit.NoteHashCollisionFree { params with noteHash := mixedNoteHash table } state tx := by
  intro first hf second hs he
  exact mixedNoteHash_binding ht hcover hcf hf hs he

/-- Cross-state pairs require coverage and primitive collision freedom for the union. -/
theorem mixedNoteHash_reassemblyCollisionFree (params : V1.Parameters)
    (signedState : V1.State) (signed : V1.RawTx) (variantState : V1.State) (variant : V1.RawTx)
    {notes : List Canonical.V1.VersionedNote} {table : List (V1.Note × V1.Digest)}
    (ht : mixedNoteHashes? notes = some table)
    (hcover : mixedNoteHashesCover table
      (BridgeCredit.spentNotes signedState signed ++ BridgeCredit.spentNotes variantState variant) = true)
    (hcf : NoCollisionOn (mixedNoteQueries notes)) :
    BridgeWithdrawal.ReassemblyNoteHashCollisionFree
      { params with noteHash := mixedNoteHash table } signedState signed variantState variant := by
  intro first hf second hs he
  exact mixedNoteHash_binding ht hcover hcf hf hs he

/-- Any remaining reassembly note collision is witnessed among actual primitive calls in the
    finite canonical input scope, once construction and coverage have been checked. -/
theorem mixedNoteHash_reassemblyCollision_reduces (params : V1.Parameters)
    (signedState : V1.State) (signed : V1.RawTx) (variantState : V1.State) (variant : V1.RawTx)
    {notes : List Canonical.V1.VersionedNote} {table : List (V1.Note × V1.Digest)}
    (ht : mixedNoteHashes? notes = some table)
    (hcover : mixedNoteHashesCover table
      (BridgeCredit.spentNotes signedState signed ++ BridgeCredit.spentNotes variantState variant) = true)
    (hcollision : BridgeWithdrawal.ReassemblyNoteHashCollision
      { params with noteHash := mixedNoteHash table } signedState signed variantState variant) :
    CollisionOn (mixedNoteQueries notes) := by
  apply (collisionOn_iff_not_noCollisionOn _).mpr
  intro hcf
  exact (BridgeWithdrawal.reassemblyNoteHashCollision_iff_not_collisionFree _ _ _ _ _).mp
    hcollision (mixedNoteHash_reassemblyCollisionFree params signedState signed variantState variant
      ht hcover hcf)

/-- The checked mixed table discharges the old manual `hashesProjection` premise of the
    V0 singleton parent guard for a represented canonical legacy note. -/
theorem mixedNoteHashes?_legacyParentHashesHold (params : V1.Parameters)
    {notes : List Canonical.V1.VersionedNote} {table : List (V1.Note × V1.Digest)}
    (ht : mixedNoteHashes? notes = some table)
    {note : LegacyNote} (hm : Canonical.V1.VersionedNote.legacy note ∈ notes)
    {digest : V1.Digest} (hd : legacyNoteDigest? note = some digest)
    (spend : V1.Spend) (seed : V1.Seed) :
    V1.legacyParentHashesHold { params with noteHash := mixedNoteHash table }
      (Canonical.V1.legacyNoteToSemantic note) { spend with seeds := [seed] } =
        (seed.parentHash == digest) := by
  obtain ⟨actual, ha, hl⟩ := mixedNoteHashes?_agrees ht hm
  have he : actual = digest := Option.some.inj (ha.symm.trans hd)
  subst actual
  change mixedNoteHash? table (Canonical.V1.legacyNoteToSemantic note) = some digest at hl
  exact legacyParentHashesHold_projected_singleton note digest hd
    { params with noteHash := mixedNoteHash table }
    (by simp [mixedNoteHash, hl]) spend seed

end NockchainTx.Tip5Tx

