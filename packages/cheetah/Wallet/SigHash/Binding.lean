/-
  Wallet/SigHash/Binding.lean — spend binding, kernel half for `%1` spends: the explicit sponge-collision extractor.

  `extract s1 s2` runs the generic extractor `ext Call.run` (Extract.lean) on the two spends' sig-hash trees.
  `extract_sound`: if both spends' `sig-hash:spend-1` digests are defined and equal while `(seeds, fee)` differ,
  then `extract s1 s2 = some (x, y)` with `x ≠ y` two CANONICAL sponge inputs (`hashTen` on 10 limbs `< p`, or
  `hashVarlen` on limbs `< p`) with EQUAL sponge outputs, each a call actually made by the sig-hash computation.
  Seeds include, per seed, `outputSource` (incl. coinbase flag), lock root, note data, gift and parent hash, and
  the z-tree shape.  The witness is NOT in the encoding.

  Note data: the reference `seedSignatureHashable?` hashes the note-data tree first and embeds it as `.digest n`.  We
  re-expand that slot to the note-data tree itself (`seedTree`); this changes no hash (`.digest t.hash` and `t` hash
  alike) and makes the trees `Aligned` (digest nodes only at the lock-root, parent-hash and source-hash slots),
  so a difference in note data is traced into the note-data tree's own sponge calls rather than stopping at an
  embedded digest.
-/
import NockchainTx.Tip5Tx
import Wallet.SigHash.Extract
set_option autoImplicit false

namespace Wallet.SigHash
open NockchainTx NockchainTx.Tip5

theorem ofNoun_inj : ∀ {a b : Nock.Noun}, Hashable.ofNoun a = Hashable.ofNoun b → a = b
  | .atom x, .atom y, h => by simpa [Hashable.ofNoun] using h
  | .atom x, .cell l r, h => by simp [Hashable.ofNoun] at h
  | .cell l r, .atom x, h => by simp [Hashable.ofNoun] at h
  | .cell l r, .cell l' r', h => by
      simp only [Hashable.ofNoun, Hashable.pair.injEq] at h
      rw [ofNoun_inj h.1, ofNoun_inj h.2]

theorem noteDataHashable_inj :
    ∀ (a b : Canonical.V1.NoteData), Tip5Tx.noteDataHashable a = Tip5Tx.noteDataHashable b → a = b
  | .empty, .empty, _ => rfl
  | .empty, .node _ _ _, h => by simp [Tip5Tx.noteDataHashable, Hashable.tuple] at h
  | .node _ _ _, .empty, h => by simp [Tip5Tx.noteDataHashable, Hashable.tuple] at h
  | .node (k, v) l r, .node (k', v') l' r', h => by
      simp only [Tip5Tx.noteDataHashable, Hashable.tuple, Hashable.pair.injEq,
        Hashable.leaf.injEq, Nock.Noun.atom.injEq] at h
      obtain ⟨⟨hk, hv⟩, hl, hr⟩ := h
      rw [hk, ofNoun_inj hv, noteDataHashable_inj l l' hl, noteDataHashable_inj r r' hr]

theorem optionalSource_inj {a b : Option V1.Source}
    (h : Tip5Tx.optionalSourceHashable a = Tip5Tx.optionalSourceHashable b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some s => simp [Tip5Tx.optionalSourceHashable] at h
  | some s =>
    cases b with
    | none => simp [Tip5Tx.optionalSourceHashable] at h
    | some t =>
      obtain ⟨sh, sc⟩ := s
      obtain ⟨th, tc⟩ := t
      cases sc <;> cases tc <;>
        simp_all [Tip5Tx.optionalSourceHashable, Tip5Tx.sourceHashable]


/-! ### The sig-hash tree with note data expanded -/

/-- One seed's signing tuple, note data expanded (the reference: `.digest (noteDataHashable nd).hash`). -/
def seedTree (s : Canonical.V1.Seed) : Hashable :=
  .tuple [Tip5Tx.optionalSourceHashable s.outputSource, .digest s.lockRoot,
    Tip5Tx.noteDataHashable s.noteData, .leaf (.atom s.gift), .digest s.parentHash]

def seedsTree : Canonical.V1.Seeds → Hashable
  | .empty => .leaf (.atom 0)
  | .node s l r => .tuple [seedTree s, seedsTree l, seedsTree r]

/-- The `sig-hash:spend-1` tree: `[seeds fee]`. -/
def spendTree (sp : Canonical.V1.Spend1) : Hashable :=
  .pair (seedsTree sp.seeds) (.leaf (.atom sp.fee))

theorem hash?_spec {h : Hashable} {d : V1.Digest} (e : h.hash? = some d) : h.based = true ∧ h.hash = d := by
  unfold Hashable.hash? at e
  split at e
  · cases e; exact ⟨‹_›, rfl⟩
  · cases e

theorem seedSig_spec {s : Canonical.V1.Seed} {h : Hashable} (e : Tip5Tx.seedSignatureHashable? s = some h) :
    h.hash = (seedTree s).hash ∧ h.based = (seedTree s).based := by
  unfold Tip5Tx.seedSignatureHashable? at e
  cases en : (Tip5Tx.noteDataHashable s.noteData).hash? with
  | none => simp [en] at e
  | some n =>
    rw [en] at e
    have e' := Option.some.inj e
    subst e'
    obtain ⟨hb, rfl⟩ := hash?_spec en
    have hb' := hashable_hash_based _ hb
    constructor
    · simp [seedTree, Hashable.tuple, Tip5.Hashable.hash]
    · simp [seedTree, Hashable.tuple, Hashable.based, hb, hb']

theorem seedsSig_spec : ∀ (t : Canonical.V1.Seeds) (h : Hashable),
    Tip5Tx.seedsSignatureHashable? t = some h → h.hash = (seedsTree t).hash ∧ h.based = (seedsTree t).based
  | .empty, h, e => by
      simp only [Tip5Tx.seedsSignatureHashable?, Option.some.injEq] at e
      subst e
      exact ⟨rfl, rfl⟩
  | .node s l r, h, e => by
      cases hs : Tip5Tx.seedSignatureHashable? s with
      | none => simp [Tip5Tx.seedsSignatureHashable?, hs] at e
      | some x =>
      cases hl : Tip5Tx.seedsSignatureHashable? l with
      | none => simp [Tip5Tx.seedsSignatureHashable?, hs, hl] at e
      | some y =>
      cases hr : Tip5Tx.seedsSignatureHashable? r with
      | none => simp [Tip5Tx.seedsSignatureHashable?, hs, hl, hr] at e
      | some z =>
      simp only [Tip5Tx.seedsSignatureHashable?, hs, hl, hr] at e
      have e' := Option.some.inj e
      subst e'
      obtain ⟨a1, a2⟩ := seedSig_spec hs
      obtain ⟨b1, b2⟩ := seedsSig_spec l y hl
      obtain ⟨c1, c2⟩ := seedsSig_spec r z hr
      constructor
      · simp [seedsTree, Hashable.tuple, Tip5.Hashable.hash, a1, b1, c1]
      · simp [seedsTree, Hashable.tuple, Hashable.based, a2, b2, c2]

/-- The reference's `spend1SignatureDigest?`, when defined, is the hash of the based tree `spendTree`. -/
theorem spend_spec {sp : Canonical.V1.Spend1} {d : V1.Digest}
    (e : Tip5Tx.spend1SignatureDigest? sp = some d) : (spendTree sp).based = true ∧ (spendTree sp).hash = d := by
  unfold Tip5Tx.spend1SignatureDigest? at e
  cases es : Tip5Tx.seedsSignatureHashable? sp.seeds with
  | none => simp [es] at e
  | some a =>
    rw [es] at e
    obtain ⟨hb, rfl⟩ := hash?_spec e
    obtain ⟨s1, s2⟩ := seedsSig_spec _ _ es
    simp only [Hashable.based, Bool.and_eq_true] at hb
    refine ⟨?_, ?_⟩
    · simp only [spendTree, Hashable.based, Bool.and_eq_true]
      exact ⟨s2 ▸ hb.1, hb.2⟩
    · simp [spendTree, Tip5.Hashable.hash, s1]

/-! ### Injectivity and alignment of the expanded tree -/

theorem seedTree_inj {s1 s2 : Canonical.V1.Seed} (h : seedTree s1 = seedTree s2) : s1 = s2 := by
  simp only [seedTree, Hashable.tuple, Hashable.pair.injEq, Hashable.digest.injEq, Hashable.leaf.injEq,
    Nock.Noun.atom.injEq] at h
  obtain ⟨ho, hl, hn, hg, hp⟩ := h
  have ho' := optionalSource_inj ho
  have hn' := noteDataHashable_inj _ _ hn
  cases s1; cases s2
  simp only at ho' hl hn' hg hp
  rw [ho', hl, hn', hg, hp]

theorem seedsTree_inj : ∀ t1 t2 : Canonical.V1.Seeds, seedsTree t1 = seedsTree t2 → t1 = t2
  | .empty, .empty, _ => rfl
  | .empty, .node _ _ _, h => by simp [seedsTree, Hashable.tuple] at h
  | .node _ _ _, .empty, h => by simp [seedsTree, Hashable.tuple] at h
  | .node s l r, .node s' l' r', h => by
      simp only [seedsTree, Hashable.tuple, Hashable.pair.injEq] at h
      obtain ⟨a, b, c⟩ := h
      rw [seedTree_inj a, seedsTree_inj l l' b, seedsTree_inj r r' c]

theorem spendTree_inj {sp1 sp2 : Canonical.V1.Spend1} (h : spendTree sp1 = spendTree sp2) :
    (sp1.seeds, sp1.fee) = (sp2.seeds, sp2.fee) := by
  simp only [spendTree, Hashable.pair.injEq, Hashable.leaf.injEq, Nock.Noun.atom.injEq] at h
  rw [seedsTree_inj _ _ h.1, h.2]

/-- A tree with no `.digest` node. -/
def NoDigest : Hashable → Prop
  | .leaf _ => True
  | .digest _ => False
  | .pair l r => NoDigest l ∧ NoDigest r

theorem aligned_of_noDigest : ∀ a b : Hashable, NoDigest a → NoDigest b → Aligned a b
  | .pair l r, .pair l' r', ha, hb => ⟨aligned_of_noDigest l l' ha.1 hb.1, aligned_of_noDigest r r' ha.2 hb.2⟩
  | .leaf _, .leaf _, _, _ => trivial
  | .leaf _, .pair _ _, _, _ => trivial
  | .pair _ _, .leaf _, _, _ => trivial
  | .digest _, _, ha, _ => ha.elim
  | .leaf _, .digest _, _, hb => hb.elim
  | .pair _ _, .digest _, _, hb => hb.elim

theorem ofNoun_noDigest : ∀ n : Nock.Noun, NoDigest (Hashable.ofNoun n)
  | .atom _ => trivial
  | .cell l r => ⟨ofNoun_noDigest l, ofNoun_noDigest r⟩

theorem noteData_noDigest : ∀ nd : Canonical.V1.NoteData, NoDigest (Tip5Tx.noteDataHashable nd)
  | .empty => trivial
  | .node (_, v) l r => ⟨⟨trivial, ofNoun_noDigest v⟩, noteData_noDigest l, noteData_noDigest r⟩

theorem aligned_optSrc (a b : Option V1.Source) :
    Aligned (Tip5Tx.optionalSourceHashable a) (Tip5Tx.optionalSourceHashable b) := by
  cases a <;> cases b <;> exact (by
    simp [Tip5Tx.optionalSourceHashable, Tip5Tx.sourceHashable, Aligned])

theorem aligned_seedTree (s1 s2 : Canonical.V1.Seed) : Aligned (seedTree s1) (seedTree s2) := by
  simp only [seedTree, Hashable.tuple, Aligned]
  exact ⟨aligned_optSrc _ _, trivial,
    aligned_of_noDigest _ _ (noteData_noDigest _) (noteData_noDigest _), trivial, trivial⟩

theorem aligned_seedsTree : ∀ t1 t2 : Canonical.V1.Seeds, Aligned (seedsTree t1) (seedsTree t2)
  | .empty, .empty => trivial
  | .empty, .node _ _ _ => trivial
  | .node _ _ _, .empty => trivial
  | .node s l r, .node s' l' r' =>
      ⟨aligned_seedTree s s', aligned_seedsTree l l', aligned_seedsTree r r'⟩

/-! ### The spend-level extractor -/

/-- **The extractor** (computable): run `ext` at the deployed sponge on the two sig-hash trees. -/
def extract (sp1 sp2 : Canonical.V1.Spend1) : Option (Call × Call) :=
  ext Call.run (spendTree sp1) (spendTree sp2)

/-- **spend binding, kernel half.**  Two `%1` spends with equal `sig-hash:spend-1` digests and different
`(seeds, fee)` yield, by the explicit function `extract`, two DISTINCT CANONICAL sponge inputs with EQUAL TIP5
sponge outputs, each a call made while computing its own spend's sig-hash. -/
theorem extract_sound (sp1 sp2 : Canonical.V1.Spend1) (d : V1.Digest)
    (h1 : Tip5Tx.spend1SignatureDigest? sp1 = some d) (h2 : Tip5Tx.spend1SignatureDigest? sp2 = some d)
    (hne : (sp1.seeds, sp1.fee) ≠ (sp2.seeds, sp2.fee)) :
    ∃ x y, extract sp1 sp2 = some (x, y) ∧ x ≠ y ∧ x.Canonical ∧ y.Canonical ∧ x.run = y.run ∧
      x ∈ calls Call.run (spendTree sp1) ∧ y ∈ calls Call.run (spendTree sp2) := by
  obtain ⟨b1, e1⟩ := spend_spec h1
  obtain ⟨b2, e2⟩ := spend_spec h2
  have heq : hashWith Call.run (spendTree sp1) = hashWith Call.run (spendTree sp2) := by
    rw [hashWith_run, hashWith_run, e1, e2]
  have hal : Aligned (spendTree sp1) (spendTree sp2) := by
    simp only [spendTree, Aligned]
    exact ⟨aligned_seedsTree _ _, trivial⟩
  obtain ⟨x, y, hx, hxy, hH, mx, my⟩ := ext_sound Call.run _ _ hal heq (fun e => hne (spendTree_inj e))
  exact ⟨x, y, hx, hxy, calls_canonical _ b1 x mx, calls_canonical _ b2 y my, hH, mx, my⟩

/-! ### Sanity: the extractor is quiet on equal spends; the hypotheses' digests are defined for real spends -/

theorem extract_self (sp : Canonical.V1.Spend1) : extract sp sp = none := ext_self _ _

/-- The sig-hash digest is defined (hash? succeeds) for a spend with no seeds and any fee `< p`; so
`h1`, `h2` of `extract_sound` are satisfiable separately, and spends with fees `0` and `1` differ in
`(seeds, fee)`.  (Their digests being EQUAL would itself be a TIP5 collision; `extract_sound` says which.) -/
theorem spend1SignatureDigest_empty_isSome (w : Canonical.V1.Witness) (fee : Nat) (hf : fee < prime) :
    (Tip5Tx.spend1SignatureDigest? ⟨w, .empty, fee⟩).isSome = true := by
  have hb : (Hashable.pair (.leaf (.atom 0)) (.leaf (.atom fee))).based = true := by
    simp [Hashable.based, nounHashInputBased, V1.NoteData.nounIsBased, nounLeaves, hf, one_lt_prime,
      lt_trans Nat.zero_lt_one one_lt_prime]
  show (Hashable.pair (.leaf (.atom 0)) (.leaf (.atom fee))).hash?.isSome = true
  unfold Hashable.hash?
  simp [hb]

end Wallet.SigHash
