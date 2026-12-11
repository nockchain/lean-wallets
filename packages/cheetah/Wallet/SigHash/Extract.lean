/-
  Wallet/SigHash/Extract.lean — spend binding, kernel half: an explicit SPONGE-collision extractor for the tree hash.

  SPIKE (what this file does and why it is not the refuted statement).
  * The refuted predicate `∃ a b : Hashable, a ≠ b ∧ a.hash = b.hash` is true for a trivial reason: `.digest v`
    hashes to `v` with no sponge call, so `.leaf (.atom 0)` and `.digest (hashNoun (.atom 0))` "collide".
  * Here the tree hash is factored through the two sponge primitives.  A sponge call is `Call.ten x`
    (`hash-ten-cell`, `x` = ten base-field limbs, the two child digests) or `Call.varlen x` (`hash-noun-varlen`,
    `x` = `[#leaves, leaves…, dyck…]`).  `hashWith H` is the tree hash over an arbitrary primitive `H : Call → Digest`;
    `hashWith Call.run = Hashable.hash` (`hashWith_run`, by `rfl` per node), so nothing about the reference hash is assumed.
  * `ext H a b : Option (Call × Call)` walks two trees top-down and returns the first pair of sponge calls with
    DIFFERENT inputs and EQUAL outputs.  `ext_sound`: if `a`, `b` are `Aligned` (no `.digest` node faces a non-digest
    node), hash equal and differ, then `ext` returns `some (x, y)` with `x ≠ y`, `H x = H y`, and `x` (resp. `y`) is
    a call actually made while hashing `a` (resp. `b`).  Where two `.digest` nodes face each other, equal hashes
    mean equal values, so no pair is needed; the misaligned case (digest vs. computed node) is exactly the
    trivial pair of the refuted statement and is EXCLUDED by `Aligned`, which the sig-hash trees satisfy
    (`Binding.lean`: the seed tree has `.digest` at fixed tuple slots; note data, which the reference hashes separately and
    embeds as `.digest`, is re-expanded into its own digest-free tree, which hashes the same).
  * `calls_canonical`: every call made while hashing a `based` tree is canonical: a `ten` call has exactly 10
    limbs `< p`; a `varlen` call has all entries `< p`.  So the extracted pair is a collision of the sponge on
    distinct canonical inputs (the two may be of different kinds: `ten` vs `varlen`, i.e. a collision of the sum
    oracle `Call → Digest`).
  * Sponge calls per sig-hash: one `varlen` per leaf (fee, gift, coinbase flag, `0` tags, empty-tree `0`,
    note-data keys and atoms) and one `ten` per pair node; for a spend with `k` seeds and note data of total
    size `m` this is O(k + m) calls.
-/
import Wallet.SigHash.Sign
set_option autoImplicit false

namespace Wallet.SigHash
open NockchainTx NockchainTx.Tip5

/-- One call of a TIP5 sponge primitive, by its raw input. -/
inductive Call where
  | ten (input : List Nat)
  | varlen (input : List Nat)
deriving DecidableEq, Repr

namespace Call

/-- The deployed sponge (the reference transcription), output read as a 5-limb digest. -/
def run : Call → V1.Digest
  | ten x => digestOfLimbs (hashTen x)
  | varlen x => digestOfLimbs (hashVarlen x)

/-- The consensus input domain of each primitive (`hashTen?` / `hashVarlen?`). -/
def Canonical : Call → Prop
  | ten x => x.length = 10 ∧ ∀ a ∈ x, a < prime
  | varlen x => ∀ a ∈ x, a < prime

end Call

/-- Sponge input of `hash-noun-varlen`. -/
def nounInput (n : Nock.Noun) : List Nat := (nounLeaves n).length :: (nounLeaves n ++ nounDyck n)

/-- Sponge input of `hash-ten-cell` on two digests. -/
def pairInput (a b : V1.Digest) : List Nat := a.limbs ++ b.limbs

/-- The hashable tree hash over an arbitrary sponge primitive `H`. -/
def hashWith (H : Call → V1.Digest) : Hashable → V1.Digest
  | .leaf n => H (.varlen (nounInput n))
  | .digest v => v
  | .pair l r => H (.ten (pairInput (hashWith H l) (hashWith H r)))

/-- The reference's `Hashable.hash` is `hashWith` at the deployed sponge. -/
theorem hashWith_run : ∀ h : Hashable, hashWith Call.run h = h.hash
  | .leaf _ => rfl
  | .digest _ => rfl
  | .pair l r => by
      simp only [hashWith, hashWith_run l, hashWith_run r]
      rfl

/-- The sponge calls made while hashing a tree (bottom-up, left to right). -/
def calls (H : Call → V1.Digest) : Hashable → List Call
  | .leaf n => [.varlen (nounInput n)]
  | .digest _ => []
  | .pair l r => calls H l ++ calls H r ++ [.ten (pairInput (hashWith H l) (hashWith H r))]

/-- No `.digest` node faces a non-digest node at the same position of the two trees. -/
def Aligned : Hashable → Hashable → Prop
  | .pair l r, .pair l' r' => Aligned l l' ∧ Aligned r r'
  | .digest _, .digest _ => True
  | .digest _, _ => False
  | _, .digest _ => False
  | _, _ => True

/-- The extractor: the first pair of sponge calls with different inputs, top-down. -/
def ext (H : Call → V1.Digest) : Hashable → Hashable → Option (Call × Call)
  | .pair l r, .pair l' r' =>
      if hashWith H l = hashWith H l' ∧ hashWith H r = hashWith H r' then
        (ext H l l').orElse fun _ => ext H r r'
      else some (.ten (pairInput (hashWith H l) (hashWith H r)),
                 .ten (pairInput (hashWith H l') (hashWith H r')))
  | .leaf n, .leaf n' => if n = n' then none else some (.varlen (nounInput n), .varlen (nounInput n'))
  | .leaf n, .pair l' r' => some (.varlen (nounInput n), .ten (pairInput (hashWith H l') (hashWith H r')))
  | .pair l r, .leaf n' => some (.ten (pairInput (hashWith H l) (hashWith H r)), .varlen (nounInput n'))
  | _, _ => none

/-! ### Injectivity of the sponge inputs -/

theorem limbs_inj {a b : V1.Digest} (h : a.limbs = b.limbs) : a = b := by
  cases a; cases b
  simp only [V1.Digest.limbs, List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem pairInput_inj {a b a' b' : V1.Digest} (h : pairInput a b = pairInput a' b') : a = a' ∧ b = b' := by
  obtain ⟨h1, h2⟩ := List.append_inj h rfl
  exact ⟨limbs_inj h1, limbs_inj h2⟩

/-- The (leaves, Dyck word) encoding is uniquely decodable, even followed by a tail not starting with `0`. -/
theorem noun_enc_inj : ∀ (n m : Nock.Noun) (d d' lv lv' : List Nat),
    d.head? ≠ some 0 → d'.head? ≠ some 0 →
    nounDyck n ++ d = nounDyck m ++ d' → nounLeaves n ++ lv = nounLeaves m ++ lv' →
    n = m ∧ d = d' ∧ lv = lv'
  | .atom x, .atom y, d, d', lv, lv', _, _, hd, hl => by
      simp only [nounDyck, nounLeaves, List.nil_append, List.singleton_append, List.cons.injEq] at hd hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨rfl, hd, rfl⟩
  | .atom x, .cell l r, d, d', lv, lv', h0, _, hd, _ => by
      simp only [nounDyck, List.nil_append, List.cons_append] at hd
      subst hd; simp at h0
  | .cell l r, .atom x, d, d', lv, lv', _, h0', hd, _ => by
      simp only [nounDyck, List.nil_append, List.cons_append] at hd
      subst hd; simp at h0'
  | .cell l r, .cell l' r', d, d', lv, lv', h0, h0', hd, hl => by
      simp only [nounDyck, nounLeaves, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and] at hd hl
      obtain ⟨rfl, h2, h3⟩ := noun_enc_inj l l' _ _ _ _ (by simp) (by simp) hd hl
      simp only [List.cons.injEq, true_and] at h2
      obtain ⟨rfl, h4, h5⟩ := noun_enc_inj r r' d d' lv lv' h0 h0' h2 h3
      exact ⟨rfl, h4, h5⟩

theorem nounInput_inj {n m : Nock.Noun} (h : nounInput n = nounInput m) : n = m := by
  simp only [nounInput, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := List.append_inj h.2 h.1
  exact (noun_enc_inj n m [] [] [] [] (by simp) (by simp) (by simpa using h2) (by simpa using h1)).1

/-! ### Soundness of the extractor -/

theorem ext_self (H : Call → V1.Digest) : ∀ a : Hashable, ext H a a = none
  | .pair l r => by simp [ext, ext_self H l, ext_self H r]
  | .leaf _ => by simp [ext]
  | .digest _ => by simp [ext]

/-- **Extractor soundness** (any primitive `H`): aligned trees with equal `hashWith H` that differ yield, via
`ext`, two sponge calls with DIFFERENT inputs and EQUAL `H`-outputs, each made while hashing its own tree. -/
theorem ext_sound (H : Call → V1.Digest) : ∀ a b : Hashable, Aligned a b → hashWith H a = hashWith H b → a ≠ b →
    ∃ x y, ext H a b = some (x, y) ∧ x ≠ y ∧ H x = H y ∧ x ∈ calls H a ∧ y ∈ calls H b
  | .pair l r, .pair l' r', hal, heq, hne => by
      obtain ⟨al, ar⟩ := hal
      by_cases hc : hashWith H l = hashWith H l' ∧ hashWith H r = hashWith H r'
      · obtain ⟨hl, hr⟩ := hc
        by_cases e : l = l'
        · subst e
          have hrne : r ≠ r' := fun e => hne (by rw [e])
          obtain ⟨x, y, hx, hxy, hH, mx, my⟩ := ext_sound H r r' ar hr hrne
          refine ⟨x, y, ?_, hxy, hH, ?_, ?_⟩
          · simp [ext, hr, ext_self, hx]
          · simp [calls, mx]
          · simp [calls, my]
        · obtain ⟨x, y, hx, hxy, hH, mx, my⟩ := ext_sound H l l' al hl e
          refine ⟨x, y, ?_, hxy, hH, ?_, ?_⟩
          · simp [ext, hl, hr, hx]
          · simp [calls, mx]
          · simp [calls, my]
      · refine ⟨_, _, ?_, ?_, heq, by simp [calls], by simp [calls]⟩
        · simp only [ext]
          split
          · exact absurd ‹_› hc
          · rfl
        · intro e
          exact hc (pairInput_inj (Call.ten.inj e))
  | .leaf n, .leaf n', _, heq, hne => by
      have e : n ≠ n' := fun e => hne (by rw [e])
      refine ⟨_, _, by simp [ext, e], ?_, heq, by simp [calls], by simp [calls]⟩
      intro h
      exact e (nounInput_inj (Call.varlen.inj h))
  | .leaf n, .pair l' r', _, heq, _ =>
      ⟨_, _, by simp [ext], by simp, heq, by simp [calls], by simp [calls]⟩
  | .pair l r, .leaf n', _, heq, _ =>
      ⟨_, _, by simp [ext], by simp, heq, by simp [calls], by simp [calls]⟩
  | .digest v, .digest v', _, heq, hne => absurd (by simpa [hashWith] using heq) hne
  | .digest _, .leaf _, hal, _, _ => absurd hal (by simp [Aligned])
  | .digest _, .pair _ _, hal, _, _ => absurd hal (by simp [Aligned])
  | .leaf _, .digest _, hal, _, _ => absurd hal (by simp [Aligned])
  | .pair _ _, .digest _, hal, _, _ => absurd hal (by simp [Aligned])

/-! ### Canonicity of the calls of a based tree -/

theorem nounLeaves_lt : ∀ n : Nock.Noun, V1.NoteData.nounIsBased prime n = true →
    ∀ a ∈ nounLeaves n, a < prime
  | .atom x, h, a, ha => by
      simp only [V1.NoteData.nounIsBased, decide_eq_true_eq] at h
      simp only [nounLeaves, List.mem_singleton] at ha
      exact ha ▸ h
  | .cell l r, h, a, ha => by
      simp only [V1.NoteData.nounIsBased, Bool.and_eq_true] at h
      simp only [nounLeaves, List.mem_append] at ha
      rcases ha with ha | ha
      · exact nounLeaves_lt l h.1 a ha
      · exact nounLeaves_lt r h.2 a ha

theorem nounDyck_le_one : ∀ n : Nock.Noun, ∀ a ∈ nounDyck n, a ≤ 1
  | .atom _, a, ha => by simp [nounDyck] at ha
  | .cell l r, a, ha => by
      simp only [nounDyck, List.mem_cons, List.mem_append] at ha
      rcases ha with (rfl | ha) | (rfl | ha)
      · omega
      · exact nounDyck_le_one l a ha
      · omega
      · exact nounDyck_le_one r a ha

theorem one_lt_prime : 1 < prime := by unfold prime; omega

theorem nounInput_canonical (n : Nock.Noun) (h : nounHashInputBased n = true) :
    (Call.varlen (nounInput n)).Canonical := by
  simp only [nounHashInputBased, Bool.and_eq_true, decide_eq_true_eq] at h
  intro a ha
  simp only [nounInput, List.mem_cons, List.mem_append] at ha
  rcases ha with rfl | ha | ha
  · exact h.2
  · exact nounLeaves_lt n h.1 a ha
  · exact lt_of_le_of_lt (nounDyck_le_one n a ha) one_lt_prime

theorem pairInput_canonical (a b : V1.Digest) (ha : a.based prime = true) (hb : b.based prime = true) :
    (Call.ten (pairInput a b)).Canonical := by
  refine ⟨by simp [pairInput, V1.Digest.limbs], ?_⟩
  simp only [V1.Digest.based, List.all_eq_true, decide_eq_true_eq] at ha hb
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact ha x hx
  · exact hb x hx

/-- Every sponge call made while hashing a `based` tree with the deployed sponge is canonical. -/
theorem calls_canonical : ∀ h : Hashable, h.based = true → ∀ c ∈ calls Call.run h, c.Canonical
  | .leaf n, hb, c, hc => by
      simp only [calls, List.mem_singleton] at hc
      subst hc
      exact nounInput_canonical n hb
  | .digest _, _, c, hc => by simp [calls] at hc
  | .pair l r, hb, c, hc => by
      simp only [Hashable.based, Bool.and_eq_true] at hb
      simp only [calls, List.mem_append, List.mem_singleton] at hc
      rcases hc with (hc | hc) | rfl
      · exact calls_canonical l hb.1 c hc
      · exact calls_canonical r hb.2 c hc
      · rw [hashWith_run, hashWith_run]
        exact pairInput_canonical _ _ (hashable_hash_based l hb.1) (hashable_hash_based r hb.2)

end Wallet.SigHash
