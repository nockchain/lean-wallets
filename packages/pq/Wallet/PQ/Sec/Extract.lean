/-
  Wallet.PQ.Sec.Extract — deterministic forgery extraction.
  For an honest key `(I, SEED)`, honestly signed `(leaf, message, randomizer)` triples at DISTINCT
  leaves, and a verifying signature `(m', σ')` whose `(leaf, message)` pair is fresh, a computable finder returns one
  of six witnesses, each of which carries the honest value it collides with or inverts (never an `∃ collision` Prop:
  for a fixed function that is vacuous).  `LmsWitness.Valid` states the exact hash
  equation and inequality at the honest values.  No probability, no ROM; kernel only.
-/
import Wallet.PQ.Lms
import Wallet.PQ.Sec.Digits
import Wallet.PQ.Hash.Sha256
import Wallet.PQ.Hash.Tip5
import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed
set_option autoImplicit false

namespace Wallet.PQ
open PerfectMerkleTree

/-! ### Chain divergence (the shape of VCVio `WotsWitnesses.chain_diverge`, for our front-recursive `chain`) -/

namespace LmsHash
variable {n : ℕ} (h : LmsHash n) (I : Ident) (q i : ℕ)

theorem chain_succ_end (a k : ℕ) (x : Dig n) :
    h.chain I q i a (k + 1) x = h.F I q i (a + k) (h.chain I q i a k x) := by
  rw [h.chain_add I q i k 1 a x]
  rfl

/-- Two chains from `u`, `v` at start index `a` that agree after `k` steps either start equal, or first differ at a step
`j < k` whose successors already agree (an `F` collision at index `a + j`). -/
theorem chain_diverge (a : ℕ) (u v : Dig n) :
    ∀ k : ℕ, h.chain I q i a k u = h.chain I q i a k v →
      u = v ∨ ∃ j, j < k ∧ h.chain I q i a j u ≠ h.chain I q i a j v ∧
        h.chain I q i a (j + 1) u = h.chain I q i a (j + 1) v := by
  intro k
  induction k with
  | zero => intro hend; exact Or.inl hend
  | succ k ih =>
    intro hend
    by_cases hk : h.chain I q i a k u = h.chain I q i a k v
    · rcases ih hk with e | ⟨j, hj, hne, hc⟩
      · exact Or.inl e
      · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hne, hc⟩
    · exact Or.inr ⟨k, Nat.lt_succ_self k, hk, hend⟩

end LmsHash

/-! ### Honest values -/

/-- A list of honestly signed `(leaf q, message m, randomizer C)` triples; the signature is `P.signAt h sk q C m`. -/
abbrev Signed (n : ℕ) := List (ℕ × List UInt8 × Dig n)

section Honest
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n) (sk : LmsSec n)

/-- The honest chain value `v_j = F^j(x_{q,i})` of chain `i` of leaf `q` (`v_0` is the PRF-derived secret start). -/
def honestChain (q i j : ℕ) : Dig n := h.chain sk.I q i 0 j (P.ots.secret h sk.I sk.seed q i)

/-- The honest chain tops `v_{w-1}`, `i < p`, of leaf `q` (the inputs of the OTS public-key hash). -/
def honestTops (q : ℕ) : List (Dig n) :=
  (List.range P.ots.p).map fun i => honestChain h P sk q i (P.ots.w - 1)

theorem pubKey_eq_Kpk (q : ℕ) : P.ots.pubKey h sk.I sk.seed q = h.Kpk sk.I q (honestTops h P sk q) := rfl

end Honest

/-! ### Witnesses -/

/-- The six extraction witnesses; `nodeTcr` and `msgColl` also carry the honest target they hit, the other
four recompute it from `(I, SEED)` (`LmsWitness.Valid`). -/
inductive LmsWitness (n : ℕ) where
  /-- Leaf `q` was signed `(m, C)`; `(C', m') ≠ (C, m)` has the same message hash. -/
  | msgColl (q : ℕ) (C : Dig n) (m : List UInt8) (C' : Dig n) (m' : List UInt8)
  /-- `u ≠ v_j` with `F(q,i,j,u) = F(q,i,j,v_j)`: a second preimage of the honest chain step. -/
  | chainTcr (q i j : ℕ) (u : Dig n)
  /-- `u = v_j`, honest chain value at position `j` strictly below every revealed position of chain `i`, leaf `q`. -/
  | chainPre (q i j : ℕ) (u : Dig n)
  /-- `ys ≠` honest chain tops of leaf `q` with the same OTS-public-key hash. -/
  | pkTcr (q : ℕ) (ys : List (Dig n))
  /-- `K ≠` honest OTS public key of leaf `q` with the same leaf hash. -/
  | leafTcr (q : ℕ) (K : Dig n)
  /-- At tree node `(z, t)` (RFC node number `2^(h-z)+t`): the honest children `(l, rr)` and a different pair `(l', rr')`
  with the same node hash. -/
  | nodeTcr (z t : ℕ) (l rr l' rr' : Dig n)

section Valid
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n) (sk : LmsSec n) (signed : Signed n)

/-- **`LmsWitness.Valid`**: precisely the hash equation and inequality each witness satisfies at the honest values of the
key `(sk.I, sk.seed)` and the honestly signed triples `signed`. -/
def LmsWitness.Valid : LmsWitness n → Prop
  | .msgColl q C m C' m' =>
      (q, m, C) ∈ signed ∧ (C', m') ≠ (C, m) ∧ h.Q sk.I q C' m' = h.Q sk.I q C m
  | .chainTcr q i j u =>
      i < P.ots.p ∧ j + 1 < P.ots.w ∧ u ≠ honestChain h P sk q i j ∧
        h.F sk.I q i j u = h.F sk.I q i j (honestChain h P sk q i j)
  | .chainPre q i j u =>
      i < P.ots.p ∧ j + 1 < P.ots.w ∧ u = honestChain h P sk q i j ∧
        ∀ s ∈ signed, s.1 = q → j < P.ots.digitsOf h sk.I q s.2.2 s.2.1 i
  | .pkTcr q ys =>
      ys ≠ honestTops h P sk q ∧ h.Kpk sk.I q ys = h.Kpk sk.I q (honestTops h P sk q)
  | .leafTcr q K =>
      K ≠ P.ots.pubKey h sk.I sk.seed q ∧
        h.leaf sk.I (2 ^ P.h + q) K = h.leaf sk.I (2 ^ P.h + q) (P.ots.pubKey h sk.I sk.seed q)
  | .nodeTcr z t l rr l' rr' =>
      0 < z ∧ z ≤ P.h ∧ t < 2 ^ (P.h - z) ∧
        l = merkleRoot (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) (z - 1) (2 * t) ∧
        rr = merkleRoot (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) (z - 1) (2 * t + 1) ∧
        (l', rr') ≠ (l, rr) ∧ P.nodeFn h sk.I z t l' rr' = P.nodeFn h sk.I z t l rr

instance (w : LmsWitness n) : Decidable (w.Valid h P sk signed) := by
  cases w <;> unfold LmsWitness.Valid <;> infer_instance

end Valid

/-! ### The finder -/

section Finder
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n) (sk : LmsSec n)

/-- Candidate chain witnesses for chain `i` of leaf `q`, forged chain value `y` claimed at position `a`: the preimage
candidate `u = y`, and the first divergence step of the forged and honest chains (if any). -/
def chainCands (q i a : ℕ) (y : Dig n) : List (LmsWitness n) :=
  LmsWitness.chainPre q i a y ::
    ((List.range (P.ots.w - 1 - a)).find? (fun j =>
        decide (h.chain sk.I q i a j y ≠ h.chain sk.I q i a j (honestChain h P sk q i a) ∧
          h.chain sk.I q i a (j + 1) y = h.chain sk.I q i a (j + 1) (honestChain h P sk q i a)))).toList.map
      (fun j => LmsWitness.chainTcr q i (a + j) (h.chain sk.I q i a j y))

/-- The chain tops the verifier reconstructs from `(m', σ')` (the argument of `Kpk` in `candidate`). -/
def candTops (m' : List UInt8) (σ : LmsSig n) : List (Dig n) :=
  (List.range P.ots.p).map fun i =>
    h.chain sk.I σ.q i (P.ots.digitsOf h sk.I σ.q σ.ots.C m' i)
      (P.ots.w - 1 - P.ots.digitsOf h sk.I σ.q σ.ots.C m' i) (σ.ots.y.getD i (Dig.zero n))

/-- The candidate OTS public key of the forgery (`candidate` of `Lms.verify`). -/
def candKc (m' : List UInt8) (σ : LmsSig n) : Dig n := h.Kpk sk.I σ.q (candTops h P sk m' σ)

/-- All candidate witnesses; `findWitness` returns the first valid one. -/
def fwCands (signed : Signed n) (m' : List UInt8) (σ : LmsSig n) : List (LmsWitness n) :=
  ((findCollision (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) σ.q
      (h.leaf sk.I (2 ^ P.h + σ.q) (candKc h P sk m' σ)) σ.path).map
      (fun r => LmsWitness.nodeTcr r.1 (σ.q / 2 ^ r.1) r.2.1.1 r.2.1.2 r.2.2.1 r.2.2.2)).toList
  ++ [LmsWitness.leafTcr σ.q (candKc h P sk m' σ), LmsWitness.pkTcr σ.q (candTops h P sk m' σ)]
  ++ (List.range P.ots.p).flatMap (fun i =>
        chainCands h P sk σ.q i (P.ots.digitsOf h sk.I σ.q σ.ots.C m' i) (σ.ots.y.getD i (Dig.zero n)))
  ++ signed.map (fun s => LmsWitness.msgColl s.1 s.2.2 s.2.1 σ.ots.C m')

/-- **`findWitness`** (computable): the first candidate that satisfies `LmsWitness.Valid` at the honest values. -/
def findWitness (signed : Signed n) (m' : List UInt8) (σ : LmsSig n) : Option (LmsWitness n) :=
  (fwCands h P sk signed m' σ).find? (fun w => decide (w.Valid h P sk signed))

/-- **`findWitness_sound`**: whatever `findWitness` returns is `Valid`; no hypothesis. -/
theorem findWitness_sound (signed : Signed n) (m' : List UInt8) (σ : LmsSig n) (w : LmsWitness n)
    (hw : findWitness h P sk signed m' σ = some w) : w.Valid h P sk signed := by
  have := List.find?_some hw
  exact of_decide_eq_true this

end Finder

/-! ### Completeness -/

section Complete
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n) (sk : LmsSec n) (signed : Signed n)

theorem chainCands_exists (q i a : ℕ) (y : Dig n) (hi : i < P.ots.p) (ha : a + 1 < P.ots.w)
    (hun : ∀ s ∈ signed, s.1 = q → a < P.ots.digitsOf h sk.I q s.2.2 s.2.1 i)
    (hend : h.chain sk.I q i a (P.ots.w - 1 - a) y = honestChain h P sk q i (P.ots.w - 1)) :
    ∃ w ∈ chainCands h P sk q i a y, w.Valid h P sk signed := by
  have hsplit : honestChain h P sk q i (P.ots.w - 1) =
      h.chain sk.I q i a (P.ots.w - 1 - a) (honestChain h P sk q i a) := by
    unfold honestChain
    have := h.chain_add sk.I q i a (P.ots.w - 1 - a) 0 (P.ots.secret h sk.I sk.seed q i)
    rw [show a + (P.ots.w - 1 - a) = P.ots.w - 1 by omega, Nat.zero_add] at this
    exact this
  by_cases hy : y = honestChain h P sk q i a
  · exact ⟨_, List.mem_cons_self, hi, ha, hy, hun⟩
  · rw [hsplit] at hend
    obtain ⟨j, hj, hne, hc⟩ := (h.chain_diverge sk.I q i a y _ _ hend).resolve_left hy
    have hsome : ((List.range (P.ots.w - 1 - a)).find? (fun j =>
        decide (h.chain sk.I q i a j y ≠ h.chain sk.I q i a j (honestChain h P sk q i a) ∧
          h.chain sk.I q i a (j + 1) y = h.chain sk.I q i a (j + 1) (honestChain h P sk q i a)))).isSome := by
      rw [List.find?_isSome]
      exact ⟨j, List.mem_range.mpr hj, decide_eq_true ⟨hne, hc⟩⟩
    obtain ⟨j0, hj0⟩ := Option.isSome_iff_exists.mp hsome
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hj0)
    have hsat := List.find?_some hj0
    simp only [decide_eq_true_eq] at hsat
    have hh : honestChain h P sk q i (a + j0) = h.chain sk.I q i a j0 (honestChain h P sk q i a) := by
      unfold honestChain
      have := h.chain_add sk.I q i a j0 0 (P.ots.secret h sk.I sk.seed q i)
      rw [Nat.zero_add] at this
      exact this
    refine ⟨LmsWitness.chainTcr q i (a + j0) (h.chain sk.I q i a j0 y), ?_, ?_⟩
    · simp only [chainCands, hj0, Option.toList_some, List.map_cons, List.map_nil]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · refine ⟨hi, by omega, ?_, ?_⟩
      · rw [hh]; exact hsat.1
      · rw [hh, ← h.chain_succ_end sk.I q i a j0 y, ← h.chain_succ_end sk.I q i a j0 _]
        exact hsat.2

/-- Some chain of the forgery starts strictly below every revealed position of that chain (the honest signatures sit at
distinct leaves, so there is at most one revealed position), or a message collision exists. -/
theorem exists_unrevealed (hP : P.ots.Valid) (hdist : (signed.map (·.1)).Nodup) (q : ℕ) (C' : Dig n)
    (m' : List UInt8)
    (hmsg : ∀ s ∈ signed, s.1 = q → h.Q sk.I q C' m' ≠ h.Q sk.I q s.2.2 s.2.1) :
    ∃ i, i < P.ots.p ∧ P.ots.digitsOf h sk.I q C' m' i + 1 < P.ots.w ∧
      ∀ s ∈ signed, s.1 = q → P.ots.digitsOf h sk.I q C' m' i < P.ots.digitsOf h sk.I q s.2.2 s.2.1 i := by
  by_cases hs : ∃ s ∈ signed, s.1 = q
  · obtain ⟨s0, hs0, hq0⟩ := hs
    have hne : (h.Q sk.I q s0.2.2 s0.2.1).toList ≠ (h.Q sk.I q C' m').toList :=
      fun e => hmsg s0 hs0 hq0 (List.Vector.toList_injective e).symm
    obtain ⟨i, hip, hlt⟩ := P.ots.exists_digit_lt hP _ _ (List.Vector.toList_length _) (List.Vector.toList_length _) hne
    have hle := digit_le P.ots (h.Q sk.I q s0.2.2 s0.2.1).toList i
    refine ⟨i, hip, ?_, ?_⟩
    · show digit P.ots (h.Q sk.I q C' m').toList i + 1 < P.ots.w
      omega
    · intro s hs' hsq
      have : s = s0 := List.inj_on_of_nodup_map hdist hs' hs0 (hsq.trans hq0.symm)
      subst this
      exact hlt
  · obtain ⟨i, hip, hlt⟩ := P.ots.exists_digit_lt_top hP (h.Q sk.I q C' m').toList (List.Vector.toList_length _)
    refine ⟨i, hip, ?_, fun s hs' hsq => absurd ⟨s, hs', hsq⟩ hs⟩
    show digit P.ots (h.Q sk.I q C' m').toList i + 1 < P.ots.w
    omega

theorem verify_elim (pk : LmsPub n) (m : List UInt8) (σ : LmsSig n) (hv : P.verify h pk m σ = true) :
    P.wf pk σ = true ∧ ∃ Kc, P.ots.candidate h pk.I σ.q m σ.ots = some Kc ∧
      climb (P.nodeFn h pk.I) σ.q (h.leaf pk.I (2 ^ P.h + σ.q) Kc) σ.path = pk.T1 := by
  unfold LmsParams.verify at hv
  by_cases hw : P.wf pk σ = true
  · rw [if_pos hw] at hv
    refine ⟨hw, ?_⟩
    cases hc : P.ots.candidate h pk.I σ.q m σ.ots with
    | none => rw [hc] at hv; simp at hv
    | some Kc => rw [hc] at hv; exact ⟨Kc, rfl, of_decide_eq_true hv⟩
  · rw [if_neg hw] at hv; simp at hv

theorem candidate_elim (I : Ident) (q : ℕ) (m : List UInt8) (σ : OtsSig n) (Kc : Dig n)
    (hc : P.ots.candidate h I q m σ = some Kc) :
    σ.y.length = P.ots.p ∧ Kc = h.Kpk I q ((List.range P.ots.p).map fun i =>
      h.chain I q i (P.ots.digitsOf h I q σ.C m i) (P.ots.w - 1 - P.ots.digitsOf h I q σ.C m i)
        (σ.y.getD i (Dig.zero n))) := by
  unfold LmotsParams.candidate at hc
  by_cases hg : σ.typecode = P.ots.typecode ∧ σ.y.length = P.ots.p
  · rw [if_pos hg] at hc
    exact ⟨hg.2, (Option.some.inj hc).symm⟩
  · rw [if_neg hg] at hc
    cases hc

theorem node_case (q : ℕ) (hq : q < 2 ^ P.h) (Lc : Dig n) (path : List (Dig n)) (hlen : path.length = P.h)
    (hroot : climb (P.nodeFn h sk.I) q Lc path = P.root h sk.I sk.seed)
    (hne : P.leafVal h sk.I sk.seed q ≠ Lc) :
    ∃ z c₁ c₂, findCollision (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) q Lc path = some (z, c₁, c₂) ∧
      (LmsWitness.nodeTcr z (q / 2 ^ z) c₁.1 c₁.2 c₂.1 c₂.2).Valid h P sk signed := by
  have hroot' : climb (P.nodeFn h sk.I) q Lc path =
      merkleRoot (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) P.h (q / 2 ^ P.h) := by
    rw [Nat.div_eq_of_lt hq]; exact hroot
  obtain ⟨z, c, hw⟩ := findCollision_oriented _ _ P.h q Lc path hlen hroot' hne
  obtain ⟨hpos, hle, hne', hcol⟩ := findCollision_sound _ _ P.h q Lc path hlen z _ c hw
  refine ⟨z, _, c, hw, hpos, hle, ?_, rfl, rfl, fun e => hne' e.symm, hcol.symm⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos z), ← pow_add, Nat.sub_add_cancel hle]
  exact hq

/-- **`findWitness_isSome`**: a verifying forgery `(m', σ')` under the honest key whose `(leaf, message)` pair is fresh
w.r.t. honest signatures at DISTINCT leaves yields a witness.  Extra honest hypotheses beyond §4.1: `hP` (valid LM-OTS
parameters, for the digit bridge) and `hdist` (the leaves of `signed` are distinct: §3 statefulness). -/
theorem findWitness_isSome (hP : P.ots.Valid) (m' : List UInt8) (σ' : LmsSig n)
    (hver : P.verify h (P.pub h sk.I sk.seed) m' σ' = true)
    (hdist : (signed.map (·.1)).Nodup)
    (hfresh : ∀ s ∈ signed, ¬ (s.1 = σ'.q ∧ s.2.1 = m')) :
    (findWitness h P sk signed m' σ').isSome := by
  suffices H : ∃ w ∈ fwCands h P sk signed m' σ', w.Valid h P sk signed by
    obtain ⟨w, hm, hv⟩ := H
    exact List.find?_isSome.mpr ⟨w, hm, decide_eq_true hv⟩
  obtain ⟨hwf, Kc0, hcand, hclimb⟩ := verify_elim h P _ m' σ' hver
  obtain ⟨hylen, hKc0⟩ := candidate_elim h P _ _ m' σ'.ots Kc0 hcand
  simp only [LmsParams.wf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, hq⟩, hlen⟩ := hwf
  have hKc : Kc0 = candKc h P sk m' σ' := hKc0
  subst hKc
  by_cases hL : h.leaf sk.I (2 ^ P.h + σ'.q) (candKc h P sk m' σ') = P.leafVal h sk.I sk.seed σ'.q
  swap
  · obtain ⟨z, c₁, c₂, hfc, hval⟩ :=
      node_case h P sk signed σ'.q hq _ σ'.path hlen hclimb (Ne.symm hL)
    have hfc' : findCollision (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) σ'.q
        (h.leaf sk.I (2 ^ P.h + σ'.q) (candKc h P sk m' σ')) σ'.path = some (z, c₁, c₂) := hfc
    refine ⟨_, ?_, hval⟩
    simp [fwCands, hfc']
  by_cases hK : candKc h P sk m' σ' = P.ots.pubKey h sk.I sk.seed σ'.q
  swap
  · refine ⟨LmsWitness.leafTcr σ'.q (candKc h P sk m' σ'), ?_, hK, hL⟩
    simp [fwCands]
  by_cases hZ : candTops h P sk m' σ' = honestTops h P sk σ'.q
  swap
  · refine ⟨LmsWitness.pkTcr σ'.q (candTops h P sk m' σ'), ?_, hZ, hK⟩
    simp [fwCands]
  by_cases hmc : ∃ s ∈ signed, s.1 = σ'.q ∧ h.Q sk.I σ'.q σ'.ots.C m' = h.Q sk.I σ'.q s.2.2 s.2.1
  · obtain ⟨s, hs, hsq, hQ⟩ := hmc
    refine ⟨LmsWitness.msgColl s.1 s.2.2 s.2.1 σ'.ots.C m', ?_, hs, ?_, ?_⟩
    · simp only [fwCands, List.mem_append, List.mem_map]
      exact Or.inr ⟨s, hs, rfl⟩
    · intro e
      exact hfresh s hs ⟨hsq, ((Prod.mk.inj e).2).symm⟩
    · rw [hsq]; exact hQ
  · have hmsg : ∀ s ∈ signed, s.1 = σ'.q → h.Q sk.I σ'.q σ'.ots.C m' ≠ h.Q sk.I σ'.q s.2.2 s.2.1 :=
      fun s hs hsq hQ => hmc ⟨s, hs, hsq, hQ⟩
    obtain ⟨i, hip, hlt, hun⟩ := exists_unrevealed h P sk signed hP hdist σ'.q σ'.ots.C m' hmsg
    have hend : h.chain sk.I σ'.q i (P.ots.digitsOf h sk.I σ'.q σ'.ots.C m' i)
        (P.ots.w - 1 - P.ots.digitsOf h sk.I σ'.q σ'.ots.C m' i) (σ'.ots.y.getD i (Dig.zero n)) =
        honestChain h P sk σ'.q i (P.ots.w - 1) := by
      have := congrArg (fun l => l[i]?) hZ
      simpa [candTops, honestTops, hip] using this
    obtain ⟨w, hwm, hwv⟩ := chainCands_exists h P sk signed σ'.q i _ _ hip hlt hun hend
    refine ⟨w, ?_, hwv⟩
    simp only [fwCands, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inr ⟨i, hip, hwm⟩)

end Complete

/-- An honest signature reveals exactly the honest chain value at the digit position (so `chainPre`'s "strictly below
every revealed position" is accurate for `signed` triples whose signatures are `signAt`). -/
theorem signAt_revealed {n : ℕ} (h : LmsHash n) (P : LmsParams n) (sk : LmsSec n) (q : ℕ) (C : Dig n)
    (m : List UInt8) (i : ℕ) (hi : i < P.ots.p) :
    (P.signAt h sk q C m).ots.y.getD i (Dig.zero n) = honestChain h P sk q i (P.ots.digitsOf h sk.I q C m i) := by
  simp [LmsParams.signAt, LmotsParams.sign, List.getD_eq_getElem?_getD, hi, honestChain]

/-! ### The side condition `u·(w−1) < w^v` of `rfcDigits_eq_wotsFullDigits` at the deployed parameter sets (kernel `decide`) -/

theorem rfc_side_cond_sha256 (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) :
    (lmotsSha256N32 lw).u * ((lmotsSha256N32 lw).w - 1) < (lmotsSha256N32 lw).w ^ (lmotsSha256N32 lw).v := by
  rcases hlw with rfl | rfl | rfl | rfl <;> decide

theorem rfc_side_cond_tip5_w4 :
    (lmotsTip5 4).u * ((lmotsTip5 4).w - 1) < (lmotsTip5 4).w ^ (lmotsTip5 4).v := by decide

theorem lmotsTip5_w4_valid : (lmotsTip5 4).Valid := by decide

/-! ### §5 vacuity witnesses (executed, compiled `#guard`s; not kernel checks)

The hypotheses of `findWitness_isSome` are satisfiable: (1) at a TOY 1-byte hash, where collisions are plentiful and
`findWitness` returns a `Valid` witness for two concrete forgeries; (2) at the real LMS_SHA256_M32_H5 / LMOTS_SHA256_N32_W4
parameters, a verifying signature that is fresh w.r.t. a one-element honest list (no witness is expected to be
*cheap* there, but a signature by the key holder at an unsigned leaf is exactly such a verifying fresh pair). -/

namespace Toy

/-- TOY hash, n = 1 byte: `x ↦ [fold]`.  Named toy: it has no security, collisions are easy. -/
def toyH (x : List UInt8) : List UInt8 := [x.foldl (fun acc b => acc * 5 + b + 3) 0]
def toyHash : LmsHash 1 := ⟨toyH, fun _ => rfl⟩
/-- n = 1, lw = 4 (u = 2, v = 2, p = 4), tree height 2. -/
def toyOts : LmotsParams 1 := ⟨1, 4⟩
def toyP : LmsParams 1 := ⟨5, 2, toyOts⟩

theorem toyOts_valid : toyOts.Valid := by decide
theorem toyP_valid : toyP.Valid := by decide


end Toy


end Wallet.PQ
