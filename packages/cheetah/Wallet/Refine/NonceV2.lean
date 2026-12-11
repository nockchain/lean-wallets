import Wallet.Refine.Hybrid
import Wallet.Cheetah.SchnorrV2

/-!
# The v2 nonce: distribution and the additive bound

The v2 nonce (`Wallet.Cheetah.SchnorrV2.nonceV2`) reads two digests `d₁ = H(1 :: pre)`,
`d₂ = H(2 :: pre)` and returns `(low5 d₁ + p⁵ · low5 d₂) mod n`: ten base-`p` limbs, a value below
`N := p⁵ · p⁵ = p¹⁰`. In the random-oracle model with fresh points the pair `(d₁, d₂)` is uniform on
`Dig × Dig`.

* `pairEquiv`, `pairEquiv_val`: `(d₁, d₂) ↦ low5 d₁ + p⁵ · low5 d₂` is a bijection onto `Fin N`
  (Mathlib `finFunctionFinEquiv`, `finProdFinEquiv`); no computation over the digest space.
* `card_upper`, `card_lower` (any `N`, any modulus `k > 0`): a set `S` of residues has between
  `|S| · ⌊N/k⌋` and `|S| · (⌊N/k⌋ + 1)` preimages below `N` (structural counting, `p` and `n` opaque).
* `tv_nsV2_le`: `tv (encodeV2 <$> $ᵗ (Dig × Dig)) ($ᵗ ZMod n) ≤ n / p¹⁰` (extended total variation,
  supremum over events).
* `nV2_div_lt`: `n / p¹⁰ < 2⁻³⁸⁰` — a numeral step: `n · 2³⁸⁰ < p⁵ · p⁵` by `norm_num`.
* `freshNonceV2 = withNonce nsV2` (W1 of v2: a fresh digest pair per signature) and
  `fresh_v2_le_uniform`: for every event `E` of the transcript and final cache,
  `Pr[E | W1 v2] ≤ Pr[E | deployedLimb] + qS · n / p¹⁰` (additive; no `ρ ^ qS`).
* `qS_tv_lt`: at `qS = 2⁴⁰`, `qS · n / p¹⁰ < 2⁻³⁰⁰`.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg MeasureTheory
open scoped ENNReal

namespace Wallet.Refine.NonceV2

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine Wallet.Refine.Hybrid
  Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

/-! ## The ten-limb encoding -/

/-- All five limbs of a digest as a base-`p` number. -/
def low5 (d : Dig) : ℕ := ∑ i : Fin 5, (d i).val * p ^ (i : ℕ)

/-- The ten-limb value of a digest pair. -/
def val10 (d : Dig × Dig) : ℕ := low5 d.1 + p ^ 5 * low5 d.2

/-- The v2 nonce of a digest pair. -/
def encodeV2 (d : Dig × Dig) : ZMod n := (val10 d : ZMod n)

/-- `N = p⁵ · p⁵ = p¹⁰`, the size of the ten-limb value space. -/
abbrev N : ℕ := p ^ 5 * p ^ 5

/-- Digest pairs are `Fin N`, with value `val10`. -/
def pairEquiv : Dig × Dig ≃ Fin N :=
  (Equiv.prodComm Dig Dig).trans
    ((finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv)

theorem pairEquiv_val (d : Dig × Dig) : (pairEquiv d : ℕ) = val10 d := by
  simp [pairEquiv, val10, low5]

theorem val10_lt (d : Dig × Dig) : val10 d < N := by
  rw [← pairEquiv_val]; exact (pairEquiv d).isLt

theorem N_pos : 0 < N := by
  have := p_pos
  positivity

theorem card_pair : Fintype.card (Dig × Dig) = N := by
  rw [Fintype.card_congr pairEquiv, Fintype.card_fin]

/-! ## Structural counting of residues below `N` -/

section count

variable (M k : ℕ) [NeZero k] (P : ZMod k → Prop) [DecidablePred P]

theorem card_upper :
    ((Finset.range M).filter fun v : ℕ => P (v : ZMod k)).card ≤
      (Finset.univ.filter P).card * (M / k + 1) := by
  have h := Finset.card_le_card_of_injOn (fun v : ℕ => ((v : ZMod k), v / k))
    (s := (Finset.range M).filter fun v : ℕ => P (v : ZMod k))
    (t := (Finset.univ.filter P) ×ˢ Finset.range (M / k + 1))
    (fun v hv => by
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Finset.coe_range,
        Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Iio]
      exact ⟨hv.2, Nat.lt_succ_of_le (Nat.div_le_div_right hv.1.le)⟩)
    (fun v _ w _ hvw => by
      simp only [Prod.mk.injEq] at hvw
      obtain ⟨h1, h2⟩ := hvw
      rw [ZMod.natCast_eq_natCast_iff'] at h1
      rw [← Nat.mod_add_div v k, ← Nat.mod_add_div w k, h1, h2])
  simpa [Finset.card_product] using h

theorem card_lower :
    (Finset.univ.filter P).card * (M / k) ≤
      ((Finset.range M).filter fun v : ℕ => P (v : ZMod k)).card := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have h := Finset.card_le_card_of_injOn (fun x : ZMod k × ℕ => x.1.val + k * x.2)
    (s := (Finset.univ.filter P) ×ˢ Finset.range (M / k))
    (t := (Finset.range M).filter fun v : ℕ => P (v : ZMod k))
    (fun x hx => by
      simp only [Finset.coe_product, Finset.coe_filter, Finset.mem_univ, true_and, Finset.coe_range,
        Set.mem_prod, Set.mem_ofPred_eq, Set.mem_Iio] at hx
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      have hb := ZMod.val_lt x.1
      refine ⟨?_, ?_⟩
      · calc x.1.val + k * x.2 < k + k * x.2 := by omega
          _ = k * (x.2 + 1) := by ring
          _ ≤ k * (M / k) := Nat.mul_le_mul_left _ hx.2
          _ ≤ M := Nat.mul_div_le M k
      · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
        exact hx.1)
    (fun x _ y _ hxy' => by
      have hxy : x.1.val + k * x.2 = y.1.val + k * y.2 := hxy'
      have hx := ZMod.val_lt x.1
      have hy := ZMod.val_lt y.1
      have hm : (x.1.val + k * x.2) % k = (y.1.val + k * y.2) % k := by rw [hxy]
      have hd : (x.1.val + k * x.2) / k = (y.1.val + k * y.2) / k := by rw [hxy]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt hy] at hm
      rw [Nat.add_mul_div_left _ _ hk, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hx,
        Nat.div_eq_of_lt hy] at hd
      exact Prod.ext (ZMod.val_injective k hm) (by simpa using hd))
  simpa [Finset.card_product] using h

end count

/-! ## `ℝ≥0∞` arithmetic (two cross-multiplications) -/

theorem div_le_div_add_div {a b c M k : ℕ} (hM : M ≠ 0) (hk : k ≠ 0) (h : a * k ≤ b * M + c * k) :
    (a : ℝ≥0∞) / M ≤ b / k + c / M := by
  have hM' : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM
  have hk' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  have hh : (a : ℝ≥0∞) * k ≤ b * M + c * k := by exact_mod_cast h
  apply ENNReal.div_le_of_le_mul
  have e1 : ((b : ℝ≥0∞) * M + c * k) / k = b * M * (k : ℝ≥0∞)⁻¹ + c := by
    rw [div_eq_mul_inv, add_mul, mul_assoc (c : ℝ≥0∞),
      ENNReal.mul_inv_cancel hk' (ENNReal.natCast_ne_top k), mul_one]
  have e2 : ((b : ℝ≥0∞) / k + c / M) * M = b * M * (k : ℝ≥0∞)⁻¹ + c := by
    rw [add_mul, ENNReal.div_mul_cancel hM' (ENNReal.natCast_ne_top M), div_eq_mul_inv,
      mul_right_comm]
  rw [e2, ← e1]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hk') (Or.inl (ENNReal.natCast_ne_top k))).2 hh

theorem div_le_add_div {a b c M k : ℕ} (hM : M ≠ 0) (h : a * M ≤ (b + c) * k) :
    (a : ℝ≥0∞) / k ≤ b / M + c / M := by
  have hM' : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM
  have hh : (a : ℝ≥0∞) * M ≤ ((b : ℝ≥0∞) + c) * k := by exact_mod_cast h
  rw [ENNReal.div_add_div_same]
  apply ENNReal.div_le_of_le_mul
  calc (a : ℝ≥0∞) ≤ ((b : ℝ≥0∞) + c) * k / M :=
        (ENNReal.le_div_iff_mul_le (Or.inl hM') (Or.inl (ENNReal.natCast_ne_top M))).2 hh
    _ = ((b : ℝ≥0∞) + c) / M * k := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

/-- `a / b < 1 / c` from one cross-multiplied `ℕ` inequality. -/
theorem nat_div_lt_one_div {a b c : ℕ} (hc : c ≠ 0) (h : a * c < b) :
    (a : ℝ≥0∞) / b < 1 / c := by
  apply ENNReal.div_lt_of_lt_mul
  rw [one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast hc)) (Or.inl (ENNReal.natCast_ne_top c))]
  exact_mod_cast h

/-- **The closed-form bound**: `n / p¹⁰ < 2⁻³⁸⁰`, by one cross-multiplied inequality. -/
theorem nV2_div_lt : (n : ℝ≥0∞) / (N : ℝ≥0∞) < 1 / ((2 ^ 380 : ℕ) : ℝ≥0∞) :=
  nat_div_lt_one_div (by positivity) (by rw [show 380 = 190 * 2 from rfl, pow_mul]; unfold n N p; norm_num)

/-- **The additive nonce term at `qS = 2⁴⁰`**: `qS · n / p¹⁰ < 2⁻³⁰⁰`. -/
theorem qS_tv_lt : ((2 ^ 40 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) / (N : ℝ≥0∞)) <
    1 / ((2 ^ 300 : ℕ) : ℝ≥0∞) := by
  rw [← mul_div_assoc, ← Nat.cast_mul]
  exact nat_div_lt_one_div (by positivity)
    (by rw [show 300 = 150 * 2 from rfl, pow_mul]; unfold n N p; norm_num)

/-! ## Tie to the executable spec and domain separation of the typed points -/

/-- The executable limb reading (`SchnorrV2.low5`) of a digest's limbs is `low5`. -/
theorem low5_ofFn (d : Dig) : SchnorrV2.low5 (List.ofFn fun i => (d i).val) = low5 d := by
  simp only [SchnorrV2.low5, low5, Fin.sum_univ_five, List.ofFn_succ, List.ofFn_zero]
  simp
  ring

/-- **The executable v2 nonce on two digests is `encodeV2`** (as a residue mod `n`). -/
theorem nonceV2_tie (d₁ d₂ : Dig) :
    (((SchnorrV2.low5 (List.ofFn fun i => (d₁ i).val) +
        p ^ 5 * SchnorrV2.low5 (List.ofFn fun i => (d₂ i).val)) % n : ℕ) : ZMod n) =
      encodeV2 (d₁, d₂) := by
  rw [low5_ofFn, low5_ofFn, ZMod.natCast_mod]
  rfl

section points

variable {G L : Type} (ptLimbs : G → List L)

/-- The typed v2 nonce point: the tag as leading limb, then the v1 preimage `xy pk ++ m ++ sk`. -/
def nonceLimbsV2 (t : L) (pk : G) (m : Msg L) (sk : Fin 8 → L) : List L :=
  t :: Wallet.Refine.Nonce.nonceLimbs ptLimbs pk m sk

theorem nonceLimbsV2_length (hlen : ∀ x, (ptLimbs x).length = 12) (t : L) (pk : G) (m : Msg L)
    (sk : Fin 8 → L) : (nonceLimbsV2 ptLimbs t pk m sk).length = 26 := by
  simp [nonceLimbsV2, Wallet.Refine.Nonce.nonceLimbs_length ptLimbs hlen]

/-- **v2 nonce points are never challenge points** (26 against 29 limbs). -/
theorem nonceLimbsV2_ne_limbs (hlen : ∀ x, (ptLimbs x).length = 12) (t : L) (pk : G) (m : Msg L)
    (sk : Fin 8 → L) (T : Pt G L) : nonceLimbsV2 ptLimbs t pk m sk ≠ limbs ptLimbs T := by
  intro h
  have := congrArg List.length h
  rw [nonceLimbsV2_length ptLimbs hlen, Wallet.Refine.Nonce.limbs_length ptLimbs hlen] at this
  exact absurd this (by norm_num)

/-- **v2 nonce points are never v1 nonce points** (26 against 25 limbs). -/
theorem nonceLimbsV2_ne_nonceLimbs (hlen : ∀ x, (ptLimbs x).length = 12) (t : L) (pk pk' : G)
    (m m' : Msg L) (sk sk' : Fin 8 → L) :
    nonceLimbsV2 ptLimbs t pk m sk ≠ Wallet.Refine.Nonce.nonceLimbs ptLimbs pk' m' sk' := by
  intro h
  have := congrArg List.length h
  rw [nonceLimbsV2_length ptLimbs hlen, Wallet.Refine.Nonce.nonceLimbs_length ptLimbs hlen] at this
  exact absurd this (by norm_num)

/-- **The two v2 nonce points never coincide** (distinct tags), for any keys and messages. -/
theorem nonceLimbsV2_tags_ne {t₀ t₁ : L} (ht : t₀ ≠ t₁) (pk pk' : G) (m m' : Msg L)
    (sk sk' : Fin 8 → L) : nonceLimbsV2 ptLimbs t₀ pk m sk ≠ nonceLimbsV2 ptLimbs t₁ pk' m' sk' := by
  intro h
  exact ht (List.cons.inj h).1

/-- The v2 nonce point determines the tag, the key point, the message and the secret key. -/
theorem nonceLimbsV2_injective (hlen : ∀ x, (ptLimbs x).length = 12)
    (hinj : Function.Injective ptLimbs) {t t' : L} {pk pk' : G} {m m' : Msg L}
    {sk sk' : Fin 8 → L} (h : nonceLimbsV2 ptLimbs t pk m sk = nonceLimbsV2 ptLimbs t' pk' m' sk') :
    t = t' ∧ pk = pk' ∧ m = m' ∧ sk = sk' := by
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact ⟨h1, Wallet.Refine.Nonce.nonceLimbs_injective ptLimbs hlen hinj h2⟩

end points

/-! ## The total variation of the v2 nonce -/

variable [SampleableType Dig]

/-- **The v2 nonce sampler** (W1 of v2): a fresh uniform digest pair, encoded. -/
noncomputable def nsV2 : ProbComp (ZMod n) := encodeV2 <$> ($ᵗ (Dig × Dig))

/-- The fresh pair is two independent fresh digests (the lazy random oracle at two fresh points). -/
theorem nsV2_eq : nsV2 = (do let d₁ ← $ᵗ Dig; let d₂ ← $ᵗ Dig; pure (encodeV2 (d₁, d₂))) := by
  rw [nsV2, SampleableType.uniformSample_prod_eq_bind]
  simp [map_bind]

theorem prEvent_nsV2 (P : ZMod n → Prop) [DecidablePred P] :
    Pr{let r ← nsV2}[P r] =
      (((Finset.range N).filter fun v : ℕ => P (v : ZMod n)).card : ℝ≥0∞) / (N : ℝ≥0∞) := by
  rw [nsV2, prEvent_map, SampleableType.prEvent_uniformSample, card_pair]
  congr 2
  refine Finset.card_bij (fun d _ => val10 d) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨val10_lt d, hd⟩
  · intro d _ e _ h
    apply pairEquiv.injective
    exact Fin.ext (by rw [pairEquiv_val, pairEquiv_val, h])
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    refine ⟨pairEquiv.symm ⟨v, hv.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [encodeV2, ← pairEquiv_val, Equiv.apply_symm_apply]
      exact hv.2
    · rw [← pairEquiv_val, Equiv.apply_symm_apply]

variable [SampleableType (ZMod n)]

omit [SampleableType Dig] in
theorem prEvent_uniform (P : ZMod n → Prop) [DecidablePred P] :
    Pr{let r ← $ᵗ ZMod n}[P r] = ((Finset.univ.filter P).card : ℝ≥0∞) / (n : ℝ≥0∞) := by
  rw [SampleableType.prEvent_uniformSample, ZMod.card]

/-- **TV of the v2 nonce from uniform**: at most `n / p¹⁰` (`N = p⁵ · p⁵`). -/
theorem tv_nsV2_le : tv nsV2 ($ᵗ ZMod n) ≤ (n : ℝ≥0∞) / (N : ℝ≥0∞) := by
  classical
  let : MeasurableSpace (ZMod n) := ⊤
  have hn : n ≠ 0 := n_pos.ne'
  have hN : N ≠ 0 := N_pos.ne'
  refine iSup_le fun S => ?_
  rw [← Set.ofPred_mem_eq (s := S.1), ← prEvent_eq_evalDist_of_discrete,
    ← prEvent_eq_evalDist_of_discrete, prEvent_nsV2, prEvent_uniform]
  set A := ((Finset.range N).filter fun v : ℕ => ((v : ZMod n)) ∈ S.1).card
  set K := (Finset.univ.filter fun r : ZMod n => r ∈ S.1).card
  have hU := card_upper N n (· ∈ S.1)
  have hL := card_lower N n (· ∈ S.1)
  have hK : K ≤ n := by
    have := Finset.card_le_univ (Finset.univ.filter fun r : ZMod n => r ∈ S.1)
    rwa [ZMod.card] at this
  have hdm : N / n * n ≤ N := Nat.div_mul_le_self N n
  have hmd : N ≤ N / n * n + n := by
    have := Nat.mod_add_div N n
    have := Nat.mod_lt N n_pos
    nlinarith
  rw [ENNReal.absDiff_le_iff]
  constructor
  · refine div_le_div_add_div hN hn ?_
    calc A * n ≤ K * (N / n + 1) * n := Nat.mul_le_mul_right _ hU
      _ = K * (N / n * n) + K * n := by ring
      _ ≤ K * N + n * n := by gcongr
  · refine div_le_add_div hN ?_
    calc K * N ≤ K * (N / n * n + n) := Nat.mul_le_mul_left _ hmd
      _ = K * (N / n) * n + K * n := by ring
      _ ≤ A * n + n * n := by gcongr
      _ = (A + n) * n := by ring

theorem tv_nsV2_lt : tv nsV2 ($ᵗ ZMod n) < 1 / ((2 ^ 380 : ℕ) : ℝ≥0∞) :=
  tv_nsV2_le.trans_lt nV2_div_lt


/-! ## W1 of v2 against the uniform-nonce scheme -/

variable (G' : Type) [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']

/-- **W1 of v2**: the limb scheme whose nonce is the v2 encoding of a fresh digest pair. -/
noncomputable abbrev freshNonceV2 [Fact (Nat.Prime n)] (g' : G') (ptLimbs : G' → List (Fin p)) :=
  withNonce (ZMod n) G' g' Wallet.Refine.encode ptLimbs nsV2

/-- **The additive hybrid at v2** (no `ρ ^ qS`): for every adversary with at most `qS` signing
queries and every event `E` of the transcript and final cache,
`Pr[E | W1 v2] ≤ Pr[E | deployedLimb] + qS · n / p¹⁰`. -/
theorem fresh_v2_le_uniform [Fact (Nat.Prime n)] (g' : G') (ptLimbs : G' → List (Fin p))
    (adv : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))
    (qH qS : ℕ) (hQ : adv.RomQueryBound qH qS)
    (E : UnforgeableTranscript (Msg (Fin p)) G' (ZMod n) (ZMod n × ZMod n) ×
      (List (Fin p) →ₒ Dig).QueryCache → Prop) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Dig).romImpl (unforgeableTranscriptExperiment
        (sigAlg := freshNonceV2 G' g' ptLimbs) ⟨adv.main⟩)).run ∅}[E z] ≤
      Pr{let z ← (simulateQ (List (Fin p) →ₒ Dig).romImpl
        (unforgeableTranscriptExperiment adv)).run ∅}[E z] +
        qS * ((n : ℝ≥0∞) / (N : ℝ≥0∞)) :=
  (hybrid_withNonce (ZMod n) G' g' Wallet.Refine.encode ptLimbs nsV2 adv qH qS hQ E).trans
    (add_le_add le_rfl (by gcongr; exact tv_nsV2_le))

end Wallet.Refine.NonceV2
