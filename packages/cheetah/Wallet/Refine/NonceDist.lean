import Wallet.Refine.Nonce

/-!
# The exact distribution of the deployed truncation

`encode d = (low4 d) % n` is the map used for the Schnorr challenge and the deterministic nonce.
With `m := p ^ 4 % n` we have `p ^ 4 = 2 n + m`, `0 < m < n`, and for a uniform digest `d`:

* `card_fibre_eq`: `|{d | encode d = c}| = p * (if c.val < m then 3 else 2)`;
* `prob_encode_eq`: `Pr[encode d = c] = (if c.val < m then 3 else 2) / p ^ 4` (counting form in
  `ℝ≥0∞`), and `prEvent_encode_eq` the same for the VCVio sample `$ᵗ Dig`;
* closed-form statistics in `ℚ` (all by `norm_num` on numerals, never `decide`):
  `tv_eq` (`SD = m (3/p^4 - 1/n) = m (n-m) / (n p^4)`), `tv_lt` (`SD < 37/1000`),
  `r2_eq` (`R2 = n (9 m + 4 (n-m)) / p^8`), `r2_lt`, `one_lt_r2`, `rho_eq_max_ratio`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open scoped ENNReal

namespace Wallet.Refine.NonceDist

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

/-- `m = p ^ 4 mod n`. -/
def m : ℕ := p ^ 4 % n

theorem p4_eq : p ^ 4 = 2 * n + m := by
  unfold m p n; norm_num

theorem m_lt : m < n := by
  unfold m n; norm_num [p]

theorem m_pos : 0 < m := by
  unfold m n; norm_num [p]

/-! ## Exact fibre count -/

/-- The digest with low-four value `v` and fifth limb `l`. -/
def mk (v : ℕ) (l : Fin p) : Dig := fun i =>
  match i with
  | 0 => ⟨v % p, Nat.mod_lt _ p_pos⟩
  | 1 => ⟨v / p % p, Nat.mod_lt _ p_pos⟩
  | 2 => ⟨v / p / p % p, Nat.mod_lt _ p_pos⟩
  | 3 => ⟨v / p / p / p % p, Nat.mod_lt _ p_pos⟩
  | 4 => l

theorem low4_mk (v : ℕ) (l : Fin p) (hv : v < p ^ 4) : low4 (mk v l) = v := by
  have hp := p_pos
  have h3 : v / p / p / p < p := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul hp]
    calc v < p ^ 4 := hv
      _ = p * p * p * p := by ring
  have e0 := Nat.mod_add_div v p
  have e1 := Nat.mod_add_div (v / p) p
  have e2 := Nat.mod_add_div (v / p / p) p
  have e3 := Nat.mod_eq_of_lt h3
  show v % p + p * (v / p % p) + p ^ 2 * (v / p / p % p) + p ^ 3 * (v / p / p / p % p) = v
  rw [e3]
  generalize v / p / p / p = x3 at *
  generalize v / p / p = x2 at *
  generalize v / p = x1 at *
  generalize v % p = a at *
  generalize x1 % p = b at *
  generalize x2 % p = c at *
  rw [← e0, ← e1, ← e2]
  ring

theorem mk_fifth (v : ℕ) (l : Fin p) : mk v l 4 = l := rfl

/-- Residue classes below `p ^ 4`: the values `v < p ^ 4` with `v % n = r`. -/
def S (r : ℕ) : Finset ℕ := (Finset.range (p ^ 4)).filter fun v => v % n = r

theorem card_S {r : ℕ} (hr : r < n) : (S r).card = if r < m then 3 else 2 := by
  have hn := n_pos
  have h4 := p4_eq
  have hmn := m_lt
  have hmod1 : (r + n) % n = r := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  have hmod2 : (r + 2 * n) % n = r := by
    rw [show r + 2 * n = r + n * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hmod0 : r % n = r := Nat.mod_eq_of_lt hr
  split_ifs with h
  · have : S r = {r, r + n, r + 2 * n} := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hk2⟩
        have := mem_of_mod_eq (hk.trans p4_lt_three_n) hk2
        simpa using this
      · rintro (rfl | rfl | rfl)
        · exact ⟨by omega, hmod0⟩
        · exact ⟨by omega, hmod1⟩
        · exact ⟨by omega, hmod2⟩
    rw [this]
    exact Finset.card_eq_three.2 ⟨r, r + n, r + 2 * n, by omega, by omega, by omega, rfl⟩
  · have : S r = {r, r + n} := by
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hk2⟩
        have := mem_of_mod_eq (hk.trans p4_lt_three_n) hk2
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        omega
      · rintro (rfl | rfl)
        · exact ⟨by omega, hmod0⟩
        · exact ⟨by omega, hmod1⟩
    rw [this]
    exact Finset.card_eq_two.2 ⟨r, r + n, by omega, rfl⟩

/-- **Exact fibre count.** -/
theorem card_fibre_eq (c : ZMod n) :
    Fintype.card {d : Dig // encode d = c} = p * (if c.val < m then 3 else 2) := by
  classical
  rw [Fintype.card_subtype]
  have hc : c.val < n := ZMod.val_lt c
  have hprod : (S c.val ×ˢ (Finset.univ : Finset (Fin p))).card = (S c.val).card * p := by
    simp
  rw [mul_comm, ← card_S hc, ← hprod]
  refine Finset.card_bij (fun d _ => (low4 d, d 4)) ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
      and_true]
    exact ⟨low4_lt d, (encode_eq_iff d c).1 hd⟩
  · intro a _ b _ hab
    exact low4_fifth_injective hab
  · rintro ⟨v, l⟩ hvl
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
      and_true] at hvl
    refine ⟨mk v l, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [encode_eq_iff, low4_mk v l hvl.1]
      exact hvl.2
    · simp [low4_mk v l hvl.1, mk_fifth]

/-! ## The probability form -/

theorem prob_encode_eq (c : ZMod n) :
    ((Finset.univ.filter fun d : Dig => encode d = c).card : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞)
      = (if c.val < m then 3 else 2) / (p : ℝ≥0∞) ^ 4 := by
  classical
  have h := card_fibre_eq c
  rw [Fintype.card_subtype] at h
  rw [h, card_dig]
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast p_pos.ne'
  have hpt : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have e : ((p ^ 5 : ℕ) : ℝ≥0∞) = p * (p : ℝ≥0∞) ^ 4 := by push_cast; ring
  rw [e]
  have e2 : ((p * (if c.val < m then 3 else 2) : ℕ) : ℝ≥0∞)
      = p * (if c.val < m then 3 else 2 : ℝ≥0∞) := by
    split_ifs <;> push_cast <;> rfl
  rw [e2]
  exact ENNReal.mul_div_mul_left _ _ hp0 hpt

/-- The VCVio form: `Pr[encode d = c]` for `d ← $ᵗ Dig`. -/
theorem prEvent_encode_eq [SampleableType Dig] (c : ZMod n) :
    Pr{let d ← $ᵗ Dig}[encode d = c] = (if c.val < m then 3 else 2) / (p : ℝ≥0∞) ^ 4 := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  exact prob_encode_eq c

/-! ## Closed-form statistics in `ℚ` -/

/-- The mass of `c` as a rational. -/
def pm (c : ZMod n) : ℚ := (if c.val < m then 3 else 2) / (p : ℚ) ^ 4

theorem card_val_lt : (Finset.univ.filter fun c : ZMod n => c.val < m).card = m := by
  have hmn := m_lt
  have key : (Finset.univ.filter fun c : ZMod n => c.val < m).card = (Finset.range m).card := by
    refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_range.2 (Finset.mem_filter.1 hc).2
    · intro a _ b _ h
      exact ZMod.val_injective n h
    · intro b hb
      have hb' : b < m := Finset.mem_range.1 hb
      refine ⟨(b : ZMod n), ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt (hb'.trans hmn)]; exact hb'
      · exact ZMod.val_natCast_of_lt (hb'.trans hmn)
  rw [key, Finset.card_range]

/-- Sum of a two-valued function of `c.val < m`. -/
theorem sum_ite (a b : ℚ) :
    ∑ c : ZMod n, (if c.val < m then a else b) = m * a + ((n : ℚ) - m) * b := by
  classical
  have e : ∀ c : ZMod n, (if c.val < m then a else b)
      = b + (if c.val < m then a - b else 0) := by
    intro c; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, card_val_lt, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- Total variation distance from uniform on `ZMod n`. -/
noncomputable def tv : ℚ := (1 / 2) * ∑ c : ZMod n, |pm c - 1 / (n : ℚ)|

/-- Order-2 Rényi divergence from uniform: `n * Σ pm c ^ 2`. -/
noncomputable def r2 : ℚ := (n : ℚ) * ∑ c : ZMod n, pm c ^ 2

theorem P_eq : (p : ℚ) ^ 4 = 2 * n + m := by exact_mod_cast p4_eq

theorem excess_nonneg : 1 / (n : ℚ) ≤ 3 / (p : ℚ) ^ 4 := by
  unfold p n; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; norm_num

theorem deficit_nonneg : 2 / (p : ℚ) ^ 4 ≤ 1 / (n : ℚ) := by
  unfold p n; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; norm_num

theorem abs_pm (c : ZMod n) : |pm c - 1 / (n : ℚ)|
    = if c.val < m then 3 / (p : ℚ) ^ 4 - 1 / n else 1 / (n : ℚ) - 2 / (p : ℚ) ^ 4 := by
  unfold pm
  split_ifs
  · exact abs_of_nonneg (sub_nonneg.2 excess_nonneg)
  · rw [abs_of_nonpos (sub_nonpos.2 deficit_nonneg)]; ring

theorem pm_sq (c : ZMod n) : pm c ^ 2
    = if c.val < m then 9 / (p : ℚ) ^ 8 else 4 / (p : ℚ) ^ 8 := by
  unfold pm
  have : (p : ℚ) ≠ 0 := by unfold p; norm_num
  split_ifs <;> field_simp <;> ring

theorem alg1 (N M P : ℚ) (hN : N ≠ 0) (hP : P = 2 * N + M) (hP0 : P ≠ 0) :
    3 / P - 1 / N = (N - M) / (N * P) := by
  rw [div_sub_div _ _ hP0 hN, div_eq_div_iff (mul_ne_zero hP0 hN) (mul_ne_zero hN hP0)]
  subst hP; ring

theorem alg2 (N M P : ℚ) (hN : N ≠ 0) (hP : P = 2 * N + M) (hP0 : P ≠ 0) :
    1 / N - 2 / P = M / (N * P) := by
  rw [div_sub_div _ _ hN hP0, div_eq_div_iff (mul_ne_zero hN hP0) (mul_ne_zero hN hP0)]
  subst hP; ring

/-- Mass conservation. -/
theorem balance (N M P : ℚ) (hN : N ≠ 0) (hP : P = 2 * N + M) (hP0 : P ≠ 0) :
    (N - M) * (1 / N - 2 / P) = M * (3 / P - 1 / N) := by
  rw [alg1 N M P hN hP hP0, alg2 N M P hN hP hP0]; ring

theorem tv_eq : tv = m * (3 / (p : ℚ) ^ 4 - 1 / n) := by
  have hN : (n : ℚ) ≠ 0 := by unfold n; norm_num
  have hP0 : (p : ℚ) ^ 4 ≠ 0 := by unfold p; norm_num
  unfold tv
  simp only [abs_pm]
  rw [sum_ite, ← balance n m ((p : ℚ) ^ 4) hN P_eq hP0]
  ring

theorem tv_eq' : tv = (m : ℚ) * ((n : ℚ) - m) / (n * (p : ℚ) ^ 4) := by
  have hN : (n : ℚ) ≠ 0 := by unfold n; norm_num
  have hP0 : (p : ℚ) ^ 4 ≠ 0 := by unfold p; norm_num
  rw [tv_eq, alg1 n m _ hN P_eq hP0]
  ring

theorem tv_lt : tv < 37 / 1000 := by
  rw [tv_eq]; unfold m n p; norm_num

theorem tv_pos : 0 < tv := by
  rw [tv_eq]; unfold m n p; norm_num

theorem r2_eq : r2 = n * (9 * m + 4 * (n - m)) / (p : ℚ) ^ 8 := by
  have hP0 : (p : ℚ) ≠ 0 := by unfold p; norm_num
  unfold r2
  simp only [pm_sq]
  rw [sum_ite]
  field_simp

theorem r2_lt : r2 < 10175 / 10000 := by
  rw [r2_eq]; unfold m n p; norm_num

theorem one_lt_r2 : 1 < r2 := by
  rw [r2_eq]; unfold m n p; norm_num

/-- The max ratio `n * (3 / p ^ 4)` is the existing `ρ`. -/
theorem rho_eq_max_ratio : Nonce.rho = (n : ℝ≥0∞) * (3 / (p : ℝ≥0∞) ^ 4) := by
  rw [Nonce.rho_eq, mul_div_assoc']
  rw [mul_comm]

/-- Rational form of the same: `3 n / p ^ 4 = n * (3 / p ^ 4)`. -/
theorem rho_rat : 3 * (n : ℚ) / (p : ℚ) ^ 4 = n * (3 / (p : ℚ) ^ 4) := by
  ring

/-! ## Sanity: both branches occur -/

example : Fintype.card {d : Dig // encode d = 0} = 3 * p := by
  rw [card_fibre_eq]
  have : (0 : ZMod n).val < m := by
    rw [ZMod.val_zero]; exact m_pos
  rw [if_pos this]; ring

example : ∃ c : ZMod n, Fintype.card {d : Dig // encode d = c} = 2 * p := by
  refine ⟨(m : ZMod n), ?_⟩
  rw [card_fibre_eq, ZMod.val_natCast_of_lt m_lt, if_neg (lt_irrefl _)]
  ring

end Wallet.Refine.NonceDist
