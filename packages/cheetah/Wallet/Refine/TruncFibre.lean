import Wallet.Cheetah.Schnorr
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.ENNReal.Inv

/-!
# Fibres of `trunc-g-order` on 5-limb digests (part A)

`Dig = Fin 5 → Fin p` is the Tip5 digest (five Goldilocks limbs). The deployed challenge map
`trunc-g-order` reads the first four limbs as a base-`p` number and reduces it mod `n`
(`Wallet.Cheetah.Schnorr.truncGOrder`); the fifth limb is ignored. Since `p ^ 4 < 3 n`, at most
three values below `p ^ 4` are congruent mod `n`, and the fifth limb is free, so every fibre has at
most `3 p` digests. With `|Dig| = p ^ 5` this gives the term `κ / |Dig| = 3 / p ^ 4` of the
nonce analysis.
-/

set_option autoImplicit false

namespace Wallet.Refine

open Wallet.Cheetah Wallet.Cheetah.Curve

/-- `p ^ 4 < 3 n`. -/
theorem p4_lt_three_n : p ^ 4 < 3 * n := by
  unfold p n; norm_num

/-- `2 n < p ^ 4` (so the fibres have size 2 or 3: the bound below is tight in shape). -/
theorem two_n_lt_p4 : 2 * n < p ^ 4 := by
  unfold p n; norm_num

theorem p_pos : 0 < p := by unfold p; norm_num

theorem n_pos : 0 < n := by unfold n; norm_num

instance : NeZero n := ⟨n_pos.ne'⟩

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

/-- Tip5 digests: five limbs, each `< p`. -/
abbrev Dig := Fin 5 → Fin p

/-- The base-`p` value of the first four limbs. -/
def low4 (d : Dig) : ℕ :=
  (d 0).val + p * (d 1).val + p ^ 2 * (d 2).val + p ^ 3 * (d 3).val

/-- The deployed challenge encoding: `trunc-g-order` of the limbs, as an element of `ZMod n`. -/
def encode (d : Dig) : ZMod n :=
  ((Wallet.Cheetah.Schnorr.truncGOrder (List.ofFn fun i => (d i).val) : ℕ) : ZMod n)

theorem truncGOrder_ofFn (d : Dig) :
    Wallet.Cheetah.Schnorr.truncGOrder (List.ofFn fun i => (d i).val) = low4 d % n := by
  simp [Wallet.Cheetah.Schnorr.truncGOrder, low4, List.ofFn_succ]

theorem encode_eq_iff (d : Dig) (c : ZMod n) : encode d = c ↔ low4 d % n = c.val := by
  rw [encode, truncGOrder_ofFn]
  constructor
  · rintro rfl
    rw [ZMod.val_natCast, Nat.mod_mod]
  · intro h
    rw [← ZMod.natCast_zmod_val c, ← h, ZMod.natCast_mod]

theorem low4_lt (d : Dig) : low4 d < p ^ 4 := by
  have h0 := (d 0).isLt
  have h1 := (d 1).isLt
  have h2 := (d 2).isLt
  have h3 := (d 3).isLt
  have hp := p_pos
  unfold low4
  have e : (d 0).val + p * (d 1).val + p ^ 2 * (d 2).val + p ^ 3 * (d 3).val =
      (d 0).val + p * ((d 1).val + p * ((d 2).val + p * (d 3).val)) := by ring
  rw [e]
  have k3 : (d 2).val + p * (d 3).val < p ^ 2 := by nlinarith
  have k2 : (d 1).val + p * ((d 2).val + p * (d 3).val) < p ^ 3 := by nlinarith
  nlinarith

/-- One base-`p` digit is determined. -/
theorem digit_eq {a a' b b' : ℕ} (ha : a < p) (ha' : a' < p)
    (h : a + p * b = a' + p * b') : a = a' ∧ b = b' := by
  have hp := p_pos
  have hm : (a + p * b) % p = (a' + p * b') % p := by rw [h]
  have hd : (a + p * b) / p = (a' + p * b') / p := by rw [h]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at hm
  rw [Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha,
    Nat.div_eq_of_lt ha'] at hd
  exact ⟨hm, by simpa using hd⟩

/-- `(low4, fifth limb)` determines the digest. -/
theorem low4_fifth_injective : Function.Injective fun d : Dig => (low4 d, d 4) := by
  intro d e h
  simp only [Prod.mk.injEq] at h
  obtain ⟨hl, h4⟩ := h
  have e1 : ∀ x : Dig, low4 x =
      (x 0).val + p * ((x 1).val + p * ((x 2).val + p * (x 3).val)) := by
    intro x; unfold low4; ring
  rw [e1, e1] at hl
  obtain ⟨h0, hl⟩ := digit_eq (d 0).isLt (e 0).isLt hl
  obtain ⟨h1, hl⟩ := digit_eq (d 1).isLt (e 1).isLt hl
  obtain ⟨h2, hl⟩ := digit_eq (d 2).isLt (e 2).isLt hl
  have h3 : (d 3).val = (e 3).val := hl
  funext i
  fin_cases i
  · exact Fin.ext h0
  · exact Fin.ext h1
  · exact Fin.ext h2
  · exact Fin.ext h3
  · exact h4

/-- A value below `3 n` with residue `r` is one of `r`, `r + n`, `r + 2 n`. -/
theorem mem_of_mod_eq {k r : ℕ} (hk : k < 3 * n) (h : k % n = r) :
    k ∈ ({r, r + n, r + 2 * n} : Finset ℕ) := by
  have hq : k / n < 3 := by
    rw [Nat.div_lt_iff_lt_mul n_pos]; linarith
  have hk' : k = r + n * (k / n) := by rw [← h, Nat.mod_add_div]
  generalize k / n = q at hq hk'
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq3 with rfl | rfl | rfl <;> omega

/-- **Fibre bound.** Every fibre of `encode` on `Dig` has at most `3 p` elements. -/
theorem card_fibre_le (c : ZMod n) :
    (Finset.univ.filter fun d : Dig => encode d = c).card ≤ 3 * p := by
  classical
  let T : Finset (ℕ × Fin p) :=
    ({c.val, c.val + n, c.val + 2 * n} : Finset ℕ) ×ˢ Finset.univ
  have hmaps : ∀ d ∈ Finset.univ.filter (fun d : Dig => encode d = c),
      (fun d : Dig => (low4 d, d 4)) d ∈ T := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    simp only [T, Finset.mem_product, Finset.mem_univ, and_true]
    exact mem_of_mod_eq ((low4_lt d).trans p4_lt_three_n) ((encode_eq_iff d c).1 hd)
  have h := Finset.card_le_card_of_injOn _ hmaps
    (fun a _ b _ hab => low4_fifth_injective hab)
  refine h.trans ?_
  simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Finset.card_le_three)

/-- `|Dig| = p ^ 5`. -/
theorem card_dig : Fintype.card Dig = p ^ 5 := by
  simp [Dig]

open scoped ENNReal in
/-- The forking-lemma term: `κ / |Dig| = 3 p / p ^ 5 = 3 / p ^ 4`. -/
theorem kappa_div_card : ((3 * p : ℕ) : ℝ≥0∞) / (Fintype.card Dig : ℝ≥0∞) = 3 / (p : ℝ≥0∞) ^ 4 := by
  rw [card_dig]
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast p_pos.ne'
  have hpt : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  push_cast
  rw [show (p : ℝ≥0∞) ^ 5 = (p : ℝ≥0∞) ^ 4 * p by ring]
  exact ENNReal.mul_div_mul_right _ _ hp0 hpt

end Wallet.Refine
