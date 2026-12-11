import Wallet.Canon.Canon

/-!
# Torsion: the rational `n`-torsion of Cheetah is `⟨G⟩`

Elementary route, no Weil pairing and no point count:

* `card_point_le`: `#E(F_q) ≤ 2 (q + 1)` with `q = p⁶`, since the `x`-coordinate map
  `E(F_q) → Option F_q` (`O ↦ none`) has fibres of size `≤ 2` (`{P, -P}`, Mathlib's `Y_eq_of_X_eq`).
* `two_card_lt_sq`: `2 (q + 1) < n²` (numerals: `q ≈ 2³⁸⁴`, `n ≈ 2²⁵⁵`).
* `nTorsion_mem_zmultiples`: if `n • P = 0` and `P ∉ H = ⟨G⟩`, then `P + H` has order `n` in `E/H`, so
  `n² = #H · n ≤ #H · #(E/H) = #E ≤ 2 (q + 1) < n²`, a contradiction.

Consequences: `verifyStrict_pk_mem_G` (an accepted key lies in `⟨G⟩`), and `verifyStrict_sound_G''`, the
statement of `Wallet.Canon.verifyStrict_sound_G'` with hypothesis `hG` discharged.
-/

set_option autoImplicit false

namespace Wallet.Torsion

open NockchainTx.Cheetah NockchainTx.Canonical.V1
open Wallet.Cheetah (Pt)
open Wallet.Bridge
open WeierstrassCurve.Affine

/-! ## The point group is finite, of size at most `2 (q + 1)` -/

/-- Coordinates of a point (`none` for the point at infinity). -/
def coords : CheetahCurveAffine.Point → Option (Ext × Ext)
  | .zero => none
  | .some x y _ => some (x, y)

theorem coords_injective : Function.Injective coords := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hc
  · rfl
  · exact absurd hc (by simp [coords])
  · exact absurd hc (by simp [coords])
  · simp only [coords, Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rfl

instance finite_point : Finite CheetahCurveAffine.Point :=
  Finite.of_injective coords coords_injective

/-- The `x`-coordinate (`none` for the point at infinity). -/
def xCoord : CheetahCurveAffine.Point → Option Ext
  | .zero => none
  | .some x _ _ => some x

/-- A fibre of `xCoord` is contained in `{P, -P}`. -/
theorem eq_or_eq_neg_of_xCoord_eq {P Q : CheetahCurveAffine.Point} (h : xCoord Q = xCoord P) :
    Q = P ∨ Q = -P := by
  rcases P with _ | ⟨x, y, hP⟩ <;> rcases Q with _ | ⟨x', y', hQ⟩
  · exact Or.inl rfl
  · exact absurd h (by simp [xCoord])
  · exact absurd h (by simp [xCoord])
  · simp only [xCoord, Option.some.injEq] at h
    subst h
    rcases Y_eq_of_X_eq hQ.1 hP.1 rfl with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by rw [Point.neg_some])

theorem card_point_le : Nat.card CheetahCurveAffine.Point ≤ 2 * (prime ^ 6 + 1) := by
  classical
  let _ : Fintype CheetahCurveAffine.Point := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine (Finset.card_le_mul_card_image (f := xCoord) Finset.univ 2 ?_).trans ?_
  · intro b hb
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hb
    calc (Finset.univ.filter fun Q => xCoord Q = xCoord P).card
        ≤ ({P, -P} : Finset CheetahCurveAffine.Point).card := by
          apply Finset.card_le_card
          intro Q hQ
          rcases eq_or_eq_neg_of_xCoord_eq (Finset.mem_filter.1 hQ).2 with rfl | rfl <;> simp
      _ ≤ 2 := Finset.card_le_two
  · gcongr
    calc (Finset.univ.image xCoord).card ≤ (Finset.univ : Finset (Option Ext)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = prime ^ 6 + 1 := by rw [Finset.card_univ, Fintype.card_option, card_ext]

/-- `2 (q + 1) < n²`: the curve has fewer than `n²` points. -/
theorem two_card_lt_sq : 2 * (prime ^ 6 + 1) < groupOrder * groupOrder := by
  simp only [prime, NockchainTx.Tip5.prime, groupOrder]
  norm_num

/-! ## The `n`-torsion is `⟨G⟩` -/

/-- **Every rational `n`-torsion point of Cheetah lies in `⟨G⟩`.** -/
theorem nTorsion_mem_zmultiples (P : CheetahCurveAffine.Point) (hP : groupOrder • P = 0) :
    P ∈ AddSubgroup.zmultiples generatorCurvePoint := by
  have : Fact (Nat.Prime groupOrder) := ⟨groupOrder_prime⟩
  by_contra hPH
  set H := AddSubgroup.zmultiples generatorCurvePoint
  have hH : Nat.card H = groupOrder := by
    rw [Nat.card_zmultiples, generator_exact_order]
  have hord : addOrderOf (QuotientAddGroup.mk P : CheetahCurveAffine.Point ⧸ H) = groupOrder := by
    apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, hP, QuotientAddGroup.mk_zero]
    · rwa [Ne, QuotientAddGroup.eq_zero_iff]
  have hq : groupOrder ≤ Nat.card (CheetahCurveAffine.Point ⧸ H) := hord ▸ addOrderOf_le_card
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  rw [hH] at hcard
  have : groupOrder * groupOrder ≤ Nat.card CheetahCurveAffine.Point := by
    rw [hcard]; exact Nat.mul_le_mul_right _ hq
  exact absurd (this.trans card_point_le) (not_le.2 two_card_lt_sq)

/-- The `n`-torsion subgroup equals `⟨G⟩`. -/
theorem nTorsion_iff (P : CheetahCurveAffine.Point) :
    groupOrder • P = 0 ↔ P ∈ AddSubgroup.zmultiples generatorCurvePoint := by
  refine ⟨nTorsion_mem_zmultiples P, ?_⟩
  rintro ⟨k, rfl⟩
  rw [smul_comm, ← generator_exact_order, addOrderOf_nsmul_eq_zero, smul_zero]

/-! ## `hG` discharged for the strict verifier -/

/-- An accepted key lies in `⟨G⟩`. -/
theorem verifyStrict_pk_mem_G {pk : Pt} {m : List Nat} {c s : Nat}
    (hv : Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true) :
    toPoint pk ∈ AddSubgroup.zmultiples generatorCurvePoint :=
  nTorsion_mem_zmultiples _ (Wallet.Canon.verifyStrict_sound' hv).2.2.1

/-- `Wallet.Canon.verifyStrict_sound_G'` without the hypothesis `hG`. -/
theorem verifyStrict_sound_G'' {pk : Pt} {m : List Nat} {c s : Nat}
    (hv : Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true) :
    ∃ r : Wallet.Instance.G, (r : CheetahCurveAffine.Point) =
        toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) ∧ r ≠ 0 ∧
      (s : ZMod Wallet.Cheetah.Curve.n) • Wallet.Instance.g =
        r + (c : ZMod Wallet.Cheetah.Curve.n) •
          (⟨toPoint pk, verifyStrict_pk_mem_G hv⟩ : Wallet.Instance.G) ∧
      c = Wallet.Cheetah.Schnorr.truncGOrder (Wallet.Tip5.hashVarlen
        ((Wallet.Instance.ptLimbs r).map Fin.val ++
          (Wallet.Instance.ptLimbs ⟨toPoint pk, verifyStrict_pk_mem_G hv⟩).map Fin.val ++ m)) :=
  Wallet.Canon.verifyStrict_sound_G' hv (verifyStrict_pk_mem_G hv)

end Wallet.Torsion
