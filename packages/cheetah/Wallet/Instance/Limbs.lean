import Wallet.Instance.Group

/-!
# The deployed point encoding `xy` on the reference Weierstrass points

An element of `Ext = F_p[u]/(u⁶ - 7)` is encoded by the six coefficients of its canonical
representative `x %ₘ sextic` in the basis `1, u, …, u⁵`, low degree first, each as a limb in
`Fin p` (`extLimbs`). On based limb vectors this is exactly the deployed `F6` layout
(`extLimbs_toExt`). A point is `xy = x ++ y` (12 limbs); the identity is encoded as `(0, 1)` with
the `inf` flag dropped (`Schnorr.xy`, `Curve.id`). Injectivity
(`ptLimbs_injective`) uses that `(0, 1)` is not on the curve, since `b = 395 + u ≠ 1`.
-/

set_option autoImplicit false

namespace Wallet.Instance

open Polynomial NockchainTx.Cheetah NockchainTx.Canonical.V1

/-- A base-field element as a Goldilocks limb. -/
def toFinP (z : ZMod prime) : Fin Wallet.Cheetah.p :=
  ⟨z.val, by rw [p_eq]; exact ZMod.val_lt z⟩

theorem toFinP_injective : Function.Injective toFinP := fun _ _ h =>
  ZMod.val_injective _ (congrArg Fin.val h)

/-- The six coefficients of the canonical representative. -/
noncomputable def extCoeffs (x : Ext) (i : Fin 6) : ZMod prime :=
  (AdjoinRoot.modByMonicHom sextic_monic x).coeff i

theorem degree_modByMonicHom_lt (x : Ext) :
    (AdjoinRoot.modByMonicHom sextic_monic x).degree < 6 := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk, ← sextic_degree]
  exact degree_modByMonic_lt f sextic_monic

theorem extCoeffs_injective : Function.Injective extCoeffs := by
  intro x y h
  rw [← AdjoinRoot.mk_leftInverse sextic_monic x, ← AdjoinRoot.mk_leftInverse sextic_monic y]
  congr 1
  ext i
  by_cases hi : i < 6
  · exact congrFun h ⟨i, hi⟩
  · have h6 : ((6 : ℕ) : WithBot ℕ) ≤ (i : WithBot ℕ) := by exact_mod_cast (not_lt.1 hi)
    rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_modByMonicHom_lt x) h6),
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (degree_modByMonicHom_lt y) h6)]

/-- An extension-field element as six limbs. -/
noncomputable def extLimbs (x : Ext) : List (Fin Wallet.Cheetah.p) :=
  List.ofFn fun i => toFinP (extCoeffs x i)

theorem extLimbs_length (x : Ext) : (extLimbs x).length = 6 := by
  simp [extLimbs]

theorem extLimbs_injective : Function.Injective extLimbs := by
  intro x y h
  refine extCoeffs_injective (funext fun i => toFinP_injective ?_)
  exact congrFun (List.ofFn_injective h) i

theorem modByMonicHom_toExt (v : F6) :
    AdjoinRoot.modByMonicHom sextic_monic (toExt v) = toPoly v := by
  have hdeg : (toPoly v).degree < sextic.degree := by
    rw [sextic_degree]; exact toPoly_degree_lt v
  rw [toExt, AdjoinRoot.modByMonicHom_mk]
  exact (modByMonic_eq_self_iff sextic_monic).2 hdeg

/-- The limbs of a based deployed `F6` vector are its limbs: `extLimbs ∘ toExt` is the identity
on the deployed representation. -/
theorem extLimbs_toExt {v : F6} (hv : v.based prime = true) :
    extLimbs (toExt v) =
      List.ofFn fun i => (⟨limb v i, by rw [p_eq]; exact based_limb hv i⟩ : Fin Wallet.Cheetah.p) := by
  unfold extLimbs
  congr 1
  funext i
  apply Fin.ext
  simp only [toFinP, extCoeffs, modByMonicHom_toExt, toPoly_coeff]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (based_limb hv i)]

theorem append_inj6 {a b c d : Ext} (h : extLimbs a ++ extLimbs b = extLimbs c ++ extLimbs d) :
    a = c ∧ b = d := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [extLimbs_length])
  exact ⟨extLimbs_injective h1, extLimbs_injective h2⟩

/-- `xy` on Mathlib points: `x ++ y`, the identity as `(0, 1)`. -/
noncomputable def pointLimbs : CheetahCurveAffine.Point → List (Fin Wallet.Cheetah.p)
  | .zero => extLimbs 0 ++ extLimbs 1
  | .some x y _ => extLimbs x ++ extLimbs y

theorem pointLimbs_length (P : CheetahCurveAffine.Point) : (pointLimbs P).length = 12 := by
  cases P <;> simp [pointLimbs, extLimbs_length]

/-- `b = 395 + u ≠ 1`, so `(0, 1)` is not an affine point of the curve. -/
theorem not_equation_zero_one : ¬ CheetahCurveAffine.Equation 0 1 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [CheetahCurveAffine, cheetahCurve]
  intro h
  have h' : toExt F6.one = toExt curveB := by
    rw [toExt_one, toExt_curveB]; linear_combination h
  have hb : curveB.based prime = true := by
    simp [curveB, Belt6.based, prime_eq]
  have := congrArg Belt6.limb0 (eq_of_toExt_eq one_based hb h')
  norm_num [F6.one, F6.zero, curveB] at this

theorem pointLimbs_injective : Function.Injective pointLimbs := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e
  · rfl
  · obtain ⟨rfl, rfl⟩ := append_inj6 e.symm
    exact absurd h'.1 not_equation_zero_one
  · obtain ⟨rfl, rfl⟩ := append_inj6 e
    exact absurd h.1 not_equation_zero_one
  · obtain ⟨rfl, rfl⟩ := append_inj6 e
    rfl

/-- **The deployed point encoding on `G`**: 12 limbs, injective. -/
noncomputable def ptLimbs (x : G) : List (Fin Wallet.Cheetah.p) := pointLimbs x.1

theorem ptLimbs_length (x : G) : (ptLimbs x).length = 12 := pointLimbs_length _

theorem ptLimbs_injective : Function.Injective ptLimbs :=
  pointLimbs_injective.comp Subtype.val_injective

end Wallet.Instance
