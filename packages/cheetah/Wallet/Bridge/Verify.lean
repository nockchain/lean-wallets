import Wallet.Bridge.Curve
import Wallet.Cheetah.Schnorr

/-!
# Bridge, part 3: `verifyStrict` gives the Mathlib verification equation

* `delta_ne_zero`: the Cheetah curve is elliptic (`Δ = -16 (4 + 27 b²) ≠ 0`), so on-curve points
  are nonsingular; hence `valid_of_onCurve`.
* `xy_eq_pointLimbs`: the deployed hash encoding `Schnorr.xy` of a valid finite point is the
  limb encoding `pointLimbs` (Instance/Limbs) of its Mathlib point.
* `verifyStrict_sound`: if `verifyStrict pk m c s = true` and `pk` has based limbs, then, with
  `A = toPoint pk` and `R = recomputeR pk c s`: `A ≠ 0`, `n • A = 0`, `toPoint R ≠ 0`,
  `s • g = toPoint R + c • A` in Mathlib's point group, and
  `c = truncGOrder (hashVarlen (xy R ++ xy pk ++ m))` with `xy = map val ∘ pointLimbs ∘ toPoint`.
* `verifyStrict_sound_G`: if moreover `A ∈ G = ⟨g⟩`, the same equation in `G` over `ZMod n`
  (`(s : ZMod n) • g = r + (c : ZMod n) • a`), i.e. the verification equation of `deployedLimb`.

Precondition `hpk` (based `pk` limbs): `verifyStrict` checks it (`basedPt`), and
`Wallet.Canon.verifyStrict_based` derives it, so `Wallet.Canon.verifyStrict_sound'` drops it. `A ∈ ⟨g⟩` does not
follow from `[n] pk = O` in this module alone; it needs the `n`-torsion result of `Wallet.Torsion`
(`nTorsion_iff`, used by `verifyStrict_sound_G''`).
-/

set_option autoImplicit false

namespace Wallet.Bridge

open NockchainTx.Cheetah NockchainTx.Canonical.V1
open Wallet.Cheetah (Pt)
open Wallet.Cheetah.Curve (chAdd chNeg chScal onCurve)

/-! ## The curve is elliptic -/

/-- `4 + 27 b²` as a limb vector (`b = 395 + u`). -/
def fourPlus27bSq : F6 :=
  { limb0 := 4212679, limb1 := 21330, limb2 := 27, limb3 := 0, limb4 := 0, limb5 := 0 }

theorem toExt_fourPlus27bSq :
    toExt fourPlus27bSq = 4 + 27 * (395 + AdjoinRoot.root sextic) ^ 2 := by
  rw [toExt_expand]
  norm_num [fourPlus27bSq]
  ring

theorem fourPlus27bSq_ne_zero : toExt fourPlus27bSq ≠ 0 := by
  rw [Ne, toExt_eq_zero_iff (by simp [Belt6.based, fourPlus27bSq, prime_eq])]
  intro h
  have := congrArg Belt6.limb2 h
  norm_num [fourPlus27bSq, F6.zero] at this

theorem delta_eq : cheetahCurve.Δ = -(2 : Ext) ^ 4 * toExt fourPlus27bSq := by
  rw [toExt_fourPlus27bSq]
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, cheetahCurve]
  ring

theorem delta_ne_zero : cheetahCurve.Δ ≠ 0 := by
  rw [delta_eq]
  exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ two_ne_zero_ext)) fourPlus27bSq_ne_zero

/-- Our `onCurve`, on a finite point, is the Mathlib Weierstrass equation. -/
theorem equation_of_onCurve {P : Pt} (hP : onCurve P = true) (hinf : P.inf = false) :
    CheetahCurveAffine.Equation (toExt (conv P.x)) (toExt (conv P.y)) := by
  simp only [onCurve, hinf, Bool.false_or, beq_iff_eq] at hP
  have he := congrArg (fun v => toExt (conv v)) hP
  simp only [toExt_conv_mul, conv_square, toExt_square, conv_add, toExt_add, conv_b,
    toExt_curveB] at he
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [CheetahCurveAffine, cheetahCurve]
  linear_combination he

/-- A based point that passes our `onCurve` denotes a Mathlib point. -/
theorem valid_of_onCurve {P : Pt} (hb : (convPt P).based prime = true) (hP : onCurve P = true) :
    Valid P := by
  cases hinf : P.inf
  · have hns : CheetahCurveAffine.Nonsingular (toExt (conv P.x)) (toExt (conv P.y)) :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero delta_ne_zero).1
        (equation_of_onCurve hP hinf)
    refine ⟨.some _ _ hns, hb, ?_⟩
    have hinf' : (convPt P).inf = false := hinf
    simp only [hinf', Bool.false_eq_true, ↓reduceIte]
    exact ⟨hns, rfl⟩
  · refine ⟨0, hb, ?_⟩
    have hinf' : (convPt P).inf = true := hinf
    simp only [hinf', ↓reduceIte]

/-! ## The hash encoding -/

theorem xy_eq_pointLimbs {P : Pt} (hP : Valid P) (hinf : P.inf = false) :
    Wallet.Cheetah.Schnorr.xy P = (Wallet.Instance.pointLimbs (toPoint P)).map Fin.val := by
  have h := curveRel_toPoint hP
  obtain ⟨hb, hrel⟩ := h
  have hinf' : (convPt P).inf = false := hinf
  simp only [hinf', Bool.false_eq_true, ↓reduceIte] at hrel
  obtain ⟨hns, hA⟩ := hrel
  rw [hA, Wallet.Instance.pointLimbs, Wallet.Instance.extLimbs_toExt ((affine_based_iff _).1 hb).1,
    Wallet.Instance.extLimbs_toExt ((affine_based_iff _).1 hb).2]
  simp [Wallet.Cheetah.Schnorr.xy, Wallet.Cheetah.F6.toList, List.ofFn_succ, limb, convPt, conv]

/-! ## Soundness of strict verification -/

theorem toPoint_ne_zero {P : Pt} (hP : Valid P) (hinf : P.inf = false) : toPoint P ≠ 0 := by
  obtain ⟨_, hrel⟩ := curveRel_toPoint hP
  have hinf' : (convPt P).inf = false := hinf
  simp only [hinf', Bool.false_eq_true, ↓reduceIte] at hrel
  obtain ⟨hns, hA⟩ := hrel
  rw [hA]
  exact WeierstrassCurve.Affine.Point.some_ne_zero hns

/-- **Strict verification is the Mathlib Schnorr equation.** -/
theorem verifyStrict_sound {pk : Pt} {m : List Nat} {c s : Nat}
    (hpk : (convPt pk).based prime = true)
    (hv : Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true) :
    Valid pk ∧ toPoint pk ≠ 0 ∧ Wallet.Cheetah.Curve.n • toPoint pk = 0 ∧
      0 < c ∧ c < Wallet.Cheetah.Curve.n ∧ 0 < s ∧ s < Wallet.Cheetah.Curve.n ∧
      toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) ≠ 0 ∧
      s • generatorCurvePoint =
        toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) + c • toPoint pk ∧
      c = Wallet.Cheetah.Schnorr.truncGOrder (Wallet.Tip5.hashVarlen
        ((Wallet.Instance.pointLimbs (toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s))).map
            Fin.val ++ (Wallet.Instance.pointLimbs (toPoint pk)).map Fin.val ++ m)) := by
  simp only [Wallet.Cheetah.Schnorr.verifyStrict, Wallet.Cheetah.Schnorr.verify, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨-, hon⟩, hinf⟩, hn⟩, hRinf⟩, ⟨⟨⟨hc0, hcn⟩, hs0⟩, hsn⟩, hhash⟩ := hv
  have hval : Valid pk := valid_of_onCurve hpk hon
  have hR : Valid (Wallet.Cheetah.Schnorr.recomputeR pk c s) :=
    valid_chAdd (valid_chScal s valid_gen) (valid_chNeg (valid_chScal c hval))
  have hReq : toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) =
      s • generatorCurvePoint - c • toPoint pk := by
    rw [Wallet.Cheetah.Schnorr.recomputeR,
      toPoint_chAdd (valid_chScal s valid_gen) (valid_chNeg (valid_chScal c hval)),
      toPoint_chNeg (valid_chScal c hval), toPoint_chScal s valid_gen, toPoint_chScal c hval,
      toPoint_gen, sub_eq_add_neg]
  refine ⟨hval, toPoint_ne_zero hval hinf, ?_, hc0, hcn, hs0, hsn, toPoint_ne_zero hR hRinf,
    by rw [hReq, sub_add_cancel], ?_⟩
  · rw [← toPoint_chScal _ hval, hn, toPoint_id]
  · rw [← xy_eq_pointLimbs hR hRinf, ← xy_eq_pointLimbs hval hinf]
    exact hhash

/-- The same, inside the deployed group `G = ⟨g⟩` over `ZMod n`, when the key's point lies in `G`
(hypothesis `hG`; `Wallet.Torsion.verifyStrict_pk_mem_G` proves it for every accepted key). -/
theorem verifyStrict_sound_G {pk : Pt} {m : List Nat} {c s : Nat}
    (hpk : (convPt pk).based prime = true)
    (hv : Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true)
    (hG : toPoint pk ∈ AddSubgroup.zmultiples generatorCurvePoint) :
    ∃ r : Wallet.Instance.G, (r : CheetahCurveAffine.Point) =
        toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) ∧ r ≠ 0 ∧
      (s : ZMod Wallet.Cheetah.Curve.n) • Wallet.Instance.g =
        r + (c : ZMod Wallet.Cheetah.Curve.n) • (⟨toPoint pk, hG⟩ : Wallet.Instance.G) ∧
      c = Wallet.Cheetah.Schnorr.truncGOrder (Wallet.Tip5.hashVarlen
        ((Wallet.Instance.ptLimbs r).map Fin.val ++
          (Wallet.Instance.ptLimbs ⟨toPoint pk, hG⟩).map Fin.val ++ m)) := by
  obtain ⟨-, -, -, -, hcn, -, hsn, hR0, heq, hhash⟩ := verifyStrict_sound hpk hv
  set R := toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s)
  have hRG : R ∈ AddSubgroup.zmultiples generatorCurvePoint := by
    have : R = s • generatorCurvePoint - c • toPoint pk := by rw [heq, add_sub_cancel_right]
    rw [this]
    exact AddSubgroup.sub_mem _ (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples _) _)
      (AddSubgroup.nsmul_mem _ hG _)
  refine ⟨⟨R, hRG⟩, rfl, fun h => hR0 (congrArg Subtype.val h), ?_, hhash⟩
  apply Subtype.ext
  rw [AddSubgroup.coe_add, Wallet.Instance.smul_eq_val_nsmul, Wallet.Instance.smul_eq_val_nsmul,
    ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hsn, Nat.mod_eq_of_lt hcn,
    AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul]
  exact heq

end Wallet.Bridge
