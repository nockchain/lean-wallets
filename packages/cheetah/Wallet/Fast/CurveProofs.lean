/-
  Wallet/Fast/CurveProofs.lean — refinement of the projective fast curve (`Wallet.Fast.Pt`) to the affine spec
  `Wallet.Cheetah.Curve`.  Mathlib side (imports CurveAlg / FieldBridge).

  HYPOTHESES of the refinement theorems, stated through the spec's own `onCurve`:
    * `Pt.Valid P`   : the limbs of `X Y Z` are canonical (`< p`);
    * `Pt.OnCurve P` : `Curve.onCurve (toAffine P) = true` (identity, or `y² = x³ + x + b` for the affine image).
  `dbl_refines` needs only `Valid`.  `add_refines` needs both `OnCurve` hypotheses only to decide `x₁ = x₂ ⇒ y₁ = ±y₂`
  (the branch `P = Q` vs `P = -Q`).  `verifyStrict` checks `onCurve pk` before any scalar multiplication and `G` is on the
  curve.  `Valid` and `OnCurve` are preserved by `add`/`dbl`/`scal` (spec closure `onCurve_chAdd`/`onCurve_chDouble`).
-/
import Wallet.Fast.CurveAlg
import Wallet.Fast.Curve
set_option autoImplicit false

namespace Wallet.Fast

namespace Pt
def Valid (P : Pt) : Prop := F6.Valid P.X ∧ F6.Valid P.Y ∧ F6.Valid P.Z
def OnCurve (P : Pt) : Prop := Cheetah.Curve.onCurve P.toAffine = true
end Pt

namespace CP
open FB

theorem v_add {f g : F6} (hf : F6.Valid f) (hg : F6.Valid g) : F6.Valid (F6.add f g) := (F6.add_refines f g hf hg).2
theorem v_sub {f g : F6} (hf : F6.Valid f) (hg : F6.Valid g) : F6.Valid (F6.sub f g) := (F6.sub_refines f g hf hg).2
theorem v_neg {f : F6} (hf : F6.Valid f) : F6.Valid (F6.neg f) := (F6.neg_refines f hf).2
theorem v_mul {f g : F6} (hf : F6.Valid f) (hg : F6.Valid g) : F6.Valid (F6.mul f g) := (F6.mul_refines f g hf hg).2
theorem v_square {f : F6} (hf : F6.Valid f) : F6.Valid (F6.square f) := (F6.square_refines f hf).2
theorem v_inv {f : F6} (hf : F6.Valid f) : F6.Valid (F6.inv f) := (F6.inv_refines f hf).2

theorem dU_inf (A : Cheetah.Pt) : (Cheetah.Curve.chDoubleUnsafe A).inf = false := rfl
theorem aU_inf (A B : Cheetah.Pt) : (Cheetah.Curve.chAddUnsafe A B).inf = false := rfl

/-! ### `toAffine` -/

theorem toAffine_zero {P : Pt} (h : P.Z.beq F6.zero = true) : P.toAffine = Cheetah.Curve.id := by
  unfold Pt.toAffine; rw [if_pos h]

theorem toAffine_ne {P : Pt} (h : P.Z.beq F6.zero = false) :
    P.toAffine = ⟨(F6.mul P.X (F6.inv P.Z)).toSpec, (F6.mul P.Y (F6.inv P.Z)).toSpec, false⟩ := by
  unfold Pt.toAffine; rw [if_neg (by simp [h])]

theorem inf_beq : Pt.inf.Z.beq F6.zero = true := beq_iff.2 rfl

theorem fe_Z_ne {P : Pt} (hv : P.Valid) (h : P.Z.beq F6.zero = false) : fe P.Z ≠ 0 := by
  intro h0
  have := (beq_zero_fe hv.2.2).2 h0
  rw [h] at this
  exact Bool.false_ne_true this

theorem aff_facts {P : Pt} (hv : P.Valid) (hz : P.Z.beq F6.zero = false) :
    P.toAffine.inf = false ∧ ev P.toAffine.x = fe P.X * (fe P.Z)⁻¹ ∧ ev P.toAffine.y = fe P.Y * (fe P.Z)⁻¹ ∧
      SBP P.toAffine := by
  obtain ⟨hX, hY, hZ⟩ := hv
  have hi := v_inv hZ
  rw [toAffine_ne hz]
  refine ⟨rfl, ?_, ?_, SB_toSpec (v_mul hX hi), SB_toSpec (v_mul hY hi)⟩
  · show fe (F6.mul P.X (F6.inv P.Z)) = _
    rw [fe_mul hX hi, FB.fe_inv hZ]
  · show fe (F6.mul P.Y (F6.inv P.Z)) = _
    rw [fe_mul hY hi, FB.fe_inv hZ]

theorem SBP_aff {P : Pt} (hv : P.Valid) : SBP P.toAffine := by
  cases hz : P.Z.beq F6.zero
  · exact (aff_facts hv hz).2.2.2
  · rw [toAffine_zero hz]; exact SBP_id

/-! ### Doubling -/

theorem dblCore_valid {P : Pt} (hv : P.Valid) : (Pt.dblCore P).Valid := by
  obtain ⟨hX, hY, hZ⟩ := hv
  unfold Pt.dblCore Pt.Valid
  simp (config := { maxDischargeDepth := 64 }) only [v_add, v_sub, v_mul, v_square, hX, hY, hZ, and_self]

theorem dblCore_fe {P : Pt} (hv : P.Valid) :
    fe (Pt.dblCore P).X = dblX (fe P.X) (fe P.Y) (fe P.Z) ∧
    fe (Pt.dblCore P).Y = dblY (fe P.X) (fe P.Y) (fe P.Z) ∧
    fe (Pt.dblCore P).Z = dblZ (fe P.Y) (fe P.Z) := by
  obtain ⟨hX, hY, hZ⟩ := hv
  unfold Pt.dblCore
  refine ⟨?_, ?_, ?_⟩ <;>
  simp (config := { maxDischargeDepth := 64 }) only [fe_add, fe_sub, fe_mul, fe_square, v_add, v_sub, v_mul, v_square, hX, hY, hZ, dblX, dblY, dblZ] <;> ring

theorem dbl_valid {P : Pt} (hv : P.Valid) : (Pt.dbl P).Valid := by
  unfold Pt.dbl
  split
  · exact ⟨F6.zero_refines.2, F6.one_refines.2, F6.zero_refines.2⟩
  · exact dblCore_valid hv

theorem dbl_refines {P : Pt} (hv : P.Valid) :
    (Pt.dbl P).toAffine = Cheetah.Curve.chDouble P.toAffine := by
  have hv' := hv
  obtain ⟨hX, hY, hZ⟩ := hv
  by_cases hz : P.Z.beq F6.zero = true
  · have e : Pt.dbl P = Pt.inf := by simp [Pt.dbl, hz]
    rw [e, toAffine_zero inf_beq, toAffine_zero hz]
    simp [Cheetah.Curve.chDouble, Cheetah.Curve.id]
  have hz' : P.Z.beq F6.zero = false := by simpa using hz
  have hZne := fe_Z_ne hv' hz'
  obtain ⟨hAi, hAx, hAy, hAs⟩ := aff_facts hv' hz'
  by_cases hy : P.Y.beq F6.zero = true
  · have e : Pt.dbl P = Pt.inf := by simp [Pt.dbl, hy]
    have hy0 : fe P.Y = 0 := (beq_zero_fe hY).1 hy
    have hAy0 : P.toAffine.y = Cheetah.F6.zero := by
      apply ev_inj hAs.2 SB_zero
      rw [hAy, hy0, zero_mul, ev_zero]
    rw [e, toAffine_zero inf_beq, Cheetah.Curve.chDouble, if_neg (by simp [hAi]), if_pos hAy0]
  have hy' : P.Y.beq F6.zero = false := by simpa using hy
  have hyne : fe P.Y ≠ 0 := by
    intro h0
    have := (beq_zero_fe hY).2 h0
    rw [hy'] at this
    exact Bool.false_ne_true this
  have e : Pt.dbl P = Pt.dblCore P := by simp [Pt.dbl, hz', hy']
  have hAy0 : P.toAffine.y ≠ Cheetah.F6.zero := by
    intro h
    have := congrArg ev h
    rw [hAy, ev_zero] at this
    exact mul_ne_zero hyne (inv_ne_zero hZne) this
  rw [e, Cheetah.Curve.chDouble, if_neg (by simp [hAi]), if_neg hAy0]
  have hv3 := dblCore_valid hv'
  obtain ⟨fx, fy, fz⟩ := dblCore_fe hv'
  have hZ3 : (Pt.dblCore P).Z.beq F6.zero = false := by
    have : ¬ ((Pt.dblCore P).Z.beq F6.zero = true) := by
      intro h
      have := (beq_zero_fe hv3.2.2).1 h
      rw [fz] at this
      exact dblZ_ne two_ne_zero_ext hyne hZne this
    simpa using this
  rw [toAffine_ne hZ3]
  have hi3 := v_inv hv3.2.2
  refine pt_eq ?_ ?_ ?_ ?_ ?_
  · exact ⟨SB_toSpec (v_mul hv3.1 hi3), SB_toSpec (v_mul hv3.2.1 hi3)⟩
  · exact SBP_dU _
  · rw [dU_inf]
  · show fe (F6.mul (Pt.dblCore P).X (F6.inv (Pt.dblCore P).Z)) = _
    rw [fe_mul hv3.1 hi3, FB.fe_inv hv3.2.2, fx, fz, dU_x, hAx, hAy]
    exact dbl_x two_ne_zero_ext hyne hZne
  · show fe (F6.mul (Pt.dblCore P).Y (F6.inv (Pt.dblCore P).Z)) = _
    rw [fe_mul hv3.2.1 hi3, FB.fe_inv hv3.2.2, fy, fz, dU_y, hAx, hAy]
    exact dbl_y two_ne_zero_ext hyne hZne

/-! ### Addition -/

/-- The chord case of `Pt.add`, as a function of `P Q`. -/
abbrev addC (P Q : Pt) : Pt :=
  Pt.addCore (F6.mul P.Z Q.Z) (F6.mul P.X Q.Z) (F6.mul P.Y Q.Z) (F6.mul Q.X P.Z) (F6.mul Q.Y P.Z)

theorem inf_valid' : Pt.inf.Valid := ⟨F6.zero_refines.2, F6.one_refines.2, F6.zero_refines.2⟩

theorem addC_valid {P Q : Pt} (hP : P.Valid) (hQ : Q.Valid) :
    (addC P Q).Valid := by
  obtain ⟨hX, hY, hZ⟩ := hP
  obtain ⟨hX', hY', hZ'⟩ := hQ
  unfold addC Pt.addCore Pt.Valid
  simp (config := { maxDischargeDepth := 64 }) only [v_add, v_sub, v_mul, v_square, hX, hY, hZ, hX', hY', hZ', and_self]

theorem addC_fe {P Q : Pt} (hP : P.Valid) (hQ : Q.Valid) :
    fe (addC P Q).X = addX (fe P.X) (fe P.Y) (fe P.Z) (fe Q.X) (fe Q.Y) (fe Q.Z) ∧
    fe (addC P Q).Y = addY (fe P.X) (fe P.Y) (fe P.Z) (fe Q.X) (fe Q.Y) (fe Q.Z) ∧
    fe (addC P Q).Z = addZ (fe P.X) (fe P.Z) (fe Q.X) (fe Q.Z) := by
  obtain ⟨hX, hY, hZ⟩ := hP
  obtain ⟨hX', hY', hZ'⟩ := hQ
  unfold addC Pt.addCore
  refine ⟨?_, ?_, ?_⟩ <;>
  simp (config := { maxDischargeDepth := 64 }) only [fe_add, fe_sub, fe_mul, fe_square, v_add, v_sub, v_mul, v_square, hX, hY, hZ, hX', hY', hZ',
    addX, addY, addZ] <;> ring

theorem add_valid {P Q : Pt} (hP : P.Valid) (hQ : Q.Valid) : (Pt.add P Q).Valid := by
  by_cases hzP : P.Z.beq F6.zero = true
  · have e : Pt.add P Q = Q := by simp [Pt.add, hzP]
    rw [e]; exact hQ
  by_cases hzQ : Q.Z.beq F6.zero = true
  · have e : Pt.add P Q = P := by simp [Pt.add, hzP, hzQ]
    rw [e]; exact hP
  by_cases hU : (F6.mul P.X Q.Z).beq (F6.mul Q.X P.Z) = true
  · by_cases hS : (F6.mul P.Y Q.Z).beq (F6.neg (F6.mul Q.Y P.Z)) = true
    · have e : Pt.add P Q = Pt.inf := by simp [Pt.add, hzP, hzQ, hU, hS]
      rw [e]; exact inf_valid'
    · have e : Pt.add P Q = Pt.dbl P := by simp [Pt.add, hzP, hzQ, hU, hS]
      rw [e]; exact dbl_valid hP
  · have e : Pt.add P Q = addC P Q := by simp [Pt.add, hzP, hzQ, hU]
    rw [e]; exact addC_valid hP hQ

theorem add_refines {P Q : Pt} (hP : P.Valid) (hQ : Q.Valid) (cP : P.OnCurve) (cQ : Q.OnCurve) :
    (Pt.add P Q).toAffine = Cheetah.Curve.chAdd P.toAffine Q.toAffine := by
  have hP' := hP
  have hQ' := hQ
  obtain ⟨hX, hY, hZ⟩ := hP
  obtain ⟨hX', hY', hZ'⟩ := hQ
  by_cases hzP : P.Z.beq F6.zero = true
  · have e : Pt.add P Q = Q := by simp [Pt.add, hzP]
    rw [e, toAffine_zero hzP]
    simp [Cheetah.Curve.chAdd, Cheetah.Curve.id]
  have hzP' : P.Z.beq F6.zero = false := by simpa using hzP
  by_cases hzQ : Q.Z.beq F6.zero = true
  · have e : Pt.add P Q = P := by simp [Pt.add, hzP', hzQ]
    rw [e, toAffine_zero hzQ]
    have := (aff_facts hP' hzP').1
    simp [Cheetah.Curve.chAdd, Cheetah.Curve.id, this]
  have hzQ' : Q.Z.beq F6.zero = false := by simpa using hzQ
  have hc1 := fe_Z_ne hP' hzP'
  have hc2 := fe_Z_ne hQ' hzQ'
  obtain ⟨hAi, hAx, hAy, hAs⟩ := aff_facts hP' hzP'
  obtain ⟨hBi, hBx, hBy, hBs⟩ := aff_facts hQ' hzQ'
  have eA := ((onCurve_iff hAs.1 hAs.2).1 cP).resolve_left (by simp [hAi])
  have eB := ((onCurve_iff hBs.1 hBs.2).1 cQ).resolve_left (by simp [hBi])
  have hnegI := neg_iff hAs hBs hAi hBi
  have heqI := eq_iff hAs hBs hAi hBi
  rw [hAx, hBx, hAy, hBy] at hnegI heqI
  rw [hAx, hAy] at eA
  rw [hBx, hBy] at eB
  have mU1 := v_mul hX hZ'
  have mU2 := v_mul hX' hZ
  have mS1 := v_mul hY hZ'
  have mS2 := v_mul hY' hZ
  have hUiff : (F6.mul P.X Q.Z).beq (F6.mul Q.X P.Z) = true ↔
      fe P.X * (fe P.Z)⁻¹ = fe Q.X * (fe Q.Z)⁻¹ := by
    rw [beq_fe mU1 mU2, fe_mul hX hZ', fe_mul hX' hZ]
    exact proj_eq_iff hc1 hc2
  have hSiff : (F6.mul P.Y Q.Z).beq (F6.neg (F6.mul Q.Y P.Z)) = true ↔
      fe P.Y * (fe P.Z)⁻¹ = -(fe Q.Y * (fe Q.Z)⁻¹) := by
    rw [beq_fe mS1 (v_neg mS2), fe_neg mS2, fe_mul hY hZ', fe_mul hY' hZ]
    exact proj_neg_iff hc1 hc2
  rw [Cheetah.Curve.chAdd, if_neg (by simp [hAi]), if_neg (by simp [hBi])]
  by_cases hU : (F6.mul P.X Q.Z).beq (F6.mul Q.X P.Z) = true
  · have hx := hUiff.1 hU
    by_cases hS : (F6.mul P.Y Q.Z).beq (F6.neg (F6.mul Q.Y P.Z)) = true
    · have e : Pt.add P Q = Pt.inf := by simp [Pt.add, hzP', hzQ', hU, hS]
      rw [e, toAffine_zero inf_beq, if_pos (hnegI.2 ⟨hx, hSiff.1 hS⟩)]
    · have e : Pt.add P Q = Pt.dbl P := by simp [Pt.add, hzP', hzQ', hU, hS]
      have hne : ¬ (P.toAffine = Cheetah.Curve.chNeg Q.toAffine) := fun h => hS (hSiff.2 (hnegI.1 h).2)
      have heq : P.toAffine = Q.toAffine := by
        apply heqI.2
        refine ⟨hx, ?_⟩
        rcases y_dichotomy eA eB hx with h | h
        · exact h
        · exact absurd (hSiff.2 h) hS
      rw [e, if_neg hne, if_pos heq, dbl_refines hP']
  · have hxne : fe P.X * (fe P.Z)⁻¹ ≠ fe Q.X * (fe Q.Z)⁻¹ := fun h => hU (hUiff.2 h)
    have e : Pt.add P Q = addC P Q := by
      simp [Pt.add, hzP', hzQ', hU]
    have hne : ¬ (P.toAffine = Cheetah.Curve.chNeg Q.toAffine) := fun h => hxne (hnegI.1 h).1
    have heq : ¬ (P.toAffine = Q.toAffine) := fun h => hxne (heqI.1 h).1
    rw [if_neg hne, if_neg heq]
    have hv0 : fe Q.X * fe P.Z - fe P.X * fe Q.Z ≠ 0 := by
      intro h0
      apply hU
      rw [beq_fe mU1 mU2, fe_mul hX hZ', fe_mul hX' hZ]
      exact (sub_eq_zero.1 h0).symm
    have hv3 := addC_valid hP' hQ'
    obtain ⟨fx, fy, fz⟩ := addC_fe hP' hQ'
    rw [e]
    have hZ3 : (addC P Q).Z.beq F6.zero = false := by
      have : ¬ ((addC P Q).Z.beq F6.zero = true) := by
        intro h
        have := (beq_zero_fe hv3.2.2).1 h
        rw [fz] at this
        exact addZ_ne hc1 hc2 hv0 this
      simpa using this
    rw [toAffine_ne hZ3]
    have hi3 := v_inv hv3.2.2
    refine pt_eq ?_ ?_ ?_ ?_ ?_
    · exact ⟨SB_toSpec (v_mul hv3.1 hi3), SB_toSpec (v_mul hv3.2.1 hi3)⟩
    · exact SBP_aU _ _
    · rw [aU_inf]
    · show fe (F6.mul _ (F6.inv _)) = _
      rw [fe_mul hv3.1 hi3, FB.fe_inv hv3.2.2, fx, fz, aU_x, hAx, hBx, hAy, hBy]
      exact add_x hc1 hc2 hv0
    · show fe (F6.mul _ (F6.inv _)) = _
      rw [fe_mul hv3.2.1 hi3, FB.fe_inv hv3.2.2, fy, fz, aU_y, hAx, hBx, hAy, hBy]
      exact add_y hc1 hc2 hv0

theorem onC_dbl {P : Pt} (hv : P.Valid) (hc : P.OnCurve) : (Pt.dbl P).OnCurve := by
  unfold Pt.OnCurve
  rw [dbl_refines hv]
  exact onCurve_chDouble (SBP_aff hv) hc

theorem onC_add {P Q : Pt} (hP : P.Valid) (hQ : Q.Valid) (cP : P.OnCurve) (cQ : Q.OnCurve) :
    (Pt.add P Q).OnCurve := by
  unfold Pt.OnCurve
  rw [add_refines hP hQ cP cQ]
  exact onCurve_chAdd (SBP_aff hP) (SBP_aff hQ) cP cQ

/-! ### Scalar multiplication -/

theorem inf_valid : Pt.inf.Valid := ⟨F6.zero_refines.2, F6.one_refines.2, F6.zero_refines.2⟩
theorem inf_onC : Pt.inf.OnCurve := by
  unfold Pt.OnCurve; rw [toAffine_zero inf_beq]; exact onCurve_id

theorem scalAux_refines (k : Nat) : ∀ (acc P : Pt), acc.Valid → P.Valid → acc.OnCurve → P.OnCurve →
    (Pt.scalAux k acc P).Valid ∧ (Pt.scalAux k acc P).OnCurve ∧
      (Pt.scalAux k acc P).toAffine = Cheetah.Curve.chScalAux k acc.toAffine P.toAffine := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro acc P ha hp ca cp
    by_cases hk : k = 0
    · subst hk
      rw [Pt.scalAux, Cheetah.Curve.chScalAux]
      simp only [dite_true]
      exact ⟨ha, ca, by first | rfl | trivial⟩
    · rw [Pt.scalAux, Cheetah.Curve.chScalAux]
      simp only [hk, dite_false]
      have hacc : (if k % 2 = 0 then acc else Pt.add acc P).Valid ∧
          (if k % 2 = 0 then acc else Pt.add acc P).OnCurve ∧
          (if k % 2 = 0 then acc else Pt.add acc P).toAffine =
            (if k % 2 = 0 then acc.toAffine else Cheetah.Curve.chAdd acc.toAffine P.toAffine) := by
        by_cases h : k % 2 = 0
        · simp only [h, if_true]; exact ⟨ha, ca, by first | rfl | trivial⟩
        · simp only [h, if_false]
          exact ⟨add_valid ha hp, onC_add ha hp ca cp, add_refines ha hp ca cp⟩
      by_cases h2 : k / 2 = 0
      · simp only [h2, if_true]
        rw [Cheetah.Curve.chScalAux]
        simp only [dite_true]
        exact hacc
      · simp only [h2, if_false]
        have := ih (k / 2) (by omega) _ (Pt.dbl P) hacc.1 (dbl_valid hp) hacc.2.1 (onC_dbl hp cp)
        rw [dbl_refines hp, hacc.2.2] at this
        exact this

theorem scal_refines {P : Pt} (hv : P.Valid) (hc : P.OnCurve) (k : Nat) :
    (Pt.scal k P).Valid ∧ (Pt.scal k P).OnCurve ∧
      (Pt.scal k P).toAffine = Cheetah.Curve.chScal k P.toAffine := by
  have := scalAux_refines k Pt.inf P inf_valid hv inf_onC hc
  unfold Pt.scal Cheetah.Curve.chScal
  rw [toAffine_zero inf_beq] at this
  exact this

end CP
end Wallet.Fast
