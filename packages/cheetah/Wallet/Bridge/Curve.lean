import Wallet.Bridge.Field

/-!
# Bridge, part 2: our `chAdd`/`chDouble`/`chScal` are the reference evaluator and
act as Mathlib's point group

* `doubleWith_convPt`, `addWith_convPt_of_curveRel`, `scalarLoop_convPt`: on based (resp. related)
  points the reference fallible affine evaluator with the Fermat inverse returns `.ok` of our result.
* `curveRel_chAdd`, `curveRel_chDouble`, `curveRel_chNeg`, `curveRel_chScal`: our results satisfy
  the reference `CurveRel` with the Mathlib sum / double / negation / multiple.
* `toPoint`, `toPoint_chScal`: `toPoint (chScal k P) = k • toPoint P` for every `Valid P`.
-/

set_option autoImplicit false

namespace Wallet.Bridge

open NockchainTx.Cheetah NockchainTx.Canonical.V1
open Wallet.Cheetah (Pt)
open Wallet.Cheetah.Curve (chAdd chDouble chNeg chScal chScalAux chAddUnsafe chDoubleUnsafe)

/-- Our affine point as the reference affine point. -/
def convPt (P : Pt) : AffinePoint := ⟨conv P.x, conv P.y, P.inf⟩

theorem convPt_injective : Function.Injective convPt := by
  rintro ⟨x, y, i⟩ ⟨x', y', i'⟩ h
  simp only [convPt, SchnorrPubkey.mk.injEq, conv_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem convPt_id : convPt Wallet.Cheetah.Curve.id = Affine.identity := rfl

theorem convPt_gen : convPt Wallet.Cheetah.Curve.gen = generator := rfl

theorem convPt_neg (P : Pt) : convPt (chNeg P) = Affine.neg (convPt P) := by
  simp only [convPt, chNeg, Affine.neg, conv_neg]

/-! ## Doubling -/

theorem doubleWith_convPt (P : Pt) (hP : (convPt P).based prime = true) :
    Affine.doubleWith Affine.fermatInverse (convPt P) = .ok (convPt (chDouble P)) := by
  have hy : (conv P.y).based prime = true := ((affine_based_iff _).1 hP).2
  rw [affine_doubleWith_eq]
  unfold chDouble
  cases hinf : P.inf
  · have hinf' : (convPt P).inf = false := hinf
    by_cases hy0 : P.y = Wallet.Cheetah.F6.zero
    · have : (convPt P).y = F6.zero := by simp only [convPt, hy0]; rfl
      simp only [hinf', this, Bool.false_or, decide_true, ↓reduceIte, Bool.false_eq_true, hy0]
      rfl
    · have hy0' : (convPt P).y ≠ F6.zero := by
        intro e; exact hy0 (conv_injective (e.trans conv_zero.symm))
      have hyf : toExt (conv P.y) ≠ 0 := fun e => hy0' ((toExt_eq_zero_iff hy).1 e)
      have hden : F6.scale 2 (convPt P).y ≠ F6.zero := by
        intro e
        have := (toExt_eq_zero_iff (scale_based _ _)).2 e
        rw [toExt_scale, Nat.cast_ofNat] at this
        exact mul_ne_zero two_ne_zero_ext hyf this
      simp only [hinf', hy0', hden, Bool.false_or, decide_false, ↓reduceIte, Bool.false_eq_true,
        hy0]
      simp only [convPt, chDoubleUnsafe, conv_sub, conv_mul, conv_square, conv_div, conv_add,
        conv_scal, conv_one]
  · have hinf' : (convPt P).inf = true := hinf
    simp only [hinf', Bool.true_or, ↓reduceIte]
    rfl

/-! ## Negation on the curve -/

theorem curveRel_chNeg {P : Pt} {A : CheetahCurveAffine.Point} (h : CurveRel (convPt P) A) :
    CurveRel (convPt (chNeg P)) (-A) := by
  rw [convPt_neg]
  obtain ⟨hb, hrel⟩ := h
  refine ⟨affine_neg_based hb, ?_⟩
  cases hinf : (convPt P).inf
  · obtain ⟨hns, rfl⟩ := by simpa [hinf] using hrel
    have hneg : toExt (Affine.neg (convPt P)).y =
        CheetahCurveAffine.negY (toExt (convPt P).x) (toExt (convPt P).y) := by
      simp [Affine.neg, toExt_neg, CheetahCurveAffine, cheetahCurve, WeierstrassCurve.Affine.negY]
    have hx : (Affine.neg (convPt P)).x = (convPt P).x := rfl
    have hinf2 : (Affine.neg (convPt P)).inf = false := hinf
    simp only [hinf2, Bool.false_eq_true, ↓reduceIte, WeierstrassCurve.Affine.Point.neg_some]
    rw [hx, hneg]
    exact ⟨_, rfl⟩
  · have hA : A = 0 := by simpa [hinf] using hrel
    have hinf2 : (Affine.neg (convPt P)).inf = true := hinf
    simp [hinf2, hA]

/-! ## Addition -/

/-- On based points with the same `x` on the curve, the points are equal or opposite. -/
theorem eq_or_eq_neg_of_x_eq {P Q : Pt} {A B : CheetahCurveAffine.Point}
    (hP : CurveRel (convPt P) A) (hQ : CurveRel (convPt Q) B) (hPi : P.inf = false)
    (hQi : Q.inf = false) (hx : P.x = Q.x) : P = Q ∨ P = chNeg Q := by
  obtain ⟨hPb, hPr⟩ := hP
  obtain ⟨hQb, hQr⟩ := hQ
  have hPi' : (convPt P).inf = false := hPi
  have hQi' : (convPt Q).inf = false := hQi
  obtain ⟨hPns, -⟩ := by simpa [hPi'] using hPr
  obtain ⟨hQns, -⟩ := by simpa [hQi'] using hQr
  have hPe := hPns.1
  have hQe := hQns.1
  rw [WeierstrassCurve.Affine.equation_iff] at hPe hQe
  simp only [CheetahCurveAffine, cheetahCurve, zero_mul, add_zero] at hPe hQe
  have hPy := ((affine_based_iff _).1 hPb).2
  have hQy := ((affine_based_iff _).1 hQb).2
  have hxx : toExt (conv P.x) = toExt (conv Q.x) := by rw [hx]
  have hsq : (toExt (conv P.y) - toExt (conv Q.y)) * (toExt (conv P.y) + toExt (conv Q.y)) = 0 := by
    simp only [convPt] at hPe hQe
    rw [hxx] at hPe
    linear_combination hPe - hQe
  obtain ⟨px, py, pi⟩ := P
  obtain ⟨qx, qy, qi⟩ := Q
  simp only at hPi hQi hx hPy hQy hsq
  subst hPi hQi hx
  rcases mul_eq_zero.1 hsq with h | h
  · left
    have : conv py = conv qy := (based_eq_iff hPy hQy).2 (sub_eq_zero.1 h)
    rw [conv_inj.1 this]
  · right
    have : conv py = conv (Wallet.Cheetah.F6.neg qy) := by
      rw [conv_neg]
      refine (based_eq_iff hPy (neg_based _)).2 ?_
      rw [toExt_neg]
      exact eq_neg_of_add_eq_zero_left h
    rw [conv_inj.1 this]
    rfl

theorem addWith_convPt_of_curveRel {P Q : Pt} {A B : CheetahCurveAffine.Point}
    (hP : CurveRel (convPt P) A) (hQ : CurveRel (convPt Q) B) :
    Affine.addWith Affine.fermatInverse (convPt P) (convPt Q) = .ok (convPt (chAdd P Q)) := by
  have hPb := hP.1
  have hQb := hQ.1
  rw [affine_addWith_eq]
  unfold chAdd
  cases hPi : P.inf
  · have hPi' : (convPt P).inf = false := hPi
    cases hQi : Q.inf
    · have hQi' : (convPt Q).inf = false := hQi
      rw [if_neg (show ¬ ((convPt P).inf = true) by simp [hPi']),
        if_neg (show ¬ ((convPt Q).inf = true) by simp [hQi']),
        if_neg (show ¬ (false = true) by simp), if_neg (show ¬ (false = true) by simp)]
      have hneg : convPt P = Affine.neg (convPt Q) ↔ P = chNeg Q := by
        rw [← convPt_neg]; exact convPt_injective.eq_iff
      have heq : convPt P = convPt Q ↔ P = Q := convPt_injective.eq_iff
      by_cases h1 : P = chNeg Q
      · rw [if_pos (hneg.2 h1), if_pos h1]; rfl
      · rw [if_neg (fun e => h1 (hneg.1 e)), if_neg h1]
        by_cases h2 : P = Q
        · rw [if_pos (heq.2 h2), if_pos h2]
          exact doubleWith_convPt P hPb
        · rw [if_neg (fun e => h2 (heq.1 e)), if_neg h2]
          have hx : P.x ≠ Q.x := fun e =>
            (eq_or_eq_neg_of_x_eq hP hQ hPi hQi e).elim h2 h1
          have hPx := ((affine_based_iff _).1 hPb).1
          have hQx := ((affine_based_iff _).1 hQb).1
          have hden : F6.sub (convPt P).x (convPt Q).x ≠ F6.zero := by
            intro e
            apply hx
            rw [based_eq_iff (sub_based _ _) zero_based, toExt_sub, toExt_zero, sub_eq_zero,
              ← based_eq_iff hPx hQx] at e
            exact conv_inj.1 e
          rw [if_neg hden]
          simp only [convPt, chAddUnsafe, conv_sub, conv_mul, conv_square, conv_div, conv_add]
    · have hQi' : (convPt Q).inf = true := hQi
      simp only [hPi', hQi', Bool.false_eq_true, ↓reduceIte]
  · have hPi' : (convPt P).inf = true := hPi
    simp only [hPi', ↓reduceIte]

theorem curveRel_chAdd {P Q : Pt} {A B : CheetahCurveAffine.Point}
    (hP : CurveRel (convPt P) A) (hQ : CurveRel (convPt Q) B) :
    CurveRel (convPt (chAdd P Q)) (A + B) :=
  curveRel_add hP hQ (addWith_convPt_of_curveRel hP hQ)

theorem curveRel_chDouble {P : Pt} {A : CheetahCurveAffine.Point} (hP : CurveRel (convPt P) A) :
    CurveRel (convPt (chDouble P)) (A + A) :=
  curveRel_double hP (doubleWith_convPt P hP.1)

/-! ## Scalar multiplication -/

/-- Our double-and-add loop is the reference affine loop, step for step, and never bails on related
points. -/
theorem scalarLoop_convPt (k : Nat) {acc P : Pt} {C B : CheetahCurveAffine.Point}
    (hc : CurveRel (convPt acc) C) (hb : CurveRel (convPt P) B) :
    Affine.scalarLoop Affine.fermatInverse k (convPt P) (convPt acc) =
        .ok (convPt (chScalAux k acc P)) ∧
      CurveRel (convPt (chScalAux k acc P)) (curveScalarLoop k B C) := by
  induction k using Nat.strong_induction_on generalizing acc P C B with
  | _ k ih =>
    rw [Affine.scalarLoop, chScalAux, curveScalarLoop]
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceIte, ↓reduceDIte]
      exact ⟨trivial, hc⟩
    · simp only [h0, ↓reduceIte, ↓reduceDIte]
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num)
      have hd := doubleWith_convPt P hb.1
      by_cases heven : k % 2 = 0
      · simp only [heven, ↓reduceIte, except_bind_ok, hd]
        exact ih _ hlt hc (curveRel_chDouble hb)
      · simp only [heven, ↓reduceIte, addWith_convPt_of_curveRel hc hb, except_bind_ok, hd]
        exact ih _ hlt (curveRel_chAdd hc hb) (curveRel_chDouble hb)

theorem scalarWith_convPt (k : Nat) {P : Pt} {B : CheetahCurveAffine.Point}
    (hb : CurveRel (convPt P) B) :
    Affine.scalarWith Affine.fermatInverse k (convPt P) = .ok (convPt (chScal k P)) :=
  (scalarLoop_convPt k (acc := Wallet.Cheetah.Curve.id) curveRel_identity hb).1

theorem curveRel_chScal (k : Nat) {P : Pt} {B : CheetahCurveAffine.Point}
    (hb : CurveRel (convPt P) B) : CurveRel (convPt (chScal k P)) (k • B) := by
  have h := (scalarLoop_convPt k (acc := Wallet.Cheetah.Curve.id) curveRel_identity hb).2
  rwa [curveScalarLoop_eq, add_zero] at h

/-! ## The Mathlib point of an executable point -/

/-- `P` denotes a Mathlib point: based limbs, and on the curve (nonsingular) unless `inf`. -/
def Valid (P : Pt) : Prop := ∃ A, CurveRel (convPt P) A

/-- The Mathlib point denoted by `P` (`0` when `P` is not `Valid`). -/
noncomputable def toPoint (P : Pt) : CheetahCurveAffine.Point := by
  classical
  exact if h : Valid P then h.choose else 0

theorem toPoint_eq {P : Pt} {A : CheetahCurveAffine.Point} (h : CurveRel (convPt P) A) :
    toPoint P = A := by
  have hv : Valid P := ⟨A, h⟩
  unfold toPoint
  rw [dif_pos hv]
  exact curveRel_unique hv.choose_spec h

theorem curveRel_toPoint {P : Pt} (h : Valid P) : CurveRel (convPt P) (toPoint P) := by
  obtain ⟨A, hA⟩ := h
  rwa [toPoint_eq hA]

theorem valid_gen : Valid Wallet.Cheetah.Curve.gen := ⟨_, curveRel_generator⟩

theorem toPoint_gen : toPoint Wallet.Cheetah.Curve.gen = generatorCurvePoint :=
  toPoint_eq curveRel_generator

theorem valid_id : Valid Wallet.Cheetah.Curve.id := ⟨_, curveRel_identity⟩

theorem toPoint_id : toPoint Wallet.Cheetah.Curve.id = 0 := toPoint_eq curveRel_identity

theorem valid_chAdd {P Q : Pt} (hP : Valid P) (hQ : Valid Q) : Valid (chAdd P Q) :=
  ⟨_, curveRel_chAdd (curveRel_toPoint hP) (curveRel_toPoint hQ)⟩

theorem toPoint_chAdd {P Q : Pt} (hP : Valid P) (hQ : Valid Q) :
    toPoint (chAdd P Q) = toPoint P + toPoint Q :=
  toPoint_eq (curveRel_chAdd (curveRel_toPoint hP) (curveRel_toPoint hQ))

theorem valid_chNeg {P : Pt} (hP : Valid P) : Valid (chNeg P) :=
  ⟨_, curveRel_chNeg (curveRel_toPoint hP)⟩

theorem toPoint_chNeg {P : Pt} (hP : Valid P) : toPoint (chNeg P) = -toPoint P :=
  toPoint_eq (curveRel_chNeg (curveRel_toPoint hP))

theorem toPoint_chDouble {P : Pt} (hP : Valid P) : toPoint (chDouble P) = 2 • toPoint P := by
  rw [toPoint_eq (curveRel_chDouble (curveRel_toPoint hP)), two_nsmul]

theorem valid_chScal (k : Nat) {P : Pt} (hP : Valid P) : Valid (chScal k P) :=
  ⟨_, curveRel_chScal k (curveRel_toPoint hP)⟩

/-- **`chScal` is scalar multiplication in Mathlib's point group.** -/
theorem toPoint_chScal (k : Nat) {P : Pt} (hP : Valid P) : toPoint (chScal k P) = k • toPoint P :=
  toPoint_eq (curveRel_chScal k (curveRel_toPoint hP))

/-- Inside the deployed group `G = ⟨g⟩` (Instance/Group): `chScal k gen` is `(k : ZMod n) • g`. -/
theorem toPoint_chScal_gen (k : Nat) :
    toPoint (chScal k Wallet.Cheetah.Curve.gen) =
      (((k : ZMod Wallet.Cheetah.Curve.n) • Wallet.Instance.g : Wallet.Instance.G) :
        CheetahCurveAffine.Point) := by
  rw [toPoint_chScal k valid_gen, toPoint_gen, Wallet.Instance.smul_eq_val_nsmul, ZMod.val_natCast,
    AddSubgroup.coe_nsmul]
  show k • generatorCurvePoint = (k % Wallet.Cheetah.Curve.n) • generatorCurvePoint
  conv_lhs => rw [← Nat.mod_add_div k Wallet.Cheetah.Curve.n]
  rw [add_nsmul, mul_nsmul, n_eq_groupOrder, generator_groupOrder_nsmul, nsmul_zero, add_zero]

end Wallet.Bridge
