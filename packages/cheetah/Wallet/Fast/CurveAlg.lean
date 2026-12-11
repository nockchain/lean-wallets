/-
  Wallet/Fast/CurveAlg.lean — the algebra behind the curve refinement (`CurveProofs`): rational-function identities
  over an arbitrary field, and the spec's curve operations evaluated in `Ext`.  Mathlib side.

  HYPOTHESES of the refinement theorems (all stated in terms of the spec's own `onCurve`):
    * `Pt.Valid P`   : the three limb-vectors of `P` are canonical (`< p` limbs);
    * `Pt.OnCurve P` : `Curve.onCurve (toAffine P) = true` (identity or `y² = x³ + x + b` for the affine image).
  `dbl_refines` needs only `Pt.Valid`.  `add_refines` needs both on-curve hypotheses only to decide `x₁ = x₂ ⇒ y₁ = ±y₂`.
  `verifyStrict` checks `onCurve pk` before any scalar multiplication, and the generator is on the curve.
  Closure: `OnCurve`/`Valid` are preserved by `add`, `dbl` (via the spec closure `onCurve_chAdd`/`onCurve_chDouble`).
  Method: all spec ops evaluate into the field `Ext` (FieldBridge); the rational-function identities are proved once
  over an arbitrary field `K` (`field_simp; ring`, and `linear_combination` for the curve-equation closure).
-/
import Wallet.Fast.F6InvProofs
set_option autoImplicit false

namespace Wallet.Fast
namespace CP
open FB

/-! ## Algebra over an arbitrary field -/
section Alg
variable {K : Type} [Field K]

def dslope (x y : K) : K := (3 * (x * x) + 1) * (2 * y)⁻¹
def dX (x y : K) : K := dslope x y * dslope x y - 2 * x
def dY (x y : K) : K := dslope x y * (x - dX x y) - y
def aslope (x1 y1 x2 y2 : K) : K := (y1 - y2) * (x1 - x2)⁻¹
def aX (x1 y1 x2 y2 : K) : K := aslope x1 y1 x2 y2 * aslope x1 y1 x2 y2 - (x1 + x2)
def aY (x1 y1 x2 y2 : K) : K := aslope x1 y1 x2 y2 * (x1 - aX x1 y1 x2 y2) - y1

theorem dbl_on_curve (b x y : K) (h : y * y = x * (x * x) + x + b) (hy : 2 * y ≠ 0) :
    dY x y * dY x y = dX x y * (dX x y * dX x y) + dX x y + b := by
  have hl : dslope x y * (2 * y) = 3 * (x * x) + 1 := by
    unfold dslope; rw [mul_assoc, inv_mul_cancel₀ hy, mul_one]
  unfold dY dX
  generalize dslope x y = l at hl ⊢
  linear_combination (l ^ 2 - 3 * x) * hl + h

theorem add_on_curve (b x1 y1 x2 y2 : K) (h1 : y1 * y1 = x1 * (x1 * x1) + x1 + b)
    (h2 : y2 * y2 = x2 * (x2 * x2) + x2 + b) (hd : x1 - x2 ≠ 0) :
    aY x1 y1 x2 y2 * aY x1 y1 x2 y2 = aX x1 y1 x2 y2 * (aX x1 y1 x2 y2 * aX x1 y1 x2 y2) + aX x1 y1 x2 y2 + b := by
  have hl : aslope x1 y1 x2 y2 * (x1 - x2) = y1 - y2 := by unfold aslope; field_simp
  unfold aY aX
  generalize aslope x1 y1 x2 y2 = l at hl ⊢
  have key : (x1 - x2) * ((l * (x1 - (l * l - (x1 + x2))) - y1) * (l * (x1 - (l * l - (x1 + x2))) - y1) -
      ((l * l - (x1 + x2)) * ((l * l - (x1 + x2)) * (l * l - (x1 + x2))) + (l * l - (x1 + x2)) + b)) = 0 := by
    linear_combination ((-l ^ 2 + 2 * x1 + x2) * (l * x1 - l * x2 - y1 - y2)) * hl + (l ^ 2 - x1 - 2 * x2) * h1 +
      (-l ^ 2 + 2 * x1 + x2) * h2
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h hd
  · exact sub_eq_zero.1 h

/-- Projective doubling, mirrored on field elements (same expression shapes as `Pt.dblCore`). -/
def dblZ (Y Z : K) : K := (Y * Z + Y * Z) * ((Y * Z + Y * Z) * (Y * Z + Y * Z))
def dblX (X Y Z : K) : K :=
  let w := (X * X + (X * X + X * X)) + Z * Z
  let s := Y * Z + Y * Z
  let B := X * (Y * s) + X * (Y * s)
  (w * w - (B + B)) * s
def dblY (X Y Z : K) : K :=
  let w := (X * X + (X * X + X * X)) + Z * Z
  let s := Y * Z + Y * Z
  let R := Y * s
  let B := X * R + X * R
  let h := w * w - (B + B)
  w * (B - h) - (R * R + R * R)

theorem dblZ_ne (h2 : (2 : K) ≠ 0) {Y Z : K} (hY : Y ≠ 0) (hZ : Z ≠ 0) : dblZ Y Z ≠ 0 := by
  have hs : Y * Z + Y * Z ≠ 0 := by
    have : Y * Z + Y * Z = 2 * (Y * Z) := by ring
    rw [this]; exact mul_ne_zero h2 (mul_ne_zero hY hZ)
  unfold dblZ
  exact mul_ne_zero hs (mul_ne_zero hs hs)

theorem dslope_proj (h2 : (2 : K) ≠ 0) {X Y Z : K} (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    dslope (X * Z⁻¹) (Y * Z⁻¹) = ((3 * (X * X) + Z * Z) * ((Y * Z + Y * Z))⁻¹) := by
  have hs : Y * Z + Y * Z ≠ 0 := by
    have : Y * Z + Y * Z = 2 * (Y * Z) := by ring
    rw [this]; exact mul_ne_zero h2 (mul_ne_zero hY hZ)
  have e : Y * Z + Y * Z = 2 * (Y * Z) := by ring
  unfold dslope
  rw [e]
  rw [e] at hs
  field_simp

theorem dbl_x (h2 : (2 : K) ≠ 0) {X Y Z : K} (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    dblX X Y Z * (dblZ Y Z)⁻¹ = dX (X * Z⁻¹) (Y * Z⁻¹) := by
  have e : Y * Z + Y * Z = 2 * (Y * Z) := by ring
  have hs : 2 * (Y * Z) ≠ 0 := mul_ne_zero h2 (mul_ne_zero hY hZ)
  unfold dX
  rw [dslope_proj h2 hY hZ]
  unfold dblX dblZ
  simp only [e]
  field_simp
  ring

theorem dbl_y (h2 : (2 : K) ≠ 0) {X Y Z : K} (hY : Y ≠ 0) (hZ : Z ≠ 0) :
    dblY X Y Z * (dblZ Y Z)⁻¹ = dY (X * Z⁻¹) (Y * Z⁻¹) := by
  have e : Y * Z + Y * Z = 2 * (Y * Z) := by ring
  have hs : 2 * (Y * Z) ≠ 0 := mul_ne_zero h2 (mul_ne_zero hY hZ)
  have hx := dbl_x h2 hY hZ (X := X)
  unfold dY
  rw [← hx, dslope_proj h2 hY hZ]
  unfold dblY dblZ dblX
  simp only [e]
  field_simp
  ring

/-- Projective chord addition, mirrored (`U1 = X1 Z2`, `U2 = X2 Z1`, `S1 = Y1 Z2`, `S2 = Y2 Z1`). -/
def addZ (X1 Z1 X2 Z2 : K) : K :=
  let v := X2 * Z1 - X1 * Z2
  (v * (v * v)) * (Z1 * Z2)
def addX (X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  let u := Y2 * Z1 - Y1 * Z2
  let v := X2 * Z1 - X1 * Z2
  let R := (v * v) * (X1 * Z2)
  v * (((u * u) * (Z1 * Z2) - v * (v * v)) - (R + R))
def addY (X1 Y1 Z1 X2 Y2 Z2 : K) : K :=
  let u := Y2 * Z1 - Y1 * Z2
  let v := X2 * Z1 - X1 * Z2
  let R := (v * v) * (X1 * Z2)
  let A := ((u * u) * (Z1 * Z2) - v * (v * v)) - (R + R)
  u * (R - A) - (v * (v * v)) * (Y1 * Z2)

theorem addZ_ne {X1 Z1 X2 Z2 : K} (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (hv : X2 * Z1 - X1 * Z2 ≠ 0) :
    addZ X1 Z1 X2 Z2 ≠ 0 := by
  unfold addZ
  exact mul_ne_zero (mul_ne_zero hv (mul_ne_zero hv hv)) (mul_ne_zero hZ1 hZ2)

theorem aslope_proj {X1 Y1 Z1 X2 Y2 Z2 : K} (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (hv : X2 * Z1 - X1 * Z2 ≠ 0) :
    aslope (X1 * Z1⁻¹) (Y1 * Z1⁻¹) (X2 * Z2⁻¹) (Y2 * Z2⁻¹) =
      (Y2 * Z1 - Y1 * Z2) * (X2 * Z1 - X1 * Z2)⁻¹ := by
  have hx : X1 * Z1⁻¹ - X2 * Z2⁻¹ = -(X2 * Z1 - X1 * Z2) * (Z1 * Z2)⁻¹ := by field_simp; ring
  have hy : Y1 * Z1⁻¹ - Y2 * Z2⁻¹ = -(Y2 * Z1 - Y1 * Z2) * (Z1 * Z2)⁻¹ := by field_simp; ring
  unfold aslope
  rw [hx, hy]
  have hz : Z1 * Z2 ≠ 0 := mul_ne_zero hZ1 hZ2
  field_simp

theorem add_x {X1 Y1 Z1 X2 Y2 Z2 : K} (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (hv : X2 * Z1 - X1 * Z2 ≠ 0) :
    addX X1 Y1 Z1 X2 Y2 Z2 * (addZ X1 Z1 X2 Z2)⁻¹ = aX (X1 * Z1⁻¹) (Y1 * Z1⁻¹) (X2 * Z2⁻¹) (Y2 * Z2⁻¹) := by
  unfold aX
  rw [aslope_proj hZ1 hZ2 hv]
  unfold addX addZ
  generalize hvd : X2 * Z1 - X1 * Z2 = v at hv ⊢
  field_simp
  try (subst hvd; ring)

theorem add_y {X1 Y1 Z1 X2 Y2 Z2 : K} (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (hv : X2 * Z1 - X1 * Z2 ≠ 0) :
    addY X1 Y1 Z1 X2 Y2 Z2 * (addZ X1 Z1 X2 Z2)⁻¹ = aY (X1 * Z1⁻¹) (Y1 * Z1⁻¹) (X2 * Z2⁻¹) (Y2 * Z2⁻¹) := by
  have hx := add_x hZ1 hZ2 hv (Y1 := Y1) (Y2 := Y2)
  unfold aY
  rw [← hx, aslope_proj hZ1 hZ2 hv]
  unfold addY addZ addX
  generalize hvd : X2 * Z1 - X1 * Z2 = v at hv ⊢
  field_simp
  try (subst hvd; ring)

theorem proj_eq_iff {a1 c1 a2 c2 : K} (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) :
    a1 * c2 = a2 * c1 ↔ a1 * c1⁻¹ = a2 * c2⁻¹ := by
  constructor
  · intro h
    field_simp
    first | linear_combination h | linear_combination -h
  · intro h
    field_simp at h
    first | linear_combination h | linear_combination -h

theorem proj_neg_iff {a1 c1 a2 c2 : K} (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) :
    a1 * c2 = -(a2 * c1) ↔ a1 * c1⁻¹ = -(a2 * c2⁻¹) := by
  have := proj_eq_iff (a1 := a1) (a2 := -a2) h1 h2
  simpa only [neg_mul] using this

end Alg

/-! ## Spec side, evaluated in `Ext` -/
section SpecSide

abbrev Ext := NockchainTx.Cheetah.Ext

noncomputable abbrev bE : Ext := ev Cheetah.Curve.b

def SBP (A : Cheetah.Pt) : Prop := SB A.x ∧ SB A.y

theorem SBP_id : SBP Cheetah.Curve.id := ⟨SB_zero, SB_one⟩

theorem ev_id_x : ev Cheetah.Curve.id.x = 0 := ev_zero
theorem ev_id_y : ev Cheetah.Curve.id.y = 1 := ev_one

theorem dU_x (A : Cheetah.Pt) : ev (Cheetah.Curve.chDoubleUnsafe A).x = dX (ev A.x) (ev A.y) := by
  simp only [Cheetah.Curve.chDoubleUnsafe, ev_sub, ev_square, ev_div, ev_scal, ev_add, ev_one, dX, dslope,
    Nat.cast_ofNat]

theorem dU_y (A : Cheetah.Pt) : ev (Cheetah.Curve.chDoubleUnsafe A).y = dY (ev A.x) (ev A.y) := by
  simp only [Cheetah.Curve.chDoubleUnsafe, ev_sub, ev_square, ev_div, ev_scal, ev_add, ev_one, ev_mul, dY, dX,
    dslope, Nat.cast_ofNat]

theorem aU_x (A B : Cheetah.Pt) :
    ev (Cheetah.Curve.chAddUnsafe A B).x = aX (ev A.x) (ev A.y) (ev B.x) (ev B.y) := by
  simp only [Cheetah.Curve.chAddUnsafe, ev_sub, ev_square, ev_div, ev_add, aX, aslope]

theorem aU_y (A B : Cheetah.Pt) :
    ev (Cheetah.Curve.chAddUnsafe A B).y = aY (ev A.x) (ev A.y) (ev B.x) (ev B.y) := by
  simp only [Cheetah.Curve.chAddUnsafe, ev_sub, ev_square, ev_div, ev_add, ev_mul, aY, aX, aslope]

theorem SBP_dU (A : Cheetah.Pt) : SBP (Cheetah.Curve.chDoubleUnsafe A) := ⟨SB_sub _ _, SB_sub _ _⟩
theorem SBP_aU (A B : Cheetah.Pt) : SBP (Cheetah.Curve.chAddUnsafe A B) := ⟨SB_sub _ _, SB_sub _ _⟩

theorem onCurve_iff {A : Cheetah.Pt} (hx : SB A.x) (hy : SB A.y) :
    Cheetah.Curve.onCurve A = true ↔
      A.inf = true ∨ ev A.y * ev A.y = ev A.x * (ev A.x * ev A.x) + ev A.x + bE := by
  unfold Cheetah.Curve.onCurve
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      have := congrArg ev h
      simpa only [ev_square, ev_add, ev_mul] using this
  · rintro (h | h)
    · exact Or.inl h
    · right
      apply ev_inj (SB_square _) (SB_add _ _)
      simp only [ev_square, ev_add, ev_mul]
      exact h

theorem pt_eq {A B : Cheetah.Pt} (hA : SBP A) (hB : SBP B) (hi : A.inf = B.inf) (hx : ev A.x = ev B.x)
    (hy : ev A.y = ev B.y) : A = B := by
  obtain ⟨ax, ay, ai⟩ := A
  obtain ⟨bx, by', bi⟩ := B
  have h1 := ev_inj hA.1 hB.1 hx
  have h2 := ev_inj hA.2 hB.2 hy
  simp only at h1 h2 hi
  subst h1 h2 hi
  rfl

theorem neg_iff {A B : Cheetah.Pt} (hA : SBP A) (hB : SBP B) (hiA : A.inf = false) (hiB : B.inf = false) :
    A = Cheetah.Curve.chNeg B ↔ ev A.x = ev B.x ∧ ev A.y = -ev B.y := by
  constructor
  · intro h
    have hx := congrArg (fun P : Cheetah.Pt => ev P.x) h
    have hy := congrArg (fun P : Cheetah.Pt => ev P.y) h
    simp only [Cheetah.Curve.chNeg, ev_neg] at hx hy
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    apply pt_eq (B := Cheetah.Curve.chNeg B) hA ⟨hB.1, SB_neg _⟩
    · simp [Cheetah.Curve.chNeg, hiA, hiB]
    · simpa only [Cheetah.Curve.chNeg] using hx
    · simpa only [Cheetah.Curve.chNeg, ev_neg] using hy

theorem eq_iff {A B : Cheetah.Pt} (hA : SBP A) (hB : SBP B) (hiA : A.inf = false) (hiB : B.inf = false) :
    A = B ↔ ev A.x = ev B.x ∧ ev A.y = ev B.y := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hx, hy⟩
    exact pt_eq hA hB (by rw [hiA, hiB]) hx hy

theorem two_mul_ne {y : Ext} (hy : y ≠ 0) : 2 * y ≠ 0 := mul_ne_zero two_ne_zero_ext hy

/-- On-curve points with equal `x` have `y₁ = ±y₂`. -/
theorem y_dichotomy {x1 y1 x2 y2 : Ext} (h1 : y1 * y1 = x1 * (x1 * x1) + x1 + bE)
    (h2 : y2 * y2 = x2 * (x2 * x2) + x2 + bE) (hx : x1 = x2) : y1 = y2 ∨ y1 = -y2 := by
  subst hx
  have : (y1 - y2) * (y1 + y2) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- Spec closure of `onCurve` under `chDouble`. -/
theorem onCurve_chDouble {A : Cheetah.Pt} (hA : SBP A) (hc : Cheetah.Curve.onCurve A = true) :
    Cheetah.Curve.onCurve (Cheetah.Curve.chDouble A) = true := by
  have idc : Cheetah.Curve.onCurve Cheetah.Curve.id = true := by
    simp [Cheetah.Curve.onCurve, Cheetah.Curve.id]
  unfold Cheetah.Curve.chDouble
  by_cases hi : A.inf = true
  · simpa [hi] using idc
  rw [if_neg hi]
  by_cases hy : A.y = Cheetah.F6.zero
  · rw [if_pos hy]; exact idc
  rw [if_neg hy]
  have hinf : A.inf = false := by simpa using hi
  have hy0 : ev A.y ≠ 0 := by
    intro h0
    exact hy (ev_inj hA.2 SB_zero (h0.trans ev_zero.symm))
  have hcE := ((onCurve_iff hA.1 hA.2).1 hc).resolve_left hi
  rw [onCurve_iff (SBP_dU A).1 (SBP_dU A).2]
  right
  simp only [dU_x, dU_y]
  exact dbl_on_curve bE _ _ hcE (two_mul_ne hy0)

theorem onCurve_id : Cheetah.Curve.onCurve Cheetah.Curve.id = true := by
  simp [Cheetah.Curve.onCurve, Cheetah.Curve.id]

/-- Spec closure of `onCurve` under `chAdd`. -/
theorem onCurve_chAdd {A B : Cheetah.Pt} (hA : SBP A) (hB : SBP B) (hcA : Cheetah.Curve.onCurve A = true)
    (hcB : Cheetah.Curve.onCurve B = true) : Cheetah.Curve.onCurve (Cheetah.Curve.chAdd A B) = true := by
  unfold Cheetah.Curve.chAdd
  by_cases hiA : A.inf = true
  · rw [if_pos hiA]; exact hcB
  rw [if_neg hiA]
  by_cases hiB : B.inf = true
  · rw [if_pos hiB]; exact hcA
  rw [if_neg hiB]
  have hiA' : A.inf = false := by simpa using hiA
  have hiB' : B.inf = false := by simpa using hiB
  have eA := ((onCurve_iff hA.1 hA.2).1 hcA).resolve_left hiA
  have eB := ((onCurve_iff hB.1 hB.2).1 hcB).resolve_left hiB
  by_cases hn : A = Cheetah.Curve.chNeg B
  · rw [if_pos hn]; exact onCurve_id
  rw [if_neg hn]
  by_cases he : A = B
  · rw [if_pos he]; exact onCurve_chDouble hA hcA
  rw [if_neg he]
  have hx : ev A.x ≠ ev B.x := by
    intro hx
    rcases y_dichotomy eA eB hx with h | h
    · exact he ((eq_iff hA hB hiA' hiB').2 ⟨hx, h⟩)
    · exact hn ((neg_iff hA hB hiA' hiB').2 ⟨hx, h⟩)
  rw [onCurve_iff (SBP_aU A B).1 (SBP_aU A B).2]
  right
  simp only [aU_x, aU_y]
  exact add_on_curve bE _ _ _ _ eA eB (sub_ne_zero.2 hx)

end SpecSide
end CP
end Wallet.Fast
