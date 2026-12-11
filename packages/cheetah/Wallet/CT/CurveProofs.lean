/-
  Wallet/CT/CurveProofs.lean — `ctAdd = Pt.add` (all inputs, exact), `ctScal k P = Pt.scal k.toNat P` (all `P`, exact),
  `ctMulG k = Sign.mulG k.toNat` (all `k`).  Mathlib side.
-/
import Wallet.CT.Curve
import Wallet.CT.Proofs
import Wallet.Fast.SignProofs
set_option autoImplicit false

namespace Wallet.CT
open Wallet.Fast

theorem Pt.sel_one (P Q : Pt) : Pt.sel (mask 1) P Q = P := by
  unfold Pt.sel; simp only [F6.sel_one]

theorem Pt.sel_zero (P Q : Pt) : Pt.sel (mask 0) P Q = Q := by
  unfold Pt.sel; simp only [F6.sel_zero]

theorem Pt.sel_b2u (b : Bool) (P Q : Pt) : Pt.sel (mask (b2u b)) P Q = if b then P else Q := by
  cases b
  · exact Pt.sel_zero P Q
  · exact Pt.sel_one P Q

theorem ctDblCore_eq (P : Pt) : ctDblCore P = Pt.dblCore P := by
  unfold ctDblCore Pt.dblCore
  simp only [F6.mul_eq, F6.add_eq, F6.sub_eq, F6.square_eq]

theorem ctAddCore_eq (a b c d e : T6) : ctAddCore a b c d e = Pt.addCore a b c d e := by
  unfold ctAddCore Pt.addCore
  simp only [F6.mul_eq, F6.add_eq, F6.sub_eq, F6.square_eq]

theorem ctAdd_eq (P Q : Pt) : ctAdd P Q = Pt.add P Q := by
  unfold ctAdd
  simp only [F6.eqBit_eq, Pt.sel_b2u, ctDblCore_eq, ctAddCore_eq, F6.mul_eq, F6.neg_eq]
  unfold Pt.add Pt.dbl
  by_cases h1 : P.Z.beq F6.zero = true
  · simp [h1]
  · by_cases h2 : Q.Z.beq F6.zero = true
    · simp [h1, h2]
    · by_cases h3 : (F6.mul P.X Q.Z).beq (F6.mul Q.X P.Z) = true
      · by_cases h4 : (F6.mul P.Y Q.Z).beq (F6.neg (F6.mul Q.Y P.Z)) = true
        · simp [h1, h2, h3, h4]
        · by_cases h5 : P.Y.beq F6.zero = true
          · simp [h1, h2, h3, h4, h5]
          · simp [h1, h2, h3, h4, h5]
      · simp [h1, h2, h3]


/-! ### the ladder -/

theorem scalAux_zero (acc P : Pt) : Pt.scalAux 0 acc P = acc := by
  unfold Pt.scalAux; simp

theorem scalAux_step (K : Nat) (acc P : Pt) :
    Pt.scalAux K acc P = Pt.scalAux (K / 2) (if K % 2 = 0 then acc else Pt.add acc P) (Pt.dbl P) := by
  by_cases hK : K = 0
  · subst hK; simp [scalAux_zero]
  · conv_lhs => unfold Pt.scalAux
    simp only [hK, dite_false]
    by_cases h2 : K / 2 = 0
    · simp [h2, scalAux_zero]
    · simp [h2]

theorem Scalar.toNat_lt (k : Scalar) : k.toNat < 2 ^ 256 := by
  have h0 := k.l0.toNat_lt; have h1 := k.l1.toNat_lt; have h2 := k.l2.toNat_lt; have h3 := k.l3.toNat_lt
  unfold Scalar.toNat
  have e : UInt64.size = 2 ^ 64 := rfl
  omega

theorem limb_eq (k : Scalar) (q : Nat) (hq : q < 4) : k.toNat / 2 ^ (64 * q) % 2 ^ 64 = (k.limb q).toNat := by
  have h0 := k.l0.toNat_lt; have h1 := k.l1.toNat_lt; have h2 := k.l2.toNat_lt; have h3 := k.l3.toNat_lt
  have e : UInt64.size = 2 ^ 64 := rfl
  interval_cases q <;> simp only [Scalar.limb, Scalar.toNat] <;> omega

theorem mod64_div (X r : Nat) (hr : r < 64) : X / 2 ^ r % 2 = (X % 2 ^ 64) / 2 ^ r % 2 := by
  have e : 2 ^ 64 = 2 ^ r * (2 * 2 ^ (63 - r)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have hX : X = X % 2 ^ 64 + 2 ^ r * ((2 * 2 ^ (63 - r)) * (X / 2 ^ 64)) := by
    rw [← Nat.mul_assoc, ← e]; exact (Nat.mod_add_div X _).symm
  have hd : X / 2 ^ r = X % 2 ^ 64 / 2 ^ r + (2 * 2 ^ (63 - r)) * (X / 2 ^ 64) := by
    conv_lhs => rw [hX]
    exact Nat.add_mul_div_left _ _ (Nat.two_pow_pos r)
  rw [hd, Nat.mul_assoc]
  generalize X % 2 ^ 64 / 2 ^ r = u
  generalize 2 ^ (63 - r) * (X / 2 ^ 64) = v
  omega

theorem bit_toNat (k : Scalar) (i : Nat) (hi : i < 256) : (k.bit i).toNat = k.toNat / 2 ^ i % 2 := by
  have hp : 2 ^ i = 2 ^ (64 * (i / 64)) * 2 ^ (i % 64) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hq : i / 64 < 4 := by omega
  have hr : i % 64 < 64 := Nat.mod_lt _ (by omega)
  have hl := limb_eq k (i / 64) hq
  have hs : (i % 64).toUInt64.toNat = i % 64 := by
    simp [Nat.toUInt64]; omega
  unfold Scalar.bit
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hs]
  show _ &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : i % 64 < 64), hp,
    ← Nat.div_div_eq_div_mul, mod64_div (k.toNat / 2 ^ (64 * (i / 64))) _ hr, hl]

theorem ctLoop_eq (k : Scalar) : ∀ (n i : Nat) (acc P : Pt), i + n = 256 →
    ctLoop n k i acc P = Pt.scalAux (k.toNat / 2 ^ i) acc P := by
  intro n
  induction n with
  | zero =>
    intro i acc P h
    have : i = 256 := by omega
    subst this
    have := Scalar.toNat_lt k
    rw [Nat.div_eq_of_lt this, scalAux_zero]; rfl
  | succ n ih =>
    intro i acc P h
    unfold ctLoop
    rw [ih (i + 1) _ _ (by omega), scalAux_step (k.toNat / 2 ^ i), Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    congr 1
    have hb := bit_toNat k i (by omega)
    by_cases h2 : k.toNat / 2 ^ i % 2 = 0
    · have : k.bit i = 0 := UInt64.toNat_inj.mp (by rw [hb, h2]; rfl)
      rw [this, Pt.sel_zero, if_pos h2]
    · have : k.bit i = 1 := UInt64.toNat_inj.mp (by rw [hb]; show _ = 1; omega)
      rw [this, Pt.sel_one, if_neg h2, ctAdd_eq]

theorem ctScal_eq (k : Scalar) (P : Pt) : ctScal k P = Pt.scal k.toNat P := by
  unfold ctScal Pt.scal
  rw [ctLoop_eq k 256 0 _ _ rfl]; simp

/-! ### affine image and the headline -/

theorem toSpec_inj {f g : T6} (h : Fast.F6.toSpec f = Fast.F6.toSpec g) : f = g := by
  cases f; cases g
  simp only [Fast.F6.toSpec, Cheetah.F6.mk.injEq, UInt64.toNat_inj] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  subst h0 h1 h2 h3 h4 h5; rfl

theorem inv_eq_fermat {f : T6} (hf : Fast.F6.Valid f) : Fast.F6.inv f = Fast.F6.invFermat f :=
  toSpec_inj (by rw [(Fast.F6.inv_refines f hf).1, (Fast.F6.invFermat_refines f hf).1])

theorem ctInvFermat_eq (f : T6) : ctInvFermat f = Fast.F6.invFermat f := by
  have : (F6.mul : T6 → T6 → T6) = Fast.F6.mul := funext fun a => funext fun b => F6.mul_eq a b
  unfold ctInvFermat Fast.F6.invFermat Fast.F6.pow
  rw [this]

theorem ctToAffine_eq {P : Pt} (hv : P.Valid) : ctToAffine P = P.toAffine := by
  unfold ctToAffine Pt.toAffine
  simp only [F6.eqBit_eq, ctInvFermat_eq, ← inv_eq_fermat hv.2.2]
  by_cases h : P.Z.beq F6.zero = true
  · simp only [h, b2u, if_true, F6.sel_one]
    rfl
  · have h' : P.Z.beq F6.zero = false := by simpa using h
    simp [h', b2u, F6.sel_zero, F6.mul_eq]

theorem ctMulG_eq (k : Scalar) : ctMulG k = Sign.mulG k.toNat := by
  unfold ctMulG Sign.mulG
  rw [ctScal_eq]
  obtain ⟨gv, ga⟩ := VP.ofAffine_facts (VP.based_SBP VP.gen_based) (by rfl)
  have gc : Verify.genP.OnCurve := by
    unfold Pt.OnCurve; show Cheetah.Curve.onCurve (Pt.ofAffine Cheetah.Curve.gen).toAffine = true
    rw [ga]; exact VP.gen_onCurve
  have gv' : Verify.genP.Valid := gv
  exact ctToAffine_eq (CP.scal_refines gv' gc k.toNat).1

/-- Hence the spec scalar multiplication of the generator. -/
theorem ctMulG_eq_spec (k : Scalar) : ctMulG k = Cheetah.Curve.chScal k.toNat Cheetah.Curve.gen := by
  rw [ctMulG_eq, SignP.mulG_eq]

end Wallet.CT
