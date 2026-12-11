/-
  Wallet/Fast/SignProofs.lean — `Fast.Sign.sign sk m = Cheetah.Schnorr.sign sk m` and the v2 analogue, for ALL inputs
  (no hypothesis): the only curve fact needed is `[k]·G` on the fixed, valid, on-curve generator.  Mathlib side.
-/
import Wallet.Fast.VerifyProofs
import Wallet.Fast.Sign
set_option autoImplicit false

namespace Wallet.Fast
namespace SignP
open FB CP

/-- Fast `[k]·G` is the spec `chScal k gen`, for every `k`. -/
theorem mulG_eq (k : Nat) : Sign.mulG k = Cheetah.Curve.chScal k Cheetah.Curve.gen := by
  obtain ⟨gv, ga⟩ := VP.ofAffine_facts (VP.based_SBP VP.gen_based) (by rfl)
  have gc : Verify.genP.OnCurve := by
    unfold Pt.OnCurve; show Cheetah.Curve.onCurve (Pt.ofAffine Cheetah.Curve.gen).toAffine = true
    rw [ga]; exact VP.gen_onCurve
  have gv' : Verify.genP.Valid := gv
  have ga' : Verify.genP.toAffine = Cheetah.Curve.gen := ga
  have := (scal_refines gv' gc k).2.2
  rw [ga'] at this
  exact this

theorem signBody_eq (sk : Nat) (pk : Cheetah.Pt) (m : List Nat) (nonce : Nat) :
    Sign.signBody sk pk m nonce = Cheetah.SchnorrV2.signBody sk pk m nonce := by
  unfold Sign.signBody Cheetah.SchnorrV2.signBody
  simp only [mulG_eq, Tip5.hashVarlen_eq]

theorem sign_eq (skBelts m : List Nat) :
    Sign.sign skBelts m = Cheetah.Schnorr.sign skBelts m := by
  unfold Sign.sign Cheetah.Schnorr.sign
  cases h : Cheetah.Schnorr.skOf skBelts with
  | none => rfl
  | some sk =>
    simp only [mulG_eq, Tip5.hashVarlen_eq, signBody_eq]
    unfold Cheetah.SchnorrV2.signBody
    rfl

theorem nonceV2_eq (pk : Cheetah.Pt) (m skBelts : List Nat) :
    Sign.nonceV2 pk m skBelts = Cheetah.SchnorrV2.nonceV2 pk m skBelts := by
  unfold Sign.nonceV2 Cheetah.SchnorrV2.nonceV2
  simp only [Tip5.hashVarlen_eq]

theorem signV2_eq (skBelts m : List Nat) :
    Sign.signV2 skBelts m = Cheetah.SchnorrV2.signV2 skBelts m := by
  unfold Sign.signV2 Cheetah.SchnorrV2.signV2
  cases h : Cheetah.Schnorr.skOf skBelts with
  | none => rfl
  | some sk => simp only [mulG_eq, nonceV2_eq, signBody_eq]

end SignP
end Wallet.Fast
