/-
  Wallet/Fast/VerifyTransfer.lean — the verify-side theorems restated for `Fast.Verify.verifyStrict`, by rewriting with
  `VP.verifyStrict_eq` (no hypothesis).  Mathlib side.  Also: the fast signers' outputs are accepted by the fast verifier.

  EUF-CMA (`Wallet.Instance.Euf`, `EufRenyi`, `EufV2`): these games are over the abstract group `G = <g>` with the
  deployed limb hash; they contain NO `Cheetah.Schnorr.verifyStrict` (their `verify` is the group equation
  `s•g - c•pk` recomputed and hashed), so there is nothing to rewrite.  The executable verifier meets them only through
  the soundness theorems below (`verifyStrict_sound_G''` is the bridge: an accepted `(c, s)` satisfies the group equation
  the game's `verify` checks).  Hence `fast_accepts_iff_spec` + `verifyStrict_sound_G''` give the transfer for the fast verifier.
-/
import Wallet.Fast.VerifyProofs
import Wallet.Fast.SignProofs
import Wallet.Torsion.Torsion
import Wallet.Bridge.SignV2
set_option autoImplicit false

namespace Wallet.Fast
namespace VT
open NockchainTx.Cheetah NockchainTx.Canonical.V1
open Wallet.Bridge
open WeierstrassCurve.Affine

/-- The fast verifier is the spec verifier (rename of `VP.verifyStrict_eq`), as a bare equality of acceptance. -/
theorem fast_accepts_iff_spec (pk : Cheetah.Pt) (m : List Nat) (c s : Nat) :
    Verify.verifyStrict pk m c s = true ↔ Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true := by
  rw [VP.verifyStrict_eq]

theorem fast_accepts {pk : Cheetah.Pt} {m : List Nat} {c s : Nat}
    (hv : Verify.verifyStrict pk m c s = true) : Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true :=
  (fast_accepts_iff_spec pk m c s).1 hv

/-- `Wallet.Torsion.verifyStrict_pk_mem_G` for the fast verifier. -/
theorem verifyStrict_pk_mem_G {pk : Cheetah.Pt} {m : List Nat} {c s : Nat}
    (hv : Verify.verifyStrict pk m c s = true) :
    toPoint pk ∈ AddSubgroup.zmultiples generatorCurvePoint :=
  Wallet.Torsion.verifyStrict_pk_mem_G (fast_accepts hv)

/-- `Wallet.Torsion.verifyStrict_sound_G''` for the fast verifier. -/
theorem verifyStrict_sound_G'' {pk : Cheetah.Pt} {m : List Nat} {c s : Nat}
    (hv : Verify.verifyStrict pk m c s = true) :
    ∃ r : Wallet.Instance.G, (r : CheetahCurveAffine.Point) =
        toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) ∧ r ≠ 0 ∧
      (s : ZMod Wallet.Cheetah.Curve.n) • Wallet.Instance.g =
        r + (c : ZMod Wallet.Cheetah.Curve.n) •
          (⟨toPoint pk, verifyStrict_pk_mem_G hv⟩ : Wallet.Instance.G) ∧
      c = Wallet.Cheetah.Schnorr.truncGOrder (Wallet.Tip5.hashVarlen
        ((Wallet.Instance.ptLimbs r).map Fin.val ++
          (Wallet.Instance.ptLimbs ⟨toPoint pk, verifyStrict_pk_mem_G hv⟩).map Fin.val ++ m)) :=
  Wallet.Torsion.verifyStrict_sound_G'' (fast_accepts hv)

/-- `Wallet.Canon.verifyStrict_sound'` for the fast verifier. -/
theorem verifyStrict_sound' {pk : Cheetah.Pt} {m : List Nat} {c s : Nat}
    (hv : Verify.verifyStrict pk m c s = true) :
    Valid pk ∧ toPoint pk ≠ 0 ∧ Wallet.Cheetah.Curve.n • toPoint pk = 0 ∧
      0 < c ∧ c < Wallet.Cheetah.Curve.n ∧ 0 < s ∧ s < Wallet.Cheetah.Curve.n ∧
      toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) ≠ 0 ∧
      s • generatorCurvePoint =
        toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) + c • toPoint pk ∧
      c = Wallet.Cheetah.Schnorr.truncGOrder (Wallet.Tip5.hashVarlen
        ((Wallet.Instance.pointLimbs (toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s))).map
            Fin.val ++ (Wallet.Instance.pointLimbs (toPoint pk)).map Fin.val ++ m)) :=
  Wallet.Canon.verifyStrict_sound' (fast_accepts hv)

/-- `Wallet.Canon.verifyStrict_scalars` for the fast verifier. -/
theorem verifyStrict_scalars {pk : Cheetah.Pt} {m : List Nat} {c s : Nat}
    (hv : Verify.verifyStrict pk m c s = true) :
    0 < c ∧ c < Wallet.Cheetah.Curve.n ∧ 0 < s ∧ s < Wallet.Cheetah.Curve.n :=
  Wallet.Canon.verifyStrict_scalars (fast_accepts hv)

/-- `Wallet.Canon.verifyStrict_rejects_R_id` for the fast verifier (the spec `recomputeR`). -/
theorem verifyStrict_rejects_R_id {pk : Cheetah.Pt} {m : List Nat} {c s : Nat}
    (h : (Wallet.Cheetah.Schnorr.recomputeR pk c s).inf = true) : Verify.verifyStrict pk m c s = false := by
  rw [VP.verifyStrict_eq]; exact Wallet.Canon.verifyStrict_rejects_R_id h

/-- Same, with the fast projective `R` computed by the fast verifier itself. -/
theorem verifyStrict_rejects_fastR_id {pk : Cheetah.Pt} {m : List Nat} {c s : Nat}
    (hs : CP.SBP pk) (hi : pk.inf = false) (hc : Wallet.Cheetah.Curve.onCurve pk = true)
    (h : (Verify.recomputeR (Pt.ofAffine pk) c s).toAffine.inf = true) :
    Verify.verifyStrict pk m c s = false := by
  have := (VP.recompute_facts hs hi hc c s).1
  exact verifyStrict_rejects_R_id (by rw [← this]; exact h)

theorem verifyStrict_rejects_not_in_G {pk : Cheetah.Pt} {m : List Nat} {c s : Nat}
    (h : Wallet.Cheetah.Curve.chScal Wallet.Cheetah.Curve.n pk ≠ Wallet.Cheetah.Curve.id) :
    Verify.verifyStrict pk m c s = false := by
  rw [VP.verifyStrict_eq]; exact Wallet.Canon.verifyStrict_rejects_not_in_G h

theorem verifyStrict_rejects_noncanonical_pk {pk : Cheetah.Pt} {m : List Nat} {c s : Nat}
    (h : Wallet.Cheetah.Schnorr.basedPt pk = false) : Verify.verifyStrict pk m c s = false := by
  rw [VP.verifyStrict_eq]; exact Wallet.Canon.verifyStrict_rejects_noncanonical_pk h

theorem verifyStrict_rejects_offcurve {pk : Cheetah.Pt} {m : List Nat} {c s : Nat}
    (h : Wallet.Cheetah.Curve.onCurve pk = false) : Verify.verifyStrict pk m c s = false := by
  rw [VP.verifyStrict_eq]; exact Wallet.Canon.verifyStrict_rejects_offcurve h

theorem verifyStrict_rejects_inf_pk {pk : Cheetah.Pt} {m : List Nat} {c s : Nat} (h : pk.inf = true) :
    Verify.verifyStrict pk m c s = false := by
  rw [VP.verifyStrict_eq]; exact Wallet.Canon.verifyStrict_rejects_inf_pk h

/-- Fast v1 signer then fast verifier: acceptance (`Wallet.Bridge.sign_verifies` transferred twice). -/
theorem fast_sign_verifies {skBelts m : List Nat} {sk c s : Nat}
    (hsk : Wallet.Cheetah.Schnorr.skOf skBelts = some sk)
    (h : Sign.sign skBelts m = some (c, s)) :
    Verify.verifyStrict (Sign.mulG sk) m c s = true := by
  rw [SignP.sign_eq] at h
  rw [VP.verifyStrict_eq, SignP.mulG_eq]
  exact Wallet.Bridge.SignV2.sign_verifies hsk h

/-- Fast v2 signer then fast verifier. -/
theorem fast_signV2_verifies {skBelts m : List Nat} {sk c s : Nat}
    (hsk : Wallet.Cheetah.Schnorr.skOf skBelts = some sk)
    (h : Sign.signV2 skBelts m = some (c, s)) :
    Verify.verifyStrict (Sign.mulG sk) m c s = true := by
  rw [SignP.signV2_eq] at h
  rw [VP.verifyStrict_eq, SignP.mulG_eq]
  exact Wallet.Bridge.SignV2.signV2_verifies hsk h

end VT
end Wallet.Fast
