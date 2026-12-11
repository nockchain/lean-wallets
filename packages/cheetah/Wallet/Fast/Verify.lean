/-
  Wallet/Fast/Verify.lean — `Fast.verifyStrict`: the strict Schnorr verification on the fast projective curve.
  Composition: the spec's `basedPt`/`onCurve`/`inf` pre-checks, three fast scalar multiplications (`[n] pk`, `s·G`,
  `c·pk`; the spec computes `s·G − c·pk` twice, the fast version once), ONE affine conversion, and the fast Tip5 hash
  (`Wallet.Fast.Tip5.hashVarlen`, refined to the spec in `Tip5Proofs`).  Equal to `Cheetah.Schnorr.verifyStrict` on all inputs:
  `Wallet.Fast.VerifyProofs`.  Mathlib-free.
-/
import Wallet.Fast.Curve
import Wallet.Fast.Tip5
import Wallet.Cheetah.Schnorr
set_option autoImplicit false

namespace Wallet.Fast
namespace Verify

/-- The generator in projective form. -/
def genP : Pt := Pt.ofAffine Cheetah.Curve.gen

/-- `R = s·G + (−(c·pk))` (projective). -/
def recomputeR (pkP : Pt) (chal s : Nat) : Pt :=
  Pt.add (Pt.scal s genP) (Pt.neg (Pt.scal chal pkP))

/-- `pk ∈ ⟨G⟩` test: `[n] pk` is the identity. -/
def inG (pkP : Pt) : Bool := (Pt.scal Cheetah.Curve.n pkP).Z.beq F6.zero

/-- Strict verification, same conjunct order as `Cheetah.Schnorr.verifyStrict`, `R` computed once. -/
def verifyStrict (pk : Cheetah.Pt) (m : List Nat) (chal s : Nat) : Bool :=
  Cheetah.Schnorr.basedPt pk && Cheetah.Curve.onCurve pk && !pk.inf &&
    inG (Pt.ofAffine pk) &&
    (let R := (recomputeR (Pt.ofAffine pk) chal s).toAffine
     !R.inf &&
       (decide (0 < chal) && decide (chal < Cheetah.Curve.n) && decide (0 < s) && decide (s < Cheetah.Curve.n) &&
         decide (chal = Cheetah.Schnorr.truncGOrder
           (Wallet.Fast.Tip5.hashVarlen (Cheetah.Schnorr.xy R ++ Cheetah.Schnorr.xy pk ++ m)))))

end Verify
end Wallet.Fast
