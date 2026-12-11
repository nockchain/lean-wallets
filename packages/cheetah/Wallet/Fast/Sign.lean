/-
  Wallet/Fast/Sign.lean — `Fast.Sign.sign`: the deterministic Schnorr signer on the fast layer (v1 = `Cheetah.Schnorr.sign`,
  v2 = `Cheetah.SchnorrV2.signV2`).  Same structure as the specs; the two `[k]·G` are the fast projective `Pt.scal` on the
  generator followed by ONE `toAffine`, and every hash is `Wallet.Fast.Tip5.hashVarlen`.  The key guards (`skOf`), the digest
  truncation (`truncGOrder`) and the limb layout (`xy`) are the spec's own Mathlib-free definitions.
  Equal to the specs on all inputs: `Wallet.Fast.SignProofs`.  Mathlib-free.
-/
import Wallet.Fast.Verify
import Wallet.Cheetah.SchnorrV2
set_option autoImplicit false

namespace Wallet.Fast
namespace Sign
open Cheetah.Schnorr

/-- `[k]·G` as an affine point: fast projective scalar multiplication of the generator, one inversion. -/
def mulG (k : Nat) : Cheetah.Pt := (Pt.scal k Verify.genP).toAffine

/-- Signer after the nonce (shared by v1 and v2), mirror of `SchnorrV2.signBody`. -/
def signBody (sk : Nat) (pk : Cheetah.Pt) (m : List Nat) (nonce : Nat) : Option (Nat × Nat) :=
  if nonce = 0 then none
  else
    let R := mulG nonce
    let chal := truncGOrder (Wallet.Fast.Tip5.hashVarlen (xy R ++ xy pk ++ m))
    if chal = 0 then none
    else
      let s := (nonce + chal * sk) % Cheetah.Curve.n
      if s = 0 then none else some (chal, s)

/-- The deployed (v1) signer: mirror of `Cheetah.Schnorr.sign`. -/
def sign (skBelts : List Nat) (m : List Nat) : Option (Nat × Nat) :=
  match skOf skBelts with
  | none => none
  | some sk =>
    let pk := mulG sk
    let nonce := truncGOrder (Wallet.Fast.Tip5.hashVarlen (xy pk ++ m ++ skBelts))
    signBody sk pk m nonce

/-- The v2 wide nonce, mirror of `SchnorrV2.nonceV2`. -/
def nonceV2 (pk : Cheetah.Pt) (m skBelts : List Nat) : Nat :=
  (Cheetah.SchnorrV2.low5 (Wallet.Fast.Tip5.hashVarlen (Cheetah.SchnorrV2.v2Input Cheetah.SchnorrV2.tag0 pk m skBelts)) +
    Cheetah.p ^ 5 * Cheetah.SchnorrV2.low5
      (Wallet.Fast.Tip5.hashVarlen (Cheetah.SchnorrV2.v2Input Cheetah.SchnorrV2.tag1 pk m skBelts))) % Cheetah.Curve.n

/-- The v2 signer: mirror of `SchnorrV2.signV2`. -/
def signV2 (skBelts : List Nat) (m : List Nat) : Option (Nat × Nat) :=
  match skOf skBelts with
  | none => none
  | some sk =>
    let pk := mulG sk
    signBody sk pk m (nonceV2 pk m skBelts)

end Sign
end Wallet.Fast
