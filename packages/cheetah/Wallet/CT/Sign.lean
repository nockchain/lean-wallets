/-
  Wallet/CT/Sign.lean — the constant-time signers `ctSign` / `ctSignV2`: same shape as `Fast.Sign.sign/signV2`, the
  secret key and nonce live in `Scalar`/word form and flow only through `ctSkOf`, `ctMulG`, `ctHashW`, `ctTrunc`/`ctNonceV2`,
  `ctS`.  Every `if` below is on PUBLIC data: the key length, the validity word `ctSkOf .2` (the output reveals only
  "invalid key"), the zero tests of nonce / chal / s (public refusals, probability ~2^-254), and `chal` (a hash of public
  data).  Mathlib-free.
-/
import Wallet.CT.Curve
import Wallet.CT.Tip5W
import Wallet.CT.ModN
import Wallet.Fast.Sign
set_option autoImplicit false

namespace Wallet.CT
namespace Sign
open Wallet.Cheetah.Schnorr

/-- A public Nat as a canonical word (reduced mod p). -/
def toW (x : Nat) : UInt64 := (x % Cheetah.p).toUInt64

/-- Zero test of a scalar (used only for the public refusals). -/
def isZ4 (k : Scalar) : Bool := isZeroBit (k.l0 ||| k.l1 ||| k.l2 ||| k.l3) == 1

/-- The nonce preimage `xy pk ++ m ++ sk` on words. -/
def preW (pk : Cheetah.Pt) (m : List Nat) (skW : List UInt64) : List UInt64 :=
  (xy pk).map toW ++ m.map toW ++ skW

/-- Signer after the nonce (shared by v1 and v2). -/
def ctSignBody (sk : Scalar) (pk : Cheetah.Pt) (m : List Nat) (nonce : Scalar) : Option (Nat × Nat) :=
  if isZ4 nonce then none
  else
    let R := ctMulG nonce
    let chal := truncGOrder (Wallet.Fast.Tip5.hashVarlen (xy R ++ xy pk ++ m))
    if chal = 0 then none
    else
      let s := ModN.ctS nonce sk chal
      if isZ4 s then none else some (chal, s.toNat)

/-- The CT deployed (v1) signer. -/
def ctSign (skW : List UInt64) (m : List Nat) : Option (Nat × Nat) :=
  if skW.length ≠ 8 then none
  else
    let r := ModN.ctSkOf skW
    if r.2 ≠ 1 then none
    else
      let pk := ctMulG r.1
      let nonce := ModN.ctTrunc (Tip5.ctHashW (preW pk m skW).toArray).toList
      ctSignBody r.1 pk m nonce

/-- The CT v2 signer. -/
def ctSignV2 (skW : List UInt64) (m : List Nat) : Option (Nat × Nat) :=
  if skW.length ≠ 8 then none
  else
    let r := ModN.ctSkOf skW
    if r.2 ≠ 1 then none
    else
      let pk := ctMulG r.1
      let a := Tip5.ctHashW ((1 : UInt64) :: preW pk m skW).toArray
      let b := Tip5.ctHashW ((2 : UInt64) :: preW pk m skW).toArray
      ctSignBody r.1 pk m (ModN.ctNonceV2 a.toList b.toList)

end Sign
end Wallet.CT
