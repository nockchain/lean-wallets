/-
  Wallet/CT/Tip5W.lean — word-level input/output for the CT Tip5 hash.
  Input: canonical field words (< p).  `montify` is the word op `Fp.mul x EPS`, padding is on words, the digest is returned
  as words (`digestOf` is already word ops: `Fp.mul a RINV`).  No `Nat` on values; only `inp.size` (public) is a Nat.
  Equality with `Wallet.Fast.Tip5.hashVarlen`: `Wallet.CT.Tip5WProofs`.
-/
import Wallet.CT.Tip5
set_option autoImplicit false

namespace Wallet.CT
namespace Tip5
open Wallet.Fast (EPS)
open Wallet.Fast.Tip5 (initVar)

/-- `montify` on a canonical word. -/
@[inline] def montifyW (x : UInt64) : UInt64 := Wallet.CT.Fp.mul x EPS

/-- `tip5_pad_vecbelt` on words (the pad length depends only on the public length). -/
def padW (l : List UInt64) : List UInt64 := l ++ [1] ++ List.replicate (10 - l.length % 10 - 1) 0

def ctHashW (inp : Array UInt64) : Array UInt64 :=
  let blocks := (padW inp.toList).map montifyW
  (ctDigestOf (ctAbsorbFuel (blocks.length / 10 + 1) initVar blocks)).toArray

end Tip5
end Wallet.CT
