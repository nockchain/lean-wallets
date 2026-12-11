/-
  Wallet/Fast/Tip5Ten.lean — fast Tip5 `hash10` (fixed ten-limb hash, the `%fixed` sponge) on `UInt64` limbs, same state/permutation as
  `Wallet.Fast.Tip5.hashVarlen`.  Refinement: `Wallet.Fast.Tip5TenProofs`.  Mathlib-free.
-/
import Wallet.Fast.Tip5
set_option autoImplicit false

namespace Wallet.Fast
namespace Tip5

/-- The spec's fixed-sponge capacity (six words `2^32 - 1`) as words. -/
def initFixedTail : List UInt64 := (Wallet.Tip5.initFixed.drop 10).map Nat.toUInt64

/-- `hash_10` as words. -/
def hash10W (inp : List Nat) : List UInt64 :=
  digestOf (permute ((inp.map montify ++ initFixedTail).toArray))

/-- `hash_10`, Nat in / Nat out (the spec's interface). -/
def hash10 (inp : List Nat) : List Nat := (hash10W inp).map UInt64.toNat

end Tip5
end Wallet.Fast
