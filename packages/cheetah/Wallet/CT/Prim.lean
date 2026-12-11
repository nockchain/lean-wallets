/-
  Wallet/CT/Prim.lean — branch-free word primitives for the constant-time signer.
  No `if`, `match` or `Bool` anywhere in these bodies.  Mathlib-free.
-/
import Wallet.Fast.Field
set_option autoImplicit false

namespace Wallet.CT

/-- `0 - c`: all-ones for `c = 1`, zero for `c = 0`. -/
@[inline] def mask (c : UInt64) : UInt64 := 0 - c

/-- Bitwise select: `a` where `m` is set, `b` elsewhere. -/
@[inline] def sel (m a b : UInt64) : UInt64 := (a &&& m) ||| (b &&& ~~~m)

/-- Borrow bit of `a - b` (1 iff `a < b`). -/
@[inline] def ltBit (a b : UInt64) : UInt64 :=
  ((~~~a &&& b) ||| ((~~~(a ^^^ b)) &&& (a - b))) >>> 63

/-- 1 iff `x = 0`. -/
@[inline] def isZeroBit (x : UInt64) : UInt64 := (~~~(x ||| (0 - x))) >>> 63

/-- 1 iff `a ≤ b`. -/
@[inline] def leBit (a b : UInt64) : UInt64 := 1 ^^^ ltBit b a

end Wallet.CT
