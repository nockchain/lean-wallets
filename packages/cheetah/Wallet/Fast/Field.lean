/-
  Wallet/Fast/Field.lean — fast Goldilocks arithmetic on `UInt64`.

  Representation: an element of F_p (p = 2^64 - 2^32 + 1) is a `UInt64` kept CANONICAL (`toNat < p`).  Every operation
  here maps canonical inputs to a canonical output; `mul`/`reduce` are canonical for ALL inputs.  Refinement to the Nat
  spec `Wallet.Cheetah.Fp` is proved in `Wallet.Fast.FieldProofs`.

  Branch-freedom (source level): no `if` on data except `b2u`, a `Bool → {0,1}` conversion used as a multiplier
  (`x - P * b2u (P ≤ x)` instead of `if P ≤ x then x - P else x`).  Whether the C compiler keeps that branch-free
  (setcc/cmov) is NOT checked here.  `pow`/`inv` loop over the PUBLIC exponent bits (the exponent
  is data-independent for `inv`).  Mathlib-free; imports only the Nat spec (for `p` and the generic `powBy`).
-/
import Wallet.Cheetah.Field
set_option autoImplicit false

namespace Wallet.Fast

/-- The Goldilocks prime as a machine word. -/
@[inline] def P : UInt64 := 18446744069414584321
/-- `ε = 2^32 - 1 = 2^64 mod p`. -/
@[inline] def EPS : UInt64 := 4294967295
/-- `2^32`. -/
@[inline] def W32 : UInt64 := 4294967296

/-- `Bool → {0,1}`, used as a multiplier so the reductions below have no data-dependent `if` on words. -/
@[inline] def b2u (b : Bool) : UInt64 := if b then 1 else 0

namespace Fp

/-- One conditional subtraction: maps any word `x` to `x mod p` (as `x < 2^64 < 2p`). -/
@[inline] def canon (x : UInt64) : UInt64 := x - P * b2u (P ≤ x)

/-- `a + b mod p` for canonical inputs.  A carry out of 64 bits is folded back as `+ ε` (`2^64 ≡ ε`). -/
@[inline] def add (a b : UInt64) : UInt64 :=
  let s := a + b
  canon (s + EPS * b2u (s < a))

/-- `a - b mod p` for canonical inputs: wrap, then add `p` back on borrow. -/
@[inline] def sub (a b : UInt64) : UInt64 := a - b + P * b2u (a < b)

/-- `-a mod p` (`neg 0 = 0`). -/
@[inline] def neg (a : UInt64) : UInt64 := sub 0 a

/-- Reduce the 128-bit value `hi * 2^64 + lo` mod p, for ANY `hi lo`.  With `hi = hh * 2^32 + hl`:
    `2^64 ≡ ε`, `2^96 ≡ -1`, so the value is `lo - hh + hl * ε (mod p)`; each wrap is folded back with `ε`. -/
@[inline] def reduce (hi lo : UInt64) : UInt64 :=
  let hh := hi / W32
  let hl := hi % W32
  let t0 := lo - hh
  let t0 := t0 - EPS * b2u (lo < hh)
  let t1 := hl * EPS
  let t2 := t0 + t1
  let t2 := t2 + EPS * b2u (t2 < t1)
  canon t2

/-- `a * b mod p`: the 64×64→128 product from four 32×32→64 partial products, then `reduce`.  Correct for ALL inputs. -/
@[inline] def mul (a b : UInt64) : UInt64 :=
  let a0 := a % W32
  let a1 := a / W32
  let b0 := b % W32
  let b1 := b / W32
  let ll := a0 * b0
  let lh := a0 * b1
  let hl := a1 * b0
  let hh := a1 * b1
  let t := hl + ll / W32
  let u := lh + t % W32
  let lo := (u % W32) * W32 + ll % W32
  let hi := hh + t / W32 + u / W32
  reduce hi lo

@[inline] def square (a : UInt64) : UInt64 := mul a a

/-- `a ^ e` by the spec's own square-and-multiply schedule (`Cheetah.powBy`). -/
def pow (a : UInt64) (e : Nat) : UInt64 := Cheetah.powBy mul 1 a e

/-- Fermat inverse `a^(p-2)`; `inv 0 = 0` (as the spec). -/
def inv (a : UInt64) : UInt64 := pow a 18446744069414584319

/-- Representation map and invariant. -/
@[inline] def toSpec (a : UInt64) : Nat := a.toNat
def Valid (a : UInt64) : Prop := a.toNat < Cheetah.p

/-- Total embedding of a Nat (reduced mod p). -/
def ofNat (n : Nat) : UInt64 := (n % Cheetah.p).toUInt64

end Fp
end Wallet.Fast
