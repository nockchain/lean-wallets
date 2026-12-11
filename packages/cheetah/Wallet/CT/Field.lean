/-
  Wallet/CT/Field.lean — constant-time Goldilocks ops: the bodies of `Wallet.Fast.Fp` with every `b2u (cond)` replaced
  by a borrow bit (`ltBit`/`leBit`); no `if`.  Mathlib-free.
-/
import Wallet.CT.Prim
set_option autoImplicit false

namespace Wallet.CT
open Wallet.Fast (P EPS)

namespace Fp

@[inline] def canon (x : UInt64) : UInt64 := x - P * leBit P x

@[inline] def add (a b : UInt64) : UInt64 :=
  let s := a + b
  canon (s + EPS * ltBit s a)

@[inline] def sub (a b : UInt64) : UInt64 := a - b + P * ltBit a b

@[inline] def neg (a : UInt64) : UInt64 := sub 0 a

@[inline] def reduce (hi lo : UInt64) : UInt64 :=
  let hh := hi >>> 32
  let hl := hi &&& 0xffffffff
  let t0 := lo - hh
  let t0 := t0 - EPS * ltBit lo hh
  let t1 := hl * EPS
  let t2 := t0 + t1
  let t2 := t2 + EPS * ltBit t2 t1
  canon t2

@[inline] def mul (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xffffffff
  let a1 := a >>> 32
  let b0 := b &&& 0xffffffff
  let b1 := b >>> 32
  let ll := a0 * b0
  let lh := a0 * b1
  let hl := a1 * b0
  let hh := a1 * b1
  let t := hl + ll >>> 32
  let u := lh + (t &&& 0xffffffff)
  let lo := ((u &&& 0xffffffff) <<< 32) + (ll &&& 0xffffffff)
  let hi := hh + t >>> 32 + u >>> 32
  reduce hi lo

@[inline] def square (a : UInt64) : UInt64 := mul a a

end Fp
end Wallet.CT
