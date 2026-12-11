/-
  Wallet/CT/F6.lean — constant-time F_p^6 on the existing `Wallet.Fast.F6` structure.  Mathlib-free.
-/
import Wallet.CT.Field
import Wallet.Fast.F6
set_option autoImplicit false

namespace Wallet.CT
abbrev T6 := Wallet.Fast.F6

namespace F6

@[inline] def mul7 (x : UInt64) : UInt64 := Fp.mul 7 x

def add (f g : T6) : T6 :=
  ⟨Fp.add f.a0 g.a0, Fp.add f.a1 g.a1, Fp.add f.a2 g.a2, Fp.add f.a3 g.a3, Fp.add f.a4 g.a4, Fp.add f.a5 g.a5⟩

def neg (f : T6) : T6 := ⟨Fp.neg f.a0, Fp.neg f.a1, Fp.neg f.a2, Fp.neg f.a3, Fp.neg f.a4, Fp.neg f.a5⟩

def sub (f g : T6) : T6 :=
  ⟨Fp.sub f.a0 g.a0, Fp.sub f.a1 g.a1, Fp.sub f.a2 g.a2, Fp.sub f.a3 g.a3, Fp.sub f.a4 g.a4, Fp.sub f.a5 g.a5⟩

def mul (f g : T6) : T6 :=
  let M := Fp.mul
  let A := Fp.add
  let c0 := A (M f.a0 g.a0)
    (mul7 (A (A (A (A (M f.a1 g.a5) (M f.a2 g.a4)) (M f.a3 g.a3)) (M f.a4 g.a2)) (M f.a5 g.a1)))
  let c1 := A (A (M f.a0 g.a1) (M f.a1 g.a0))
    (mul7 (A (A (A (M f.a2 g.a5) (M f.a3 g.a4)) (M f.a4 g.a3)) (M f.a5 g.a2)))
  let c2 := A (A (A (M f.a0 g.a2) (M f.a1 g.a1)) (M f.a2 g.a0))
    (mul7 (A (A (M f.a3 g.a5) (M f.a4 g.a4)) (M f.a5 g.a3)))
  let c3 := A (A (A (A (M f.a0 g.a3) (M f.a1 g.a2)) (M f.a2 g.a1)) (M f.a3 g.a0))
    (mul7 (A (M f.a4 g.a5) (M f.a5 g.a4)))
  let c4 := A (A (A (A (A (M f.a0 g.a4) (M f.a1 g.a3)) (M f.a2 g.a2)) (M f.a3 g.a1)) (M f.a4 g.a0))
    (mul7 (M f.a5 g.a5))
  let c5 := A (A (A (A (A (M f.a0 g.a5) (M f.a1 g.a4)) (M f.a2 g.a3)) (M f.a3 g.a2)) (M f.a4 g.a1)) (M f.a5 g.a0)
  ⟨c0, c1, c2, c3, c4, c5⟩

def square (f : T6) : T6 :=
  let M := Fp.mul
  let A := Fp.add
  let d := fun x => Fp.add x x
  let c0 := A (M f.a0 f.a0) (mul7 (A (d (A (M f.a1 f.a5) (M f.a2 f.a4))) (M f.a3 f.a3)))
  let c1 := A (d (M f.a0 f.a1)) (mul7 (d (A (M f.a2 f.a5) (M f.a3 f.a4))))
  let c2 := A (A (d (M f.a0 f.a2)) (M f.a1 f.a1)) (mul7 (A (d (M f.a3 f.a5)) (M f.a4 f.a4)))
  let c3 := A (d (A (M f.a0 f.a3) (M f.a1 f.a2))) (mul7 (d (M f.a4 f.a5)))
  let c4 := A (A (d (A (M f.a0 f.a4) (M f.a1 f.a3))) (M f.a2 f.a2)) (mul7 (M f.a5 f.a5))
  let c5 := d (A (A (M f.a0 f.a5) (M f.a1 f.a4)) (M f.a2 f.a3))
  ⟨c0, c1, c2, c3, c4, c5⟩

/-- 1 iff all six limbs agree. -/
@[inline] def eqBit (f g : T6) : UInt64 :=
  isZeroBit ((f.a0 ^^^ g.a0) ||| (f.a1 ^^^ g.a1) ||| (f.a2 ^^^ g.a2) ||| (f.a3 ^^^ g.a3) |||
    (f.a4 ^^^ g.a4) ||| (f.a5 ^^^ g.a5))

/-- Limb-wise select by a word mask. -/
@[inline] def sel (m : UInt64) (f g : T6) : T6 :=
  ⟨CT.sel m f.a0 g.a0, CT.sel m f.a1 g.a1, CT.sel m f.a2 g.a2, CT.sel m f.a3 g.a3, CT.sel m f.a4 g.a4,
    CT.sel m f.a5 g.a5⟩

end F6
end Wallet.CT
