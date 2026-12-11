/-
  Wallet/Fast/F6.lean — fast F_p^6 = F_p[x]/(x^6 - 7) as a structure of six canonical `UInt64` limbs (low degree first,
  exactly the layout of the Nat spec `Wallet.Cheetah.F6`).  A structure with only scalar fields is a single unboxed heap
  object of 48 bytes of payload in compiled code.  Refinement to the spec: `Wallet.Fast.F6Proofs`.

  `mul` is schoolbook (36 `Fp.mul`, reduction `x^(6+k) = 7 x^k` folded in as one `Fp.mul` by 7 per coefficient),
  identical in shape to the spec's coefficient formula.  `square` is a dedicated 21-product formula.  `invFermat` is the
  spec's Fermat schedule on fast `mul` (refined, F6Proofs); `invNorm` (norm/Frobenius, 4 `mul` + one `Fp.inv`, checked
  fallback to `invFermat`) is refined in `F6InvProofs` (Mathlib side) and `inv := invNorm`.  Branch-free at source level
  except `pow`/`invFermat` (branch on the PUBLIC exponent bits) and `invNorm` (branches on its run-time check).  Mathlib-free.
-/
import Wallet.Fast.Field
set_option autoImplicit false

namespace Wallet.Fast

structure F6 where
  a0 : UInt64
  a1 : UInt64
  a2 : UInt64
  a3 : UInt64
  a4 : UInt64
  a5 : UInt64
  deriving Inhabited, Repr

namespace F6

@[inline] def mul7 (x : UInt64) : UInt64 := Fp.mul 7 x

def zero : F6 := ⟨0, 0, 0, 0, 0, 0⟩
def one : F6 := ⟨1, 0, 0, 0, 0, 0⟩

/-- Limb-wise equality (canonical limbs, so this is equality in F_p^6). -/
@[inline] def beq (f g : F6) : Bool :=
  f.a0 == g.a0 && f.a1 == g.a1 && f.a2 == g.a2 && f.a3 == g.a3 && f.a4 == g.a4 && f.a5 == g.a5

def add (f g : F6) : F6 :=
  ⟨Fp.add f.a0 g.a0, Fp.add f.a1 g.a1, Fp.add f.a2 g.a2, Fp.add f.a3 g.a3, Fp.add f.a4 g.a4, Fp.add f.a5 g.a5⟩

def neg (f : F6) : F6 := ⟨Fp.neg f.a0, Fp.neg f.a1, Fp.neg f.a2, Fp.neg f.a3, Fp.neg f.a4, Fp.neg f.a5⟩

/-- Limb-wise subtraction; equal to the spec's `add f (neg g)`. -/
def sub (f g : F6) : F6 :=
  ⟨Fp.sub f.a0 g.a0, Fp.sub f.a1 g.a1, Fp.sub f.a2 g.a2, Fp.sub f.a3 g.a3, Fp.sub f.a4 g.a4, Fp.sub f.a5 g.a5⟩

def scal (c : UInt64) (f : F6) : F6 :=
  ⟨Fp.mul c f.a0, Fp.mul c f.a1, Fp.mul c f.a2, Fp.mul c f.a3, Fp.mul c f.a4, Fp.mul c f.a5⟩

/-- Schoolbook product: `c_k = Σ_{i+j=k} f_i g_j + 7 Σ_{i+j=k+6} f_i g_j`. -/
def mul (f g : F6) : F6 :=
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

/-- Dedicated squaring (21 products instead of 36): cross terms are doubled with one `Fp.add`. -/
def square (f : F6) : F6 :=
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

/-- `f ^ e` by the spec's square-and-multiply schedule on fast `mul`. -/
def pow (f : F6) (e : Nat) : F6 := Cheetah.powBy mul one f e

/-- Fermat inverse `f^(p^6-2)` (the spec's algorithm on fast `mul`); `invFermat zero = zero`.  Refined (F6Proofs). -/
def invFermat (f : F6) : F6 := pow f (Cheetah.p ^ 6 - 2)

/-! ### Norm-based inverse.
  Frobenius `φ(x) = x^p = c·x` with `c = 7^((p-1)/6)` (a primitive 6th root of unity), so `φ^k` multiplies limb `i` by
  `c^(ik)`.  `t = φ(a)φ²(a)φ³(a)φ⁴(a)φ⁵(a)` (3 muls, using `φ²(φ(a)φ²(a)) = φ³(a)φ⁴(a)`), `a·t = N(a) ∈ F_p`, and
  `a⁻¹ = t · N(a)⁻¹`.  STATUS: REFINED (`Wallet.Fast.F6.inv_refines` in F6InvProofs, via the Mathlib-side FieldBridge).
  The proof uses no Frobenius theory: `invNorm` CHECKS at run time that `a·t = (n,0,0,0,0,0)`
  and `n · n⁻¹ = 1`, and otherwise falls back to `invFermat`; correctness then follows from uniqueness of inverses.  The constants only affect speed.  Mathematically the fallback is taken exactly for
  `a = 0` (EXECUTED/argued, not proved); that branch is data-dependent. -/

@[inline] def C1 : UInt64 := 18446744065119617026  -- c   = 7^((p-1)/6)
@[inline] def C2 : UInt64 := 18446744065119617025  -- c^2
@[inline] def C3 : UInt64 := 18446744069414584320  -- c^3 = -1
@[inline] def C4 : UInt64 := 4294967295            -- c^4
@[inline] def C5 : UInt64 := 4294967296            -- c^5

def frob1 (a : F6) : F6 :=
  ⟨a.a0, Fp.mul a.a1 C1, Fp.mul a.a2 C2, Fp.mul a.a3 C3, Fp.mul a.a4 C4, Fp.mul a.a5 C5⟩
def frob2 (a : F6) : F6 := ⟨a.a0, Fp.mul a.a1 C2, Fp.mul a.a2 C4, a.a3, Fp.mul a.a4 C2, Fp.mul a.a5 C4⟩
def frob5 (a : F6) : F6 :=
  ⟨a.a0, Fp.mul a.a1 C5, Fp.mul a.a2 C4, Fp.mul a.a3 C3, Fp.mul a.a4 C2, Fp.mul a.a5 C1⟩

/-- `φ(a)φ²(a)φ³(a)φ⁴(a)φ⁵(a)` (intended; only used through the run-time check in `inv`). -/
def normCofactor (a : F6) : F6 :=
  let u := mul (frob1 a) (frob2 a)
  mul (mul u (frob2 u)) (frob5 a)

/-- Norm inverse with checked fallback to `invFermat` (refined, see above). -/
def invNorm (a : F6) : F6 :=
  let t := normCofactor a
  let P := mul a t
  let ni := Fp.inv P.a0
  if P.a1 == 0 && P.a2 == 0 && P.a3 == 0 && P.a4 == 0 && P.a5 == 0 && Fp.mul ni P.a0 == 1 then scal ni t
  else invFermat a

/-- The fast inverse: norm method, refined to the spec's Fermat inverse (`F6.inv_refines`). -/
def inv (a : F6) : F6 := invNorm a

def div (f g : F6) : F6 := mul f (inv g)

/-- Representation map and invariant. -/
def toSpec (f : F6) : Cheetah.F6 := ⟨f.a0.toNat, f.a1.toNat, f.a2.toNat, f.a3.toNat, f.a4.toNat, f.a5.toNat⟩
def Valid (f : F6) : Prop :=
  Fp.Valid f.a0 ∧ Fp.Valid f.a1 ∧ Fp.Valid f.a2 ∧ Fp.Valid f.a3 ∧ Fp.Valid f.a4 ∧ Fp.Valid f.a5

/-- From the spec (limbs reduced mod p). -/
def ofSpec (f : Cheetah.F6) : F6 :=
  ⟨Fp.ofNat f.a0, Fp.ofNat f.a1, Fp.ofNat f.a2, Fp.ofNat f.a3, Fp.ofNat f.a4, Fp.ofNat f.a5⟩

end F6
end Wallet.Fast
