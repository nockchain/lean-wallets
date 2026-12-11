/-
  Wallet/CT/ModN.lean — constant-time scalar arithmetic mod n.
  Secret values are `Scalar`s (four `UInt64` limbs) and `UInt64` words only.  Add/sub use carry/borrow words built from
  `ltBit`; selection is by `mask`/`sel`.  No `Nat` arithmetic on secrets.  Public control flow only:
    * `mulBits` branches on the bits of its PUBLIC multiplier list (the bits of p, or of the public challenge);
    * list folds run over fixed public lists.
  `truncGOrder` and `nonceV2` are Horner evaluations in base p (p = 2^64 - 2^32 + 1): `r <- r*p + w (mod n)`, where `r*p`
  is a double-and-add over the 64 public bits of p.  Mathlib-free.  Equality theorems: `Wallet.CT.ModNProofs`.
-/
import Wallet.CT.Prim
import Wallet.CT.Scalar
set_option autoImplicit false

namespace Wallet.CT
namespace ModN

/-- Full adder on words: sum word and carry (inputs: carry-in `c ∈ {0,1}`). -/
@[inline] def adc (a b c : UInt64) : UInt64 × UInt64 :=
  let s1 := a + b
  let c1 := ltBit s1 a
  let s := s1 + c
  let c2 := ltBit s s1
  (s, c1 ||| c2)

/-- Full subtractor on words: difference word and borrow (borrow-in `br ∈ {0,1}`). -/
@[inline] def sbb (a b br : UInt64) : UInt64 × UInt64 :=
  let d1 := a - b
  let b1 := ltBit a b
  let d := d1 - br
  let b2 := ltBit d1 br
  (d, b1 ||| b2)

/-- 4-limb add with carry out. -/
def add4 (a b : Scalar) : Scalar × UInt64 :=
  let r0 := adc a.l0 b.l0 0
  let r1 := adc a.l1 b.l1 r0.2
  let r2 := adc a.l2 b.l2 r1.2
  let r3 := adc a.l3 b.l3 r2.2
  (⟨r0.1, r1.1, r2.1, r3.1⟩, r3.2)

/-- 4-limb subtract with borrow out (borrow = 1 iff a < b). -/
def sub4 (a b : Scalar) : Scalar × UInt64 :=
  let r0 := sbb a.l0 b.l0 0
  let r1 := sbb a.l1 b.l1 r0.2
  let r2 := sbb a.l2 b.l2 r1.2
  let r3 := sbb a.l3 b.l3 r2.2
  (⟨r0.1, r1.1, r2.1, r3.1⟩, r3.2)

/-- `a < b` as a word in {0,1}: the borrow of `a - b`. -/
@[inline] def lt4 (a b : Scalar) : UInt64 := (sub4 a b).2

/-- Limbwise select: `a` where `m` is set, `b` elsewhere. -/
@[inline] def selS (m : UInt64) (a b : Scalar) : Scalar :=
  ⟨sel m a.l0 b.l0, sel m a.l1 b.l1, sel m a.l2 b.l2, sel m a.l3 b.l3⟩

/-- The group order n of Cheetah as limbs. -/
def nS : Scalar :=
  ⟨0xd443623eaed4accf, 0x327aa72330157722, 0x563fbf0f990a37b5, 0x7af2599b3b3f22d0⟩

/-- Subtract n iff the value is ≥ n (by mask). -/
def condSubN (r : Scalar) : Scalar :=
  let d := sub4 r nS
  selS (mask d.2) r d.1

/-- `(a + b) mod n` for `a, b < n`. -/
def addMod (a b : Scalar) : Scalar := condSubN (add4 a b).1

/-- MSB-first double-and-add over a PUBLIC bit list: `bits * x mod n`.  The `if` is on the public bit. -/
def mulBits (x : Scalar) (bits : List Bool) : Scalar :=
  bits.foldl (fun h b => let d := addMod h h; if b then addMod d x else d) Scalar.zero

/-- The 64 bits of p = 2^64 - 2^32 + 1, MSB first (PUBLIC constant). -/
def pBits : List Bool := List.replicate 32 true ++ List.replicate 31 false ++ [true]

/-- `x * p mod n`. -/
def mulP (x : Scalar) : Scalar := mulBits x pBits

/-- A word as a scalar. -/
@[inline] def ofWord (w : UInt64) : Scalar := ⟨w, 0, 0, 0⟩

/-- Horner evaluation in base p, most significant word first, reduced mod n at every step. -/
def hornerP (ws : List UInt64) : Scalar :=
  ws.foldl (fun r w => addMod (mulP r) (ofWord w)) Scalar.zero

/-- MSB-first bits of a PUBLIC Nat (no leading zeros). -/
def msbBits (c : Nat) : List Bool :=
  if c = 0 then [] else msbBits (c / 2) ++ [c % 2 == 1]
termination_by c
decreasing_by omega

/-- `trunc-g-order` of a digest: `d0 + p d1 + p² d2 + p³ d3 mod n`. -/
def ctTrunc (d : List UInt64) : Scalar :=
  hornerP [d.getD 3 0, d.getD 2 0, d.getD 1 0, d.getD 0 0]

/-- v2 nonce from the two 5-word digests: `low5 a + p^5 · low5 b mod n`. -/
def ctNonceV2 (a b : List UInt64) : Scalar :=
  hornerP [b.getD 4 0, b.getD 3 0, b.getD 2 0, b.getD 1 0, b.getD 0 0,
           a.getD 4 0, a.getD 3 0, a.getD 2 0, a.getD 1 0, a.getD 0 0]

/-- `s = (nonce + chal * sk) mod n`; `chal` is PUBLIC (its bits drive the double-and-add). -/
def ctS (nonce sk : Scalar) (chal : Nat) : Scalar :=
  addMod nonce (mulBits sk (msbBits chal))

/-- Secret key from its 8 belts (given as words): the scalar and a validity word in {0,1} (every belt < 2^32, sk ≠ 0,
sk < n), an AND of bits with no short circuit. -/
def ctSkOf8 (w0 w1 w2 w3 w4 w5 w6 w7 : UInt64) : Scalar × UInt64 :=
  let sk : Scalar := ⟨w0 + (w1 <<< 32), w2 + (w3 <<< 32), w4 + (w5 <<< 32), w6 + (w7 <<< 32)⟩
  let ok := ltBit w0 4294967296 &&& ltBit w1 4294967296 &&& ltBit w2 4294967296 &&&
    ltBit w3 4294967296 &&& ltBit w4 4294967296 &&& ltBit w5 4294967296 &&&
    ltBit w6 4294967296 &&& ltBit w7 4294967296
  let nz := 1 ^^^ isZeroBit (sk.l0 ||| sk.l1 ||| sk.l2 ||| sk.l3)
  (sk, ok &&& nz &&& lt4 sk nS)

/-- `ctSkOf8` on a list of belts (public positions; a missing belt reads as 0 and the length is checked by the adapter). -/
def ctSkOf (ws : List UInt64) : Scalar × UInt64 :=
  ctSkOf8 (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) (ws.getD 3 0) (ws.getD 4 0) (ws.getD 5 0) (ws.getD 6 0)
    (ws.getD 7 0)

end ModN
end Wallet.CT
