/-
  Wallet/CT/Tip5.lean — constant-time Tip5.  Table-free S-box: for b < 256,
  `lookupTable[b] = ((b+1)^3 - 1) mod 257`.  Only UInt64 arithmetic; `% 257` is by a public constant.
  The permutation's field ops are `Wallet.CT.Fp` (branch-free); only public tables/constants (`mdsC`, `rcTab`, `RINV`,
  `initVar`, `EPS`, `State`) come from `Wallet.Fast.Tip5`.  Equality: `Wallet.CT.Tip5Proofs`.
-/
import Wallet.Fast.Tip5
import Wallet.CT.Field
set_option autoImplicit false

namespace Wallet.CT
namespace Tip5
open Wallet.Fast (EPS)
open Wallet.Fast.Tip5 (State mdsC rcTab RINV initVar)

/-- `((b+1)^3 - 1) mod 257` for `b < 256` (no branch, no table). -/
@[inline] def sboxByte (b : UInt64) : UInt64 :=
  let y := b + 1
  (y * y * y - 1) % 257

/-- Byte-wise S-box of one lane; the fold bound 8 is public. -/
def ctLookupLane (x : UInt64) : UInt64 :=
  (List.range 8).foldl
    (fun acc k => acc + (sboxByte ((x >>> (8 * k).toUInt64) &&& 255)) <<< (8 * k).toUInt64) 0

/-- `x^7` using only the CT field ops. -/
@[inline] def ctPow7 (x : UInt64) : UInt64 :=
  let x2 := Wallet.CT.Fp.mul x x
  let x4 := Wallet.CT.Fp.mul x2 x2
  Wallet.CT.Fp.mul (Wallet.CT.Fp.mul x4 x2) x

/-- MDS layer using only the CT field ops (indices and `mdsC` are public). -/
def ctLinearLayer (s : State) : State :=
  ((List.range 16).map fun i =>
    (List.range 16).foldl
      (fun acc j => Wallet.CT.Fp.add acc (Wallet.CT.Fp.mul (mdsC i j) (s.getD j 0))) 0).toArray

/-- Digest words using only the CT field ops. -/
def ctDigestOf (s : State) : List UInt64 := (s.toList.take 5).map fun a => Wallet.CT.Fp.mul a RINV

/-- `montify` on a Nat limb (public spec-level input), CT multiplication. -/
def ctMontifyN (x : Nat) : UInt64 := Wallet.CT.Fp.mul ((x % Cheetah.p).toUInt64) EPS

def ctSboxLayer (s : State) : State :=
  ((List.range 16).map fun i => if i < 4 then ctLookupLane (s.getD i 0) else ctPow7 (s.getD i 0)).toArray

def ctRound (i : Nat) (s : State) : State :=
  let b := ctLinearLayer (ctSboxLayer s)
  ((List.range 16).map fun j => Wallet.CT.Fp.add (rcTab.getD (i * 16 + j) 0) (b.getD j 0)).toArray

def ctPermute (s : State) : State := (List.range 7).foldl (fun st i => ctRound i st) s

def ctAbsorbBlock (s : State) (blk : List UInt64) : State := ctPermute (blk ++ s.toList.drop 10).toArray

def ctAbsorbFuel : Nat → State → List UInt64 → State
  | 0, s, _ => s
  | n + 1, s, l => if l.isEmpty then s else ctAbsorbFuel n (ctAbsorbBlock s (l.take 10)) (l.drop 10)

def ctHashVarlenW (inp : List Nat) : List UInt64 :=
  let blocks := (Wallet.Tip5.pad inp).map ctMontifyN
  ctDigestOf (ctAbsorbFuel (blocks.length / 10 + 1) initVar blocks)

def ctHashVarlen (inp : List Nat) : List Nat := (ctHashVarlenW inp).map UInt64.toNat

end Tip5
end Wallet.CT
