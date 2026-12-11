/-
  Wallet/Fast/Tip5.lean — fast Tip5 `hashVarlen` on canonical `UInt64` limbs.

  State = `Array UInt64` of length 16.  Same shape as the List-based
  spec `Wallet.Tip5` (so the refinement proof is per layer, then per round, then the permutation and the sponge):
    * S-box: lanes 0..3 byte-wise through `lookupTab` (the spec's table, converted once to `UInt64`), lanes 4..15 `x^7` by `Fp.mul`;
    * MDS: the spec's circulant row `mdsRow0` (converted once), dot products with `Fp.mul`/`Fp.add` (canonical, exact mod p);
    * round constants: `rcTab` = spec constants times `2^64` mod p (what the crate precomputes), converted once.
  The constant tables are DEFINED FROM the spec's literal lists by `List.map`, so table equality is by construction.
  Total: structural recursion / `List` folds; no `partial`.  Mathlib-free.  Refinement: `Wallet.Fast.Tip5Proofs`.
-/
import Wallet.Fast.Field
import Wallet.Tip5
set_option autoImplicit false

namespace Wallet.Fast
namespace Tip5

abbrev State := Array UInt64

/-- The spec's `LOOKUP_TABLE` as words (one conversion at initialisation). -/
def lookupTab : Array UInt64 := (Wallet.Tip5.lookupTable.map Nat.toUInt64).toArray
/-- The spec's first MDS row as words. -/
def mdsTab : Array UInt64 := (Wallet.Tip5.mdsRow0.map Nat.toUInt64).toArray
/-- The spec's round constants times `2^64`, reduced mod p (`rcMont`), as words. -/
def rcTab : Array UInt64 := (Wallet.Tip5.roundConstants.map fun c => Fp.ofNat (c * 2 ^ 64)).toArray
/-- `R^-1 mod p` (the spec's `Rinv`) as a word. -/
def RINV : UInt64 := 18446744065119617025

/-- Byte-wise lookup of one lane (8 little-endian bytes). -/
def lookupLane (x : UInt64) : UInt64 :=
  (List.range 8).foldl
    (fun acc k => acc + (lookupTab.getD (((x >>> (8 * k).toUInt64) &&& 255).toNat) 0) <<< (8 * k).toUInt64) 0

/-- `x^7`. -/
@[inline] def pow7 (x : UInt64) : UInt64 :=
  let x2 := Fp.mul x x
  let x4 := Fp.mul x2 x2
  Fp.mul (Fp.mul x4 x2) x

def sboxLayer (s : State) : State :=
  ((List.range 16).map fun i => if i < 4 then lookupLane (s.getD i 0) else pow7 (s.getD i 0)).toArray

/-- `MDS_MATRIX_I64[i][j]` (row `i` = row 0 rotated right by `i`). -/
@[inline] def mdsC (i j : Nat) : UInt64 := mdsTab.getD ((j + 16 - i % 16) % 16) 0

def linearLayer (s : State) : State :=
  ((List.range 16).map fun i =>
    (List.range 16).foldl (fun acc j => Fp.add acc (Fp.mul (mdsC i j) (s.getD j 0))) 0).toArray

def round (i : Nat) (s : State) : State :=
  let b := linearLayer (sboxLayer s)
  ((List.range 16).map fun j => Fp.add (rcTab.getD (i * 16 + j) 0) (b.getD j 0)).toArray

def permute (s : State) : State := (List.range 7).foldl (fun st i => round i st) s

def initVar : State := (List.replicate 16 0).toArray

def absorbBlock (s : State) (blk : List UInt64) : State := permute (blk ++ s.toList.drop 10).toArray

def absorbFuel : Nat → State → List UInt64 → State
  | 0, s, _ => s
  | n + 1, s, l => if l.isEmpty then s else absorbFuel n (absorbBlock s (l.take 10)) (l.drop 10)

def digestOf (s : State) : List UInt64 := (s.toList.take 5).map fun a => Fp.mul a RINV

/-- `montify` on a limb: `x * 2^64 mod p = (x mod p) * ε mod p`.  Accepts ANY Nat (reduced first). -/
@[inline] def montify (x : Nat) : UInt64 := Fp.mul (Fp.ofNat x) EPS

/-- `hash_varlen` as words. -/
def hashVarlenW (inp : List Nat) : List UInt64 :=
  let blocks := (Wallet.Tip5.pad inp).map montify
  digestOf (absorbFuel (blocks.length / 10 + 1) initVar blocks)

/-- `hash_varlen`, Nat in / Nat out (the spec's interface). -/
def hashVarlen (inp : List Nat) : List Nat := (hashVarlenW inp).map UInt64.toNat

end Tip5
end Wallet.Fast
