/-
  Wallet/CT/Curve.lean — constant-time `[k]G`.
  `ctAdd` is compute-all-and-select over the existing add/dbl formulas (no `if`, `match` or `Bool` on data);
  `ctScal` is a fixed 256-step LSB-first ladder driven by a public counter; `ctToAffine` inverts by the Fermat
  schedule (public exponent) and selects the identity by a mask.  Equalities: `Wallet.CT.CurveProofs`.  Mathlib-free.
  The only `if`s live on PUBLIC data: none in this file itself (the doubling of the PUBLIC base point `Pᵢ` calls
  the branching `Pt.dbl`, whose branches test coordinates of the public point `[2^i]G`).
-/
import Wallet.CT.F6
import Wallet.CT.Scalar
import Wallet.Fast.Curve
import Wallet.Fast.Verify
set_option autoImplicit false

namespace Wallet.CT
open Wallet.Fast

/-- Limb-wise point select by a word mask (`m` all-ones: `P`; zero: `Q`). -/
@[inline] def Pt.sel (m : UInt64) (P Q : Pt) : Pt :=
  ⟨F6.sel m P.X Q.X, F6.sel m P.Y Q.Y, F6.sel m P.Z Q.Z⟩

/-- `Pt.dblCore` on the CT field ops. -/
def ctDblCore (P : Pt) : Pt :=
  let XX := F6.square P.X
  let ZZ := F6.square P.Z
  let w := F6.add (F6.add XX (F6.add XX XX)) ZZ
  let YZ := F6.mul P.Y P.Z
  let s := F6.add YZ YZ
  let sss := F6.mul s (F6.square s)
  let R := F6.mul P.Y s
  let RR := F6.square R
  let XR := F6.mul P.X R
  let B := F6.add XR XR
  let h := F6.sub (F6.square w) (F6.add B B)
  ⟨F6.mul h s, F6.sub (F6.mul w (F6.sub B h)) (F6.add RR RR), sss⟩

/-- `Pt.addCore` on the CT field ops. -/
def ctAddCore (Z1Z2 U1 S1 U2 S2 : T6) : Pt :=
  let u := F6.sub S2 S1
  let v := F6.sub U2 U1
  let vv := F6.square v
  let vvv := F6.mul v vv
  let R := F6.mul vv U1
  let A := F6.sub (F6.sub (F6.mul (F6.square u) Z1Z2) vvv) (F6.add R R)
  ⟨F6.mul v A, F6.sub (F6.mul u (F6.sub R A)) (F6.mul vvv S1), F6.mul vvv Z1Z2⟩

/-- Compute-all-and-select add: all branches of `Pt.add` evaluated, then chosen by masks (priority order of `Pt.add`). -/
def ctAdd (P Q : Pt) : Pt :=
  let U1 := F6.mul P.X Q.Z
  let U2 := F6.mul Q.X P.Z
  let S1 := F6.mul P.Y Q.Z
  let S2 := F6.mul Q.Y P.Z
  let z1 := F6.eqBit P.Z Fast.F6.zero
  let z2 := F6.eqBit Q.Z Fast.F6.zero
  let u := F6.eqBit U1 U2
  let sn := F6.eqBit S1 (F6.neg S2)
  let y0 := F6.eqBit P.Y Fast.F6.zero
  let gen := ctAddCore (F6.mul P.Z Q.Z) U1 S1 U2 S2
  let dd := Pt.sel (mask y0) Pt.inf (ctDblCore P)
  let e := Pt.sel (mask sn) Pt.inf dd
  let r := Pt.sel (mask u) e gen
  let r := Pt.sel (mask z2) P r
  Pt.sel (mask z1) Q r

/-- Fixed-length ladder: `n` steps from bit `i`, LSB first.  `n` is a public counter. -/
def ctLoop : Nat → Scalar → Nat → Pt → Pt → Pt
  | 0, _, _, acc, _ => acc
  | n + 1, k, i, acc, P =>
    ctLoop n k (i + 1) (Pt.sel (mask (k.bit i)) (ctAdd acc P) acc) (Pt.dbl P)

/-- `[k] P` for a 256-bit secret scalar `k` and a PUBLIC point `P`. -/
def ctScal (k : Scalar) (P : Pt) : Pt := ctLoop 256 k 0 Pt.inf P

/-- Fermat inverse with the CT field multiplication (public exponent `p^6 - 2`). -/
def ctInvFermat (f : T6) : T6 := Cheetah.powBy F6.mul Fast.F6.one f (Cheetah.p ^ 6 - 2)

/-- Affine image: one Fermat inversion; `Z = 0` selected by mask to the identity. -/
def ctToAffine (P : Pt) : Cheetah.Pt :=
  let z0 := F6.eqBit P.Z Fast.F6.zero
  let zi := ctInvFermat P.Z
  let x := F6.sel (mask z0) Fast.F6.zero (F6.mul P.X zi)
  let y := F6.sel (mask z0) Fast.F6.one (F6.mul P.Y zi)
  ⟨x.toSpec, y.toSpec, z0 == 1⟩

/-- Constant-time `[k]G`. -/
def ctMulG (k : Scalar) : Cheetah.Pt := ctToAffine (ctScal k Verify.genP)

end Wallet.CT
