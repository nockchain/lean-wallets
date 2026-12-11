/-
  Wallet/Fast/Curve.lean — projective points on the Cheetah curve `y² = x³ + x + b` over the fast `F6`
  (node fast-curve; refinement to the affine spec `Wallet.Cheetah.Curve` in `Wallet.Fast.CurveProofs`).

  A point is `(X : Y : Z)` with affine `(X/Z, Y/Z)`; `Z = 0` is the identity (every such triple is "infinity").
  No flag, no field inversion in `add`/`dbl`; one `F6.inv` per scalar multiplication, in `toAffine`.
  The spec's exceptional branches are mirrored EXPLICITLY, in the same order as `chAdd`/`chDouble`:
    * `P` or `Q` is the identity                      (spec: `P.inf`, `Q.inf`),
    * `P = -Q` (x equal, y opposite)                  (spec: `P = chNeg Q` → id),
    * `P = Q`                                          (spec: `P = Q` → `chDouble P`),
    * `y = 0` in `dbl`                                  (spec: `P.y = 0` → id),
    * otherwise the generic chord formula             (spec: `chAddUnsafe`).
  In `add`, "x equal and not opposite" is decided as "`P = Q`": exact on curve points (x1 = x2 ⇒ y1 = ±y2), which is the
  hypothesis of the refinement theorem.  `add` and `dbl` are NOT branch-free (case splits).
  Mathlib-free.
-/
import Wallet.Fast.F6
import Wallet.Cheetah.Curve
set_option autoImplicit false

namespace Wallet.Fast

/-- Projective point `(X : Y : Z)`; `Z = 0` is the identity. -/
structure Pt where
  X : F6
  Y : F6
  Z : F6
  deriving Inhabited, Repr

namespace Pt

/-- The identity `(0 : 1 : 0)`. -/
def inf : Pt := ⟨F6.zero, F6.one, F6.zero⟩

def isInf (P : Pt) : Bool := P.Z.beq F6.zero

/-- Coordinates reduced from a spec affine point (identity flag respected). -/
def ofAffine (P : Cheetah.Pt) : Pt :=
  if P.inf then inf else ⟨F6.ofSpec P.x, F6.ofSpec P.y, F6.one⟩

/-- `(X : -Y : Z)`. -/
def neg (P : Pt) : Pt := ⟨P.X, F6.neg P.Y, P.Z⟩

/-- Affine image, ONE inversion: `Z = 0 ↦ Curve.id`, else `(X/Z, Y/Z)`. -/
def toAffine (P : Pt) : Cheetah.Pt :=
  if P.Z.beq F6.zero then Cheetah.Curve.id
  else
    let zi := F6.inv P.Z
    ⟨(F6.mul P.X zi).toSpec, (F6.mul P.Y zi).toSpec, false⟩

/-- Doubling formula (`a = 1`), valid for `Z ≠ 0`, `Y ≠ 0`:
    `w = 3X² + Z²`, `s = 2YZ`, `R = Ys`, `B = 2XR`, `h = w² - 2B`, `(X', Y', Z') = (hs, w(B - h) - 2R², s³)`. -/
def dblCore (P : Pt) : Pt :=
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

/-- Mirrors `chDouble`: identity (`Z = 0`) and `y = 0` give the identity. -/
def dbl (P : Pt) : Pt :=
  if P.Z.beq F6.zero || P.Y.beq F6.zero then inf else dblCore P

/-- Chord formula (add-1998-cmo-2), valid for `Z1 Z2 ≠ 0` and `X1 Z2 ≠ X2 Z1`. -/
def addCore (Z1Z2 U1 S1 U2 S2 : F6) : Pt :=
  let u := F6.sub S2 S1
  let v := F6.sub U2 U1
  let vv := F6.square v
  let vvv := F6.mul v vv
  let R := F6.mul vv U1
  let A := F6.sub (F6.sub (F6.mul (F6.square u) Z1Z2) vvv) (F6.add R R)
  ⟨F6.mul v A, F6.sub (F6.mul u (F6.sub R A)) (F6.mul vvv S1), F6.mul vvv Z1Z2⟩

/-- Mirrors `chAdd`: identity cases, then `x` equal (`U1 = U2`): `P = -Q` → identity, else (`P = Q`) → `dbl P`; else chord. -/
def add (P Q : Pt) : Pt :=
  if P.Z.beq F6.zero then Q
  else if Q.Z.beq F6.zero then P
  else
    let U1 := F6.mul P.X Q.Z
    let U2 := F6.mul Q.X P.Z
    let S1 := F6.mul P.Y Q.Z
    let S2 := F6.mul Q.Y P.Z
    if U1.beq U2 then
      (if S1.beq (F6.neg S2) then inf else dbl P)
    else addCore (F6.mul P.Z Q.Z) U1 S1 U2 S2

/-- Double-and-add, least significant bit first, exactly the spec's `chScalAux` schedule (the spec's final, unused
    doubling is skipped). -/
def scalAux (k : Nat) (acc P : Pt) : Pt :=
  if h : k = 0 then acc
  else
    let acc' := if k % 2 = 0 then acc else add acc P
    if k / 2 = 0 then acc' else scalAux (k / 2) acc' (dbl P)
termination_by k
decreasing_by omega

/-- `[k] P` (`k` public: the loop branches on its bits). -/
def scal (k : Nat) (P : Pt) : Pt := scalAux k inf P

end Pt
end Wallet.Fast
