/-
  Wallet/Cheetah/Curve.lean — the Cheetah curve y^2 = x^3 + x + b over F_p^6, affine with infinity flag, mirroring
  three.hoon:1472-1600 (`a-pt`, `a-id`, `a-gen`, `ch-neg/add/double/scal`, `in-g`).
-/
import Wallet.Cheetah.Field
set_option autoImplicit false

namespace Wallet.Cheetah

/-- `a-pt = [x y inf]`. -/
structure Pt where
  x : F6
  y : F6
  inf : Bool
  deriving DecidableEq, Repr

namespace Curve

/-- Curve coefficient `b = [395 1 0 0 0 0]` (the `a` coefficient is 1). -/
def b : F6 := ⟨395, 1, 0, 0, 0, 0⟩

def gx : F6 := ⟨2754611494552410273, 8599518745794843693, 10526511002404673680, 4830863958577994148,
  375185138577093320, 12938930721685970739⟩
def gy : F6 := ⟨15384029202802550068, 2774812795997841935, 14375303400746062753, 10708493419890101954,
  13187678623570541764, 9990732138772505951⟩

/-- `g-order`, 255 bits. -/
def n : Nat := 0x7af2599b3b3f22d0563fbf0f990a37b5327aa72330157722d443623eaed4accf

/-- `a-id = [f6-zero f6-one %.y]`. -/
def id : Pt := ⟨F6.zero, F6.one, true⟩
/-- `a-gen = [gx gy %.n]`. -/
def gen : Pt := ⟨gx, gy, false⟩

/-- Weierstrass equation (affine points only; the identity is on the curve by convention). -/
def onCurve (P : Pt) : Bool :=
  P.inf || (F6.square P.y == F6.add (F6.add (F6.mul P.x (F6.square P.x)) P.x) b)

def chNeg (P : Pt) : Pt := ⟨P.x, F6.neg P.y, P.inf⟩

def chAddUnsafe (P Q : Pt) : Pt :=
  let slope := F6.div (F6.sub P.y Q.y) (F6.sub P.x Q.x)
  let xOut := F6.sub (F6.square slope) (F6.add P.x Q.x)
  ⟨xOut, F6.sub (F6.mul slope (F6.sub P.x xOut)) P.y, false⟩

def chDoubleUnsafe (P : Pt) : Pt :=
  let slope := F6.div (F6.add (F6.scal 3 (F6.square P.x)) F6.one) (F6.scal 2 P.y)
  let xOut := F6.sub (F6.square slope) (F6.scal 2 P.x)
  ⟨xOut, F6.sub (F6.mul slope (F6.sub P.x xOut)) P.y, false⟩

def chDouble (P : Pt) : Pt :=
  if P.inf then id
  else if P.y = F6.zero then id
  else chDoubleUnsafe P

def chAdd (P Q : Pt) : Pt :=
  if P.inf then Q
  else if Q.inf then P
  else if P = chNeg Q then id
  else if P = Q then chDouble P
  else chAddUnsafe P Q

/-- Double-and-add over the bits of `k`, least significant first (as `ch-scal`), accumulator `acc`. -/
def chScalAux (k : Nat) (acc P : Pt) : Pt :=
  if h : k = 0 then acc
  else chScalAux (k / 2) (if k % 2 = 0 then acc else chAdd acc P) (chDouble P)
termination_by k
decreasing_by omega

/-- `ch-scal`: `[k] P`. -/
def chScal (k : Nat) (P : Pt) : Pt := chScalAux k id P

/-- `in-g`: `[n] P = O`. -/
def inG (P : Pt) : Prop := chScal n P = id

instance (P : Pt) : Decidable (inG P) := inferInstanceAs (Decidable (chScal n P = id))

end Curve
end Wallet.Cheetah
