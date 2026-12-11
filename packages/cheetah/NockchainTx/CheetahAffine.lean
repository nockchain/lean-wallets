/-
# Partial affine reference for GAP-008

Control flow and coordinate expressions follow pinned `ztd/three.hoon:1548-1618,1662-1691`.
The inverse is an explicit parameter: Hoon's polynomial extended-Euclid inverse and the executable
Fermat inverse are NOT proved equivalent here. The concrete `fermatInverse` instance lets small
edge witnesses run; it is not a claim of universal field or coordinate correspondence.

Unlike a curve-membership abstraction, this reference retains based off-curve inputs and their
zero-denominator bails. Infinity branches preserve the same affine representations as Hoon.
-/
import NockchainTx.Cheetah

namespace NockchainTx.Cheetah.Affine
open NockchainTx.V1 NockchainTx.Canonical.V1

abbrev Result (α : Type) := Except ArithmeticError α

/-- The reference's unresolved inversion implementation boundary. Division checks zero first. -/
abbrev Inverse := F6 → F6

def fermatInverse (value : F6) : F6 := F6.pow value (prime ^ 6 - 2)

def identity : AffinePoint := { x := F6.zero, y := F6.one, inf := true }

def neg (point : AffinePoint) : AffinePoint := { point with y := F6.neg point.y }

def divWith (inverse : Inverse) (numerator denominator : F6) : Result F6 :=
  if denominator = F6.zero then .error .divisionByZero
  else .ok (numerator.mul (inverse denominator))

/-- Pinned `ch-double`, including canonical identity for infinity and zero-y inputs. -/
def doubleWith (inverse : Inverse) (point : AffinePoint) : Result AffinePoint := do
  if point.inf || point.y = F6.zero then return identity
  let slope ← divWith inverse ((F6.scale 3 (F6.square point.x)).add F6.one) (F6.scale 2 point.y)
  let x := slope.square.sub (F6.scale 2 point.x)
  return { x, y := (slope.mul (F6.sub point.x x)).sub point.y, inf := false }

/-- Pinned `ch-add`: inverse before equal, then the partial generic affine formula. -/
def addWith (inverse : Inverse) (left right : AffinePoint) : Result AffinePoint := do
  if left.inf then return right
  if right.inf then return left
  if left = neg right then return identity
  if left = right then doubleWith inverse left
  else
    let slope ← divWith inverse (F6.sub left.y right.y) (F6.sub left.x right.x)
    let x := slope.square.sub (F6.add left.x right.x)
    return { x, y := (slope.mul (F6.sub left.x x)).sub left.y, inf := false }

def scalarLoop (inverse : Inverse) (scalar : Nat) (base acc : AffinePoint) :
    Result AffinePoint :=
  if scalar = 0 then .ok acc
  else do
    let next ← if scalar % 2 = 0 then .ok acc else addWith inverse acc base
    let doubled ← doubleWith inverse base
    scalarLoop inverse (scalar / 2) doubled next
termination_by scalar
decreasing_by omega

def scalarWith (inverse : Inverse) (scalar : Nat) (point : AffinePoint) : Result AffinePoint :=
  scalarLoop inverse scalar point identity

/-- The based belt-Schnorr entry point with the affine source equation and fallible result. -/
def verifyWith (inverse : Inverse) (pubkey : AffinePoint) (message : Digest)
    (signature : SchnorrSignature) : SignatureResult := do
  if !pubkey.based prime || !signature.based then return false
  let chal := t8ToScalar signature.chal
  let sig := t8ToScalar signature.sig
  if chal = 0 || groupOrder ≤ chal || sig = 0 || groupOrder ≤ sig then return false
  let positive ← scalarWith inverse sig generator
  let negative ← scalarWith inverse chal pubkey
  let sum ← addWith inverse positive (neg negative)
  return challenge sum pubkey message == chal

def batchWith (inverse : Inverse) (jobs : List SignatureJob) : SignatureResult :=
  allResults (fun job => verifyWith inverse job.pubkey job.message job.signature) jobs

@[simp] theorem divWith_zero (inverse : Inverse) (numerator : F6) :
    divWith inverse numerator F6.zero = .error .divisionByZero := by
  simp [divWith]

/-- A based off-curve same-x input need not be equal or inverse. The denominator check, not a
    presumed curve group law, owns the failure of that source branch. -/
theorem addWith_zero_denominator (inverse : Inverse) (left right : AffinePoint)
    (leftFinite : left.inf = false) (rightFinite : right.inf = false)
    (notInverse : left ≠ neg right) (notEqual : left ≠ right)
    (zeroDenominator : F6.sub left.x right.x = F6.zero) :
    addWith inverse left right = .error .divisionByZero := by
  simp [addWith, leftFinite, rightFinite, notInverse, notEqual, zeroDenominator,
    divWith]

/-- Byte-relevant infinity coordinates are retained by the same source branch. -/
theorem addWith_left_infinity (inverse : Inverse) (left right : AffinePoint)
    (infinite : left.inf = true) : addWith inverse left right = .ok right := by
  simp [addWith, infinite]
  rfl

@[simp] theorem doubleWith_zero_y (inverse : Inverse) (point : AffinePoint)
    (zeroY : point.y = F6.zero) : doubleWith inverse point = .ok identity := by
  simp [doubleWith, zeroY]
  rfl

@[simp] theorem scalarWith_zero (inverse : Inverse) (point : AffinePoint) :
    scalarWith inverse 0 point = .ok identity := by
  simp [scalarWith, scalarLoop]

/-- The fallible reference uses the existing based, nonzero Fermat inverse exactly. This lemma
    identifies the implementation boundary; it does not assert the inverse field law. -/
theorem fermatInverse_boundary (value : F6) (nonzero : value ≠ F6.zero) :
    F6.inv? value = some (fermatInverse value) := by
  simp only [F6.inv?, if_neg nonzero]
  rfl

end NockchainTx.Cheetah.Affine
