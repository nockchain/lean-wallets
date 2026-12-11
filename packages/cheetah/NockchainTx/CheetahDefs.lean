-- Split from NockchainTx/Cheetah.lean (Nock Pure, Apache-2.0): definitions only, Mathlib-free. No def changed except that `private` was dropped from helper defs the proof module also uses. See NOTICE.

import NockchainTx.CanonicalDefs

/-
# Cheetah Schnorr and V1 `%pkh` lock verification

Executable transcription of the Cheetah affine Schnorr verifier and the V1 `%pkh` lock checker at
Nockchain commit `ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`.

The pinned Hoon `batch-verify` arm is `levy batch verify`: false and arithmetic failure both
short-circuit, with distinct outcomes. `verifyResult` retains this distinction; `verify` projects
acceptance for the existing Boolean transaction model.  Scalar
multiplication uses standard Jacobian coordinates to avoid hundreds of extension-field inversions;
exact fixture and known-answer differentials check its observable affine result against Rust.
-/

namespace NockchainTx
namespace Cheetah

open NockchainTx.V1
open NockchainTx.Canonical.V1

abbrev F6 := Belt6
abbrev AffinePoint := SchnorrPubkey

def prime : Nat := NockchainTx.Tip5.prime

def groupOrder : Nat :=
  0x7af2599b3b3f22d0563fbf0f990a37b5327aa72330157722d443623eaed4accf

namespace F6

def zero : F6 := { limb0 := 0, limb1 := 0, limb2 := 0, limb3 := 0, limb4 := 0, limb5 := 0 }
def one : F6 := { zero with limb0 := 1 }

def addB (left right : Nat) : Nat := (left + right) % prime
def mulB (left right : Nat) : Nat := (left * right) % prime
def negB (value : Nat) : Nat := if value % prime = 0 then 0 else prime - value % prime
def subB (left right : Nat) : Nat := addB left (negB right)
def sumB (values : List Nat) : Nat := values.foldl addB 0

def add (left right : F6) : F6 :=
  { limb0 := addB left.limb0 right.limb0
    limb1 := addB left.limb1 right.limb1
    limb2 := addB left.limb2 right.limb2
    limb3 := addB left.limb3 right.limb3
    limb4 := addB left.limb4 right.limb4
    limb5 := addB left.limb5 right.limb5 }

def neg (value : F6) : F6 :=
  { limb0 := negB value.limb0
    limb1 := negB value.limb1
    limb2 := negB value.limb2
    limb3 := negB value.limb3
    limb4 := negB value.limb4
    limb5 := negB value.limb5 }

def sub (left right : F6) : F6 :=
  { limb0 := subB left.limb0 right.limb0
    limb1 := subB left.limb1 right.limb1
    limb2 := subB left.limb2 right.limb2
    limb3 := subB left.limb3 right.limb3
    limb4 := subB left.limb4 right.limb4
    limb5 := subB left.limb5 right.limb5 }

def scale (scalar : Nat) (value : F6) : F6 :=
  { limb0 := mulB scalar value.limb0
    limb1 := mulB scalar value.limb1
    limb2 := mulB scalar value.limb2
    limb3 := mulB scalar value.limb3
    limb4 := mulB scalar value.limb4
    limb5 := mulB scalar value.limb5 }

/-- Multiplication in `F_p[x]/(x^6 - 7)`. -/
def mul (a b : F6) : F6 :=
  { limb0 := sumB [
      mulB a.limb0 b.limb0,
      mulB 7 (sumB [mulB a.limb1 b.limb5, mulB a.limb2 b.limb4,
        mulB a.limb3 b.limb3, mulB a.limb4 b.limb2, mulB a.limb5 b.limb1])]
    limb1 := sumB [mulB a.limb0 b.limb1, mulB a.limb1 b.limb0,
      mulB 7 (sumB [mulB a.limb2 b.limb5, mulB a.limb3 b.limb4,
        mulB a.limb4 b.limb3, mulB a.limb5 b.limb2])]
    limb2 := sumB [mulB a.limb0 b.limb2, mulB a.limb1 b.limb1,
      mulB a.limb2 b.limb0, mulB 7 (sumB [mulB a.limb3 b.limb5,
        mulB a.limb4 b.limb4, mulB a.limb5 b.limb3])]
    limb3 := sumB [mulB a.limb0 b.limb3, mulB a.limb1 b.limb2,
      mulB a.limb2 b.limb1, mulB a.limb3 b.limb0,
      mulB 7 (sumB [mulB a.limb4 b.limb5, mulB a.limb5 b.limb4])]
    limb4 := sumB [mulB a.limb0 b.limb4, mulB a.limb1 b.limb3,
      mulB a.limb2 b.limb2, mulB a.limb3 b.limb1, mulB a.limb4 b.limb0,
      mulB 7 (mulB a.limb5 b.limb5)]
    limb5 := sumB [mulB a.limb0 b.limb5, mulB a.limb1 b.limb4,
      mulB a.limb2 b.limb3, mulB a.limb3 b.limb2, mulB a.limb4 b.limb1,
      mulB a.limb5 b.limb0] }

def square (value : F6) : F6 := mul value value

def pow (base : F6) (exponent : Nat) : F6 :=
  if exponent = 0 then one
  else
    let half := pow base (exponent / 2)
    let squared := square half
    if exponent % 2 = 0 then squared else mul squared base
termination_by exponent
decreasing_by omega

/-- Fermat inversion in the six-degree extension field. -/
def inv? (value : F6) : Option F6 :=
  if value = zero then none else some (pow value (prime ^ 6 - 2))

def limbs (value : F6) : List Nat :=
  [value.limb0, value.limb1, value.limb2, value.limb3, value.limb4, value.limb5]

end F6

structure Point where
  x : F6
  y : F6
  z : F6
deriving Repr, DecidableEq

namespace Point

def infinity : Point := { x := F6.zero, y := F6.one, z := F6.zero }

def ofAffine (point : AffinePoint) : Point :=
  if point.inf then infinity else { x := point.x, y := point.y, z := F6.one }

def neg (point : Point) : Point := { point with y := point.y.neg }

/-- Jacobian doubling for `y² = x³ + x + (395 + u)` over `F_p[u]/(u^6-7)`. -/
def double (point : Point) : Point :=
  if point.z = F6.zero || point.y = F6.zero then infinity
  else
    let a := point.x.square
    let b := point.y.square
    let c := b.square
    let d := ((point.x.add b).square.sub a |>.sub c).scale 2
    let z2 := point.z.square
    let e := (a.scale 3).add z2.square
    let f := e.square
    let x3 := f.sub (d.scale 2)
    let y3 := (e.mul (d.sub x3)).sub (c.scale 8)
    let z3 := (point.y.mul point.z).scale 2
    { x := x3, y := y3, z := z3 }

/-- Hoon's branch structure around the ordinary Jacobian addition formula.  For valid curve
    points, equal affine x-coordinates imply equality or negation.  A merely based, off-curve
    input can violate that implication; pinned affine Hoon then divides by zero.  `none` retains
    that exceptional boundary instead of silently treating every unequal same-x pair as inverse. -/
def add? (left right : Point) : Option Point :=
  if left.z = F6.zero then some right
  else if right.z = F6.zero then some left
  else
    let z1z1 := left.z.square
    let z2z2 := right.z.square
    let u1 := left.x.mul z2z2
    let u2 := right.x.mul z1z1
    let s1 := left.y.mul (right.z.mul z2z2)
    let s2 := right.y.mul (left.z.mul z1z1)
    if u1 = u2 then
      if s1 = s2.neg then some infinity
      else if s1 = s2 then some left.double
      else none
    else
      let h := u2.sub u1
      let i := (h.scale 2).square
      let j := h.mul i
      let r := (s2.sub s1).scale 2
      let v := u1.mul i
      let x3 := (r.square.sub j).sub (v.scale 2)
      let y3 := (r.mul (v.sub x3)).sub ((s1.mul j).scale 2)
      let z3 := (((left.z.add right.z).square.sub z1z1).sub z2z2).mul h
      some { x := x3, y := y3, z := z3 }

def scalarLoop? (scalar : Nat) (base acc : Point) : Option Point :=
  if scalar = 0 then some acc
  else
    match if scalar % 2 = 0 then some acc else acc.add? base with
    | none => none
    | some nextAcc => scalarLoop? (scalar / 2) base.double nextAcc
termination_by scalar
decreasing_by omega

def scalarMul? (scalar : Nat) (point : Point) : Option Point :=
  scalarLoop? scalar point infinity

def affine? (point : Point) : Option AffinePoint := do
  if point.z = F6.zero then
    return { x := F6.zero, y := F6.one, inf := true }
  let zInv ← point.z.inv?
  let zInv2 := zInv.square
  let zInv3 := zInv2.mul zInv
  return { x := point.x.mul zInv2, y := point.y.mul zInv3, inf := false }

end Point

def generator : AffinePoint :=
  { x := {
      limb0 := 2_754_611_494_552_410_273
      limb1 := 8_599_518_745_794_843_693
      limb2 := 10_526_511_002_404_673_680
      limb3 := 4_830_863_958_577_994_148
      limb4 := 375_185_138_577_093_320
      limb5 := 12_938_930_721_685_970_739 }
    y := {
      limb0 := 15_384_029_202_802_550_068
      limb1 := 2_774_812_795_997_841_935
      limb2 := 14_375_303_400_746_062_753
      limb3 := 10_708_493_419_890_101_954
      limb4 := 13_187_678_623_570_541_764
      limb5 := 9_990_732_138_772_505_951 }
    inf := false }

def belt8Limbs (value : Belt8) : List Nat :=
  [value.limb0, value.limb1, value.limb2, value.limb3,
    value.limb4, value.limb5, value.limb6, value.limb7]

/-- Hoon `(met 5 limb)`, under the canonical `< 2^32` signature-limb precondition. -/
def met5Canonical (limb : Nat) : Nat := if limb = 0 then 0 else 1

/-- Exact `rap 5` reconstruction used by `t8-to-atom`.  A zero limb consumes no block. -/
def t8ToScalar (value : Belt8) : Nat :=
  (belt8Limbs value).foldr
    (fun limb acc => limb + acc * 2 ^ (32 * met5Canonical limb)) 0

def truncateToGroupOrder (digest : Digest) : Nat :=
  (digest.limb0 + prime * digest.limb1 + prime ^ 2 * digest.limb2 +
    prime ^ 3 * digest.limb3) % groupOrder

def challenge (scalar pubkey : AffinePoint) (message : Digest) : Nat :=
  let input := F6.limbs scalar.x ++ F6.limbs scalar.y ++ F6.limbs pubkey.x ++
    F6.limbs pubkey.y ++ message.limbs
  truncateToGroupOrder (NockchainTx.Tip5.digestOfLimbs (NockchainTx.Tip5.hashVarlen input))

/-- The arithmetic bail reached by the pinned affine verifier on a zero denominator. -/
inductive ArithmeticError where
  | divisionByZero
deriving Repr, DecidableEq

abbrev SignatureResult := Except ArithmeticError Bool

/-- Acceptance-only projection used by the original transaction model. It intentionally forgets
    the distinction between arithmetic bails and ordinary invalid signatures; public-cord
    correspondence must retain `SignatureResult` or require a non-bailing execution. -/
def rejectOnError : SignatureResult → Bool
  | .ok valid => valid
  | .error _ => false

/-- Executable Jacobian verifier retaining the arithmetic outcome. `CheetahCoordinates` proves the
    coordinate formulas agree with the affine source under its explicit finiteness condition, and
    `CheetahOrder` discharges that condition for every accepted signature scalar. -/
def verifyResult (pubkey : AffinePoint) (message : Digest)
    (signature : SchnorrSignature) : SignatureResult :=
  if !pubkey.based prime || !signature.based then .ok false
  else
    let chal := t8ToScalar signature.chal
    let sig := t8ToScalar signature.sig
    if chal = 0 || groupOrder ≤ chal || sig = 0 || groupOrder ≤ sig then .ok false
    else
      match (Point.ofAffine generator).scalarMul? sig,
          (Point.ofAffine pubkey).scalarMul? chal with
      | some positive, some negative =>
        match positive.add? negative.neg with
        | none => .error .divisionByZero
        | some sum =>
          match sum.affine? with
          | none => .error .divisionByZero
          | some scalar => .ok (challenge scalar pubkey message == chal)
      | _, _ => .error .divisionByZero

/-- Acceptance projection; use `verifyResult` when arithmetic bails are observable. -/
def verify (pubkey : AffinePoint) (message : Digest) (signature : SchnorrSignature) : Bool :=
  rejectOnError (verifyResult pubkey message signature)

/-- Source `levy`: ordinary false and arithmetic failure both short-circuit, with distinct results. -/
def allResults (check : α → SignatureResult) : List α → SignatureResult
  | [] => .ok true
  | item :: rest =>
      match check item with
      | .error error => .error error
      | .ok false => .ok false
      | .ok true => allResults check rest

structure SignatureJob where
  pubkey : AffinePoint
  message : Digest
  signature : SchnorrSignature
deriving Repr, DecidableEq

def batchVerifyResult (jobs : List SignatureJob) : SignatureResult :=
  allResults (fun job => verifyResult job.pubkey job.message job.signature) jobs

def pubkeyHash (pubkey : AffinePoint) : Digest :=
  NockchainTx.Tip5.hashNoun pubkey.noun

def pkhEntries (signature : PkhSignature) : List (Digest × PkhSignatureValue) :=
  signature.tap

def permitted (policy : NockchainTx.V1.Pkh)
    (entries : List (Digest × PkhSignatureValue)) : Bool :=
  entries.all fun entry => policy.hashes.tap.contains entry.1

def hashesMatch (entries : List (Digest × PkhSignatureValue)) : Bool :=
  entries.all fun entry => pubkeyHash entry.2.pubkey == entry.1

def signaturesValid (message : Digest)
    (entries : List (Digest × PkhSignatureValue)) : Bool :=
  entries.all fun entry => verify entry.2.pubkey message entry.2.signature

/-! ### Legacy `%0` m-of-n verification -/

def legacyEntries (signature : LegacySignature) : List (SchnorrPubkey × SchnorrSignature) :=
  signature.tap

def legacyPubkeys (entries : List (SchnorrPubkey × SchnorrSignature)) : List Nock.Noun :=
  entries.map fun entry => entry.1.noun

def samePubkeySet (left right : List Nock.Noun) : Bool :=
  left.all right.contains && right.all left.contains

/-- Exact `based:sig:v0` invariant expected of every legacy note already in the balance.  Checking
    it again here makes the standalone semantic verifier fail closed on hand-constructed ledgers. -/
def legacyLockBased (lock : NockchainTx.V1.LegacyLock) : Bool :=
  decide (lock.threshold ≤ 255) && decide (lock.pubkeys.length ≤ 255) && lock.pubkeys.Nodup &&
    lock.pubkeys.all fun pubkeyNoun =>
      match schnorrPubkey? pubkeyNoun with
      | none => false
      | some pubkey => pubkey.based prime && !pubkey.inf

def legacyPermitted (lock : NockchainTx.V1.LegacyLock)
    (entries : List (SchnorrPubkey × SchnorrSignature)) : Bool :=
  (legacyPubkeys entries).all lock.pubkeys.contains

/-- Exact `verify-without-signatures:spend-0` key-policy branch.  The parent-hash commitment is
    enforced separately by the semantic engine before this checker is called. -/
def legacyPolicySatisfied (lock : NockchainTx.V1.LegacyLock)
    (entries : List (SchnorrPubkey × SchnorrSignature)) : Bool :=
  let supplied := legacyPubkeys entries
  if supplied.length < lock.threshold then samePubkeySet lock.pubkeys supplied
  else supplied.all lock.pubkeys.contains

def legacySignaturesValid (message : Digest)
    (entries : List (SchnorrPubkey × SchnorrSignature)) : Bool :=
  entries.all fun entry => verify entry.1 message entry.2

def checkLegacyTyped (lock : NockchainTx.V1.LegacyLock) (message : Digest)
    (signature : LegacySignature) : Bool :=
  legacyLockBased lock && legacySignatureBased prime signature &&
    legacyPolicySatisfied lock (legacyEntries signature) &&
    legacySignaturesValid message (legacyEntries signature)

/-- Decode the exact canonical V0 signature z-map before applying its inherited m-of-n rule. -/
def checkLegacy (lock : NockchainTx.V1.LegacyLock) (message : Digest)
    (signatureNoun : Nock.Noun) : Bool :=
  match legacySignature? signatureNoun with
  | none => false
  | some signature => checkLegacyTyped lock message signature

/-- Direct counterpart of `check:pkh`, including Hoon's exact `m`, not `at least m`, rule. -/
def checkTyped (policy : NockchainTx.V1.Pkh) (message : Digest)
    (signature : PkhSignature) : Bool :=
  let entries := pkhEntries signature
  pkhSignatureBased prime signature &&
    (entries.length == policy.threshold) &&
    permitted policy entries &&
    hashesMatch entries &&
    signaturesValid message entries

/-- Decode the exact canonical z-map before entering the typed `%pkh` checker. -/
def check (policy : NockchainTx.V1.Pkh) (message : Digest) (signatureNoun : Nock.Noun) : Bool :=
  match pkhSignature? signatureNoun with
  | none => false
  | some signature => checkTyped policy message signature

/-! ### Raw-stage batch verification (`verify-signatures:spend-1` / `verify-signatures:spend-0`) -/

/-- Exact `verify-signatures:spend-1` on the typed PKH witness map: every entry's Schnorr signature
    verifies against the spend signing digest.  Policy count, permitted hashes, and hash agreement
    are contextual (`check:pkh`) and deliberately absent here. -/
def checkSignaturesTyped (message : Digest) (signature : PkhSignature) : Bool :=
  pkhSignatureBased prime signature && signaturesValid message (pkhEntries signature)

/-- Decode the canonical PKH witness map before the raw batch check. -/
def checkSignatures (message : Digest) (signatureNoun : Nock.Noun) : Bool :=
  match pkhSignature? signatureNoun with
  | none => false
  | some signature => checkSignaturesTyped message signature

/-- Exact `verify-signatures:spend-0` on the typed legacy signature map. -/
def checkLegacySignaturesTyped (message : Digest) (signature : LegacySignature) : Bool :=
  legacySignatureBased prime signature && legacySignaturesValid message (legacyEntries signature)

/-- Decode the canonical V0 signature z-map before the raw batch check. -/
def checkLegacySignatures (message : Digest) (signatureNoun : Nock.Noun) : Bool :=
  match legacySignature? signatureNoun with
  | none => false
  | some signature => checkLegacySignaturesTyped message signature

/-- Exact cryptographic operations for canonical V1 lock replay. -/
def lockOperations : NockchainTx.V1.LockOperations :=
  { hashPair := NockchainTx.Tip5.hashTenDigest
    verifyPkh := check
    verifyLegacy := checkLegacy
    hashNoun := NockchainTx.Tip5.Hashable.hashNounRecursive
    verifyPkhSignatures := checkSignatures
    verifyLegacySignatures := checkLegacySignatures }

end Cheetah
end NockchainTx

