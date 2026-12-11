/-
  Wallet/Cheetah/Schnorr.lean — deployed Schnorr (three.hoon:1622-1706).
  Definitions only; no theorems.  Challenge/nonce hash is Tip5 `hash-varlen`; scalars are `trunc-g-order` of a digest.
-/
import Wallet.Cheetah.Curve
import Wallet.Tip5
import Wallet.SigScheme
set_option autoImplicit false

namespace Wallet.Cheetah.Schnorr
open Curve

/-- `trunc-g-order`: first four digest limbs as a base-`p` integer, reduced mod `n` (the fifth limb is unused). -/
def truncGOrder (a : List Nat) : Nat :=
  (a.getD 0 0 + p * a.getD 1 0 + p ^ 2 * a.getD 2 0 + p ^ 3 * a.getD 3 0) % n

/-- `(rep 5 limbs)`: little-endian base-2^32 reassembly. -/
def rep32 (limbs : List Nat) : Nat := limbs.foldr (fun l acc => l + 2 ^ 32 * acc) 0

/-- Guards of `sign` on the secret key: every limb `< 2^32`, `sk ≠ 0`, `sk < n`.  Returns `sk`. -/
def skOf (skBelts : List Nat) : Option Nat :=
  if skBelts.all (fun l => decide (l < 2 ^ 32)) then
    let sk := rep32 skBelts
    if sk ≠ 0 ∧ sk < n then some sk else none
  else none

/-- `x ++ y` limbs of a point (the `inf` flag is not hashed). -/
def xy (P : Pt) : List Nat := P.x.toList ++ P.y.toList

/-- Deterministic Schnorr signature `[chal sig]` (`sign:affine:schnorr`), `none` on invalid inputs or a zero guard (`nonce`, `chal` or `s` = 0).
`m` is the message digest as its five limbs (`leaf-sequence`). -/
def sign (skBelts : List Nat) (m : List Nat) : Option (Nat × Nat) :=
  match skOf skBelts with
  | none => none
  | some sk =>
    let pk := chScal sk gen
    let nonce := truncGOrder (Wallet.Tip5.hashVarlen (xy pk ++ m ++ skBelts))
    if nonce = 0 then none
    else
      let R := chScal nonce gen
      let chal := truncGOrder (Wallet.Tip5.hashVarlen (xy R ++ xy pk ++ m))
      if chal = 0 then none
      else
        let s := (nonce + chal * sk) % n
        if s = 0 then none else some (chal, s)

/-- The recomputed commitment `R = s·G + (-(c·pk))`. -/
def recomputeR (pk : Pt) (chal s : Nat) : Pt := chAdd (chScal s gen) (chNeg (chScal chal pk))

/-- `verify:affine:schnorr`, as modelled.  Public-key validation is the job of `verifyStrict` (`Wallet.Canon`).
Field inversion is total here (`inv 0 = 0`, see `Wallet.Cheetah.Field`). -/
def verify (pk : Pt) (m : List Nat) (chal s : Nat) : Bool :=
  decide (0 < chal) && decide (chal < n) && decide (0 < s) && decide (s < n) &&
    let R := recomputeR pk chal s
    decide (chal = truncGOrder (Wallet.Tip5.hashVarlen (xy R ++ xy pk ++ m)))

/-- Every limb of a field element is a base-field element (`< p`): the `based` check of the Hoon `a-pt`. -/
def basedF6 (f : F6) : Bool :=
  decide (f.a0 < p) && decide (f.a1 < p) && decide (f.a2 < p) && decide (f.a3 < p) &&
    decide (f.a4 < p) && decide (f.a5 < p)

/-- Every limb of both coordinates is `< p` (canonical limb representation of the point). -/
def basedPt (P : Pt) : Bool := basedF6 P.x && basedF6 P.y

/-- Strict verification (what the verifier binary uses): `verify` plus `pk` with every limb `< p`
(canonical), `pk` on the curve, `pk ≠ id`, `pk ∈ <G>` (`[n] pk = id`) and `R ≠ id`. -/
def verifyStrict (pk : Pt) (m : List Nat) (chal s : Nat) : Bool :=
  basedPt pk && onCurve pk && !pk.inf && decide (chScal n pk = Curve.id) && !(recomputeR pk chal s).inf &&
    verify pk m chal s

/-- 5-limb message digests, each limb a base-field element (`< p`; `hashVarlen` reduces mod `p`). -/
structure Digest5 where
  limbs : List Nat
  len : limbs.length = 5
  based : ∀ l ∈ limbs, l < p

/-- Secret keys: exactly eight 32-bit limbs (the deployed `t8`). -/
structure SecKey where
  limbs : List Nat
  len : limbs.length = 8
  small : ∀ l ∈ limbs, l < 2 ^ 32

/-- Public key: its curve point. -/
structure PubKey where
  pt : Pt

/-- The deployed scheme as a `SigScheme` (verification = `verifyStrict`), `Sig = (chal, s)`. -/
def cheetahSchnorr : Wallet.SigScheme where
  PK := PubKey
  SK := SecKey
  Sig := Nat × Nat
  Msg := Digest5
  keyOf sk := (skOf sk.limbs).map fun k => ⟨chScal k gen⟩
  sign sk m := sign sk.limbs m.limbs
  verify pk m σ := verifyStrict pk.pt m.limbs σ.1 σ.2

end Wallet.Cheetah.Schnorr
