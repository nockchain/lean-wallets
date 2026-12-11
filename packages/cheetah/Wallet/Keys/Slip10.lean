/-
  Wallet/Keys/Slip10.lean — SLIP-10 on Cheetah, transcribed from nockchain ed1edfcc (hoon/common/slip10.hoon).

  Byte-order dictionary: this model's hmac takes key and message in big-endian byte order, so an atom
  `w^x` is hashed as the BIG-endian `w`-byte string of `x`.  Hence, in standard (first-byte-first) order:
    * master HMAC key  = "Nockchain seed"; `der` = 64 HMAC bytes; IL = first 32 bytes (the private scalar), IR = last 32 (chain code);
    * hardened data    = 0x00 ‖ BE32(prv) ‖ BE32(i);   retry data = 0x01 ‖ BE32(IR) ‖ BE32(i);
    * non-hardened / public data = ser-a-pt(pub) (97 bytes: 0x01 then the twelve 64-bit limbs y5..y0 x5..x0, big-endian) ‖ BE32(i);
    * HMAC key for children = BE32(chain code); master retry data = the whole previous 64-byte `der`.
  These functions return `none` on invalid input (the identity point, a point outside the subgroup, a hardened public derivation).

  TOTALITY.  The retry loops (master, private child, public child) stop when HMAC output is a valid
  scalar (probability about 1 - 2^-128 per round).  Here every loop takes a `fuel` bound
  (`retryFuel`) and returns `none` when it runs out; the executable version terminates only via fuel.

  Model choices:
  * the parent fingerprint `pif` (HASH160 = RIPEMD-160 ∘ SHA-256) is not modelled; `Key` has no `pif` field and it never feeds
    into prv/pub/cad;
  * the master key accepts `IL = 0` (then `prv = 0`, `pub = identity`, and `derive` takes the public branch,
    where `serPt identity = none`);
  * `i ≥ 2^32` gives `none`;
  * `serPt` is `none` unless the point is in the prime-order subgroup and not the identity.
-/
import Wallet.Keys.Hash
import Wallet.Cheetah.Curve
set_option autoImplicit false

namespace Wallet.Keys.Slip10
open Wallet.Cheetah Wallet.Cheetah.Curve

/-- HMAC key of `from-seed`. -/
def domainKey : Bytes := "Nockchain seed".toUTF8.toList

/-- Bound on every retry loop (see TOTALITY above). -/
def retryFuel : Nat := 256

/-- `base`: private scalar (`0` = public-only), public point, chain code, depth, index, protocol version. -/
structure Key where
  prv : Nat
  pub : Pt
  cad : Nat
  dep : Nat
  ind : Nat
  ver : Nat

/-- `(IL, IR)` of a 64-byte HMAC output: first 32 bytes, last 32 bytes, as big-endian numbers. -/
def splitDer (d : Bytes) : Nat × Nat := (ofBE (d.take 32), ofBE (d.drop 32))

/-- `ser-a-pt`: `none` for the identity and for a point not in the subgroup. -/
def serPt (P : Pt) : Option Bytes :=
  if decide (Curve.inG P) && !P.inf && decide (P ≠ Curve.id) then
    some (1 :: ((P.x.toList ++ P.y.toList).reverse.flatMap (toBE 8)))
  else none

/-- Hardened indices are `≥ 2^31`. -/
def hardened (i : Nat) : Nat := i + 2 ^ 31

/-- Master retry loop: accept when `IL < n` (`IL = 0` accepted), else rehash the whole previous `der`. -/
def masterLoop : Nat → Bytes → Option (Nat × Nat)
  | 0, _ => none
  | f + 1, der =>
    let lr := splitDer der
    if lr.1 < n then some lr else masterLoop f (hmacSha512 domainKey der)

/-- `from-seed` (seed = the bytes `dat` of `byts`, width = its length). -/
def fromSeed (seed : Bytes) (ver : Nat) : Option Key :=
  (masterLoop retryFuel (hmacSha512 domainKey seed)).map fun lr =>
    { prv := lr.1, pub := chScal lr.1 gen, cad := lr.2, dep := 0, ind := 0, ver := ver }

/-- Private-child retry loop: valid iff `key = (IL + prv) mod n ≠ 0` and `IL < n`; else rehash `0x01 ‖ IR ‖ i`. -/
def privLoop (prv cad i : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | f + 1, l, r =>
    let key := (l + prv) % n
    if key ≠ 0 ∧ l < n then some (key, r)
    else
      let lr := splitDer (hmacSha512 (toBE 32 cad) ((1 : UInt8) :: (toBE 32 r ++ toBE 4 i)))
      privLoop prv cad i f lr.1 lr.2

/-- HMAC data of `derive-private` (first round). -/
def privData (k : Key) (i : Nat) : Option Bytes :=
  if 2 ^ 31 ≤ i then some ((0 : UInt8) :: (toBE 32 k.prv ++ toBE 4 i))
  else (serPt (chScal k.prv gen)).map fun s => s ++ toBE 4 i

/-- `derive-private`. -/
def derivePrivate (k : Key) (i : Nat) : Option Key :=
  if 2 ^ 32 ≤ i ∨ k.prv = 0 then none
  else
    match privData k i with
    | none => none
    | some d =>
      let lr := splitDer (hmacSha512 (toBE 32 k.cad) d)
      (privLoop k.prv k.cad i retryFuel lr.1 lr.2).map fun kr =>
        { prv := kr.1, pub := chScal kr.1 gen, cad := kr.2, dep := k.dep + 1, ind := i, ver := k.ver }

/-- Public-child retry loop: valid iff `IL < n` and `IL·G + pub` is not the identity; else rehash `0x01 ‖ IR ‖ i`. -/
def pubLoop (pub : Pt) (cad i : Nat) : Nat → Nat → Nat → Option (Pt × Nat)
  | 0, _, _ => none
  | f + 1, l, r =>
    let key := chAdd (chScal l gen) pub
    if l < n ∧ key ≠ Curve.id then some (key, r)
    else
      let lr := splitDer (hmacSha512 (toBE 32 cad) ((1 : UInt8) :: (toBE 32 r ++ toBE 4 i)))
      pubLoop pub cad i f lr.1 lr.2

/-- `derive-public`: `none` for hardened indices (`≥ 2^31`). -/
def derivePublic (k : Key) (i : Nat) : Option Key :=
  if 2 ^ 31 ≤ i then none
  else
    match serPt k.pub with
    | none => none
    | some s =>
      let lr := splitDer (hmacSha512 (toBE 32 k.cad) (s ++ toBE 4 i))
      (pubLoop k.pub k.cad i retryFuel lr.1 lr.2).map fun pr =>
        { k with pub := pr.1, cad := pr.2, dep := k.dep + 1, ind := i }

/-- `derive`: `prv = 0` marks a public-only key. -/
def derive (k : Key) (i : Nat) : Option Key :=
  if k.prv = 0 then derivePublic k i else derivePrivate k i

/-- `derive-sequence`: apply `derive` along a list of (already hardened-offset) indices, left to right. -/
def derivePath : List Nat → Key → Option Key
  | [], k => some k
  | i :: is, k => (derive k i).bind (derivePath is)

end Wallet.Keys.Slip10
