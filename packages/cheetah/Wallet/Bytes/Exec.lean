/-
  Wallet/Bytes/Exec.lean — the EXECUTABLE part of the byte-level verifier: Request, big-endian
  codec, parseList/parseRequest, serialize, verifyBytes.  Imports only Wallet.Cheetah.Schnorr (and below): no Mathlib.
  Theorems about it: Wallet/Bytes/Verify.lean.
  Wire format: see the header of Wallet/Bytes/Verify.lean (201 bytes: 0x01, pk.y, pk.x, m0..m4, c, s).
  Everything is total (structural recursion over lists; no `partial`).
-/
import Wallet.Cheetah.Schnorr
set_option autoImplicit false

namespace Wallet.Bytes
open Wallet.Cheetah (Pt F6 p)
open Wallet.Cheetah.Schnorr

/-- A verification request: public key, message digest limbs, challenge, response. -/
structure Request where
  pk : Pt
  m : List Nat
  c : Nat
  s : Nat


/-- `k` big-endian bytes of `x` (high bytes dropped). -/
def be : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, x => be k (x / 256) ++ [UInt8.ofNat (x % 256)]

/-- Big-endian value of a byte list. -/
def fromBE (l : List UInt8) : Nat := l.foldl (fun a b => a * 256 + b.toNat) 0

/-- Read consecutive fields of the given byte widths. -/
def decodeFields : List Nat → List UInt8 → List Nat
  | [], _ => []
  | w :: ws, l => fromBE (l.take w) :: decodeFields ws (l.drop w)

/-- Write fields with the given byte widths. -/
def encodeFields : List Nat → List Nat → List UInt8
  | w :: ws, x :: xs => be w x ++ encodeFields ws xs
  | _, _ => []

/-! ### request layout -/

/-- Field widths: 12 pk limbs, 5 digest limbs (8 bytes each), then c, s (32 bytes each). -/
def widths : List Nat := List.replicate 17 8 ++ [32, 32]

/-- The 19 numeric fields of a request in wire order. -/
def reqFields (r : Request) : List Nat :=
  [r.pk.y.a5, r.pk.y.a4, r.pk.y.a3, r.pk.y.a2, r.pk.y.a1, r.pk.y.a0,
   r.pk.x.a5, r.pk.x.a4, r.pk.x.a3, r.pk.x.a2, r.pk.x.a1, r.pk.x.a0] ++ r.m ++ [r.c, r.s]

def ofFields : List Nat → Option Request
  | [y5, y4, y3, y2, y1, y0, x5, x4, x3, x2, x1, x0, m0, m1, m2, m3, m4, c, s] =>
    some ⟨⟨⟨x0, x1, x2, x3, x4, x5⟩, ⟨y0, y1, y2, y3, y4, y5⟩, false⟩, [m0, m1, m2, m3, m4], c, s⟩
  | _ => none

/-- Wire form of a request (list level). -/
def serializeList (r : Request) : List UInt8 := 0x01 :: encodeFields widths (reqFields r)

/-- Total parser at list level. -/
def parseList (l : List UInt8) : Except String Request :=
  if l.length ≠ 201 then .error "bad length (expected 201 bytes)"
  else if l.head? ≠ some 1 then .error "bad prefix (expected 0x01)"
  else
    let fs := decodeFields widths l.tail
    if ¬ ((fs.take 17).all (fun x => decide (x < p)) = true) then .error "limb >= p"
    else match ofFields fs with
      | none => .error "internal: field count"
      | some r => .ok r

/-- Total byte parser. -/
def parseRequest (b : ByteArray) : Except String Request := parseList b.data.toList

/-- Wire form of a request. -/
def serialize (r : Request) : ByteArray := ⟨(serializeList r).toArray⟩

/-- The byte-level verifier: parse then `verifyStrict`. -/
def verifyBytes (b : ByteArray) : Except String Bool :=
  parseRequest b >>= fun r => pure (verifyStrict r.pk r.m r.c r.s)

end Wallet.Bytes
