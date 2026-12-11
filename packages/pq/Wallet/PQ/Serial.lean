/-
  Wallet.PQ.Serial — RFC 8554 §5.3 / §5.4 byte decoding and SHA-256 N32 / SHA-256/192 N24 typecode lookup.
-/
import Wallet.Bytes.Codec
import Wallet.PQ.Scheme
import Wallet.PQ.Hash.Sha256_192
set_option autoImplicit false

namespace Wallet.PQ
open Wallet.Bytes

def readU32 (bs : List UInt8) : Option (ℕ × List UInt8) :=
  if bs.length < 4 then none
  else
    let w := fromBE (bs.take 4)
    some (w, bs.drop 4)

def takeBytes (bs : List UInt8) (len : ℕ) : Option (List UInt8 × List UInt8) :=
  if bs.length < len then none else some (bs.take len, bs.drop len)

def listToDig {n : ℕ} (xs : List UInt8) : Option (Dig n) :=
  if h : xs.length = n then some ⟨xs, h⟩ else none

def listToIdent (xs : List UInt8) : Option Ident :=
  listToDig xs

def readNDig32 : ℕ → List UInt8 → Option (List (Dig 32) × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
      let (yl, c') ← takeBytes bs 32
      let d ← listToDig yl
      let (rest, tail) ← readNDig32 n c'
      pure (d :: rest, tail)

/-! ### RFC Table 1–2: SHA-256 / n = 32 typecodes (W1–W8 × H5/H10/H15/H20/H25) -/

def lmotsSha256N32OfTypecode (c : ℕ) : Option (LmotsParams 32) :=
  if c = 1 then some (lmotsSha256N32 1)
  else if c = 2 then some (lmotsSha256N32 2)
  else if c = 3 then some (lmotsSha256N32 4)
  else if c = 4 then some (lmotsSha256N32 8) else none

def lmsSha256M32OfTypecodes (lc oc : ℕ) : Option (LmsParams 32) :=
  match lmotsSha256N32OfTypecode oc with
  | none => none
  | some ots =>
    if lc = 5 then some (lmsSha256M32 5 ots)
    else if lc = 6 then some (lmsSha256M32 10 ots)
    else if lc = 7 then some (lmsSha256M32 15 ots)
    else if lc = 8 then some (lmsSha256M32 20 ots)
    else if lc = 9 then some (lmsSha256M32 25 ots) else none

/-! ### §5.3 LMS public key and §5.4 LMS signature -/

def decodeLmsPub (bs : List UInt8) : Option (LmsPub 32 × List UInt8) := do
  let (lc, bs1) ← readU32 bs
  let (oc, bs2) ← readU32 bs1
  let (il, bs3) ← takeBytes bs2 16
  let I ← listToIdent il
  let (tl, rest) ← takeBytes bs3 32
  let T1 ← listToDig tl
  pure (⟨lc, oc, I, T1⟩, rest)

def decodeOtsSigBody (ots : LmotsParams 32) (bs : List UInt8) : Option (OtsSig 32 × List UInt8) := do
  let (cl, bs2) ← takeBytes bs 32
  let C ← listToDig cl
  let (ys, rest) ← readNDig32 ots.p bs2
  pure (⟨ots.typecode, C, ys⟩, rest)

def decodeOtsSig (ots : LmotsParams 32) (bs : List UInt8) : Option (OtsSig 32 × List UInt8) := do
  let (tc, bs1) ← readU32 bs
  if tc ≠ ots.typecode then failure
  decodeOtsSigBody ots bs1

def decodeLmsSig (bs : List UInt8) : Option (LmsSig 32 × List UInt8) := do
  let (q, bs1) ← readU32 bs
  let (otc, bs2) ← readU32 bs1
  let ots ← lmotsSha256N32OfTypecode otc
  let (σots, bs3) ← decodeOtsSigBody ots bs2
  let (lc, bs4) ← readU32 bs3
  let P ← lmsSha256M32OfTypecodes lc otc
  if q ≥ 2 ^ P.h then failure
  let (path, rest) ← readNDig32 P.h bs4
  let sig : LmsSig 32 := ⟨q, σots, lc, path⟩
  if sig.ots.y.length ≠ ots.p then failure
  if sig.path.length ≠ P.h then failure
  pure (sig, rest)

/-- Bytes consumed for a well-formed LMS public key at typecodes `lc` / `oc` (n = 32). -/
def lmsPubByteLen (lc oc : ℕ) : Option ℕ :=
  lmsSha256M32OfTypecodes lc oc |>.map fun _ => 4 + 4 + 16 + 32

/-! ### HSS §6.1 public key: `u32str(L) ‖ LMS pub[0]` -/

def decodeHssPubTop (bs : List UInt8) : Option (ℕ × LmsPub 32) := do
  let (L, rest) ← readU32 bs
  if L < 1 then failure
  let (pk, tail) ← decodeLmsPub rest
  if !tail.isEmpty then failure
  pure (L, pk)

/-! ### SHA-256/192 (`n = 24`): RFC 9858 typecodes 5–8 (LM-OTS) and 10–14 (LMS) -/

def lmotsSha256N24OfTypecode (c : ℕ) : Option (LmotsParams 24) :=
  if c = 5 then some (lmotsSha256N24 1)
  else if c = 6 then some (lmotsSha256N24 2)
  else if c = 7 then some (lmotsSha256N24 4)
  else if c = 8 then some (lmotsSha256N24 8) else none

def lmsSha256M24OfTypecodes (lc oc : ℕ) : Option (LmsParams 24) :=
  match lmotsSha256N24OfTypecode oc with
  | none => none
  | some ots =>
    if lc = 10 then some (lmsSha256M24 5 ots)
    else if lc = 11 then some (lmsSha256M24 10 ots)
    else if lc = 12 then some (lmsSha256M24 15 ots)
    else if lc = 13 then some (lmsSha256M24 20 ots)
    else if lc = 14 then some (lmsSha256M24 25 ots) else none

def readNDig24 : ℕ → List UInt8 → Option (List (Dig 24) × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
      let (yl, c') ← takeBytes bs 24
      let d ← listToDig (n := 24) yl
      let (rest, tail) ← readNDig24 n c'
      pure (d :: rest, tail)

def decodeLmsPub24 (bs : List UInt8) : Option (LmsPub 24 × List UInt8) := do
  let (lc, bs1) ← readU32 bs
  let (oc, bs2) ← readU32 bs1
  let (il, bs3) ← takeBytes bs2 16
  let I ← listToIdent il
  let (tl, rest) ← takeBytes bs3 24
  let T1 ← listToDig (n := 24) tl
  pure (⟨lc, oc, I, T1⟩, rest)

def decodeOtsSigBody24 (ots : LmotsParams 24) (bs : List UInt8) : Option (OtsSig 24 × List UInt8) := do
  let (cl, bs2) ← takeBytes bs 24
  let C ← listToDig (n := 24) cl
  let (ys, rest) ← readNDig24 ots.p bs2
  pure (⟨ots.typecode, C, ys⟩, rest)

def decodeOtsSig24 (ots : LmotsParams 24) (bs : List UInt8) : Option (OtsSig 24 × List UInt8) := do
  let (tc, bs1) ← readU32 bs
  if tc ≠ ots.typecode then failure
  decodeOtsSigBody24 ots bs1

def decodeLmsSig24 (bs : List UInt8) : Option (LmsSig 24 × List UInt8) := do
  let (q, bs1) ← readU32 bs
  let (otc, bs2) ← readU32 bs1
  let ots ← lmotsSha256N24OfTypecode otc
  let (σots, bs3) ← decodeOtsSigBody24 ots bs2
  let (lc, bs4) ← readU32 bs3
  let P ← lmsSha256M24OfTypecodes lc otc
  if q ≥ 2 ^ P.h then failure
  let (path, rest) ← readNDig24 P.h bs4
  let sig : LmsSig 24 := ⟨q, σots, lc, path⟩
  if sig.ots.y.length ≠ ots.p then failure
  if sig.path.length ≠ P.h then failure
  pure (sig, rest)

/-- ACVP LMS sigVer wire: single-level verify. -/
def verifyLmsBytes24 (h : LmsHash 24) (pk sig msg : List UInt8) : Bool :=
  match decodeLmsPub24 pk with
  | none => false
  | some (pub, tail) =>
    if !tail.isEmpty then false
    else
      match decodeLmsSig24 sig with
      | none => false
      | some (σ, rest) =>
        if !rest.isEmpty then false
        else
          match lmsSha256M24OfTypecodes pub.lmsType pub.otsType with
          | none => false
          | some P => P.verify h pub msg σ

end Wallet.PQ