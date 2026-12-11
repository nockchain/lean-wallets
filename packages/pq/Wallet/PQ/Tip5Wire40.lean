/-
  Wallet/PQ/Tip5Wire40.lean — n = 40 (Tip5) RFC 8554 byte encoders, decoders and byte-level verify.
  Leaf module: encoders, decoders and byte-level verify only, no vectors. The namespace is that of the Tip5 vector module (not part of this package).
-/
import Wallet.PQ.Lms
import Wallet.PQ.Hash.Tip5
import Wallet.PQ.Serial
set_option autoImplicit false

namespace Wallet.PQ.Kat.Tip5Vec
open Wallet.PQ

/-- RFC 8554 §5.3 LMS public key: `u32str(lms_type) ‖ u32str(ots_type) ‖ I ‖ T[1]`. -/
def encodeLmsPub (pk : LmsPub 40) : List UInt8 :=
  u32str pk.lmsType ++ u32str pk.otsType ++ pk.I.toList ++ pk.T1.toList

/-- RFC 8554 §4.5 LM-OTS signature: `u32str(type) ‖ C ‖ y[0] ‖ … ‖ y[p-1]`. -/
def encodeOtsSig (σ : OtsSig 40) : List UInt8 :=
  u32str σ.typecode ++ σ.C.toList ++ σ.y.flatMap (fun d => d.toList)

/-- RFC 8554 §5.4 LMS signature: `u32str(q) ‖ ots_sig ‖ u32str(lms_type) ‖ path[0] ‖ … ‖ path[h-1]`. -/
def encodeLmsSig (σ : LmsSig 40) : List UInt8 :=
  u32str σ.q ++ encodeOtsSig σ.ots ++ u32str σ.lmsType ++ σ.path.flatMap (fun d => d.toList)

/-! ### n = 40 decoder (Serial.lean has none; same shape as `decodeLmsSig` / `verifyLmsBytes`) -/

def readNDig40 : Nat → List UInt8 → Option (List (Dig 40) × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
      let (yl, c') ← takeBytes bs 40
      let d ← listToDig (n := 40) yl
      let (rest, tail) ← readNDig40 k c'
      pure (d :: rest, tail)

def lmotsTip5W4OfTypecode (c : Nat) : Option (LmotsParams 40) :=
  if c = 0xE5000003 then some (lmotsTip5 4) else none

def lmsTip5OfTypecodes (lc oc : Nat) : Option (LmsParams 40) :=
  match lmotsTip5W4OfTypecode oc with
  | none => none
  | some ots =>
    if lc = 0xE5000005 then some (lmsTip5 5 ots)
    else if lc = 0xE5000006 then some (lmsTip5 10 ots)
    else none

def decodeLmsPub40 (bs : List UInt8) : Option (LmsPub 40 × List UInt8) := do
  let (lc, bs1) ← readU32 bs
  let (oc, bs2) ← readU32 bs1
  let (il, bs3) ← takeBytes bs2 16
  let Iv ← listToIdent il
  let (tl, rest) ← takeBytes bs3 40
  let T1 ← listToDig (n := 40) tl
  pure (⟨lc, oc, Iv, T1⟩, rest)

def decodeOtsSigBody40 (ots : LmotsParams 40) (bs : List UInt8) : Option (OtsSig 40 × List UInt8) := do
  let (cl, bs2) ← takeBytes bs 40
  let C ← listToDig (n := 40) cl
  let (ys, rest) ← readNDig40 ots.p bs2
  pure (⟨ots.typecode, C, ys⟩, rest)

def decodeLmsSig40 (bs : List UInt8) : Option (LmsSig 40 × List UInt8) := do
  let (q, bs1) ← readU32 bs
  let (otc, bs2) ← readU32 bs1
  let ots ← lmotsTip5W4OfTypecode otc
  let (σots, bs3) ← decodeOtsSigBody40 ots bs2
  let (lc, bs4) ← readU32 bs3
  let P ← lmsTip5OfTypecodes lc otc
  if q ≥ 2 ^ P.h then failure
  let (path, rest) ← readNDig40 P.h bs4
  let sig : LmsSig 40 := ⟨q, σots, lc, path⟩
  if sig.ots.y.length ≠ ots.p then failure
  if sig.path.length ≠ P.h then failure
  pure (sig, rest)

/-- Byte-level verify: decode, then `LmsParams.verify tip5Hash`. -/
def verifyTip5Bytes (pk sig msg : List UInt8) : Bool :=
  match decodeLmsPub40 pk with
  | none => false
  | some (pub, tail) =>
    if !tail.isEmpty then false
    else
      match decodeLmsSig40 sig with
      | none => false
      | some (σ, rest) =>
        if !rest.isEmpty then false
        else
          match lmsTip5OfTypecodes pub.lmsType pub.otsType with
          | none => false
          | some P => P.verify tip5Hash pub msg σ

end Wallet.PQ.Kat.Tip5Vec
