/-
  Wallet.PQ.Hss — HSS signature verification (RFC 8554 §6.3), KAT harness.
-/
import Wallet.PQ.Serial
set_option autoImplicit false

namespace Wallet.PQ

/-- RFC §6.3: verify `hssSig` against top-level `hssPk` bytes and message `msg`. -/
def verifyHssBytes (h : LmsHash 32) (hssPk hssSig msg : List UInt8) : Bool :=
  match decodeHssPubTop hssPk with
  | none => false
  | some (L, topPk) =>
    match readU32 hssSig with
    | none => false
    | some (nspk, rest) =>
      if nspk + 1 ≠ L then false
      else
        let rec go (key : LmsPub 32) (cur : List UInt8) (lvl : ℕ) : Bool :=
          if lvl < nspk then
            match decodeLmsSig cur with
            | none => false
            | some (σ, cur') =>
              match readU32 cur' with
              | none => false
              | some (childLc, pubRest) =>
                match readU32 pubRest with
                | none => false
                | some (childOc, _) =>
                  match lmsPubByteLen childLc childOc with
                  | none => false
                  | some plen =>
                    match takeBytes cur' plen with
                    | none => false
                    | some (pubWire, cur'') =>
                      match decodeLmsPub pubWire with
                      | none => false
                      | some (nextPk, tail) =>
                        if !tail.isEmpty then false
                        else
                          match lmsSha256M32OfTypecodes key.lmsType key.otsType with
                          | none => false
                          | some P =>
                            if !(P.verify h key pubWire σ) then false
                            else go nextPk cur'' (lvl + 1)
          else
            match decodeLmsSig cur with
            | none => false
            | some (σ, tail) =>
              if !tail.isEmpty then false
              else
                match lmsSha256M32OfTypecodes key.lmsType key.otsType with
                | none => false
                | some P => P.verify h key msg σ
        go topPk rest 0

/-- Flip byte index `i` (for negative KATs). -/
def flipByteAt (xs : List UInt8) (i : ℕ) : List UInt8 :=
  if h : i < xs.length then
    xs.set i (xs[i] ^^^ 0x01)
  else xs

end Wallet.PQ