/-
  Wallet.PQ.ABI.ABICore — pure, non-exporting byte-level helpers shared by the
  production (`HardenedABI`, `BipWhitelist`, `SlhABI`, `PqkMsgABI`) and legacy (`ABI`)
  modules. Carries zero `@[export]` attributes so production link units never
  transitively pull legacy C symbols into their symbol table.
-/
import Wallet.PQ.Wallet.Signer
import Wallet.PQ.Serial
import Wallet.PQ.Hash.PqkDigest
set_option autoImplicit false

namespace Wallet.PQ.ABI
open Wallet.PQ Wallet.PQ.Signer Wallet.PQ.Kdf

/-- `ByteArray` of a list. -/
def ofList (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- Parameter set and scheme typecode of the wallet LMS key, by the `h` byte. -/
def paramsOf (h : UInt8) : Option (LmsParams 32 × List UInt8) :=
  if h = 5 then some (lmsSha256M32 5 (lmotsSha256N32 4), tcLmsH5W4)
  else if h = 10 then some (lmsSha256M32 10 (lmotsSha256N32 4), tcLmsH10W4)
  else none

/-- The wallet key of a slot. -/
def keyOf (tag seed : ByteArray) (acct idx : UInt32) (P : LmsParams 32 × List UInt8) : LmsKey :=
  lmsKeyOf tag.data.toList seed.data.toList acct.toNat idx.toNat P.2 P.1

/-- RFC 8554 verify on wire bytes (n = 32): decode the public key and signature, then the scheme's verifier. -/
def verifyBytes (pk sig msg : List UInt8) : Bool :=
  match decodeLmsPub pk with
  | none => false
  | some (pub, tail) =>
    if !tail.isEmpty then false
    else
      match decodeLmsSig sig with
      | none => false
      | some (σ, rest) =>
        if !rest.isEmpty then false
        else
          match lmsSha256M32OfTypecodes pub.lmsType pub.otsType with
          | none => false
          | some P => P.verify sha256Hash pub msg σ

/-- Big-endian u64 limb `i` of `b` as a number. -/
def limbAt (b : ByteArray) (i : Nat) : Nat :=
  (List.range 8).foldl (fun acc j => acc * 256 + (b.get! (8 * i + j)).toNat) 0

/-- Five big-endian limbs of a 40-byte sig-hash. -/
def limbs5 (b : ByteArray) : List Nat := (List.range 5).map (limbAt b)

/-- All five limbs are canonical Goldilocks elements (`< p`). -/
def canon5 (b : ByteArray) : Bool := (limbs5 b).all (fun x => decide (x < Wallet.Tip5.P))

/-- Canonical 56-byte per-input `%pqk` signing message `encode40(sighash) ‖ "nockchain-pqk-v1"`,
    or empty when `sighash.size ≠ 40` or any limb is `≥ p`. -/
def pqkMsgImpl (sighash : ByteArray) : ByteArray :=
  if sighash.size ≠ 40 then ByteArray.empty
  else if canon5 sighash = false then ByteArray.empty
  else ofList (pqkMsg (limbs5 sighash))

end Wallet.PQ.ABI
