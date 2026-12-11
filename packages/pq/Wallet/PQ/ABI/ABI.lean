/-
  Wallet.PQ.ABI.ABI — byte-level C ABI of libwallet_pq, LMS part.
  Pattern: `@[export]` over `ByteArray`.  SHA-256 LMS H5/W4 and H10/W4, chosen by a u8 `h` (5 or 10).
  SLH-DSA signing is not exported by this module.
  Integers `acct idx q` are u32 (passed as `UInt32`).  Output encodings:
    wallet_pq_keygen(tag, seed64, acct, idx, h)        = lms_pub (56 B, RFC 8554 §5.3) ‖ usable (1 B: 1 = MA-1 accepts the slot's SLH PK.seed)
                                                          or the EMPTY array when h ∉ {5,10} or seed.size ≠ 64.
    wallet_pq_lms_sign(tag, seed64, acct, idx, h, q, m) = status ‖ RFC sig;  0 = ok (then the RFC §5.4 signature follows),
                                                          1 = self-verify failed, 2 = q ≥ 2^h, 3 = h ∉ {5,10} or seed.size ≠ 64.
    wallet_pq_lms_verify(pub, msg, sig)                 = 1 byte, 1 = valid, 0 = invalid / undecodable.
    wallet_pq_pqk_msg(sighash40)                        = 56 bytes (= sighash40 ‖ tag), or the EMPTY array when sighash40.size ≠ 40
                                                          or any of its five big-endian u64 limbs is ≥ p = 2^64 - 2^32 + 1 (non-canonical).
    wallet_pq_pqk_digests(lmsPub56, slhPub32)           = 160 bytes = H(lms) ‖ H(slh) ‖ lock root ‖ first-name (5 u64 big-endian limbs each,
                                                          limb0 first; %pqk digests, `Wallet.PQ.Hash.PqkDigest`), or the EMPTY array
                                                          when lmsPub.size ≠ 56 or slhPub.size ≠ 32.
  Executed tier plus the equalities in ABIProofs.lean; constant-time behaviour is not established here.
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

def keygenImpl (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) : ByteArray :=
  match paramsOf h with
  | none => ByteArray.empty
  | some P =>
    if seed.size ≠ 64 then ByteArray.empty
    else
      let key := keyOf tag seed acct idx P
      ofList (encodeLmsPub (lmsPubOf key) ++
        [if slotUsable tag.data.toList seed.data.toList acct.toNat idx.toNat then 1 else 0])

def signImpl (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray) : ByteArray :=
  match paramsOf h with
  | none => ofList [3]
  | some P =>
    if seed.size ≠ 64 then ofList [3]
    else if 2 ^ P.1.h ≤ q.toNat then ofList [2]
    else
      let key := keyOf tag seed acct idx P
      let σ := lmsSignDet key q.toNat msg.data.toList
      if selfVerify key q.toNat msg.data.toList σ then ofList (0 :: encodeLmsSig σ) else ofList [1]

def verifyImpl (pub msg sig : ByteArray) : ByteArray :=
  ofList [if verifyBytes pub.data.toList sig.data.toList msg.data.toList then 1 else 0]

/-- All five limbs are canonical Goldilocks elements (`< p`). -/
def canon5 (b : ByteArray) : Bool := (limbs5 b).all (fun x => decide (x < Wallet.Tip5.P))

def pqkMsgImpl (sighash : ByteArray) : ByteArray :=
  if sighash.size ≠ 40 then ByteArray.empty
  else if canon5 sighash = false then ByteArray.empty
  else ofList (pqkMsg (limbs5 sighash))

@[export wallet_pq_keygen]
def abiKeygen (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) : ByteArray :=
  keygenImpl tag seed acct idx h

@[export wallet_pq_lms_sign]
def abiLmsSign (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray) : ByteArray :=
  signImpl tag seed acct idx h q msg

@[export wallet_pq_lms_verify]
def abiLmsVerify (pub msg sig : ByteArray) : ByteArray := verifyImpl pub msg sig

@[export wallet_pq_pqk_msg]
def abiPqkMsg (sighash : ByteArray) : ByteArray := pqkMsgImpl sighash

def pqkDigestsImpl (lmsPub slhPub : ByteArray) : ByteArray :=
  if lmsPub.size ≠ 56 ∨ slhPub.size ≠ 32 then ByteArray.empty
  else
    let hL := PqkDigest.hPk PqkDigest.tagLmsSha lmsPub.data.toList
    let hS := PqkDigest.hPk PqkDigest.tagSlhSha slhPub.data.toList
    let root := PqkDigest.lockRootV2 hL hS
    ofList (PqkDigest.dBytes hL ++ PqkDigest.dBytes hS ++ PqkDigest.dBytes root ++ PqkDigest.dBytes (PqkDigest.firstNameOf root))

@[export wallet_pq_pqk_digests]
def abiPqkDigests (lmsPub slhPub : ByteArray) : ByteArray := pqkDigestsImpl lmsPub slhPub

end Wallet.PQ.ABI
