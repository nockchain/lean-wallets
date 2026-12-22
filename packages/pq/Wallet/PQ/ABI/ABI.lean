/-
  Wallet.PQ.ABI.ABI — LEGACY byte-level C ABI exports (kept for backwards compatibility only;
  do NOT import from production link units).
  Production callers should import `Wallet.PQ.ABI.HardenedABI`, which excludes these legacy
  exports (`wallet_pq_keygen`, `wallet_pq_lms_sign`, `wallet_pq_lms_verify`, `wallet_pq_pqk_digests`)
  and enforces the MA-1 whitelist, pinned `tagNockchain`, and unified `(pub, sig, msg)` argument order.
  Pure shared helpers live in `Wallet.PQ.ABI.ABICore`; `wallet_pq_pqk_msg` lives in `Wallet.PQ.ABI.PqkMsgABI`.
-/
import Wallet.PQ.ABI.ABICore
import Wallet.PQ.ABI.PqkMsgABI
set_option autoImplicit false

namespace Wallet.PQ.ABI
open Wallet.PQ Wallet.PQ.Signer Wallet.PQ.Kdf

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

@[export wallet_pq_keygen]
def abiKeygen (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) : ByteArray :=
  keygenImpl tag seed acct idx h

@[export wallet_pq_lms_sign]
def abiLmsSign (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray) : ByteArray :=
  signImpl tag seed acct idx h q msg

@[export wallet_pq_lms_verify]
def abiLmsVerify (pub msg sig : ByteArray) : ByteArray := verifyImpl pub msg sig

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
