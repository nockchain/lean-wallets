/-
  Wallet.PQ.ABI.HardenedABI: hardened production C ABI exports for Sige `%2` / `%pqk`:
    wallet_pq_lms_verify_bip(pub, sig, msg)                  = 1 byte: MA-1 whitelisted (H5/H10 W4 only), unified (pub, sig, msg) order.
    wallet_pq_slot_usable_nock(seed64, acct, idx)            = 1 byte: 1 iff seed.size = 64 and MA-1 accepts Nockchain slot (acct, idx), else 0.
    wallet_pq_next_usable_idx_nock(seed64, acct, idx, fuel)  = status ‖ payload: [0] ‖ u32be(i) on success, [4] if none within fuel, [3] if seed.size ≠ 64.
    wallet_pq_keygen_nock(seed64, acct, idx, h)              = 56-byte RFC pubkey; pins `tagNockchain` and refuses MA-1 rejected slots (empty on error).
    wallet_pq_pqk_digests_nock(lmsPub56, slhPub32)           = 160 bytes = H(lms) ‖ H(slh) ‖ lock root ‖ first-name; enforces sizes, `bipAllowed`, and `!ma1RejectW16`.
    wallet_pq_lms_sign_nock(seed64, acct, idx, h, q, msg)    = status ‖ RFC sig (low-level raw-msg signer; prefer `wallet_pq_lms_sign_pqk_nock` in wallets);
                                                               pins `tagNockchain` and enforces `slotUsable`
                                                               (status 4 = MA-1 rejected slot, 3 = bad h/seed, 2 = q ≥ 2^h, 1 = self-verify, 0 = ok).
    wallet_pq_lms_sign_pqk_nock(seed64, acct, idx, h, q, isTxWide, sighash40)
                                                             = status ‖ RFC sig; strict production Nockchain `%pqk` signer validating mode
                                                               (`isTxWide ∈ {0, 1}`, status 6 otherwise; `isTxWide = 1` reserved pending §4 consensus spec)
                                                               AND canonical 40-byte Tip5 sighash (status 5 on bad length or limb ≥ P) BEFORE burning an LMS leaf.
    wallet_pq_pqk_tx_msg(txSighash40)                        = 56 bytes (= txSighash40 ‖ "nockchain-pqk-t1"), or empty on non-canonical/bad length (reserved; not yet in §4 consensus rules).
    wallet_pq_or_verify(branch, pub, sig, msg)               = 1 byte: composed OR-lock verifier (branch 0 = verifyBip, branch 1 = slhVerifyBytes, else 0).
  Import closure excludes Wallet.PQ.Hash.Tip5Canon and all Wallet.PQ.Kat.* modules (safe for production C ABI).
-/
import Wallet.PQ.ABI.BipWhitelist
import Wallet.PQ.ABI.SlhABI
set_option autoImplicit false

namespace Wallet.PQ.ABI
open Wallet.PQ Wallet.PQ.Signer Wallet.PQ.Kdf

/-- Fail-closed MA-1 check on a 16-byte `PK.seed`: rejects any list whose length is not 16,
    in addition to the MA-1 collision-guard prefix predicate `ma1Reject`. -/
def ma1Reject16 (pkSeed : List UInt8) (p : Nat) : Bool :=
  pkSeed.length != 16 || ma1Reject pkSeed p

/-- Fail-closed wallet MA-1 check (`p_max = 83`) on a 16-byte `PK.seed`. -/
def ma1RejectW16 (pkSeed : List UInt8) : Bool :=
  ma1Reject16 pkSeed 83

/-- MA-1 whitelisted LMS verifier in unified `(pub, sig, msg)` argument order. -/
def verifyBipImpl (pub sig msg : ByteArray) : ByteArray :=
  ofList [if verifyBip pub.data.toList sig.data.toList msg.data.toList then 1 else 0]

@[export wallet_pq_lms_verify_bip]
def abiLmsVerifyBip (pub sig msg : ByteArray) : ByteArray :=
  verifyBipImpl pub sig msg

/-- Nockchain-pinned MA-1 slot usability check (`[1]` iff `seed.size = 64` and slot is usable, else `[0]`). -/
def slotUsableNockImpl (seed : ByteArray) (acct idx : UInt32) : ByteArray :=
  if seed.size ≠ 64 then ofList [0]
  else ofList [if slotUsable tagNockchain seed.data.toList acct.toNat idx.toNat then 1 else 0]

@[export wallet_pq_slot_usable_nock]
def abiSlotUsableNock (seed : ByteArray) (acct idx : UInt32) : ByteArray :=
  slotUsableNockImpl seed acct idx

/-- Nockchain-pinned MA-1 slot search (`[0] ++ u32be(i)` on success, `[4]` if no usable slot within `fuel`,
    `[3]` if `seed.size ≠ 64`). -/
def nextUsableIdxNockImpl (seed : ByteArray) (acct idx fuel : UInt32) : ByteArray :=
  if seed.size ≠ 64 then ofList [3]
  else
    match nextUsableIdx tagNockchain seed.data.toList acct.toNat idx.toNat fuel.toNat with
    | none => ofList [4]
    | some i => ofList (0 :: u32str i)

@[export wallet_pq_next_usable_idx_nock]
def abiNextUsableIdxNock (seed : ByteArray) (acct idx fuel : UInt32) : ByteArray :=
  nextUsableIdxNockImpl seed acct idx fuel

/-- Nockchain-pinned LMS keygen enforcing MA-1 `slotUsable` before returning a 56-byte RFC pubkey.
    Returns empty on `h ∉ {5, 10}`, `seed.size ≠ 64`, or MA-1 slot rejection.
    Callers running the 64-slot MA-1 search should query `wallet_pq_next_usable_idx_nock` first. -/
def keygenNockImpl (seed : ByteArray) (acct idx : UInt32) (h : UInt8) : ByteArray :=
  match paramsOf h with
  | none => ByteArray.empty
  | some P =>
    if seed.size ≠ 64 then ByteArray.empty
    else if !slotUsable tagNockchain seed.data.toList acct.toNat idx.toNat then ByteArray.empty
    else
      let key := lmsKeyOf tagNockchain seed.data.toList acct.toNat idx.toNat P.2 P.1
      ofList (encodeLmsPub (lmsPubOf key))

@[export wallet_pq_keygen_nock]
def abiKeygenNock (seed : ByteArray) (acct idx : UInt32) (h : UInt8) : ByteArray :=
  keygenNockImpl seed acct idx h

/-- Hardened `%pqk` lock-digest builder: refuses wrong sizes (`≠ 56` / `≠ 32`), non-whitelisted LMS
    typecodes (`!bipAllowed`), and MA-1 rejected SLH `PK.seed` prefixes (`ma1RejectW16`). -/
def pqkDigestsNockImpl (lmsPub slhPub : ByteArray) : ByteArray :=
  if lmsPub.size ≠ 56 ∨ slhPub.size ≠ 32 then ByteArray.empty
  else if !bipAllowed lmsPub.data.toList then ByteArray.empty
  else if ma1RejectW16 (slhPub.data.toList.take 16) then ByteArray.empty
  else
    let hL := PqkDigest.hPk PqkDigest.tagLmsSha lmsPub.data.toList
    let hS := PqkDigest.hPk PqkDigest.tagSlhSha slhPub.data.toList
    let root := PqkDigest.lockRootV2 hL hS
    ofList (PqkDigest.dBytes hL ++ PqkDigest.dBytes hS ++ PqkDigest.dBytes root ++ PqkDigest.dBytes (PqkDigest.firstNameOf root))

@[export wallet_pq_pqk_digests_nock]
def abiPqkDigestsNock (lmsPub slhPub : ByteArray) : ByteArray :=
  pqkDigestsNockImpl lmsPub slhPub

/-- Low-level Nockchain-pinned LMS raw-message signer enforcing MA-1 `slotUsable` before signing.
    Prefer `wallet_pq_lms_sign_pqk_nock` in wallet callers so invalid sighashes never burn a leaf.
    Status byte: 0 = ok, 1 = self-verify failed, 2 = q ≥ 2^h, 3 = bad h or seed.size ≠ 64, 4 = MA-1 slot rejected. -/
def signNockImpl (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray) : ByteArray :=
  match paramsOf h with
  | none => ofList [3]
  | some P =>
    if seed.size ≠ 64 then ofList [3]
    else if !slotUsable tagNockchain seed.data.toList acct.toNat idx.toNat then ofList [4]
    else if 2 ^ P.1.h ≤ q.toNat then ofList [2]
    else
      let key := lmsKeyOf tagNockchain seed.data.toList acct.toNat idx.toNat P.2 P.1
      let σ := lmsSignDet key q.toNat msg.data.toList
      if selfVerify key q.toNat msg.data.toList σ then ofList (0 :: encodeLmsSig σ) else ofList [1]

@[export wallet_pq_lms_sign_nock]
def abiLmsSignNock (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray) : ByteArray :=
  signNockImpl seed acct idx h q msg

/-- Canonical 56-byte tx-wide `%tx` signing message `encode40(txSighash) ‖ "nockchain-pqk-t1"`.
    RESERVED: no consensus spend rule in Part II §4 defines `tx-sighash` deduplication yet;
    production `%2` wallets must use per-input `wallet_pq_pqk_msg` (`isTxWide = 0`) until activated. -/
def pqkTxMsgImpl (txSighash : ByteArray) : ByteArray :=
  if txSighash.size ≠ 40 then ByteArray.empty
  else if canon5 txSighash = false then ByteArray.empty
  else ofList (pqkTxMsg (limbs5 txSighash))

@[export wallet_pq_pqk_tx_msg]
def abiPqkTxMsg (txSighash : ByteArray) : ByteArray :=
  pqkTxMsgImpl txSighash

/-- Safe production Nockchain `%pqk` LMS signer: strictly enforces `isTxWide ∈ {0, 1}` (status 6 on any
    other value) AND validates the 40-byte canonical Tip5 sighash (status 5 on bad length or limb ≥ P)
    BEFORE signing `pqkMsg` (`isTxWide = 0`, per-input) or `pqkTxMsg` (`isTxWide = 1`, reserved pending
    consensus §4 specification), eliminating silent empty-message and fail-open mode leaf-burn footguns. -/
def signPqkNockImpl (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32)
    (isTxWide : UInt8) (sighash40 : ByteArray) : ByteArray :=
  if isTxWide = 0 then
    let msg := pqkMsgImpl sighash40
    if msg.size ≠ 56 then ofList [5] else signNockImpl seed acct idx h q msg
  else if isTxWide = 1 then
    let msg := pqkTxMsgImpl sighash40
    if msg.size ≠ 56 then ofList [5] else signNockImpl seed acct idx h q msg
  else
    ofList [6]

@[export wallet_pq_lms_sign_pqk_nock]
def abiLmsSignPqkNock (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32)
    (isTxWide : UInt8) (sighash40 : ByteArray) : ByteArray :=
  signPqkNockImpl seed acct idx h q isTxWide sighash40

/-- Composed byte-level OR-lock verifier: branch `0` = MA-1 whitelisted LMS (`verifyBip`),
    branch `1` = FIPS 205 pure empty-context SLH-DSA-SHA2-128s (`slhVerifyBytes`), all other branches fail closed. -/
def verifyOrBytes (branch : UInt8) (pk sig msg : List UInt8) : Bool :=
  if branch = 0 then verifyBip pk sig msg
  else if branch = 1 then slhVerifyBytes pk sig msg
  else false

/-- Wallet-side full-pair OR-lock verifier (spec predicate for self-checking wallet locks where both
    `pkLms` and `pkSlh` are known in plaintext, NOT a consensus single-branch `LockMerkleProof` verifier
    where the unspent branch key stays hidden and MA-1 is not enforced on-chain): checks sizes,
    MA-1/BIP key validity, exact `lockRootV2` commitment binding `(pkLms, pkSlh)` to `root`, and
    cryptographic verification on the selected branch. -/
def verifyOrLockBytes (root : NockchainTx.V1.Digest) (branch : UInt8)
    (pkLms pkSlh sig msg : List UInt8) : Bool :=
  decide (pkLms.length = 56) &&
  decide (pkSlh.length = 32) &&
  bipAllowed pkLms &&
  !ma1RejectW16 (pkSlh.take 16) &&
  decide (PqkDigest.lockRootV2 (PqkDigest.hPk PqkDigest.tagLmsSha pkLms)
    (PqkDigest.hPk PqkDigest.tagSlhSha pkSlh) = root) &&
  verifyOrBytes branch (if branch = 0 then pkLms else pkSlh) sig msg

def orVerifyImpl (branch : UInt8) (pub sig msg : ByteArray) : ByteArray :=
  ofList [if verifyOrBytes branch pub.data.toList sig.data.toList msg.data.toList then 1 else 0]

@[export wallet_pq_or_verify]
def abiOrVerify (branch : UInt8) (pub sig msg : ByteArray) : ByteArray :=
  orVerifyImpl branch pub sig msg

end Wallet.PQ.ABI
