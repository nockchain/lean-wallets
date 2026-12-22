/-
  Wallet.PQ.ABI.OrByteTie: kernel-checked proofs for:
  1. Hardened production ABI exports (`wallet_pq_lms_verify_bip`, `wallet_pq_slot_usable_nock`,
     `wallet_pq_next_usable_idx_nock`, `wallet_pq_keygen_nock`, `wallet_pq_pqk_digests_nock`,
     `wallet_pq_lms_sign_pqk_nock`, `wallet_pq_pqk_tx_msg`, `wallet_pq_or_verify`) and internal
     helper `abiLmsSignNock`,
  2. Composed byte-level and lock-root-bound OR-lock characterizations
     (`verifyOrBytes_iff`, `verifyOrBytes_iff_decoded`, `verifyOrLockBytes_iff`),
  3. Canonical `pq-bytes` (`pack7` / `unpack7` / `unpack7Canonical`) bijection and canonicality predicate (`pqBytesCanon`),
  4. MA-1 rejection predicates (`ma1Reject_iff`, `ma1Reject16_iff`, `ma1Reject_false_disjoint`) and
     `nextUsableIdx` minimality & completeness (`nextUsableIdx_minimal`, `nextUsableIdx_ge_2_32`, `nextUsableIdx_none_complete`).
-/
import Wallet.PQ.ABI.HardenedABI
import Wallet.PQ.ABI.ByteTie
import Wallet.PQ.ABI.ABIProofs
import Wallet.PQ.ABI.SlhByteTie
set_option autoImplicit false

namespace Wallet.PQ.ABI
open Wallet.PQ Wallet.PQ.Signer Wallet.PQ.Kdf Wallet.Keys SLHDSA SLHDSA.External SLHDSA.Concrete

/-! ### 1. Hardened ABI equality & refusal theorems -/

theorem abiLmsVerifyBip_eq (pub sig msg : ByteArray) :
    abiLmsVerifyBip pub sig msg =
      ofList [if verifyBip pub.data.toList sig.data.toList msg.data.toList then 1 else 0] := rfl

theorem abiLmsVerifyBip_iff_sets (pub sig msg : ByteArray) :
    abiLmsVerifyBip pub sig msg = ofList [1] ↔
      ∃ hh ∈ [5, 10], ∃ (pk : LmsPub 32) (σ : LmsSig 32),
        pub.data.toList = encodeLmsPub pk ∧ sig.data.toList = encodeLmsSig σ ∧
        (lmsSha256M32 hh (lmotsSha256N32 4)).verify sha256Hash pk msg.data.toList σ = true := by
  rw [abiLmsVerifyBip_eq]
  constructor
  · intro h
    have hb : verifyBip pub.data.toList sig.data.toList msg.data.toList = true := by
      by_cases hv : verifyBip pub.data.toList sig.data.toList msg.data.toList = true
      · exact hv
      · simp [hv, ofList] at h
    exact (verifyBip_iff_sets _ _ _).1 hb
  · intro h
    have hb : verifyBip pub.data.toList sig.data.toList msg.data.toList = true :=
      (verifyBip_iff_sets _ _ _).2 h
    simp [hb]

theorem abiSlotUsableNock_eq (seed : ByteArray) (acct idx : UInt32) (hs : seed.size = 64) :
    abiSlotUsableNock seed acct idx =
      ofList [if slotUsable tagNockchain seed.data.toList acct.toNat idx.toNat then 1 else 0] := by
  unfold abiSlotUsableNock slotUsableNockImpl
  simp [hs]

theorem abiSlotUsableNock_bad_seed (seed : ByteArray) (acct idx : UInt32) (hs : seed.size ≠ 64) :
    abiSlotUsableNock seed acct idx = ofList [0] := by
  unfold abiSlotUsableNock slotUsableNockImpl
  simp [hs]

theorem abiNextUsableIdxNock_some (seed : ByteArray) (acct idx fuel : UInt32) (i : Nat)
    (hs : seed.size = 64) (hf0 : fuel ≠ 0) (hfMax : ¬ maxSlotFuel < fuel)
    (h : nextUsableIdx tagNockchain seed.data.toList acct.toNat idx.toNat fuel.toNat = some i) :
    abiNextUsableIdxNock seed acct idx fuel = ofList (0 :: u32str i) := by
  unfold abiNextUsableIdxNock nextUsableIdxNockImpl
  have hbad : ¬ (fuel = 0 ∨ maxSlotFuel < fuel) := by intro h0; cases h0 with | inl a => exact hf0 a | inr b => exact hfMax b
  simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, hbad, nextUsableIdxWithRoot_eq, h]

theorem abiNextUsableIdxNock_none (seed : ByteArray) (acct idx fuel : UInt32)
    (hs : seed.size = 64) (hf0 : fuel ≠ 0) (hfMax : ¬ maxSlotFuel < fuel)
    (h : nextUsableIdx tagNockchain seed.data.toList acct.toNat idx.toNat fuel.toNat = none) :
    abiNextUsableIdxNock seed acct idx fuel = ofList [4] := by
  unfold abiNextUsableIdxNock nextUsableIdxNockImpl
  have hbad : ¬ (fuel = 0 ∨ maxSlotFuel < fuel) := by intro h0; cases h0 with | inl a => exact hf0 a | inr b => exact hfMax b
  simp only [hs, ne_eq, not_true_eq_false, ↓reduceIte, hbad, nextUsableIdxWithRoot_eq, h]

theorem abiNextUsableIdxNock_bad_fuel (seed : ByteArray) (acct idx fuel : UInt32)
    (hs : seed.size = 64) (hf : fuel = 0 ∨ maxSlotFuel < fuel) :
    abiNextUsableIdxNock seed acct idx fuel = ofList [7] := by
  unfold abiNextUsableIdxNock nextUsableIdxNockImpl
  simp [hs, hf]

theorem abiNextUsableIdxNock_bad_seed (seed : ByteArray) (acct idx fuel : UInt32)
    (hs : seed.size ≠ 64) :
    abiNextUsableIdxNock seed acct idx fuel = ofList [3] := by
  unfold abiNextUsableIdxNock nextUsableIdxNockImpl
  simp [hs]

theorem abiKeygenNock_eq (seed : ByteArray) (acct idx : UInt32) (h : UInt8)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size = 64)
    (hu : slotUsable tagNockchain seed.data.toList acct.toNat idx.toNat = true) :
    abiKeygenNock seed acct idx h =
      ofList (encodeLmsPub (lmsPubOf
        (lmsKeyOf tagNockchain seed.data.toList acct.toNat idx.toNat P.2 P.1))) := by
  unfold abiKeygenNock keygenNockImpl
  simp [hP, hs, hu]

theorem abiKeygenNock_refuse_ma1 (seed : ByteArray) (acct idx : UInt32) (h : UInt8)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size = 64)
    (hu : slotUsable tagNockchain seed.data.toList acct.toNat idx.toNat = false) :
    abiKeygenNock seed acct idx h = ByteArray.empty := by
  unfold abiKeygenNock keygenNockImpl
  simp [hP, hs, hu]

theorem abiKeygenNock_refuse_params (seed : ByteArray) (acct idx : UInt32) (h : UInt8)
    (hP : paramsOf h = none) :
    abiKeygenNock seed acct idx h = ByteArray.empty := by
  unfold abiKeygenNock keygenNockImpl
  simp [hP]

theorem abiKeygenNock_refuse_seed (seed : ByteArray) (acct idx : UInt32) (h : UInt8)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size ≠ 64) :
    abiKeygenNock seed acct idx h = ByteArray.empty := by
  unfold abiKeygenNock keygenNockImpl
  simp [hP, hs]

theorem abiPqkDigestsNock_eq (lmsPub slhPub : ByteArray)
    (hl : lmsPub.size = 56) (hs : slhPub.size = 32)
    (hb : bipAllowed lmsPub.data.toList = true)
    (hm : ma1RejectW16 (slhPub.data.toList.take 16) = false) :
    abiPqkDigestsNock lmsPub slhPub = abiPqkDigests lmsPub slhPub := by
  unfold abiPqkDigestsNock pqkDigestsNockImpl abiPqkDigests pqkDigestsImpl
  simp [hl, hs, hb, hm]

theorem abiPqkDigestsNock_refuse_size (lmsPub slhPub : ByteArray)
    (h : lmsPub.size ≠ 56 ∨ slhPub.size ≠ 32) :
    abiPqkDigestsNock lmsPub slhPub = ByteArray.empty := by
  unfold abiPqkDigestsNock pqkDigestsNockImpl
  simp [h]

theorem abiPqkDigestsNock_refuse_bip (lmsPub slhPub : ByteArray)
    (hl : lmsPub.size = 56) (hs : slhPub.size = 32)
    (hb : bipAllowed lmsPub.data.toList = false) :
    abiPqkDigestsNock lmsPub slhPub = ByteArray.empty := by
  unfold abiPqkDigestsNock pqkDigestsNockImpl
  simp [hl, hs, hb]

theorem abiPqkDigestsNock_refuse_ma1 (lmsPub slhPub : ByteArray)
    (hl : lmsPub.size = 56) (hs : slhPub.size = 32)
    (hb : bipAllowed lmsPub.data.toList = true)
    (hm : ma1RejectW16 (slhPub.data.toList.take 16) = true) :
    abiPqkDigestsNock lmsPub slhPub = ByteArray.empty := by
  unfold abiPqkDigestsNock pqkDigestsNockImpl
  simp [hl, hs, hb, hm]

theorem abiLmsSignNock_eq (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size = 64)
    (hu : slotUsable tagNockchain seed.data.toList acct.toNat idx.toNat = true) (hq : q.toNat < 2 ^ P.1.h) :
    abiLmsSignNock seed acct idx h q msg =
      ofList (0 :: encodeLmsSig (lmsSignDet
        (lmsKeyOf tagNockchain seed.data.toList acct.toNat idx.toNat P.2 P.1) q.toNat msg.data.toList)) := by
  unfold abiLmsSignNock signNockImpl
  have hsv := selfVerify_signDet
    (lmsKeyOf tagNockchain seed.data.toList acct.toNat idx.toNat P.2 P.1) q.toNat hq msg.data.toList
  simp only [hP, hs, ne_eq, not_true_eq_false, ↓reduceIte, hu, Bool.not_true, Bool.false_eq_true,
    Nat.not_le.mpr hq, hsv]

theorem abiLmsSignNock_refuse_ma1 (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size = 64)
    (hu : slotUsable tagNockchain seed.data.toList acct.toNat idx.toNat = false) :
    abiLmsSignNock seed acct idx h q msg = ofList [4] := by
  unfold abiLmsSignNock signNockImpl
  simp [hP, hs, hu]

theorem abiLmsSignNock_refuse_q (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size = 64)
    (hu : slotUsable tagNockchain seed.data.toList acct.toNat idx.toNat = true) (hq : 2 ^ P.1.h ≤ q.toNat) :
    abiLmsSignNock seed acct idx h q msg = ofList [2] := by
  unfold abiLmsSignNock signNockImpl
  simp [hP, hs, hu, hq]

theorem abiLmsSignNock_refuse_params (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (hP : paramsOf h = none) :
    abiLmsSignNock seed acct idx h q msg = ofList [3] := by
  unfold abiLmsSignNock signNockImpl
  simp [hP]

theorem abiLmsSignNock_refuse_seed (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size ≠ 64) :
    abiLmsSignNock seed acct idx h q msg = ofList [3] := by
  unfold abiLmsSignNock signNockImpl
  simp [hP, hs]

theorem abiPqkTxMsg_eq (sh : ByteArray) (hs : sh.size = 40) (hc : ∀ i < 5, limbAt sh i < Wallet.Tip5.P) :
    abiPqkTxMsg sh = ofList (pqkTxMsg ((List.range 5).map (limbAt sh))) := by
  have h := (canon5_iff sh).2 hc
  unfold abiPqkTxMsg pqkTxMsgImpl
  simp [hs, h, limbs5]

theorem abiPqkTxMsg_noncanon (sh : ByteArray) (hs : sh.size = 40) (i : Nat) (hi : i < 5)
    (hc : Wallet.Tip5.P ≤ limbAt sh i) : abiPqkTxMsg sh = ByteArray.empty := by
  have h : canon5 sh = false := by
    cases h : canon5 sh
    · rfl
    · exact absurd ((canon5_iff sh).1 h i hi) (Nat.not_lt.2 hc)
  unfold abiPqkTxMsg pqkTxMsgImpl
  simp [hs, h]

theorem abiPqkTxMsg_bad (sh : ByteArray) (hs : sh.size ≠ 40) : abiPqkTxMsg sh = ByteArray.empty := by
  unfold abiPqkTxMsg pqkTxMsgImpl; simp [hs]

theorem abiPqkTxMsg_length (sh : ByteArray) (hs : sh.size = 40) (hc : ∀ i < 5, limbAt sh i < Wallet.Tip5.P) :
    (abiPqkTxMsg sh).data.toList.length = 56 := by
  rw [abiPqkTxMsg_eq sh hs hc, ofList_data_toList]
  exact pqkTxMsg_length _ (by simp)

theorem abiPqkTxMsg_bytes (sh : ByteArray) (hs : sh.size = 40) (hc : ∀ i < 5, limbAt sh i < Wallet.Tip5.P) :
    abiPqkTxMsg sh = sh ++ ofList txTagBytes := by
  rw [abiPqkTxMsg_eq sh hs hc]
  have hl : sh.data.toList.length = 8 * 5 := by simpa using hs
  have e : (List.range 5).map (limbAt sh) = limbs5 sh := rfl
  have h2 : pqkTxMsg (limbs5 sh) = sh.data.toList ++ txTagBytes := by
    unfold pqkTxMsg encode40
    rw [limbs5_eq_chunks8 sh hs, Tip5Canon.digestBytes_chunks8 5 _ hl]
  rw [e, h2]
  apply ByteArray.ext
  simp [ofList, ByteArray.data_append]

theorem abiPqkMsg_ne_abiPqkTxMsg (sh1 sh2 : ByteArray)
    (hs1 : sh1.size = 40) (hc1 : ∀ i < 5, limbAt sh1 i < Wallet.Tip5.P)
    (hs2 : sh2.size = 40) (hc2 : ∀ i < 5, limbAt sh2 i < Wallet.Tip5.P) :
    abiPqkMsg sh1 ≠ abiPqkTxMsg sh2 := by
  rw [abiPqkMsg_eq sh1 hs1 hc1, abiPqkTxMsg_eq sh2 hs2 hc2]
  intro h
  have hl := congrArg (fun b => b.data.toList) h
  simp only [ofList_data_toList] at hl
  exact pqkMsg_ne_pqkTxMsg _ _ (by simp) (by simp) hl

theorem abiLmsSignPqkNock_perInput_eq (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32)
    (sh : ByteArray) (hs : sh.size = 40) (hc : ∀ i < 5, limbAt sh i < Wallet.Tip5.P) :
    abiLmsSignPqkNock seed acct idx h q 0 sh = abiLmsSignNock seed acct idx h q (abiPqkMsg sh) := by
  unfold abiLmsSignPqkNock signPqkNockImpl
  have hlen : (pqkMsgImpl sh).size = 56 := by
    have h1 : (pqkMsgImpl sh).data.toList.length = 56 := by
      change (abiPqkMsg sh).data.toList.length = 56
      rw [abiPqkMsg_eq sh hs hc, ofList_data_toList]
      exact pqkMsg_length _ (by simp)
    rw [ByteArray.size, ← Array.length_toList]
    exact h1
  simp only [↓reduceIte, hlen, ne_eq, not_true_eq_false]
  rfl

theorem abiLmsSignPqkNock_txWide_eq (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32)
    (sh : ByteArray) (hs : sh.size = 40) (hc : ∀ i < 5, limbAt sh i < Wallet.Tip5.P) :
    abiLmsSignPqkNock seed acct idx h q 1 sh = abiLmsSignNock seed acct idx h q (abiPqkTxMsg sh) := by
  unfold abiLmsSignPqkNock signPqkNockImpl
  have h10 : (1 : UInt8) ≠ 0 := by decide
  have hlen : (pqkTxMsgImpl sh).size = 56 := by
    have h1 : (pqkTxMsgImpl sh).data.toList.length = 56 := abiPqkTxMsg_length sh hs hc
    rw [ByteArray.size, ← Array.length_toList]
    exact h1
  simp only [h10, ↓reduceIte, hlen, ne_eq, not_true_eq_false]
  rfl

theorem abiLmsSignPqkNock_refuse_mode (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32)
    (isTxWide : UInt8) (h0 : isTxWide ≠ 0) (h1 : isTxWide ≠ 1) (sh : ByteArray) :
    abiLmsSignPqkNock seed acct idx h q isTxWide sh = ofList [6] := by
  unfold abiLmsSignPqkNock signPqkNockImpl
  simp [h0, h1]

theorem abiLmsSignPqkNock_refuse_bad_len (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32)
    (isTxWide : UInt8) (hm : isTxWide = 0 ∨ isTxWide = 1) (sh : ByteArray) (hs : sh.size ≠ 40) :
    abiLmsSignPqkNock seed acct idx h q isTxWide sh = ofList [5] := by
  unfold abiLmsSignPqkNock signPqkNockImpl
  have he : ByteArray.empty.size = 0 := rfl
  rcases hm with rfl | rfl
  · have hb : pqkMsgImpl sh = ByteArray.empty := abiPqkMsg_bad sh hs
    simp only [↓reduceIte, hb, he, ne_eq]
    rfl
  · have h10 : (1 : UInt8) ≠ 0 := by decide
    have hb : pqkTxMsgImpl sh = ByteArray.empty := abiPqkTxMsg_bad sh hs
    simp only [h10, ↓reduceIte, hb, he, ne_eq]
    rfl

theorem abiLmsSignPqkNock_refuse_noncanon (seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32)
    (isTxWide : UInt8) (hm : isTxWide = 0 ∨ isTxWide = 1) (sh : ByteArray) (hs : sh.size = 40)
    (i : Nat) (hi : i < 5) (hc : Wallet.Tip5.P ≤ limbAt sh i) :
    abiLmsSignPqkNock seed acct idx h q isTxWide sh = ofList [5] := by
  unfold abiLmsSignPqkNock signPqkNockImpl
  have he : ByteArray.empty.size = 0 := rfl
  rcases hm with rfl | rfl
  · have hb : pqkMsgImpl sh = ByteArray.empty := abiPqkMsg_noncanon sh hs i hi hc
    simp only [↓reduceIte, hb, he, ne_eq]
    rfl
  · have h10 : (1 : UInt8) ≠ 0 := by decide
    have hb : pqkTxMsgImpl sh = ByteArray.empty := abiPqkTxMsg_noncanon sh hs i hi hc
    simp only [h10, ↓reduceIte, hb, he, ne_eq]
    rfl

/-! ### 2. Composed byte-level & lock-root-bound OR-lock verifier -/

theorem abiOrVerify_eq (branch : UInt8) (pub sig msg : ByteArray) :
    abiOrVerify branch pub sig msg =
      ofList [if verifyOrBytes branch pub.data.toList sig.data.toList msg.data.toList then 1 else 0] := rfl

theorem verifyOrBytes_iff (branch : UInt8) (pk sig msg : List UInt8) :
    verifyOrBytes branch pk sig msg = true ↔
      (branch = 0 ∧ verifyBip pk sig msg = true) ∨ (branch = 1 ∧ slhVerifyBytes pk sig msg = true) := by
  unfold verifyOrBytes
  by_cases h0 : branch = 0
  · subst h0; simp
  · by_cases h1 : branch = 1
    · subst h1; simp
    · simp [h0, h1]

theorem verifyOrBytes_iff_decoded (branch : UInt8) (pk sig msg : List UInt8) :
    verifyOrBytes branch pk sig msg = true ↔
      (branch = 0 ∧ ∃ hh ∈ [5, 10], ∃ (pub : LmsPub 32) (σ : LmsSig 32),
        pk = encodeLmsPub pub ∧ sig = encodeLmsSig σ ∧
        (lmsSha256M32 hh (lmotsSha256N32 4)).verify sha256Hash pub msg σ = true) ∨
      (branch = 1 ∧ pk.length = 32 ∧ sig.length = 7856 ∧
        ∃ key s, pk = encodePublicKey wire128s key ∧ sig = encodeSignature vp128s wire128s s ∧
        GeneralScheme.verifyInternal vp128s prims128s (0x00 :: 0x00 :: msg) s key = true) := by
  rw [verifyOrBytes_iff, verifyBip_iff_sets, slhVerifyBytes_iff]

theorem abiOrVerify_badBranch (branch : UInt8) (pub sig msg : ByteArray)
    (h0 : branch ≠ 0) (h1 : branch ≠ 1) :
    abiOrVerify branch pub sig msg = ofList [0] := by
  unfold abiOrVerify orVerifyImpl verifyOrBytes
  simp [h0, h1]

theorem verifyOrLockBytes_iff (root : NockchainTx.V1.Digest) (branch : UInt8)
    (pkLms pkSlh sig msg : List UInt8) :
    verifyOrLockBytes root branch pkLms pkSlh sig msg = true ↔
      pkLms.length = 56 ∧ pkSlh.length = 32 ∧
      bipAllowed pkLms = true ∧ ma1RejectW16 (pkSlh.take 16) = false ∧
      PqkDigest.lockRootV2 (PqkDigest.hPk PqkDigest.tagLmsSha pkLms)
        (PqkDigest.hPk PqkDigest.tagSlhSha pkSlh) = root ∧
      ((branch = 0 ∧ verifyBip pkLms sig msg = true) ∨
       (branch = 1 ∧ slhVerifyBytes pkSlh sig msg = true)) := by
  unfold verifyOrLockBytes
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, verifyOrBytes_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hl, hs⟩, hb⟩, hm⟩, hr⟩, hor⟩
    refine ⟨hl, hs, hb, hm, hr, ?_⟩
    rcases hor with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · exact Or.inl ⟨rfl, by simpa using hv⟩
    · exact Or.inr ⟨rfl, by simpa using hv⟩
  · rintro ⟨hl, hs, hb, hm, hr, hor⟩
    refine ⟨⟨⟨⟨⟨hl, hs⟩, hb⟩, hm⟩, hr⟩, ?_⟩
    rcases hor with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · exact Or.inl ⟨rfl, by simpa using hv⟩
    · exact Or.inr ⟨rfl, by simpa using hv⟩

/-! ### 3. Canonical `pq-bytes` (`pack7` / `unpack7` / `unpack7Canonical`) bijection -/

/-- Decode a big-endian 7-byte Goldilocks limb (`< 2^56`) into its 7 bytes. -/
def bytesOfLimb7 (w : Nat) : List UInt8 :=
  [(w / 2 ^ 48 % 256).toUInt8, (w / 2 ^ 40 % 256).toUInt8, (w / 2 ^ 32 % 256).toUInt8,
   (w / 2 ^ 24 % 256).toUInt8, (w / 2 ^ 16 % 256).toUInt8, (w / 2 ^ 8 % 256).toUInt8,
   (w % 256).toUInt8]

theorem bytesOfLimb7_length (w : Nat) : (bytesOfLimb7 w).length = 7 := rfl

theorem beVal_bytesOfLimb7 (w : Nat) (hw : w < 2 ^ 56) :
    Tip5Pack.beVal (bytesOfLimb7 w) = w := by
  simp only [bytesOfLimb7, Tip5Pack.beVal_seven, Wire.toNat_toUInt8]
  omega

theorem bytesOfLimb7_beVal (a : List UInt8) (ha : a.length = 7) :
    bytesOfLimb7 (Tip5Pack.beVal a) = a := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, a⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at ha
  have h0 := a0.toNat_lt; have h1 := a1.toNat_lt; have h2 := a2.toNat_lt; have h3 := a3.toNat_lt
  have h4 := a4.toNat_lt; have h5 := a5.toNat_lt; have h6 := a6.toNat_lt
  rw [Tip5Pack.beVal_seven]
  simp only [bytesOfLimb7, List.cons.injEq, and_true]
  norm_num at h0 h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp only [Wire.toNat_toUInt8] <;> omega

theorem limb7_lt_2_56 (l : List UInt8) (hl : l.length ≤ 7) : Tip5Pack.limb7 l < 2 ^ 56 := by
  unfold Tip5Pack.limb7
  have h7 : (l ++ List.replicate (7 - l.length) 0).length = 7 := by simp; omega
  rcases h : l ++ List.replicate (7 - l.length) 0 with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, r⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [h] at h7
  rw [Tip5Pack.beVal_seven]
  have h0 := a0.toNat_lt; have h1 := a1.toNat_lt; have h2 := a2.toNat_lt; have h3 := a3.toNat_lt
  have h4 := a4.toNat_lt; have h5 := a5.toNat_lt; have h6 := a6.toNat_lt
  norm_num at h0 h1 h2 h3 h4 h5 h6
  omega

/-- Unbounded canonical `pq-bytes` decoder (rejects wrong limb count, limbs `≥ 2^56`, and non-zero trailing pad bytes). -/
def unpack7 : Nat → List Nat → Option (List UInt8)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => none
  | len + 1, w :: ws =>
    if w < 2 ^ 56 then
      let total := len + 1
      let k := min total 7
      let bs7 := bytesOfLimb7 w
      if (bs7.drop k).all (fun b => b == 0) then
        match unpack7 (total - k) ws with
        | none => none
        | some rest => some (bs7.take k ++ rest)
      else none
    else none

/-- Consensus-bounded canonical `pq-bytes` decoder enforcing `len ≤ 7856` (exact match to consensus `unpack7_canonical`). -/
def unpack7Canonical (len : Nat) (limbs : List Nat) : Option (List UInt8) :=
  if len ≤ 7856 then unpack7 len limbs else none

/-- Canonical `pq-bytes` predicate: bounded by `7856` bytes and equal to `pack7 bs` for some `bs` of length `len`. -/
def pqBytesCanon (len : Nat) (limbs : List Nat) : Prop :=
  len ≤ 7856 ∧ ∃ bs : List UInt8, bs.length = len ∧ limbs = Tip5Pack.pack7 bs

theorem pqBytesCanon_pack7 (bs : List UInt8) (h : bs.length ≤ 7856) :
    pqBytesCanon bs.length (Tip5Pack.pack7 bs) :=
  ⟨h, bs, rfl, rfl⟩

private theorem all_zero_replicate (m : Nat) :
    (List.replicate m (0 : UInt8)).all (fun b => b == 0) = true := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

private theorem eq_replicate_zero_of_all {l : List UInt8} (h : l.all (fun b => b == 0) = true) :
    l = List.replicate l.length 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, ht⟩
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (0 :: ·) (ih ht)

private theorem unpack7_pack7_aux : ∀ (n : Nat) (bs : List UInt8), bs.length ≤ n →
    unpack7 bs.length (Tip5Pack.pack7 bs) = some bs := by
  intro n
  induction n with
  | zero =>
    intro bs hbs
    have hnil : bs = [] := List.length_eq_zero_iff.1 (by omega)
    subst hnil
    simp [Tip5Pack.pack7, unpack7]
  | succ n ih =>
    intro bs hbs
    cases bs with
    | nil => simp [Tip5Pack.pack7, unpack7]
    | cons b bs' =>
      have hne : b :: bs' ≠ [] := List.cons_ne_nil b bs'
      have hp := Tip5Pack.pack7_eq_of_ne_nil (b :: bs') hne
      rw [hp]
      simp only [List.length_cons, unpack7]
      have htk_le : ((b :: bs').take 7).length ≤ 7 := by simp
      have hlt : Tip5Pack.limb7 ((b :: bs').take 7) < 2 ^ 56 := limb7_lt_2_56 _ htk_le
      simp only [hlt, ↓reduceIte]
      have hlen7 : (((b :: bs').take 7) ++ List.replicate (7 - ((b :: bs').take 7).length) 0).length = 7 := by
        simp
      have hbs7 : bytesOfLimb7 (Tip5Pack.limb7 ((b :: bs').take 7)) =
          ((b :: bs').take 7) ++ List.replicate (7 - ((b :: bs').take 7).length) 0 := by
        unfold Tip5Pack.limb7
        exact bytesOfLimb7_beVal _ hlen7
      have hk : min (bs'.length + 1) 7 = ((b :: bs').take 7).length := by simp; omega
      rw [hbs7, hk, List.drop_left, List.take_left, all_zero_replicate]
      simp only [↓reduceIte]
      have hrem : (bs'.length + 1) - ((b :: bs').take 7).length = ((b :: bs').drop 7).length := by
        simp; omega
      rw [hrem]
      have hdrop_le : ((b :: bs').drop 7).length ≤ n := by
        simp only [List.length_drop, List.length_cons] at hbs ⊢
        omega
      rw [ih _ hdrop_le]
      simp [List.take_append_drop]

/-- `unpack7` is a left inverse of `pack7` for every byte string. -/
theorem unpack7_pack7 (bs : List UInt8) :
    unpack7 bs.length (Tip5Pack.pack7 bs) = some bs :=
  unpack7_pack7_aux bs.length bs (Nat.le_refl _)

/-- Soundness & canonicality of `unpack7`: any accepted `(len, limbs)` is the unique `pack7` encoding of `bs`. -/
theorem pack7_of_unpack7 : ∀ (limbs : List Nat) (len : Nat) (bs : List UInt8),
    unpack7 len limbs = some bs → bs.length = len ∧ Tip5Pack.pack7 bs = limbs := by
  intro limbs
  induction limbs with
  | nil =>
    intro len bs h
    cases len with
    | zero =>
      simp only [unpack7, Option.some.injEq] at h
      subst h
      exact ⟨rfl, by simp [Tip5Pack.pack7]⟩
    | succ l => simp [unpack7] at h
  | cons w ws ih =>
    intro len bs h
    cases len with
    | zero => simp [unpack7] at h
    | succ l =>
      simp only [unpack7] at h
      split_ifs at h with hw hz
      cases hu : unpack7 (l + 1 - min (l + 1) 7) ws with
      | none => simp [hu] at h
      | some rest =>
        simp only [hu, Option.some.injEq] at h
        subst h
        obtain ⟨hrest_len, hrest_pack⟩ := ih _ _ hu
        set k := min (l + 1) 7
        have hk_le : k ≤ 7 := Nat.min_le_right _ _
        have hk_pos : 0 < k := by omega
        have htk_len : ((bytesOfLimb7 w).take k).length = k := by
          rw [List.length_take, bytesOfLimb7_length]; omega
        have hbs_len : ((bytesOfLimb7 w).take k ++ rest).length = l + 1 := by
          rw [List.length_append, htk_len, hrest_len]; omega
        refine ⟨hbs_len, ?_⟩
        have hne : (bytesOfLimb7 w).take k ++ rest ≠ [] := by
          intro he
          have := congrArg List.length he
          rw [hbs_len] at this
          simp at this
        rw [Tip5Pack.pack7_eq_of_ne_nil _ hne]
        have htake7 : ((bytesOfLimb7 w).take k ++ rest).take 7 = (bytesOfLimb7 w).take k := by
          by_cases h7 : l + 1 ≤ 7
          · have hrest_nil : rest = [] := List.length_eq_zero_iff.1 (by omega)
            subst hrest_nil
            simp only [List.append_nil, List.take_take, Nat.min_eq_right hk_le]
          · have hk7 : k = 7 := by omega
            rw [List.take_append_of_le_length (by rw [htk_len]; omega)]
            simp [hk7]
        have hdrop7 : ((bytesOfLimb7 w).take k ++ rest).drop 7 = rest := by
          by_cases h7 : l + 1 ≤ 7
          · have hrest_nil : rest = [] := List.length_eq_zero_iff.1 (by omega)
            subst hrest_nil
            rw [List.append_nil, List.drop_eq_nil_of_le (by rw [htk_len]; omega)]
          · have hk7 : k = 7 := by omega
            rw [List.drop_append_of_le_length (by rw [htk_len]; omega)]
            simp [hk7]
        rw [htake7, hdrop7, hrest_pack]
        congr 1
        unfold Tip5Pack.limb7
        rw [htk_len]
        have hdz := eq_replicate_zero_of_all hz
        have hdlen : ((bytesOfLimb7 w).drop k).length = 7 - k := by
          rw [List.length_drop, bytesOfLimb7_length]
        rw [hdlen] at hdz
        rw [← hdz, List.take_append_drop, beVal_bytesOfLimb7 w hw]

/-- `unpack7` characterizes `pqBytesCanon` (with explicit `len ≤ 7856` guard). -/
theorem pqBytesCanon_iff_unpack7 (len : Nat) (limbs : List Nat) :
    pqBytesCanon len limbs ↔ len ≤ 7856 ∧ (unpack7 len limbs).isSome = true := by
  unfold pqBytesCanon
  constructor
  · rintro ⟨hlen, bs, rfl, rfl⟩
    exact ⟨hlen, by rw [unpack7_pack7]; rfl⟩
  · rintro ⟨hlen, hsome⟩
    cases hu : unpack7 len limbs with
    | none => simp [hu] at hsome
    | some bs =>
      obtain ⟨hl, hp⟩ := pack7_of_unpack7 limbs len bs hu
      exact ⟨hlen, bs, hl, hp.symm⟩

theorem unpack7Canonical_pack7 (bs : List UInt8) (h : bs.length ≤ 7856) :
    unpack7Canonical bs.length (Tip5Pack.pack7 bs) = some bs := by
  unfold unpack7Canonical
  simp [h, unpack7_pack7]

theorem pack7_of_unpack7Canonical (limbs : List Nat) (len : Nat) (bs : List UInt8)
    (h : unpack7Canonical len limbs = some bs) :
    len ≤ 7856 ∧ bs.length = len ∧ Tip5Pack.pack7 bs = limbs := by
  unfold unpack7Canonical at h
  split_ifs at h with hle
  obtain ⟨hl, hp⟩ := pack7_of_unpack7 limbs len bs h
  exact ⟨hle, hl, hp⟩

/-- `unpack7Canonical` characterizes `pqBytesCanon` directly without external length guards. -/
theorem pqBytesCanon_iff_unpack7Canonical (len : Nat) (limbs : List Nat) :
    pqBytesCanon len limbs ↔ (unpack7Canonical len limbs).isSome = true := by
  rw [pqBytesCanon_iff_unpack7]
  unfold unpack7Canonical
  by_cases hle : len ≤ 7856
  · simp [hle]
  · simp [hle]

/-! ### 4. MA-1 rejection predicates, concrete prefix disjointness & `nextUsableIdx` completeness -/

/-- Equates executable `ma1Reject` to the mathematical MA-1 collision-guard predicate. -/
theorem ma1Reject_iff (pkSeed : List UInt8) (p : Nat) :
    ma1Reject pkSeed p = true ↔
      ofBE (pkSeed.take 4) < 2 ^ 11 ∧
      (ofBE ((pkSeed.drop 4).take 2) < p ∨
        ofBE ((pkSeed.drop 4).take 2) ∈ [0x8080, 0x8181, 0x8282, 0x8383, 0xFFFD, 0xFFFE, 0xFFFF]) := by
  unfold ma1Reject
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem ma1Reject16_iff (pkSeed : List UInt8) (p : Nat) :
    ma1Reject16 pkSeed p = true ↔ pkSeed.length ≠ 16 ∨ ma1Reject pkSeed p = true := by
  unfold ma1Reject16
  simp only [Bool.or_eq_true, bne_iff_ne]

theorem ma1Reject16_short (pkSeed : List UInt8) (p : Nat) (h : pkSeed.length ≠ 16) :
    ma1Reject16 pkSeed p = true :=
  (ma1Reject16_iff pkSeed p).2 (Or.inl h)

theorem ofBE_u32str (r : Nat) (hr : r < 2 ^ 32) : ofBE (u32str r) = r := by
  simp only [ofBE, u32str, List.foldl, Wire.toNat_toUInt8, Nat.shiftRight_eq_div_pow]
  omega

theorem ofBE_u16str (t : Nat) (ht : t < 2 ^ 16) : ofBE (u16str t) = t := by
  simp only [ofBE, u16str, List.foldl, Wire.toNat_toUInt8, Nat.shiftRight_eq_div_pow]
  omega

/-- Concrete MA-1 prefix disjointness: any `pkSeed` accepted by `ma1Reject pkSeed p = false`
    cannot start with `u32str r ++ u16str tag` for any `r < 2^11` and any LMS/LM-OTS tag
    (`tag < p` or `tag ∈ {D_PBLC, D_MESG, D_LEAF, D_INTR, 0xFFFD, 0xFFFE, 0xFFFF}`). -/
theorem ma1Reject_false_disjoint (pkSeed : List UInt8) (p r tag : Nat)
    (hacc : ma1Reject pkSeed p = false) (hr : r < 2 ^ 11)
    (htag : (tag < p ∧ tag < 2 ^ 16) ∨
      tag ∈ [0x8080, 0x8181, 0x8282, 0x8383, 0xFFFD, 0xFFFE, 0xFFFF]) :
    pkSeed.take 6 ≠ u32str r ++ u16str tag := by
  intro heq
  have h4 : pkSeed.take 4 = u32str r := by
    calc
      pkSeed.take 4 = (pkSeed.take 6).take 4 := by rw [List.take_take]; rfl
      _ = (u32str r ++ u16str tag).take 4 := by rw [heq]
      _ = u32str r := by
        rw [List.take_append_of_le_length (by simp [u32str])]
        simp [u32str]
  have h2 : (pkSeed.drop 4).take 2 = u16str tag := by
    calc
      (pkSeed.drop 4).take 2 = (pkSeed.take 6).drop 4 := by rw [List.drop_take]
      _ = (u32str r ++ u16str tag).drop 4 := by rw [heq]
      _ = u16str tag := by
        rw [List.drop_append_of_le_length (by simp [u32str])]
        simp [u32str]
  have htag16 : tag < 2 ^ 16 := by
    rcases htag with ⟨_, hlt⟩ | hmem
    · exact hlt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hhi : ofBE (pkSeed.take 4) = r := by rw [h4]; exact ofBE_u32str r (by omega)
  have hlo : ofBE ((pkSeed.drop 4).take 2) = tag := by rw [h2]; exact ofBE_u16str tag htag16
  have hrej : ma1Reject pkSeed p = true := by
    rw [ma1Reject_iff, hhi, hlo]
    refine ⟨hr, ?_⟩
    rcases htag with ⟨hlt, _⟩ | hmem
    · exact Or.inl hlt
    · exact Or.inr hmem
  rw [hacc] at hrej
  cases hrej

/-- `nextUsableIdx` returns the minimal usable index `≥ idx` (never skips a usable slot). -/
theorem nextUsableIdx_minimal (tag seed : List UInt8) (acct : Nat) :
    ∀ (fuel idx i : Nat), nextUsableIdx tag seed acct idx fuel = some i →
      ∀ j, idx ≤ j → j < i → slotUsable tag seed acct j = false := by
  intro fuel
  induction fuel with
  | zero => intro idx i h; simp [nextUsableIdx] at h
  | succ fuel ih =>
    intro idx i h j hge hlt
    unfold nextUsableIdx at h
    by_cases h1 : 2 ^ 32 ≤ idx
    · simp only [h1, ↓reduceIte] at h; cases h
    · by_cases h2 : slotUsable tag seed acct idx = true
      · simp only [h1, h2, ↓reduceIte] at h
        cases h
        omega
      · simp only [h1, h2, ↓reduceIte] at h
        have hfalse : slotUsable tag seed acct idx = false := Bool.eq_false_iff.2 h2
        by_cases hjeq : j = idx
        · subst hjeq; exact hfalse
        · exact ih (idx + 1) i h j (by omega) hlt

theorem nextUsableIdx_ge_2_32 (tag seed : List UInt8) (acct idx fuel : Nat)
    (hge : 2 ^ 32 ≤ idx) : nextUsableIdx tag seed acct idx fuel = none := by
  cases fuel with
  | zero => rfl
  | succ f => unfold nextUsableIdx; simp only [hge, ↓reduceIte]

/-- Completeness of `nextUsableIdx` on `none`: every slot in `[idx, min (idx + fuel) 2^32)` was rejected. -/
theorem nextUsableIdx_none_complete (tag seed : List UInt8) (acct : Nat) :
    ∀ (fuel idx : Nat), nextUsableIdx tag seed acct idx fuel = none →
      ∀ j, idx ≤ j → j < min (idx + fuel) (2 ^ 32) → slotUsable tag seed acct j = false := by
  intro fuel
  induction fuel with
  | zero => intro idx _ j hge hlt; omega
  | succ fuel ih =>
    intro idx h j hge hlt
    unfold nextUsableIdx at h
    have hlt32 : ¬ (2 ^ 32 ≤ idx) := by omega
    simp only [hlt32, ↓reduceIte] at h
    by_cases hu : slotUsable tag seed acct idx = true
    · simp only [hu, ↓reduceIte] at h; cases h
    · have hfalse : slotUsable tag seed acct idx = false := Bool.eq_false_iff.2 hu
      simp only [hu] at h
      by_cases hjeq : j = idx
      · subst hjeq; exact hfalse
      · exact ih (idx + 1) h j (by omega) (by omega)

/-- `Wallet.Keys.hmacSha512` always returns exactly 64 bytes (`VCVio.Algorithms.Sha2.sha512_size`). -/
theorem hmacSha512_length (key msg : List UInt8) :
    (Wallet.Keys.hmacSha512 key msg).length = 64 := by
  unfold Wallet.Keys.hmacSha512 VCVio.Algorithms.Sha2.hmacSha512
  dsimp only
  rw [Array.length_toList]
  change (VCVio.Algorithms.Sha2.sha512 _).size = 64
  exact VCVio.Algorithms.Sha2.sha512_size _

/-- `slhPkSeed (kdfOut ...)` is always exactly 16 bytes. -/
theorem slhPkSeed_kdfOut_length (tag seed : List UInt8) (acct idx : Nat) (tc8 : List UInt8) :
    (slhPkSeed (kdfOut tag seed acct idx tc8)).length = 16 := by
  unfold slhPkSeed kdfOut
  rw [List.length_take, List.length_drop, hmacSha512_length]
  decide

/-- Because `slhPkSeed (kdfOut ...)` always has length 16, `Kdf.slotUsable` is kernel-equal to
    `!ma1RejectW16 (slhPkSeed (kdfOut ...))`. -/
theorem slotUsable_eq_ma1RejectW16 (tag seed : List UInt8) (acct idx : Nat) :
    slotUsable tag seed acct idx =
      !ma1RejectW16 (slhPkSeed (kdfOut tag seed acct idx tcSlh128s)) := by
  unfold slotUsable ma1RejectW16 ma1Reject16 ma1RejectW
  rw [slhPkSeed_kdfOut_length]
  simp

/-- Unconditional form of `Signer.lmsKeyOf_seed`, discharging the `≥ 48` KDF length hypothesis
    via `hmacSha512_length`. -/
theorem lmsKeyOf_seed_uncond (tag seed : List UInt8) (acct idx : Nat) (tc8 : List UInt8)
    (P : LmsParams 32) :
    (lmsKeyOf tag seed acct idx tc8 P).SEED.toList = lmsSeed (kdfOut tag seed acct idx tc8) ∧
    (lmsKeyOf tag seed acct idx tc8 P).I.toList = lmsI (kdfOut tag seed acct idx tc8) := by
  apply Signer.lmsKeyOf_seed
  unfold kdfOut
  rw [hmacSha512_length]
  decide

end Wallet.PQ.ABI
