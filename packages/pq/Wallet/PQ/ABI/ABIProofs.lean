/-
  Wallet.PQ.ABI.ABIProofs — each libwallet_pq LMS ABI function equals its spec composition.
  `abiLmsSign_eq` uses `selfVerify_signDet` to show that the status is 0 on well-formed inputs.
-/
import Wallet.PQ.ABI.ABI
import Wallet.PQ.Hash.Tip5Canon
import NockchainTx.Tip5TxDefs
set_option autoImplicit false
-- NOTE: Tip5Canon is imported here only (proofs); it must not reach the compiled KAT exe (its Fintype CDigest instance is
-- initialised at startup and enumerates P^5 elements: OOM).

namespace Wallet.PQ.ABI
open Wallet.PQ Wallet.PQ.Signer Wallet.PQ.Kdf

theorem ofList_data_toList (l : List UInt8) : (ofList l).data.toList = l := by simp [ofList]

theorem abiKeygen_eq (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (P : LmsParams 32 × List UInt8)
    (hP : paramsOf h = some P) (hs : seed.size = 64) :
    abiKeygen tag seed acct idx h =
      ofList (encodeLmsPub (lmsPubOf (lmsKeyOf tag.data.toList seed.data.toList acct.toNat idx.toNat P.2 P.1)) ++
        [if slotUsable tag.data.toList seed.data.toList acct.toNat idx.toNat then 1 else 0]) := by
  unfold abiKeygen keygenImpl
  simp [hP, hs, keyOf]

theorem abiKeygen_bad (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (hP : paramsOf h = none) :
    abiKeygen tag seed acct idx h = ByteArray.empty := by
  unfold abiKeygen keygenImpl; simp [hP]

theorem abiKeygen_badSeed (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (P : LmsParams 32 × List UInt8)
    (hP : paramsOf h = some P) (hs : seed.size ≠ 64) :
    abiKeygen tag seed acct idx h = ByteArray.empty := by
  unfold abiKeygen keygenImpl; simp [hP, hs]

theorem abiLmsSign_eq (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size = 64) (hq : q.toNat < 2 ^ P.1.h) :
    abiLmsSign tag seed acct idx h q msg =
      ofList (0 :: encodeLmsSig (lmsSignDet
        (lmsKeyOf tag.data.toList seed.data.toList acct.toNat idx.toNat P.2 P.1) q.toNat msg.data.toList)) := by
  unfold abiLmsSign signImpl
  have hsv := selfVerify_signDet (keyOf tag seed acct idx P) q.toNat hq msg.data.toList
  simp only [hP, hs, ne_eq, not_true_eq_false, if_false, Nat.not_le.mpr hq]
  simp only [hsv, if_true]
  rfl

theorem abiLmsSign_refuse2 (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size = 64) (hq : 2 ^ P.1.h ≤ q.toNat) :
    abiLmsSign tag seed acct idx h q msg = ofList [2] := by
  unfold abiLmsSign signImpl
  simp [hP, hs, hq]

theorem abiLmsSign_refuse3 (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (hP : paramsOf h = none) : abiLmsSign tag seed acct idx h q msg = ofList [3] := by
  unfold abiLmsSign signImpl; simp [hP]

theorem abiLmsSign_refuse3' (tag seed : ByteArray) (acct idx : UInt32) (h : UInt8) (q : UInt32) (msg : ByteArray)
    (P : LmsParams 32 × List UInt8) (hP : paramsOf h = some P) (hs : seed.size ≠ 64) :
    abiLmsSign tag seed acct idx h q msg = ofList [3] := by
  unfold abiLmsSign signImpl; simp [hP, hs]

/-- Verify is the RFC byte-level verifier on the decoded inputs (no size hypothesis). -/
theorem abiLmsVerify_eq (pub msg sig : ByteArray) :
    abiLmsVerify pub msg sig =
      ofList [if verifyBytes pub.data.toList sig.data.toList msg.data.toList then 1 else 0] := rfl

theorem canon5_iff (sh : ByteArray) : canon5 sh = true ↔ ∀ i < 5, limbAt sh i < Wallet.Tip5.P := by
  unfold canon5 limbs5
  simp [List.all_eq_true]

theorem abiPqkMsg_eq (sh : ByteArray) (hs : sh.size = 40) (hc : ∀ i < 5, limbAt sh i < Wallet.Tip5.P) :
    abiPqkMsg sh = ofList (pqkMsg ((List.range 5).map (limbAt sh))) := by
  have h := (canon5_iff sh).2 hc
  unfold abiPqkMsg pqkMsgImpl
  simp [hs, h, limbs5]

theorem abiPqkMsg_noncanon (sh : ByteArray) (hs : sh.size = 40) (i : Nat) (hi : i < 5)
    (hc : Wallet.Tip5.P ≤ limbAt sh i) : abiPqkMsg sh = ByteArray.empty := by
  have h : canon5 sh = false := by
    cases h : canon5 sh
    · rfl
    · exact absurd ((canon5_iff sh).1 h i hi) (Nat.not_lt.2 hc)
  unfold abiPqkMsg pqkMsgImpl
  simp [hs, h]

theorem abiPqkMsg_bad (sh : ByteArray) (hs : sh.size ≠ 40) : abiPqkMsg sh = ByteArray.empty := by
  unfold abiPqkMsg pqkMsgImpl; simp [hs]

/-- The ABI message has 56 bytes on a canonical 40-byte input. -/
theorem abiPqkMsg_length (sh : ByteArray) (hs : sh.size = 40) (hc : ∀ i < 5, limbAt sh i < Wallet.Tip5.P) :
    (abiPqkMsg sh).data.toList.length = 56 := by
  rw [abiPqkMsg_eq sh hs hc, ofList_data_toList]
  exact pqkMsg_length _ (by simp)

theorem limbs5_eq_chunks8 (sh : ByteArray) (hs : sh.size = 40) :
    limbs5 sh = Tip5Canon.chunks8 sh.data.toList := by
  have hl : sh.data.toList.length = 40 := by simpa using hs
  have key : sh.data.toList = (List.range 40).map (fun k => sh.get! k) := by
    apply List.ext_getElem (by simp [hl])
    intro n h1 h2
    have : n < 40 := by simpa [hl] using h1
    have hsz : sh.data.size = 40 := hs
    interval_cases n <;> simp [ByteArray.get!, ByteArray.get, getElem!_pos, hsz]
  rw [key]
  simp [limbs5, limbAt, List.range_succ, Tip5Canon.chunks8, Tip5Pack.beVal]

/-- On a canonical 40-byte sig-hash the ABI output is the input bytes followed by the 16-byte tag. -/
theorem abiPqkMsg_bytes (sh : ByteArray) (hs : sh.size = 40) (hc : ∀ i < 5, limbAt sh i < Wallet.Tip5.P) :
    abiPqkMsg sh = sh ++ ofList tagBytes := by
  rw [abiPqkMsg_eq sh hs hc]
  have hl : sh.data.toList.length = 8 * 5 := by simpa using hs
  have e : (List.range 5).map (limbAt sh) = limbs5 sh := rfl
  have h2 : pqkMsg (limbs5 sh) = sh.data.toList ++ tagBytes := by
    unfold pqkMsg encode40
    rw [limbs5_eq_chunks8 sh hs, Tip5Canon.digestBytes_chunks8 5 _ hl]
  rw [e, h2]
  apply ByteArray.ext
  simp [ofList, ByteArray.data_append]

/-- The export is exactly the `Hashable`/`pack7`/`digestBytes` composition,
with the first-name taken from `Tip5Tx.nameFirstDigest`. -/
theorem abiPqkDigests_eq (lms slh : ByteArray) (hl : lms.size = 56) (hs : slh.size = 32) :
    abiPqkDigests lms slh =
      let pq := fun (tag : Nat) (b : List UInt8) =>
        (NockchainTx.Tip5.Hashable.pair (.leaf (.atom tag))
          (.pair (.leaf (.atom b.length)) (.leaf (PqkDigest.hoonList (Tip5Pack.pack7 b))))).hash
      let sc := fun (h : NockchainTx.V1.Digest) => NockchainTx.Tip5.Hashable.pair
        (.pair (.leaf (.atom PqkDigest.tagPqk))
          (.pair (.leaf (.atom 1)) (NockchainTx.Tip5.Hashable.tuple [.digest h, .leaf (.atom 0), .leaf (.atom 0)])))
        (.leaf (.atom 0))
      let hL := pq PqkDigest.tagLmsSha lms.data.toList
      let hS := pq PqkDigest.tagSlhSha slh.data.toList
      let root := (NockchainTx.Tip5.Hashable.pair (.leaf (.atom 2)) (.pair (sc hL) (sc hS))).hash
      ofList (Tip5Pack.digestBytes hL.limbs ++ Tip5Pack.digestBytes hS.limbs ++ Tip5Pack.digestBytes root.limbs ++
              Tip5Pack.digestBytes (NockchainTx.Tip5Tx.nameFirstDigest root).limbs) := by
  unfold abiPqkDigests pqkDigestsImpl
  have h1 : ¬(lms.size ≠ 56 ∨ slh.size ≠ 32) := by simp [hl, hs]
  rw [if_neg h1]
  simp only [PqkDigest.hPk, PqkDigest.pqBytesH, PqkDigest.lockRootV2, PqkDigest.spendPqk1H, PqkDigest.dBytes,
    PqkDigest.firstNameOf, NockchainTx.Tip5Tx.nameFirstDigest]

end Wallet.PQ.ABI
