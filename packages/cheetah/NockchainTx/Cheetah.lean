/-
# Cheetah Schnorr and V1 `%pkh` lock verification

Executable transcription of the Cheetah affine Schnorr verifier and the V1 `%pkh` lock checker at
Nockchain commit `ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`.

The pinned Hoon `batch-verify` arm is `levy batch verify`: false and arithmetic failure both
short-circuit, with distinct outcomes. `verifyResult` retains this distinction; `verify` projects
acceptance for the existing Boolean transaction model.  Scalar
multiplication uses standard Jacobian coordinates to avoid hundreds of extension-field inversions;
exact fixture and known-answer differentials check its observable affine result against Rust.
-/
-- Modified from the original: definitions moved into NockchainTx/CheetahDefs.lean, which this file imports (`private` dropped on helper defs the proof module also uses).

import NockchainTx.CheetahDefs
import NockchainTx.Canonical

namespace NockchainTx
namespace Cheetah

open NockchainTx.V1
open NockchainTx.Canonical.V1

namespace F6

end F6

namespace Point

end Point

/-- Pinned `rap 5` does not consume a block for zero, so the limb bound alone does not make the
    representation injective. This records the concrete scalar-encoding malleability as `DISC-004`.
    It is consensus behavior, not a simplification made by the Lean model. -/
theorem t8ToScalar_zero_position_alias :
    t8ToScalar {
      limb0 := 1, limb1 := 0, limb2 := 2, limb3 := 0
      limb4 := 0, limb5 := 0, limb6 := 0, limb7 := 0 } =
    t8ToScalar {
      limb0 := 1, limb1 := 2, limb2 := 0, limb3 := 0
      limb4 := 0, limb5 := 0, limb6 := 0, limb7 := 0 } := by
  rfl

theorem t8ToScalar_internal_zero_not_fixed_width :
    t8ToScalar {
      limb0 := 1, limb1 := 0, limb2 := 2, limb3 := 0
      limb4 := 0, limb5 := 0, limb6 := 0, limb7 := 0 } ≠
    1 + 2 * 2 ^ 64 := by
  decide

@[simp] theorem rejectOnError_eq_true_iff (result : SignatureResult) :
    rejectOnError result = true ↔ result = .ok true := by
  cases result with
  | error error => simp [rejectOnError]
  | ok valid => cases valid <;> simp [rejectOnError]

/-- Every accepted signature has a successful, non-bailing arithmetic result. -/
theorem verify_eq_true_iff (pubkey : AffinePoint) (message : Digest)
    (signature : SchnorrSignature) :
    verify pubkey message signature = true ↔ verifyResult pubkey message signature = .ok true :=
  rejectOnError_eq_true_iff _

/-- The loss in the old Boolean boundary is explicit rather than a source-equivalence claim. -/
theorem verify_arithmetic_error_is_false (pubkey : AffinePoint) (message : Digest)
    (signature : SchnorrSignature) (error : ArithmeticError)
    (failed : verifyResult pubkey message signature = .error error) :
    verify pubkey message signature = false := by
  simp [verify, failed, rejectOnError]

@[simp] theorem allResults_false_head (check : α → SignatureResult) (item : α) (rest : List α)
    (invalid : check item = .ok false) : allResults check (item :: rest) = .ok false := by
  simp [allResults, invalid]

@[simp] theorem allResults_error_head (check : α → SignatureResult) (item : α) (rest : List α)
    (failed : check item = .error error) : allResults check (item :: rest) = .error error := by
  simp [allResults, failed]

/-- Erasing errors reproduces the old all-signatures Boolean predicate. -/
theorem rejectOnError_allResults (check : α → SignatureResult) (items : List α) :
    rejectOnError (allResults check items) = items.all (fun item => rejectOnError (check item)) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      cases checked : check item with
      | error error => simp [allResults, checked, rejectOnError]
      | ok valid =>
          cases valid with
          | false => simp [allResults, checked, rejectOnError]
          | true => simpa [allResults, checked, rejectOnError] using ih

/-- Successful batch verification means every job returned successful acceptance. -/
theorem allResults_eq_ok_true_iff (check : α → SignatureResult) (items : List α) :
    allResults check items = .ok true ↔ ∀ item ∈ items, check item = .ok true := by
  rw [← rejectOnError_eq_true_iff, rejectOnError_allResults, List.all_eq_true]
  simp only [rejectOnError_eq_true_iff]

/-- A batch suffix is reached exactly when its prefix successfully accepted every entry. -/
theorem allResults_append (check : α → SignatureResult) (front back : List α) :
    allResults check (front ++ back) =
      (match allResults check front with
       | .ok true => allResults check back
       | result => result) := by
  induction front with
  | nil => rfl
  | cons item rest ih =>
      cases checked : check item with
      | error error => simp [allResults, checked]
      | ok valid =>
          cases valid with
          | false => simp [allResults, checked]
          | true => simpa only [List.cons_append, allResults, checked] using ih

/-- An arithmetic failure after an accepting prefix survives the batch; later jobs are irrelevant. -/
theorem allResults_error_after_valid_prefix (check : α → SignatureResult)
    (front back : List α) (item : α) (error : ArithmeticError)
    (prefixAccepted : allResults check front = .ok true)
    (failed : check item = .error error) :
    allResults check (front ++ item :: back) = .error error := by
  rw [allResults_append, prefixAccepted]
  exact allResults_error_head check item back failed

@[simp] theorem verify_rejects_noncanonical_signature
    (pubkey : AffinePoint) (message : Digest) (signature : SchnorrSignature)
    (notBased : signature.based = false) :
    verify pubkey message signature = false := by
  simp [verify, verifyResult, notBased, rejectOnError]

@[simp] theorem verify_rejects_nonbased_pubkey
    (pubkey : AffinePoint) (message : Digest) (signature : SchnorrSignature)
    (notBased : pubkey.based prime = false) :
    verify pubkey message signature = false := by
  simp [verify, verifyResult, notBased, rejectOnError]

/-! ### Legacy `%0` m-of-n verification -/

theorem checkLegacyTyped_eq_true_iff (lock : NockchainTx.V1.LegacyLock) (message : Digest)
    (signature : LegacySignature) :
    checkLegacyTyped lock message signature = true ↔
      legacyLockBased lock = true ∧ legacySignatureBased prime signature = true ∧
      legacyPolicySatisfied lock (legacyEntries signature) = true ∧
      legacySignaturesValid message (legacyEntries signature) = true := by
  simp [checkLegacyTyped, and_assoc]

/-- The pinned compatibility behavior below threshold is equality with the entire required set,
    not ordinary threshold satisfaction. -/
theorem legacyPolicySatisfied_below_threshold (lock : NockchainTx.V1.LegacyLock)
    (entries : List (SchnorrPubkey × SchnorrSignature))
    (hbelow : (legacyPubkeys entries).length < lock.threshold) :
    legacyPolicySatisfied lock entries = samePubkeySet lock.pubkeys (legacyPubkeys entries) := by
  simp [legacyPolicySatisfied, hbelow]

theorem legacyPolicySatisfied_at_or_above_threshold (lock : NockchainTx.V1.LegacyLock)
    (entries : List (SchnorrPubkey × SchnorrSignature))
    (henough : lock.threshold ≤ (legacyPubkeys entries).length) :
    legacyPolicySatisfied lock entries = legacyPermitted lock entries := by
  simp [legacyPolicySatisfied, legacyPermitted, Nat.not_lt_of_ge henough]

theorem checkLegacyTyped_invalid_signature (lock : NockchainTx.V1.LegacyLock)
    (message : Digest) (signature : LegacySignature)
    (hinvalid : legacySignaturesValid message (legacyEntries signature) = false) :
    checkLegacyTyped lock message signature = false := by
  simp [checkLegacyTyped, hinvalid]

theorem checkLegacyTyped_rejects_nonbased_lock (lock : NockchainTx.V1.LegacyLock)
    (message : Digest) (signature : LegacySignature) (hlock : legacyLockBased lock = false) :
    checkLegacyTyped lock message signature = false := by
  simp [checkLegacyTyped, hlock]

theorem checkLegacy_rejects_malformed (lock : NockchainTx.V1.LegacyLock) (message : Digest) :
    checkLegacy lock message (.atom 1) = false := by
  simp [checkLegacy, legacySignature?, zMapApt?, zTreeApt?, zTreeAptBounds?]

theorem checkTyped_eq_true_iff (policy : NockchainTx.V1.Pkh) (message : Digest)
    (signature : PkhSignature) :
    checkTyped policy message signature = true ↔
      pkhSignatureBased prime signature = true ∧
      (pkhEntries signature).length = policy.threshold ∧
      permitted policy (pkhEntries signature) = true ∧
      hashesMatch (pkhEntries signature) = true ∧
      signaturesValid message (pkhEntries signature) = true := by
  simp [checkTyped, and_assoc]

theorem checkTyped_wrong_count (policy : NockchainTx.V1.Pkh) (message : Digest)
    (signature : PkhSignature)
    (wrong : (pkhEntries signature).length ≠ policy.threshold) :
    checkTyped policy message signature = false := by
  simp [checkTyped, wrong]

/-- As in Hoon, `m = 0` with an empty witness is a deliberately vacuous 0-of-n policy. -/
theorem checkTyped_zero_empty (message : Digest) (hashes : NockchainTx.V1.DigestTree) :
    checkTyped { threshold := 0, hashes } message .empty = true := by
  rfl

theorem checkTyped_unpermitted (policy : NockchainTx.V1.Pkh) (message : Digest)
    (signature : PkhSignature)
    (badSubset : permitted policy (pkhEntries signature) = false) :
    checkTyped policy message signature = false := by
  simp [checkTyped, badSubset]

theorem checkTyped_hash_mismatch (policy : NockchainTx.V1.Pkh) (message : Digest)
    (signature : PkhSignature)
    (badHash : hashesMatch (pkhEntries signature) = false) :
    checkTyped policy message signature = false := by
  simp [checkTyped, badHash]

theorem checkTyped_invalid_signature (policy : NockchainTx.V1.Pkh) (message : Digest)
    (signature : PkhSignature)
    (badSignature : signaturesValid message (pkhEntries signature) = false) :
    checkTyped policy message signature = false := by
  simp [checkTyped, badSignature]

/-! ### Raw-stage batch verification (`verify-signatures:spend-1` / `verify-signatures:spend-0`) -/

/-- `check:pkh` conjoins the same batch verification, so contextual PKH acceptance implies raw
    acceptance. -/
theorem checkTyped_checkSignaturesTyped (policy : NockchainTx.V1.Pkh) (message : Digest)
    (signature : PkhSignature) (hcheck : checkTyped policy message signature = true) :
    checkSignaturesTyped message signature = true := by
  simp only [checkTyped, Bool.and_eq_true] at hcheck
  simp only [checkSignaturesTyped, Bool.and_eq_true]
  exact ⟨hcheck.1.1.1.1, hcheck.2⟩

theorem check_checkSignatures (policy : NockchainTx.V1.Pkh) (message : Digest)
    (signatureNoun : Nock.Noun) (hcheck : check policy message signatureNoun = true) :
    checkSignatures message signatureNoun = true := by
  cases hdecode : pkhSignature? signatureNoun with
  | none => simp [check, hdecode] at hcheck
  | some signature =>
      simp only [check, hdecode] at hcheck
      simp only [checkSignatures, hdecode]
      exact checkTyped_checkSignaturesTyped policy message signature hcheck

/-- `verify:spend-0` conjoins `verify-signatures`, so legacy contextual acceptance implies raw
    acceptance. -/
theorem checkLegacyTyped_checkLegacySignaturesTyped (lock : NockchainTx.V1.LegacyLock)
    (message : Digest) (signature : LegacySignature)
    (hcheck : checkLegacyTyped lock message signature = true) :
    checkLegacySignaturesTyped message signature = true := by
  simp only [checkLegacyTyped, Bool.and_eq_true] at hcheck
  simp only [checkLegacySignaturesTyped, Bool.and_eq_true]
  exact ⟨hcheck.1.1.2, hcheck.2⟩

theorem checkLegacy_checkLegacySignatures (lock : NockchainTx.V1.LegacyLock) (message : Digest)
    (signatureNoun : Nock.Noun) (hcheck : checkLegacy lock message signatureNoun = true) :
    checkLegacySignatures message signatureNoun = true := by
  cases hdecode : legacySignature? signatureNoun with
  | none => simp [checkLegacy, hdecode] at hcheck
  | some signature =>
      simp only [checkLegacy, hdecode] at hcheck
      simp only [checkLegacySignatures, hdecode]
      exact checkLegacyTyped_checkLegacySignaturesTyped lock message signature hcheck

/-- The concrete Cheetah instantiation satisfies both raw/contextual signature laws. -/
theorem lockOperations_signatureCoherent : lockOperations.SignatureCoherent where
  pkh := fun policy message signature h => check_checkSignatures policy message signature h
  legacy := fun lock message signature h => checkLegacy_checkLegacySignatures lock message signature h

end Cheetah
end NockchainTx

