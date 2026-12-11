/-
  Wallet/SigHash/Sign.lean — sign-what-you-see.

  The wallet signs a `%1` spend by Schnorr-signing the digest `sig-hash:spend-1` (the reference
  `NockchainTx.Tip5Tx.spend1SignatureDigest?`); `shownDigest` is defined as the same function.  We prove the
  message handed to `sign` is exactly the shown digest, and that its limbs are canonical (`< p`), so it is a
  valid `Digest5` message (discharges the "canonical m limbs" scope item of the forking bound for digests from the reference Tip5).
-/
import NockchainTx.Tip5Tx
import Wallet.Cheetah.Schnorr
set_option autoImplicit false

namespace Wallet.SigHash
open NockchainTx

/-! ### Canonical limbs of the reference Tip5 outputs -/

theorem demont_lt (a : Nat) : NockchainTx.Tip5.demont a < NockchainTx.Tip5.prime :=
  Nat.mod_lt _ (by unfold NockchainTx.Tip5.prime; omega)

theorem hashVarlen_lt (input : List Nat) : ∀ l ∈ NockchainTx.Tip5.hashVarlen input, l < NockchainTx.Tip5.prime := by
  obtain ⟨s, hs⟩ : ∃ s : List Nat, NockchainTx.Tip5.hashVarlen input = s.map NockchainTx.Tip5.demont := ⟨_, rfl⟩
  intro l hl
  rw [hs, List.mem_map] at hl
  obtain ⟨x, _, rfl⟩ := hl
  exact demont_lt x

theorem hashTen_lt (input : List Nat) : ∀ l ∈ NockchainTx.Tip5.hashTen input, l < NockchainTx.Tip5.prime := by
  obtain ⟨s, hs⟩ : ∃ s : List Nat, NockchainTx.Tip5.hashTen input = s.map NockchainTx.Tip5.demont := ⟨_, rfl⟩
  intro l hl
  rw [hs, List.mem_map] at hl
  obtain ⟨x, _, rfl⟩ := hl
  exact demont_lt x

theorem getD_lt (l : List Nat) (h : ∀ x ∈ l, x < NockchainTx.Tip5.prime) (i : Nat) : l.getD i 0 < NockchainTx.Tip5.prime := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : l[i]? with
  | none => simp [NockchainTx.Tip5.prime]
  | some x => simpa using h x (List.mem_of_getElem? hg)

theorem digestOfLimbs_based (l : List Nat) (h : ∀ x ∈ l, x < NockchainTx.Tip5.prime) :
    (NockchainTx.Tip5.digestOfLimbs l).based NockchainTx.Tip5.prime = true := by
  have e : NockchainTx.Tip5.digestOfLimbs l =
      { limb0 := l.getD 0 0, limb1 := l.getD 1 0, limb2 := l.getD 2 0, limb3 := l.getD 3 0,
        limb4 := l.getD 4 0 } := rfl
  rw [e]
  have g := getD_lt l h
  simp only [V1.Digest.based, V1.Digest.limbs, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨g 0, g 1, g 2, g 3, g 4⟩

theorem hashNoun_based (n : Nock.Noun) : (NockchainTx.Tip5.hashNoun n).based NockchainTx.Tip5.prime = true :=
  digestOfLimbs_based _ (hashVarlen_lt _)

theorem hashTenDigest_based (a b : V1.Digest) : (NockchainTx.Tip5.hashTenDigest a b).based NockchainTx.Tip5.prime = true :=
  digestOfLimbs_based _ (hashTen_lt _)

/-- Every hash of a field-based hashable tree is a field-based digest. -/
theorem hashable_hash_based (h : NockchainTx.Tip5.Hashable) (hb : h.based = true) :
    h.hash.based NockchainTx.Tip5.prime = true := by
  induction h with
  | leaf n => exact hashNoun_based n
  | digest v => simpa [NockchainTx.Tip5.Hashable.based, NockchainTx.Tip5.Hashable.hash] using hb
  | pair l r _ _ => exact hashTenDigest_based _ _

theorem hash?_based (h : NockchainTx.Tip5.Hashable) (d : V1.Digest) (hd : h.hash? = some d) :
    d.based NockchainTx.Tip5.prime = true := by
  unfold NockchainTx.Tip5.Hashable.hash? at hd
  split at hd
  · rename_i hb
    cases hd
    exact hashable_hash_based h hb
  · cases hd

/-! ### The signer and the display -/

/-- The digest the wallet shows the user for a `%1` spend. -/
def shownDigest (spend : Canonical.V1.Spend1) : Option V1.Digest :=
  Tip5Tx.spend1SignatureDigest? spend

/-- The wallet's spend-signing function: Schnorr-sign (`sign`) the sig-hash digest's five limbs.
`sk` is the secret key's limbs.  `none` where the digest is undefined or `sign` is `none`. -/
def signSpend (sk : List Nat) (spend : Canonical.V1.Spend1) : Option (Nat × Nat) :=
  (shownDigest spend).bind fun d => Wallet.Cheetah.Schnorr.sign sk d.limbs

theorem shownDigest_based (spend : Canonical.V1.Spend1) (d : V1.Digest)
    (h : shownDigest spend = some d) : d.based NockchainTx.Tip5.prime = true := by
  unfold shownDigest Tip5Tx.spend1SignatureDigest? at h
  cases hs : Tip5Tx.seedsSignatureHashable? spend.seeds with
  | none => simp [hs] at h
  | some s =>
    rw [hs] at h
    exact hash?_based _ d h

/-- The shown digest as a `Digest5` message: five limbs, each `< p` (`NockchainTx.Tip5.prime` and `Wallet.Cheetah.p` are the same literal, so `rfl`). -/
def toDigest5 (d : V1.Digest) (h : d.based NockchainTx.Tip5.prime = true) : Wallet.Cheetah.Schnorr.Digest5 where
  limbs := d.limbs
  len := rfl
  based := by
    intro l hl
    have h' := h
    simp only [V1.Digest.based, List.all_eq_true, decide_eq_true_eq] at h'
    have hl' := h' l hl
    exact hl'

/-- **sign-what-you-see**: if `signSpend` produces a signature, the message signed is exactly the digest shown for that
spend (`shownDigest = spend1SignatureDigest?`), presented as a canonical `Digest5` (limbs `< p`). -/
theorem signSpend_signs_shown (sk : List Nat) (spend : Canonical.V1.Spend1) (σ : Nat × Nat)
    (h : signSpend sk spend = some σ) :
    ∃ (d : V1.Digest) (hb : d.based NockchainTx.Tip5.prime = true),
      shownDigest spend = some d ∧
        (toDigest5 d hb).limbs = d.limbs ∧
        Wallet.Cheetah.Schnorr.sign sk (toDigest5 d hb).limbs = some σ := by
  unfold signSpend at h
  cases hs : shownDigest spend with
  | none => simp [hs] at h
  | some d =>
    rw [hs] at h
    exact ⟨d, shownDigest_based spend d hs, rfl, rfl, h⟩

end Wallet.SigHash
