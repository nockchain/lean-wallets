/-
  Wallet.PQ.Wallet.Kdf — executable PQ wallet KDF.
  The KDF definitions (computable spec, executed tier) are OUTSIDE every Lean security theorem (no PRF claim here).
  The file also holds the kernel-checked slot-search lemmas (`nextUsableIdx_*`).
-/
import Wallet.Keys.Hash
set_option autoImplicit false

namespace Wallet.PQ.Kdf
open Wallet.Keys

/-- `bitcoin-pq-v1` ASCII tag. -/
def tagBitcoin : List UInt8 := "bitcoin-pq-v1".toUTF8.data.toList
/-- `nockchain-pq-v1` ASCII tag. -/
def tagNockchain : List UInt8 := "nockchain-pq-v1".toUTF8.data.toList

/-- pq_root = HMAC-SHA-512(key = tag, data = seed). -/
def pqRoot (tag seed : List UInt8) : List UInt8 := hmacSha512 tag seed

/-- Scheme typecodes (always 8 bytes). -/
def tcLmsH5W4 : List UInt8 := [0,0,0,5, 0,0,0,3]
def tcLmsH10W4 : List UInt8 := [0,0,0,6, 0,0,0,3]
def tcSlh128s : List UInt8 := "SLH-128s".toUTF8.data.toList

/-- out = HMAC-SHA-512(key = pq_root, data = tc8 ‖ u32be acct ‖ u32be idx). -/
def kdfOut (tag seed : List UInt8) (acct idx : Nat) (tc8 : List UInt8) : List UInt8 :=
  hmacSha512 (pqRoot tag seed) (tc8 ++ toBE 4 acct ++ toBE 4 idx)

/-- LMS split: SEED = out[0..32), I = out[32..48). -/
def lmsSeed (out : List UInt8) : List UInt8 := out.take 32
def lmsI (out : List UInt8) : List UInt8 := (out.drop 32).take 16
/-- SLH split: SK.seed ‖ SK.prf ‖ PK.seed = out[0..48), 16 bytes each. -/
def slhSkSeed (out : List UInt8) : List UInt8 := out.take 16
def slhSkPrf (out : List UInt8) : List UInt8 := (out.drop 16).take 16
def slhPkSeed (out : List UInt8) : List UInt8 := (out.drop 32).take 16

/-- MA-1 rejection: be32(pkSeed[0..4)) < 2^11 and be16(pkSeed[4..6)) ∈ {i < p} ∪ D-codes ∪ {FFFD,FFFE,FFFF}. -/
def ma1Reject (pkSeed : List UInt8) (p : Nat) : Bool :=
  let hi := ofBE (pkSeed.take 4)
  let lo := ofBE ((pkSeed.drop 4).take 2)
  decide (hi < 2 ^ 11) &&
    (decide (lo < p) || lo == 0x8080 || lo == 0x8181 || lo == 0x8282 || lo == 0x8383 ||
      lo == 0xFFFD || lo == 0xFFFE || lo == 0xFFFF)

/-- Wallet MA-1 constant p_max = 83 (frozen). -/
def ma1RejectW : List UInt8 → Bool := fun s => ma1Reject s 83

/-- A slot is usable iff MA-1 (p = 83) does not reject its SLH PK.seed. -/
def slotUsable (tag seed : List UInt8) (acct idx : Nat) : Bool :=
  !ma1RejectW (slhPkSeed (kdfOut tag seed acct idx tcSlh128s))

/-- First usable index ≥ idx, searching at most `fuel` slots. -/
def nextUsableIdx (tag seed : List UInt8) (acct idx : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if 2 ^ 32 ≤ idx then none
    else if slotUsable tag seed acct idx then some idx
    else nextUsableIdx tag seed acct (idx + 1) fuel

/-- Slot usability check with precomputed `pq_root` (avoids recomputing `pqRoot` on every slot). -/
def slotUsableWithRoot (root : List UInt8) (acct idx : Nat) : Bool :=
  !ma1RejectW (slhPkSeed (hmacSha512 root (tcSlh128s ++ toBE 4 acct ++ toBE 4 idx)))

/-- First usable index ≥ idx with precomputed `pq_root`, searching at most `fuel` slots. -/
def nextUsableIdxWithRoot (root : List UInt8) (acct idx : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    if 2 ^ 32 ≤ idx then none
    else if slotUsableWithRoot root acct idx then some idx
    else nextUsableIdxWithRoot root acct (idx + 1) fuel

theorem slotUsableWithRoot_eq (tag seed : List UInt8) (acct idx : Nat) :
    slotUsableWithRoot (pqRoot tag seed) acct idx = slotUsable tag seed acct idx := rfl

theorem nextUsableIdxWithRoot_eq (tag seed : List UInt8) (acct : Nat) :
    ∀ (fuel idx : Nat),
      nextUsableIdxWithRoot (pqRoot tag seed) acct idx fuel = nextUsableIdx tag seed acct idx fuel := by
  intro fuel
  induction fuel with
  | zero => intro idx; rfl
  | succ fuel ih =>
    intro idx
    unfold nextUsableIdxWithRoot nextUsableIdx
    rw [slotUsableWithRoot_eq, ih]

theorem tc_lengths : tcLmsH5W4.length = 8 ∧ tcLmsH10W4.length = 8 ∧ tcSlh128s.length = 8 := by
  refine ⟨rfl, rfl, ?_⟩
  simp [tcSlh128s, String.toUTF8]
  decide +kernel

theorem lmsSeed_length (out : List UInt8) (h : 32 ≤ out.length) : (lmsSeed out).length = 32 := by
  simp [lmsSeed]; omega
theorem lmsI_length (out : List UInt8) (h : 48 ≤ out.length) : (lmsI out).length = 16 := by
  simp [lmsI]; omega
theorem slhSkSeed_length (out : List UInt8) (h : 16 ≤ out.length) : (slhSkSeed out).length = 16 := by
  simp [slhSkSeed]; omega
theorem slhSkPrf_length (out : List UInt8) (h : 32 ≤ out.length) : (slhSkPrf out).length = 16 := by
  simp [slhSkPrf]; omega
theorem slhPkSeed_length (out : List UInt8) (h : 48 ≤ out.length) : (slhPkSeed out).length = 16 := by
  simp [slhPkSeed]; omega

theorem kdf_msg_length (tc8 : List UInt8) (h : tc8.length = 8) (a i : Nat) :
    (tc8 ++ toBE 4 a ++ toBE 4 i).length = 16 := by
  simp [toBE_length, h]

theorem nextUsableIdx_zero (tag seed : List UInt8) (a i : Nat) :
    nextUsableIdx tag seed a i 0 = none := rfl

theorem nextUsableIdx_lt (tag seed : List UInt8) (acct : Nat) :
    ∀ (fuel idx i : Nat), nextUsableIdx tag seed acct idx fuel = some i → i < 2 ^ 32 := by
  intro fuel
  induction fuel with
  | zero => intro idx i h; simp [nextUsableIdx] at h
  | succ fuel ih =>
    intro idx i h
    unfold nextUsableIdx at h
    by_cases h1 : 2 ^ 32 ≤ idx
    · simp only [h1, ↓reduceIte] at h; cases h
    · by_cases h2 : slotUsable tag seed acct idx = true
      · simp only [h1, h2, ↓reduceIte] at h; cases h; omega
      · simp only [h1, h2, ↓reduceIte] at h; exact ih _ _ h

theorem nextUsableIdx_usable (tag seed : List UInt8) (acct : Nat) :
    ∀ (fuel idx i : Nat), nextUsableIdx tag seed acct idx fuel = some i →
      slotUsable tag seed acct i = true := by
  intro fuel
  induction fuel with
  | zero => intro idx i h; simp [nextUsableIdx] at h
  | succ fuel ih =>
    intro idx i h
    unfold nextUsableIdx at h
    by_cases h1 : 2 ^ 32 ≤ idx
    · simp only [h1, ↓reduceIte] at h; cases h
    · by_cases h2 : slotUsable tag seed acct idx = true
      · simp only [h1, h2, ↓reduceIte] at h; cases h; exact h2
      · simp only [h1, h2, ↓reduceIte] at h; exact ih _ _ h

theorem nextUsableIdx_ge (tag seed : List UInt8) (acct : Nat) :
    ∀ (fuel idx i : Nat), nextUsableIdx tag seed acct idx fuel = some i →
      idx ≤ i ∧ i < idx + fuel := by
  intro fuel
  induction fuel with
  | zero => intro idx i h; simp [nextUsableIdx] at h
  | succ fuel ih =>
    intro idx i h
    unfold nextUsableIdx at h
    by_cases h1 : 2 ^ 32 ≤ idx
    · simp only [h1, ↓reduceIte] at h; cases h
    · by_cases h2 : slotUsable tag seed acct idx = true
      · simp only [h1, h2, ↓reduceIte] at h; cases h; omega
      · simp only [h1, h2, ↓reduceIte] at h
        have := ih _ _ h
        omega

end Wallet.PQ.Kdf
