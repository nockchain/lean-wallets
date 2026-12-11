/-
  Wallet.PQ.Hash.Sha256_192 — SHA-256/192 (`LmsHash 24`, first 24 bytes of SHA-256), NIST SP 800-208 §2 / RFC 9858.
-/
import Wallet.PQ.Hash
import Wallet.PQ.Params
import VCVio.Algorithms.Sha2
set_option autoImplicit false

namespace Wallet.PQ

/-- SHA-256/192: output = first 24 bytes of SHA-256 (SP 800-208 §2). -/
def sha256_192Hash : LmsHash 24 where
  H x := (VCVio.Algorithms.Sha2.sha256 ⟨x.toArray⟩).data.toList.take 24
  H_len x := by
    rw [List.length_take]
    have hlen : (VCVio.Algorithms.Sha2.sha256 ⟨x.toArray⟩).data.toList.length = 32 := by
      have := VCVio.Algorithms.Sha2.sha256_size ⟨x.toArray⟩
      rw [Array.length_toList]
      exact this
    rw [hlen]
    rfl

/-! RFC 9858 Table 1: LMOTS_SHA256_N24_W{1,2,4,8} (typecodes 5..8). -/

def lmotsSha256N24 (lw : ℕ) : LmotsParams 24 :=
  { typecode := if lw = 1 then 5 else if lw = 2 then 6 else if lw = 4 then 7 else 8, lw := lw }

/-! RFC 9858 Table 2: LMS_SHA256_M24_H{5,10,15,20,25} (typecodes 10..14). -/

def lmsSha256M24 (hh : ℕ) (ots : LmotsParams 24) : LmsParams 24 :=
  { typecode := if hh = 5 then 10 else if hh = 10 then 11 else if hh = 15 then 12 else if hh = 20 then 13 else 14
    h := hh, ots := ots }

def acvpH5W1 : LmsParams 24 := lmsSha256M24 5 (lmotsSha256N24 1)
def acvpH10W2 : LmsParams 24 := lmsSha256M24 10 (lmotsSha256N24 2)

theorem lmotsSha256N24_w1_valid : (lmotsSha256N24 1).Valid := by decide
theorem lmotsSha256N24_w2_valid : (lmotsSha256N24 2).Valid := by decide
theorem lmotsSha256N24_w4_valid : (lmotsSha256N24 4).Valid := by decide
theorem lmotsSha256N24_w8_valid : (lmotsSha256N24 8).Valid := by decide

theorem lmsSha256M24_h5_valid (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) :
    (lmsSha256M24 5 (lmotsSha256N24 lw)).Valid := by
  rcases hlw with rfl | rfl | rfl | rfl <;> decide

theorem lmsSha256M24_h10_valid (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) :
    (lmsSha256M24 10 (lmotsSha256N24 lw)).Valid := by
  rcases hlw with rfl | rfl | rfl | rfl <;> decide

theorem acvpH5W1_valid : acvpH5W1.Valid := by decide
theorem acvpH10W2_valid : acvpH10W2.Valid := by decide

end Wallet.PQ