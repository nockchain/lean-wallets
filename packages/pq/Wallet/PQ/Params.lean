/-
  Wallet.PQ.Params — LM-OTS / LMS parameter sets (RFC 8554 §4.1, §5.1).
  Hash output length `n` is a type index (it is the `n` of `LmsHash n`).  `ls`, `u`, `v`, `p` follow the RFC formulas;
  `v` is computed as the least `v` with `u(w-1) < 2^(lw·v)`, which equals ⌈(⌊lg(u(w-1))⌋+1)/lw⌉ and, unlike `Nat.log`,
  reduces in the kernel (`decide`).
-/
import Mathlib.Data.Nat.Notation
set_option autoImplicit false

namespace Wallet.PQ

/-- LM-OTS parameter set: IANA typecode and Winternitz width `lw` (bits). -/
structure LmotsParams (n : ℕ) where
  typecode : ℕ
  lw : ℕ

namespace LmotsParams
variable {n : ℕ} (P : LmotsParams n)

/-- Winternitz base `w = 2^lw`. -/
def w : ℕ := 2 ^ P.lw
/-- `u = ⌈8n / lw⌉`: number of message digits. -/
def u : ℕ := (8 * n + P.lw - 1) / P.lw
/-- Number of checksum digits. -/
def v : ℕ := ((List.range 17).find? (fun k => decide (P.u * (P.w - 1) < 2 ^ (P.lw * k)))).getD 17
/-- Checksum left shift. -/
def ls : ℕ := 16 - P.v * P.lw
/-- Total number of chains. -/
def p : ℕ := P.u + P.v
/-- LM-OTS signature length in bytes: `4 + n (p + 1)`. -/
def sigLen : ℕ := 4 + n * (P.p + 1)

/-- Sanity conditions: positive width dividing a byte, nonzero `n`, the checksum fits the 16-bit field. -/
def Valid : Prop :=
  0 < n ∧ 0 < P.lw ∧ P.lw ∣ 8 ∧ P.u * (P.w - 1) < 2 ^ (P.v * P.lw) ∧ P.v * P.lw ≤ 16

instance : DecidablePred (Valid (n := n)) := fun P => by unfold Valid; infer_instance

end LmotsParams

/-- LMS parameter set: typecode, tree height `h`, and the LM-OTS parameters of its leaves. -/
structure LmsParams (n : ℕ) where
  typecode : ℕ
  h : ℕ
  ots : LmotsParams n

namespace LmsParams
variable {n : ℕ} (P : LmsParams n)

/-- Valid: valid LM-OTS parameters and a height whose leaf numbers fit `u32str` (RFC heights are ≤ 25). -/
def Valid : Prop := P.ots.Valid ∧ P.h ≤ 25

instance : DecidablePred (Valid (n := n)) := fun P => by unfold Valid; infer_instance

/-- LMS signature length: `8 + otsSig + h·n`. -/
def sigLen : ℕ := 8 + P.ots.sigLen + P.h * n
/-- LMS public key length: `4 + 4 + 16 + n`. -/
def pkLen (_ : LmsParams n) : ℕ := 4 + 4 + 16 + n

end LmsParams

/-- RFC 8554 Table 1: LMOTS_SHA256_N32_W{1,2,4,8} (typecodes 1..4). -/
def lmotsSha256N32 (lw : ℕ) : LmotsParams 32 :=
  { typecode := if lw = 1 then 1 else if lw = 2 then 2 else if lw = 4 then 3 else 4, lw := lw }

/-- RFC 8554 Table 2: LMS_SHA256_M32_H{5,10,15,20,25} (typecodes 5..9). -/
def lmsSha256M32 (hh : ℕ) (ots : LmotsParams 32) : LmsParams 32 :=
  { typecode := if hh = 5 then 5 else if hh = 10 then 6 else if hh = 15 then 7 else if hh = 20 then 8 else 9
    h := hh, ots := ots }

/-- The first target: LMS_SHA256_M32_H5 / LMOTS_SHA256_N32_W4. -/
def lmsH5W4 : LmsParams 32 := lmsSha256M32 5 (lmotsSha256N32 4)

theorem lmots_valid_w1 : (lmotsSha256N32 1).Valid := by decide
theorem lmots_valid_w2 : (lmotsSha256N32 2).Valid := by decide
theorem lmots_valid_w4 : (lmotsSha256N32 4).Valid := by decide
theorem lmots_valid_w8 : (lmotsSha256N32 8).Valid := by decide

theorem lms_valid_h5 (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) :
    (lmsSha256M32 5 (lmotsSha256N32 lw)).Valid := by
  rcases hlw with rfl | rfl | rfl | rfl <;> decide
theorem lms_valid_h10 (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) :
    (lmsSha256M32 10 (lmotsSha256N32 lw)).Valid := by
  rcases hlw with rfl | rfl | rfl | rfl <;> decide

/-- Table of derived sizes agrees with the expected values (p, ls, OTS sig, LMS sig for h = 5 / 10, pk). -/
theorem sizes_table :
    [ (lmotsSha256N32 1).p, (lmotsSha256N32 2).p, (lmotsSha256N32 4).p, (lmotsSha256N32 8).p ] = [265, 133, 67, 34] ∧
    [ (lmotsSha256N32 1).ls, (lmotsSha256N32 2).ls, (lmotsSha256N32 4).ls, (lmotsSha256N32 8).ls ] = [7, 6, 4, 0] ∧
    [ (lmotsSha256N32 1).sigLen, (lmotsSha256N32 2).sigLen, (lmotsSha256N32 4).sigLen, (lmotsSha256N32 8).sigLen ]
      = [8516, 4292, 2180, 1124] ∧
    (lmsSha256M32 5 (lmotsSha256N32 4)).sigLen = 2348 ∧ (lmsSha256M32 10 (lmotsSha256N32 4)).sigLen = 2508 ∧
    (lmsSha256M32 5 (lmotsSha256N32 4)).pkLen = 56 := by decide

end Wallet.PQ
