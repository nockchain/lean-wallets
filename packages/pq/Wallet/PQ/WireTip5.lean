/-
  Wallet.PQ.WireTip5 — n = 40 (Tip5) instance of the width-generic wire layer; equality rows tie it
  and `Tip5Wire40` to `Wire.*`.
  Imports `Wire`, `Hash.Tip5`, `Tip5Wire40` only (never `Tip5Canon`).
-/
import Wallet.PQ.Wire
import Wallet.PQ.Hash.Tip5
import Wallet.PQ.Tip5Wire40
set_option autoImplicit false

namespace Wallet.PQ
open Wire Kat.Tip5Vec

/-- The Tip5 W4 typecode table (LM-OTS 0xE5000003, LMS 0xE5000005 / 0xE5000006) as a `Wire.LmsTable`. -/
def tip5W4Table : Wire.LmsTable 40 :=
  ⟨lmotsTip5W4OfTypecode, lmsTip5OfTypecodes⟩

theorem tip5W4Table_ok : Wire.TableOk tip5W4Table := by
  constructor
  · intro c o h
    simp only [tip5W4Table, lmotsTip5W4OfTypecode] at h
    split_ifs at h with h1
    · simp only [Option.some.injEq] at h
      subst h h1
      simp [lmotsTip5]
  · intro lc oc P h
    simp only [tip5W4Table, lmsTip5OfTypecodes] at h
    cases ho : lmotsTip5W4OfTypecode oc with
    | none => simp [ho] at h
    | some o =>
      simp only [ho] at h
      have hc : oc = 0xE5000003 ∧ o = lmotsTip5 4 := by
        simp only [lmotsTip5W4OfTypecode] at ho
        split_ifs at ho with h1
        · simp only [Option.some.injEq] at ho
          exact ⟨h1, ho.symm⟩
      obtain ⟨hoc, rfl⟩ := hc
      split_ifs at h with h1 h2
      · simp only [Option.some.injEq] at h
        subst h h1
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [tip5W4Table, lmsTip5, hoc, lmotsTip5W4OfTypecode]
      · simp only [Option.some.injEq] at h
        subst h h2
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [tip5W4Table, lmsTip5, hoc, lmotsTip5W4OfTypecode]

namespace Kat.Tip5Vec

theorem readNDig40_eq (k : ℕ) (bs : List UInt8) : readNDig40 k bs = Wire.readNDig 40 k bs := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih => simp only [readNDig40, Wire.readNDig, ih]

theorem decodeLmsPub40_eq_wire (bs : List UInt8) : decodeLmsPub40 bs = Wire.decodePub 40 bs := rfl

theorem decodeOtsSigBody40_eq_wire (ots : LmotsParams 40) (bs : List UInt8) :
    decodeOtsSigBody40 ots bs = Wire.decodeOtsBody ots bs := by
  simp only [decodeOtsSigBody40, Wire.decodeOtsBody, readNDig40_eq]

theorem decodeLmsSig40_eq_wire (bs : List UInt8) : decodeLmsSig40 bs = Wire.decodeSig tip5W4Table bs := by
  simp only [decodeLmsSig40, Wire.decodeSig, tip5W4Table, decodeOtsSigBody40_eq_wire, readNDig40_eq]

theorem verifyTip5Bytes_eq_wire (pk sig msg : List UInt8) :
    verifyTip5Bytes pk sig msg = Wire.verifyBytesN tip5W4Table tip5Hash pk sig msg := by
  unfold verifyTip5Bytes Wire.verifyBytesN
  rw [decodeLmsPub40_eq_wire, decodeLmsSig40_eq_wire]
  rcases Wire.decodePub 40 pk with _ | ⟨pub, tail⟩
  · rfl
  · rcases Wire.decodeSig tip5W4Table sig with _ | ⟨σ, rest⟩
    · rfl
    · simp only [tip5W4Table]
      by_cases ht : tail.isEmpty = true <;> by_cases hr : rest.isEmpty = true <;> simp only [ht, hr]
      all_goals first | rfl | (cases lmsTip5OfTypecodes pub.lmsType pub.otsType <;> rfl)

theorem encodeLmsPub_eq_wire (pk : LmsPub 40) : encodeLmsPub pk = Wire.encodePub pk := rfl

theorem encodeOtsSig_eq_wire (σ : OtsSig 40) : encodeOtsSig σ = Wire.encodeOts σ := rfl

theorem encodeLmsSig_eq_wire (σ : LmsSig 40) : encodeLmsSig σ = Wire.encodeSig σ := rfl

/-! ### rows from `Wire` -/

theorem decodeLmsPub40_canonical (bs r : List UInt8) (pk : LmsPub 40) (h : decodeLmsPub40 bs = some (pk, r)) :
    encodeLmsPub pk ++ r = bs := by
  rw [decodeLmsPub40_eq_wire] at h
  exact Wire.encodePub_of_decodePub _ _ _ h

theorem decodeLmsPub40_encode (pk : LmsPub 40) (h1 : pk.lmsType < 2 ^ 32) (h2 : pk.otsType < 2 ^ 32)
    (r : List UInt8) : decodeLmsPub40 (encodeLmsPub pk ++ r) = some (pk, r) := by
  rw [decodeLmsPub40_eq_wire]
  exact Wire.decodePub_encodePub pk h1 h2 r

theorem decodeLmsSig40_canonical (bs r : List UInt8) (σ : LmsSig 40) (h : decodeLmsSig40 bs = some (σ, r)) :
    encodeLmsSig σ ++ r = bs ∧ ∃ P, tip5W4Table.lms σ.lmsType σ.ots.typecode = some P ∧ P.SigShape σ := by
  rw [decodeLmsSig40_eq_wire] at h
  exact Wire.encodeSig_of_decodeSig _ tip5W4Table_ok _ _ _ h

theorem decodeLmsSig40_encode (P : LmsParams 40) (σ : LmsSig 40)
    (hP : tip5W4Table.lms σ.lmsType σ.ots.typecode = some P) (hσ : P.SigShape σ) (r : List UInt8) :
    decodeLmsSig40 (encodeLmsSig σ ++ r) = some (σ, r) := by
  rw [decodeLmsSig40_eq_wire]
  exact Wire.decodeSig_encodeSig _ tip5W4Table_ok P σ hP hσ r

theorem verifyTip5Bytes_iff (pk sig msg : List UInt8) :
    verifyTip5Bytes pk sig msg = true ↔
      ∃ (pub : LmsPub 40) (σ : LmsSig 40) (P : LmsParams 40),
        tip5W4Table.lms pub.lmsType pub.otsType = some P ∧ pk = encodeLmsPub pub ∧
        sig = encodeLmsSig σ ∧ P.verify tip5Hash pub msg σ = true := by
  rw [verifyTip5Bytes_eq_wire]
  exact Wire.verifyBytesN_iff _ tip5W4Table_ok _ _ _ _

end Kat.Tip5Vec
end Wallet.PQ
