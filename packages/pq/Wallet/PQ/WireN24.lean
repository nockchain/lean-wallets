/-
  Wallet.PQ.WireN24 — n = 24 instance of the width-generic wire layer.
  The existing n = 24 copies in `Serial.lean` are not edited: eq rows tie them to `Wire.*`.
-/
import Wallet.PQ.Wire
set_option autoImplicit false

namespace Wallet.PQ
open Wire

/-- The RFC 9858 SHA-256/192 typecode table (LM-OTS 5..8, LMS 10..14) as a `Wire.LmsTable`. -/
def sha256N24Table : Wire.LmsTable 24 :=
  ⟨lmotsSha256N24OfTypecode, lmsSha256M24OfTypecodes⟩

theorem sha256N24Table_ok : Wire.TableOk sha256N24Table := by
  constructor
  · intro c o h
    simp only [sha256N24Table, lmotsSha256N24OfTypecode] at h
    split_ifs at h with h1 h2 h3 h4 <;>
      first
      | (simp only [Option.some.injEq] at h; subst h; simp [lmotsSha256N24]; omega)
      | simp at h
  · intro lc oc P h
    simp only [sha256N24Table, lmsSha256M24OfTypecodes] at h
    cases ho : lmotsSha256N24OfTypecode oc with
    | none => simp [ho] at h
    | some o =>
      simp only [ho] at h
      have hc : o.typecode = oc := by
        simp only [lmotsSha256N24OfTypecode] at ho
        split_ifs at ho with h1 h2 h3 h4 <;>
          first
          | (simp only [Option.some.injEq] at ho; subst ho; simp [lmotsSha256N24]; omega)
          | simp at ho
      have ho32 : oc < 2 ^ 32 := by
        simp only [lmotsSha256N24OfTypecode] at ho
        split_ifs at ho <;> first | omega | simp at ho
      split_ifs at h with h1 h2 h3 h4 h5 <;>
        first
        | (try simp only [Option.some.injEq] at h
           subst h
           refine ⟨?_, ?_, ?_, ho32, ?_⟩ <;> simp [lmsSha256M24, sha256N24Table, ho, *] <;> omega)
        | simp at h

/-! ### eq rows -/

theorem readNDig24_eq (k : ℕ) (bs : List UInt8) : readNDig24 k bs = Wire.readNDig 24 k bs := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih => simp only [readNDig24, Wire.readNDig, ih]

theorem decodeLmsPub24_eq_wire (bs : List UInt8) : decodeLmsPub24 bs = Wire.decodePub 24 bs := rfl

theorem decodeOtsSigBody24_eq_wire (ots : LmotsParams 24) (bs : List UInt8) :
    decodeOtsSigBody24 ots bs = Wire.decodeOtsBody ots bs := by
  simp only [decodeOtsSigBody24, Wire.decodeOtsBody, readNDig24_eq]

theorem decodeLmsSig24_eq_wire (bs : List UInt8) : decodeLmsSig24 bs = Wire.decodeSig sha256N24Table bs := by
  simp only [decodeLmsSig24, Wire.decodeSig, sha256N24Table, decodeOtsSigBody24_eq_wire, readNDig24_eq]

theorem verifyLmsBytes24_eq_wire (h : LmsHash 24) (pk sig msg : List UInt8) :
    verifyLmsBytes24 h pk sig msg = Wire.verifyBytesN sha256N24Table h pk sig msg := by
  unfold verifyLmsBytes24 Wire.verifyBytesN
  rw [decodeLmsPub24_eq_wire, decodeLmsSig24_eq_wire]
  rcases Wire.decodePub 24 pk with _ | ⟨pub, tail⟩
  · rfl
  · rcases Wire.decodeSig sha256N24Table sig with _ | ⟨σ, rest⟩
    · rfl
    · simp only [sha256N24Table]
      by_cases ht : tail.isEmpty = true <;> by_cases hr : rest.isEmpty = true <;> simp only [ht, hr]
      all_goals first | rfl | (cases lmsSha256M24OfTypecodes pub.lmsType pub.otsType <;> rfl)

/-! ### rows from `Wire` -/

theorem decodeLmsPub24_canonical (bs r : List UInt8) (pk : LmsPub 24) (h : decodeLmsPub24 bs = some (pk, r)) :
    Wire.encodePub pk ++ r = bs := by
  rw [decodeLmsPub24_eq_wire] at h
  exact Wire.encodePub_of_decodePub _ _ _ h

theorem decodeLmsPub24_encode (pk : LmsPub 24) (h1 : pk.lmsType < 2 ^ 32) (h2 : pk.otsType < 2 ^ 32)
    (r : List UInt8) : decodeLmsPub24 (Wire.encodePub pk ++ r) = some (pk, r) := by
  rw [decodeLmsPub24_eq_wire]
  exact Wire.decodePub_encodePub pk h1 h2 r

theorem decodeLmsSig24_canonical (bs r : List UInt8) (σ : LmsSig 24) (h : decodeLmsSig24 bs = some (σ, r)) :
    Wire.encodeSig σ ++ r = bs ∧ ∃ P, sha256N24Table.lms σ.lmsType σ.ots.typecode = some P ∧ P.SigShape σ := by
  rw [decodeLmsSig24_eq_wire] at h
  exact Wire.encodeSig_of_decodeSig _ sha256N24Table_ok _ _ _ h

theorem decodeLmsSig24_encode (P : LmsParams 24) (σ : LmsSig 24)
    (hP : sha256N24Table.lms σ.lmsType σ.ots.typecode = some P) (hσ : P.SigShape σ) (r : List UInt8) :
    decodeLmsSig24 (Wire.encodeSig σ ++ r) = some (σ, r) := by
  rw [decodeLmsSig24_eq_wire]
  exact Wire.decodeSig_encodeSig _ sha256N24Table_ok P σ hP hσ r

theorem verifyLmsBytes24_iff (h : LmsHash 24) (pk sig msg : List UInt8) :
    verifyLmsBytes24 h pk sig msg = true ↔
      ∃ (pub : LmsPub 24) (σ : LmsSig 24) (P : LmsParams 24),
        sha256N24Table.lms pub.lmsType pub.otsType = some P ∧ pk = Wire.encodePub pub ∧
        sig = Wire.encodeSig σ ∧ P.verify h pub msg σ = true := by
  rw [verifyLmsBytes24_eq_wire]
  exact Wire.verifyBytesN_iff _ sha256N24Table_ok _ _ _ _

end Wallet.PQ
