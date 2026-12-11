/-
  Wallet.PQ.ABI.ByteTie — n = 32 SHA-256 instance of the width-generic wire layer.
  New file: no existing definition is edited; every copy of the decoder /
  encoder is tied to the generic one by an equality row.  Covers the SHA-256 n = 32
  typecode sets (RFC 8554 Tables 1-2) only.  `verifyBip` is a Lean spec def.
-/
import Wallet.PQ.ABI.ABI
import Wallet.PQ.Wire
import Wallet.PQ.LmsShape
import Wallet.PQ.Kat.AcvpH5
set_option autoImplicit false

namespace Wallet.PQ.ABI
open Wallet.PQ Wallet.PQ.Signer

/-- RFC 8554 Tables 1-2 as a `Wire.LmsTable 32`. -/
def sha256N32Table : Wire.LmsTable 32 := ⟨lmotsSha256N32OfTypecode, lmsSha256M32OfTypecodes⟩

theorem sha256N32Table_ok : Wire.TableOk sha256N32Table := by
  constructor
  · intro c o h
    obtain ⟨j, hj, rfl, rfl⟩ := (lmotsSha256N32OfTypecode_rfc c o).1 h
    interval_cases j <;> rfl
  · intro lc oc P h
    obtain ⟨i, hi, j, hj, rfl, rfl, rfl⟩ := (lmsSha256M32OfTypecodes_rfc lc oc P).1 h
    interval_cases i <;> interval_cases j <;>
      exact ⟨rfl, rfl, by decide, by decide, by decide⟩

/-! ### equality rows -/

theorem readNDig32_eq (k : ℕ) (bs : List UInt8) : readNDig32 k bs = Wire.readNDig 32 k bs := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih => simp only [readNDig32, Wire.readNDig, ih]

theorem decodeOtsSigBody_eq (ots : LmotsParams 32) (bs : List UInt8) :
    decodeOtsSigBody ots bs = Wire.decodeOtsBody ots bs := by
  simp only [decodeOtsSigBody, Wire.decodeOtsBody, readNDig32_eq]

theorem _root_.Wallet.PQ.decodeLmsPub_eq_wire (bs : List UInt8) : decodeLmsPub bs = Wire.decodePub 32 bs := rfl

theorem _root_.Wallet.PQ.decodeLmsSig_eq_wire (bs : List UInt8) :
    decodeLmsSig bs = Wire.decodeSig sha256N32Table bs := by
  simp only [decodeLmsSig, Wire.decodeSig, decodeOtsSigBody_eq, readNDig32_eq]
  rfl

theorem _root_.Wallet.PQ.Signer.encodeLmsPub_eq_wire (pk : LmsPub 32) :
    Signer.encodeLmsPub pk = Wire.encodePub pk := rfl

theorem _root_.Wallet.PQ.Signer.encodeOtsSig_eq_wire (σ : OtsSig 32) :
    Signer.encodeOtsSig σ = Wire.encodeOts σ := rfl

theorem _root_.Wallet.PQ.Signer.encodeLmsSig_eq_wire (σ : LmsSig 32) :
    Signer.encodeLmsSig σ = Wire.encodeSig σ := rfl

theorem verifyBytes_eq_wire :
    Wallet.PQ.ABI.verifyBytes = Wire.verifyBytesN sha256N32Table sha256Hash := by
  funext pk sig msg
  unfold Wallet.PQ.ABI.verifyBytes Wire.verifyBytesN
  rw [decodeLmsPub_eq_wire, decodeLmsSig_eq_wire]
  cases hd : Wire.decodePub 32 pk with
  | none => rfl
  | some p =>
    obtain ⟨pub, tail⟩ := p
    simp only
    by_cases ht : tail.isEmpty = true
    · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hs : Wire.decodeSig sha256N32Table sig with
      | none => rfl
      | some q =>
        obtain ⟨σ, rest⟩ := q
        simp only
        by_cases hr : rest.isEmpty = true
        · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hl : lmsSha256M32OfTypecodes pub.lmsType pub.otsType with
          | none => 
            have : sha256N32Table.lms pub.lmsType pub.otsType = none := hl
            simp [this, hl]
          | some P =>
            have : sha256N32Table.lms pub.lmsType pub.otsType = some P := hl
            simp [this, hl]
        · simp [hr]
    · simp [ht]

theorem _root_.Wallet.PQ.Kat.AcvpH5.verifyLmsBytes_eq_abi :
    Wallet.PQ.Kat.AcvpH5.verifyLmsBytes = Wallet.PQ.ABI.verifyBytes := rfl

/-! ### the master iff over the exact pq.hoon byte inputs -/

theorem verifyBytes_iff (pk sig msg : List UInt8) :
    Wallet.PQ.ABI.verifyBytes pk sig msg = true ↔
      ∃ (pub : LmsPub 32) (σ : LmsSig 32) (P : LmsParams 32),
        lmsSha256M32OfTypecodes pub.lmsType pub.otsType = some P ∧
        pk = Signer.encodeLmsPub pub ∧ sig = Signer.encodeLmsSig σ ∧
        P.verify sha256Hash pub msg σ = true := by
  rw [verifyBytes_eq_wire]
  exact Wire.verifyBytesN_iff sha256N32Table sha256N32Table_ok sha256Hash pk sig msg

theorem verifyBytes_iff_decode (pk sig msg : List UInt8) :
    Wallet.PQ.ABI.verifyBytes pk sig msg = true ↔
      ∃ (pub : LmsPub 32) (σ : LmsSig 32) (P : LmsParams 32),
        decodeLmsPub pk = some (pub, []) ∧ decodeLmsSig sig = some (σ, []) ∧
        lmsSha256M32OfTypecodes pub.lmsType pub.otsType = some P ∧
        P.verify sha256Hash pub msg σ = true := by
  rw [verifyBytes_eq_wire, decodeLmsPub_eq_wire, decodeLmsSig_eq_wire]
  exact Wire.verifyBytesN_iff_decode sha256N32Table sha256Hash pk sig msg

theorem decodeLmsPub_encode (pub : LmsPub 32) (h1 : pub.lmsType < 2 ^ 32) (h2 : pub.otsType < 2 ^ 32)
    (r : List UInt8) : decodeLmsPub (Signer.encodeLmsPub pub ++ r) = some (pub, r) := by
  rw [decodeLmsPub_eq_wire]
  exact Wire.decodePub_encodePub pub h1 h2 r

theorem decodeLmsSig_encode (P : LmsParams 32) (σ : LmsSig 32)
    (hP : lmsSha256M32OfTypecodes σ.lmsType σ.ots.typecode = some P) (hσ : P.SigShape σ) (r : List UInt8) :
    decodeLmsSig (Signer.encodeLmsSig σ ++ r) = some (σ, r) := by
  rw [decodeLmsSig_eq_wire]
  exact Wire.decodeSig_encodeSig sha256N32Table sha256N32Table_ok P σ hP hσ r

theorem decodeLmsPub_canonical (bs r : List UInt8) (pub : LmsPub 32) (h : decodeLmsPub bs = some (pub, r)) :
    Signer.encodeLmsPub pub ++ r = bs := by
  rw [decodeLmsPub_eq_wire] at h
  exact Wire.encodePub_of_decodePub bs r pub h

theorem decodeLmsSig_canonical (bs r : List UInt8) (σ : LmsSig 32) (h : decodeLmsSig bs = some (σ, r)) :
    Signer.encodeLmsSig σ ++ r = bs := by
  rw [decodeLmsSig_eq_wire] at h
  exact (Wire.encodeSig_of_decodeSig sha256N32Table sha256N32Table_ok bs r σ h).1

/-! ### byte helpers -/

theorem u32str_length (x : ℕ) : (u32str x).length = 4 := rfl

theorem take_u32 (x : ℕ) (r : List UInt8) : (u32str x ++ r).take 4 = u32str x :=
  List.take_left' (u32str_length x)

theorem drop_u32 (x : ℕ) (r : List UInt8) : (u32str x ++ r).drop 4 = r :=
  List.drop_left' (u32str_length x)

theorem fromBE_u32str (x : ℕ) (hx : x < 2 ^ 32) : Wallet.Bytes.fromBE (u32str x) = x := by
  simp only [u32str]
  rw [Wire.fromBE_four]
  simp only [Wire.toNat_toUInt8, Nat.shiftRight_eq_div_pow]
  omega

theorem u32str_inj (x y : ℕ) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h : u32str x = u32str y) : x = y := by
  have := congrArg Wallet.Bytes.fromBE h
  rwa [fromBE_u32str x hx, fromBE_u32str y hy] at this

theorem decodePub_lt (pk r : List UInt8) (pub : LmsPub 32) (h : Wire.decodePub 32 pk = some (pub, r)) :
    pub.lmsType < 2 ^ 32 ∧ pub.otsType < 2 ^ 32 := by
  simp only [Wire.decodePub, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Prod.exists,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨lc, bs1, a1, oc, bs2, a2, il, bs3, a3, I, a4, tl, rest, a5, T1, a6, rfl, rfl⟩ := h
  exact ⟨(Wire.readU32_canonical _ _ _ a1).2, (Wire.readU32_canonical _ _ _ a2).2⟩

/-- Everything a decoded public key says about its first eight bytes. -/
theorem decodePub_codes (pk r : List UInt8) (pub : LmsPub 32) (h : Wire.decodePub 32 pk = some (pub, r)) :
    pub.lmsType < 2 ^ 32 ∧ pub.otsType < 2 ^ 32 ∧ pk.take 4 = u32str pub.lmsType ∧
      (pk.drop 4).take 4 = u32str pub.otsType ∧ pk.take 8 = u32str pub.lmsType ++ u32str pub.otsType := by
  obtain ⟨h1, h2⟩ := decodePub_lt pk r pub h
  have e := Wire.encodePub_of_decodePub pk r pub h
  have e' : pk = u32str pub.lmsType ++ (u32str pub.otsType ++ (pub.I.toList ++ (pub.T1.toList ++ r))) := by
    rw [← e]; simp [Wire.encodePub]
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rw [e', take_u32]
  · rw [e', drop_u32, take_u32]
  · rw [e', show (8 : ℕ) = 4 + 4 from rfl, List.take_add, take_u32, drop_u32, take_u32]

theorem encodeSig_bytes {n : ℕ} (σ : LmsSig n) :
    Wire.encodeSig σ = u32str σ.q ++ (u32str σ.ots.typecode ++ (σ.ots.C.toList ++
      (σ.ots.y.flatMap (·.toList) ++ (u32str σ.lmsType ++ σ.path.flatMap (·.toList))))) := by
  simp [Wire.encodeSig, Wire.encodeOts]

/-! ### lengths -/

theorem verifyBytes_pk_length (pk sig msg : List UInt8) (h : verifyBytes pk sig msg = true) :
    pk.length = 56 := by
  obtain ⟨pub, σ, P, h1, -, -, -⟩ := (verifyBytes_iff_decode pk sig msg).1 h
  have := Wire.encodePub_of_decodePub _ _ _ (decodeLmsPub_eq_wire pk ▸ h1)
  rw [← this]
  simp [Wire.encodePub_length]

theorem verifyBytes_sig_length (pk sig msg : List UInt8) (h : verifyBytes pk sig msg = true) :
    ∃ P, lmsSha256M32OfTypecodes (Wallet.Bytes.fromBE (pk.take 4))
        (Wallet.Bytes.fromBE ((pk.drop 4).take 4)) = some P ∧
      sig.length = 12 + 32 * (P.ots.p + 1) + 32 * P.h := by
  obtain ⟨pub, σ, P, h1, h2, h3, h4⟩ := (verifyBytes_iff_decode pk sig msg).1 h
  obtain ⟨l1, l2, c1, c2, -⟩ := decodePub_codes pk [] pub (decodeLmsPub_eq_wire pk ▸ h1)
  refine ⟨P, ?_, ?_⟩
  · rw [c1, c2, fromBE_u32str _ l1, fromBE_u32str _ l2]; exact h3
  · have hs := (LmsParams.verify_shape P sha256Hash pub msg σ h4).2.2
    have e := (Wire.encodeSig_of_decodeSig sha256N32Table sha256N32Table_ok sig [] σ
      (decodeLmsSig_eq_wire sig ▸ h2)).1
    simp only [List.append_nil] at e
    rw [← e, Wire.encodeSig_length_raw, hs.2.2.2.1, hs.2.2.2.2]

theorem verifyBytes_sig_length_w4 (pk sig msg : List UInt8) (h : verifyBytes pk sig msg = true)
    (hw : (pk.drop 4).take 4 = u32str 3) :
    ∃ hh ∈ [5, 10, 15, 20, 25], sig.length = 12 + 32 * 68 + 32 * hh := by
  obtain ⟨P, hP, hl⟩ := verifyBytes_sig_length pk sig msg h
  rw [hw, fromBE_u32str 3 (by norm_num)] at hP
  obtain ⟨i, hi, j, hj, -, hj3, rfl⟩ := (lmsSha256M32OfTypecodes_rfc _ _ P).1 hP
  have hj2 : j = 2 := by omega
  subst hj2
  have hp : (lmotsSha256N32 4).p = 67 := by decide
  refine ⟨[5, 10, 15, 20, 25].getD i 0, ?_, ?_⟩
  · interval_cases i <;> simp
  · rw [hl]
    show 12 + 32 * ((lmotsSha256N32 4).p + 1) + 32 * ([5, 10, 15, 20, 25].getD i 0) = _
    rw [hp]

theorem verifyBytes_sig_length_unique (pk sig sig' msg msg' : List UInt8)
    (h : verifyBytes pk sig msg = true) (hl : sig'.length ≠ sig.length) :
    verifyBytes pk sig' msg' = false := by
  by_contra hc
  have hc' : verifyBytes pk sig' msg' = true := by simpa using hc
  obtain ⟨P, hP, hl1⟩ := verifyBytes_sig_length pk sig msg h
  obtain ⟨P', hP', hl2⟩ := verifyBytes_sig_length pk sig' msg' hc'
  rw [hP] at hP'
  obtain rfl := Option.some.inj hP'
  exact hl (hl2.trans hl1.symm)

theorem verifyBytes_trailing_sig (pk sig msg t : List UInt8) (h : verifyBytes pk sig msg = true)
    (ht : t ≠ []) : verifyBytes pk (sig ++ t) msg = false := by
  refine verifyBytes_sig_length_unique pk sig (sig ++ t) msg msg h ?_
  have : 0 < t.length := List.length_pos_iff.2 ht
  simp only [List.length_append]; omega

theorem verifyBytes_trailing_pk (pk sig msg t : List UInt8) (ht : t ≠ [])
    (h : verifyBytes pk sig msg = true) : verifyBytes (pk ++ t) sig msg = false := by
  by_contra hc
  have hc' : verifyBytes (pk ++ t) sig msg = true := by simpa using hc
  have a := verifyBytes_pk_length _ _ _ h
  have b := verifyBytes_pk_length _ _ _ hc'
  have : 0 < t.length := List.length_pos_iff.2 ht
  simp only [List.length_append] at b; omega

theorem verifyBytes_short_sig (pk sig msg : List UInt8) (k : ℕ) (h : verifyBytes pk sig msg = true)
    (hk : k < sig.length) : verifyBytes pk (sig.take k) msg = false := by
  refine verifyBytes_sig_length_unique pk sig (sig.take k) msg msg h ?_
  simp only [List.length_take]; omega

theorem verifyBytes_wrong_path_length (pub : LmsPub 32) (σ : LmsSig 32) (msg : List UInt8) (P : LmsParams 32)
    (hP : lmsSha256M32OfTypecodes pub.lmsType pub.otsType = some P)
    (hy : σ.ots.y.length = P.ots.p) (hpath : σ.path.length ≠ P.h) :
    verifyBytes (Signer.encodeLmsPub pub) (Signer.encodeLmsSig σ) msg = false := by
  by_contra hc
  have hc' : verifyBytes (Signer.encodeLmsPub pub) (Signer.encodeLmsSig σ) msg = true := by simpa using hc
  obtain ⟨P', hP', hl⟩ := verifyBytes_sig_length _ _ _ hc'
  obtain ⟨-, -, hl32, ho32, -⟩ := sha256N32Table_ok.2 _ _ _ hP
  have e1 : (Signer.encodeLmsPub pub).take 4 = u32str pub.lmsType := by
    simp only [Signer.encodeLmsPub, List.append_assoc]; exact take_u32 _ _
  have e2 : ((Signer.encodeLmsPub pub).drop 4).take 4 = u32str pub.otsType := by
    simp only [Signer.encodeLmsPub, List.append_assoc]; rw [drop_u32]; exact take_u32 _ _
  rw [e1, e2, fromBE_u32str _ hl32, fromBE_u32str _ ho32, hP] at hP'
  obtain rfl := Option.some.inj hP'
  rw [Signer.encodeLmsSig_eq_wire, Wire.encodeSig_length_raw, hy] at hl
  apply hpath
  omega

theorem verifyBytes_unknown_typecode (pk sig msg : List UInt8)
    (h : lmsSha256M32OfTypecodes (Wallet.Bytes.fromBE (pk.take 4))
      (Wallet.Bytes.fromBE ((pk.drop 4).take 4)) = none) : verifyBytes pk sig msg = false := by
  by_contra hc
  have hc' : verifyBytes pk sig msg = true := by simpa using hc
  obtain ⟨P, hP, -⟩ := verifyBytes_sig_length pk sig msg hc'
  rw [h] at hP
  exact absurd hP (by simp)

/-! ### typecode mismatch -/

theorem verifyBytes_typecode_mismatch (pk sig msg : List UInt8) (pub : LmsPub 32) (σ : LmsSig 32)
    (r : List UInt8) (hp : decodeLmsPub pk = some (pub, r)) (hs : decodeLmsSig sig = some (σ, []))
    (hne : σ.lmsType ≠ pub.lmsType ∨ σ.ots.typecode ≠ pub.otsType) : verifyBytes pk sig msg = false := by
  rw [verifyBytes_eq_wire]
  unfold Wire.verifyBytesN
  rw [decodeLmsPub_eq_wire] at hp
  rw [decodeLmsSig_eq_wire] at hs
  rw [hp]
  simp only
  by_cases hr : r = []
  · subst hr
    rw [hs]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hl : sha256N32Table.lms pub.lmsType pub.otsType with
    | none => rfl
    | some P =>
      obtain ⟨hPt, hPo, -⟩ := sha256N32Table_ok.2 _ _ _ hl
      have hot := sha256N32Table_ok.1 _ _ hPo
      simp only
      apply LmsParams.verify_typecode_ne
      rw [hPt, hot]; exact hne
  · simp [hr]

theorem verifyBytes_ots_typecode_mismatch (pk sig msg : List UInt8)
    (h : Wallet.Bytes.fromBE ((sig.drop 4).take 4) ≠ Wallet.Bytes.fromBE ((pk.drop 4).take 4)) :
    verifyBytes pk sig msg = false := by
  by_contra hc
  have hc' : verifyBytes pk sig msg = true := by simpa using hc
  obtain ⟨pub, σ, P, h1, h2, h3, h4⟩ := (verifyBytes_iff_decode pk sig msg).1 hc'
  obtain ⟨e1, e2, hs⟩ := LmsParams.verify_shape P sha256Hash pub msg σ h4
  obtain ⟨l1, l2, -, c2, -⟩ := decodePub_codes pk [] pub (decodeLmsPub_eq_wire pk ▸ h1)
  have es := (decodeLmsSig_canonical sig [] σ h2)
  simp only [List.append_nil] at es
  have hsd : (sig.drop 4).take 4 = u32str σ.ots.typecode := by
    rw [← es, Signer.encodeLmsSig_eq_wire, encodeSig_bytes, drop_u32, take_u32]
  apply h
  rw [hsd, c2, show σ.ots.typecode = pub.otsType from hs.2.1.trans e2.symm]

theorem verifyBytes_lms_typecode_mismatch_w4 (pk sig msg : List UInt8)
    (hw : (pk.drop 4).take 4 = u32str 3)
    (h : Wallet.Bytes.fromBE ((sig.drop 2184).take 4) ≠ Wallet.Bytes.fromBE (pk.take 4)) :
    verifyBytes pk sig msg = false := by
  by_contra hc
  have hc' : verifyBytes pk sig msg = true := by simpa using hc
  obtain ⟨pub, σ, P, h1, h2, h3, h4⟩ := (verifyBytes_iff_decode pk sig msg).1 hc'
  obtain ⟨e1, e2, hs⟩ := LmsParams.verify_shape P sha256Hash pub msg σ h4
  obtain ⟨l1, l2, c1, c2, -⟩ := decodePub_codes pk [] pub (decodeLmsPub_eq_wire pk ▸ h1)
  have hot : pub.otsType = 3 := u32str_inj _ _ l2 (by norm_num) (c2.symm.trans hw)
  have hp67 : P.ots.p = 67 := by
    rw [hot] at h3
    obtain ⟨i, hi, j, hj, -, hj3, rfl⟩ := (lmsSha256M32OfTypecodes_rfc _ _ P).1 h3
    have hj2 : j = 2 := by omega
    subst hj2
    have hp : (lmotsSha256N32 4).p = 67 := by decide
    exact hp
  have hy : σ.ots.y.length = 67 := hs.2.2.2.1.trans hp67
  have es := decodeLmsSig_canonical sig [] σ h2
  simp only [List.append_nil] at es
  have hlen : (u32str σ.q ++ (u32str σ.ots.typecode ++ (σ.ots.C.toList ++ σ.ots.y.flatMap (·.toList)))).length
      = 2184 := by
    simp only [List.length_append, u32str_length, σ.ots.C.toList_length, Wire.flatMap_toList_length, hy]
  have hsd : (sig.drop 2184).take 4 = u32str σ.lmsType := by
    rw [← es, Signer.encodeLmsSig_eq_wire, encodeSig_bytes]
    have e : u32str σ.q ++ (u32str σ.ots.typecode ++ (σ.ots.C.toList ++
        (σ.ots.y.flatMap (·.toList) ++ (u32str σ.lmsType ++ σ.path.flatMap (·.toList))))) =
        (u32str σ.q ++ (u32str σ.ots.typecode ++ (σ.ots.C.toList ++ σ.ots.y.flatMap (·.toList)))) ++
        (u32str σ.lmsType ++ σ.path.flatMap (·.toList)) := by simp only [List.append_assoc]
    rw [e, ← hlen, List.drop_left', take_u32]
    rfl
  apply h
  rw [hsd, c1, show σ.lmsType = pub.lmsType from hs.1.trans e1.symm]

/-! ### BIP whitelist (spec defs, not exported) -/

/-- Eight-byte prefix check of the BIP whitelist: LMS H5 or H10 with LM-OTS W4 (type pairs (5,3), (6,3)). -/
def bipAllowed (pk : List UInt8) : Bool :=
  pk.take 8 == u32str 5 ++ u32str 3 || pk.take 8 == u32str 6 ++ u32str 3

def verifyBip (pk sig msg : List UInt8) : Bool := bipAllowed pk && verifyBytes pk sig msg

theorem u32pair_eq (a b c d : ℕ) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32) :
    u32str a ++ u32str b = u32str c ++ u32str d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [u32str_length])
    exact ⟨u32str_inj _ _ ha hc h1, u32str_inj _ _ hb hd h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem bipAllowed_iff (pk r : List UInt8) (pub : LmsPub 32) (hd : decodeLmsPub pk = some (pub, r)) :
    bipAllowed pk = true ↔ (pub.lmsType, pub.otsType) ∈ [(5, 3), (6, 3)] := by
  obtain ⟨l1, l2, -, -, c8⟩ := decodePub_codes pk r pub (decodeLmsPub_eq_wire pk ▸ hd)
  have e5 := u32pair_eq pub.lmsType pub.otsType 5 3 l1 l2 (by norm_num) (by norm_num)
  have e6 := u32pair_eq pub.lmsType pub.otsType 6 3 l1 l2 (by norm_num) (by norm_num)
  simp only [bipAllowed, c8, Bool.or_eq_true, beq_iff_eq, e5, e6]
  simp

theorem verifyBip_iff (pk sig msg : List UInt8) :
    verifyBip pk sig msg = true ↔
      ∃ (pub : LmsPub 32) (r : List UInt8), decodeLmsPub pk = some (pub, r) ∧
        (pub.lmsType, pub.otsType) ∈ [(5, 3), (6, 3)] ∧ verifyBytes pk sig msg = true := by
  constructor
  · intro h
    simp only [verifyBip, Bool.and_eq_true] at h
    obtain ⟨hb, hv⟩ := h
    obtain ⟨pub, σ, P, hd, -⟩ := (verifyBytes_iff_decode pk sig msg).1 hv
    exact ⟨pub, [], hd, (bipAllowed_iff pk [] pub hd).1 hb, hv⟩
  · rintro ⟨pub, r, hd, hm, hv⟩
    simp only [verifyBip, Bool.and_eq_true]
    exact ⟨(bipAllowed_iff pk r pub hd).2 hm, hv⟩

theorem bip_key (hh : ℕ) (hm : hh ∈ [5, 10]) :
    lmsSha256M32OfTypecodes (lmsSha256M32 hh (lmotsSha256N32 4)).typecode
        (lmsSha256M32 hh (lmotsSha256N32 4)).ots.typecode = some (lmsSha256M32 hh (lmotsSha256N32 4)) ∧
      ((lmsSha256M32 hh (lmotsSha256N32 4)).typecode, (lmsSha256M32 hh (lmotsSha256N32 4)).ots.typecode)
        ∈ [(5, 3), (6, 3)] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact ⟨rfl, by decide⟩

theorem verifyBip_iff_sets (pk sig msg : List UInt8) :
    verifyBip pk sig msg = true ↔ ∃ hh ∈ [5, 10], ∃ (pub : LmsPub 32) (σ : LmsSig 32),
      pk = Signer.encodeLmsPub pub ∧ sig = Signer.encodeLmsSig σ ∧
      (lmsSha256M32 hh (lmotsSha256N32 4)).verify sha256Hash pub msg σ = true := by
  constructor
  · intro h
    simp only [verifyBip, Bool.and_eq_true] at h
    obtain ⟨hb, hv⟩ := h
    obtain ⟨pub, σ, P, hd, hs, hlk, hver⟩ := (verifyBytes_iff_decode pk sig msg).1 hv
    have hm := (bipAllowed_iff pk [] pub hd).1 hb
    have ep := decodeLmsPub_canonical pk [] pub hd
    have es := decodeLmsSig_canonical sig [] σ hs
    simp only [List.append_nil] at ep es
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hlk
      have hP : P = lmsSha256M32 5 (lmotsSha256N32 4) := Option.some.inj (hlk.symm.trans rfl)
      subst hP
      exact ⟨5, by simp, pub, σ, ep.symm, es.symm, hver⟩
    · rw [h1, h2] at hlk
      have hP : P = lmsSha256M32 10 (lmotsSha256N32 4) := Option.some.inj (hlk.symm.trans rfl)
      subst hP
      exact ⟨10, by simp, pub, σ, ep.symm, es.symm, hver⟩
  · rintro ⟨hh, hm, pub, σ, rfl, rfl, hver⟩
    obtain ⟨e1, e2, hs⟩ := LmsParams.verify_shape _ sha256Hash pub msg σ hver
    obtain ⟨hk1, hk2⟩ := bip_key hh hm
    have hk : sha256N32Table.lms (lmsSha256M32 hh (lmotsSha256N32 4)).typecode
        (lmsSha256M32 hh (lmotsSha256N32 4)).ots.typecode = some (lmsSha256M32 hh (lmotsSha256N32 4)) := hk1
    have hl32 : pub.lmsType < 2 ^ 32 := by
      rw [e1]; exact (sha256N32Table_ok.2 _ _ _ hk).2.2.1
    have ho32 : pub.otsType < 2 ^ 32 := by
      rw [e2]; exact (sha256N32Table_ok.2 _ _ _ hk).2.2.2.1
    rw [verifyBip_iff]
    refine ⟨pub, [], by simpa using decodeLmsPub_encode pub hl32 ho32 [], by rw [e1, e2]; exact hk2, ?_⟩
    rw [verifyBytes_iff]
    exact ⟨pub, σ, _, by rw [e1, e2]; exact hk1, rfl, rfl, hver⟩

theorem verifyBip_lengths (pk sig msg : List UInt8) (h : verifyBip pk sig msg = true) :
    pk.length = 56 ∧ (sig.length = 2348 ∨ sig.length = 2508) := by
  obtain ⟨hh, hm, pub, σ, rfl, rfl, hv⟩ := (verifyBip_iff_sets pk sig msg).1 h
  have hs := (LmsParams.verify_shape _ sha256Hash pub msg σ hv).2.2
  refine ⟨?_, ?_⟩
  · rw [Signer.encodeLmsPub_eq_wire, Wire.encodePub_length]
  · rw [Signer.encodeLmsSig_eq_wire, Wire.encodeSig_length _ _ hs]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact Or.inl sizes_table.2.2.2.1
    · exact Or.inr sizes_table.2.2.2.2.1

theorem verifyBip_paramsOf (hh : UInt8) (P : LmsParams 32 × List UInt8) (h : paramsOf hh = some P) :
    P.1.typecode ∈ [5, 6] ∧ P.1.ots.typecode = 3 := by
  unfold paramsOf at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    exact ⟨by decide, rfl⟩
  · obtain rfl := Option.some.inj h
    exact ⟨by decide, rfl⟩

end Wallet.PQ.ABI
