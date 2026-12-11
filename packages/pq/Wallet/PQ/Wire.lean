/-
  Wallet.PQ.Wire — width-generic RFC 8554 §5.3 / §5.4 wire layer.
  One decoder/encoder pair for every hash width `n`; the typecode table is a parameter.  Other copies of the
  decoder are tied to it by equality rows elsewhere.  Work is on `List UInt8` / `List.Vector` only.
-/
import Wallet.PQ.Serial
import Wallet.PQ.LmsShape
set_option autoImplicit false

namespace Wallet.PQ.Wire
open Wallet.PQ

/-- Typecode table: LM-OTS set by typecode, LMS set by `(lms typecode, ots typecode)`. -/
structure LmsTable (n : ℕ) where
  ots : ℕ → Option (LmotsParams n)
  lms : ℕ → ℕ → Option (LmsParams n)

/-- Table coherence: the entries carry their own codes; codes fit u32; `P.h ≤ 25` so `q < 2^h` fits u32. -/
def TableOk {n : ℕ} (T : LmsTable n) : Prop :=
  (∀ c o, T.ots c = some o → o.typecode = c) ∧
  (∀ lc oc P, T.lms lc oc = some P →
    P.typecode = lc ∧ T.ots oc = some P.ots ∧ lc < 2 ^ 32 ∧ oc < 2 ^ 32 ∧ P.h ≤ 25)

def readNDig (n : ℕ) : ℕ → List UInt8 → Option (List (Dig n) × List UInt8)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
      let (yl, c') ← takeBytes bs n
      let d ← listToDig yl
      let (rest, tail) ← readNDig n k c'
      pure (d :: rest, tail)

def decodePub (n : ℕ) (bs : List UInt8) : Option (LmsPub n × List UInt8) := do
  let (lc, bs1) ← readU32 bs
  let (oc, bs2) ← readU32 bs1
  let (il, bs3) ← takeBytes bs2 16
  let I ← listToIdent il
  let (tl, rest) ← takeBytes bs3 n
  let T1 ← listToDig tl
  pure (⟨lc, oc, I, T1⟩, rest)

def decodeOtsBody {n : ℕ} (ots : LmotsParams n) (bs : List UInt8) : Option (OtsSig n × List UInt8) := do
  let (cl, bs2) ← takeBytes bs n
  let C ← listToDig cl
  let (ys, rest) ← readNDig n ots.p bs2
  pure (⟨ots.typecode, C, ys⟩, rest)

def decodeSig {n : ℕ} (T : LmsTable n) (bs : List UInt8) : Option (LmsSig n × List UInt8) := do
  let (q, bs1) ← readU32 bs
  let (otc, bs2) ← readU32 bs1
  let ots ← T.ots otc
  let (σots, bs3) ← decodeOtsBody ots bs2
  let (lc, bs4) ← readU32 bs3
  let P ← T.lms lc otc
  if q ≥ 2 ^ P.h then failure
  let (path, rest) ← readNDig n P.h bs4
  let sig : LmsSig n := ⟨q, σots, lc, path⟩
  if sig.ots.y.length ≠ ots.p then failure
  if sig.path.length ≠ P.h then failure
  pure (sig, rest)

def encodePub {n : ℕ} (pk : LmsPub n) : List UInt8 :=
  u32str pk.lmsType ++ u32str pk.otsType ++ pk.I.toList ++ pk.T1.toList

def encodeOts {n : ℕ} (σ : OtsSig n) : List UInt8 :=
  u32str σ.typecode ++ σ.C.toList ++ σ.y.flatMap (fun d => d.toList)

def encodeSig {n : ℕ} (σ : LmsSig n) : List UInt8 :=
  u32str σ.q ++ encodeOts σ.ots ++ u32str σ.lmsType ++ σ.path.flatMap (fun d => d.toList)

def verifyBytesN {n : ℕ} (T : LmsTable n) (h : LmsHash n) (pk sig msg : List UInt8) : Bool :=
  match decodePub n pk with
  | none => false
  | some (pub, tail) =>
    if !tail.isEmpty then false
    else
      match decodeSig T sig with
      | none => false
      | some (σ, rest) =>
        if !rest.isEmpty then false
        else
          match T.lms pub.lmsType pub.otsType with
          | none => false
          | some P => P.verify h pub msg σ

/-! ### u32 layer -/

theorem toNat_toUInt8 (k : ℕ) : k.toUInt8.toNat = k % 256 := by
  simp [Nat.toUInt8]

theorem fromBE_four (a b c d : UInt8) :
    Wallet.Bytes.fromBE [a, b, c, d] = a.toNat * 2 ^ 24 + b.toNat * 2 ^ 16 + c.toNat * 2 ^ 8 + d.toNat := by
  simp [Wallet.Bytes.fromBE]
  omega

theorem readU32_u32str (x : ℕ) (hx : x < 2 ^ 32) (r : List UInt8) :
    readU32 (u32str x ++ r) = some (x, r) := by
  have hl : ¬ (u32str x ++ r).length < 4 := by simp [u32str]
  unfold readU32
  simp only [hl, ite_false]
  simp only [u32str, List.cons_append, List.nil_append]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  rw [fromBE_four]
  simp only [toNat_toUInt8, Nat.shiftRight_eq_div_pow]
  have : x / 2 ^ 24 % 256 % 256 * 2 ^ 24 + x / 2 ^ 16 % 256 % 256 * 2 ^ 16 + x / 2 ^ 8 % 256 % 256 * 2 ^ 8
      + x % 256 % 256 = x := by omega
  rw [this]

theorem readU32_canonical (bs r : List UInt8) (x : ℕ) (h : readU32 bs = some (x, r)) :
    u32str x ++ r = bs ∧ x < 2 ^ 32 := by
  unfold readU32 at h
  split_ifs at h with hl
  obtain ⟨hx, hr⟩ := Option.some.inj h |> Prod.mk.inj
  match bs, hl with
  | a :: b :: c :: d :: bs', _ =>
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hx hr
    rw [fromBE_four] at hx
    subst hx hr
    have ha := a.toBitVec.isLt
    have hb := b.toBitVec.isLt
    have hc := c.toBitVec.isLt
    have hd := d.toBitVec.isLt
    have ha' : a.toNat < 256 := a.toNat_lt
    have hb' : b.toNat < 256 := b.toNat_lt
    have hc' : c.toNat < 256 := c.toNat_lt
    have hd' : d.toNat < 256 := d.toNat_lt
    refine ⟨?_, by omega⟩
    simp only [u32str, List.cons_append, List.nil_append, Nat.shiftRight_eq_div_pow]
    have e : ∀ u v : UInt8, u.toNat = v.toNat → u = v := fun u v h => UInt8.ext (by simpa using h)
    refine congrArg₂ _ (e _ _ ?_) (congrArg₂ _ (e _ _ ?_) (congrArg₂ _ (e _ _ ?_) (congrArg₂ _ (e _ _ ?_) rfl)))
    all_goals (simp only [toNat_toUInt8]; omega)
  | [], hl' => simp at hl'
  | [_], hl' => simp at hl'
  | [_, _], hl' => simp at hl'
  | [_, _, _], hl' => simp at hl'

/-! ### takeBytes / listToDig / readNDig -/

theorem takeBytes_append (xs r : List UInt8) (len : ℕ) (h : xs.length = len) :
    takeBytes (xs ++ r) len = some (xs, r) := by
  subst h; simp [takeBytes]

theorem takeBytes_canonical {bs a b : List UInt8} {len : ℕ} (h : takeBytes bs len = some (a, b)) :
    a ++ b = bs ∧ a.length = len := by
  unfold takeBytes at h
  split_ifs at h with hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  simp only [List.take_append_drop, List.length_take, true_and]
  omega

theorem listToDig_toList {n : ℕ} (d : Dig n) : listToDig d.toList = some d := by
  unfold listToDig
  rw [dif_pos d.toList_length]
  rfl

theorem listToDig_some {n : ℕ} {xs : List UInt8} {d : Dig n} (h : listToDig xs = some d) : d.toList = xs := by
  unfold listToDig at h
  split_ifs at h with hl
  rw [← Option.some.inj h]
  rfl

theorem readNDig_roundtrip (n k : ℕ) (ds : List (Dig n)) (hk : ds.length = k) (r : List UInt8) :
    readNDig n k (ds.flatMap (·.toList) ++ r) = some (ds, r) := by
  subst hk
  induction ds with
  | nil => simp [readNDig]
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.length_cons, readNDig, List.append_assoc]
    rw [takeBytes_append _ _ _ d.toList_length]
    simp [listToDig_toList, ih]

theorem readNDig_canonical (n k : ℕ) (bs r : List UInt8) (ds : List (Dig n))
    (h : readNDig n k bs = some (ds, r)) :
    ds.flatMap (·.toList) ++ r = bs ∧ ds.length = k := by
  induction k generalizing bs ds with
  | zero =>
    simp only [readNDig, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ k ih =>
    simp only [readNDig, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨yl, c', h1, d, h2, rest, tail, h3, rfl, rfl⟩ := h
    obtain ⟨e1, _⟩ := takeBytes_canonical h1
    obtain ⟨e3, e4⟩ := ih _ _ h3
    have e2 := listToDig_some h2
    refine ⟨?_, by simp [e4]⟩
    simp only [List.flatMap_cons, List.append_assoc, e2, e3, e1]

/-! ### public key -/

theorem decodePub_encodePub {n : ℕ} (pk : LmsPub n) (h1 : pk.lmsType < 2 ^ 32) (h2 : pk.otsType < 2 ^ 32)
    (r : List UInt8) : decodePub n (encodePub pk ++ r) = some (pk, r) := by
  obtain ⟨lc, oc, I, T1⟩ := pk
  simp only [encodePub] at *
  have e : u32str lc ++ u32str oc ++ I.toList ++ T1.toList ++ r
      = u32str lc ++ (u32str oc ++ (I.toList ++ (T1.toList ++ r))) := by simp
  rw [e]
  simp [decodePub, readU32_u32str _ h1, readU32_u32str _ h2, takeBytes_append _ _ _ I.toList_length,
    takeBytes_append _ _ _ T1.toList_length, listToIdent, listToDig_toList]

theorem encodePub_of_decodePub {n : ℕ} (bs r : List UInt8) (pk : LmsPub n)
    (h : decodePub n bs = some (pk, r)) : encodePub pk ++ r = bs := by
  simp only [decodePub, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Prod.exists,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨lc, bs1, a1, oc, bs2, a2, il, bs3, a3, I, a4, tl, rest, a5, T1, a6, rfl, rfl⟩ := h
  obtain ⟨c1, c2⟩ := readU32_canonical _ _ _ a1
  obtain ⟨d1, d2⟩ := readU32_canonical _ _ _ a2
  obtain ⟨e1, _⟩ := takeBytes_canonical a3
  obtain ⟨f1, _⟩ := takeBytes_canonical a5
  have g1 := listToDig_some (show listToDig il = some I from a4)
  have g2 := listToDig_some a6
  simp only [encodePub, List.append_assoc, g1, g2, e1, f1, d1, c1]

theorem decodePub_injective {n : ℕ} (bs bs' : List UInt8) (pk : LmsPub n)
    (h : decodePub n bs = some (pk, [])) (h' : decodePub n bs' = some (pk, [])) : bs = bs' := by
  have a := encodePub_of_decodePub _ _ _ h
  have b := encodePub_of_decodePub _ _ _ h'
  simp only [List.append_nil] at a b
  rw [← a, ← b]

/-! ### signature -/

theorem decodeSig_encodeSig {n : ℕ} (T : LmsTable n) (hT : TableOk T) (P : LmsParams n) (σ : LmsSig n)
    (hP : T.lms σ.lmsType σ.ots.typecode = some P) (hσ : P.SigShape σ) (r : List UInt8) :
    decodeSig T (encodeSig σ ++ r) = some (σ, r) := by
  obtain ⟨q, ⟨tc, C, ys⟩, lt, path⟩ := σ
  obtain ⟨hlt, htc, hq, hy, hpath⟩ := hσ
  simp only at hlt htc hq hy hpath hP
  obtain ⟨_, hO, hl32, ho32, hh⟩ := hT.2 _ _ _ hP
  have hq32 : q < 2 ^ 32 :=
    lt_of_lt_of_le hq (calc 2 ^ P.h ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) hh
      _ ≤ 2 ^ 32 := by norm_num)
  have e : encodeSig (⟨q, ⟨tc, C, ys⟩, lt, path⟩ : LmsSig n) ++ r =
      u32str q ++ (u32str tc ++ (C.toList ++ (ys.flatMap (·.toList) ++
        (u32str lt ++ (path.flatMap (·.toList) ++ r))))) := by
    simp [encodeSig, encodeOts]
  rw [e]
  have hnot : ¬ q ≥ 2 ^ P.h := not_le.mpr hq
  have hy' : ¬ ys.length ≠ P.ots.p := by simpa using hy
  have hp' : ¬ path.length ≠ P.h := by simpa using hpath
  simp [decodeSig, readU32_u32str _ hq32, readU32_u32str _ ho32, readU32_u32str _ hl32, hO,
    decodeOtsBody, takeBytes_append C.toList _ n C.toList_length, listToDig_toList, ← htc,
    readNDig_roundtrip n _ ys hy, hy, hP, hnot, readNDig_roundtrip n _ path hpath, hy', hp']

theorem encodeSig_of_decodeSig {n : ℕ} (T : LmsTable n) (hT : TableOk T) (bs r : List UInt8) (σ : LmsSig n)
    (h : decodeSig T bs = some (σ, r)) :
    encodeSig σ ++ r = bs ∧ ∃ P, T.lms σ.lmsType σ.ots.typecode = some P ∧ P.SigShape σ := by
  simp only [decodeSig, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Prod.exists,
    Option.some.injEq] at h
  obtain ⟨q, b1, a1, otc, b2, a2, ots, a3, ots', b3, a4, lc, b4, a5, P, a6, hfin⟩ := h
  by_cases hq : q ≥ 2 ^ P.h
  · simp [hq] at hfin
  · simp only [hq, ite_false] at hfin
    obtain ⟨⟨path, rest'⟩, a7, hfin⟩ := Option.bind_eq_some_iff.1 hfin
    by_cases hy : ots'.y.length ≠ ots.p
    · simp [hy, failure] at hfin
    by_cases hp : path.length ≠ P.h
    · simp [hy, hp, failure] at hfin
    simp only [hy, hp, ite_false] at hfin
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hfin)
    simp only [not_not] at hy hp
    obtain ⟨hT1, hT2⟩ := hT
    have hot := hT1 _ _ a3
    obtain ⟨hPt, hPo, -, -, -⟩ := hT2 _ _ _ a6
    have hPots : P.ots = ots := Option.some.inj (a3.symm.trans hPo) |>.symm
    -- decodeOtsBody
    simp only [decodeOtsBody, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Prod.exists,
      Option.some.injEq, Prod.mk.injEq] at a4
    obtain ⟨cl, bs2', e1, C, e2, ys, b3', e3, rfl, rfl⟩ := a4
    obtain ⟨c1, -⟩ := readU32_canonical _ _ _ a1
    obtain ⟨d1, -⟩ := readU32_canonical _ _ _ a2
    obtain ⟨f1, -⟩ := readU32_canonical _ _ _ a5
    obtain ⟨g1, -⟩ := takeBytes_canonical e1
    have g2 := listToDig_some e2
    obtain ⟨h1, -⟩ := readNDig_canonical _ _ _ _ _ e3
    obtain ⟨h2, -⟩ := readNDig_canonical _ _ _ _ _ a7
    refine ⟨?_, P, ?_, ?_⟩
    · simp only [encodeSig, encodeOts, hot, List.append_assoc, g2, g1, h1, f1, h2, d1, c1]
    · simpa [hot] using a6
    · refine ⟨?_, ?_, not_le.mp hq, ?_, ?_⟩
      · simpa using hPt.symm
      · simp [hPots]
      · simpa [hPots] using hy
      · simpa using hp

theorem decodeSig_injective {n : ℕ} (T : LmsTable n) (hT : TableOk T) (bs bs' : List UInt8) (σ : LmsSig n)
    (h : decodeSig T bs = some (σ, [])) (h' : decodeSig T bs' = some (σ, [])) : bs = bs' := by
  have a := (encodeSig_of_decodeSig T hT _ _ _ h).1
  have b := (encodeSig_of_decodeSig T hT _ _ _ h').1
  simp only [List.append_nil] at a b
  rw [← a, ← b]

/-! ### lengths -/

theorem flatMap_toList_length {n : ℕ} (ds : List (Dig n)) :
    (ds.flatMap (·.toList)).length = n * ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, d.toList_length]
    ring

theorem encodePub_length {n : ℕ} (pk : LmsPub n) : (encodePub pk).length = 24 + n := by
  simp only [encodePub, u32str, List.length_append, List.length_cons, List.length_nil, pk.I.toList_length,
    pk.T1.toList_length]

/-- Raw length of an encoded signature for ARBITRARY `σ` (no `SigShape`). -/
theorem encodeSig_length_raw {n : ℕ} (σ : LmsSig n) :
    (encodeSig σ).length = 12 + n * (σ.ots.y.length + 1) + n * σ.path.length := by
  simp only [encodeSig, encodeOts, u32str, List.length_append, List.length_cons, List.length_nil,
    σ.ots.C.toList_length, flatMap_toList_length]
  ring

theorem encodeSig_length {n : ℕ} (P : LmsParams n) (σ : LmsSig n) (h : P.SigShape σ) :
    (encodeSig σ).length = P.sigLen := by
  obtain ⟨-, -, -, hy, hp⟩ := h
  rw [encodeSig_length_raw, hy, hp]
  simp only [LmsParams.sigLen, LmotsParams.sigLen]
  ring

/-! ### the master iff -/

theorem verifyBytesN_iff_decode {n : ℕ} (T : LmsTable n) (h : LmsHash n) (pk sig msg : List UInt8) :
    verifyBytesN T h pk sig msg = true ↔
      ∃ (pub : LmsPub n) (σ : LmsSig n) (P : LmsParams n),
        decodePub n pk = some (pub, []) ∧ decodeSig T sig = some (σ, []) ∧
        T.lms pub.lmsType pub.otsType = some P ∧ P.verify h pub msg σ = true := by
  unfold verifyBytesN
  cases a : decodePub n pk with
  | none => simp
  | some p =>
    obtain ⟨pub, tail⟩ := p
    by_cases ht : tail = []
    · subst ht
      cases b : decodeSig T sig with
      | none => simp
      | some s =>
        obtain ⟨σ, rest⟩ := s
        by_cases hr : rest = []
        · subst hr
          cases c : T.lms pub.lmsType pub.otsType with
          | none => simp [a, b, c]
          | some P => simp [a, b, c]
        · simp [hr]
    · simp [ht]

theorem verifyBytesN_iff {n : ℕ} (T : LmsTable n) (hT : TableOk T) (h : LmsHash n) (pk sig msg : List UInt8) :
    verifyBytesN T h pk sig msg = true ↔
      ∃ (pub : LmsPub n) (σ : LmsSig n) (P : LmsParams n),
        T.lms pub.lmsType pub.otsType = some P ∧ pk = encodePub pub ∧ sig = encodeSig σ ∧
        P.verify h pub msg σ = true := by
  rw [verifyBytesN_iff_decode]
  constructor
  · rintro ⟨pub, σ, P, h1, h2, h3, h4⟩
    refine ⟨pub, σ, P, h3, ?_, ?_, h4⟩
    · simpa using (encodePub_of_decodePub _ _ _ h1).symm
    · simpa using (encodeSig_of_decodeSig T hT _ _ _ h2).1.symm
  · rintro ⟨pub, σ, P, h1, rfl, rfl, h4⟩
    obtain ⟨e1, e2, hs⟩ := LmsParams.verify_shape P h pub msg σ h4
    obtain ⟨-, -, hl, ho, -⟩ := hT.2 _ _ _ h1
    refine ⟨pub, σ, P, ?_, ?_, h1, h4⟩
    · simpa using decodePub_encodePub pub hl ho []
    · have hP : T.lms σ.lmsType σ.ots.typecode = some P := by
        rw [hs.1, hs.2.1, ← e1, ← e2]; exact h1
      simpa using decodeSig_encodeSig T hT P σ hP hs []

end Wallet.PQ.Wire
