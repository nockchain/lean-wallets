/-
  Wallet.PQ.Hash.Tip5 — the Tip5 instance `tip5Hash: LmsHash 40` ("LMS-Tip5", non-standard;
  parameter sets of the wallet.

  BYTES <-> GOLDILOCKS LIMBS.  `Wallet.Tip5.hashVarlen : List Nat → List Nat` hashes limbs `< p = 2^64 - 2^32 + 1`
  (its own padding `[1, 0, ..]` makes it injective on limb lists of any length) and returns 5 limbs.
  * Input packing `pack7`: the byte string is cut into chunks of 7 bytes; a chunk is the big-endian number of its bytes,
    a final short chunk is right-padded with zero bytes to 7.  Every limb is `< 2^56 < p`.  The ONE extra limb
    `x.length` is appended, because right-padding alone loses the length (`[1]` vs `[1, 0]`).  Hence
    `pack7Len x = pack7 x ++ [x.length]` is INJECTIVE on byte lists (`pack7Len_injective`, kernel theorem), and so
    `tip5Hash.H x = digestBytes (hashVarlen (pack7Len x))` is a function of an injective encoding: two different byte
    strings reach `hashVarlen` as different limb lists (a Tip5 collision is a genuine collision of the sponge).
    [Deviation from the plain packing: the length limb is new; plain `pack7` would not be injective.]
  * Output `digestBytes`: each of the 5 limbs (each `< p < 2^64`, as `montRed` output) as 8 bytes big-endian, so the
    digest is 5 × 8 = 40 bytes.  `digestBytes` is injective on limbs `< 2^64`; the limbs are NOT uniform on `[0,2^64)`
    (they are uniform on `[0,p)`), which is the statistical-distance caveat.  `H_len` is proved from `hashVarlen_length : (hashVarlen inp).length = 5` (kernel theorem, via the permutation's
  state length `Wallet.Tip5Bridge.permute_length`).
-/
import Wallet.PQ.Hash
import Wallet.PQ.Params
import Wallet.Tip5Bridge
import Mathlib.Tactic.Ring
set_option autoImplicit false

namespace Wallet.PQ
namespace Tip5Pack

/-- Big-endian value of a byte list. -/
def beVal (l : List UInt8) : Nat := l.foldl (fun a b => a * 256 + b.toNat) 0

/-- One limb: the chunk right-padded with zero bytes to 7 bytes, read big-endian. -/
def limb7 (l : List UInt8) : Nat := beVal (l ++ List.replicate (7 - l.length) 0)

/-- Chunk the byte string by 7 bytes into limbs. -/
def pack7 (l : List UInt8) : List Nat :=
  if h : l = [] then [] else limb7 (l.take 7) :: pack7 (l.drop 7)
termination_by l.length
decreasing_by
  have : 0 < l.length := List.length_pos_iff.2 h
  simp; omega

/-- The packing used by `tip5Hash`: `pack7` plus the byte length as a last limb. -/
def pack7Len (l : List UInt8) : List Nat := pack7 l ++ [l.length]

/-- 8 bytes big-endian. -/
def be8 (x : Nat) : List UInt8 :=
  [(x / 2 ^ 56 % 256).toUInt8, (x / 2 ^ 48 % 256).toUInt8, (x / 2 ^ 40 % 256).toUInt8, (x / 2 ^ 32 % 256).toUInt8,
   (x / 2 ^ 24 % 256).toUInt8, (x / 2 ^ 16 % 256).toUInt8, (x / 2 ^ 8 % 256).toUInt8, (x % 256).toUInt8]

/-- Digest limbs to bytes (8 bytes each, big-endian). -/
def digestBytes (ls : List Nat) : List UInt8 := (ls.map be8).flatten

theorem beVal_seven (a0 a1 a2 a3 a4 a5 a6 : UInt8) :
    beVal [a0, a1, a2, a3, a4, a5, a6] =
      a0.toNat * 256 ^ 6 + a1.toNat * 256 ^ 5 + a2.toNat * 256 ^ 4 + a3.toNat * 256 ^ 3 + a4.toNat * 256 ^ 2
        + a5.toNat * 256 + a6.toNat := by
  simp only [beVal, List.foldl]; ring

theorem beVal_injective7 (a b : List UInt8) (ha : a.length = 7) (hb : b.length = 7) (h : beVal a = beVal b) :
    a = b := by
  rcases a with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, a⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at ha
  rcases b with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, b⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hb
  rw [beVal_seven, beVal_seven] at h
  have h0 := a0.toNat_lt; have h1 := a1.toNat_lt; have h2 := a2.toNat_lt; have h3 := a3.toNat_lt
  have h4 := a4.toNat_lt; have h5 := a5.toNat_lt; have h6 := a6.toNat_lt
  have g0 := b0.toNat_lt; have g1 := b1.toNat_lt; have g2 := b2.toNat_lt; have g3 := b3.toNat_lt
  have g4 := b4.toNat_lt; have g5 := b5.toNat_lt; have g6 := b6.toNat_lt
  norm_num at h0 h1 h2 h3 h4 h5 h6 g0 g1 g2 g3 g4 g5 g6 h
  have e0 : a0.toNat = b0.toNat := by omega
  have e1 : a1.toNat = b1.toNat := by omega
  have e2 : a2.toNat = b2.toNat := by omega
  have e3 : a3.toNat = b3.toNat := by omega
  have e4 : a4.toNat = b4.toNat := by omega
  have e5 : a5.toNat = b5.toNat := by omega
  have e6 : a6.toNat = b6.toNat := by omega
  simp [UInt8.toNat_inj.1 e0, UInt8.toNat_inj.1 e1, UInt8.toNat_inj.1 e2, UInt8.toNat_inj.1 e3,
    UInt8.toNat_inj.1 e4, UInt8.toNat_inj.1 e5, UInt8.toNat_inj.1 e6]

theorem limb7_injective (a b : List UInt8) (ha : a.length ≤ 7) (hl : a.length = b.length) (h : limb7 a = limb7 b) :
    a = b := by
  have hb : b.length ≤ 7 := hl ▸ ha
  have := beVal_injective7 _ _ (by simp; omega) (by simp; omega) h
  have hr : 7 - a.length = 7 - b.length := by omega
  rw [hr] at this
  exact (List.append_inj this hl).1

theorem pack7_eq_of_ne_nil (l : List UInt8) (h : l ≠ []) : pack7 l = limb7 (l.take 7) :: pack7 (l.drop 7) := by
  rw [pack7]; simp [h]

theorem pack7_injective_aux : ∀ (k : ℕ) (x y : List UInt8), x.length ≤ k → x.length = y.length →
    pack7 x = pack7 y → x = y := by
  intro k
  induction k with
  | zero =>
    intro x y hx hl _
    have : x = [] := List.length_eq_zero_iff.1 (by omega)
    have : y = [] := List.length_eq_zero_iff.1 (by omega)
    simp_all
  | succ k ih =>
    intro x y hx hl hp
    by_cases hxe : x = []
    · subst hxe; have : y = [] := List.length_eq_zero_iff.1 (by simpa using hl.symm)
      simp [this]
    · have hye : y ≠ [] := by
        intro hy; subst hy; exact hxe (List.length_eq_zero_iff.1 (by simpa using hl))
      rw [pack7_eq_of_ne_nil _ hxe, pack7_eq_of_ne_nil _ hye] at hp
      have hc := List.cons.inj hp
      have hlt : (x.take 7).length = (y.take 7).length := by simp [hl]
      have e1 := limb7_injective _ _ (by simp) hlt hc.1
      have hd : (x.drop 7).length ≤ k := by
        have : 0 < x.length := List.length_pos_iff.2 hxe
        simp; omega
      have e2 := ih _ _ hd (by simp [hl]) hc.2
      rw [← List.take_append_drop 7 x, ← List.take_append_drop 7 y, e1, e2]

theorem pack7Len_injective : Function.Injective pack7Len := by
  intro x y h
  have h' := List.append_inj' h (by simp)
  have hl : x.length = y.length := by simpa using h'.2
  exact pack7_injective_aux x.length x y le_rfl hl h'.1

/-- Fixed length of the sponge output. -/
theorem absorbFuel_length : ∀ (f : ℕ) (s l : List Nat), s.length = 16 → (Wallet.Tip5.absorbFuel f s l).length = 16 := by
  intro f
  induction f with
  | zero => intro s l hs; simpa [Wallet.Tip5.absorbFuel] using hs
  | succ f ih =>
    intro s l hs
    simp only [Wallet.Tip5.absorbFuel]
    split_ifs
    · exact hs
    · exact ih _ _ (by unfold Wallet.Tip5.absorbBlock; exact Wallet.Tip5Bridge.permute_length _)

end Tip5Pack

open Tip5Pack

/-- `hashVarlen` returns exactly 5 limbs. -/
theorem hashVarlen_length (inp : List Nat) : (Wallet.Tip5.hashVarlen inp).length = 5 := by
  unfold Wallet.Tip5.hashVarlen Wallet.Tip5.digestOf
  have key : ∀ f L, (Wallet.Tip5.absorbFuel f Wallet.Tip5.initVar L).length = 16 := fun f L =>
    absorbFuel_length f _ L (by simp [Wallet.Tip5.initVar, Wallet.Tip5.STATE])
  simp [List.length_take, key, Wallet.Tip5.DIGLEN]

theorem digestBytes_length (ls : List Nat) : (digestBytes ls).length = 8 * ls.length := by
  simp [digestBytes, be8, List.length_flatten, Function.comp_def]
  induction ls with
  | nil => simp
  | cons a t ih => simp [List.sum_cons, ih]; omega

/-- Tip5 as an `LmsHash 40` (packing in the header). -/
def tip5Hash : LmsHash 40 where
  H x := digestBytes (Wallet.Tip5.hashVarlen (pack7Len x))
  H_len x := by rw [digestBytes_length, hashVarlen_length]

/-! ### Tip5 parameter sets (n = 40; typecodes in RFC 8554 private use; the parameter sets have no external reference vectors)

RFC 8554 private use is 0xDDDDDDDD-0xFFFFFFFF in both IANA registries (the LMS-Tip5 spec).
The Tip5 codes are `0xE5000000 + ` the RFC SHA-256 code of the same shape: LMOTS_TIP5_N40_W4 = 0xE5000003,
LMS_TIP5_M40_H5 = 0xE5000005, LMS_TIP5_M40_H10 = 0xE5000006. The typecode is hashed into
`H(pk)`. -/

/-- LM-OTS over Tip5, Winternitz width `lw`; typecode `0xE5000000 + ` RFC Table 1 code (W4 ↦ 0xE5000003). -/
def lmotsTip5 (lw : ℕ) : LmotsParams 40 :=
  { typecode := 0xE5000000 + (if lw = 1 then 1 else if lw = 2 then 2 else if lw = 4 then 3 else 4), lw := lw }
/-- LMS over Tip5, height `hh`; typecode `0xE5000000 + ` RFC Table 2 code (H5 ↦ 0xE5000005, H10 ↦ 0xE5000006). -/
def lmsTip5 (hh : ℕ) (ots : LmotsParams 40) : LmsParams 40 :=
  { typecode := 0xE5000000 + (if hh = 5 then 5 else if hh = 10 then 6 else if hh = 15 then 7 else if hh = 20 then 8
      else 9), h := hh, ots := ots }

/-- First Tip5 target: height 5, `w = 16`. -/
def lmsTip5H5W4 : LmsParams 40 := lmsTip5 5 (lmotsTip5 4)
/-- Height 10, `w = 16`. -/
def lmsTip5H10W4 : LmsParams 40 := lmsTip5 10 (lmotsTip5 4)

theorem lmsTip5H5W4_valid : lmsTip5H5W4.Valid := by decide
theorem lmsTip5H10W4_valid : lmsTip5H10W4.Valid := by decide
/-- The Tip5 typecodes match the LMS-Tip5 spec. -/
theorem tip5_typecodes : (lmotsTip5 4).typecode = 0xE5000003 ∧ lmsTip5H5W4.typecode = 0xE5000005 ∧
    lmsTip5H10W4.typecode = 0xE5000006 := ⟨rfl, rfl, rfl⟩

/-- Sizes for n = 40, lw = 4 (spec, Appendix B): p = 83, ls = 4, OTS sig 3364, LMS sig 3572 (h=5) / 3772 (h=10), pk 64. -/
theorem tip5_sizes :
    (lmotsTip5 4).p = 83 ∧ (lmotsTip5 4).ls = 4 ∧ (lmotsTip5 4).sigLen = 3364 ∧ lmsTip5H5W4.sigLen = 3572 ∧
      lmsTip5H10W4.sigLen = 3772 ∧ lmsTip5H5W4.pkLen = 64 := by decide



end Wallet.PQ
