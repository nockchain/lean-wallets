/-
  Wallet.PQ.Hash.Tip5Canon — Mathlib/VCVio side of the canonical Tip5 digest

  `CDigest = Fin 5 → Fin P` (core file `NockchainTx.Tip5Canon`) gets its Fintype and sampler instances, its byte image
  `toDig : CDigest → Dig 40` (five limbs, 8 bytes big-endian each = `digestBytes`) and the proof that `tip5Hash.hd`
  factors through it, i.e. every Tip5 output is a canonical digest.

  MEMORY GUARD: nothing here evaluates `Fintype.card CDigest`, `Finset.univ` over it, or a `∀ d : CDigest`.
-/
import NockchainTx.Tip5Canon
import Wallet.PQ.Hash.Tip5
import VCVio.OracleComp.Constructions.SampleableType.Basic
import Mathlib.Data.Fintype.BigOperators
set_option autoImplicit false

namespace Wallet.PQ
namespace Tip5Canon

open NockchainTx.Tip5Canon
open Wallet.PQ.Tip5Pack

/-- The wallet's copy of the Goldilocks prime is the canonical one. -/
theorem P_bridge : Wallet.Tip5.P = NockchainTx.Tip5Canon.P := rfl

/-! ### Instances and cardinality -/

instance instNeZeroP : NeZero NockchainTx.Tip5Canon.P := ⟨Nat.pos_iff_ne_zero.1 P_pos⟩

instance instFintypeCDigest : Fintype CDigest := inferInstanceAs (Fintype (Fin 5 → Fin NockchainTx.Tip5Canon.P))

/-- Per-limb uniform sampler (`instSampleableTypeFinFunc` over `Fin P`), never the `FinEnum` one. -/
instance instSampleableCDigest : SampleableType CDigest :=
  @instSampleableTypeFinFunc 5 (Fin NockchainTx.Tip5Canon.P) inferInstance

/-- Symbolic cardinality. -/
theorem card_cdigest : Fintype.card CDigest = NockchainTx.Tip5Canon.P ^ 5 := by
  have h := Fintype.card_fun (α := Fin 5) (β := Fin NockchainTx.Tip5Canon.P)
  simp only [Fintype.card_fin] at h
  exact h

/-! ### Bytes -/

theorem be8_length (x : Nat) : (be8 x).length = 8 := rfl

theorem toNat_toUInt8 (n : Nat) : n.toUInt8.toNat = n % 256 := by
  simp

theorem be8_injective {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : be8 x = be8 y) : x = y := by
  unfold be8 at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e0 := congrArg UInt8.toNat h0
  have e1 := congrArg UInt8.toNat h1
  have e2 := congrArg UInt8.toNat h2
  have e3 := congrArg UInt8.toNat h3
  have e4 := congrArg UInt8.toNat h4
  have e5 := congrArg UInt8.toNat h5
  have e6 := congrArg UInt8.toNat h6
  have e7 := congrArg UInt8.toNat h7
  simp only [toNat_toUInt8] at e0 e1 e2 e3 e4 e5 e6 e7
  have hx' : x < 18446744073709551616 := by norm_num at hx; exact hx
  have hy' : y < 18446744073709551616 := by norm_num at hy; exact hy
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7
  omega

theorem digestBytes_injective : ∀ (a b : List Nat), (∀ x ∈ a, x < 2 ^ 64) → (∀ x ∈ b, x < 2 ^ 64) →
    a.length = b.length → digestBytes a = digestBytes b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: a, y :: b, ha, hb, hl, h => by
    simp only [digestBytes, List.map_cons, List.flatten_cons] at h
    have h2 := List.append_inj h (by simp [be8_length])
    have hxy := be8_injective (ha x (by simp)) (hb y (by simp)) h2.1
    have := digestBytes_injective a b (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz]))
      (by simpa using hl) h2.2
    rw [hxy, this]

theorem lt_two64_of_lt_P {x : Nat} (h : x < NockchainTx.Tip5Canon.P) : x < 2 ^ 64 := by
  have : NockchainTx.Tip5Canon.P ≤ 2 ^ 64 := by rw [P_eq]; omega
  omega

/-- The 40-byte image of a canonical digest. -/
def toDig (d : CDigest) : Dig 40 :=
  ⟨digestBytes (toList d), by rw [digestBytes_length, toList_length]⟩

theorem toDig_toList (d : CDigest) : (toDig d).toList = digestBytes (toList d) := rfl

theorem toDig_injective : Function.Injective toDig := by
  intro a b h
  have h1 : digestBytes (toList a) = digestBytes (toList b) := congrArg Subtype.val h
  exact toList_injective (digestBytes_injective _ _
    (fun x hx => lt_two64_of_lt_P (toList_lt a x hx)) (fun x hx => lt_two64_of_lt_P (toList_lt b x hx))
    (by rw [toList_length, toList_length]) h1)

/-! ### Decoding 40 bytes -/

theorem beVal_eight (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    beVal [a0, a1, a2, a3, a4, a5, a6, a7] =
      a0.toNat * 256 ^ 7 + a1.toNat * 256 ^ 6 + a2.toNat * 256 ^ 5 + a3.toNat * 256 ^ 4 + a4.toNat * 256 ^ 3
        + a5.toNat * 256 ^ 2 + a6.toNat * 256 + a7.toNat := by
  simp only [beVal, List.foldl]; ring

/-- Read the bytes as big-endian 8-byte words (a trailing partial word is dropped). -/
def chunks8 : List UInt8 → List Nat
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r => beVal [b0, b1, b2, b3, b4, b5, b6, b7] :: chunks8 r
  | _ => []

theorem beVal_be8 {x : Nat} (hx : x < 2 ^ 64) : beVal (be8 x) = x := by
  unfold be8
  rw [beVal_eight]
  simp only [toNat_toUInt8]
  have hx' : x < 18446744073709551616 := by norm_num at hx; exact hx
  norm_num
  omega

theorem chunks8_append_be8 (x : Nat) (r : List UInt8) : chunks8 (be8 x ++ r) = beVal (be8 x) :: chunks8 r := rfl

theorem chunks8_digestBytes : ∀ l : List Nat, (∀ x ∈ l, x < 2 ^ 64) → chunks8 (digestBytes l) = l
  | [], _ => rfl
  | x :: l, h => by
    have e : digestBytes (x :: l) = be8 x ++ digestBytes l := by simp [digestBytes]
    rw [e, chunks8_append_be8, beVal_be8 (h x (by simp)),
      chunks8_digestBytes l (fun z hz => h z (by simp [hz]))]

theorem be8_beVal (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    be8 (beVal [b0, b1, b2, b3, b4, b5, b6, b7]) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [beVal_eight]
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  unfold be8
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toNat_inj.1; rw [toNat_toUInt8]; norm_num; omega)

theorem digestBytes_chunks8 : ∀ (n : Nat) (l : List UInt8), l.length = 8 * n → digestBytes (chunks8 l) = l
  | 0, l, h => by
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; rfl
  | n + 1, l, h => by
    match l, h with
    | [], h => simp only [List.length_nil] at h; omega
    | [_], h => simp only [List.length_cons, List.length_nil] at h; omega
    | [_, _], h => simp only [List.length_cons, List.length_nil] at h; omega
    | [_, _, _], h => simp only [List.length_cons, List.length_nil] at h; omega
    | [_, _, _, _], h => simp only [List.length_cons, List.length_nil] at h; omega
    | [_, _, _, _, _], h => simp only [List.length_cons, List.length_nil] at h; omega
    | [_, _, _, _, _, _], h => simp only [List.length_cons, List.length_nil] at h; omega
    | [_, _, _, _, _, _, _], h => simp only [List.length_cons, List.length_nil] at h; omega
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r, h =>
        have ih := digestBytes_chunks8 n r (by simp at h; omega)
        have e : chunks8 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r) =
            beVal [b0, b1, b2, b3, b4, b5, b6, b7] :: chunks8 r := rfl
        rw [e]
        have e2 : digestBytes (beVal [b0, b1, b2, b3, b4, b5, b6, b7] :: chunks8 r) =
            be8 (beVal [b0, b1, b2, b3, b4, b5, b6, b7]) ++ digestBytes (chunks8 r) := by simp [digestBytes]
        rw [e2, ih, be8_beVal]
        rfl

/-- Decode 40 bytes as five big-endian words, checked canonical. -/
def ofDig? (b : Dig 40) : Option CDigest := ofList? (chunks8 b.toList)

theorem ofDig?_toDig (d : CDigest) : ofDig? (toDig d) = some d := by
  unfold ofDig?
  rw [toDig_toList, chunks8_digestBytes _ (fun x hx => lt_two64_of_lt_P (toList_lt d x hx))]
  exact ofList?_toList d

theorem toDig_of_ofDig? {b : Dig 40} {d : CDigest} (h : ofDig? b = some d) : toDig d = b := by
  have h1 := toList_of_ofList? h
  apply Subtype.ext
  show digestBytes (toList d) = b.toList
  rw [h1]
  exact digestBytes_chunks8 5 b.toList (by rw [List.Vector.toList_length])

/-! ### Tip5 outputs are canonical -/

theorem montRed_lt (a : Nat) : Wallet.Tip5.montRed a < NockchainTx.Tip5Canon.P := by
  unfold Wallet.Tip5.montRed
  exact Nat.mod_lt _ P_pos

theorem digestOf_canon (s : List Nat) (hs : 5 ≤ s.length) :
    (ofList? (Wallet.Tip5.digestOf s)).isSome = true :=
  ofList?_map_take s Wallet.Tip5.montRed montRed_lt hs

/-! ### `tip5Hash.hd` factors through `toDig` -/

theorem hashVarlen_canon (inp : List Nat) : (ofList? (Wallet.Tip5.hashVarlen inp)).isSome = true := by
  rw [ofList?_isSome_iff]
  refine ⟨hashVarlen_length inp, ?_⟩
  intro x hx
  unfold Wallet.Tip5.hashVarlen Wallet.Tip5.digestOf at hx
  simp only [List.mem_map] at hx
  obtain ⟨a, _, rfl⟩ := hx
  exact montRed_lt a

/-- The canonical digest of a byte string. -/
def tip5S (x : List UInt8) : CDigest := ofListMod (Wallet.Tip5.hashVarlen (pack7Len x))

theorem toList_tip5S (x : List UInt8) : toList (tip5S x) = Wallet.Tip5.hashVarlen (pack7Len x) := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hashVarlen_canon (pack7Len x))
  unfold tip5S
  rw [ofListMod_eq hd]
  exact toList_of_ofList? hd

theorem tip5_hd_eq (x : List UInt8) : tip5Hash.hd x = toDig (tip5S x) := by
  apply Subtype.ext
  show tip5Hash.H x = digestBytes (toList (tip5S x))
  rw [toList_tip5S]
  rfl

/-! ### The range of `toDig` is the canonical byte set -/

/-- A 40-byte string is canonical if its five big-endian words are all `< P`. -/
def canonical (b : Dig 40) : Prop := (ofDig? b).isSome = true

theorem range_toDig : Set.range toDig = {b | canonical b} := by
  ext b
  constructor
  · rintro ⟨d, rfl⟩
    show (ofDig? (toDig d)).isSome = true
    rw [ofDig?_toDig]; rfl
  · intro hb
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 hb
    exact ⟨d, toDig_of_ofDig? hd⟩

theorem tip5_hd_canonical (x : List UInt8) : canonical (tip5Hash.hd x) := by
  rw [tip5_hd_eq]
  show (ofDig? (toDig (tip5S x))).isSome = true
  rw [ofDig?_toDig]; rfl

end Tip5Canon
end Wallet.PQ
