import Wallet.CT.F6
set_option autoImplicit false
namespace Wallet.CT
open Wallet.Fast (b2u)

private theorem top_lt (x : UInt64) : x.toNat / 2 ^ 63 < 2 := by have := x.toNat_lt; omega

private theorem shr63 (x : UInt64) : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

private theorem or_top (x y : UInt64) :
    (x ||| y).toNat / 2 ^ 63 = (x.toNat / 2 ^ 63) ||| (y.toNat / 2 ^ 63) := by
  rw [UInt64.toNat_or, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_or_distrib]

private theorem and_top (x y : UInt64) :
    (x &&& y).toNat / 2 ^ 63 = (x.toNat / 2 ^ 63) &&& (y.toNat / 2 ^ 63) := by
  rw [UInt64.toNat_and, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib]

private theorem xor_top (x y : UInt64) :
    (x ^^^ y).toNat / 2 ^ 63 = (x.toNat / 2 ^ 63) ^^^ (y.toNat / 2 ^ 63) := by
  rw [UInt64.toNat_xor, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_xor_distrib]

private theorem not_top (x : UInt64) : (~~~x).toNat / 2 ^ 63 = 1 - x.toNat / 2 ^ 63 := by
  rw [UInt64.toNat_not]; have := x.toNat_lt; have e : UInt64.size = 2 ^ 64 := rfl; omega

theorem ltBit_eq (a b : UInt64) : ltBit a b = b2u (a < b) := by
  apply UInt64.toNat_inj.mp
  unfold ltBit
  rw [shr63, or_top, and_top, and_top, not_top, not_top, xor_top]
  have hs : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := by simp [UInt64.toNat_sub]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hx := top_lt a
  have hy := top_lt b
  have hz := top_lt (a - b)
  have hlt : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  by_cases h : a < b
  · have h' := hlt.mp h
    simp only [b2u, h, decide_true, ite_true]
    show _ = (1 : UInt64).toNat
    simp only [UInt64.toNat_one]
    rcases (by omega : a.toNat / 2 ^ 63 = 0 ∨ a.toNat / 2 ^ 63 = 1) with h1 | h1 <;>
    rcases (by omega : b.toNat / 2 ^ 63 = 0 ∨ b.toNat / 2 ^ 63 = 1) with h2 | h2 <;>
    rcases (by omega : (a - b).toNat / 2 ^ 63 = 0 ∨ (a - b).toNat / 2 ^ 63 = 1) with h3 | h3 <;>
    simp only [h1, h2, h3] <;> first | decide | omega
  · have h' : ¬ a.toNat < b.toNat := fun x => h (hlt.mpr x)
    simp only [b2u, h, decide_false]
    show _ = (0 : UInt64).toNat
    simp only [UInt64.toNat_zero]
    rcases (by omega : a.toNat / 2 ^ 63 = 0 ∨ a.toNat / 2 ^ 63 = 1) with h1 | h1 <;>
    rcases (by omega : b.toNat / 2 ^ 63 = 0 ∨ b.toNat / 2 ^ 63 = 1) with h2 | h2 <;>
    rcases (by omega : (a - b).toNat / 2 ^ 63 = 0 ∨ (a - b).toNat / 2 ^ 63 = 1) with h3 | h3 <;>
    simp only [h1, h2, h3] <;> first | decide | omega

theorem isZeroBit_eq (x : UInt64) : isZeroBit x = b2u (x == 0) := by
  apply UInt64.toNat_inj.mp
  unfold isZeroBit
  rw [shr63, not_top, or_top]
  have hx := top_lt x
  have hn := top_lt (0 - x)
  have hs : (0 - x).toNat = (2 ^ 64 - x.toNat + 0) % 2 ^ 64 := by simp [UInt64.toNat_sub]
  have ha := x.toNat_lt
  by_cases h : x = 0
  · subst h
    simp [b2u]
  · have hpos : 0 < x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
      · exact absurd (UInt64.toNat_inj.mp (by simpa using h0)) h
      · exact h0
    have hb : (x == 0) = false := by simpa using h
    simp only [hb, b2u]
    show _ = (0 : UInt64).toNat
    simp only [UInt64.toNat_zero, Bool.false_eq_true, ite_false]
    rcases (by omega : x.toNat / 2 ^ 63 = 0 ∨ x.toNat / 2 ^ 63 = 1) with h1 | h1 <;>
    rcases (by omega : (0 - x).toNat / 2 ^ 63 = 0 ∨ (0 - x).toNat / 2 ^ 63 = 1) with h2 | h2 <;>
    simp only [h1, h2] <;> first | decide | omega

theorem leBit_eq (a b : UInt64) : leBit a b = b2u (a ≤ b) := by
  unfold leBit
  rw [ltBit_eq]
  by_cases h : b < a
  · have : ¬ a ≤ b := fun h2 => absurd h (UInt64.not_lt.mpr h2)
    simp [b2u, h, this]
  · have : a ≤ b := UInt64.not_lt.mp h
    simp [b2u, h, this]

theorem sel_one (a b : UInt64) : sel (mask 1) a b = a := by
  have : mask 1 = ~~~(0 : UInt64) := by decide
  rw [sel, this]; simp

theorem sel_zero (a b : UInt64) : sel (mask 0) a b = b := by
  have : mask 0 = (0 : UInt64) := by decide
  rw [sel, this]; simp

namespace Fp
open Wallet.Fast (P EPS W32)

theorem canon_eq (x : UInt64) : CT.Fp.canon x = Wallet.Fast.Fp.canon x := by
  unfold CT.Fp.canon Wallet.Fast.Fp.canon; rw [leBit_eq]

theorem canon_fun : CT.Fp.canon = Wallet.Fast.Fp.canon := funext canon_eq

theorem add_eq (a b : UInt64) : CT.Fp.add a b = Wallet.Fast.Fp.add a b := by
  unfold CT.Fp.add Wallet.Fast.Fp.add; simp only [ltBit_eq, canon_eq]

theorem sub_eq (a b : UInt64) : CT.Fp.sub a b = Wallet.Fast.Fp.sub a b := by
  unfold CT.Fp.sub Wallet.Fast.Fp.sub; simp only [ltBit_eq]

theorem neg_eq (a : UInt64) : CT.Fp.neg a = Wallet.Fast.Fp.neg a := by
  unfold CT.Fp.neg Wallet.Fast.Fp.neg; rw [sub_eq]

theorem shr32_eq (x : UInt64) : x >>> 32 = x / W32 := by
  apply UInt64.toNat_inj.mp
  have : W32.toNat = 4294967296 := by decide
  rw [UInt64.toNat_shiftRight, UInt64.toNat_div, this, Nat.shiftRight_eq_div_pow]; rfl

theorem and32_eq (x : UInt64) : x &&& 0xffffffff = x % W32 := by
  apply UInt64.toNat_inj.mp
  have : W32.toNat = 4294967296 := by decide
  rw [UInt64.toNat_and, UInt64.toNat_mod, this]
  have h : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := by decide
  rw [h, Nat.and_two_pow_sub_one_eq_mod]

theorem shl32_eq (x : UInt64) : x <<< 32 = x * W32 := by
  apply UInt64.toNat_inj.mp
  have : W32.toNat = 4294967296 := by decide
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_mul, this, Nat.shiftLeft_eq]; simp

theorem reduce_eq (hi lo : UInt64) : CT.Fp.reduce hi lo = Wallet.Fast.Fp.reduce hi lo := by
  unfold CT.Fp.reduce Wallet.Fast.Fp.reduce; simp only [ltBit_eq, canon_eq, shr32_eq, and32_eq]

theorem mul_eq (a b : UInt64) : CT.Fp.mul a b = Wallet.Fast.Fp.mul a b := by
  unfold CT.Fp.mul Wallet.Fast.Fp.mul; simp only [reduce_eq, shr32_eq, and32_eq, shl32_eq]

theorem square_eq (a : UInt64) : CT.Fp.square a = Wallet.Fast.Fp.square a := by
  unfold CT.Fp.square Wallet.Fast.Fp.square; rw [mul_eq]

theorem add_fun : CT.Fp.add = Wallet.Fast.Fp.add := funext fun a => funext fun b => add_eq a b
theorem mul_fun : CT.Fp.mul = Wallet.Fast.Fp.mul := funext fun a => funext fun b => mul_eq a b
theorem sub_fun : CT.Fp.sub = Wallet.Fast.Fp.sub := funext fun a => funext fun b => sub_eq a b
theorem neg_fun : CT.Fp.neg = Wallet.Fast.Fp.neg := funext neg_eq

end Fp

namespace F6

theorem add_eq (f g : Wallet.Fast.F6) : CT.F6.add f g = Wallet.Fast.F6.add f g := by
  unfold CT.F6.add Wallet.Fast.F6.add; simp only [Fp.add_fun]

theorem sub_eq (f g : Wallet.Fast.F6) : CT.F6.sub f g = Wallet.Fast.F6.sub f g := by
  unfold CT.F6.sub Wallet.Fast.F6.sub; simp only [Fp.sub_fun]

theorem neg_eq (f : Wallet.Fast.F6) : CT.F6.neg f = Wallet.Fast.F6.neg f := by
  unfold CT.F6.neg Wallet.Fast.F6.neg; simp only [Fp.neg_fun]

theorem mul_eq (f g : Wallet.Fast.F6) : CT.F6.mul f g = Wallet.Fast.F6.mul f g := by
  unfold CT.F6.mul Wallet.Fast.F6.mul CT.F6.mul7 Wallet.Fast.F6.mul7; simp only [Fp.add_fun, Fp.mul_fun]

theorem square_eq (f : Wallet.Fast.F6) : CT.F6.square f = Wallet.Fast.F6.square f := by
  unfold CT.F6.square Wallet.Fast.F6.square CT.F6.mul7 Wallet.Fast.F6.mul7; simp only [Fp.add_fun, Fp.mul_fun]

theorem eqBit_eq (f g : Wallet.Fast.F6) : CT.F6.eqBit f g = b2u (Wallet.Fast.F6.beq f g) := by
  unfold CT.F6.eqBit
  rw [isZeroBit_eq]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Wallet.Fast.F6.beq, Bool.and_eq_true, beq_iff_eq]
  have hx : ∀ x y : UInt64, x ^^^ y = 0 ↔ x = y := fun x y => by
    constructor
    · intro h
      have := congrArg (· ^^^ y) h
      simpa [UInt64.xor_assoc] using this
    · intro h; subst h; simp
  have ho : ∀ x y : UInt64, x ||| y = 0 ↔ x = 0 ∧ y = 0 := fun x y => by
    constructor
    · intro h
      have := congrArg UInt64.toNat h
      rw [UInt64.toNat_or] at this
      simp only [UInt64.toNat_zero, Nat.or_eq_zero_iff] at this
      exact ⟨UInt64.toNat_inj.mp (by simpa using this.1), UInt64.toNat_inj.mp (by simpa using this.2)⟩
    · rintro ⟨rfl, rfl⟩; simp
  simp only [ho, hx]

theorem sel_one (f g : Wallet.Fast.F6) : CT.F6.sel (mask 1) f g = f := by
  unfold CT.F6.sel; simp only [CT.sel_one]

theorem sel_zero (f g : Wallet.Fast.F6) : CT.F6.sel (mask 0) f g = g := by
  unfold CT.F6.sel; simp only [CT.sel_zero]

end F6
end Wallet.CT
