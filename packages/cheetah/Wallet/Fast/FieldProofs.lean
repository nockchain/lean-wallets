/-
  Wallet/Fast/FieldProofs.lean — refinement of `Wallet.Fast.Fp` (UInt64) to the Nat spec `Wallet.Cheetah.Fp`.
  For canonical inputs (`Valid`, i.e. `toNat < p`) every fast op's `toNat` equals the spec op on the `toNat`s, and the
  output is canonical.  `mul`/`reduce`/`canon` hold for all inputs.  Core Lean only (`omega`, `grind`); no Mathlib.
-/
import Wallet.Fast.Field
set_option autoImplicit false

namespace Wallet.Fast
open Wallet.Cheetah (p powBy)

theorem p_eq : p = 18446744069414584321 := rfl

@[simp] theorem toNat_b2u (b : Bool) : (b2u b).toNat = if b then 1 else 0 := by cases b <;> rfl
@[simp] theorem toNat_P : P.toNat = 18446744069414584321 := rfl
@[simp] theorem toNat_EPS : EPS.toNat = 4294967295 := rfl
@[simp] theorem toNat_W32 : W32.toNat = 4294967296 := rfl

namespace Fp

theorem toNat_canon (x : UInt64) : (canon x).toNat = x.toNat % p := by
  have hx := x.toNat_lt
  unfold canon
  by_cases h : P ≤ x
  · have h' : 18446744069414584321 ≤ x.toNat := by
      have := UInt64.le_iff_toNat_le.mp h; simpa using this
    simp only [h, decide_true, UInt64.toNat_sub, UInt64.toNat_mul, toNat_P, toNat_b2u, ite_true, p_eq]
    omega
  · have h' : x.toNat < 18446744069414584321 := by
      have := mt UInt64.le_iff_toNat_le.mpr h; simp at this; omega
    simp only [h, decide_false, UInt64.toNat_sub, UInt64.toNat_mul, toNat_P, toNat_b2u, Bool.false_eq_true,
      ite_false, p_eq]
    omega

theorem canon_lt (x : UInt64) : (canon x).toNat < p := by
  rw [toNat_canon]; exact Nat.mod_lt _ (by decide)

theorem toNat_reduce (hi lo : UInt64) : (reduce hi lo).toNat = (hi.toNat * 2 ^ 64 + lo.toNat) % p := by
  have hH := hi.toNat_lt
  have hL := lo.toNat_lt
  unfold reduce
  rw [toNat_canon]
  generalize hhh : hi / W32 = hh
  generalize hhl : hi % W32 = hl
  have e1 : hh.toNat = hi.toNat / 4294967296 := by rw [← hhh, UInt64.toNat_div, toNat_W32]
  have e2 : hl.toNat = hi.toNat % 4294967296 := by rw [← hhl, UInt64.toNat_mod, toNat_W32]
  generalize ht0 : lo - hh - EPS * b2u (decide (lo < hh)) = t0
  have e3 : (lo.toNat < hh.toNat ∧ t0.toNat = lo.toNat + 18446744073709551616 - hh.toNat - 4294967295) ∨
      (hh.toNat ≤ lo.toNat ∧ t0.toNat = lo.toNat - hh.toNat) := by
    rw [← ht0]
    simp only [UInt64.toNat_sub, UInt64.toNat_mul, toNat_b2u, toNat_EPS, UInt64.lt_iff_toNat_lt, decide_eq_true_eq,
      Nat.reducePow]
    split <;> omega
  generalize ht1 : hl * EPS = t1
  have e4 : t1.toNat = hl.toNat * 4294967295 := by
    rw [← ht1, UInt64.toNat_mul, toNat_EPS]; omega
  generalize hs : t0 + t1 = s
  have e5 : s.toNat = (t0.toNat + t1.toNat) % 18446744073709551616 := by rw [← hs, UInt64.toNat_add]
  generalize ht2 : s + EPS * b2u (decide (s < t1)) = t2
  have e6 : (s.toNat < t1.toNat ∧ t2.toNat = (s.toNat + 4294967295) % 18446744073709551616) ∨
      (t1.toNat ≤ s.toNat ∧ t2.toNat = s.toNat) := by
    rw [← ht2]
    simp only [UInt64.toNat_add, UInt64.toNat_mul, toNat_b2u, toNat_EPS, UInt64.lt_iff_toNat_lt, decide_eq_true_eq,
      Nat.reducePow]
    have := s.toNat_lt
    split <;> omega
  have := t0.toNat_lt
  have hk : ∃ K, hi.toNat * 2 ^ 64 + lo.toNat = t2.toNat + 18446744069414584321 * K := by
    rcases e3 with ⟨c3, e3⟩ | ⟨c3, e3⟩ <;> rcases e6 with ⟨c6, e6⟩ | ⟨c6, e6⟩
    · exact ⟨hh.toNat * 4294967297 + hl.toNat, by omega⟩
    · exact ⟨hh.toNat * 4294967297 + hl.toNat - 1, by omega⟩
    · exact ⟨hh.toNat * 4294967297 + hl.toNat + 1, by omega⟩
    · exact ⟨hh.toNat * 4294967297 + hl.toNat, by omega⟩
  obtain ⟨K, hK⟩ := hk
  rw [hK, p_eq, Nat.add_mul_mod_self_left]

theorem reduce_lt (hi lo : UInt64) : (reduce hi lo).toNat < p := by
  unfold reduce; exact canon_lt _

theorem toNat_mul (a b : UInt64) : (mul a b).toNat = a.toNat * b.toNat % p := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  unfold mul
  rw [toNat_reduce]
  generalize h1 : a % W32 = a0
  generalize h2 : a / W32 = a1
  generalize h3 : b % W32 = b0
  generalize h4 : b / W32 = b1
  have e1 : a0.toNat = a.toNat % 4294967296 := by rw [← h1, UInt64.toNat_mod, toNat_W32]
  have e2 : a1.toNat = a.toNat / 4294967296 := by rw [← h2, UInt64.toNat_div, toNat_W32]
  have e3 : b0.toNat = b.toNat % 4294967296 := by rw [← h3, UInt64.toNat_mod, toNat_W32]
  have e4 : b1.toNat = b.toNat / 4294967296 := by rw [← h4, UInt64.toNat_div, toNat_W32]
  have q1 : a0.toNat < 4294967296 := by omega
  have q2 : a1.toNat < 4294967296 := by omega
  have q3 : b0.toNat < 4294967296 := by omega
  have q4 : b1.toNat < 4294967296 := by omega
  have pm : ∀ x y : UInt64, x.toNat < 4294967296 → y.toNat < 4294967296 →
      (x * y).toNat = x.toNat * y.toNat ∧ x.toNat * y.toNat ≤ 4294967295 * 4294967295 := by
    intro x y hx hy
    have := Nat.mul_le_mul (Nat.le_of_lt_succ hx) (Nat.le_of_lt_succ hy)
    rw [UInt64.toNat_mul]
    exact ⟨Nat.mod_eq_of_lt (by omega), this⟩
  have key : a.toNat * b.toNat =
      a1.toNat * b1.toNat * 2 ^ 64 + (a0.toNat * b1.toNat + a1.toNat * b0.toNat) * 4294967296 + a0.toNat * b0.toNat := by
    have ea : a.toNat = a1.toNat * 4294967296 + a0.toNat := by omega
    have eb : b.toNat = b1.toNat * 4294967296 + b0.toNat := by omega
    rw [ea, eb]; grind
  obtain ⟨f1, g1⟩ := pm a0 b0 q1 q3
  obtain ⟨f2, g2⟩ := pm a0 b1 q1 q4
  obtain ⟨f3, g3⟩ := pm a1 b0 q2 q3
  obtain ⟨f4, g4⟩ := pm a1 b1 q2 q4
  generalize hll : a0 * b0 = ll at f1
  generalize hlh : a0 * b1 = lh at f2
  generalize hhl : a1 * b0 = hl at f3
  generalize hhh : a1 * b1 = hh at f4
  rw [key, ← f1, ← f2, ← f3, ← f4]
  generalize ht : hl + ll / W32 = t
  have et : t.toNat = hl.toNat + ll.toNat / 4294967296 := by
    rw [← ht, UInt64.toNat_add, UInt64.toNat_div, toNat_W32]; omega
  generalize hu : lh + t % W32 = u
  have eu : u.toNat = lh.toNat + t.toNat % 4294967296 := by
    rw [← hu, UInt64.toNat_add, UInt64.toNat_mod, toNat_W32]; omega
  have elo : (u % W32 * W32 + ll % W32).toNat = u.toNat % 4294967296 * 4294967296 + ll.toNat % 4294967296 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, toNat_W32]; omega
  have ehi : (hh + t / W32 + u / W32).toNat = hh.toNat + t.toNat / 4294967296 + u.toNat / 4294967296 := by
    simp only [UInt64.toNat_add, UInt64.toNat_div, toNat_W32]; omega
  rw [elo, ehi]
  apply congrArg (· % p)
  omega

theorem mul_lt (a b : UInt64) : (mul a b).toNat < p := by
  unfold mul; exact reduce_lt _ _

theorem toNat_add (a b : UInt64) (ha : a.toNat < p) (hb : b.toNat < p) :
    (add a b).toNat = (a.toNat + b.toNat) % p := by
  unfold add
  rw [toNat_canon]
  rw [p_eq] at ha hb ⊢
  simp only [UInt64.toNat_add, UInt64.toNat_mul, toNat_b2u, toNat_EPS, UInt64.lt_iff_toNat_lt, decide_eq_true_eq]
  split <;> omega

theorem add_lt (a b : UInt64) : (add a b).toNat < p := by
  unfold add; exact canon_lt _

theorem toNat_sub (a b : UInt64) (ha : a.toNat < p) (hb : b.toNat < p) :
    (sub a b).toNat = (a.toNat + (p - b.toNat)) % p := by
  unfold sub
  rw [p_eq] at ha hb ⊢
  simp only [UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul, toNat_b2u, toNat_P, UInt64.lt_iff_toNat_lt,
    decide_eq_true_eq]
  split <;> omega

theorem sub_lt (a b : UInt64) (ha : a.toNat < p) (hb : b.toNat < p) : (sub a b).toNat < p := by
  rw [toNat_sub a b ha hb]; exact Nat.mod_lt _ (by decide)

theorem toNat_neg (a : UInt64) (ha : a.toNat < p) : (neg a).toNat = (p - a.toNat) % p := by
  unfold neg
  rw [toNat_sub 0 a (by decide) ha]
  simp

theorem neg_lt (a : UInt64) (ha : a.toNat < p) : (neg a).toNat < p := by
  rw [toNat_neg a ha]; exact Nat.mod_lt _ (by decide)

/-! ### Refinement statements against `Wallet.Cheetah.Fp` -/

theorem add_refines (a b : UInt64) (ha : Valid a) (hb : Valid b) :
    toSpec (add a b) = Cheetah.Fp.add (toSpec a) (toSpec b) ∧ Valid (add a b) :=
  ⟨toNat_add a b ha hb, add_lt a b⟩

theorem sub_refines (a b : UInt64) (ha : Valid a) (hb : Valid b) :
    toSpec (sub a b) = Cheetah.Fp.sub (toSpec a) (toSpec b) ∧ Valid (sub a b) := by
  refine ⟨?_, sub_lt a b ha hb⟩
  simp only [toSpec, Cheetah.Fp.sub, Nat.mod_eq_of_lt hb, toNat_sub a b ha hb]

theorem neg_refines (a : UInt64) (ha : Valid a) :
    toSpec (neg a) = Cheetah.Fp.neg (toSpec a) ∧ Valid (neg a) := by
  refine ⟨?_, neg_lt a ha⟩
  simp only [toSpec, Cheetah.Fp.neg, Nat.mod_eq_of_lt ha, toNat_neg a ha]

theorem mul_refines (a b : UInt64) :
    toSpec (mul a b) = Cheetah.Fp.mul (toSpec a) (toSpec b) ∧ Valid (mul a b) :=
  ⟨toNat_mul a b, mul_lt a b⟩

theorem square_refines (a : UInt64) :
    toSpec (square a) = Cheetah.Fp.mul (toSpec a) (toSpec a) ∧ Valid (square a) :=
  mul_refines a a

/-! ### Generic transfer of `powBy` along a multiplicative map (reused for F6 and later for scalar mult). -/

theorem powBy_map {α β : Type} (f : α → β) (m : α → α → α) (m' : β → β → β) (one : α) (one' : β)
    (V : α → Prop) (hV1 : V one) (hVm : ∀ x y, V x → V y → V (m x y))
    (hm : ∀ x y, V x → V y → f (m x y) = m' (f x) (f y)) (h1 : f one = one') :
    ∀ (e : Nat) (b : α), V b → f (powBy m one b e) = powBy m' one' (f b) e ∧ V (powBy m one b e) := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro b hb
    rw [powBy.eq_def m one b e, powBy.eq_def m' one' (f b) e]
    by_cases he : e = 0
    · simp only [he, dite_true]; exact ⟨h1, hV1⟩
    · simp only [he, dite_false]
      have hlt : e / 2 < e := by omega
      obtain ⟨ih1, ih2⟩ := ih (e / 2) hlt (m b b) (hVm b b hb hb)
      rw [hm b b hb hb] at ih1
      by_cases ho : e % 2 = 1
      · simp only [ho, ite_true]
        exact ⟨by rw [hm b _ hb ih2, ih1], hVm b _ hb ih2⟩
      · simp only [ho, ite_false]
        exact ⟨ih1, ih2⟩

theorem pow_refines (a : UInt64) (e : Nat) (ha : Valid a) :
    toSpec (pow a e) = Cheetah.Fp.pow (toSpec a) e ∧ Valid (pow a e) := by
  have h := powBy_map UInt64.toNat mul Cheetah.Fp.mul 1 1 Valid (by unfold Valid; decide) (fun x y _ _ => mul_lt x y)
    (fun x y _ _ => toNat_mul x y) rfl e a ha
  refine ⟨?_, h.2⟩
  simp only [toSpec, pow, Cheetah.Fp.pow, Nat.mod_eq_of_lt (show a.toNat < p from ha)]
  exact h.1

theorem inv_refines (a : UInt64) (ha : Valid a) :
    toSpec (inv a) = Cheetah.Fp.inv (toSpec a) ∧ Valid (inv a) :=
  pow_refines a _ ha

theorem ofNat_refines (n : Nat) : toSpec (ofNat n) = n % p ∧ Valid (ofNat n) := by
  have h : n % p < p := Nat.mod_lt _ (by decide)
  have h2 : n % p < UInt64.size := Nat.lt_trans h (by decide)
  simp only [toSpec, ofNat, Valid, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' h2]
  exact ⟨trivial, h⟩

end Fp
end Wallet.Fast
