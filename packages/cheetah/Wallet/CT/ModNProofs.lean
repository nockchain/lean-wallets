import Wallet.CT.ModN
import Wallet.CT.Proofs
import Wallet.Cheetah.SchnorrV2
set_option autoImplicit false

namespace Wallet.CT
namespace ModN
open Wallet.Fast (b2u)

theorem b2u_toNat (b : Bool) : (b2u b).toNat = if b then 1 else 0 := by
  cases b <;> simp [b2u]

theorem bit_cases (c : UInt64) (h : c.toNat ≤ 1) : c = 0 ∨ c = 1 := by
  rcases (by omega : c.toNat = 0 ∨ c.toNat = 1) with h0 | h0
  · left; exact UInt64.toNat_inj.mp (by simpa using h0)
  · right; exact UInt64.toNat_inj.mp (by simpa using h0)

theorem adc_spec (a b c : UInt64) (hc : c.toNat ≤ 1) :
    (adc a b c).1.toNat + 2 ^ 64 * (adc a b c).2.toNat = a.toNat + b.toNat + c.toNat ∧
    (adc a b c).2.toNat ≤ 1 := by
  have e1 : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  have e2 : (a + b + c).toNat = ((a + b).toNat + c.toNat) % 2 ^ 64 := UInt64.toNat_add _ c
  have hP : (a + b < a) ↔ (a + b).toNat < a.toNat := UInt64.lt_iff_toNat_lt
  have hQ : (a + b + c < a + b) ↔ (a + b + c).toNat < (a + b).toNat := UInt64.lt_iff_toNat_lt
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hcc := c.toNat_lt
  have hor : ∀ x y : Bool, b2u x ||| b2u y = b2u (x || y) := by
    intro x y; cases x <;> cases y <;> decide
  have : (adc a b c) = (a + b + c, ltBit (a + b) a ||| ltBit (a + b + c) (a + b)) := rfl
  rw [this]
  simp only []
  rw [ltBit_eq, ltBit_eq, hor, b2u_toNat]
  by_cases h1 : a + b < a <;> by_cases h2 : a + b + c < a + b <;> simp [h1, h2] <;> (simp only [hP, hQ] at h1 h2; omega)

theorem sbb_spec (a b c : UInt64) (hc : c.toNat ≤ 1) :
    (sbb a b c).1.toNat + b.toNat + c.toNat = a.toNat + 2 ^ 64 * (sbb a b c).2.toNat ∧
    (sbb a b c).2.toNat ≤ 1 := by
  have e1 : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := by simp [UInt64.toNat_sub]
  have e2 : (a - b - c).toNat = (2 ^ 64 - c.toNat + (a - b).toNat) % 2 ^ 64 := by simp [UInt64.toNat_sub]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hcc := c.toNat_lt
  have e1' : (a - b).toNat + b.toNat = a.toNat ∨ (a - b).toNat + b.toNat = a.toNat + 2 ^ 64 := by omega
  have e2' : (a - b - c).toNat + c.toNat = (a - b).toNat ∨ (a - b - c).toNat + c.toNat = (a - b).toNat + 2 ^ 64 := by
    have := (a - b).toNat_lt
    omega
  clear e1 e2
  have h3 := (a - b).toNat_lt
  have h4 := (a - b - c).toNat_lt
  have hP : (a < b) ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt
  have hQ : (a - b < c) ↔ (a - b).toNat < c.toNat := UInt64.lt_iff_toNat_lt
  have hor : ∀ x y : Bool, b2u x ||| b2u y = b2u (x || y) := by
    intro x y; cases x <;> cases y <;> decide
  have : (sbb a b c) = (a - b - c, ltBit a b ||| ltBit (a - b) c) := rfl
  rw [this]
  simp only []
  rw [ltBit_eq, ltBit_eq, hor, b2u_toNat]
  by_cases h1 : a < b <;> by_cases h2 : a - b < c <;> simp [h1, h2] <;> (simp only [hP, hQ] at h1 h2; omega)


theorem Scalar_toNat_lt (k : Scalar) : k.toNat < 2 ^ 256 := by
  have := k.l0.toNat_lt; have := k.l1.toNat_lt; have := k.l2.toNat_lt; have := k.l3.toNat_lt
  unfold Scalar.toNat; omega

theorem add4_spec (a b : Scalar) :
    (add4 a b).1.toNat + 2 ^ 256 * (add4 a b).2.toNat = a.toNat + b.toNat ∧ (add4 a b).2.toNat ≤ 1 := by
  obtain ⟨h0, c0⟩ := adc_spec a.l0 b.l0 0 (by simp)
  obtain ⟨h1, c1⟩ := adc_spec a.l1 b.l1 (adc a.l0 b.l0 0).2 c0
  obtain ⟨h2, c2⟩ := adc_spec a.l2 b.l2 (adc a.l1 b.l1 (adc a.l0 b.l0 0).2).2 c1
  obtain ⟨h3, c3⟩ := adc_spec a.l3 b.l3 (adc a.l2 b.l2 (adc a.l1 b.l1 (adc a.l0 b.l0 0).2).2).2 c2
  simp only [add4, Scalar.toNat, UInt64.toNat_zero] at *
  refine ⟨?_, c3⟩
  omega

theorem sub4_spec (a b : Scalar) :
    (sub4 a b).1.toNat + b.toNat = a.toNat + 2 ^ 256 * (sub4 a b).2.toNat ∧ (sub4 a b).2.toNat ≤ 1 := by
  obtain ⟨h0, c0⟩ := sbb_spec a.l0 b.l0 0 (by simp)
  obtain ⟨h1, c1⟩ := sbb_spec a.l1 b.l1 (sbb a.l0 b.l0 0).2 c0
  obtain ⟨h2, c2⟩ := sbb_spec a.l2 b.l2 (sbb a.l1 b.l1 (sbb a.l0 b.l0 0).2).2 c1
  obtain ⟨h3, c3⟩ := sbb_spec a.l3 b.l3 (sbb a.l2 b.l2 (sbb a.l1 b.l1 (sbb a.l0 b.l0 0).2).2).2 c2
  simp only [sub4, Scalar.toNat, UInt64.toNat_zero] at *
  refine ⟨?_, c3⟩
  omega

theorem lt4_eq (a b : Scalar) : lt4 a b = b2u (decide (a.toNat < b.toNat)) := by
  obtain ⟨h, hb⟩ := sub4_spec a b
  have := Scalar_toNat_lt (sub4 a b).1
  have := Scalar_toNat_lt a
  have := Scalar_toNat_lt b
  unfold lt4
  rcases bit_cases _ hb with h0 | h0
  · rw [h0]
    have : ¬ a.toNat < b.toNat := by rw [h0] at h; simp at h; omega
    simp [b2u, this]
  · rw [h0]
    have : a.toNat < b.toNat := by rw [h0] at h; simp at h; omega
    simp [b2u, this]

theorem nS_toNat : nS.toNat = Wallet.Cheetah.Curve.n := by
  unfold nS Scalar.toNat Wallet.Cheetah.Curve.n; decide

theorem n_bounds : 2 * Wallet.Cheetah.Curve.n < 2 ^ 256 ∧ 0 < Wallet.Cheetah.Curve.n := by
  unfold Wallet.Cheetah.Curve.n; constructor <;> decide

theorem selS_one (a b : Scalar) : selS (mask 1) a b = a := by
  cases a; simp [selS, sel_one]

theorem selS_zero (a b : Scalar) : selS (mask 0) a b = b := by
  cases b; simp [selS, sel_zero]

theorem ite_mod (x N : Nat) (h : x < 2 * N) : (if x < N then x else x - N) = x % N := by
  split
  · exact (Nat.mod_eq_of_lt ‹_›).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem condSubN_spec (r : Scalar) :
    (condSubN r).toNat = if r.toNat < Wallet.Cheetah.Curve.n then r.toNat else r.toNat - Wallet.Cheetah.Curve.n := by
  obtain ⟨h, hb⟩ := sub4_spec r nS
  have := Scalar_toNat_lt (sub4 r nS).1
  have := Scalar_toNat_lt r
  rw [nS_toNat] at h
  show (selS (mask (sub4 r nS).2) r (sub4 r nS).1).toNat = _
  rcases bit_cases _ hb with h0 | h0
  · rw [h0, selS_zero]
    rw [h0] at h; simp at h
    split <;> omega
  · rw [h0, selS_one]
    rw [h0] at h; simp at h
    split <;> omega

theorem addMod_spec (a b : Scalar) (ha : a.toNat < Wallet.Cheetah.Curve.n) (hb : b.toNat < Wallet.Cheetah.Curve.n) :
    (addMod a b).toNat = (a.toNat + b.toNat) % Wallet.Cheetah.Curve.n := by
  obtain ⟨h, hc⟩ := add4_spec a b
  obtain ⟨hn2, hn0⟩ := n_bounds
  have hlt := Scalar_toNat_lt (add4 a b).1
  have hc0 : (add4 a b).2.toNat = 0 := by omega
  unfold addMod
  rw [condSubN_spec, ← ite_mod _ _ (by omega)]
  have : (add4 a b).1.toNat = a.toNat + b.toNat := by omega
  rw [this]

theorem addMod_lt (a b : Scalar) (ha : a.toNat < Wallet.Cheetah.Curve.n) (hb : b.toNat < Wallet.Cheetah.Curve.n) :
    (addMod a b).toNat < Wallet.Cheetah.Curve.n := by
  rw [addMod_spec a b ha hb]; exact Nat.mod_lt _ n_bounds.2


open Wallet.Cheetah.Curve (n)

theorem n_gt_word : 2 ^ 64 < n := by unfold Wallet.Cheetah.Curve.n; decide

theorem mulBits_fold (x : Scalar) (hx : x.toNat < n) (bits : List Bool) :
    ∀ (h : Scalar) (A : Nat), h.toNat = A * x.toNat % n →
      (bits.foldl (fun h b => let d := addMod h h; if b then addMod d x else d) h).toNat =
        (bits.foldl (fun a b => 2 * a + b.toNat) A) * x.toNat % n := by
  induction bits with
  | nil => intro h A hh; simpa using hh
  | cons b bs ih =>
    intro h A hh
    simp only [List.foldl_cons]
    have hl : h.toNat < n := by rw [hh]; exact Nat.mod_lt _ n_bounds.2
    have hd := addMod_spec h h hl hl
    have hdl := addMod_lt h h hl hl
    apply ih
    cases b
    · simp only [Bool.toNat_false, Nat.add_zero]
      show (addMod h h).toNat = _
      rw [hd, hh, ← Nat.add_mod, Nat.mul_assoc, Nat.two_mul]
    · simp only [Bool.toNat_true, ite_true]
      rw [addMod_spec _ x hdl hx, hd, hh, Nat.mod_add_mod]
      have e : (2 * A + 1) * x.toNat = A * x.toNat + A * x.toNat + x.toNat := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.two_mul]
      rw [e]
      simp [Nat.add_mod]


theorem mulBits_spec (x : Scalar) (hx : x.toNat < n) (bits : List Bool) :
    (mulBits x bits).toNat = (bits.foldl (fun a b => 2 * a + b.toNat) 0) * x.toNat % n := by
  unfold mulBits
  exact mulBits_fold x hx bits Scalar.zero 0 (by simp [Scalar.zero, Scalar.toNat])

theorem pBits_val : pBits.foldl (fun a b => 2 * a + b.toNat) 0 = Wallet.Cheetah.p := by
  unfold pBits Wallet.Cheetah.p; decide

theorem mulP_spec (x : Scalar) (hx : x.toNat < n) : (mulP x).toNat = Wallet.Cheetah.p * x.toNat % n := by
  unfold mulP; rw [mulBits_spec x hx, pBits_val]

theorem msbBits_val : ∀ c : Nat, (msbBits c).foldl (fun a b => 2 * a + b.toNat) 0 = c := by
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih =>
    rw [msbBits]
    by_cases h : c = 0
    · simp [h]
    · simp only [h, ite_false, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (c / 2) (by omega)]
      rcases hb : (c % 2 == 1) with _ | _
      · have : ¬ c % 2 = 1 := by simpa using hb
        simp only [Bool.toNat_false]; omega
      · have : c % 2 = 1 := by simpa using hb
        simp only [Bool.toNat_true]; omega

theorem horner_fold (ws : List UInt64) :
    ∀ (r : Scalar) (A : Nat), r.toNat = A % n →
      (ws.foldl (fun r w => addMod (mulP r) (ofWord w)) r).toNat =
        (ws.foldl (fun a w => Wallet.Cheetah.p * a + w.toNat) A) % n := by
  induction ws with
  | nil => intro r A h; simpa using h
  | cons w ws ih =>
    intro r A h
    simp only [List.foldl_cons]
    have hl : r.toNat < n := by rw [h]; exact Nat.mod_lt _ n_bounds.2
    have hm := mulP_spec r hl
    have hml : (mulP r).toNat < n := by rw [hm]; exact Nat.mod_lt _ n_bounds.2
    have hw : (ofWord w).toNat < n := by
      have := w.toNat_lt
      have := n_gt_word
      simp only [ofWord, Scalar.toNat, UInt64.toNat_zero]; omega
    apply ih
    rw [addMod_spec _ _ hml hw, hm, h]
    simp only [ofWord, Scalar.toNat, UInt64.toNat_zero]
    simp [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

theorem hornerP_spec (ws : List UInt64) :
    (hornerP ws).toNat = (ws.foldl (fun a w => Wallet.Cheetah.p * a + w.toNat) 0) % n := by
  unfold hornerP
  exact horner_fold ws Scalar.zero 0 (by simp [Scalar.zero, Scalar.toNat])

theorem getD_map_toNat (d : List UInt64) (i : Nat) :
    (d.map UInt64.toNat).getD i 0 = (d.getD i 0).toNat := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases d[i]? <;> simp

open Wallet.Cheetah.Schnorr Wallet.Cheetah.SchnorrV2 in
theorem ctTrunc_eq (d : List UInt64) :
    (ctTrunc d).toNat = truncGOrder (d.map UInt64.toNat) := by
  unfold ctTrunc truncGOrder
  rw [hornerP_spec]
  simp only [getD_map_toNat, List.foldl_cons, List.foldl_nil]
  congr 1
  generalize Wallet.Cheetah.p = P
  have e2 : P ^ 2 = P * P := Nat.pow_two P
  have e3 : P ^ 3 = P * P * P := by rw [Nat.pow_succ, Nat.pow_two]
  rw [e2, e3]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_add, Nat.mul_assoc]
  omega


open Wallet.Cheetah.Schnorr Wallet.Cheetah.SchnorrV2 in
theorem ctNonceV2_eq (a b : List UInt64) :
    (ctNonceV2 a b).toNat = (low5 (a.map UInt64.toNat) + Wallet.Cheetah.p ^ 5 * low5 (b.map UInt64.toNat)) % n := by
  unfold ctNonceV2 low5
  rw [hornerP_spec]
  simp only [getD_map_toNat, List.foldl_cons, List.foldl_nil]
  congr 1
  generalize Wallet.Cheetah.p = P
  have e2 : P ^ 2 = P * P := Nat.pow_two P
  have e3 : P ^ 3 = P * P * P := by rw [Nat.pow_succ, Nat.pow_two]
  have e4 : P ^ 4 = P * P * P * P := by rw [Nat.pow_succ, e3]
  have e5 : P ^ 5 = P * P * P * P * P := by rw [Nat.pow_succ, e4]
  rw [e2, e3, e4, e5]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_add, Nat.mul_assoc]
  omega

theorem ctS_eq (nonce sk : Scalar) (chal : Nat) (hn : nonce.toNat < n) (hsk : sk.toNat < n) :
    (ctS nonce sk chal).toNat = (nonce.toNat + chal * sk.toNat) % n := by
  have hm := mulBits_spec sk hsk (msbBits chal)
  rw [msbBits_val] at hm
  have hml : (mulBits sk (msbBits chal)).toNat < n := by rw [hm]; exact Nat.mod_lt _ n_bounds.2
  unfold ctS
  rw [addMod_spec _ _ hn hml, hm, Nat.add_mod_mod]


theorem and_b2u (x y : Bool) : b2u x &&& b2u y = b2u (x && y) := by cases x <;> cases y <;> decide
theorem xor1_b2u (x : Bool) : (1 : UInt64) ^^^ b2u x = b2u (!x) := by cases x <;> decide
theorem b2u_eq_one (x : Bool) : b2u x = 1 ↔ x = true := by cases x <;> decide
theorem b2u_cases (x : Bool) : b2u x = 0 ∨ b2u x = 1 := by cases x <;> decide

theorem or_zero_iff (x y : UInt64) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_or] at this
    simp only [UInt64.toNat_zero, Nat.or_eq_zero_iff] at this
    exact ⟨UInt64.toNat_inj.mp (by simpa using this.1), UInt64.toNat_inj.mp (by simpa using this.2)⟩
  · rintro ⟨rfl, rfl⟩; simp

theorem limb_pair (u v : UInt64) (hu : u.toNat < 2 ^ 32) (hv : v.toNat < 2 ^ 32) :
    (u + (v <<< 32)).toNat = u.toNat + 2 ^ 32 * v.toNat := by
  have h1 : (v <<< 32).toNat = (v.toNat * 2 ^ 32) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]
  rw [UInt64.toNat_add, h1]
  omega

theorem scalar_zero_iff (k : Scalar) : k.toNat = 0 ↔ k.l0 ||| k.l1 ||| k.l2 ||| k.l3 = 0 := by
  rw [or_zero_iff, or_zero_iff, or_zero_iff]
  have e : ∀ x : UInt64, x = 0 ↔ x.toNat = 0 := fun x =>
    ⟨fun h => by simp [h], fun h => UInt64.toNat_inj.mp (by simpa using h)⟩
  simp only [e]
  unfold Scalar.toNat
  omega

theorem h32 : (4294967296 : UInt64).toNat = 2 ^ 32 := by decide

theorem ctSkOf8_valid (w0 w1 w2 w3 w4 w5 w6 w7 : UInt64) :
    ((ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7).2 = 0 ∨ (ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7).2 = 1) ∧
    ((ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7).2 = 1 ↔
      ((w0.toNat < 2 ^ 32 ∧ w1.toNat < 2 ^ 32 ∧ w2.toNat < 2 ^ 32 ∧ w3.toNat < 2 ^ 32 ∧ w4.toNat < 2 ^ 32 ∧
        w5.toNat < 2 ^ 32 ∧ w6.toNat < 2 ^ 32 ∧ w7.toNat < 2 ^ 32) ∧
       (ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7).1.toNat ≠ 0 ∧ (ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7).1.toNat < n)) := by
  have key : (ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7).2 =
      b2u (decide (w0 < 4294967296) && decide (w1 < 4294967296) && decide (w2 < 4294967296) &&
        decide (w3 < 4294967296) && decide (w4 < 4294967296) && decide (w5 < 4294967296) &&
        decide (w6 < 4294967296) && decide (w7 < 4294967296) &&
        !((w0 + (w1 <<< 32) ||| w2 + (w3 <<< 32) ||| w4 + (w5 <<< 32) ||| w6 + (w7 <<< 32)) == 0) &&
        decide ((ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7).1.toNat < nS.toNat)) := by
    simp only [ctSkOf8, ltBit_eq, isZeroBit_eq, lt4_eq, and_b2u, xor1_b2u]
  rw [key]
  refine ⟨b2u_cases _, ?_⟩
  rw [b2u_eq_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, nS_toNat,
    UInt64.lt_iff_toNat_lt, h32]
  have hz := scalar_zero_iff (ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7).1
  simp only [ctSkOf8] at hz ⊢
  rw [← hz]
  simp only [and_assoc]


open Wallet.Cheetah.Schnorr in
theorem ctSkOf_eq (ws : List UInt64) (hlen : ws.length = 8) :
    skOf (ws.map UInt64.toNat) = if (ctSkOf ws).2 = 1 then some (ctSkOf ws).1.toNat else none := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | ⟨w8, t⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  have hc : ctSkOf [w0, w1, w2, w3, w4, w5, w6, w7] = ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7 := rfl
  rw [hc]
  obtain ⟨_, hv⟩ := ctSkOf8_valid w0 w1 w2 w3 w4 w5 w6 w7
  unfold skOf rep32
  simp only [List.map, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.foldr_cons, List.foldr_nil, Nat.mul_zero, Nat.add_zero]
  by_cases hP : (w0.toNat < 2 ^ 32 ∧ w1.toNat < 2 ^ 32 ∧ w2.toNat < 2 ^ 32 ∧ w3.toNat < 2 ^ 32 ∧
      w4.toNat < 2 ^ 32 ∧ w5.toNat < 2 ^ 32 ∧ w6.toNat < 2 ^ 32 ∧ w7.toNat < 2 ^ 32)
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hP
    have hsk : (ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7).1.toNat = w0.toNat +
        2 ^ 32 * (w1.toNat + 2 ^ 32 * (w2.toNat + 2 ^ 32 * (w3.toNat + 2 ^ 32 * (w4.toNat +
        2 ^ 32 * (w5.toNat + 2 ^ 32 * (w6.toNat + 2 ^ 32 * w7.toNat)))))) := by
      simp only [ctSkOf8, Scalar.toNat]
      rw [limb_pair _ _ h0 h1, limb_pair _ _ h2 h3, limb_pair _ _ h4 h5, limb_pair _ _ h6 h7]
      omega
    have hP : (w0.toNat < 2 ^ 32 ∧ w1.toNat < 2 ^ 32 ∧ w2.toNat < 2 ^ 32 ∧ w3.toNat < 2 ^ 32 ∧
      w4.toNat < 2 ^ 32 ∧ w5.toNat < 2 ^ 32 ∧ w6.toNat < 2 ^ 32 ∧ w7.toNat < 2 ^ 32) :=
      ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [if_pos hP]
    by_cases hV : (ctSkOf8 w0 w1 w2 w3 w4 w5 w6 w7).2 = 1
    · have hc2 := (hv.mp hV).2
      rw [hsk] at hc2
      rw [if_pos hV, hsk]
      exact if_pos hc2
    · rw [if_neg hV]
      exact if_neg (fun hc2 => hV (hv.mpr ⟨hP, by rw [hsk]; exact hc2⟩))
  · rw [if_neg hP, if_neg (fun h => hP (hv.mp h).1)]

end ModN
end Wallet.CT
