/-
  Wallet/Fast/F6Proofs.lean — refinement of `Wallet.Fast.F6` to the Nat spec `Wallet.Cheetah.F6`.
  `toSpec (op f g) = Cheetah.F6.op (toSpec f) (toSpec g)` under `Valid`, and `Valid` is preserved.  Core Lean only.
-/
import Wallet.Fast.F6
import Wallet.Fast.FieldProofs
set_option autoImplicit false

namespace Wallet.Fast
namespace F6
open Wallet.Cheetah (p powBy)

/-- The spec product in closed form (unfolding its `List.range 6` folds). -/
theorem spec_mul_eq (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : Nat) :
    Cheetah.F6.mul ⟨a0, a1, a2, a3, a4, a5⟩ ⟨b0, b1, b2, b3, b4, b5⟩ =
      ⟨(a0 * b0 + 7 * (a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1)) % p,
       (a0 * b1 + a1 * b0 + 7 * (a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2)) % p,
       (a0 * b2 + a1 * b1 + a2 * b0 + 7 * (a3 * b5 + a4 * b4 + a5 * b3)) % p,
       (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + 7 * (a4 * b5 + a5 * b4)) % p,
       (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + 7 * (a5 * b5)) % p,
       (a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0) % p⟩ := by
  simp (config := {decide := true}) only [Cheetah.F6.mul, Cheetah.F6.toList,
    show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl, List.foldl_cons, List.foldl_nil, List.getD_cons_zero,
    List.getD_cons_succ, Nat.reduceSub, Nat.reduceAdd, ite_true, ite_false, Nat.zero_add, ge_iff_le, Nat.mul_zero,
    Nat.add_zero]

theorem toNat_mul7 (x : UInt64) : (mul7 x).toNat = 7 * x.toNat % p := by
  unfold mul7; rw [Fp.toNat_mul]; rfl

theorem mul7_lt (x : UInt64) : (mul7 x).toNat < p := Fp.mul_lt _ _

/-- Simp set for pushing `toNat` through fast `Fp` ops; side conditions are discharged by the `_lt` lemmas. -/
theorem fp_add' (a b : UInt64) (ha : a.toNat < p) (hb : b.toNat < p) :
    (Fp.add a b).toNat = (a.toNat + b.toNat) % p := Fp.toNat_add a b ha hb

theorem valid_mk {f : F6} : Valid f ↔ f.a0.toNat < p ∧ f.a1.toNat < p ∧ f.a2.toNat < p ∧ f.a3.toNat < p ∧
    f.a4.toNat < p ∧ f.a5.toNat < p := Iff.rfl

theorem mul_refines (f g : F6) (hf : Valid f) (hg : Valid g) :
    toSpec (mul f g) = Cheetah.F6.mul (toSpec f) (toSpec g) ∧ Valid (mul f g) := by
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hf
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hg
  unfold Fp.Valid at *
  refine ⟨?_, ?_⟩
  · simp only [toSpec, mul, spec_mul_eq, Cheetah.F6.mk.injEq]
    simp (disch := first | assumption | apply Fp.mul_lt | apply Fp.add_lt | apply mul7_lt) only
      [fp_add', toNat_mul7, Fp.toNat_mul]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  · simp only [valid_mk, mul, Fp.add_lt, and_self]

theorem square_refines (f : F6) (hf : Valid f) :
    toSpec (square f) = Cheetah.F6.square (toSpec f) ∧ Valid (square f) := by
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hf
  unfold Fp.Valid at *
  refine ⟨?_, ?_⟩
  · simp only [toSpec, square, Cheetah.F6.square, spec_mul_eq, Cheetah.F6.mk.injEq]
    simp (disch := first | assumption | apply Fp.mul_lt | apply Fp.add_lt | apply mul7_lt) only
      [fp_add', toNat_mul7, Fp.toNat_mul]
    simp only [Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_mod_mod]
    have := Nat.mul_comm f.a1.toNat f.a5.toNat
    have := Nat.mul_comm f.a2.toNat f.a4.toNat
    have := Nat.mul_comm f.a2.toNat f.a5.toNat
    have := Nat.mul_comm f.a3.toNat f.a4.toNat
    have := Nat.mul_comm f.a3.toNat f.a5.toNat
    have := Nat.mul_comm f.a4.toNat f.a5.toNat
    have := Nat.mul_comm f.a0.toNat f.a1.toNat
    have := Nat.mul_comm f.a0.toNat f.a2.toNat
    have := Nat.mul_comm f.a0.toNat f.a3.toNat
    have := Nat.mul_comm f.a0.toNat f.a4.toNat
    have := Nat.mul_comm f.a0.toNat f.a5.toNat
    have := Nat.mul_comm f.a1.toNat f.a2.toNat
    have := Nat.mul_comm f.a1.toNat f.a3.toNat
    have := Nat.mul_comm f.a1.toNat f.a4.toNat
    have := Nat.mul_comm f.a2.toNat f.a3.toNat
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply congrArg (· % p) <;> omega
  · simp only [valid_mk, square, Fp.add_lt, and_self]

theorem add_refines (f g : F6) (hf : Valid f) (hg : Valid g) :
    toSpec (add f g) = Cheetah.F6.add (toSpec f) (toSpec g) ∧ Valid (add f g) := by
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hf
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hg
  unfold Fp.Valid at *
  refine ⟨?_, ?_⟩
  · simp only [toSpec, add, Cheetah.F6.add, Cheetah.Fp.add, fp_add', *]
  · simp only [valid_mk, add, Fp.add_lt, and_self]

theorem neg_refines (f : F6) (hf : Valid f) :
    toSpec (neg f) = Cheetah.F6.neg (toSpec f) ∧ Valid (neg f) := by
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hf
  refine ⟨?_, ?_⟩
  · simp only [toSpec, neg, Cheetah.F6.neg, Cheetah.F6.mk.injEq]
    exact ⟨(Fp.neg_refines _ f0).1, (Fp.neg_refines _ f1).1, (Fp.neg_refines _ f2).1, (Fp.neg_refines _ f3).1,
      (Fp.neg_refines _ f4).1, (Fp.neg_refines _ f5).1⟩
  · exact ⟨(Fp.neg_refines _ f0).2, (Fp.neg_refines _ f1).2, (Fp.neg_refines _ f2).2, (Fp.neg_refines _ f3).2,
      (Fp.neg_refines _ f4).2, (Fp.neg_refines _ f5).2⟩

/-- Fast limb-wise `sub` equals the spec's `add f (neg g)`. -/
theorem sub_refines (f g : F6) (hf : Valid f) (hg : Valid g) :
    toSpec (sub f g) = Cheetah.F6.sub (toSpec f) (toSpec g) ∧ Valid (sub f g) := by
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hf
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := hg
  have hs : ∀ a b : UInt64, Fp.Valid a → Fp.Valid b →
      (Fp.sub a b).toNat = Cheetah.Fp.add a.toNat (Cheetah.Fp.neg b.toNat) := by
    intro a b ha hb
    have h := (Fp.sub_refines a b ha hb).1
    simp only [Fp.toSpec] at h
    rw [h]
    simp only [Cheetah.Fp.sub, Cheetah.Fp.add, Cheetah.Fp.neg, Nat.add_mod_mod]
  refine ⟨?_, ?_⟩
  · simp only [toSpec, sub, Cheetah.F6.sub, Cheetah.F6.add, Cheetah.F6.neg, Cheetah.F6.mk.injEq]
    exact ⟨hs _ _ f0 g0, hs _ _ f1 g1, hs _ _ f2 g2, hs _ _ f3 g3, hs _ _ f4 g4, hs _ _ f5 g5⟩
  · exact ⟨Fp.sub_lt _ _ f0 g0, Fp.sub_lt _ _ f1 g1, Fp.sub_lt _ _ f2 g2, Fp.sub_lt _ _ f3 g3, Fp.sub_lt _ _ f4 g4,
      Fp.sub_lt _ _ f5 g5⟩

theorem scal_refines (c : UInt64) (f : F6) :
    toSpec (scal c f) = Cheetah.F6.scal c.toNat (toSpec f) ∧ Valid (scal c f) := by
  refine ⟨?_, ?_⟩
  · simp only [toSpec, scal, Cheetah.F6.scal, Cheetah.Fp.mul, Fp.toNat_mul]
  · simp only [valid_mk, scal, Fp.mul_lt, and_self]

theorem one_refines : toSpec one = Cheetah.F6.one ∧ Valid one := ⟨rfl, by unfold Valid Fp.Valid; decide⟩
theorem zero_refines : toSpec zero = Cheetah.F6.zero ∧ Valid zero := ⟨rfl, by unfold Valid Fp.Valid; decide⟩

theorem pow_refines (f : F6) (e : Nat) (hf : Valid f) :
    toSpec (pow f e) = Cheetah.F6.pow (toSpec f) e ∧ Valid (pow f e) :=
  Fp.powBy_map toSpec mul Cheetah.F6.mul one Cheetah.F6.one Valid one_refines.2
    (fun x y hx hy => (mul_refines x y hx hy).2) (fun x y hx hy => (mul_refines x y hx hy).1) rfl e f hf

theorem invFermat_refines (f : F6) (hf : Valid f) :
    toSpec (invFermat f) = Cheetah.F6.inv (toSpec f) ∧ Valid (invFermat f) :=
  pow_refines f _ hf

/-! `inv_refines` / `div_refines` (for the norm-based `inv`) are in `F6InvProofs` (Mathlib side). -/

/-! ### Validity of the Frobenius / norm-cofactor helpers (no spec statement needed). -/

/-- Abstract in the constants, so that no literal is ever unfolded by the kernel. -/
theorem mk_valid (a : F6) (c1 c2 c3 c4 c5 : UInt64) (h : Fp.Valid a.a0) (h3 : Fp.Valid a.a3) :
    Valid ⟨a.a0, Fp.mul a.a1 c1, Fp.mul a.a2 c2, a.a3, Fp.mul a.a4 c4, Fp.mul a.a5 c5⟩ :=
  ⟨h, Fp.mul_lt a.a1 c1, Fp.mul_lt a.a2 c2, h3, Fp.mul_lt a.a4 c4, Fp.mul_lt a.a5 c5⟩

theorem mk_valid' (a : F6) (c1 c2 c3 c4 c5 : UInt64) (h : Fp.Valid a.a0) :
    Valid ⟨a.a0, Fp.mul a.a1 c1, Fp.mul a.a2 c2, Fp.mul a.a3 c3, Fp.mul a.a4 c4, Fp.mul a.a5 c5⟩ :=
  ⟨h, Fp.mul_lt a.a1 c1, Fp.mul_lt a.a2 c2, Fp.mul_lt a.a3 c3, Fp.mul_lt a.a4 c4, Fp.mul_lt a.a5 c5⟩

theorem frob1_valid (a : F6) (h : Valid a) : Valid (frob1 a) :=
  mk_valid' a C1 C2 C3 C4 C5 h.1

theorem frob2_valid (a : F6) (h : Valid a) : Valid (frob2 a) :=
  mk_valid a C2 C4 C4 C2 C4 h.1 h.2.2.2.1

theorem frob5_valid (a : F6) (h : Valid a) : Valid (frob5 a) :=
  mk_valid' a C5 C4 C3 C2 C1 h.1

theorem normCofactor_valid (a : F6) (h : Valid a) : Valid (normCofactor a) := by
  have v1 := frob1_valid a h
  have v2 := frob2_valid a h
  have v5 := frob5_valid a h
  have u := (mul_refines _ _ v1 v2).2
  have w := (mul_refines _ _ u (frob2_valid _ u)).2
  exact (mul_refines _ _ w v5).2

theorem scal_valid (c : UInt64) (f : F6) : Valid (scal c f) := (scal_refines c f).2

theorem ofSpec_refines (s : Cheetah.F6) :
    toSpec (ofSpec s) = ⟨s.a0 % p, s.a1 % p, s.a2 % p, s.a3 % p, s.a4 % p, s.a5 % p⟩ ∧ Valid (ofSpec s) := by
  refine ⟨?_, ?_⟩
  · simp only [toSpec, ofSpec, (Fp.ofNat_refines _).1.symm]; rfl
  · exact ⟨(Fp.ofNat_refines _).2, (Fp.ofNat_refines _).2, (Fp.ofNat_refines _).2, (Fp.ofNat_refines _).2,
      (Fp.ofNat_refines _).2, (Fp.ofNat_refines _).2⟩

/-- Limb-wise `beq` decides equality of the spec values. -/
theorem beq_eq (f g : F6) : beq f g = decide (toSpec f = toSpec g) := by
  cases f; cases g
  simp only [beq, toSpec, Cheetah.F6.mk.injEq, UInt64.toNat_inj]
  simp only [Bool.decide_and, Bool.and_assoc]
  rfl

end F6
end Wallet.Fast
