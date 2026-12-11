import Mathlib
import NockchainTx.CheetahAffine

/-!
# Cheetah base and extension field facts (GAP-008 items 1–2)

`NockchainTx.Cheetah.F6` is a limb representation of `F_p[x]/(x^6 - 7)` with `p` the Goldilocks
prime `2^64 - 2^32 + 1`.  Until now every curve statement treated the limb arithmetic as opaque
executable code.  This module ties that code to Mathlib's algebra:

* `powMod` is a fuel-bounded square-and-multiply that the kernel can evaluate with `decide +kernel`,
  so large modular-power facts are certified rather than trusted.
* `prime_prime` is a Lucas primality certificate for `p` with witness `7`, using the factorisation
  `p - 1 = 2^32 · 3 · 5 · 17 · 257 · 65537`.
* `seven_not_square` / `seven_not_cube` are the Euler-criterion facts that make `x^2 - 7` and
  `x^3 - 7` irreducible, and `sextic_irreducible` composes them into irreducibility of `x^6 - 7`.
* `toExt` embeds limb vectors into `AdjoinRoot sextic`; it commutes with `add`, `neg`, `sub`,
  `scale`, `mul`, and `pow`, and it is injective on based limb vectors.  The field laws of the limb
  code follow by transfer.
* `fermatInverse_mul` / `inv?_mul` are the Fermat inverse law for the executable inverse.

Nothing here touches the curve equation or the Jacobian/affine correspondence (items 3–5).
-/
-- Modified from the original: ported from Lean/Mathlib v4.31 to v4.35 (proof scripts only).

namespace NockchainTx.Cheetah

open Polynomial
open NockchainTx.Canonical.V1

/-! ## Kernel-evaluable modular exponentiation -/

/-- Fuel-bounded square-and-multiply modular exponentiation.  Structural recursion on the fuel
keeps it kernel-reducible, so `decide +kernel` can certify concrete instances. -/
def powModFuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | fuel + 1, a, b, m =>
      if b = 0 then 1 % m
      else
        let r := powModFuel fuel (a * a % m) (b / 2) m
        if b % 2 = 1 then r * a % m else r

theorem powModFuel_eq (fuel a b m : Nat) (hb : b < 2 ^ fuel) :
    powModFuel fuel a b m = a ^ b % m := by
  induction fuel generalizing a b with
  | zero =>
      have : b = 0 := by simpa using hb
      subst this
      simp [powModFuel]
  | succ fuel ih =>
      simp only [powModFuel]
      by_cases hb0 : b = 0
      · subst hb0; simp
      · simp only [hb0, ↓reduceIte]
        have hlt : b / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hb; omega
        rw [ih (a * a % m) (b / 2) hlt]
        have key : (a * a % m) ^ (b / 2) % m = a ^ (2 * (b / 2)) % m := by
          rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
        by_cases hodd : b % 2 = 1
        · simp only [hodd, ↓reduceIte]
          rw [key, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ]
          congr 2
          omega
        · simp only [hodd, ↓reduceIte]
          rw [key]
          congr 2
          omega

/-- Modular exponentiation for exponents below `2 ^ 512` (every exponent used in this file). -/
def powMod (a b m : Nat) : Nat := powModFuel 512 a b m

theorem powMod_eq (a b m : Nat) (hb : b < 2 ^ 512) : powMod a b m = a ^ b % m :=
  powModFuel_eq 512 a b m hb

/-! ## The Goldilocks prime -/

theorem prime_eq : prime = 18446744069414584321 := rfl

theorem one_lt_prime : 1 < prime := by rw [prime_eq]; norm_num

theorem prime_pos : 0 < prime := lt_trans Nat.zero_lt_one one_lt_prime

instance : Fact (1 < prime) := ⟨one_lt_prime⟩

instance : NeZero prime := ⟨Nat.pos_iff_ne_zero.1 prime_pos⟩

theorem prime_sub_one_factorization :
    prime - 1 = 2 ^ 32 * (3 * (5 * (17 * (257 * 65537)))) := by
  rw [prime_eq]; norm_num

theorem prime_sub_one_lt : prime - 1 < 2 ^ 512 := by decide +kernel

/-- Transfer a power equation in `ZMod prime` to a kernel-evaluable `powMod` statement. -/
theorem natCast_pow_eq_natCast_iff (a k n : Nat) (hk : k < 2 ^ 512) :
    ((a : ZMod prime) ^ k = (n : ZMod prime)) ↔ powMod a k prime = n % prime := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', powMod_eq a k prime hk]

theorem seven_pow_eq_one_iff (k : Nat) (hk : k < 2 ^ 512) :
    (7 : ZMod prime) ^ k = 1 ↔ powMod 7 k prime = 1 := by
  have h7 : (7 : ZMod prime) = ((7 : ℕ) : ZMod prime) := by norm_cast
  have h1 : (1 : ZMod prime) = ((1 : ℕ) : ZMod prime) := by norm_cast
  rw [h7, h1, natCast_pow_eq_natCast_iff 7 k 1 hk,
    Nat.one_mod_eq_one.mpr (Nat.ne_of_gt one_lt_prime)]

theorem neg_one_eq_natCast : (-1 : ZMod prime) = ((prime - 1 : ℕ) : ZMod prime) := by
  rw [Nat.cast_sub one_lt_prime.le, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem seven_pow_eq_neg_one_iff (k : Nat) (hk : k < 2 ^ 512) :
    (7 : ZMod prime) ^ k = -1 ↔ powMod 7 k prime = (prime - 1) % prime := by
  have h7 : (7 : ZMod prime) = ((7 : ℕ) : ZMod prime) := by norm_cast
  rw [h7, neg_one_eq_natCast, natCast_pow_eq_natCast_iff 7 k (prime - 1) hk]

theorem seven_pow_prime_sub_one : (7 : ZMod prime) ^ (prime - 1) = 1 := by
  rw [seven_pow_eq_one_iff _ prime_sub_one_lt]
  decide +kernel

theorem div_prime_sub_one_lt (q : Nat) : (prime - 1) / q < 2 ^ 512 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) prime_sub_one_lt

/-- Lucas primality certificate for the Goldilocks prime with witness `7`. -/
theorem prime_prime : Nat.Prime prime := by
  refine lucas_primality prime 7 seven_pow_prime_sub_one ?_
  intro q hq hdvd
  rw [prime_sub_one_factorization] at hdvd
  have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 17 ∨ q = 257 ∨ q = 65537 := by
    rcases (Nat.Prime.dvd_mul hq).1 hdvd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h))
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)))
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h))))
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)))))
  rw [Ne, seven_pow_eq_one_iff _ (div_prime_sub_one_lt q)]
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

instance : Fact (Nat.Prime prime) := ⟨prime_prime⟩

/-! ## Euler facts: `7` is neither a square nor a cube modulo `p` -/

theorem seven_ne_zero : (7 : ZMod prime) ≠ 0 := by
  intro h
  have := seven_pow_prime_sub_one
  rw [h, zero_pow (Nat.sub_ne_zero_of_lt one_lt_prime)] at this
  exact zero_ne_one this

/-- If `7 ^ ((p - 1) / n) ≠ 1` then `7` has no `n`-th root modulo `p`. -/
theorem seven_not_pow (n : Nat) (hn : n ∣ prime - 1)
    (hpow : (7 : ZMod prime) ^ ((prime - 1) / n) ≠ 1) (b : ZMod prime) : b ^ n ≠ 7 := by
  intro hb
  have hn0 : n ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.sub_ne_zero_of_lt one_lt_prime) hn
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hb
    exact seven_ne_zero hb.symm
  apply hpow
  rw [← hb, ← pow_mul, Nat.mul_div_cancel' hn]
  exact ZMod.pow_card_sub_one_eq_one hb0

/-- Euler's criterion for `7`: the Legendre symbol `(7 / p)` is `-1`. -/
theorem seven_pow_half_eq_neg_one : (7 : ZMod prime) ^ ((prime - 1) / 2) = -1 := by
  rw [seven_pow_eq_neg_one_iff _ (div_prime_sub_one_lt 2)]
  decide +kernel

theorem seven_pow_half_ne_one : (7 : ZMod prime) ^ ((prime - 1) / 2) ≠ 1 := by
  rw [Ne, seven_pow_eq_one_iff _ (div_prime_sub_one_lt 2)]
  decide +kernel

theorem seven_pow_third_ne_one : (7 : ZMod prime) ^ ((prime - 1) / 3) ≠ 1 := by
  rw [Ne, seven_pow_eq_one_iff _ (div_prime_sub_one_lt 3)]
  decide +kernel

theorem two_dvd_prime_sub_one : 2 ∣ prime - 1 := by rw [prime_eq]; norm_num

theorem three_dvd_prime_sub_one : 3 ∣ prime - 1 := by rw [prime_eq]; norm_num

theorem seven_not_square (b : ZMod prime) : b ^ 2 ≠ 7 :=
  seven_not_pow 2 two_dvd_prime_sub_one seven_pow_half_ne_one b

theorem seven_not_cube (b : ZMod prime) : b ^ 3 ≠ 7 :=
  seven_not_pow 3 three_dvd_prime_sub_one seven_pow_third_ne_one b

/-! ## The defining sextic and its irreducibility -/

/-- The defining polynomial `x^6 - 7` of the Cheetah extension field. -/
noncomputable def sextic : (ZMod prime)[X] := X ^ 6 - C 7

theorem sextic_monic : sextic.Monic := monic_X_pow_sub_C 7 (by norm_num)

theorem sextic_natDegree : sextic.natDegree = 6 := natDegree_X_pow_sub_C

theorem sextic_degree : sextic.degree = 6 := degree_X_pow_sub_C (by norm_num : 0 < 6) 7

theorem quadratic_irreducible : Irreducible (X ^ 2 - C (7 : ZMod prime)) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two seven_not_square

theorem cubic_irreducible : Irreducible (X ^ 3 - C (7 : ZMod prime)) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_three seven_not_cube

/-- `x^6 - 7` is irreducible over `F_p`: `x^2 - 7` is irreducible, and over `F_p(√7)` the
polynomial `x^3 - √7` is irreducible because a cube root of `√7` would have a norm whose negation
is a cube root of `7` in `F_p`. -/
theorem sextic_irreducible : Irreducible sextic := by
  show Irreducible (X ^ (3 * 2) - C (7 : ZMod prime))
  apply X_pow_mul_sub_C_irreducible quadratic_irreducible
  have : Fact (Irreducible (X ^ 2 - C (7 : ZMod prime))) := ⟨quadratic_irreducible⟩
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
  intro b hb
  apply seven_not_cube (-(Algebra.norm (ZMod prime) b))
  rw [Odd.neg_pow (by decide : Odd 3), ← map_pow, hb, norm_root_X_pow_sub_C (by norm_num)]
  simp

instance : Fact (Irreducible sextic) := ⟨sextic_irreducible⟩

/-- The Cheetah extension field as Mathlib's quotient ring; a field by `sextic_irreducible`. -/
abbrev Ext := AdjoinRoot sextic

theorem root_pow_six : AdjoinRoot.root sextic ^ 6 = 7 := by
  have h : AdjoinRoot.mk sextic sextic = 0 := AdjoinRoot.mk_self
  have h' : AdjoinRoot.mk sextic (X ^ 6 - C 7) = 0 := h
  simp only [map_sub, map_pow, AdjoinRoot.mk_X, map_ofNat] at h'
  exact sub_eq_zero.1 h'

/-! ## Limb vectors as extension-field elements -/

/-- Limb accessor by index. -/
def limb (v : F6) : Fin 6 → Nat
  | 0 => v.limb0
  | 1 => v.limb1
  | 2 => v.limb2
  | 3 => v.limb3
  | 4 => v.limb4
  | 5 => v.limb5

/-- The polynomial `Σ limbᵢ xⁱ` carried by a limb vector. -/
noncomputable def toPoly (v : F6) : (ZMod prime)[X] :=
  ∑ i : Fin 6, C ((limb v i : ℕ) : ZMod prime) * X ^ (i : ℕ)

/-- The extension-field element represented by a limb vector. -/
noncomputable def toExt (v : F6) : Ext := AdjoinRoot.mk sextic (toPoly v)

theorem ext_natCast_prime : (prime : Ext) = 0 := by
  rw [← map_natCast (algebraMap (ZMod prime) Ext), ZMod.natCast_self, map_zero]

theorem ext_natCast_mod (x : Nat) : ((x % prime : ℕ) : Ext) = (x : Ext) := by
  conv_rhs => rw [← Nat.mod_add_div x prime]
  push_cast
  rw [ext_natCast_prime]
  ring

theorem cast_addB (x y : Nat) : ((F6.addB x y : ℕ) : Ext) = (x : Ext) + y := by
  unfold F6.addB
  rw [ext_natCast_mod]
  push_cast
  rfl

theorem cast_mulB (x y : Nat) : ((F6.mulB x y : ℕ) : Ext) = (x : Ext) * y := by
  unfold F6.mulB
  rw [ext_natCast_mod]
  push_cast
  rfl

theorem cast_negB (x : Nat) : ((F6.negB x : ℕ) : Ext) = -(x : Ext) := by
  unfold F6.negB
  split_ifs with h
  · rw [← ext_natCast_mod x, h]
    simp
  · rw [Nat.cast_sub (Nat.mod_lt x prime_pos).le, ext_natCast_prime, ext_natCast_mod]
    ring

theorem cast_subB (x y : Nat) : ((F6.subB x y : ℕ) : Ext) = (x : Ext) - y := by
  unfold F6.subB
  rw [cast_addB, cast_negB, sub_eq_add_neg]

theorem toExt_expand (v : F6) :
    toExt v = (v.limb0 : Ext) + (v.limb1 : Ext) * AdjoinRoot.root sextic
      + (v.limb2 : Ext) * AdjoinRoot.root sextic ^ 2 + (v.limb3 : Ext) * AdjoinRoot.root sextic ^ 3
      + (v.limb4 : Ext) * AdjoinRoot.root sextic ^ 4
      + (v.limb5 : Ext) * AdjoinRoot.root sextic ^ 5 := by
  simp only [toExt, toPoly, Fin.sum_univ_six, map_add, map_mul, map_pow, AdjoinRoot.mk_X,
    limb, Fin.val_zero, Fin.val_one, Fin.val_two, map_natCast]
  simp

theorem toExt_zero : toExt F6.zero = 0 := by
  simp [toExt_expand, F6.zero]

theorem toExt_one : toExt F6.one = 1 := by
  simp [toExt_expand, F6.one, F6.zero]

theorem toExt_add (a b : F6) : toExt (F6.add a b) = toExt a + toExt b := by
  simp only [toExt_expand, F6.add, cast_addB]
  ring

theorem toExt_neg (a : F6) : toExt (F6.neg a) = -toExt a := by
  simp only [toExt_expand, F6.neg, cast_negB]
  ring

theorem toExt_sub (a b : F6) : toExt (F6.sub a b) = toExt a - toExt b := by
  simp only [toExt_expand, F6.sub, cast_subB]
  ring

theorem toExt_scale (k : Nat) (a : F6) : toExt (F6.scale k a) = (k : Ext) * toExt a := by
  simp only [toExt_expand, F6.scale, cast_mulB]
  ring

theorem toExt_mul (a b : F6) : toExt (F6.mul a b) = toExt a * toExt b := by
  have hr := root_pow_six
  simp only [toExt_expand, F6.mul, F6.sumB, List.foldl_cons, List.foldl_nil, cast_addB, cast_mulB,
    Nat.cast_zero, Nat.cast_ofNat, zero_add]
  linear_combination
    (-((a.limb1 : Ext) * b.limb5 + (a.limb2 : Ext) * b.limb4 + (a.limb3 : Ext) * b.limb3
        + (a.limb4 : Ext) * b.limb2 + (a.limb5 : Ext) * b.limb1)
      - ((a.limb2 : Ext) * b.limb5 + (a.limb3 : Ext) * b.limb4 + (a.limb4 : Ext) * b.limb3
        + (a.limb5 : Ext) * b.limb2) * AdjoinRoot.root sextic
      - ((a.limb3 : Ext) * b.limb5 + (a.limb4 : Ext) * b.limb4 + (a.limb5 : Ext) * b.limb3)
        * AdjoinRoot.root sextic ^ 2
      - ((a.limb4 : Ext) * b.limb5 + (a.limb5 : Ext) * b.limb4) * AdjoinRoot.root sextic ^ 3
      - ((a.limb5 : Ext) * b.limb5) * AdjoinRoot.root sextic ^ 4) * hr

theorem toExt_square (a : F6) : toExt (F6.square a) = toExt a ^ 2 := by
  rw [F6.square, toExt_mul, sq]

theorem toExt_pow (a : F6) (n : Nat) : toExt (F6.pow a n) = toExt a ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [F6.pow]
    by_cases h0 : n = 0
    · simp [h0, toExt_one]
    · simp only [h0, ↓reduceIte]
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num)
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceIte, toExt_square, ih _ hlt, ← pow_mul]
        congr 1
        omega
      · simp only [heven, ↓reduceIte, toExt_mul, toExt_square, ih _ hlt, ← pow_mul, ← pow_succ]
        congr 1
        omega

/-! ## Injectivity on based limb vectors -/

theorem based_limb {v : F6} (h : v.based prime = true) (i : Fin 6) : limb v i < prime := by
  simp only [Belt6.based, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  fin_cases i <;> simp only [limb] <;> omega

theorem toPoly_degree_lt (v : F6) : (toPoly v).degree < 6 := degree_sum_fin_lt _

theorem toPoly_coeff (v : F6) (i : Fin 6) : (toPoly v).coeff i = ((limb v i : ℕ) : ZMod prime) := by
  simp only [toPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro hij
    exact hj (Fin.ext hij).symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Two based limb vectors with the same field value are equal. -/
theorem eq_of_toExt_eq {a b : F6} (ha : a.based prime = true) (hb : b.based prime = true)
    (h : toExt a = toExt b) : a = b := by
  have hdvd : sextic ∣ toPoly a - toPoly b := AdjoinRoot.mk_eq_mk.1 h
  have hzero : toPoly a - toPoly b = 0 := by
    refine eq_zero_of_dvd_of_degree_lt hdvd ?_
    rw [sextic_degree]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (toPoly_degree_lt a) (toPoly_degree_lt b))
  have hcoeff : ∀ i : Fin 6, ((limb a i : ℕ) : ZMod prime) = ((limb b i : ℕ) : ZMod prime) := by
    intro i
    have := congrArg (fun p : (ZMod prime)[X] => p.coeff i) hzero
    simpa only [coeff_sub, toPoly_coeff, coeff_zero, sub_eq_zero] using this
  have hlimb : ∀ i : Fin 6, limb a i = limb b i := by
    intro i
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (hcoeff i)
    rwa [Nat.mod_eq_of_lt (based_limb ha i), Nat.mod_eq_of_lt (based_limb hb i)] at this
  cases a; cases b
  simp only [Belt6.mk.injEq]
  exact ⟨hlimb 0, hlimb 1, hlimb 2, hlimb 3, hlimb 4, hlimb 5⟩

theorem toExt_eq_zero_iff {v : F6} (hv : v.based prime = true) : toExt v = 0 ↔ v = F6.zero := by
  constructor
  · intro h
    refine eq_of_toExt_eq hv ?_ (by rw [h, toExt_zero])
    simp [Belt6.based, F6.zero, prime_pos]
  · rintro rfl
    exact toExt_zero

/-! ## Outputs of the limb operations are based -/

theorem addB_lt (x y : Nat) : F6.addB x y < prime := Nat.mod_lt _ prime_pos

theorem mulB_lt (x y : Nat) : F6.mulB x y < prime := Nat.mod_lt _ prime_pos

theorem negB_lt (x : Nat) : F6.negB x < prime := by
  unfold F6.negB
  split_ifs with h
  · exact prime_pos
  · have := Nat.mod_lt x prime_pos
    omega

theorem subB_lt (x y : Nat) : F6.subB x y < prime := addB_lt _ _

theorem foldl_addB_lt (l : List Nat) (acc : Nat) (hacc : acc < prime) :
    l.foldl F6.addB acc < prime := by
  induction l generalizing acc with
  | nil => simpa using hacc
  | cons y l ih => simp only [List.foldl_cons]; exact ih _ (addB_lt _ _)

theorem sumB_lt (l : List Nat) : F6.sumB l < prime := foldl_addB_lt l 0 prime_pos

theorem add_based (a b : F6) : (F6.add a b).based prime = true := by
  simp [F6.add, Belt6.based, addB_lt]

theorem neg_based (a : F6) : (F6.neg a).based prime = true := by
  simp [F6.neg, Belt6.based, negB_lt]

theorem sub_based (a b : F6) : (F6.sub a b).based prime = true := by
  simp [F6.sub, Belt6.based, subB_lt]

theorem scale_based (k : Nat) (a : F6) : (F6.scale k a).based prime = true := by
  simp [F6.scale, Belt6.based, mulB_lt]

theorem mul_based (a b : F6) : (F6.mul a b).based prime = true := by
  simp [F6.mul, Belt6.based, sumB_lt]

theorem one_based : F6.one.based prime = true := by
  simp [F6.one, F6.zero, Belt6.based, one_lt_prime, prime_pos]

theorem pow_based (a : F6) (n : Nat) : (F6.pow a n).based prime = true := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [F6.pow]
    by_cases h0 : n = 0
    · simp [h0, one_based]
    · simp only [h0, ↓reduceIte]
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceIte, F6.square, mul_based]
      · simp only [heven, ↓reduceIte, mul_based]

/-! ## Field laws of the limb code, by transfer -/

theorem add_comm' (a b : F6) : F6.add a b = F6.add b a :=
  eq_of_toExt_eq (add_based _ _) (add_based _ _) (by rw [toExt_add, toExt_add, add_comm])

theorem mul_comm' (a b : F6) : F6.mul a b = F6.mul b a :=
  eq_of_toExt_eq (mul_based _ _) (mul_based _ _) (by rw [toExt_mul, toExt_mul, mul_comm])

theorem add_assoc' (a b c : F6) : F6.add (F6.add a b) c = F6.add a (F6.add b c) :=
  eq_of_toExt_eq (add_based _ _) (add_based _ _) (by simp only [toExt_add, add_assoc])

theorem mul_assoc' (a b c : F6) : F6.mul (F6.mul a b) c = F6.mul a (F6.mul b c) :=
  eq_of_toExt_eq (mul_based _ _) (mul_based _ _) (by simp only [toExt_mul, mul_assoc])

theorem mul_add' (a b c : F6) : F6.mul a (F6.add b c) = F6.add (F6.mul a b) (F6.mul a c) :=
  eq_of_toExt_eq (mul_based _ _) (add_based _ _)
    (by simp only [toExt_mul, toExt_add, mul_add])

theorem mul_one' {a : F6} (ha : a.based prime = true) : F6.mul a F6.one = a :=
  eq_of_toExt_eq (mul_based _ _) ha (by rw [toExt_mul, toExt_one, mul_one])

theorem add_zero' {a : F6} (ha : a.based prime = true) : F6.add a F6.zero = a :=
  eq_of_toExt_eq (add_based _ _) ha (by rw [toExt_add, toExt_zero, add_zero])

theorem add_neg' (a : F6) : F6.add a (F6.neg a) = F6.zero :=
  eq_of_toExt_eq (add_based _ _) (by simp [Belt6.based, F6.zero, prime_pos])
    (by rw [toExt_add, toExt_neg, toExt_zero, add_neg_cancel])

/-! ## The Fermat inverse law -/

instance : Module.Finite (ZMod prime) Ext := (AdjoinRoot.powerBasis' sextic_monic).finite

instance : Finite Ext := Module.finite_of_finite (ZMod prime)

noncomputable instance : Fintype Ext := Fintype.ofFinite Ext

theorem card_ext : Fintype.card Ext = prime ^ 6 := by
  rw [Module.card_eq_pow_finrank (K := ZMod prime) (V := Ext), ZMod.card,
    (AdjoinRoot.powerBasis' sextic_monic).finrank]
  show prime ^ sextic.natDegree = prime ^ 6
  rw [sextic_natDegree]

/-- Every nonzero extension element satisfies `x ^ (p^6 - 1) = 1`. -/
theorem ext_pow_card_sub_one {x : Ext} (hx : x ≠ 0) : x ^ (prime ^ 6 - 1) = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one x hx
  rwa [card_ext] at h

theorem two_le_prime_pow_six : 2 ≤ prime ^ 6 := by decide +kernel

/-- The Fermat inverse law in the field: `v · v^(p^6 - 2) = 1` for nonzero `v`. -/
theorem toExt_fermatInverse_mul {v : F6} (hv : toExt v ≠ 0) :
    toExt (F6.mul v (Affine.fermatInverse v)) = 1 := by
  rw [toExt_mul, Affine.fermatInverse, toExt_pow, ← pow_succ']
  have h2 := two_le_prime_pow_six
  have : prime ^ 6 - 2 + 1 = prime ^ 6 - 1 := by omega
  rw [this]
  exact ext_pow_card_sub_one hv

/-- The Fermat inverse law on limb vectors: for based nonzero `v`, `mul v (fermatInverse v) = one`. -/
theorem fermatInverse_mul {v : F6} (hv : v.based prime = true) (hnz : v ≠ F6.zero) :
    F6.mul v (Affine.fermatInverse v) = F6.one :=
  eq_of_toExt_eq (mul_based _ _) one_based
    (by rw [toExt_fermatInverse_mul ((not_congr (toExt_eq_zero_iff hv)).2 hnz), toExt_one])

/-- The executable inverse is a genuine inverse on based nonzero inputs. -/
theorem inv?_mul {v : F6} (hv : v.based prime = true) (hnz : v ≠ F6.zero) :
    ∃ w, F6.inv? v = some w ∧ F6.mul v w = F6.one :=
  ⟨Affine.fermatInverse v, Affine.fermatInverse_boundary v hnz, fermatInverse_mul hv hnz⟩


namespace InverseUniqueness

/-! ## Uniqueness of the inverse

Hoon's `f6-inv` is a polynomial extended-Euclid computation.  Its correspondence with the Fermat
instance reduces to a single obligation: that it returns *some* based multiplicative inverse.  Any
such limb vector is limb-identical to `fermatInverse`. -/

theorem fermatInverse_based (v : F6) : (Affine.fermatInverse v).based prime = true :=
  pow_based v _

/-- Any based inverse of a based nonzero `v` is `fermatInverse v`. -/
theorem inverse_unique {v w : F6} (hv : v.based prime = true) (hw : w.based prime = true)
    (hnz : v ≠ F6.zero) (h : F6.mul v w = F6.one) : w = Affine.fermatInverse v := by
  have hv0 : toExt v ≠ 0 := (not_congr (toExt_eq_zero_iff hv)).2 hnz
  refine eq_of_toExt_eq hw (fermatInverse_based v) ?_
  have h1 : toExt v * toExt w = 1 := by rw [← toExt_mul, h, toExt_one]
  have h2 : toExt v * toExt (Affine.fermatInverse v) = 1 := by
    rw [← toExt_mul]
    exact toExt_fermatInverse_mul hv0
  exact mul_left_cancel₀ hv0 (h1.trans h2.symm)

end InverseUniqueness

end NockchainTx.Cheetah
