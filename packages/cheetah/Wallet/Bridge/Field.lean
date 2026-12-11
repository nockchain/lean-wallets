import Wallet.Instance.Limbs
import Wallet.Cheetah.Curve

/-!
# Bridge, part 1: our `F6` arithmetic is the reference `F6` arithmetic

## Gaps and how each is closed

| gap | how | size |
|---|---|---|
| (1) `F6` ops agree | `conv : Wallet.Cheetah.F6 → NockchainTx.Cheetah.F6` (field-wise). `add`, `scal`, `zero`, `one`: `rfl`. `neg`/`sub`: one limb lemma (`(p - a % p) % p = negB a`). `mul`: our fold unfolds by `rfl` to an explicit schoolbook form; `toExt` of it is the product (same `linear_combination` as the reference `toExt_mul`), then `eq_of_toExt_eq` on based outputs. `pow`: strong induction through `toExt`. `inv`: the reference executable inverse is *also* Fermat (`Affine.fermatInverse = F6.pow v (prime^6-2)`), so `conv (inv f) = fermatInverse (conv f)` holds for **every** input, not only nonzero/based ones. | ~150 |
| (2) constants | `Curve.b` ↦ `curveB`, `gen` ↦ `generator`, `id` ↦ `Affine.identity`, `n = groupOrder`, `p = prime`: all `rfl`. | ~15 |
| (3) curve ops | `convPt`; `chDouble`/`chAdd` give `.ok (convPt _)` for the reference `doubleWith`/`addWith fermatInverse`. Our code is total (`inv 0 = 0`); the reference returns an arithmetic error on a zero denominator, which on based **on-curve** inputs never happens (char ≠ 2 for doubling; `x₁ = x₂ ⇒ y₁ = ±y₂` from the curve equation for addition). Then `curveRel_add/double` and an induction mirroring `curveRel_scalarLoop` give `CurveRel (convPt (chScal k P)) (k • A)`. | ~200 |
| (4) payoff | `verifyStrict` ⇒ the Mathlib relation `s • g = R + c • A`, `A ≠ 0`, `n • A = 0`, `R ≠ 0`, `c = trunc(H(xy R ++ xy pk ++ m))` with `xy` = `pointLimbs` (Instance/Limbs). Needs `onCurve ⇒ Nonsingular`: discriminant `-16 (4 + 27 b²) ≠ 0`, shown by `toExt` of a based nonzero limb vector. **Derivable (superseded):** `pk ∈ G = zmultiples g` from `[n] pk = O` is `Wallet.Torsion.nTorsion_iff`, proved via the cardinality bound `two_card_lt_sq` (`2(p^6+1) < n^2`, `card_point_le`) — NO cofactor-coprimality fact needed (an order-`n` point outside `⟨G⟩` would give `n^2 > card E` distinct points). The earlier 'needs cofactor prime to n' note is stale. | ~150 |

No kernel evaluation of curve arithmetic anywhere: only the reference certificates and structural lemmas.
-/

set_option autoImplicit false

namespace Wallet.Bridge

open NockchainTx.Cheetah NockchainTx.Canonical.V1

/-- Our limb vector as the reference limb vector (same six limbs, same order). -/
def conv (f : Wallet.Cheetah.F6) : NockchainTx.Cheetah.F6 :=
  { limb0 := f.a0, limb1 := f.a1, limb2 := f.a2, limb3 := f.a3, limb4 := f.a4, limb5 := f.a5 }

theorem conv_injective : Function.Injective conv := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [conv, Belt6.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

theorem conv_inj {f g : Wallet.Cheetah.F6} : conv f = conv g ↔ f = g :=
  ⟨fun h => conv_injective h, fun h => h ▸ rfl⟩

/-! ## Limb-level agreement -/

theorem fp_neg_eq (a : Nat) : Wallet.Cheetah.Fp.neg a = F6.negB a := by
  show (prime - a % prime) % prime = if a % prime = 0 then 0 else prime - a % prime
  split_ifs with h
  · rw [h, Nat.sub_zero, Nat.mod_self]
  · have := Nat.mod_lt a prime_pos
    exact Nat.mod_eq_of_lt (by omega)

theorem conv_zero : conv Wallet.Cheetah.F6.zero = F6.zero := rfl

theorem conv_one : conv Wallet.Cheetah.F6.one = F6.one := rfl

theorem conv_add (f g : Wallet.Cheetah.F6) :
    conv (Wallet.Cheetah.F6.add f g) = F6.add (conv f) (conv g) := rfl

theorem conv_scal (c : Nat) (f : Wallet.Cheetah.F6) :
    conv (Wallet.Cheetah.F6.scal c f) = F6.scale c (conv f) := rfl

theorem conv_neg (f : Wallet.Cheetah.F6) :
    conv (Wallet.Cheetah.F6.neg f) = F6.neg (conv f) := by
  simp only [conv, Wallet.Cheetah.F6.neg, F6.neg, fp_neg_eq]

theorem conv_sub (f g : Wallet.Cheetah.F6) :
    conv (Wallet.Cheetah.F6.sub f g) = F6.sub (conv f) (conv g) := by
  simp only [conv, Wallet.Cheetah.F6.sub, Wallet.Cheetah.F6.add, Wallet.Cheetah.F6.neg, F6.sub,
    fp_neg_eq]
  rfl

/-! ## Multiplication -/

/-- Our fold-based schoolbook product, unfolded (by `rfl`). -/
theorem mul_eq (f g : Wallet.Cheetah.F6) : Wallet.Cheetah.F6.mul f g =
    ⟨(0 + f.a0 * g.a0 + 7 * (0 + f.a1 * g.a5 + f.a2 * g.a4 + f.a3 * g.a3 + f.a4 * g.a2
        + f.a5 * g.a1)) % prime,
     (0 + f.a0 * g.a1 + f.a1 * g.a0 + 7 * (0 + f.a2 * g.a5 + f.a3 * g.a4 + f.a4 * g.a3
        + f.a5 * g.a2)) % prime,
     (0 + f.a0 * g.a2 + f.a1 * g.a1 + f.a2 * g.a0 + 7 * (0 + f.a3 * g.a5 + f.a4 * g.a4
        + f.a5 * g.a3)) % prime,
     (0 + f.a0 * g.a3 + f.a1 * g.a2 + f.a2 * g.a1 + f.a3 * g.a0 + 7 * (0 + f.a4 * g.a5
        + f.a5 * g.a4)) % prime,
     (0 + f.a0 * g.a4 + f.a1 * g.a3 + f.a2 * g.a2 + f.a3 * g.a1 + f.a4 * g.a0
        + 7 * (0 + f.a5 * g.a5)) % prime,
     (0 + f.a0 * g.a5 + f.a1 * g.a4 + f.a2 * g.a3 + f.a3 * g.a2 + f.a4 * g.a1 + f.a5 * g.a0
        + 7 * 0) % prime⟩ := rfl

theorem toExt_conv_mul (f g : Wallet.Cheetah.F6) :
    toExt (conv (Wallet.Cheetah.F6.mul f g)) = toExt (conv f) * toExt (conv g) := by
  have hr := root_pow_six
  rw [mul_eq]
  simp only [toExt_expand, conv, ext_natCast_mod]
  push_cast
  linear_combination
    (-((f.a1 : Ext) * g.a5 + (f.a2 : Ext) * g.a4 + (f.a3 : Ext) * g.a3
        + (f.a4 : Ext) * g.a2 + (f.a5 : Ext) * g.a1)
      - ((f.a2 : Ext) * g.a5 + (f.a3 : Ext) * g.a4 + (f.a4 : Ext) * g.a3
        + (f.a5 : Ext) * g.a2) * AdjoinRoot.root sextic
      - ((f.a3 : Ext) * g.a5 + (f.a4 : Ext) * g.a4 + (f.a5 : Ext) * g.a3)
        * AdjoinRoot.root sextic ^ 2
      - ((f.a4 : Ext) * g.a5 + (f.a5 : Ext) * g.a4) * AdjoinRoot.root sextic ^ 3
      - ((f.a5 : Ext) * g.a5) * AdjoinRoot.root sextic ^ 4) * hr

theorem conv_mul_based (f g : Wallet.Cheetah.F6) :
    (conv (Wallet.Cheetah.F6.mul f g)).based prime = true := by
  rw [mul_eq]
  simp [conv, Belt6.based, Nat.mod_lt _ prime_pos]

theorem conv_mul (f g : Wallet.Cheetah.F6) :
    conv (Wallet.Cheetah.F6.mul f g) = F6.mul (conv f) (conv g) :=
  eq_of_toExt_eq (conv_mul_based f g) (mul_based _ _) (by rw [toExt_conv_mul, toExt_mul])

theorem conv_square (f : Wallet.Cheetah.F6) :
    conv (Wallet.Cheetah.F6.square f) = F6.square (conv f) := conv_mul f f

/-! ## Powers and the inverse -/

theorem powBy_spec (b : Wallet.Cheetah.F6) (e : Nat) :
    (conv (Wallet.Cheetah.F6.pow b e)).based prime = true ∧
      toExt (conv (Wallet.Cheetah.F6.pow b e)) = toExt (conv b) ^ e := by
  induction e using Nat.strong_induction_on generalizing b with
  | _ e ih =>
    unfold Wallet.Cheetah.F6.pow
    rw [Wallet.Cheetah.powBy]
    by_cases h0 : e = 0
    · simp only [h0, ↓reduceDIte, pow_zero, conv_one, toExt_one, one_based, and_self]
    · simp only [h0, ↓reduceDIte]
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num)
      obtain ⟨-, hr⟩ := ih (e / 2) hlt (Wallet.Cheetah.F6.mul b b)
      unfold Wallet.Cheetah.F6.pow at hr
      rw [toExt_conv_mul, ← sq, ← pow_mul] at hr
      split_ifs with hodd
      · refine ⟨conv_mul_based _ _, ?_⟩
        rw [toExt_conv_mul, hr, ← pow_succ']
        congr 1
        omega
      · refine ⟨(ih (e / 2) hlt (Wallet.Cheetah.F6.mul b b)).1, ?_⟩
        · rw [hr]
          congr 1
          omega

theorem conv_pow (b : Wallet.Cheetah.F6) (e : Nat) :
    conv (Wallet.Cheetah.F6.pow b e) = F6.pow (conv b) e :=
  eq_of_toExt_eq (powBy_spec b e).1 (pow_based _ _) (by rw [(powBy_spec b e).2, toExt_pow])

/-- **Our Fermat inverse is the reference executable inverse**, on every input (both are
`a ^ (p^6 - 2)`; on `0` both return `0`). -/
theorem conv_inv (f : Wallet.Cheetah.F6) :
    conv (Wallet.Cheetah.F6.inv f) = Affine.fermatInverse (conv f) :=
  conv_pow f _

/-- On nonzero inputs both are the field inverse. -/
theorem toExt_conv_inv {f : Wallet.Cheetah.F6} (hf : toExt (conv f) ≠ 0) :
    toExt (conv (Wallet.Cheetah.F6.inv f)) = (toExt (conv f))⁻¹ := by
  rw [conv_inv, toExt_fermatInverse hf]

theorem conv_div (f g : Wallet.Cheetah.F6) :
    conv (Wallet.Cheetah.F6.div f g) = F6.mul (conv f) (Affine.fermatInverse (conv g)) := by
  rw [Wallet.Cheetah.F6.div, conv_mul, conv_inv]

/-! ## Constants -/

theorem conv_b : conv Wallet.Cheetah.Curve.b = curveB := rfl

theorem p_eq_prime : Wallet.Cheetah.p = prime := rfl

theorem n_eq_groupOrder : Wallet.Cheetah.Curve.n = groupOrder := rfl

end Wallet.Bridge
