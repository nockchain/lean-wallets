import Wallet.Refine.Renyi
import Wallet.Followup.SkLimbs

/-!
# EUF-CMA of the deployed v1 Cheetah signer through order-2 Rényi

`Renyi.deployed_det_euf_cma_renyi` at the Cheetah group `G = ⟨g⟩` (as `cheetah_det_euf_cma_closed`):
`ε₀ ² ≤ R₂ ^ qS · (ε₂ + ε_F)`, `R₂ = n (9 m + 4 (n - m)) / p ^ 8 ≈ 1.0174` exact, i.e.
`ε₀ ≤ √(R₂ ^ qS · (ε₂ + ε_F))`. Against `ρ ^ qS · (ε₂ + ε_F)` (`ρ ≈ 1.441`, 0.527 bits per
signature) this pays 0.0249 bits per signature but takes a square root of the whole bound.

Thresholds (kernel facts on closed forms, each one cross-multiplied `ℕ` inequality; the exact
thresholds were first computed in exact integer arithmetic):
* `r2_pow_lt_two64` / `r2_pow_ge_two64`: `R₂ ^ qS < 2 ^ 64` exactly for `qS ≤ 2571`
  (the max-ratio factor passes `2 ^ 64` at `qS = 122`);
* `r2_floor_lt_one` / `r2_floor_ge_one`: at `qH = 2 ^ 64`, `R₂ ^ qS · (qH + qS + 1) · 3 / p ^ 4 < 1`
  exactly for `qS ≤ 7650` (the max-ratio analogue fails from `qS = 362`);
* `renyi_loss_lt_two64`, `renyi_floor_lt` (`ℝ≥0∞` corollaries, every `qS` below the threshold).

Vacuity: `oneSignAdvV1` (one signing query, no hash query) satisfies every hypothesis;
`cheetah_det_euf_cma_closed_renyi_inhabited` applies the theorem to it.

Scope (labels): as `cheetah_det_euf_cma_closed` (single user, `SignDistinct`, `qS < p ^ 5`,
running time not modelled). "Non-vacuous" is measured as follows: against the EUF-CMA bound
floor `(qH + qS + 1) · 3 / p ^ 4` that `ε₂` and `ε_F` cannot go below in the forking bound
(*stated* convention, not a theorem about `ε₂`).
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg DiffieHellman
open scoped ENNReal

namespace Wallet.Instance

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared
  Wallet.Refine.Renyi

/-! ## Thresholds on closed forms -/

section thresholds

open Wallet.Refine.NonceDist

set_option exponentiation.threshold 8000 in
/-- `R₂ ^ 2571 < 2 ^ 64`. -/
theorem r2_pow_lt_two64 : r2Num ^ 2571 < 2 ^ 64 * r2Den ^ 2571 := by
  unfold r2Num r2Den m n p; norm_num

set_option exponentiation.threshold 8000 in
/-- `R₂ ^ 2572 ≥ 2 ^ 64`: 2571 is exact. -/
theorem r2_pow_ge_two64 : 2 ^ 64 * r2Den ^ 2572 ≤ r2Num ^ 2572 := by
  unfold r2Num r2Den m n p; norm_num

set_option exponentiation.threshold 8000 in
/-- `R₂ ^ 7650 · (2 ^ 64 + 7650 + 1) · 3 / p ^ 4 < 1`. -/
theorem r2_floor_lt_one :
    r2Num ^ 7650 * (3 * (2 ^ 64 + 7650 + 1)) < r2Den ^ 7650 * p ^ 4 := by
  unfold r2Num r2Den m n p; norm_num

set_option exponentiation.threshold 8000 in
/-- `R₂ ^ 7651 · (2 ^ 64 + 7651 + 1) · 3 / p ^ 4 ≥ 1`: 7650 is exact. -/
theorem r2_floor_ge_one :
    r2Den ^ 7651 * p ^ 4 ≤ r2Num ^ 7651 * (3 * (2 ^ 64 + 7651 + 1)) := by
  unfold r2Num r2Den m n p; norm_num

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

theorem r2E_pow (q : ℕ) : r2E ^ q = ((r2Num ^ q : ℕ) : ℝ≥0∞) / ((r2Den ^ q : ℕ) : ℝ≥0∞) := by
  rw [r2E, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]; push_cast; rfl

/-- **The Rényi loss stays below `2 ^ 64` for `qS ≤ 2571`.** -/
theorem renyi_loss_lt_two64 {qS : ℕ} (hq : qS ≤ 2571) : r2E ^ qS < 2 ^ 64 := by
  have hden : r2Den ^ 2571 ≠ 0 := pow_ne_zero _ r2Den_pos.ne'
  calc r2E ^ qS ≤ r2E ^ 2571 := pow_le_pow_right₀ one_le_r2E hq
    _ < 2 ^ 64 := by
      rw [r2E_pow, ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hden))
        (Or.inl (ENNReal.natCast_ne_top _))]
      exact_mod_cast r2_pow_lt_two64

/-- **The Rényi bound is non-vacuous up to `qS = 7650`** at `qH ≤ 2 ^ 64`:
`R₂ ^ qS · (qH + qS + 1) · 3 / p ^ 4 < 1` (so `√(R₂ ^ qS · ε)` is nontrivial at the forking-bound floor). -/
theorem renyi_floor_lt {qS qH : ℕ} (hq : qS ≤ 7650) (hH : qH ≤ 2 ^ 64) :
    r2E ^ qS * (((qH + qS + 1) * 3 : ℕ) / (p : ℝ≥0∞) ^ 4) < 1 := by
  have hden : r2Den ^ 7650 * p ^ 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ r2Den_pos.ne') (pow_ne_zero _ Wallet.Refine.p_pos.ne')
  have h1 : r2E ^ qS ≤ r2E ^ 7650 := pow_le_pow_right₀ one_le_r2E hq
  have h2 : (((qH + qS + 1) * 3 : ℕ) : ℝ≥0∞) ≤ ((3 * (2 ^ 64 + 7650 + 1) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : (qH + qS + 1) * 3 ≤ 3 * (2 ^ 64 + 7650 + 1))
  calc r2E ^ qS * (((qH + qS + 1) * 3 : ℕ) / (p : ℝ≥0∞) ^ 4)
      ≤ r2E ^ 7650 * (((3 * (2 ^ 64 + 7650 + 1) : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) ^ 4) := by
        gcongr
    _ = ((r2Num ^ 7650 * (3 * (2 ^ 64 + 7650 + 1)) : ℕ) : ℝ≥0∞) /
          ((r2Den ^ 7650 * p ^ 4 : ℕ) : ℝ≥0∞) := by
        have hd0 : ((r2Den ^ 7650 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast pow_ne_zero _ r2Den_pos.ne'
        rw [r2E_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, Nat.cast_mul (r2Den ^ 7650),
          ENNReal.mul_inv (Or.inl hd0) (Or.inl (ENNReal.natCast_ne_top _))]
        push_cast; ring
    _ < 1 := by
        rw [ENNReal.div_lt_iff (Or.inl (by exact_mod_cast hden))
          (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
        exact_mod_cast r2_floor_lt_one

end thresholds

/-! ## The theorem at the real curve -/

variable [SampleableType Wallet.Refine.Dig]

/-- **EUF-CMA of the deployed deterministic-nonce Cheetah signer through order-2 Rényi** (
real curve). For forgers with pairwise distinct signing messages and `qS < p⁵`:
`ε₀ ² ≤ R₂ ^ qS · (ε₂ + ε_F)` with the exact `R₂ = r2E = n (9 m + 4 (n - m)) / p ^ 8`, and both
`ε₂` (the same program against `deployedLimb`) and `ε_F` (`skFinder`, `qH + 1` hash queries)
satisfy the forking bound against their named DLog reductions in `G`. -/
theorem cheetah_det_euf_cma_closed_renyi (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := Wallet.Refine.SkFinder.skFinder (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs adv₂
    let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv₂
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := eps₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ^ 2 ≤
        r2E ^ qS * (eps₂ + epsF) ∧
      e₂ * (e₂ / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
          Wallet.Refine.encode (G × Msg (Fin p))
          (Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode (G × Msg (Fin p))
            ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs adv₂).main⟩) (qH + qS))}[
              x = true] ∧
      eF * (eF / ((qH + 1 + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
          Wallet.Refine.encode (G × Msg (Fin p))
          (Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode (G × Msg (Fin p))
            ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs advF).main⟩) (qH + 1 + qS))}[
              x = true] :=
  deployed_det_euf_cma_renyi G g smul_g_bijective ptLimbs ptLimbs_length ptLimbs_injective skLimbs
    adv qS qH hQ hD hqS

/-- **At the deployed secret-key encoding** (`Followup.deployedSkLimbs`, 8 limbs of 32 bits). -/
theorem cheetah_det_euf_cma_closed_renyi_deployed
    (adv : UnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs
      Wallet.Followup.deployedSkLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ^ 2 ≤
      r2E ^ qS *
        (unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
            (⟨adv.main⟩ :
              UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)) +
          unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
            (Wallet.Refine.SkFinder.skFinder (ZMod n) G g Wallet.Refine.encode ptLimbs
              Wallet.Followup.deployedSkLimbs ⟨adv.main⟩)) :=
  (cheetah_det_euf_cma_closed_renyi Wallet.Followup.deployedSkLimbs adv qS qH hQ hD hqS).1

/-! ## Vacuity: the hypotheses are satisfiable -/

/-- A forger against the deployed v1 signer making one signing query (on `m₀`) and no hash query,
then outputting `m₁`. -/
noncomputable def oneSignAdvV1 (skLimbs : ZMod n → Fin 8 → Fin p) (m₀ m₁ : Msg (Fin p)) :
    UnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs) where
  main _ := (fun σ => (m₁, σ)) <$>
    (liftM (((unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) +
      (Msg (Fin p) →ₒ (ZMod n × ZMod n))).query (.inr m₀)) : OracleComp _ (ZMod n × ZMod n))

theorem oneSignAdvV1_bound (skLimbs : ZMod n → Fin 8 → Fin p) (m₀ m₁ : Msg (Fin p)) :
    (oneSignAdvV1 skLimbs m₀ m₁).RomQueryBound 0 1 := by
  intro pk
  refine ⟨?_, ?_⟩ <;>
    simp [oneSignAdvV1, isQueryBoundP_map_iff, isQueryBoundP_query_iff, IsHashQuery, IsSignQuery]

theorem oneSignAdvV1_distinct (skLimbs : ZMod n → Fin 8 → Fin p) (m₀ m₁ : Msg (Fin p)) :
    ∀ pk, SignDistinct ((oneSignAdvV1 skLimbs m₀ m₁).main pk) := by
  intro pk
  simp [SignDistinct, oneSignAdvV1, isQueryBound_map_iff, isQueryBound_query_iff, signFresh]

/-- **The hypotheses of `cheetah_det_euf_cma_closed_renyi` are satisfiable**: the theorem applies
to `oneSignAdvV1` (`qS = 1`, `qH = 0`) at the deployed secret-key encoding. -/
theorem cheetah_det_euf_cma_closed_renyi_inhabited (m₀ m₁ : Msg (Fin p)) :
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (oneSignAdvV1 Wallet.Followup.deployedSkLimbs m₀ m₁) ^ 2 ≤
      r2E ^ 1 *
        (unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
            (⟨(oneSignAdvV1 Wallet.Followup.deployedSkLimbs m₀ m₁).main⟩ :
              UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)) +
          unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
            (Wallet.Refine.SkFinder.skFinder (ZMod n) G g Wallet.Refine.encode ptLimbs
              Wallet.Followup.deployedSkLimbs
              ⟨(oneSignAdvV1 Wallet.Followup.deployedSkLimbs m₀ m₁).main⟩)) :=
  cheetah_det_euf_cma_closed_renyi_deployed (oneSignAdvV1 Wallet.Followup.deployedSkLimbs m₀ m₁)
    1 0 (oneSignAdvV1_bound _ m₀ m₁) (oneSignAdvV1_distinct _ m₀ m₁)
    (Nat.one_lt_pow (by norm_num) (by unfold Wallet.Cheetah.p; norm_num))

end Wallet.Instance
