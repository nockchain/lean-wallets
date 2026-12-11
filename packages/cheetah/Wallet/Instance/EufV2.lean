import Wallet.Instance.Euf
import Wallet.Refine.NonceV2Euf

/-!
# EUF-CMA of the opt-in v2 Cheetah signer at the real curve

`NonceV2Euf.det_euf_cma_v2` at the Cheetah group `G = ⟨g⟩` (as `cheetah_det_euf_cma_closed` for
v1), with the deployed point encoding `ptLimbs` and the v2 tags `1`, `2` (the leading limbs of
`SchnorrV2.v2Input`, `tagV2_val`). The bound has **no `ρ ^ qS` factor**:
`ε₀ ≤ ε₂ + ε_F + qS · n / p¹⁰`, and `qS · n / p¹⁰ < 2⁻³⁰⁰` for `qS ≤ 2⁴⁰` (`qS_mul_tv_lt`).

Vacuity: `oneSignAdv` (one signing query, no hash query) satisfies every hypothesis
(`RomQueryBound 0 1`, `SignDistinct`, `1 < p⁵`), and `cheetah_det_euf_cma_v2_inhabited` applies the
theorem to it; `tagV2_ne` discharges `t₀ ≠ t₁`. The conclusion is not trivial: its nonce term is
below `2⁻³⁰⁰` for every realistic `qS`, and `ε₂`, `ε_F` are advantages of named programs bounded by
the forking lemma against named DLog reductions.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg DiffieHellman
open scoped ENNReal

namespace Wallet.Instance

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared
  Wallet.Refine.NonceV2 Wallet.Refine.NonceSharedV2 Wallet.Refine.NonceV2Euf

/-- The v2 tags as base-field limbs: `1` and `2`. -/
def tagV2₀ : Fin p := ⟨1, by unfold Wallet.Cheetah.p; norm_num⟩
def tagV2₁ : Fin p := ⟨2, by unfold Wallet.Cheetah.p; norm_num⟩

theorem tagV2_ne : tagV2₀ ≠ tagV2₁ := Fin.ne_of_val_ne (by decide)

/-- The typed tags are the executable ones (`SchnorrV2.tag0 = 1`, `SchnorrV2.tag1 = 2`). -/
theorem tagV2_val : tagV2₀.val = SchnorrV2.tag0 ∧ tagV2₁.val = SchnorrV2.tag1 := ⟨rfl, rfl⟩

variable [SampleableType Wallet.Refine.Dig]

/-- **EUF-CMA of the opt-in v2 deterministic Cheetah signer, closed, with no `ρ ^ qS`** (real
curve). For forgers with pairwise distinct signing messages and `qS < p⁵`:
`ε₀ ≤ ε₂ + ε_F + qS · n / p¹⁰`, and both `ε₂` (the same program against `deployedLimb`) and `ε_F`
(`skFinderV2`, `qH + 1` hash queries) satisfy the forking bound against their named DLog reductions
in `G`. -/
theorem cheetah_det_euf_cma_v2 (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary
      (deployedDetV2 (ZMod n) G g Wallet.Refine.encode encodeV2 ptLimbs skLimbs tagV2₀ tagV2₁))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := skFinderV2 (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs tagV2₀ tagV2₁ adv₂
    let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv₂
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := eps₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ≤
        eps₂ + epsF + qS * ((n : ℝ≥0∞) / (N : ℝ≥0∞)) ∧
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
  det_euf_cma_v2 G g smul_g_bijective ptLimbs ptLimbs_length ptLimbs_injective skLimbs tagV2₀
    tagV2₁ tagV2_ne adv qS qH hQ hD hqS

/-! ## Vacuity: the hypotheses are satisfiable -/

/-- A forger making one signing query (on `m₀`) and no hash query, then outputting `m₁`. -/
noncomputable def oneSignAdv (skLimbs : ZMod n → Fin 8 → Fin p) (m₀ m₁ : Msg (Fin p)) :
    UnforgeableAdversary
      (deployedDetV2 (ZMod n) G g Wallet.Refine.encode encodeV2 ptLimbs skLimbs tagV2₀ tagV2₁) where
  main _ := (fun σ => (m₁, σ)) <$>
    (liftM (((unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) +
      (Msg (Fin p) →ₒ (ZMod n × ZMod n))).query (.inr m₀)) : OracleComp _ (ZMod n × ZMod n))

theorem oneSignAdv_bound (skLimbs : ZMod n → Fin 8 → Fin p) (m₀ m₁ : Msg (Fin p)) :
    (oneSignAdv skLimbs m₀ m₁).RomQueryBound 0 1 := by
  intro pk
  refine ⟨?_, ?_⟩ <;>
    simp [oneSignAdv, isQueryBoundP_map_iff, isQueryBoundP_query_iff, IsHashQuery, IsSignQuery]

theorem oneSignAdv_distinct (skLimbs : ZMod n → Fin 8 → Fin p) (m₀ m₁ : Msg (Fin p)) :
    ∀ pk, SignDistinct ((oneSignAdv skLimbs m₀ m₁).main pk) := by
  intro pk
  simp [SignDistinct, oneSignAdv, isQueryBound_map_iff, isQueryBound_query_iff, signFresh]

/-- **The hypotheses of `cheetah_det_euf_cma_v2` are satisfiable**: the theorem applies to
`oneSignAdv` (`qS = 1`, `qH = 0`). -/
theorem cheetah_det_euf_cma_v2_inhabited (skLimbs : ZMod n → Fin 8 → Fin p) (m₀ m₁ : Msg (Fin p)) :
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (oneSignAdv skLimbs m₀ m₁) ≤
      unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
          (⟨(oneSignAdv skLimbs m₀ m₁).main⟩ :
            UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)) +
        unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
          (skFinderV2 (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs tagV2₀ tagV2₁
            ⟨(oneSignAdv skLimbs m₀ m₁).main⟩) +
        ((1 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) / (N : ℝ≥0∞)) :=
  (cheetah_det_euf_cma_v2 skLimbs (oneSignAdv skLimbs m₀ m₁) 1 0
    (oneSignAdv_bound skLimbs m₀ m₁) (oneSignAdv_distinct skLimbs m₀ m₁)
    (Nat.one_lt_pow (by norm_num) (by unfold Wallet.Cheetah.p; norm_num))).1

end Wallet.Instance
