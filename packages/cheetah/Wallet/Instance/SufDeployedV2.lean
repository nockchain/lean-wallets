import Wallet.Instance.EufV2
import Wallet.Refine.SufDeployedV2

/-!
# SUF-CMA of the opt-in v2 Cheetah signer at the real curve (v2)

`SufDeployed.det_suf_cma_v2` at the Cheetah group with the v2 tags `1`, `2`, as
`cheetah_det_euf_cma_v2`; vacuity check on `oneSignAdv`.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg DiffieHellman Schnorr
open scoped ENNReal

namespace Wallet.Instance

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared
  Wallet.Refine.NonceV2 Wallet.Refine.NonceSharedV2 Wallet.Refine.NonceV2Euf Wallet.Refine.Suf
  Wallet.Refine.SufDeployed

variable [SampleableType Wallet.Refine.Dig]

/-- **SUF-CMA of the opt-in v2 deterministic Cheetah signer** (real curve):
`σ₀ ≤ σ₂ + ε_F + qS · n / p¹⁰` with the SUF-CMA bound for `σ₂` and the forking bound for `ε_F`. -/
theorem cheetah_det_suf_cma_v2 (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary
      (deployedDetV2 (ZMod n) G g Wallet.Refine.encode encodeV2 ptLimbs skLimbs tagV2₀ tagV2₁))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := skFinderV2 (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs tagV2₀ tagV2₁ adv₂
    let suf₂ := strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
      (⟨adv.main⟩ :
        StrongUnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs))
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := suf₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨adv.main⟩ : StrongUnforgeableAdversary (deployedDetV2 (ZMod n) G g Wallet.Refine.encode
          encodeV2 ptLimbs skLimbs tagV2₀ tagV2₁)) ≤
        suf₂ + epsF + qS * ((n : ℝ≥0∞) / (N : ℝ≥0∞)) ∧
      e₂ * (e₂ / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
          Wallet.Refine.encode ((G × Msg (Fin p)) × Option ℕ)
          (routeAdv (restrictedSigma (ZMod n) G g Wallet.Refine.encode)
            (dlogGenerable (ZMod n) g) (G × Msg (Fin p))
            ⟨(Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode (G × Msg (Fin p))
              ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs adv₂).main⟩).main⟩) (qH + qS))}[
                x = true] ∧
      eF * (eF / ((qH + 1 + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
          Wallet.Refine.encode (G × Msg (Fin p))
          (Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode (G × Msg (Fin p))
            ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs advF).main⟩) (qH + 1 + qS))}[
              x = true] :=
  det_suf_cma_v2 G g smul_g_bijective ptLimbs ptLimbs_length ptLimbs_injective skLimbs tagV2₀
    tagV2₁ tagV2_ne adv qS qH hQ hD hqS

/-- **The hypotheses of `cheetah_det_suf_cma_v2` are satisfiable** (`oneSignAdv`, `qS = 1`,
`qH = 0`). -/
theorem cheetah_det_suf_cma_v2_inhabited (skLimbs : ZMod n → Fin 8 → Fin p)
    (m₀ m₁ : Msg (Fin p)) :
    strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨(oneSignAdv skLimbs m₀ m₁).main⟩ : StrongUnforgeableAdversary (deployedDetV2 (ZMod n) G g
          Wallet.Refine.encode encodeV2 ptLimbs skLimbs tagV2₀ tagV2₁)) ≤
      strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
          (⟨(oneSignAdv skLimbs m₀ m₁).main⟩ :
            StrongUnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)) +
        unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
          (skFinderV2 (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs tagV2₀ tagV2₁
            ⟨(oneSignAdv skLimbs m₀ m₁).main⟩) +
        ((1 : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) / (N : ℝ≥0∞)) :=
  (cheetah_det_suf_cma_v2 skLimbs (oneSignAdv skLimbs m₀ m₁) 1 0
    (oneSignAdv_bound skLimbs m₀ m₁) (oneSignAdv_distinct skLimbs m₀ m₁)
    (Nat.one_lt_pow (by norm_num) (by unfold Wallet.Cheetah.p; norm_num))).1

end Wallet.Instance
