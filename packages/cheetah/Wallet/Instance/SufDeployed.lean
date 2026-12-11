import Wallet.Instance.Euf
import Wallet.Instance.EufRenyi
import Wallet.Refine.SufDeployedDet

/-!
# SUF-CMA of the deployed Cheetah signer at the real curve

`SufDeployed.deployed_suf_cma_keyprefixed_trunc`, `deployed_det_suf_cma_closed` and
`deployed_det_suf_cma_renyi` instantiated at the Cheetah group `G = ⟨g⟩` exactly as the EUF
statements of `Instance/Euf.lean` and `Instance/EufRenyi.lean`: strong unforgeability (VCVio
`strongUnforgeableAdvantage`, pair freshness) with the same bounds, the forking bound for the
uniform-nonce term `σ₂` being against `dlogReductionSep` over tagged messages applied to
`routeAdv (reduce (wrap adv₂))`. The key-recovery term `ε_F` is the EUF advantage of `skFinder`
with its existing bound.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg DiffieHellman Schnorr
open scoped ENNReal

namespace Wallet.Instance

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared
  Wallet.Refine.Renyi Wallet.Refine.Suf Wallet.Refine.SufDeployed

variable [SampleableType Wallet.Refine.Dig]

/-- **SUF-CMA of the deployed Cheetah limb-hashing signer** (SUF-CMA at the real curve). -/
theorem cheetah_suf_cma
    (adv : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) :
    let eps := strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨adv.main⟩ :
          StrongUnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)) -
      ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
      Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
        Wallet.Refine.encode ((G × Msg (Fin p)) × Option ℕ)
        (routeAdv (restrictedSigma (ZMod n) G g Wallet.Refine.encode) (dlogGenerable (ZMod n) g)
          (G × Msg (Fin p)) ⟨(Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode
            (G × Msg (Fin p)) ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs adv).main⟩).main⟩)
        (qH + qS))}[x = true] :=
  deployed_suf_cma_keyprefixed_trunc G g smul_g_bijective ptLimbs ptLimbs_length
    ptLimbs_injective adv qS qH hQ

/-- **SUF-CMA of the deployed deterministic-nonce Cheetah signer, closed form** (SUF analogue of
`cheetah_det_euf_cma_closed`). -/
theorem cheetah_det_suf_cma_closed (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := Wallet.Refine.SkFinder.skFinder (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs adv₂
    let suf₂ := strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
      (⟨adv.main⟩ :
        StrongUnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs))
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := suf₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨adv.main⟩ : StrongUnforgeableAdversary
          (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs)) ≤
        Wallet.Refine.Nonce.rho ^ qS * suf₂ + Wallet.Refine.Nonce.rho ^ qS * epsF ∧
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
  deployed_det_suf_cma_closed G g smul_g_bijective ptLimbs ptLimbs_length ptLimbs_injective
    skLimbs adv qS qH hQ hD hqS

/-- **SUF-CMA of the deployed deterministic-nonce Cheetah signer through order-2 Rényi** (SUF
analogue of `cheetah_det_euf_cma_closed_renyi`): `σ₀ ² ≤ R₂ ^ qS · (σ₂ + ε_F)`. -/
theorem cheetah_det_suf_cma_closed_renyi (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := Wallet.Refine.SkFinder.skFinder (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs adv₂
    let suf₂ := strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
      (⟨adv.main⟩ :
        StrongUnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs))
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := suf₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨adv.main⟩ : StrongUnforgeableAdversary
          (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs)) ^ 2 ≤
        r2E ^ qS * (suf₂ + epsF) ∧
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
  deployed_det_suf_cma_renyi G g smul_g_bijective ptLimbs ptLimbs_length ptLimbs_injective
    skLimbs adv qS qH hQ hD hqS

/-- **At the deployed secret-key encoding** (`Followup.deployedSkLimbs`), part 1 of
`cheetah_det_suf_cma_closed_renyi`. -/
theorem cheetah_det_suf_cma_closed_renyi_deployed
    (adv : UnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs
      Wallet.Followup.deployedSkLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨adv.main⟩ : StrongUnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode
          ptLimbs Wallet.Followup.deployedSkLimbs)) ^ 2 ≤
      r2E ^ qS *
        (strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
            (⟨adv.main⟩ :
              StrongUnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)) +
          unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
            (Wallet.Refine.SkFinder.skFinder (ZMod n) G g Wallet.Refine.encode ptLimbs
              Wallet.Followup.deployedSkLimbs ⟨adv.main⟩)) :=
  (cheetah_det_suf_cma_closed_renyi Wallet.Followup.deployedSkLimbs adv qS qH hQ hD hqS).1

/-- **The hypotheses of the SUF statements are satisfiable**: they apply to `oneSignAdvV1` (one
signing query, no hash query) at the deployed secret-key encoding. -/
theorem cheetah_det_suf_cma_closed_renyi_inhabited (m₀ m₁ : Msg (Fin p)) :
    strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨(oneSignAdvV1 Wallet.Followup.deployedSkLimbs m₀ m₁).main⟩ :
          StrongUnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs
            Wallet.Followup.deployedSkLimbs)) ^ 2 ≤
      r2E ^ 1 *
        (strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
            (⟨(oneSignAdvV1 Wallet.Followup.deployedSkLimbs m₀ m₁).main⟩ :
              StrongUnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs)) +
          unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
            (Wallet.Refine.SkFinder.skFinder (ZMod n) G g Wallet.Refine.encode ptLimbs
              Wallet.Followup.deployedSkLimbs
              ⟨(oneSignAdvV1 Wallet.Followup.deployedSkLimbs m₀ m₁).main⟩)) :=
  cheetah_det_suf_cma_closed_renyi_deployed (oneSignAdvV1 Wallet.Followup.deployedSkLimbs m₀ m₁)
    1 0 (oneSignAdvV1_bound _ m₀ m₁) (oneSignAdvV1_distinct _ m₀ m₁)
    (Nat.one_lt_pow (by norm_num) (by unfold Wallet.Cheetah.p; norm_num))

end Wallet.Instance
