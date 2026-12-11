/-
  Adapted from VCVio (https://github.com/Verified-zkEVM/VCVio, commit aae1c9cb),
  files VCVio/Schemes/Schnorr/{SigmaProtocol,Signature}.lean. License: Apache-2.0.
  Upstream copyright: Copyright (c) 2026 Quang Dao. All rights reserved. Released under Apache 2.0
  license as described in the LICENSE file of VCVio.
  Modified from the original: the declarations marked "adapted from" below are copies restated for the
  separated special soundness of `Wallet.Sep` (challenge encoding `encode : Dig → F` that need not be
  injective); they live in namespace `Wallet.Sep.SchnorrSep`.
-/
import Wallet.Sep.SecuritySep
import VCVio.Schemes.Schnorr.ChallengeRestriction
import VCVio.Schemes.Schnorr.Signature

/-!
# Schnorr with a non-injective challenge encoding: EUF-CMA (part 2)

Instantiates `Wallet.Sep.euf_cma_bound_sep` for VCVio's `Schnorr.restrictedSigma F G g encode`
(VCVio aae1c9cb `VCVio/Schemes/Schnorr/ChallengeRestriction.lean:46`), with the random oracle
answering uniformly in a finite digest type `Dig` and the scheme using `encode : Dig → F`
(for Cheetah: `Dig = Fin 5 → ZMod p`, `encode = trunc`). No injectivity is assumed: the
fibre bound `κ` of `encode` enters the bound as `κ / |Dig|`.

The four obligations at this level:
* `sep_sound`  : `restrictedSigma_speciallySoundSep` (from `Schnorr.sigma_speciallySound`);
* fibre bound  : the hypothesis `hκ` of `schnorr_trunc_euf_cma`;
* `sim_perfect`: `restrictedSigma_hvzk_zero` (shape bridge from `Schnorr.restrictedSigma_hvzk`);
* `sim_commit` : `restrictedSigma_simCommitPredictability` at `β = 1/|F|`.
-/

open OracleComp OracleSpec DiffieHellman FiatShamir Schnorr
open scoped ENNReal

namespace Wallet.Sep.SchnorrSep

variable (F : Type) [Field F] [SampleableType F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]

omit [SampleableType Dig] in
/-- `sep_sound`: the restricted Schnorr protocol is specially sound on challenges whose
encodings differ. -/
theorem restrictedSigma_speciallySoundSep (g : G) (encode : Dig → F) :
    (restrictedSigma F G g encode).SpeciallySoundSep encode :=
  fun x pc c₁ c₂ p₁ p₂ hne hv₁ hv₂ w hw =>
    sigma_speciallySound F G g x pc (encode c₁) (encode c₂) p₁ p₂ hne hv₁ hv₂ w hw

/-- `sim_perfect`: the restricted simulator is perfect, in the `σ.HVZK sim 0` shape consumed by
`euf_cma_bound_sep`. -/
theorem restrictedSigma_hvzk_zero (g : G) (encode : Dig → F) :
    (restrictedSigma F G g encode).HVZK (restrictedSimTranscript F G g encode) 0 := by
  refine (ChallengeVerifyProtocol.perfectHVZK_iff_hvzk_zero _ _).mp ?_
  intro pk sk hsk
  let : MeasurableSpace F := ⊤
  let : MeasurableSpace Dig := ⊤
  let : MeasurableSpace G := ⊤
  exact EvalDistEq.of_evalDist_eq
    (restrictedSigma_hvzk F G g encode pk sk (of_decide_eq_true hsk))

/-- `sim_commit`: the restricted simulator's commitment `z • g - encode c • pk` is uniform on `G`
for each `c`, so any fixed commitment has probability `1/|F|`.
-- adapted from VCVio aae1c9cb VCVio/Schemes/Schnorr/SigmaProtocol.lean:192
-- (`sigma_simCommitPredictability`), Apache-2.0 -/
theorem restrictedSigma_simCommitPredictability [Fintype F] (g : G)
    (hg : Function.Bijective (· • g : F → G)) (encode : Dig → F) :
    (restrictedSigma F G g encode).simCommitPredictability
      (restrictedSimTranscript F G g encode) ((Fintype.card F : ℝ≥0∞)⁻¹) := by
  classical
  let : Fintype G := Fintype.ofBijective _ hg
  intro pk c₀
  have hcard_FG : Fintype.card G = Fintype.card F := (Fintype.card_of_bijective hg).symm
  have h_inner : ∀ c : Dig,
      Pr{let z ← $ᵗ F}[z • g - encode c • pk = c₀] = (Fintype.card F : ℝ≥0∞)⁻¹ := fun c =>
    (SampleableType.prEvent_uniformSample_comp_of_bijective
      (f := fun z : F => z • g - encode c • pk)
      ((Equiv.subRight (encode c • pk)).bijective.comp hg) (· = c₀)).trans
      ((SampleableType.prEvent_uniformSample_eq_singleton c₀).trans (by rw [hcard_FG]))
  refine prEvent_bind_le_of_forall_le ($ᵗ Dig) _ (fun t : G × Dig × F => t.1 = c₀) fun c => ?_
  simpa only [prEvent_norm] using (h_inner c).le

variable [Fintype F] [DecidableEq F]

-- adapted from VCVio aae1c9cb VCVio/Schemes/Schnorr/Signature.lean:143
-- (`hardRelationExperiment_dlogGenerable_eq_dlogExperiment`, private there), Apache-2.0
omit [SampleableType G] [Fintype F] in
theorem hardRelationExperiment_dlogGenerable_eq_dlogExperiment
    (g : G) (hg : Function.Bijective (· • g : F → G))
    (red : G → ProbComp F) :
    Pr{let x ← hardRelationExperiment (dlogGenerable F g) red}[x = true] =
    Pr{let x ← dlogExperiment g (fun _ pk => red pk)}[x = true] := by
  rw [show Pr{let x ← hardRelationExperiment (dlogGenerable F g) red}[x = true] =
      Pr{let y ← (do
        let x ← $ᵗ F
        let w ← red (x • g)
        pure (decide (w • g = x • g)))}[y = true] by
    simp [hardRelationExperiment, dlogGenerable]]
  simp [dlogExperiment, prEvent_norm, hg.1.eq_iff]

/-- The Fiat-Shamir signature built from the restricted Schnorr protocol: the random oracle
returns a digest `d : Dig`, the scheme uses `encode d : F`. -/
abbrev scheme (g : G) (encode : Dig → F) (M : Type) [DecidableEq M] :=
  FiatShamir.inROM (restrictedSigma F G g encode) (dlogGenerable F g) M

/-- The named DLog reduction: the separated Fiat-Shamir witness finder `cmaReductionSep` for the
restricted Schnorr protocol and simulator, run on the challenge public key. -/
def dlogReductionSep (g : G) (encode : Dig → F) (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (scheme F G g encode M)) (qH : ℕ) :
    DLogAdversary F G :=
  fun _ pk => cmaReductionSep (restrictedSigma F G g encode) (dlogGenerable F g) M encode
    (restrictedSimTranscript F G g encode) adv qH pk

/-- **EUF-CMA of Schnorr with a non-injective challenge encoding (Pointcheval-Stern).**
With `ε` the EUF-CMA advantage in the random-oracle runtime (uniform digests in `Dig`),
`ε' := ε - qS (qS + qH) / |F|` and `κ` a bound on the fibres of `encode`,
`ε' (ε' / (qH + 1) - κ / |Dig|) ≤ Pr[dlogReductionSep … solves DLog]`. -/
theorem schnorr_trunc_euf_cma [Fintype Dig] [Inhabited Dig] (g : G)
    (hg : Function.Bijective (· • g : F → G))
    (encode : Dig → F) (κ : ℕ)
    (hκ : ∀ c : F, (Finset.univ.filter fun d : Dig => encode d = c).card ≤ κ)
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (scheme F G g encode M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := Dig)
      (S' := G × F) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * ((Fintype.card F : ℝ≥0∞)⁻¹))
    eps * (eps / (qH + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Dig) ≤
      Pr{let x ← dlogExperiment g (dlogReductionSep F G g encode M adv qH)}[x = true] := by
  have hred := euf_cma_bound_sep
    (restrictedSigma F G g encode) (dlogGenerable F g) M encode κ
    (restrictedSigma_speciallySoundSep F G g encode) hκ
    (restrictedSimTranscript F G g encode)
    (ζ_zk := 0) (restrictedSigma_hvzk_zero F G g encode)
    (β := (Fintype.card F : ℝ≥0∞)⁻¹)
    (restrictedSigma_simCommitPredictability F G g hg encode)
    adv qS qH hQ
  simp only [mul_zero, zero_add] at hred ⊢
  exact hred.trans (le_of_eq (hardRelationExperiment_dlogGenerable_eq_dlogExperiment F G g hg
    (cmaReductionSep (restrictedSigma F G g encode) (dlogGenerable F g) M encode
      (restrictedSimTranscript F G g encode) adv qH)))

end Wallet.Sep.SchnorrSep
