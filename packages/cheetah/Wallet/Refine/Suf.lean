import Wallet.Refine.SufCore
import Wallet.Sep.SchnorrSep

/-!
# SUF-CMA of Schnorr with the non-injective challenge encoding

Instantiates the generic SUF-CMA bound `Wallet.Refine.Suf.suf_cma_bound_sep` for VCVio's
restricted Schnorr protocol `Schnorr.restrictedSigma F G g encode` (the Cheetah challenge
`encode = trunc`, digests in a finite `Dig`), the SUF analogue of
`Wallet.Sep.SchnorrSep.schnorr_trunc_euf_cma` with the **same** bound:

* unique responses: `Schnorr.restrictedSigma_uniqueResponses` (from `hg` injective);
* verifying simulator: `restrictedSim_verifies` (`z • g - e • pk + e • pk = z • g`).

The named DLog reduction is `Wallet.Sep.SchnorrSep.dlogReductionSep` over tagged messages
`M × Option ℕ`, applied to the routed adversary `routeAdv adv` (see `SufCore`).
-/

set_option autoImplicit false

open OracleComp OracleSpec DiffieHellman FiatShamir Schnorr SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.Suf.SchnorrSuf

open Wallet.Sep.SchnorrSep Wallet.Refine.Suf

variable (F : Type) [Field F] [SampleableType F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]

/-- The restricted Schnorr simulator only outputs verifying transcripts. -/
theorem restrictedSim_verifies (g : G) (encode : Dig → F) :
    SimVerifies (restrictedSigma F G g encode) (restrictedSimTranscript F G g encode) := by
  intro pk t ht
  simp only [restrictedSimTranscript, support_bind, support_uniformSample, Set.mem_univ,
    support_pure, Set.iUnion_true, Set.mem_iUnion, Set.mem_singleton_iff] at ht
  obtain ⟨c, z, rfl⟩ := ht
  simp [restrictedSigma, SigmaProtocol.restrictChallenges,
    ChallengeVerifyProtocol.restrictChallenges, sigma]

variable [Fintype F] [DecidableEq F]

/-- **SUF-CMA of Schnorr with a non-injective challenge encoding.** With `ε` the SUF-CMA advantage
in the random-oracle runtime (uniform digests in `Dig`), `ε' := ε - qS (qS + qH) / |F|` and `κ`
a bound on the fibres of `encode`,
`ε' (ε' / (qH + 1) - κ / |Dig|) ≤ Pr[dlogReductionSep (routeAdv adv) solves DLog]`. -/
theorem schnorr_trunc_suf_cma [Fintype Dig] [Inhabited Dig] (g : G)
    (hg : Function.Bijective (· • g : F → G))
    (encode : Dig → F) (κ : ℕ)
    (hκ : ∀ c : F, (Finset.univ.filter fun d : Dig => encode d = c).card ≤ κ)
    (M : Type) [DecidableEq M]
    (adv : StrongUnforgeableAdversary (scheme F G g encode M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := Dig)
      (S' := G × F) (oa := adv.main pk) qS qH) :
    let eps :=
      strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M) adv -
      ((qS : ℝ≥0∞) * (qS + qH) * ((Fintype.card F : ℝ≥0∞)⁻¹))
    eps * (eps / (qH + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Dig) ≤
      Pr{let x ← dlogExperiment g (dlogReductionSep F G g encode (M × Option ℕ)
        (routeAdv (restrictedSigma F G g encode) (dlogGenerable F g) M adv) qH)}[x = true] := by
  let : Fintype G := Fintype.ofBijective _ hg
  have hred := suf_cma_bound_sep
    (restrictedSigma F G g encode) (dlogGenerable F g) M encode κ
    (restrictedSigma_speciallySoundSep F G g encode) hκ
    (restrictedSimTranscript F G g encode)
    0 (restrictedSigma_hvzk_zero F G g encode)
    ((Fintype.card F : ℝ≥0∞)⁻¹)
    (restrictedSigma_simCommitPredictability F G g hg encode)
    (restrictedSigma_uniqueResponses F G g encode hg.1)
    (restrictedSim_verifies F G g encode)
    adv qS qH hQ
  simp only [mul_zero, zero_add] at hred ⊢
  exact hred.trans (le_of_eq (hardRelationExperiment_dlogGenerable_eq_dlogExperiment F G g hg
    (Wallet.Sep.cmaReductionSep (restrictedSigma F G g encode) (dlogGenerable F g) (M × Option ℕ)
      encode (restrictedSimTranscript F G g encode)
      (routeAdv (restrictedSigma F G g encode) (dlogGenerable F g) M adv) qH)))

end Wallet.Refine.Suf.SchnorrSuf
