import Wallet.Refine.SufDeployedDet
import Wallet.Refine.NonceV2Euf

/-!
# SUF-CMA of the opt-in v2 deterministic signer (v2)

SUF analogue of `NonceV2Euf.det_euf_cma_v2`: the v2 hops (`det_le_fresh_or_bad_v2`,
`fresh_v2_le_uniform`) take an arbitrary transcript event and are applied to `strongWins`; the
uniform-nonce term is bounded by SUF-CMA (`deployed_suf_cma_keyprefixed_trunc`), the key-finder
term is the EUF advantage of `skFinderV2` with its existing forking bound.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec SignatureAlg DiffieHellman Schnorr
open scoped ENNReal

namespace Wallet.Refine.SufDeployed

open Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio Wallet.Refine.Nonce
  Wallet.Refine.NonceShared Wallet.Refine.NonceBad Wallet.Refine.SkFinder
  Wallet.Refine.NonceV2 Wallet.Refine.NonceSharedV2 Wallet.Refine.NonceV2Euf Wallet.Refine.Suf

section trunc

open Wallet.Cheetah Wallet.Cheetah.Curve

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

variable (G' : Type) [SampleableType (ZMod n)]
  [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
  [SampleableType Wallet.Refine.Dig]

/-- **SUF-CMA of the v2 deterministic signer, closed, with no `ρ ^ qS`** (SUF analogue of
`det_euf_cma_v2`): `σ₀ ≤ σ₂ + ε_F + qS · n / p¹⁰`, with the SUF-CMA bound for `σ₂` and the EUF-CMA
bound for `ε_F = Adv^EUF(skFinderV2 adv₂)`. -/
theorem det_suf_cma_v2 [Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (hpt : Function.Injective ptLimbs) (skLimbs : ZMod n → Fin 8 → Fin p) (t₀ t₁ : Fin p)
    (ht : t₀ ≠ t₁)
    (adv : UnforgeableAdversary
      (deployedDetV2 (ZMod n) G' g' Wallet.Refine.encode encodeV2 ptLimbs skLimbs t₀ t₁))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := skFinderV2 (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs t₀ t₁ adv₂
    let suf₂ := strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
      (⟨adv.main⟩ :
        StrongUnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := suf₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨adv.main⟩ : StrongUnforgeableAdversary (deployedDetV2 (ZMod n) G' g'
          Wallet.Refine.encode encodeV2 ptLimbs skLimbs t₀ t₁)) ≤
        suf₂ + epsF + qS * ((n : ℝ≥0∞) / (N : ℝ≥0∞)) ∧
      e₂ * (e₂ / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode ((G' × Msg (Fin p)) × Option ℕ)
          (routeAdv (restrictedSigma (ZMod n) G' g' Wallet.Refine.encode)
            (dlogGenerable (ZMod n) g') (G' × Msg (Fin p))
            ⟨(Wallet.Refine.Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
              ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs adv₂).main⟩).main⟩) (qH + qS))}[
                x = true] ∧
      eF * (eF / ((qH + 1 + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Wallet.Refine.Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs advF).main⟩) (qH + 1 + qS))}[
              x = true] := by
  intro adv₂ advF suf₂ epsF e₂ eF
  have hcard : qS < Fintype.card (Msg (Fin p)) := by
    simpa [Msg, Fintype.card_fun, Fintype.card_fin] using hqS
  refine ⟨?_, deployed_suf_cma_keyprefixed_trunc G' g' hg ptLimbs hlen hpt adv₂ qS qH hQ,
    deployed_euf_cma_keyprefixed_trunc G' g' hg ptLimbs hlen hpt advF qS (qH + 1)
      (romQueryBound_skFinderV2 (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs t₀ t₁ adv₂ hQ)⟩
  have h0 := det_le_fresh_or_bad_v2 (ZMod n) G' g' Wallet.Refine.encode encodeV2 ptLimbs skLimbs
    t₀ t₁ hlen ht adv hD (fun z => z.strongWins = true)
  have h1 := fresh_v2_le_uniform G' g' ptLimbs adv₂ qH qS hQ (fun z => z.1.strongWins = true ∨
    ∃ b m, (z.2 (pt2 ptLimbs t₀ t₁ z.1.pk (skLimbs z.1.sk) b m)).isSome)
  have h2 := bad2_le_adv_queried (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs t₀ t₁ hlen
    (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) ($ᵗ ZMod n)
    (sign_deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) rfl adv.main (fun _ => False)
  have h3 := advq2_le_skFinderV2 (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs t₀ t₁ hlen
    adv₂ (fun pk => (hQ pk).2) hcard
  have hbad : Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment adv₂)).run ∅}[
        ∃ b m, (z.2 (pt2 ptLimbs t₀ t₁ z.1.pk (skLimbs z.1.sk) b m)).isSome] ≤ epsF :=
    (prEvent_mono _ _ _ fun z h => Or.inr h).trans
      (h2.trans ((prEvent_mono _ _ _ fun z h => h.resolve_left id).trans h3))
  have hwin : Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment adv₂)).run ∅}[z.1.strongWins = true] = suf₂ :=
    (strongUnforgeableAdvantage_rom_eq (⟨adv.main⟩ :
      StrongUnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))).symm
  rw [strongUnforgeableAdvantage_rom_eq (⟨adv.main⟩ : StrongUnforgeableAdversary
    (deployedDetV2 (ZMod n) G' g' Wallet.Refine.encode encodeV2 ptLimbs skLimbs t₀ t₁))]
  refine h0.trans (h1.trans ?_)
  gcongr
  exact (prEvent_or_le _ _ _).trans (add_le_add hwin.le hbad)

end trunc

end Wallet.Refine.SufDeployed
