import Wallet.Instance.Limbs
import Wallet.Refine.DetEuf
import Wallet.Refine.SkFinder

/-!
# EUF-CMA of the deployed Cheetah signer at the real curve

`KeyPrefixGame.deployed_euf_cma_keyprefixed_trunc` and `DetEuf.deployed_det_euf_cma` instantiated
at the Cheetah group `G = ⟨g⟩` in Mathlib's Weierstrass point group (the reference `cheetahCurve`,
`generatorCurvePoint`, exact order `groupOrder`), scalars `ZMod n` with `n` prime by the reference
certificate, and the deployed point encoding `ptLimbs` (12 limbs, identity as `(0, 1)`). No
abstract group, no primality binder, no encoding hypothesis is left.

Scope (labels): the group is the reference Mathlib model; our executable `Wallet.Cheetah.Curve` spec is a
separate transcription, not bridged to it here (the reference `CurveRel` bridges its own executable
`AffinePoint` evaluator to this model). The samplers on `ZMod n` and `G` are the ones in
`Group.lean` (any uniform sampler would do; the statements are about the uniform distribution).
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg DiffieHellman
open scoped ENNReal

namespace Wallet.Instance

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared

variable [SampleableType Wallet.Refine.Dig]

/-- **EUF-CMA of the deployed Cheetah limb-hashing signer** (EUF-CMA bound at the real curve). For a forger
against the deployed scheme over `G = ⟨g⟩ ≤ E(F_p⁶)` (random oracle on limb lists, hash input
`xy R ++ xy pk ++ m`) making `qS` signing and `qH` hash queries, with `ε` its advantage and
`ε' := ε - (1/n + qS (2 qS + qH) / n)`:
`ε' (ε' / (qH + qS + 1) - 3 / p⁴) ≤ Pr[the named reduction of wrap adv solves DLog in G]`. -/
theorem cheetah_euf_cma
    (adv : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) :
    let eps := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv -
      ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
      Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
        Wallet.Refine.encode (G × Msg (Fin p))
        (Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode (G × Msg (Fin p))
          ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs adv).main⟩) (qH + qS))}[x = true] :=
  deployed_euf_cma_keyprefixed_trunc G g smul_g_bijective ptLimbs ptLimbs_length
    ptLimbs_injective adv qS qH hQ

/-- **EUF-CMA of the deployed deterministic-nonce Cheetah signer** (nonce reduction + forking bound at the real
curve), for forgers with pairwise distinct signing messages; `skLimbs` is any 8-limb secret-key
encoding. Part 1: `ε₀ ≤ ρ ^ qS · ε₂ + Pr[BAD | W1]`; part 2: the forking bound for `ε₂`. -/
theorem cheetah_det_euf_cma (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk)) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv₂
    let eps := eps₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ≤
        Wallet.Refine.Nonce.rho ^ qS * eps₂ +
          Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
              (unforgeableTranscriptExperiment
                (sigAlg := freshNonce (ZMod n) G g Wallet.Refine.encode ptLimbs)
                ⟨adv.main⟩)).run ∅}[
            ∃ m, (z.2 (Wallet.Refine.Nonce.nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome] ∧
      eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
          Wallet.Refine.encode (G × Msg (Fin p))
          (Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode (G × Msg (Fin p))
            ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs adv₂).main⟩) (qH + qS))}[
              x = true] :=
  Wallet.Refine.DetEuf.deployed_det_euf_cma G g smul_g_bijective ptLimbs ptLimbs_length
    ptLimbs_injective skLimbs adv qS qH hQ hD

/-- **EUF-CMA of the deployed deterministic-nonce Cheetah signer, closed form** (nonce reduction with the
key-recovery term bounded by the named `skFinder`, at the real curve). For forgers with pairwise
distinct signing messages and `qS < p⁵`: `ε₀ ≤ ρ ^ qS · ε₂ + ρ ^ qS · ε_F`, and both `ε₂` (the
same program against `deployedLimb`) and `ε_F` (`skFinder`, `qH + 1` hash queries) satisfy the
forking bound against their named DLog reductions in `G`. -/
theorem cheetah_det_euf_cma_closed (skLimbs : ZMod n → Fin 8 → Fin p)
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
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ≤
        Wallet.Refine.Nonce.rho ^ qS * eps₂ + Wallet.Refine.Nonce.rho ^ qS * epsF ∧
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
  Wallet.Refine.SkFinder.deployed_det_euf_cma_closed G g smul_g_bijective ptLimbs ptLimbs_length
    ptLimbs_injective skLimbs adv qS qH hQ hD hqS

end Wallet.Instance
