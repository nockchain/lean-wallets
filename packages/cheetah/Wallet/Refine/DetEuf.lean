import Wallet.Refine.NonceShared

/-!
# EUF-CMA of the deployed deterministic-nonce signer (nonce reduction step 3)

Composition of the three hops, at the deployed parameters (limbs `Fin p`, digests
`Fin 5 → Fin p`, scalars `ZMod n`):

* W0 → W1, `NonceShared.det_le_fresh_or_bad` (distinct signing messages):
  `Pr[win | W0] ≤ Pr[win ∨ BAD | W1] ≤ Pr[win | W1] + Pr[BAD | W1]`;
* W1 → W2, `MaxRatio.max_ratio_trunc`: `Pr[win | W1] ≤ ρ ^ qS · Pr[win | W2]`,
  `ρ = 3 n / p ^ 4` (`Nonce.rho_eq`; `1.4407 < ρ < 1.441`, `Nonce.rho_bounds`);
* W2 = `deployedLimb`, EUF-CMA at the deployed encoding,
  `KeyPrefixGame.deployed_euf_cma_keyprefixed_trunc`.

`deployed_det_euf_cma` states both parts: the advantage `ε₀` of a forger against the deployed
deterministic signer satisfies `ε₀ ≤ ρ ^ qS · ε₂ + Pr[BAD | W1]`, where `ε₂` is the advantage of
the same program against `deployedLimb`, and `ε₂` satisfies the forking bound against the
named DLog reduction. The key-recovery term `Pr[BAD | W1]` is left explicit (its bound via
`skFinder` is not proved here).

Scope (labels): the hypotheses `SignDistinct` (no repeated signing message) and
`ptLimbs` injective of length 12 are carried; `skLimbs : ZMod n → Fin 8 → Fin p` is an arbitrary
8-limb encoding of the secret key (no property of it is used).
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg DiffieHellman
open scoped ENNReal

namespace Wallet.Refine.DetEuf

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio
  Wallet.Refine.NonceShared

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

variable (G' : Type) [SampleableType (ZMod n)]
  [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
  [SampleableType Wallet.Refine.Dig]

/-- **EUF-CMA of the deployed deterministic-nonce scheme** (nonce reduction composed with the forking bound). For a
forger `adv` against `deployedDet` (nonce digest read off the shared limb oracle at
`xy pk ++ m ++ skLimbs sk`) with at most `qS` signing and `qH` hash queries and pairwise
distinct signing messages:

1. `ε₀ ≤ ρ ^ qS · ε₂ + Pr[BAD | W1]`, with `ε₀` its advantage, `ε₂` the advantage of the same
   program against `deployedLimb`, `ρ = Nonce.rho = 3 n / p ^ 4`, and `BAD` the event that the
   final limb cache of W1 (fresh digest per signature) answers a nonce point of the true key;
2. with `ε := ε₂ - (1/n + qS (2 qS + qH) / n)`:
   `ε (ε / (qH + qS + 1) - 3 / p ^ 4) ≤ Pr[the named reduction solves DLog]` (forking bound). -/
theorem deployed_det_euf_cma [Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (hpt : Function.Injective ptLimbs) (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary
      (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk)) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv₂
    let eps := eps₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ≤
        Nonce.rho ^ qS * eps₂ +
          Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
              (unforgeableTranscriptExperiment
                (sigAlg := freshNonce (ZMod n) G' g' Wallet.Refine.encode ptLimbs)
                ⟨adv.main⟩)).run ∅}[
            ∃ m, (z.2 (Nonce.nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome] ∧
      eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs adv₂).main⟩) (qH + qS))}[
              x = true] := by
  intro adv₂ eps₂ eps
  refine ⟨?_, deployed_euf_cma_keyprefixed_trunc G' g' hg ptLimbs hlen hpt adv₂ qS qH hQ⟩
  have h0 := det_le_fresh_or_bad (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen adv hD
    (fun z => z.wins = true)
  have h1 := max_ratio_trunc G' g' ptLimbs adv₂ qH qS hQ (fun z => z.1.wins = true)
  rw [unforgeableAdvantage_rom_eq]
  change _ ≤ Nonce.rho ^ qS * unforgeableAdvantage _ adv₂ + _
  rw [unforgeableAdvantage_rom_eq]
  refine h0.trans ((prEvent_or_le _ _ _).trans ?_)
  gcongr

end Wallet.Refine.DetEuf
