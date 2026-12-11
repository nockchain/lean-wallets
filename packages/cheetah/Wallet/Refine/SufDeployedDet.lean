import Wallet.Refine.SufDeployedFull
import Wallet.Refine.Renyi

/-!
# SUF-CMA of the deployed limb-hashing and deterministic-nonce signers

* `strongUnforgeableExperiment_prefixAdv`: the key-prefix wrapper is exact for SUF (the prefixed
  log is injective on pairs);
* `sufAdvantage_limb_le`: the SUF analogue of `KeyPrefixGame.advantage_limb_le` (the limb encoding
  hop is event-generic);
* `deployed_suf_cma_keyprefixed(_trunc)`: SUF analogue of the forking bound for `deployedLimb`;
* `deployed_det_suf_cma_closed`, `deployed_det_suf_cma_renyi`: SUF analogues of
  `SkFinder.deployed_det_euf_cma_closed` and `Renyi.deployed_det_euf_cma_renyi`. The deterministic
  nonce hops (`det_le_fresh_or_bad`, `max_ratio_trunc`, `renyi_trunc`) take an arbitrary transcript
  event and are applied to `strongWins`; the key-recovery term is the EUF advantage of `skFinder`
  with its existing forking bound, exactly as in the EUF statements.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec DiffieHellman FiatShamir Schnorr SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.SufDeployed

open Wallet.Refine.Deployed Wallet.Refine.KeyPrefixGame Wallet.Refine.Suf

section prefixing

variable {ι : Type} {spec : OracleSpec ι} {PK M SK S : Type}

theorem mem_prefixLog_pair_iff (pk : PK) (log : QueryLog (M →ₒ S)) (m : M) (σ : S) :
    (⟨(pk, m), σ⟩ : (_ : PK × M) × S) ∈ prefixLog pk log ↔ (⟨m, σ⟩ : (_ : M) × S) ∈ log := by
  simp only [prefixLog, List.mem_map]
  constructor
  · rintro ⟨⟨m', σ'⟩, h, he⟩
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at he
    obtain ⟨⟨-, rfl⟩, rfl⟩ := he
    exact h
  · intro h
    exact ⟨_, h, rfl⟩

open scoped Classical in
/-- **The key-prefix wrapper is exact for SUF.** -/
theorem strongUnforgeableExperiment_prefixAdv (alg : SignatureAlg (OracleComp spec) (PK × M) PK SK S)
    (adv : UnforgeableAdversary (keyPrefix alg)) :
    strongUnforgeableExperiment (⟨(prefixAdv adv).main⟩ : StrongUnforgeableAdversary alg) =
      strongUnforgeableExperiment (⟨adv.main⟩ : StrongUnforgeableAdversary (keyPrefix alg)) := by
  simp only [strongUnforgeableExperiment, prefixAdv, Wire.runWithSigningOracle_map,
    run_prefixImpl, bind_map_left]
  change alg.keygen >>= _ = alg.keygen >>= _
  refine bind_congr fun keys => bind_congr fun w => ?_
  simp [keyPrefix, signingLogContains, mem_prefixLog_pair_iff]

end prefixing

section game

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)

/-- **Game-level key prefixing, SUF.** -/
theorem sufAdvantage_limb_le (hinj : Function.Injective (limbs ptLimbs))
    (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) :
    strongUnforgeableAdvantage (ProbCompRuntime.rom (List L →ₒ Dig))
        (⟨adv.main⟩ : StrongUnforgeableAdversary (deployedLimb F G g encode ptLimbs)) ≤
      strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) (G × Msg L))
        (⟨(wrap F G g encode ptLimbs adv).main⟩ :
          StrongUnforgeableAdversary (model F G g encode (L := L))) := by
  have h1 := RandomOracleEncoding.prEvent_simulateQ_romImpl_run_unforgeableTranscriptExperiment_le
    (limbEncoding ptLimbs Dig) (sigAlg := keyPrefix (model F G g encode (L := L))) adv
    (Ek := fun _ => limbEncoding ptLimbs Dig) (fun _ _ => rfl) (fun z => z.strongWins = true)
  have h2 := strongUnforgeableAdvantage_rom_eq (hs := (Pt G L →ₒ Dig))
    (⟨(routed F G g encode ptLimbs adv).main⟩ :
      StrongUnforgeableAdversary (keyPrefix (model F G g encode (L := L))))
  have h3 : strongUnforgeableAdvantage
      (FiatShamir.runtime (Commit := G) (Chal := Dig) (G × Msg L))
      (⟨(wrap F G g encode ptLimbs adv).main⟩ :
        StrongUnforgeableAdversary (model F G g encode (L := L))) =
      strongUnforgeableAdvantage (ProbCompRuntime.rom (Pt G L →ₒ Dig))
        (⟨(routed F G g encode ptLimbs adv).main⟩ :
          StrongUnforgeableAdversary (keyPrefix (model F G g encode (L := L)))) := by
    rw [show FiatShamir.runtime (Commit := G) (Chal := Dig) (G × Msg L) =
      ProbCompRuntime.rom (Pt G L →ₒ Dig) from rom_decEq_congr _ _ _]
    simp only [strongUnforgeableAdvantage, wrap, strongUnforgeableExperiment_prefixAdv]
  rw [strongUnforgeableAdvantage_rom_eq, h3, h2]
  refine h1.trans (prEvent_mono _ _ _ ?_)
  exact fun z hz => hz.resolve_right (not_clash ptLimbs Dig hinj z.2)

/-- **SUF-CMA of the deployed limb-hashing scheme** (SUF analogue of
`deployed_euf_cma_keyprefixed`, same bound). -/
theorem deployed_suf_cma_keyprefixed [Fintype Dig] [Inhabited Dig]
    (hg : Function.Bijective (· • g : F → G)) (κ : ℕ)
    (hκ : ∀ c : F, (Finset.univ.filter fun d : Dig => encode d = c).card ≤ κ)
    (hlen : ∀ x, (ptLimbs x).length = 12) (hpt : Function.Injective ptLimbs)
    (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) (qS qH : ℕ)
    (hQ : adv.RomQueryBound qH qS) :
    let eps := strongUnforgeableAdvantage (ProbCompRuntime.rom (List L →ₒ Dig))
        (⟨adv.main⟩ : StrongUnforgeableAdversary (deployedLimb F G g encode ptLimbs)) -
      ((Fintype.card F : ℝ≥0∞)⁻¹ +
        (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((Fintype.card F : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Dig) ≤
      Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep F G g encode
        ((G × Msg L) × Option ℕ) (routeAdv (restrictedSigma F G g encode) (dlogGenerable F g)
          (G × Msg L) ⟨(reduce F G g encode (G × Msg L)
            ⟨(wrap F G g encode ptLimbs adv).main⟩).main⟩) (qH + qS))}[x = true] := by
  intro eps
  have h := deployed_suf_cma_full F G g encode (G × Msg L) hg κ hκ (wrap F G g encode ptLimbs adv)
    qS qH (signHashQueryBound_of_romQueryBound F G (romQueryBound_wrap F G g encode ptLimbs adv hQ))
  refine le_trans ?_ h
  have hle := sufAdvantage_limb_le F G g encode ptLimbs (limbs_injective ptLimbs hlen hpt) adv
  gcongr
  all_goals exact tsub_le_tsub_right hle _

end game

section trunc

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.MaxRatio Wallet.Refine.Nonce
  Wallet.Refine.NonceShared Wallet.Refine.NonceBad Wallet.Refine.SkFinder Wallet.Refine.Renyi

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

variable (G' : Type) [SampleableType (ZMod n)]
  [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
  [SampleableType Wallet.Refine.Dig]

/-- **SUF-CMA at the deployed `trunc-g-order` encoding**: `κ / |Dig| = 3 / p ^ 4`. -/
theorem deployed_suf_cma_keyprefixed_trunc [hn : Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (hpt : Function.Injective ptLimbs)
    (adv : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) :
    let eps := strongUnforgeableAdvantage
        (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨adv.main⟩ :
          StrongUnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs)) -
      ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
      Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
        Wallet.Refine.encode ((G' × Msg (Fin p)) × Option ℕ)
        (routeAdv (restrictedSigma (ZMod n) G' g' Wallet.Refine.encode)
          (dlogGenerable (ZMod n) g') (G' × Msg (Fin p))
          ⟨(reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs adv).main⟩).main⟩) (qH + qS))}[
              x = true] := by
  have h := deployed_suf_cma_keyprefixed (ZMod n) G' g' Wallet.Refine.encode ptLimbs hg (3 * p)
    Wallet.Refine.card_fibre_le hlen hpt adv qS qH hQ
  rw [Wallet.Refine.kappa_div_card, ZMod.card] at h
  exact h

/-- **SUF-CMA of the deployed deterministic-nonce scheme, closed** (SUF analogue of
`SkFinder.deployed_det_euf_cma_closed`). With `σ₀` the SUF-CMA advantage of `adv` against
`deployedDet`, `σ₂` the SUF-CMA advantage of the same program against `deployedLimb` and `ε_F` the
EUF-CMA advantage of `skFinder adv₂`:

1. `σ₀ ≤ ρ ^ qS · σ₂ + ρ ^ qS · ε_F`;
2. the SUF-CMA forking bound for `σ₂` (`dlogReductionSep` of `routeAdv (reduce (wrap adv₂))`);
3. the forking bound for `ε_F`, as in the EUF statement. -/
theorem deployed_det_suf_cma_closed [Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (hpt : Function.Injective ptLimbs) (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary
      (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := skFinder (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs adv₂
    let suf₂ := strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
      (⟨adv.main⟩ :
        StrongUnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := suf₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨adv.main⟩ : StrongUnforgeableAdversary
          (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs)) ≤
        Nonce.rho ^ qS * suf₂ + Nonce.rho ^ qS * epsF ∧
      e₂ * (e₂ / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode ((G' × Msg (Fin p)) × Option ℕ)
          (routeAdv (restrictedSigma (ZMod n) G' g' Wallet.Refine.encode)
            (dlogGenerable (ZMod n) g') (G' × Msg (Fin p))
            ⟨(reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
              ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs adv₂).main⟩).main⟩) (qH + qS))}[
                x = true] ∧
      eF * (eF / ((qH + 1 + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs advF).main⟩) (qH + 1 + qS))}[
              x = true] := by
  intro adv₂ advF suf₂ epsF e₂ eF
  have hcard : qS < Fintype.card (Msg (Fin p)) := by
    simpa [Msg, Fintype.card_fun, Fintype.card_fin] using hqS
  have hF := advq_le_skFinder (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen adv₂
    (fun pk => (hQ pk).2) hcard
  refine ⟨?_, deployed_suf_cma_keyprefixed_trunc G' g' hg ptLimbs hlen hpt adv₂ qS qH hQ,
    deployed_euf_cma_keyprefixed_trunc G' g' hg ptLimbs hlen hpt advF qS (qH + 1)
      (romQueryBound_skFinder (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs adv₂ hQ)⟩
  have h0 := det_le_fresh_or_bad (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen adv hD
    (fun z => z.strongWins = true)
  have h1 := max_ratio_trunc G' g' ptLimbs adv₂ qH qS hQ (fun z => z.1.strongWins = true)
  have hbad := bad_W1_le G' g' ptLimbs hlen skLimbs adv₂ qH qS hQ
  have hwin : Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
      (unforgeableTranscriptExperiment adv₂)).run ∅}[z.1.strongWins = true] = suf₂ :=
    (strongUnforgeableAdvantage_rom_eq (⟨adv.main⟩ :
      StrongUnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))).symm
  rw [strongUnforgeableAdvantage_rom_eq (⟨adv.main⟩ : StrongUnforgeableAdversary
    (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs))]
  refine h0.trans ((prEvent_or_le _ _ _).trans ?_)
  refine add_le_add (h1.trans (le_of_eq (by rw [hwin]))) (hbad.trans ?_)
  gcongr

/-- **SUF-CMA of the deployed deterministic-nonce scheme through order-2 Rényi** (SUF analogue of
`Renyi.deployed_det_euf_cma_renyi`): `σ₀ ^ 2 ≤ r2E ^ qS · (σ₂ + ε_F)`, with the SUF-CMA bound for
`σ₂` and the forking bound for `ε_F` as in `deployed_det_suf_cma_closed`. -/
theorem deployed_det_suf_cma_renyi [Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (hpt : Function.Injective ptLimbs) (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary
      (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := skFinder (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs adv₂
    let suf₂ := strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
      (⟨adv.main⟩ :
        StrongUnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := suf₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    strongUnforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (⟨adv.main⟩ : StrongUnforgeableAdversary
          (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs)) ^ 2 ≤
        r2E ^ qS * (suf₂ + epsF) ∧
      e₂ * (e₂ / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode ((G' × Msg (Fin p)) × Option ℕ)
          (routeAdv (restrictedSigma (ZMod n) G' g' Wallet.Refine.encode)
            (dlogGenerable (ZMod n) g') (G' × Msg (Fin p))
            ⟨(reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
              ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs adv₂).main⟩).main⟩) (qH + qS))}[
                x = true] ∧
      eF * (eF / ((qH + 1 + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs advF).main⟩) (qH + 1 + qS))}[
              x = true] := by
  intro adv₂ advF suf₂ epsF e₂ eF
  obtain ⟨-, h2, h3⟩ := deployed_det_suf_cma_closed G' g' hg ptLimbs hlen hpt skLimbs adv qS qH
    hQ hD hqS
  refine ⟨?_, h2, h3⟩
  have h0 := det_le_fresh_or_bad (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen adv hD
    (fun z => z.strongWins = true)
  have h1 := renyi_trunc G' g' ptLimbs adv₂ qH qS hQ
    (fun z => z.1.strongWins = true ∨
      ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome)
  have hcard : qS < Fintype.card (Msg (Fin p)) := by
    simpa [Msg, Fintype.card_fun, Fintype.card_fin] using hqS
  have hF := advq_le_skFinder (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen adv₂
    (fun pk => (hQ pk).2) hcard
  have hbad : Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
      (unforgeableTranscriptExperiment adv₂)).run ∅}[
        ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome] ≤ epsF := by
    refine le_trans (prEvent_mono _ _ (fun z => False ∨
      ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome) fun z h => Or.inr h) ?_
    refine ((bad_le_adv_queried (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen
      (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) ($ᵗ ZMod n)
      (sign_deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) rfl adv₂.main
      (fun _ => False)).trans (prEvent_mono _ _ _ fun z h => h.resolve_left id)).trans hF
  have hwin : Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
      (unforgeableTranscriptExperiment adv₂)).run ∅}[z.1.strongWins = true] = suf₂ :=
    (strongUnforgeableAdvantage_rom_eq (⟨adv.main⟩ :
      StrongUnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))).symm
  rw [strongUnforgeableAdvantage_rom_eq (⟨adv.main⟩ : StrongUnforgeableAdversary
    (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs))]
  calc _ ≤ _ := pow_le_pow_left₀ zero_le h0 2
    _ ≤ _ := h1
    _ ≤ r2E ^ qS * (suf₂ + epsF) := by
        gcongr
        refine (prEvent_or_le _ _ _).trans ?_
        rw [hwin]
        gcongr

end trunc

end Wallet.Refine.SufDeployed
