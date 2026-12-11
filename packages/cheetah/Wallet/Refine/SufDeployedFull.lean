import Wallet.Refine.SufDeployed

/-!
# SUF-CMA of the deployed form with every term explicit (part 2)

SUF analogues of the three hops of `Full.deployed_euf_cma_full`:

* `sufAdvantage_withNonzeroKey_le`: nonzero keys cost at most `1 / |F|` (as
  `Keygen.unforgeableAdvantage_withNonzeroKey_le`);
* `sufAdvantage_direct_eq`: the direct signer has the deployed SUF advantage (as
  `Signer.unforgeableAdvantage_direct_eq`: the transcript distributions agree);
* `SufDeployed.sufAdvantage_le`: deployed `(c, s)` form → model `(R, z)` form.

`deployed_suf_cma_full` composes them with `SchnorrSuf.schnorr_trunc_suf_cma` (same bound as the
EUF statement); `deployed_suf_cma_full_trunc` instantiates the deployed `trunc` encoding.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec DiffieHellman FiatShamir Schnorr SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.SufDeployed

open Wallet.Refine.Deployed Wallet.Refine.Signer Wallet.Refine.Keygen Wallet.Refine.Full
  Wallet.Refine.Suf

section keygen

variable {F : Type} [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable {G : Type} [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (M : Type) [DecidableEq M]

variable {S : Type} (alg : SignatureAlg (OracleComp (unifSpec + (M × G →ₒ Dig))) M G F S)

/-- The SUF advantage of an experiment that starts by a lifted key generation is an average over
keys. -/
theorem sufAdvantage_eq_bind (hdec : DecidableEq (M × G)) {alg' : SignatureAlg
      (OracleComp (unifSpec + (M × G →ₒ Dig))) M G F S}
    (adv' : StrongUnforgeableAdversary alg') (gen : ProbComp (G × F))
    (K : G × F → OracleComp (unifSpec + (M × G →ₒ Dig)) Bool)
    (hexp : strongUnforgeableExperiment adv' = monadLift gen >>= K) :
    strongUnforgeableAdvantage (ProbCompRuntime.rom (M × G →ₒ Dig) ∅) adv' =
      Pr{let b ← (gen >>= fun z => (simulateQ (M × G →ₒ Dig).romImpl (K z)).run' ∅)}[
        b = true] := by
  rw [strongUnforgeableAdvantage, ProbCompRuntime.rom_evalDist, hexp, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind]
  rw [show (monadLift gen : OracleComp (unifSpec + (M × G →ₒ Dig)) (G × F)) = liftM gen from rfl,
    simulateQ_romImpl_liftM_run, bind_map_left, ← prEvent_eq_evalDist_singleton]
  simp only [StateT.run'_eq, map_bind]

/-- **Nonzero keys cost at most `1 / |F|`** (SUF). -/
theorem sufAdvantage_withNonzeroKey_le
    (hkg : alg.keygen = monadLift (dlogGenerable F g).gen) (adv : StrongUnforgeableAdversary alg) :
    strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
        (⟨adv.main⟩ : StrongUnforgeableAdversary (withNonzeroKey (g := g) (M := M) alg)) ≤
      strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M) adv +
        (Fintype.card F : ℝ≥0∞)⁻¹ := by
  simp only [FiatShamir.runtime, FiatShamir.runtimeWithCache]
  rw [sufAdvantage_eq_bind M _ adv _ _ (by rw [strongUnforgeableExperiment, hkg]),
    sufAdvantage_eq_bind M _
      (⟨adv.main⟩ : StrongUnforgeableAdversary (withNonzeroKey (g := g) (M := M) alg)) _ _ rfl]
  simp only [dlogGenerable, bind_assoc, pure_bind, bind_map_left,
    withNonzeroKey_runWithSigningOracle, withNonzeroKey_verify]
  rw [prEvent_bind_eq_sum_fintype, prEvent_bind_eq_sum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton]
  refine le_trans ?_ (sum_nonzero_le (F := F) _ fun _ => prEvent_le_one _)
  exact le_of_eq (Finset.sum_congr rfl fun x _ => rfl)

end keygen

section full

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) (M : Type) [DecidableEq M]

/-- The deployed and direct schemes have the same SUF-CMA advantage. -/
theorem sufAdvantage_direct_eq (adv : UnforgeableAdversary (deployed F G g encode M)) :
    strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
        (⟨adv.main⟩ : StrongUnforgeableAdversary (direct F G g encode M)) =
      strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
        (⟨adv.main⟩ : StrongUnforgeableAdversary (deployed F G g encode M)) := by
  let : MeasurableSpace (UnforgeableTranscript M G F (F × F) × (M × G →ₒ Dig).QueryCache) := ⊤
  simp only [strongUnforgeableAdvantage, FiatShamir.runtime, FiatShamir.runtimeWithCache,
    ProbCompRuntime.rom_evalDist, ← map_strongWins_unforgeableTranscriptExperiment, simulateQ_map,
    StateT.run'_eq, StateT.run_map, Functor.map_map]
  congr 1
  refine EvalDistEq.evalDist_eq (EvalDistEq.map (EvalDistEq.symm (EvalDistEq.of_evalDist_eq ?_)) _)
  refine evalDist_simulateQ_run_unforgeableTranscriptExperiment_congr _ ?_ ?_ ?_ adv _
  · intro s _; rfl
  · intro pk sk msg s _; rw [sign_run_eq F G g encode M _ pk sk msg s]
  · intro pk msg sig s _; rfl

/-- **SUF-CMA of the deployed form, all terms explicit.** For a forger making `qS` signing and
`qH` hash queries, with `ε` its SUF-CMA advantage,
`ε' := ε - (1/|F| + qS (2 qS + qH) / |F|)` satisfies
`ε' (ε' / (qH + qS + 1) - κ / |Dig|) ≤ Pr[the named reduction solves DLog]`, the reduction being
`dlogReductionSep` over tagged messages applied to `routeAdv (reduce adv)`. -/
theorem deployed_suf_cma_full [Fintype Dig] [Inhabited Dig]
    (hg : Function.Bijective (· • g : F → G)) (κ : ℕ)
    (hκ : ∀ c : F, (Finset.univ.filter fun d : Dig => encode d = c).card ≤ κ)
    (adv : UnforgeableAdversary (deployedFull F G g encode M)) (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := Dig)
      (S' := F × F) (oa := adv.main pk) qS qH) :
    let eps := strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
        (⟨adv.main⟩ : StrongUnforgeableAdversary (deployedFull F G g encode M)) -
      ((Fintype.card F : ℝ≥0∞)⁻¹ +
        (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((Fintype.card F : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Dig) ≤
      Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep F G g encode
        (M × Option ℕ) (routeAdv (restrictedSigma F G g encode) (dlogGenerable F g) M
          ⟨(reduce F G g encode M ⟨adv.main⟩).main⟩) (qH + qS))}[x = true] := by
  intro eps
  have h := SchnorrSuf.schnorr_trunc_suf_cma F G g hg encode κ hκ M
    ⟨(reduce F G g encode M ⟨adv.main⟩).main⟩ qS (qH + qS)
    (fun pk => signHashQueryBound_reduce F G g encode M ⟨adv.main⟩ qS qH pk (hQ pk))
  refine le_trans ?_ h
  have hkey := sufAdvantage_withNonzeroKey_le (g := g) (M := M)
    (direct F G g encode M) rfl (⟨adv.main⟩ : StrongUnforgeableAdversary (direct F G g encode M))
  have hsig := sufAdvantage_direct_eq F G g encode M
    (⟨adv.main⟩ : UnforgeableAdversary (deployed F G g encode M))
  have hred := sufAdvantage_le F G g encode M
    (⟨adv.main⟩ : UnforgeableAdversary (deployed F G g encode M))
  set X := (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((Fintype.card F : ℝ≥0∞)⁻¹)
  set A := strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
    (⟨(reduce F G g encode M ⟨adv.main⟩).main⟩ :
      StrongUnforgeableAdversary (Wallet.Sep.SchnorrSep.scheme F G g encode M))
  have hle : eps ≤ A - X := by
    have h1 : strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
        (⟨adv.main⟩ : StrongUnforgeableAdversary (deployedFull F G g encode M)) ≤
        A + (Fintype.card F : ℝ≥0∞)⁻¹ := by
      refine hkey.trans (add_le_add ?_ le_rfl)
      rw [hsig]; exact hred
    refine tsub_le_iff_right.2 ?_
    calc strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
          (⟨adv.main⟩ : StrongUnforgeableAdversary (deployedFull F G g encode M))
        ≤ A + (Fintype.card F : ℝ≥0∞)⁻¹ := h1
      _ ≤ (A - X + X) + (Fintype.card F : ℝ≥0∞)⁻¹ := by gcongr; exact le_tsub_add
      _ = A - X + ((Fintype.card F : ℝ≥0∞)⁻¹ + X) := by ring
  gcongr

end full

section trunc

open Wallet.Cheetah Wallet.Cheetah.Curve

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

variable (M : Type) [DecidableEq M]
variable (G' : Type) [SampleableType (ZMod n)]
  [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
  [SampleableType Wallet.Refine.Dig]

/-- **SUF-CMA of the deployed form at the deployed `trunc-g-order` encoding**:
`κ / |Dig| = 3 / p ^ 4`. -/
theorem deployed_suf_cma_full_trunc [hn : Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (adv : UnforgeableAdversary (deployedFull (ZMod n) G' g' Wallet.Refine.encode M)) (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G')
      (Chal := Wallet.Refine.Dig) (S' := ZMod n × ZMod n) (oa := adv.main pk) qS qH) :
    let eps := strongUnforgeableAdvantage
        (FiatShamir.runtime (Commit := G') (Chal := Wallet.Refine.Dig) M)
        (⟨adv.main⟩ :
          StrongUnforgeableAdversary (deployedFull (ZMod n) G' g' Wallet.Refine.encode M)) -
      ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
      Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
        Wallet.Refine.encode (M × Option ℕ)
        (routeAdv (restrictedSigma (ZMod n) G' g' Wallet.Refine.encode)
          (dlogGenerable (ZMod n) g') M
          ⟨(reduce (ZMod n) G' g' Wallet.Refine.encode M ⟨adv.main⟩).main⟩) (qH + qS))}[
            x = true] := by
  have h := deployed_suf_cma_full (ZMod n) G' g' Wallet.Refine.encode M hg (3 * p)
    Wallet.Refine.card_fibre_le adv qS qH hQ
  rw [Wallet.Refine.kappa_div_card, ZMod.card] at h
  exact h

end trunc

end Wallet.Refine.SufDeployed
