/-
  Adapted from VCVio (https://github.com/Verified-zkEVM/VCVio, commit aae1c9cb),
  files VCVio/CryptoFoundations/FiatShamir/Sigma/{Security,Reductions}.lean. License: Apache-2.0.
  Upstream copyright: Copyright (c) 2024 Devon Tuma. All rights reserved. Released under Apache 2.0
  license as described in the LICENSE file of VCVio.
  Modified from the original: the declarations marked "adapted from" below are copies that require special
  soundness only for challenges separated by `sep : Chal → Chal'` and use the separated fork
  `Wallet.Sep.contextForkSep`; the term `challengeSpaceInv Chal` becomes `κ / |Chal|`; they live in
  namespace `Wallet.Sep`.
-/
import VCVio.CryptoFoundations.FiatShamir.Sigma.Security
import Wallet.Sep.SpeciallySoundSep
import Wallet.Sep.ForkSep

/-!
# EUF-CMA of Fiat-Shamir with separated special soundness

Generalises `FiatShamir.euf_cma_bound` (VCVio aae1c9cb
`VCVio/CryptoFoundations/FiatShamir/Sigma/Security.lean:128`): special soundness is required only
for challenges separated by `sep : Chal → Chal'`, and the term `challengeSpaceInv Chal` becomes
`κ / |Chal|` where `κ` bounds the fibres of `sep`.

The CMA-to-NMA half (`FiatShamir.euf_cma_to_nma`) is reused unchanged. The NMA-to-extraction half
is copied from `VCVio/CryptoFoundations/FiatShamir/Sigma/Reductions.lean` with the separated fork
`Wallet.Sep.contextForkSep`. See the header comment of `Wallet/Sep/ReplayForkSep.lean`.
-/

open OracleComp OracleSpec FiatShamir
open scoped ENNReal
open scoped OracleSpec.PrimitiveQuery

namespace Wallet.Sep

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable (σ : SigmaProtocol Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)
variable {Chal' : Type} [DecidableEq Chal']

section nmaToExtraction

variable [DecidableEq M] [DecidableEq Commit]

/-- Per-run invariant for the NMA replay fork.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/FiatShamir/Sigma/Reductions.lean:117,
-- Apache-2.0 (private there) -/
def forkSupportInvariant
    (qH : ℕ) (pk : Stmt)
    (x : Fork.Trace Commit Chal Resp M)
    (log : QueryLog (unifSpec + (Unit →ₒ Chal))) : Prop :=
  ∀ s : Fin (qH + 1),
    Fork.forkPoint Commit Chal Resp M qH x =
        some s →
    ∃ ω : Chal,
      QueryLog.getQueryValue? log (Sum.inr ()) (↑s : ℕ) = some ω ∧
      x.roCache x.target = some ω ∧
      σ.verify pk x.target.2 ω x.forgery.2.2 = true

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/FiatShamir/Sigma/Reductions.lean:131,
-- Apache-2.0 (private there)
theorem forkSupportInvariant_of_mem_replayFirstRun [SampleableType Chal]
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) (pk : Stmt)
    {x : Fork.Trace Commit Chal Resp M}
    {log : QueryLog (unifSpec + (Unit →ₒ Chal))}
    (h : (x, log) ∈ support (replayFirstRun (Fork.runTrace σ hr M nmaAdv pk))) :
    forkSupportInvariant σ M qH pk x log := by
  classical
  intro s hs
  have htarget : x.queryLog[(↑s : ℕ)]? = some x.target :=
    Fork.forkPoint_getElem?_eq_some_target (M := M) (Commit := Commit) (Resp := Resp)
      (Chal := Chal) hs
  have hverified : x.verified = true :=
    Fork.verified_of_forkPoint_eq_some (M := M) (Commit := Commit) (Resp := Resp)
      (Chal := Chal) hs
  obtain ⟨hslt, htgt_eq⟩ := List.getElem?_eq_some_iff.1 htarget
  obtain ⟨ω, hcache_idx, hlog⟩ :=
    Fork.runTrace_cache_outer_lockstep σ hr M nmaAdv pk h (↑s : ℕ) hslt
  rw [htgt_eq] at hcache_idx
  obtain ⟨ω', hcache', hverify⟩ :=
    Fork.exists_cached_verify_of_runTrace_verified σ hr M nmaAdv pk h hverified
  refine ⟨ω, hlog, hcache_idx, ?_⟩
  rwa [Option.some.inj (hcache'.symm.trans hcache_idx)] at hverify

variable [SampleableType Wit] [SampleableType Chal]

/-- Extractor branch: run `σ.extract` on two traces sharing a commitment whose cached challenges
are separated by `sep`; otherwise resample.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/FiatShamir/Sigma/Reductions.lean:161,
-- Apache-2.0 -/
def nmaForkExtractBranchSep (sep : Chal → Chal') :
    Option (Fork.Trace Commit Chal Resp M × Fork.Trace Commit Chal Resp M) →
      OracleComp (unifSpec + (Unit →ₒ Chal)) Wit
  | none => liftComp ($ᵗ Wit) (unifSpec + (Unit →ₒ Chal))
  | some (x₁, x₂) =>
    let ⟨m₁, (c₁, s₁)⟩ := x₁.forgery
    let ⟨m₂, (c₂, s₂)⟩ := x₂.forgery
    if _hc : c₁ = c₂ then
      match x₁.roCache (m₁, c₁), x₂.roCache (m₂, c₂) with
      | some ω₁, some ω₂ =>
          if _hω : sep ω₁ ≠ sep ω₂ then
            liftComp (σ.extract ω₁ s₁ ω₂ s₂) (unifSpec + (Unit →ₒ Chal))
          else liftComp ($ᵗ Wit) (unifSpec + (Unit →ₒ Chal))
      | _, _ => liftComp ($ᵗ Wit) (unifSpec + (Unit →ₒ Chal))
    else
      liftComp ($ᵗ Wit) (unifSpec + (Unit →ₒ Chal))

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/FiatShamir/Sigma/Reductions.lean:180,
-- Apache-2.0
def nmaForkExtractSep (sep : Chal → Chal')
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) (pk : Stmt) :
    OracleComp (unifSpec + (Unit →ₒ Chal)) Wit :=
  contextForkSep (Fork.runTrace σ hr M nmaAdv pk) (nmaForkBudget qH) (Sum.inr ()) sep
    (Fork.forkPoint Commit Chal Resp M qH) >>=
    nmaForkExtractBranchSep (M := M) (Chal := Chal) σ sep

/-- NMA-to-witness reduction with the separated fork.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/FiatShamir/Sigma/Reductions.lean:192,
-- Apache-2.0 -/
def nmaReductionSep (sep : Chal → Chal')
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) : Stmt → ProbComp Wit := fun pk =>
  simulateQ (QueryImpl.ofLift unifSpec ProbComp +
    (uniformSampleImpl (spec := (Unit →ₒ Chal)))) (nmaForkExtractSep σ hr M sep nmaAdv qH pk)

variable [Fintype Chal] [Inhabited Chal]

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/FiatShamir/Sigma/Reductions.lean:205,
-- Apache-2.0
noncomputable local instance replayChallengeUniform : UniformAnswerMeasure (Unit →ₒ Chal) :=
  UniformAnswerMeasure.ofFiniteNonempty _

/-- Per-statement extraction bound with separated special soundness.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/FiatShamir/Sigma/Reductions.lean:209,271,
-- Apache-2.0 -/
theorem pointwise_extraction_bound_sep
    (sep : Chal → Chal') (κ : ℕ)
    (hκ : ∀ c' : Chal', (Finset.univ.filter fun c : Chal => sep c = c').card ≤ κ)
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) (hss : σ.SpeciallySoundSep sep) (pk : Stmt) :
    let acc := Pr{let t ← Fork.runTrace σ hr M nmaAdv pk}[(Fork.forkPoint _ _ _ M qH t).isSome]
    acc * (acc / (qH + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Chal) ≤
      Pr{let w ← nmaReductionSep σ hr M sep nmaAdv qH pk}[rel pk w = true] := by
  classical
  let wrappedMain := Fork.runTrace σ hr M nmaAdv pk
  let cf := Fork.forkPoint Commit Chal Resp M qH
  let qb : ℕ ⊕ Unit → ℕ := nmaForkBudget qH
  let E : Option (Fork.Trace Commit Chal Resp M × Fork.Trace Commit Chal Resp M) → Prop :=
    fun r => ∃ (x₁ x₂ : Fork.Trace Commit Chal Resp M)
      (s : Fin (qH + 1)) (log₁ log₂ : QueryLog (unifSpec + (Unit →ₒ Chal))),
      r = some (x₁, x₂) ∧
      cf x₁ = some s ∧
      cf x₂ = some s ∧
      (∃ ω₁ ω₂ : Chal,
        QueryLog.getQueryValue? log₁ (Sum.inr ()) ↑s = some ω₁ ∧
        QueryLog.getQueryValue? log₂ (Sum.inr ()) ↑s = some ω₂ ∧
        sep ω₁ ≠ sep ω₂) ∧
      forkSupportInvariant σ M qH pk x₁ log₁ ∧
      forkSupportInvariant σ M qH pk x₂ log₂
  have hExtract : Pr{let r ← contextForkSep wrappedMain qb (Sum.inr ()) sep cf}[E r] ≤
      Pr{let w ← nmaReductionSep σ hr M sep nmaAdv qH pk}[rel pk w = true] := by
    have hsim : Pr{let w ← nmaReductionSep σ hr M sep nmaAdv qH pk}[rel pk w = true] =
        Pr{let w ← nmaForkExtractSep σ hr M sep nmaAdv qH pk}[rel pk w = true] := by
      rw [nmaReductionSep, (Fork.simulateQ_uniformImpl_evalDistEq _).prEvent_eq]
    rw [hsim, show nmaForkExtractSep σ hr M sep nmaAdv qH pk =
        contextForkSep wrappedMain qb (Sum.inr ()) sep cf >>=
          nmaForkExtractBranchSep (M := M) (Chal := Chal) σ sep from rfl]
    refine le_trans (le_of_eq (mul_one _).symm) (mul_le_prEvent_bind_of_forall _ _
      (fun r => E r ∧ r ∈ support (contextForkSep wrappedMain qb (Sum.inr ()) sep cf)) _
      (prEvent_mono_of_support _ _ _ fun r hr hE => ⟨hE, hr⟩) fun r hr => ?_)
    obtain ⟨⟨x₁, x₂, s, log₁, log₂, hreq, hcf₁, hcf₂, ⟨ω₁', ω₂', hl₁, hl₂, hsep⟩, hP₁, hP₂⟩,
      hsupp⟩ := hr
    obtain ⟨ω₁, hlog₁, hcache₁, hverify₁⟩ := hP₁ s hcf₁
    obtain ⟨ω₂, hlog₂, hcache₂, hverify₂⟩ := hP₂ s hcf₂
    simp only [Fork.Trace.target] at hcache₁ hcache₂ hverify₁ hverify₂
    have h₁ : ω₁' = ω₁ := Option.some.inj (hl₁.symm.trans hlog₁)
    have h₂ : ω₂' = ω₂ := Option.some.inj (hl₂.symm.trans hlog₂)
    subst h₁ h₂
    have hc_eq : x₁.forgery.2.1 = x₂.forgery.2.1 :=
      congrArg Prod.snd <| runTrace_target_eq_of_mem_contextForkSep σ hr M sep nmaAdv qH pk
        x₁ x₂ s (hreq ▸ hsupp) hcf₁ hcf₂
    have hbranch : nmaForkExtractBranchSep (M := M) (Chal := Chal) σ sep r =
        liftComp (σ.extract ω₁' x₁.forgery.2.2 ω₂' x₂.forgery.2.2) (Fork.wrappedSpec Chal) := by
      rw [hreq]
      simp only [nmaForkExtractBranchSep, hcache₁, hcache₂, dite_eq_left hc_eq,
        dite_eq_left hsep]
    rw [hbranch]
    refine (prEvent_eq_one_of_forall_mem_support _ _ fun w hw => ?_).ge
    rw [support_liftComp] at hw
    exact hss pk _ ω₁' ω₂' _ _ hsep hverify₁ (hc_eq.symm ▸ hverify₂) w hw
  exact (replayForkingBoundSep (σ := σ) (hr := hr) (M := M) sep κ hκ nmaAdv qH pk
    (P_out := forkSupportInvariant σ M qH pk)
    (hP := fun h => forkSupportInvariant_of_mem_replayFirstRun σ hr M nmaAdv qH pk h)
    (hreach := Fork.runTrace_forkPoint_CfReachable
      (σ := σ) (hr := hr) (M := M) nmaAdv qH pk)).trans hExtract

/-- NMA-to-extraction with separated special soundness.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/FiatShamir/Sigma/Reductions.lean:290,
-- Apache-2.0 -/
theorem nma_to_hard_relation_bound_sep
    (sep : Chal → Chal') (κ : ℕ)
    (hκ : ∀ c' : Chal', (Finset.univ.filter fun c : Chal => sep c = c').card ≤ κ)
    (hss : σ.SpeciallySoundSep sep)
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) :
    Fork.advantage σ hr M nmaAdv qH *
        (Fork.advantage σ hr M nmaAdv qH / (qH + 1 : ENNReal) -
          (κ : ℝ≥0∞) / Fintype.card Chal) ≤
      Pr{let x ← hardRelationExperiment hr (nmaReductionSep σ hr M sep nmaAdv qH)}[x = true] := by
  let : MeasurableSpace (Stmt × Wit) := ⊤
  let acc : Stmt × Wit → ℝ≥0∞ := fun pkw =>
    Pr{let t ← Fork.runTrace σ hr M nmaAdv pkw.1}[(Fork.forkPoint Commit Chal Resp M qH t).isSome]
  let B : Stmt × Wit → ℝ≥0∞ := fun pkw =>
    Pr{let w ← nmaReductionSep σ hr M sep nmaAdv qH pkw.1}[rel pkw.1 w = true]
  have hAdv : Fork.advantage σ hr M nmaAdv qH = ∫⁻ pkw, acc pkw ∂𝒟[hr.gen] := by
    rw [Fork.advantage, Fork.experiment,
      (Fork.simulateQ_uniformImpl_evalDistEq _).prEvent_eq,
      prEvent_bind_eq_lintegral_of_discrete, OracleComp.evalDist_liftComp_uniform]
    refine MeasureTheory.lintegral_congr fun pkw => ?_
    rcases pkw with ⟨pk, w⟩
    simp only [acc, prEvent_norm]
  have hRHS : Pr{let x ← hardRelationExperiment hr (nmaReductionSep σ hr M sep nmaAdv qH)}[
      x = true] = ∫⁻ pkw, B pkw ∂𝒟[hr.gen] := by
    rw [hardRelationExperiment, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr fun pkw => ?_
    rcases pkw with ⟨pk, w⟩
    simp only [B, prEvent_norm]
  rw [hAdv, hRHS]
  exact OracleComp.EvalDist.marginalized_jensen_forking_bound_of_discrete hr.gen acc B _ _
    (fun _ => prEvent_le_one _)
    (fun pkw => pointwise_extraction_bound_sep σ hr M sep κ hκ nmaAdv qH hss pkw.1)

end nmaToExtraction

/-- CMA-to-witness reduction with the separated fork. -/
abbrev cmaReductionSep
    [DecidableEq M] [DecidableEq Commit]
    [SampleableType Wit] [SampleableType Chal]
    (sep : Chal → Chal')
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) : Stmt → ProbComp Wit :=
  nmaReductionSep σ hr M sep (cmaToNmaAdv σ hr M simTranscript adv) qH

/-- **EUF-CMA bound for Fiat-Shamir with separated special soundness.**
Same shape as `FiatShamir.euf_cma_bound`, with `hss : σ.SpeciallySoundSep sep`, the fibre bound
`hκ`, and `κ / |Chal|` in place of `challengeSpaceInv Chal`. -/
theorem euf_cma_bound_sep
    [Finite Stmt] [SampleableType Stmt] [DecidableEq M] [DecidableEq Commit]
    [SampleableType Wit] [SampleableType Chal]
    [Fintype Chal] [Inhabited Chal]
    (sep : Chal → Chal') (κ : ℕ)
    (hss : σ.SpeciallySoundSep sep)
    (hκ : ∀ c' : Chal', (Finset.univ.filter fun c : Chal => sep c = c').card ≤ κ)
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (ζ_zk : ℝ≥0∞)
    (hhvzk : σ.HVZK simTranscript ζ_zk)
    (β : ℝ≥0∞)
    (hPredSim : σ.simCommitPredictability simTranscript β)
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM σ hr M))
    (qS qH : ℕ)
    (hQ : ∀ pk, signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    let eps := SignatureAlg.unforgeableAdvantage (runtime M) adv -
      ((qS : ℝ≥0∞) * ζ_zk +
        (qS : ℝ≥0∞) * (qS + qH) * β)
    eps * (eps / (qH + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Chal) ≤
      Pr{let x ← hardRelationExperiment hr (cmaReductionSep σ hr M sep simTranscript adv qH)}[
        x = true] := by
  have hAdv := euf_cma_to_nma σ hr M simTranscript ζ_zk hhvzk β hPredSim adv qS qH hQ
  refine le_trans ?_ (nma_to_hard_relation_bound_sep σ hr M sep κ hκ hss
    (cmaToNmaAdv σ hr M simTranscript adv) qH)
  gcongr <;> exact tsub_le_iff_right.mpr (by simpa [add_assoc] using hAdv)

/-- **Sanity corollary (regression check).** With `sep = id` and `κ = 1`, ordinary special
soundness gives exactly the bound of `FiatShamir.euf_cma_bound`
(`eps * (eps / (qH + 1) - challengeSpaceInv Chal)`), for the separated reduction. -/
theorem euf_cma_bound_sep_id
    [Finite Stmt] [SampleableType Stmt] [DecidableEq M] [DecidableEq Commit] [DecidableEq Chal]
    [SampleableType Wit] [SampleableType Chal]
    (hss : σ.SpeciallySound)
    [Fintype Chal] [Inhabited Chal]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (ζ_zk : ℝ≥0∞)
    (hhvzk : σ.HVZK simTranscript ζ_zk)
    (β : ℝ≥0∞)
    (hPredSim : σ.simCommitPredictability simTranscript β)
    (adv : SignatureAlg.UnforgeableAdversary
      (FiatShamir.inROM σ hr M))
    (qS qH : ℕ)
    (hQ : ∀ pk, signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    let eps := SignatureAlg.unforgeableAdvantage (runtime M) adv -
      ((qS : ℝ≥0∞) * ζ_zk +
        (qS : ℝ≥0∞) * (qS + qH) * β)
    eps * (eps / (qH + 1 : ENNReal) - challengeSpaceInv Chal) ≤
      Pr{let x ← hardRelationExperiment hr
          (cmaReductionSep σ hr M (id : Chal → Chal) simTranscript adv qH)}[x = true] := by
  have h := euf_cma_bound_sep σ hr M (id : Chal → Chal) 1 (hss.speciallySoundSep id)
    (fun c' => by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, id] at ha hb
      exact ha.2.trans hb.2.symm)
    simTranscript ζ_zk hhvzk β hPredSim adv qS qH hQ
  simpa only [Nat.cast_one, one_div, challengeSpaceInv] using h

end Wallet.Sep
