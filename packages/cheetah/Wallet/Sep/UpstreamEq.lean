/-
  Adapted from VCVio (https://github.com/Verified-zkEVM/VCVio, commit aae1c9cb),
  file VCVio/CryptoFoundations/ReplayFork.lean. License: Apache-2.0.
  Upstream copyright: Copyright (c) 2026 Quang Dao. All rights reserved. Released under Apache 2.0
  license as described in the LICENSE file of VCVio.
  Modified from the original: the declarations marked "adapted from" below restate lemmas that are
  private upstream, made available in namespace `Wallet.Sep`.
-/
import Wallet.Sep.SecuritySep

/-!
# The separated reduction at `sep = id` is the upstream reduction (part 1)

`contextForkSep … id … = contextFork …` and hence
`cmaReductionSep σ hr M id = FiatShamir.cmaReduction σ hr M`, so `euf_cma_bound_sep` at
`sep = id`, `κ = 1` gives literally `FiatShamir.euf_cma_bound` (`euf_cma_bound_sep_id_eq`).
-/

open OracleSpec OracleComp ENNReal Finset FiatShamir

open scoped OracleSpec.PrimitiveQuery
open scoped PFunctor

attribute [local implicit_reducible] FreeMonoid PFunctor.Idx

namespace Wallet.Sep

section generic

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:277,315, Apache-2.0
-- (private there: `map_contextForkWitness_outputs_eq_contextForkByClassify`,
-- `contextFork_eq_contextForkByClassify`)
theorem contextFork_eq_contextForkByClassify' [DecidableEq ι]
    [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι)
    (cf : α → Option (Fin (qb i + 1))) :
    contextFork main qb i cf = contextForkByClassify main qb i cf := by
  unfold contextFork contextForkWitness contextForkByClassify
  rw [PFunctor.FreeM.Cursor.filterMapLocateAndForkSelected_eq_filterMapLocateAndForkBy]
  unfold PFunctor.FreeM.Cursor.filterMapLocateAndForkBy
  rw [← PFunctor.FreeM.comp_map,
    PFunctor.FreeM.Cursor.map_locateAndForkBy,
    PFunctor.FreeM.Cursor.map_locateAndForkBy]
  apply congrArg (PFunctor.FreeM.bind (PFunctor.FreeM.withPath main))
  funext path
  rcases hcf : cf (PFunctor.FreeM.output main path) with _ | s
  · rfl
  · rcases hlocate : PFunctor.FreeM.Cursor.locateAt?
        (P := spec.toPFunctor) i main path s with _ | located
    · simp [hlocate]
    · simp only [hlocate]
      apply congrArg (fun f => PFunctor.FreeM.map f located.fork)
      funext view
      simp only [Function.comp_apply, Option.join, Option.map]
      unfold acceptContextForkWitness classifyForkView
      split <;> split <;> simp_all <;> grind

/-- The separated fork at `g = id` is the upstream contextual fork. -/
theorem contextForkSep_id [DecidableEq ι] [∀ t, DecidableEq (spec.Range t)]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) [hdec : DecidableEq (spec.Range i)]
    (cf : α → Option (Fin (qb i + 1))) :
    contextForkSep main qb i (id : spec.Range i → spec.Range i) cf = contextFork main qb i cf := by
  rw [contextFork_eq_contextForkByClassify']
  unfold contextForkSep contextForkByClassify
  congr 1
  funext k view
  unfold classifyForkViewSep classifyForkView
  by_cases h : view.firstAnswer = view.secondAnswer <;> simp [h]

end generic

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable (σ : SigmaProtocol Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)

theorem nmaForkExtractBranchSep_id [DecidableEq M] [DecidableEq Commit] [DecidableEq Chal]
    [SampleableType Wit] [SampleableType Chal] :
    nmaForkExtractBranchSep (M := M) (Chal := Chal) σ (id : Chal → Chal) =
      nmaForkExtractBranch (M := M) (Chal := Chal) σ := by
  funext r
  rcases r with _ | ⟨x₁, x₂⟩
  · rfl
  · rfl

theorem nmaReductionSep_id [DecidableEq M] [DecidableEq Commit] [DecidableEq Chal]
    [SampleableType Wit] [SampleableType Chal]
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary (FiatShamir.inROM σ hr M)) (qH : ℕ) :
    nmaReductionSep σ hr M (id : Chal → Chal) nmaAdv qH = nmaReduction σ hr M nmaAdv qH := by
  funext pk
  unfold nmaReductionSep nmaReduction nmaForkExtractSep nmaForkExtract
  have h := contextForkSep_id (Fork.runTrace σ hr M nmaAdv pk) (nmaForkBudget qH) (Sum.inr ())
    (hdec := (inferInstance : DecidableEq Chal)) (Fork.forkPoint Commit Chal Resp M qH)
  rw [h, nmaForkExtractBranchSep_id]

theorem cmaReductionSep_id [DecidableEq M] [DecidableEq Commit] [DecidableEq Chal]
    [SampleableType Wit] [SampleableType Chal]
    (simTranscript : Stmt → ProbComp (Commit × Chal × Resp))
    (adv : SignatureAlg.UnforgeableAdversary (FiatShamir.inROM σ hr M)) (qH : ℕ) :
    cmaReductionSep σ hr M (id : Chal → Chal) simTranscript adv qH =
      cmaReduction σ hr M simTranscript adv qH :=
  nmaReductionSep_id σ hr M _ qH

/-- **Regression check.** `euf_cma_bound_sep` at `sep = id`, `κ = 1` yields exactly the statement
of `FiatShamir.euf_cma_bound` (same hypotheses, same reduction `cmaReduction`, same bound). -/
theorem euf_cma_bound_sep_id_eq
    [Finite Stmt] [SampleableType Stmt] [DecidableEq M] [DecidableEq Commit] [DecidableEq Chal]
    [SampleableType Chal]
    (hss : σ.SpeciallySound)
    [Fintype Chal] [Inhabited Chal] [SampleableType Wit]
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
      Pr{let x ← hardRelationExperiment hr (cmaReduction σ hr M simTranscript adv qH)}[
        x = true] := by
  have h := euf_cma_bound_sep_id σ hr M hss simTranscript ζ_zk hhvzk β hPredSim adv qS qH hQ
  rwa [cmaReductionSep_id] at h

end Wallet.Sep
