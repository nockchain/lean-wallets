/-
  Adapted from VCVio (https://github.com/Verified-zkEVM/VCVio, commit aae1c9cb),
  file VCVio/CryptoFoundations/ReplayFork.lean. License: Apache-2.0.
  Upstream copyright: Copyright (c) 2026 Quang Dao. All rights reserved. Released under Apache 2.0
  license as described in the LICENSE file of VCVio.
  Modified from the original: the declarations marked "adapted from" below are copies in which the test
  "the two focused answers are equal" is replaced by "their images under a map `g` are equal", and the
  collision bound `1 / |Range|` by `κ / |Range|`; they live in namespace `Wallet.Sep`.
-/
import VCVio.CryptoFoundations.ReplayFork

/-!
# Replay forking with separated answers

Generalises the replay-forking lemma of VCVio (`VCVio/CryptoFoundations/ReplayFork.lean`)
from "the two focused answers differ" to "the two focused answers are *separated* by a map
`g : spec.Range i → β`", i.e. `g a₁ ≠ g a₂`. If every fibre of `g` has at most `κ` elements, the
equal-answer collision term `acc / |Range|` becomes `acc * (κ / |Range|)`.

With `g = id` and `κ = 1` this is the upstream bound.

## Where VCVio aae1c9cb consumes "answers differ" / special soundness

Consumers of the event "the two forked challenges differ", and how each changes here:

* `ReplayFork.lean:199` `classifyForkView` (tests `firstAnswer = secondAnswer`): copied as
  `classifyForkViewSep`, test becomes `g firstAnswer = g secondAnswer`.
* `ReplayFork.lean:271/308` `contextForkByClassify` / `contextFork`: copied as `contextForkSep`
  (defined directly by `filterMapLocateAndForkBy`; the witness-packaging layer
  `contextForkWitness` is not needed).
* `ReplayFork.lean:323/355/391` `contextForkWitness_success`, `contextFork_success`,
  `contextFork_propertyTransfer`: copied as `contextForkSep_success`,
  `contextForkSep_propertyTransfer`; the conclusion `log₁[s] ≠ log₂[s]` becomes
  "both entries exist and are separated by `g`".
* `ReplayFork.lean:420-477` `guardedContextFork`, `collideForkView`, `contextForkViewCollision`,
  `contextForkCollisionCont`, `contextForkCollision`: copied with `g`.
* `ReplayFork.lean:507,524` (private) event-zero helpers: copied.
* `ReplayFork.lean:560` partition into guarded + collision: copied.
* `ReplayFork.lean:596` `prEvent_contextForkCollision_le_main_div`: **the only real change**:
  `Pr[g a = g fresh] = |fibre| / |Range| ≤ κ / |Range|`.
* `ReplayFork.lean:628,693,704,719,784`: copied; constants `h⁻¹` replaced by `κ / h`.
* `FiatShamir/Sigma/Fork.lean:1225` `runTrace_target_eq_of_mem_contextFork`: uses only
  `contextFork_success` (not the inequality); copied for `contextForkSep` (`ForkSep.lean`).
* `FiatShamir/Sigma/Fork.lean:1364` `replayForkingBound`: copied with `g`, `κ` (`ForkSep.lean`).
* `FiatShamir/Sigma/Reductions.lean:117,131` (private) `forkSupportInvariant` and its support
  lemma: copied verbatim (`SecuritySep.lean`).
* `Reductions.lean:161,180,192` `nmaForkExtractBranch`, `nmaForkExtract`, `nmaReduction`:
  copied; branch tests `sep ω₁ ≠ sep ω₂`; fork is `contextForkSep`.
* `Reductions.lean:209,271,290` `perPk_extraction_bound`, `pointwise_extraction_bound`,
  `nma_to_hard_relation_bound`: copied; `hss : SpeciallySound` becomes `SpeciallySoundSep`.
* `SigmaProtocol.lean:124` `SpeciallySoundAt`: new `SpeciallySoundSep` (`SpeciallySoundSep.lean`).
* `Security.lean:62` `euf_cma_to_nma`: reused unchanged (independent of special soundness).
* `Security.lean:128` `euf_cma_bound`: new `euf_cma_bound_sep` composes the two.
-/

open OracleSpec OracleComp ENNReal Finset

open scoped OracleSpec.PrimitiveQuery
open scoped PFunctor

attribute [local implicit_reducible] FreeMonoid PFunctor.Idx

namespace Wallet.Sep

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} {β : Type} [DecidableEq β]

/-- Success classifier with separation: accept the fork view at occurrence `s` when the two
focused answers are separated by `g` and both outputs select `s`.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:199, Apache-2.0 -/
def classifyForkViewSep (main : OracleComp spec α) (qb : ι → ℕ)
    (i : ι) (g : spec.Range i → β) (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1))
    (view : PFunctor.FreeM.Cursor.ForkView i main s) : Option (α × α) :=
  let x₁ := PFunctor.FreeM.output main view.firstPath
  let x₂ := PFunctor.FreeM.output main view.secondPath
  if g view.firstAnswer = g view.secondAnswer then none
  else if cf x₁ = some s ∧ cf x₂ = some s then some (x₁, x₂)
  else none

theorem classifyForkViewSep_isSome
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1)))
    (s : Fin (qb i + 1)) (view : PFunctor.FreeM.Cursor.ForkView i main s) :
    (classifyForkViewSep main qb i g cf s view).isSome ↔
      g view.firstAnswer ≠ g view.secondAnswer ∧
        cf (PFunctor.FreeM.output main view.firstPath) = some s ∧
        cf (PFunctor.FreeM.output main view.secondPath) = some s := by
  grind [classifyForkViewSep]

theorem classifyForkViewSep_component_iff
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1)))
    (s : Fin (qb i + 1)) (view : PFunctor.FreeM.Cursor.ForkView i main s) :
    (classifyForkViewSep main qb i g cf s view).map (cf ∘ Prod.fst) = some (some s) ↔
      (classifyForkViewSep main qb i g cf s view).isSome := by
  grind [classifyForkViewSep]

/-- Dynamically selected context fork that succeeds only on separated focused answers.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:271, Apache-2.0 -/
def contextForkSep [DecidableEq ι]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) : OracleComp spec (Option (α × α)) :=
  PFunctor.FreeM.Cursor.filterMapLocateAndForkBy (P := spec.toPFunctor)
    i main cf Fin.val (classifyForkViewSep main qb i g cf)

/-- Successful separated forks expose the selected path, its occurrence, and the second
completion, with separated focused answers.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:323,355, Apache-2.0 -/
theorem contextForkSep_success [DecidableEq ι]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) {x₁ x₂ : α}
    (h : some (x₁, x₂) ∈ support (contextForkSep main qb i g cf)) :
    ∃ (path : PFunctor.FreeM.Path main) (s : Fin (qb i + 1))
      (located : PFunctor.FreeM.Cursor.Located i main path s)
      (second : located.occurrence.Completion),
      path ∈ support (replayFirstPath main) ∧
      cf (PFunctor.FreeM.output main path) = some s ∧
      g located.completion.answer ≠ g second.answer ∧
      cf (PFunctor.FreeM.output main second.path) = some s ∧
      x₁ = PFunctor.FreeM.output main path ∧
      x₂ = PFunctor.FreeM.output main second.path := by
  rw [contextForkSep, PFunctor.FreeM.Cursor.filterMapLocateAndForkBy_eq_bind_complete] at h
  obtain ⟨path, _, h⟩ := mem_support_bind_peel (spec := spec)
    (PFunctor.FreeM.withPath main) _ h
  rcases hcf : cf (PFunctor.FreeM.output main path) with _ | s
  · simp only [hcf] at h
    cases eq_of_mem_support_pure none h
  rcases hlocated : PFunctor.FreeM.Cursor.locateAt?
      (P := spec.toPFunctor) i main path s with _ | located
  · simp only [hcf, hlocated] at h
    cases eq_of_mem_support_pure none h
  simp only [hcf, hlocated] at h
  obtain ⟨second, _hsecond, hresult⟩ := mem_support_map_peel _ _ h
  have hsome : (classifyForkViewSep main qb i g cf s
      { occurrence := located.occurrence, first := located.completion,
        second := second }).isSome := by
    rw [← hresult]; rfl
  have hiff := (classifyForkViewSep_isSome main qb i g cf s
    { occurrence := located.occurrence, first := located.completion, second := second }).mp hsome
  obtain ⟨hne, hcf₁, hcf₂⟩ := hiff
  have hpe : located.completion.path = path := located.path_eq
  simp only [PFunctor.FreeM.Cursor.ForkView.firstPath, PFunctor.FreeM.Cursor.ForkView.secondPath,
    PFunctor.FreeM.Cursor.ForkView.firstAnswer, PFunctor.FreeM.Cursor.ForkView.secondAnswer]
    at hne hcf₁ hcf₂
  have hres : classifyForkViewSep main qb i g cf s
      { occurrence := located.occurrence, first := located.completion, second := second } =
      some (PFunctor.FreeM.output main located.completion.path,
        PFunctor.FreeM.output main second.path) := by
    simp only [classifyForkViewSep, PFunctor.FreeM.Cursor.ForkView.firstPath,
      PFunctor.FreeM.Cursor.ForkView.secondPath, PFunctor.FreeM.Cursor.ForkView.firstAnswer,
      PFunctor.FreeM.Cursor.ForkView.secondAnswer, hne, hcf₁, hcf₂, ite_false, and_self, ite_true]
  rw [hres, Option.some.injEq, Prod.mk.injEq] at hresult
  refine ⟨path, s, located, second, mem_support_replayFirstPath main path, hcf, hne,
    hcf₂, ?_, hresult.2⟩
  rw [hresult.1, hpe]

/-- Transfer first-run log invariants through a successful separated fork.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:391, Apache-2.0 -/
theorem contextForkSep_propertyTransfer [DecidableEq ι]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1)))
    (P_out : α → QueryLog spec → Prop)
    (hP : ∀ {x log}, (x, log) ∈ support (replayFirstRun main) → P_out x log)
    {x₁ x₂ : α} (h : some (x₁, x₂) ∈ support (contextForkSep main qb i g cf)) :
    ∃ (log₁ log₂ : QueryLog spec) (s : Fin (qb i + 1)),
      cf x₁ = some s ∧ cf x₂ = some s ∧
      P_out x₁ log₁ ∧ P_out x₂ log₂ ∧
      ∃ a₁ a₂ : spec.Range i,
        QueryLog.getQueryValue? log₁ i s = some a₁ ∧
        QueryLog.getQueryValue? log₂ i s = some a₂ ∧ g a₁ ≠ g a₂ := by
  obtain ⟨path, s, located, second, hpath, hcf₁,
      hne, hcf₂, hx₁, hx₂⟩ := contextForkSep_success main qb i g cf h
  let log₁ : QueryLog spec := PFunctor.FreeM.Path.trace main path
  let log₂ : QueryLog spec := PFunctor.FreeM.Path.trace main second.path
  have hlookup₁ : QueryLog.getQueryValue? log₁ i s = some located.completion.answer := by
    simpa [log₁] using congrArg (PFunctor.FreeM.Path.trace main) located.path_eq ▸
      getQueryValue?_completion_path_eq_answer located.occurrence located.completion
  refine ⟨log₁, log₂, s, hx₁ ▸ hcf₁, hx₂ ▸ hcf₂, hP ?_, hP ?_, ?_⟩
  · simpa [log₁, replayPathResult, hx₁] using
      replayPathResult_mem_support_replayFirstRun main path hpath
  · simpa [log₂, replayPathResult, hx₂] using
      replayPathResult_mem_support_replayFirstRun main second.path
        (mem_support_replayFirstPath main second.path)
  · exact ⟨_, _, hlookup₁,
      getQueryValue?_completion_path_eq_answer located.occurrence second, hne⟩

/-- Fixed-index guarded separated context experiment.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:420, Apache-2.0 -/
def guardedContextForkSep [DecidableEq ι]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    OracleComp spec (Option (α × α)) :=
  PFunctor.FreeM.Cursor.filterMapLocateAndForkAt i main s (classifyForkViewSep main qb i g cf s)

/-- Collision classifier: the two focused answers lie in one fibre of `g`.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:429, Apache-2.0 -/
def collideForkViewSep (main : OracleComp spec α) (qb : ι → ℕ)
    (i : ι) (g : spec.Range i → β) (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Option (PFunctor.FreeM.Cursor.ForkView i main s) → Option (Fin (qb i + 1))
  | none => none
  | some view => if g view.firstAnswer = g view.secondAnswer ∧
      cf (PFunctor.FreeM.output main view.firstPath) = some s ∧
      cf (PFunctor.FreeM.output main view.secondPath) = some s
      then some s else none

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:451, Apache-2.0
def contextForkViewCollisionSep [DecidableEq ι]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    OracleComp spec (Option (Fin (qb i + 1))) :=
  PFunctor.FreeM.map (collideForkViewSep main qb i g cf s) (contextForkView main i s)

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:460, Apache-2.0
def contextForkCollisionContSep [DecidableEq ι]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) (path : PFunctor.FreeM.Path main) :
    OracleComp spec (Option (Fin (qb i + 1))) :=
  match PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s with
  | none => pure none
  | some located => do
      let secondAnswer ← spec.query i
      if g located.completion.answer = g secondAnswer ∧
          cf (PFunctor.FreeM.output main path) = some s
        then pure (some s) else pure none

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:473, Apache-2.0
def contextForkCollisionSep [DecidableEq ι]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    OracleComp spec (Option (Fin (qb i + 1))) :=
  PFunctor.FreeM.withPath main >>= contextForkCollisionContSep main qb i g cf s

section eventBounds

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:482, Apache-2.0
theorem prEvent_ofFreeM_map' [OracleSpec.AnswerMeasure spec] {γ δ : Type}
    (mx : spec.toPFunctor.FreeM γ) (f : γ → δ) (p : δ → Prop) :
    Pr{let r ← OracleComp.ofFreeM (PFunctor.FreeM.map f mx)}[p r] =
      Pr{let x ← OracleComp.ofFreeM mx}[p (f x)] :=
  prEvent_map (OracleComp.ofFreeM mx) f p

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:489, Apache-2.0
theorem prEvent_ofFreeM_pure' [OracleSpec.AnswerMeasure spec] {γ : Type} (x : γ)
    (p : γ → Prop) [Decidable (p x)] :
    Pr{let r ← OracleComp.ofFreeM (pure x : spec.toPFunctor.FreeM γ)}[p r] =
      if p x then 1 else 0 :=
  prEvent_pure (m := OracleComp spec) x p

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:496, Apache-2.0
theorem prEvent_ofFreeM_bind_congr' [OracleSpec.AnswerMeasure spec] {γ δ ε : Type}
    (mx : spec.toPFunctor.FreeM γ) (f : γ → spec.toPFunctor.FreeM δ)
    (g : γ → spec.toPFunctor.FreeM ε) (p : δ → Prop) (q : ε → Prop)
    (h : ∀ x, Pr{let r ← OracleComp.ofFreeM (f x)}[p r] =
      Pr{let r ← OracleComp.ofFreeM (g x)}[q r]) :
    Pr{let r ← OracleComp.ofFreeM (PFunctor.FreeM.bind mx f)}[p r] =
      Pr{let r ← OracleComp.ofFreeM (PFunctor.FreeM.bind mx g)}[q r] :=
  prEvent_bind_congr (OracleComp.ofFreeM mx) (fun x => OracleComp.ofFreeM (f x))
    (fun x => OracleComp.ofFreeM (g x)) p q h

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:507, Apache-2.0
theorem prEvent_classifyForkViewSep_isSome_eq_zero_of_first_ne
    [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1))
    {path : PFunctor.FreeM.Path main}
    (located : PFunctor.FreeM.Cursor.Located i main path s)
    (hfirst : cf (PFunctor.FreeM.output main located.completion.path) ≠ some s) :
    Pr{let result ← OracleComp.ofFreeM (PFunctor.FreeM.map
        (fun second => classifyForkViewSep main qb i g cf s {
          occurrence := located.occurrence
          first := located.completion
          second := second }) located.occurrence.complete)}[result.isSome] = 0 :=
  (prEvent_map (OracleComp.ofFreeM located.occurrence.complete) _ _).trans
    (prEvent_eq_zero_of_forall_not _ _ fun second h => by
      simp [classifyForkViewSep, PFunctor.FreeM.Cursor.ForkView.firstPath, hfirst] at h)

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:524, Apache-2.0
theorem prEvent_classifyForkViewSep_component_eq_zero_of_ne
    [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) (t s : Fin (qb i + 1))
    {path : PFunctor.FreeM.Path main}
    (located : PFunctor.FreeM.Cursor.Located i main path t) (hne : t ≠ s) :
    Pr{let result ← OracleComp.ofFreeM (PFunctor.FreeM.map
        (fun second => classifyForkViewSep main qb i g cf t {
          occurrence := located.occurrence
          first := located.completion
          second := second }) located.occurrence.complete)}[
        result.map (cf ∘ Prod.fst) = some (some s)] = 0 :=
  (prEvent_map (OracleComp.ofFreeM located.occurrence.complete) _ _).trans
    (prEvent_eq_zero_of_forall_not _ _ fun second h => by grind [classifyForkViewSep])

/-- Pair success partitions into a separated guarded fork or a same-fibre collision.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:560, Apache-2.0 -/
theorem prEvent_contextForkPair_le_guardedSep_add_collisionSep [DecidableEq ι]
    [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let r ← contextForkPair main qb i cf s}[r = some (some s, some s)] ≤
      Pr{let r ← guardedContextForkSep main qb i g cf s}[r.isSome] +
        Pr{let r ← contextForkViewCollisionSep main qb i g cf s}[r = some s] := by
  let source := contextForkView main i s
  let pairGood : Option (PFunctor.FreeM.Cursor.ForkView i main (s : Nat)) → Prop
    | none => False
    | some view =>
        cf (PFunctor.FreeM.output main view.firstPath) = some s ∧
        cf (PFunctor.FreeM.output main view.secondPath) = some s
  let guardGood : Option (PFunctor.FreeM.Cursor.ForkView i main (s : Nat)) → Prop :=
    fun view? => (view?.bind (classifyForkViewSep main qb i g cf s)).isSome
  let collisionGood : Option (PFunctor.FreeM.Cursor.ForkView i main (s : Nat)) → Prop :=
    fun view? => collideForkViewSep main qb i g cf s view? = some s
  have hpoint : ∀ view?, pairGood view? → guardGood view? ∨ collisionGood view? := by
    rintro (_ | view) <;> simp only [pairGood] <;>
      grind [classifyForkViewSep, collideForkViewSep]
  have hpair : Pr{let r ← contextForkPair main qb i cf s}[r = some (some s, some s)] =
      Pr{let v ← source}[pairGood v] := by
    rw [contextForkPair, observedForkPair, prEvent_map]
    exact prEvent_congr _ _ _ fun view? => by rcases view? with _ | view <;> simp [pairGood]
  have hguard : Pr{let v ← source}[guardGood v] =
      Pr{let r ← guardedContextForkSep main qb i g cf s}[r.isSome] :=
    (prEvent_map source (fun view? => view?.bind (classifyForkViewSep main qb i g cf s))
      (fun r => r.isSome)).symm
  have hcollision : Pr{let v ← source}[collisionGood v] =
      Pr{let r ← contextForkViewCollisionSep main qb i g cf s}[r = some s] :=
    (prEvent_map source (collideForkViewSep main qb i g cf s) (· = some s)).symm
  rw [hpair, ← hguard, ← hcollision]
  exact (prEvent_mono source _ _ fun view? => hpoint view?).trans
    (prEvent_or_le source guardGood collisionGood)

/-- **The one genuinely new estimate.** A fresh uniform focused answer lands in the fibre of
the first answer with probability at most `κ / |Range|`.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:596, Apache-2.0 -/
theorem prEvent_contextForkCollisionSep_le_main_mul [DecidableEq ι]
    [OracleSpec.UniformAnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) [Fintype (spec.Range i)]
    (g : spec.Range i → β) (κ : ℕ)
    (hκ : ∀ b : β, (Finset.univ.filter fun a : spec.Range i => g a = b).card ≤ κ)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let r ← contextForkCollisionSep main qb i g cf s}[r = some s] ≤
      Pr{let x ← main}[cf x = some s] * ((κ : ℝ≥0∞) / Fintype.card (spec.Range i)) := by
  have hpaths : (PFunctor.FreeM.output main <$> PFunctor.FreeM.withPath main :
      OracleComp spec α) = main := PFunctor.FreeM.map_output_withPath main
  conv_rhs => rw [← hpaths, prEvent_map]
  refine prEvent_bind_le_prEvent_mul_of_forall_le _ _ _ _ (fun path hcf => ?_)
    (fun path hcf => ?_)
  · simp only [contextForkCollisionContSep]
    rcases PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s
      with _ | located
    · simp
    · refine (prEvent_bind_mono_of_forall_le _ _ (fun second => pure second) _
        (fun second => g located.completion.answer = g second) fun second => ?_).trans ?_
      · by_cases heq : g located.completion.answer = g second <;> simp [hcf, heq]
      · rw [bind_pure, prEvent_liftM_query_eq_card_div]
        gcongr
        have := hκ (g located.completion.answer)
        simpa only [eq_comm] using this
  · simp only [contextForkCollisionContSep]
    rcases PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s
      with _ | located
    · simp
    · refine prEvent_eq_zero_of_forall_mem_support _ _ fun r hr => ?_
      obtain ⟨second, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
      simp only [hcf, and_false, ite_false, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:628, Apache-2.0
theorem prEvent_contextForkViewCollisionSep_le_collisionSep [DecidableEq ι]
    [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let r ← contextForkViewCollisionSep main qb i g cf s}[r = some s] ≤
      Pr{let r ← contextForkCollisionSep main qb i g cf s}[r = some s] := by
  let paths : OracleComp spec (PFunctor.FreeM.Path main) := PFunctor.FreeM.withPath main
  let viewCollision : PFunctor.FreeM.Path main →
      OracleComp spec (Option (Fin (qb i + 1))) := fun path =>
    match PFunctor.FreeM.Cursor.locateAt? (P := spec.toPFunctor) i main path s with
    | none => pure none
    | some located =>
        PFunctor.FreeM.bind
          (PFunctor.FreeM.lift (P := spec.toPFunctor) i) fun secondAnswer =>
            (fun secondSuffix =>
              collideForkViewSep main qb i g cf s (some {
                occurrence := located.occurrence
                first := located.completion
                second := ⟨secondAnswer, secondSuffix⟩ })) <$>
              PFunctor.FreeM.withPath (located.occurrence.resume secondAnswer)
  have hsource : contextForkViewCollisionSep main qb i g cf s =
      paths >>= viewCollision := by
    unfold contextForkViewCollisionSep contextForkView
    rw [PFunctor.FreeM.Cursor.map_locateAndForkAt]
    apply congrArg (fun k => paths >>= k)
    funext path
    simp only [viewCollision]
    rcases PFunctor.FreeM.Cursor.locateAt?
        (P := spec.toPFunctor) i main path s with _ | located
    · rfl
    · simp [PFunctor.FreeM.Cursor.Located.fork]
  rw [hsource, contextForkCollisionSep]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun path => ?_
  simp only [viewCollision, contextForkCollisionContSep]
  rcases hlocated : PFunctor.FreeM.Cursor.locateAt?
      (P := spec.toPFunctor) i main path s with _ | located
  · exact le_rfl
  · let continuation : spec.Range i → OracleComp spec (Option (Fin (qb i + 1))) :=
      fun secondAnswer =>
        (fun secondSuffix =>
          collideForkViewSep main qb i g cf s (some {
            occurrence := located.occurrence
            first := located.completion
            second := ⟨secondAnswer, secondSuffix⟩ })) <$>
          PFunctor.FreeM.withPath (located.occurrence.resume secondAnswer)
    change Pr{let r ← ((liftM (query i) : OracleComp spec (spec.Range i)) >>= continuation)}[
      r = some s] ≤ _
    refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun secondAnswer => ?_
    rw [prEvent_map]
    by_cases heq : g located.completion.answer = g secondAnswer
    · by_cases hcf : cf (PFunctor.FreeM.output main path) = some s
      · simp only [heq, hcf, and_self, ite_true]
        rw [prEvent_pure]
        simp only [ite_true]
        exact prEvent_le_one _
      · have hfirst : cf (PFunctor.FreeM.output main located.completion.path) ≠ some s := by
          rw [located.path_eq]; exact hcf
        refine (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun _ h => ?_)).trans zero_le
        simp [collideForkViewSep, PFunctor.FreeM.Cursor.ForkView.firstPath, hfirst] at h
    · refine (le_of_eq (prEvent_eq_zero_of_forall_not _ _ fun _ h => ?_)).trans zero_le
      simp [collideForkViewSep, PFunctor.FreeM.Cursor.ForkView.firstAnswer,
        PFunctor.FreeM.Cursor.ForkView.secondAnswer, heq] at h

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:704, Apache-2.0
theorem sq_sub_mul_le_prEvent_guardedContextForkSep [DecidableEq ι]
    [OracleSpec.UniformAnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) [Fintype (spec.Range i)]
    (g : spec.Range i → β) (κ : ℕ)
    (hκ : ∀ b : β, (Finset.univ.filter fun a : spec.Range i => g a = b).card ≤ κ)
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) (s : Fin (qb i + 1)) :
    Pr{let x ← main}[cf x = some s] ^ 2 -
        Pr{let x ← main}[cf x = some s] * ((κ : ℝ≥0∞) / Fintype.card (spec.Range i)) ≤
      Pr{let r ← guardedContextForkSep main qb i g cf s}[r.isSome] :=
  tsub_le_iff_right.2 <|
    (sq_prEvent_main_le_contextForkPair main qb i cf hreach s).trans <|
    (prEvent_contextForkPair_le_guardedSep_add_collisionSep main qb i g cf s).trans <|
      add_le_add le_rfl
        ((prEvent_contextForkViewCollisionSep_le_collisionSep main qb i g cf s).trans
          (prEvent_contextForkCollisionSep_le_main_mul main qb i g κ hκ cf s))

-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:719, Apache-2.0
theorem prEvent_guardedContextForkSep_eq_contextForkSep_component [DecidableEq ι]
    [OracleSpec.AnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) (g : spec.Range i → β)
    (cf : α → Option (Fin (qb i + 1))) (s : Fin (qb i + 1)) :
    Pr{let r ← guardedContextForkSep main qb i g cf s}[r.isSome] =
      Pr{let r ← contextForkSep main qb i g cf}[r.map (cf ∘ Prod.fst) = some (some s)] := by
  unfold guardedContextForkSep contextForkSep
  rw [PFunctor.FreeM.Cursor.filterMapLocateAndForkAt_eq_bind_complete,
    PFunctor.FreeM.Cursor.filterMapLocateAndForkBy_eq_bind_complete]
  classical
  refine prEvent_ofFreeM_bind_congr' _ _ _ _ _ fun path => ?_
  rcases hcf : cf (PFunctor.FreeM.output main path) with _ | t
  · dsimp only
    rcases hloc : PFunctor.FreeM.Cursor.locateAt?
        (P := spec.toPFunctor) i main path s with _ | located
    · dsimp only
      simp only [prEvent_ofFreeM_pure']
      simp
    · have hfirst :
          cf (PFunctor.FreeM.output main located.completion.path) = none := by
        simpa only [located.path_eq] using hcf
      dsimp only
      rw [prEvent_classifyForkViewSep_isSome_eq_zero_of_first_ne
        main qb i g cf s located (by simp [hfirst])]
      simp only [prEvent_ofFreeM_pure']
      simp
  · by_cases hts : t = s
    · subst t
      dsimp only
      rcases hloc : PFunctor.FreeM.Cursor.locateAt?
          (P := spec.toPFunctor) i main path s with _ | located
      · dsimp only
        simp only [prEvent_ofFreeM_pure']
        simp
      · dsimp only
        rw [prEvent_ofFreeM_map', prEvent_ofFreeM_map']
        exact prEvent_congr _ _ _ fun second =>
          (classifyForkViewSep_component_iff main qb i g cf s {
            occurrence := located.occurrence
            first := located.completion
            second := second }).symm
    · dsimp only
      trans (0 : ℝ≥0∞)
      · rcases hlocFixed : PFunctor.FreeM.Cursor.locateAt?
            (P := spec.toPFunctor) i main path s with _ | locatedFixed
        · dsimp only
          simp only [prEvent_ofFreeM_pure']
          simp
        · have hfirstNe :
              cf (PFunctor.FreeM.output main locatedFixed.completion.path) ≠ some s := by
            simp only [locatedFixed.path_eq, hcf]
            grind
          exact prEvent_classifyForkViewSep_isSome_eq_zero_of_first_ne
            main qb i g cf s locatedFixed hfirstNe
      · rcases hlocDynamic : PFunctor.FreeM.Cursor.locateAt?
            (P := spec.toPFunctor) i main path t with _ | locatedDynamic
        · dsimp only
          simp only [prEvent_ofFreeM_pure']
          simp
        · exact (prEvent_classifyForkViewSep_component_eq_zero_of_ne
            main qb i g cf t s locatedDynamic hts).symm

/-- **Replay forking bound with separated answers.**
`acc * (acc / q - κ / h) ≤ Pr[contextForkSep succeeds]`.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/ReplayFork.lean:784, Apache-2.0 -/
theorem le_prEvent_isSome_contextForkSep [DecidableEq ι]
    [OracleSpec.UniformAnswerMeasure spec]
    (main : OracleComp spec α) (qb : ι → ℕ) (i : ι) [Fintype (spec.Range i)]
    (g : spec.Range i → β) (κ : ℕ)
    (hκ : ∀ b : β, (Finset.univ.filter fun a : spec.Range i => g a = b).card ≤ κ)
    (cf : α → Option (Fin (qb i + 1)))
    (hreach : PathCfReachable main qb i cf) :
    (let acc : ℝ≥0∞ := ∑ s, Pr{let x ← main}[cf x = some s]
     let c : ℝ≥0∞ := (κ : ℝ≥0∞) / Fintype.card (spec.Range i)
     let q := qb i + 1
     acc * (acc / q - c)) ≤ Pr{let r ← contextForkSep main qb i g cf}[r.isSome] := by
  dsimp only
  set ps : Fin (qb i + 1) → ℝ≥0∞ := fun s => Pr{let x ← main}[cf x = some s]
  set c : ℝ≥0∞ := (κ : ℝ≥0∞) / Fintype.card (spec.Range i)
  have hsum : (∑ s, ps s) ≠ ⊤ :=
    ne_top_of_le_ne_top one_ne_top (sum_prEvent_eq_some_le_one main cf)
  have hcard : ((Finset.univ : Finset (Fin (qb i + 1))).card : ℝ≥0∞) =
      ((qb i + 1 : ℕ) : ℝ≥0∞) := by simp
  calc
    (∑ s, ps s) * ((∑ s, ps s) / ((qb i + 1 : ℕ) : ℝ≥0∞) - c)
        ≤ ∑ s, (ps s ^ 2 - ps s * c) := by
          have hbound := ENNReal.mul_tsub_inv_le_sum_sq_sub_div univ ps c⁻¹ hsum
          simp only [inv_inv, div_eq_mul_inv ((ps _)), hcard] at hbound
          exact hbound
    _ ≤ ∑ s, Pr{let r ← guardedContextForkSep main qb i g cf s}[r.isSome] :=
          Finset.sum_le_sum fun s _ =>
            sq_sub_mul_le_prEvent_guardedContextForkSep main qb i g κ hκ cf hreach s
    _ = ∑ s, Pr{let r ← contextForkSep main qb i g cf}[r.map (cf ∘ Prod.fst) = some (some s)] :=
          Finset.sum_congr rfl fun s _ =>
            prEvent_guardedContextForkSep_eq_contextForkSep_component main qb i g cf s
    _ ≤ _ := sum_prEvent_option_map_eq_some_le_isSome _ _

end eventBounds

end Wallet.Sep
