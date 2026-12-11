import Wallet.Refine.MaxRatio
import VCVio.EvalDist.MeasureTVDist.Bind
import VCVio.EvalDist.MeasureTVDist.Event

/-!
# The additive hybrid for the nonce

The max-ratio route (`MaxRatio`) loses a factor `c` per signature: `Pr[E | W1] ≤ c ^ qS · Pr[E | W2]`.
Here the same experiment is compared **additively**, one signature at a time, in total variation:

* `tv mx my`: VCVio's extended total variation `measureETVDist` (supremum over events of the
  absolute mass difference) with the discrete σ-algebra; `prEvent_le_add_tv`: every event moves by
  at most `tv`; `tv_bind_le`: `tv (mx >>= f) (my >>= g) ≤ tv mx my + sup_x tv (f x) (g x)`
  (VCVio `measureETVDist_bind_bind_le_add_lintegral`); `tv_map_le`, `tv_self`.
* `run_tv`, `experiment_tv` (generic): two schemes in the random-oracle model with the same key
  generation and verification that sign as `ns₁ >>= body` and `ns₂ >>= body`: for an adversary with
  at most `qS` signing queries, the whole transcript-and-cache experiments are within
  `qS · tv ns₁ ns₂` (hybrid over the signing queries: each signing step costs `tv ns₁ ns₂`, every
  other step costs `0`).
* `hybrid_withNonce`: at the limb scheme, for every event `E` of the transcript and final cache,
  `Pr[E | withNonce ns] ≤ Pr[E | deployedLimb] + qS · tv ns ($ᵗ F)`. No factor depends on `qS`
  except the additive one.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg MeasureTheory
open scoped ENNReal

namespace Wallet.Refine.Hybrid

open Wallet.Refine.MaxRatio

/-! ## Total variation of probabilistic computations -/

/-- Total variation (VCVio `measureETVDist`, discrete σ-algebra): the supremum over events of
`|Pr[E | mx] - Pr[E | my]|`. -/
noncomputable def tv {α : Type} (mx my : ProbComp α) : ℝ≥0∞ :=
  @measureETVDist ProbComp α _ ⊤ mx my

theorem tv_self {α : Type} (mx : ProbComp α) : tv mx mx = 0 := by
  let : MeasurableSpace α := ⊤
  exact measureETVDist_self mx

theorem tv_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : tv mx my = 0 := h ▸ tv_self mx

/-- Every event moves by at most the total variation. -/
theorem prEvent_le_add_tv {α : Type} (mx my : ProbComp α) (p : α → Prop) :
    Pr{let x ← mx}[p x] ≤ Pr{let y ← my}[p y] + tv mx my := by
  let : MeasurableSpace α := ⊤
  exact prEvent_le_prEvent_add_measureETVDist mx my p measurable_from_top

theorem tv_map_le {α β : Type} (mx my : ProbComp α) (f : α → β) :
    tv (f <$> mx) (f <$> my) ≤ tv mx my := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  exact measureETVDist_map_le mx my f measurable_from_top

/-- **Total variation along a bind**: prefix distance plus the worst continuation distance. -/
theorem tv_bind_le {α β : Type} {mx my : ProbComp α} {f g : α → ProbComp β} {ε δ : ℝ≥0∞}
    (h : tv mx my ≤ ε) (hfg : ∀ x, tv (f x) (g x) ≤ δ) : tv (mx >>= f) (my >>= g) ≤ ε + δ := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have key := measureETVDist_bind_bind_le_add_lintegral mx my f g measurable_from_top
    measurable_from_top (fun _ => δ) (Filter.Eventually.of_forall hfg)
  refine key.trans (add_le_add h ?_)
  rw [lintegral_const]
  calc δ * 𝒟[my] Set.univ ≤ δ * 1 := by gcongr; exact evalDist_apply_univ_le_one my
    _ = δ := mul_one δ

/-! ## The hybrid over the signing queries -/

section experiment

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {M PK SK S N : Type}

variable (alg₁ alg₂ : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
  (ns₁ ns₂ : ProbComp N) (body : PK → SK → M → N → OracleComp (unifSpec + hs) S)

/-- One signing step costs at most `tv ns₁ ns₂`. -/
theorem signing_step_tv
    (h₁ : ∀ pk sk m, alg₁.sign pk sk m = (liftM ns₁ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (h₂ : ∀ pk sk m, alg₂.sign pk sk m = (liftM ns₂ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (pk : PK) (sk : SK) (m : M) (s : hs.QueryCache) :
    tv ((simulateQ hs.romImpl ((alg₁.signingOracle pk sk m).run)).run s)
      ((simulateQ hs.romImpl ((alg₂.signingOracle pk sk m).run)).run s) ≤ tv ns₁ ns₂ := by
  simp only [signingOracle, QueryImpl.withLogging_apply, h₁, h₂, WriterT.run_bind',
    WriterT.run_monadLift', WriterT.run_tell, WriterT.run_pure', bind_assoc, map_bind,
    simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map, simulateQ_romImpl_liftM_run,
    bind_map_left]
  exact (tv_bind_le (δ := 0) le_rfl fun r => (tv_self _).le).trans (by rw [add_zero])

/-- The signing run moves by at most `q · tv ns₁ ns₂` when the adversary makes at most `q`
signing queries. -/
theorem run_tv
    (h₁ : ∀ pk sk m, alg₁.sign pk sk m = (liftM ns₁ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (h₂ : ∀ pk sk m, alg₂.sign pk sk m = (liftM ns₂ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (pk : PK) (sk : SK) {α : Type} (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) (q : ℕ)
    (hq : IsQueryBoundP oa (IsSignQuery (hs := hs) (M := M) (S := S)) q) (s : hs.QueryCache) :
    tv ((simulateQ hs.romImpl (alg₁.runWithSigningOracle pk sk oa)).run s)
      ((simulateQ hs.romImpl (alg₂.runWithSigningOracle pk sk oa)).run s) ≤ q * tv ns₁ ns₂ := by
  induction oa using OracleComp.inductionOn generalizing q s with
  | pure a =>
    exact (le_of_eq (tv_of_eq (by simp only [runWithSigningOracle, simulateQ_pure]))).trans
      bot_le
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [runWithSigningOracle] at ih ⊢
    rw [run_query_bind, run_query_bind]
    rcases t with u | m
    · have hstep : ((unifSpec + hs).passthrough + alg₁.signingOracle pk sk) (.inl u) =
          ((unifSpec + hs).passthrough + alg₂.signingOracle pk sk) (.inl u) := rfl
      rw [hstep]
      refine (tv_bind_le (ε := 0) (δ := q * tv ns₁ ns₂) (tv_self _).le fun z => ?_).trans
        (by rw [zero_add])
      have hz : IsQueryBoundP (k z.1.1) (IsSignQuery (hs := hs) (M := M) (S := S)) q := by
        simpa [IsSignQuery] using hq.2 z.1.1
      exact (tv_map_le _ _ _).trans (ih z.1.1 q hz z.2)
    · have hq0 : 0 < q := by simpa [IsSignQuery] using hq.1
      refine (tv_bind_le (δ := ((q - 1 : ℕ) : ℝ≥0∞) * tv ns₁ ns₂)
        (signing_step_tv alg₁ alg₂ ns₁ ns₂ body h₁ h₂ pk sk m s) fun z => ?_).trans (le_of_eq ?_)
      · have hz : IsQueryBoundP (k z.1.1) (IsSignQuery (hs := hs) (M := M) (S := S)) (q - 1) := by
          simpa [IsSignQuery] using hq.2 z.1.1
        exact (tv_map_le _ _ _).trans (ih z.1.1 (q - 1) hz z.2)
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        push_cast
        ring

/-- **The hybrid, generic.** Two schemes with the same key generation and verification that sign
as `ns₁ >>= body` and `ns₂ >>= body`: for an adversary making at most `qS` signing queries, the
transcript-and-cache experiments (from any cache) are within `qS · tv ns₁ ns₂`. -/
theorem experiment_tv
    (h₁ : ∀ pk sk m, alg₁.sign pk sk m = (liftM ns₁ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (h₂ : ∀ pk sk m, alg₂.sign pk sk m = (liftM ns₂ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (hkey : alg₁.keygen = alg₂.keygen) (hver : alg₁.verify = alg₂.verify)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) (qS : ℕ)
    (hq : ∀ pk, IsQueryBoundP (main pk) (IsSignQuery (hs := hs) (M := M) (S := S)) qS)
    (s : hs.QueryCache) :
    tv ((simulateQ hs.romImpl (unforgeableTranscriptExperiment (sigAlg := alg₁) ⟨main⟩)).run s)
      ((simulateQ hs.romImpl (unforgeableTranscriptExperiment (sigAlg := alg₂) ⟨main⟩)).run s) ≤
      qS * tv ns₁ ns₂ := by
  simp only [unforgeableTranscriptExperiment_def, simulateQ_bind, StateT.run_bind, hkey]
  refine (tv_bind_le (ε := 0) (δ := qS * tv ns₁ ns₂) (tv_self _).le fun z => ?_).trans
    (by rw [zero_add])
  rcases z with ⟨⟨pk, sk⟩, s'⟩
  refine (tv_bind_le (δ := 0) (run_tv alg₁ alg₂ ns₁ ns₂ body h₁ h₂ pk sk (main pk) qS (hq pk) s')
    fun w => ?_).trans (by rw [add_zero])
  rcases w with ⟨⟨⟨msg, σ⟩, log⟩, s''⟩
  simp only [hver]
  exact (tv_self _).le

/-- Every event of the experiment: `Pr[E | alg₁] ≤ Pr[E | alg₂] + qS · tv ns₁ ns₂`. -/
theorem experiment_prEvent_le
    (h₁ : ∀ pk sk m, alg₁.sign pk sk m = (liftM ns₁ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (h₂ : ∀ pk sk m, alg₂.sign pk sk m = (liftM ns₂ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (hkey : alg₁.keygen = alg₂.keygen) (hver : alg₁.verify = alg₂.verify)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) (qS : ℕ)
    (hq : ∀ pk, IsQueryBoundP (main pk) (IsSignQuery (hs := hs) (M := M) (S := S)) qS)
    (s : hs.QueryCache) (E : UnforgeableTranscript M PK SK S × hs.QueryCache → Prop) :
    Pr{let z ← (simulateQ hs.romImpl (unforgeableTranscriptExperiment (sigAlg := alg₁) ⟨main⟩)).run s}[
        E z] ≤
      Pr{let z ← (simulateQ hs.romImpl
        (unforgeableTranscriptExperiment (sigAlg := alg₂) ⟨main⟩)).run s}[E z] + qS * tv ns₁ ns₂ :=
  (prEvent_le_add_tv _ _ E).trans
    (add_le_add le_rfl (experiment_tv alg₁ alg₂ ns₁ ns₂ body h₁ h₂ hkey hver main qS hq s))

end experiment

/-! ## At the limb scheme -/

section limb

open Wallet.Refine.KeyPrefixGame

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)

/-- **The additive hybrid for the nonce.** For a nonce sampler `ns`, every adversary with at most
`qS` signing queries and every event `E` of the transcript and final cache:
`Pr[E | withNonce ns] ≤ Pr[E | deployedLimb] + qS · tv ns ($ᵗ F)`. -/
theorem hybrid_withNonce (ns : ProbComp F)
    (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) (qH qS : ℕ)
    (hQ : adv.RomQueryBound qH qS)
    (E : UnforgeableTranscript (Msg L) G F (F × F) × (List L →ₒ Dig).QueryCache → Prop) :
    Pr{let z ← (simulateQ (List L →ₒ Dig).romImpl (unforgeableTranscriptExperiment
        (sigAlg := withNonce F G g encode ptLimbs ns) ⟨adv.main⟩)).run ∅}[E z] ≤
      Pr{let z ← (simulateQ (List L →ₒ Dig).romImpl
        (unforgeableTranscriptExperiment adv)).run ∅}[E z] + qS * tv ns ($ᵗ F) :=
  experiment_prEvent_le (withNonce F G g encode ptLimbs ns) (deployedLimb F G g encode ptLimbs) ns
    ($ᵗ F) (limbBody F G g encode ptLimbs) (fun _ _ _ => rfl)
    (sign_deployedLimb F G g encode ptLimbs) rfl rfl adv.main qS (fun pk => (hQ pk).2) ∅ E

end limb

end Wallet.Refine.Hybrid
