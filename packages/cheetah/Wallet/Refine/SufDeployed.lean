import Wallet.Refine.Suf
import Wallet.Refine.Full
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# SUF-CMA of the deployed `(c, s)` form (part 1)

* `sufAdvantage_le`: the SUF analogue of `Deployed.unforgeableAdvantage_le`: the SUF-CMA advantage
  of a deployed-form forger is at most that of the same named reduction `Deployed.reduce` against the
  model `(R, z)` scheme. The deployed log `(m, (c, s))` and the model log `(m, (R, s))` are linked
  through the random oracle only (`c = encode (H (m, R))`), so the proof runs both experiments off
  one joint computation (`joint`, built on the auxiliary scheme `aux` that logs `(R, z, d)`) and
  uses a support invariant of the lazy random-oracle run: every logged `(m, R)` is cached with the
  logged digest, and so is the final verification point.
* `sufAdvantage_direct_eq`, `sufAdvantage_withNonzeroKey_le` (in `SufDeployedFull.lean`): SUF analogues of signer
  identification and of the nonzero-key hop.
* `deployed_suf_cma_full`, `deployed_suf_cma_full_trunc` (in `SufDeployedFull.lean`): the SUF analogue of
  `Full.deployed_euf_cma_full(_trunc)` (same bound).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec DiffieHellman FiatShamir Schnorr SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.SufDeployed

open Wallet.Refine.Deployed Wallet.Refine.Suf

/-! ## Random-oracle facts -/

section rom

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]

theorem rom_mono {β : Type} (ob : OracleComp (unifSpec + hs) β) (s : hs.QueryCache)
    (z : β × hs.QueryCache) (hz : z ∈ support ((simulateQ hs.romImpl ob).run s)) : s ≤ z.2 :=
  OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl ob hz

theorem rom_query_cached (x : ι) (s : hs.QueryCache) (z : hs.Range x × hs.QueryCache)
    (hz : z ∈ support ((simulateQ hs.romImpl
      (liftM ((unifSpec + hs).query (Sum.inr x)) : OracleComp (unifSpec + hs) (hs.Range x))).run
        s)) :
    z.2 x = some z.1 := by
  rw [simulateQ_spec_query, romImpl_apply_inr, randomOracle.run_eq] at hz
  cases hsx : s x with
  | some v =>
    rw [hsx] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hsx
  | none =>
    rw [hsx] at hz
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨v, -, rfl⟩ := hz
    exact QueryCache.cacheQuery_self _ _ _

end rom

/-- The SUF-CMA advantage in the random-oracle runtime as an event of the transcript run. -/
theorem strongUnforgeableAdvantage_rom_eq {ι : Type} [DecidableEq ι] {hs : OracleSpec ι}
    [∀ t, SampleableType (hs.Range t)] {M PK SK S : Type}
    {alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S}
    (adv : StrongUnforgeableAdversary alg) :
    strongUnforgeableAdvantage (ProbCompRuntime.rom hs) adv =
      Pr{let z ← (simulateQ hs.romImpl
        (unforgeableTranscriptExperiment adv.toUnforgeableAdversary)).run ∅}[
        z.1.strongWins = true] := by
  rw [strongUnforgeableAdvantage, ProbCompRuntime.rom_evalDist,
    ← map_strongWins_unforgeableTranscriptExperiment, simulateQ_map, StateT.run'_eq,
    StateT.run_map, Functor.map_map, ← prEvent_eq_evalDist_singleton, prEvent_map]

section deployed

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) (M : Type) [DecidableEq M]

/-- The auxiliary scheme: the model signer followed by the deployed second hash query at
`(m, R)`, returning `(R, z, d)`. -/
def aux : SignatureAlg (OracleComp (unifSpec + (M × G →ₒ Dig))) M G F (G × F × Dig) where
  keygen := (model F G g encode M).keygen
  sign pk sk msg := do
    let Rz ← (model F G g encode M).sign pk sk msg
    let d ← HasQuery.query (spec := (M × G →ₒ Dig)) (msg, Rz.1)
    pure (Rz.1, Rz.2, d)
  verify _ _ _ := pure true

/-- Answer a deployed signing query from an `aux` signing query. -/
def adapt :
    QueryImpl ((unifSpec + (M × G →ₒ Dig)) + (M →ₒ F × F))
      (OracleComp ((unifSpec + (M × G →ₒ Dig)) + (M →ₒ G × F × Dig)))
  | .inl t => (query (spec := (unifSpec + (M × G →ₒ Dig)) + (M →ₒ G × F × Dig)) (.inl t) :
      OracleComp _ _)
  | .inr msg => do
      let x ← (query (spec := (unifSpec + (M × G →ₒ Dig)) + (M →ₒ G × F × Dig)) (.inr msg) :
        OracleComp _ (G × F × Dig))
      pure (encode x.2.2, x.2.1)

/-- The deployed log entry of an `aux` log entry. -/
def gD (e : (_ : M) × (G × F × Dig)) : (_ : M) × (F × F) := ⟨e.1, (encode e.2.2.2, e.2.2.1)⟩

/-- The model log entry of an `aux` log entry. -/
def gM (e : (_ : M) × (G × F × Dig)) : (_ : M) × (G × F) := ⟨e.1, (e.2.1, e.2.2.1)⟩

/-- The deployed signing stage is the `aux` signing stage behind `adapt`, log mapped by `gD`. -/
theorem run_deployed_eq (pk : G) (sk : F) {α : Type}
    (oa : OracleComp ((unifSpec + (M × G →ₒ Dig)) + (M →ₒ F × F)) α) :
    (deployed F G g encode M).runWithSigningOracle pk sk oa =
      (fun z => (z.1, z.2.map (gD F G encode M))) <$>
        (aux F G g encode M).runWithSigningOracle pk sk (simulateQ (adapt F G encode M) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, QueryImpl.passthrough_add] at ih
    cases t with
    | inl t =>
      simp [runWithSigningOracle, adapt, signingOracle, QueryImpl.passthrough_add, ih]
    | inr msg =>
      simp [runWithSigningOracle, adapt, signingOracle, deployed, aux, QueryImpl.passthrough_add]
      refine bind_congr fun a => ?_
      refine bind_congr fun d => ?_
      have h := congrArg (fun x => (fun p : α × QueryLog (M →ₒ F × F) =>
        (p.1, (⟨msg, (encode d, a.2)⟩ : (_ : M) × (F × F)) :: p.2)) <$> x) (ih (encode d, a.2))
      simpa [Functor.map_map, gD, deployed, aux] using h

/-- The model signing stage of `reduce` is the `aux` signing stage behind `adapt`, log mapped by
`gM`. -/
theorem run_model_eq (pk : G) (sk : F) {α : Type}
    (oa : OracleComp ((unifSpec + (M × G →ₒ Dig)) + (M →ₒ F × F)) α) :
    (model F G g encode M).runWithSigningOracle pk sk (simulateQ (signImpl F G encode M) oa) =
      (fun z => (z.1, z.2.map (gM F G M))) <$>
        (aux F G g encode M).runWithSigningOracle pk sk (simulateQ (adapt F G encode M) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, QueryImpl.passthrough_add] at ih
    cases t with
    | inl t =>
      simp [runWithSigningOracle, adapt, signImpl, signingOracle, QueryImpl.passthrough_add, ih]
    | inr msg =>
      simp [runWithSigningOracle, adapt, signImpl, signingOracle, aux, QueryImpl.passthrough_add]
      refine bind_congr fun a => ?_
      refine bind_congr fun d => ?_
      have h := congrArg (fun x => (fun p : α × QueryLog (M →ₒ G × F) =>
        (p.1, (⟨msg, a⟩ : (_ : M) × (G × F)) :: p.2)) <$> x) (ih (encode d, a.2))
      simpa [Functor.map_map, gM, aux] using h

end deployed


section joint

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) (M : Type) [DecidableEq M]

/-- The joint computation behind both SUF experiments: keys, the `aux` signing stage behind
`adapt` (log of `(m, (R, z, d))`), the deployed forgery `(m, (c, s))`, and the digest at the
verification point `(m, s • g - c • pk)`. -/
def joint (adv : UnforgeableAdversary (deployed F G g encode M)) :
    OracleComp (unifSpec + (M × G →ₒ Dig))
      (G × QueryLog (M →ₒ (G × F × Dig)) × (M × (F × F)) × Dig) := do
  let keys ← (model F G g encode M).keygen
  let z ← (aux F G g encode M).runWithSigningOracle keys.1 keys.2
    (simulateQ (adapt F G encode M) (adv.main keys.1))
  let d ← HasQuery.query (spec := (M × G →ₒ Dig)) (z.1.1, z.1.2.2 • g - z.1.2.1 • keys.1)
  pure (keys.1, z.2, z.1, d)

/-- The deployed SUF success bit of a joint outcome. -/
noncomputable def sD (w : G × QueryLog (M →ₒ (G × F × Dig)) × (M × (F × F)) × Dig) : Bool :=
  sufFresh (w.2.1.map (gD F G encode M)) w.2.2.1.1 w.2.2.1.2 &&
    decide (w.2.2.1.2.1 = encode w.2.2.2)

/-- The model SUF success bit of `reduce` at a joint outcome. -/
noncomputable def sM (w : G × QueryLog (M →ₒ (G × F × Dig)) × (M × (F × F)) × Dig) : Bool :=
  sufFresh (w.2.1.map (gM F G M)) w.2.2.1.1 (w.2.2.1.2.2 • g - w.2.2.1.2.1 • w.1, w.2.2.1.2.2) &&
    decide (w.2.2.1.2.2 • g = (w.2.2.1.2.2 • g - w.2.2.1.2.1 • w.1) + encode w.2.2.2 • w.1)

theorem exp_deployed_eq (adv : UnforgeableAdversary (deployed F G g encode M)) :
    strongUnforgeableExperiment
        (⟨adv.main⟩ : StrongUnforgeableAdversary (deployed F G g encode M)) =
      sD F G encode M <$> joint F G g encode M adv := by
  simp only [strongUnforgeableExperiment, joint, map_bind, map_pure]
  rw [show (deployed F G g encode M).keygen = (model F G g encode M).keygen from rfl]
  refine bind_congr fun keys => ?_
  rcases keys with ⟨pk, sk⟩
  rw [run_deployed_eq, bind_map_left]
  refine bind_congr fun z => ?_
  rcases z with ⟨⟨msg, c, s⟩, log⟩
  simp [deployed, sD, sufFresh]

theorem exp_model_eq (adv : UnforgeableAdversary (deployed F G g encode M)) :
    strongUnforgeableExperiment
        (⟨(reduce F G g encode M adv).main⟩ : StrongUnforgeableAdversary (model F G g encode M)) =
      sM F G g encode M <$> joint F G g encode M adv := by
  simp only [strongUnforgeableExperiment, joint, map_bind, map_pure, reduce]
  refine bind_congr fun keys => ?_
  rcases keys with ⟨pk, sk⟩
  rw [Wire.runWithSigningOracle_map, run_model_eq, Functor.map_map, bind_map_left]
  refine bind_congr fun z => ?_
  rcases z with ⟨⟨msg, c, s⟩, log⟩
  simp [model_verify_eq, sM, sufFresh]

theorem adv_eq_pr {α : Type} (exp : OracleComp (unifSpec + (M × G →ₒ Dig)) Bool)
    (J : OracleComp (unifSpec + (M × G →ₒ Dig)) α) (s : α → Bool) (h : exp = s <$> J) :
    (FiatShamir.runtime (Commit := G) (Chal := Dig) M).evalDist exp {true} =
      Pr{let z ← (simulateQ (M × G →ₒ Dig).romImpl J).run ∅}[s z.1 = true] := by
  subst h
  rw [FiatShamir.runtime_eq_runtimeWithCache_empty, FiatShamir.runtimeWithCache_evalDist,
    Wallet.Refine.Suf.romImpl_decEq_congr (M × G →ₒ Dig) _ instDecidableEqProd, simulateQ_map,
    StateT.run'_eq, StateT.run_map, Functor.map_map, ← prEvent_eq_evalDist_singleton, prEvent_map]

theorem aux_sign_cached (pk : G) (sk : F) (msg : M) (y : G × F × Dig)
    (t₁ t₂ : (M × G →ₒ Dig).QueryCache)
    (h : (y, t₂) ∈ support ((simulateQ (M × G →ₒ Dig).romImpl
      ((aux F G g encode M).sign pk sk msg)).run t₁)) :
    t₂ (msg, y.1) = some y.2.2 := by
  simp only [aux, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
  obtain ⟨⟨Rz, t'⟩, -, ⟨d, t''⟩, hq, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact rom_query_cached _ _ _ hq

/-- **The random-oracle invariant of the joint run**: every logged `(m, R)` is cached with its
logged digest, and the verification point is cached with the final digest. -/
theorem joint_inv (adv : UnforgeableAdversary (deployed F G g encode M))
    (z : (G × QueryLog (M →ₒ (G × F × Dig)) × (M × (F × F)) × Dig) × (M × G →ₒ Dig).QueryCache)
    (hz : z ∈ support ((simulateQ (M × G →ₒ Dig).romImpl (joint F G g encode M adv)).run ∅)) :
    (∀ x ∈ z.1.2.1, z.2 (x.1, x.2.1) = some x.2.2.2) ∧
      z.2 (z.1.2.2.1.1, z.1.2.2.1.2.2 • g - z.1.2.2.1.2.1 • z.1.1) = some z.1.2.2.2 := by
  simp only [joint, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨keys, c₁⟩, -, ⟨zz, c₂⟩, hrun, ⟨d, c₃⟩, hq, rfl⟩ := hz
  have hq' := rom_query_cached _ _ _ hq
  refine ⟨fun x hx => ?_, hq'⟩
  obtain ⟨t₁, t₂, -, ht₂, hs⟩ := QueryImpl.exists_le_mem_support_run_of_mem_log_add_withLogging
    (M × G →ₒ Dig).romImpl (fun ob s z hz => rom_mono ob s z hz)
    ((aux F G g encode M).sign keys.1 keys.2) _ hrun hx
  have h1 := aux_sign_cached F G g encode M keys.1 keys.2 x.1 x.2 t₁ t₂ hs
  have h2 : c₂ ≤ c₃ := rom_mono _ _ _ hq
  exact h2 (ht₂ h1)

/-- **SUF analogue of `Deployed.unforgeableAdvantage_le`.** The SUF-CMA advantage of a
deployed-form forger is at most that of the named reduction `Deployed.reduce` against the model. -/
theorem sufAdvantage_le (adv : UnforgeableAdversary (deployed F G g encode M)) :
    strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
        (⟨adv.main⟩ : StrongUnforgeableAdversary (deployed F G g encode M)) ≤
      strongUnforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
        (⟨(reduce F G g encode M adv).main⟩ :
          StrongUnforgeableAdversary (model F G g encode M)) := by
  rw [strongUnforgeableAdvantage, strongUnforgeableAdvantage,
    adv_eq_pr G M _ _ _ (exp_deployed_eq F G g encode M adv),
    adv_eq_pr G M _ _ _ (exp_model_eq F G g encode M adv)]
  refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
  obtain ⟨hlog, hfin⟩ := joint_inv F G g encode M adv z hz
  obtain ⟨⟨pk, log, ⟨msg, c, s⟩, d⟩, cache⟩ := z
  simp only at hlog hfin h ⊢
  simp only [sD, sM, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨hfr, hc⟩ := h
  refine ⟨?_, by rw [← hc, sub_add_cancel]⟩
  rw [sufFresh_eq_true_iff] at hfr ⊢
  intro hmem
  apply hfr
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hmem
  obtain ⟨xm, xR, xz, xd⟩ := x
  simp only [gM, Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at hxe
  obtain ⟨rfl, rfl, rfl⟩ := hxe
  have hx' := hlog _ hx
  simp only at hx'
  rw [hfin] at hx'
  cases hx'
  exact List.mem_map.mpr ⟨_, hx, by simp [gD, hc]⟩

end joint

end Wallet.Refine.SufDeployed
