import Wallet.PQ.OrKey
set_option autoImplicit false

/-!
# the ROM OR-combiner

Generic tail inequality for any stateful handler, `KeygenSwap` for `M₁ ≠ M₂`, and the headline
`orK_euf_cma_rom`: no verifier purity is needed on either branch.
-/

open OracleComp OracleSpec SignatureAlg MeasureTheory Wallet.PQ.Or Wallet.PQ.OrKey

namespace Wallet.PQ.RomRt

variable {ι : Type} {spec : OracleSpec ι}

theorem run'_bind {σ α β : Type} (impl : QueryImpl spec (StateT σ ProbComp))
    (oa : OracleComp spec α) (k : α → OracleComp spec β) (s : σ) :
    (simulateQ impl (oa >>= k)).run' s =
      (simulateQ impl oa).run s >>= fun p => (simulateQ impl (k p.1)).run' p.2 := by
  rw [simulateQ_bind]
  change Prod.fst <$> ((simulateQ impl oa >>= fun x => simulateQ impl (k x)).run s) = _
  rw [StateT.run_bind]
  simp [StateT.run', map_bind]
  rfl

/-- A pointwise bound on the tails passes through any common prefix, under any stateful handler. -/
theorem run'_bind_le_add {σ α : Type} (impl : QueryImpl spec (StateT σ ProbComp))
    (oa : OracleComp spec α) (k k₁ k₂ : α → OracleComp spec Bool) (s : σ)
    (h : ∀ x s', 𝒟[(simulateQ impl (k x)).run' s'] {true} ≤
        𝒟[(simulateQ impl (k₁ x)).run' s'] {true} + 𝒟[(simulateQ impl (k₂ x)).run' s'] {true}) :
    𝒟[(simulateQ impl (oa >>= k)).run' s] {true} ≤
      𝒟[(simulateQ impl (oa >>= k₁)).run' s] {true} +
        𝒟[(simulateQ impl (oa >>= k₂)).run' s] {true} := by
  let : MeasurableSpace (α × σ) := ⊤
  rw [run'_bind, run'_bind, run'_bind, evalDist_bind_of_discrete, evalDist_bind_of_discrete,
    evalDist_bind_of_discrete,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
    Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
    ← lintegral_add_left Measurable.of_discrete]
  exact lintegral_mono fun p => h p.1 p.2

/-- Monotonicity of a final pure Boolean tail. -/
theorem tail_mono {σ β : Type} (impl : QueryImpl spec (StateT σ ProbComp))
    (x : OracleComp spec β) (f g : β → Bool) (hfg : ∀ b, f b = true → g b = true) (s : σ) :
    𝒟[(simulateQ impl (x >>= fun b => pure (f b))).run' s] {true} ≤
      𝒟[(simulateQ impl (x >>= fun b => pure (g b))).run' s] {true} := by
  let : MeasurableSpace β := ⊤
  have e : ∀ h : β → Bool, (simulateQ impl (x >>= fun b => pure (h b))).run' s =
      h <$> (simulateQ impl x).run' s := by
    intro h
    have : (x >>= fun b => pure (h b)) = h <$> x := by simp [map_eq_bind_pure_comp]
    rw [this, simulateQ_map]
    change Prod.fst <$> ((h <$> simulateQ impl x).run s) = _
    rw [StateT.run_map]
    simp [StateT.run', Functor.map_map]
    rfl
  rw [e f, e g, evalDist_map _ Measurable.of_discrete, evalDist_map _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  refine measure_mono ?_
  intro b hb
  exact hfg b hb

section keygen

variable {M₁ M₂ PK₁ SK₁ T₁ PK₂ SK₂ T₂ : Type}

/-- Independence of the two key generations, as seen by the runtime `rt` (any `M₁`, `M₂`). -/
def KeygenSwap (S₁ : SignatureAlg (OracleComp spec) M₁ PK₁ SK₁ T₁)
    (S₂ : SignatureAlg (OracleComp spec) M₂ PK₂ SK₂ T₂)
    (rt : ProbCompRuntime (OracleComp spec)) : Prop :=
  ∀ (R : Type) [MeasurableSpace R] (f : PK₁ × SK₁ → PK₂ × SK₂ → OracleComp spec R),
    rt.evalDist (S₁.keygen >>= fun a => S₂.keygen >>= fun b => f a b) =
      rt.evalDist (S₂.keygen >>= fun b => S₁.keygen >>= fun a => f a b)

theorem keygenSwap_rom (hs : OracleSpec ι) [DecidableEq ι]
    [∀ t : hs.Domain, SampleableType (hs.Range t)]
    (S₁ : SignatureAlg (OracleComp (unifSpec + hs)) M₁ PK₁ SK₁ T₁)
    (S₂ : SignatureAlg (OracleComp (unifSpec + hs)) M₂ PK₂ SK₂ T₂)
    (p : ProbComp (PK₁ × SK₁)) (hkg : S₁.keygen = liftM p) :
    KeygenSwap S₁ S₂ (ProbCompRuntime.rom hs) := by
  intro R _ f
  rw [hkg, ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  have eL : (simulateQ hs.romImpl (liftM p >>= fun a => S₂.keygen >>= fun b => f a b)).run' ∅ =
      p >>= fun a => (simulateQ hs.romImpl S₂.keygen).run ∅ >>= fun z =>
        (simulateQ hs.romImpl (f a z.1)).run' z.2 := by
    rw [simulateQ_bind, roSim.run'_liftM_bind]
    refine bind_congr fun a => ?_
    rw [run'_bind]
  have eR : (simulateQ hs.romImpl (S₂.keygen >>= fun b => liftM p >>= fun a => f a b)).run' ∅ =
      (simulateQ hs.romImpl S₂.keygen).run ∅ >>= fun z => p >>= fun a =>
        (simulateQ hs.romImpl (f a z.1)).run' z.2 := by
    rw [run'_bind]
    refine bind_congr fun z => ?_
    rw [simulateQ_bind, roSim.run'_liftM_bind]
  rw [eL, eR]
  exact evalDist_bind_bind_swap_of_uniform _ _ _

end keygen

section headline

variable {M M₁ M₂ K PK₁ SK₁ T₁ PK₂ SK₂ T₂ : Type}

/-- **ROM OR-combiner with payload-keyed freshness.** Over the lazy random oracle `hs`, the keyed
advantage against the OR scheme is at most the sum of the advantages of the two named reductions.
No verifier is assumed pure (the verifier of either branch may query the RO). -/
theorem orK_euf_cma_rom (hs : OracleSpec ι) [DecidableEq ι]
    [∀ t : hs.Domain, SampleableType (hs.Range t)]
    (S₁ : SignatureAlg (OracleComp (unifSpec + hs)) M₁ PK₁ SK₁ T₁)
    (S₂ : SignatureAlg (OracleComp (unifSpec + hs)) M₂ PK₂ SK₂ T₂)
    (pol : M → Bool) (msg₁ : M → M₁) (msg₂ : M → M₂)
    (A : UnforgeableAdversary (orAlgK S₁ S₂ pol msg₁ msg₂))
    (key : M → K) (k₁ : M₁ → K) (k₂ : M₂ → K)
    (hk₁ : ∀ m, key m = k₁ (msg₁ m)) (hk₂ : ∀ m, key m = k₂ (msg₂ m))
    (d₁ : T₁) (d₂ : T₂)
    (hswap : KeygenSwap S₁ S₂ (ProbCompRuntime.rom hs)) :
    keyedAdvantage (ProbCompRuntime.rom hs) key A ≤
      unforgeableAdvantage (ProbCompRuntime.rom hs) (leftK S₁ S₂ pol msg₁ msg₂ A d₁) +
        unforgeableAdvantage (ProbCompRuntime.rom hs) (rightK S₁ S₂ pol msg₁ msg₂ A d₂) := by
  have hR : (ProbCompRuntime.rom hs).evalDist (unforgeableExperiment
      (rightK S₁ S₂ pol msg₁ msg₂ A d₂)) =
      (ProbCompRuntime.rom hs).evalDist
        (jointK S₁ S₂ pol msg₁ msg₂ A >>= tailRK S₂ pol msg₂ d₂) := by
    rw [rightK_exp]
    have := hswap Bool (fun a b => jointTailK S₁ S₂ pol msg₁ msg₂ A a b >>=
      tailRK S₂ pol msg₂ d₂)
    simp only [jointK, jointKR, bind_assoc] at this ⊢
    exact this.symm
  unfold keyedAdvantage unforgeableAdvantage
  rw [hR, keyed_exp_eq, leftK_exp, ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist,
    ProbCompRuntime.rom_evalDist]
  refine run'_bind_le_add hs.romImpl _ _ _ _ _ ?_
  intro r s'
  rcases hr : r.sig with s | s
  · refine le_trans ?_ le_self_add
    have := tail_mono hs.romImpl (S₁.verify r.pk₁ (msg₁ r.msg) s)
      (fun v => freshK key r && v) (fun v => freshL pol msg₁ r && v) ?_ s'
    · simpa [tailOrK, tailLK, hr, projL] using this
    · intro v hv
      simp only [Bool.and_eq_true] at hv ⊢
      exact ⟨freshK_imp_freshL pol msg₁ key k₁ hk₁ r hv.1, hv.2⟩
  · refine le_trans ?_ le_add_self
    have := tail_mono hs.romImpl (S₂.verify r.pk₂ (msg₂ r.msg) s)
      (fun v => freshK key r && v) (fun v => freshR pol msg₂ r && v) ?_ s'
    · simpa [tailOrK, tailRK, hr, projR] using this
    · intro v hv
      simp only [Bool.and_eq_true] at hv ⊢
      exact ⟨freshK_imp_freshR pol msg₂ key k₂ hk₂ r hv.1, hv.2⟩

end headline

end Wallet.PQ.RomRt
