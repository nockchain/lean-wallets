import Wallet.PQ.Or
set_option autoImplicit false

/-!
# the OR-combiner with payload-keyed freshness

`orAlgK` is `Wallet.PQ.Or.orAlg` with a per-branch message translation, and
`keyedUnforgeableExperiment` replaces freshness on `M` by freshness on `key m`.
Everything is generic; no concrete type is evaluated.
-/

open OracleComp OracleSpec SignatureAlg MeasureTheory Wallet.PQ.Or

namespace Wallet.PQ.OrKey

variable {ι : Type} {spec : OracleSpec ι}
  {M M₁ M₂ K PK PK₁ SK SK₁ T T₁ PK₂ SK₂ T₂ : Type}

section scheme

variable (S₁ : SignatureAlg (OracleComp spec) M₁ PK₁ SK₁ T₁)
  (S₂ : SignatureAlg (OracleComp spec) M₂ PK₂ SK₂ T₂) (pol : M → Bool) (msg₁ : M → M₁)
  (msg₂ : M → M₂)

/-- The OR scheme over `M`, with each branch seeing a translation of the message. -/
def orAlgK : SignatureAlg (OracleComp spec) M (PK₁ × PK₂) (SK₁ × SK₂) (T₁ ⊕ T₂) where
  keygen := do
    let a ← S₁.keygen
    let b ← S₂.keygen
    pure ((a.1, b.1), (a.2, b.2))
  sign pk sk m :=
    if pol m then Sum.inl <$> S₁.sign pk.1 sk.1 (msg₁ m)
    else Sum.inr <$> S₂.sign pk.2 sk.2 (msg₂ m)
  verify pk m σ := match σ with
    | .inl s => S₁.verify pk.1 (msg₁ m) s
    | .inr s => S₂.verify pk.2 (msg₂ m) s

theorem orAlgK_keygen : (orAlgK S₁ S₂ pol msg₁ msg₂).keygen = (do
    let a ← S₁.keygen
    let b ← S₂.keygen
    pure ((a.1, b.1), (a.2, b.2))) := rfl

theorem orAlgK_verify_inl (pk : PK₁ × PK₂) (m : M) (s : T₁) :
    (orAlgK S₁ S₂ pol msg₁ msg₂).verify pk m (.inl s) = S₁.verify pk.1 (msg₁ m) s := rfl

theorem orAlgK_verify_inr (pk : PK₁ × PK₂) (m : M) (s : T₂) :
    (orAlgK S₁ S₂ pol msg₁ msg₂).verify pk m (.inr s) = S₂.verify pk.2 (msg₂ m) s := rfl

end scheme

section keyed

open scoped Classical

/-- The unforgeability experiment with freshness taken on `key msg` (the authorised payload). -/
noncomputable def keyedUnforgeableExperiment {sigAlg : SignatureAlg (OracleComp spec) M PK SK T}
    (key : M → K) (adv : UnforgeableAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, sk) ← sigAlg.keygen
  let ((msg, σ), log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
  let verified ← sigAlg.verify pk msg σ
  return !decide (key msg ∈ log.map (fun e => key e.1)) && verified

noncomputable def keyedAdvantage {sigAlg : SignatureAlg (OracleComp spec) M PK SK T}
    (rt : ProbCompRuntime (OracleComp spec)) (key : M → K)
    (adv : UnforgeableAdversary sigAlg) : ENNReal :=
  rt.evalDist (keyedUnforgeableExperiment key adv) {true}

theorem keyedUnforgeableExperiment_id {sigAlg : SignatureAlg (OracleComp spec) M PK SK T}
    (adv : UnforgeableAdversary sigAlg) :
    keyedUnforgeableExperiment (fun m : M => m) adv = unforgeableExperiment adv := by
  simp [keyedUnforgeableExperiment, unforgeableExperiment,
    QueryLog.wasQueried_eq_decide_mem_map_fst]

theorem keyedAdvantage_id {sigAlg : SignatureAlg (OracleComp spec) M PK SK T}
    (rt : ProbCompRuntime (OracleComp spec)) (adv : UnforgeableAdversary sigAlg) :
    keyedAdvantage rt (fun m : M => m) adv = unforgeableAdvantage rt adv := by
  unfold keyedAdvantage unforgeableAdvantage
  rw [keyedUnforgeableExperiment_id]

/-- The keyed game is no easier to win than the plain game. -/
theorem keyedAdvantage_le_unforgeableAdvantage {sigAlg : SignatureAlg (OracleComp spec) M PK SK T}
    (rt : ProbCompRuntime (OracleComp spec)) (key : M → K)
    (adv : UnforgeableAdversary sigAlg) :
    keyedAdvantage rt key adv ≤ unforgeableAdvantage rt adv := by
  let : MeasurableSpace (M × List M × Bool) := ⊤
  let J : OracleComp spec (M × List M × Bool) := do
    let (pk, sk) ← sigAlg.keygen
    let ((msg, σ), log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
    let verified ← sigAlg.verify pk msg σ
    return (msg, msgs log, verified)
  have hk : keyedUnforgeableExperiment key adv =
      (fun r : M × List M × Bool => !decide (key r.1 ∈ r.2.1.map key) && r.2.2) <$> J := by
    simp only [keyedUnforgeableExperiment, J, map_bind, map_pure]
    refine bind_congr fun a => bind_congr fun z => bind_congr fun v => ?_
    simp [msgs, List.map_map, Function.comp_def]
  have hu : unforgeableExperiment adv =
      (fun r : M × List M × Bool => !decide (r.1 ∈ r.2.1) && r.2.2) <$> J := by
    simp only [unforgeableExperiment, J, map_bind, map_pure]
    refine bind_congr fun a => bind_congr fun z => bind_congr fun v => ?_
    simp [msgs, QueryLog.wasQueried_eq_decide_mem_map_fst]
  unfold keyedAdvantage unforgeableAdvantage
  rw [hk, hu, rt.evalDist_map _ Measurable.of_discrete,
    rt.evalDist_map _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  refine measure_mono ?_
  intro r hr
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hr ⊢
  exact ⟨fun hm => hr.1 (List.mem_map_of_mem hm), hr.2⟩

end keyed

section reductions

variable (S₁ : SignatureAlg (OracleComp spec) M₁ PK₁ SK₁ T₁)
  (S₂ : SignatureAlg (OracleComp spec) M₂ PK₂ SK₂ T₂) (pol : M → Bool) (msg₁ : M → M₁)
  (msg₂ : M → M₂)

def leftImplK (pk₂ : PK₂) (sk₂ : SK₂) :
    QueryImpl (spec + (M →ₒ (T₁ ⊕ T₂))) (OracleComp (spec + (M₁ →ₒ T₁)))
  | .inl t => (query (spec := spec + (M₁ →ₒ T₁)) (.inl t) : OracleComp _ (spec.Range t))
  | .inr m =>
      if pol m then
        Sum.inl <$> (query (spec := spec + (M₁ →ₒ T₁)) (.inr (msg₁ m)) : OracleComp _ T₁)
      else Sum.inr <$>
        (liftM (S₂.sign pk₂ sk₂ (msg₂ m)) : OracleComp (spec + (M₁ →ₒ T₁)) T₂)

def rightImplK (pk₁ : PK₁) (sk₁ : SK₁) :
    QueryImpl (spec + (M →ₒ (T₁ ⊕ T₂))) (OracleComp (spec + (M₂ →ₒ T₂)))
  | .inl t => (query (spec := spec + (M₂ →ₒ T₂)) (.inl t) : OracleComp _ (spec.Range t))
  | .inr m =>
      if pol m then
        Sum.inl <$>
          (liftM (S₁.sign pk₁ sk₁ (msg₁ m)) : OracleComp (spec + (M₂ →ₒ T₂)) T₁)
      else Sum.inr <$> (query (spec := spec + (M₂ →ₒ T₂)) (.inr (msg₂ m)) : OracleComp _ T₂)

theorem run_leftImplK (pk₁ : PK₁) (sk₁ : SK₁) (b : PK₂ × SK₂) {α : Type}
    (oa : OracleComp (spec + (M →ₒ (T₁ ⊕ T₂))) α) :
    (fun z => (z.1, msgs z.2)) <$>
        S₁.runWithSigningOracle pk₁ sk₁ (simulateQ (leftImplK S₂ pol msg₁ msg₂ b.1 b.2) oa) =
      (fun z => (z.1, ((msgs z.2).filter pol).map msg₁)) <$>
        (orAlgK S₁ S₂ pol msg₁ msg₂).runWithSigningOracle (pk₁, b.1) (sk₁, b.2) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle, msgs]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, QueryImpl.passthrough_add, msgs] at ih
    cases t with
    | inl t =>
      simp [runWithSigningOracle, leftImplK, signingOracle, QueryImpl.passthrough_add, msgs, ih]
    | inr m =>
      by_cases hp : pol m = true
      · simp [runWithSigningOracle, leftImplK, orAlgK, signingOracle, QueryImpl.passthrough_add,
          msgs, hp]
        refine bind_congr fun a => ?_
        have h := congrArg (fun x => (fun p : α × List M₁ => (p.1, msg₁ m :: p.2)) <$> x)
          (ih (Sum.inl a))
        simpa [Functor.map_map, orAlgK, hp] using h
      · simp [runWithSigningOracle, leftImplK, orAlgK, signingOracle, QueryImpl.passthrough_add,
          msgs, hp, QueryImpl.simulateQ_add_liftM_left, writerT_run_simulateQ_liftTarget]
        refine bind_congr fun a => ?_
        have h := ih (Sum.inr a)
        simpa [Functor.map_map, orAlgK, hp] using h

theorem run_rightImplK (pk₂ : PK₂) (sk₂ : SK₂) (a : PK₁ × SK₁) {α : Type}
    (oa : OracleComp (spec + (M →ₒ (T₁ ⊕ T₂))) α) :
    (fun z => (z.1, msgs z.2)) <$>
        S₂.runWithSigningOracle pk₂ sk₂ (simulateQ (rightImplK S₁ pol msg₁ msg₂ a.1 a.2) oa) =
      (fun z => (z.1, ((msgs z.2).filter (fun m => !pol m)).map msg₂)) <$>
        (orAlgK S₁ S₂ pol msg₁ msg₂).runWithSigningOracle (a.1, pk₂) (a.2, sk₂) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle, msgs]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, QueryImpl.passthrough_add, msgs] at ih
    cases t with
    | inl t =>
      simp [runWithSigningOracle, rightImplK, signingOracle, QueryImpl.passthrough_add, msgs, ih]
    | inr m =>
      by_cases hp : pol m = true
      · simp [runWithSigningOracle, rightImplK, orAlgK, signingOracle, QueryImpl.passthrough_add,
          msgs, hp, QueryImpl.simulateQ_add_liftM_left, writerT_run_simulateQ_liftTarget]
        refine bind_congr fun a => ?_
        have h := ih (Sum.inl a)
        simpa [Functor.map_map, orAlgK, hp] using h
      · simp [runWithSigningOracle, rightImplK, orAlgK, signingOracle, QueryImpl.passthrough_add,
          msgs, hp]
        refine bind_congr fun a => ?_
        have h := congrArg (fun x => (fun p : α × List M₂ => (p.1, msg₂ m :: p.2)) <$> x)
          (ih (Sum.inr a))
        simpa [Functor.map_map, orAlgK, hp] using h

variable (A : UnforgeableAdversary (orAlgK S₁ S₂ pol msg₁ msg₂))

/-- The LMS-side reduction. -/
def leftK (d₁ : T₁) : UnforgeableAdversary S₁ where
  main pk₁ := do
    let b ← (liftM S₂.keygen : OracleComp (spec + (M₁ →ₒ T₁)) (PK₂ × SK₂))
    (fun r => (msg₁ r.1, projL d₁ r.2)) <$>
      simulateQ (leftImplK S₂ pol msg₁ msg₂ b.1 b.2) (A.main (pk₁, b.1))

/-- The second-branch reduction. -/
def rightK (d₂ : T₂) : UnforgeableAdversary S₂ where
  main pk₂ := do
    let a ← (liftM S₁.keygen : OracleComp (spec + (M₂ →ₒ T₂)) (PK₁ × SK₁))
    (fun r => (msg₂ r.1, projR d₂ r.2)) <$>
      simulateQ (rightImplK S₁ pol msg₁ msg₂ a.1 a.2) (A.main (a.1, pk₂))

open scoped Classical

noncomputable def jointTailK (a : PK₁ × SK₁) (b : PK₂ × SK₂) :
    OracleComp spec (Out PK₁ PK₂ M T₁ T₂) := do
  let z ← (fun z => (z.1, msgs z.2)) <$>
    (orAlgK S₁ S₂ pol msg₁ msg₂).runWithSigningOracle (a.1, b.1) (a.2, b.2) (A.main (a.1, b.1))
  pure ⟨a.1, b.1, z.1.1, z.1.2, z.2⟩

/-- The common program: both key generations, then the adversary run. -/
noncomputable def jointK : OracleComp spec (Out PK₁ PK₂ M T₁ T₂) := do
  let a ← S₁.keygen
  let b ← S₂.keygen
  jointTailK S₁ S₂ pol msg₁ msg₂ A a b

/-- Same, with the key generations in the other order. -/
noncomputable def jointKR : OracleComp spec (Out PK₁ PK₂ M T₁ T₂) := do
  let b ← S₂.keygen
  let a ← S₁.keygen
  jointTailK S₁ S₂ pol msg₁ msg₂ A a b

variable (key : M → K) (d₁ : T₁) (d₂ : T₂)

/-- Freshness in the keyed combined game. -/
noncomputable def freshK (r : Out PK₁ PK₂ M T₁ T₂) : Bool :=
  !decide (key r.msg ∈ r.qs.map key)

/-- Freshness in the left reduction's game. -/
noncomputable def freshL (r : Out PK₁ PK₂ M T₁ T₂) : Bool :=
  !decide (msg₁ r.msg ∈ (r.qs.filter pol).map msg₁)

/-- Freshness in the right reduction's game. -/
noncomputable def freshR (r : Out PK₁ PK₂ M T₁ T₂) : Bool :=
  !decide (msg₂ r.msg ∈ (r.qs.filter (fun m => !pol m)).map msg₂)

/-- Final verification of the combined game. -/
noncomputable def tailOrK (r : Out PK₁ PK₂ M T₁ T₂) : OracleComp spec Bool :=
  match r.sig with
  | .inl s => S₁.verify r.pk₁ (msg₁ r.msg) s >>= fun v => pure (freshK key r && v)
  | .inr s => S₂.verify r.pk₂ (msg₂ r.msg) s >>= fun v => pure (freshK key r && v)

noncomputable def tailLK (r : Out PK₁ PK₂ M T₁ T₂) : OracleComp spec Bool :=
  S₁.verify r.pk₁ (msg₁ r.msg) (projL d₁ r.sig) >>= fun v => pure (freshL pol msg₁ r && v)

noncomputable def tailRK (r : Out PK₁ PK₂ M T₁ T₂) : OracleComp spec Bool :=
  S₂.verify r.pk₂ (msg₂ r.msg) (projR d₂ r.sig) >>= fun v => pure (freshR pol msg₂ r && v)

theorem keyed_exp_eq :
    keyedUnforgeableExperiment key A =
      jointK S₁ S₂ pol msg₁ msg₂ A >>= tailOrK S₁ S₂ msg₁ msg₂ key := by
  simp only [keyedUnforgeableExperiment, jointK, jointTailK, orAlgK_keygen, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp_def]
  refine bind_congr fun a => bind_congr fun b => bind_congr fun z => ?_
  rcases z with ⟨⟨msg, σ⟩, log⟩
  cases σ <;>
    simp [orAlgK_verify_inl, orAlgK_verify_inr, tailOrK, freshK, msgs, List.map_map,
      Function.comp_def]

theorem leftK_tail (a : PK₁ × SK₁) (b : PK₂ × SK₂) :
    (S₁.runWithSigningOracle a.1 a.2
        ((fun r => (msg₁ r.1, projL d₁ r.2)) <$>
          simulateQ (leftImplK S₂ pol msg₁ msg₂ b.1 b.2) (A.main (a.1, b.1))) >>= fun z =>
      S₁.verify a.1 z.1.1 z.1.2 >>= fun v => pure (!z.2.wasQueried z.1.1 && v)) =
      jointTailK S₁ S₂ pol msg₁ msg₂ A a b >>= tailLK S₁ pol msg₁ d₁ := by
  have h := run_leftImplK S₁ S₂ pol msg₁ msg₂ a.1 a.2 b (A.main (a.1, b.1))
  rw [Wire.runWithSigningOracle_map, bind_map_left]
  calc _ = (S₁.runWithSigningOracle a.1 a.2
          (simulateQ (leftImplK S₂ pol msg₁ msg₂ b.1 b.2) (A.main (a.1, b.1))) >>= fun z =>
        (fun w : (M × (T₁ ⊕ T₂)) × List M₁ =>
          S₁.verify a.1 (msg₁ w.1.1) (projL d₁ w.1.2) >>= fun v =>
            pure (!decide (msg₁ w.1.1 ∈ w.2) && v)) ((fun z => (z.1, msgs z.2)) z)) := by
        refine bind_congr fun z => ?_
        simp [msgs, QueryLog.wasQueried_eq_decide_mem_map_fst]
    _ = ((fun z => (z.1, msgs z.2)) <$> S₁.runWithSigningOracle a.1 a.2
          (simulateQ (leftImplK S₂ pol msg₁ msg₂ b.1 b.2) (A.main (a.1, b.1)))) >>= fun w =>
        S₁.verify a.1 (msg₁ w.1.1) (projL d₁ w.1.2) >>= fun v =>
          pure (!decide (msg₁ w.1.1 ∈ w.2) && v) := by
        rw [bind_map_left]
    _ = _ := by
        rw [h]
        simp [jointTailK, tailLK, freshL, map_eq_bind_pure_comp, bind_assoc]

theorem rightK_tail (a : PK₁ × SK₁) (b : PK₂ × SK₂) :
    (S₂.runWithSigningOracle b.1 b.2
        ((fun r => (msg₂ r.1, projR d₂ r.2)) <$>
          simulateQ (rightImplK S₁ pol msg₁ msg₂ a.1 a.2) (A.main (a.1, b.1))) >>= fun z =>
      S₂.verify b.1 z.1.1 z.1.2 >>= fun v => pure (!z.2.wasQueried z.1.1 && v)) =
      jointTailK S₁ S₂ pol msg₁ msg₂ A a b >>= tailRK S₂ pol msg₂ d₂ := by
  have h := run_rightImplK S₁ S₂ pol msg₁ msg₂ b.1 b.2 a (A.main (a.1, b.1))
  rw [Wire.runWithSigningOracle_map, bind_map_left]
  calc _ = (S₂.runWithSigningOracle b.1 b.2
          (simulateQ (rightImplK S₁ pol msg₁ msg₂ a.1 a.2) (A.main (a.1, b.1))) >>= fun z =>
        (fun w : (M × (T₁ ⊕ T₂)) × List M₂ =>
          S₂.verify b.1 (msg₂ w.1.1) (projR d₂ w.1.2) >>= fun v =>
            pure (!decide (msg₂ w.1.1 ∈ w.2) && v)) ((fun z => (z.1, msgs z.2)) z)) := by
        refine bind_congr fun z => ?_
        simp [msgs, QueryLog.wasQueried_eq_decide_mem_map_fst]
    _ = ((fun z => (z.1, msgs z.2)) <$> S₂.runWithSigningOracle b.1 b.2
          (simulateQ (rightImplK S₁ pol msg₁ msg₂ a.1 a.2) (A.main (a.1, b.1)))) >>= fun w =>
        S₂.verify b.1 (msg₂ w.1.1) (projR d₂ w.1.2) >>= fun v =>
          pure (!decide (msg₂ w.1.1 ∈ w.2) && v) := by
        rw [bind_map_left]
    _ = _ := by
        rw [h]
        simp [jointTailK, tailRK, freshR, map_eq_bind_pure_comp, bind_assoc]

theorem leftK_exp :
    unforgeableExperiment (leftK S₁ S₂ pol msg₁ msg₂ A d₁) =
      jointK S₁ S₂ pol msg₁ msg₂ A >>= tailLK S₁ pol msg₁ d₁ := by
  simp only [unforgeableExperiment, leftK, runWithSigningOracle_liftM_bind, bind_assoc, jointK]
  refine bind_congr fun a => bind_congr fun b => ?_
  exact leftK_tail S₁ S₂ pol msg₁ msg₂ A d₁ a b

theorem rightK_exp :
    unforgeableExperiment (rightK S₁ S₂ pol msg₁ msg₂ A d₂) =
      jointKR S₁ S₂ pol msg₁ msg₂ A >>= tailRK S₂ pol msg₂ d₂ := by
  simp only [unforgeableExperiment, rightK, runWithSigningOracle_liftM_bind, bind_assoc, jointKR]
  refine bind_congr fun b => bind_congr fun a => ?_
  exact rightK_tail S₁ S₂ pol msg₁ msg₂ A d₂ a b

variable (k₁ : M₁ → K) (k₂ : M₂ → K)

theorem freshK_imp_freshL (hk₁ : ∀ m, key m = k₁ (msg₁ m)) (r : Out PK₁ PK₂ M T₁ T₂)
    (h : freshK key r = true) : freshL pol msg₁ r = true := by
  simp only [freshK, freshL, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  intro hm
  obtain ⟨m', hm', he⟩ := List.mem_map.1 hm
  exact h (List.mem_map.2 ⟨m', List.mem_of_mem_filter hm', by rw [hk₁, hk₁, he]⟩)

theorem freshK_imp_freshR (hk₂ : ∀ m, key m = k₂ (msg₂ m)) (r : Out PK₁ PK₂ M T₁ T₂)
    (h : freshK key r = true) : freshR pol msg₂ r = true := by
  simp only [freshK, freshR, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
  intro hm
  obtain ⟨m', hm', he⟩ := List.mem_map.1 hm
  exact h (List.mem_map.2 ⟨m', List.mem_of_mem_filter hm', by rw [hk₂, hk₂, he]⟩)

end reductions

end Wallet.PQ.OrKey
