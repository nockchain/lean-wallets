import VCVio.CryptoFoundations.SignatureAlg
import VCVio.CryptoFoundations.SignatureAlg.Wire
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg MeasureTheory

namespace Wallet.PQ.Or

variable {ι : Type} {spec : OracleSpec ι} {M PK PK₁ SK SK₁ T T₁ PK₂ SK₂ T₂ : Type}

/-- Messages of a signing log. -/
def msgs {T : Type} (log : QueryLog (M →ₒ T)) : List M := log.map (fun e => e.1)

theorem runWithSigningOracle_liftM_bind (S : SignatureAlg (OracleComp spec) M PK SK T) (pk : PK)
    (sk : SK) {α β : Type} (x : OracleComp spec α)
    (g : α → OracleComp (spec + (M →ₒ T)) β) :
    S.runWithSigningOracle pk sk ((liftM x : OracleComp (spec + (M →ₒ T)) α) >>= g) =
      x >>= fun a => S.runWithSigningOracle pk sk (g a) := by
  simp [runWithSigningOracle, QueryImpl.simulateQ_add_liftM_left, writerT_run_simulateQ_liftTarget]


variable (S₁ : SignatureAlg (OracleComp spec) M PK₁ SK₁ T₁)
  (S₂ : SignatureAlg (OracleComp spec) M PK₂ SK₂ T₂) (pol : M → Bool)

def orAlg : SignatureAlg (OracleComp spec) M (PK₁ × PK₂) (SK₁ × SK₂) (T₁ ⊕ T₂) where
  keygen := do
    let a ← S₁.keygen
    let b ← S₂.keygen
    pure ((a.1, b.1), (a.2, b.2))
  sign pk sk m :=
    if pol m then Sum.inl <$> S₁.sign pk.1 sk.1 m else Sum.inr <$> S₂.sign pk.2 sk.2 m
  verify pk m σ := match σ with
    | .inl s => S₁.verify pk.1 m s
    | .inr s => S₂.verify pk.2 m s

theorem orAlg_keygen : (orAlg S₁ S₂ pol).keygen = (do
    let a ← S₁.keygen
    let b ← S₂.keygen
    pure ((a.1, b.1), (a.2, b.2))) := rfl

theorem orAlg_verify_inl (pk : PK₁ × PK₂) (m : M) (s : T₁) :
    (orAlg S₁ S₂ pol).verify pk m (.inl s) = S₁.verify pk.1 m s := rfl

theorem orAlg_verify_inr (pk : PK₁ × PK₂) (m : M) (s : T₂) :
    (orAlg S₁ S₂ pol).verify pk m (.inr s) = S₂.verify pk.2 m s := rfl

def leftImpl (pk₂ : PK₂) (sk₂ : SK₂) :
    QueryImpl (spec + (M →ₒ (T₁ ⊕ T₂))) (OracleComp (spec + (M →ₒ T₁)))
  | .inl t => (query (spec := spec + (M →ₒ T₁)) (.inl t) : OracleComp _ (spec.Range t))
  | .inr m =>
      if pol m then
        Sum.inl <$> (query (spec := spec + (M →ₒ T₁)) (.inr m) : OracleComp _ T₁)
      else Sum.inr <$> (liftM (S₂.sign pk₂ sk₂ m) : OracleComp (spec + (M →ₒ T₁)) T₂)

def rightImpl (pk₁ : PK₁) (sk₁ : SK₁) :
    QueryImpl (spec + (M →ₒ (T₁ ⊕ T₂))) (OracleComp (spec + (M →ₒ T₂)))
  | .inl t => (query (spec := spec + (M →ₒ T₂)) (.inl t) : OracleComp _ (spec.Range t))
  | .inr m =>
      if pol m then
        Sum.inl <$> (liftM (S₁.sign pk₁ sk₁ m) : OracleComp (spec + (M →ₒ T₂)) T₁)
      else Sum.inr <$> (query (spec := spec + (M →ₒ T₂)) (.inr m) : OracleComp _ T₂)

theorem run_leftImpl (pk₁ : PK₁) (sk₁ : SK₁) (b : PK₂ × SK₂) {α : Type}
    (oa : OracleComp (spec + (M →ₒ (T₁ ⊕ T₂))) α) :
    (fun z => (z.1, msgs z.2)) <$>
        S₁.runWithSigningOracle pk₁ sk₁ (simulateQ (leftImpl S₂ pol b.1 b.2) oa) =
      (fun z => (z.1, (msgs z.2).filter pol)) <$>
        (orAlg S₁ S₂ pol).runWithSigningOracle (pk₁, b.1) (sk₁, b.2) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle, msgs]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, QueryImpl.passthrough_add, msgs] at ih
    cases t with
    | inl t =>
      simp [runWithSigningOracle, leftImpl, signingOracle, QueryImpl.passthrough_add, msgs, ih]
    | inr m =>
      by_cases hp : pol m = true
      · simp [runWithSigningOracle, leftImpl, orAlg, signingOracle, QueryImpl.passthrough_add, msgs,
          hp]
        refine bind_congr fun a => ?_
        have h := congrArg (fun x => (fun p : α × List M => (p.1, m :: p.2)) <$> x)
          (ih (Sum.inl a))
        simpa [Functor.map_map, orAlg, hp] using h
      · simp [runWithSigningOracle, leftImpl, orAlg, signingOracle, QueryImpl.passthrough_add, msgs,
          hp, QueryImpl.simulateQ_add_liftM_left, writerT_run_simulateQ_liftTarget]
        refine bind_congr fun a => ?_
        have h := ih (Sum.inr a)
        simpa [Functor.map_map, orAlg, hp] using h


theorem run_rightImpl (pk₂ : PK₂) (sk₂ : SK₂) (a : PK₁ × SK₁) {α : Type}
    (oa : OracleComp (spec + (M →ₒ (T₁ ⊕ T₂))) α) :
    (fun z => (z.1, msgs z.2)) <$>
        S₂.runWithSigningOracle pk₂ sk₂ (simulateQ (rightImpl S₁ pol a.1 a.2) oa) =
      (fun z => (z.1, (msgs z.2).filter (fun m => !pol m))) <$>
        (orAlg S₁ S₂ pol).runWithSigningOracle (a.1, pk₂) (a.2, sk₂) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle, msgs]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, QueryImpl.passthrough_add, msgs] at ih
    cases t with
    | inl t =>
      simp [runWithSigningOracle, rightImpl, signingOracle, QueryImpl.passthrough_add, msgs, ih]
    | inr m =>
      by_cases hp : pol m = true
      · simp [runWithSigningOracle, rightImpl, orAlg, signingOracle, QueryImpl.passthrough_add,
          msgs, hp, QueryImpl.simulateQ_add_liftM_left, writerT_run_simulateQ_liftTarget]
        refine bind_congr fun a => ?_
        have h := ih (Sum.inl a)
        simpa [Functor.map_map, orAlg, hp] using h
      · simp [runWithSigningOracle, rightImpl, orAlg, signingOracle, QueryImpl.passthrough_add,
          msgs, hp]
        refine bind_congr fun a => ?_
        have h := congrArg (fun x => (fun p : α × List M => (p.1, m :: p.2)) <$> x)
          (ih (Sum.inr a))
        simpa [Functor.map_map, orAlg, hp] using h

/-- Keep the left component, or a default. -/
def projL (d : T₁) : T₁ ⊕ T₂ → T₁ := Sum.elim id (fun _ => d)
/-- Keep the right component, or a default. -/
def projR (d : T₂) : T₁ ⊕ T₂ → T₂ := Sum.elim (fun _ => d) id

variable (A : UnforgeableAdversary (orAlg S₁ S₂ pol))

def left (d₁ : T₁) : UnforgeableAdversary S₁ where
  main pk₁ := do
    let b ← (liftM S₂.keygen : OracleComp (spec + (M →ₒ T₁)) (PK₂ × SK₂))
    (fun r => (r.1, projL d₁ r.2)) <$> simulateQ (leftImpl S₂ pol b.1 b.2) (A.main (pk₁, b.1))

def right (d₂ : T₂) : UnforgeableAdversary S₂ where
  main pk₂ := do
    let a ← (liftM S₁.keygen : OracleComp (spec + (M →ₒ T₂)) (PK₁ × SK₁))
    (fun r => (r.1, projR d₂ r.2)) <$> simulateQ (rightImpl S₁ pol a.1 a.2) (A.main (a.1, pk₂))

structure Out (PK₁ PK₂ M T₁ T₂ : Type) where
  pk₁ : PK₁
  pk₂ : PK₂
  msg : M
  sig : T₁ ⊕ T₂
  qs : List M

open scoped Classical

noncomputable def jointTail (a : PK₁ × SK₁) (b : PK₂ × SK₂) : OracleComp spec (Out PK₁ PK₂ M T₁ T₂) := do
  let z ← (fun z => (z.1, msgs z.2)) <$>
    (orAlg S₁ S₂ pol).runWithSigningOracle (a.1, b.1) (a.2, b.2) (A.main (a.1, b.1))
  pure ⟨a.1, b.1, z.1.1, z.1.2, z.2⟩

noncomputable def joint : OracleComp spec (Out PK₁ PK₂ M T₁ T₂) := do
  let a ← S₁.keygen
  let b ← S₂.keygen
  jointTail S₁ S₂ pol A a b

noncomputable def jointR : OracleComp spec (Out PK₁ PK₂ M T₁ T₂) := do
  let b ← S₂.keygen
  let a ← S₁.keygen
  jointTail S₁ S₂ pol A a b

variable (v₁ : PK₁ → M → T₁ → Bool) (v₂ : PK₂ → M → T₂ → Bool) (d₁ : T₁) (d₂ : T₂)

noncomputable def winOr (r : Out PK₁ PK₂ M T₁ T₂) : Bool :=
  !decide (r.msg ∈ r.qs) && (match r.sig with
    | .inl s => v₁ r.pk₁ r.msg s
    | .inr s => v₂ r.pk₂ r.msg s)

noncomputable def winL (r : Out PK₁ PK₂ M T₁ T₂) : Bool :=
  !decide (r.msg ∈ r.qs.filter pol) && v₁ r.pk₁ r.msg (projL d₁ r.sig)

noncomputable def winR (r : Out PK₁ PK₂ M T₁ T₂) : Bool :=
  !decide (r.msg ∈ r.qs.filter (fun m => !pol m)) && v₂ r.pk₂ r.msg (projR d₂ r.sig)

theorem win_or_imp (r : Out PK₁ PK₂ M T₁ T₂) (h : winOr v₁ v₂ r = true) :
    winL pol v₁ d₁ r = true ∨ winR pol v₂ d₂ r = true := by
  obtain ⟨pk₁, pk₂, msg, sig, qs⟩ := r
  rcases sig with s | s
  · left
    simp only [winOr, winL, projL, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    refine ⟨fun hm => h.1 (List.mem_of_mem_filter hm), h.2⟩
  · right
    simp only [winOr, winR, projR, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    refine ⟨fun hm => h.1 (List.mem_of_mem_filter hm), h.2⟩

variable (hv₁ : ∀ pk m s, S₁.verify pk m s = pure (v₁ pk m s))
  (hv₂ : ∀ pk m s, S₂.verify pk m s = pure (v₂ pk m s))

include hv₁ hv₂ in
theorem or_exp :
    unforgeableExperiment A = winOr v₁ v₂ <$> joint S₁ S₂ pol A := by
  simp only [unforgeableExperiment, joint, jointTail, orAlg_keygen, bind_assoc, pure_bind,
    map_eq_bind_pure_comp, Function.comp_def]
  refine bind_congr fun a => bind_congr fun b => bind_congr fun z => ?_
  rcases z with ⟨⟨msg, σ⟩, log⟩
  cases σ <;>
    simp [orAlg_verify_inl, orAlg_verify_inr, hv₁, hv₂, winOr, msgs,
      QueryLog.wasQueried_eq_decide_mem_map_fst]


include hv₁ in
theorem left_tail (a : PK₁ × SK₁) (b : PK₂ × SK₂) :
    (S₁.runWithSigningOracle a.1 a.2
        ((fun r => (r.1, projL d₁ r.2)) <$>
          simulateQ (leftImpl S₂ pol b.1 b.2) (A.main (a.1, b.1))) >>= fun z =>
      S₁.verify a.1 z.1.1 z.1.2 >>= fun v => pure (!z.2.wasQueried z.1.1 && v)) =
      winL pol v₁ d₁ <$> jointTail S₁ S₂ pol A a b := by
  have h := run_leftImpl S₁ S₂ pol a.1 a.2 b (A.main (a.1, b.1))
  rw [Wire.runWithSigningOracle_map, bind_map_left]
  have e : ∀ z : (M × (T₁ ⊕ T₂)) × QueryLog (M →ₒ T₁),
      (S₁.verify a.1 (Prod.map (fun r => (r.1, projL d₁ r.2)) id z).1.1
          (Prod.map (fun r => (r.1, projL d₁ r.2)) id z).1.2 >>= fun v =>
        pure (!(Prod.map (fun r => (r.1, projL d₁ r.2)) id z).2.wasQueried
          (Prod.map (fun r => (r.1, projL d₁ r.2)) id z).1.1 && v)) =
      pure ((fun w : (M × (T₁ ⊕ T₂)) × List M =>
        !decide (w.1.1 ∈ w.2) && v₁ a.1 w.1.1 (projL d₁ w.1.2)) ((fun z => (z.1, msgs z.2)) z)) := by
    intro z
    simp [hv₁, msgs, QueryLog.wasQueried_eq_decide_mem_map_fst]
  simp only [e]
  have h' := congrArg (fun x => (fun w : (M × (T₁ ⊕ T₂)) × List M =>
    !decide (w.1.1 ∈ w.2) && v₁ a.1 w.1.1 (projL d₁ w.1.2)) <$> x) h
  simp only [Functor.map_map] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · simp [map_eq_bind_pure_comp]
  · simp [jointTail, winL, map_eq_bind_pure_comp]


include hv₂ in
theorem right_tail (a : PK₁ × SK₁) (b : PK₂ × SK₂) :
    (S₂.runWithSigningOracle b.1 b.2
        ((fun r => (r.1, projR d₂ r.2)) <$>
          simulateQ (rightImpl S₁ pol a.1 a.2) (A.main (a.1, b.1))) >>= fun z =>
      S₂.verify b.1 z.1.1 z.1.2 >>= fun v => pure (!z.2.wasQueried z.1.1 && v)) =
      winR pol v₂ d₂ <$> jointTail S₁ S₂ pol A a b := by
  have h := run_rightImpl S₁ S₂ pol b.1 b.2 a (A.main (a.1, b.1))
  rw [Wire.runWithSigningOracle_map, bind_map_left]
  have e : ∀ z : (M × (T₁ ⊕ T₂)) × QueryLog (M →ₒ T₂),
      (S₂.verify b.1 (Prod.map (fun r => (r.1, projR d₂ r.2)) id z).1.1
          (Prod.map (fun r => (r.1, projR d₂ r.2)) id z).1.2 >>= fun v =>
        pure (!(Prod.map (fun r => (r.1, projR d₂ r.2)) id z).2.wasQueried
          (Prod.map (fun r => (r.1, projR d₂ r.2)) id z).1.1 && v)) =
      pure ((fun w : (M × (T₁ ⊕ T₂)) × List M =>
        !decide (w.1.1 ∈ w.2) && v₂ b.1 w.1.1 (projR d₂ w.1.2)) ((fun z => (z.1, msgs z.2)) z)) := by
    intro z
    simp [hv₂, msgs, QueryLog.wasQueried_eq_decide_mem_map_fst]
  simp only [e]
  have h' := congrArg (fun x => (fun w : (M × (T₁ ⊕ T₂)) × List M =>
    !decide (w.1.1 ∈ w.2) && v₂ b.1 w.1.1 (projR d₂ w.1.2)) <$> x) h
  simp only [Functor.map_map] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · simp [map_eq_bind_pure_comp]
  · simp [jointTail, winR, map_eq_bind_pure_comp]

include hv₁ in
theorem left_exp :
    unforgeableExperiment (left S₁ S₂ pol A d₁) = winL pol v₁ d₁ <$> joint S₁ S₂ pol A := by
  simp only [unforgeableExperiment, left, runWithSigningOracle_liftM_bind, bind_assoc, joint,
    map_bind]
  refine bind_congr fun a => bind_congr fun b => ?_
  exact left_tail S₁ S₂ pol A v₁ d₁ hv₁ a b

include hv₂ in
theorem right_exp :
    unforgeableExperiment (right S₁ S₂ pol A d₂) = winR pol v₂ d₂ <$> jointR S₁ S₂ pol A := by
  simp only [unforgeableExperiment, right, runWithSigningOracle_liftM_bind, bind_assoc, jointR,
    map_bind]
  refine bind_congr fun b => bind_congr fun a => ?_
  exact right_tail S₁ S₂ pol A v₂ d₂ hv₂ a b


/-- Independence of the two key generations, as seen by the runtime `rt`. -/
def KeygenSwap (rt : ProbCompRuntime (OracleComp spec)) : Prop :=
  ∀ (R : Type) [MeasurableSpace R] (f : PK₁ × SK₁ → PK₂ × SK₂ → OracleComp spec R),
    rt.evalDist (S₁.keygen >>= fun a => S₂.keygen >>= fun b => f a b) =
      rt.evalDist (S₂.keygen >>= fun b => S₁.keygen >>= fun a => f a b)

include hv₁ hv₂ in
theorem orAlg_euf_cma (rt : ProbCompRuntime (OracleComp spec)) (hswap : KeygenSwap S₁ S₂ rt) :
    unforgeableAdvantage rt A ≤
      unforgeableAdvantage rt (left S₁ S₂ pol A d₁) +
        unforgeableAdvantage rt (right S₁ S₂ pol A d₂) := by
  let : MeasurableSpace (Out PK₁ PK₂ M T₁ T₂) := ⊤
  have hOr : rt.evalDist (unforgeableExperiment A) =
      (rt.evalDist (joint S₁ S₂ pol A)).map (winOr v₁ v₂) := by
    rw [or_exp S₁ S₂ pol A v₁ v₂ hv₁ hv₂]
    exact rt.evalDist_map _ Measurable.of_discrete _
  have hL : rt.evalDist (unforgeableExperiment (left S₁ S₂ pol A d₁)) =
      (rt.evalDist (joint S₁ S₂ pol A)).map (winL pol v₁ d₁) := by
    rw [left_exp S₁ S₂ pol A v₁ d₁ hv₁]
    exact rt.evalDist_map _ Measurable.of_discrete _
  have hR : rt.evalDist (unforgeableExperiment (right S₁ S₂ pol A d₂)) =
      (rt.evalDist (joint S₁ S₂ pol A)).map (winR pol v₂ d₂) := by
    rw [right_exp S₁ S₂ pol A v₂ d₂ hv₂, rt.evalDist_map _ Measurable.of_discrete]
    congr 1
    exact (hswap _ (jointTail S₁ S₂ pol A)).symm
  unfold unforgeableAdvantage
  rw [hOr, hL, hR, Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro r hr
  rcases win_or_imp pol v₁ v₂ d₁ d₂ r hr with h | h
  · exact Or.inl h
  · exact Or.inr h


/-- Key generation of `S` is invisible to `rt`: discarding its output changes nothing. -/
def KeygenDiscard {PK SK T : Type} (S : SignatureAlg (OracleComp spec) M PK SK T)
    (rt : ProbCompRuntime (OracleComp spec)) : Prop :=
  ∀ (R : Type) [MeasurableSpace R] (g : OracleComp spec R),
    rt.evalDist (S.keygen >>= fun _ => g) = rt.evalDist g

theorem orAlg_perfectlyComplete (rt : ProbCompRuntime (OracleComp spec))
    (h₁ : S₁.PerfectlyComplete rt) (h₂ : S₂.PerfectlyComplete rt)
    (hswap : KeygenSwap S₁ S₂ rt) (hd₁ : KeygenDiscard S₁ rt) (hd₂ : KeygenDiscard S₂ rt) :
    (orAlg S₁ S₂ pol).PerfectlyComplete rt := by
  intro msg
  by_cases hp : pol msg = true
  · have e : (do
        let (pk, sk) ← (orAlg S₁ S₂ pol).keygen
        let sig ← (orAlg S₁ S₂ pol).sign pk sk msg
        (orAlg S₁ S₂ pol).verify pk msg sig) =
        (S₁.keygen >>= fun a => S₂.keygen >>= fun _ =>
          (S₁.sign a.1 a.2 msg >>= fun sig => S₁.verify a.1 msg sig)) := by
      simp [orAlg, hp, map_eq_bind_pure_comp]
    rw [e, hswap Bool (fun a _ => S₁.sign a.1 a.2 msg >>= fun sig => S₁.verify a.1 msg sig),
      hd₂ Bool]
    exact h₁ msg
  · have e : (do
        let (pk, sk) ← (orAlg S₁ S₂ pol).keygen
        let sig ← (orAlg S₁ S₂ pol).sign pk sk msg
        (orAlg S₁ S₂ pol).verify pk msg sig) =
        (S₁.keygen >>= fun _ => S₂.keygen >>= fun b =>
          (S₂.sign b.1 b.2 msg >>= fun sig => S₂.verify b.1 msg sig)) := by
      simp [orAlg, hp, map_eq_bind_pure_comp]
    rw [e, hd₁ Bool]
    exact h₂ msg

end Wallet.PQ.Or
