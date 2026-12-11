import Wallet.Tx.AuthHybrid
import Wallet.Instance.Euf
import Wallet.Refine.MaxRatio

/-! # Tier 3: the multi-key EUF-CMA hybrid over an ARBITRARY runtime

`AuthHybrid.lean` proves the single→multi-key EUF-CMA hybrid (`multiKey_le_sum`,
`multiKeyEUF_of_single`) only for schemes over `ProbComp` observed by `ProbCompRuntime.probComp`
(the standard model).  This file restates it **generically over any ambient oracle spec `spec` and
any runtime** `runtime : ProbCompRuntime (OracleComp spec)`, at the cost of one extra *structural*
hypothesis `hkg` (the runtime respects the key-generation reorder `keygenN_insert` — the only
runtime-specific step of the original proof).  `hkg` is **not** a security assumption: it holds for
`probComp` (`hkg_probComp`, from `Hybrid.keygenN_insert`) and is proved for the random-oracle
runtime `ProbCompRuntime.rom` whenever key generation is lifted uniform sampling (`hkg_rom`, which
covers the single-key schemes `deployedLimb`/`deployedDet`, whose `keygen` is
`liftM ((· • g, ·) <$> $ᵗ)`).

This is the "restate the hybrid generically over an arbitrary runtime (plus the one structural
keygen-reorder hypothesis), then instantiate at `rom`" half of the multi-key entry theorem.  The
residual basis it introduces is only `hkg` (keygen-reorder), which is a theorem in every runtime of
interest — no `MultiKeyEUF` hypothesis and nothing beyond ROM.

The verify side: `multiKey_le_sum'` keeps the original's deterministic-verification hypothesis
`hver : verify = pure (V ·)`.  That holds for the standard-model `cheetahStd` but NOT for the
random-oracle `deployedLimb`/`deployedDet` (whose `verify` is itself a random-oracle query); the
ROM composition therefore needs the additional verify-reindex step documented in
a further verify-reindex lemma, which is beyond this file.
-/

set_option autoImplicit false

open OracleSpec OracleComp SignatureAlg MeasureTheory
open scoped ENNReal

namespace Wallet.Tx.Auth.Tier3

open Wallet.Tx.Auth

variable {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}

/-! ## The hybrid simulation, generically over the ambient spec -/

/-- Signing for the single-user reduction over an arbitrary ambient spec: keys with `sko j = none`
(key `i`) go to the reduction's own signing oracle; the others are signed with their secret keys. -/
def hybImpl (alg : SignatureAlg (OracleComp spec) M PK SK S) {N : ℕ} (pks : Fin N → PK)
    (sko : Fin N → Option SK) :
    QueryImpl (spec + MKSpec N M S) (OracleComp (spec + (M →ₒ S)))
  | .inl t => (query (spec := spec + (M →ₒ S)) (.inl t) : OracleComp _ _)
  | .inr q => match sko q.1 with
    | none => (query (spec := spec + (M →ₒ S)) (.inr q.2) : OracleComp _ S)
    | some sk => (liftM (alg.sign (pks q.1) sk q.2) : OracleComp (spec + (M →ₒ S)) S)

/-- The single-user reduction for forgery index `i`, over an arbitrary ambient spec. -/
noncomputable def single (alg : SignatureAlg (OracleComp spec) M PK SK S) {n : ℕ}
    (A : MultiKeyAdversary alg (n + 1)) (i : Fin (n + 1)) : UnforgeableAdversary alg where
  main pk := do
    let ks ← (liftM (keygenN alg n) : OracleComp (spec + (M →ₒ S)) _)
    let out ← simulateQ (hybImpl alg (Fin.insertNth i pk ks.1)
      (Fin.insertNth i none fun j => some (ks.2 j))) (A.main (Fin.insertNth i pk ks.1))
    pure (out.2.1, out.2.2)

/-- A plain ambient computation run through the passthrough handler logs nothing. -/
theorem run_simulateQ_id {α : Type} (x : OracleComp spec α) :
    (simulateQ ((QueryImpl.id' spec).liftTarget (WriterT (QueryLog (M →ₒ S)) (OracleComp spec)))
      x).run = (fun a => (a, ([] : QueryLog (M →ₒ S)))) <$> x := by
  induction x using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih => simp [ih]

/-- **The hybrid run is exact** (arbitrary ambient spec): the single-user run of the simulation is
the multi-key run with the signing log projected to key `i`. -/
theorem run_hyb (alg : SignatureAlg (OracleComp spec) M PK SK S) {N : ℕ} (pks : Fin N → PK)
    (sks : Fin N → SK) (sko : Fin N → Option SK) (i : Fin N) (hi : sko i = none)
    (hj : ∀ j, j ≠ i → sko j = some (sks j)) {α : Type}
    (oa : OracleComp (spec + MKSpec N M S) α) :
    alg.runWithSigningOracle (pks i) (sks i) (simulateQ (hybImpl alg pks sko) oa) =
      (fun z => (z.1, Hybrid.proj i z.2)) <$> mkRun alg pks sks oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle, mkRun, Hybrid.proj]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, mkRun, mkOracle,
      QueryImpl.passthrough_add] at ih
    cases t with
    | inl t => simp [runWithSigningOracle, signingOracle, mkRun, mkOracle, hybImpl, ih]
    | inr q =>
      obtain ⟨j, m⟩ := q
      by_cases h : j = i
      · subst h
        simp [runWithSigningOracle, signingOracle, mkRun, mkOracle, hybImpl, hi, ih, Hybrid.proj]
      · simp [runWithSigningOracle, signingOracle, mkRun, mkOracle, hybImpl, hj j h, ih, Hybrid.proj, h,
          QueryImpl.simulateQ_add_liftM_left, run_simulateQ_id]

/-- A lifted ambient-sampling step passes through the single-user signing run. -/
theorem run_liftM_bind (alg : SignatureAlg (OracleComp spec) M PK SK S) (pk : PK) (sk : SK)
    {α β : Type} (x : OracleComp spec α) (k : α → OracleComp (spec + (M →ₒ S)) β) :
    alg.runWithSigningOracle pk sk ((liftM x : OracleComp (spec + (M →ₒ S)) α) >>= k) =
      x >>= fun a => alg.runWithSigningOracle pk sk (k a) := by
  simp [runWithSigningOracle, QueryImpl.simulateQ_add_liftM_left, run_simulateQ_id]

/-- The single-user run of `single alg A i` (arbitrary ambient spec). -/
theorem run_single (alg : SignatureAlg (OracleComp spec) M PK SK S) {n : ℕ}
    (A : MultiKeyAdversary alg (n + 1)) (i : Fin (n + 1)) (pk : PK) (sk : SK) :
    alg.runWithSigningOracle pk sk ((single alg A i).main pk) =
      keygenN alg n >>= fun ks =>
        (fun z => ((z.1.2.1, z.1.2.2), Hybrid.proj i z.2)) <$>
          mkRun alg (Fin.insertNth i pk ks.1) (Fin.insertNth i sk ks.2)
            (A.main (Fin.insertNth i pk ks.1)) := by
  simp only [single]
  rw [run_liftM_bind]
  refine bind_congr fun ks => ?_
  have hj : ∀ j, j ≠ i → (Fin.insertNth i none fun j => some (ks.2 j) : Fin (n + 1) → Option SK) j =
      some ((Fin.insertNth i sk ks.2 : Fin (n + 1) → SK) j) := by
    intro j h
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp [Fin.insertNth_apply_succAbove]
  have h := run_hyb alg (Fin.insertNth i pk ks.1) (Fin.insertNth i sk ks.2)
    (Fin.insertNth i none fun j => some (ks.2 j)) i (by simp) hj
    (A.main (Fin.insertNth i pk ks.1))
  simp only [Fin.insertNth_apply_same] at h
  rw [bind_pure_comp, SignatureAlg.Wire.runWithSigningOracle_map, h, Functor.map_map]
  rfl

/-! ## The generic key-generation reorder hypothesis -/

/-- The runtime respects the key-generation reorder of `keygenN_insert`: drawing key `i` first and
inserting it is distributionally invisible.  This is the single runtime-specific step of the
hybrid; it is a structural fact (no security content), proved below for `probComp` and `rom`. -/
def KeygenReorder (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (runtime : ProbCompRuntime (OracleComp spec)) : Prop :=
  ∀ {β : Type} [MeasurableSpace β] {n : ℕ} (i : Fin (n + 1))
    (F : (Fin (n + 1) → PK) × (Fin (n + 1) → SK) → OracleComp spec β),
    runtime.evalDist (keygenN alg (n + 1) >>= F) =
      runtime.evalDist (alg.keygen >>= fun k => keygenN alg n >>= fun ks =>
        F (Fin.insertNth i k.1 ks.1, Fin.insertNth i k.2 ks.2))

/-! ## Multi-key advantage ≤ sum of single-user advantages, over an arbitrary runtime -/

open scoped Classical in
/-- **Multi-key advantage ≤ sum of single-user advantages**, over an arbitrary runtime, for a
scheme with deterministic verification `V`.  Faithful generalization of
`Hybrid.multiKey_le_sum` from `probComp` to any `runtime` satisfying the structural
`KeygenReorder`. -/
theorem multiKey_le_sum' (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (runtime : ProbCompRuntime (OracleComp spec)) (hkg : KeygenReorder alg runtime)
    (V : PK → M → S → Bool) (hver : ∀ pk m σ, alg.verify pk m σ = pure (V pk m σ)) {n : ℕ}
    (A : MultiKeyAdversary alg (n + 1)) :
    multiKeyAdvantage runtime A ≤
      ∑ i, unforgeableAdvantage runtime (single alg A i) := by
  let X := (Fin (n + 1) → PK) × ((Fin (n + 1) × M × S) × QueryLog (MKSpec (n + 1) M S))
  let _ : MeasurableSpace X := ⊤
  let joint : OracleComp spec X := keygenN alg (n + 1) >>= fun ks =>
    mkRun alg ks.1 ks.2 (A.main ks.1) >>= fun r => pure (ks.1, r)
  let win : X → Bool := fun x =>
    !x.2.2.wasQueried (x.2.1.1, x.2.1.2.1) && V (x.1 x.2.1.1) x.2.1.2.1 x.2.1.2.2
  let winI : Fin (n + 1) → X → Bool := fun i x => win x && decide (x.2.1.1 = i)
  have h0 : multiKeyExperiment A = win <$> joint := by
    simp [multiKeyExperiment, joint, win, hver]
  have hw : Measurable win := Measurable.of_discrete
  rw [multiKeyAdvantage, h0, ProbCompRuntime.evalDist_map _ _ hw,
    Measure.map_apply hw (measurableSet_singleton true)]
  calc runtime.evalDist joint (win ⁻¹' {true})
      ≤ runtime.evalDist joint (⋃ i, winI i ⁻¹' {true}) := by
        refine measure_mono fun x hx => ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, winI,
          Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        exact ⟨x.2.1.1, hx, rfl⟩
    _ ≤ ∑ i, runtime.evalDist joint (winI i ⁻¹' {true}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => ?_
  -- one forgery index
  let Y := (PK × SK) × ((Fin n → PK) × (Fin n → SK)) ×
    ((Fin (n + 1) × M × S) × QueryLog (MKSpec (n + 1) M S))
  let _ : MeasurableSpace Y := ⊤
  let joint' : OracleComp spec Y := alg.keygen >>= fun k => keygenN alg n >>= fun ks =>
    mkRun alg (Fin.insertNth i k.1 ks.1) (Fin.insertNth i k.2 ks.2)
      (A.main (Fin.insertNth i k.1 ks.1)) >>= fun r => pure (k, ks, r)
  let g1 : Y → Bool := fun y => winI i (Fin.insertNth i y.1.1 y.2.1.1, y.2.2)
  let g2 : Y → Bool := fun y =>
    !(Hybrid.proj i y.2.2.2).wasQueried y.2.2.1.2.1 && V y.1.1 y.2.2.1.2.1 y.2.2.1.2.2
  have hwi : Measurable (winI i) := Measurable.of_discrete
  have hg1 : Measurable g1 := Measurable.of_discrete
  have hg2 : Measurable g2 := Measurable.of_discrete
  have e1 : runtime.evalDist (winI i <$> joint) =
      runtime.evalDist (g1 <$> joint') := by
    have ea : winI i <$> joint = keygenN alg (n + 1) >>= fun ks =>
        mkRun alg ks.1 ks.2 (A.main ks.1) >>= fun r => pure (winI i (ks.1, r)) := by
      simp [joint, map_bind]
    have eb : g1 <$> joint' = alg.keygen >>= fun k => keygenN alg n >>= fun ks =>
        mkRun alg (Fin.insertNth i k.1 ks.1) (Fin.insertNth i k.2 ks.2)
          (A.main (Fin.insertNth i k.1 ks.1)) >>= fun r =>
            pure (winI i (Fin.insertNth i k.1 ks.1, r)) := by
      simp [joint', g1, map_bind]
    rw [ea, eb]
    exact hkg i (fun ks => mkRun alg ks.1 ks.2 (A.main ks.1) >>= fun r => pure (winI i (ks.1, r)))
  have e2 : unforgeableExperiment (single alg A i) = g2 <$> joint' := by
    simp [unforgeableExperiment, run_single, hver, joint', g2, map_bind]
  rw [← Measure.map_apply hwi (measurableSet_singleton true),
    ← ProbCompRuntime.evalDist_map _ _ hwi, e1, unforgeableAdvantage, e2,
    ProbCompRuntime.evalDist_map _ _ hg1, ProbCompRuntime.evalDist_map _ _ hg2,
    Measure.map_apply hg1 (measurableSet_singleton true),
    Measure.map_apply hg2 (measurableSet_singleton true)]
  refine measure_mono fun y hy => ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff, g1, winI, win, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, QueryLog.wasQueried_eq_decide_mem_map_fst,
    decide_eq_false_iff_not] at hy
  obtain ⟨⟨hq, hv⟩, hi⟩ := hy
  simp only [hi, Fin.insertNth_apply_same] at hq hv
  simp only [Set.mem_preimage, Set.mem_singleton_iff, g2, Bool.and_eq_true, Bool.not_eq_true',
    QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not, Hybrid.mem_proj]
  exact ⟨hq, hv⟩

/-- **`multiKeyEUF_of_single'`** over an arbitrary runtime: single-user EUF-CMA `≤ ε` on a class
closed under `single` gives `MultiKeyEUF … (N · ε)`, for any runtime satisfying `KeygenReorder`. -/
theorem multiKeyEUF_of_single' (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (runtime : ProbCompRuntime (OracleComp spec)) (hkg : KeygenReorder alg runtime)
    (V : PK → M → S → Bool) (hver : ∀ pk m σ, alg.verify pk m σ = pure (V pk m σ)) {n : ℕ}
    (Eff : MultiKeyAdversary alg (n + 1) → Prop) (Eff1 : UnforgeableAdversary alg → Prop)
    {ε : ℝ≥0∞} (h1 : ∀ adv, Eff1 adv → unforgeableAdvantage runtime adv ≤ ε)
    (hcl : ∀ A, Eff A → ∀ i, Eff1 (single alg A i)) :
    MultiKeyEUF alg runtime (n + 1) Eff (((n + 1 : ℕ) : ℝ≥0∞) * ε) := by
  intro A hA
  refine (multiKey_le_sum' alg runtime hkg V hver A).trans ?_
  calc ∑ i, unforgeableAdvantage runtime (single alg A i)
      ≤ ∑ _i : Fin (n + 1), ε := Finset.sum_le_sum fun i _ => h1 _ (hcl A hA i)
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * ε := by simp [Finset.sum_const, nsmul_eq_mul]

/-! ## `KeygenReorder` holds for `probComp` -/

/-- The standard-model runtime `probComp` satisfies `KeygenReorder` for every scheme, via
`Hybrid.keygenN_insert`. -/
theorem hkg_probComp (alg : SignatureAlg ProbComp M PK SK S) :
    KeygenReorder alg ProbCompRuntime.probComp := by
  intro β _ n i F
  rw [ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist]
  exact (Hybrid.keygenN_insert alg n i F).evalDist_eq

/-! ## `KeygenReorder` holds for the random-oracle runtime `rom`

When key generation is lifted uniform sampling (`alg.keygen = liftM algP.keygen` for a `ProbComp`
key generator `algP.keygen`), the random-oracle runtime respects the keygen reorder: the lifted
samples pass through `romImpl` without touching the cache, and the reorder is the `ProbComp`-level
`Hybrid.keygenN_insert`.  This is the single-key case (`deployedLimb`/`deployedDet` have
`keygen = liftM ((· • g, ·) <$> $ᵗ)`). -/

/-- `keygenN` of a lifted-keygen scheme is the lift of the `ProbComp` `keygenN`. -/
theorem keygenN_liftM {κ : Type} {hs : OracleSpec κ}
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (algP : SignatureAlg ProbComp M PK SK S)
    (hlift : alg.keygen = (liftM algP.keygen : OracleComp (unifSpec + hs) (PK × SK))) :
    ∀ N, keygenN alg N =
      (liftM (keygenN algP N) :
        OracleComp (unifSpec + hs) ((Fin N → PK) × (Fin N → SK))) := by
  intro N
  induction N with
  | zero => simp [keygenN]
  | succ m ih =>
    have L : keygenN alg (m + 1) = alg.keygen >>= fun k => keygenN alg m >>= fun ks =>
        pure (Fin.cons k.1 ks.1, Fin.cons k.2 ks.2) := rfl
    have R : keygenN algP (m + 1) = algP.keygen >>= fun k => keygenN algP m >>= fun ks =>
        pure (Fin.cons k.1 ks.1, Fin.cons k.2 ks.2) := rfl
    rw [L, R, hlift]
    simp only [ih, liftM_bind, liftM_pure]

/-- **`KeygenReorder` for `rom`.** The random-oracle runtime respects the keygen reorder whenever
`keygen` is lifted uniform sampling. -/
theorem hkg_rom {κ : Type} {hs : OracleSpec κ} [DecidableEq κ]
    [∀ t : hs.Domain, SampleableType (hs.Range t)]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (algP : SignatureAlg ProbComp M PK SK S)
    (hlift : alg.keygen = (liftM algP.keygen : OracleComp (unifSpec + hs) (PK × SK)))
    (cache : hs.QueryCache) :
    KeygenReorder alg (ProbCompRuntime.rom hs cache) := by
  intro β _ n i F
  let α := (Fin (n + 1) → PK) × (Fin (n + 1) → SK)
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have merge : (alg.keygen >>= fun k => keygenN alg n >>= fun ks =>
        F (Fin.insertNth i k.1 ks.1, Fin.insertNth i k.2 ks.2))
      = (liftM (algP.keygen >>= fun k => keygenN algP n >>= fun ks =>
            pure (Fin.insertNth i k.1 ks.1, Fin.insertNth i k.2 ks.2))
          : OracleComp (unifSpec + hs) α) >>= F := by
    rw [hlift]
    simp only [keygenN_liftM alg algP hlift n, liftM_bind, liftM_pure, bind_assoc, pure_bind]
  rw [keygenN_liftM alg algP hlift (n + 1),
    ProbCompRuntime.rom_evalDist_bind_liftM cache (keygenN algP (n + 1)) F, merge,
    ProbCompRuntime.rom_evalDist_bind_liftM cache
      (algP.keygen >>= fun k => keygenN algP n >>= fun ks =>
        pure (Fin.insertNth i k.1 ks.1, Fin.insertNth i k.2 ks.2)) F]
  congr 1
  have h := (Hybrid.keygenN_insert algP n i (pure : α → ProbComp α)).evalDist_eq
  simpa only [bind_pure] using h

/-! ## Random-oracle verify-reindex

Under the random-oracle runtime, a trailing verification query may be re-keyed on any event on which
its result is discarded (the output is forced to `false`): the random oracle's output is dropped by
`run'`, so the cache it would have written is invisible.  This is the one random-oracle-specific step
that lets the hybrid handle the `deployedLimb` verification (itself a random-oracle query) rather than
the standard-model deterministic verification of `multiKey_le_sum'`. -/
theorem rom_verify_reindex {κ : Type} {hs : OracleSpec κ} [DecidableEq κ]
    [∀ t : hs.Domain, SampleableType (hs.Range t)]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S) (cache : hs.QueryCache)
    {Y : Type} (base : OracleComp (unifSpec + hs) Y)
    (k1 k2 : Y → PK) (ms : Y → M) (sg : Y → S) (b : Y → Bool → Bool)
    (hk : ∀ y, (∀ v, b y v = false) ∨ k1 y = k2 y) :
    (ProbCompRuntime.rom hs cache).evalDist
        (base >>= fun y => alg.verify (k1 y) (ms y) (sg y) >>= fun v => pure (b y v)) =
      (ProbCompRuntime.rom hs cache).evalDist
        (base >>= fun y => alg.verify (k2 y) (ms y) (sg y) >>= fun v => pure (b y v)) := by
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist,
    OracleComp.run'_simulateQ_bind, OracleComp.run'_simulateQ_bind]
  refine evalDist_bind_congr_of_support _ _ _ (fun p _ => ?_)
  rcases hk p.1 with hfalse | hkeq
  · have E : ∀ k : PK, 𝒟[(simulateQ hs.romImpl
          (alg.verify k (ms p.1) (sg p.1) >>= fun v => pure (b p.1 v))).run' p.2]
        = Measure.dirac false := by
      intro k
      rw [OracleComp.run'_simulateQ_bind]
      have hcont : (fun pr : Bool × hs.QueryCache =>
            (simulateQ hs.romImpl (pure (b p.1 pr.1) : OracleComp (unifSpec + hs) Bool)).run' pr.2)
          = fun _ => (pure false : ProbComp Bool) := by
        funext pr; simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, hfalse]
      rw [hcont, show ((simulateQ hs.romImpl (alg.verify k (ms p.1) (sg p.1))).run p.2 >>=
            fun _ => (pure false : ProbComp Bool)) = (fun _ => false) <$>
              (simulateQ hs.romImpl (alg.verify k (ms p.1) (sg p.1))).run p.2 from by
          rw [map_eq_bind_pure_comp]; rfl]
      exact evalDist_map_const _ false
    rw [E (k1 p.1), E (k2 p.1)]
  · rw [hkeq]

/-- **Faithfulness**: `multiKeyEUF_of_single'` at `probComp`/`cheetahStd` recovers the standard-model
hybrid of `AuthHybrid.lean` as a special case over the generic runtime. -/
theorem cheetahStd_multiKeyEUF_of_single' {n : ℕ}
    (Eff : MultiKeyAdversary cheetahStd (n + 1) → Prop)
    (Eff1 : UnforgeableAdversary cheetahStd → Prop) {ε : ℝ≥0∞}
    (h1 : ∀ adv, Eff1 adv → unforgeableAdvantage ProbCompRuntime.probComp adv ≤ ε)
    (hcl : ∀ A, Eff A → ∀ i, Eff1 (single cheetahStd A i)) :
    MultiKeyEUF cheetahStd ProbCompRuntime.probComp (n + 1) Eff (((n + 1 : ℕ) : ℝ≥0∞) * ε) :=
  multiKeyEUF_of_single' cheetahStd ProbCompRuntime.probComp (hkg_probComp cheetahStd)
    (fun pk m σ => Wallet.Cheetah.Schnorr.verifyStrict pk m σ.1 σ.2) (fun _ _ _ => rfl)
    Eff Eff1 h1 hcl

open scoped Classical in
/-- **Multi-key advantage ≤ sum of single-user advantages over the random-oracle runtime.**  The
`rom` analogue of `multiKey_le_sum'` that does **not** assume deterministic verification: the
trailing verification (itself a random-oracle query for `deployedLimb`/`deployedDet`) is re-keyed to
the challenge key by `rom_verify_reindex`, and the keygen reorder is `hkg_rom`.  Requires only lifted
uniform key generation (`hlift`).  This discharges the hybrid bound `hyb` of
`Wallet.Instance.multiKey_euf_cma_forking`. -/
theorem multiKey_le_sum_rom {κ : Type} {hs : OracleSpec κ} [DecidableEq κ]
    [∀ t : hs.Domain, SampleableType (hs.Range t)]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (algP : SignatureAlg ProbComp M PK SK S)
    (hlift : alg.keygen = (liftM algP.keygen : OracleComp (unifSpec + hs) (PK × SK)))
    (cache : hs.QueryCache) {n : ℕ} (A : MultiKeyAdversary alg (n + 1)) :
    multiKeyAdvantage (ProbCompRuntime.rom hs cache) A ≤
      ∑ i, unforgeableAdvantage (ProbCompRuntime.rom hs cache) (single alg A i) := by
  have hkg : KeygenReorder alg (ProbCompRuntime.rom hs cache) := hkg_rom alg algP hlift cache
  let X := (Fin (n + 1) → PK) ×
    (((Fin (n + 1) × M × S) × QueryLog (MKSpec (n + 1) M S)) × Bool)
  let _ : MeasurableSpace X := ⊤
  let joint : OracleComp (unifSpec + hs) X := keygenN alg (n + 1) >>= fun ks =>
    mkRun alg ks.1 ks.2 (A.main ks.1) >>= fun r =>
      alg.verify (ks.1 r.1.1) r.1.2.1 r.1.2.2 >>= fun v => pure (ks.1, r, v)
  let win : X → Bool := fun x => !x.2.1.2.wasQueried (x.2.1.1.1, x.2.1.1.2.1) && x.2.2
  let winI : Fin (n + 1) → X → Bool := fun i x => win x && decide (x.2.1.1.1 = i)
  have h0 : multiKeyExperiment A = win <$> joint := by
    simp [multiKeyExperiment, joint, win, map_bind]
  have hw : Measurable win := Measurable.of_discrete
  rw [multiKeyAdvantage, h0, ProbCompRuntime.evalDist_map _ _ hw,
    Measure.map_apply hw (measurableSet_singleton true)]
  calc (ProbCompRuntime.rom hs cache).evalDist joint (win ⁻¹' {true})
      ≤ (ProbCompRuntime.rom hs cache).evalDist joint (⋃ i, winI i ⁻¹' {true}) := by
        refine measure_mono fun x hx => ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, winI,
          Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        exact ⟨x.2.1.1.1, hx, rfl⟩
    _ ≤ ∑ i, (ProbCompRuntime.rom hs cache).evalDist joint (winI i ⁻¹' {true}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => ?_
  -- one forgery index `i`
  let Y := (PK × SK) × ((Fin n → PK) × (Fin n → SK)) ×
    ((Fin (n + 1) × M × S) × QueryLog (MKSpec (n + 1) M S))
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace (Y × Bool) := ⊤
  let base : OracleComp (unifSpec + hs) Y := alg.keygen >>= fun k => keygenN alg n >>= fun ks =>
    mkRun alg (Fin.insertNth i k.1 ks.1) (Fin.insertNth i k.2 ks.2)
      (A.main (Fin.insertNth i k.1 ks.1)) >>= fun r => pure (k, ks, r)
  let jointFull : OracleComp (unifSpec + hs) (Y × Bool) := base >>= fun y =>
    alg.verify y.1.1 y.2.2.1.2.1 y.2.2.1.2.2 >>= fun v => pure (y, v)
  let g1 : Y × Bool → Bool := fun p =>
    (!p.1.2.2.2.wasQueried (p.1.2.2.1.1, p.1.2.2.1.2.1) && p.2) && decide (p.1.2.2.1.1 = i)
  let g2 : Y × Bool → Bool := fun p =>
    !(Hybrid.proj i p.1.2.2.2).wasQueried p.1.2.2.1.2.1 && p.2
  have hwi : Measurable (winI i) := Measurable.of_discrete
  have hg1 : Measurable g1 := Measurable.of_discrete
  have hg2 : Measurable g2 := Measurable.of_discrete
  have eP1 : (alg.keygen >>= fun k => keygenN alg n >>= fun ks =>
        (fun ks' : (Fin (n + 1) → PK) × (Fin (n + 1) → SK) =>
          mkRun alg ks'.1 ks'.2 (A.main ks'.1) >>= fun r =>
            alg.verify (ks'.1 r.1.1) r.1.2.1 r.1.2.2 >>= fun v => pure (winI i (ks'.1, r, v)))
          (Fin.insertNth i k.1 ks.1, Fin.insertNth i k.2 ks.2))
      = base >>= fun y =>
          alg.verify ((Fin.insertNth i y.1.1 y.2.1.1 : Fin (n + 1) → PK) y.2.2.1.1)
            y.2.2.1.2.1 y.2.2.1.2.2 >>= fun v => pure (g1 (y, v)) := by
    simp [base, g1, winI, win, bind_assoc]
  have eP2 : (base >>= fun y => alg.verify y.1.1 y.2.2.1.2.1 y.2.2.1.2.2 >>= fun v =>
        pure (g1 (y, v))) = g1 <$> jointFull := by
    simp [jointFull, map_bind]
  have e1 : (ProbCompRuntime.rom hs cache).evalDist (winI i <$> joint) =
      (ProbCompRuntime.rom hs cache).evalDist (g1 <$> jointFull) := by
    have ea : winI i <$> joint = keygenN alg (n + 1) >>= fun ks =>
        mkRun alg ks.1 ks.2 (A.main ks.1) >>= fun r =>
          alg.verify (ks.1 r.1.1) r.1.2.1 r.1.2.2 >>= fun v => pure (winI i (ks.1, r, v)) := by
      simp [joint, map_bind]
    rw [ea, hkg (β := Bool) i, eP1, rom_verify_reindex alg cache base
      (fun y => (Fin.insertNth i y.1.1 y.2.1.1 : Fin (n + 1) → PK) y.2.2.1.1) (fun y => y.1.1)
      (fun y => y.2.2.1.2.1) (fun y => y.2.2.1.2.2) (fun y v => g1 (y, v))
      (by
        intro y
        by_cases hidx : y.2.2.1.1 = i
        · right; simp [hidx, Fin.insertNth_apply_same]
        · left; intro v; simp [g1, hidx]), eP2]
  have e2 : unforgeableExperiment (single alg A i) = g2 <$> jointFull := by
    simp [unforgeableExperiment, run_single, jointFull, base, g2, map_bind, bind_assoc]
  rw [← Measure.map_apply hwi (measurableSet_singleton true),
    ← ProbCompRuntime.evalDist_map _ _ hwi, e1, unforgeableAdvantage, e2,
    ProbCompRuntime.evalDist_map _ _ hg1, ProbCompRuntime.evalDist_map _ _ hg2,
    Measure.map_apply hg1 (measurableSet_singleton true),
    Measure.map_apply hg2 (measurableSet_singleton true)]
  refine measure_mono fun p hp => ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff, g1, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not] at hp
  obtain ⟨⟨hq, hv⟩, hidx⟩ := hp
  simp only [Set.mem_preimage, Set.mem_singleton_iff, g2, Bool.and_eq_true, Bool.not_eq_true',
    QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not, Hybrid.mem_proj]
  rw [hidx] at hq
  exact ⟨hq, hv⟩

end Wallet.Tx.Auth.Tier3

/-! ## Instantiation at `rom` for the single-key Mathlib-group scheme, composing the single-key bound per key

The single-user reductions `single (deployedLimb …) A i` are `UnforgeableAdversary (deployedLimb …)`,
so the single-key forking→DLog bound `cheetah_euf_cma` applies to each of them.  Composed with the
multi-key hybrid bound (`hyb`), this gives the multi-key advantage bounded by the `N` single-user
advantages, each of which satisfies the single-key forking relation to DLog — i.e. the multi-user bound
is `N ×` the single-key forking→DLog reduction, with **no `MultiKeyEUF` hypothesis** and the only security
basis being ROM + the DLog experiment that the single-key bound already reduces to.

`hyb` is the keygen-reorder hybrid bound: it is a theorem (not a security assumption) — proved for
`probComp` by `multiKey_le_sum'` + `hkg_probComp`, and for the `rom` runtime it follows from
`run_hyb`/`run_single` + `hkg_rom` plus the random-oracle verify-reindex (the `deployedLimb` verify
is itself a random-oracle query). -/

namespace Wallet.Instance

open OracleComp OracleSpec SignatureAlg DiffieHellman
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared
open Wallet.Tx.Auth Wallet.Tx.Auth.Tier3
open scoped ENNReal

variable [SampleableType Wallet.Refine.Dig]

omit [SampleableType Wallet.Refine.Dig] in
/-- Key generation of `deployedLimb` is lifted uniform sampling (stated generically in `F`, `G`, so
the `deployedLimb.keygen` unfolding is symbolic and cheap; instantiated at the real curve below). -/
theorem deployedLimb_keygen_liftM {F : Type} [Field F] [SampleableType F] [Fintype F]
    [DecidableEq F] {G : Type} [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
    {Dig : Type} [SampleableType Dig] (g : G) (encode : Dig → F) {L : Type} [DecidableEq L]
    (ptLimbs : G → List L) :
    (deployedLimb F G g encode ptLimbs).keygen =
      (liftM ((fun sk : {x : F // x ≠ 0} => (sk.1 • g, sk.1)) <$> ($ᵗ {x : F // x ≠ 0})) :
        OracleComp (unifSpec + (List L →ₒ Dig)) (G × F)) :=
  Wallet.Refine.MaxRatio.simulateQ_enc_liftM G ptLimbs
    ((fun sk : {x : F // x ≠ 0} => (sk.1 • g, sk.1)) <$> ($ᵗ {x : F // x ≠ 0}))

omit [SampleableType Wallet.Refine.Dig] in
/-- `deployedDet.keygen = deployedLimb.keygen` is lifted uniform sampling (generic form, so the
`deployedDet`/`deployedLimb` unfolding stays symbolic and cheap). -/
theorem deployedDet_keygen_liftM {F : Type} [Field F] [SampleableType F] [Fintype F]
    [DecidableEq F] {G : Type} [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
    {Dig : Type} [SampleableType Dig] (g : G) (encode : Dig → F) {L : Type} [DecidableEq L]
    (ptLimbs : G → List L) (skLimbs : F → Fin 8 → L) :
    (deployedDet F G g encode ptLimbs skLimbs).keygen =
      (liftM ((fun sk : {x : F // x ≠ 0} => (sk.1 • g, sk.1)) <$> ($ᵗ {x : F // x ≠ 0})) :
        OracleComp (unifSpec + (List L →ₒ Dig)) (G × F)) :=
  deployedLimb_keygen_liftM g encode ptLimbs

/-- A ProbComp key generator for the deployed scheme (its `sign`/`verify` are irrelevant; only
`keygen` is used by the hybrid). -/
noncomputable def deployedKeygenAlg :
    SignatureAlg ProbComp (Msg (Fin p)) G (ZMod n) (ZMod n × ZMod n) where
  keygen := (fun sk : {x : ZMod n // x ≠ 0} => (sk.1 • g, sk.1)) <$> ($ᵗ {x : ZMod n // x ≠ 0})
  sign _ _ _ := pure (0, 0)
  verify _ _ _ := pure false

/-- **Multi-key entry theorem, part 1 (the random-oracle hybrid, fully proved — no hypothesis).**  The
multi-key EUF-CMA advantage of `A` against `N = m + 1` honest deployed keys over the random oracle is
at most the sum of the `N` single-user EUF-CMA advantages of the reductions `single … A i`.  This is
`multiKey_le_sum_rom` at the deployed scheme; **no `MultiKeyEUF` hypothesis**. -/
theorem multiKey_le_sum_forking {m : ℕ}
    (A : MultiKeyAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) (m + 1)) :
    multiKeyAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) A ≤
      ∑ i, unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (single (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) A i) :=
  multiKey_le_sum_rom (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) deployedKeygenAlg
    (deployedLimb_keygen_liftM g Wallet.Refine.encode ptLimbs) ∅ A

/-- **Multi-key entry theorem, part 2 (single-key bound per key).**  Each single-user reduction `single … A i` is an
`UnforgeableAdversary (deployedLimb …)`, so the single-key forking relation to the discrete-log
experiment in `G = ⟨g⟩` (`cheetah_euf_cma`) applies to it verbatim.  Composed with
`multiKey_le_sum_forking`, this bounds the multi-key advantage by `N ×` the single-key forking→DLog
reduction, with the only residual basis being ROM + the DLog experiment. -/
theorem multiKey_single_forking {m : ℕ}
    (A : MultiKeyAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) (m + 1))
    (qS qH : ℕ) (i : Fin (m + 1))
    (hQ : (single (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) A i).RomQueryBound
      qH qS) :
    let eps := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
      (single (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) A i) -
      ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
      Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
        Wallet.Refine.encode (G × Msg (Fin p))
        (Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode (G × Msg (Fin p))
          ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs
            (single (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) A i)).main⟩)
          (qH + qS))}[x = true] :=
  cheetah_euf_cma (single (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) A i) qS qH hQ

/-! ### The deployed deterministic-nonce signer `deployedDet`

`deployedDet`'s key generation is literally `deployedLimb`'s (same lifted uniform sampling), so the
random-oracle hybrid carries over unchanged; the per-key single-key bound is the deterministic-nonce
form `cheetah_det_euf_cma` (the `ρ^qS` nonce-reuse term plus the forking→DLog relation).  The
`SignDistinct` requirement (pairwise-distinct signing messages) is taken **directly on the reduction**
`single … A i` as a structural hypothesis — not derived from `A` — exactly as `RomQueryBound` is;
it is a resource/shape condition on the reduction, not a security assumption. -/

/-- **Multi-key entry theorem for `deployedDet`, part 1 (random-oracle hybrid, fully proved).**  Multi-key
advantage ≤ sum of single-user advantages; `deployedDet.keygen = deployedLimb.keygen`, so this is
`multiKey_le_sum_rom` at `deployedDet`.  No hypothesis. -/
theorem multiKey_le_sum_forking_det {m : ℕ} (skLimbs : ZMod n → Fin 8 → Fin p)
    (A : MultiKeyAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs) (m + 1)) :
    multiKeyAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) A ≤
      ∑ i, unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (single (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs) A i) :=
  multiKey_le_sum_rom (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs)
    deployedKeygenAlg (deployedDet_keygen_liftM g Wallet.Refine.encode ptLimbs skLimbs) ∅ A

/-- **Multi-key entry theorem for `deployedDet`, part 2 (single-key bound per key).**  Each `single … A i` satisfies
the single-key deterministic-nonce bound `cheetah_det_euf_cma`: a `ρ^qS·ε₂ + Pr[BAD]` nonce term and the
forking→DLog relation in `G = ⟨g⟩`.  `hQ` (`RomQueryBound`) and `hD` (`SignDistinct`, taken on the
reduction) are structural hypotheses; residual basis ROM + the DLog experiment. -/
theorem multiKey_single_forking_det {m : ℕ} (skLimbs : ZMod n → Fin 8 → Fin p)
    (A : MultiKeyAdversary (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs) (m + 1))
    (qS qH : ℕ) (i : Fin (m + 1))
    (hQ : (single (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs) A i).RomQueryBound
      qH qS)
    (hD : ∀ pk, SignDistinct
      ((single (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs) A i).main pk)) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G g Wallet.Refine.encode ptLimbs) :=
      ⟨(single (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs) A i).main⟩
    let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv₂
    let eps := eps₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (single (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs) A i) ≤
        Wallet.Refine.Nonce.rho ^ qS * eps₂ +
          Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
              (unforgeableTranscriptExperiment
                (sigAlg := freshNonce (ZMod n) G g Wallet.Refine.encode ptLimbs)
                ⟨(single (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs) A i).main⟩)).run
                ∅}[
            ∃ m, (z.2 (Wallet.Refine.Nonce.nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome] ∧
      eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G g
          Wallet.Refine.encode (G × Msg (Fin p))
          (Wallet.Refine.Deployed.reduce (ZMod n) G g Wallet.Refine.encode (G × Msg (Fin p))
            ⟨(wrap (ZMod n) G g Wallet.Refine.encode ptLimbs adv₂).main⟩) (qH + qS))}[x = true] :=
  cheetah_det_euf_cma skLimbs
    (single (deployedDet (ZMod n) G g Wallet.Refine.encode ptLimbs skLimbs) A i) qS qH hQ hD

end Wallet.Instance
