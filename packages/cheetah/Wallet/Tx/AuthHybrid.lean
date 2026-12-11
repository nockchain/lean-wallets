import Wallet.Tx.Auth

/-! # Multi-key EUF-CMA from single-user EUF-CMA (hybrid, `N · ε`)

For any signature scheme over `ProbComp` with deterministic verification (in particular the
deployed `cheetahStd`), the multi-key advantage of an adversary `A` against `N = n + 1` keys is at
most the sum of the single-user EUF-CMA advantages of the `N` reductions `single alg A i`
(`multiKey_le_sum`).  `single alg A i` takes the challenge key as key `i`, generates the other
`n` keys itself, answers signing queries for key `i` with its own signing oracle and the others with
their secret keys, and outputs `A`'s forgery message and signature.

The proof:
* `keygenN_insert`: `keygenN (n+1)` has the law of "draw key `i` first, then the others, insert at
  `i`" (independent draws commute, `EvalDistEq.bind_bind_swap`);
* `run_hyb`: the single-user run of the hybrid simulation is the multi-key run with the log
  projected to key `i` (`proj`), exactly (induction on the program);
* union bound over the forgery index.

Corollary `multiKeyEUF_of_single`: single-user EUF-CMA `≤ ε` on a class closed under `single`
gives `MultiKeyEUF … (N · ε)`.

LIMIT (stated): this is the standard-model statement over `ProbComp` (the challenge hash is the real
Tip5 inside `verifyStrict`).  The single-key bound bounds the single-user advantage in the RANDOM ORACLE MODEL on
the abstract group; the step from the ROM bound to the Tip5 instantiation is the random-oracle
heuristic, which is not a theorem, so `MultiKeyEUF cheetahStd` is NOT discharged from the single-key bound here.
-/

set_option autoImplicit false

open OracleSpec OracleComp SignatureAlg MeasureTheory
open scoped ENNReal

namespace Wallet.Tx.Auth.Hybrid

open Wallet.Tx.Auth

variable {M PK SK S : Type}

/-! ## Key generation: key `i` may be drawn first -/

theorem keygenN_insert (alg : SignatureAlg ProbComp M PK SK S) {β : Type} (n : ℕ) :
    ∀ (i : Fin (n + 1)) (f : (Fin (n + 1) → PK) × (Fin (n + 1) → SK) → ProbComp β),
      (keygenN alg (n + 1) >>= f) =ᵈ
        (alg.keygen >>= fun k => keygenN alg n >>= fun ks =>
          f (Fin.insertNth i k.1 ks.1, Fin.insertNth i k.2 ks.2)) := by
  induction n with
  | zero =>
    intro i f
    refine Fin.cases ?_ (fun j => j.elim0) i
    have e : (keygenN alg (0 + 1) >>= f) = (alg.keygen >>= fun k => keygenN alg 0 >>= fun ks =>
        f (Fin.insertNth 0 k.1 ks.1, Fin.insertNth 0 k.2 ks.2)) := by
      simp only [keygenN, bind_assoc, pure_bind, Fin.insertNth_zero']
    rw [e]
  | succ m ih =>
    intro i f
    have hk : keygenN alg (m + 1) = (alg.keygen >>= fun k => keygenN alg m >>= fun ks =>
        pure (Fin.cons k.1 ks.1, Fin.cons k.2 ks.2)) := rfl
    refine Fin.cases ?_ (fun j => ?_) i
    · have e : (keygenN alg (m + 1 + 1) >>= f) = (alg.keygen >>= fun k =>
          keygenN alg (m + 1) >>= fun ks =>
            f (Fin.insertNth 0 k.1 ks.1, Fin.insertNth 0 k.2 ks.2)) := by
        show (alg.keygen >>= fun k => keygenN alg (m + 1) >>= fun ks =>
          pure (Fin.cons k.1 ks.1, Fin.cons k.2 ks.2)) >>= f = _
        simp only [bind_assoc, pure_bind, Fin.insertNth_zero']
      rw [e]
    · have e1 : (keygenN alg (m + 1 + 1) >>= f) = (alg.keygen >>= fun k0 =>
          keygenN alg (m + 1) >>= fun ks => f (Fin.cons k0.1 ks.1, Fin.cons k0.2 ks.2)) := by
        show (alg.keygen >>= fun k => keygenN alg (m + 1) >>= fun ks =>
          pure (Fin.cons k.1 ks.1, Fin.cons k.2 ks.2)) >>= f = _
        simp only [bind_assoc, pure_bind]
      have e2 : (alg.keygen >>= fun k => keygenN alg (m + 1) >>= fun ks =>
            f (Fin.insertNth j.succ k.1 ks.1, Fin.insertNth j.succ k.2 ks.2)) =
          (alg.keygen >>= fun k => alg.keygen >>= fun k0 => keygenN alg m >>= fun ks =>
            f (Fin.cons k0.1 (Fin.insertNth j k.1 ks.1), Fin.cons k0.2 (Fin.insertNth j k.2 ks.2))) := by
        simp only [hk, bind_assoc, pure_bind, Fin.insertNth_succ_cons]
      rw [e1, e2]
      refine EvalDistEq.trans (my := alg.keygen >>= fun k0 => alg.keygen >>= fun k =>
          keygenN alg m >>= fun ks =>
            f (Fin.cons k0.1 (Fin.insertNth j k.1 ks.1), Fin.cons k0.2 (Fin.insertNth j k.2 ks.2)))
        ?_ ?_
      · exact EvalDistEq.bind_right _ fun k0 =>
          ih j (fun ks => f (Fin.cons k0.1 ks.1, Fin.cons k0.2 ks.2))
      · exact EvalDistEq.bind_bind_swap _ _ _

/-! ## The hybrid simulation -/

/-- Signing for the single-user reduction: keys with `sko j = none` (key `i`) go to the reduction's
own signing oracle; the others are signed with their secret keys. -/
def hybImpl (alg : SignatureAlg ProbComp M PK SK S) {N : ℕ} (pks : Fin N → PK)
    (sko : Fin N → Option SK) :
    QueryImpl (unifSpec + MKSpec N M S) (OracleComp (unifSpec + (M →ₒ S)))
  | .inl t => (query (spec := unifSpec + (M →ₒ S)) (.inl t) : OracleComp _ _)
  | .inr q => match sko q.1 with
    | none => (query (spec := unifSpec + (M →ₒ S)) (.inr q.2) : OracleComp _ S)
    | some sk => (liftM (alg.sign (pks q.1) sk q.2) : OracleComp (unifSpec + (M →ₒ S)) S)

/-- The single-user reduction for forgery index `i`. -/
noncomputable def single (alg : SignatureAlg ProbComp M PK SK S) {n : ℕ}
    (A : MultiKeyAdversary alg (n + 1)) (i : Fin (n + 1)) : UnforgeableAdversary alg where
  main pk := do
    let ks ← (liftM (keygenN alg n) : OracleComp (unifSpec + (M →ₒ S)) _)
    let out ← simulateQ (hybImpl alg (Fin.insertNth i pk ks.1)
      (Fin.insertNth i none fun j => some (ks.2 j))) (A.main (Fin.insertNth i pk ks.1))
    pure (out.2.1, out.2.2)

/-- The entries of a multi-key log made by key `i`, as a single-key log. -/
def proj {N : ℕ} (i : Fin N) (log : QueryLog (MKSpec N M S)) : QueryLog (M →ₒ S) :=
  log.filterMap fun e => if e.1.1 = i then some ⟨e.1.2, e.2⟩ else none

theorem mem_proj {N : ℕ} (i : Fin N) (log : QueryLog (MKSpec N M S)) (m : M) :
    m ∈ (proj i log).map (fun e => e.1) ↔ (i, m) ∈ log.map (fun e => e.1) := by
  induction log with
  | nil => simp [proj]
  | cons e l ih =>
    by_cases h : e.1.1 = i
    · simp only [proj, List.filterMap_cons, h, ite_true, List.map_cons, List.mem_cons] at ih ⊢
      rw [ih]
      constructor
      · rintro (rfl | hm)
        · left; ext <;> simp [h]
        · exact Or.inr hm
      · rintro (he | hm)
        · left; rw [← he]
        · exact Or.inr hm
    · simp only [proj, List.filterMap_cons, h, ite_false, List.map_cons, List.mem_cons] at ih ⊢
      rw [ih]
      constructor
      · exact Or.inr
      · rintro (he | hm)
        · exact absurd (by rw [← he]) h
        · exact hm

/-- A plain sampling computation run through the passthrough handler logs nothing. -/
theorem run_simulateQ_id {α : Type} (x : ProbComp α) :
    (simulateQ ((QueryImpl.id' unifSpec).liftTarget (WriterT (QueryLog (M →ₒ S)) ProbComp)) x).run =
      (fun a => (a, ([] : QueryLog (M →ₒ S)))) <$> x := by
  induction x using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp [ih]

/-- **The hybrid run is exact**: the single-user run of the simulation is the multi-key run with
the signing log projected to key `i`. -/
theorem run_hyb (alg : SignatureAlg ProbComp M PK SK S) {N : ℕ} (pks : Fin N → PK)
    (sks : Fin N → SK) (sko : Fin N → Option SK) (i : Fin N) (hi : sko i = none)
    (hj : ∀ j, j ≠ i → sko j = some (sks j)) {α : Type}
    (oa : OracleComp (unifSpec + MKSpec N M S) α) :
    alg.runWithSigningOracle (pks i) (sks i) (simulateQ (hybImpl alg pks sko) oa) =
      (fun z => (z.1, proj i z.2)) <$> mkRun alg pks sks oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle, mkRun, proj]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, mkRun, mkOracle,
      QueryImpl.passthrough_add] at ih
    cases t with
    | inl t => simp [runWithSigningOracle, signingOracle, mkRun, mkOracle, hybImpl, ih]
    | inr q =>
      obtain ⟨j, m⟩ := q
      by_cases h : j = i
      · subst h
        simp [runWithSigningOracle, signingOracle, mkRun, mkOracle, hybImpl, hi, ih, proj]
      · simp [runWithSigningOracle, signingOracle, mkRun, mkOracle, hybImpl, hj j h, ih, proj, h,
          QueryImpl.simulateQ_add_liftM_left, run_simulateQ_id]

/-- A lifted sampling step passes through the single-user signing run. -/
theorem run_liftM_bind (alg : SignatureAlg ProbComp M PK SK S) (pk : PK) (sk : SK) {α β : Type}
    (x : ProbComp α) (k : α → OracleComp (unifSpec + (M →ₒ S)) β) :
    alg.runWithSigningOracle pk sk ((liftM x : OracleComp (unifSpec + (M →ₒ S)) α) >>= k) =
      x >>= fun a => alg.runWithSigningOracle pk sk (k a) := by
  simp [runWithSigningOracle, QueryImpl.simulateQ_add_liftM_left, run_simulateQ_id]

/-- The single-user run of `single alg A i`: draw the other keys, then the multi-key run with the
challenge key inserted at `i` and the log projected to key `i`. -/
theorem run_single (alg : SignatureAlg ProbComp M PK SK S) {n : ℕ}
    (A : MultiKeyAdversary alg (n + 1)) (i : Fin (n + 1)) (pk : PK) (sk : SK) :
    alg.runWithSigningOracle pk sk ((single alg A i).main pk) =
      keygenN alg n >>= fun ks =>
        (fun z => ((z.1.2.1, z.1.2.2), proj i z.2)) <$>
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

open scoped Classical in
/-- **Multi-key advantage ≤ sum of single-user advantages** (hybrid over the forgery index), for a
scheme over `ProbComp` with deterministic verification `V`. -/
theorem multiKey_le_sum (alg : SignatureAlg ProbComp M PK SK S) (V : PK → M → S → Bool)
    (hver : ∀ pk m σ, alg.verify pk m σ = pure (V pk m σ)) {n : ℕ}
    (A : MultiKeyAdversary alg (n + 1)) :
    multiKeyAdvantage ProbCompRuntime.probComp A ≤
      ∑ i, unforgeableAdvantage ProbCompRuntime.probComp (single alg A i) := by
  let X := (Fin (n + 1) → PK) × ((Fin (n + 1) × M × S) × QueryLog (MKSpec (n + 1) M S))
  let _ : MeasurableSpace X := ⊤
  let joint : ProbComp X := keygenN alg (n + 1) >>= fun ks =>
    mkRun alg ks.1 ks.2 (A.main ks.1) >>= fun r => pure (ks.1, r)
  let win : X → Bool := fun x =>
    !x.2.2.wasQueried (x.2.1.1, x.2.1.2.1) && V (x.1 x.2.1.1) x.2.1.2.1 x.2.1.2.2
  let winI : Fin (n + 1) → X → Bool := fun i x => win x && decide (x.2.1.1 = i)
  have h0 : multiKeyExperiment A = win <$> joint := by
    simp [multiKeyExperiment, joint, win, hver]
  have hw : Measurable win := Measurable.of_discrete
  rw [multiKeyAdvantage, h0, ProbCompRuntime.evalDist_map _ _ hw,
    Measure.map_apply hw (measurableSet_singleton true)]
  calc ProbCompRuntime.probComp.evalDist joint (win ⁻¹' {true})
      ≤ ProbCompRuntime.probComp.evalDist joint (⋃ i, winI i ⁻¹' {true}) := by
        refine measure_mono fun x hx => ?_
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, winI,
          Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
        exact ⟨x.2.1.1, hx, rfl⟩
    _ ≤ ∑ i, ProbCompRuntime.probComp.evalDist joint (winI i ⁻¹' {true}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => ?_
  -- one forgery index
  let Y := (PK × SK) × ((Fin n → PK) × (Fin n → SK)) ×
    ((Fin (n + 1) × M × S) × QueryLog (MKSpec (n + 1) M S))
  let _ : MeasurableSpace Y := ⊤
  let joint' : ProbComp Y := alg.keygen >>= fun k => keygenN alg n >>= fun ks =>
    mkRun alg (Fin.insertNth i k.1 ks.1) (Fin.insertNth i k.2 ks.2)
      (A.main (Fin.insertNth i k.1 ks.1)) >>= fun r => pure (k, ks, r)
  let g1 : Y → Bool := fun y => winI i (Fin.insertNth i y.1.1 y.2.1.1, y.2.2)
  let g2 : Y → Bool := fun y =>
    !(proj i y.2.2.2).wasQueried y.2.2.1.2.1 && V y.1.1 y.2.2.1.2.1 y.2.2.1.2.2
  have hwi : Measurable (winI i) := Measurable.of_discrete
  have hg1 : Measurable g1 := Measurable.of_discrete
  have hg2 : Measurable g2 := Measurable.of_discrete
  have e1 : ProbCompRuntime.probComp.evalDist (winI i <$> joint) =
      ProbCompRuntime.probComp.evalDist (g1 <$> joint') := by
    have hd := keygenN_insert alg n i (fun ks =>
      mkRun alg ks.1 ks.2 (A.main ks.1) >>= fun r => pure (winI i (ks.1, r)))
    have ea : winI i <$> joint = keygenN alg (n + 1) >>= fun ks =>
        mkRun alg ks.1 ks.2 (A.main ks.1) >>= fun r => pure (winI i (ks.1, r)) := by
      simp [joint, map_bind]
    have eb : g1 <$> joint' = alg.keygen >>= fun k => keygenN alg n >>= fun ks =>
        mkRun alg (Fin.insertNth i k.1 ks.1) (Fin.insertNth i k.2 ks.2)
          (A.main (Fin.insertNth i k.1 ks.1)) >>= fun r =>
            pure (winI i (Fin.insertNth i k.1 ks.1, r)) := by
      simp [joint', g1, map_bind]
    rw [ea, eb, ProbCompRuntime.probComp_evalDist, ProbCompRuntime.probComp_evalDist]
    exact hd.evalDist_eq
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
    QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not, mem_proj]
  exact ⟨hq, hv⟩

/-- **`multiKeyEUF_of_single`**: single-user EUF-CMA `≤ ε` on a class `Eff1` that contains every
`single alg A i` for `A ∈ Eff` gives the named multi-key assumption with `N · ε`, `N = n + 1`. -/
theorem multiKeyEUF_of_single (alg : SignatureAlg ProbComp M PK SK S) (V : PK → M → S → Bool)
    (hver : ∀ pk m σ, alg.verify pk m σ = pure (V pk m σ)) {n : ℕ}
    (Eff : MultiKeyAdversary alg (n + 1) → Prop) (Eff1 : UnforgeableAdversary alg → Prop)
    {ε : ℝ≥0∞} (h1 : ∀ adv, Eff1 adv → unforgeableAdvantage ProbCompRuntime.probComp adv ≤ ε)
    (hcl : ∀ A, Eff A → ∀ i, Eff1 (single alg A i)) :
    MultiKeyEUF alg ProbCompRuntime.probComp (n + 1) Eff (((n + 1 : ℕ) : ℝ≥0∞) * ε) := by
  intro A hA
  refine (multiKey_le_sum alg V hver A).trans ?_
  calc ∑ i, unforgeableAdvantage ProbCompRuntime.probComp (single alg A i)
      ≤ ∑ _i : Fin (n + 1), ε := Finset.sum_le_sum fun i _ => h1 _ (hcl A hA i)
    _ = ((n + 1 : ℕ) : ℝ≥0∞) * ε := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The deployed instance: `MultiKeyEUF cheetahStd … (N · ε)` from single-user EUF-CMA of
`cheetahStd` (standard model, real Tip5). -/
theorem cheetahStd_multiKeyEUF_of_single {n : ℕ}
    (Eff : MultiKeyAdversary cheetahStd (n + 1) → Prop)
    (Eff1 : UnforgeableAdversary cheetahStd → Prop) {ε : ℝ≥0∞}
    (h1 : ∀ adv, Eff1 adv → unforgeableAdvantage ProbCompRuntime.probComp adv ≤ ε)
    (hcl : ∀ A, Eff A → ∀ i, Eff1 (single cheetahStd A i)) :
    MultiKeyEUF cheetahStd ProbCompRuntime.probComp (n + 1) Eff (((n + 1 : ℕ) : ℝ≥0∞) * ε) :=
  multiKeyEUF_of_single cheetahStd (fun pk m σ => Wallet.Cheetah.Schnorr.verifyStrict pk m σ.1 σ.2)
    (fun _ _ _ => rfl) Eff Eff1 h1 hcl

end Wallet.Tx.Auth.Hybrid
