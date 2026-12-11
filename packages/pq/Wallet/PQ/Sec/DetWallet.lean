import Wallet.PQ.StateGame
import Wallet.PQ.Sec.PrfC
set_option autoImplicit false

/-!
# kernel glue for the PQ wallet with deterministic C

(1) `lms_euf_cma_det_wallet`: the restore-aware wallet game for `lmsAlgDet`.
(2) memoized retry: an adversary may repeat an exact `(q, m)` query, but never asks two messages at one `q`
(`NoLeafConflict`); the cache wrapper `memoWrap` is then `LeafDistinct` and has the same advantage
(deterministic signing is `pure ∘ signAt`, `lmsAlgDet_sign_eq`).
-/

open OracleComp OracleSpec SignatureAlg TweakableHash PRFScheme
open scoped ENNReal

namespace Wallet.PQ

section detwallet
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- The restore-aware wallet adversary for `lmsAlgDet` (the adversary type does not depend on the algorithm, so this
is `toDet` of `walletWrap`). -/
noncomputable def walletWrapDet (A : WalletAdversary (n := n)) : UnforgeableAdversary (lmsAlgDet h P) :=
  toDet h P (walletWrap h P A)

theorem walletWrapDet_leafDistinct (A : WalletAdversary (n := n)) (hA : WalletReleased P A) (pk : LmsPub n) :
    LeafDistinct P ((walletWrapDet h P A).main pk) :=
  walletWrap_leafDistinct h P A hA pk

/-- **`lms_euf_cma_det_wallet`**: `lms_euf_cma_det` for the restore-aware wallet; only `WalletReleased` (plus `Valid`
and `p ≤ 0xFFFD`) is assumed. Same caveats as `lms_euf_cma_det`. -/
theorem lms_euf_cma_det_wallet (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : WalletAdversary (n := n))
    (hR : WalletReleased P A) :
    unforgeableAdvantage ProbCompRuntime.probComp (walletWrapDet h P A) ≤
      prfAdvantage (seedPrf h) (BprfDet h P (walletWrapDet h P A)) +
      prfAdvantage (seedPrf h) (BprfWin h P (toRand h P (walletWrapDet h P A))) +
      (prfAdvantage (seedPrf h) (Bprf h P (toRand h P (walletWrapDet h P A))) +
      SM_DT_RTCR_Advantage (Bmsg h P (toRand h P (walletWrapDet h P A))) +
      SM_DT_TCR_Advantage (Bchain h P (toRand h P (walletWrapDet h P A))) +
      SM_DT_TCR_Advantage (Bpk h P (toRand h P (walletWrapDet h P A))) +
      SM_DT_TCR_Advantage (Bleaf h P (toRand h P (walletWrapDet h P A))) +
      SM_DT_TCR_Advantage (Bintr h P (toRand h P (walletWrapDet h P A))) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1),
            SM_DT_PRE_Advantage (Bpre h P (toRand h P (walletWrapDet h P A)) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2),
            SM_DT_UD_Advantage (Bud h P (toRand h P (walletWrapDet h P A)) q i k))) :=
  lms_euf_cma_det h P hP hpC (walletWrapDet h P A) (walletWrapDet_leafDistinct h P A hR)

end detwallet

section memo
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- A signing query. -/
abbrev Qry (P : LmsParams n) := Leaf P × List UInt8

/-- `NoLeafConflict`: along every path the adversary never issues two signing queries with the same leaf and
different bytes (exact repeats are allowed). State: the list of queries so far. -/
def conflictFresh : (ℕ ⊕ (Leaf P × List UInt8)) → List (Leaf P × List UInt8) → Prop
  | .inl _, _ => True
  | .inr qm, l => ∀ e ∈ l, e.1 = qm.1 → e = qm

def conflictCons : (ℕ ⊕ (Leaf P × List UInt8)) → List (Leaf P × List UInt8) → List (Leaf P × List UInt8)
  | .inl _, l => l
  | .inr qm, l => qm :: l

def NoLeafConflict {α : Type} (oa : OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) α) : Prop :=
  IsQueryBound oa ([] : List (Leaf P × List UInt8)) (conflictFresh P) (conflictCons P)

/-- The cache oracle: repeats of an exact earlier signing query are answered from the cache; new queries are
forwarded and recorded. -/
noncomputable def memoImpl :
    QueryImpl (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n))
      (StateT (List ((Leaf P × List UInt8) × LmsSig n))
        (OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)))) :=
  fun t => match t with
  | .inl t => fun c => do
      let u ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inl t))
      pure (u, c)
  | .inr qm => fun c =>
      match c.find? (fun e => decide (e.1 = qm)) with
      | some e => pure (e.2, c)
      | none => do
          let σ ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inr qm))
          pure (σ, (qm, σ) :: c)

/-- The memoizing wrapper of an adversary. -/
noncomputable def memoWrap (A : UnforgeableAdversary (lmsAlgDet h P)) : UnforgeableAdversary (lmsAlgDet h P) where
  main pk := do
    let r ← (simulateQ (memoImpl P) (A.main pk)).run []
    pure r.1

private theorem memoImpl_bound {α : Type}
    (oa : OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) α)
    (c : List ((Leaf P × List UInt8) × LmsSig n)) (l : List (Leaf P × List UInt8)) (ll : List (Leaf P))
    (hcl : ∀ e ∈ c, e.1 ∈ l) (hc1 : ∀ e ∈ c, e.1.1 ∈ ll) (hc2 : ∀ q ∈ ll, ∃ e ∈ c, e.1.1 = q)
    (hb : IsQueryBound oa l (conflictFresh P) (conflictCons P)) :
    IsQueryBound ((simulateQ (memoImpl P) oa).run c) ll (leafFresh P) (leafCons P) := by
  induction oa using OracleComp.inductionOn generalizing c l ll with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    rw [isQueryBound_query_bind_iff] at hb
    rcases t with t | qm
    · show IsQueryBound ((do
        let u ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inl t))
        pure (u, c)) >>= fun p => (simulateQ (memoImpl P) (k p.1)).run p.2) _ _ _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [isQueryBound_query_bind_iff]
      exact ⟨trivial, fun u => ih u c l ll hcl hc1 hc2 (hb.2 u)⟩
    · show IsQueryBound ((match c.find? (fun e => decide (e.1 = qm)) with
        | some e => pure (e.2, c)
        | none => do
            let σ ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inr qm))
            pure (σ, (qm, σ) :: c)) >>= fun p => (simulateQ (memoImpl P) (k p.1)).run p.2) _ _ _
      have hn := hb.2
      have hf := hb.1
      rcases hfind : c.find? (fun e => decide (e.1 = qm)) with _ | e
      · have hno : ∀ e ∈ c, e.1 ≠ qm := by
          intro e he hq
          have := List.find?_eq_none.1 hfind e he
          simp [hq] at this
        simp only [hfind, bind_assoc, pure_bind]
        rw [isQueryBound_query_bind_iff]
        refine ⟨?_, fun u => ih _ _ _ _ ?_ ?_ ?_ (hn _)⟩
        · intro hm
          obtain ⟨e, he, he1⟩ := hc2 _ hm
          exact hno e he (hf e.1 (hcl e he) he1)
        · intro e he
          simp only [conflictCons, List.mem_cons] at he ⊢
          rcases he with rfl | he
          · simp
          · simp [hcl e he]
        · intro e he
          simp only [leafCons, List.mem_cons] at he ⊢
          rcases he with rfl | he
          · simp
          · simp [hc1 e he]
        · intro q hq
          simp only [leafCons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨(qm, _), List.mem_cons_self .., rfl⟩
          · obtain ⟨e, he, he1⟩ := hc2 q hq
            exact ⟨e, List.mem_cons_of_mem _ he, he1⟩
      · simp only [hfind, pure_bind]
        have hm : e ∈ c := List.mem_of_find?_eq_some hfind
        exact ih _ c (qm :: l) ll (fun e he => List.mem_cons_of_mem _ (hcl e he)) hc1 hc2 (hn _)

theorem memoWrap_leafDistinct (A : UnforgeableAdversary (lmsAlgDet h P)) (hA : ∀ pk, NoLeafConflict P (A.main pk))
    (pk : LmsPub n) : LeafDistinct P ((memoWrap h P A).main pk) := by
  have e : (memoWrap h P A).main pk =
      (fun r : ((Leaf P × List UInt8) × LmsSig n) × List ((Leaf P × List UInt8) × LmsSig n) => r.1) <$>
        (simulateQ (memoImpl P) (A.main pk)).run [] := by
    simp [memoWrap, map_eq_bind_pure_comp]
  unfold LeafDistinct
  rw [e, isQueryBound_map_iff]
  exact memoImpl_bound P _ [] [] [] (by simp) (by simp) (by simp) (hA pk)

end memo

section memoeq
variable {n : ℕ} {P : LmsParams n}

/-- Queries whose key occurs in a cache. -/
def keysOf (c : List ((Leaf P × List UInt8) × LmsSig n)) : Set (Leaf P × List UInt8) := {t | ∃ e ∈ c, e.1 = t}

/-- Queries recorded in a signing log. -/
def logSet (log : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n)) : Set (Leaf P × List UInt8) :=
  {t | t ∈ log.map (fun e => e.1)}

theorem logSet_append (l1 l2 : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n)) :
    logSet (l1 ++ l2) = logSet l1 ∪ logSet l2 := by
  ext t; simp [logSet]

theorem logSet_nil : logSet (P := P) (n := n) [] = ∅ := by
  ext t; simp [logSet]

theorem logSet_single (qm : Leaf P × List UInt8) (σ : LmsSig n) :
    logSet ([⟨qm, σ⟩] : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n)) = {qm} := by
  ext t; simp [logSet, eq_comm]

theorem keysOf_cons (qm : Leaf P × List UInt8) (σ : LmsSig n) (c : List ((Leaf P × List UInt8) × LmsSig n)) :
    keysOf ((qm, σ) :: c) = insert qm (keysOf c) := by
  ext t; simp [keysOf, eq_comm]

theorem logSet_cons (qm : Leaf P × List UInt8) (σ : LmsSig n)
    (l : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n)) :
    logSet (⟨qm, σ⟩ :: l) = insert qm (logSet l) := by
  ext t; simp [logSet, eq_comm]

theorem memoImpl_inl_run (t : ℕ) (c : List ((Leaf P × List UInt8) × LmsSig n)) :
    (memoImpl P (.inl t)).run c =
      (fun u => (u, c)) <$> (liftM (OracleSpec.query (spec := unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n))
        (.inl t)) : OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) _) := by
  simp [memoImpl, StateT.run, map_eq_bind_pure_comp]

theorem memoImpl_inr_none (qm : Leaf P × List UInt8) (c : List ((Leaf P × List UInt8) × LmsSig n))
    (hf : c.find? (fun e => decide (e.1 = qm)) = none) :
    (memoImpl P (.inr qm)).run c =
      (fun σ => (σ, (qm, σ) :: c)) <$> (liftM (OracleSpec.query (spec := unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n))
        (.inr qm)) : OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) _) := by
  simp [memoImpl, StateT.run, hf, map_eq_bind_pure_comp]

theorem memoImpl_inr_some (qm : Leaf P × List UInt8) (c : List ((Leaf P × List UInt8) × LmsSig n))
    (e : (Leaf P × List UInt8) × LmsSig n) (hf : c.find? (fun e => decide (e.1 = qm)) = some e) :
    (memoImpl P (.inr qm)).run c = pure (e.2, c) := by
  simp [memoImpl, StateT.run, hf]

theorem memo_run_eq {PK SK : Type} (alg : SignatureAlg ProbComp (Leaf P × List UInt8) PK SK (LmsSig n))
    (pk : PK) (sk : SK) (f : Leaf P × List UInt8 → LmsSig n) (hs : ∀ qm, alg.sign pk sk qm = pure (f qm))
    {α β : Type} (oa : OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) α) :
    ∀ (c : List ((Leaf P × List UInt8) × LmsSig n)) (_ : ∀ e ∈ c, e.2 = f e.1)
      (G : α × Set (Leaf P × List UInt8) → ProbComp β),
    ((alg.runWithSigningOracle pk sk ((simulateQ (memoImpl P) oa).run c)) >>=
        fun z => G (z.1.1, logSet z.2 ∪ keysOf c)) =
      ((alg.runWithSigningOracle pk sk oa) >>= fun z => G (z.1, logSet z.2 ∪ keysOf c)) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro c hc G
    simp [runWithSigningOracle_def, logSet_nil]
  | query_bind t k ih =>
    intro c hc G
    rcases t with t | qm
    · simp only [simulateQ_query_bind, StateT.run_bind]
      simp [runWithSigningOracle_def, QueryImpl.passthrough_add]
      erw [memoImpl_inl_run]
      simp
      refine bind_congr fun a => ?_
      have := ih a c hc G
      simpa [runWithSigningOracle_def, signingOracle, QueryImpl.passthrough_add] using this
    · rcases hfind : c.find? (fun e => decide (e.1 = qm)) with _ | e
      · simp only [simulateQ_query_bind, StateT.run_bind]
        simp [memoImpl_inr_none _ _ hfind, runWithSigningOracle_def, signingOracle, QueryImpl.passthrough_add, hs]
        have hc' : ∀ e ∈ ((qm, f qm) :: c : List ((Leaf P × List UInt8) × LmsSig n)), e.2 = f e.1 := by
          intro e he
          rcases List.mem_cons.1 he with rfl | he
          · rfl
          · exact hc e he
        have e1 : ∀ L : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n),
            logSet (⟨qm, f qm⟩ :: L) ∪ keysOf c = logSet L ∪ keysOf ((qm, f qm) :: c) := by
          intro L
          rw [logSet_cons, keysOf_cons]
          ext t; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
        simp only [e1]
        have := ih (f qm) ((qm, f qm) :: c) hc' G
        simpa [runWithSigningOracle_def, signingOracle, QueryImpl.passthrough_add] using this
      · simp only [simulateQ_query_bind, StateT.run_bind]
        simp [memoImpl_inr_some _ _ _ hfind, runWithSigningOracle_def, signingOracle, QueryImpl.passthrough_add, hs]
        have hm : e ∈ c := List.mem_of_find?_eq_some hfind
        have h1 : e.1 = qm := by simpa using List.find?_some hfind
        have h2 : e.2 = f qm := by rw [hc e hm, h1]
        have e2 : ∀ L : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n),
            logSet (⟨qm, f qm⟩ :: L) ∪ keysOf c = logSet L ∪ keysOf c := by
          intro L
          rw [logSet_cons]
          ext t
          simp only [Set.mem_union, Set.mem_insert_iff]
          constructor
          · rintro ((rfl | h) | h)
            · exact Or.inr ⟨e, hm, h1⟩
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
        simp only [e2, h2]
        have := ih (f qm) c hc G
        simpa [runWithSigningOracle_def, signingOracle, QueryImpl.passthrough_add] using this

open scoped Classical in
theorem not_wasQueried_eq [inst : DecidableEq (Leaf P × List UInt8)]
    (log : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n)) (t : Leaf P × List UInt8) :
    (!log.wasQueried t) = decide (t ∉ logSet log) := by
  have := QueryLog.getQ_ne_nil_iff_mem_map_fst log t
  unfold QueryLog.wasQueried
  simp only [this, logSet, Set.mem_ofPred_eq]
  by_cases hm : t ∈ log.map (fun e => e.1) <;> simp [hm]

end memoeq

section memoadv
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

open scoped Classical in
theorem memoWrap_exp_eq (A : UnforgeableAdversary (lmsAlgDet h P)) :
    unforgeableExperiment (memoWrap h P A) = unforgeableExperiment A := by
  unfold unforgeableExperiment
  refine bind_congr fun ks => ?_
  rcases ks with ⟨pk, sk⟩
  dsimp only
  have hm : (memoWrap h P A).main pk =
      (fun r : ((Leaf P × List UInt8) × LmsSig n) × List ((Leaf P × List UInt8) × LmsSig n) => r.1) <$>
        (simulateQ (memoImpl P) (A.main pk)).run [] := by
    simp [memoWrap, map_eq_bind_pure_comp]
  have key := memo_run_eq (P := P) (lmsAlgDet h P) pk sk
    (fun qm => P.signAt h sk qm.1.val (h.prfC sk.I sk.seed qm.1.val) qm.2)
    (fun qm => lmsAlgDet_sign_eq h P pk sk qm.1 qm.2) (A.main pk) [] (by simp)
    (fun z => (lmsAlgDet h P).verify pk z.1.1 z.1.2 >>= fun v => pure (decide (z.1.1 ∉ z.2) && v))
  have kn : keysOf ([] : List ((Leaf P × List UInt8) × LmsSig n)) = ∅ := by ext t; simp [keysOf]
  rw [kn] at key
  simp only [Set.union_empty] at key
  have rm : ∀ {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) α),
      (lmsAlgDet h P).runWithSigningOracle pk sk (f <$> oa) =
        (fun z => (f z.1, z.2)) <$> (lmsAlgDet h P).runWithSigningOracle pk sk oa := by
    intro α β f oa
    simp [SignatureAlg.runWithSigningOracle]
  rw [hm, rm]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
  simp only [← not_wasQueried_eq (inst := fun a b => Classical.propDecidable (a = b))] at key
  exact key

/-- **Memoized retry, part (b)**: the memoizing wrapper has exactly the advantage of the adversary it wraps (a cached answer equals a
fresh answer because deterministic signing is `pure ∘ signAt`; the experiments are equal as computations). -/
theorem memoWrap_adv_eq (A : UnforgeableAdversary (lmsAlgDet h P)) :
    unforgeableAdvantage ProbCompRuntime.probComp (memoWrap h P A) =
      unforgeableAdvantage ProbCompRuntime.probComp A := by
  unfold unforgeableAdvantage
  rw [memoWrap_exp_eq]

/-- **Memoized retry, part (c)**: `lms_euf_cma_det` for an adversary that may repeat exact `(q, m)` queries but never asks two messages
at one leaf (`NoLeafConflict`). The bound is the right-hand side for the memoized program. Same caveats
as `lms_euf_cma_det` (query counts, uniform seed, reserved tags); the same-`(q, m)` retry caveat narrows to: a *faulted* re-sign is still not modelled (the model's retry is
answered from the cache). -/
theorem lms_euf_cma_det_memo (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : UnforgeableAdversary (lmsAlgDet h P))
    (hA : ∀ pk, NoLeafConflict P (A.main pk)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      prfAdvantage (seedPrf h) (BprfDet h P (memoWrap h P A)) +
      prfAdvantage (seedPrf h) (BprfWin h P (toRand h P (memoWrap h P A))) +
      (prfAdvantage (seedPrf h) (Bprf h P (toRand h P (memoWrap h P A))) +
      SM_DT_RTCR_Advantage (Bmsg h P (toRand h P (memoWrap h P A))) +
      SM_DT_TCR_Advantage (Bchain h P (toRand h P (memoWrap h P A))) +
      SM_DT_TCR_Advantage (Bpk h P (toRand h P (memoWrap h P A))) +
      SM_DT_TCR_Advantage (Bleaf h P (toRand h P (memoWrap h P A))) +
      SM_DT_TCR_Advantage (Bintr h P (toRand h P (memoWrap h P A))) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1),
            SM_DT_PRE_Advantage (Bpre h P (toRand h P (memoWrap h P A)) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2),
            SM_DT_UD_Advantage (Bud h P (toRand h P (memoWrap h P A)) q i k))) := by
  rw [← memoWrap_adv_eq h P A]
  exact lms_euf_cma_det h P hP hpC (memoWrap h P A) (memoWrap_leafDistinct h P A hA)

end memoadv

end Wallet.PQ
