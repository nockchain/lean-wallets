import Wallet.PQ.Sec.DetWallet
set_option autoImplicit false

/-!
# memo-counter (LMS side): a host that picks `q`, with an arbitrary byte-keyed memo policy


The host answers a signing request for bytes `m` as follows. (1) If the memo policy has `m`, it returns the cached
signature and makes NO oracle query. (2) Otherwise, if `c ≥ 2^h`, it refuses (`none`), state unchanged, no wrap.
(3) Otherwise it queries `(⟨c, _⟩, m)`, stores `(m, σ)` through the policy, and sets `c := c + 1`.
The memo policy is abstract (`MemoPolicy`: `lookup`, `store`, `init`, NO hypotheses), so one theorem covers the
full memo (`fullMemo`), a single-record memo, an evicting memo and no memo at all.
A hit makes no query and a miss is `counterImpl` verbatim, so the wrapped program is `LeafDistinct` for every policy.
-/

open OracleComp OracleSpec SignatureAlg TweakableHash PRFScheme
open scoped ENNReal

namespace Wallet.PQ

section memocounter
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- An abstract memo policy for cached signatures: a state, an initial state, a lookup by message bytes and a
store. No hypothesis relates `lookup` and `store`. -/
structure MemoPolicy (α : Type) where
  St : Type
  init : St
  lookup : St → List UInt8 → Option α
  store : St → List UInt8 → α → St

/-- The named instance: keep every `(m, σ)`; lookup finds the most recent entry with equal bytes. -/
def fullMemo (α : Type) : MemoPolicy α where
  St := List (List UInt8 × α)
  init := []
  lookup s m := (s.find? (fun e => decide (e.1 = m))).map (fun e => e.2)
  store s m σ := (m, σ) :: s

/-- The memo host: state `(counter, memo state)`. -/
noncomputable def memoCounterImpl (M : MemoPolicy (LmsSig n)) :
    QueryImpl (unifSpec + (List UInt8 →ₒ Option (LmsSig n)))
      (StateT (ℕ × M.St) (OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)))) :=
  fun t => match t with
  | .inl t => fun s => do
      let u ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inl t))
      pure (u, s)
  | .inr m => fun s =>
      match M.lookup s.2 m with
      | some σ => pure (some σ, s)
      | none =>
          if hc : s.1 < 2 ^ P.h then do
            let σ ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inr (⟨s.1, hc⟩, m)))
            pure (some σ, (s.1 + 1, M.store s.2 m σ))
          else pure (none, s)

/-- Random-C form (target `lmsAlg`), same output shape as `counterWrap`. -/
noncomputable def memoCounterWrapR (M : MemoPolicy (LmsSig n)) (A : CounterAdversary (n := n)) :
    UnforgeableAdversary (lmsAlg h P) where
  main pk := do
    let r ← (simulateQ (memoCounterImpl P M) (A.main pk)).run (0, M.init)
    pure ((forgedLeaf P r.1.2, r.1.1), r.1.2)

/-- Deterministic-C form (`toDet`). -/
noncomputable def memoCounterWrap (M : MemoPolicy (LmsSig n)) (A : CounterAdversary (n := n)) :
    UnforgeableAdversary (lmsAlgDet h P) :=
  toDet h P (memoCounterWrapR h P M A)

private theorem memoCounterImpl_bound (M : MemoPolicy (LmsSig n)) {α : Type}
    (oa : OracleComp (unifSpec + (List UInt8 →ₒ Option (LmsSig n))) α)
    (c : ℕ) (ms : M.St) (l : List (Leaf P)) (hl : ∀ q ∈ l, q.val < c) :
    IsQueryBound ((simulateQ (memoCounterImpl P M) oa).run (c, ms)) l (leafFresh P) (leafCons P) := by
  induction oa using OracleComp.inductionOn generalizing c ms l with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    rcases t with t | m
    · show IsQueryBound ((do
        let u ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query (.inl t))
        pure (u, (c, ms))) >>= fun p => (simulateQ (memoCounterImpl P M) (k p.1)).run p.2) _ _ _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [isQueryBound_query_bind_iff]
      exact ⟨trivial, fun u => ih u c ms l hl⟩
    · show IsQueryBound ((match M.lookup ms m with
          | some σ => pure (some σ, (c, ms))
          | none =>
              if hc : c < 2 ^ P.h then do
                let σ ← liftM ((unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)).query
                  (.inr (⟨c, hc⟩, m)))
                pure (some σ, (c + 1, M.store ms m σ))
              else pure (none, (c, ms))) >>=
            fun p => (simulateQ (memoCounterImpl P M) (k p.1)).run p.2) _ _ _
      rcases hlk : M.lookup ms m with _ | σ0
      · by_cases hc : c < 2 ^ P.h
        · simp only [hc, ↓reduceDIte, bind_assoc, pure_bind]
          rw [isQueryBound_query_bind_iff]
          refine ⟨?_, fun u => ih _ _ _ _ ?_⟩
          · show (⟨c, hc⟩ : Leaf P) ∉ l
            intro hm; exact absurd (hl _ hm) (lt_irrefl _)
          · intro q hq
            simp only [leafCons, List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact Nat.lt_succ_self _
            · exact Nat.lt_succ_of_lt (hl q hq)
        · simp only [hc, ↓reduceDIte, pure_bind]
          exact ih _ _ _ _ hl
      · simp only [pure_bind]
        exact ih _ _ _ _ hl

/-- The memo host makes the random-C wrapped adversary leaf-distinct, for every memo policy. -/
theorem memoCounterWrapR_leafDistinct (M : MemoPolicy (LmsSig n)) (A : CounterAdversary (n := n))
    (pk : LmsPub n) : LeafDistinct P ((memoCounterWrapR h P M A).main pk) := by
  have e : (memoCounterWrapR h P M A).main pk =
      (fun r : (List UInt8 × LmsSig n) × (ℕ × M.St) => ((forgedLeaf P r.1.2, r.1.1), r.1.2)) <$>
        (simulateQ (memoCounterImpl P M) (A.main pk)).run (0, M.init) := by
    simp [memoCounterWrapR, map_eq_bind_pure_comp]
  unfold LeafDistinct
  rw [e, isQueryBound_map_iff]
  exact memoCounterImpl_bound P M _ 0 M.init [] (by simp)

/-- The same for the deterministic-C wrapped adversary (`toDet` is the identity on `main`). -/
theorem memoCounterWrap_leafDistinct (M : MemoPolicy (LmsSig n)) (A : CounterAdversary (n := n))
    (pk : LmsPub n) : LeafDistinct P ((memoCounterWrap h P M A).main pk) :=
  memoCounterWrapR_leafDistinct h P M A pk

/-- Generic weakening: a leaf-distinct program has no leaf conflict. -/
theorem noLeafConflict_of_leafDistinct {α : Type}
    (oa : OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) α) (hd : LeafDistinct P oa) :
    NoLeafConflict P oa := by
  have key : ∀ (oa : OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) α)
      (ll : List (Leaf P)) (l : List (Leaf P × List UInt8)), (∀ e ∈ l, e.1 ∈ ll) →
      IsQueryBound oa ll (leafFresh P) (leafCons P) →
      IsQueryBound oa l (conflictFresh P) (conflictCons P) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure x => intros; simp
    | query_bind t k ih =>
      intro ll l hl hb
      rw [isQueryBound_query_bind_iff] at hb ⊢
      rcases t with t | ⟨q, m⟩
      · exact ⟨trivial, fun u => ih u ll l hl (hb.2 u)⟩
      · refine ⟨?_, fun u => ih u _ _ ?_ (hb.2 u)⟩
        · intro e he heq
          have he1 : e.1 = q := heq
          exact absurd (he1 ▸ hl e he) hb.1
        · intro e he
          simp only [conflictCons, leafCons, List.mem_cons] at he ⊢
          rcases he with rfl | he
          · simp
          · exact Or.inr (hl e he)
  exact key oa [] [] (by simp) hd

/-- (i) discharged: the deterministic-C memo host has no leaf conflict, for every memo policy. -/
theorem memoCounterWrap_noLeafConflict (M : MemoPolicy (LmsSig n)) (A : CounterAdversary (n := n)) :
    ∀ pk, NoLeafConflict P ((memoCounterWrap h P M A).main pk) :=
  fun pk => noLeafConflict_of_leafDistinct P _ (memoCounterWrap_leafDistinct h P M A pk)

/-- **`lms_euf_cma_det_memoCounter`**: same bound as `lms_euf_cma_det_counter`, at the memo host, for an ARBITRARY
memo policy `M` (full, single-record, evicting, none). The memo state is carried but never constrained. Labels as in
`lms_euf_cma_det` (query counts, uniform seed, reserved tags), plus: the miss step (query, store, increment) is atomic in the model (on the host this
is the self-verify step under the signer lock, executed tier only); one key, one process, one journal; counter adversaries only, no restore;
the host never re-signs a released `(q, m)`;
a faulted re-sign / faulted first signature of a leaf is NOT covered (the model has no faults; a faulted
signature can yield a different digest under the same one-time key). Freshness is pair-fresh at `forgedLeaf σ` here; the bytes-fresh form
is `lms_euf_cma_det_memoCounter_bytes`. -/
theorem lms_euf_cma_det_memoCounter (M : MemoPolicy (LmsSig n)) (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (A : CounterAdversary (n := n)) :
    unforgeableAdvantage ProbCompRuntime.probComp (memoCounterWrap h P M A) ≤
      prfAdvantage (seedPrf h) (BprfDet h P (memoCounterWrap h P M A)) +
      prfAdvantage (seedPrf h) (BprfWin h P (memoCounterWrapR h P M A)) +
      (prfAdvantage (seedPrf h) (Bprf h P (memoCounterWrapR h P M A)) +
      SM_DT_RTCR_Advantage (Bmsg h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bchain h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bpk h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bleaf h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bintr h P (memoCounterWrapR h P M A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (memoCounterWrapR h P M A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (memoCounterWrapR h P M A) q i k))) :=
  lms_euf_cma_det h P hP hpC (memoCounterWrap h P M A) (memoCounterWrap_leafDistinct h P M A)

/-- Random-C companion: `lms_euf_cma` at the memo host, for every memo policy. Labels as in `lms_euf_cma`. -/
theorem lms_euf_cma_memoCounter (M : MemoPolicy (LmsSig n)) (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16)
    (A : CounterAdversary (n := n)) :
    unforgeableAdvantage ProbCompRuntime.probComp (memoCounterWrapR h P M A) ≤
      prfAdvantage (seedPrf h) (Bprf h P (memoCounterWrapR h P M A)) +
      SM_DT_RTCR_Advantage (Bmsg h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bchain h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bpk h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bleaf h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bintr h P (memoCounterWrapR h P M A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (memoCounterWrapR h P M A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (memoCounterWrapR h P M A) q i k)) :=
  lms_euf_cma h P (memoCounterWrapR h P M A) hP hp16 (memoCounterWrapR_leafDistinct h P M A)

/-- The literal corollary of `lms_euf_cma_det_memo` at the memo host (traceability to the memoized-retry result). NOTE: `memoWrap` is a
no-op on this program in the sense that the host already never repeats a signing query, so this adds nothing over
`lms_euf_cma_det_memoCounter`; the right-hand side merely names `memoWrap h P (memoCounterWrap …)`. -/
theorem lms_euf_cma_det_memo_counter (M : MemoPolicy (LmsSig n)) (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (A : CounterAdversary (n := n)) :
    unforgeableAdvantage ProbCompRuntime.probComp (memoCounterWrap h P M A) ≤
      prfAdvantage (seedPrf h) (BprfDet h P (memoWrap h P (memoCounterWrap h P M A))) +
      prfAdvantage (seedPrf h) (BprfWin h P (toRand h P (memoWrap h P (memoCounterWrap h P M A)))) +
      (prfAdvantage (seedPrf h) (Bprf h P (toRand h P (memoWrap h P (memoCounterWrap h P M A)))) +
      SM_DT_RTCR_Advantage (Bmsg h P (toRand h P (memoWrap h P (memoCounterWrap h P M A)))) +
      SM_DT_TCR_Advantage (Bchain h P (toRand h P (memoWrap h P (memoCounterWrap h P M A)))) +
      SM_DT_TCR_Advantage (Bpk h P (toRand h P (memoWrap h P (memoCounterWrap h P M A)))) +
      SM_DT_TCR_Advantage (Bleaf h P (toRand h P (memoWrap h P (memoCounterWrap h P M A)))) +
      SM_DT_TCR_Advantage (Bintr h P (toRand h P (memoWrap h P (memoCounterWrap h P M A)))) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1),
            SM_DT_PRE_Advantage (Bpre h P (toRand h P (memoWrap h P (memoCounterWrap h P M A))) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2),
            SM_DT_UD_Advantage (Bud h P (toRand h P (memoWrap h P (memoCounterWrap h P M A))) q i k))) :=
  lms_euf_cma_det_memo h P hP hpC (memoCounterWrap h P M A) (memoCounterWrap_noLeafConflict h P M A)

/-! ### The bytes-fresh LMS game -/

open scoped Classical in
/-- The LMS experiment with freshness on the message BYTES alone: the adversary wins iff the verifier accepts
`(q, m)` and `m` was never sent to the signing oracle (at any leaf). -/
noncomputable def bytesFreshExperiment (adv : UnforgeableAdversary (lmsAlgDet h P)) : ProbComp Bool := do
  let (pk, sk) ← (lmsAlgDet h P).keygen
  let ((qm, σ), log) ← (lmsAlgDet h P).runWithSigningOracle pk sk (adv.main pk)
  let verified ← (lmsAlgDet h P).verify pk qm σ
  return !decide (qm.2 ∈ log.map (fun e => e.1.2)) && verified

/-- Success probability in the bytes-fresh game. -/
noncomputable def bytesFreshAdvantage (adv : UnforgeableAdversary (lmsAlgDet h P)) : ENNReal :=
  ProbCompRuntime.probComp.evalDist (bytesFreshExperiment h P adv) {true}

open scoped Classical in
/-- The bytes-fresh advantage is at most the pair-fresh advantage (bytes-fresh implies pair-fresh). -/
theorem bytesFreshAdvantage_le (adv : UnforgeableAdversary (lmsAlgDet h P)) :
    bytesFreshAdvantage h P adv ≤ unforgeableAdvantage ProbCompRuntime.probComp adv := by
  let _inst : DecidableEq (Leaf P × List UInt8) := fun a b => Classical.propDecidable (a = b)
  let : MeasurableSpace ((Leaf P × List UInt8) × QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n) × Bool) := ⊤
  let joint : ProbComp ((Leaf P × List UInt8) × QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n) × Bool) := do
    let (pk, sk) ← (lmsAlgDet h P).keygen
    let ((qm, σ), log) ← (lmsAlgDet h P).runWithSigningOracle pk sk (adv.main pk)
    let verified ← (lmsAlgDet h P).verify pk qm σ
    pure (qm, log, verified)
  let sB : (Leaf P × List UInt8) × QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n) × Bool → Bool :=
    fun t => !decide (t.1.2 ∈ t.2.1.map (fun e => e.1.2)) && t.2.2
  let sP : (Leaf P × List UInt8) × QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n) × Bool → Bool :=
    fun t => !t.2.1.wasQueried t.1 && t.2.2
  have hB : Measurable sB := Measurable.of_discrete
  have hP : Measurable sP := Measurable.of_discrete
  have e1 : ProbCompRuntime.probComp.evalDist (bytesFreshExperiment h P adv) =
      (ProbCompRuntime.probComp.evalDist joint).map sB := by
    rw [bytesFreshExperiment, ← ProbCompRuntime.probComp.evalDist_bind_pure joint sB hB]
    refine congrArg _ ?_
    simp only [sB, joint, monad_norm]
  have e2 : ProbCompRuntime.probComp.evalDist (unforgeableExperiment adv) =
      (ProbCompRuntime.probComp.evalDist joint).map sP := by
    rw [unforgeableExperiment, ← ProbCompRuntime.probComp.evalDist_bind_pure joint sP hP]
    refine congrArg _ ?_
    simp only [sP, joint, monad_norm]
  rw [bytesFreshAdvantage, unforgeableAdvantage, e1, e2,
    MeasureTheory.Measure.map_apply hB (measurableSet_singleton true),
    MeasureTheory.Measure.map_apply hP (measurableSet_singleton true)]
  apply MeasureTheory.measure_mono
  intro t ht
  simp only [Set.mem_preimage, Set.mem_singleton_iff, sB, sP] at ht ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht ⊢
  refine ⟨?_, ht.2⟩
  have hq : t.1 ∉ t.2.1.map (fun e => e.1) := by
    intro hm
    obtain ⟨e, he, he1⟩ := List.mem_map.1 hm
    exact ht.1 (List.mem_map.2 ⟨e, he, by rw [← he1]⟩)
  rw [Bool.eq_false_iff]
  intro hw
  apply hq
  exact (QueryLog.getQ_ne_nil_iff_mem_map_fst t.2.1 t.1).1 (by simpa [QueryLog.wasQueried] using hw)

/-- **`lms_euf_cma_det_memoCounter_bytes`**: the headline with freshness on the message bytes (the host wrapper
outputs `((forgedLeaf σ, m), σ)`; the game accepts iff `lmsAlgDet`'s verifier accepts it and `m` was never sent
to the signing oracle at any leaf). Same bound, same labels, as `lms_euf_cma_det_memoCounter`. -/
theorem lms_euf_cma_det_memoCounter_bytes (M : MemoPolicy (LmsSig n)) (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (A : CounterAdversary (n := n)) :
    bytesFreshAdvantage h P (memoCounterWrap h P M A) ≤
      prfAdvantage (seedPrf h) (BprfDet h P (memoCounterWrap h P M A)) +
      prfAdvantage (seedPrf h) (BprfWin h P (memoCounterWrapR h P M A)) +
      (prfAdvantage (seedPrf h) (Bprf h P (memoCounterWrapR h P M A)) +
      SM_DT_RTCR_Advantage (Bmsg h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bchain h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bpk h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bleaf h P (memoCounterWrapR h P M A)) +
      SM_DT_TCR_Advantage (Bintr h P (memoCounterWrapR h P M A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (memoCounterWrapR h P M A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (memoCounterWrapR h P M A) q i k))) :=
  (bytesFreshAdvantage_le h P _).trans (lms_euf_cma_det_memoCounter h P M hP hpC A)

end memocounter

end Wallet.PQ
