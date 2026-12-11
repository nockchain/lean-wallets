import Wallet.Tx.WireEuf

/-! # Signing-log invariants with a canonical-query constraint (crux sub-lemma for (B))

`holds_log_canon` is the `Canon`-on-signing-queries variant of VCVio's
`QueryImpl.holds_of_mem_support_run_add_withLogging`: the upstream lemma leaves the signing-oracle
queries unconstrained (`Sum.elim allowed (fun _ ↦ True)`), so it cannot carry "the queried message
is canonical" into the signing step.  This variant uses `Sum.elim allowed Canon`, so each signing
step receives `Canon t`.  Used to prove that, when the adversary only signs canonical messages, every
signing-log entry is canonical — the hypothesis `fresh_msg_dom` needs in the domain-restricted Wire
advantage bound.
-/

set_option autoImplicit false

open OracleSpec OracleComp

namespace SignatureAlg.Wire

variable {ι κ : Type} {spec : OracleSpec ι} {sigSpec : OracleSpec κ} {σ : Type}

/-- **Signing-stage invariant with canonical queries.** Like
`QueryImpl.holds_of_mem_support_run_add_withLogging`, but the adversary's signing queries all satisfy
`Canon`, which the signing step `hsign` may use. -/
theorem holds_log_canon
    (outer : QueryImpl spec (StateT σ ProbComp)) (sign : QueryImpl sigSpec (OracleComp spec))
    {allowed : ι → Prop} {Canon : sigSpec.Domain → Prop} (I : QueryLog sigSpec → σ → Prop)
    (hamb : ∀ t, allowed t → ∀ log s, I log s → ∀ z ∈ support ((outer t).run s), I log z.2)
    (hsign : ∀ t, Canon t → ∀ log s, I log s →
      ∀ z ∈ support ((simulateQ outer (sign t)).run s), I (log ++ [⟨t, z.1⟩]) z.2)
    {α : Type} {oa : OracleComp (spec + sigSpec) α}
    (hoa : AllQueriesSatisfy oa (Sum.elim allowed Canon)) {log₀ : QueryLog sigSpec}
    {s₀ : σ} (h₀ : I log₀ s₀) {z : (α × QueryLog sigSpec) × σ}
    (hz : z ∈ support ((simulateQ outer ((simulateQ
      ((HasQuery.toQueryImpl (spec := spec) (m := OracleComp spec)).liftTarget
        (WriterT (QueryLog sigSpec) (OracleComp spec)) + sign.withLogging) oa).run)).run s₀)) :
    I (log₀ ++ z.1.2) z.2 := by
  induction oa using OracleComp.inductionOn generalizing log₀ s₀ z with
  | pure x => simp_all [simulateQ_pure]
  | query_bind t k ih =>
    rw [allQueriesSatisfy_query_bind_iff] at hoa
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨⟨⟨u, w₁⟩, s'⟩, h₁, h₂⟩ := hz
    simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at h₂
    obtain ⟨⟨⟨a, w₂⟩, s''⟩, h₂, rfl⟩ := h₂
    dsimp only
    cases t with
    | inl t =>
      simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, HasQuery.toQueryImpl_apply,
        HasQuery.instOfMonadLift_query, WriterT.run_monadLift', simulateQ_map, StateT.run_map,
        support_map, Set.mem_image, Prod.mk.injEq] at h₁
      obtain ⟨⟨v, s₁'⟩, hv, ⟨⟨rfl, rfl⟩, rfl⟩⟩ := h₁
      rw [simulateQ_spec_query] at hv
      simpa only [Prod.map_snd, List.empty_eq, List.nil_append] using
        ih _ (hoa.2 _) (hamb t hoa.1 log₀ s₀ h₀ _ hv) h₂
    | inr t =>
      rw [QueryImpl.add_apply_inr, QueryImpl.run_withLogging_apply, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at h₁
      obtain ⟨⟨v, s₁'⟩, hv, h₁⟩ := h₁
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h₁
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h₁
      simpa only [Prod.map_snd, List.append_assoc] using
        ih _ (hoa.2 _) (hsign t hoa.1 log₀ s₀ h₀ _ hv) h₂

end SignatureAlg.Wire
