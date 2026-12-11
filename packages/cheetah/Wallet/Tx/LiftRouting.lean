import VCVio.OracleComp.SimSemantics.Append.Core

set_option autoImplicit false

/-! # Congruence-lift routing for `simulateQ`

Routing lemmas for a computation over a sum spec `A + B` that is **congruence-lifted** into
`A + C` with `B ⊂ₒ C`, then run through a summed handler `f + g : QueryImpl (A + C) m'`.

The existing `QueryImpl.simulateQ_add_add_liftM_*` family (`VCVio/.../SimSemantics/Append/Core.lean`)
assumes the inner computation lives over a *single* summand (`spec₁` alone, a clean two-layer lift);
it does not match a computation already over the *sum* `A + B` that is then congruence-lifted into
`A + C` (a three-way lift). These lemmas fill that gap for the canonical left-embedding `C = B + D`
(`B ⊂ₒ B + D` via `subSpec_add_left`), where the inclusion's `onResponse` is the identity so the
routing collapses to a clean directed-`rw` target.

The congruence inclusion `A + B ⊂ₒ A + (B + D)` is
`OracleQuery.subSpec_right_add_right_add_of_subSpec` instantiated at `subSpec_add_left`; its action
on queries is `liftM_right_add_right_add_query`, under which `.inl a ↦ .inl a` and
`.inr b ↦ .inr (.inl b)`.

* `simulateQ_add_left_congrLift_eq_of_apply` is the generic `by apply` tool: it collapses the
  congruence lift to a direct simulation over `A + B` once the handler agreement on the routed
  indices is supplied.
* `simulateQ_add_left_congrLift_liftM_query_inr` is the single-query corollary routing a lifted
  `.inr t` query straight to `g (.inl t)`. -/

open OracleComp OracleSpec

namespace Wallet.Tx.LiftRouting

universe u v

variable {ιA ιB ιD} {A : OracleSpec ιA} {B : OracleSpec ιB} {D : OracleSpec ιD}
  {m' : Type u → Type v} [Monad m'] [LawfulMonad m']

/-- **Generic congruence-lift routing.** A computation `oa : OracleComp (A + B) α`,
congruence-lifted into `A + (B + D)` (via `B ⊂ₒ B + D`) and simulated by a handler
`implAC : QueryImpl (A + (B + D)) m'`, agrees with simulating `oa` directly under a handler
`implAB : QueryImpl (A + B) m'`, provided `implAC` agrees with `implAB` on the routed indices:
the `A`-part (`.inl t ↦ .inl t`) and the embedded `B`-part (`.inr (.inl t) ↦ .inr t`).

This is the congruence-shape analogue of `QueryImpl.simulateQ_liftComp_right_eq_of_apply`. -/
lemma simulateQ_add_left_congrLift_eq_of_apply
    (implAC : QueryImpl (A + (B + D)) m') (implAB : QueryImpl (A + B) m')
    (hA : ∀ t, implAC (Sum.inl t) = implAB (Sum.inl t))
    (hB : ∀ t, implAC (Sum.inr (Sum.inl t)) = implAB (Sum.inr t))
    {α : Type u} (oa : OracleComp (A + B) α) :
    simulateQ implAC (OracleComp.liftComp oa (A + (B + D))) = simulateQ implAB oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
      rw [OracleComp.liftComp_bind, simulateQ_bind, simulateQ_bind]
      have hq : simulateQ implAC
          (OracleComp.liftComp
            (liftM ((A + B).query t) : OracleComp (A + B) ((A + B).Range t)) (A + (B + D)))
          = implAB t := by
        rw [OracleComp.liftComp_liftM_query, OracleComp.liftM_eq_liftM_liftM]
        cases t with
        | inl a =>
            simp only [OracleQuery.liftM_right_add_right_add_query]
            rw [simulateQ_spec_query]
            exact hA a
        | inr b =>
            simp only [OracleQuery.liftM_right_add_right_add_query,
              OracleQuery.liftM_add_left_query, OracleQuery.liftM_add_right_query]
            rw [simulateQ_spec_query]
            exact hB b
      rw [hq, simulateQ_spec_query]
      exact bind_congr ih

/-- **Single-query corollary.** A single `.inr t` query over `A + B`, lifted to a computation and
then congruence-lifted into `A + (B + D)`, routes under `simulateQ (f + g)` straight to the left
component of the second handler, `g (.inl t)`.

This is the exact rewrite the congruence-lift normalization needs: the lifted `.inr t₀` query is
collapsed to `g (Sum.inl t₀)`. -/
lemma simulateQ_add_left_congrLift_liftM_query_inr
    (f : QueryImpl A m') (g : QueryImpl (B + D) m') (t : B.Domain) :
    simulateQ (f + g)
        (liftM (liftM ((A + B).query (Sum.inr t)) : OracleComp (A + B) (B.Range t)) :
          OracleComp (A + (B + D)) (B.Range t))
      = g (Sum.inl t) := by
  rw [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_liftM_query,
    OracleComp.liftM_eq_liftM_liftM]
  simp only [OracleQuery.liftM_right_add_right_add_query,
    OracleQuery.liftM_add_left_query, OracleQuery.liftM_add_right_query]
  rw [simulateQ_spec_query, QueryImpl.add_apply_inr]

/-- Companion of `simulateQ_add_left_congrLift_liftM_query_inr` for an `A`-query: a `.inl t` query
over `A + B`, lifted and congruence-lifted into `A + (B + D)`, routes to `f t`. -/
lemma simulateQ_add_left_congrLift_liftM_query_inl
    (f : QueryImpl A m') (g : QueryImpl (B + D) m') (t : A.Domain) :
    simulateQ (f + g)
        (liftM (liftM ((A + B).query (Sum.inl t)) : OracleComp (A + B) (A.Range t)) :
          OracleComp (A + (B + D)) (A.Range t))
      = f t := by
  rw [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_liftM_query,
    OracleComp.liftM_eq_liftM_liftM]
  simp only [OracleQuery.liftM_right_add_right_add_query]
  rw [simulateQ_spec_query, QueryImpl.add_apply_inl]

end Wallet.Tx.LiftRouting

#print axioms Wallet.Tx.LiftRouting.simulateQ_add_left_congrLift_eq_of_apply
#print axioms Wallet.Tx.LiftRouting.simulateQ_add_left_congrLift_liftM_query_inr
#print axioms Wallet.Tx.LiftRouting.simulateQ_add_left_congrLift_liftM_query_inl
