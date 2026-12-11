/-
  Adapted from VCVio (https://github.com/Verified-zkEVM/VCVio, commit aae1c9cb),
  file VCVio/OracleComp/QueryTracking/RandomOracle/FreshQuery.lean. License: Apache-2.0.
  Upstream copyright: Copyright (c) 2026 VCVio Contributors. All rights reserved. Released under Apache 2.0
  license as described in the LICENSE file of VCVio.
  Modified from the original: `simulateQ_query_bind_run'` below restates a lemma that is private upstream,
  in namespace `Wallet.Refine.KeyPrefix`.
-/
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation

/-!
# Key prefixing is a perfect simulation (part C)

The key-prefixed scheme hashes `xy R ++ xy pk ++ m`, i.e. it queries one random oracle on `B` (limb
lists) at `emb (m, R)`, where `emb` depends on the game's fixed public key. The model scheme
queries a random oracle on `A = M × G` at `(m, R)`. For an injective `emb`, routing every hash
query of a program through `emb` does not change anything observable: in the random-oracle model
started from any cache `c` on `B`, the routed program has exactly the output distribution (indeed
the same output computation) as the original program started from the cache `c ∘ emb`
(`run'_simulateQ_route`), and from the empty cache the two runtimes agree
(`rom_evalDist_route`). No finiteness of `A` or `B` is needed.

Scope (label): this is the *scheme-side* simulation. In the full EUF-CMA game the adversary may
also query `B` at points outside the image of `emb`; the game-level transfer (a wrapper answering
those from its own table) is not proved here.
-/

set_option autoImplicit false

open OracleComp OracleSpec

namespace Wallet.Refine.KeyPrefix

variable {A B R X : Type} [DecidableEq A] [DecidableEq B] [SampleableType R]

/-- Answer uniform queries unchanged and hash queries at `a` by the hash oracle at `emb a`. -/
def routeImpl (emb : A → B) :
    QueryImpl (unifSpec + (A →ₒ R)) (OracleComp (unifSpec + (B →ₒ R)))
  | .inl n => liftM ((unifSpec + (B →ₒ R)).query (.inl n))
  | .inr a => liftM ((unifSpec + (B →ₒ R)).query (.inr (emb a)))

/-- A cache on `B` read through `emb`. -/
def pullCache (emb : A → B) (c : (B →ₒ R).QueryCache) : (A →ₒ R).QueryCache :=
  QueryCache.ofFn fun a => c (emb a)

omit [DecidableEq A] [DecidableEq B] [SampleableType R] in
@[simp] theorem pullCache_apply (emb : A → B) (c : (B →ₒ R).QueryCache) (a : A) :
    pullCache emb c a = c (emb a) := rfl

omit [DecidableEq A] [DecidableEq B] [SampleableType R] in
@[simp] theorem pullCache_empty (emb : A → B) :
    pullCache emb (∅ : (B →ₒ R).QueryCache) = ∅ := rfl

omit [SampleableType R] in
theorem pullCache_cacheQuery (emb : A → B) (hinj : Function.Injective emb)
    (c : (B →ₒ R).QueryCache) (a : A) (u : R) :
    pullCache emb (c.cacheQuery (emb a) u) = (pullCache emb c).cacheQuery a u := by
  cases c with
  | mk f =>
  simp only [pullCache, QueryCache.cacheQuery, QueryCache.ofFn]
  congr 1
  funext q
  by_cases hq : q = a
  · subst hq; simp
  · have : emb q ≠ emb a := fun h => hq (hinj h)
    simp [Function.update_of_ne hq, Function.update_of_ne this]

-- adapted from VCVio aae1c9cb VCVio/OracleComp/QueryTracking/RandomOracle/FreshQuery.lean:454
-- (`randomOracle_query_bind_run'`, private there), Apache-2.0
theorem simulateQ_query_bind_run' {ι : Type} {spec : OracleSpec ι} {σ α : Type}
    (so : QueryImpl spec (StateT σ ProbComp))
    (t : spec.Domain) (k : spec.Range t → OracleComp spec α) (c : σ) :
    (simulateQ so (liftM (spec.query t) >>= k)).run' c =
      ((so t).run c) >>= fun p => (simulateQ so (k p.1)).run' p.2 := by
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
  rfl

/-- **Perfect simulation of key prefixing.** Routing hash queries through an injective `emb`
and running in the random-oracle model on `B` from cache `c` is the same computation as running
the original program in the random-oracle model on `A` from `c ∘ emb`. -/
theorem run'_simulateQ_route (emb : A → B) (hinj : Function.Injective emb)
    (oa : OracleComp (unifSpec + (A →ₒ R)) X) (c : (B →ₒ R).QueryCache) :
    (simulateQ (B →ₒ R).romImpl (simulateQ (routeImpl emb) oa)).run' c =
      (simulateQ (A →ₒ R).romImpl oa).run' (pullCache emb c) := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_query_bind_run']
    rcases t with n | a
    · change (simulateQ (B →ₒ R).romImpl
          (liftM ((unifSpec + (B →ₒ R)).query (.inl n)) >>=
            fun u => simulateQ (routeImpl emb) (k u))).run' c = _
      rw [simulateQ_query_bind_run']
      change ((unifFwdImpl (B →ₒ R) n).run c >>= _) = ((unifFwdImpl (A →ₒ R) n).run _ >>= _)
      simp only [unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM, bind_pure_comp]
      exact (bind_map_left _ _ _).trans
        ((bind_congr fun u => ih u c).trans (bind_map_left _ _ _).symm)
    · change (simulateQ (B →ₒ R).romImpl
          (liftM ((unifSpec + (B →ₒ R)).query (.inr (emb a))) >>=
            fun u => simulateQ (routeImpl emb) (k u))).run' c = _
      rw [simulateQ_query_bind_run']
      change (((B →ₒ R).randomOracle (emb a)).run c >>= _) =
        (((A →ₒ R).randomOracle a).run (pullCache emb c) >>= _)
      rw [randomOracle.run_eq, randomOracle.run_eq, pullCache_apply]
      cases hc : c (emb a) with
      | some u =>
        simp only [pure_bind]
        exact ih u c
      | none =>
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun u => ?_
        rw [← pullCache_cacheQuery emb hinj]
        exact ih u _

/-- From the empty cache, the routed program in the random-oracle model on `B` has the same
output distribution as the original program in the random-oracle model on `A`. -/
theorem rom_evalDist_route (emb : A → B) (hinj : Function.Injective emb)
    [MeasurableSpace X] (oa : OracleComp (unifSpec + (A →ₒ R)) X) :
    (ProbCompRuntime.rom (B →ₒ R)).evalDist (simulateQ (routeImpl emb) oa) =
      (ProbCompRuntime.rom (A →ₒ R)).evalDist oa := by
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist, run'_simulateQ_route emb hinj,
    pullCache_empty]

end Wallet.Refine.KeyPrefix
