import Wallet.Tx.AuthAbortDom
import Wallet.Tx.AuthAbortNonce

/-! # Raw `AgreeUntilBad` for the wire sign-abort hop (hDom sub-lemma, delegated)

The wire-side `AgreeUntilBad` between the two committed fused handlers `stdDetImpl` (the executable
abort signer `cheetahStdDetSign`) and `wireImpl` (the wire-wrapped model signer `cheetahWire`), off
the recomputed abort predicate `wireBad`, for an honest key.

The clean `AgreeUntilBad.of_run_eq_or_bad` constructor fails on the sign step: on a zero nonce the
executable signer short-circuits with one random-oracle query while the model signer issues two, so
the two step runs are neither equal nor jointly bad (the non-aborting outputs are not bad).  We prove
the raw definition directly, by casework on the query and the fresh nonce answer.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg QueryImpl
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Instance Wallet.Refine
open Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared Wallet.Refine.MaxRatio Wallet.Refine.Nonce

namespace Wallet.Tx.Auth

variable [SampleableType Wallet.Refine.Dig]

/-- **The model signing step's random-oracle run.**  Running the model signer's body `limbBody` (the
deployed deterministic signer after its nonce `r = encode d1`) in the random-oracle model is the
challenge random-oracle query at `limbs ((k•g, msgOf m'), encode d1 • g)`, post-composed with the
model output `(encode d2, encode d1 + encode d2 · k)`. -/
theorem model_chal_run (k : ZMod Wallet.Cheetah.Curve.n) (m' : List Nat)
    (d1 : Wallet.Refine.Dig) (c' : (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache) :
    (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (limbBody (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G Wallet.Instance.g
          Wallet.Refine.encode Wallet.Instance.ptLimbs (k • Wallet.Instance.g) k (msgOf m')
          (Wallet.Refine.encode d1))).run c' =
      (fun w => ((Wallet.Refine.encode w.1,
          Wallet.Refine.encode d1 + Wallet.Refine.encode w.1 * k), w.2)) <$>
        ((List (Fin p) →ₒ Wallet.Refine.Dig).randomOracle
          (limbs Wallet.Instance.ptLimbs ((k • Wallet.Instance.g, msgOf m'),
            Wallet.Refine.encode d1 • Wallet.Instance.g))).run c' := by
  rw [Wallet.Tx.Auth.AbortHop.limbBody_eq_map, simulateQ_map, StateT.run_map,
    QueryImpl.simulateQ_compose (so' := (limbEncoding Wallet.Instance.ptLimbs
      Wallet.Refine.Dig).encodeImpl),
    RandomOracleEncoding.simulateQ_romImpl_simulateQ_encodeImpl,
    ← QueryImpl.simulateQ_compose (so' := (limbEncoding Wallet.Instance.ptLimbs
      Wallet.Refine.Dig).singleImpl)]
  rw [HasQuery.instOfMonadLift_query, simulateQ_map, OracleComp.liftM_eq_liftM_liftM,
    OracleQuery.liftM_add_right_query, simulateQ_spec_query]
  simp only [QueryImpl.apply_compose, OracleComp.liftTypedImpl, simulateQ_HasQuery_query,
    RandomOracleEncoding.singleImpl, QueryImpl.add_apply_inr, StateT.run_map, Functor.map_map]
  rw [RandomOracleEncoding.singleHashImpl_inl_run, Functor.map_map]
  simp only [limbEncoding, RandomOracleEncoding.ofSplit, Equiv.prodPUnit_symm_apply]

/-- **Raw `AgreeUntilBad` for the wire sign-abort hop.**  The executable abort signer's fused
handler `stdDetImpl` and the wire-wrapped model signer's fused handler `wireImpl` agree until the
recomputed abort `wireBad`, for an honest key `pk = k • g`, `sk = k`.  Ambient queries use the same
passthrough handler; on a sign query the two signers share the fresh nonce random-oracle answer, and
off the abort their outputs coincide (`offabort_output`), while every abort outcome is `wireBad` on
both sides. -/
theorem stdDet_agreeUntilBad_wire (k : ZMod Wallet.Cheetah.Curve.n) (pk : Pt)
    (hpk : pkEnc.read pk = k • Wallet.Instance.g) :
    QueryImpl.AgreeUntilBad (stdDetImpl pk k) (wireImpl pk k) (wireBad k) := by
  classical
  intro t s hs Q
  obtain ⟨c, log⟩ := s
  rcases t with u | m'
  · -- ambient query: the two fused handlers coincide (same passthrough + shared oracle)
    simp only [stdDetImpl, wireImpl, Wallet.Refine.NonceShared.fuse_inl_run]
  -- the bad-output predicate on the freshly logged signature
  set bad : Nat × Nat → Prop := fun sig =>
    sig.1 = 0 ∨ sig.2 = 0 ∨ sig.2 = (sig.1 * k.val) % Wallet.Cheetah.Curve.n with hbdef
  -- off a non-bad prefix log, the post-state is bad iff the new signature is bad
  have hbad : ∀ (cache : (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache) (sig : Nat × Nat),
      (¬ wireBad k (cache, log ++ [⟨m', sig⟩])) = (¬ bad sig) := by
    intro cache sig
    refine congrArg Not (propext ⟨?_, ?_⟩)
    · rintro ⟨e, he, hce⟩
      rw [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact absurd ⟨e, he, hce⟩ hs
      · exact hce
    · intro h
      exact ⟨⟨m', sig⟩, by rw [List.mem_append, List.mem_singleton]; exact Or.inr rfl, h⟩
  -- unfold the fused sign steps, the two signers, push the logging map / bad-rewrite into events
  simp only [stdDetImpl, wireImpl, Wallet.Refine.NonceShared.fuse_inr_run, cheetahStdDet,
    cheetahWire, SignatureAlg.Wire.scheme, hpk, sigEnc, deployedDetI,
    Wallet.Refine.NonceShared.deployedDet, cheetahStdDetSign, prEvent_map, hbad]
  -- reduce the model (wire) signer: `sigEncode` after the deployed deterministic signer
  rw [simulateQ_map, StateT.run_map, prEvent_map]
  -- expose the shared nonce query in both runs
  conv_lhs => rw [simulateQ_bind, StateT.run_bind, simulateQ_HasQuery_query,
    OracleSpec.romImpl_apply_inr]
  conv_rhs => rw [simulateQ_bind, StateT.run_bind, simulateQ_HasQuery_query,
    OracleSpec.romImpl_apply_inr]
  -- the model side's nonce query reads the encoded public key; align it with `k • g`
  -- (dependent position: abstract the encoded key, then substitute `hpk`)
  generalize hP : pkEnc.read pk = P at hpk ⊢
  subst hpk
  -- split on the shared fresh nonce answer
  apply prEvent_bind_congr (m := ProbComp)
    (((List (Fin p) →ₒ Wallet.Refine.Dig).randomOracle
      (nonceLimbs Wallet.Instance.ptLimbs (k • Wallet.Instance.g) (msgOf m')
        (Wallet.Followup.deployedSkLimbs k))).run c)
  rintro ⟨d1, c'⟩
  by_cases h0 : Schnorr.truncGOrder (List.ofFn fun i => (d1 i).val) = 0
  · -- nonce = 0: both signers reach `bad`, so both sides have zero non-bad mass
    have henc0 : Wallet.Refine.encode d1 = 0 :=
      (ZMod.val_eq_zero _).1 ((encode_val d1).trans h0)
    simp only [h0, if_true, simulateQ_pure, StateT.run_pure, prEvent_pure]
    rw [if_neg (fun h => h.2 (Or.inl rfl)), Wallet.Tx.Auth.model_chal_run, prEvent_map, eq_comm]
    refine prEvent_eq_zero_of_forall_mem_support _ _ (fun z _ h => h.2 (Or.inr (Or.inr ?_)))
    simp only [sigEncode, henc0, zero_add, ZMod.val_mul]
  · -- nonce ≠ 0: shared challenge query; outputs match off the abort
    simp only [h0, if_false]
    rw [simulateQ_bind, StateT.run_bind, simulateQ_HasQuery_query, OracleSpec.romImpl_apply_inr,
      Wallet.Tx.Auth.model_chal_run]
    conv_rhs => rw [prEvent_map, ← bind_pure
      (((List (Fin p) →ₒ Wallet.Refine.Dig).randomOracle
        (limbs Wallet.Instance.ptLimbs ((k • Wallet.Instance.g, msgOf m'),
          Wallet.Refine.encode d1 • Wallet.Instance.g))).run c')]
    refine prEvent_bind_congr (m := ProbComp) _ _ _ _ _ ?_
    rintro ⟨d2, c''⟩
    -- the off-abort / abort output match: `E` of the executable output equals `E` of the wire output
    by_cases hc : Schnorr.truncGOrder (List.ofFn fun i => (d2 i).val) = 0
    · -- challenge = 0: both outputs bad (`sigEncode`'s first coordinate is 0)
      have hw1 : (sigEncode (Wallet.Refine.encode d2,
          Wallet.Refine.encode d1 + Wallet.Refine.encode d2 * k)).1 = 0 := by
        simp only [sigEncode]
        exact (encode_val d2).trans hc
      simp only [hc, if_true, simulateQ_pure, StateT.run_pure, prEvent_pure, Function.comp]
      rw [if_neg (fun h => h.2 (Or.inl rfl)), if_neg (fun h => h.2 (Or.inl hw1))]
    · by_cases hs0 : (Schnorr.truncGOrder (List.ofFn fun i => (d1 i).val) +
          Schnorr.truncGOrder (List.ofFn fun i => (d2 i).val) * k.val) % Wallet.Cheetah.Curve.n = 0
      · -- `s = 0`: both outputs bad (`sigEncode`'s second coordinate is 0)
        have hw2 : (sigEncode (Wallet.Refine.encode d2,
            Wallet.Refine.encode d1 + Wallet.Refine.encode d2 * k)).2 = 0 := by
          simp only [sigEncode, ← s_tie k d1 d2, hs0]
        simp only [hc, if_false, hs0, if_true, simulateQ_pure, StateT.run_pure, prEvent_pure,
          Function.comp]
        rw [if_neg (fun h => h.2 (Or.inl rfl)), if_neg (fun h => h.2 (Or.inr (Or.inl hw2)))]
      · -- off abort: the two outputs coincide (`offabort_output`)
        simp only [hc, if_false, hs0, if_false, simulateQ_pure, StateT.run_pure, prEvent_pure,
          Function.comp, offabort_output]

end Wallet.Tx.Auth
