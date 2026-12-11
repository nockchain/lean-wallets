import Wallet.Refine.MaxRatio

/-!
# The deployed deterministic nonce on the shared oracle (nonce reduction step 2)

Worlds (single user, random oracle on limb lists, digests `Dig`):
* **W0** `deployedDet`: the deployed signer; its nonce digest is the answer of the **shared**
  limb oracle at `nonceLimbs pk m (skLimbs sk) = xy pk ++ m ++ sk`;
* **W1** `freshNonce = withNonce (encode <$> $ᵗ Dig)`: a fresh uniform digest per signing query.

Main statement, `det_le_fresh_or_bad`: for an adversary whose signing messages are pairwise
distinct along every path (`SignDistinct`, an `IsQueryBound` with the list of signed messages as
budget), every event `E` of the transcript has `Pr[E | W0] ≤ Pr[E ∨ BAD | W1]`, where `BAD` holds
when the final limb cache of W1 answers `nonceLimbs pk m (skLimbs sk)` for the true key and some
`m`. (In W1 the signer queries only challenge points, 29 limbs, and verification likewise, so
only the adversary can create such an entry; this remark is prose, not a theorem.)

Route:
* `fuse`, `run_simulateQ_fuse`: the logged signing layer followed by the random oracle model is
  one stateful handler on (cache, log); `experiment_eq` writes the experiment as key generation
  followed by the fused run of `postMain` (adversary, then verification as its own queries).
* `H1m`: W1 with a **private** nonce table (one digest per message, reused on a repeat).
  `dominated`: W1-with-table dominates W0 until `BAD` through `merge` (read the private table
  into the adversary's table at the nonce points), `QueryImpl.DominatedUntilBad`; the signer's
  challenge queries never hit a nonce point (`enc_run_merge`, from `nonceLimbs_ne_limbs`).
* `H1m_proj`: with distinct messages the private table is never read, so W1-with-table is W1.
* `run_H0_le` (per key) and `det_le_fresh_or_bad` (whole experiment).

## VCVio aae1c9cb lemmas used

* `QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad`, `.prEvent_simulateQ_run_le_map_or_bad`
  (SimSemantics/StateT/UntilBad.lean:346, :167); `QueryImpl.PreservesInv`,
  `OracleComp.simulateQ_run_preservesInv` (StateT/PreservesInv.lean:132).
* `OracleComp.map_run_simulateQ_eq_of_query_map_eq` (StateT/StateProjection.lean:58).
* `RandomOracleEncoding.simulateQ_romImpl_simulateQ_encodeImpl`, `.singleHashImpl_inl_run`
  (QueryTracking/RandomOracle/Encoded.lean:206, :185); `randomOracle.run_eq` (RandomOracle/Basic).
* `IsQueryBound`, `isQueryBound_query_bind_iff`, `isQueryBound_map_iff` (QueryBound/Basic.lean).
* `unforgeableTranscriptExperiment_def`, `runWithSigningOracle_def`, `QueryImpl.withLogging_apply`,
  `prEvent_bind_mono_of_forall_le`, `prEvent_map`, `simulateQ_HasQuery_query`,
  `unifFwdImpl.snd_eq_of_mem_support_run`, `MaxRatio.run_query_bind` (ours).
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.NonceShared

open Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio Wallet.Refine.Nonce

/-! ## Fusing the logged signing layer with a stateful handler -/

section fuse

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {M S σ : Type}

/-- One handler for the adversary's queries that threads the state of the ambient handler `so`
and the signing log of `impl`. -/
def fuse (impl : QueryImpl ((unifSpec + hs) + (M →ₒ S))
      (WriterT (QueryLog (M →ₒ S)) (OracleComp (unifSpec + hs))))
    (so : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) :
    QueryImpl ((unifSpec + hs) + (M →ₒ S)) (StateT (σ × QueryLog (M →ₒ S)) ProbComp) :=
  fun t => StateT.mk fun st =>
    (fun z => (z.1.1, (z.2, st.2 ++ z.1.2))) <$> (simulateQ so (impl t).run).run st.1

/-- **Fusion**: running the logged signing layer and then the ambient handler is running the
fused handler. -/
theorem run_simulateQ_fuse
    (impl : QueryImpl ((unifSpec + hs) + (M →ₒ S))
      (WriterT (QueryLog (M →ₒ S)) (OracleComp (unifSpec + hs))))
    (so : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) {α : Type}
    (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) (st : σ × QueryLog (M →ₒ S)) :
    (simulateQ (fuse impl so) oa).run st =
      (fun z => (z.1.1, (z.2, st.2 ++ z.1.2))) <$> (simulateQ so (simulateQ impl oa).run).run st.1 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    rw [run_query_bind (hs := hs)]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, fuse, StateT.run_mk,
      bind_map_left, map_bind, ih, Functor.map_map]
    refine bind_congr fun z => ?_
    congr 1
    funext w
    simp [List.append_assoc]

end fuse

/-! ## Routing the nonce points -/

section route

variable {G L : Type} (ptLimbs : G → List L) (pk : G) (skL : Fin 8 → L)

theorem nonceLimbs_msg_inj {m m' : Msg L}
    (h : nonceLimbs ptLimbs pk m skL = nonceLimbs ptLimbs pk m' skL) : m = m' := by
  simp only [nonceLimbs] at h
  obtain ⟨h1, -⟩ := List.append_inj h (by simp)
  exact List.ofFn_injective (List.append_cancel_left h1)

open Classical in
/-- Decoding of the nonce points of the key `(pk, skL)`. -/
noncomputable def nonceRoute (y : List L) : Option (Msg L) :=
  if h : ∃ m, nonceLimbs ptLimbs pk m skL = y then some h.choose else none

theorem eq_of_nonceRoute_eq_some {y : List L} {m : Msg L}
    (h : nonceRoute ptLimbs pk skL y = some m) : nonceLimbs ptLimbs pk m skL = y := by
  unfold nonceRoute at h
  split_ifs at h with hy
  · cases h; exact hy.choose_spec

theorem nonceRoute_nonce (m : Msg L) :
    nonceRoute ptLimbs pk skL (nonceLimbs ptLimbs pk m skL) = some m := by
  unfold nonceRoute
  split_ifs with hex
  · exact congrArg some (nonceLimbs_msg_inj ptLimbs pk skL hex.choose_spec)
  · exact absurd ⟨m, rfl⟩ hex

theorem nonceRoute_eq_none {y : List L} (h : ∀ m, nonceLimbs ptLimbs pk m skL ≠ y) :
    nonceRoute ptLimbs pk skL y = none := by
  unfold nonceRoute
  split_ifs with hex
  · exact absurd hex.choose_spec (h _)
  · rfl

variable {Dig : Type}

/-- The deployed signer's table read off a table of the adversary's queries `c` and a private
table `priv` of nonce digests per message: nonce points are answered by `priv`, if set. -/
noncomputable def merge (c : (List L →ₒ Dig).QueryCache) (priv : Msg L → Option Dig) :
    (List L →ₒ Dig).QueryCache :=
  QueryCache.ofFn fun y => ((nonceRoute ptLimbs pk skL y).bind priv).or (c y)

theorem merge_empty (c : (List L →ₒ Dig).QueryCache) : merge ptLimbs pk skL c (fun _ => none) = c := by
  ext y; simp [merge]

theorem merge_apply_of_route {c : (List L →ₒ Dig).QueryCache} {priv : Msg L → Option Dig}
    {y : List L} (hy : nonceRoute ptLimbs pk skL y = none) : merge ptLimbs pk skL c priv y = c y := by
  simp [merge, hy]

theorem merge_apply_nonce (c : (List L →ₒ Dig).QueryCache) (priv : Msg L → Option Dig)
    (m : Msg L) : merge ptLimbs pk skL c priv (nonceLimbs ptLimbs pk m skL) =
      (priv m).or (c (nonceLimbs ptLimbs pk m skL)) := by
  simp [merge, nonceRoute_nonce]

variable [DecidableEq L]

theorem merge_cacheQuery_of_route (c : (List L →ₒ Dig).QueryCache) (priv : Msg L → Option Dig)
    {x : List L} (hx : nonceRoute ptLimbs pk skL x = none) (u : Dig) :
    (merge ptLimbs pk skL c priv).cacheQuery x u = merge ptLimbs pk skL (c.cacheQuery x u) priv := by
  ext y
  by_cases hyx : y = x
  · subst hyx; simp [merge, hx]
  · rw [QueryCache.cacheQuery_of_ne _ _ hyx]
    simp only [merge, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ hyx]

theorem merge_cacheQuery_nonce (c : (List L →ₒ Dig).QueryCache)
    (priv : Msg L → Option Dig) (m : Msg L) (d : Dig) :
    (merge ptLimbs pk skL c priv).cacheQuery (nonceLimbs ptLimbs pk m skL) d =
      merge ptLimbs pk skL c (Function.update priv m (some d)) := by
  ext y
  by_cases hy : y = nonceLimbs ptLimbs pk m skL
  · subst hy; simp [merge, nonceRoute_nonce]
  · rw [QueryCache.cacheQuery_of_ne _ _ hy]
    simp only [merge, QueryCache.ofFn_apply]
    rcases hr : nonceRoute ptLimbs pk skL y with _ | m'
    · rfl
    · have hm' : m' ≠ m := by
        rintro rfl; exact hy (eq_of_nonceRoute_eq_some ptLimbs pk skL hr).symm
      simp [Function.update_of_ne hm']

variable [SampleableType Dig]

/-- A random-oracle query off the nonce points commutes with reading the private table in. -/
theorem randomOracle_run_merge (c : (List L →ₒ Dig).QueryCache) (priv : Msg L → Option Dig)
    {x : List L} (hx : nonceRoute ptLimbs pk skL x = none) :
    ((List L →ₒ Dig).randomOracle x).run (merge ptLimbs pk skL c priv) =
      Prod.map id (merge ptLimbs pk skL · priv) <$> ((List L →ₒ Dig).randomOracle x).run c := by
  rw [randomOracle.run_eq, randomOracle.run_eq, merge_apply_of_route ptLimbs pk skL hx]
  rcases c x with _ | u
  · rw [map_bind]
    refine bind_congr fun u => ?_
    simp [merge_cacheQuery_of_route ptLimbs pk skL c priv hx]
  · simp

end route


/-! ## Cache steps of the random oracle model -/

section romsteps

variable {L : Type} [DecidableEq L] {Dig : Type} [SampleableType Dig]

/-- A step of the random oracle model keeps every cached entry. -/
theorem romImpl_preservesInv (x : List L) :
    QueryImpl.PreservesInv (List L →ₒ Dig).romImpl (fun c => (c x).isSome) := by
  rintro (n | y) c hc z hz
  · rw [unifFwdImpl.snd_eq_of_mem_support_run n c hz]; exact hc
  · change z ∈ support (((List L →ₒ Dig).randomOracle y).run c) at hz
    rw [randomOracle.run_eq] at hz
    rcases hcy : c y with _ | u <;> rw [hcy] at hz
    · simp only [support_bind, support_uniformSample, Set.mem_univ, support_pure,
        Set.iUnion_true, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, rfl⟩ := hz
      exact (QueryCache.isSome_cacheQuery_apply_iff _ _).2 (Or.inr hc)
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hc

theorem romImpl_run_keeps (x : List L) {α : Type} (oa : OracleComp (unifSpec + (List L →ₒ Dig)) α)
    (c : (List L →ₒ Dig).QueryCache) (hc : (c x).isSome) :
    ∀ z ∈ support ((simulateQ (List L →ₒ Dig).romImpl oa).run c), (z.2 x).isSome :=
  OracleComp.simulateQ_run_preservesInv _ _ (romImpl_preservesInv x) oa c hc

/-- After a random-oracle query at `x`, the cache answers `x`. -/
theorem randomOracle_run_caches (x : List L) (c : (List L →ₒ Dig).QueryCache) :
    ∀ z ∈ support (((List L →ₒ Dig).randomOracle x).run c), (z.2 x).isSome := by
  intro z hz
  rw [randomOracle.run_eq] at hz
  rcases hcx : c x with _ | u <;> rw [hcx] at hz
  · simp only [support_bind, support_uniformSample, Set.mem_univ, support_pure,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_singleton_iff] at hz
    obtain ⟨u, rfl⟩ := hz
    simp
  · simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp [hcx]

end romsteps

/-! ## Distinct signing messages -/

section distinct

/-- A signing query is allowed when its message was not signed before. -/
def signFresh {ι M : Type} : (ℕ ⊕ ι) ⊕ M → List M → Prop
  | .inl _, _ => True
  | .inr m, l => m ∉ l

/-- A signing query records its message. -/
def signCons {ι M : Type} : (ℕ ⊕ ι) ⊕ M → List M → List M
  | .inl _, l => l
  | .inr m, l => m :: l

variable {ι : Type} {hs : OracleSpec ι} {M S : Type}

/-- **Distinct signing messages**: along every path, the adversary never asks for a signature on
a message it already had signed. -/
def SignDistinct {α : Type} (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) : Prop :=
  IsQueryBound oa ([] : List M) signFresh signCons

/-- Ambient queries of the scheme as ambient queries of the adversary. -/
def liftAmb : QueryImpl (unifSpec + hs) (OracleComp ((unifSpec + hs) + (M →ₒ S))) :=
  fun t => liftM (((unifSpec + hs) + (M →ₒ S)).query (.inl t))

theorem isQueryBound_liftAmb {α : Type} (v : OracleComp (unifSpec + hs) α) (l : List M) :
    IsQueryBound (simulateQ (liftAmb (M := M) (S := S)) v) l signFresh signCons := by
  induction v using OracleComp.inductionOn generalizing l with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, liftAmb, isQueryBound_query_bind_iff]
    exact ⟨trivial, fun u => ih u l⟩

theorem isQueryBound_bind_of_forall {α β : Type} {oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α}
    {f : α → OracleComp ((unifSpec + hs) + (M →ₒ S)) β} {l : List M}
    (h : IsQueryBound oa l signFresh signCons)
    (hf : ∀ x l', IsQueryBound (f x) l' signFresh signCons) :
    IsQueryBound (oa >>= f) l signFresh signCons := by
  induction oa using OracleComp.inductionOn generalizing l with
  | pure a => simpa using hf a l
  | query_bind t k ih =>
    rw [bind_assoc, isQueryBound_query_bind_iff]
    rw [isQueryBound_query_bind_iff] at h
    exact ⟨h.1, fun u => ih u (h.2 u)⟩

end distinct


/-! ## Unfolding the fused handler of a signature scheme -/

section fuseAlg

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {M PK SK S σ : Type} (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
  (so : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) (pk : PK) (sk : SK)

theorem fuse_inl_run (u : (unifSpec + hs).Domain) (st : σ × QueryLog (M →ₒ S)) :
    (fuse ((unifSpec + hs).passthrough + alg.signingOracle pk sk) so (.inl u)).run st =
      (fun z => (z.1, (z.2, st.2))) <$> (so u).run st.1 := by
  simp [fuse, QueryImpl.passthrough_add]

theorem fuse_inr_run (m : M) (st : σ × QueryLog (M →ₒ S)) :
    (fuse ((unifSpec + hs).passthrough + alg.signingOracle pk sk) so (.inr m)).run st =
      (fun z => (z.1, (z.2, st.2 ++ [⟨m, z.1⟩]))) <$> (simulateQ so (alg.sign pk sk m)).run st.1 := by
  simp [fuse, signingOracle, QueryImpl.withLogging_apply, WriterT.run_bind', WriterT.run_monadLift',
    WriterT.run_tell, WriterT.run_pure', simulateQ_bind, simulateQ_map, StateT.run_bind,
    StateT.run_map, map_bind, Functor.map_map]

/-- The adversary followed by the scheme's verification of its forgery, as its own queries. -/
def postMain (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) :
    OracleComp ((unifSpec + hs) + (M →ₒ S)) ((M × S) × Bool) :=
  main pk >>= fun out =>
    (fun v => (out, v)) <$> simulateQ (liftAmb (M := M) (S := S)) (alg.verify pk out.1 out.2)

theorem run_simulateQ_liftAmb
    (so' : QueryImpl (M →ₒ S) (WriterT (QueryLog (M →ₒ S)) (OracleComp (unifSpec + hs))))
    {β : Type} (P : OracleComp (unifSpec + hs) β) :
    (simulateQ ((unifSpec + hs).passthrough + so') (simulateQ (liftAmb (M := M) (S := S)) P)).run =
      (·, ([] : QueryLog (M →ₒ S))) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', ih, liftAmb]
    simp [QueryImpl.passthrough_add]

theorem runWithSigningOracle_postMain (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) :
    alg.runWithSigningOracle pk sk (postMain alg pk main) =
      alg.runWithSigningOracle pk sk (main pk) >>= fun r =>
        (fun v => ((r.1, v), r.2)) <$> alg.verify pk r.1.1 r.1.2 := by
  simp only [runWithSigningOracle_def, postMain, simulateQ_bind, WriterT.run_bind', simulateQ_map,
    WriterT.run_map]
  refine bind_congr fun r => ?_
  rw [run_simulateQ_liftAmb]
  simp [List.append_nil]

/-- **The experiment through the fused handler**: key generation, then the fused run of the
adversary followed by verification, from the cache key generation left and the empty log. -/
theorem experiment_eq (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S))
    (c₀ : hs.QueryCache) :
    (simulateQ hs.romImpl (unforgeableTranscriptExperiment (sigAlg := alg) ⟨main⟩)).run c₀ =
      (simulateQ hs.romImpl alg.keygen).run c₀ >>= fun k =>
        (fun z => ((⟨k.1.1, k.1.2, z.2.2, z.1.1.1, z.1.1.2, z.1.2⟩ :
            UnforgeableTranscript M PK SK S), z.2.1)) <$>
          (simulateQ (fuse ((unifSpec + hs).passthrough + alg.signingOracle k.1.1 k.1.2)
            hs.romImpl) (postMain alg k.1.1 main)).run (k.2, []) := by
  rw [unforgeableTranscriptExperiment_def]
  simp only [simulateQ_bind, StateT.run_bind]
  refine bind_congr fun k => ?_
  rw [run_simulateQ_fuse, ← runWithSigningOracle_def, runWithSigningOracle_postMain]
  simp [simulateQ_bind, simulateQ_map, simulateQ_pure, StateT.run_bind, StateT.run_map, map_bind,
    Functor.map_map, bind_map_left]

end fuseAlg

/-! ## The three worlds -/

section worlds

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)
  (skLimbs : F → Fin 8 → L)

/-- **W0, the deployed deterministic signer**: the nonce digest is the answer of the shared limb
oracle at `nonceLimbs pk m sk = xy pk ++ m ++ sk`, then it signs as `deployedLimb` at nonce
`trunc` of that digest. Keys and verification are those of `deployedLimb`. -/
noncomputable def deployedDet :
    SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F (F × F) where
  keygen := (deployedLimb F G g encode ptLimbs).keygen
  sign pk sk m :=
    (query (spec := unifSpec + (List L →ₒ Dig)) (.inr (nonceLimbs ptLimbs pk m (skLimbs sk))) :
      OracleComp _ Dig) >>= fun d => limbBody F G g encode ptLimbs pk sk m (encode d)
  verify := (deployedLimb F G g encode ptLimbs).verify

/-- **W1**: a fresh uniform digest per signing query (`MaxRatio.withNonce`). -/
noncomputable abbrev freshNonce :
    SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F (F × F) :=
  withNonce F G g encode ptLimbs (encode <$> ($ᵗ Dig))

/-- The state of the fused runs: the limb-oracle cache and the signing log. -/
abbrev St (F L Dig : Type) := (List L →ₒ Dig).QueryCache × QueryLog (Msg L →ₒ (F × F))

/-- One logged signing step at nonce `r`, in the random oracle model. -/
noncomputable def signAt (pk : G) (sk : F) (m : Msg L) (r : F) (st : St F L Dig) :
    ProbComp ((F × F) × St F L Dig) :=
  (fun z => (z.1, (z.2, st.2 ++ [⟨m, z.1⟩]))) <$>
    (simulateQ (List L →ₒ Dig).romImpl (limbBody F G g encode ptLimbs pk sk m r)).run st.1

/-- The fused handler of W0. -/
noncomputable abbrev H0 (pk : G) (sk : F) :=
  fuse ((unifSpec + (List L →ₒ Dig)).passthrough +
    (deployedDet F G g encode ptLimbs skLimbs).signingOracle pk sk) (List L →ₒ Dig).romImpl

/-- The fused handler of W1. -/
noncomputable abbrev H1 (pk : G) (sk : F) :=
  fuse ((unifSpec + (List L →ₒ Dig)).passthrough +
    (freshNonce F G g encode ptLimbs).signingOracle pk sk) (List L →ₒ Dig).romImpl

theorem H0_inr (pk : G) (sk : F) (m : Msg L) (st : St F L Dig) :
    (H0 F G g encode ptLimbs skLimbs pk sk (.inr m)).run st =
      ((List L →ₒ Dig).randomOracle (nonceLimbs ptLimbs pk m (skLimbs sk))).run st.1 >>= fun z =>
        signAt F G g encode ptLimbs pk sk m (encode z.1) (z.2, st.2) := by
  rw [fuse_inr_run]
  simp [deployedDet, signAt, simulateQ_bind, StateT.run_bind, map_bind]

theorem H1_inr (pk : G) (sk : F) (m : Msg L) (st : St F L Dig) :
    (H1 F G g encode ptLimbs pk sk (.inr m)).run st =
      ($ᵗ Dig) >>= fun d => signAt F G g encode ptLimbs pk sk m (encode d) st := by
  rw [fuse_inr_run]
  simp [withNonce, signAt, simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run, map_bind,
    bind_map_left]

/-- **W1 with a private nonce table**: like W1, but the nonce digest of a message is drawn once
and kept in a private table `priv`; a repeated message reuses it. -/
noncomputable def H1m (pk : G) (sk : F) :
    QueryImpl ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F)))
      (StateT (St F L Dig × (Msg L → Option Dig)) ProbComp)
  | .inl u => StateT.mk fun s =>
      (fun z => (z.1, (z.2, s.2))) <$> (H1 F G g encode ptLimbs pk sk (.inl u)).run s.1
  | .inr m => StateT.mk fun s => match s.2 m with
      | some d => (fun z => (z.1, (z.2, s.2))) <$> signAt F G g encode ptLimbs pk sk m (encode d) s.1
      | none => ($ᵗ Dig) >>= fun d => (fun z => (z.1, (z.2, Function.update s.2 m (some d)))) <$>
          signAt F G g encode ptLimbs pk sk m (encode d) s.1

/-- **Distinct messages make the private table invisible**: from a private table whose messages
were all signed before, a run with distinct signing messages is the run of W1. -/
theorem H1m_proj (pk : G) (sk : F) {α : Type}
    (oa : OracleComp ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))) α) (vis : List (Msg L))
    (hoa : IsQueryBound oa vis signFresh signCons) (s : St F L Dig × (Msg L → Option Dig))
    (hs : ∀ m, s.2 m ≠ none → m ∈ vis) :
    Prod.map id Prod.fst <$> (simulateQ (H1m F G g encode ptLimbs pk sk) oa).run s =
      (simulateQ (H1 F G g encode ptLimbs pk sk) oa).run s.1 := by
  induction oa using OracleComp.inductionOn generalizing vis s with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBound_query_bind_iff] at hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with u | m
    · simp only [H1m, StateT.run_mk, bind_map_left]
      exact bind_congr fun z => ih z.1 vis (hoa.2 z.1) (z.2, s.2) hs
    · have hm : s.2 m = none := by
        by_contra h; exact hoa.1 (hs m h)
      simp only [H1m, StateT.run_mk, hm, H1_inr, bind_assoc, bind_map_left]
      refine bind_congr fun d => bind_congr fun z => ?_
      refine ih z.1 (m :: vis) (hoa.2 z.1) (z.2, Function.update s.2 m (some d)) fun m' hm' => ?_
      by_cases h : m' = m
      · exact h ▸ List.mem_cons_self
      · simp only [Function.update_of_ne h] at hm'
        exact List.mem_cons_of_mem _ (hs m' hm')

end worlds


/-! ## W0 against W1 with a private nonce table: agreement until `BAD` -/

section shared

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)
  (skLimbs : F → Fin 8 → L)

theorem evalDistEq_of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : mx =ᵈ my :=
  h ▸ EvalDistEq.refl _

theorem romImpl_inl_run (n : ℕ) (c : (List L →ₒ Dig).QueryCache) :
    ((List L →ₒ Dig).romImpl (.inl n)).run c =
      (fun a => (a, c)) <$> (QueryImpl.ofLift unifSpec ProbComp n) := by
  change (unifFwdImpl (List L →ₒ Dig) n).run c = _
  rw [unifFwdImpl, QueryImpl.liftTarget_apply, StateT.run_liftM, bind_pure_comp]

theorem romImpl_run_merge_inl (pk : G) (skL : Fin 8 → L) (n : ℕ)
    (c : (List L →ₒ Dig).QueryCache) (priv : Msg L → Option Dig) :
    ((List L →ₒ Dig).romImpl (.inl n)).run (merge ptLimbs pk skL c priv) =
      Prod.map id (merge ptLimbs pk skL · priv) <$> ((List L →ₒ Dig).romImpl (.inl n)).run c := by
  rw [romImpl_inl_run, romImpl_inl_run, Functor.map_map]
  rfl

/-- **The signer's challenge queries never hit a nonce point**, so a run of the limb encoding of a
typed computation commutes with reading in the private table. -/
theorem enc_run_merge (hlen : ∀ x, (ptLimbs x).length = 12) (pk : G) (skL : Fin 8 → L) {α : Type}
    (oa : OracleComp (unifSpec + (Pt G L →ₒ Dig)) α) (c : (List L →ₒ Dig).QueryCache)
    (priv : Msg L → Option Dig) :
    (simulateQ (List L →ₒ Dig).romImpl
        (simulateQ ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl) oa)).run
          (merge ptLimbs pk skL c priv) =
      Prod.map id (merge ptLimbs pk skL · priv) <$> (simulateQ (List L →ₒ Dig).romImpl
        (simulateQ ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl) oa)).run c := by
  rw [QueryImpl.simulateQ_compose (so' := (limbEncoding ptLimbs Dig).encodeImpl),
    RandomOracleEncoding.simulateQ_romImpl_simulateQ_encodeImpl,
    ← QueryImpl.simulateQ_compose (so' := (limbEncoding ptLimbs Dig).singleImpl)]
  refine (OracleComp.map_run_simulateQ_eq_of_query_map_eq (m := ProbComp)
    ((limbEncoding ptLimbs Dig).singleImpl ∘ₛ liftTypedImpl)
    ((limbEncoding ptLimbs Dig).singleImpl ∘ₛ liftTypedImpl)
    (merge ptLimbs pk skL · priv) (fun t c => ?_) oa c).symm
  rcases t with n | q
  · change Prod.map id _ <$> ((List L →ₒ Dig).romImpl (.inl n)).run c =
      ((List L →ₒ Dig).romImpl (.inl n)).run _
    rw [romImpl_run_merge_inl]
  · simp only [QueryImpl.apply_compose, liftTypedImpl, simulateQ_HasQuery_query]
    change Prod.map id _ <$> ((limbEncoding ptLimbs Dig).singleHashImpl (.inl q)).run c =
      ((limbEncoding ptLimbs Dig).singleHashImpl (.inl q)).run _
    rw [RandomOracleEncoding.singleHashImpl_inl_run, RandomOracleEncoding.singleHashImpl_inl_run]
    change _ = _ <$> ((List L →ₒ Dig).randomOracle (limbs ptLimbs q)).run _
    rw [randomOracle_run_merge ptLimbs pk skL c priv
      (nonceRoute_eq_none ptLimbs pk skL fun m => nonceLimbs_ne_limbs ptLimbs hlen pk m skL q)]
    simp [Functor.map_map]
    rfl

theorem signAt_merge (hlen : ∀ x, (ptLimbs x).length = 12) (pk : G) (sk : F) (m : Msg L) (r : F)
    (skL : Fin 8 → L) (c : (List L →ₒ Dig).QueryCache) (priv : Msg L → Option Dig)
    (log : QueryLog (Msg L →ₒ (F × F))) :
    signAt F G g encode ptLimbs pk sk m r (merge ptLimbs pk skL c priv, log) =
      (fun z => (z.1, (merge ptLimbs pk skL z.2.1 priv, z.2.2))) <$>
        signAt F G g encode ptLimbs pk sk m r (c, log) := by
  simp only [signAt, limbBody]
  rw [enc_run_merge G ptLimbs hlen pk skL _ c priv]
  simp [Functor.map_map]

/-- `BAD` on the state of the run with a private table: the adversary's table answers a nonce
point of the true key. -/
def badSt (pk : G) (skL : Fin 8 → L) (s : St F L Dig × (Msg L → Option Dig)) : Prop :=
  ∃ m, (s.1.1 (nonceLimbs ptLimbs pk m skL)).isSome

theorem H1m_preservesBad (pk : G) (sk : F) :
    QueryImpl.PreservesInv (H1m F G g encode ptLimbs pk sk) (badSt F G ptLimbs pk (skLimbs sk)) := by
  rintro t ⟨⟨c, log⟩, priv⟩ ⟨m', hm'⟩ z hz
  refine ⟨m', ?_⟩
  rcases t with u | m
  · simp only [H1m, StateT.run_mk, fuse_inl_run, Functor.map_map, support_map,
      Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact romImpl_preservesInv _ u c hm' w hw
  · have key : ∀ r, ∀ w ∈ support (signAt F G g encode ptLimbs pk sk m r (c, log)),
        (w.2.1 (nonceLimbs ptLimbs pk m' (skLimbs sk))).isSome := by
      intro r w hw
      simp only [signAt, support_map, Set.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact romImpl_run_keeps _ _ c hm' w' hw'
    simp only [H1m, StateT.run_mk] at hz
    rcases hp : priv m with _ | d <;> simp only [hp] at hz
    · simp only [mem_support_bind_iff, support_map, Set.mem_image] at hz
      obtain ⟨d, -, w, hw, rfl⟩ := hz
      exact key _ w hw
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact key _ w hw

/-- **W1 with a private table dominates W0 until `BAD`**, through reading the private table into
the adversary's table. -/
theorem dominated (hlen : ∀ x, (ptLimbs x).length = 12) (pk : G) (sk : F) :
    QueryImpl.DominatedUntilBad (H1m F G g encode ptLimbs pk sk)
      (H0 F G g encode ptLimbs skLimbs pk sk)
      (fun s => (merge ptLimbs pk (skLimbs sk) s.1.1 s.2, s.1.2)) (fun _ => True)
      (badSt F G ptLimbs pk (skLimbs sk)) := by
  refine QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t s _ hbad => ?_
  obtain ⟨⟨c, log⟩, priv⟩ := s
  rcases t with (n | x) | m
  · refine Or.inl (evalDistEq_of_eq ?_)
    simp only [H1m, StateT.run_mk, fuse_inl_run, Functor.map_map]
    rw [romImpl_run_merge_inl, Functor.map_map]
    rfl
  · by_cases hx : ∃ m', nonceLimbs ptLimbs pk m' (skLimbs sk) = x
    · refine Or.inr fun z hz => ?_
      obtain ⟨m', rfl⟩ := hx
      refine ⟨m', ?_⟩
      simp only [H1m, StateT.run_mk, fuse_inl_run, Functor.map_map, support_map,
        Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact randomOracle_run_caches _ c w hw
    · push Not at hx
      refine Or.inl (evalDistEq_of_eq ?_)
      simp only [H1m, StateT.run_mk, fuse_inl_run, Functor.map_map]
      change _ = _ <$> ((List L →ₒ Dig).randomOracle x).run _
      rw [randomOracle_run_merge ptLimbs pk (skLimbs sk) c priv
        (nonceRoute_eq_none ptLimbs pk (skLimbs sk) hx), Functor.map_map]
      rfl
  · refine Or.inl (evalDistEq_of_eq ?_)
    have hc : c (nonceLimbs ptLimbs pk m (skLimbs sk)) = none := by
      rcases h : c (nonceLimbs ptLimbs pk m (skLimbs sk)) with _ | u
      · rfl
      · exact absurd ⟨m, by simp [h]⟩ hbad
    rw [H0_inr]
    simp only [randomOracle.run_eq, merge_apply_nonce, hc, Option.or_none, H1m, StateT.run_mk]
    rcases hp : priv m with _ | d
    · simp only [bind_assoc, pure_bind, merge_cacheQuery_nonce,
        signAt_merge F G g encode ptLimbs hlen, map_bind, Functor.map_map]
    · simp only [pure_bind, signAt_merge F G g encode ptLimbs hlen, Functor.map_map]

/-- **Per key, W0 is at most W1 or `BAD`** for an adversary run with distinct signing messages,
from any cache. -/
theorem run_H0_le (hlen : ∀ x, (ptLimbs x).length = 12) (pk : G) (sk : F) {α : Type}
    (oa : OracleComp ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))) α)
    (hoa : SignDistinct oa) (c : (List L →ₒ Dig).QueryCache)
    (P : α × QueryLog (Msg L →ₒ (F × F)) → Prop) :
    Pr{let z ← (simulateQ (H0 F G g encode ptLimbs skLimbs pk sk) oa).run (c, [])}[P (z.1, z.2.2)] ≤
      Pr{let z ← (simulateQ (H1 F G g encode ptLimbs pk sk) oa).run (c, [])}[P (z.1, z.2.2) ∨
        ∃ m, (z.2.1 (nonceLimbs ptLimbs pk m (skLimbs sk))).isSome] := by
  have h := (dominated F G g encode ptLimbs skLimbs hlen pk sk).prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (H1m_preservesBad F G g encode ptLimbs skLimbs pk sk) oa
    ((c, []), fun _ => none) trivial fun z => P (z.1, z.2.2)
  simp only [merge_empty] at h
  refine h.trans (le_of_eq ?_)
  rw [← H1m_proj F G g encode ptLimbs pk sk oa [] hoa ((c, []), fun _ => none) (by simp),
    prEvent_map]
  rfl

end shared


/-! ## Step 2 at the level of the experiment -/

section experiment

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)
  (skLimbs : F → Fin 8 → L)

/-- **nonce reduction step 2: the deployed deterministic signer against fresh digests.** For an
adversary whose signing messages are pairwise distinct (`SignDistinct`), every event `E` of the
transcript has
`Pr[E | W0] ≤ Pr[E ∨ BAD | W1]`,
where W0 is `deployedDet` (nonce digest = the shared limb oracle at `xy pk ++ m ++ sk`), W1 is
`freshNonce` (a fresh uniform digest per signing query), and `BAD` holds when the final limb
cache of W1 answers a nonce point `nonceLimbs pk m (skLimbs sk)` of the **true** key for some
message `m`. -/
theorem det_le_fresh_or_bad (hlen : ∀ x, (ptLimbs x).length = 12)
    (adv : UnforgeableAdversary (deployedDet F G g encode ptLimbs skLimbs))
    (hD : ∀ pk, SignDistinct (adv.main pk))
    (E : UnforgeableTranscript (Msg L) G F (F × F) → Prop) :
    Pr{let z ← (simulateQ (List L →ₒ Dig).romImpl (unforgeableTranscriptExperiment adv)).run ∅}[
        E z.1] ≤
      Pr{let z ← (simulateQ (List L →ₒ Dig).romImpl (unforgeableTranscriptExperiment
          (sigAlg := freshNonce F G g encode ptLimbs) ⟨adv.main⟩)).run ∅}[
        E z.1 ∨ ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome] := by
  obtain ⟨main⟩ := adv
  rw [experiment_eq, experiment_eq]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun k => ?_
  rw [prEvent_map, prEvent_map]
  have hk : SignDistinct (postMain (deployedDet F G g encode ptLimbs skLimbs) k.1.1 main) :=
    isQueryBound_bind_of_forall (hD k.1.1) fun out l => by
      rw [isQueryBound_map_iff]; exact isQueryBound_liftAmb _ l
  exact run_H0_le F G g encode ptLimbs skLimbs hlen k.1.1 k.1.2 _ hk k.2
    (fun z => E ⟨k.1.1, k.1.2, z.2, z.1.1.1, z.1.1.2, z.1.2⟩)

end experiment

end Wallet.Refine.NonceShared
