import Wallet.Refine.NonceV2
import Wallet.Refine.NonceShared

/-!
# The v2 deterministic nonce on the shared oracle

As `NonceShared` for v1, with the v2 nonce reading **two** points of the shared limb oracle,
`t₀ :: xy pk ++ m ++ sk` and `t₁ :: xy pk ++ m ++ sk` (`pt2 false m`, `pt2 true m`; `t₀ ≠ t₁`).

* **W0** `deployedDetV2`: the deployed v2 deterministic signer; nonce `encode2 (H(pt2 false m), H(pt2 true m))`.
* **W1** `freshV2 = withNonce (encode2 <$> $ᵗ (Dig × Dig))`: a fresh digest pair per signing query.

`det_le_fresh_or_bad_v2`: for an adversary with pairwise distinct signing messages (`SignDistinct`),
every event `E` of the transcript has `Pr[E | W0] ≤ Pr[E ∨ BAD₂ | W1]`, where `BAD₂` holds when the
final limb cache of W1 answers a v2 nonce point `pt2 b m` of the **true** key for some `b`, `m`.

Route (as v1): `H1m₂` = W1 with a private table of digest pairs per message; `dominated2` = W1-with-table
dominates W0 until `BAD₂` through `merge2` (the private pair read into the adversary's table at the two
nonce points); `H1m₂_proj` = with distinct messages the private table is invisible.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.NonceSharedV2

open Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio Wallet.Refine.Nonce
  Wallet.Refine.NonceShared Wallet.Refine.NonceV2

/-! ## The two nonce points and their routing -/

section route

variable {G L : Type} (ptLimbs : G → List L) (t₀ t₁ : L) (pk : G) (skL : Fin 8 → L)

/-- The `b`-th v2 nonce point of the key `(pk, skL)` at `m` (`false ↦ t₀`, `true ↦ t₁`). -/
def pt2 (b : Bool) (m : Msg L) : List L := nonceLimbsV2 ptLimbs (cond b t₁ t₀) pk m skL

theorem pt2_inj (ht : t₀ ≠ t₁) {b b' : Bool} {m m' : Msg L}
    (h : pt2 ptLimbs t₀ t₁ pk skL b m = pt2 ptLimbs t₀ t₁ pk skL b' m') : b = b' ∧ m = m' := by
  obtain ⟨h1, h2⟩ := List.cons.inj h
  refine ⟨?_, nonceLimbs_msg_inj ptLimbs pk skL h2⟩
  cases b <;> cases b' <;> simp_all [Ne.symm ht]

open Classical in
/-- Decoding of the v2 nonce points of the key. -/
noncomputable def route2 (y : List L) : Option (Bool × Msg L) :=
  if h : ∃ x : Bool × Msg L, pt2 ptLimbs t₀ t₁ pk skL x.1 x.2 = y then some h.choose else none

theorem eq_of_route2_eq_some {y : List L} {x : Bool × Msg L}
    (h : route2 ptLimbs t₀ t₁ pk skL y = some x) : pt2 ptLimbs t₀ t₁ pk skL x.1 x.2 = y := by
  unfold route2 at h
  split_ifs at h with hy
  · cases h; exact hy.choose_spec

theorem route2_pt2 (ht : t₀ ≠ t₁) (b : Bool) (m : Msg L) :
    route2 ptLimbs t₀ t₁ pk skL (pt2 ptLimbs t₀ t₁ pk skL b m) = some (b, m) := by
  unfold route2
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := pt2_inj ptLimbs t₀ t₁ pk skL ht hex.choose_spec
    exact congrArg some (Prod.ext h1 h2)
  · exact absurd ⟨(b, m), rfl⟩ hex

theorem route2_eq_none {y : List L} (h : ∀ b m, pt2 ptLimbs t₀ t₁ pk skL b m ≠ y) :
    route2 ptLimbs t₀ t₁ pk skL y = none := by
  unfold route2
  split_ifs with hex
  · exact absurd hex.choose_spec (h _ _)
  · rfl

variable {Dig : Type}

/-- The deployed v2 signer's table read off the adversary's table `c` and a private table of digest
pairs: the `b`-th nonce point of `m` is answered by the `b`-th digest of `priv m`, if set. -/
noncomputable def merge2 (c : (List L →ₒ Dig).QueryCache) (priv : Msg L → Option (Dig × Dig)) :
    (List L →ₒ Dig).QueryCache :=
  QueryCache.ofFn fun y => ((route2 ptLimbs t₀ t₁ pk skL y).bind fun x =>
    (priv x.2).map fun d => cond x.1 d.2 d.1).or (c y)

theorem merge2_empty (c : (List L →ₒ Dig).QueryCache) :
    merge2 ptLimbs t₀ t₁ pk skL c (fun _ => none) = c := by
  ext y; simp [merge2]

theorem merge2_apply_of_route {c : (List L →ₒ Dig).QueryCache} {priv : Msg L → Option (Dig × Dig)}
    {y : List L} (hy : route2 ptLimbs t₀ t₁ pk skL y = none) :
    merge2 ptLimbs t₀ t₁ pk skL c priv y = c y := by
  simp [merge2, hy]

theorem merge2_apply_pt (ht : t₀ ≠ t₁) (c : (List L →ₒ Dig).QueryCache)
    (priv : Msg L → Option (Dig × Dig)) (b : Bool) (m : Msg L) :
    merge2 ptLimbs t₀ t₁ pk skL c priv (pt2 ptLimbs t₀ t₁ pk skL b m) =
      ((priv m).map fun d => cond b d.2 d.1).or (c (pt2 ptLimbs t₀ t₁ pk skL b m)) := by
  simp [merge2, route2_pt2 ptLimbs t₀ t₁ pk skL ht]

variable [DecidableEq L]

theorem merge2_cacheQuery_of_route (c : (List L →ₒ Dig).QueryCache)
    (priv : Msg L → Option (Dig × Dig)) {x : List L} (hx : route2 ptLimbs t₀ t₁ pk skL x = none)
    (u : Dig) :
    (merge2 ptLimbs t₀ t₁ pk skL c priv).cacheQuery x u =
      merge2 ptLimbs t₀ t₁ pk skL (c.cacheQuery x u) priv := by
  ext y
  by_cases hyx : y = x
  · subst hyx; simp [merge2, hx]
  · rw [QueryCache.cacheQuery_of_ne _ _ hyx]
    simp only [merge2, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ hyx]

/-- Caching both nonce points of `m` is setting the private pair of `m`. -/
theorem merge2_cacheQuery_two (ht : t₀ ≠ t₁) (c : (List L →ₒ Dig).QueryCache)
    (priv : Msg L → Option (Dig × Dig)) (m : Msg L) (u₀ u₁ : Dig) :
    ((merge2 ptLimbs t₀ t₁ pk skL c priv).cacheQuery (pt2 ptLimbs t₀ t₁ pk skL false m) u₀).cacheQuery
        (pt2 ptLimbs t₀ t₁ pk skL true m) u₁ =
      merge2 ptLimbs t₀ t₁ pk skL c (Function.update priv m (some (u₀, u₁))) := by
  have hne : pt2 ptLimbs t₀ t₁ pk skL true m ≠ pt2 ptLimbs t₀ t₁ pk skL false m := fun h =>
    Bool.noConfusion (pt2_inj ptLimbs t₀ t₁ pk skL ht h).1
  ext y
  by_cases h1 : y = pt2 ptLimbs t₀ t₁ pk skL true m
  · subst h1
    simp [merge2, route2_pt2 ptLimbs t₀ t₁ pk skL ht]
  · rw [QueryCache.cacheQuery_of_ne _ _ h1]
    by_cases h0 : y = pt2 ptLimbs t₀ t₁ pk skL false m
    · subst h0
      simp [merge2, route2_pt2 ptLimbs t₀ t₁ pk skL ht]
    · rw [QueryCache.cacheQuery_of_ne _ _ h0]
      simp only [merge2, QueryCache.ofFn_apply]
      rcases hr : route2 ptLimbs t₀ t₁ pk skL y with _ | ⟨b, m'⟩
      · rfl
      · have hm' : m' ≠ m := by
          rintro rfl
          have hy := eq_of_route2_eq_some ptLimbs t₀ t₁ pk skL hr
          cases b
          · exact h0 hy.symm
          · exact h1 hy.symm
        simp [Function.update_of_ne hm']

variable [SampleableType Dig]

/-- A random-oracle query off the nonce points commutes with reading the private table in. -/
theorem randomOracle_run_merge2 (c : (List L →ₒ Dig).QueryCache)
    (priv : Msg L → Option (Dig × Dig)) {x : List L} (hx : route2 ptLimbs t₀ t₁ pk skL x = none) :
    ((List L →ₒ Dig).randomOracle x).run (merge2 ptLimbs t₀ t₁ pk skL c priv) =
      Prod.map id (merge2 ptLimbs t₀ t₁ pk skL · priv) <$> ((List L →ₒ Dig).randomOracle x).run c := by
  rw [randomOracle.run_eq, randomOracle.run_eq, merge2_apply_of_route ptLimbs t₀ t₁ pk skL hx]
  rcases c x with _ | u
  · rw [map_bind]
    refine bind_congr fun u => ?_
    simp [merge2_cacheQuery_of_route ptLimbs t₀ t₁ pk skL c priv hx]
  · simp

end route

/-! ## The worlds -/

section worlds

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) (encode2 : Dig × Dig → F) {L : Type} [DecidableEq L]
  (ptLimbs : G → List L) (skLimbs : F → Fin 8 → L) (t₀ t₁ : L)

/-- **W0 of v2, the deployed v2 deterministic signer**: the nonce is `encode2` of the answers of the
shared limb oracle at the two v2 nonce points, then it signs as `deployedLimb` at that nonce. Keys
and verification are those of `deployedLimb`. -/
noncomputable def deployedDetV2 :
    SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F (F × F) where
  keygen := (deployedLimb F G g encode ptLimbs).keygen
  sign pk sk m :=
    (query (spec := unifSpec + (List L →ₒ Dig)) (.inr (pt2 ptLimbs t₀ t₁ pk (skLimbs sk) false m)) :
      OracleComp _ Dig) >>= fun d₁ =>
    (query (spec := unifSpec + (List L →ₒ Dig)) (.inr (pt2 ptLimbs t₀ t₁ pk (skLimbs sk) true m)) :
      OracleComp _ Dig) >>= fun d₂ =>
    limbBody F G g encode ptLimbs pk sk m (encode2 (d₁, d₂))
  verify := (deployedLimb F G g encode ptLimbs).verify

/-- **W1 of v2**: a fresh uniform digest pair per signing query. -/
noncomputable abbrev freshV2 :
    SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F (F × F) :=
  withNonce F G g encode ptLimbs (encode2 <$> ($ᵗ (Dig × Dig)))

/-- The fused handler of W0 (v2). -/
noncomputable abbrev H0₂ (pk : G) (sk : F) :=
  fuse ((unifSpec + (List L →ₒ Dig)).passthrough +
    (deployedDetV2 F G g encode encode2 ptLimbs skLimbs t₀ t₁).signingOracle pk sk)
    (List L →ₒ Dig).romImpl

/-- The fused handler of W1 (v2). -/
noncomputable abbrev H1₂ (pk : G) (sk : F) :=
  fuse ((unifSpec + (List L →ₒ Dig)).passthrough +
    (freshV2 F G g encode encode2 ptLimbs).signingOracle pk sk) (List L →ₒ Dig).romImpl

theorem H0₂_inr (pk : G) (sk : F) (m : Msg L) (st : St F L Dig) :
    (H0₂ F G g encode encode2 ptLimbs skLimbs t₀ t₁ pk sk (.inr m)).run st =
      ((List L →ₒ Dig).randomOracle (pt2 ptLimbs t₀ t₁ pk (skLimbs sk) false m)).run st.1 >>= fun z =>
      ((List L →ₒ Dig).randomOracle (pt2 ptLimbs t₀ t₁ pk (skLimbs sk) true m)).run z.2 >>= fun w =>
        signAt F G g encode ptLimbs pk sk m (encode2 (z.1, w.1)) (w.2, st.2) := by
  rw [fuse_inr_run]
  simp [deployedDetV2, signAt, simulateQ_bind, StateT.run_bind, map_bind]

theorem H1₂_inr (pk : G) (sk : F) (m : Msg L) (st : St F L Dig) :
    (H1₂ F G g encode encode2 ptLimbs pk sk (.inr m)).run st =
      ($ᵗ (Dig × Dig)) >>= fun d => signAt F G g encode ptLimbs pk sk m (encode2 d) st := by
  rw [fuse_inr_run]
  simp [withNonce, signAt, simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run, map_bind,
    bind_map_left]

/-- **W1 of v2 with a private nonce table**: the digest pair of a message is drawn once and kept. -/
noncomputable def H1m₂ (pk : G) (sk : F) :
    QueryImpl ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F)))
      (StateT (St F L Dig × (Msg L → Option (Dig × Dig))) ProbComp)
  | .inl u => StateT.mk fun s =>
      (fun z => (z.1, (z.2, s.2))) <$> (H1₂ F G g encode encode2 ptLimbs pk sk (.inl u)).run s.1
  | .inr m => StateT.mk fun s => match s.2 m with
      | some d => (fun z => (z.1, (z.2, s.2))) <$>
          signAt F G g encode ptLimbs pk sk m (encode2 d) s.1
      | none => ($ᵗ (Dig × Dig)) >>= fun d =>
          (fun z => (z.1, (z.2, Function.update s.2 m (some d)))) <$>
            signAt F G g encode ptLimbs pk sk m (encode2 d) s.1

/-- **Distinct messages make the private table invisible.** -/
theorem H1m₂_proj (pk : G) (sk : F) {α : Type}
    (oa : OracleComp ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))) α) (vis : List (Msg L))
    (hoa : IsQueryBound oa vis signFresh signCons)
    (s : St F L Dig × (Msg L → Option (Dig × Dig))) (hs : ∀ m, s.2 m ≠ none → m ∈ vis) :
    Prod.map id Prod.fst <$> (simulateQ (H1m₂ F G g encode encode2 ptLimbs pk sk) oa).run s =
      (simulateQ (H1₂ F G g encode encode2 ptLimbs pk sk) oa).run s.1 := by
  induction oa using OracleComp.inductionOn generalizing vis s with
  | pure a => simp
  | query_bind t k ih =>
    rw [isQueryBound_query_bind_iff] at hoa
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases t with u | m
    · simp only [H1m₂, StateT.run_mk, bind_map_left]
      exact bind_congr fun z => ih z.1 vis (hoa.2 z.1) (z.2, s.2) hs
    · have hm : s.2 m = none := by
        by_contra h; exact hoa.1 (hs m h)
      simp only [H1m₂, StateT.run_mk, hm, H1₂_inr, bind_assoc, bind_map_left]
      refine bind_congr fun d => bind_congr fun z => ?_
      refine ih z.1 (m :: vis) (hoa.2 z.1) (z.2, Function.update s.2 m (some d)) fun m' hm' => ?_
      by_cases h : m' = m
      · exact h ▸ List.mem_cons_self
      · simp only [Function.update_of_ne h] at hm'
        exact List.mem_cons_of_mem _ (hs m' hm')

end worlds

/-! ## W0 against W1 with a private table: agreement until `BAD₂` -/

section shared

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) (encode2 : Dig × Dig → F) {L : Type} [DecidableEq L]
  (ptLimbs : G → List L) (skLimbs : F → Fin 8 → L) (t₀ t₁ : L)

omit [AddCommGroup G] [SampleableType G] [DecidableEq G] in
theorem romImpl_run_merge2_inl (pk : G) (skL : Fin 8 → L) (n : ℕ)
    (c : (List L →ₒ Dig).QueryCache) (priv : Msg L → Option (Dig × Dig)) :
    ((List L →ₒ Dig).romImpl (.inl n)).run (merge2 ptLimbs t₀ t₁ pk skL c priv) =
      Prod.map id (merge2 ptLimbs t₀ t₁ pk skL · priv) <$>
        ((List L →ₒ Dig).romImpl (.inl n)).run c := by
  rw [romImpl_inl_run, romImpl_inl_run, Functor.map_map]
  rfl

omit [AddCommGroup G] [SampleableType G] [DecidableEq G] in
/-- **The signer's challenge queries never hit a v2 nonce point.** -/
theorem enc_run_merge2 (hlen : ∀ x, (ptLimbs x).length = 12) (pk : G) (skL : Fin 8 → L)
    {α : Type} (oa : OracleComp (unifSpec + (Pt G L →ₒ Dig)) α) (c : (List L →ₒ Dig).QueryCache)
    (priv : Msg L → Option (Dig × Dig)) :
    (simulateQ (List L →ₒ Dig).romImpl
        (simulateQ ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl) oa)).run
          (merge2 ptLimbs t₀ t₁ pk skL c priv) =
      Prod.map id (merge2 ptLimbs t₀ t₁ pk skL · priv) <$> (simulateQ (List L →ₒ Dig).romImpl
        (simulateQ ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl) oa)).run c := by
  rw [QueryImpl.simulateQ_compose (so' := (limbEncoding ptLimbs Dig).encodeImpl),
    RandomOracleEncoding.simulateQ_romImpl_simulateQ_encodeImpl,
    ← QueryImpl.simulateQ_compose (so' := (limbEncoding ptLimbs Dig).singleImpl)]
  refine (OracleComp.map_run_simulateQ_eq_of_query_map_eq (m := ProbComp)
    ((limbEncoding ptLimbs Dig).singleImpl ∘ₛ liftTypedImpl)
    ((limbEncoding ptLimbs Dig).singleImpl ∘ₛ liftTypedImpl)
    (merge2 ptLimbs t₀ t₁ pk skL · priv) (fun t c => ?_) oa c).symm
  rcases t with n | q
  · change Prod.map id _ <$> ((List L →ₒ Dig).romImpl (.inl n)).run c =
      ((List L →ₒ Dig).romImpl (.inl n)).run _
    rw [romImpl_run_merge2_inl]
  · simp only [QueryImpl.apply_compose, liftTypedImpl, simulateQ_HasQuery_query]
    change Prod.map id _ <$> ((limbEncoding ptLimbs Dig).singleHashImpl (.inl q)).run c =
      ((limbEncoding ptLimbs Dig).singleHashImpl (.inl q)).run _
    rw [RandomOracleEncoding.singleHashImpl_inl_run, RandomOracleEncoding.singleHashImpl_inl_run]
    change _ = _ <$> ((List L →ₒ Dig).randomOracle (limbs ptLimbs q)).run _
    rw [randomOracle_run_merge2 ptLimbs t₀ t₁ pk skL c priv
      (route2_eq_none ptLimbs t₀ t₁ pk skL fun b m =>
        nonceLimbsV2_ne_limbs ptLimbs hlen _ pk m skL q)]
    simp [Functor.map_map]
    rfl

omit [SampleableType F] [Fintype F] [DecidableEq F] in
theorem signAt_merge2 (hlen : ∀ x, (ptLimbs x).length = 12) (pk : G) (sk : F) (m : Msg L) (r : F)
    (skL : Fin 8 → L) (c : (List L →ₒ Dig).QueryCache) (priv : Msg L → Option (Dig × Dig))
    (log : QueryLog (Msg L →ₒ (F × F))) :
    signAt F G g encode ptLimbs pk sk m r (merge2 ptLimbs t₀ t₁ pk skL c priv, log) =
      (fun z => (z.1, (merge2 ptLimbs t₀ t₁ pk skL z.2.1 priv, z.2.2))) <$>
        signAt F G g encode ptLimbs pk sk m r (c, log) := by
  simp only [signAt, limbBody]
  rw [enc_run_merge2 G ptLimbs t₀ t₁ hlen pk skL _ c priv]
  simp [Functor.map_map]

/-- `BAD₂` on the state of the run with a private table: the adversary's table answers a v2 nonce
point of the true key. -/
def badSt2 (pk : G) (skL : Fin 8 → L) (s : St F L Dig × (Msg L → Option (Dig × Dig))) : Prop :=
  ∃ b m, (s.1.1 (pt2 ptLimbs t₀ t₁ pk skL b m)).isSome

theorem H1m₂_preservesBad (pk : G) (sk : F) :
    QueryImpl.PreservesInv (H1m₂ F G g encode encode2 ptLimbs pk sk)
      (badSt2 F G ptLimbs t₀ t₁ pk (skLimbs sk)) := by
  rintro t ⟨⟨c, log⟩, priv⟩ ⟨b', m', hm'⟩ z hz
  refine ⟨b', m', ?_⟩
  rcases t with u | m
  · simp only [H1m₂, StateT.run_mk, fuse_inl_run, Functor.map_map, support_map,
      Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact romImpl_preservesInv _ u c hm' w hw
  · have key : ∀ r, ∀ w ∈ support (signAt F G g encode ptLimbs pk sk m r (c, log)),
        (w.2.1 (pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b' m')).isSome := by
      intro r w hw
      simp only [signAt, support_map, Set.mem_image] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      exact romImpl_run_keeps _ _ c hm' w' hw'
    simp only [H1m₂, StateT.run_mk] at hz
    rcases hp : priv m with _ | d <;> simp only [hp] at hz
    · simp only [mem_support_bind_iff, support_map, Set.mem_image] at hz
      obtain ⟨d, -, w, hw, rfl⟩ := hz
      exact key _ w hw
    · simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact key _ w hw

/-- **W1 (v2) with a private table dominates W0 (v2) until `BAD₂`.** -/
theorem dominated2 (hlen : ∀ x, (ptLimbs x).length = 12) (ht : t₀ ≠ t₁) (pk : G) (sk : F) :
    QueryImpl.DominatedUntilBad (H1m₂ F G g encode encode2 ptLimbs pk sk)
      (H0₂ F G g encode encode2 ptLimbs skLimbs t₀ t₁ pk sk)
      (fun s => (merge2 ptLimbs t₀ t₁ pk (skLimbs sk) s.1.1 s.2, s.1.2)) (fun _ => True)
      (badSt2 F G ptLimbs t₀ t₁ pk (skLimbs sk)) := by
  refine QueryImpl.DominatedUntilBad.of_evalDistEq_or_bad fun t s _ hbad => ?_
  obtain ⟨⟨c, log⟩, priv⟩ := s
  rcases t with (n | x) | m
  · refine Or.inl (evalDistEq_of_eq ?_)
    simp only [H1m₂, StateT.run_mk, fuse_inl_run, Functor.map_map]
    rw [romImpl_run_merge2_inl, Functor.map_map]
    rfl
  · by_cases hx : ∃ b m', pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b m' = x
    · refine Or.inr fun z hz => ?_
      obtain ⟨b, m', rfl⟩ := hx
      refine ⟨b, m', ?_⟩
      simp only [H1m₂, StateT.run_mk, fuse_inl_run, Functor.map_map, support_map,
        Set.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact randomOracle_run_caches _ c w hw
    · push Not at hx
      refine Or.inl (evalDistEq_of_eq ?_)
      simp only [H1m₂, StateT.run_mk, fuse_inl_run, Functor.map_map]
      change _ = _ <$> ((List L →ₒ Dig).randomOracle x).run _
      rw [randomOracle_run_merge2 ptLimbs t₀ t₁ pk (skLimbs sk) c priv
        (route2_eq_none ptLimbs t₀ t₁ pk (skLimbs sk) hx), Functor.map_map]
      rfl
  · refine Or.inl (evalDistEq_of_eq ?_)
    have hc : ∀ b, c (pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b m) = none := by
      intro b
      rcases h : c (pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b m) with _ | u
      · rfl
      · exact absurd ⟨b, m, by simp [h]⟩ hbad
    have hne : pt2 ptLimbs t₀ t₁ pk (skLimbs sk) true m ≠ pt2 ptLimbs t₀ t₁ pk (skLimbs sk) false m :=
      fun h => Bool.noConfusion (pt2_inj ptLimbs t₀ t₁ pk (skLimbs sk) ht h).1
    rw [H0₂_inr]
    simp only [H1m₂, StateT.run_mk]
    rcases hp : priv m with _ | ⟨d₁, d₂⟩
    · simp only [randomOracle.run_eq, merge2_apply_pt ptLimbs t₀ t₁ pk (skLimbs sk) ht, hc, hp,
        Option.map_none, Option.or_none, bind_assoc, pure_bind, QueryCache.cacheQuery_of_ne _ _ hne,
        merge2_cacheQuery_two ptLimbs t₀ t₁ pk (skLimbs sk) ht,
        signAt_merge2 F G g encode ptLimbs t₀ t₁ hlen, map_bind, Functor.map_map,
        SampleableType.uniformSample_prod_eq_bind]
    · simp only [randomOracle.run_eq, merge2_apply_pt ptLimbs t₀ t₁ pk (skLimbs sk) ht, hc, hp,
        Option.map_some, Option.some_or, Bool.cond_false, Bool.cond_true, pure_bind,
        signAt_merge2 F G g encode ptLimbs t₀ t₁ hlen, Functor.map_map]

/-- **Per key, W0 (v2) is at most W1 (v2) or `BAD₂`**, for distinct signing messages. -/
theorem run_H0₂_le (hlen : ∀ x, (ptLimbs x).length = 12) (ht : t₀ ≠ t₁) (pk : G) (sk : F)
    {α : Type} (oa : OracleComp ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))) α)
    (hoa : SignDistinct oa) (c : (List L →ₒ Dig).QueryCache)
    (P : α × QueryLog (Msg L →ₒ (F × F)) → Prop) :
    Pr{let z ← (simulateQ (H0₂ F G g encode encode2 ptLimbs skLimbs t₀ t₁ pk sk) oa).run (c, [])}[
        P (z.1, z.2.2)] ≤
      Pr{let z ← (simulateQ (H1₂ F G g encode encode2 ptLimbs pk sk) oa).run (c, [])}[
        P (z.1, z.2.2) ∨ ∃ b m, (z.2.1 (pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b m)).isSome] := by
  have h := (dominated2 F G g encode encode2 ptLimbs skLimbs t₀ t₁ hlen ht pk sk
    ).prEvent_simulateQ_run_le_map_or_bad
    (fun _ _ _ _ _ => trivial) (H1m₂_preservesBad F G g encode encode2 ptLimbs skLimbs t₀ t₁ pk sk) oa
    ((c, []), fun _ => none) trivial fun z => P (z.1, z.2.2)
  simp only [merge2_empty] at h
  refine h.trans (le_of_eq ?_)
  rw [← H1m₂_proj F G g encode encode2 ptLimbs pk sk oa [] hoa ((c, []), fun _ => none) (by simp),
    prEvent_map]
  rfl

end shared

/-! ## W0 → W1 (v2) at the level of the experiment -/

section experiment

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) (encode2 : Dig × Dig → F) {L : Type} [DecidableEq L]
  (ptLimbs : G → List L) (skLimbs : F → Fin 8 → L) (t₀ t₁ : L)

/-- **The deployed v2 deterministic signer against fresh digest pairs.** For an adversary with
pairwise distinct signing messages, every event `E` of the transcript has
`Pr[E | W0 v2] ≤ Pr[E ∨ BAD₂ | W1 v2]`, `BAD₂` = the final limb cache of W1 answers a v2 nonce point
`pt2 b m` of the true key for some `b`, `m`. -/
theorem det_le_fresh_or_bad_v2 (hlen : ∀ x, (ptLimbs x).length = 12) (ht : t₀ ≠ t₁)
    (adv : UnforgeableAdversary (deployedDetV2 F G g encode encode2 ptLimbs skLimbs t₀ t₁))
    (hD : ∀ pk, SignDistinct (adv.main pk))
    (E : UnforgeableTranscript (Msg L) G F (F × F) → Prop) :
    Pr{let z ← (simulateQ (List L →ₒ Dig).romImpl (unforgeableTranscriptExperiment adv)).run ∅}[
        E z.1] ≤
      Pr{let z ← (simulateQ (List L →ₒ Dig).romImpl (unforgeableTranscriptExperiment
          (sigAlg := freshV2 F G g encode encode2 ptLimbs) ⟨adv.main⟩)).run ∅}[
        E z.1 ∨ ∃ b m, (z.2 (pt2 ptLimbs t₀ t₁ z.1.pk (skLimbs z.1.sk) b m)).isSome] := by
  obtain ⟨main⟩ := adv
  rw [experiment_eq, experiment_eq]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun k => ?_
  rw [prEvent_map, prEvent_map]
  have hk : SignDistinct
      (postMain (deployedDetV2 F G g encode encode2 ptLimbs skLimbs t₀ t₁) k.1.1 main) :=
    isQueryBound_bind_of_forall (hD k.1.1) fun out l => by
      rw [isQueryBound_map_iff]; exact isQueryBound_liftAmb _ l
  exact run_H0₂_le F G g encode encode2 ptLimbs skLimbs t₀ t₁ hlen ht k.1.1 k.1.2 _ hk k.2
    (fun z => E ⟨k.1.1, k.1.2, z.2, z.1.1.1, z.1.1.2, z.1.2⟩)

end experiment

end Wallet.Refine.NonceSharedV2
