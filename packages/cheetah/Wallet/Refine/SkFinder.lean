import Wallet.Refine.NonceBad

/-!
# The key-recovery term `Pr[ADVQ | W2]` (nonce reduction, second half)

`NonceBad.deployed_det_euf_cma_advq` leaves `ρ ^ qS · Pr[ADVQ | W2]`, where `ADVQ` = the forger's
program (forger, then verification of its forgery) queried a nonce preimage
`xy pk ++ m ++ skLimbs sk` of the true key, in the logged experiment `loggedExp` of the
uniform-nonce scheme `deployedLimb`. Here it is bounded by the advantage of an explicit forger.

* `logImpl`, `run_simulateQ_logImpl`: an adversary-side logging layer (limb-list queries and
  signing messages); running a stateful handler on the logged program is running the handler
  extended by the log (`QueryImpl.extendState`).
* `skFinder adv`: run `adv` logged; `findSk` looks in the log for a nonce preimage of a key `sk'`
  with `sk' • g = pk` (classical choice among the logged lists; no property of `skLimbs` is
  needed); if found, sign a message `freshMsg` never submitted for signing, honestly with `sk'`
  (uniform nonce, one limb-oracle query), else return `adv`'s own output.
* `forge_verifies`: in the random oracle model, from any cache, the honest forgery verifies with
  probability one (the verifier re-queries the cached challenge point; `deployedLimb.verify` has
  no range checks, so the `4/n` term is `0` in this model).
* `advq_le_key`, `advq_le_skFinder` (**(a)**): `Pr[ADVQ | W2] ≤ Adv(skFinder adv)` when `adv`
  makes at most `qS < |Msg|` signing queries. Coupling on the same random choices: the logged
  forger's run is shared (`HX_proj`); verification only adds a challenge point (29 limbs) to the
  log; the finder's message is fresh (`HX_inv`, `HX_len`, `exists_not_mem`).
* `romQueryBound_skFinder`: `skFinder adv` makes `qS` signing and `qH + 1` hash queries.
* `deployed_det_euf_cma_closed` (**(b)**): at the deployed parameters,
  `ε₀ ≤ ρ ^ qS · ε₂ + ρ ^ qS · ε_sk`, with both `ε₂` (the forger against `deployedLimb`) and
  `ε_sk` (`skFinder` against `deployedLimb`) under the forking bound against their named DLog
  reductions (`deployed_euf_cma_keyprefixed_trunc`, with `qH` resp. `qH + 1`).

Scope (labels): single user; `SignDistinct`, `ptLimbs` injective of length 12 and `qS < p ^ 5` are
carried; `skLimbs` is arbitrary. `findSk` and `freshMsg` are classical (choice) functions of the
adversary's own view; running time is not modelled.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.SkFinder

open Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio Wallet.Refine.Nonce
  Wallet.Refine.NonceShared Wallet.Refine.NonceBad

section scheme

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)

/-- The challenge step after the nonce is one query at `xy (r • g) ++ xy pk ++ m`. -/
theorem limbBody_eq (pk : G) (sk : F) (m : Msg L) (r : F) :
    limbBody F G g encode ptLimbs pk sk m r =
      (fun d => (encode d, r + encode d * sk)) <$>
        (liftM ((unifSpec + (List L →ₒ Dig)).query (.inr (limbs ptLimbs ((pk, m), r • g)))) :
          OracleComp (unifSpec + (List L →ₒ Dig)) Dig) := by
  have hq : (HasQuery.query (spec := (Pt G L →ₒ Dig)) ((pk, m), r • g) :
      OracleComp (unifSpec + (Pt G L →ₒ Dig)) Dig) =
      liftM ((unifSpec + (Pt G L →ₒ Dig)).query (.inr ((pk, m), r • g))) := rfl
  simp only [limbBody, hq, simulateQ_bind, simulateQ_pure, simulateQ_spec_query,
    QueryImpl.apply_compose]
  simp [RandomOracleEncoding.encodeImpl, limbEncoding, RandomOracleEncoding.ofSplit, liftTypedImpl]

/-- Verification of `deployedLimb` is one query at `xy (s • g - c • pk) ++ xy pk ++ m`. -/
theorem verify_eq (pk : G) (m : Msg L) (c s : F) :
    (deployedLimb F G g encode ptLimbs).verify pk m (c, s) =
      (fun d => decide (c = encode d)) <$>
        (liftM ((unifSpec + (List L →ₒ Dig)).query
          (.inr (limbs ptLimbs ((pk, m), s • g - c • pk)))) :
          OracleComp (unifSpec + (List L →ₒ Dig)) Dig) := by
  change simulateQ ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl)
    ((Wallet.Refine.Deployed.deployed F G g encode (G × Msg L)).verify pk (pk, m) (c, s)) = _
  have hq : (HasQuery.query (spec := (Pt G L →ₒ Dig)) ((pk, m), s • g - c • pk) :
      OracleComp (unifSpec + (Pt G L →ₒ Dig)) Dig) =
      liftM ((unifSpec + (Pt G L →ₒ Dig)).query (.inr ((pk, m), s • g - c • pk))) := rfl
  simp only [Wallet.Refine.Deployed.deployed, hq, simulateQ_bind, simulateQ_pure,
    simulateQ_spec_query, QueryImpl.apply_compose]
  simp [RandomOracleEncoding.encodeImpl, limbEncoding, RandomOracleEncoding.ofSplit, liftTypedImpl]

/-- Key generation of `deployedLimb` outputs `pk = sk • g`. -/
theorem keygen_pk :
    ∀ k ∈ support ((simulateQ (List L →ₒ Dig).romImpl
      (deployedLimb F G g encode ptLimbs).keygen).run ∅), k.1.1 = k.1.2 • g := by
  intro k hk
  have h : (deployedLimb F G g encode ptLimbs).keygen =
      (liftM ((fun sk : {x : F // x ≠ 0} => (sk.1 • g, sk.1)) <$> ($ᵗ {x : F // x ≠ 0})) :
        OracleComp (unifSpec + (List L →ₒ Dig)) _) :=
    simulateQ_enc_liftM G ptLimbs
      ((fun sk : {x : F // x ≠ 0} => (sk.1 • g, sk.1)) <$> ($ᵗ {x : F // x ≠ 0}))
  rw [h, simulateQ_romImpl_liftM_run] at hk
  simp only [support_map, Set.mem_image] at hk
  obtain ⟨_, ⟨sk, -, rfl⟩, rfl⟩ := hk
  rfl

end scheme

/-! ## The logging layer -/

section logging

variable {F L Dig : Type}

/-- The adversary's oracles: uniform sampling, the limb oracle, the signing oracle. -/
abbrev AS (F L Dig : Type) := (unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))

/-- The adversary-side log: limb-list queries and signing messages (newest first). -/
abbrev Lg (L : Type) := List (List L) × List (Msg L)

/-- Record a limb-list query or a signing message. -/
def upd : (t : (AS F L Dig).Domain) → Lg L → Lg L
  | .inl (.inr x), q => (x :: q.1, q.2)
  | .inr m, q => (q.1, m :: q.2)
  | .inl (.inl _), q => q

/-- Forward every query, recording it in the log. -/
def logImpl : QueryImpl (AS F L Dig) (StateT (Lg L) (OracleComp (AS F L Dig))) :=
  fun t => StateT.mk fun q =>
    (fun u => (u, upd t q)) <$> (liftM ((AS F L Dig).query t) : OracleComp (AS F L Dig) _)

/-- **Fusion**: a stateful handler run on the logged program is the handler extended by the
log. -/
theorem run_simulateQ_logImpl {σ : Type} (H : QueryImpl (AS F L Dig) (StateT σ ProbComp))
    {α : Type} (oa : OracleComp (AS F L Dig) α) (s : σ) (q : Lg L) :
    (simulateQ H ((simulateQ logImpl oa).run q)).run s =
      (fun z => ((z.1, z.2.2), z.2.1)) <$>
        (simulateQ (H.extendState fun t _ _ _ q => upd t q) oa).run (s, q) := by
  induction oa using OracleComp.inductionOn generalizing s q with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, logImpl, StateT.run_mk,
      bind_map_left, QueryImpl.extendState_apply, bind_assoc, pure_bind, map_bind, ih]

end logging

/-! ## The key finder -/

section finder

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)
  (skLimbs : F → Fin 8 → L)

open Classical in
/-- Scan the logged limb-list queries for a nonce preimage `xy pk ++ m ++ skLimbs sk'` of a key
`sk'` with `sk' • g = pk`. -/
noncomputable def findSk (pk : G) (log : List (List L)) : Option F :=
  if h : ∃ sk' : F, sk' • g = pk ∧ ∃ m, nonceLimbs ptLimbs pk m (skLimbs sk') ∈ log then
    some h.choose else none

theorem findSk_spec {pk : G} {sk : F} {log : List (List L)} (hpk : sk • g = pk)
    (h : ∃ m, nonceLimbs ptLimbs pk m (skLimbs sk) ∈ log) :
    ∃ sk', findSk F G g ptLimbs skLimbs pk log = some sk' ∧ sk' • g = pk := by
  have he : ∃ sk' : F, sk' • g = pk ∧ ∃ m, nonceLimbs ptLimbs pk m (skLimbs sk') ∈ log :=
    ⟨sk, hpk, h⟩
  exact ⟨he.choose, by simp [findSk, he], he.choose_spec.1⟩

omit [DecidableEq L] in
open Classical in
/-- A message outside `used` if there is one, else `dflt`. -/
noncomputable def freshMsg (used : List (Msg L)) (dflt : Msg L) : Msg L :=
  if h : ∃ m, m ∉ used then h.choose else dflt

omit [DecidableEq L] in
theorem freshMsg_not_mem {used : List (Msg L)} (dflt : Msg L) (h : ∃ m, m ∉ used) :
    freshMsg used dflt ∉ used := by
  simp only [freshMsg, h, dite_true]
  exact h.choose_spec

omit [DecidableEq L] in
theorem exists_not_mem [Fintype L] {used : List (Msg L)}
    (h : used.length < Fintype.card (Msg L)) : ∃ m, m ∉ used := by
  classical
  by_contra hc
  simp only [not_exists, not_not] at hc
  have hsub : (Finset.univ : Finset (Msg L)) ⊆ used.toFinset := fun m _ => by simp [hc m]
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le used)
  rw [Finset.card_univ] at this
  omega

/-- The finder's last step: if a key `sk'` was found, sign a message never submitted for signing
honestly with `sk'` (a uniform nonce, one limb-oracle query); otherwise return the forger's own
output. -/
noncomputable def finish (pk : G) (out : Msg L × (F × F)) (lg : Lg L) :
    OracleComp (AS F L Dig) (Msg L × (F × F)) :=
  match findSk F G g ptLimbs skLimbs pk lg.1 with
  | some sk' => (fun σ => (freshMsg lg.2 out.1, σ)) <$>
      simulateQ (liftAmb (M := Msg L) (S := F × F))
        ((deployedLimb F G g encode ptLimbs).sign pk sk' (freshMsg lg.2 out.1))
  | none => pure out

/-- **The key finder**: run the forger with its queries logged, look for a
nonce preimage of a key matching `pk`, and if one is found forge honestly on a fresh message. -/
noncomputable def skFinder (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) :
    UnforgeableAdversary (deployedLimb F G g encode ptLimbs) where
  main pk := (simulateQ logImpl (adv.main pk)).run ([], []) >>= fun z =>
    finish F G g encode ptLimbs skLimbs pk z.1 z.2

end finder

/-! ## The runs of the forger and of the finder -/

section runs

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)

/-- The fused handler of `deployedLimb` (limb cache and signing log). -/
noncomputable abbrev H2 (pk : G) (sk : F) :=
  fuse ((unifSpec + (List L →ₒ Dig)).passthrough +
    (deployedLimb F G g encode ptLimbs).signingOracle pk sk) (List L →ₒ Dig).romImpl

/-- The fused handler extended by the finder's log. -/
noncomputable abbrev HX (pk : G) (sk : F) :=
  (H2 F G g encode ptLimbs pk sk).extendState fun t _ _ _ q => upd t q

/-- Forgetting the signing messages of the finder's log gives the logged handler `HL`. -/
theorem HX_proj (pk : G) (sk : F) {α : Type} (oa : OracleComp (AS F L Dig) α)
    (s : St F L Dig × Lg L) :
    Prod.map id (fun s : St F L Dig × Lg L => (s.1, s.2.1)) <$>
        (simulateQ (HX F G g encode ptLimbs pk sk) oa).run s =
      (simulateQ (HL F G (deployedLimb F G g encode ptLimbs) pk sk) oa).run (s.1, s.2.1) :=
  map_run_simulateQ_eq_of_query_map_eq _ _ _
    (fun t s => by rcases t with (n | x) | m <;> simp [upd, hashAux] <;> rfl) oa s

/-- Every signed message is in the finder's log of signing messages. -/
theorem HX_inv (pk : G) (sk : F) {α : Type} (oa : OracleComp (AS F L Dig) α)
    (s : St F L Dig × Lg L) (hs : ∀ e ∈ s.1.2, e.1 ∈ s.2.2) :
    ∀ z ∈ support ((simulateQ (HX F G g encode ptLimbs pk sk) oa).run s),
      ∀ e ∈ z.2.1.2, e.1 ∈ z.2.2.2 := by
  refine OracleComp.simulateQ_run_preservesInv _
    (fun s : St F L Dig × Lg L => ∀ e ∈ s.1.2, e.1 ∈ s.2.2) ?_ oa s hs
  rintro t ⟨⟨c, log⟩, q⟩ hinv z hz
  rw [QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hz1, hz2⟩ := hz
  rcases t with (n | y) | m
  · rw [fuse_inl_run, support_map] at hz1
    obtain ⟨w, -, hwz⟩ := hz1
    obtain ⟨-, hw2⟩ := Prod.mk.inj hwz
    intro e he
    rw [← hw2] at he
    rw [hz2]
    exact hinv e he
  · rw [fuse_inl_run, support_map] at hz1
    obtain ⟨w, -, hwz⟩ := hz1
    obtain ⟨-, hw2⟩ := Prod.mk.inj hwz
    intro e he
    rw [← hw2] at he
    rw [hz2]
    exact hinv e he
  · rw [fuse_inr_run, support_map] at hz1
    obtain ⟨w, -, hwz⟩ := hz1
    obtain ⟨-, hw2⟩ := Prod.mk.inj hwz
    intro e he
    rw [← hw2] at he
    rw [hz2]
    rcases List.mem_append.1 he with he | he
    · exact List.mem_cons_of_mem _ (hinv e he)
    · rw [List.mem_singleton] at he
      subst he
      exact List.mem_cons_self

/-- The finder logs at most as many signing messages as the forger makes signing queries. -/
theorem HX_len (pk : G) (sk : F) {α : Type} (oa : OracleComp (AS F L Dig) α) {qS : ℕ}
    (h : IsQueryBoundP oa (IsSignQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F)) qS)
    (s : St F L Dig × Lg L) :
    ∀ z ∈ support ((simulateQ (HX F G g encode ptLimbs pk sk) oa).run s),
      z.2.2.2.length ≤ s.2.2.length + qS := by
  refine h.cost_le_of_mem_support_run_simulateQ (fun s => s.2.2.length) ?_ ?_ s
  · rintro ((n | x) | m) ht s' z hz
    · exact absurd ht (by simp [IsSignQuery])
    · exact absurd ht (by simp [IsSignQuery])
    · rw [QueryImpl.mem_support_extendState_run_iff] at hz
      rw [hz.2]
      simp [upd]
  · rintro ((n | x) | m) ht s' z hz
    · rw [QueryImpl.mem_support_extendState_run_iff] at hz
      rw [hz.2]
      simp [upd]
    · rw [QueryImpl.mem_support_extendState_run_iff] at hz
      rw [hz.2]
      simp [upd]
    · exact absurd trivial ht

/-- The scheme's own queries, issued by the adversary, run in the fused handler as the random
oracle model on the cache; the signing log is unchanged. -/
theorem run_H2_liftAmb (pk : G) (sk : F) {β : Type}
    (v : OracleComp (unifSpec + (List L →ₒ Dig)) β) (st : St F L Dig) :
    (simulateQ (H2 F G g encode ptLimbs pk sk) (simulateQ (liftAmb (M := Msg L) (S := F × F)) v)).run
        st =
      (fun z => (z.1, (z.2, st.2))) <$> (simulateQ (List L →ₒ Dig).romImpl v).run st.1 := by
  induction v using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    simp only [H2, simulateQ_bind, simulateQ_spec_query, liftAmb, StateT.run_bind]
    rw [fuse_inl_run]
    simp only [bind_map_left, map_bind, ih]

omit [DecidableEq F] [DecidableEq G] in
theorem ro_run_val (x : List L) (c : (List L →ₒ Dig).QueryCache) :
    ∀ w ∈ support (((List L →ₒ Dig).randomOracle x).run c), w.2 x = some w.1 := by
  intro w hw
  rw [randomOracle.run_eq] at hw
  rcases hcx : c x with _ | u <;> rw [hcx] at hw
  · simp only [support_bind, support_uniformSample, Set.mem_univ, support_pure,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨u, rfl⟩ := hw
    simp
  · simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw; simp [hcx]

omit [DecidableEq F] [DecidableEq G] in
theorem ro_run_some {x : List L} {c : (List L →ₒ Dig).QueryCache} {u : Dig} (h : c x = some u) :
    ((List L →ₒ Dig).randomOracle x).run c = pure (u, c) := by
  rw [randomOracle.run_eq, h]

/-- **The honest forgery verifies**: signing with a key `sk'` with `sk' • g = pk` and then
verifying, in the random oracle model from any cache, always accepts (the verifier re-queries the
cached challenge point). -/
theorem forge_verifies {pk : G} {sk' : F} (hpk : sk' • g = pk) (m : Msg L)
    (c : (List L →ₒ Dig).QueryCache) :
    ∀ z ∈ support ((simulateQ (List L →ₒ Dig).romImpl
        ((deployedLimb F G g encode ptLimbs).sign pk sk' m >>= fun σ =>
          (fun b => ((m, σ), b)) <$> (deployedLimb F G g encode ptLimbs).verify pk m σ)).run c),
      z.1.1.1 = m ∧ z.1.2 = true := by
  have hpt : ∀ r d, (r + encode d * sk') • g - encode d • pk = r • g := by
    intro r d
    rw [← hpk, add_smul, mul_smul, add_sub_cancel_right]
  simp only [sign_deployedLimb, limbBody_eq, bind_assoc, bind_map_left, verify_eq]
  intro z hz
  simp only [simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
    simulateQ_romImpl_liftM_run, simulateQ_spec_query, OracleSpec.romImpl_apply_inr,
    bind_map_left] at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨r, -, hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  rw [hpt r w.1] at hz
  rw [ro_run_some (ro_run_val _ c w hw)] at hz
  simp only [map_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  simp

end runs

/-! ## `Pr[ADVQ | W2]` is at most the key finder's advantage -/

section bound

/-- An event after a continuation that implies an event of the first draw is bounded by it. -/
theorem prEvent_bind_le_of_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (p : β → Prop) (q : α → Prop) (h : ∀ a ∈ support mx, ∀ b ∈ support (f a), p b → q a) :
    Pr{let b ← mx >>= f}[p b] ≤ Pr{let a ← mx}[q a] := by
  classical
  conv_rhs => rw [← bind_pure mx]
  refine prEvent_bind_mono_of_forall_le_of_support mx f pure p q fun a ha => ?_
  rw [prEvent_pure]
  split_ifs with hq
  · exact prEvent_le_one _
  · exact le_of_eq ((prEvent_eq_zero_iff _ _).2 fun b hb hpb => hq (h a ha b hb hpb))

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)
  (skLimbs : F → Fin 8 → L)

/-- **The coupling, per key.** For the true key `(pk, sk)`, if the forger's program (forger, then
verification of its forgery) queried a nonce preimage of `sk`, then the finder, run on the same
random choices, wins. -/
theorem advq_le_key (hlen : ∀ x, (ptLimbs x).length = 12) [Fintype L]
    (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) {qS : ℕ}
    (hS : ∀ pk, IsQueryBoundP (adv.main pk)
      (IsSignQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F)) qS)
    (hqS : qS < Fintype.card (Msg L)) (pk : G) (sk : F) (hpk : pk = sk • g)
    (c₀ : (List L →ₒ Dig).QueryCache) :
    Pr{let z ← (simulateQ (HL F G (deployedLimb F G g encode ptLimbs) pk sk)
        (postMain (deployedLimb F G g encode ptLimbs) pk adv.main)).run ((c₀, []), [])}[
        ∃ m, nonceLimbs ptLimbs pk m (skLimbs sk) ∈ z.2.2] ≤
      Pr{let z ← (simulateQ (H2 F G g encode ptLimbs pk sk)
        (postMain (deployedLimb F G g encode ptLimbs) pk
          (skFinder F G g encode ptLimbs skLimbs adv).main)).run (c₀, [])}[
        z.1.1.1 ∉ z.2.2.map (fun e => e.1) ∧ z.1.2 = true] := by
  -- the verification step adds one challenge point to the log
  have hL : Pr{let z ← (simulateQ (HL F G (deployedLimb F G g encode ptLimbs) pk sk)
        (postMain (deployedLimb F G g encode ptLimbs) pk adv.main)).run ((c₀, []), [])}[
        ∃ m, nonceLimbs ptLimbs pk m (skLimbs sk) ∈ z.2.2] ≤
      Pr{let y ← (simulateQ (HL F G (deployedLimb F G g encode ptLimbs) pk sk)
        (adv.main pk)).run ((c₀, []), [])}[∃ m, nonceLimbs ptLimbs pk m (skLimbs sk) ∈ y.2.2] := by
    rw [postMain, simulateQ_bind, StateT.run_bind]
    refine prEvent_bind_le_of_support _ _ _ _ fun y _ z hz hP => ?_
    obtain ⟨m, hm⟩ := hP
    refine ⟨m, ?_⟩
    rcases y with ⟨⟨m', c, s⟩, st⟩
    simp only [verify_eq, simulateQ_map, simulateQ_spec_query, liftAmb, StateT.run_map,
      support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨x, hx, rfl⟩ := hw
    have hx' := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hx
    simp only [hx'.2, hashAux] at hm
    rcases List.mem_cons.1 hm with h | h
    · exact absurd h (nonceLimbs_ne_limbs ptLimbs hlen _ _ _ _)
    · exact h
  -- forgetting the signing messages of the finder's log
  have hP : Pr{let y ← (simulateQ (HL F G (deployedLimb F G g encode ptLimbs) pk sk)
        (adv.main pk)).run ((c₀, []), [])}[∃ m, nonceLimbs ptLimbs pk m (skLimbs sk) ∈ y.2.2] =
      Pr{let y ← (simulateQ (HX F G g encode ptLimbs pk sk) (adv.main pk)).run ((c₀, []), ([], []))}[∃ m, nonceLimbs ptLimbs pk m (skLimbs sk) ∈ y.2.2.1] := by
    have h := HX_proj F G g encode ptLimbs pk sk (adv.main pk) ((c₀, []), ([], []))
    dsimp only at h
    rw [← h, prEvent_map]
    rfl
  -- the finder's run: the logged forger, then the finder's last step
  have hR : postMain (deployedLimb F G g encode ptLimbs) pk
      (skFinder F G g encode ptLimbs skLimbs adv).main =
      (simulateQ logImpl (adv.main pk)).run ([], []) >>= fun y =>
        (finish F G g encode ptLimbs skLimbs pk y.1 y.2 >>= fun out =>
          (fun v => (out, v)) <$> simulateQ (liftAmb (M := Msg L) (S := F × F))
            ((deployedLimb F G g encode ptLimbs).verify pk out.1 out.2)) := by
    simp only [postMain, skFinder, bind_assoc]
  rw [hR, simulateQ_bind, StateT.run_bind, run_simulateQ_logImpl, bind_map_left]
  refine hL.trans (hP.le.trans (prEvent_le_prEvent_bind_of_support _ _ _ _ fun y hy hadvq => ?_))
  rw [prEvent_eq_one_iff]
  intro z hz
  obtain ⟨sk', hfind, hsk'⟩ := findSk_spec F G g ptLimbs skLimbs hpk.symm hadvq
  have hlen' := HX_len F G g encode ptLimbs pk sk (adv.main pk) (hS pk) _ y hy
  have hex : ∃ m, m ∉ y.2.2.2 := exists_not_mem (by simp only [List.length_nil] at hlen'; omega)
  have hinv := HX_inv F G g encode ptLimbs pk sk (adv.main pk) _ (by simp) y hy
  have hfresh : freshMsg y.2.2.2 y.1.1 ∉ y.2.2.2 := freshMsg_not_mem _ hex
  have hV : ((fun σ => (freshMsg y.2.2.2 y.1.1, σ)) <$> simulateQ (liftAmb (M := Msg L) (S := F × F))
        ((deployedLimb F G g encode ptLimbs).sign pk sk' (freshMsg y.2.2.2 y.1.1)) >>= fun out =>
          (fun v => (out, v)) <$> simulateQ (liftAmb (M := Msg L) (S := F × F))
            ((deployedLimb F G g encode ptLimbs).verify pk out.1 out.2)) =
      simulateQ (liftAmb (M := Msg L) (S := F × F))
        ((deployedLimb F G g encode ptLimbs).sign pk sk' (freshMsg y.2.2.2 y.1.1) >>= fun σ =>
          (fun b => ((freshMsg y.2.2.2 y.1.1, σ), b)) <$>
            (deployedLimb F G g encode ptLimbs).verify pk (freshMsg y.2.2.2 y.1.1) σ) := by
    simp [simulateQ_bind, simulateQ_map, bind_map_left]
  simp only [finish, hfind] at hz
  rw [hV, run_H2_liftAmb, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨h1, h2⟩ := forge_verifies F G g encode ptLimbs hsk' _ _ w hw
  refine ⟨?_, h2⟩
  dsimp only
  rw [h1]
  intro hmem
  obtain ⟨e, he, hee⟩ := List.mem_map.1 hmem
  exact hfresh (hee ▸ hinv e he)

/-- **(a) `Pr[ADVQ | W2]` is a key-recovery advantage.** In the logged experiment of the
uniform-nonce scheme `deployedLimb`, the probability that the forger's program queried a nonce
preimage `xy pk ++ m ++ skLimbs sk` of the true key is at most the EUF-CMA advantage of
`skFinder adv` against `deployedLimb`, provided the forger makes at most `qS < |Msg|` signing
queries (so a fresh message exists). -/
theorem advq_le_skFinder (hlen : ∀ x, (ptLimbs x).length = 12) [Fintype L]
    (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) {qS : ℕ}
    (hS : ∀ pk, IsQueryBoundP (adv.main pk)
      (IsSignQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F)) qS)
    (hqS : qS < Fintype.card (Msg L)) :
    Pr{let z ← loggedExp F G (deployedLimb F G g encode ptLimbs) adv.main}[
        ∃ m, nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk) ∈ z.2.2] ≤
      unforgeableAdvantage (ProbCompRuntime.rom (List L →ₒ Dig))
        (skFinder F G g encode ptLimbs skLimbs adv) := by
  rw [unforgeableAdvantage_rom_eq, experiment_eq, loggedExp]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun k hk => ?_
  rw [prEvent_map, prEvent_map]
  refine (advq_le_key F G g encode ptLimbs skLimbs hlen adv hS hqS k.1.1 k.1.2
    (keygen_pk F G g encode ptLimbs k hk) k.2).trans (prEvent_mono _ _ _ fun z hz => ?_)
  rw [UnforgeableTranscript.wins_eq_true_iff]
  exact hz

end bound

/-! ## The finder's query budget -/

section budget

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)
  (skLimbs : F → Fin 8 → L)

omit [Field F] [SampleableType F] [Fintype F] [DecidableEq F] [DecidableEq L]
  [SampleableType Dig] in
/-- Uniform sampling, as a program of the scheme, makes no limb-oracle query. -/
theorem isQueryBoundP_liftM_unif {X : Type} (pc : ProbComp X) :
    IsQueryBoundP (liftM pc : OracleComp (unifSpec + (List L →ₒ Dig)) X)
      (fun t => IsHashQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F) (.inl t)) 0 := by
  induction pc using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n k ih =>
    rw [liftM_bind]
    have h1 : (liftM (liftM (unifSpec.query n) : ProbComp _) :
        OracleComp (unifSpec + (List L →ₒ Dig)) _) =
        liftM ((unifSpec + (List L →ₒ Dig)).query (.inl n)) := rfl
    rw [h1, isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp [IsHashQuery]), fun u => by simpa [IsHashQuery] using ih u⟩

/-- The finder's last step makes at most one limb-oracle query (the honest signature's challenge)
and no signing query. -/
theorem finish_bound (pk : G) (out : Msg L × (F × F)) (lg : Lg L) :
    IsQueryBoundP (finish F G g encode ptLimbs skLimbs pk out lg)
        (IsHashQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F)) 1 ∧
      IsQueryBoundP (finish F G g encode ptLimbs skLimbs pk out lg)
        (IsSignQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F)) 0 := by
  unfold finish
  split
  · rename_i sk' _
    simp only [isQueryBoundP_map_iff]
    refine ⟨?_, isQueryBoundP_simulateQ_zero _ fun t => by simp [liftAmb, IsSignQuery]⟩
    refine IsQueryBoundP.simulateQ_of_step
      (p := fun t => IsHashQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F) (.inl t)) ?_
      (fun t ht => by simp [liftAmb]) (fun t ht => by simp [liftAmb, ht])
    rw [sign_deployedLimb]
    simpa using isQueryBoundP_bind (isQueryBoundP_liftM_unif F (Dig := Dig) (L := L) _)
      (m := 1) fun r _ => by
        rw [limbBody_eq, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
        exact fun _ => Nat.one_pos
  · exact ⟨trivial, trivial⟩

/-- **The finder's budget**: `qS` signing queries and `qH + 1` limb-oracle queries. -/
theorem romQueryBound_skFinder (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs))
    {qH qS : ℕ} (hQ : adv.RomQueryBound qH qS) :
    (skFinder F G g encode ptLimbs skLimbs adv).RomQueryBound (qH + 1) qS := by
  intro pk
  obtain ⟨hh, hs⟩ := hQ pk
  have hlog : ∀ (p : (AS F L Dig).Domain → Prop) [DecidablePred p] (n : ℕ),
      IsQueryBoundP (adv.main pk) p n →
        IsQueryBoundP ((simulateQ logImpl (adv.main pk)).run ([], [])) p n := fun p _ n h =>
    h.simulateQ_run_of_step (fun t ht s => by simp [logImpl, isQueryBoundP_map_iff, ht])
      (fun t ht s => by simp [logImpl, isQueryBoundP_map_iff, ht]) _
  refine ⟨isQueryBoundP_bind (hlog _ _ hh) fun z _ =>
    (finish_bound F G g encode ptLimbs skLimbs pk z.1 z.2).1, ?_⟩
  have h2 := isQueryBoundP_bind (hlog _ _ hs) fun z _ =>
    (finish_bound F G g encode ptLimbs skLimbs pk z.1 z.2).2
  rw [add_zero] at h2
  exact h2

end budget

/-! ## The closed bound at the deployed parameters -/

section trunc

open Wallet.Cheetah Wallet.Cheetah.Curve DiffieHellman

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

variable (G' : Type) [SampleableType (ZMod n)]
  [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
  [SampleableType Wallet.Refine.Dig]

/-- **(b) EUF-CMA of the deployed deterministic-nonce scheme, closed.** For a forger `adv`
against `deployedDet` (nonce digest read off the shared limb oracle at `xy pk ++ m ++ skLimbs sk`)
with at most `qS` signing and `qH` hash queries, pairwise distinct signing messages and
`qS < p ^ 5`, with `adv₂` the same program against the uniform-nonce scheme `deployedLimb` and
`advF = skFinder adv₂` (at most `qS` signing and `qH + 1` hash queries):

1. `ε₀ ≤ ρ ^ qS · ε₂ + ρ ^ qS · ε_sk`, with `ε₀`, `ε₂`, `ε_sk` the advantages of `adv`, `adv₂`,
   `advF` and `ρ = Nonce.rho = 3 n / p ^ 4`;
2. the forking bound for `adv₂`: with `e₂ := ε₂ - (1/n + qS (2 qS + qH) / n)`,
   `e₂ (e₂ / (qH + qS + 1) - 3 / p ^ 4) ≤ Pr[the reduction of wrap adv₂ solves DLog]`;
3. the forking bound for `advF`: with `e_sk := ε_sk - (1/n + qS (2 qS + qH + 1) / n)`,
   `e_sk (e_sk / (qH + 1 + qS + 1) - 3 / p ^ 4) ≤ Pr[the reduction of wrap advF solves DLog]`.

The `4/n` term (out-of-range values of the forged signature) is `0` here: `deployedLimb.verify`
has no range checks, so the finder's honest forgery verifies with probability one. -/
theorem deployed_det_euf_cma_closed [Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (hpt : Function.Injective ptLimbs) (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary
      (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := skFinder (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs adv₂
    let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv₂
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := eps₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ≤
        Nonce.rho ^ qS * eps₂ + Nonce.rho ^ qS * epsF ∧
      e₂ * (e₂ / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs adv₂).main⟩) (qH + qS))}[
              x = true] ∧
      eF * (eF / ((qH + 1 + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs advF).main⟩) (qH + 1 + qS))}[
              x = true] := by
  intro adv₂ advF eps₂ epsF e₂ eF
  obtain ⟨h1, h2⟩ := deployed_det_euf_cma_advq G' g' hg ptLimbs hlen hpt skLimbs adv qS qH hQ hD
  have hcard : qS < Fintype.card (Msg (Fin p)) := by
    simpa [Msg, Fintype.card_fun, Fintype.card_fin] using hqS
  have hF := advq_le_skFinder (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen adv₂
    (fun pk => (hQ pk).2) hcard
  exact ⟨h1.trans (add_le_add le_rfl (by gcongr)), h2,
    deployed_euf_cma_keyprefixed_trunc G' g' hg ptLimbs hlen hpt advF qS (qH + 1)
      (romQueryBound_skFinder (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs adv₂ hQ)⟩

end trunc

end Wallet.Refine.SkFinder
