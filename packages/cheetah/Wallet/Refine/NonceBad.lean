import Wallet.Refine.DetEuf

/-!
# `BAD` is an adversary event (nonce reduction, first half)

In a world whose signer draws its nonce from a sampler and then queries only challenge points
(`limbs`, 29 limbs), every cache entry off the challenge points comes from a hash query of the
adversary program (the adversary followed by the experiment's verification of its forgery,
`postMain`; verification also queries challenge points only). Formally:

* `enc_run_keeps`: a run of the limb encoding of a typed computation leaves every cache entry off
  the challenge points unchanged;
* `logged_inv`: along the fused run extended by the log of the adversary program's limb-list
  queries (`hashAux`), every entry off the challenge points is in that log;
* `bad_le_adv_queried`: for any scheme that signs as `ns >>= limbBody` with the keys of
  `deployedLimb` (both W1 = `freshNonce` and W2 = `deployedLimb`), the probability of
  `P ∨ BAD` on the transcript and final cache is at most that of `P ∨ ADVQ` in the logged
  experiment `loggedExp`, where `ADVQ` = the adversary program queried
  `nonceLimbs pk m (skLimbs sk)` for the true key and some `m`;
* `deployed_det_euf_cma_advq`: `deployed_det_euf_cma` with `Pr[BAD | W1]` replaced by
  `ρ ^ qS · Pr[ADVQ | W2]` (max-ratio hop on the event `BAD`, then `bad_le_adv_queried` in W2).

The key-recovery bound on `Pr[ADVQ | W2]` (`skFinder`) is in `Wallet/Refine/SkFinder.lean`.

## VCVio aae1c9cb lemmas used: `QueryImpl.extendState`, `OracleComp.extendState_run_proj_eq`,
`QueryImpl.mem_support_extendState_run_iff` (StateT/StateProjection.lean:316, :385, :336),
`OracleComp.simulateQ_run_preservesInv`, `prEvent_bind_mono_of_forall_le_of_support`,
`prEvent_mono_of_support` (EvalDist/ProbabilityBounds.lean:432, :397).
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.NonceBad

open Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio Wallet.Refine.Nonce
  Wallet.Refine.NonceShared

section keeps

variable {G L : Type} [DecidableEq L] (ptLimbs : G → List L) {Dig : Type} [SampleableType Dig]

theorem randomOracle_run_apply_of_ne {x y : List L} (hxy : x ≠ y)
    (c : (List L →ₒ Dig).QueryCache) :
    ∀ w ∈ support (((List L →ₒ Dig).randomOracle y).run c), w.2 x = c x := by
  intro w hw
  rw [randomOracle.run_eq] at hw
  rcases hcy : c y with _ | u <;> rw [hcy] at hw
  · simp only [support_bind, support_uniformSample, Set.mem_univ, support_pure,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨u, rfl⟩ := hw
    exact QueryCache.cacheQuery_of_ne _ _ hxy
  · simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw; rfl

/-- **The limb encoding touches only challenge points**: a run of the encoding of a typed
computation leaves every cache entry off the challenge points unchanged. -/
theorem enc_run_keeps {x : List L} (hx : ∀ t, limbs ptLimbs t ≠ x) {α : Type}
    (oa : OracleComp (unifSpec + (Pt G L →ₒ Dig)) α) (c : (List L →ₒ Dig).QueryCache) :
    ∀ z ∈ support ((simulateQ (List L →ₒ Dig).romImpl
        (simulateQ ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl) oa)).run c),
      z.2 x = c x := by
  rw [QueryImpl.simulateQ_compose (so' := (limbEncoding ptLimbs Dig).encodeImpl),
    RandomOracleEncoding.simulateQ_romImpl_simulateQ_encodeImpl,
    ← QueryImpl.simulateQ_compose (so' := (limbEncoding ptLimbs Dig).singleImpl)]
  refine OracleComp.simulateQ_run_preservesInv _ (fun c' => c' x = c x) ?_ oa c rfl
  rintro (n | q) c' hc' z hz
  · have hz' : z ∈ support (((List L →ₒ Dig).romImpl (.inl n)).run c') := hz
    exact (unifFwdImpl.snd_eq_of_mem_support_run n c' hz').symm ▸ hc'
  · simp only [QueryImpl.apply_compose, liftTypedImpl, simulateQ_HasQuery_query] at hz
    change z ∈ support (((limbEncoding ptLimbs Dig).singleHashImpl (.inl q)).run c') at hz
    rw [RandomOracleEncoding.singleHashImpl_inl_run, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact (randomOracle_run_apply_of_ne (y := limbs ptLimbs q) (hx q).symm c' w hw).trans hc'

end keeps

/-! ## The log of the adversary program's hash queries -/

section logged

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)
  (skLimbs : F → Fin 8 → L)

/-- Record each limb-list query of the adversary program; signing steps record nothing (the
signer's own queries happen inside the signing step). -/
def hashAux {F L Dig : Type} :
    (t : ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))).Domain) → St F L Dig →
      ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))).Range t → St F L Dig →
        List (List L) → List (List L)
  | .inl (.inr x), _, _, _, q => x :: q
  | _, _, _, _, q => q

/-- The fused handler of a scheme, extended by the adversary's hash-query log. -/
noncomputable abbrev HL (alg : SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F
    (F × F)) (pk : G) (sk : F) :=
  (fuse ((unifSpec + (List L →ₒ Dig)).passthrough + alg.signingOracle pk sk)
    (List L →ₒ Dig).romImpl).extendState hashAux

/-- Every cache entry off the challenge points is in the adversary's log. -/
def LogInv (s : St F L Dig × List (List L)) : Prop :=
  ∀ x, (∀ t, limbs ptLimbs t ≠ x) → (s.1.1 x).isSome → x ∈ s.2

theorem logged_inv (alg : SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F
    (F × F)) (ns : ProbComp F)
    (hsign : ∀ pk sk m, alg.sign pk sk m =
      (liftM ns : OracleComp (unifSpec + (List L →ₒ Dig)) F) >>=
        limbBody F G g encode ptLimbs pk sk m)
    (pk : G) (sk : F) {α : Type}
    (oa : OracleComp ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))) α)
    (s : St F L Dig × List (List L)) (hs : LogInv F G ptLimbs s) :
    ∀ z ∈ support ((simulateQ (HL F G alg pk sk) oa).run s), LogInv F G ptLimbs z.2 := by
  refine OracleComp.simulateQ_run_preservesInv _ _ ?_ oa s hs
  rintro t ⟨⟨c, log⟩, q⟩ hinv z hz x hx hzx
  rw [QueryImpl.mem_support_extendState_run_iff] at hz
  obtain ⟨hz1, hz2⟩ := hz
  rcases t with (n | y) | m
  · rw [fuse_inl_run, support_map] at hz1
    obtain ⟨w, hw, hwz⟩ := hz1
    obtain ⟨-, hw2⟩ := Prod.mk.inj hwz
    rw [hz2]
    rw [← hw2] at hzx
    have hwc : w.2 = c := unifFwdImpl.snd_eq_of_mem_support_run n c hw
    simp only [hwc] at hzx
    exact hinv x hx hzx
  · rw [fuse_inl_run, support_map] at hz1
    obtain ⟨w, hw, hwz⟩ := hz1
    obtain ⟨-, hw2⟩ := Prod.mk.inj hwz
    rw [hz2]
    rw [← hw2] at hzx
    by_cases hxy : x = y
    · exact hxy ▸ List.mem_cons_self
    · refine List.mem_cons_of_mem _ (hinv x hx ?_)
      have hw' : w ∈ support (((List L →ₒ Dig).randomOracle y).run c) := hw
      rwa [randomOracle_run_apply_of_ne hxy c w hw'] at hzx
  · rw [fuse_inr_run, support_map] at hz1
    obtain ⟨w, hw, hwz⟩ := hz1
    obtain ⟨-, hw2⟩ := Prod.mk.inj hwz
    rw [hz2]
    rw [← hw2] at hzx
    simp only [hsign, simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run, bind_map_left,
      mem_support_bind_iff] at hw
    obtain ⟨r, -, hw⟩ := hw
    refine hinv x hx ?_
    rwa [enc_run_keeps ptLimbs hx _ c w hw] at hzx

/-- The experiment with the adversary program's hash-query log: transcript, final cache, log. -/
noncomputable def loggedExp
    (alg : SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F (F × F))
    (main : G → OracleComp ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))) (Msg L × (F × F))) :
    ProbComp (UnforgeableTranscript (Msg L) G F (F × F) × (List L →ₒ Dig).QueryCache ×
      List (List L)) :=
  (simulateQ (List L →ₒ Dig).romImpl alg.keygen).run ∅ >>= fun k =>
    (fun z => ((⟨k.1.1, k.1.2, z.2.1.2, z.1.1.1, z.1.1.2, z.1.2⟩ :
        UnforgeableTranscript (Msg L) G F (F × F)), z.2.1.1, z.2.2)) <$>
      (simulateQ (HL F G alg k.1.1 k.1.2) (postMain alg k.1.1 main)).run ((k.2, []), [])

/-- Key generation of `deployedLimb` leaves no entry off the challenge points. -/
theorem keygen_keeps {x : List L} (hx : ∀ t, limbs ptLimbs t ≠ x) :
    ∀ k ∈ support ((simulateQ (List L →ₒ Dig).romImpl
      (deployedLimb F G g encode ptLimbs).keygen).run ∅), k.2 x = none :=
  fun k hk => enc_run_keeps ptLimbs hx _ ∅ k hk

/-- **`BAD` is an adversary event.** For a scheme with the keys of `deployedLimb` that signs as
`ns >>= limbBody`, an event `P` or `BAD` (the final cache answers a nonce point of the true key)
has probability at most `P` or `ADVQ` (the adversary program queried such a nonce point) in the
logged experiment. -/
theorem bad_le_adv_queried (hlen : ∀ x, (ptLimbs x).length = 12)
    (alg : SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F (F × F))
    (ns : ProbComp F)
    (hsign : ∀ pk sk m, alg.sign pk sk m =
      (liftM ns : OracleComp (unifSpec + (List L →ₒ Dig)) F) >>=
        limbBody F G g encode ptLimbs pk sk m)
    (hkey : alg.keygen = (deployedLimb F G g encode ptLimbs).keygen)
    (main : G → OracleComp ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))) (Msg L × (F × F)))
    (P : UnforgeableTranscript (Msg L) G F (F × F) × (List L →ₒ Dig).QueryCache → Prop) :
    Pr{let z ← (simulateQ (List L →ₒ Dig).romImpl
        (unforgeableTranscriptExperiment (sigAlg := alg) ⟨main⟩)).run ∅}[
        P z ∨ ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome] ≤
      Pr{let z ← loggedExp F G alg main}[
        P (z.1, z.2.1) ∨ ∃ m, nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk) ∈ z.2.2] := by
  rw [experiment_eq, loggedExp]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun k hk => ?_
  rw [prEvent_map, prEvent_map, ← OracleComp.extendState_run_proj_eq _ hashAux _ _ [],
    prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
  rcases h with h | ⟨m, hm⟩
  · exact Or.inl h
  · refine Or.inr ⟨m, ?_⟩
    have hx : ∀ t, limbs ptLimbs t ≠ nonceLimbs ptLimbs k.1.1 m (skLimbs k.1.2) :=
      fun t h => nonceLimbs_ne_limbs ptLimbs hlen _ m _ t h.symm
    refine logged_inv F G g encode ptLimbs alg ns hsign k.1.1 k.1.2 _ ((k.2, []), [])
      (fun x hx' hkx => ?_) z hz _ hx hm
    rw [hkey] at hk
    rw [keygen_keeps F G g encode ptLimbs hx' k hk] at hkx
    exact absurd hkx (by simp)

end logged

/-! ## The composed bound with `Pr[ADVQ | W2]` -/

section trunc

open Wallet.Cheetah Wallet.Cheetah.Curve DiffieHellman

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

variable (G' : Type) [SampleableType (ZMod n)]
  [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
  [SampleableType Wallet.Refine.Dig]

/-- **`Pr[BAD | W1] ≤ ρ ^ qS · Pr[ADVQ | W2]`**: the max-ratio hop on the event `BAD`, then
`bad_le_adv_queried` in the uniform-nonce world `deployedLimb`. -/
theorem bad_W1_le [Fact (Nat.Prime n)] (g' : G') (ptLimbs : G' → List (Fin p))
    (hlen : ∀ x, (ptLimbs x).length = 12) (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))
    (qH qS : ℕ) (hQ : adv.RomQueryBound qH qS) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment
          (sigAlg := freshNonce (ZMod n) G' g' Wallet.Refine.encode ptLimbs) ⟨adv.main⟩)).run ∅}[
        ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome] ≤
      Nonce.rho ^ qS *
        Pr{let z ← loggedExp (ZMod n) G'
                    (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) adv.main}[
        ∃ m, nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk) ∈ z.2.2] := by
  refine (max_ratio_trunc G' g' ptLimbs adv qH qS hQ
    (fun z => ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome)).trans ?_
  gcongr
  refine le_trans (prEvent_mono _ _ (fun z => False ∨
    ∃ m, (z.2 (nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk))).isSome) fun z h => Or.inr h) ?_
  refine (bad_le_adv_queried (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs hlen
    (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) ($ᵗ ZMod n)
    (sign_deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) rfl adv.main
    (fun _ => False)).trans (prEvent_mono _ _ _ fun z h => h.resolve_left id)

/-- **EUF-CMA of the deployed deterministic-nonce scheme, with `BAD` moved to W2 as an adversary
event.** As `DetEuf.deployed_det_euf_cma`, with
`ε₀ ≤ ρ ^ qS · ε₂ + ρ ^ qS · Pr[ADVQ | W2]`, where `ADVQ` = the adversary program (the forger
followed by verification of its forgery) queried `nonceLimbs pk m (skLimbs sk)` for the true
key, in the uniform-nonce scheme `deployedLimb`. -/
theorem deployed_det_euf_cma_advq [Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (hpt : Function.Injective ptLimbs) (skLimbs : ZMod n → Fin 8 → Fin p)
    (adv : UnforgeableAdversary
      (deployedDet (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk)) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv₂
    let eps := eps₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ≤
        Nonce.rho ^ qS * eps₂ + Nonce.rho ^ qS *
          Pr{let z ← loggedExp (ZMod n) G'
                      (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) adv.main}[
            ∃ m, nonceLimbs ptLimbs z.1.pk m (skLimbs z.1.sk) ∈ z.2.2] ∧
      eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs adv₂).main⟩) (qH + qS))}[
              x = true] := by
  intro adv₂ eps₂ eps
  obtain ⟨h1, h2⟩ := Wallet.Refine.DetEuf.deployed_det_euf_cma G' g' hg ptLimbs hlen hpt skLimbs
    adv qS qH hQ hD
  exact ⟨h1.trans (add_le_add le_rfl (bad_W1_le G' g' ptLimbs hlen skLimbs adv₂ qH qS hQ)), h2⟩

end trunc

end Wallet.Refine.NonceBad
