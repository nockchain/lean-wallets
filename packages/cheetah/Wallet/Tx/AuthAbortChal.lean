import Wallet.Tx.AuthAbortHop
import Wallet.Tx.AuthAbortNonce
import Wallet.Tx.LiftRouting
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshAnswer

/-! # chal=0 ∨ s=0 abort bound (transport, step C) — cache-predicate route

`abortChalS_le`: in the W1 run `freshRun`, `Pr[chal = 0 ∨ s = 0 in the signing log] ≤ (qH + qS) · 6/p⁴`.
Keygen is pulled out generically (`prEvent_keygen_bind_le`), verify is dropped (the log is fixed
before it), and the log event implies `badCache` of the signing run
(`holds_of_mem_support_run_runWithSigningOracle` + `signBad`), bounded by `rwso_badCache_le`. -/

set_option autoImplicit false
set_option maxRecDepth 40000

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Instance Wallet.Refine
open Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared Wallet.Refine.MaxRatio
open scoped ENNReal

namespace Wallet.Tx.Auth.AbortHop

variable [SampleableType Wallet.Refine.Dig]

/-- The W1 experiment program (adversary `main`, fresh-nonce signer). -/
noncomputable def expr (main : AdvMain) :
    OracleComp (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) Transcript :=
  unforgeableTranscriptExperiment
    (sigAlg := freshNonce (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G Wallet.Instance.g
      Wallet.Refine.encode Wallet.Instance.ptLimbs) ⟨main⟩

/-- The s=0/c=0 target condition on a random-oracle answer `d` at key `cell`. -/
def targetHit (cell : List (Fin p)) (d : Wallet.Refine.Dig) : Prop :=
  Wallet.Refine.encode d = 0 ∨
    ∃ (pk' : Wallet.Instance.G) (m' : Msg (Fin p)) (r' sk' : ZMod Wallet.Cheetah.Curve.n),
      cell = limbs Wallet.Instance.ptLimbs ((pk', m'), r' • Wallet.Instance.g) ∧
        pk' = sk' • Wallet.Instance.g ∧
        Wallet.Refine.encode d = -(r' * sk'⁻¹)

/-- The bad cache predicate: some cached cell carries a 0-challenge or 0-`s` answer. -/
def badCache (cache : (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache) : Prop :=
  ∃ cell d, cache cell = some d ∧ targetHit cell d

omit [SampleableType Wallet.Refine.Dig] in
/-- `¬ badCache ∅`: the empty cache has no cells. -/
theorem not_badCache_empty : ¬ badCache (∅ : (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache) := by
  rintro ⟨cell, d, hcell, -⟩
  rw [QueryCache.empty_apply] at hcell
  simp at hcell

/-- Per-cell target-hitting bound: a fresh uniform answer makes `badCache` fire with
probability at most `6/p⁴` (two targets, each `≤ 3/p⁴`). -/
theorem fresh_badCache_le (t : (List (Fin p) →ₒ Wallet.Refine.Dig).Domain)
    (c : (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache)
    (hc : ¬ badCache c) (ht : c t = none) :
    Pr{let u ← ($ᵗ (List (Fin p) →ₒ Wallet.Refine.Dig).Range t :
        ProbComp ((List (Fin p) →ₒ Wallet.Refine.Dig).Range t))}[
      badCache (c.cacheQuery t u)] ≤ (6 : ℝ≥0∞) / (p : ℝ≥0∞) ^ 4 := by
  have himp : ∀ u : Wallet.Refine.Dig, badCache (c.cacheQuery t u) → targetHit t u := by
    rintro u ⟨cell, d, hcell, htgt⟩
    by_cases hct : cell = t
    · subst hct
      rw [QueryCache.cacheQuery_self] at hcell
      obtain rfl : u = d := Option.some.inj hcell
      exact htgt
    · rw [QueryCache.cacheQuery_of_ne (cache := c) (t := t) u hct] at hcell
      exact absurd ⟨cell, d, hcell, htgt⟩ hc
  refine le_trans (prEvent_mono _ _ _ himp) ?_
  show Pr{let u ← ($ᵗ Wallet.Refine.Dig : ProbComp Wallet.Refine.Dig)}[
      Wallet.Refine.encode u = 0 ∨
        ∃ (pk' : Wallet.Instance.G) (m' : Msg (Fin p)) (r' sk' : ZMod Wallet.Cheetah.Curve.n),
          t = limbs Wallet.Instance.ptLimbs ((pk', m'), r' • Wallet.Instance.g) ∧
            pk' = sk' • Wallet.Instance.g ∧
            Wallet.Refine.encode u = -(r' * sk'⁻¹)] ≤ 6 / (p : ℝ≥0∞) ^ 4
  refine le_trans (prEvent_or_le _ _ _) ?_
  have e0 : Pr{let u ← ($ᵗ Wallet.Refine.Dig : ProbComp Wallet.Refine.Dig)}[
      Wallet.Refine.encode u = 0] ≤ 3 / (p : ℝ≥0∞) ^ 4 := Wallet.Tx.Auth.prEvent_encode_le 0
  have e1 : Pr{let u ← ($ᵗ Wallet.Refine.Dig : ProbComp Wallet.Refine.Dig)}[
      ∃ (pk' : Wallet.Instance.G) (m' : Msg (Fin p)) (r' sk' : ZMod Wallet.Cheetah.Curve.n),
        t = limbs Wallet.Instance.ptLimbs ((pk', m'), r' • Wallet.Instance.g) ∧
          pk' = sk' • Wallet.Instance.g ∧ Wallet.Refine.encode u = -(r' * sk'⁻¹)] ≤
      3 / (p : ℝ≥0∞) ^ 4 := by
    by_cases hex : ∃ (pk' : Wallet.Instance.G) (m' : Msg (Fin p))
        (r' sk' : ZMod Wallet.Cheetah.Curve.n),
        t = limbs Wallet.Instance.ptLimbs ((pk', m'), r' • Wallet.Instance.g) ∧
          pk' = sk' • Wallet.Instance.g
    · obtain ⟨pk₀, m₀, r₀, sk₀, ht0, hpk0⟩ := hex
      refine le_trans (prEvent_mono _ _ (fun u => Wallet.Refine.encode u = -(r₀ * sk₀⁻¹)) ?_)
        (Wallet.Tx.Auth.prEvent_encode_le _)
      rintro u ⟨pk', m', r', sk', ht', hpk', henc⟩
      have hlimb : ((pk', m'), r' • Wallet.Instance.g) = ((pk₀, m₀), r₀ • Wallet.Instance.g) :=
        limbs_injective Wallet.Instance.ptLimbs Wallet.Instance.ptLimbs_length
          Wallet.Instance.ptLimbs_injective (ht'.symm.trans ht0)
      have hr : r' • Wallet.Instance.g = r₀ • Wallet.Instance.g := congrArg Prod.snd hlimb
      have hr' : r' = r₀ := Wallet.Instance.smul_g_bijective.1 hr
      have hpkeq : pk' = pk₀ := congrArg (fun x => x.1.1) hlimb
      have hsk : sk' • Wallet.Instance.g = sk₀ • Wallet.Instance.g := by
        rw [← hpk', ← hpk0, hpkeq]
      have hsk' : sk' = sk₀ := Wallet.Instance.smul_g_bijective.1 hsk
      rw [henc, hr', hsk']
    · refine le_trans (prEvent_mono _ _ (fun _ => False) ?_) ?_
      · rintro u ⟨pk', m', r', sk', ht', hpk', -⟩
        exact hex ⟨pk', m', r', sk', ht', hpk'⟩
      · simp
  calc _ ≤ 3 / (p : ℝ≥0∞) ^ 4 + 3 / (p : ℝ≥0∞) ^ 4 := add_le_add e0 e1
    _ = 6 / (p : ℝ≥0∞) ^ 4 := by rw [← ENNReal.add_div]; norm_num

/-- **Single-sign characterization.** In the random-oracle run of one fresh-nonce signing step,
the challenge cell `limbs ((pk,m), r•g)` is cached with answer `d`, and the recorded signature is
`(encode d, r + encode d · sk)`. -/
theorem signBad (pk : Wallet.Instance.G) (sk : ZMod Wallet.Cheetah.Curve.n) (m : Msg (Fin p))
    (r : ZMod Wallet.Cheetah.Curve.n)
    (c : (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache)
    (z : (ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n) ×
      (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache)
    (hz : z ∈ support ((simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
      (limbBody (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G Wallet.Instance.g
        Wallet.Refine.encode Wallet.Instance.ptLimbs pk sk m r)).run c)) :
    ∃ d, z.2 (limbs Wallet.Instance.ptLimbs ((pk, m), r • Wallet.Instance.g)) = some d ∧
      z.1 = (Wallet.Refine.encode d, r + Wallet.Refine.encode d * sk) := by
  rw [limbBody_eq_map, simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [QueryImpl.simulateQ_compose
      (so' := (limbEncoding Wallet.Instance.ptLimbs Wallet.Refine.Dig).encodeImpl),
    RandomOracleEncoding.simulateQ_romImpl_simulateQ_encodeImpl,
    OracleComp.simulateQ_liftTypedImpl, liftComp_map, simulateQ_map,
    StateT.run_map, support_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  refine ⟨y.1, ?_, rfl⟩
  show y.2 (limbs Wallet.Instance.ptLimbs ((pk, m), r • Wallet.Instance.g)) = some y.1
  simp only [RandomOracleEncoding.singleImpl, OracleComp.liftComp_eq_liftM,
    HasQuery.instOfMonadLift_query] at hy
  rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_right_query,
    Wallet.Tx.LiftRouting.simulateQ_add_left_congrLift_liftM_query_inr,
    RandomOracleEncoding.singleHashImpl_inl_run, support_map] at hy
  obtain ⟨w', hw', rfl⟩ := hy
  have henc : (limbEncoding Wallet.Instance.ptLimbs Wallet.Refine.Dig).encode
      ((pk, m), r • Wallet.Instance.g) = limbs Wallet.Instance.ptLimbs ((pk, m), r • Wallet.Instance.g) :=
    rfl
  rw [henc] at hw'
  show w'.2 (limbs Wallet.Instance.ptLimbs ((pk, m), r • Wallet.Instance.g)) = some w'.1
  rcases hcx : c (limbs Wallet.Instance.ptLimbs ((pk, m), r • Wallet.Instance.g)) with _ | u
  · rw [randomOracle.run_eq, hcx] at hw'
    simp only [support_bind, support_uniformSample, Set.mem_univ, support_pure,
      Set.iUnion_true, Set.mem_iUnion, Set.mem_singleton_iff] at hw'
    obtain ⟨u, rfl⟩ := hw'
    exact QueryCache.cacheQuery_self c _ u
  · rw [randomOracle.run_eq, hcx] at hw'
    simp only [support_pure, Set.mem_singleton_iff] at hw'
    subst hw'
    exact hcx

omit [SampleableType Wallet.Refine.Dig] in
/-- Monotonicity of `badCache` under cache extension (preserving cached values). -/
theorem badCache_mono {c c' : (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache}
    (h : ∀ cell d, c cell = some d → c' cell = some d) (hb : badCache c) : badCache c' := by
  obtain ⟨cell, d, hcell, htgt⟩ := hb
  exact ⟨cell, d, h cell d hcell, htgt⟩

theorem sixDivPpow_ne_top : (6 : ℝ≥0∞) / (p : ℝ≥0∞) ^ 4 ≠ ⊤ := by
  apply ENNReal.div_ne_top (by norm_num)
  have hp : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast p_pos.ne'
  exact pow_ne_zero 4 hp

/-- **AUX (count).** The per-key signing run (no key generation) makes at most `qH + qS` hash
queries: `qH` direct adversary hash queries (`IsHashQuery` from `hQ`) plus one per signing query
(`qS`), the signer's challenge query.  Via
`Tagged.isQueryBoundP_runWithSigningOracle_simulateQ_addLift` threaded through `hQ`.  Stated over
`runWithSigningOracle` (not the full experiment) so key generation's `ZMod n` sampling never
forces whnf. -/
theorem rwso_isQueryBound (main : AdvMain) (pk : G) (sk : ZMod n) (qH qS : ℕ)
    (hQ : (⟨main⟩ : UnforgeableAdversary (freshNonce (ZMod n) G g encode ptLimbs)).RomQueryBound qH qS) :
    IsQueryBoundP ((freshNonce (ZMod n) G g encode ptLimbs).runWithSigningOracle pk sk (main pk))
      (fun t => t.isRight = true) (qH + qS) := by
  have H := SignatureAlg.isQueryBoundP_runWithSigningOracle_simulateQ_addLift
    (freshNonce (ZMod n) G g encode ptLimbs) pk sk
    (QueryImpl.id' (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)))
    (p := fun t => IsHashQuery (hs := List (Fin p) →ₒ Wallet.Refine.Dig) (M := Msg (Fin p))
      (S := ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n) t ∨
      IsSignQuery (hs := List (Fin p) →ₒ Wallet.Refine.Dig) (M := Msg (Fin p))
      (S := ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n) t)
    (q := fun t => t.isRight = true)
    (IsQueryBoundP.or (hQ pk).1 (hQ pk).2) ?_ ?_ ?_ ?_
  · convert H using 3
    rw [← UnforgeableAdversary.mapOracles_main
      (sigAlg' := freshNonce (ZMod n) G g encode ptLimbs)
      (QueryImpl.id' (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)))
      (⟨main⟩ : UnforgeableAdversary (freshNonce (ZMod n) G g encode ptLimbs)) pk,
      UnforgeableAdversary.mapOracles_id'_main]
  · intro t _
    rw [QueryImpl.id'_apply, isQueryBoundP_query_iff]
    exact fun _ => Nat.one_pos
  · intro t ht
    rw [QueryImpl.id'_apply, isQueryBoundP_query_iff]
    intro hr
    cases t with
    | inl n => simp at hr
    | inr x => exact (ht (Or.inl trivial)).elim
  · intro msg _
    have hlb : ∀ r, IsQueryBoundP (limbBody (ZMod n) G g encode ptLimbs pk sk msg r)
        (fun t => t.isRight = true) 1 := by
      intro r
      rw [limbBody]
      refine IsQueryBoundP.simulateQ_of_step (p := fun _ => True) ?_ (fun t _ => ?_)
        (fun t ht => absurd trivial ht)
      · exact isQueryBoundP_bind (p := fun _ => True) (n := 1) (m := 0)
          (by rw [HasQuery.instOfMonadLift_query, OracleComp.liftM_eq_liftM_liftM,
            OracleQuery.liftM_add_right_query, isQueryBoundP_query_iff]; exact fun _ => Nat.one_pos)
          (fun _ _ => isQueryBoundP_pure _ _ 0)
      · rw [QueryImpl.apply_compose]
        cases t with
        | inl nn =>
          simp only [liftTypedImpl, simulateQ_HasQuery_query, RandomOracleEncoding.encodeImpl]
          rw [HasQuery.instOfMonadLift_query, isQueryBoundP_query_iff]
          exact fun _ => Nat.one_pos
        | inr t₀ =>
          simp only [liftTypedImpl, simulateQ_HasQuery_query, RandomOracleEncoding.encodeImpl,
            isQueryBoundP_map_iff]
          rw [HasQuery.instOfMonadLift_query, isQueryBoundP_query_iff]
          exact fun _ => Nat.one_pos
    exact (isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) (fun r _ => hlb r)).mono (by omega)
  · intro msg hmsg
    exact absurd (Or.inr trivial) hmsg

/-- **The per-key fresh-answer bound.**  For any key, the probability that the pre-verify signing
run ends with a `badCache` cell is at most `(qH + qS) · 6/p⁴` — the cache-predicate route
(`prEvent_run_le_of_fresh_bound_of_isQueryBoundP`) with the per-cell two-target bound
`fresh_badCache_le` and the `qH + qS` hash-query count. -/
theorem rwso_badCache_le (main : AdvMain) (pk : G) (sk : ZMod n) (qH qS : ℕ)
    (hQ : (⟨main⟩ : UnforgeableAdversary (freshNonce (ZMod n) G g encode ptLimbs)).RomQueryBound qH qS) :
    Pr{let w ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        ((freshNonce (ZMod n) G g encode ptLimbs).runWithSigningOracle pk sk (main pk))).run ∅}[
      badCache w.2] ≤ ((qH : ℝ≥0∞) + qS) * (6 / (p : ℝ≥0∞) ^ 4) := by
  have h := prEvent_run_le_of_fresh_bound_of_isQueryBoundP (spec := List (Fin p) →ₒ Wallet.Refine.Dig)
    badCache not_badCache_empty (6 / (p : ℝ≥0∞) ^ 4) sixDivPpow_ne_top fresh_badCache_le _
    (rwso_isQueryBound main pk sk qH qS hQ)
  rwa [Nat.cast_add] at h

section keygenGen

variable (F₀ : Type) [Field F₀] [SampleableType F₀] [Fintype F₀] [DecidableEq F₀]
variable (G₀ : Type) [AddCommGroup G₀] [Module F₀ G₀] [SampleableType G₀] [DecidableEq G₀]
variable {Dig₀ : Type} [SampleableType Dig₀]
variable (g₀ : G₀) (encode₀ : Dig₀ → F₀) {L₀ : Type} [DecidableEq L₀] (ptLimbs₀ : G₀ → List L₀)

omit [SampleableType Wallet.Refine.Dig] in
/-- **Keygen pull-out.**  Key generation makes no random-oracle query, so from the empty cache it
leaves the cache empty and outputs `(sk • g, sk)` with `sk ≠ 0`; an event after it is bounded by
a bound at every such key.  Stated generically over the field so the nonzero-key sampling is never
unfolded (no keygen-support hypothesis appears at the concrete field). -/
theorem prEvent_keygen_bind_le {β : Type}
    (f : (G₀ × F₀) × (List L₀ →ₒ Dig₀).QueryCache → ProbComp β) (q : β → Prop) (ε : ℝ≥0∞)
    (hf : ∀ sk : F₀, sk ≠ 0 → Pr{let y ← f ((sk • g₀, sk), ∅)}[q y] ≤ ε) :
    Pr{let y ← (simulateQ (List L₀ →ₒ Dig₀).romImpl
      (freshNonce F₀ G₀ g₀ encode₀ ptLimbs₀).keygen).run ∅ >>= f}[q y] ≤ ε := by
  have h : (freshNonce F₀ G₀ g₀ encode₀ ptLimbs₀).keygen =
      (liftM ((fun sk : {x : F₀ // x ≠ 0} => (sk.1 • g₀, sk.1)) <$> ($ᵗ {x : F₀ // x ≠ 0})) :
        OracleComp (unifSpec + (List L₀ →ₒ Dig₀)) _) :=
    simulateQ_enc_liftM G₀ ptLimbs₀
      ((fun sk : {x : F₀ // x ≠ 0} => (sk.1 • g₀, sk.1)) <$> ($ᵗ {x : F₀ // x ≠ 0}))
  rw [h, simulateQ_romImpl_liftM_run, bind_map_left, bind_map_left]
  exact prEvent_bind_le_of_forall_le _ _ q fun sk => hf sk.1 sk.2

end keygenGen

/-- A run of the lazy random oracle only extends its cache. -/
theorem rom_le {α : Type} (oa : OracleComp (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) α)
    (s : (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache)
    (z : α × (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache)
    (hz : z ∈ support ((simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl oa).run s)) :
    s ≤ z.2 :=
  OracleComp.le_snd_of_mem_support_run_unifFwdImpl_add_withCaching uniformSampleImpl oa hz

/-- One step of the lazy random oracle only extends its cache. -/
theorem rom_step_le (t : (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)).Domain)
    (s : (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache)
    (z : (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)).Range t ×
      (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache)
    (hz : z ∈ support (((List (Fin p) →ₒ Wallet.Refine.Dig).romImpl t).run s)) :
    s ≤ z.2 := by
  refine rom_le (liftM ((unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)).query t)) s z ?_
  rwa [simulateQ_spec_query]

theorem abortChalS_le (main : AdvMain) (qH qS : ℕ)
    (hQ : (⟨main⟩ : UnforgeableAdversary (freshNonce (ZMod n) G g encode ptLimbs)).RomQueryBound qH qS) :
    Pr{let z ← freshRun main}[abortChalS z] ≤ ((qH : ℝ≥0∞) + qS) * (6 / (p : ℝ≥0∞) ^ 4) := by
  rw [freshRun, unforgeableTranscriptExperiment_def]
  simp only [simulateQ_bind, StateT.run_bind]
  refine prEvent_keygen_bind_le (ZMod n) G g encode ptLimbs _ abortChalS _ (fun sk hsk => ?_)
  dsimp only
  have hinv : ∀ w ∈ support ((simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
      ((freshNonce (ZMod n) G g encode ptLimbs).runWithSigningOracle (sk • g) sk (main (sk • g)))).run
        ∅),
      (∃ e ∈ w.1.2, e.2.1 = 0 ∨ e.2.2 = 0) → badCache w.2 := by
    intro w hw
    refine holds_of_mem_support_run_runWithSigningOracle
      (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl (freshNonce (ZMod n) G g encode ptLimbs)
      (sk • g) sk (allowed := fun _ => True)
      (fun log s => (∃ e ∈ log, e.2.1 = 0 ∨ e.2.2 = 0) → badCache s) ?_ ?_
      (allQueriesSatisfy_of_forall (fun t => by cases t <;> trivial) _) ?_ hw
    · intro t _ log s hI z hz hc
      exact badCache_mono (fun cell d h => rom_step_le t s z hz h) (hI hc)
    · intro msg log s hI z hz hc
      simp only [freshNonce, withNonce, simulateQ_bind, StateT.run_bind,
        simulateQ_romImpl_liftM_run, support_bind, Set.mem_iUnion] at hz
      obtain ⟨i, hi, hz⟩ := hz
      simp only [support_map, Set.mem_image] at hi
      obtain ⟨r, -, rfl⟩ := hi
      obtain ⟨d, hd, hz1⟩ := signBad (sk • g) sk msg r s z hz
      have hle := rom_le _ s z hz
      obtain ⟨e, he, hce⟩ := hc
      rcases List.mem_append.1 he with he | he
      · exact badCache_mono (fun cell d h => hle h) (hI ⟨e, he, hce⟩)
      · rw [List.mem_singleton] at he
        subst he
        refine ⟨_, d, hd, ?_⟩
        rw [hz1] at hce
        rcases hce with h0 | h0
        · exact Or.inl h0
        · refine Or.inr ⟨sk • g, msg, r, sk, rfl, rfl, ?_⟩
          have hmul : Wallet.Refine.encode d * sk = -r := by linear_combination h0
          calc Wallet.Refine.encode d = Wallet.Refine.encode d * sk * sk⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ hsk, mul_one]
            _ = -(r * sk⁻¹) := by rw [hmul, neg_mul]
    · rintro ⟨e, he, -⟩
      simp at he
  refine le_trans (prEvent_bind_le_prEvent_of_support _ _ (fun w => badCache w.2) _
    (fun w hw hnb => ?_)) (rwso_badCache_le main (sk • g) sk qH qS hQ)
  refine prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz habort => hnb (hinv w hw ?_))
  simp only [simulateQ_pure, StateT.run_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff] at hz
  obtain ⟨a, -, rfl⟩ := hz
  exact habort

end Wallet.Tx.Auth.AbortHop

#print axioms Wallet.Tx.Auth.AbortHop.abortChalS_le
