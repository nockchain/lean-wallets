import Wallet.Tx.WireEufDom
import Wallet.Tx.WireEufLog

/-! # Domain-restricted EUF-CMA wire advantage bound (crux step (B))

`SignatureAlg.Wire.unforgeableAdvantage_le_dom` is the domain-restricted analogue of
`SignatureAlg.Wire.unforgeableAdvantage_le`: the EUF-CMA advantage of a wire adversary is dominated
by that of the structured reduction `reduceU` when the message encoding `message` is injective only
on a **canonical domain** `Canon` (not globally), provided the adversary only ever **forges** and
**signs** canonical messages.  The full transport needs this form because
`msgOf : List ℕ → Msg (Fin p)` is injective only on `Digest5`-shaped limb lists, never globally.

The proof mirrors `prEvent_unforgeableExperiment_le` but swaps the pointwise monotonicity step at
the signing run for the support-aware `prEvent_bind_mono_of_forall_le_of_support`, so that at the
forgery check it can feed two facts read off the run's support into `fresh_msg_dom`:

* the forged message is `Canon` — `fst_mem_support_runWithSigningOracle` carries the run's output
  back to the adversary's output support, where `hforge` applies;
* every signing-log entry is `Canon` — `holds_log_canon_run` (a `runWithSigningOracle` wrapper around
  `holds_log_canon`) propagates the adversary's canonical-query constraint into the log.
-/

set_option autoImplicit false

open OracleSpec OracleComp SignatureAlg MeasureTheory
open scoped ENNReal

namespace SignatureAlg.Wire

variable {ι : Type} {spec : OracleSpec ι} {M E PK WPK SK S WS : Type}

/-- The output of a `runWithSigningOracle` run is reachable by the underlying program: simulating a
signing oracle can only shrink the first-component support. -/
theorem fst_mem_support_runWithSigningOracle
    (sigAlg : SignatureAlg (OracleComp spec) M PK SK S) (pk : PK) (sk : SK)
    {α : Type} (oa : OracleComp (spec + (M →ₒ S)) α) {w : α × QueryLog (M →ₒ S)}
    (hw : w ∈ support (sigAlg.runWithSigningOracle pk sk oa)) : w.1 ∈ support oa := by
  rw [runWithSigningOracle_def] at hw
  induction oa using OracleComp.inductionOn generalizing w with
  | pure x => simp_all [simulateQ_pure]
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', mem_support_bind_iff] at hw
    obtain ⟨⟨u, w₁⟩, h₁, h₂⟩ := hw
    simp only [support_map, Set.mem_image] at h₂
    obtain ⟨⟨a, w₂⟩, ha, rfl⟩ := h₂
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query t u, ih u (w := (a, w₂)) ha⟩

/-- **Canonical signing-log invariant for a full signing-oracle run.**  The `runWithSigningOracle`
wrapper around `holds_log_canon`: an invariant `I` on the signing log and ambient state, preserved by
every allowed ambient step and by every run of signing on a `Canon` message, holds of the whole
transcript's log when the adversary only signs `Canon` messages. -/
theorem holds_log_canon_run {σ : Type}
    (so : QueryImpl spec (StateT σ ProbComp)) (sigAlg : SignatureAlg (OracleComp spec) M PK SK S)
    (pk : PK) (sk : SK) {allowed : ι → Prop} {Canon : M → Prop} (I : QueryLog (M →ₒ S) → σ → Prop)
    (hamb : ∀ t, allowed t → ∀ log s, I log s → ∀ z ∈ support ((so t).run s), I log z.2)
    (hsign : ∀ msg, Canon msg → ∀ log s, I log s →
      ∀ z ∈ support ((simulateQ so (sigAlg.sign pk sk msg)).run s), I (log ++ [⟨msg, z.1⟩]) z.2)
    {α : Type} {oa : OracleComp (spec + (M →ₒ S)) α}
    (hoa : AllQueriesSatisfy oa (Sum.elim allowed Canon)) {s₀ : σ} (h₀ : I [] s₀)
    {z : (α × QueryLog (M →ₒ S)) × σ}
    (hz : z ∈ support ((simulateQ so (sigAlg.runWithSigningOracle pk sk oa)).run s₀)) :
    I z.1.2 z.2 := by
  simpa only [List.nil_append] using
    holds_log_canon so (sigAlg.sign pk sk) I hamb hsign hoa h₀ hz

open scoped Classical in
/-- **Domain-restricted EUF-CMA wire transport under a stateful oracle interpretation.**  When
`message` is injective on `Canon`, and the adversary only forges and signs `Canon` messages, the wire
game's forging probability is at most that of the structured reduction. -/
theorem prEvent_unforgeableExperiment_le_dom {Canon : E → Prop}
    (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (message : E → M) (hinj : ∀ a b, Canon a → Canon b → message a = message b → a = b)
    (pk : CanonicalEncoding PK WPK) (sig : CanonicalEncoding S WS)
    (adv : UnforgeableAdversary (scheme alg message pk sig))
    (hforge : ∀ k, ∀ x ∈ support (adv.main k), Canon x.1)
    (hquery : ∀ k, AllQueriesSatisfy (adv.main k) (Sum.elim (fun _ => True) Canon))
    {σ : Type} (so : QueryImpl spec (StateT σ ProbComp)) (state : σ) :
    Pr{let z ← (simulateQ so (unforgeableExperiment adv)).run state}[z.1 = true] ≤
      Pr{let z ← (simulateQ so
        (unforgeableExperiment (reduceU alg message pk sig adv))).run state}[z.1 = true] := by
  classical
  rw [unforgeableExperiment_reduce]
  simp only [unforgeableExperiment, scheme, simulateQ_bind, StateT.run_bind, bind_map_left]
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨key, sk⟩, st⟩
  apply prEvent_bind_mono_of_forall_le_of_support
  rintro ⟨⟨⟨msg, raw⟩, log⟩, st'⟩ hmem
  -- Fact 2: every logged message is `Canon`.
  have hlog : ∀ e ∈ log, Canon e.1 := by
    have := holds_log_canon_run (Canon := Canon) so _ (pk.encode key) sk
      (fun l _ => ∀ e ∈ l, Canon e.1)
      (fun t _ l s h z _ => h)
      (fun m hm l s h z _ e he => by
        rcases List.mem_append.1 he with he | he
        · exact h e he
        · rw [List.mem_singleton] at he; subst he; exact hm)
      (hquery (pk.encode key)) (by intro e he; simp at he) hmem
    exact this
  -- Fact 1: the forged message is `Canon`.
  set S0 : SignatureAlg (OracleComp spec) E WPK SK WS :=
    { keygen := (fun keys => (pk.encode keys.1, keys.2)) <$> alg.keygen,
      sign := fun key sk msg => sig.encode <$> alg.sign (pk.read key) sk (message msg),
      verify := fun key msg raw =>
        match pk.decode key, sig.decode raw with
        | some key, some s => alg.verify key (message msg) s
        | _, _ => pure false } with hS0
  have hrun' : ((msg, raw), log) ∈ support
      ((simulateQ so (S0.runWithSigningOracle (pk.encode key) sk (adv.main (pk.encode key)))).run' st) := by
    rw [StateT.run'_eq, support_map]
    exact Set.mem_image_of_mem Prod.fst hmem
  have hout1 := support_simulateQ_run'_subset so
    (S0.runWithSigningOracle (pk.encode key) sk (adv.main (pk.encode key))) st hrun'
  have hforge_msg := fst_mem_support_runWithSigningOracle S0 (pk.encode key) sk
    (adv.main (pk.encode key)) hout1
  have hmsg : Canon msg := hforge (pk.encode key) (msg, raw) hforge_msg
  -- The forgery check, now discharged by the domain-restricted freshness lemma.
  simp only [CanonicalEncoding.decode_encode]
  cases hd : sig.decode raw with
  | none => simp [simulateQ_pure, StateT.run_pure]
  | some s =>
    have hr : sig.read raw = s := by simp [CanonicalEncoding.read, hd]
    simp only [hr]
    apply prEvent_bind_mono_of_forall_le
    rintro ⟨verified, st''⟩
    simp only [simulateQ_pure, StateT.run_pure, prEvent_pure, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, QueryLog.wasQueried_eq_decide_mem_map_fst]
    by_cases hf : msg ∈ log.map (fun e => e.1)
    · simp [hf]
    · have ht := fresh_msg_dom message hinj sig log msg hmsg hlog hf
      simp [hf, ht]

/-- **Domain-restricted EUF-CMA wire advantage bound.**  The random-oracle-model version of
`prEvent_unforgeableExperiment_le_dom`: in the ROM over `hs`, the wire adversary's EUF-CMA advantage
is at most that of its structured reduction `reduceU`, given canonical injectivity of `message` and a
canonical adversary. -/
theorem unforgeableAdvantage_le_dom {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ t, SampleableType (hs.Range t)]
    {Canon : E → Prop}
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (message : E → M) (hinj : ∀ a b, Canon a → Canon b → message a = message b → a = b)
    (pk : CanonicalEncoding PK WPK) (sig : CanonicalEncoding S WS)
    (adv : UnforgeableAdversary (scheme alg message pk sig))
    (hforge : ∀ k, ∀ x ∈ support (adv.main k), Canon x.1)
    (hquery : ∀ k, AllQueriesSatisfy (adv.main k) (Sum.elim (fun _ => True) Canon)) :
    unforgeableAdvantage (ProbCompRuntime.rom hs) adv ≤
      unforgeableAdvantage (ProbCompRuntime.rom hs)
        (reduceU alg message pk sig adv) := by
  let : MeasurableSpace (Bool × hs.QueryCache) := ⊤
  have h := prEvent_unforgeableExperiment_le_dom alg message hinj pk sig adv hforge hquery
    (romImpl hs) (∅ : hs.QueryCache)
  rw [SignatureAlg.unforgeableAdvantage, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  simp only [StateT.run'_eq, evalDist_map_of_discrete,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  simpa only [prEvent_eq_evalDist_of_discrete, Set.preimage, Set.mem_singleton_iff] using h

end SignatureAlg.Wire
