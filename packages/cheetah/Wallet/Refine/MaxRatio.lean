import Wallet.Refine.Nonce

/-!
# The max-ratio theorem for the nonce (nonce reduction step 1)

Step 1 of the corrected nonce reduction statement. Here `W1` is the signer whose nonce is `trunc d` for a
fresh uniform digest `d` per signing query, and `W2` is the signer with a uniform nonce
`r ∈ F` (the uniform-nonce scheme `deployedLimb`). For every event `E` of the EUF-CMA transcript and the
final random-oracle cache, and every adversary with at most `qS` signing queries:
`Pr[E | W1] ≤ ρ ^ qS · Pr[E | W2]`.

* `Dom c mx my`: domination with factor `c` on every event; `Dom.bind` multiplies the factors
  (`prEvent_bind_eq_lintegral_of_discrete` + `lintegral_smul_measure`). VCVio has
  `QueryImpl.DominatedUntilBad` only with factor 1.
* `Dom.map_uniform`: a pushforward of a uniform sample whose fibres have mass at most
  `c / |B|` is `c`-dominated by uniform on `B`; `dom_trunc`: at the deployed `trunc`, `c = ρ`.
* `experiment_dom` (generic): two schemes in the random-oracle model with the same key generation
  and verification, which sign as `ns₁ >>= body` and `ns₂ >>= body`: if `Dom c ns₁ ns₂` then the
  experiments are `c ^ qS`-dominated, by induction on the adversary with its signing-query bound.
* `withNonce`, `sign_deployedLimb`: the nonce-parametrised limb scheme; at a uniform nonce it signs
  exactly as `deployedLimb`.
* `max_ratio`, `max_ratio_trunc`: the theorem for `W1 = withNonce (encode <$> $ᵗ Dig)` against
  `W2 = deployedLimb`, generic and at the deployed parameters (`ρ = 3 n / p ^ 4 < 1.441`,
  `Nonce.rho_eq`, `Nonce.rho_bounds`).

Scope (labels): `W1` is not the deployed signer `W0` (nonce on the shared oracle); W0 versus W1 is
step 2 (bad event: a query at a nonce preimage of the true key; distinct signing messages).
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg MeasureTheory
open scoped ENNReal

namespace Wallet.Refine.MaxRatio

/-! ## Domination with a factor -/

/-- `mx` is dominated by `my` with factor `c`, on every event. -/
def Dom {α : Type} (c : ℝ≥0∞) (mx my : ProbComp α) : Prop :=
  ∀ p : α → Prop, Pr{let x ← mx}[p x] ≤ c * Pr{let x ← my}[p x]

namespace Dom

variable {α β : Type}

theorem refl (mx : ProbComp α) : Dom 1 mx mx := fun p => by rw [one_mul]

theorem mono {c c' : ℝ≥0∞} {mx my : ProbComp α} (h : Dom c mx my) (hc : c ≤ c') :
    Dom c' mx my :=
  fun p => (h p).trans (by gcongr)

theorem of_eq {c : ℝ≥0∞} (hc : 1 ≤ c) {mx my : ProbComp α} (h : mx = my) : Dom c mx my :=
  h ▸ (refl mx).mono hc

theorem map {c : ℝ≥0∞} {mx my : ProbComp α} (h : Dom c mx my) (f : α → β) :
    Dom c (f <$> mx) (f <$> my) :=
  fun p => by rw [prEvent_map, prEvent_map]; exact h _

/-- **Domination composes multiplicatively along a bind.** -/
theorem bind {c d : ℝ≥0∞} {mx my : ProbComp α} {f g : α → ProbComp β} (h : Dom c mx my)
    (hfg : ∀ x, Dom d (f x) (g x)) : Dom (c * d) (mx >>= f) (my >>= g) := by
  intro p
  let : MeasurableSpace α := ⊤
  have hμ : 𝒟[mx] ≤ c • 𝒟[my] := by
    refine Measure.le_iff.2 fun s _ => ?_
    have h1 := h (· ∈ s)
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete] at h1
    simpa [Measure.smul_apply, smul_eq_mul] using h1
  rw [prEvent_bind_eq_lintegral_of_discrete mx, prEvent_bind_eq_lintegral_of_discrete my]
  calc ∫⁻ x, Pr{let y ← f x}[p y] ∂𝒟[mx]
      ≤ ∫⁻ x, d * Pr{let y ← g x}[p y] ∂𝒟[mx] := lintegral_mono fun x => hfg x p
    _ = d * ∫⁻ x, Pr{let y ← g x}[p y] ∂𝒟[mx] := lintegral_const_mul _ Measurable.of_discrete
    _ ≤ d * ∫⁻ x, Pr{let y ← g x}[p y] ∂(c • 𝒟[my]) := by
        gcongr
    _ = c * d * ∫⁻ x, Pr{let y ← g x}[p y] ∂𝒟[my] := by
        rw [lintegral_smul_measure, smul_eq_mul]; ring

/-- **A pushforward of a uniform sample** whose fibres have mass at most `c / |B|` is
`c`-dominated by the uniform sample on `B`. -/
theorem map_uniform {A B : Type} [Fintype A] [Fintype B] [SampleableType A] [SampleableType B]
    [DecidableEq B] (f : A → B) (c : ℝ≥0∞)
    (hf : ∀ b, ((Finset.univ.filter fun a => f a = b).card : ℝ≥0∞) / Fintype.card A ≤
      c * (Fintype.card B : ℝ≥0∞)⁻¹) :
    Dom c (f <$> ($ᵗ A)) ($ᵗ B) := by
  classical
  intro p
  rw [prEvent_map, SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
  set T := Finset.univ.filter p
  have hcard : (Finset.univ.filter fun a => p (f a)).card ≤
      ∑ b ∈ T, (Finset.univ.filter fun a => f a = b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := T) (fun a ha => by simpa [T] using ha)]
    exact Finset.sum_le_sum fun b _ =>
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  calc ((Finset.univ.filter fun a => p (f a)).card : ℝ≥0∞) / Fintype.card A
      ≤ ((∑ b ∈ T, (Finset.univ.filter fun a => f a = b).card : ℕ) : ℝ≥0∞) / Fintype.card A := by
        gcongr
    _ = ∑ b ∈ T, ((Finset.univ.filter fun a => f a = b).card : ℝ≥0∞) / Fintype.card A := by
        push_cast; simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ _b ∈ T, c * (Fintype.card B : ℝ≥0∞)⁻¹ := Finset.sum_le_sum fun b _ => hf b
    _ = c * ((T.card : ℝ≥0∞) / Fintype.card B) := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring

end Dom

/-! ## Domination through the unforgeability experiment -/

section experiment

variable {ι : Type} {hs : OracleSpec ι} [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
  {M PK SK S N : Type}

/-- One step of the logged signing layer, run in the random-oracle model. -/
theorem run_query_bind {σ α : Type}
    (impl : QueryImpl ((unifSpec + hs) + (M →ₒ S))
      (WriterT (QueryLog (M →ₒ S)) (OracleComp (unifSpec + hs))))
    (so : QueryImpl (unifSpec + hs) (StateT σ ProbComp)) (t : ((unifSpec + hs) + (M →ₒ S)).Domain)
    (k : ((unifSpec + hs) + (M →ₒ S)).Range t → OracleComp ((unifSpec + hs) + (M →ₒ S)) α)
    (s : σ) :
    (simulateQ so (simulateQ impl (liftM (((unifSpec + hs) + (M →ₒ S)).query t) >>= k)).run).run s =
      (simulateQ so (impl t).run).run s >>= fun z =>
        (fun w => (Prod.map id (z.1.2 ++ ·) w.1, w.2)) <$>
          (simulateQ so (simulateQ impl (k z.1.1)).run).run z.2 := by
  rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind', simulateQ_bind, StateT.run_bind]
  refine bind_congr fun z => ?_
  rw [simulateQ_map, StateT.run_map]

variable (alg₁ alg₂ : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
  (ns₁ ns₂ : ProbComp N) (body : PK → SK → M → N → OracleComp (unifSpec + hs) S)

/-- The signing step, logged and run in the random-oracle model, draws the nonce first. -/
theorem signing_step_dom {c : ℝ≥0∞} (hns : Dom c ns₁ ns₂)
    (h₁ : ∀ pk sk m, alg₁.sign pk sk m = (liftM ns₁ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (h₂ : ∀ pk sk m, alg₂.sign pk sk m = (liftM ns₂ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (pk : PK) (sk : SK) (m : M) (s : hs.QueryCache) :
    Dom c ((simulateQ hs.romImpl ((alg₁.signingOracle pk sk m).run)).run s)
      ((simulateQ hs.romImpl ((alg₂.signingOracle pk sk m).run)).run s) := by
  simp only [signingOracle, QueryImpl.withLogging_apply, h₁, h₂, WriterT.run_bind',
    WriterT.run_monadLift', WriterT.run_tell, WriterT.run_pure', bind_assoc, map_bind,
    simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map, simulateQ_romImpl_liftM_run,
    bind_map_left]
  exact (hns.bind fun r => Dom.refl _).mono (by rw [mul_one])

/-- The signing run is `c ^ q`-dominated when the adversary makes at most `q` signing queries. -/
theorem run_dom {c : ℝ≥0∞} (hc : 1 ≤ c) (hns : Dom c ns₁ ns₂)
    (h₁ : ∀ pk sk m, alg₁.sign pk sk m = (liftM ns₁ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (h₂ : ∀ pk sk m, alg₂.sign pk sk m = (liftM ns₂ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (pk : PK) (sk : SK) {α : Type} (oa : OracleComp ((unifSpec + hs) + (M →ₒ S)) α) (q : ℕ)
    (hq : IsQueryBoundP oa (IsSignQuery (hs := hs) (M := M) (S := S)) q) (s : hs.QueryCache) :
    Dom (c ^ q) ((simulateQ hs.romImpl (alg₁.runWithSigningOracle pk sk oa)).run s)
      ((simulateQ hs.romImpl (alg₂.runWithSigningOracle pk sk oa)).run s) := by
  induction oa using OracleComp.inductionOn generalizing q s with
  | pure a =>
    exact Dom.of_eq (one_le_pow₀ hc) (by simp only [runWithSigningOracle, simulateQ_pure])
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [runWithSigningOracle] at ih ⊢
    rw [run_query_bind, run_query_bind]
    rcases t with u | m
    · have hstep : ((unifSpec + hs).passthrough + alg₁.signingOracle pk sk) (.inl u) =
          ((unifSpec + hs).passthrough + alg₂.signingOracle pk sk) (.inl u) := rfl
      rw [hstep]
      refine (Dom.bind (Dom.refl _) fun z => ?_).mono (le_of_eq (one_mul _))
      have hz : IsQueryBoundP (k z.1.1) (IsSignQuery (hs := hs) (M := M) (S := S)) q := by
        simpa [IsSignQuery] using hq.2 z.1.1
      exact Dom.map (ih z.1.1 q hz z.2) _
    · have hq0 : 0 < q := by simpa [IsSignQuery] using hq.1
      refine (Dom.bind (d := c ^ (q - 1)) (signing_step_dom alg₁ alg₂ ns₁ ns₂ body hns h₁ h₂ pk sk m s)
        fun z => ?_).mono (le_of_eq (b := c ^ q) ?_)
      · have hz : IsQueryBoundP (k z.1.1) (IsSignQuery (hs := hs) (M := M) (S := S)) (q - 1) := by
          simpa [IsSignQuery] using hq.2 z.1.1
        exact Dom.map (ih z.1.1 (q - 1) hz z.2) _
      · rw [← pow_succ']
        congr 1
        omega

/-- **Max ratio, generic.** Two schemes with the same key generation and verification that sign
as `ns₁ >>= body` and `ns₂ >>= body`, with `Dom c ns₁ ns₂`: for an adversary making at most `qS`
signing queries, every event of the transcript and final cache, from any cache, has
`Pr[E | alg₁] ≤ c ^ qS · Pr[E | alg₂]`. -/
theorem experiment_dom {c : ℝ≥0∞} (hc : 1 ≤ c) (hns : Dom c ns₁ ns₂)
    (h₁ : ∀ pk sk m, alg₁.sign pk sk m = (liftM ns₁ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (h₂ : ∀ pk sk m, alg₂.sign pk sk m = (liftM ns₂ : OracleComp (unifSpec + hs) N) >>= body pk sk m)
    (hkey : alg₁.keygen = alg₂.keygen) (hver : alg₁.verify = alg₂.verify)
    (main : PK → OracleComp ((unifSpec + hs) + (M →ₒ S)) (M × S)) (qS : ℕ)
    (hq : ∀ pk, IsQueryBoundP (main pk) (IsSignQuery (hs := hs) (M := M) (S := S)) qS)
    (s : hs.QueryCache) :
    Dom (c ^ qS)
      ((simulateQ hs.romImpl (unforgeableTranscriptExperiment (sigAlg := alg₁) ⟨main⟩)).run s)
      ((simulateQ hs.romImpl (unforgeableTranscriptExperiment (sigAlg := alg₂) ⟨main⟩)).run s) := by
  simp only [unforgeableTranscriptExperiment_def, simulateQ_bind, StateT.run_bind, hkey]
  refine (Dom.bind (Dom.refl _) fun z => ?_).mono (by rw [one_mul])
  rcases z with ⟨⟨pk, sk⟩, s'⟩
  refine (Dom.bind (run_dom alg₁ alg₂ ns₁ ns₂ body hc hns h₁ h₂ pk sk (main pk) qS (hq pk) s')
    fun w => ?_).mono (by rw [mul_one])
  rcases w with ⟨⟨⟨msg, σ⟩, log⟩, s''⟩
  simp only [hver]
  exact Dom.refl _

end experiment

/-! ## The nonce-parametrised limb scheme -/

section limb

open Wallet.Refine.KeyPrefixGame

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)

/-- The deployed signer after its nonce `r`: `c = trunc (H (xy (r • g) ++ xy pk ++ m))`,
`s = r + c * sk`, on the limb oracle. -/
noncomputable def limbBody (pk : G) (sk : F) (m : Msg L) (r : F) :
    OracleComp (unifSpec + (List L →ₒ Dig)) (F × F) :=
  simulateQ ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl)
    (do
      let d ← HasQuery.query (spec := (Pt G L →ₒ Dig)) ((pk, m), r • g)
      pure (encode d, r + encode d * sk))

/-- The limb scheme with nonce sampler `ns`; keys and verification as `deployedLimb`. -/
noncomputable def withNonce (ns : ProbComp F) :
    SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F (F × F) where
  keygen := (deployedLimb F G g encode ptLimbs).keygen
  sign pk sk m := (liftM ns : OracleComp (unifSpec + (List L →ₒ Dig)) F) >>=
    limbBody F G g encode ptLimbs pk sk m
  verify := (deployedLimb F G g encode ptLimbs).verify

omit [Fintype F] [DecidableEq F] [SampleableType G] [DecidableEq G] in
/-- The limb encoding passes uniform sampling through. -/
theorem simulateQ_enc_liftM {X : Type} (pc : ProbComp X) :
    simulateQ ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl)
        (liftM pc : OracleComp (unifSpec + (Pt G L →ₒ Dig)) X) =
      (liftM pc : OracleComp (unifSpec + (List L →ₒ Dig)) X) := by
  induction pc using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n k ih =>
    rw [liftM_bind, liftM_bind, simulateQ_bind]
    refine congrArg₂ _ ?_ (funext ih)
    have h1 : (liftM (liftM (unifSpec.query n) : ProbComp _) :
        OracleComp (unifSpec + (Pt G L →ₒ Dig)) _) =
        liftM ((unifSpec + (Pt G L →ₒ Dig)).query (.inl n)) := rfl
    have h2 : (liftM (liftM (unifSpec.query n) : ProbComp _) :
        OracleComp (unifSpec + (List L →ₒ Dig)) _) =
        liftM ((unifSpec + (List L →ₒ Dig)).query (.inl n)) := rfl
    rw [h1, h2, QueryImpl.simulateQ_compose, simulateQ_spec_query]
    simp [RandomOracleEncoding.encodeImpl, liftTypedImpl]

/-- **At a uniform nonce the limb scheme signs as `deployedLimb`.** -/
theorem sign_deployedLimb (pk : G) (sk : F) (m : Msg L) :
    (deployedLimb F G g encode ptLimbs).sign pk sk m =
      (liftM ($ᵗ F) : OracleComp (unifSpec + (List L →ₒ Dig)) F) >>=
        limbBody F G g encode ptLimbs pk sk m := by
  have h : (Wallet.Refine.Signer.direct F G g encode (G × Msg L)).sign pk sk (pk, m) =
      (liftM ($ᵗ F) : OracleComp (unifSpec + (Pt G L →ₒ Dig)) F) >>= fun r => (do
        let d ← HasQuery.query (spec := (Pt G L →ₒ Dig)) ((pk, m), r • g)
        pure (encode d, r + encode d * sk)) := by
    simp [Wallet.Refine.Signer.direct, Schnorr.restrictedSigma, SigmaProtocol.restrictChallenges,
      ChallengeVerifyProtocol.restrictChallenges, Schnorr.sigma]
  change simulateQ ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl)
    ((Wallet.Refine.Signer.direct F G g encode (G × Msg L)).sign pk sk (pk, m)) = _
  rw [h, simulateQ_bind, simulateQ_enc_liftM]
  rfl

/-- **Max ratio for the nonce, generic.** If the truncated fresh digest is `c`-dominated by the
uniform nonce, then for every adversary with at most `qS` signing queries and every event `E` of
the transcript and final cache: `Pr[E | W1] ≤ c ^ qS · Pr[E | deployedLimb]`, where `W1` draws
each nonce as `encode d` for a fresh uniform digest `d`. -/
theorem max_ratio {c : ℝ≥0∞} (hc : 1 ≤ c) (hdom : Dom c (encode <$> ($ᵗ Dig)) ($ᵗ F))
    (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) (qH qS : ℕ)
    (hQ : adv.RomQueryBound qH qS)
    (E : UnforgeableTranscript (Msg L) G F (F × F) × (List L →ₒ Dig).QueryCache → Prop) :
    Pr{let z ← (simulateQ (List L →ₒ Dig).romImpl (unforgeableTranscriptExperiment
        (sigAlg := withNonce F G g encode ptLimbs (encode <$> ($ᵗ Dig))) ⟨adv.main⟩)).run ∅}[E z] ≤
      c ^ qS * Pr{let z ← (simulateQ (List L →ₒ Dig).romImpl
        (unforgeableTranscriptExperiment adv)).run ∅}[E z] :=
  experiment_dom (withNonce F G g encode ptLimbs (encode <$> ($ᵗ Dig)))
    (deployedLimb F G g encode ptLimbs) _ _ (limbBody F G g encode ptLimbs) hc hdom
    (fun _ _ _ => rfl) (sign_deployedLimb F G g encode ptLimbs) rfl rfl adv.main qS
    (fun pk => (hQ pk).2) ∅ E

end limb

/-! ## At the deployed parameters -/

section trunc

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Refine.KeyPrefixGame

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

theorem one_le_rho : 1 ≤ Nonce.rho := by
  rw [Nonce.rho_eq, ENNReal.le_div_iff_mul_le
    (Or.inl (pow_ne_zero _ (by exact_mod_cast Wallet.Refine.p_pos.ne')))
    (Or.inl (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))), one_mul]
  exact_mod_cast Wallet.Refine.p4_lt_three_n.le

variable [SampleableType (ZMod n)] [SampleableType Wallet.Refine.Dig]

/-- A truncated uniform digest is `ρ`-dominated by a uniform scalar. -/
theorem dom_trunc : Dom Nonce.rho (Wallet.Refine.encode <$> ($ᵗ Wallet.Refine.Dig)) ($ᵗ ZMod n) :=
  Dom.map_uniform _ _ fun c => by rw [ZMod.card]; exact Nonce.fibre_div_card_le c

variable (G' : Type) [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']

/-- **Max ratio at the deployed parameters** (nonce reduction, step 1): with `ρ = 3 n / p ^ 4`
(`Nonce.rho_eq`; `1.4407 < ρ < 1.441`, `Nonce.rho_bounds`), for every adversary with at most `qS`
signing queries and every event `E`:
`Pr[E | fresh-digest nonce signer] ≤ ρ ^ qS · Pr[E | deployedLimb]`. -/
theorem max_ratio_trunc [Fact (Nat.Prime n)] (g' : G') (ptLimbs : G' → List (Fin p))
    (adv : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))
    (qH qS : ℕ) (hQ : adv.RomQueryBound qH qS)
    (E : UnforgeableTranscript (Msg (Fin p)) G' (ZMod n) (ZMod n × ZMod n) ×
      (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache → Prop) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment (sigAlg := withNonce (ZMod n) G' g' Wallet.Refine.encode
          ptLimbs (Wallet.Refine.encode <$> ($ᵗ Wallet.Refine.Dig))) ⟨adv.main⟩)).run ∅}[E z] ≤
      Nonce.rho ^ qS * Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment adv)).run ∅}[E z] :=
  max_ratio (ZMod n) G' g' Wallet.Refine.encode ptLimbs one_le_rho dom_trunc adv qH qS hQ E

end trunc

end Wallet.Refine.MaxRatio
