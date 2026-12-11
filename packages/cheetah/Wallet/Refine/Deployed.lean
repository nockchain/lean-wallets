import Wallet.Sep.SchnorrSep
import VCVio.CryptoFoundations.SignatureAlg.Wire

/-!
# The deployed `(c, s)` signature form reduces to the `(R, z)` model (part B)

Generic in `Module F G`. The deployed Cheetah signature is `(c, s)` with
`c = encode (H (m, R))`, and verification recomputes `R = s • g - c • pk` and checks
`c = encode (H (m, R))`. VCVio's Fiat-Shamir model `Wallet.Sep.SchnorrSep.scheme` (restricted
Schnorr) signs `(R, z)`.

* `deployed`: the `(c, s)` scheme over the same oracles. Signing runs the model signer and reads
  `c` off the random oracle at `(m, R)` (under the caching random oracle this second query returns
  the challenge the model signer used, so this is the deployed signer with a uniform nonce; that
  identification is a remark, not a theorem here).
* `reduce`: the named reduction. It forwards ambient queries, answers each signing query by the
  model signing oracle plus **one** random-oracle query (so `qH ↦ qH + qS`), and maps the final
  forgery `(c, s)` to `(s • g - c • pk, s)`.
* `unforgeableAdvantage_le`: `Adv(deployed, A) ≤ Adv(model, reduce A)` in the random-oracle runtime.
* `signHashQueryBound_reduce`: `reduce A` makes at most `qS` signing and `qH + qS` hash queries.
* `deployed_euf_cma`: the end-to-end bound, by `Wallet.Sep.SchnorrSep.schnorr_trunc_euf_cma`.

Not modelled here (labels): the zero cases (`R = 0`, `c = 0`, `s = 0`) and range checks
`0 < c, s < n`; extra verification checks can only lower the advantage of the `(c, s)` form.
-/

open OracleComp OracleSpec DiffieHellman FiatShamir Schnorr SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.Deployed

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) (M : Type) [DecidableEq M]

/-- The model scheme (`(R, z)` signatures). -/
abbrev model := Wallet.Sep.SchnorrSep.scheme F G g encode M

/-- The deployed scheme (`(c, s)` signatures) over the same oracles. -/
def deployed : SignatureAlg (OracleComp (unifSpec + (M × G →ₒ Dig))) M G F (F × F) where
  keygen := (model F G g encode M).keygen
  sign pk sk msg := do
    let Rz ← (model F G g encode M).sign pk sk msg
    let d ← HasQuery.query (spec := (M × G →ₒ Dig)) (msg, Rz.1)
    pure (encode d, Rz.2)
  verify pk msg cs := do
    let d ← HasQuery.query (spec := (M × G →ₒ Dig)) (msg, cs.2 • g - cs.1 • pk)
    pure (decide (cs.1 = encode d))

/-- Signing-query translation: forward ambient queries; answer a signing query by the model
signing oracle and one random-oracle query at `(msg, R)`. -/
def signImpl :
    QueryImpl ((unifSpec + (M × G →ₒ Dig)) + (M →ₒ F × F))
      (OracleComp ((unifSpec + (M × G →ₒ Dig)) + (M →ₒ G × F)))
  | .inl t => (query (spec := (unifSpec + (M × G →ₒ Dig)) + (M →ₒ G × F)) (.inl t) :
      OracleComp _ _)
  | .inr msg => do
      let Rz ← (query (spec := (unifSpec + (M × G →ₒ Dig)) + (M →ₒ G × F)) (.inr msg) :
        OracleComp _ (G × F))
      let d ← (query (spec := (unifSpec + (M × G →ₒ Dig)) + (M →ₒ G × F))
        (.inl (.inr (msg, Rz.1))) : OracleComp _ Dig)
      pure (encode d, Rz.2)

/-- The named reduction from a deployed-form forger to a model-form forger. -/
def reduce (adv : UnforgeableAdversary (deployed F G g encode M)) :
    UnforgeableAdversary (model F G g encode M) where
  main pk := (fun out : M × (F × F) => (out.1, (out.2.2 • g - out.2.1 • pk, out.2.2))) <$>
    simulateQ (signImpl F G encode M) (adv.main pk)

/-- Project a signing log to its messages. -/
def msgs {S : Type} (log : QueryLog (M →ₒ S)) : List M := log.map (fun e => e.1)

/-- The signing stage of the reduction is the deployed signing stage, up to the signatures
recorded in the log (the queried messages agree). -/
theorem run_signImpl (pk : G) (sk : F) {α : Type}
    (oa : OracleComp ((unifSpec + (M × G →ₒ Dig)) + (M →ₒ F × F)) α) :
    (fun z => (z.1, msgs M z.2)) <$>
        (model F G g encode M).runWithSigningOracle pk sk (simulateQ (signImpl F G encode M) oa) =
      (fun z => (z.1, msgs M z.2)) <$> (deployed F G g encode M).runWithSigningOracle pk sk oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle, msgs]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, QueryImpl.passthrough_add, msgs] at ih
    cases t with
    | inl t =>
      simp [runWithSigningOracle, signImpl, signingOracle, QueryImpl.passthrough_add, msgs, ih]
    | inr msg =>
      simp [runWithSigningOracle, signImpl, signingOracle, deployed, QueryImpl.passthrough_add,
        msgs]
      refine bind_congr fun a => ?_
      rw [show (liftM (OracleSpec.query (spec := M × G →ₒ Dig) (msg, a.1)) :
          OracleComp (unifSpec + (M × G →ₒ Dig)) Dig) =
          liftM ((unifSpec + (M × G →ₒ Dig)).query (Sum.inr (msg, a.1))) from rfl]
      refine bind_congr fun d => ?_
      have h := congrArg (fun x => (fun p : α × List M => (p.1, msg :: p.2)) <$> x)
        (ih (encode d, a.2))
      simpa [Functor.map_map, deployed] using h

omit [Fintype F] [DecidableEq F] [SampleableType Dig] in
/-- The model verifier at the reduction's candidate `(s • g - c • pk, s)`. -/
theorem model_verify_eq (pk : G) (msg : M) (c s : F) :
    (model F G g encode M).verify pk msg (s • g - c • pk, s) = (do
      let d ← HasQuery.query (spec := (M × G →ₒ Dig)) (msg, s • g - c • pk)
      pure (decide (s • g = (s • g - c • pk) + encode d • pk))) := by
  simp [model, Wallet.Sep.SchnorrSep.scheme, FiatShamir, restrictedSigma,
    SigmaProtocol.restrictChallenges, ChallengeVerifyProtocol.restrictChallenges, sigma]

open scoped Classical in
/-- **Deployed form reduces to the model form.** In the random-oracle runtime, the EUF-CMA
advantage of a deployed-form forger is at most that of the named reduction against the model. -/
theorem unforgeableAdvantage_le (adv : UnforgeableAdversary (deployed F G g encode M)) :
    unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M) adv ≤
      unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
        (reduce F G g encode M adv) := by
  let T := G × (M × (F × F)) × List M × Dig
  let : MeasurableSpace T := ⊤
  let joint : OracleComp (unifSpec + (M × G →ₒ Dig)) T := do
    let keys ← (deployed F G g encode M).keygen
    let z ← (fun z => (z.1, msgs M z.2)) <$>
      (deployed F G g encode M).runWithSigningOracle keys.1 keys.2 (adv.main keys.1)
    let d ← HasQuery.query (spec := (M × G →ₒ Dig)) (z.1.1, z.1.2.2 • g - z.1.2.1 • keys.1)
    pure (keys.1, z.1, z.2, d)
  let sD : T → Bool := fun t =>
    !decide (t.2.1.1 ∈ t.2.2.1) && decide (t.2.1.2.1 = encode t.2.2.2)
  let sR : T → Bool := fun t =>
    !decide (t.2.1.1 ∈ t.2.2.1) &&
      decide (t.2.1.2.2 • g = (t.2.1.2.2 • g - t.2.1.2.1 • t.1) + encode t.2.2.2 • t.1)
  have hsD : Measurable sD := Measurable.of_discrete
  have hsR : Measurable sR := Measurable.of_discrete
  have hD : (FiatShamir.runtime (Commit := G) (Chal := Dig) M).evalDist
      (unforgeableExperiment adv) =
      ((FiatShamir.runtime (Commit := G) (Chal := Dig) M).evalDist joint).map sD := by
    rw [← ProbCompRuntime.evalDist_bind_pure _ joint sD hsD]
    congr 1
    simp only [unforgeableExperiment, joint, bind_assoc, bind_map_left]
    refine bind_congr fun keys => ?_
    rcases keys with ⟨pk, sk⟩
    refine bind_congr fun w => ?_
    rcases w with ⟨⟨msg, c, s⟩, log⟩
    simp [deployed, QueryLog.wasQueried_eq_decide_mem_map_fst, msgs, sD]
  have hR : (FiatShamir.runtime (Commit := G) (Chal := Dig) M).evalDist
      (unforgeableExperiment (reduce F G g encode M adv)) =
      ((FiatShamir.runtime (Commit := G) (Chal := Dig) M).evalDist joint).map sR := by
    rw [← ProbCompRuntime.evalDist_bind_pure _ joint sR hsR]
    congr 1
    simp only [joint, bind_assoc]
    simp only [← run_signImpl F G g encode M]
    simp only [unforgeableExperiment, reduce, Wire.runWithSigningOracle_map, bind_map_left]
    rw [show (deployed F G g encode M).keygen = (model F G g encode M).keygen from rfl]
    refine bind_congr fun keys => ?_
    rcases keys with ⟨pk, sk⟩
    refine bind_congr fun w => ?_
    rcases w with ⟨⟨msg, c, s⟩, log⟩
    simp [model_verify_eq, QueryLog.wasQueried_eq_decide_mem_map_fst, msgs, sR]
  rw [unforgeableAdvantage, unforgeableAdvantage, hD, hR,
    MeasureTheory.Measure.map_apply hsD (measurableSet_singleton true),
    MeasureTheory.Measure.map_apply hsR (measurableSet_singleton true)]
  apply MeasureTheory.measure_mono
  intro t ht
  simp only [Set.mem_preimage, Set.mem_singleton_iff, sD, sR, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at ht ⊢
  refine ⟨ht.1, ?_⟩
  rw [← ht.2, sub_add_cancel]

omit [Fintype F] [SampleableType Dig] in
/-- The reduction makes at most `qS` signing queries and `qH + qS` hash queries. -/
theorem signHashQueryBound_reduce (adv : UnforgeableAdversary (deployed F G g encode M))
    (qS qH : ℕ) (pk : G)
    (hQ : FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := Dig)
      (S' := F × F) (oa := adv.main pk) qS qH) :
    FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := Dig)
      (S' := G × F) (oa := (reduce F G g encode M adv).main pk) qS (qH + qS) := by
  obtain ⟨hs, hh⟩ := hQ
  constructor
  · simp only [reduce, isQueryBoundP_map_iff]
    refine hs.simulateQ_of_step ?_ ?_
    · rintro (t | msg) ht
      · simp at ht
      · simp [signImpl, isQueryBoundP_query_bind_iff]
    · rintro (t | msg) ht
      · simp [signImpl, isQueryBoundP_query_iff]
      · simp at ht
  · simp only [reduce, isQueryBoundP_map_iff]
    have hor := hh.or hs
    refine hor.simulateQ_of_step ?_ ?_
    · rintro ((n | x) | msg) ht
      · simp at ht
      · simp [signImpl, isQueryBoundP_query_iff]
      · simp [signImpl, isQueryBoundP_query_bind_iff]
    · rintro ((n | x) | msg) ht
      · simp [signImpl, isQueryBoundP_query_iff]
      · simp at ht
      · simp at ht

/-- **End-to-end bound for the deployed `(c, s)` form** (uniform nonce, generic group). With `ε`
the EUF-CMA advantage of a deployed-form forger making `qS` signing and `qH` hash queries,
`ε' := ε - qS (2 qS + qH) / |F|` satisfies
`ε' (ε' / (qH + qS + 1) - κ / |Dig|) ≤ Pr[the named reduction solves DLog]`. -/
theorem deployed_euf_cma [Fintype Dig] [Inhabited Dig]
    (hg : Function.Bijective (· • g : F → G)) (κ : ℕ)
    (hκ : ∀ c : F, (Finset.univ.filter fun d : Dig => encode d = c).card ≤ κ)
    (adv : UnforgeableAdversary (deployed F G g encode M)) (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := Dig)
      (S' := F × F) (oa := adv.main pk) qS qH) :
    let eps := unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M) adv -
      ((qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((Fintype.card F : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Dig) ≤
      Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep F G g encode M
        (reduce F G g encode M adv) (qH + qS))}[x = true] := by
  intro eps
  have h := Wallet.Sep.SchnorrSep.schnorr_trunc_euf_cma F G g hg encode κ hκ M
    (reduce F G g encode M adv) qS (qH + qS)
    (fun pk => signHashQueryBound_reduce F G g encode M adv qS qH pk (hQ pk))
  refine le_trans ?_ h
  have hle := unforgeableAdvantage_le F G g encode M adv
  gcongr
  all_goals exact tsub_le_tsub_right hle _

end Wallet.Refine.Deployed
