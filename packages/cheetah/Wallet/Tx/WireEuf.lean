import Wallet.Tx.AuthTransport
import VCVio.CryptoFoundations.SignatureAlg.Wire

/-! # EUF-CMA analogue of the canonical wire transport (`SignatureAlg.Wire`)

`VCVio`'s `SignatureAlg.Wire` provides a cross-type (message / public-key / signature) transport of a
signature scheme through canonical encodings, but only its **strong** unforgeability advantage bound
(`Wire.strongUnforgeableAdvantage_le`) is shipped.  The single-key bound (`cheetah_det_euf_cma`) is an **EUF-CMA**
bound, so this file adds the EUF analogue: an EUF reduction `reduceU` (the same program as
`Wire.reduce`) and the advantage inequality `Wire.unforgeableAdvantage_le`, proved by mirroring the
strong version with **message-level** freshness (`fresh_msg`, needing only injectivity of the message
encoding).  Everything here is generic (no Cheetah content); the Cheetah instantiation is in
`AuthTransport`.
-/

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory
open scoped ENNReal

namespace SignatureAlg.Wire

variable {ι : Type} {spec : OracleSpec ι} {M E PK WPK SK S WS : Type}

/-- The EUF-CMA wire-to-structured reduction: the same program as `Wire.reduce`, as an
`UnforgeableAdversary` of the base scheme. -/
@[expose] def reduceU (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (message : E → M) (pk : CanonicalEncoding PK WPK) (sig : CanonicalEncoding S WS)
    (adv : UnforgeableAdversary (scheme alg message pk sig)) :
    UnforgeableAdversary alg where
  main key := (fun pair => (message pair.1, sig.read pair.2)) <$>
    simulateQ (signingImpl message sig) (adv.main (pk.encode key))

/-- An accepted fresh wire message gives a fresh structured message: if the wire message was never
queried, its encoding is absent from the decoded signing log (injectivity of `message`). -/
theorem fresh_msg (message : E → M) (hinj : Function.Injective message)
    (sig : CanonicalEncoding S WS) (log : QueryLog (E →ₒ WS)) (msg : E)
    (hfresh : msg ∉ log.map (fun e => e.1)) :
    message msg ∉ (decodeLog message sig log).map (fun e => e.1) := by
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨elem, helem, heq⟩ := hm
  simp only [decodeLog, List.mem_filterMap] at helem
  obtain ⟨⟨m, r⟩, hlog, hdec⟩ := helem
  cases hd : sig.decode r with
  | none => rw [hd] at hdec; simp at hdec
  | some s =>
    rw [hd] at hdec
    have he : elem = ⟨message m, s⟩ := (Option.some.inj hdec).symm
    rw [he] at heq
    have hmm : m = msg := hinj (by simpa using heq)
    subst hmm
    exact hfresh (List.mem_map.2 ⟨⟨m, r⟩, hlog, rfl⟩)

open scoped Classical in
/-- The reduced EUF experiment shares key generation and the whole signing stage with the wire
experiment, checking the decoded candidate against the decoded message log. -/
theorem unforgeableExperiment_reduce
    (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (message : E → M) (pk : CanonicalEncoding PK WPK) (sig : CanonicalEncoding S WS)
    (adv : UnforgeableAdversary (scheme alg message pk sig)) :
    unforgeableExperiment (reduceU alg message pk sig adv) = do
      let (key, sk) ← alg.keygen
      let ((msg, raw), log) ←
        (scheme alg message pk sig).runWithSigningOracle (pk.encode key) sk
          (adv.main (pk.encode key))
      let verified ← alg.verify key (message msg) (sig.read raw)
      return !(decodeLog message sig log).wasQueried (message msg) && verified := by
  simp only [unforgeableExperiment, reduceU, runWithSigningOracle_map, bind_map_left]
  simp only [runWithSigningOracle_signingImpl alg message pk sig, bind_map_left]
  rfl

open scoped Classical in
/-- **EUF-CMA wire transport under a stateful oracle interpretation.** The wire game's forging
probability is at most that of the named structured reduction; no extra hash or signing query is
introduced. -/
theorem prEvent_unforgeableExperiment_le
    (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (message : E → M) (hinj : Function.Injective message)
    (pk : CanonicalEncoding PK WPK) (sig : CanonicalEncoding S WS)
    (adv : UnforgeableAdversary (scheme alg message pk sig))
    {σ : Type} (so : QueryImpl spec (StateT σ ProbComp)) (state : σ) :
    Pr{let z ← (simulateQ so (unforgeableExperiment adv)).run state}[z.1 = true] ≤
      Pr{let z ← (simulateQ so
        (unforgeableExperiment (reduceU alg message pk sig adv))).run state}[z.1 = true] := by
  classical
  rw [unforgeableExperiment_reduce]
  simp only [unforgeableExperiment, scheme, simulateQ_bind, StateT.run_bind, bind_map_left]
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨key, sk⟩, st⟩
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨⟨msg, raw⟩, log⟩, st'⟩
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
    · have ht := fresh_msg message hinj sig log msg hf
      simp [hf, ht]

/-- **EUF-CMA wire advantage bound.** The wire game's forging advantage is at most that of its
budget-preserving structured reduction in the same random-oracle model. -/
theorem unforgeableAdvantage_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ t, SampleableType (hs.Range t)]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S)
    (message : E → M) (hinj : Function.Injective message)
    (pk : CanonicalEncoding PK WPK) (sig : CanonicalEncoding S WS)
    (adv : UnforgeableAdversary (scheme alg message pk sig)) :
    unforgeableAdvantage (ProbCompRuntime.rom hs) adv ≤
      unforgeableAdvantage (ProbCompRuntime.rom hs)
        (reduceU alg message pk sig adv) := by
  let : MeasurableSpace (Bool × hs.QueryCache) := ⊤
  have h := prEvent_unforgeableExperiment_le alg message hinj pk sig adv
    (romImpl hs) (∅ : hs.QueryCache)
  rw [SignatureAlg.unforgeableAdvantage, SignatureAlg.unforgeableAdvantage,
    ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  simp only [StateT.run'_eq, evalDist_map_of_discrete,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
  simpa only [prEvent_eq_evalDist_of_discrete, Set.preimage, Set.mem_singleton_iff] using h

end SignatureAlg.Wire
