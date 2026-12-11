import Wallet.Tx.AuthAbortDomRaw
import Wallet.Tx.AuthAbortCombine

/-! # hDom for the executable-scheme transport

`perKey_of_dom` needs `hDom`: the executable abort signer's (`cheetahStdDet`) forging probability is
at most the deployed W0 probability of `win ∨ abort` for the reduced adversary.  Two steps:

* `stdDet_le_wire` — the raw `AgreeUntilBad` `stdDet_agreeUntilBad_wire` (through
  `AgreeUntilBad.dominatedUntilBad` and `DominatedUntilBad.prEvent_simulateQ_run_le_map_or_bad`,
  threaded through `experiment_eq`'s fused form) bounds any transcript event of the `cheetahStdDet`
  experiment by the same event or the recomputed wire abort `wireBadT` in the `cheetahWire`
  experiment;
* `wire_le_detRun` ("sub-lemma 2") — the reduceU transport of `win ∨ wireBadT` from the
  `cheetahWire` experiment to `win ∨ abortEvent` of the deployed W0 run `detRun` of the structured
  reduction `reduceU deployedDetI msgOf pkEnc sigEnc adv`, on a canonical adversary.

`stdDet_le_detRun` composes them into exactly `perKey_of_dom`'s `hDom`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

open OracleComp OracleSpec SignatureAlg QueryImpl
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Instance Wallet.Refine
open Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared Wallet.Tx.Auth.AbortHop
open scoped ENNReal

namespace Wallet.Tx.Auth

variable [SampleableType Wallet.Refine.Dig]

/-- The wire signing-query budget type of the executable-scheme adversaries. -/
abbrev WireMain :=
  Pt → OracleComp ((unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) + (List Nat →ₒ (Nat × Nat)))
    (List Nat × (Nat × Nat))

/-- A wire transcript (executable public key, model secret key). -/
abbrev WireTranscript :=
  UnforgeableTranscript (List Nat) Pt (ZMod Wallet.Cheetah.Curve.n) (Nat × Nat)

/-- **The recomputed wire abort on a transcript**: `wireBad` read off the transcript's log and
secret key. -/
def wireBadT (t : WireTranscript) : Prop :=
  ∃ e ∈ t.log, e.2.1 = 0 ∨ e.2.2 = 0 ∨
    e.2.2 = (e.2.1 * t.sk.val) % Wallet.Cheetah.Curve.n

/-- The wire fused handler only appends to the log, so it preserves the recomputed abort. -/
theorem wireImpl_preservesBad (pk : Pt) (k : ZMod Wallet.Cheetah.Curve.n) :
    QueryImpl.PreservesInv (wireImpl pk k) (wireBad k) := by
  rintro t ⟨c, log⟩ ⟨e, he, hce⟩ z hz
  simp only [wireImpl, Wallet.Refine.NonceShared.fuse, StateT.run_mk, support_map,
    Set.mem_image] at hz
  obtain ⟨w, -, rfl⟩ := hz
  exact ⟨e, List.mem_append_left _ he, hce⟩

/-- Key generation of `cheetahWire` is the lifted uniform nonzero-key sampler, encoded. -/
theorem cheetahWire_keygen_eq : cheetahWire.keygen =
    (fun keys => (pkEnc.encode keys.1, keys.2)) <$>
      (liftM ((fun sk : {x : ZMod Wallet.Cheetah.Curve.n // x ≠ 0} =>
        (sk.1 • Wallet.Instance.g, sk.1)) <$> ($ᵗ {x : ZMod Wallet.Cheetah.Curve.n // x ≠ 0})) :
        OracleComp (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) _) := by
  simp only [cheetahWire, SignatureAlg.Wire.scheme, deployedDetI]
  rw [Wallet.Instance.deployedDet_keygen_liftM]

theorem cheetahStdDet_keygen : cheetahStdDet.keygen = cheetahWire.keygen := rfl

-- The `constructorNameAsVariable` linter crashes here (max recursion: it whnf's the support-
-- membership hypothesis on the keygen run down to the `ZMod n` sampler); a linter failure, not a
-- finding, so it is switched off for this declaration only.
set_option linter.constructorNameAsVariable false in
/-- **`cheetahStdDet` vs `cheetahWire`, event level.**  Any transcript event of the executable abort
signer's experiment is bounded by the same event or the recomputed wire abort in the wire-wrapped
model signer's experiment (raw `AgreeUntilBad` through `DominatedUntilBad`). -/
theorem stdDet_le_wire (main : WireMain) (E : WireTranscript → Prop) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment (sigAlg := cheetahStdDet) ⟨main⟩)).run ∅}[E z.1] ≤
      Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment (sigAlg := cheetahWire) ⟨main⟩)).run ∅}[
          E z.1 ∨ wireBadT z.1] := by
  rw [experiment_eq, experiment_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun k hk => ?_
  rw [prEvent_map, prEvent_map]
  rw [cheetahStdDet_keygen] at hk
  have hpk : pkEnc.read k.1.1 = k.1.2 • Wallet.Instance.g := by
    rw [cheetahWire_keygen_eq, simulateQ_map, StateT.run_map,
      OracleSpec.simulateQ_romImpl_liftM_run] at hk
    simp only [support_map, Set.mem_image] at hk
    obtain ⟨⟨kk, c⟩, ⟨sk, ⟨x, -, rfl⟩, hsk⟩, rfl⟩ := hk
    rw [Prod.mk.injEq] at hsk
    obtain ⟨rfl, -⟩ := hsk
    simp [CanonicalEncoding.read_encode]
  exact ((stdDet_agreeUntilBad_wire k.1.2 k.1.1 hpk).symm.dominatedUntilBad
    ).prEvent_simulateQ_run_le_map_or_bad (fun _ _ _ _ _ => trivial)
    (wireImpl_preservesBad k.1.1 k.1.2) (postMain cheetahWire k.1.1 main) (k.2, []) trivial
    (fun z => E ⟨k.1.1, k.1.2, z.2.2, z.1.1.1, z.1.1.2, z.1.2⟩)

open scoped Classical in
/-- The reduced adversary's W0 transcript experiment shares key generation and the whole wire
signing stage with the wire experiment, reading the decoded log, message and signature. -/
theorem reduceU_transcript_eq (adv : UnforgeableAdversary cheetahWire) :
    unforgeableTranscriptExperiment (SignatureAlg.Wire.reduceU deployedDetI msgOf pkEnc sigEnc adv) =
      (do
        let (key, sk) ← deployedDetI.keygen
        let ((msg, raw), log) ← cheetahWire.runWithSigningOracle (pkEnc.encode key) sk
          (adv.main (pkEnc.encode key))
        let verified ← deployedDetI.verify key (msgOf msg) (sigEnc.read raw)
        return (⟨key, sk, SignatureAlg.Wire.decodeLog msgOf sigEnc log, msgOf msg, sigEnc.read raw,
          verified⟩ : Transcript)) := by
  simp only [unforgeableTranscriptExperiment, SignatureAlg.Wire.reduceU,
    SignatureAlg.Wire.runWithSigningOracle_map, bind_map_left]
  simp only [SignatureAlg.Wire.runWithSigningOracle_signingImpl deployedDetI msgOf pkEnc sigEnc,
    bind_map_left]
  rfl

omit [SampleableType Wallet.Refine.Dig] in
/-- **The wire abort decodes to the W0 abort.**  If every wire log entry decodes, a wire abort entry
(`c = 0`, `s = 0`, or `s = (c·k) % n`) decodes to a W0 abort entry of the decoded log
(`c = 0 ∨ s = 0`, or `s = c·k`). -/
theorem abort_of_wireBad (log : QueryLog (List Nat →ₒ (Nat × Nat))) (k : ZMod Wallet.Cheetah.Curve.n)
    (hdec : ∀ e ∈ log, (sigEnc.decode e.2).isSome)
    (h : ∃ e ∈ log, e.2.1 = 0 ∨ e.2.2 = 0 ∨ e.2.2 = (e.2.1 * k.val) % Wallet.Cheetah.Curve.n)
    (t : Transcript) (c : Cache) (hlog : t.log = SignatureAlg.Wire.decodeLog msgOf sigEnc log)
    (hsk : t.sk = k) : abortEvent (t, c) := by
  have : NeZero Wallet.Cheetah.Curve.n := ⟨Wallet.Instance.fact_prime_n.out.ne_zero⟩
  obtain ⟨⟨m, w⟩, he, hcase⟩ := h
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (hdec _ he)
  have hw : w = sigEncode σ := (sigEnc.decode_eq_some_iff w σ).1 hσ
  have hmem : (⟨msgOf m, σ⟩ : (_ : Msg (Fin p)) × (ZMod Wallet.Cheetah.Curve.n ×
      ZMod Wallet.Cheetah.Curve.n)) ∈ t.log := by
    rw [hlog, SignatureAlg.Wire.decodeLog, List.mem_filterMap]
    exact ⟨⟨m, w⟩, he, by simp [hσ]⟩
  subst hw
  simp only [sigEncode] at hcase
  rcases hcase with h1 | h2 | h3
  · exact Or.inr ⟨_, hmem, Or.inl ((ZMod.val_eq_zero _).1 h1)⟩
  · exact Or.inr ⟨_, hmem, Or.inr ((ZMod.val_eq_zero _).1 h2)⟩
  · refine Or.inl ⟨_, hmem, ?_⟩
    rw [hsk]
    apply ZMod.val_injective
    rw [ZMod.val_mul]
    exact h3

/-- **Sub-lemma 2 (reduceU transport of `win ∨ abort`).**  On a canonical wire adversary, the wire
experiment's `win ∨ wireBadT` is bounded by the deployed W0 run's `win ∨ abortEvent` of the
structured reduction `reduceU deployedDetI msgOf pkEnc sigEnc adv`: a fresh accepted wire forgery
is a fresh accepted W0 forgery (`fresh_msg_dom`), and a wire abort decodes to a W0 abort
(`abort_of_wireBad`). -/
theorem wire_le_detRun (adv : UnforgeableAdversary cheetahWire)
    (hforge : ∀ k, ∀ x ∈ support (adv.main k), Canon x.1)
    (hquery : ∀ k, AllQueriesSatisfy (adv.main k) (Sum.elim (fun _ => True) Canon)) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment adv)).run ∅}[z.1.wins = true ∨ wireBadT z.1] ≤
      Pr{let z ← detRun (SignatureAlg.Wire.reduceU deployedDetI msgOf pkEnc sigEnc adv).main}[
        z.1.wins = true ∨ abortEvent z] := by
  classical
  change _ ≤ Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
    (unforgeableTranscriptExperiment
      (SignatureAlg.Wire.reduceU deployedDetI msgOf pkEnc sigEnc adv))).run ∅}[_]
  rw [reduceU_transcript_eq]
  rw [unforgeableTranscriptExperiment_def]
  simp only [cheetahWire, SignatureAlg.Wire.scheme, simulateQ_bind, StateT.run_bind, bind_map_left]
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨key, sk⟩, st⟩
  apply prEvent_bind_mono_of_forall_le_of_support
  rintro ⟨⟨⟨msg, raw⟩, log⟩, st'⟩ hmem
  -- every wire log entry is canonical and decodes
  have hlog : ∀ e ∈ log, Canon e.1 ∧ (sigEnc.decode e.2).isSome := by
    have := SignatureAlg.Wire.holds_log_canon_run (Canon := Canon)
      (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl _ (pkEnc.encode key) sk
      (fun l _ => ∀ e ∈ l, Canon e.1 ∧ (sigEnc.decode e.2).isSome)
      (fun _ _ _ _ h _ _ => h)
      (fun m hm l s h z hz e he => by
        rcases List.mem_append.1 he with he | he
        · exact h e he
        · rw [List.mem_singleton] at he
          subst he
          refine ⟨hm, ?_⟩
          simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
          obtain ⟨w, -, rfl⟩ := hz
          simp)
      (hquery (pkEnc.encode key)) (by intro e he; simp at he) hmem
    exact this
  -- the forged message is canonical
  have hmsg : Canon msg := by
    have hrun' : ((msg, raw), log) ∈ support
        ((simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
          (cheetahWire.runWithSigningOracle (pkEnc.encode key) sk
            (adv.main (pkEnc.encode key)))).run' st) := by
      rw [StateT.run'_eq, support_map]
      exact Set.mem_image_of_mem Prod.fst hmem
    have hout1 := support_simulateQ_run'_subset _ _ st hrun'
    exact hforge (pkEnc.encode key) (msg, raw)
      (SignatureAlg.Wire.fst_mem_support_runWithSigningOracle _ _ _ _ hout1)
  simp only [CanonicalEncoding.decode_encode, simulateQ_pure, StateT.run_pure, bind_pure_comp,
    prEvent_map]
  by_cases hb : ∃ e ∈ log, e.2.1 = 0 ∨ e.2.2 = 0 ∨ e.2.2 = (e.2.1 * sk.val) % Wallet.Cheetah.Curve.n
  · -- an abort: the right event holds on every outcome
    refine (prEvent_le_one _).trans (le_of_eq ?_)
    symm
    refine (prEvent_congr _ _ (fun _ => True) fun z => ?_).trans (prEvent_true_eq_one _)
    exact iff_true_intro (Or.inr (abort_of_wireBad log sk (fun e he => (hlog e he).2) hb _ _ rfl rfl))
  · cases hd : sigEnc.decode raw with
    | none =>
      simp only [simulateQ_pure, StateT.run_pure, prEvent_pure]
      rw [if_neg]
      · exact zero_le
      · rintro (hw | hw)
        · simp [UnforgeableTranscript.wins] at hw
        · exact hb hw
    | some s =>
      have hr : sigEnc.read raw = s := by simp [CanonicalEncoding.read, hd]
      rw [hr]
      refine prEvent_mono _ _ _ fun x hx => ?_
      rcases hx with hw | hw
      · left
        rw [UnforgeableTranscript.wins_eq_true_iff] at hw ⊢
        exact ⟨SignatureAlg.Wire.fresh_msg_dom msgOf (fun _a _b ha hb h => msgOf_inj_on_canon ha hb h)
          sigEnc log msg hmsg (fun e he => (hlog e he).1) hw.1, hw.2⟩
      · exact absurd hw hb

/-- **hDom** (`perKey_of_dom`'s hypothesis).  For a canonical wire adversary, the executable abort
signer's (`cheetahStdDet`) forging probability is at most the deployed W0 probability of
`win ∨ abortEvent` for the structured reduction `reduceU deployedDetI msgOf pkEnc sigEnc adv`. -/
theorem stdDet_le_detRun (adv : UnforgeableAdversary cheetahWire)
    (hforge : ∀ k, ∀ x ∈ support (adv.main k), Canon x.1)
    (hquery : ∀ k, AllQueriesSatisfy (adv.main k) (Sum.elim (fun _ => True) Canon)) :
    Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment (sigAlg := cheetahStdDet) ⟨adv.main⟩)).run ∅}[
          z.1.wins = true] ≤
      Pr{let z ← detRun (SignatureAlg.Wire.reduceU deployedDetI msgOf pkEnc sigEnc adv).main}[
        z.1.wins = true ∨ abortEvent z] :=
  (stdDet_le_wire adv.main (fun t => t.wins = true)).trans (wire_le_detRun adv hforge hquery)

end Wallet.Tx.Auth

#print axioms Wallet.Tx.Auth.stdDet_le_wire
#print axioms Wallet.Tx.Auth.wire_le_detRun
#print axioms Wallet.Tx.Auth.stdDet_le_detRun
