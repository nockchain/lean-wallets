import Wallet.PQ.Sec.Corollaries3
import Wallet.PQ.Sec.DetWallet
set_option autoImplicit false

/-!
# rfc-euf: EUF-CMA of the RFC 8554 interface (plain messages, wallet-chosen leaf)

The adversary signs plain messages (`CounterAdversary` / `WalletAdversary`); the wallet picks the leaf.  The adversary
wins `rfcExperiment` iff the RFC verifier `P.verify h pk m* σ*` accepts and `m*` is not among the messages the
wallet answered.  `rfc_le_counter` (generic in the scheme `lmsAlg` / `lmsAlgDet`) bounds this by the leaf-explicit
counter-wrapped `lmsAlg` experiment; `rfcQ_eq_counter` shows that with freshness on the pair `(σ*.q, m*)` the
advantage is EQUAL to it.

Caveats:
* classical, single key, EUF only (not SUF);
* same-`(q, m)` retry and faulted re-sign are NOT covered;
* `WalletReleased` is a hypothesis (the wallet forms), not a theorem;
* byte decoding of signatures is not covered by these rows;
* the random-`C` rows (`rfc_euf_cma`, `rfc_euf_cma_sha256`) are NOT the proposed signer; `rfc_euf_cma_det` is.
-/

open OracleComp OracleSpec SignatureAlg TweakableHash PRFScheme
open scoped ENNReal

namespace Wallet.PQ

section rfc
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- A verifying signature has `q < 2^h`. -/
theorem verify_q_lt (pk : LmsPub n) (m : List UInt8) (σ : LmsSig n) (hv : P.verify h pk m σ = true) :
    σ.q < 2 ^ P.h := by
  unfold LmsParams.verify at hv
  by_cases hw : P.wf pk σ = true
  · simp only [LmsParams.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact hw.1.2
  · simp [hw] at hv

/-- The RFC win predicate: the RFC verifier accepts and `m*` was not among the answered messages
(the projection `(q, m) ↦ m` of the inner signing log). -/
def rfcWin (pk : LmsPub n) (log : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n))
    (m : List UInt8) (σ : LmsSig n) : Bool :=
  P.verify h pk m σ && decide (m ∉ log.map (fun e => e.1.2))

/-- The stronger win predicate: freshness on the pair `(σ*.q, m*)`. -/
def rfcQWin (pk : LmsPub n) (log : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n))
    (m : List UInt8) (σ : LmsSig n) : Bool :=
  P.verify h pk m σ && decide ((σ.q, m) ∉ log.map (fun e => (e.1.1.val, e.1.2)))

/-- **Non-vacuity**: replaying an answered message loses, whatever signature accompanies it. -/
theorem rfcWin_replay (pk : LmsPub n) (log : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n))
    (e : (_ : Leaf P × List UInt8) × LmsSig n) (he : e ∈ log) (σ : LmsSig n) :
    rfcWin h P pk log e.1.2 σ = false := by
  have : e.1.2 ∈ log.map (fun e => e.1.2) := List.mem_map.2 ⟨e, he, rfl⟩
  simp [rfcWin, this]

/-- Non-vacuity for the stronger predicate: replaying an answered `(σ.q, m)` loses. -/
theorem rfcQWin_replay (pk : LmsPub n) (log : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n))
    (e : (_ : Leaf P × List UInt8) × LmsSig n) (he : e ∈ log) (σ : LmsSig n) (hq : σ.q = e.1.1.val) :
    rfcQWin h P pk log e.1.2 σ = false := by
  have : (σ.q, e.1.2) ∈ log.map (fun e => (e.1.1.val, e.1.2)) :=
    List.mem_map.2 ⟨e, he, by simp [hq]⟩
  simp [rfcQWin, this]

/-- `rfcWin` implies `rfcQWin`. -/
theorem rfcWin_le_rfcQWin (pk : LmsPub n) (log : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n))
    (m : List UInt8) (σ : LmsSig n) (hw : rfcWin h P pk log m σ = true) : rfcQWin h P pk log m σ = true := by
  simp only [rfcWin, rfcQWin, Bool.and_eq_true, decide_eq_true_eq] at hw ⊢
  refine ⟨hw.1, fun hm => hw.2 ?_⟩
  obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
  exact List.mem_map.2 ⟨e, he, by simpa using (Prod.ext_iff.1 hee).2⟩

/-- The leaf-explicit win bit of `unforgeableExperiment` for the wrapped adversary equals `rfcQWin`. -/
theorem wrap_bit_eq [inst : DecidableEq (Leaf P × List UInt8)] (pk : LmsPub n) (log : QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n))
    (m : List UInt8) (σ : LmsSig n) :
    (!log.wasQueried (forgedLeaf P σ, m) &&
        (decide (σ.q = (forgedLeaf P σ).val) && P.verify h pk m σ)) = rfcQWin h P pk log m σ := by
  by_cases hv : P.verify h pk m σ = true
  · have hq := verify_q_lt h P pk m σ hv
    have hf : (forgedLeaf P σ).val = σ.q := by simp [forgedLeaf, hq]
    simp only [hv, hf, decide_true, Bool.and_true, rfcQWin, QueryLog.wasQueried_eq_decide_mem_map_fst]
    have : ((forgedLeaf P σ, m) ∈ log.map (fun e => e.1)) ↔ ((σ.q, m) ∈ log.map (fun e => (e.1.1.val, e.1.2))) := by
      constructor
      · intro hm
        obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
        exact List.mem_map.2 ⟨e, he, by rw [← hf]; show (e.1.1.val, e.1.2) = _; rw [hee]⟩
      · intro hm
        obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
        refine List.mem_map.2 ⟨e, he, ?_⟩
        have h1 : e.1.1.val = σ.q := (Prod.ext_iff.1 hee).1
        have h2 : e.1.2 = m := (Prod.ext_iff.1 hee).2
        exact Prod.ext (Fin.ext (by rw [h1, hf])) h2
    simp [this]
  · have hv' : P.verify h pk m σ = false := by simpa using hv
    simp [hv', rfcQWin]


/-! ### Generic experiments over a signing-oracle computation `X` -/

section generic
variable {β : Type}

/-- `rfcExpX`: keygen, run the oracle computation `X pk` against `S`'s signing oracle (logging), and apply the RFC
win predicate to the output `out r = (m*, σ*)`. -/
noncomputable def rfcExpX (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (X : LmsPub n → OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) β)
    (out : β → List UInt8 × LmsSig n) : ProbComp Bool := do
  let (pk, sk) ← Sc.keygen
  let (r, log) ← Sc.runWithSigningOracle pk sk (X pk)
  pure (rfcWin h P pk log (out r).1 (out r).2)

/-- Same, with freshness on `(σ*.q, m*)`. -/
noncomputable def rfcQExpX (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (X : LmsPub n → OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) β)
    (out : β → List UInt8 × LmsSig n) : ProbComp Bool := do
  let (pk, sk) ← Sc.keygen
  let (r, log) ← Sc.runWithSigningOracle pk sk (X pk)
  pure (rfcQWin h P pk log (out r).1 (out r).2)

omit h in
/-- The leaf-explicit adversary built from `X`: it outputs `((forgedLeaf σ*, m*), σ*)`. -/
noncomputable def wrapX (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (X : LmsPub n → OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) β)
    (out : β → List UInt8 × LmsSig n) : UnforgeableAdversary Sc :=
  ⟨fun pk => (fun r => ((forgedLeaf P (out r).2, (out r).1), (out r).2)) <$> X pk⟩

omit h in
theorem runWSO_map (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (pk : LmsPub n) (sk : LmsSec n) {α γ : Type} (f : α → γ)
    (oa : OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) α) :
    Sc.runWithSigningOracle pk sk (f <$> oa) = (fun z => (f z.1, z.2)) <$> Sc.runWithSigningOracle pk sk oa := by
  simp [SignatureAlg.runWithSigningOracle]

/-- The unforgeability experiment of the wrapped adversary, with `rfcQWin` as the final bit. -/
theorem exp_wrapX (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (hv : Sc.verify = (lmsAlg h P).verify)
    (X : LmsPub n → OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) β)
    (out : β → List UInt8 × LmsSig n) :
    unforgeableExperiment (wrapX P Sc X out) = rfcQExpX h P Sc X out := by
  unfold unforgeableExperiment rfcQExpX
  refine bind_congr fun ks => ?_
  rcases ks with ⟨pk, sk⟩
  dsimp only
  have hm : (wrapX P Sc X out).main pk = (fun r => ((forgedLeaf P (out r).2, (out r).1), (out r).2)) <$> X pk := rfl
  rw [hm, runWSO_map]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp, hv, lmsAlg_verify_eq]
  refine bind_congr fun z => ?_
  rcases z with ⟨r, log⟩
  dsimp only
  exact congrArg pure (wrap_bit_eq (inst := fun a b => Classical.propDecidable (a = b)) h P pk log (out r).1 (out r).2)

open scoped Classical in
/-- Monotonicity of a pure final bit over a common prefix. -/
theorem evalDist_bind_pure_le {α : Type} (J : ProbComp α) (f g : α → Bool) (hfg : ∀ a, f a = true → g a = true) :
    ProbCompRuntime.probComp.evalDist (J >>= fun a => pure (f a)) {true} ≤
      ProbCompRuntime.probComp.evalDist (J >>= fun a => pure (g a)) {true} := by
  let : MeasurableSpace α := ⊤
  have hf : Measurable f := Measurable.of_discrete
  have hg : Measurable g := Measurable.of_discrete
  rw [ProbCompRuntime.evalDist_bind_pure _ J f hf, ProbCompRuntime.evalDist_bind_pure _ J g hg,
    MeasureTheory.Measure.map_apply hf (measurableSet_singleton true),
    MeasureTheory.Measure.map_apply hg (measurableSet_singleton true)]
  apply MeasureTheory.measure_mono
  intro t ht
  exact hfg t ht

theorem rfcExpX_le (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (X : LmsPub n → OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) β)
    (out : β → List UInt8 × LmsSig n) :
    ProbCompRuntime.probComp.evalDist (rfcExpX h P Sc X out) {true} ≤
      ProbCompRuntime.probComp.evalDist (rfcQExpX h P Sc X out) {true} := by
  let J : ProbComp (LmsPub n × β × QueryLog ((Leaf P × List UInt8) →ₒ LmsSig n)) := do
    let (pk, sk) ← Sc.keygen
    let (r, log) ← Sc.runWithSigningOracle pk sk (X pk)
    pure (pk, r, log)
  have e1 : rfcExpX h P Sc X out = J >>= fun t => pure (rfcWin h P t.1 t.2.2 (out t.2.1).1 (out t.2.1).2) := by
    simp only [rfcExpX, J, bind_assoc, pure_bind]
  have e2 : rfcQExpX h P Sc X out = J >>= fun t => pure (rfcQWin h P t.1 t.2.2 (out t.2.1).1 (out t.2.1).2) := by
    simp only [rfcQExpX, J, bind_assoc, pure_bind]
  rw [e1, e2]
  exact evalDist_bind_pure_le J _ _ fun t ht => rfcWin_le_rfcQWin h P _ _ _ _ ht

/-- **Pair-fresh equality (generic)**: the `(σ*.q, m*)`-fresh advantage EQUALS the leaf-explicit experiment's, for any scheme with
`lmsAlg`'s verifier. No edge case: if `σ*.q ≥ 2^h` the RFC verifier rejects. -/
theorem rfcQExpX_eq (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (hv : Sc.verify = (lmsAlg h P).verify)
    (X : LmsPub n → OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) β)
    (out : β → List UInt8 × LmsSig n) :
    ProbCompRuntime.probComp.evalDist (rfcQExpX h P Sc X out) {true} =
      unforgeableAdvantage ProbCompRuntime.probComp (wrapX P Sc X out) := by
  rw [unforgeableAdvantage, exp_wrapX h P Sc hv]

theorem rfcExpX_le_wrap (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (hv : Sc.verify = (lmsAlg h P).verify)
    (X : LmsPub n → OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) β)
    (out : β → List UInt8 × LmsSig n) :
    ProbCompRuntime.probComp.evalDist (rfcExpX h P Sc X out) {true} ≤
      unforgeableAdvantage ProbCompRuntime.probComp (wrapX P Sc X out) :=
  (rfcExpX_le h P Sc X out).trans (rfcQExpX_eq h P Sc hv X out).le

end generic

/-! ### The counter wallet -/

/-- The counter oracle computation of `counterWrap`. -/
noncomputable def counterRun (A : CounterAdversary (n := n)) (pk : LmsPub n) :
    OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) ((List UInt8 × LmsSig n) × ℕ) :=
  (simulateQ (counterImpl P) (A.main pk)).run 0

/-- **`rfcExperiment`** (standalone): keygen of `S`; run the counter adversary `A` against the counter wallet over
`S`'s signing oracle; `A` wins iff `P.verify h pk m* σ*` and `m*` is not among the answered messages. -/
noncomputable def rfcExperiment (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : CounterAdversary (n := n)) : ProbComp Bool := do
  let (pk, sk) ← Sc.keygen
  let ((r, _), log) ← Sc.runWithSigningOracle pk sk ((simulateQ (counterImpl P) (A.main pk)).run 0)
  pure (rfcWin h P pk log r.1 r.2)

/-- RFC advantage. -/
noncomputable def rfcAdvantage (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : CounterAdversary (n := n)) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (rfcExperiment h P Sc A) {true}

/-- The stronger experiment: freshness on `(σ*.q, m*)`. -/
noncomputable def rfcExperimentQ (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : CounterAdversary (n := n)) : ProbComp Bool := do
  let (pk, sk) ← Sc.keygen
  let ((r, _), log) ← Sc.runWithSigningOracle pk sk ((simulateQ (counterImpl P) (A.main pk)).run 0)
  pure (rfcQWin h P pk log r.1 r.2)

noncomputable def rfcQAdvantage (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : CounterAdversary (n := n)) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (rfcExperimentQ h P Sc A) {true}

/-- The counter-wrapped adversary of any scheme `S` (for `lmsAlg` it is `counterWrap`, for `lmsAlgDet` `toDet (counterWrap)`). -/
noncomputable def counterWrapS (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : CounterAdversary (n := n)) : UnforgeableAdversary Sc :=
  ⟨(counterWrap h P A).main⟩

theorem counterWrapS_eq (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : CounterAdversary (n := n)) :
    counterWrapS h P Sc A = wrapX P Sc (counterRun P A) Prod.fst := by
  unfold counterWrapS wrapX counterRun
  congr 1
  funext pk
  simp [counterWrap, map_eq_bind_pure_comp]

/-- **Counter bound (generic)**: `rfcAdvantage S A ≤ unforgeableAdvantage (counter-wrapped A over S)`, for any scheme with
`lmsAlg`'s verifier (`lmsAlg`, `lmsAlgDet`). -/
theorem rfc_le_counter (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (hv : Sc.verify = (lmsAlg h P).verify) (A : CounterAdversary (n := n)) :
    rfcAdvantage h P Sc A ≤ unforgeableAdvantage ProbCompRuntime.probComp (counterWrapS h P Sc A) := by
  rw [counterWrapS_eq]
  exact rfcExpX_le_wrap h P Sc hv (counterRun P A) Prod.fst

/-- **Pair-fresh equality**: the `(σ*.q, m*)`-fresh RFC advantage EQUALS the counter-wrapped unforgeability advantage. -/
theorem rfcQ_eq_counter (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (hv : Sc.verify = (lmsAlg h P).verify) (A : CounterAdversary (n := n)) :
    rfcQAdvantage h P Sc A = unforgeableAdvantage ProbCompRuntime.probComp (counterWrapS h P Sc A) := by
  rw [counterWrapS_eq]
  exact rfcQExpX_eq h P Sc hv (counterRun P A) Prod.fst

/-- `rfcAdvantage ≤ rfcQAdvantage`. -/
theorem rfc_le_rfcQ (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : CounterAdversary (n := n)) : rfcAdvantage h P Sc A ≤ rfcQAdvantage h P Sc A :=
  rfcExpX_le h P Sc (counterRun P A) Prod.fst

/-- `rfc_le_counter` for `lmsAlg` (random `C`): the wrapper is `counterWrap`. -/
theorem rfc_le_counterWrap (A : CounterAdversary (n := n)) :
    rfcAdvantage h P (lmsAlg h P) A ≤ unforgeableAdvantage ProbCompRuntime.probComp (counterWrap h P A) :=
  rfc_le_counter h P (lmsAlg h P) rfl A

/-- `rfc_le_counter` for `lmsAlgDet` (the deployed signer): the wrapper is `toDet (counterWrap)`. -/
theorem rfcDet_le_counterWrap (A : CounterAdversary (n := n)) :
    rfcAdvantage h P (lmsAlgDet h P) A ≤
      unforgeableAdvantage ProbCompRuntime.probComp (toDet h P (counterWrap h P A)) :=
  rfc_le_counter h P (lmsAlgDet h P) (lmsAlgDet_verify_eq h P) A

/-! ### The restore-aware wallet -/

/-- The wallet oracle computation of `walletWrap`. -/
noncomputable def walletRun (A : WalletAdversary (n := n)) (pk : LmsPub n) :
    OracleComp (unifSpec + ((Leaf P × List UInt8) →ₒ LmsSig n)) ((List UInt8 × LmsSig n) × WState) :=
  (simulateQ (walletImpl P) (A.main pk)).run WState.init

/-- RFC experiment for the restore-aware wallet adversary (answered by `walletImpl`). -/
noncomputable def rfcExperimentW (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : WalletAdversary (n := n)) : ProbComp Bool := do
  let (pk, sk) ← Sc.keygen
  let ((r, _), log) ← Sc.runWithSigningOracle pk sk ((simulateQ (walletImpl P) (A.main pk)).run WState.init)
  pure (rfcWin h P pk log r.1 r.2)

noncomputable def rfcAdvantageW (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : WalletAdversary (n := n)) : ℝ≥0∞ :=
  ProbCompRuntime.probComp.evalDist (rfcExperimentW h P Sc A) {true}

/-- The wallet-wrapped adversary of any scheme `S` (for `lmsAlg` it is `walletWrap`). -/
noncomputable def walletWrapS (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : WalletAdversary (n := n)) : UnforgeableAdversary Sc :=
  ⟨(walletWrap h P A).main⟩

theorem walletWrapS_eq (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (A : WalletAdversary (n := n)) :
    walletWrapS h P Sc A = wrapX P Sc (walletRun P A) Prod.fst := by
  unfold walletWrapS wrapX walletRun
  congr 1
  funext pk
  simp [walletWrap, map_eq_bind_pure_comp]

/-- **Counter bound for the restore-aware wallet (generic in the scheme).** -/
theorem rfcW_le_wallet (Sc : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n))
    (hv : Sc.verify = (lmsAlg h P).verify) (A : WalletAdversary (n := n)) :
    rfcAdvantageW h P Sc A ≤ unforgeableAdvantage ProbCompRuntime.probComp (walletWrapS h P Sc A) := by
  rw [walletWrapS_eq]
  exact rfcExpX_le_wrap h P Sc hv (walletRun P A) Prod.fst

theorem rfcW_le_walletWrap (A : WalletAdversary (n := n)) :
    rfcAdvantageW h P (lmsAlg h P) A ≤ unforgeableAdvantage ProbCompRuntime.probComp (walletWrap h P A) :=
  rfcW_le_wallet h P (lmsAlg h P) rfl A

theorem rfcWDet_le_walletWrapDet (A : WalletAdversary (n := n)) :
    rfcAdvantageW h P (lmsAlgDet h P) A ≤ unforgeableAdvantage ProbCompRuntime.probComp (walletWrapDet h P A) :=
  rfcW_le_wallet h P (lmsAlgDet h P) (lmsAlgDet_verify_eq h P) A

/-! ### Corollaries (every hypothesis explicit) -/

/-- **`rfc_euf_cma`** (RANDOM `C`, NOT the deployed signer): the RFC 8554 interface EUF-CMA bound for the counter
wallet over `lmsAlg`; hypotheses `P.Valid`, `p ≤ 2^16` (as `lms_euf_cma_counter`). Labels: classical, single key;
same-`(q, m)` retry and faulted re-sign not covered; byte decoding executed only. -/
theorem rfc_euf_cma (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : CounterAdversary (n := n)) :
    rfcAdvantage h P (lmsAlg h P) A ≤
      prfAdvantage (seedPrf h) (Bprf h P (counterWrap h P A)) +
      SM_DT_RTCR_Advantage (Bmsg h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bchain h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bpk h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bleaf h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bintr h P (counterWrap h P A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (counterWrap h P A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (counterWrap h P A) q i k)) :=
  (rfc_le_counterWrap h P A).trans (lms_euf_cma_counter h P hP hp16 A)

/-- **`rfc_euf_cma_det`** (the proposed signer, `C = PRF(I, SEED, q)`): RFC interface bound for the counter wallet
over `lmsAlgDet`; hypotheses `P.Valid`, `p ≤ 0xFFFD` (as `lms_euf_cma_det_counter`). Labels: classical, single key;
same-`(q, m)` retry and faulted re-sign not covered; byte decoding executed only. -/
theorem rfc_euf_cma_det (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : CounterAdversary (n := n)) :
    rfcAdvantage h P (lmsAlgDet h P) A ≤
      prfAdvantage (seedPrf h) (BprfDet h P (toDet h P (counterWrap h P A))) +
      prfAdvantage (seedPrf h) (BprfWin h P (counterWrap h P A)) +
      (prfAdvantage (seedPrf h) (Bprf h P (counterWrap h P A)) +
      SM_DT_RTCR_Advantage (Bmsg h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bchain h P (counterWrap h P A)) + SM_DT_TCR_Advantage (Bpk h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bleaf h P (counterWrap h P A)) + SM_DT_TCR_Advantage (Bintr h P (counterWrap h P A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (counterWrap h P A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (counterWrap h P A) q i k))) :=
  (rfcDet_le_counterWrap h P A).trans (lms_euf_cma_det_counter h P hP hpC A)

/-- **`rfc_euf_cma_wallet`** (random `C`, NOT the deployed signer): restore-aware wallet; hypothesis `WalletReleased`
(a storage assumption, not provable in Lean) plus `Valid`, `p ≤ 2^16`. -/
theorem rfc_euf_cma_wallet (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : WalletAdversary (n := n))
    (hR : WalletReleased P A) :
    rfcAdvantageW h P (lmsAlg h P) A ≤
      prfAdvantage (seedPrf h) (Bprf h P (walletWrap h P A)) +
      SM_DT_RTCR_Advantage (Bmsg h P (walletWrap h P A)) +
      SM_DT_TCR_Advantage (Bchain h P (walletWrap h P A)) +
      SM_DT_TCR_Advantage (Bpk h P (walletWrap h P A)) +
      SM_DT_TCR_Advantage (Bleaf h P (walletWrap h P A)) +
      SM_DT_TCR_Advantage (Bintr h P (walletWrap h P A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (walletWrap h P A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (walletWrap h P A) q i k)) :=
  (rfcW_le_walletWrap h P A).trans (lms_euf_cma_wallet h P hP hp16 A hR)

/-- **`rfc_euf_cma_det_wallet`** (the proposed signer): restore-aware wallet over `lmsAlgDet`; hypothesis
`WalletReleased` (a storage assumption) plus `Valid`, `p ≤ 0xFFFD`. -/
theorem rfc_euf_cma_det_wallet (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : WalletAdversary (n := n))
    (hR : WalletReleased P A) :
    rfcAdvantageW h P (lmsAlgDet h P) A ≤
      prfAdvantage (seedPrf h) (BprfDet h P (walletWrapDet h P A)) +
      prfAdvantage (seedPrf h) (BprfWin h P (toRand h P (walletWrapDet h P A))) +
      (prfAdvantage (seedPrf h) (Bprf h P (toRand h P (walletWrapDet h P A))) +
      SM_DT_RTCR_Advantage (Bmsg h P (toRand h P (walletWrapDet h P A))) +
      SM_DT_TCR_Advantage (Bchain h P (toRand h P (walletWrapDet h P A))) +
      SM_DT_TCR_Advantage (Bpk h P (toRand h P (walletWrapDet h P A))) +
      SM_DT_TCR_Advantage (Bleaf h P (toRand h P (walletWrapDet h P A))) +
      SM_DT_TCR_Advantage (Bintr h P (toRand h P (walletWrapDet h P A))) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1),
            SM_DT_PRE_Advantage (Bpre h P (toRand h P (walletWrapDet h P A)) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2),
            SM_DT_UD_Advantage (Bud h P (toRand h P (walletWrapDet h P A)) q i k))) :=
  (rfcWDet_le_walletWrapDet h P A).trans (lms_euf_cma_det_wallet h P hP hpC A hR)

end rfc

/-- The RFC 8554 SHA-256/M32 parameter set `(H, LMOTS-W)`. -/
abbrev sha256P (hh lw : ℕ) : LmsParams 32 := lmsSha256M32 hh (lmotsSha256N32 lw)

/-- **`rfc_euf_cma_sha256`** (random `C`, NOT the deployed signer): the SHA-256 counter form over the RFC 8554 sets
`H ∈ {5,10,15,20,25}`, `W ∈ {1,2,4,8}`; no hypothesis beyond the parameter choice. -/
theorem rfc_euf_cma_sha256 (hh : ℕ) (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25)
    (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) (A : CounterAdversary (n := 32)) :
    rfcAdvantage sha256Hash (sha256P hh lw) (lmsAlg sha256Hash (sha256P hh lw)) A ≤
      prfAdvantage (seedPrf sha256Hash) (Bprf sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)) +
      SM_DT_RTCR_Advantage (Bmsg sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)) +
      SM_DT_TCR_Advantage (Bchain sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)) +
      SM_DT_TCR_Advantage (Bpk sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)) +
      SM_DT_TCR_Advantage (Bleaf sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)) +
      SM_DT_TCR_Advantage (Bintr sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)) +
      ∑ q ∈ Finset.range (2 ^ (sha256P hh lw).h), ∑ i ∈ Finset.range (sha256P hh lw).ots.p,
        (∑ α ∈ Finset.range ((sha256P hh lw).ots.w - 1),
            SM_DT_PRE_Advantage (Bpre sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A) q i α) +
         ∑ k ∈ Finset.range ((sha256P hh lw).ots.w - 2),
            SM_DT_UD_Advantage (Bud sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A) q i k)) :=
  (rfc_le_counterWrap sha256Hash (sha256P hh lw) A).trans (lms_euf_cma_sha256_counter hh hhh lw hlw A)

/-- **`rfc_euf_cma_det_sha256`**: deterministic C, the deployed signer; classical, single key, EUF only; faulted
re-sign not covered; a same-`(q, m)` retry is covered only through `lms_euf_cma_det_memo` (memoized retry), not here; the
byte decoding of signatures is not covered here. SHA-256 instance over RFC 8554
`H ∈ {5,10,15,20,25}`, `W ∈ {1,2,4,8}`. -/
theorem rfc_euf_cma_det_sha256 (hh : ℕ) (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25)
    (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) (A : CounterAdversary (n := 32)) :
    rfcAdvantage sha256Hash (sha256P hh lw) (lmsAlgDet sha256Hash (sha256P hh lw)) A ≤
      prfAdvantage (seedPrf sha256Hash) (BprfDet sha256Hash (sha256P hh lw)
        (toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A))) +
      prfAdvantage (seedPrf sha256Hash) (BprfWin sha256Hash (sha256P hh lw)
        (toRand sha256Hash (sha256P hh lw) (toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)))) +
      (prfAdvantage (seedPrf sha256Hash) (Bprf sha256Hash (sha256P hh lw)
        (toRand sha256Hash (sha256P hh lw) (toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)))) +
      SM_DT_RTCR_Advantage (Bmsg sha256Hash (sha256P hh lw)
        (toRand sha256Hash (sha256P hh lw) (toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)))) +
      SM_DT_TCR_Advantage (Bchain sha256Hash (sha256P hh lw)
        (toRand sha256Hash (sha256P hh lw) (toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)))) +
      SM_DT_TCR_Advantage (Bpk sha256Hash (sha256P hh lw)
        (toRand sha256Hash (sha256P hh lw) (toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)))) +
      SM_DT_TCR_Advantage (Bleaf sha256Hash (sha256P hh lw)
        (toRand sha256Hash (sha256P hh lw) (toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)))) +
      SM_DT_TCR_Advantage (Bintr sha256Hash (sha256P hh lw)
        (toRand sha256Hash (sha256P hh lw) (toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A)))) +
      ∑ q ∈ Finset.range (2 ^ (sha256P hh lw).h), ∑ i ∈ Finset.range (sha256P hh lw).ots.p,
        (∑ α ∈ Finset.range ((sha256P hh lw).ots.w - 1),
            SM_DT_PRE_Advantage (Bpre sha256Hash (sha256P hh lw)
              (toRand sha256Hash (sha256P hh lw) (toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A))) q i α) +
         ∑ k ∈ Finset.range ((sha256P hh lw).ots.w - 2),
            SM_DT_UD_Advantage (Bud sha256Hash (sha256P hh lw)
              (toRand sha256Hash (sha256P hh lw) (toDet sha256Hash (sha256P hh lw) (counterWrap sha256Hash (sha256P hh lw) A))) q i k))) :=
  (rfcDet_le_counterWrap sha256Hash (sha256P hh lw) A).trans
    (lms_euf_cma_det_sha256 hh lw hhh hlw _ (counterWrap_leafDistinct sha256Hash (sha256P hh lw) A))

end Wallet.PQ
