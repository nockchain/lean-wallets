import Wallet.Tx.VerifyTx
import Wallet.Followup.SkLimbs
import VCVio.CryptoFoundations.SignatureAlg

/-! # Tx authorization from the NAMED multi-key EUF-CMA assumption

* `MultiKeyEUF alg runtime N Eff ε` (named hypothesis): every multi-key adversary in the resource
  class `Eff` (signing oracles for `N` honest keys plus the scheme's ambient oracles, e.g. a random
  oracle as in the single-key bound) forges a valid signature, under some honest key `i`, on a message never
  queried to key `i`, with probability `≤ ε`.  Generic over any VCVio `SignatureAlg` and runtime.
* `txAdvantage_le_multiKey` (per adversary, no assumption): for a scheme whose verification is the
  `verifyStrict`, the probability that a tx adversary outputs `(c, tx)` with
  `verifyTx c tx = true` and a signature job under an honest key on a sig-hash that key never signed
  (`ForgedAuth`; `%pkh` form `ForgedPkh`) is `≤` the multi-key advantage of the explicit
  deterministic reduction `reduce adv` (forward every query, keep a copy of the signing log, output
  the fresh honest job).  No collision term: the oracles sign sig-hashes, and freshness is on the
  sig-hash.
* `tx_auth_of_multiKeyEUF`: the deployed instance `cheetahStd` (keygen `k ← ZMod n`, deployed
  deterministic `Schnorr.sign`, verification `verifyStrict` with the real Tip5).

LIMITS (stated):
* Freshness is per sig-hash.  A spend-level statement ("key `i` never signed a SPEND with this
  digest") would add the sig-hash collision term of `Wallet.SigHash.Game.spend_binding'` (ROM on
  the sponge); it is not composed here.
* `cheetahStd` is the standard model (Tip5 concrete).  The single-key bound is in the ROM, so it supports
  `MultiKeyEUF cheetahStd` only heuristically; see `AuthHybrid.lean` for the `N · ε` reduction to
  single-user EUF-CMA of the same scheme.
* `Eff` is a parameter: over ALL (unbounded) adversaries `MultiKeyEUF` with small `ε` is false.
* The scheme's `sign` answers a failure (`none`) of `Schnorr.sign` with `(0, 0)`.
-/

set_option autoImplicit false

open OracleSpec OracleComp SignatureAlg MeasureTheory
open scoped ENNReal

namespace Wallet.Tx.Auth

section generic

variable {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}

/-- The signing oracles of `N` keys as one family: query `(i, m)` asks key `i` to sign `m`. -/
abbrev MKSpec (N : ℕ) (M S : Type) := (Fin N × M →ₒ S)

/-- `N` independent runs of `alg.keygen`, key `0` first. -/
def keygenN (alg : SignatureAlg (OracleComp spec) M PK SK S) :
    (N : ℕ) → OracleComp spec ((Fin N → PK) × (Fin N → SK))
  | 0 => pure (Fin.elim0, Fin.elim0)
  | N + 1 => do
      let k ← alg.keygen
      let ks ← keygenN alg N
      pure (Fin.cons k.1 ks.1, Fin.cons k.2 ks.2)

/-- The logged multi-key signing oracle: `(i, m)` is answered by `alg.sign (pks i) (sks i) m`. -/
def mkOracle (alg : SignatureAlg (OracleComp spec) M PK SK S) {N : ℕ}
    (pks : Fin N → PK) (sks : Fin N → SK) :
    QueryImpl (MKSpec N M S) (WriterT (QueryLog (MKSpec N M S)) (OracleComp spec)) :=
  QueryImpl.withLogging fun q => alg.sign (pks q.1) (sks q.1) q.2

/-- Run a program against the ambient oracles and the `N` logged signing oracles. -/
def mkRun (alg : SignatureAlg (OracleComp spec) M PK SK S) {N : ℕ}
    (pks : Fin N → PK) (sks : Fin N → SK) {α : Type}
    (oa : OracleComp (spec + MKSpec N M S) α) : OracleComp spec (α × QueryLog (MKSpec N M S)) :=
  (simulateQ (spec.passthrough + mkOracle alg pks sks) oa).run

/-- Adversary-side logging of the signing queries (all queries forwarded unchanged). -/
def selfLog {N : ℕ} :
    QueryImpl (spec + MKSpec N M S)
      (WriterT (QueryLog (MKSpec N M S)) (OracleComp (spec + MKSpec N M S)))
  | .inl t => (monadLift (query (spec := spec + MKSpec N M S) (.inl t) :
      OracleComp (spec + MKSpec N M S) _) : WriterT _ _ _)
  | .inr q => do
      let u ← (monadLift (query (spec := spec + MKSpec N M S) (.inr q) :
        OracleComp (spec + MKSpec N M S) S) : WriterT _ _ _)
      tell [⟨q, u⟩]
      pure u

/-- **Fusion**: the adversary's own log of its signing queries is the experiment's log. -/
theorem mkRun_selfLog (alg : SignatureAlg (OracleComp spec) M PK SK S) {N : ℕ}
    (pks : Fin N → PK) (sks : Fin N → SK) {α : Type}
    (oa : OracleComp (spec + MKSpec N M S) α) :
    mkRun alg pks sks (simulateQ selfLog oa).run =
      (fun z => ((z.1, z.2), z.2)) <$> mkRun alg pks sks oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [mkRun]
  | query_bind t k ih =>
    simp only [mkRun, mkOracle, QueryImpl.passthrough_add] at ih
    cases t with
    | inl t => simp [mkRun, selfLog, mkOracle, ih]
    | inr q => simp [mkRun, selfLog, mkOracle, ih]

theorem mkRun_map (alg : SignatureAlg (OracleComp spec) M PK SK S) {N : ℕ}
    (pks : Fin N → PK) (sks : Fin N → SK) {α β : Type} (f : α → β)
    (oa : OracleComp (spec + MKSpec N M S) α) :
    mkRun alg pks sks (f <$> oa) = (fun z => (f z.1, z.2)) <$> mkRun alg pks sks oa := by
  simp [mkRun]

/-! ## The multi-key EUF-CMA game and the named assumption -/

/-- A multi-key EUF-CMA adversary: given the `N` honest public keys, it runs with the ambient
oracles (e.g. a random oracle) and the `N` signing oracles, and outputs `(i, m, σ)`, a claimed
forgery under key `i`. -/
structure MultiKeyAdversary (_alg : SignatureAlg (OracleComp spec) M PK SK S) (N : ℕ) where
  main (pks : Fin N → PK) : OracleComp (spec + MKSpec N M S) (Fin N × M × S)

open scoped Classical in
/-- The multi-key experiment: `N` honest keys, logged per-key signing oracles; the adversary wins
iff its signature verifies under `pks i` and `(i, m)` was never queried (key `i` never signed `m`). -/
noncomputable def multiKeyExperiment {alg : SignatureAlg (OracleComp spec) M PK SK S} {N : ℕ}
    (adv : MultiKeyAdversary alg N) : OracleComp spec Bool := do
  let ks ← keygenN alg N
  let r ← mkRun alg ks.1 ks.2 (adv.main ks.1)
  let v ← alg.verify (ks.1 r.1.1) r.1.2.1 r.1.2.2
  return (!r.2.wasQueried (r.1.1, r.1.2.1) && v)

/-- Success probability in the multi-key experiment. -/
noncomputable def multiKeyAdvantage {alg : SignatureAlg (OracleComp spec) M PK SK S} {N : ℕ}
    (runtime : ProbCompRuntime (OracleComp spec)) (adv : MultiKeyAdversary alg N) : ℝ≥0∞ :=
  runtime.evalDist (multiKeyExperiment adv) {true}

/-- **`MultiKeyEUF` — the NAMED assumption** (acceptance criterion 1: Schnorr unforgeability as a
named assumption).  Every multi-key adversary in the resource class `Eff` (query budgets, running
time: any predicate the user fixes) forges, for some honest key, a valid signature on a message
never queried to that key's oracle, with probability `≤ ε`.

Vacuity: `multiKeyEUF_one` shows `MultiKeyEUF alg runtime N Eff 1` for every `Eff`, so the
hypothesis is satisfiable.  For `Eff = ⊤` (all adversaries, unbounded) and small `ε` it is FALSE for
any discrete-log signature scheme (brute-force the key): `Eff` must encode the resource bounds; it
is a parameter, not fixed here. -/
def MultiKeyEUF (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (runtime : ProbCompRuntime (OracleComp spec)) (N : ℕ)
    (Eff : MultiKeyAdversary alg N → Prop) (ε : ℝ≥0∞) : Prop :=
  ∀ adv, Eff adv → multiKeyAdvantage runtime adv ≤ ε

/-- Satisfiability of the named hypothesis: every probability is `≤ 1`. -/
theorem multiKeyEUF_one (alg : SignatureAlg (OracleComp spec) M PK SK S)
    (runtime : ProbCompRuntime (OracleComp spec)) (N : ℕ)
    (Eff : MultiKeyAdversary alg N → Prop) : MultiKeyEUF alg runtime N Eff 1 :=
  fun adv _ => by
    unfold multiKeyAdvantage
    exact (measure_mono (Set.subset_univ _)).trans (runtime.evalDist_apply_univ_le_one _)

end generic

/-! ## Transactions: the tx-forging game and the deterministic reduction -/

section tx

open NockchainTx

/-- Signature type of the deployed scheme: `(chal, s)`. -/
abbrev Sig := ℕ × ℕ

/-- The signing-oracle family of `N` deployed keys: messages are sig-hash limb lists. -/
abbrev TxSpec (N : ℕ) := MKSpec N (List ℕ) Sig

variable {ι : Type} {spec : OracleSpec ι} {SK : Type}

/-- A tx adversary: given the `N` honest public keys and signing access to each of them (on any
message, in particular on any sig-hash), it outputs a context and a transaction. -/
structure TxAdversary (_alg : SignatureAlg (OracleComp spec) (List ℕ) Wallet.Cheetah.Pt SK Sig)
    (N : ℕ) where
  main (pks : Fin N → Wallet.Cheetah.Pt) : OracleComp (spec + TxSpec N) (TxCtx × V1.RawTx)

/-- Some signature job of `tx` is under honest key `i` and its message (the spend's sig-hash) was
never signed by key `i`. -/
def FreshJob {N : ℕ} (pks : Fin N → Wallet.Cheetah.Pt) (c : TxCtx) (tx : V1.RawTx)
    (log : QueryLog (TxSpec N)) : Prop :=
  ∃ j ∈ sigJobs c tx, ∃ i, j.1 = pks i ∧ (i, j.2.1) ∉ log.map (fun e => e.1)

/-- **Forged authorization**: `verifyTx c tx = true` and some signature job of `tx` (a `%1` pkh
entry or a `%0` legacy entry) is under an honest key on a sig-hash that key never signed. -/
def ForgedAuth {N : ℕ} (pks : Fin N → Wallet.Cheetah.Pt) (c : TxCtx) (tx : V1.RawTx)
    (log : QueryLog (TxSpec N)) : Prop :=
  verifyTx c tx = true ∧ FreshJob pks c tx log

/-- The `%pkh` form of the event: an accepted tx has a `%1` spend whose witness pkh
map carries an entry with an honest public key, on a sig-hash that key never signed. -/
def ForgedPkh {N : ℕ} (pks : Fin N → Wallet.Cheetah.Pt) (c : TxCtx) (tx : V1.RawTx)
    (log : QueryLog (TxSpec N)) : Prop :=
  verifyTx c tx = true ∧ ∃ sp ∈ tx.spends, ∃ w, sp.authorization = .witness w ∧
    ∃ s, Canonical.V1.pkhSignature? w.pkhSignature = some s ∧ ∃ e ∈ Cheetah.pkhEntries s,
      ∃ i, ptOfPubkey e.2.pubkey = pks i ∧ (i, (sigHashSem sp).limbs) ∉ log.map (fun e => e.1)

theorem forgedPkh_forgedAuth {N : ℕ} {pks : Fin N → Wallet.Cheetah.Pt} {c : TxCtx}
    {tx : V1.RawTx} {log : QueryLog (TxSpec N)} (h : ForgedPkh pks c tx log) :
    ForgedAuth pks c tx log := by
  obtain ⟨hv, sp, hsp, w, hw, s, hs, e, he, i, hi, hf⟩ := h
  refine ⟨hv, jobOf (sigHashSem sp).limbs e.2.pubkey e.2.signature, ?_, i, hi, hf⟩
  rw [mem_sigJobs]
  refine ⟨sp, hsp, ?_⟩
  simp only [spendJobs, hw, hs, List.mem_map]
  exact ⟨e, he, rfl⟩

open scoped Classical in
/-- The tx experiment for an event `E` on `(honest keys, c, tx, signing log)`. -/
noncomputable def txExperiment {alg : SignatureAlg (OracleComp spec) (List ℕ) Wallet.Cheetah.Pt SK Sig}
    {N : ℕ} (E : (Fin N → Wallet.Cheetah.Pt) → TxCtx → V1.RawTx → QueryLog (TxSpec N) → Prop)
    (adv : TxAdversary alg N) : OracleComp spec Bool := do
  let ks ← keygenN alg N
  let r ← mkRun alg ks.1 ks.2 (adv.main ks.1)
  return decide (E ks.1 r.1.1 r.1.2 r.2)

/-- Probability of the event `E` in the tx experiment. -/
noncomputable def txAdvantage {alg : SignatureAlg (OracleComp spec) (List ℕ) Wallet.Cheetah.Pt SK Sig}
    {N : ℕ} (runtime : ProbCompRuntime (OracleComp spec))
    (E : (Fin N → Wallet.Cheetah.Pt) → TxCtx → V1.RawTx → QueryLog (TxSpec N) → Prop)
    (adv : TxAdversary alg N) : ℝ≥0∞ :=
  runtime.evalDist (txExperiment E adv) {true}

open scoped Classical in
/-- The forgery the reduction extracts: a fresh honest job if there is one. -/
noncomputable def pick {N : ℕ} [NeZero N] (pks : Fin N → Wallet.Cheetah.Pt) (c : TxCtx)
    (tx : V1.RawTx) (log : QueryLog (TxSpec N)) : Fin N × List ℕ × Sig :=
  if h : FreshJob pks c tx log then
    (Classical.choose (Classical.choose_spec h).2, (Classical.choose h).2.1,
      (Classical.choose h).2.2)
  else (0, [], (0, 0))

theorem pick_spec {N : ℕ} [NeZero N] {pks : Fin N → Wallet.Cheetah.Pt} {c : TxCtx}
    {tx : V1.RawTx} {log : QueryLog (TxSpec N)} (h : FreshJob pks c tx log) :
    ∃ j ∈ sigJobs c tx, pick pks c tx log = ((pick pks c tx log).1, j.2.1, j.2.2) ∧
      j.1 = pks (pick pks c tx log).1 ∧
      ((pick pks c tx log).1, j.2.1) ∉ log.map (fun e => e.1) := by
  have hs := Classical.choose_spec h
  have hi := Classical.choose_spec hs.2
  refine ⟨Classical.choose h, hs.1, ?_⟩
  simp only [pick, h, dite_true]
  exact ⟨trivial, hi.1, hi.2⟩

/-- **The reduction** (deterministic, no rewinding, no guessing): run the tx adversary, forwarding
every query unchanged and keeping its own copy of the signing log; output the fresh honest job
(key index, sig-hash, signature). -/
noncomputable def reduce {alg : SignatureAlg (OracleComp spec) (List ℕ) Wallet.Cheetah.Pt SK Sig}
    {N : ℕ} [NeZero N] (adv : TxAdversary alg N) : MultiKeyAdversary alg N where
  main pks := (fun z => pick pks z.1.1 z.1.2 z.2) <$> (simulateQ selfLog (adv.main pks)).run

open scoped Classical in
/-- **Tx forgery ≤ multi-key forgery, per adversary.**  For any scheme whose verification is the
`verifyStrict` and any event `E` that implies `ForgedAuth`, the tx adversary's success
probability is at most the multi-key advantage of `reduce adv`.  No sig-hash collision term: the
signing oracles sign sig-hashes, and `ForgedAuth` asks for a sig-hash the key never signed. -/
theorem txAdvantage_le_multiKey
    (alg : SignatureAlg (OracleComp spec) (List ℕ) Wallet.Cheetah.Pt SK Sig)
    (hver : ∀ pk m σ, alg.verify pk m σ =
      pure (Wallet.Cheetah.Schnorr.verifyStrict pk m σ.1 σ.2))
    (runtime : ProbCompRuntime (OracleComp spec)) {N : ℕ} [NeZero N]
    (E : (Fin N → Wallet.Cheetah.Pt) → TxCtx → V1.RawTx → QueryLog (TxSpec N) → Prop)
    (hE : ∀ pks c tx log, E pks c tx log → ForgedAuth pks c tx log)
    (adv : TxAdversary alg N) :
    txAdvantage runtime E adv ≤ multiKeyAdvantage runtime (reduce adv) := by
  let X := (Fin N → Wallet.Cheetah.Pt) × ((TxCtx × V1.RawTx) × QueryLog (TxSpec N))
  let _ : MeasurableSpace X := ⊤
  let joint : OracleComp spec X := do
    let ks ← keygenN alg N
    let r ← mkRun alg ks.1 ks.2 (adv.main ks.1)
    pure (ks.1, r)
  let ftx : X → Bool := fun x => decide (E x.1 x.2.1.1 x.2.1.2 x.2.2)
  let fmk : X → Bool := fun x =>
    !x.2.2.wasQueried ((pick x.1 x.2.1.1 x.2.1.2 x.2.2).1,
        (pick x.1 x.2.1.1 x.2.1.2 x.2.2).2.1) &&
      Wallet.Cheetah.Schnorr.verifyStrict (x.1 (pick x.1 x.2.1.1 x.2.1.2 x.2.2).1)
        (pick x.1 x.2.1.1 x.2.1.2 x.2.2).2.1 (pick x.1 x.2.1.1 x.2.1.2 x.2.2).2.2.1
        (pick x.1 x.2.1.1 x.2.1.2 x.2.2).2.2.2
  have h1 : txExperiment E adv = ftx <$> joint := by
    simp [txExperiment, joint, ftx]
  have h2 : multiKeyExperiment (reduce adv) = fmk <$> joint := by
    simp [multiKeyExperiment, reduce, joint, fmk, mkRun_map, mkRun_selfLog, hver]
    congr!
  have hf : Measurable ftx := Measurable.of_discrete
  have hg : Measurable fmk := Measurable.of_discrete
  rw [txAdvantage, multiKeyAdvantage, h1, h2, runtime.evalDist_map _ hf,
    runtime.evalDist_map _ hg, Measure.map_apply hf (measurableSet_singleton true),
    Measure.map_apply hg (measurableSet_singleton true)]
  apply measure_mono
  intro x hx
  simp only [Set.mem_preimage, Set.mem_singleton_iff, ftx, decide_eq_true_eq] at hx
  obtain ⟨hv, hfresh⟩ := hE _ _ _ _ hx
  obtain ⟨j, hj, hp, hpk, hnq⟩ := pick_spec hfresh
  have hs := verifyTx_strict hv j hj
  simp only [Set.mem_preimage, Set.mem_singleton_iff, fmk, Bool.and_eq_true, Bool.not_eq_true',
    QueryLog.wasQueried_eq_decide_mem_map_fst, decide_eq_false_iff_not]
  rw [hp]
  exact ⟨hnq, by rw [← hpk]; exact hs⟩

/-- **`tx_auth_of_multiKeyEUF`** (generic form).  Under the named assumption `MultiKeyEUF … ε`, any
tx adversary whose reduction lies in the resource class forges an authorization with probability
`≤ ε`. -/
theorem tx_auth_of_multiKeyEUF_generic
    (alg : SignatureAlg (OracleComp spec) (List ℕ) Wallet.Cheetah.Pt SK Sig)
    (hver : ∀ pk m σ, alg.verify pk m σ =
      pure (Wallet.Cheetah.Schnorr.verifyStrict pk m σ.1 σ.2))
    (runtime : ProbCompRuntime (OracleComp spec)) {N : ℕ} [NeZero N]
    (Eff : MultiKeyAdversary alg N → Prop) {ε : ℝ≥0∞}
    (hEUF : MultiKeyEUF alg runtime N Eff ε)
    (adv : TxAdversary alg N) (hEff : Eff (reduce adv)) :
    txAdvantage runtime ForgedAuth adv ≤ ε :=
  (txAdvantage_le_multiKey alg hver runtime ForgedAuth (fun _ _ _ _ h => h) adv).trans
    (hEUF _ hEff)

end tx

/-! ## The deployed scheme (standard model: the challenge hash is the real Tip5) -/

section deployed

open NockchainTx Wallet.Cheetah Wallet.Cheetah.Curve

/-- The deployed Cheetah Schnorr scheme as a VCVio `SignatureAlg` over `ProbComp`:
`keygen` samples `k` uniform in `ZMod n` (pk = `chScal k gen`, sk = the deployed 8×32-bit limbs,
`Followup.deployedSkLimbs`); `sign` is the deployed deterministic `Schnorr.sign` (a failure,
`none`, is answered by the junk signature `(0, 0)`, which `verifyStrict` rejects); `verify` is the
`verifyStrict`, with the REAL Tip5 `hashVarlen`. -/
noncomputable def cheetahStd : SignatureAlg ProbComp (List ℕ) Pt (List ℕ) Sig where
  keygen := do
    let k ← $ᵗ (ZMod n)
    pure (chScal k.val gen, List.ofFn fun i => (Wallet.Followup.deployedSkLimbs k i).val)
  sign _ sk m := pure ((Schnorr.sign sk m).getD (0, 0))
  verify pk m σ := pure (Schnorr.verifyStrict pk m σ.1 σ.2)

/-- **`tx_auth_of_multiKeyEUF`**: under the named assumption `MultiKeyEUF cheetahStd … ε` for the
deployed scheme, a tx adversary with signing access to `N` honest deployed keys outputs `(c, tx)`
with `verifyTx c tx = true` and an authorization (a `%1` pkh entry or a `%0` legacy entry) under an
honest key on a sig-hash that key never signed, with probability `≤ ε`. -/
theorem tx_auth_of_multiKeyEUF {N : ℕ} [NeZero N]
    (Eff : MultiKeyAdversary cheetahStd N → Prop) {ε : ℝ≥0∞}
    (hEUF : MultiKeyEUF cheetahStd ProbCompRuntime.probComp N Eff ε)
    (adv : TxAdversary cheetahStd N) (hEff : Eff (reduce adv)) :
    txAdvantage ProbCompRuntime.probComp ForgedAuth adv ≤ ε :=
  tx_auth_of_multiKeyEUF_generic cheetahStd (fun _ _ _ => rfl) _ Eff hEUF adv hEff

/-- The `%pkh` form. -/
theorem tx_pkh_auth_of_multiKeyEUF {N : ℕ} [NeZero N]
    (Eff : MultiKeyAdversary cheetahStd N → Prop) {ε : ℝ≥0∞}
    (hEUF : MultiKeyEUF cheetahStd ProbCompRuntime.probComp N Eff ε)
    (adv : TxAdversary cheetahStd N) (hEff : Eff (reduce adv)) :
    txAdvantage ProbCompRuntime.probComp ForgedPkh adv ≤ ε :=
  (txAdvantage_le_multiKey cheetahStd (fun _ _ _ => rfl) _ ForgedPkh
    (fun _ _ _ _ h => forgedPkh_forgedAuth h) adv).trans (hEUF _ hEff)

end deployed

end Wallet.Tx.Auth
