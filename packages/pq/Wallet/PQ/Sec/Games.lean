/-
  Wallet.PQ.Sec.Games — the games of the LMS EUF-CMA bound, in the REAL game G0
.

  * the bridge `LmsHash n` ↔ VCVio `TweakableHash` / `TweakableHashCollection` (tweaks = the RFC `(I,q,i,j)`/`D_*`
    prefixes, seed = `I`), by `rfl` evaluation lemmas;
  * `G0`: keygen, `runWithSigningOracle`, verify, returning keys, forgery, signing log and the verify bit;
    `unforgeableAdvantage = Pr[G0 : win]`;
  * `signedOfLog` and the three bridge lemmas: (1) every logged signature is `signAt` of the real key for its logged
    randomizer (`G0_log_honest`), (2) the leaves of the log are `Nodup` under `LeafDistinct` (`G0_support`),
    (3) `win` gives `hver` and `hfresh` of `findWitness_isSome` (`win_witness`);
  * the witness-kind events of `G0`, `chainPreAdv`, and the union bound
    `Pr[G0 : win] ≤ msgColl + chainTcr + pkTcr + leafTcr + nodeTcr + ∑ q<2^h, ∑ i<p, chainPreAdv q i`.
  Kernel only; every assumption game bound is a later increment.
-/
import Wallet.PQ.State
import Wallet.PQ.Sec.Extract
import VCVio.CryptoFoundations.TweakableHash
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open scoped ENNReal

namespace Wallet.PQ

/-! ### The bridge to VCVio's tweakable hashes -/

/-- Tweaks: the RFC 8554 positions `(q, i, j)` of a chain step, and the `q`/node-number prefixes of the four
domain-separated hashes (`D_PBLC`, `D_MESG`, `D_LEAF`, `D_INTR`). -/
inductive LmsTweak
  | chain (q i j : ℕ)
  | pblc (q : ℕ)
  | mesg (q : ℕ)
  | leaf (r : ℕ)
  | intr (r : ℕ)

/-- Members of the LMS hash collection. -/
inductive LmsRole
  | chain | pblc | mesg | leaf | intr

/-- Message type of each member. -/
def LmsRole.Msg (n : ℕ) : LmsRole → Type
  | .chain => Dig n
  | .pblc => List (Dig n)
  | .mesg => List UInt8 × Dig n
  | .leaf => Dig n
  | .intr => Dig n × Dig n

namespace LmsHash
variable {n : ℕ} (h : LmsHash n)

/-- Chain step `F` as a tweakable hash (seed `I`, tweak `.chain q i j`; other tweaks return the zero digest). -/
noncomputable def chainTH : TweakableHash Ident LmsTweak (Dig n) (Dig n) where
  seedGen := $ᵗ Ident
  eval I t x := match t with
    | .chain q i j => h.F I q i j x
    | _ => Dig.zero n

/-- Message hash `Q` as a tweakable hash (tweak `.mesg q`, message `(m, C)`: message first, as in VCVio's rTCR). -/
noncomputable def msgTH : TweakableHash Ident LmsTweak (List UInt8 × Dig n) (Dig n) where
  seedGen := $ᵗ Ident
  eval I t Cm := match t with
    | .mesg q => h.Q I q Cm.2 Cm.1
    | _ => Dig.zero n

/-- OTS public-key compression `Kpk` (tweak `.pblc q`). -/
noncomputable def pkTH : TweakableHash Ident LmsTweak (List (Dig n)) (Dig n) where
  seedGen := $ᵗ Ident
  eval I t zs := match t with
    | .pblc q => h.Kpk I q zs
    | _ => Dig.zero n

/-- Leaf hash (tweak `.leaf r`). -/
noncomputable def leafTH : TweakableHash Ident LmsTweak (Dig n) (Dig n) where
  seedGen := $ᵗ Ident
  eval I t K := match t with
    | .leaf r => h.leaf I r K
    | _ => Dig.zero n

/-- Interior node hash (tweak `.intr r`). -/
noncomputable def intrTH : TweakableHash Ident LmsTweak (Dig n × Dig n) (Dig n) where
  seedGen := $ᵗ Ident
  eval I t lr := match t with
    | .intr r => h.node I r lr.1 lr.2
    | _ => Dig.zero n

/-- The five members as one collection sharing the seed `I` and the tweak space. -/
def coll : TweakableHashCollection LmsRole Ident LmsTweak (Dig n) where
  Msg := LmsRole.Msg n
  eval
    | .chain => fun I t x => match t with | .chain q i j => h.F I q i j x | _ => Dig.zero n
    | .pblc => fun I t zs => match t with | .pblc q => h.Kpk I q zs | _ => Dig.zero n
    | .mesg => fun I t mC => match t with | .mesg q => h.Q I q mC.2 mC.1 | _ => Dig.zero n
    | .leaf => fun I t K => match t with | .leaf r => h.leaf I r K | _ => Dig.zero n
    | .intr => fun I t lr => match t with | .intr r => h.node I r lr.1 lr.2 | _ => Dig.zero n

theorem chainTH_eval (I : Ident) (q i j : ℕ) (x : Dig n) :
    h.chainTH.eval I (.chain q i j) x = h.F I q i j x := rfl
theorem msgTH_eval (I : Ident) (q : ℕ) (C : Dig n) (m : List UInt8) :
    h.msgTH.eval I (.mesg q) (m, C) = h.Q I q C m := rfl
theorem pkTH_eval (I : Ident) (q : ℕ) (zs : List (Dig n)) :
    h.pkTH.eval I (.pblc q) zs = h.Kpk I q zs := rfl
theorem leafTH_eval (I : Ident) (r : ℕ) (K : Dig n) :
    h.leafTH.eval I (.leaf r) K = h.leaf I r K := rfl
theorem intrTH_eval (I : Ident) (r : ℕ) (l rr : Dig n) :
    h.intrTH.eval I (.intr r) (l, rr) = h.node I r l rr := rfl

theorem coll_eval_chain (I : Ident) (q i j : ℕ) (x : Dig n) :
    h.coll.eval .chain I (.chain q i j) x = h.F I q i j x := rfl
theorem coll_eval_pblc (I : Ident) (q : ℕ) (zs : List (Dig n)) :
    h.coll.eval .pblc I (.pblc q) zs = h.Kpk I q zs := rfl
theorem coll_eval_mesg (I : Ident) (q : ℕ) (C : Dig n) (m : List UInt8) :
    h.coll.eval .mesg I (.mesg q) (m, C) = h.Q I q C m := rfl
theorem coll_eval_leaf (I : Ident) (r : ℕ) (K : Dig n) :
    h.coll.eval .leaf I (.leaf r) K = h.leaf I r K := rfl
theorem coll_eval_intr (I : Ident) (r : ℕ) (l rr : Dig n) :
    h.coll.eval .intr I (.intr r) (l, rr) = h.node I r l rr := rfl

end LmsHash

/-! ### The real EUF game G0 -/

section G0
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- Message space of `lmsAlg`. -/
abbrev Msg' (P : LmsParams n) := Leaf P × List UInt8

/-- Result of `runWithSigningOracle`: forgery `((q', m'), σ')` and the signing log. -/
abbrev Run (n : ℕ) (P : LmsParams n) :=
  ((Msg' P) × LmsSig n) × QueryLog (Msg' P →ₒ LmsSig n)

/-- The honestly signed `(leaf, message, randomizer)` triples of a signing log: `signed := log.map (q, m, σ.C)`. -/
def signedOfLog (log : QueryLog (Msg' P →ₒ LmsSig n)) : Signed n :=
  log.map fun e => (e.1.1.val, e.1.2, (e.2 : LmsSig n).ots.C)

/-- Everything the EUF experiment of `lmsAlg` produces: keys, run, and the bit `lmsAlg.verify` returned. -/
structure G0Out (n : ℕ) (P : LmsParams n) where
  pk : LmsPub n
  sk : LmsSec n
  run : Run n P
  ver : Bool

open scoped Classical in
/-- The winning bit exactly as in `unforgeableExperiment`: not queried and verified. -/
noncomputable def winGen {M S : Type} (log : QueryLog (M →ₒ S)) (msg : M) (ver : Bool) : Bool :=
  !log.wasQueried msg && ver

/-- Win bit of a `G0` output. -/
noncomputable def G0Out.win (z : G0Out n P) : Bool := winGen z.run.2 z.run.1.1 z.ver

/-- **G0**: the EUF experiment of `lmsAlg h P` (keygen, adversary run against the logged signing oracle, verification of
the forgery), keeping keys, forgery, log and verify bit. -/
noncomputable def G0 (A : UnforgeableAdversary (lmsAlg h P)) : ProbComp (G0Out n P) := do
  let ks ← (lmsAlg h P).keygen
  let r ← (lmsAlg h P).runWithSigningOracle ks.1 ks.2 (A.main ks.1)
  let v ← (lmsAlg h P).verify ks.1 r.1.1 r.1.2
  pure ⟨ks.1, ks.2, r, v⟩

theorem exp_eq_map_G0 (A : UnforgeableAdversary (lmsAlg h P)) :
    unforgeableExperiment A = (fun z : G0Out n P => z.win) <$> G0 h P A := by
  simp [unforgeableExperiment, G0, G0Out.win, winGen, map_eq_bind_pure_comp, bind_assoc]

/-- **The EUF advantage is the winning probability of `G0`.** -/
theorem advantage_eq_G0 (A : UnforgeableAdversary (lmsAlg h P)) :
    unforgeableAdvantage ProbCompRuntime.probComp A = Pr{let z ← G0 h P A}[z.win = true] := by
  rw [unforgeableAdvantage, ProbCompRuntime.probComp_evalDist, exp_eq_map_G0,
    prEvent_eq_evalDist_decide]
  simp [map_eq_bind_pure_comp]

end G0

/-! ### Distinct leaves in the signing log -/

section support
variable {n : ℕ} (P : LmsParams n)

/-- Under `LeafDistinct`, the leaves of every possible signing log are pairwise distinct (and distinct from the leaves
already used, `l`). -/
theorem run_nodup {PK SK : Type} (alg : SignatureAlg ProbComp (Msg' P) PK SK (LmsSig n)) (pk : PK) (sk : SK)
    {α : Type} (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    ∀ (l : List (Leaf P)), l.Nodup → IsQueryBound oa l (leafFresh P) (leafCons P) →
      ∀ z ∈ support (alg.runWithSigningOracle pk sk oa), ((z.2.map (fun e => e.1.1)) ++ l).Nodup := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro l hl _ z hz
    simp [runWithSigningOracle_def] at hz
    subst hz
    simpa using hl
  | query_bind t k ih =>
    intro l hl hb z hz
    rw [isQueryBound_query_bind_iff] at hb
    rcases t with t | qm
    · simp [runWithSigningOracle_def, QueryImpl.passthrough_add] at hz
      obtain ⟨i, hcr⟩ := hz
      exact ih i l hl (hb.2 i) z hcr
    · simp [runWithSigningOracle_def, signingOracle, QueryImpl.passthrough_add] at hz
      obtain ⟨i, _, a, b, hcr, rfl⟩ := hz
      have := ih i (qm.1 :: l) (List.nodup_cons.2 ⟨hb.1, hl⟩) (hb.2 i) (a, b) hcr
      simpa using List.nodup_middle.1 this

variable (h : LmsHash n)

/-- Support of `G0`: the keys are the honest keys of some `(I, SEED)`, the verify bit is `lmsAlg`'s, and (under
`LeafDistinct`) the logged leaves are pairwise distinct. -/
theorem G0_support (A : UnforgeableAdversary (lmsAlg h P)) (hA : ∀ pk, LeafDistinct P (A.main pk))
    (z : G0Out n P) (hz : z ∈ support (G0 h P A)) :
    ∃ (I : Ident) (seed : Dig n), z.sk = ⟨I, seed, 0, Dig.zero n⟩ ∧ z.pk = P.pub h I seed ∧
      z.ver = (decide (z.run.1.2.q = z.run.1.1.1.val) && P.verify h z.pk z.run.1.1.2 z.run.1.2) ∧
      (z.run.2.map (fun e => e.1.1)).Nodup := by
  simp [G0, lmsAlg_keygen_eq, lmsAlg_verify_eq] at hz
  obtain ⟨I, seed, a, b, b1, b2, hcr, hz⟩ := hz
  have hnd := run_nodup P (lmsAlg h P) (P.pub h I seed) (⟨I, seed, 0, Dig.zero n⟩ : LmsSec n)
    (A.main (P.pub h I seed)) [] List.nodup_nil (hA _) (((a, b), b1), b2) hcr
  refine ⟨I, seed, ?_⟩
  rcases hz with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
  · refine ⟨rfl, rfl, ?_, by simpa using hnd⟩
    by_cases hq : b1.q = ↑a
    · simp [hq, hv hq]
    · simp [hq]
  · exact ⟨rfl, rfl, by simp [hv.1, hv.2], by simpa using hnd⟩

end support

/-! ### Bridge lemma (1): every logged signature is `signAt` for its logged randomizer -/

section honestLog
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

theorem run_signed (pk : LmsPub n) (sk : LmsSec n) {α : Type}
    (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    ∀ z ∈ support ((lmsAlg h P).runWithSigningOracle pk sk oa), ∀ e ∈ z.2,
      ∃ C : Dig n, (e.2 : LmsSig n) = P.signAt h sk e.1.1.val C e.1.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro z hz e he
    simp [runWithSigningOracle_def] at hz
    subst hz
    simp at he
  | query_bind t k ih =>
    intro z hz e he
    rcases t with t | qm
    · simp [runWithSigningOracle_def, QueryImpl.passthrough_add] at hz
      obtain ⟨i, hcr⟩ := hz
      exact ih i z hcr e he
    · simp [runWithSigningOracle_def, signingOracle, QueryImpl.passthrough_add] at hz
      obtain ⟨i, hs, a, b, hcr, rfl⟩ := hz
      have hs' : i ∈ support ((lmsAlg h P).sign pk sk qm) := hs
      rw [lmsAlg_sign_eq] at hs'
      simp at hs'
      obtain ⟨C, rfl⟩ := hs'
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨C, rfl⟩
      · exact ih _ (a, b) hcr e he

/-- Bridge lemma (1) at the level of `G0`: every logged signature is `signAt` of the real key at the logged leaf and
message, for some randomizer `C` (which is then the `C` recorded in `signedOfLog`). -/
theorem G0_log_honest (A : UnforgeableAdversary (lmsAlg h P)) (z : G0Out n P) (hz : z ∈ support (G0 h P A)) :
    ∀ e ∈ z.run.2, ∃ C : Dig n, (e.2 : LmsSig n) = P.signAt h z.sk e.1.1.val C e.1.2 := by
  simp [G0, lmsAlg_keygen_eq, lmsAlg_verify_eq] at hz
  obtain ⟨I, seed, a, b, b1, b2, hcr, hz⟩ := hz
  have hlog := run_signed h P (P.pub h I seed) (⟨I, seed, 0, Dig.zero n⟩ : LmsSec n)
    (A.main (P.pub h I seed)) (((a, b), b1), b2) hcr
  rcases hz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hlog

end honestLog

/-! ### From a win to a witness -/

theorem not_mem_of_wasQueried_false {M S : Type} [DecidableEq M] (log : QueryLog (M →ₒ S)) (t : M)
    (hq : log.wasQueried t = false) : t ∉ log.map (fun e => e.1) := by
  intro hm
  rw [QueryLog.wasQueried_eq_decide_mem_map_fst] at hq
  simp [hm] at hq

section witness
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- The finder, applied unchanged with the real `sk` to the forgery and the signing log of a `G0` output. -/
def fw (z : G0Out n P) : Option (LmsWitness n) :=
  findWitness h P z.sk (signedOfLog P z.run.2) z.run.1.1.2 z.run.1.2

/-- Every `chainPre` candidate of `fwCands` sits at the forgery's own leaf. -/
theorem fwCands_chainPre_q (sk : LmsSec n) (signed : Signed n) (m' : List UInt8) (σ : LmsSig n)
    (q i j : ℕ) (u : Dig n) (hw : LmsWitness.chainPre q i j u ∈ fwCands h P sk signed m' σ) : q = σ.q := by
  unfold fwCands at hw
  rw [List.mem_append, List.mem_append, List.mem_append] at hw
  rcases hw with ((hw | hw) | hw) | hw
  · rcases hfc : PerfectMerkleTree.findCollision (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) σ.q
        (h.leaf sk.I (2 ^ P.h + σ.q) (candKc h P sk m' σ)) σ.path with _ | r <;> simp [hfc] at hw
  · simp at hw
  · simp only [List.mem_flatMap, List.mem_range] at hw
    obtain ⟨i0, _, hc⟩ := hw
    unfold chainCands at hc
    simp only [List.mem_cons, List.mem_map] at hc
    rcases hc with hc | ⟨a, _, ha⟩
    · exact (LmsWitness.chainPre.inj hc).1
    · cases ha
  · simp at hw

/-- On every possible winning output the finder returns a witness, and a returned `chainPre` is at a leaf `< 2^h`
with chain index `< p` (bridge lemmas (2) and (3): `LeafDistinct` gives distinct leaves; `win` gives
`hver` and, through the `σ.q = q'.val` conjunct of `lmsAlg.verify`, `hfresh`). -/
theorem win_witness (hP : P.Valid) (A : UnforgeableAdversary (lmsAlg h P))
    (hA : ∀ pk, LeafDistinct P (A.main pk)) (z : G0Out n P) (hz : z ∈ support (G0 h P A))
    (hw : z.win = true) :
    (fw h P z).isSome ∧ ∀ q i j u, fw h P z = some (LmsWitness.chainPre q i j u) → q < 2 ^ P.h ∧ i < P.ots.p := by
  obtain ⟨I, seed, hsk, hpk, hver, hnd⟩ := G0_support P h A hA z hz
  have hw' := hw
  unfold G0Out.win winGen at hw'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw'
  have hnm : z.run.1.1 ∉ z.run.2.map (fun e => e.1) :=
    @not_mem_of_wasQueried_false (Msg' P) (LmsSig n) (fun a b => Classical.propDecidable (a = b))
      z.run.2 z.run.1.1 hw'.1
  rw [hw'.2] at hver
  have hq : z.run.1.2.q = ↑z.run.1.1.1 := by
    have := hver.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hv0 : P.verify h (P.pub h I seed) z.run.1.1.2 z.run.1.2 = true := by
    have := hver.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [← hpk]; exact this.2
  have hdist : ((signedOfLog P z.run.2).map (·.1)).Nodup := by
    have := hnd.map Fin.val_injective
    simpa [signedOfLog, List.map_map, Function.comp_def] using this
  have hfresh : ∀ s ∈ signedOfLog P z.run.2, ¬ (s.1 = z.run.1.2.q ∧ s.2.1 = z.run.1.1.2) := by
    intro s hs ⟨h1, h2⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    refine hnm (List.mem_map.2 ⟨e, he, ?_⟩)
    refine Prod.ext (Fin.ext ?_) h2
    exact h1.trans hq
  have hsome : (fw h P z).isSome := by
    unfold fw
    rw [hsk]
    exact findWitness_isSome h P _ _ hP.1 _ _ hv0 hdist hfresh
  refine ⟨hsome, fun q i j u hf => ?_⟩
  have hv := findWitness_sound h P z.sk _ _ _ _ hf
  have hqeq : q = z.run.1.2.q :=
    fwCands_chainPre_q h P z.sk _ _ _ q i j u (List.mem_of_find?_eq_some hf)
  refine ⟨?_, hv.1⟩
  obtain ⟨hwf, _⟩ := verify_elim h P _ _ _ hv0
  simp only [LmsParams.wf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
  rw [hqeq]; exact hwf.1.2

end witness

/-! ### The witness-kind events and the union bound -/

section union
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n) (A : UnforgeableAdversary (lmsAlg h P))

/-- `G0` event: the finder returns a message-hash collision witness (target of the rTCR reduction `Bmsg`). -/
def isMsg (z : G0Out n P) : Prop := ∃ q C m C' m', fw h P z = some (LmsWitness.msgColl q C m C' m')
/-- `G0` event: chain-step second preimage (`Bchain`). -/
def isChainTcr (z : G0Out n P) : Prop := ∃ q i j u, fw h P z = some (LmsWitness.chainTcr q i j u)
/-- `G0` event: OTS public-key compression collision (`Bpk`). -/
def isPkTcr (z : G0Out n P) : Prop := ∃ q ys, fw h P z = some (LmsWitness.pkTcr q ys)
/-- `G0` event: leaf-hash collision (`Bleaf`). -/
def isLeafTcr (z : G0Out n P) : Prop := ∃ q K, fw h P z = some (LmsWitness.leafTcr q K)
/-- `G0` event: interior-node collision (`Bintr`). -/
def isNodeTcr (z : G0Out n P) : Prop :=
  ∃ zz t l rr l' rr', fw h P z = some (LmsWitness.nodeTcr zz t l rr l' rr')
/-- `G0` event: the finder returns `.chainPre q i _ _` (an honest unrevealed chain value was output). -/
def isChainPre (q i : ℕ) (z : G0Out n P) : Prop :=
  match fw h P z with
  | some (LmsWitness.chainPre q' i' _ _) => q' = q ∧ i' = i
  | _ => False

/-- **`chainPreAdv h P A q i`** (named experiment in the REAL EUF game `G0` (a)): the probability,
over keygen, the adversary's run against the signing oracle and the verification of its forgery, that `findWitness`
(unchanged, with the real `sk` and `signed := log.map (q, m, σ.C)`) returns `.chainPre q i _ _`. The event does not
include `verified ∧ fresh`: `findWitness_sound` has no hypothesis. -/
noncomputable def chainPreAdv (q i : ℕ) : ℝ≥0∞ := Pr{let z ← G0 h P A}[isChainPre h P q i z]

/-- Probabilities of the five other witness kinds. -/
noncomputable def msgCollPr : ℝ≥0∞ := Pr{let z ← G0 h P A}[isMsg h P z]
noncomputable def chainTcrPr : ℝ≥0∞ := Pr{let z ← G0 h P A}[isChainTcr h P z]
noncomputable def pkTcrPr : ℝ≥0∞ := Pr{let z ← G0 h P A}[isPkTcr h P z]
noncomputable def leafTcrPr : ℝ≥0∞ := Pr{let z ← G0 h P A}[isLeafTcr h P z]
noncomputable def nodeTcrPr : ℝ≥0∞ := Pr{let z ← G0 h P A}[isNodeTcr h P z]

/-- **Union bound over witness kinds** (increment (A)): on `G0`, a win yields a witness (`findWitness_isSome`), so
`EUF advantage ≤ msgColl + chainTcr + pkTcr + leafTcr + nodeTcr + ∑_{q<2^h} ∑_{i<p} chainPreAdv q i`. -/
theorem euf_le_kinds (hP : P.Valid) (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      msgCollPr h P A + chainTcrPr h P A + pkTcrPr h P A + leafTcrPr h P A + nodeTcrPr h P A +
        ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i := by
  rw [advantage_eq_G0]
  let E : G0Out n P → Prop := fun z =>
    isMsg h P z ∨ isChainTcr h P z ∨ isPkTcr h P z ∨ isLeafTcr h P z ∨ isNodeTcr h P z ∨
      ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z
  have h1 : Pr{let z ← G0 h P A}[z.win = true] ≤ Pr{let z ← G0 h P A}[E z] := by
    refine prEvent_mono_of_support _ _ _ fun z hz hw => ?_
    obtain ⟨hs, hcp⟩ := win_witness h P hP A hA z hz hw
    obtain ⟨w, hwz⟩ := Option.isSome_iff_exists.1 hs
    cases w with
    | msgColl q C m C' m' => exact Or.inl ⟨_, _, _, _, _, hwz⟩
    | chainTcr q i j u => exact Or.inr (Or.inl ⟨_, _, _, _, hwz⟩)
    | chainPre q i j u =>
      obtain ⟨hq, hi⟩ := hcp q i j u hwz
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(⟨q, hq⟩, ⟨i, hi⟩), by simp [isChainPre, hwz]⟩))))
    | pkTcr q ys => exact Or.inr (Or.inr (Or.inl ⟨_, _, hwz⟩))
    | leafTcr q K => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hwz⟩)))
    | nodeTcr zz t l rr l' rr' => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hwz⟩))))
  refine h1.trans ?_
  have h2 := prEvent_or_le (G0 h P A) (isMsg h P) (fun z => isChainTcr h P z ∨ isPkTcr h P z ∨ isLeafTcr h P z ∨
    isNodeTcr h P z ∨ ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z)
  have h3 := prEvent_or_le (G0 h P A) (isChainTcr h P) (fun z => isPkTcr h P z ∨ isLeafTcr h P z ∨
    isNodeTcr h P z ∨ ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z)
  have h4 := prEvent_or_le (G0 h P A) (isPkTcr h P) (fun z => isLeafTcr h P z ∨
    isNodeTcr h P z ∨ ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z)
  have h5 := prEvent_or_le (G0 h P A) (isLeafTcr h P) (fun z =>
    isNodeTcr h P z ∨ ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z)
  have h6 := prEvent_or_le (G0 h P A) (isNodeTcr h P) (fun z =>
    ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z)
  have h7 := prEvent_exists_le (G0 h P A) (fun (qi : Fin (2 ^ P.h) × Fin P.ots.p) z =>
    isChainPre h P qi.1.val qi.2.val z)
  have hsum : ∑ qi : Fin (2 ^ P.h) × Fin P.ots.p, chainPreAdv h P A qi.1.val qi.2.val =
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_range]
    exact (Finset.sum_range (fun q => ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i)).symm
  have h7' : Pr{let z ← G0 h P A}[∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z] ≤
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i := by
    rw [← hsum]; exact h7
  have key := h2.trans (add_le_add le_rfl (h3.trans (add_le_add le_rfl (h4.trans (add_le_add le_rfl
    (h5.trans (add_le_add le_rfl (h6.trans (add_le_add le_rfl h7')))))))))
  unfold msgCollPr chainTcrPr pkTcrPr leafTcrPr nodeTcrPr
  refine key.trans (le_of_eq ?_)
  ring

end union

end Wallet.PQ
