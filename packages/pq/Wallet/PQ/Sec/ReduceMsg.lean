import Wallet.PQ.Sec.Games
import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTRTCR
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash
open scoped ENNReal

namespace Wallet.PQ

deriving instance DecidableEq for LmsTweak

section msg
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- The rTCR problem of the message hash. -/
noncomputable def msgProb : SM_DT_RTCR_Problem Ident LmsTweak (List UInt8) (Dig n) (Dig n) where
  th := h.msgTH
  prop := fun _ => true
  numTargets := 2 ^ P.h
  numRetries := 1

abbrev MsgSpec (n : ℕ) := SM_DT_RTCR_challengeSpec LmsTweak (List UInt8) (Dig n) (Dig n)

/-- Signing handler of the reduction. -/
noncomputable def msgSignImpl (sk : LmsSec n) :
    QueryImpl ((Msg' P) →ₒ LmsSig n) (OracleComp (unifSpec + MsgSpec n)) :=
  fun qm => do
    let res ← (liftM ((unifSpec + MsgSpec n).query (Sum.inr (LmsTweak.mesg qm.1.val, qm.2))) :
      OracleComp (unifSpec + MsgSpec n) (Option (Dig n × Dig n)))
    pure (P.signAt h sk qm.1.val ((res.map Prod.snd).getD (Dig.zero n)) qm.2)

noncomputable def msgSimImpl (sk : LmsSec n) :
    QueryImpl (unifSpec + ((Msg' P) →ₒ LmsSig n))
      (WriterT (QueryLog ((Msg' P) →ₒ LmsSig n)) (OracleComp (unifSpec + MsgSpec n))) :=
  (fun t => WriterT.mk ((fun u => (u, ([] : QueryLog ((Msg' P) →ₒ LmsSig n)))) <$>
    (liftM (OracleSpec.query (spec := unifSpec) t) : OracleComp (unifSpec + MsgSpec n) _))) +
    QueryImpl.withLogging (msgSignImpl h P sk)


/-- Challenge history of the rTCR oracle for a signing log. -/
def msgHist (log : QueryLog ((Msg' P) →ₒ LmsSig n)) :
    SM_DT_RTCR_State LmsTweak (List UInt8) (Dig n) :=
  log.map fun e => (LmsTweak.mesg e.1.1.val, e.1.2, some (e.2 : LmsSig n).ots.C)

theorem signAt_C (sk : LmsSec n) (q : ℕ) (C : Dig n) (m : List UInt8) : (P.signAt h sk q C m).ots.C = C := rfl

theorem msg_sim (I : Ident) (seed : Dig n) {α : Type}
    (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    ∀ (l : List (Leaf P)) (st : SM_DT_RTCR_State LmsTweak (List UInt8) (Dig n)), l.Nodup →
      IsQueryBound oa l (leafFresh P) (leafCons P) → st.length = l.length →
      (∀ e ∈ st, ∃ q ∈ l, e.1 = LmsTweak.mesg q.val) →
      (simulateQ (SM_DT_RTCR_oracles (msgProb h P) I)
          (simulateQ (msgSimImpl h P ⟨I, seed, 0, Dig.zero n⟩) oa).run).run st =
        (fun r => (r, st ++ msgHist P r.2)) <$>
          (lmsAlg h P).runWithSigningOracle (P.pub h I seed) ⟨I, seed, 0, Dig.zero n⟩ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro l st _ _ _ _
    simp [runWithSigningOracle_def, msgHist]
  | query_bind t k ih =>
    intro l st hnd hb hlen hst
    rw [isQueryBound_query_bind_iff] at hb
    rcases t with t | qm
    · simp [runWithSigningOracle_def, msgSimImpl, QueryImpl.passthrough_add, SM_DT_RTCR_oracles,
        QueryImpl.simulateQ_add_liftM_query_left]
      refine bind_congr fun u => ?_
      have ih' := ih u l st hnd (hb.2 u) hlen hst
      simp [runWithSigningOracle_def, msgSimImpl, signingOracle, msgSignImpl, SM_DT_RTCR_oracles] at ih'
      exact ih'
    · simp [runWithSigningOracle_def, msgSimImpl, signingOracle, msgSignImpl, SM_DT_RTCR_oracles]
      have hq : qm.1 ∉ l := hb.1
      have hlt : st.length < (msgProb h P).numTargets := by
        have h1 : (qm.1 :: l).Nodup := List.nodup_cons.2 ⟨hq, hnd⟩
        have h2 := h1.length_le_card
        simp only [List.length_cons, Fintype.card_fin] at h2
        simp only [msgProb]
        omega
      have hnew : ¬ TweakReserved Prod.fst st (LmsTweak.mesg qm.1.val) := by
        rintro ⟨e, he, he'⟩
        obtain ⟨q, hql, hq'⟩ := hst e he
        rw [hq'] at he'
        have : q = qm.1 := Fin.ext (LmsTweak.mesg.inj he')
        exact hq (this ▸ hql)
      rw [SM_DT_RTCR_challengeOracle_run_of_fresh (by intro _; rfl) (by simp [msgProb]) hlt hnew,
        lmsAlg_sign_eq]
      simp only [bind_map_left, map_eq_bind_pure_comp, bind_assoc, pure_bind, Option.map_some,
        Option.getD_some]
      refine bind_congr fun ρ => ?_
      simp only [Function.comp_apply, pure_bind, Option.map_some, Option.getD_some]
      have ih' := ih (P.signAt h { I := I, seed := seed, q := 0, C := Dig.zero n } (↑qm.1) ρ qm.2)
        (qm.1 :: l) (st ++ [(LmsTweak.mesg qm.1.val, qm.2, some ρ)])
        (List.nodup_cons.2 ⟨hq, hnd⟩) (hb.2 _) (by simp [hlen]) (by
          intro e he
          simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · obtain ⟨q, hql, hq'⟩ := hst e he
            exact ⟨q, List.mem_cons_of_mem _ hql, hq'⟩
          · exact ⟨qm.1, List.mem_cons_self .., rfl⟩)
      simp [runWithSigningOracle_def, msgSimImpl, signingOracle, msgSignImpl, SM_DT_RTCR_oracles,
        map_eq_bind_pure_comp] at ih'
      rw [ih']
      simp [msgHist, map_eq_bind_pure_comp, bind_assoc, signAt_C]


/-- The finder on a bare secret key and run (`fw z = fwOf z.sk z.run`). -/
def fwOf (sk : LmsSec n) (r : Run n P) : Option (LmsWitness n) :=
  findWitness h P sk (signedOfLog P r.2) r.1.1.2 r.1.2

/-- Output of `Bmsg`: the index of the colliding signing query in the history and the colliding pair. -/
def msgOut (sk : LmsSec n) (r : Run n P) : ℕ × List UInt8 × Dig n :=
  match fwOf h P sk r with
  | some (.msgColl q C m C' m') => ((signedOfLog P r.2).idxOf (q, m, C), m', C')
  | _ => (0, [], Dig.zero n)

/-- **`Bmsg`**: the SM-DT-rTCR reduction for the message hash (`numTargets = 2^h`, `prop = true`, `numRetries = 1`).
It receives `I`, samples `SEED`, runs `A` once with every signing query answered through the challenge oracle
(`C` comes from the oracle) and outputs the colliding pair of the extracted `msgColl` witness. -/
noncomputable def Bmsg (A : UnforgeableAdversary (lmsAlg h P)) : SM_DT_RTCR_Adversary (msgProb h P) where
  main I := do
    let seed ← (liftM ($ᵗ Dig n : ProbComp (Dig n)) : OracleComp (unifSpec + MsgSpec n) (Dig n))
    let sk : LmsSec n := ⟨I, seed, 0, Dig.zero n⟩
    let r ← (simulateQ (msgSimImpl h P sk) (A.main (P.pub h I seed))).run
    pure (msgOut h P sk r)

/-- The bit the rTCR experiment of `Bmsg` returns, as a function of the `G0` output. -/
noncomputable def msgBit (z : G0Out n P) : Bool :=
  SM_DT_RTCR_IsCollision (msgProb h P) z.sk.I (msgHist P z.run.2) (msgOut h P z.sk z.run)

theorem lmsAlg_verify_pure (pk : LmsPub n) (m : Msg' P) (σ : LmsSig n) :
    (lmsAlg h P).verify pk m σ = pure (decide (σ.q = m.1.val) && P.verify h pk m.2 σ) := rfl

theorem msg_exp_eq (A : UnforgeableAdversary (lmsAlg h P)) (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    SM_DT_RTCR_Experiment (Bmsg h P A) = msgBit h P <$> G0 h P A := by
  have key : ∀ (I : Ident) (seed : Dig n),
      (simulateQ (SM_DT_RTCR_oracles (msgProb h P) I)
          (simulateQ (msgSimImpl h P ⟨I, seed, 0, Dig.zero n⟩) (A.main (P.pub h I seed))).run).run [] =
        (fun r => (r, msgHist P r.2)) <$>
          (lmsAlg h P).runWithSigningOracle (P.pub h I seed) ⟨I, seed, 0, Dig.zero n⟩ (A.main (P.pub h I seed)) := by
    intro I seed
    simpa using msg_sim h P I seed (A.main (P.pub h I seed)) [] [] List.nodup_nil (hA _) rfl (by simp)
  unfold SM_DT_RTCR_Experiment G0
  simp only [Bmsg, lmsAlg_keygen_eq, lmsAlg_verify_eq, bind_assoc, pure_bind, map_eq_bind_pure_comp]
  have e : (msgProb h P).th.seedGen = ($ᵗ Ident : ProbComp Ident) := rfl
  rw [e]
  refine bind_congr fun I => ?_
  have hs : ∀ {β : Type} (f : Dig n → OracleComp (unifSpec + MsgSpec n) β),
      (simulateQ (SM_DT_RTCR_oracles (msgProb h P) I)
        ((liftM ($ᵗ Dig n : ProbComp (Dig n)) : OracleComp (unifSpec + MsgSpec n) (Dig n)) >>= f)).run [] =
        ($ᵗ Dig n : ProbComp (Dig n)) >>= fun s =>
          (simulateQ (SM_DT_RTCR_oracles (msgProb h P) I) (f s)).run [] := by
    intro β f
    simp [SM_DT_RTCR_oracles, QueryImpl.simulateQ_add_liftM_left, simulateQ_bind]
  rw [show ((simulateQ (SM_DT_RTCR_oracles (msgProb h P) I)
      (do
        let seed ← liftM ($ᵗ Dig n)
        let r ← (simulateQ (msgSimImpl h P { I := I, seed := seed, q := 0, C := Dig.zero n })
          (A.main (P.pub h I seed))).run
        pure (msgOut h P { I := I, seed := seed, q := 0, C := Dig.zero n } r))).run []) = _ from hs _]
  simp only [bind_assoc]
  refine bind_congr fun seed => ?_
  simp only [simulateQ_bind, StateT.run_bind]
  rw [key I seed]
  simp [map_eq_bind_pure_comp, bind_assoc, msgBit, lmsAlg_verify_pure]

/-- **(C)**: the probability that the finder returns a message-hash collision in `G0` is at most the SM-DT-rTCR
advantage of `Bmsg A` (kernel; `A` leaf-distinct). -/
theorem msgCollPr_le (A : UnforgeableAdversary (lmsAlg h P)) (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    msgCollPr h P A ≤ SM_DT_RTCR_Advantage (Bmsg h P A) := by
  have e : SM_DT_RTCR_Advantage (Bmsg h P A) = Pr{let z ← G0 h P A}[msgBit h P z = true] := by
    rw [SM_DT_RTCR_Advantage, msg_exp_eq h P A hA, prEvent_eq_evalDist_decide]
    simp [map_eq_bind_pure_comp]
  rw [e]
  unfold msgCollPr
  refine prEvent_mono_of_support _ _ _ fun z _ hi => ?_
  obtain ⟨q, C, m, C', m', hf⟩ := hi
  have hv := findWitness_sound h P z.sk _ _ _ _ hf
  obtain ⟨hmem, hne, hQ⟩ := hv
  unfold msgBit msgOut
  rw [show fwOf h P z.sk z.run = some (LmsWitness.msgColl q C m C' m') from hf]
  have hlt : (signedOfLog P z.run.2).idxOf (q, m, C) < (signedOfLog P z.run.2).length :=
    List.idxOf_lt_length_iff.2 hmem
  have hget := List.getElem_idxOf hlt
  have hlt' : (signedOfLog P z.run.2).idxOf (q, m, C) < z.run.2.length := by
    simpa [signedOfLog] using hlt
  have hH : (msgHist P z.run.2)[(signedOfLog P z.run.2).idxOf (q, m, C)]? =
      some (LmsTweak.mesg q, m, some C) := by
    simp only [signedOfLog, List.getElem_map] at hget
    simp only [msgHist, List.getElem?_map, List.getElem?_eq_getElem hlt']
    have h1 := congrArg Prod.fst hget
    have h2 := congrArg (fun x => x.2.1) hget
    have h3 := congrArg (fun x => x.2.2) hget
    simp only at h1 h2 h3
    simp only [signedOfLog]
    simp [h1, h2, h3]
  simp only [SM_DT_RTCR_IsCollision, hH]
  have hQ' : (msgProb h P).th.eval z.sk.I (LmsTweak.mesg q) (m', C') =
      (msgProb h P).th.eval z.sk.I (LmsTweak.mesg q) (m, C) := hQ
  simp only [decide_eq_true_eq] 
  refine ⟨fun hh => hne ?_, hQ'⟩
  simp only [Prod.mk.injEq] at hh ⊢
  exact ⟨hh.2, hh.1⟩

end msg
end Wallet.PQ
