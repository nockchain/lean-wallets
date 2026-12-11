/-
  Wallet.PQ.Sec.ReduceChain — the chain-step reduction `Bchain` (SM-DT-TCR at `chainTH`, collection `h.coll`).
  Choose phase (seed hidden): samples `SEED`, for every `(q, i)` obtains the chain start `x_{q,i}` through the collection
  oracle at tweak `(q,i,255)` (the `.chain` member itself, `Hash.lean:31,51`), then walks the chain with the CHALLENGE
  oracle at tweaks `(q,i,j)`, `j < w-1` (every honest chain value is committed as a target).  Forge phase: gets `I`, runs
  `A` once against the honest signer, and outputs the index and the colliding value of the extracted `chainTcr` witness.
-/
import Wallet.PQ.Sec.ReduceMsg
import Wallet.PQ.Sec.Kinds
import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTTCR
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash
open scoped ENNReal

namespace Wallet.PQ

section chain
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- The SM-DT-TCR problem of the chain function, with the whole LMS collection. -/
noncomputable def chainProb : SM_DT_TCR_Problem LmsRole Ident LmsTweak (Dig n) (Dig n) where
  th := h.chainTH
  thColl := h.coll
  numTargets := 2 ^ P.h * P.ots.p * (P.ots.w - 1)

/-- Oracle bundle of the choose phase. -/
abbrev CSpec := unifSpec + (SM_DT_TCR_challengeSpec LmsTweak (Dig n) (Dig n) +
  collectionSpec (chainProb h P).thColl)

/-- Challenge query. -/
noncomputable def chalQ (t : LmsTweak) (m : Dig n) : OracleComp (CSpec h P) (Option (Dig n)) :=
  liftM ((SM_DT_TCR_challengeSpec LmsTweak (Dig n) (Dig n)).query (t, m))

/-- Collection query at the `.chain` member. -/
noncomputable def collQ (t : LmsTweak) (x : Dig n) : OracleComp (CSpec h P) (Option (Dig n)) :=
  liftM ((collectionSpec (chainProb h P).thColl).query (⟨LmsRole.chain, t, x⟩ :
    (i : LmsRole) × LmsTweak × (chainProb h P).thColl.Msg i))

/-- Walk one chain with the challenge oracle: `k` steps from step index `j`, current value `v`. -/
noncomputable def walkChain (q i : ℕ) : ℕ → ℕ → Dig n → OracleComp (CSpec h P) Unit
  | 0, _, _ => pure ()
  | k + 1, j, v => do
      let y ← chalQ h P (.chain q i j) v
      walkChain q i k (j + 1) (y.getD (Dig.zero n))

/-- One chain: start through the collection oracle, then the walk. -/
noncomputable def chainProg (seed : Dig n) (q i : ℕ) : OracleComp (CSpec h P) Unit := do
  let x ← collQ h P (.chain q i 255) seed
  walkChain h P q i (P.ots.w - 1) 0 (x.getD (Dig.zero n))

noncomputable def allProg (seed : Dig n) : List (ℕ × ℕ) → OracleComp (CSpec h P) Unit
  | [] => pure ()
  | (q, i) :: L => do
      chainProg h P seed q i
      allProg seed L

/-- All `(leaf, chain)` pairs. -/
def chainPairs : List (ℕ × ℕ) :=
  (List.range (2 ^ P.h)).flatMap fun q => (List.range P.ots.p).map fun i => (q, i)

/-- The pure target list of one chain walk. -/
def stepTgts (I : Ident) (q i : ℕ) : ℕ → ℕ → Dig n → List (LmsTweak × Dig n)
  | 0, _, _ => []
  | k + 1, j, v => (.chain q i j, v) :: stepTgts I q i k (j + 1) (h.F I q i j v)

def chainTgts (I : Ident) (seed : Dig n) (p : ℕ × ℕ) : List (LmsTweak × Dig n) :=
  stepTgts h I p.1 p.2 (P.ots.w - 1) 0 (h.prf I seed p.1 p.2)

/-- Every honest chain value, as the challenge history the choose phase builds. -/
def tgts (I : Ident) (seed : Dig n) : List (LmsTweak × Dig n) :=
  (chainPairs P).flatMap (chainTgts h P I seed)

def startTw (p : ℕ × ℕ) : LmsTweak := .chain p.1 p.2 255

theorem chainPairs_length : (chainPairs P).length = 2 ^ P.h * P.ots.p := by
  simp [chainPairs, List.length_flatMap, List.length_map, List.length_range]

theorem chainPairs_nodup : (chainPairs P).Nodup := by
  unfold chainPairs
  rw [List.nodup_flatMap]
  refine ⟨fun q _ => ?_, ?_⟩
  · exact (List.nodup_range).map (fun a b hab => by simpa using hab)
  · refine List.Pairwise.imp ?_ (List.nodup_range (n := 2 ^ P.h))
    intro a b hab
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨i', _, he⟩ := hx'
    exact hab (by simpa using (Prod.mk.inj he).1.symm)

/-! ### Single-step oracle lemmas -/

theorem chalQ_run (I : Ident) (t : LmsTweak) (m : Dig n) (hist : List (LmsTweak × Dig n)) (tws : List LmsTweak)
    (hl : hist.length < 2 ^ P.h * P.ots.p * (P.ots.w - 1)) (hf : TweakFresh Prod.fst hist tws t) :
    (simulateQ (SM_DT_TCR_oracles (chainProb h P) I) (chalQ h P t m)).run (hist, tws) =
      pure (some (h.chainTH.eval I t m), (hist ++ [(t, m)], tws)) := by
  unfold chalQ SM_DT_TCR_oracles
  rw [QueryImpl.simulateQ_add_add_liftM_query_left]
  simp only [QueryImpl.add_apply_inl]
  exact SM_DT_TCR_challengeOracle_run_of_fresh (prob := chainProb h P) hl hf

theorem collQ_run (I : Ident) (t : LmsTweak) (x : Dig n) (hist : List (LmsTweak × Dig n)) (tws : List LmsTweak)
    (hnew : ¬ TweakReserved Prod.fst hist t) :
    (simulateQ (SM_DT_TCR_oracles (chainProb h P) I) (collQ h P t x)).run (hist, tws) =
      pure (some ((chainProb h P).thColl.eval LmsRole.chain I t x), (hist, tws ++ [t])) := by
  unfold collQ SM_DT_TCR_oracles
  rw [QueryImpl.simulateQ_add_add_liftM_query_right]
  simp only [QueryImpl.add_apply_inr]
  exact collectionOracle_run_of_fresh (thColl := (chainProb h P).thColl) (twsColl := tws) Prod.fst
    ⟨LmsRole.chain, t, x⟩ hnew

theorem walkChain_run (I : Ident) (q i : ℕ) :
    ∀ (k j : ℕ) (v : Dig n) (hist : List (LmsTweak × Dig n)) (tws : List LmsTweak),
      hist.length + k ≤ 2 ^ P.h * P.ots.p * (P.ots.w - 1) → j + k ≤ 255 →
      (∀ e ∈ hist, ∀ j', j ≤ j' → j' < j + k → e.1 ≠ LmsTweak.chain q i j') →
      (∀ t ∈ tws, ∃ q' i', t = LmsTweak.chain q' i' 255) →
      (simulateQ (SM_DT_TCR_oracles (chainProb h P) I) (walkChain h P q i k j v)).run (hist, tws) =
        pure ((), (hist ++ stepTgts h I q i k j v, tws)) := by
  intro k
  induction k with
  | zero => intro j v hist tws _ _ _ _; simp [walkChain, stepTgts]
  | succ k ih =>
    intro j v hist tws hl hj hh ht
    have hf : TweakFresh Prod.fst hist tws (LmsTweak.chain q i j) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨e, he, he'⟩
        exact hh e he j le_rfl (by omega) he'
      · intro hm
        obtain ⟨q', i', e⟩ := ht _ hm
        injection e with e1 e2 e3
        omega
    simp only [walkChain, simulateQ_bind, StateT.run_bind]
    rw [chalQ_run h P I _ _ hist tws (by omega) hf]
    simp only [pure_bind, Option.getD_some, LmsHash.chainTH_eval]
    rw [ih (j + 1) _ (hist ++ [(LmsTweak.chain q i j, v)]) tws (by simp; omega) (by omega) ?_ ht]
    · simp [stepTgts]
    · intro e he j' hj1 hj2
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hh e he j' (by omega) (by omega)
      · intro hc
        injection hc with c1 c2 c3
        omega

theorem stepTgts_eq (I : Ident) (q i : ℕ) :
    ∀ (k j : ℕ) (v : Dig n), stepTgts h I q i k j v =
      (List.range k).map fun a => (LmsTweak.chain q i (j + a), h.chain I q i j a v) := by
  intro k
  induction k with
  | zero => intro j v; simp [stepTgts]
  | succ k ih =>
    intro j v
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [stepTgts, ih]
    refine congrArg₂ List.cons (by simp [LmsHash.chain]) ?_
    refine List.map_congr_left fun a _ => ?_
    simp only [Function.comp_apply, LmsHash.chain]
    congr 2 <;> omega

theorem length_chainTgts (I : Ident) (seed : Dig n) (p : ℕ × ℕ) :
    (chainTgts h P I seed p).length = P.ots.w - 1 := by
  simp [chainTgts, stepTgts_eq]

theorem mem_chainTgts (I : Ident) (seed : Dig n) (p : ℕ × ℕ) (e : LmsTweak × Dig n)
    (he : e ∈ chainTgts h P I seed p) : ∃ a, a < P.ots.w - 1 ∧ e.1 = LmsTweak.chain p.1 p.2 a := by
  simp only [chainTgts, stepTgts_eq, List.mem_map, List.mem_range] at he
  obtain ⟨a, ha, rfl⟩ := he
  exact ⟨0 + a, by omega, rfl⟩

theorem length_flatMap_chainTgts (I : Ident) (seed : Dig n) (L : List (ℕ × ℕ)) :
    (L.flatMap (chainTgts h P I seed)).length = L.length * (P.ots.w - 1) := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, length_chainTgts, ih, Nat.succ_mul, Nat.add_comm]

theorem chainProg_run (hw : P.ots.w ≤ 256) (I : Ident) (seed : Dig n) (q i : ℕ) (done : List (ℕ × ℕ))
    (hnd : (q, i) ∉ done) (hcap : (done.length + 1) * (P.ots.w - 1) ≤ 2 ^ P.h * P.ots.p * (P.ots.w - 1)) :
    (simulateQ (SM_DT_TCR_oracles (chainProb h P) I) (chainProg h P seed q i)).run
        (done.flatMap (chainTgts h P I seed), done.map startTw) =
      pure ((), (done.flatMap (chainTgts h P I seed) ++ chainTgts h P I seed (q, i),
        done.map startTw ++ [startTw (q, i)])) := by
  unfold chainProg
  simp only [simulateQ_bind, StateT.run_bind]
  have hnew : ¬ TweakReserved Prod.fst (done.flatMap (chainTgts h P I seed)) (LmsTweak.chain q i 255) := by
    rintro ⟨e, he, he'⟩
    obtain ⟨p', hp', he2⟩ := List.mem_flatMap.1 he
    obtain ⟨a, ha, hea⟩ := mem_chainTgts h P I seed p' e he2
    rw [hea] at he'
    injection he' with e1 e2 e3
    omega
  rw [collQ_run h P I _ _ _ _ hnew]
  simp only [pure_bind, Option.getD_some]
  have hlen := length_flatMap_chainTgts h P I seed done
  have hv : (chainProb h P).thColl.eval LmsRole.chain I (LmsTweak.chain q i 255) seed = h.prf I seed q i := rfl
  rw [hv]
  rw [walkChain_run h P I q i (P.ots.w - 1) 0 _ _ _ (by rw [hlen]; nlinarith) (by omega) ?_ ?_]
  · simp [chainTgts, startTw]
  · intro e he j' _ _ hc
    obtain ⟨p', hp', he2⟩ := List.mem_flatMap.1 he
    obtain ⟨a, ha, hea⟩ := mem_chainTgts h P I seed p' e he2
    rw [hea] at hc
    injection hc with e1 e2 e3
    exact hnd (by rw [← e1, ← e2] at *; exact hp')
  · intro t ht
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at ht
    rcases ht with ⟨p', _, rfl⟩ | rfl
    · exact ⟨p'.1, p'.2, rfl⟩
    · exact ⟨q, i, rfl⟩

theorem allProg_run (hw : P.ots.w ≤ 256) (I : Ident) (seed : Dig n) :
    ∀ (L done : List (ℕ × ℕ)), (done ++ L).Nodup →
      (done ++ L).length * (P.ots.w - 1) ≤ 2 ^ P.h * P.ots.p * (P.ots.w - 1) →
      (simulateQ (SM_DT_TCR_oracles (chainProb h P) I) (allProg h P seed L)).run
          (done.flatMap (chainTgts h P I seed), done.map startTw) =
        pure ((), ((done ++ L).flatMap (chainTgts h P I seed), (done ++ L).map startTw)) := by
  intro L
  induction L with
  | nil => intro done _ _; simp [allProg]
  | cons pr L ih =>
    intro done hnd hcap
    obtain ⟨q, i⟩ := pr
    have hnd' : (done ++ (q, i) :: L).Nodup := hnd
    have hn1 : (q, i) ∉ done := by
      intro hm
      have := List.nodup_append.1 hnd'
      exact this.2.2 _ hm _ (List.mem_cons_self ..) rfl
    simp only [allProg, simulateQ_bind, StateT.run_bind]
    rw [chainProg_run h P hw I seed q i done hn1 (by
      refine le_trans (Nat.mul_le_mul_right _ ?_) hcap
      simp)]
    simp only [pure_bind]
    have hnd2 : (done ++ [(q, i)] ++ L).Nodup := by simpa using hnd'
    have := ih (done ++ [(q, i)]) hnd2 (by simpa using hcap)
    simp only [List.flatMap_append, List.flatMap_singleton, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append, List.flatMap_cons, List.map_cons] at this ⊢
    simpa [startTw] using this

theorem mem_tgts (I : Ident) (seed : Dig n) (q i j : ℕ) (hq : q < 2 ^ P.h) (hi : i < P.ots.p)
    (hj : j + 1 < P.ots.w) :
    (LmsTweak.chain q i j, h.chain I q i 0 j (h.prf I seed q i)) ∈ tgts h P I seed := by
  unfold tgts
  refine List.mem_flatMap.2 ⟨(q, i), ?_, ?_⟩
  · simp [chainPairs, hq, hi]
  · simp only [chainTgts, stepTgts_eq, List.mem_map, List.mem_range]
    exact ⟨j, by omega, by simp⟩

/-- Output of `Bchain`. -/
def chainOut (sk : LmsSec n) (r : Run n P) : ℕ × Dig n :=
  match fwOf h P sk r with
  | some (.chainTcr q i j u) => ((tgts h P sk.I sk.seed).idxOf (LmsTweak.chain q i j, honestChain h P sk q i j), u)
  | _ => (0, Dig.zero n)

/-- **`Bchain`**: SM-DT-TCR reduction for the chain function.  Choose phase: samples `SEED`, takes each chain start
from the collection oracle at `(q,i,255)` and commits every honest chain value as a challenge target at `(q,i,j)`.
Forge phase (seed `I` revealed): runs `A` once and outputs the extracted `chainTcr` witness. -/
noncomputable def Bchain (A : UnforgeableAdversary (lmsAlg h P)) : SM_DT_TCR_Adversary (chainProb h P) where
  State := Dig n
  choose := do
    let seed ← (liftM ($ᵗ Dig n : ProbComp (Dig n)) : OracleComp (CSpec h P) (Dig n))
    allProg h P seed (chainPairs P)
    pure seed
  forge seed I := do
    let sk : LmsSec n := ⟨I, seed, 0, Dig.zero n⟩
    let r ← (lmsAlg h P).runWithSigningOracle (P.pub h I seed) sk (A.main (P.pub h I seed))
    pure (chainOut h P sk r)

/-- The bit of the TCR experiment of `Bchain` as a function of the `G0` output. -/
noncomputable def chainBit (z : G0Out n P) : Bool :=
  match (tgts h P z.sk.I z.sk.seed)[(chainOut h P z.sk z.run).1]? with
  | none => false
  | some (t, mj) => decide ((chainOut h P z.sk z.run).2 ≠ mj ∧
      h.chainTH.eval z.sk.I t (chainOut h P z.sk z.run).2 = h.chainTH.eval z.sk.I t mj)

theorem choose_run (hw : P.ots.w ≤ 256) (I : Ident) :
    (simulateQ (SM_DT_TCR_oracles (chainProb h P) I)
      (do
        let seed ← (liftM ($ᵗ Dig n : ProbComp (Dig n)) : OracleComp (CSpec h P) (Dig n))
        allProg h P seed (chainPairs P)
        pure seed)).run ([], []) =
      ($ᵗ Dig n : ProbComp (Dig n)) >>= fun seed =>
        pure (seed, (tgts h P I seed, (chainPairs P).map startTw)) := by
  simp only [simulateQ_bind, StateT.run_bind]
  have hs : (simulateQ (SM_DT_TCR_oracles (chainProb h P) I)
      (liftM ($ᵗ Dig n : ProbComp (Dig n)) : OracleComp (CSpec h P) (Dig n))).run ([], []) =
      ($ᵗ Dig n : ProbComp (Dig n)) >>= fun s => pure (s, ([], [])) := by
    simp [SM_DT_TCR_oracles, QueryImpl.simulateQ_add_liftM_left]
  rw [hs, bind_assoc]
  refine bind_congr fun seed => ?_
  simp only [pure_bind]
  have key := allProg_run h P hw I seed (chainPairs P) [] (by simpa using chainPairs_nodup P)
    (by simp [chainPairs_length])
  simp only [List.flatMap_nil, List.map_nil, List.nil_append] at key
  rw [key]
  simp [tgts]

theorem chain_exp_eq (hw : P.ots.w ≤ 256) (A : UnforgeableAdversary (lmsAlg h P)) :
    SM_DT_TCR_Experiment (Bchain h P A) = chainBit h P <$> G0 h P A := by
  unfold SM_DT_TCR_Experiment G0
  simp only [Bchain, lmsAlg_keygen_eq, bind_assoc, pure_bind, map_eq_bind_pure_comp]
  have e : (chainProb h P).th.seedGen = ($ᵗ Ident : ProbComp Ident) := rfl
  rw [e]
  refine bind_congr fun I => ?_
  rw [choose_run h P hw I]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun seed => ?_
  simp [chainBit, lmsAlg_verify_pure]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun x => ?_
  simp only [Function.comp_apply]
  rcases (tgts h P I seed)[(chainOut h P ⟨I, seed, 0, Dig.zero n⟩ x).1]? with _ | ⟨t, mj⟩ <;> rfl

theorem chainTcrWinPr_le (hP : P.Valid) (A : UnforgeableAdversary (lmsAlg h P))
    (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    chainTcrWinPr h P A ≤ SM_DT_TCR_Advantage (Bchain h P A) := by
  have hw := ots_w_le P hP
  have e : SM_DT_TCR_Advantage (Bchain h P A) = Pr{let z ← G0 h P A}[chainBit h P z = true] := by
    rw [SM_DT_TCR_Advantage, chain_exp_eq h P hw A, prEvent_eq_evalDist_decide]
    simp [map_eq_bind_pure_comp]
  rw [e]
  unfold chainTcrWinPr
  refine prEvent_mono_of_support _ _ _ fun z hz hzz => ?_
  obtain ⟨⟨q, i, j, u, hf⟩, hwin⟩ := hzz
  have hv := findWitness_sound h P z.sk _ _ _ _ hf
  obtain ⟨hi, hj, hne, hF⟩ := hv
  have hq : q = z.run.1.2.q :=
    fwCands_chainTcr_q h P z.sk _ _ _ q i j u (List.mem_of_find?_eq_some hf)
  have hq2 : q < 2 ^ P.h := by rw [hq]; exact win_q_lt h P hP A hA z hz hwin
  have hmem : (LmsTweak.chain q i j, honestChain h P z.sk q i j) ∈ tgts h P z.sk.I z.sk.seed :=
    mem_tgts h P z.sk.I z.sk.seed q i j hq2 hi hj
  have hlt := List.idxOf_lt_length_iff.2 hmem
  have hget := List.getElem_idxOf hlt
  unfold chainBit chainOut
  rw [show fwOf h P z.sk z.run = some (LmsWitness.chainTcr q i j u) from hf]
  simp only []
  rw [List.getElem?_eq_getElem hlt, hget]
  simp only [decide_eq_true_eq]
  exact ⟨hne, hF⟩

end chain
end Wallet.PQ
