/-
  Wallet.PQ.Sec.ReduceGen — generic layer for the `pkTcr` / `leafTcr` / `nodeTcr` reductions: the problem at
  an arbitrary attacked member with the whole LMS collection, the query helpers, the collection-only honest-value programs
  (chain tops, OTS public key, leaf), the `q`-loop and the generic experiment equality
  `SM_DT_TCR_Experiment (Bgen …) = genBit … <$> G0`.
-/
import Wallet.PQ.Sec.ReduceMsg
import Wallet.PQ.Sec.Kinds
import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTTCR
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash
open scoped ENNReal

namespace Wallet.PQ

section gen
variable {n : ℕ} (h : LmsHash n) {M : Type} (th : TweakableHash Ident LmsTweak M (Dig n)) (N : ℕ)

/-- The SM-DT-TCR problem at the attacked member `th`, with the whole LMS collection `h.coll`. -/
def mkProb : SM_DT_TCR_Problem LmsRole Ident LmsTweak M (Dig n) := ⟨th, h.coll, N⟩

abbrev GSpec := unifSpec + (SM_DT_TCR_challengeSpec LmsTweak M (Dig n) +
  collectionSpec (mkProb h th N).thColl)

noncomputable def gChal (t : LmsTweak) (m : M) : OracleComp (GSpec h th N) (Option (Dig n)) :=
  liftM ((SM_DT_TCR_challengeSpec LmsTweak M (Dig n)).query (t, m))

noncomputable def gColl (r : LmsRole) (t : LmsTweak) (x : LmsRole.Msg n r) :
    OracleComp (GSpec h th N) (Option (Dig n)) :=
  liftM ((collectionSpec (mkProb h th N).thColl).query (⟨r, t, x⟩ :
    (i : LmsRole) × LmsTweak × (mkProb h th N).thColl.Msg i))

theorem gChal_run (I : Ident) (t : LmsTweak) (m : M) (hist : List (LmsTweak × M)) (tws : List LmsTweak)
    (hl : hist.length < N) (hf : TweakFresh Prod.fst hist tws t) :
    (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I) (gChal h th N t m)).run (hist, tws) =
      pure (some (th.eval I t m), (hist ++ [(t, m)], tws)) := by
  unfold gChal SM_DT_TCR_oracles
  rw [QueryImpl.simulateQ_add_add_liftM_query_left]
  simp only [QueryImpl.add_apply_inl]
  exact SM_DT_TCR_challengeOracle_run_of_fresh (prob := mkProb h th N) hl hf

theorem gColl_run (I : Ident) (r : LmsRole) (t : LmsTweak) (x : LmsRole.Msg n r)
    (hist : List (LmsTweak × M)) (tws : List LmsTweak) (hnew : ¬ TweakReserved Prod.fst hist t) :
    (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I) (gColl h th N r t x)).run (hist, tws) =
      pure (some (h.coll.eval r I t x), (hist, tws ++ [t])) := by
  unfold gColl SM_DT_TCR_oracles
  rw [QueryImpl.simulateQ_add_add_liftM_query_right]
  simp only [QueryImpl.add_apply_inr]
  exact collectionOracle_run_of_fresh (thColl := (mkProb h th N).thColl) (twsColl := tws) Prod.fst
    ⟨r, t, x⟩ hnew

/-! ### Collection-only honest values -/

variable (P : LmsParams n)

noncomputable def cWalk (q i : ℕ) : ℕ → ℕ → Dig n → OracleComp (GSpec h th N) (Dig n)
  | 0, _, v => pure v
  | k + 1, j, v => do
      let y ← gColl h th N .chain (.chain q i j) v
      cWalk q i k (j + 1) (y.getD (Dig.zero n))

noncomputable def cChain (seed : Dig n) (q i : ℕ) : OracleComp (GSpec h th N) (Dig n) := do
  let x ← gColl h th N .chain (.chain q i 255) seed
  cWalk h th N q i (P.ots.w - 1) 0 (x.getD (Dig.zero n))

noncomputable def cTopsL (seed : Dig n) (q : ℕ) : List ℕ → OracleComp (GSpec h th N) (List (Dig n))
  | [] => pure []
  | i :: L => do
      let t ← cChain h th N P seed q i
      let ts ← cTopsL seed q L
      pure (t :: ts)

noncomputable def cKpk (seed : Dig n) (q : ℕ) : OracleComp (GSpec h th N) (Dig n) := do
  let tops ← cTopsL h th N P seed q (List.range P.ots.p)
  let K ← gColl h th N .pblc (.pblc q) tops
  pure (K.getD (Dig.zero n))

variable (Ch : LmsTweak → Prop)

theorem cWalk_run (hc : ∀ q i j, ¬ Ch (.chain q i j)) (I : Ident) (q i : ℕ) :
    ∀ (k j : ℕ) (v : Dig n) (hist : List (LmsTweak × M)) (tws : List LmsTweak),
      (∀ e ∈ hist, Ch e.1) →
      ∃ extra : List LmsTweak, (∀ t ∈ extra, ¬ Ch t) ∧
        (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I) (cWalk h th N q i k j v)).run (hist, tws) =
          pure (h.chain I q i j k v, (hist, tws ++ extra)) := by
  intro k
  induction k with
  | zero => intro j v hist tws _; exact ⟨[], by simp, by simp [cWalk, LmsHash.chain]⟩
  | succ k ih =>
    intro j v hist tws hCh
    have hnew : ¬ TweakReserved Prod.fst hist (LmsTweak.chain q i j) := by
      rintro ⟨e, he, he'⟩
      exact hc q i j (he' ▸ hCh e he)
    simp only [cWalk, simulateQ_bind, StateT.run_bind]
    rw [gColl_run h th N I .chain _ v hist tws hnew]
    have hv : h.coll.eval .chain I (LmsTweak.chain q i j) v = h.F I q i j v := rfl
    simp only [pure_bind, Option.getD_some, hv]
    obtain ⟨ex, hex, hrun⟩ := ih (j + 1) (h.F I q i j v) hist (tws ++ [LmsTweak.chain q i j]) hCh
    refine ⟨LmsTweak.chain q i j :: ex, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact hc q i j
      · exact hex t ht
    · rw [hrun]
      simp [LmsHash.chain, List.append_assoc]

theorem cChain_run (hc : ∀ q i j, ¬ Ch (.chain q i j)) (I : Ident) (seed : Dig n) (q i : ℕ)
    (hist : List (LmsTweak × M)) (tws : List LmsTweak) (hCh : ∀ e ∈ hist, Ch e.1) :
    ∃ extra : List LmsTweak, (∀ t ∈ extra, ¬ Ch t) ∧
      (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I) (cChain h th N P seed q i)).run (hist, tws) =
        pure (h.chain I q i 0 (P.ots.w - 1) (h.prf I seed q i), (hist, tws ++ extra)) := by
  have hnew : ¬ TweakReserved Prod.fst hist (LmsTweak.chain q i 255) := by
    rintro ⟨e, he, he'⟩
    exact hc q i 255 (he' ▸ hCh e he)
  unfold cChain
  simp only [simulateQ_bind, StateT.run_bind]
  rw [gColl_run h th N I .chain _ seed hist tws hnew]
  have hv : h.coll.eval .chain I (LmsTweak.chain q i 255) seed = h.prf I seed q i := rfl
  simp only [pure_bind, Option.getD_some, hv]
  obtain ⟨ex, hex, hrun⟩ := cWalk_run h th N Ch hc I q i (P.ots.w - 1) 0 (h.prf I seed q i) hist
    (tws ++ [LmsTweak.chain q i 255]) hCh
  refine ⟨LmsTweak.chain q i 255 :: ex, ?_, ?_⟩
  · intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hc q i 255
    · exact hex t ht
  · rw [hrun]
    simp [List.append_assoc]

theorem cTopsL_run (hc : ∀ q i j, ¬ Ch (.chain q i j)) (I : Ident) (seed : Dig n) (q : ℕ) :
    ∀ (L : List ℕ) (hist : List (LmsTweak × M)) (tws : List LmsTweak), (∀ e ∈ hist, Ch e.1) →
      ∃ extra : List LmsTweak, (∀ t ∈ extra, ¬ Ch t) ∧
        (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I) (cTopsL h th N P seed q L)).run (hist, tws) =
          pure (L.map (fun i => h.chain I q i 0 (P.ots.w - 1) (h.prf I seed q i)), (hist, tws ++ extra)) := by
  intro L
  induction L with
  | nil => intro hist tws _; exact ⟨[], by simp, by simp [cTopsL]⟩
  | cons i L ih =>
    intro hist tws hCh
    simp only [cTopsL, simulateQ_bind, StateT.run_bind]
    obtain ⟨e1, he1, hr1⟩ := cChain_run h th N P Ch hc I seed q i hist tws hCh
    rw [hr1]
    simp only [pure_bind]
    obtain ⟨e2, he2, hr2⟩ := ih hist (tws ++ e1) hCh
    rw [hr2]
    refine ⟨e1 ++ e2, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact he1 t ht
      · exact he2 t ht
    · simp [List.append_assoc]

theorem cKpk_run (hc : ∀ q i j, ¬ Ch (.chain q i j)) (hp : ∀ q, ¬ Ch (.pblc q)) (I : Ident) (seed : Dig n)
    (q : ℕ) (hist : List (LmsTweak × M)) (tws : List LmsTweak) (hCh : ∀ e ∈ hist, Ch e.1) :
    ∃ extra : List LmsTweak, (∀ t ∈ extra, ¬ Ch t) ∧
      (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I) (cKpk h th N P seed q)).run (hist, tws) =
        pure (P.ots.pubKey h I seed q, (hist, tws ++ extra)) := by
  unfold cKpk
  simp only [simulateQ_bind, StateT.run_bind]
  obtain ⟨e1, he1, hr1⟩ := cTopsL_run h th N P Ch hc I seed q (List.range P.ots.p) hist tws hCh
  rw [hr1]
  simp only [pure_bind]
  have hnew : ¬ TweakReserved Prod.fst hist (LmsTweak.pblc q) := by
    rintro ⟨e, he, he'⟩
    exact hp q (he' ▸ hCh e he)
  have hr := gColl_run h th N I .pblc (LmsTweak.pblc q)
    ((List.range P.ots.p).map fun i => h.chain I q i 0 (P.ots.w - 1) (h.prf I seed q i) :
      List (Dig n)) hist (tws ++ e1) hnew
  rw [hr]
  simp only [pure_bind, Option.getD_some]
  refine ⟨e1 ++ [LmsTweak.pblc q], ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact he1 t ht
    · rcases List.mem_singleton.1 ht
      exact hp q
  · simp only [List.append_assoc]
    rfl

/-! ### The `q`-loop -/

noncomputable def qLoop (prog : ℕ → OracleComp (GSpec h th N) Unit) :
    List ℕ → OracleComp (GSpec h th N) Unit
  | [] => pure ()
  | q :: L => do
      prog q
      qLoop prog L

theorem qLoop_run (I : Ident) (tgt : ℕ → LmsTweak × M) (prog : ℕ → OracleComp (GSpec h th N) Unit)
    (hstep : ∀ (q : ℕ) (done : List ℕ) (tws : List LmsTweak), q ∉ done → done.length < N →
      (∀ t ∈ tws, ¬ Ch t) →
      ∃ extra : List LmsTweak, (∀ t ∈ extra, ¬ Ch t) ∧
        (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I) (prog q)).run (done.map tgt, tws) =
          pure ((), (done.map tgt ++ [tgt q], tws ++ extra))) :
    ∀ (L done : List ℕ) (tws : List LmsTweak), (done ++ L).Nodup → (done ++ L).length ≤ N →
      (∀ t ∈ tws, ¬ Ch t) →
      ∃ extra : List LmsTweak, (∀ t ∈ extra, ¬ Ch t) ∧
        (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I) (qLoop h th N prog L)).run (done.map tgt, tws) =
          pure ((), ((done ++ L).map tgt, tws ++ extra)) := by
  intro L
  induction L with
  | nil => intro done tws _ _ _; exact ⟨[], by simp, by simp [qLoop]⟩
  | cons q L ih =>
    intro done tws hnd hcap htws
    have hn1 : q ∉ done := by
      intro hm
      have := List.nodup_append.1 hnd
      exact this.2.2 _ hm _ (List.mem_cons_self ..) rfl
    obtain ⟨e1, he1, hr1⟩ := hstep q done tws hn1 (by simp at hcap; omega) htws
    simp only [qLoop, simulateQ_bind, StateT.run_bind]
    rw [hr1]
    simp only [pure_bind]
    have hnd2 : (done ++ [q] ++ L).Nodup := by simpa using hnd
    obtain ⟨e2, he2, hr2⟩ := ih (done ++ [q]) (tws ++ e1) hnd2 (by simpa using hcap) (by
      intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact htws t ht
      · exact he1 t ht)
    have hm : done.map tgt ++ [tgt q] = (done ++ [q]).map tgt := by simp
    rw [hm, hr2]
    refine ⟨e1 ++ e2, ?_, ?_⟩
    · intro t ht
      rcases List.mem_append.1 ht with ht | ht
      · exact he1 t ht
      · exact he2 t ht
    · simp [List.append_assoc]

/-! ### Generic adversary and experiment equality -/

variable {th N}

/-- Generic reduction: choose phase = sample `SEED` and run `prog`; forge phase = run `A` once, apply `out`. -/
noncomputable def Bgen (prog : Dig n → OracleComp (GSpec h th N) Unit)
    (out : LmsSec n → Run n P → ℕ × M) (A : UnforgeableAdversary (lmsAlg h P)) :
    SM_DT_TCR_Adversary (mkProb h th N) where
  State := Dig n
  choose := do
    let seed ← (liftM ($ᵗ Dig n : ProbComp (Dig n)) : OracleComp (GSpec h th N) (Dig n))
    prog seed
    pure seed
  forge seed I := do
    let sk : LmsSec n := ⟨I, seed, 0, Dig.zero n⟩
    let r ← (lmsAlg h P).runWithSigningOracle (P.pub h I seed) sk (A.main (P.pub h I seed))
    pure (out sk r)

noncomputable def genBit [DecidableEq M] (tg : Ident → Dig n → List (LmsTweak × M))
    (out : LmsSec n → Run n P → ℕ × M) (z : G0Out n P) : Bool :=
  match (tg z.sk.I z.sk.seed)[(out z.sk z.run).1]? with
  | none => false
  | some (t, mj) => decide ((out z.sk z.run).2 ≠ mj ∧
      th.eval z.sk.I t (out z.sk z.run).2 = th.eval z.sk.I t mj)

theorem gen_exp_eq [DecidableEq M] (hseed : th.seedGen = ($ᵗ Ident : ProbComp Ident))
    (prog : Dig n → OracleComp (GSpec h th N) Unit) (out : LmsSec n → Run n P → ℕ × M)
    (tg : Ident → Dig n → List (LmsTweak × M))
    (hch : ∀ (I : Ident) (seed : Dig n), ∃ ex : List LmsTweak,
      (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I) (prog seed)).run ([], []) =
        pure ((), (tg I seed, ex)))
    (A : UnforgeableAdversary (lmsAlg h P)) :
    SM_DT_TCR_Experiment (Bgen h P prog out A) = genBit P (th := th) tg out <$> G0 h P A := by
  have hch' : ∀ I : Ident, ∃ f : Dig n → List LmsTweak,
      (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I)
        (do
          let seed ← (liftM ($ᵗ Dig n : ProbComp (Dig n)) : OracleComp (GSpec h th N) (Dig n))
          prog seed
          pure seed)).run ([], []) =
        ($ᵗ Dig n : ProbComp (Dig n)) >>= fun seed => pure (seed, (tg I seed, f seed)) := by
    intro I
    choose f hf using hch I
    refine ⟨f, ?_⟩
    simp only [simulateQ_bind, StateT.run_bind]
    have hs : (simulateQ (SM_DT_TCR_oracles (mkProb h th N) I)
        (liftM ($ᵗ Dig n : ProbComp (Dig n)) : OracleComp (GSpec h th N) (Dig n))).run ([], []) =
        ($ᵗ Dig n : ProbComp (Dig n)) >>= fun s => pure (s, ([], [])) := by
      simp [SM_DT_TCR_oracles, QueryImpl.simulateQ_add_liftM_left]
    rw [hs, bind_assoc]
    refine bind_congr fun seed => ?_
    simp only [pure_bind]
    rw [hf seed]
    simp
  unfold SM_DT_TCR_Experiment G0
  simp only [Bgen, lmsAlg_keygen_eq, bind_assoc, pure_bind, map_eq_bind_pure_comp]
  rw [show (mkProb h th N).th.seedGen = ($ᵗ Ident : ProbComp Ident) from hseed]
  refine bind_congr fun I => ?_
  obtain ⟨f, hf⟩ := hch' I
  rw [hf]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun seed => ?_
  simp [genBit, lmsAlg_verify_pure]
  rw [map_eq_bind_pure_comp]
  refine bind_congr fun x => ?_
  simp only [Function.comp_apply]
  rcases (tg I seed)[(out ⟨I, seed, 0, Dig.zero n⟩ x).1]? with _ | ⟨t, mj⟩ <;> rfl

end gen
end Wallet.PQ
