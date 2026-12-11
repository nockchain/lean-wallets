/-
  Wallet.PQ.Sec.ReducePreUd — the single-target
  SM-DT-PRE / SM-DT-UD hybrid argument for one chain `(q, i)`, ending in `G1_hit_le`.
-/
import Wallet.PQ.Sec.HybGames
import Wallet.PQ.Sec.ReduceMsg
import VCVio.EvalDist.Monad.UniformTable
import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTPRE
import VCVio.CryptoFoundations.HardnessAssumptions.TweakableHash.SMDTUD
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash
open scoped ENNReal

namespace Wallet.PQ

/-! ### Generic cell resampling (no `Cell`, no `Dig`) -/

section resample
variable {α β : Type} [Finite α] [DecidableEq α] [SampleableType β] [SampleableType (α → β)]

/-- Resampling one cell of a uniform table before the continuation. -/
theorem prEvent_resample (c : α) (f : (α → β) → ProbComp Prop) :
    prEvent ($ᵗ (α → β) >>= f) =
      prEvent ($ᵗ (α → β) >>= fun W => $ᵗ β >>= fun v => f (Function.update W c v)) := by
  letI : MeasurableSpace β := ⊤
  haveI : MeasurableSingletonClass β := ⟨fun _ => trivial⟩
  haveI : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  rw [prEvent_bind_bind_swap ($ᵗ (α → β)) ($ᵗ β) (fun W v => f (Function.update W c v))]
  rw [prEvent_def, prEvent_def]
  have := evalDist_bind_bind_update ($ᵗ β) ($ᵗ (α → β)) SampleableType.evalDist_uniformSample
    SampleableType.evalDist_uniformSample c f
  rw [this]

end resample

section games2
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

theorem G1_eq_hyb0 (A : UnforgeableAdversary (lmsAlg h P)) (q i : ℕ) :
    Pr{let z ← G1 h P A}[chainHit h P z.1 (tabV h z.1 z.2.1) q i 0 z.2.2] = hybT h P A q i 0 := by
  unfold hybT G1 Hyb
  simp only [hybV_zero]
  simp only [prEvent_norm]
  refine prEvent_bind_congr_of_support _ _ _ (fun I _ => ?_)
  exact prEvent_resample _ _


/-! ### Problems, reductions -/

/-- The stand-alone single-target SM-DT-PRE problem of the chain function. -/
noncomputable def preProb : SM_DT_PRE_Problem Empty Ident LmsTweak (Dig n) (Dig n) (Dig n) :=
  SM_DT_PRE_Problem.standalone h.chainTH id Function.injective_id 1

/-- The stand-alone single-target SM-DT-UD problem of the chain function (uniform inputs and outputs). -/
noncomputable def udProb : SM_DT_UD_Problem Empty Ident LmsTweak (Dig n) (Dig n) (Dig n) :=
  SM_DT_UD_Problem.standalone h.chainTH id Function.injective_id ($ᵗ Dig n) ($ᵗ Dig n) 1

/-- The chain-step tweak of the cell of `(q, i)` at position `s`. -/
def chainTw (q i s : ℕ) : LmsTweak := .chain (cell q i).1.val (cell q i).2.val s

abbrev PreSpec := unifSpec + (SM_DT_PRE_challengeSpec LmsTweak (Dig n) + collectionSpec (preProb h).thColl)

abbrev UdSpec := unifSpec + (SM_DT_UD_challengeSpec LmsTweak (Dig n) + collectionSpec (udProb h).thColl)

noncomputable def preChal (t : LmsTweak) : OracleComp (PreSpec h) (Option (Dig n)) :=
  liftM ((SM_DT_PRE_challengeSpec LmsTweak (Dig n)).query t)

noncomputable def udChal (t : LmsTweak) : OracleComp (UdSpec h) (Option (Dig n)) :=
  liftM ((SM_DT_UD_challengeSpec LmsTweak (Dig n)).query t)

variable (A : UnforgeableAdversary (lmsAlg h P)) (q i : ℕ)

open Classical in
/-- **`Bud`**: the single-target SM-DT-UD reduction at position `k` of chain `(q, i)`. -/
noncomputable def Bud (k : ℕ) : SM_DT_UD_Adversary (udProb h) where
  State := (Cell → Dig n) × Dig n
  pick := do
    let W ← (liftM ($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n)) : OracleComp (UdSpec h) (Cell → Dig n))
    let y ← udChal h (chainTw q i k)
    pure (W, y.getD (Dig.zero n))
  distinguish st I := do
    let r ← hrun h P A I (hybV h I st.1 (cell q i) (k + 1) st.2)
    pure (decide (chainHit h P I (hybV h I st.1 (cell q i) (k + 1) st.2) q i (k + 1) r))

/-- **`Bpre`**: the single-target SM-DT-PRE reduction at position `α` of chain `(q, i)`. -/
noncomputable def Bpre (α : ℕ) : SM_DT_PRE_Adversary (preProb h) where
  State := (Cell → Dig n) × Dig n
  choose := do
    let W ← (liftM ($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n)) : OracleComp (PreSpec h) (Cell → Dig n))
    let y ← preChal h (chainTw q i α)
    pure (W, y.getD (Dig.zero n))
  invert st I := do
    let r ← hrun h P A I (hybV h I st.1 (cell q i) (α + 1) st.2)
    pure (0, r.1.2.ots.y.getD i (Dig.zero n))

/-- The hybrid `Hyb s` with the planted value replaced by the (junked) `F`-image of a uniform `x`. -/
noncomputable def HybJ (c : Cell) (s : ℕ) : ProbComp (Ident × (Cell → Dig n) × Dig n × Run n P) := do
  let I ← $ᵗ Ident
  let W ← $ᵗ (Cell → Dig n)
  let x ← $ᵗ Dig n
  let r ← hrun h P A I (hybV h I W c (s + 1) (h.F I c.1.val c.2.val s x))
  pure (I, W, x, r)

/-! ### Experiment lemmas -/

section simsample
variable {β : Type} [SampleableType β]

theorem pre_sim_sample (I : Ident) {γ : Type} (f : β → OracleComp (PreSpec h) γ) (st : SM_DT_PRE_State LmsTweak (Dig n)) :
    (simulateQ (SM_DT_PRE_oracles (preProb h) I)
      ((liftM ($ᵗ β : ProbComp β) : OracleComp (PreSpec h) β) >>= f)).run st =
      ($ᵗ β : ProbComp β) >>= fun W => (simulateQ (SM_DT_PRE_oracles (preProb h) I) (f W)).run st := by
  simp [SM_DT_PRE_oracles, QueryImpl.simulateQ_add_liftM_left, simulateQ_bind]

theorem ud_sim_sample (w : SM_DT_UD_World) (I : Ident) {γ : Type} (f : β → OracleComp (UdSpec h) γ)
    (st : SM_DT_UD_State LmsTweak) :
    (simulateQ (SM_DT_UD_oracles w (udProb h) I)
      ((liftM ($ᵗ β : ProbComp β) : OracleComp (UdSpec h) β) >>= f)).run st =
      ($ᵗ β : ProbComp β) >>= fun W => (simulateQ (SM_DT_UD_oracles w (udProb h) I) (f W)).run st := by
  simp [SM_DT_UD_oracles, QueryImpl.simulateQ_add_liftM_left, simulateQ_bind]

end simsample

theorem pre_choose_run (α : ℕ) (I : Ident) :
    (simulateQ (SM_DT_PRE_oracles (preProb h) I) (Bpre h P A q i α).choose).run ([], []) =
      (do let W ← $ᵗ (Cell → Dig n)
          let x ← $ᵗ Dig n
          pure ((W, h.F I (cell q i).1.val (cell q i).2.val α x), ([(chainTw q i α, x)], []))) := by
  have hchal : (simulateQ (SM_DT_PRE_oracles (preProb h) I) (preChal h (chainTw q i α))).run ([], []) =
      (fun x => (some (h.F I (cell q i).1.val (cell q i).2.val α x), ([(chainTw q i α, x)], ([] : List LmsTweak)))) <$>
        ($ᵗ Dig n : ProbComp (Dig n)) := by
    unfold preChal SM_DT_PRE_oracles
    rw [QueryImpl.simulateQ_add_add_liftM_query_left]
    simp only [QueryImpl.add_apply_inl]
    exact SM_DT_PRE_challengeOracle_run_of_fresh (prob := preProb h) (pk := I) (t := chainTw q i α)
      (qsChal := []) (twsColl := []) Nat.one_pos
      ⟨fun ⟨e, he, _⟩ => by simp at he, by simp⟩
  unfold Bpre
  simp only [pre_sim_sample]
  refine bind_congr fun W => ?_
  simp only [simulateQ_bind, StateT.run_bind, hchal, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  simp

theorem ud_pick_run_real (k : ℕ) (I : Ident) :
    (simulateQ (SM_DT_UD_oracles .real (udProb h) I) (Bud h P A q i k).pick).run ([], []) =
      (do let W ← $ᵗ (Cell → Dig n)
          let x ← $ᵗ Dig n
          pure ((W, h.F I (cell q i).1.val (cell q i).2.val k x), ([chainTw q i k], []))) := by
  have hchal : (simulateQ (SM_DT_UD_oracles .real (udProb h) I) (udChal h (chainTw q i k))).run ([], []) =
      (fun x => (some (h.F I (cell q i).1.val (cell q i).2.val k x), ([chainTw q i k], ([] : List LmsTweak)))) <$>
        ($ᵗ Dig n : ProbComp (Dig n)) := by
    unfold udChal SM_DT_UD_oracles
    rw [QueryImpl.simulateQ_add_add_liftM_query_left]
    simp only [QueryImpl.add_apply_inl]
    exact SM_DT_UD_challengeOracle_run_of_fresh_real (prob := udProb h) (pk := I) (t := chainTw q i k)
      (qsChal := []) (twsColl := []) Nat.one_pos
      ⟨fun ⟨e, he, _⟩ => by simp at he, by simp⟩
  unfold Bud
  simp only [ud_sim_sample]
  refine bind_congr fun W => ?_
  simp only [simulateQ_bind, StateT.run_bind, hchal, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  simp

theorem ud_pick_run_ideal (k : ℕ) (I : Ident) :
    (simulateQ (SM_DT_UD_oracles .ideal (udProb h) I) (Bud h P A q i k).pick).run ([], []) =
      (do let W ← $ᵗ (Cell → Dig n)
          let y ← $ᵗ Dig n
          pure ((W, y), ([chainTw q i k], []))) := by
  have hchal : (simulateQ (SM_DT_UD_oracles .ideal (udProb h) I) (udChal h (chainTw q i k))).run ([], []) =
      (fun y => (some y, ([chainTw q i k], ([] : List LmsTweak)))) <$> ($ᵗ Dig n : ProbComp (Dig n)) := by
    unfold udChal SM_DT_UD_oracles
    rw [QueryImpl.simulateQ_add_add_liftM_query_left]
    simp only [QueryImpl.add_apply_inl]
    exact SM_DT_UD_challengeOracle_run_of_fresh_ideal (prob := udProb h) (pk := I) (t := chainTw q i k)
      (qsChal := []) (twsColl := []) Nat.one_pos
      ⟨fun ⟨e, he, _⟩ => by simp at he, by simp⟩
  unfold Bud
  simp only [ud_sim_sample]
  refine bind_congr fun W => ?_
  simp only [simulateQ_bind, StateT.run_bind, hchal, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  simp

open Classical in
theorem ud_exp_real (k : ℕ) :
    SM_DT_UD_Experiment .real (Bud h P A q i k) =
      (do let I ← $ᵗ Ident
          let W ← $ᵗ (Cell → Dig n)
          let x ← $ᵗ Dig n
          let r ← hrun h P A I (hybV h I W (cell q i) (k + 1) (h.F I (cell q i).1.val (cell q i).2.val k x))
          pure (decide (chainHit h P I (hybV h I W (cell q i) (k + 1) (h.F I (cell q i).1.val (cell q i).2.val k x))
            q i (k + 1) r))) := by
  unfold SM_DT_UD_Experiment
  have e : (udProb h).th.seedGen = ($ᵗ Ident : ProbComp Ident) := rfl
  rw [e]
  refine bind_congr fun I => ?_
  rw [ud_pick_run_real]
  simp [Bud, bind_assoc]

open Classical in
theorem ud_exp_ideal (k : ℕ) :
    SM_DT_UD_Experiment .ideal (Bud h P A q i k) =
      (do let I ← $ᵗ Ident
          let W ← $ᵗ (Cell → Dig n)
          let y ← $ᵗ Dig n
          let r ← hrun h P A I (hybV h I W (cell q i) (k + 1) y)
          pure (decide (chainHit h P I (hybV h I W (cell q i) (k + 1) y) q i (k + 1) r))) := by
  unfold SM_DT_UD_Experiment
  have e : (udProb h).th.seedGen = ($ᵗ Ident : ProbComp Ident) := rfl
  rw [e]
  refine bind_congr fun I => ?_
  rw [ud_pick_run_ideal]
  simp [Bud, bind_assoc]

theorem ud_real_eq (k : ℕ) :
    𝒟[SM_DT_UD_Experiment .real (Bud h P A q i k)] {true} =
      Pr{let z ← HybJ h P A (cell q i) k}[chainHit h P z.1
        (hybV h z.1 z.2.1 (cell q i) (k + 1) (h.F z.1 (cell q i).1.val (cell q i).2.val k z.2.2.1)) q i (k + 1) z.2.2.2] := by
  classical
  rw [ud_exp_real, prEvent_eq_evalDist_decide]
  unfold HybJ
  simp [bind_assoc]

theorem ud_ideal_eq (k : ℕ) :
    𝒟[SM_DT_UD_Experiment .ideal (Bud h P A q i k)] {true} = hybT h P A q i (k + 1) := by
  classical
  rw [ud_exp_ideal, hybT, prEvent_eq_evalDist_decide]
  unfold Hyb
  simp [bind_assoc]

theorem pre_exp (α : ℕ) :
    SM_DT_PRE_Experiment (Bpre h P A q i α) =
      (do let I ← $ᵗ Ident
          let W ← $ᵗ (Cell → Dig n)
          let x ← $ᵗ Dig n
          let r ← hrun h P A I (hybV h I W (cell q i) (α + 1) (h.F I (cell q i).1.val (cell q i).2.val α x))
          pure (decide (h.F I (cell q i).1.val (cell q i).2.val α (r.1.2.ots.y.getD i (Dig.zero n)) =
            h.F I (cell q i).1.val (cell q i).2.val α x))) := by
  unfold SM_DT_PRE_Experiment
  have e : (preProb h).th.seedGen = ($ᵗ Ident : ProbComp Ident) := rfl
  rw [e]
  refine bind_congr fun I => ?_
  rw [pre_choose_run]
  simp [Bpre, bind_assoc, preProb, SM_DT_PRE_Problem.standalone, chainTw, LmsHash.chainTH,
    List.getD_eq_getElem?_getD]
  rfl

theorem pre_adv_eq (α : ℕ) :
    SM_DT_PRE_Advantage (Bpre h P A q i α) =
      Pr{let z ← HybJ h P A (cell q i) α}[h.F z.1 (cell q i).1.val (cell q i).2.val α
          (z.2.2.2.1.2.ots.y.getD i (Dig.zero n)) = h.F z.1 (cell q i).1.val (cell q i).2.val α z.2.2.1] := by
  classical
  unfold SM_DT_PRE_Advantage
  rw [pre_exp, prEvent_eq_evalDist_decide]
  unfold HybJ
  simp [bind_assoc]

/-! ### Step lemmas -/

theorem chainHitAt_not_bad {I : Ident} {V : HV n} {s : ℕ} (r : Run n P)
    (e : (_ : Msg' P) × LmsSig n) (he : e ∈ r.2)
    (hb : e.1.1.val = q ∧ P.ots.digitsOf h I q (e.2 : LmsSig n).ots.C e.1.2 i ≤ s) :
    ¬ chainHitAt h P I V q i s r := by
  rintro ⟨⟨_, h2, _, _, h5⟩, hd⟩
  have := h5 (e.1.1.val, e.1.2, (e.2 : LmsSig n).ots.C)
    (List.mem_map.2 ⟨e, he, rfl⟩) hb.1
  dsimp only at this
  have := hb.2
  omega

theorem hrun_swap (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (hq : q < 2 ^ P.h) (hi : i < P.ots.p) {s : ℕ}
    (hs : s + 1 ≤ P.ots.w - 1) (I : Ident) (W : Cell → Dig n) (x : Dig n) (E : Run n P → Prop)
    (hE : ∀ r : Run n P, (∃ e ∈ r.2, e.1.1.val = q ∧
      P.ots.digitsOf h I q (e.2 : LmsSig n).ots.C e.1.2 i ≤ s) → ¬ E r) :
    Pr{let r ← hrun h P A I (hybV h I W (cell q i) s x)}[E r] =
      Pr{let r ← hrun h P A I (hybV h I W (cell q i) (s + 1) (h.F I (cell q i).1.val (cell q i).2.val s x))}[E r] := by
  unfold hrun
  rw [pubV_hyb_succ h I W (cell q i) (P := P) hs]
  exact runV_agree h P I _ _ (fun qm C => qm.1.val = q ∧ P.ots.digitsOf h I q C qm.2 i ≤ s)
    (fun qm C hnb => (sign_hyb_agree h P hP hp16 hq hi hs qm C hnb).symm) _ E hE

theorem Hyb_HybJ (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (hq : q < 2 ^ P.h) (hi : i < P.ots.p) {s : ℕ}
    (hs : s + 1 ≤ P.ots.w - 1) (E : Ident → (Cell → Dig n) → Dig n → Run n P → Prop)
    (hE : ∀ I W x (r : Run n P), (∃ e ∈ r.2, e.1.1.val = q ∧
      P.ots.digitsOf h I q (e.2 : LmsSig n).ots.C e.1.2 i ≤ s) → ¬ E I W x r) :
    Pr{let z ← Hyb h P A (cell q i) s}[E z.1 z.2.1 z.2.2.1 z.2.2.2] =
      Pr{let z ← HybJ h P A (cell q i) s}[E z.1 z.2.1 z.2.2.1 z.2.2.2] := by
  unfold Hyb HybJ
  simp only [prEvent_norm]
  refine prEvent_bind_congr_of_support _ _ _ (fun I _ => ?_)
  refine prEvent_bind_congr_of_support _ _ _ (fun W _ => ?_)
  refine prEvent_bind_congr_of_support _ _ _ (fun x _ => ?_)
  exact hrun_swap h P A q i hP hp16 hq hi hs I W x (E I W x) (hE I W x)

theorem junk_step (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (hq : q < 2 ^ P.h) (hi : i < P.ots.p) {s : ℕ}
    (hs : s + 1 ≤ P.ots.w - 1) (lo : ℕ) (hlo : s + 1 ≤ lo) (I : Ident) (W : Cell → Dig n) (x : Dig n) :
    Pr{let r ← hrun h P A I (hybV h I W (cell q i) s x)}[chainHit h P I (hybV h I W (cell q i) s x) q i lo r] =
      Pr{let r ← hrun h P A I (hybV h I W (cell q i) (s + 1) (h.F I (cell q i).1.val (cell q i).2.val s x))}[
        chainHit h P I (hybV h I W (cell q i) (s + 1) (h.F I (cell q i).1.val (cell q i).2.val s x)) q i lo r] := by
  rw [hrun_swap h P A q i hP hp16 hq hi hs I W x (chainHit h P I (hybV h I W (cell q i) s x) q i lo)
    (fun r ⟨e, he, hb⟩ => chainHit_not_bad h P r e he ⟨hb.1, by omega⟩)]
  refine prEvent_congr_of_support _ _ _ (fun r _ => chainHit_congr h P (fun j hj => ?_) r)
  exact (hybV_succ_agree h I W (cell q i) (by omega : s + 1 ≤ j)).symm

theorem hybV_self (I : Ident) (W : Cell → Dig n) (x : Dig n) (s : ℕ) :
    hybV h I W (cell q i) s x q i s = x := by
  unfold hybV
  rw [if_pos rfl, if_pos le_rfl, Nat.sub_self]
  rfl

theorem hyb_ud_step (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (hq : q < 2 ^ P.h) (hi : i < P.ots.p) {s : ℕ}
    (hs : s + 2 ≤ P.ots.w - 1) :
    Pr{let z ← Hyb h P A (cell q i) s}[chainHit h P z.1 (hybV h z.1 z.2.1 (cell q i) s z.2.2.1) q i (s + 1) z.2.2.2] ≤
      hybT h P A q i (s + 1) + SM_DT_UD_Advantage (Bud h P A q i s) := by
  rw [Hyb_HybJ h P A q i hP hp16 hq hi (by omega : s + 1 ≤ P.ots.w - 1)
    (fun I W x r => chainHit h P I (hybV h I W (cell q i) s x) q i (s + 1) r)
    (fun I W x r ⟨e, he, hb⟩ => chainHit_not_bad h P r e he ⟨hb.1, by omega⟩)]
  have e2 : Pr{let z ← HybJ h P A (cell q i) s}[chainHit h P z.1 (hybV h z.1 z.2.1 (cell q i) s z.2.2.1) q i (s + 1) z.2.2.2] =
      Pr{let z ← HybJ h P A (cell q i) s}[chainHit h P z.1
        (hybV h z.1 z.2.1 (cell q i) (s + 1) (h.F z.1 (cell q i).1.val (cell q i).2.val s z.2.2.1)) q i (s + 1) z.2.2.2] :=
    prEvent_congr_of_support _ _ _ (fun z _ => chainHit_congr h P (fun j hj =>
      (hybV_succ_agree h _ _ (cell q i) (by omega : s + 1 ≤ j)).symm) _)
  rw [e2, ← ud_real_eq]
  have := MeasureTheory.Measure.apply_true_le_add_boolDist 𝒟[SM_DT_UD_Experiment .real (Bud h P A q i s)]
    𝒟[SM_DT_UD_Experiment .ideal (Bud h P A q i s)]
  rw [ud_ideal_eq] at this
  exact this

theorem hyb_pre_step (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (hq : q < 2 ^ P.h) (hi : i < P.ots.p) {s : ℕ}
    (hs : s + 1 ≤ P.ots.w - 1) :
    Pr{let z ← Hyb h P A (cell q i) s}[chainHitAt h P z.1 (hybV h z.1 z.2.1 (cell q i) s z.2.2.1) q i s z.2.2.2] ≤
      SM_DT_PRE_Advantage (Bpre h P A q i s) := by
  rw [Hyb_HybJ h P A q i hP hp16 hq hi hs
    (fun I W x r => chainHitAt h P I (hybV h I W (cell q i) s x) q i s r)
    (fun I W x r ⟨e, he, hb⟩ => chainHitAt_not_bad h P q i r e he hb), pre_adv_eq]
  refine prEvent_mono_of_support _ _ _ (fun z _ hz => ?_)
  obtain ⟨⟨_, _, _, h4, _⟩, hd⟩ := hz
  rw [h4, hd, hybV_self]

/-! ### Telescoping -/

theorem telescope_aux : ∀ (N : ℕ) (T a b : ℕ → ℝ≥0∞),
    (∀ s, s < N → T s ≤ a s + (T (s + 1) + b s)) → T N ≤ a N →
    T 0 ≤ ∑ s ∈ Finset.range (N + 1), a s + ∑ s ∈ Finset.range N, b s := by
  intro N
  induction N with
  | zero => intro T a b _ hl; simpa using hl
  | succ N ih =>
    intro T a b hstep hl
    have h1 := ih (fun s => T (s + 1)) (fun s => a (s + 1)) (fun s => b (s + 1))
      (fun s hs => hstep (s + 1) (by omega)) hl
    rw [Finset.sum_range_succ' a, Finset.sum_range_succ' b]
    calc T 0 ≤ a 0 + (T 1 + b 0) := hstep 0 (by omega)
      _ ≤ a 0 + ((∑ s ∈ Finset.range (N + 1), a (s + 1) + ∑ s ∈ Finset.range N, b (s + 1)) + b 0) := by gcongr
      _ = _ := by ring

theorem hybT_le (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (hq : q < 2 ^ P.h) (hi : i < P.ots.p) {s : ℕ}
    (hs : s + 1 ≤ P.ots.w - 1) :
    hybT h P A q i s ≤ SM_DT_PRE_Advantage (Bpre h P A q i s) +
      Pr{let z ← Hyb h P A (cell q i) s}[chainHit h P z.1 (hybV h z.1 z.2.1 (cell q i) s z.2.2.1) q i (s + 1) z.2.2.2] := by
  unfold hybT
  calc _ ≤ Pr{let z ← Hyb h P A (cell q i) s}[chainHitAt h P z.1 (hybV h z.1 z.2.1 (cell q i) s z.2.2.1) q i s z.2.2.2 ∨
        chainHit h P z.1 (hybV h z.1 z.2.1 (cell q i) s z.2.2.1) q i (s + 1) z.2.2.2] :=
        prEvent_mono_of_support _ _ _ (fun z _ hz => chainHit_split h P hz)
    _ ≤ _ := prEvent_or_le _ _ _
    _ ≤ _ := by gcongr; exact hyb_pre_step h P A q i hP hp16 hq hi hs

theorem hyb_telescope (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (hq : q < 2 ^ P.h) (hi : i < P.ots.p) :
    hybT h P A q i 0 ≤
      ∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P A q i α) +
      ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P A q i k) := by
  have hw := two_le_w P hP
  have e : P.ots.w - 1 = (P.ots.w - 2) + 1 := by omega
  rw [e]
  refine telescope_aux (P.ots.w - 2) (hybT h P A q i) (fun s => SM_DT_PRE_Advantage (Bpre h P A q i s))
    (fun s => SM_DT_UD_Advantage (Bud h P A q i s)) (fun s hs => ?_) ?_
  · exact (hybT_le h P A q i hP hp16 hq hi (by omega)).trans
      (add_le_add le_rfl (hyb_ud_step h P A q i hP hp16 hq hi (by omega)))
  · refine (hybT_le h P A q i hP hp16 hq hi (by omega)).trans ?_
    have : Pr{let z ← Hyb h P A (cell q i) (P.ots.w - 2)}[chainHit h P z.1 (hybV h z.1 z.2.1 (cell q i) (P.ots.w - 2) z.2.2.1)
        q i (P.ots.w - 2 + 1) z.2.2.2] = 0 :=
      prEvent_eq_zero_of_forall_not _ _ (fun z hz => chainHit_top h P z.1 _ q i z.2.2.2 (by rwa [← e] at hz))
    rw [this, add_zero]

theorem G1_hit_le (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (hq : q < 2 ^ P.h) (hi : i < P.ots.p) :
    Pr{let z ← G1 h P A}[chainHit h P z.1 (tabV h z.1 z.2.1) q i 0 z.2.2] ≤
      ∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P A q i α) +
      ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P A q i k) :=
  (G1_eq_hyb0 h P A q i).le.trans (hyb_telescope h P A q i hP hp16 hq hi)

end games2
end Wallet.PQ
