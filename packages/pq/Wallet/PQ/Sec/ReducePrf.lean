/-
  Wallet.PQ.Sec.ReducePrf — the PRF hop, once, on the union.
  `Bprf` is a PRF distinguisher for `seedPrf` that queries only the in-range cells (`inCells`, 2^h * p cells);
  the real experiment is `anyHit` in `G0`, the ideal experiment is `anyHit` in `G1`; `sel` selects the (unique) chain
  returned by the finder, so `chainPre_sum_le_G1` pays for the PRF once.
  IN-RANGE (`inCells`, 2^h*p cells; `hrun_congr`/`anyHit_congr` show the restriction is invisible).
  No 2^48-query fallback was needed. Deviation: `Bprf` ends with `liftComp (Gtab ..)` (= run, then `decide anyHit`).
-/
import Wallet.PQ.Sec.HybGames
import VCVio.CryptoFoundations.PRF
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg PRFScheme
open scoped ENNReal

namespace Wallet.PQ

/-! ### Merkle trees read only the leaves below them -/

section merkle
variable {Y : Type} (nh : ℕ → ℕ → Y → Y → Y)

theorem merkleRoot_congr (leaf leaf' : ℕ → Y) :
    ∀ (z t : ℕ), (∀ k, t * 2 ^ z ≤ k → k < (t + 1) * 2 ^ z → leaf k = leaf' k) →
      PerfectMerkleTree.merkleRoot leaf nh z t = PerfectMerkleTree.merkleRoot leaf' nh z t := by
  intro z
  induction z with
  | zero =>
    intro t hk
    simp only [PerfectMerkleTree.merkleRoot_zero]
    exact hk t (by simp) (by simp)
  | succ z ih =>
    intro t hk
    rw [PerfectMerkleTree.merkleRoot_succ, PerfectMerkleTree.merkleRoot_succ]
    have e : t * 2 ^ (z + 1) = (2 * t) * 2 ^ z := by ring
    have e1 : (t + 1) * 2 ^ (z + 1) = (2 * t + 1 + 1) * 2 ^ z := by ring
    have e2 : (2 * t + 1) * 2 ^ z = (2 * t) * 2 ^ z + 2 ^ z := by ring
    have e3 : (2 * t + 1 + 1) * 2 ^ z = (2 * t + 1) * 2 ^ z + 2 ^ z := by ring
    rw [ih (2 * t) (fun k h1 h2 => hk k (by omega) (by omega)),
      ih (2 * t + 1) (fun k h1 h2 => hk k (by omega) (by omega))]

theorem authPath_congr (leaf leaf' : ℕ → Y) (H : ℕ) (hl : ∀ k, k < 2 ^ H → leaf k = leaf' k) (idx : ℕ)
    (hidx : idx < 2 ^ H) :
    ∀ z, z ≤ H → PerfectMerkleTree.authPath leaf nh idx z = PerfectMerkleTree.authPath leaf' nh idx z := by
  intro z
  induction z with
  | zero =>
    intro _
    have e1 := PerfectMerkleTree.authPath_length leaf nh idx 0
    have e2 := PerfectMerkleTree.authPath_length leaf' nh idx 0
    rw [List.length_eq_zero_iff.1 e1, List.length_eq_zero_iff.1 e2]
  | succ z ih =>
    intro hz
    rw [PerfectMerkleTree.authPath_succ, PerfectMerkleTree.authPath_succ, ih (by omega)]
    congr 1
    congr 1
    refine merkleRoot_congr nh leaf leaf' z _ (fun k h1 h2 => hl k ?_)
    have hi : idx / 2 ^ z < 2 ^ (H - z) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      rw [Nat.sub_add_cancel (by omega)]
      simpa [mul_comm] using hidx
    have hH : 2 ^ (H - z) = 2 * 2 ^ (H - z - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hs : PerfectMerkleTree.sibling (idx / 2 ^ z) + 1 ≤ 2 ^ (H - z) := by
      unfold PerfectMerkleTree.sibling
      rw [hH] at hi ⊢
      generalize idx / 2 ^ z = x at hi ⊢
      generalize 2 ^ (H - z - 1) = M at hi ⊢
      split_ifs <;> omega
    calc k < (PerfectMerkleTree.sibling (idx / 2 ^ z) + 1) * 2 ^ z := h2
      _ ≤ 2 ^ (H - z) * 2 ^ z := Nat.mul_le_mul_right _ hs
      _ = 2 ^ H := by rw [← pow_add]; congr 1; omega
end merkle


/-! ### Definitions -/

section defs
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- RFC 8554 App. A as a PRF of the secret `SEED`; the domain carries the public `I`. -/
noncomputable def seedPrf (h : LmsHash n) : PRFScheme (Dig n) (Ident × Cell) (Dig n) where
  keygen := $ᵗ (Dig n)
  eval seed d := h.prf d.1 seed d.2.1.val d.2.2.val

/-- The `2^h * p` cells that the scheme reads (the in-range variant). -/
def inCells : List Cell :=
  ((List.range (2 ^ P.h)) ×ˢ (List.range P.ots.p)).map (fun qi => cell qi.1 qi.2)

theorem cell_mem_inCells {q i : ℕ} (hq : q < 2 ^ P.h) (hi : i < P.ots.p) : cell q i ∈ inCells P :=
  List.mem_map.2 ⟨(q, i), List.mem_product.2 ⟨List.mem_range.2 hq, List.mem_range.2 hi⟩, rfl⟩

/-- Query the listed cells (under identifier `I`) and assemble the answers into a table (zero elsewhere). -/
noncomputable def queryCells (I : Ident) :
    List Cell → OracleComp (PRFOracleSpec (Ident × Cell) (Dig n)) (Cell → Dig n)
  | [] => pure fun _ => Dig.zero n
  | c :: L => do
    let y ← functionQuery (I, c)
    let W ← queryCells I L
    pure (Function.update W c y)

theorem queryCells_det (I : Ident) (impl : QueryImpl (PRFOracleSpec (Ident × Cell) (Dig n)) ProbComp)
    (f : Ident × Cell → Dig n) (hf : ∀ d, simulateQ impl (functionQuery d) = pure (f d)) :
    ∀ L : List Cell, simulateQ impl (queryCells I L) =
      pure (fun c => if c ∈ L then f (I, c) else Dig.zero n)
  | [] => by simp [queryCells]
  | c :: L => by
    simp only [queryCells, simulateQ_bind, hf, pure_bind, queryCells_det I impl f hf L, simulateQ_pure]
    congr 1
    funext c'
    by_cases e : c' = c
    · subst e; simp
    · simp [e]

open scoped Classical in
/-- Some chain `(q, i)` of an in-range leaf is hit. -/
def anyHit (I : Ident) (V : HV n) (r : Run n P) : Prop :=
  ∃ q < 2 ^ P.h, ∃ i < P.ots.p, chainHit h P I V q i 0 r

open scoped Classical in
/-- One run of `A` against the table key `tabV W`, as the Boolean `anyHit`. -/
noncomputable def Gtab (A : UnforgeableAdversary (lmsAlg h P)) (I : Ident) (W : Cell → Dig n) : ProbComp Bool := do
  let r ← hrun h P A I (tabV h I W)
  pure (decide (anyHit h P I (tabV h I W) r))

/-- The PRF distinguisher (only the in-range cells are queried). -/
noncomputable def Bprf (A : UnforgeableAdversary (lmsAlg h P)) : OracleComp (PRFOracleSpec (Ident × Cell) (Dig n)) Bool := do
  let I ← OracleComp.liftComp ($ᵗ Ident : ProbComp Ident) (PRFOracleSpec (Ident × Cell) (Dig n))
  let W ← queryCells (n := n) I (inCells P)
  OracleComp.liftComp (Gtab h P A I W) (PRFOracleSpec (Ident × Cell) (Dig n))

end defs

/-! ### The scheme reads only in-range values -/

section congr
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

section
variable (I : Ident) {V V' : HV n} (hV : ∀ q < 2 ^ P.h, ∀ i < P.ots.p, ∀ j, V q i j = V' q i j)
include hV

theorem pubKeyV_congr {q : ℕ} (hq : q < 2 ^ P.h) : P.ots.pubKeyV h I V q = P.ots.pubKeyV h I V' q := by
  unfold LmotsParams.pubKeyV
  congr 1
  exact List.map_congr_left (fun i hi => hV q hq i (List.mem_range.1 hi) _)

theorem leafValV_congr {q : ℕ} (hq : q < 2 ^ P.h) : P.leafValV h I V q = P.leafValV h I V' q := by
  unfold LmsParams.leafValV
  rw [pubKeyV_congr h P I hV hq]

theorem pubV_congr : P.pubV h I V = P.pubV h I V' := by
  unfold LmsParams.pubV LmsParams.rootV
  rw [merkleRoot_congr (P.nodeFn h I) (P.leafValV h I V) (P.leafValV h I V') P.h 0
    (fun k _ h2 => leafValV_congr h P I hV (by simpa using h2))]

theorem signAtV_congr {q : ℕ} (hq : q < 2 ^ P.h) (C : Dig n) (m : List UInt8) :
    P.signAtV h I V q C m = P.signAtV h I V' q C m := by
  have hy : P.ots.signV h I V q C m = P.ots.signV h I V' q C m := by
    unfold LmotsParams.signV
    congr 1
    exact List.map_congr_left (fun i hi => hV q hq i (List.mem_range.1 hi) _)
  have hp : PerfectMerkleTree.authPath (P.leafValV h I V) (P.nodeFn h I) q P.h =
      PerfectMerkleTree.authPath (P.leafValV h I V') (P.nodeFn h I) q P.h :=
    authPath_congr (P.nodeFn h I) _ _ P.h (fun k hk => leafValV_congr h P I hV hk) q hq P.h le_rfl
  unfold LmsParams.signAtV
  rw [hy, hp]

theorem signImplV_congr : signImplV h P I V = signImplV h P I V' := by
  funext qm
  unfold signImplV
  congr 1
  funext C
  exact signAtV_congr h P I hV qm.1.isLt C qm.2

/-- `hrun` reads the value function only at in-range cells. -/
theorem hrun_congr (A : UnforgeableAdversary (lmsAlg h P)) : hrun h P A I V = hrun h P A I V' := by
  unfold hrun runV
  rw [signImplV_congr h P I hV, pubV_congr h P I hV]

theorem anyHit_congr (r : Run n P) : anyHit h P I V r ↔ anyHit h P I V' r := by
  unfold anyHit
  constructor <;> rintro ⟨q, hq, i, hi, hc⟩ <;> refine ⟨q, hq, i, hi, ?_⟩
  · exact (chainHit_congr h P (fun j _ => hV q hq i hi j) r).1 hc
  · exact (chainHit_congr h P (fun j _ => (hV q hq i hi j).symm) r).1 hc
end

theorem tabV_congr_in (I : Ident) {W W' : Cell → Dig n} (hW : ∀ c ∈ inCells P, W c = W' c) :
    ∀ q < 2 ^ P.h, ∀ i < P.ots.p, ∀ j, tabV h I W q i j = tabV h I W' q i j := by
  intro q hq i hi j
  unfold tabV
  rw [hW _ (cell_mem_inCells P hq hi)]

theorem Gtab_congr (A : UnforgeableAdversary (lmsAlg h P)) (I : Ident) {W W' : Cell → Dig n}
    (hW : ∀ c ∈ inCells P, W c = W' c) : Gtab h P A I W = Gtab h P A I W' := by
  have hV := tabV_congr_in h P I hW
  unfold Gtab
  rw [hrun_congr h P I hV A]
  congr 1
  funext r
  rw [decide_eq_decide.mpr (anyHit_congr h P I hV r)]

end congr


/-! ### The two experiments -/

section experiments
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

theorem prfCells_eval (I : Ident) (seed : Dig n) (c : Cell) :
    (seedPrf h).eval seed (I, c) = prfCells h I seed c := rfl

open scoped Classical in
theorem Gtab_prf (A : UnforgeableAdversary (lmsAlg h P)) (I : Ident) (seed : Dig n) :
    Gtab h P A I (prfCells h I seed) = (do
      let r ← (lmsAlg h P).runWithSigningOracle (P.pub h I seed) ⟨I, seed, 0, Dig.zero n⟩
        (A.main (P.pub h I seed))
      pure (decide (anyHit h P I (realV h I seed) r))) := by
  unfold Gtab hrun
  rw [tabV_prf, LmsParams.pubV_real, runV_real]

theorem real_Bprf (A : UnforgeableAdversary (lmsAlg h P)) (seed : Dig n) :
    simulateQ ((seedPrf h).prfRealQueryImpl seed) (Bprf h P A) = (do
      let I ← ($ᵗ Ident : ProbComp Ident)
      Gtab h P A I (prfCells h I seed)) := by
  unfold Bprf
  rw [simulateQ_bind, simulateQ_prfRealQueryImpl_liftComp]
  refine bind_congr fun I => ?_
  rw [simulateQ_bind, queryCells_det (n := n) I _ (fun d => (seedPrf h).eval seed d)
    (fun d => simulateQ_prfRealQueryImpl_functionQuery _ _ d), pure_bind,
    simulateQ_prfRealQueryImpl_liftComp]
  exact Gtab_congr h P A I (fun c hc => by simp [hc, prfCells_eval])

/-- **Real side**: the PRF experiment of `Bprf` is `anyHit` in the real game `G0`. -/
theorem prf_real_eq (A : UnforgeableAdversary (lmsAlg h P)) :
    𝒟[prfRealExperiment (seedPrf h) (Bprf h P A)] {true} =
      Pr{let z ← G0 h P A}[anyHit h P z.sk.I (realV h z.sk.I z.sk.seed) z.run] := by
  classical
  rw [prEvent_eq_evalDist_decide]
  refine congrArg (fun μ : MeasureTheory.Measure Bool => μ {true}) ?_
  have hX : prfRealExperiment (seedPrf h) (Bprf h P A) = (do
      let seed ← ($ᵗ Dig n : ProbComp (Dig n))
      let I ← ($ᵗ Ident : ProbComp Ident)
      Gtab h P A I (prfCells h I seed)) := by
    unfold prfRealExperiment
    exact bind_congr fun seed => real_Bprf h P A seed
  have hY : (do
      let z ← G0 h P A
      return decide (anyHit h P z.sk.I (realV h z.sk.I z.sk.seed) z.run)) = (do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let seed ← ($ᵗ Dig n : ProbComp (Dig n))
      Gtab h P A I (prfCells h I seed)) := by
    have hv : ∀ (pk : LmsPub n) (m : Msg' P) (σ : LmsSig n), (lmsAlg h P).verify pk m σ =
        pure (decide (σ.q = m.1.val) && P.verify h pk m.2 σ) := fun _ m _ => lmsAlg_verify_eq h P _ m.1 m.2 _
    simp only [G0, lmsAlg_keygen_eq, hv, bind_assoc, pure_bind, Gtab_prf]
  rw [hX, hY]
  exact OracleComp.evalDist_bind_bind_swap _ _ _



/-- Restricting a uniform table along an injection leaves every continuation's law unchanged. -/
theorem evalDist_bind_comp_injective {α β R : Type} [Finite α] [Finite β] [Finite R] [Nonempty R]
    [MeasurableSpace R] [MeasurableSingletonClass R] [DiscreteMeasurableSpace R]
    [SampleableType R] [SampleableType (α → R)] [SampleableType (β → R)]
    (e : α → β) (he : Function.Injective e) (F : (α → R) → ProbComp Bool) :
    𝒟[($ᵗ (β → R) : ProbComp (β → R)) >>= fun g => F (g ∘ e)] =
      𝒟[($ᵗ (α → R) : ProbComp (α → R)) >>= F] := by
  have hm := evalDist_map_table_comp_injective ($ᵗ (α → R) : ProbComp (α → R)) ($ᵗ (β → R) : ProbComp (β → R))
    SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample he
  have e1 : (($ᵗ (β → R) : ProbComp (β → R)) >>= fun g => F (g ∘ e)) =
      ((fun g => g ∘ e) <$> ($ᵗ (β → R) : ProbComp (β → R))) >>= F := by
    simp
  rw [e1, evalDist_bind_of_discrete, evalDist_bind_of_discrete, hm]

theorem simulateQ_unifFwd_liftComp {β : Type} (g : (Ident × Cell) → Dig n) (ob : ProbComp β) :
    simulateQ (unifFwdAnswerImpl (spec := ((Ident × Cell) →ₒ Dig n)) (QueryImpl.ofFn g))
      (OracleComp.liftComp ob (PRFOracleSpec (Ident × Cell) (Dig n))) = ob := by
  simp [unifFwdAnswerImpl, QueryImpl.simulateQ_add_liftM_left]

theorem simulateQ_unifFwd_functionQuery (g : (Ident × Cell) → Dig n) (d : Ident × Cell) :
    simulateQ (unifFwdAnswerImpl (spec := ((Ident × Cell) →ₒ Dig n)) (QueryImpl.ofFn g))
      (functionQuery d) = pure (g d) := by
  simp [functionQuery, unifFwdAnswerImpl]
  rfl

theorem ideal_Bprf (A : UnforgeableAdversary (lmsAlg h P)) (g : (Ident × Cell) → Dig n) :
    simulateQ (unifFwdAnswerImpl (spec := ((Ident × Cell) →ₒ Dig n)) (QueryImpl.ofFn g)) (Bprf h P A) = (do
      let I ← ($ᵗ Ident : ProbComp Ident)
      Gtab h P A I (fun c => g (I, c))) := by
  unfold Bprf
  rw [simulateQ_bind, simulateQ_unifFwd_liftComp]
  refine bind_congr fun I => ?_
  rw [simulateQ_bind, queryCells_det (n := n) I _ (fun d => g d) (simulateQ_unifFwd_functionQuery g),
    pure_bind, simulateQ_unifFwd_liftComp]
  exact Gtab_congr h P A I (fun c hc => by simp [hc])

/-- **Ideal side**: the PRF experiment of `Bprf` against the lazy random oracle is `anyHit` in the table game `G1`. -/
theorem prf_ideal_eq (A : UnforgeableAdversary (lmsAlg h P)) :
    𝒟[prfIdealExperiment (Bprf h P A)] {true} =
      Pr{let z ← G1 h P A}[anyHit h P z.1 (tabV h z.1 z.2.1) z.2.2] := by
  classical
  rw [prEvent_eq_evalDist_decide]
  refine congrArg (fun μ : MeasureTheory.Measure Bool => μ {true}) ?_
  have h1 : 𝒟[prfIdealExperiment (Bprf h P A)] =
      𝒟[($ᵗ ((Ident × Cell) → Dig n) : ProbComp _) >>= fun g => (do
        let I ← ($ᵗ Ident : ProbComp Ident)
        Gtab h P A I (fun c => g (I, c)))] := by
    have := evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := ((Ident × Cell) →ₒ Dig n))
      (Bprf h P A) ∅
    unfold prfIdealExperiment prfIdealQueryImpl
    rw [this]
    simp only [completeTable_empty, ideal_Bprf]
  rw [h1]
  rw [OracleComp.evalDist_bind_bind_swap]
  have h2 : (do
      let z ← G1 h P A
      return decide (anyHit h P z.1 (tabV h z.1 z.2.1) z.2.2)) = (do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let W ← ($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n))
      Gtab h P A I W) := by
    simp [G1, Gtab, bind_assoc]
  rw [h2]
  refine evalDist_bind_congr_of_support _ _ _ fun I _ => ?_
  letI : MeasurableSpace (Dig n) := ⊤
  exact evalDist_bind_comp_injective (R := Dig n) (fun c : Cell => (I, c))
    (fun a b hab => (Prod.mk.inj hab).2) (Gtab h P A I)

end experiments


/-! ### The disjoint selector and the union bound -/

section select
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

open scoped Classical in
/-- The unique chain returned by the finder, when it is a `chainPre` at an in-range cell. -/
noncomputable def sel (z : G0Out n P) : Option (Fin (2 ^ P.h) × Fin P.ots.p) :=
  match fw h P z with
  | some (LmsWitness.chainPre q i _ _) =>
      if hq : q < 2 ^ P.h then
        if hi : i < P.ots.p then some (⟨q, hq⟩, ⟨i, hi⟩) else none
      else none
  | _ => none

theorem sel_eq_some_iff (z : G0Out n P) (q : Fin (2 ^ P.h)) (i : Fin P.ots.p) :
    sel h P z = some (q, i) ↔ isChainPre h P q.val i.val z := by
  unfold sel isChainPre
  rcases hf : fw h P z with _ | w
  · simp
  · cases w with
    | chainPre q' i' j u =>
      constructor
      · intro hs
        by_cases hq : q' < 2 ^ P.h
        · by_cases hi : i' < P.ots.p
          · simp only [hq, hi, dite_true, Option.some.injEq, Prod.mk.injEq] at hs
            exact ⟨congrArg Fin.val hs.1, congrArg Fin.val hs.2⟩
          · simp [hq, hi] at hs
        · simp [hq] at hs
      · rintro ⟨e1, e2⟩
        subst e1
        subst e2
        simp [q.isLt, i.isLt]
    | _ => simp

theorem sum_chainPreAdv_eq (A : UnforgeableAdversary (lmsAlg h P)) :
    ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i =
      Pr{let z ← G0 h P A}[(sel h P z).isSome] := by
  rw [prEvent_isSome_eq_sum]
  have hk : ∀ k : Fin (2 ^ P.h) × Fin P.ots.p,
      Pr{let z ← G0 h P A}[sel h P z = some k] = chainPreAdv h P A k.1.val k.2.val :=
    fun k => prEvent_congr _ _ _ (fun z => sel_eq_some_iff h P z k.1 k.2)
  simp only [hk]
  simp only [Fintype.sum_prod_type, ← Finset.sum_range]
  exact (Finset.sum_range (fun q => ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i))

/-- **PRF hop, once, on the union.** -/
theorem chainPre_sum_le_G1 (A : UnforgeableAdversary (lmsAlg h P)) :
    ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i ≤
      prfAdvantage (seedPrf h) (Bprf h P A) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        Pr{let z ← G1 h P A}[chainHit h P z.1 (tabV h z.1 z.2.1) q i 0 z.2.2] := by
  rw [sum_chainPreAdv_eq]
  have h1 : Pr{let z ← G0 h P A}[(sel h P z).isSome] ≤
      Pr{let z ← G0 h P A}[anyHit h P z.sk.I (realV h z.sk.I z.sk.seed) z.run] := by
    refine prEvent_mono _ _ _ (fun z hz => ?_)
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hz
    have hc := (sel_eq_some_iff h P z k.1 k.2).1 hk
    unfold isChainPre at hc
    rcases hf : fw h P z with _ | w
    · simp [hf] at hc
    · cases w with
      | chainPre q' i' j u =>
        rw [hf] at hc
        obtain ⟨e1, e2⟩ := hc
        subst e1
        subst e2
        exact ⟨_, k.1.isLt, _, k.2.isLt, fw_chainPre_hit h P z hf⟩
      | _ => simp [hf] at hc
  have h2 : Pr{let z ← G0 h P A}[anyHit h P z.sk.I (realV h z.sk.I z.sk.seed) z.run] ≤
      Pr{let z ← G1 h P A}[anyHit h P z.1 (tabV h z.1 z.2.1) z.2.2] +
        prfAdvantage (seedPrf h) (Bprf h P A) := by
    rw [← prf_real_eq, ← prf_ideal_eq]
    exact MeasureTheory.Measure.apply_true_le_add_boolDist _ _
  have h3 : Pr{let z ← G1 h P A}[anyHit h P z.1 (tabV h z.1 z.2.1) z.2.2] ≤
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        Pr{let z ← G1 h P A}[chainHit h P z.1 (tabV h z.1 z.2.1) q i 0 z.2.2] := by
    refine (prEvent_mono _ _ (fun z => ∃ q ∈ Finset.range (2 ^ P.h), ∃ i ∈ Finset.range P.ots.p,
      chainHit h P z.1 (tabV h z.1 z.2.1) q i 0 z.2.2) ?_).trans ?_
    · rintro z ⟨q, hq, i, hi, hc⟩
      exact ⟨q, Finset.mem_range.2 hq, i, Finset.mem_range.2 hi, hc⟩
    · refine (prEvent_exists_finset_le _ _
        (fun (q : ℕ) (z : Ident × (Cell → Dig n) × Run n P) => ∃ i ∈ Finset.range P.ots.p, chainHit h P z.1 (tabV h z.1 z.2.1) q i 0 z.2.2)).trans ?_
      exact Finset.sum_le_sum fun q _ => prEvent_exists_finset_le _ _ _
  calc _ ≤ _ := h1.trans h2
    _ ≤ _ := by rw [add_comm]; exact add_le_add le_rfl h3

end select

end Wallet.PQ
