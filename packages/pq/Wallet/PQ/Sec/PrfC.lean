/-
  Wallet.PQ.Sec.PrfC — deterministic LM-OTS randomiser
  `C := seedPrf (I, (q, 0xFFFD))` and a black-box wrapper around `lms_euf_cma`.
-/
import Wallet.PQ.Sec.Euf
import Wallet.PQ.Sec.Corollaries3
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash PRFScheme
open scoped ENNReal

namespace Wallet.PQ

/-- The PRF tag of the randomiser cell `(q, 0xFFFD)` (RFC 8554 Test Case 2 evidence). -/
def cTag : ℕ := 0xFFFD

namespace LmsHash
variable {n : ℕ} (h : LmsHash n)

/-- The deterministic LM-OTS randomiser: `C_q = H(I ‖ u32(q) ‖ u16(0xFFFD) ‖ u8(0xff) ‖ SEED)`. -/
def prfC (I : Ident) (seed : Dig n) (q : ℕ) : Dig n := h.prf I seed q cTag

theorem prfC_bytes (I : Ident) (seed : Dig n) (q : ℕ) :
    h.prfC I seed q = h.hd (I.toList ++ u32str q ++ [0xFF, 0xFD] ++ [0xFF] ++ seed.toList) := rfl

theorem prfC_eq_prfCells (I : Ident) (seed : Dig n) (q : ℕ) :
    h.prfC I seed q = prfCells h I seed (cell q cTag) := by
  unfold prfC prfCells
  rw [prf_mod h I seed q cTag]
  rfl
end LmsHash

section tags
variable {n : ℕ} (P : LmsParams n)

theorem cTag_lt : cTag < 2 ^ 16 := by unfold cTag; norm_num

/-- An in-range key cell is never a randomiser cell. -/
theorem cTag_cell_ne (hpC : P.ots.p ≤ cTag) {q q' i : ℕ} (hi : i < P.ots.p) :
    cell q i ≠ cell q' cTag := by
  intro e
  have e2 := congrArg (fun c : Cell => c.2.val) e
  simp only [cell] at e2
  have := cTag_lt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt this] at e2
  omega

theorem cTag_cell_inj (hP : P.Valid) {q q' : ℕ} (hq : q < 2 ^ P.h) (hq' : q' < 2 ^ P.h) :
    cell q cTag = cell q' cTag ↔ q = q' := by
  have h25 : 2 ^ P.h ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) hP.2
  have h32 : (2 : ℕ) ^ 25 < 2 ^ 32 := by norm_num
  constructor
  · intro e
    have e1 := congrArg (fun c : Cell => c.1.val) e
    simp only [cell] at e1
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e1
  · rintro rfl; rfl

/-- The two HSS child-derivation tags `0xFFFE`, `0xFFFF` are distinct from every in-range key cell and from the
randomiser cells (any leaves), and from `cTag`. -/
theorem reserved_tag_cell_ne (hpC : P.ots.p ≤ cTag) {t : ℕ} (ht : t = 0xFFFE ∨ t = 0xFFFF) (q q' : ℕ) :
    (∀ i, i < P.ots.p → cell q i ≠ cell q' t) ∧ cell q cTag ≠ cell q' t := by
  have hc : cTag = 0xFFFD := rfl
  have h1 : t % 2 ^ 16 = t := Nat.mod_eq_of_lt (by omega)
  have key : ∀ i, i < 0xFFFE → cell q i ≠ cell q' t := by
    intro i hi e
    have e2 := congrArg (fun c : Cell => c.2.val) e
    simp only [cell] at e2
    rw [Nat.mod_eq_of_lt (by omega), h1] at e2
    omega
  exact ⟨fun i hi => key i (by omega), key cTag (by omega)⟩

theorem reserved_tag_ne_cTag : (0xFFFE : ℕ) ≠ cTag ∧ (0xFFFF : ℕ) ≠ cTag ∧ (0xFFFE : ℕ) ≠ 0xFFFF := by
  unfold cTag; omega

theorem cTag_ne_domain : cTag ≠ D_PBLC ∧ cTag ≠ D_MESG ∧ cTag ≠ D_LEAF ∧ cTag ≠ D_INTR := by
  unfold cTag D_PBLC D_MESG D_LEAF D_INTR; omega

/-- Bytes 20-21 of the randomiser input differ from those of every key tweak `i < 0xFFFD`. -/
theorem u16str_cTag_ne {i : ℕ} (hi : i < cTag) : u16str i ≠ u16str cTag := by
  intro e
  have e' := congrArg (List.map UInt8.toNat) e
  unfold u16str at e'
  simp at e'
  unfold cTag at hi e'
  omega

end tags

/-! ### The algorithms -/

section alg
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- `lmsAlg` with the randomiser drawn by an arbitrary oracle of `(I, SEED, q)`. -/
noncomputable def lmsAlgR (rnd : Ident → Dig n → ℕ → ProbComp (Dig n)) :
    SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n) where
  keygen := (lmsAlg h P).keygen
  sign _pk sk qm := do
    let C ← rnd sk.I sk.seed qm.1.val
    pure (P.signAt h sk qm.1.val C qm.2)
  verify := (lmsAlg h P).verify

/-- The deterministic-randomiser scheme: `C := h.prfC I SEED q`. -/
noncomputable def lmsAlgDet : SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n) :=
  lmsAlgR h P (fun I s q => pure (h.prfC I s q))

/-- Bridge: `lmsAlg` is `lmsAlgR` with a uniform randomiser (by `rfl`). -/
theorem lmsAlg_eq_R : lmsAlg h P = lmsAlgR h P (fun _ _ _ => $ᵗ Dig n) := rfl

theorem lmsAlgDet_eq_R : lmsAlgDet h P = lmsAlgR h P (fun I s q => pure (h.prfC I s q)) := rfl

theorem lmsAlgDet_keygen_eq : (lmsAlgDet h P).keygen = (lmsAlg h P).keygen := rfl

theorem lmsAlgDet_verify_eq : (lmsAlgDet h P).verify = (lmsAlg h P).verify := rfl

theorem lmsAlgDet_sign_eq (pk : LmsPub n) (sk : LmsSec n) (q : Leaf P) (m : List UInt8) :
    (lmsAlgDet h P).sign pk sk (q, m) = pure (P.signAt h sk q.val (h.prfC sk.I sk.seed q.val) m) := by
  simp [lmsAlgDet, lmsAlgR]

theorem lmsAlgDet_perfectlyComplete : (lmsAlgDet h P).PerfectlyComplete ProbCompRuntime.probComp := by
  rintro ⟨q, m⟩
  have key : ∀ (I : Ident) (seed : Dig n),
      (decide ((P.signAt h (⟨I, seed, 0, Dig.zero n⟩ : LmsSec n) q.val (h.prfC I seed q.val) m).q = q.val) &&
        P.verify h (P.pub h I seed) m
          (P.signAt h (⟨I, seed, 0, Dig.zero n⟩ : LmsSec n) q.val (h.prfC I seed q.val) m)) = true := by
    intro I seed
    rw [P.verify_signAt h I seed _ rfl rfl q.val q.isLt (h.prfC I seed q.val) m]
    simp [LmsParams.signAt]
  have e : (do
      let (pk, sk) ← (lmsAlgDet h P).keygen
      let sig ← (lmsAlgDet h P).sign pk sk (q, m)
      (lmsAlgDet h P).verify pk (q, m) sig) =
      (do
        let _ ← ($ᵗ Ident : ProbComp Ident)
        let _ ← ($ᵗ Dig n : ProbComp (Dig n))
        pure true) := by
    simp [lmsAlgDet, lmsAlgR, lmsAlg, key]
  rw [e]
  simp

/-- The same adversary against the uniform-randomiser scheme (`UnforgeableAdversary` stores no scheme data). -/
def toRand (A : UnforgeableAdversary (lmsAlgDet h P)) : UnforgeableAdversary (lmsAlg h P) := ⟨A.main⟩

/-- The same adversary against the deterministic-randomiser scheme. -/
def toDet (A : UnforgeableAdversary (lmsAlg h P)) : UnforgeableAdversary (lmsAlgDet h P) := ⟨A.main⟩

theorem toRand_toDet (A : UnforgeableAdversary (lmsAlg h P)) : toRand h P (toDet h P A) = A := rfl

end alg

/-! ### A generic query-list distinguisher (`Bprf` for an arbitrary cell list and test game) -/

section BL
variable {n : ℕ} (h : LmsHash n)

/-- Query the cells `L`, assemble the table, run the test game `G`. `Bprf h P A = BL (inCells P) (Gtab h P A)`. -/
noncomputable def BL (L : List Cell) (G : Ident → (Cell → Dig n) → ProbComp Bool) :
    OracleComp (PRFOracleSpec (Ident × Cell) (Dig n)) Bool := do
  let I ← OracleComp.liftComp ($ᵗ Ident : ProbComp Ident) (PRFOracleSpec (Ident × Cell) (Dig n))
  let W ← queryCells (n := n) I L
  OracleComp.liftComp (G I W) (PRFOracleSpec (Ident × Cell) (Dig n))

theorem Bprf_eq_BL (P : LmsParams n) (A : UnforgeableAdversary (lmsAlg h P)) :
    Bprf h P A = BL (inCells P) (Gtab h P A) := rfl

variable (L : List Cell) (G : Ident → (Cell → Dig n) → ProbComp Bool)
  (hG : ∀ I (W W' : Cell → Dig n), (∀ c ∈ L, W c = W' c) → G I W = G I W')
include hG

theorem real_BL (seed : Dig n) :
    simulateQ ((seedPrf h).prfRealQueryImpl seed) (BL L G) = (do
      let I ← ($ᵗ Ident : ProbComp Ident)
      G I (prfCells h I seed)) := by
  unfold BL
  rw [simulateQ_bind, simulateQ_prfRealQueryImpl_liftComp]
  refine bind_congr fun I => ?_
  rw [simulateQ_bind, queryCells_det (n := n) I _ (fun d => (seedPrf h).eval seed d)
    (fun d => simulateQ_prfRealQueryImpl_functionQuery _ _ d), pure_bind,
    simulateQ_prfRealQueryImpl_liftComp]
  exact hG _ _ _ (fun c hc => by simp [hc, prfCells_eval])

theorem ideal_BL (g : (Ident × Cell) → Dig n) :
    simulateQ (unifFwdAnswerImpl (spec := ((Ident × Cell) →ₒ Dig n)) (QueryImpl.ofFn g)) (BL L G) = (do
      let I ← ($ᵗ Ident : ProbComp Ident)
      G I (fun c => g (I, c))) := by
  unfold BL
  rw [simulateQ_bind, simulateQ_unifFwd_liftComp]
  refine bind_congr fun I => ?_
  rw [simulateQ_bind, queryCells_det (n := n) I _ (fun d => g d) (simulateQ_unifFwd_functionQuery g),
    pure_bind, simulateQ_unifFwd_liftComp]
  exact hG _ _ _ (fun c hc => by simp [hc])

theorem BL_real_exp :
    prfRealExperiment (seedPrf h) (BL L G) = (do
      let seed ← ($ᵗ Dig n : ProbComp (Dig n))
      let I ← ($ᵗ Ident : ProbComp Ident)
      G I (prfCells h I seed)) := by
  unfold prfRealExperiment
  exact bind_congr fun seed => real_BL h L G hG seed

theorem BL_ideal_exp :
    𝒟[prfIdealExperiment (BL L G)] = 𝒟[(do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let W ← ($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n))
      G I W)] := by
  classical
  have h1 : 𝒟[prfIdealExperiment (BL L G)] =
      𝒟[($ᵗ ((Ident × Cell) → Dig n) : ProbComp _) >>= fun g => (do
        let I ← ($ᵗ Ident : ProbComp Ident)
        G I (fun c => g (I, c)))] := by
    have := evalDist_simulateQ_romImpl_run'_eq_completeTable (spec := ((Ident × Cell) →ₒ Dig n))
      (BL L G) ∅
    unfold prfIdealExperiment prfIdealQueryImpl
    rw [this]
    simp only [completeTable_empty, ideal_BL L G hG]
  rw [h1, OracleComp.evalDist_bind_bind_swap]
  refine evalDist_bind_congr_of_support _ _ _ fun I _ => ?_
  letI : MeasurableSpace (Dig n) := ⊤
  exact evalDist_bind_comp_injective (R := Dig n) (fun c : Cell => (I, c))
    (fun a b hab => (Prod.mk.inj hab).2) (G I)

/-- The PRF advantage of `BL` is the Boolean distance between the table game at the PRF table and at a uniform table. -/
theorem BL_adv :
    prfAdvantage (seedPrf h) (BL L G) =
      (𝒟[(do
        let I ← ($ᵗ Ident : ProbComp Ident)
        let seed ← ($ᵗ Dig n : ProbComp (Dig n))
        G I (prfCells h I seed))]).boolDist
      (𝒟[(do
        let I ← ($ᵗ Ident : ProbComp Ident)
        let W ← ($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n))
        G I W)]) := by
  unfold prfAdvantage
  rw [BL_real_exp h L G hG, BL_ideal_exp L G hG, OracleComp.evalDist_bind_bind_swap]

end BL

/-! ### The deterministic-randomiser run and the games -/

section games
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- The adversary's program type (what an `UnforgeableAdversary` of either scheme stores). -/
abbrev AdvMain (P : LmsParams n) :=
  LmsPub n → OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) (Msg' P × LmsSig n)

/-- The signing oracle of the value function `V` with randomiser function `Cf` (deterministic). -/
noncomputable def signImplDetV (I : Ident) (V : HV n) (Cf : ℕ → Dig n) :
    QueryImpl (Msg' P →ₒ LmsSig n) ProbComp :=
  fun qm => pure (P.signAtV h I V qm.1.val (Cf qm.1.val) qm.2)

noncomputable def runDetV (I : Ident) (V : HV n) (Cf : ℕ → Dig n) {α : Type}
    (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    ProbComp (α × QueryLog (Msg' P →ₒ LmsSig n)) :=
  (simulateQ (unifSpec.passthrough + QueryImpl.withLogging (signImplDetV h P I V Cf)) oa).run

open scoped Classical in
/-- The EUF win bit of a run against the value function `V` (public key `pubV V`). -/
noncomputable def winBit (I : Ident) (V : HV n) (r : Run n P) : Bool :=
  winGen r.2 r.1.1 (decide (r.1.2.q = r.1.1.1.val) && P.verify h (P.pubV h I V) r.1.1.2 r.1.2)

/-- Uniform-randomiser game on the table `W`: the win bit. -/
noncomputable def GR (main : AdvMain P) (I : Ident) (W : Cell → Dig n) : ProbComp Bool := do
  let r ← runV h P I (tabV h I W) (main (P.pubV h I (tabV h I W)))
  pure (winBit h P I (tabV h I W) r)

/-- Deterministic-randomiser game on the table `W`: `C_q := W (q, cTag)`; the win bit. -/
noncomputable def GD (main : AdvMain P) (I : Ident) (W : Cell → Dig n) : ProbComp Bool := do
  let r ← runDetV h P I (tabV h I W) (fun q => W (cell q cTag)) (main (P.pubV h I (tabV h I W)))
  pure (winBit h P I (tabV h I W) r)

/-- The `2^h` randomiser cells. -/
def cCells : List Cell := (List.range (2 ^ P.h)).map (fun q => cell q cTag)

theorem cell_mem_cCells {q : ℕ} (hq : q < 2 ^ P.h) : cell q cTag ∈ cCells P :=
  List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩

/-- `prfAdvantage` target of the deterministic game (`2^h·p + 2^h` queries). -/
noncomputable def BprfDet (A : UnforgeableAdversary (lmsAlgDet h P)) :
    OracleComp (PRFOracleSpec (Ident × Cell) (Dig n)) Bool :=
  BL (inCells P ++ cCells P) (GD h P A.main)

/-- `prfAdvantage` target of the uniform-randomiser win game (`2^h·p` queries). -/
noncomputable def BprfWin (A : UnforgeableAdversary (lmsAlg h P)) :
    OracleComp (PRFOracleSpec (Ident × Cell) (Dig n)) Bool :=
  BL (inCells P) (GR h P A.main)

theorem runDetV_real (I : Ident) (seed : Dig n) {α : Type}
    (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    runDetV h P I (realV h I seed) (fun q => h.prfC I seed q) oa =
      (lmsAlgDet h P).runWithSigningOracle (P.pub h I seed) ⟨I, seed, 0, Dig.zero n⟩ oa := by
  rw [runWithSigningOracle_def, runDetV]
  have : signImplDetV h P I (realV h I seed) (fun q => h.prfC I seed q) =
      (lmsAlgDet h P).sign (P.pub h I seed) ⟨I, seed, 0, Dig.zero n⟩ := by
    funext qm
    rcases qm with ⟨q, m⟩
    rw [lmsAlgDet_sign_eq]
    rfl
  rw [signingOracle, this]

theorem euf_rand_eq (A : UnforgeableAdversary (lmsAlg h P)) :
    unforgeableExperiment A = (do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let seed ← ($ᵗ Dig n : ProbComp (Dig n))
      GR h P A.main I (prfCells h I seed)) := by
  have hv : ∀ (pk : LmsPub n) (m : Msg' P) (σ : LmsSig n), (lmsAlg h P).verify pk m σ =
      pure (decide (σ.q = m.1.val) && P.verify h pk m.2 σ) := fun _ m _ => lmsAlg_verify_eq h P _ m.1 m.2 _
  simp only [unforgeableExperiment, lmsAlg_keygen_eq, hv, bind_assoc, pure_bind, GR, tabV_prf,
    LmsParams.pubV_real, runV_real, winBit]
  rfl

theorem euf_det_eq (A : UnforgeableAdversary (lmsAlgDet h P)) :
    unforgeableExperiment A = (do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let seed ← ($ᵗ Dig n : ProbComp (Dig n))
      GD h P A.main I (prfCells h I seed)) := by
  have hv : ∀ (pk : LmsPub n) (m : Msg' P) (σ : LmsSig n), (lmsAlgDet h P).verify pk m σ =
      pure (decide (σ.q = m.1.val) && P.verify h pk m.2 σ) := fun _ m _ => lmsAlg_verify_eq h P _ m.1 m.2 _
  have hc : ∀ I seed, (fun q => prfCells h I seed (cell q cTag)) = fun q => h.prfC I seed q := by
    intro I seed; funext q; exact (LmsHash.prfC_eq_prfCells h I seed q).symm
  simp only [unforgeableExperiment, lmsAlgDet_keygen_eq, lmsAlg_keygen_eq, hv, bind_assoc, pure_bind, GD, tabV_prf,
    LmsParams.pubV_real, hc, runDetV_real, winBit]
  rfl

end games

/-! ### Congruence: the games read only `inCells` (and `cCells` for the deterministic one) -/

section congr2
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

theorem signImplDetV_congr (I : Ident) {V V' : HV n} {Cf Cf' : ℕ → Dig n}
    (hV : ∀ q < 2 ^ P.h, ∀ i < P.ots.p, ∀ j, V q i j = V' q i j) (hC : ∀ q < 2 ^ P.h, Cf q = Cf' q) :
    signImplDetV h P I V Cf = signImplDetV h P I V' Cf' := by
  funext qm
  unfold signImplDetV
  rw [signAtV_congr h P I hV qm.1.isLt, hC _ qm.1.isLt]

theorem runDetV_congr (I : Ident) {V V' : HV n} {Cf Cf' : ℕ → Dig n}
    (hV : ∀ q < 2 ^ P.h, ∀ i < P.ots.p, ∀ j, V q i j = V' q i j) (hC : ∀ q < 2 ^ P.h, Cf q = Cf' q)
    {α : Type} (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    runDetV h P I V Cf oa = runDetV h P I V' Cf' oa := by
  unfold runDetV
  rw [signImplDetV_congr h P I hV hC]

theorem winBit_congr (I : Ident) {V V' : HV n}
    (hV : ∀ q < 2 ^ P.h, ∀ i < P.ots.p, ∀ j, V q i j = V' q i j) (r : Run n P) :
    winBit h P I V r = winBit h P I V' r := by
  unfold winBit
  rw [pubV_congr h P I hV]

theorem GR_congr (main : AdvMain P) (I : Ident) {W W' : Cell → Dig n} (hW : ∀ c ∈ inCells P, W c = W' c) :
    GR h P main I W = GR h P main I W' := by
  have hV := tabV_congr_in h P I hW
  unfold GR
  have e := hrun_congr h P I hV (⟨main⟩ : UnforgeableAdversary (lmsAlg h P))
  unfold hrun at e
  rw [e]
  refine bind_congr fun r => ?_
  rw [winBit_congr h P I hV]

theorem GD_congr (main : AdvMain P) (I : Ident) {W W' : Cell → Dig n}
    (hW : ∀ c ∈ inCells P ++ cCells P, W c = W' c) :
    GD h P main I W = GD h P main I W' := by
  have hI : ∀ c ∈ inCells P, W c = W' c := fun c hc => hW c (List.mem_append_left _ hc)
  have hV := tabV_congr_in h P I hI
  have hC : ∀ q < 2 ^ P.h, W (cell q cTag) = W' (cell q cTag) :=
    fun q hq => hW _ (List.mem_append_right _ (cell_mem_cCells P hq))
  unfold GD
  rw [runDetV_congr h P I hV hC, pubV_congr h P I hV]
  refine bind_congr fun r => ?_
  rw [winBit_congr h P I hV]

end congr2

/-! ### Step lemmas for the two runs, and the induction -/

section steps
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n) (I : Ident) (V : HV n)


theorem runDetV_inl (Cf : ℕ → Dig n) {α : Type} (t : ℕ)
    (k : (unifSpec + (Msg' P →ₒ LmsSig n)).Range (Sum.inl t) → OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    runDetV h P I V Cf (OracleSpec.query (spec := unifSpec + (Msg' P →ₒ LmsSig n)) (Sum.inl t) >>= k) =
      (do let a ← (liftM (OracleSpec.query (spec := unifSpec) t) : ProbComp (unifSpec.Range t)); runDetV h P I V Cf (k a)) := by
  simp [runDetV, QueryImpl.passthrough_add]

theorem runDetV_inr (Cf : ℕ → Dig n) {α : Type} (qm : Msg' P)
    (k : LmsSig n → OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    runDetV h P I V Cf (OracleSpec.query (spec := unifSpec + (Msg' P →ₒ LmsSig n)) (Sum.inr qm) >>= k) =
      (fun a => (a.1, ⟨qm, P.signAtV h I V qm.1.val (Cf qm.1.val) qm.2⟩ :: a.2)) <$>
        runDetV h P I V Cf (k (P.signAtV h I V qm.1.val (Cf qm.1.val) qm.2)) := by
  simp [runDetV, QueryImpl.passthrough_add, signImplDetV]

theorem runV_inl {α : Type} (t : ℕ)
    (k : (unifSpec + (Msg' P →ₒ LmsSig n)).Range (Sum.inl t) → OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    runV h P I V (OracleSpec.query (spec := unifSpec + (Msg' P →ₒ LmsSig n)) (Sum.inl t) >>= k) =
      (do let a ← (liftM (OracleSpec.query (spec := unifSpec) t) : ProbComp (unifSpec.Range t)); runV h P I V (k a)) := by
  simp [runV, QueryImpl.passthrough_add]

theorem runV_inr {α : Type} (qm : Msg' P)
    (k : LmsSig n → OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    runV h P I V (OracleSpec.query (spec := unifSpec + (Msg' P →ₒ LmsSig n)) (Sum.inr qm) >>= k) =
      (do
        let C ← ($ᵗ Dig n : ProbComp (Dig n))
        (fun a => (a.1, ⟨qm, P.signAtV h I V qm.1.val C qm.2⟩ :: a.2)) <$>
          runV h P I V (k (P.signAtV h I V qm.1.val C qm.2))) := by
  simp [runV, QueryImpl.passthrough_add, signImplV]

theorem runDetV_congr_fresh {α : Type}
    (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    ∀ (l : List (Leaf P)), IsQueryBound oa l (leafFresh P) (leafCons P) →
    ∀ Cf Cf' : ℕ → Dig n, (∀ q : Leaf P, q ∉ l → Cf q.val = Cf' q.val) →
      runDetV h P I V Cf oa = runDetV h P I V Cf' oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro l _ Cf Cf' _; simp [runDetV]
  | query_bind t k ih =>
    intro l hb Cf Cf' hC
    rw [isQueryBound_query_bind_iff] at hb
    rcases t with t | qm
    · rw [runDetV_inl, runDetV_inl]
      exact bind_congr fun a => ih a l (hb.2 a) Cf Cf' hC
    · rw [runDetV_inr, runDetV_inr]
      have hq : Cf qm.1.val = Cf' qm.1.val := hC qm.1 hb.1
      rw [hq]
      congr 1
      exact ih _ (qm.1 :: l) (hb.2 _) Cf Cf' (fun q hq' => hC q (fun hm => hq' (List.mem_cons_of_mem _ hm)))


section ind
variable {D : Type} [Finite D] [DecidableEq D] [SampleableType (D → Dig n)] (tC : ℕ → D)

theorem runDetV_update_used (htC : ∀ q q' : Leaf P, tC q.val = tC q'.val → q = q') (q0 : Leaf P) (u : Dig n)
    {α : Type} (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) (l : List (Leaf P))
    (hb : IsQueryBound oa l (leafFresh P) (leafCons P)) (hq0 : q0 ∈ l) (Wr : D → Dig n) :
    runDetV h P I V (fun q => Function.update Wr (tC q0.val) u (tC q)) oa =
      runDetV h P I V (fun q => Wr (tC q)) oa := by
  refine runDetV_congr_fresh h P I V oa l hb _ _ (fun q hq => ?_)
  have : tC q.val ≠ tC q0.val := fun e => hq (htC q q0 e ▸ hq0)
  exact congrArg (fun f => f) (Function.update_of_ne this u Wr)

theorem fresh_ind (htC : ∀ q q' : Leaf P, tC q.val = tC q'.val → q = q') {α : Type}
    (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    ∀ (l : List (Leaf P)), IsQueryBound oa l (leafFresh P) (leafCons P) →
    ∀ E : α × QueryLog (Msg' P →ₒ LmsSig n) → Bool,
      𝒟[(($ᵗ (D → Dig n) : ProbComp (D → Dig n)) >>= fun Wr =>
          (runDetV h P I V (fun q => Wr (tC q)) oa >>= fun r => pure (E r)))] =
        𝒟[(runV h P I V oa >>= fun r => pure (E r))] := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro l _ E; simp [runDetV, runV]
  | query_bind t k ih =>
    intro l hb E
    rw [isQueryBound_query_bind_iff] at hb
    rcases t with t | qm
    · simp only [runDetV_inl, runV_inl, bind_assoc]
      rw [OracleComp.evalDist_bind_bind_swap]
      exact evalDist_bind_congr_of_support _ _ _ fun a _ => ih a l (hb.2 a) E
    · simp only [runDetV_inr, runV_inr, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      letI : MeasurableSpace (Dig n) := ⊤
      have hvalue : 𝒟[($ᵗ Dig n : ProbComp (Dig n))] = ProbabilityTheory.uniformOn Set.univ :=
        SampleableType.evalDist_uniformSample
      have htable : 𝒟[($ᵗ (D → Dig n) : ProbComp (D → Dig n))] = ProbabilityTheory.uniformOn Set.univ :=
        SampleableType.evalDist_uniformSample
      let σ : Dig n → LmsSig n := fun u => P.signAtV h I V qm.1.val u qm.2
      let Fx : (D → Dig n) → Dig n → ProbComp Bool := fun Wr u => do
        let x ← runDetV h P I V (fun q => Wr (tC q)) (k (σ u))
        pure (E (x.1, ⟨qm, σ u⟩ :: x.2))
      have hex := evalDist_bind_cell_extract (m := ProbComp) ($ᵗ Dig n : ProbComp (Dig n))
        ($ᵗ (D → Dig n) : ProbComp (D → Dig n)) hvalue htable (tC qm.1.val) Fx
      refine (?_ : _ = 𝒟[($ᵗ (D → Dig n) : ProbComp (D → Dig n)) >>= fun g => Fx g (g (tC qm.1.val))]).trans
        (hex.trans ?_)
      · rfl
      refine Eq.trans (evalDist_bind_congr_of_support _ _ _ fun u _ => ?_)
        (evalDist_bind_congr_of_support _ _ _ fun u _ => ih (σ u) (qm.1 :: l) (hb.2 _)
          (fun r => E (r.1, ⟨qm, σ u⟩ :: r.2)))
      · have : ∀ g : D → Dig n, Fx (Function.update g (tC qm.1.val) u) u = Fx g u := by
          intro g
          simp only [Fx]
          rw [runDetV_update_used h P I V tC htC qm.1 u (k (σ u)) (qm.1 :: l) (hb.2 _) List.mem_cons_self g]
        simp only [this]
        rfl

end ind

end steps

/-! ### The fresh-randomiser step (the one new probabilistic fact) -/

section split
open MeasureTheory ProbabilityTheory
variable {n : ℕ}

/-- Two independent uniform draws combined by a bijection are one uniform draw (continuation form). -/
theorem evalDist_bind_pair_of_bijective {α β γ : Type} [SampleableType α] [SampleableType β]
    [SampleableType γ] {g : α → β → γ} (hg : Function.Bijective (Function.uncurry g))
    (F : γ → ProbComp Bool) :
    𝒟[($ᵗ γ : ProbComp γ) >>= F] =
      𝒟[(do let x ← ($ᵗ α : ProbComp α); let y ← ($ᵗ β : ProbComp β); F (g x y))] := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  let : MeasurableSpace γ := ⊤
  have hm : 𝒟[(do let x ← ($ᵗ α : ProbComp α); let y ← ($ᵗ β : ProbComp β); pure (g x y) : ProbComp γ)] =
      𝒟[($ᵗ γ : ProbComp γ)] := by
    have e : (do let x ← ($ᵗ α : ProbComp α); let y ← ($ᵗ β : ProbComp β); pure (g x y) : ProbComp γ) =
        (Function.uncurry g) <$> (do
          let x ← ($ᵗ α : ProbComp α); let y ← ($ᵗ β : ProbComp β); return (x, y)) := by
      simp [map_eq_bind_pure_comp]
    rw [e, evalDist_map_of_discrete, evalDist_pair, SampleableType.evalDist_uniformSample,
      SampleableType.evalDist_uniformSample, SampleableType.evalDist_uniformSample, ← uniformOn_univ_prod]
    exact map_uniformOn_univ_of_bijective Measurable.of_discrete hg
  have e2 : (do let x ← ($ᵗ α : ProbComp α); let y ← ($ᵗ β : ProbComp β); F (g x y)) =
      (do let x ← ($ᵗ α : ProbComp α); let y ← ($ᵗ β : ProbComp β); pure (g x y) : ProbComp γ) >>= F := by
    simp
  rw [e2, evalDist_bind_of_discrete, evalDist_bind_of_discrete, hm]

section
variable {X : Type} (S : X → Prop) [DecidablePred S] [SampleableType (X → Dig n)]
  [SampleableType ({x // S x} → Dig n)] [SampleableType ({x // ¬ S x} → Dig n)]

/-- Combine a table on `S` and a table off `S`. -/
def combT (a : {x // S x} → Dig n) (b : {x // ¬ S x} → Dig n) : X → Dig n :=
  fun x => if hx : S x then a ⟨x, hx⟩ else b ⟨x, hx⟩

theorem combT_bijective : Function.Bijective (Function.uncurry (combT (n := n) S)) := by
  have e : Function.uncurry (combT (n := n) S) =
      ⇑(Equiv.piEquivPiSubtypeProd S (fun _ : X => Dig n)).symm := by
    funext ab
    rfl
  rw [e]
  exact Equiv.bijective _

/-- Split a uniform table into its part on `S` and its part off `S` (independent uniform draws). -/
theorem evalDist_bind_split (F : (X → Dig n) → ProbComp Bool) :
    𝒟[($ᵗ (X → Dig n) : ProbComp (X → Dig n)) >>= F] =
      𝒟[(do
        let a ← ($ᵗ ({x // S x} → Dig n) : ProbComp ({x // S x} → Dig n))
        let b ← ($ᵗ ({x // ¬ S x} → Dig n) : ProbComp ({x // ¬ S x} → Dig n))
        F (combT S a b))] :=
  evalDist_bind_pair_of_bijective (combT_bijective S) F

theorem combT_of_mem (a : {x // S x} → Dig n) (b : {x // ¬ S x} → Dig n) {x : X} (hx : S x) :
    combT S a b x = a ⟨x, hx⟩ := by
  unfold combT; rw [dif_pos hx]

theorem combT_of_not_mem (a : {x // S x} → Dig n) (b : {x // ¬ S x} → Dig n) {x : X} (hx : ¬ S x) :
    combT S a b x = b ⟨x, hx⟩ := by
  unfold combT; rw [dif_neg hx]
end
end split

section fresh
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

theorem not_mem_inCells (hpC : P.ots.p ≤ cTag) (q : ℕ) : cell q cTag ∉ inCells P := by
  intro hm
  obtain ⟨⟨q', i⟩, hqi, e⟩ := List.mem_map.1 hm
  exact cTag_cell_ne P hpC (List.mem_range.1 (List.mem_product.1 hqi).2) e

/-- The randomiser cell of leaf `q`, as a cell off `inCells`. -/
def tCell (hpC : P.ots.p ≤ cTag) (q : ℕ) : {c : Cell // c ∉ inCells P} := ⟨cell q cTag, not_mem_inCells P hpC q⟩

theorem tCell_inj (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (q q' : Leaf P) :
    tCell P hpC q.val = tCell P hpC q'.val → q = q' := by
  intro e
  exact Fin.ext ((cTag_cell_inj P hP q.isLt q'.isLt).1 (congrArg Subtype.val e))

theorem runDet_fresh (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (main : AdvMain P)
    (hmain : ∀ pk, LeafDistinct P (main pk)) (I : Ident) :
    𝒟[($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n)) >>= GD h P main I] =
      𝒟[($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n)) >>= GR h P main I] := by
  let S : Cell → Prop := fun c => c ∈ inCells P
  rw [evalDist_bind_split S, evalDist_bind_split S]
  refine evalDist_bind_congr_of_support _ _ _ fun Wk _ => ?_
  let W0 : Cell → Dig n := combT S Wk (fun _ => Dig.zero n)
  have hW : ∀ Wr : {c : Cell // ¬ S c} → Dig n, ∀ c ∈ inCells P, combT S Wk Wr c = W0 c := by
    intro Wr c hc
    rw [combT_of_mem S Wk Wr hc]
    exact (combT_of_mem S Wk (fun _ => Dig.zero n) hc).symm
  have eR : ∀ Wr : {c : Cell // ¬ S c} → Dig n, GR h P main I (combT S Wk Wr) = GR h P main I W0 :=
    fun Wr => GR_congr h P main I (hW Wr)
  have eD : ∀ Wr : {c : Cell // ¬ S c} → Dig n, GD h P main I (combT S Wk Wr) =
      (do
        let r ← runDetV h P I (tabV h I W0) (fun q => Wr (tCell P hpC q)) (main (P.pubV h I (tabV h I W0)))
        pure (winBit h P I (tabV h I W0) r)) := by
    intro Wr
    have hV := tabV_congr_in h P I (hW Wr)
    have hC : ∀ q : ℕ, combT S Wk Wr (cell q cTag) = Wr (tCell P hpC q) :=
      fun q => combT_of_not_mem S Wk Wr (not_mem_inCells P hpC q)
    unfold GD
    rw [pubV_congr h P I hV, runDetV_congr h P I hV (fun q _ => hC q)]
    refine bind_congr fun r => ?_
    rw [winBit_congr h P I hV]
  simp only [eR, eD]
  rw [OracleComp.evalDist_bind_const]
  exact fresh_ind h P I (tabV h I W0) (tCell P hpC) (tCell_inj P hP hpC) (main (P.pubV h I (tabV h I W0))) []
    (hmain _) (winBit h P I (tabV h I W0))

end fresh

/-! ### The theorem -/

theorem add_helper {a b c d e : ℝ≥0∞} (h1 : a ≤ b + c) (h3 : b ≤ d + e) : a ≤ c + e + d :=
  calc a ≤ b + c := h1
    _ ≤ (d + e) + c := by gcongr
    _ = c + e + d := by ring

section main
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- **`euf_det_le`**: deterministic-randomiser EUF-CMA advantage is at most the EUF advantage of the uniform-randomiser
scheme for the same program, plus two `seedPrf` PRF advantages.
Labels (not kernel-checked facts about the model): query counts `BprfDet` `2^h·p + 2^h`, `BprfWin` `2^h·p`; a same-`(q, m)`
retry is NOT covered (by this theorem; `lms_euf_cma_det_memo` covers a same-(q, m) retry) (leaf-distinctness forbids it); SEED and I are uniform in keygen, any KDF is outside Lean. -/
theorem euf_det_le (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : UnforgeableAdversary (lmsAlgDet h P))
    (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      prfAdvantage (seedPrf h) (BprfDet h P A) + prfAdvantage (seedPrf h) (BprfWin h P (toRand h P A)) +
      unforgeableAdvantage ProbCompRuntime.probComp (toRand h P A) := by
  have hGD : ∀ I (W W' : Cell → Dig n), (∀ c ∈ inCells P ++ cCells P, W c = W' c) →
      GD h P A.main I W = GD h P A.main I W' := fun I _ _ hW => GD_congr h P A.main I hW
  have hGR : ∀ I (W W' : Cell → Dig n), (∀ c ∈ inCells P, W c = W' c) →
      GR h P (toRand h P A).main I W = GR h P (toRand h P A).main I W' :=
    fun I _ _ hW => GR_congr h P (toRand h P A).main I hW
  have e1 : unforgeableAdvantage ProbCompRuntime.probComp A = 𝒟[(do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let seed ← ($ᵗ Dig n : ProbComp (Dig n))
      GD h P A.main I (prfCells h I seed))] {true} := by
    rw [unforgeableAdvantage, ProbCompRuntime.probComp_evalDist, euf_det_eq]
  have e2 : unforgeableAdvantage ProbCompRuntime.probComp (toRand h P A) = 𝒟[(do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let seed ← ($ᵗ Dig n : ProbComp (Dig n))
      GR h P (toRand h P A).main I (prfCells h I seed))] {true} := by
    rw [unforgeableAdvantage, ProbCompRuntime.probComp_evalDist, euf_rand_eq]
  have f : 𝒟[(do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let W ← ($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n))
      GD h P A.main I W)] = 𝒟[(do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let W ← ($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n))
      GR h P (toRand h P A).main I W)] :=
    evalDist_bind_congr_of_support _ _ _ fun I _ => runDet_fresh h P hP hpC A.main hA I
  unfold BprfDet BprfWin
  rw [BL_adv h _ _ hGD, BL_adv h _ _ hGR, e1, e2]
  have h1 := MeasureTheory.Measure.apply_true_le_add_boolDist 𝒟[(do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let seed ← ($ᵗ Dig n : ProbComp (Dig n))
      GD h P A.main I (prfCells h I seed))] 𝒟[(do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let W ← ($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n))
      GD h P A.main I W)]
  have h3 := MeasureTheory.Measure.apply_true_le_add_boolDist 𝒟[(do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let W ← ($ᵗ (Cell → Dig n) : ProbComp (Cell → Dig n))
      GR h P (toRand h P A).main I W)] 𝒟[(do
      let I ← ($ᵗ Ident : ProbComp Ident)
      let seed ← ($ᵗ Dig n : ProbComp (Dig n))
      GR h P (toRand h P A).main I (prfCells h I seed))]
  rw [f] at h1 ⊢
  rw [MeasureTheory.Measure.boolDist_comm] at h3
  exact add_helper h1 h3

end main

section final
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

theorem p_le_16_of_cTag (hpC : P.ots.p ≤ cTag) : P.ots.p ≤ 2 ^ 16 := hpC.trans cTag_lt.le

/-- **`lms_euf_cma_det`** (the C derivation, `prfC`): EUF-CMA advantage of a leaf-distinct adversary against the scheme whose LM-OTS
randomiser is `C_q := seedPrf (I, (q, 0xFFFD))`, bounded by two extra `seedPrf` PRF advantages plus the
`lms_euf_cma` right-hand side for the same program run against uniform randomisers.
Caveats (modelling facts, not kernel-checked statements about a deployment):
(1) query counts: `BprfDet` makes `2^h·p + 2^h` PRF queries, `BprfWin` makes `2^h·p`, the per-leaf `Bprf` makes `2^h·p`;
(2) a same-`(q, m)` retry (re-signing the same leaf, even the same message) is NOT covered (by this theorem; `lms_euf_cma_det_memo` covers a same-(q, m) retry), because `LeafDistinct` forbids
it; a faulted re-sign of the same `(q, m)` can yield a different digest under the same one-time key;
(3) `SEED` and `I` are uniform in keygen; KDF-derived values are outside Lean (this now covers `C` too);
(4) the tags `0xFFFE`/`0xFFFF` (HSS child derivation) are reserved, `p ≤ 0xFFFD` is a parameter limit (`hpC`). -/
theorem lms_euf_cma_det (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : UnforgeableAdversary (lmsAlgDet h P))
    (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      prfAdvantage (seedPrf h) (BprfDet h P A) + prfAdvantage (seedPrf h) (BprfWin h P (toRand h P A)) +
      (prfAdvantage (seedPrf h) (Bprf h P (toRand h P A)) + SM_DT_RTCR_Advantage (Bmsg h P (toRand h P A)) +
      SM_DT_TCR_Advantage (Bchain h P (toRand h P A)) + SM_DT_TCR_Advantage (Bpk h P (toRand h P A)) +
      SM_DT_TCR_Advantage (Bleaf h P (toRand h P A)) + SM_DT_TCR_Advantage (Bintr h P (toRand h P A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (toRand h P A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (toRand h P A) q i k))) :=
  (euf_det_le h P hP hpC A hA).trans
    (add_le_add le_rfl (lms_euf_cma h P (toRand h P A) hP (p_le_16_of_cTag P hpC) hA))

/-- **`lms_euf_cma_det_counter`** the proposed counter form, no `LeafDistinct` hypothesis (cf.
`lms_euf_cma_counter`). Same caveats as `lms_euf_cma_det`. -/
theorem lms_euf_cma_det_counter (hP : P.Valid) (hpC : P.ots.p ≤ cTag) (A : CounterAdversary (n := n)) :
    unforgeableAdvantage ProbCompRuntime.probComp (toDet h P (counterWrap h P A)) ≤
      prfAdvantage (seedPrf h) (BprfDet h P (toDet h P (counterWrap h P A))) +
      prfAdvantage (seedPrf h) (BprfWin h P (counterWrap h P A)) +
      (prfAdvantage (seedPrf h) (Bprf h P (counterWrap h P A)) +
      SM_DT_RTCR_Advantage (Bmsg h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bchain h P (counterWrap h P A)) + SM_DT_TCR_Advantage (Bpk h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bleaf h P (counterWrap h P A)) + SM_DT_TCR_Advantage (Bintr h P (counterWrap h P A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (counterWrap h P A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (counterWrap h P A) q i k))) :=
  lms_euf_cma_det h P hP hpC (toDet h P (counterWrap h P A)) (counterWrap_leafDistinct h P A)

end final

theorem lms_p_le_cTag (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) :
    (lmotsSha256N32 lw).p ≤ cTag := by
  rcases hlw with rfl | rfl | rfl | rfl <;> decide

section sha
variable (hh lw : ℕ)
local notation "P₀" => lmsSha256M32 hh (lmotsSha256N32 lw)

/-- **`lms_euf_cma_det_sha256`**: the SHA-256 instance over RFC 8554 Table 2 (`h ∈ {5,10,15,20,25}`,
LMOTS_SHA256_N32_W{1,2,4,8}); `Valid` and `p ≤ 0xFFFD` are discharged, only leaf-distinctness remains.
Labels as in `lms_euf_cma_det`. -/
theorem lms_euf_cma_det_sha256 (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25)
    (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)
    (A : UnforgeableAdversary (lmsAlgDet sha256Hash P₀))
    (hA : ∀ pk, LeafDistinct P₀ (A.main pk)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      prfAdvantage (seedPrf sha256Hash) (BprfDet sha256Hash P₀ A) +
      prfAdvantage (seedPrf sha256Hash) (BprfWin sha256Hash P₀ (toRand sha256Hash P₀ A)) +
      (prfAdvantage (seedPrf sha256Hash) (Bprf sha256Hash P₀ (toRand sha256Hash P₀ A)) +
      SM_DT_RTCR_Advantage (Bmsg sha256Hash P₀ (toRand sha256Hash P₀ A)) +
      SM_DT_TCR_Advantage (Bchain sha256Hash P₀ (toRand sha256Hash P₀ A)) +
      SM_DT_TCR_Advantage (Bpk sha256Hash P₀ (toRand sha256Hash P₀ A)) +
      SM_DT_TCR_Advantage (Bleaf sha256Hash P₀ (toRand sha256Hash P₀ A)) +
      SM_DT_TCR_Advantage (Bintr sha256Hash P₀ (toRand sha256Hash P₀ A)) +
      ∑ q ∈ Finset.range (2 ^ (P₀).h), ∑ i ∈ Finset.range (P₀).ots.p,
        (∑ α ∈ Finset.range ((P₀).ots.w - 1), SM_DT_PRE_Advantage (Bpre sha256Hash P₀ (toRand sha256Hash P₀ A) q i α) +
         ∑ k ∈ Finset.range ((P₀).ots.w - 2), SM_DT_UD_Advantage (Bud sha256Hash P₀ (toRand sha256Hash P₀ A) q i k))) := by
  have hP : (P₀).Valid := by
    rcases hhh with rfl | rfl | rfl | rfl | rfl
    · exact lms_valid_h5 lw hlw
    · exact lms_valid_h10 lw hlw
    · exact lms_valid_h15 lw hlw
    · exact lms_valid_h20 lw hlw
    · exact lms_valid_h25 lw hlw
  exact lms_euf_cma_det sha256Hash _ hP (lms_p_le_cTag lw hlw) A hA

end sha

end Wallet.PQ
