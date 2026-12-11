import Wallet.PQ.Sec.TableScheme
import Wallet.PQ.Sec.Games
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open scoped ENNReal

namespace Wallet.PQ

section runs
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

noncomputable def signImplV (I : Ident) (V : HV n) : QueryImpl (Msg' P →ₒ LmsSig n) ProbComp :=
  fun qm => (fun C => P.signAtV h I V qm.1.val C qm.2) <$> ($ᵗ Dig n : ProbComp (Dig n))

noncomputable def runV (I : Ident) (V : HV n) {α : Type}
    (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    ProbComp (α × QueryLog (Msg' P →ₒ LmsSig n)) :=
  (simulateQ (unifSpec.passthrough + QueryImpl.withLogging (signImplV h P I V)) oa).run

theorem runV_real (I : Ident) (seed : Dig n) {α : Type}
    (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α) :
    runV h P I (realV h I seed) oa =
      (lmsAlg h P).runWithSigningOracle (P.pub h I seed) ⟨I, seed, 0, Dig.zero n⟩ oa := by
  rw [runWithSigningOracle_def, runV]
  have : signImplV h P I (realV h I seed) = (lmsAlg h P).sign (P.pub h I seed) ⟨I, seed, 0, Dig.zero n⟩ := by
    funext qm
    rcases qm with ⟨q, m⟩
    rw [lmsAlg_sign_eq]
    rfl
  rw [signingOracle, this]

/-- **Until-bad for signing runs**. -/
theorem runV_agree (I : Ident) (V₁ V₂ : HV n) (bad : Msg' P → Dig n → Prop)
    (hag : ∀ qm C, ¬ bad qm C → P.signAtV h I V₁ qm.1.val C qm.2 = P.signAtV h I V₂ qm.1.val C qm.2)
    {α : Type} (oa : OracleComp (unifSpec + (Msg' P →ₒ LmsSig n)) α)
    (E : α × QueryLog (Msg' P →ₒ LmsSig n) → Prop)
    (hE : ∀ r, (∃ e ∈ r.2, bad e.1 (e.2 : LmsSig n).ots.C) → ¬ E r) :
    Pr{let r ← runV h P I V₁ oa}[E r] = Pr{let r ← runV h P I V₂ oa}[E r] := by
  induction oa using OracleComp.inductionOn generalizing E with
  | pure a => simp [runV]
  | query_bind t k ih =>
    simp only [runV, QueryImpl.passthrough_add] at ih
    rcases t with t | qm
    · simp [runV, QueryImpl.passthrough_add]
      show prEvent _ = prEvent _
      refine prEvent_bind_congr_of_support _ _ _ (fun a _ => ?_)
      exact ih a E hE
    · simp [runV, QueryImpl.passthrough_add, signImplV]
      show prEvent _ = prEvent _
      refine prEvent_bind_congr_of_support _ _ _ (fun C _ => ?_)
      by_cases hb : bad qm C
      · exact (prEvent_eq_zero_of_forall_mem_support _ _
          (fun x _ hx => hE _ ⟨_, List.mem_cons_self, hb⟩ hx)).trans
          (prEvent_eq_zero_of_forall_mem_support _ _
            (fun x _ hx => hE _ ⟨_, List.mem_cons_self, hb⟩ hx)).symm
      · have := hag qm C hb
        rw [this]
        have hE' : ∀ r : α × QueryLog (Msg' P →ₒ LmsSig n), (∃ e ∈ r.2, bad e.1 (e.2 : LmsSig n).ots.C) →
            ¬ E (r.1, ⟨qm, P.signAtV h I V₂ (↑qm.1) C qm.2⟩ :: r.2) := by
          intro r ⟨e, he, hbe⟩
          exact hE _ ⟨e, List.mem_cons_of_mem _ he, hbe⟩
        exact ih (P.signAtV h I V₂ (↑qm.1) C qm.2)
          (fun r => E (r.1, ⟨qm, P.signAtV h I V₂ (↑qm.1) C qm.2⟩ :: r.2)) hE'

/-- The run of the adversary (given the public key of `V`) against the signing oracle of `V`. -/
noncomputable def hrun (A : UnforgeableAdversary (lmsAlg h P)) (I : Ident) (V : HV n) : ProbComp (Run n P) :=
  runV h P I V (A.main (P.pubV h I V))

end runs

/-! ### The local event -/

section chain
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- The local event: the forgery's chain `i` at leaf `q` reveals the honest value `V q i a` at its own digit `a ≥ lo`
(with `a + 1 < w`), and `a` is strictly below every digit of chain `i` revealed by a signature at leaf `q`. -/
def chainHit (I : Ident) (V : HV n) (q i lo : ℕ) (r : Run n P) : Prop :=
  r.1.2.q = q ∧ lo ≤ P.ots.digitsOf h I q r.1.2.ots.C r.1.1.2 i ∧
    P.ots.digitsOf h I q r.1.2.ots.C r.1.1.2 i + 1 < P.ots.w ∧
    r.1.2.ots.y.getD i (Dig.zero n) = V q i (P.ots.digitsOf h I q r.1.2.ots.C r.1.1.2 i) ∧
    ∀ s ∈ signedOfLog P r.2, s.1 = q →
      P.ots.digitsOf h I q r.1.2.ots.C r.1.1.2 i < P.ots.digitsOf h I q s.2.2 s.2.1 i

/-- `chainHit` with the digit pinned to `s`. -/
def chainHitAt (I : Ident) (V : HV n) (q i s : ℕ) (r : Run n P) : Prop :=
  chainHit h P I V q i s r ∧ P.ots.digitsOf h I q r.1.2.ots.C r.1.1.2 i = s

theorem chainHit_split {I : Ident} {V : HV n} {q i lo : ℕ} {r : Run n P} (hc : chainHit h P I V q i lo r) :
    chainHitAt h P I V q i lo r ∨ chainHit h P I V q i (lo + 1) r := by
  by_cases e : P.ots.digitsOf h I q r.1.2.ots.C r.1.1.2 i = lo
  · exact Or.inl ⟨hc, e⟩
  · right
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    exact ⟨h1, by omega, h3, h4, h5⟩

theorem chainHit_top (I : Ident) (V : HV n) (q i : ℕ) (r : Run n P) :
    ¬ chainHit h P I V q i (P.ots.w - 1) r := by
  rintro ⟨_, h2, h3, _⟩
  omega

theorem chainHit_congr {I : Ident} {V V' : HV n} {q i lo : ℕ} (hV : ∀ j, lo ≤ j → V q i j = V' q i j)
    (r : Run n P) : chainHit h P I V q i lo r ↔ chainHit h P I V' q i lo r := by
  unfold chainHit
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4.trans (hV _ h2), h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4.trans (hV _ h2).symm, h5⟩

theorem chainHit_not_bad {I : Ident} {V : HV n} {q i lo : ℕ} (r : Run n P)
    (e : (_ : Msg' P) × LmsSig n) (he : e ∈ r.2)
    (hb : e.1.1.val = q ∧ P.ots.digitsOf h I q (e.2 : LmsSig n).ots.C e.1.2 i < lo) :
    ¬ chainHit h P I V q i lo r := by
  rintro ⟨_, h2, _, _, h5⟩
  have := h5 (e.1.1.val, e.1.2, (e.2 : LmsSig n).ots.C)
    (List.mem_map.2 ⟨e, he, rfl⟩) hb.1
  dsimp only at this
  omega

theorem fwCands_chainPre_mem (sk : LmsSec n) (signed : Signed n) (m' : List UInt8) (σ : LmsSig n)
    (q i j : ℕ) (u : Dig n) (hw : LmsWitness.chainPre q i j u ∈ fwCands h P sk signed m' σ) :
    q = σ.q ∧ j = P.ots.digitsOf h sk.I σ.q σ.ots.C m' i ∧ u = σ.ots.y.getD i (Dig.zero n) := by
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
    · obtain ⟨e1, e2, e3, e4⟩ := LmsWitness.chainPre.inj hc
      subst e2
      exact ⟨e1, e3, e4⟩
    · cases ha
  · simp at hw

theorem fw_chainPre_hit (z : G0Out n P) {q i j : ℕ} {u : Dig n}
    (hf : fw h P z = some (LmsWitness.chainPre q i j u)) :
    chainHit h P z.sk.I (realV h z.sk.I z.sk.seed) q i 0 z.run := by
  have hv := findWitness_sound h P z.sk _ _ _ _ hf
  obtain ⟨e1, e2, e3⟩ := fwCands_chainPre_mem h P z.sk _ _ _ q i j u (List.mem_of_find?_eq_some hf)
  obtain ⟨_, hj1, hu, hs⟩ := hv
  subst e2
  subst e1
  refine ⟨rfl, Nat.zero_le _, hj1, ?_, hs⟩
  rw [← e3, hu]; rfl

/-- The signing oracle of the hybrid value functions `s+1` and `s` agree off the bad signatures (leaf `q`, digit of
chain `i` at most `s`).  This is the only place `hp16` is used. -/
theorem sign_hyb_agree (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) {I : Ident} {W : Cell → Dig n} {x : Dig n}
    {q i s : ℕ} (hq : q < 2 ^ P.h) (hi : i < P.ots.p) (hs : s + 1 ≤ P.ots.w - 1) (qm : Msg' P) (C : Dig n)
    (hnb : ¬ (qm.1.val = q ∧ P.ots.digitsOf h I q C qm.2 i ≤ s)) :
    P.signAtV h I (hybV h I W (cell q i) (s + 1) (h.F I (cell q i).1.val (cell q i).2.val s x)) qm.1.val C qm.2 =
    P.signAtV h I (hybV h I W (cell q i) s x) qm.1.val C qm.2 := by
  have hk : ∀ q', P.ots.pubKeyV h I (hybV h I W (cell q i) (s + 1) (h.F I (cell q i).1.val (cell q i).2.val s x)) q'
      = P.ots.pubKeyV h I (hybV h I W (cell q i) s x) q' := by
    intro q'
    unfold LmotsParams.pubKeyV
    simp only [hybV_succ_agree h I W (cell q i) hs]
  have hl : P.leafValV h I (hybV h I W (cell q i) (s + 1) (h.F I (cell q i).1.val (cell q i).2.val s x))
      = P.leafValV h I (hybV h I W (cell q i) s x) := by
    funext q'
    unfold LmsParams.leafValV
    rw [hk q']
  have hy : P.ots.signV h I (hybV h I W (cell q i) (s + 1) (h.F I (cell q i).1.val (cell q i).2.val s x))
        qm.1.val C qm.2 = P.ots.signV h I (hybV h I W (cell q i) s x) qm.1.val C qm.2 := by
    unfold LmotsParams.signV
    congr 1
    refine List.map_congr_left (fun i' hi' => ?_)
    have hi'p : i' < P.ots.p := List.mem_range.1 hi'
    by_cases hc : cell qm.1.val i' = cell q i
    · obtain ⟨e1, e2⟩ := (cell_inj P hP hp16 qm.1.isLt hq hi'p hi).1 hc
      have hd : s + 1 ≤ P.ots.digitsOf h I qm.1.val C qm.2 i' := by
        rw [e2, e1]
        by_contra hn
        exact hnb ⟨e1, by omega⟩
      exact hybV_succ_agree h I W (cell q i) hd
    · exact hybV_agree_off h I W (cell q i) hc
  unfold LmsParams.signAtV
  rw [hy, hl]

end chain

/-! ### The games -/

section games
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- **G1**: the real game with the honest key replaced by the PRF-table key `tabV`. -/
noncomputable def G1 (A : UnforgeableAdversary (lmsAlg h P)) : ProbComp (Ident × (Cell → Dig n) × Run n P) := do
  let I ← $ᵗ Ident
  let W ← $ᵗ (Cell → Dig n)
  let r ← hrun h P A I (tabV h I W)
  pure (I, W, r)

/-- **Hyb c s**: the table key with cell `c` known from position `s` on (value `v` at position `s`). -/
noncomputable def Hyb (A : UnforgeableAdversary (lmsAlg h P)) (c : Cell) (s : ℕ) :
    ProbComp (Ident × (Cell → Dig n) × Dig n × Run n P) := do
  let I ← $ᵗ Ident
  let W ← $ᵗ (Cell → Dig n)
  let v ← $ᵗ Dig n
  let r ← hrun h P A I (hybV h I W c s v)
  pure (I, W, v, r)

noncomputable def hybT (A : UnforgeableAdversary (lmsAlg h P)) (q i s : ℕ) : ℝ≥0∞ :=
  Pr{let z ← Hyb h P A (cell q i) s}[chainHit h P z.1 (hybV h z.1 z.2.1 (cell q i) s z.2.2.1) q i s z.2.2.2]

end games
end Wallet.PQ
