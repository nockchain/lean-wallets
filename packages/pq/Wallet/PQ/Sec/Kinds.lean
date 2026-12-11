/-
  Wallet.PQ.Sec.Kinds — the witness-kind events restricted to WINNING runs, the facts a winning run
  gives (`σ.q < 2^h`, every `chainTcr` / `pkTcr` / `leafTcr` candidate sits at `σ.q`), the refined union bound
  `euf_le_kinds_win` (same shape as `euf_le_kinds`, each kind event intersected with `win`), and `w ≤ 256`.
  Why: the reductions have finitely many targets (leaves `< 2^h`); an unconditioned `chainTcr` at a leaf `q ≥ 2^h`
  has no target, but such a `σ` never verifies, so only winning runs matter.
-/
import Wallet.PQ.Sec.Games
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open scoped ENNReal

namespace Wallet.PQ

section kinds
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- Winternitz base `w ≤ 256` for valid parameters (tweak `(q,i,255)` is never a chain-step tweak). -/
theorem ots_w_le (hP : P.Valid) : P.ots.w ≤ 256 := by
  have h1 : P.ots.lw ∣ 8 := hP.1.2.2.1
  have h2 : P.ots.lw ≤ 8 := Nat.le_of_dvd (by norm_num) h1
  unfold LmotsParams.w
  calc 2 ^ P.ots.lw ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h2
    _ = 256 := by norm_num

theorem win_q_lt (hP : P.Valid) (A : UnforgeableAdversary (lmsAlg h P))
    (hA : ∀ pk, LeafDistinct P (A.main pk)) (z : G0Out n P) (hz : z ∈ support (G0 h P A))
    (hw : z.win = true) : z.run.1.2.q < 2 ^ P.h := by
  obtain ⟨I, seed, hsk, hpk, hver, hnd⟩ := G0_support P h A hA z hz
  have hw' := hw
  unfold G0Out.win winGen at hw'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw'
  rw [hw'.2] at hver
  have hv0 : P.verify h (P.pub h I seed) z.run.1.1.2 z.run.1.2 = true := by
    have := hver.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [← hpk]; exact this.2
  obtain ⟨hwf, _⟩ := verify_elim h P _ _ _ hv0
  simp only [LmsParams.wf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hwf
  exact hwf.1.2

theorem fwCands_chainTcr_q (sk : LmsSec n) (signed : Signed n) (m' : List UInt8) (σ : LmsSig n)
    (q i j : ℕ) (u : Dig n) (hw : LmsWitness.chainTcr q i j u ∈ fwCands h P sk signed m' σ) : q = σ.q := by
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
    · cases hc
    · exact (LmsWitness.chainTcr.inj ha).1.symm
  · simp at hw

theorem fwCands_pkTcr_q (sk : LmsSec n) (signed : Signed n) (m' : List UInt8) (σ : LmsSig n)
    (q : ℕ) (ys : List (Dig n)) (hw : LmsWitness.pkTcr q ys ∈ fwCands h P sk signed m' σ) : q = σ.q := by
  unfold fwCands at hw
  rw [List.mem_append, List.mem_append, List.mem_append] at hw
  rcases hw with ((hw | hw) | hw) | hw
  · rcases hfc : PerfectMerkleTree.findCollision (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) σ.q
        (h.leaf sk.I (2 ^ P.h + σ.q) (candKc h P sk m' σ)) σ.path with _ | r <;> simp [hfc] at hw
  · simp at hw
    exact hw.1
  · simp only [List.mem_flatMap, List.mem_range] at hw
    obtain ⟨i0, _, hc⟩ := hw
    unfold chainCands at hc
    simp only [List.mem_cons, List.mem_map] at hc
    rcases hc with hc | ⟨a, _, ha⟩
    · cases hc
    · cases ha
  · simp at hw

theorem fwCands_leafTcr_q (sk : LmsSec n) (signed : Signed n) (m' : List UInt8) (σ : LmsSig n)
    (q : ℕ) (K : Dig n) (hw : LmsWitness.leafTcr q K ∈ fwCands h P sk signed m' σ) : q = σ.q := by
  unfold fwCands at hw
  rw [List.mem_append, List.mem_append, List.mem_append] at hw
  rcases hw with ((hw | hw) | hw) | hw
  · rcases hfc : PerfectMerkleTree.findCollision (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) σ.q
        (h.leaf sk.I (2 ^ P.h + σ.q) (candKc h P sk m' σ)) σ.path with _ | r <;> simp [hfc] at hw
  · simp at hw
    exact hw.1
  · simp only [List.mem_flatMap, List.mem_range] at hw
    obtain ⟨i0, _, hc⟩ := hw
    unfold chainCands at hc
    simp only [List.mem_cons, List.mem_map] at hc
    rcases hc with hc | ⟨a, _, ha⟩
    · cases hc
    · cases ha
  · simp at hw


variable (A : UnforgeableAdversary (lmsAlg h P))

/-- Winning-run versions of the five non-`chainPre` kind events. -/
noncomputable def msgWinPr : ℝ≥0∞ := Pr{let z ← G0 h P A}[isMsg h P z ∧ z.win = true]
noncomputable def chainTcrWinPr : ℝ≥0∞ := Pr{let z ← G0 h P A}[isChainTcr h P z ∧ z.win = true]
noncomputable def pkTcrWinPr : ℝ≥0∞ := Pr{let z ← G0 h P A}[isPkTcr h P z ∧ z.win = true]
noncomputable def leafTcrWinPr : ℝ≥0∞ := Pr{let z ← G0 h P A}[isLeafTcr h P z ∧ z.win = true]
noncomputable def nodeTcrWinPr : ℝ≥0∞ := Pr{let z ← G0 h P A}[isNodeTcr h P z ∧ z.win = true]

/-- **Refined union bound**: as `euf_le_kinds`, with each kind event intersected with `win`. -/
theorem euf_le_kinds_win (hP : P.Valid) (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      msgWinPr h P A + chainTcrWinPr h P A + pkTcrWinPr h P A + leafTcrWinPr h P A + nodeTcrWinPr h P A +
        ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i := by
  rw [advantage_eq_G0]
  let E : G0Out n P → Prop := fun z =>
    (isMsg h P z ∧ z.win = true) ∨ (isChainTcr h P z ∧ z.win = true) ∨ (isPkTcr h P z ∧ z.win = true) ∨
      (isLeafTcr h P z ∧ z.win = true) ∨ (isNodeTcr h P z ∧ z.win = true) ∨
      ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z
  have h1 : Pr{let z ← G0 h P A}[z.win = true] ≤ Pr{let z ← G0 h P A}[E z] := by
    refine prEvent_mono_of_support _ _ _ fun z hz hw => ?_
    obtain ⟨hs, hcp⟩ := win_witness h P hP A hA z hz hw
    obtain ⟨w, hwz⟩ := Option.isSome_iff_exists.1 hs
    cases w with
    | msgColl q C m C' m' => exact Or.inl ⟨⟨_, _, _, _, _, hwz⟩, hw⟩
    | chainTcr q i j u => exact Or.inr (Or.inl ⟨⟨_, _, _, _, hwz⟩, hw⟩)
    | chainPre q i j u =>
      obtain ⟨hq, hi⟩ := hcp q i j u hwz
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(⟨q, hq⟩, ⟨i, hi⟩), by simp [isChainPre, hwz]⟩))))
    | pkTcr q ys => exact Or.inr (Or.inr (Or.inl ⟨⟨_, _, hwz⟩, hw⟩))
    | leafTcr q K => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, _, hwz⟩, hw⟩)))
    | nodeTcr zz t l rr l' rr' => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, _, _, _, _, _, hwz⟩, hw⟩))))
  refine h1.trans ?_
  have h2 := prEvent_or_le (G0 h P A) (fun z => isMsg h P z ∧ z.win = true) (fun z =>
    (isChainTcr h P z ∧ z.win = true) ∨ (isPkTcr h P z ∧ z.win = true) ∨ (isLeafTcr h P z ∧ z.win = true) ∨
      (isNodeTcr h P z ∧ z.win = true) ∨ ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z)
  have h3 := prEvent_or_le (G0 h P A) (fun z => isChainTcr h P z ∧ z.win = true) (fun z =>
    (isPkTcr h P z ∧ z.win = true) ∨ (isLeafTcr h P z ∧ z.win = true) ∨
      (isNodeTcr h P z ∧ z.win = true) ∨ ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z)
  have h4 := prEvent_or_le (G0 h P A) (fun z => isPkTcr h P z ∧ z.win = true) (fun z =>
    (isLeafTcr h P z ∧ z.win = true) ∨
      (isNodeTcr h P z ∧ z.win = true) ∨ ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z)
  have h5 := prEvent_or_le (G0 h P A) (fun z => isLeafTcr h P z ∧ z.win = true) (fun z =>
    (isNodeTcr h P z ∧ z.win = true) ∨ ∃ qi : Fin (2 ^ P.h) × Fin P.ots.p, isChainPre h P qi.1.val qi.2.val z)
  have h6 := prEvent_or_le (G0 h P A) (fun z => isNodeTcr h P z ∧ z.win = true) (fun z =>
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
  unfold msgWinPr chainTcrWinPr pkTcrWinPr leafTcrWinPr nodeTcrWinPr
  refine key.trans (le_of_eq ?_)
  ring

end kinds
end Wallet.PQ
