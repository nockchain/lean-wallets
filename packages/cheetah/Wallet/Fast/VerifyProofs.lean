/-
  Wallet/Fast/VerifyProofs.lean — `Fast.Verify.verifyStrict pk m c s = Cheetah.Schnorr.verifyStrict pk m c s` for ALL
  inputs.  No hypothesis: the spec's own pre-checks (`basedPt`, `onCurve`, `¬inf`) are the hypotheses of the curve
  refinement, and when one fails both sides are `false` by the same short-circuit.  Mathlib side.
-/
import Wallet.Fast.CurveProofs
import Wallet.Fast.Verify
import Wallet.Fast.Tip5Proofs
set_option autoImplicit false

namespace Wallet.Fast
namespace VP
open FB CP

theorem based_SB {f : Cheetah.F6} (h : Cheetah.Schnorr.basedF6 f = true) : SB f := by
  unfold Cheetah.Schnorr.basedF6 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5⟩

theorem based_SBP {A : Cheetah.Pt} (h : Cheetah.Schnorr.basedPt A = true) : SBP A := by
  unfold Cheetah.Schnorr.basedPt at h
  simp only [Bool.and_eq_true] at h
  exact ⟨based_SB h.1, based_SB h.2⟩

theorem toSpec_ofSpec {x : Cheetah.F6} (h : SB x) : F6.toSpec (F6.ofSpec x) = x := by
  rw [(F6.ofSpec_refines x).1]
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := x
  have h0 : a0 < Cheetah.p := h.1
  have h1 : a1 < Cheetah.p := h.2.1
  have h2 : a2 < Cheetah.p := h.2.2.1
  have h3 : a3 < Cheetah.p := h.2.2.2.1
  have h4 : a4 < Cheetah.p := h.2.2.2.2.1
  have h5 : a5 < Cheetah.p := h.2.2.2.2.2
  simp only [Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
    Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5]

theorem one_beq_zero : F6.one.beq F6.zero = false := by
  cases h : F6.one.beq F6.zero
  · rfl
  · have := (beq_iff.1 h)
    have h0 := congrArg (fun f : F6 => f.a0) this
    simp [F6.one, F6.zero] at h0

theorem ofAffine_facts {A : Cheetah.Pt} (hs : SBP A) (hi : A.inf = false) :
    (Pt.ofAffine A).Valid ∧ (Pt.ofAffine A).toAffine = A := by
  have e : Pt.ofAffine A = ⟨F6.ofSpec A.x, F6.ofSpec A.y, F6.one⟩ := by
    unfold Pt.ofAffine; rw [if_neg (by simp [hi])]
  have hv : (Pt.ofAffine A).Valid := by
    rw [e]; exact ⟨(F6.ofSpec_refines _).2, (F6.ofSpec_refines _).2, F6.one_refines.2⟩
  refine ⟨hv, ?_⟩
  have hz : (Pt.ofAffine A).Z.beq F6.zero = false := by rw [e]; exact one_beq_zero
  obtain ⟨hAi, hAx, hAy, hAs⟩ := aff_facts hv hz
  apply pt_eq hAs hs (by rw [hAi, hi])
  · rw [hAx, e]
    show fe (F6.ofSpec A.x) * (fe F6.one)⁻¹ = _
    rw [fe_one, inv_one, mul_one]
    show ev (F6.toSpec (F6.ofSpec A.x)) = _
    rw [toSpec_ofSpec hs.1]
  · rw [hAy, e]
    show fe (F6.ofSpec A.y) * (fe F6.one)⁻¹ = _
    rw [fe_one, inv_one, mul_one]
    show ev (F6.toSpec (F6.ofSpec A.y)) = _
    rw [toSpec_ofSpec hs.2]

theorem gen_based : Cheetah.Schnorr.basedPt Cheetah.Curve.gen = true := by
  unfold Cheetah.Schnorr.basedPt Cheetah.Schnorr.basedF6 Cheetah.Curve.gen Cheetah.Curve.gx Cheetah.Curve.gy
    Cheetah.p
  decide

theorem gen_onCurve : Cheetah.Curve.onCurve Cheetah.Curve.gen = true := by decide +kernel

theorem neg_valid {P : Pt} (hv : P.Valid) : (Pt.neg P).Valid := ⟨hv.1, v_neg hv.2.1, hv.2.2⟩

theorem neg_aff {P : Pt} (hv : P.Valid) (hz : P.Z.beq F6.zero = false) :
    (Pt.neg P).toAffine = Cheetah.Curve.chNeg P.toAffine := by
  have hv' := neg_valid hv
  obtain ⟨hAi, hAx, hAy, hAs⟩ := aff_facts hv hz
  obtain ⟨nAi, nAx, nAy, nAs⟩ := aff_facts hv' hz
  refine pt_eq ?_ ?_ ?_ ?_ ?_
  · exact nAs
  · exact ⟨hAs.1, SB_neg _⟩
  · rw [nAi]; exact hAi.symm
  · rw [nAx]
    show _ = ev P.toAffine.x
    rw [hAx]
    rfl
  · rw [nAy]
    show _ = ev (Cheetah.F6.neg P.toAffine.y)
    rw [ev_neg, hAy]
    show fe (F6.neg P.Y) * (fe P.Z)⁻¹ = _
    rw [fe_neg hv.2.1, neg_mul]

theorem onCurve_chNeg {A : Cheetah.Pt} (hA : SBP A) (hc : Cheetah.Curve.onCurve A = true) :
    Cheetah.Curve.onCurve (Cheetah.Curve.chNeg A) = true := by
  rw [onCurve_iff (A := Cheetah.Curve.chNeg A) hA.1 (SB_neg _)]
  have := (onCurve_iff hA.1 hA.2).1 hc
  simpa only [Cheetah.Curve.chNeg, ev_neg, neg_mul_neg] using this

theorem neg_onC {P : Pt} (hv : P.Valid) (hc : P.OnCurve) : (Pt.neg P).OnCurve := by
  by_cases hz : P.Z.beq F6.zero = true
  · unfold Pt.OnCurve
    rw [toAffine_zero (P := Pt.neg P) hz]; exact onCurve_id
  · have hz' : P.Z.beq F6.zero = false := by simpa using hz
    unfold Pt.OnCurve at hc ⊢
    rw [neg_aff hv hz']
    exact onCurve_chNeg (SBP_aff hv) hc

theorem chAdd_id_idn (A : Cheetah.Pt) :
    (Cheetah.Curve.chAdd A Cheetah.Curve.id).inf =
      (Cheetah.Curve.chAdd A (Cheetah.Curve.chNeg Cheetah.Curve.id)).inf ∧
    ((Cheetah.Curve.chAdd A (Cheetah.Curve.chNeg Cheetah.Curve.id)).inf = false →
      Cheetah.Curve.chAdd A Cheetah.Curve.id = Cheetah.Curve.chAdd A (Cheetah.Curve.chNeg Cheetah.Curve.id)) := by
  by_cases h : A.inf = true
  · simp [Cheetah.Curve.chAdd, h, Cheetah.Curve.id, Cheetah.Curve.chNeg]
  · simp [Cheetah.Curve.chAdd, h, Cheetah.Curve.id, Cheetah.Curve.chNeg]

theorem recompute_facts {pk : Cheetah.Pt} (hs : SBP pk) (hi : pk.inf = false)
    (hc : Cheetah.Curve.onCurve pk = true) (chal s : Nat) :
    (Verify.recomputeR (Pt.ofAffine pk) chal s).toAffine.inf = (Cheetah.Schnorr.recomputeR pk chal s).inf ∧
    ((Cheetah.Schnorr.recomputeR pk chal s).inf = false →
      (Verify.recomputeR (Pt.ofAffine pk) chal s).toAffine = Cheetah.Schnorr.recomputeR pk chal s) := by
  obtain ⟨pv, pa⟩ := ofAffine_facts hs hi
  have pc : (Pt.ofAffine pk).OnCurve := by unfold Pt.OnCurve; rw [pa]; exact hc
  obtain ⟨gv, ga⟩ := ofAffine_facts (based_SBP gen_based) (by rfl)
  have gc : Verify.genP.OnCurve := by
    unfold Pt.OnCurve; show Cheetah.Curve.onCurve (Pt.ofAffine Cheetah.Curve.gen).toAffine = true
    rw [ga]; exact gen_onCurve
  have gv' : Verify.genP.Valid := gv
  have ga' : Verify.genP.toAffine = Cheetah.Curve.gen := ga
  obtain ⟨Av, Ac, Aa⟩ := scal_refines gv' gc s
  obtain ⟨Bv, Bc, Ba⟩ := scal_refines pv pc chal
  rw [ga'] at Aa
  rw [pa] at Ba
  unfold Verify.recomputeR Cheetah.Schnorr.recomputeR
  rw [add_refines Av (neg_valid Bv) Ac (neg_onC Bv Bc), Aa]
  by_cases hz : (Pt.scal chal (Pt.ofAffine pk)).Z.beq F6.zero = true
  · have e1 : (Pt.neg (Pt.scal chal (Pt.ofAffine pk))).toAffine = Cheetah.Curve.id :=
      toAffine_zero (P := Pt.neg _) hz
    have e2 : Cheetah.Curve.chScal chal pk = Cheetah.Curve.id := by
      rw [← Ba]; exact toAffine_zero hz
    rw [e1, e2]
    exact chAdd_id_idn _
  · have hz' : (Pt.scal chal (Pt.ofAffine pk)).Z.beq F6.zero = false := by simpa using hz
    rw [neg_aff Bv hz', Ba]
    exact ⟨rfl, fun _ => rfl⟩

theorem inG_eq {pk : Cheetah.Pt} (hs : SBP pk) (hi : pk.inf = false)
    (hc : Cheetah.Curve.onCurve pk = true) :
    Verify.inG (Pt.ofAffine pk) = decide (Cheetah.Curve.chScal Cheetah.Curve.n pk = Cheetah.Curve.id) := by
  obtain ⟨pv, pa⟩ := ofAffine_facts hs hi
  have pc : (Pt.ofAffine pk).OnCurve := by unfold Pt.OnCurve; rw [pa]; exact hc
  obtain ⟨_, _, Sa⟩ := scal_refines pv pc Cheetah.Curve.n
  rw [pa] at Sa
  unfold Verify.inG
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← Sa]
  constructor
  · intro h; exact toAffine_zero h
  · intro h
    by_contra hne
    have hz : (Pt.scal Cheetah.Curve.n (Pt.ofAffine pk)).Z.beq F6.zero = false := by simpa using hne
    have hv := (scal_refines pv pc Cheetah.Curve.n).1
    have := (aff_facts hv hz).1
    rw [h] at this
    exact Bool.noConfusion this

theorem verifyStrict_eq (pk : Cheetah.Pt) (m : List Nat) (chal s : Nat) :
    Verify.verifyStrict pk m chal s = Cheetah.Schnorr.verifyStrict pk m chal s := by
  unfold Verify.verifyStrict Cheetah.Schnorr.verifyStrict Cheetah.Schnorr.verify
  simp only [Tip5.hashVarlen_eq]
  by_cases hP : (Cheetah.Schnorr.basedPt pk && Cheetah.Curve.onCurve pk && !pk.inf) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hP
    obtain ⟨⟨hb, hc⟩, hi⟩ := hP
    have hs := based_SBP hb
    obtain ⟨k1, k2⟩ := recompute_facts hs hi hc chal s
    rw [inG_eq hs hi hc]
    by_cases hR : (Cheetah.Schnorr.recomputeR pk chal s).inf = false
    · rw [k2 hR]
      simp only [hR, hb, hc, hi, Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_assoc, Bool.not_false]
    · have hR' : (Cheetah.Schnorr.recomputeR pk chal s).inf = true := by simpa using hR
      have hk : (Verify.recomputeR (Pt.ofAffine pk) chal s).toAffine.inf = true := k1.trans hR'
      simp [hk, hR']
  · have : (Cheetah.Schnorr.basedPt pk && Cheetah.Curve.onCurve pk && !pk.inf) = false := by simpa using hP
    simp [this]

end VP
end Wallet.Fast
