import Wallet.Cheetah.SchnorrV2
import Wallet.Canon.Canon
import Wallet.Followup2.SignTie2
import Wallet.Fast.CurveAlg

/-!
# v2 signatures verify under the unchanged `verifyStrict`

`SchnorrV2.signBody` is the signer after its nonce, shared by the deployed `sign` (v1 nonce,
`SchnorrV2.sign_eq_signBody`) and the opt-in `signV2` (v2 nonce). Proved here, through the Mathlib
curve bridge (`Wallet.Bridge`):

* `signBody_verifies`: for a key `0 < sk < n` with `pk = chScal sk gen` and any nonce `< n`, every
  output `(c, s)` of `signBody` is accepted by `verifyStrict pk m c s` (the strict verifier: based
  limbs, on the curve, `pk ≠ O`, `[n] pk = O` as data, `R ≠ O`, ranges, challenge equation);
* `signV2_verifies`: whenever `sign`'s key guards pass (`skOf skBelts = some sk`), every `signV2`
  output verifies under `verifyStrict` at `chScal sk gen`. So v2 needs no verifier change (no fork);
* `sign_verifies`: the same for the deployed v1 `sign` (by the same body).

Supporting facts: `onCurve_of_valid` (a denoted point passes the executable `onCurve`),
`chScalAux_inf` (an infinite output of the double-and-add loop is the literal `id`).
-/

set_option autoImplicit false

namespace Wallet.Bridge.SignV2

open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Cheetah.Schnorr Wallet.Cheetah.SchnorrV2
open Wallet.Bridge NockchainTx.Cheetah

/-! ## Executable facts about the curve loop -/

theorem chDouble_inf (P : Pt) : (chDouble P).inf = true → chDouble P = Curve.id := by
  unfold chDouble
  split_ifs
  · intro _; rfl
  · intro _; rfl
  · intro h
    have e : (chDoubleUnsafe P).inf = false := rfl
    rw [e] at h; cases h

theorem chAdd_inf {P Q : Pt} (hP : P.inf = true → P = Curve.id) (hQ : Q.inf = true → Q = Curve.id) :
    (chAdd P Q).inf = true → chAdd P Q = Curve.id := by
  unfold chAdd
  split_ifs
  · exact hQ
  · exact hP
  · intro _; rfl
  · exact chDouble_inf P
  · intro h
    have e : (chAddUnsafe P Q).inf = false := rfl
    rw [e] at h; cases h

/-- An output of the double-and-add loop at infinity is the literal identity `id`. -/
theorem chScalAux_inf (k : Nat) : ∀ (acc P : Pt), (acc.inf = true → acc = Curve.id) →
    (P.inf = true → P = Curve.id) → (chScalAux k acc P).inf = true → chScalAux k acc P = Curve.id := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro acc P ha hp
    rw [chScalAux]
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceDIte]
      exact ha
    · simp only [h0, ↓reduceDIte]
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num)
      refine ih _ hlt _ _ ?_ (chDouble_inf P)
      split_ifs
      · exact ha
      · exact chAdd_inf ha hp

/-! ## Denoted points -/

theorem toPoint_eq_zero_of_inf {P : Pt} (hv : Valid P) (h : P.inf = true) : toPoint P = 0 := by
  obtain ⟨_, hrel⟩ := curveRel_toPoint hv
  have h' : (convPt P).inf = true := h
  simpa [h'] using hrel

theorem basedPt_of_valid {P : Pt} (hv : Valid P) : basedPt P = true :=
  (Wallet.Canon.basedPt_iff P).2 (curveRel_toPoint hv).1

theorem SB_of_basedF6 {f : Wallet.Cheetah.F6} (h : basedF6 f = true) : Wallet.Fast.FB.SB f := by
  unfold basedF6 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- A denoted point passes the executable `onCurve` (the converse of `equation_of_onCurve`). -/
theorem onCurve_of_valid {P : Pt} (hv : Valid P) : onCurve P = true := by
  have hb := basedPt_of_valid hv
  unfold basedPt at hb
  simp only [Bool.and_eq_true] at hb
  rw [Wallet.Fast.CP.onCurve_iff (SB_of_basedF6 hb.1) (SB_of_basedF6 hb.2)]
  cases hinf : P.inf
  · right
    obtain ⟨_, hrel⟩ := curveRel_toPoint hv
    have hinf' : (convPt P).inf = false := hinf
    simp only [hinf', Bool.false_eq_true, ↓reduceIte] at hrel
    obtain ⟨hns, -⟩ := hrel
    have he := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at he
    simp only [CheetahCurveAffine, cheetahCurve, convPt] at he
    simp only [Wallet.Fast.CP.bE, Wallet.Fast.FB.ev, conv_b, toExt_curveB]
    linear_combination he
  · left; rfl

theorem chScal_gen_ne_inf {k : Nat} (hk0 : 0 < k) (hkn : k < n) : (chScal k gen).inf = false := by
  have hv : (k : ZMod n).val = k := ZMod.val_natCast_of_lt hkn
  have hne : (k : ZMod n) ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hv; omega
  have h := Wallet.Followup2.chScal_ne_inf (k : ZMod n) hne
  rwa [hv] at h

/-! ## The signer body verifies -/

/-- **Every output of the signer body verifies under `verifyStrict`**, for a key `0 < sk < n`,
`pk = chScal sk gen` and any nonce `< n`. -/
theorem signBody_verifies {sk : Nat} (hsk0 : 0 < sk) (hskn : sk < n) (m : List Nat)
    {nonce c s : Nat} (hnonce : nonce < n) (h : signBody sk (chScal sk gen) m nonce = some (c, s)) :
    verifyStrict (chScal sk gen) m c s = true := by
  simp only [signBody] at h
  split_ifs at h with h0 hc hs0
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hcdef, hsdef⟩ := h
  rw [hcdef] at hc hsdef hs0
  rw [hsdef] at hs0
  have hn0 : 0 < n := Wallet.Refine.n_pos
  have hvpk : Valid (chScal sk gen) := valid_chScal sk valid_gen
  have hpki : (chScal sk gen).inf = false := chScal_gen_ne_inf hsk0 hskn
  have hvR : Valid (recomputeR (chScal sk gen) c s) :=
    valid_chAdd (valid_chScal s valid_gen) (valid_chNeg (valid_chScal c hvpk))
  have hRi : (chScal nonce gen).inf = false := chScal_gen_ne_inf (Nat.pos_of_ne_zero h0) hnonce
  -- the recomputed commitment is the signer's `R`, in the group
  have hReq : toPoint (recomputeR (chScal sk gen) c s) = toPoint (chScal nonce gen) := by
    rw [recomputeR, toPoint_chAdd (valid_chScal s valid_gen) (valid_chNeg (valid_chScal c hvpk)),
      toPoint_chNeg (valid_chScal c hvpk), toPoint_chScal c hvpk, toPoint_chScal_gen s,
      toPoint_chScal_gen nonce, toPoint_chScal_gen sk, ← AddSubgroup.coe_nsmul,
      ← AddSubgroup.coe_neg, ← AddSubgroup.coe_add]
    apply congrArg Subtype.val
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), smul_smul, ← neg_smul, ← add_smul]
    congr 1
    rw [← hsdef, ZMod.natCast_mod]
    push_cast
    ring
  have hR'i : (recomputeR (chScal sk gen) c s).inf = false := by
    by_contra hne
    have ht : (recomputeR (chScal sk gen) c s).inf = true := by simpa using hne
    apply toPoint_ne_zero (valid_chScal nonce valid_gen) hRi
    rw [← hReq]
    exact toPoint_eq_zero_of_inf hvR ht
  have hReq' : recomputeR (chScal sk gen) c s = chScal nonce gen :=
    Wallet.Canon.pt_repr_unique hvR (valid_chScal nonce valid_gen) hR'i hRi hReq
  -- `[n] pk = O`, as data
  have hn : chScal n (chScal sk gen) = Curve.id := by
    have hinfn : (chScal n (chScal sk gen)).inf = true := by
      by_contra hne
      have hf : (chScal n (chScal sk gen)).inf = false := by simpa using hne
      apply toPoint_ne_zero (valid_chScal n hvpk) hf
      rw [toPoint_chScal n hvpk, toPoint_chScal_gen sk, ← AddSubgroup.coe_nsmul,
        Wallet.Instance.n_nsmul]
      rfl
    exact chScalAux_inf n Curve.id (chScal sk gen) (fun _ => rfl)
      (fun h => absurd h (by rw [hpki]; decide)) hinfn
  have hcn : c < n := by rw [← hcdef]; unfold truncGOrder; exact Nat.mod_lt _ hn0
  have hsn : s < n := by rw [← hsdef]; exact Nat.mod_lt _ hn0
  have hc0 : 0 < c := Nat.pos_of_ne_zero hc
  have hs0' : 0 < s := Nat.pos_of_ne_zero hs0
  have hchal : c = truncGOrder (Wallet.Tip5.hashVarlen
      (xy (recomputeR (chScal sk gen) c s) ++ xy (chScal sk gen) ++ m)) := by
    rw [hReq', hcdef]
  unfold verifyStrict Wallet.Cheetah.Schnorr.verify
  simp only [basedPt_of_valid hvpk, onCurve_of_valid hvpk, hpki, decide_eq_true hn, hR'i,
    decide_eq_true hc0, decide_eq_true hcn, decide_eq_true hs0', decide_eq_true hsn,
    decide_eq_true hchal, Bool.not_false, Bool.and_self]

/-- `sign`'s key guards give a scalar in `(0, n)`. -/
theorem skOf_spec {skBelts : List Nat} {sk : Nat} (h : skOf skBelts = some sk) : 0 < sk ∧ sk < n := by
  simp only [skOf] at h
  split_ifs at h with h1 h2
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨Nat.pos_of_ne_zero h2.1, h2.2⟩

theorem nonceV2_lt (pk : Pt) (m skBelts : List Nat) : nonceV2 pk m skBelts < n := by
  unfold nonceV2
  exact Nat.mod_lt _ Wallet.Refine.n_pos

/-- **v2 signatures verify under the unchanged strict verifier.** Whenever `sign`'s key guards pass
(`skOf skBelts = some sk`), every output `(c, s)` of `signV2 skBelts m` is accepted by
`verifyStrict (chScal sk gen) m c s`. -/
theorem signV2_verifies {skBelts m : List Nat} {sk c s : Nat} (hsk : skOf skBelts = some sk)
    (h : signV2 skBelts m = some (c, s)) : verifyStrict (chScal sk gen) m c s = true := by
  rw [signV2_of_skOf hsk] at h
  exact signBody_verifies (skOf_spec hsk).1 (skOf_spec hsk).2 m (nonceV2_lt _ _ _) h

/-- The same for the deployed v1 signer `sign`. -/
theorem sign_verifies {skBelts m : List Nat} {sk c s : Nat} (hsk : skOf skBelts = some sk)
    (h : sign skBelts m = some (c, s)) : verifyStrict (chScal sk gen) m c s = true := by
  rw [sign_eq_signBody, hsk] at h
  refine signBody_verifies (skOf_spec hsk).1 (skOf_spec hsk).2 m ?_ h
  unfold truncGOrder
  exact Nat.mod_lt _ Wallet.Refine.n_pos

end Wallet.Bridge.SignV2
