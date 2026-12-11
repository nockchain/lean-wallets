import Wallet.Bridge.Verify

/-!
# Canon (canonical form and rejections): the strict verifier accepts only canonical inputs

`verifyStrict` (Cheetah/Schnorr) additionally checks `basedPt pk` (all limbs `< p`).  Consequences, at the
*structured* level (scalars are `Nat`s, points are limb vectors):

* `verifyStrict_based`, `verifyStrict_sound'`, `verifyStrict_sound_G'`: the Bridge soundness theorems with the
  `hpk` hypothesis discharged.
* canonical form, "one accepted form per valid `(m, σ)`" means:
  - scalars: an accepted `c`, `s` are the `Nat`s in `(0, n)`, so a residue mod `n` has at most one accepted
    representative (`scalar_repr_unique`);
  - points: an accepted `pk` and the recomputed `R` are *finite* points whose limbs are all `< p`; two such
    points denote the same Mathlib point iff they are equal as limb vectors (`pt_repr_unique`,
    `pk_repr_unique`);
  - for fixed `pk`, `m`, `c`: two accepted `s, s'` whose recomputed commitments denote the same point are equal
    (`accepted_s_unique`).  NOTE: `s` is *not* determined by `(pk, m, c)` alone without a collision-resistance
    assumption on the challenge hash, since `R` depends on `s` and so does the hash input; what is proved
    is that the (R, s) pair is in bijection (`R = s·G - c·pk`, `G` of exact order `n`).
  Byte-level (atom / jam) canonicity is not treated here.
* canonical rejections: `verifyStrict_rejects_*`.
-/

set_option autoImplicit false

namespace Wallet.Canon

open Wallet.Cheetah (Pt)
open Wallet.Cheetah.Schnorr
open Wallet.Cheetah.Curve (chAdd chNeg chScal onCurve)
open Wallet.Bridge
open NockchainTx.Cheetah NockchainTx.Canonical.V1

/-! ## `based` check discharges the Bridge hypothesis -/

theorem basedF6_iff (f : Wallet.Cheetah.F6) :
    basedF6 f = true ↔ (conv f).based NockchainTx.Cheetah.prime = true := by
  simp [basedF6, conv, Belt6.based, NockchainTx.Cheetah.prime,
    NockchainTx.Tip5.prime, Wallet.Cheetah.p, and_assoc]
  all_goals first | exact Iff.rfl | omega

theorem basedPt_iff (P : Pt) :
    basedPt P = true ↔ (convPt P).based NockchainTx.Cheetah.prime = true := by
  rw [NockchainTx.Cheetah.affine_based_iff, basedPt, Bool.and_eq_true, basedF6_iff, basedF6_iff]
  rfl

private theorem strict_parts {pk : Pt} {m : List Nat} {c s : Nat}
    (hv : verifyStrict pk m c s = true) :
    basedPt pk = true ∧ onCurve pk = true ∧ pk.inf = false ∧ chScal Wallet.Cheetah.Curve.n pk =
      Wallet.Cheetah.Curve.id ∧ (recomputeR pk c s).inf = false ∧ verify pk m c s = true := by
  simp only [verifyStrict, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hv
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem verifyStrict_based {pk : Pt} {m : List Nat} {c s : Nat}
    (hv : verifyStrict pk m c s = true) : (convPt pk).based NockchainTx.Cheetah.prime = true :=
  (basedPt_iff pk).1 (strict_parts hv).1

theorem verifyStrict_sound' {pk : Pt} {m : List Nat} {c s : Nat}
    (hv : Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true) :
    Valid pk ∧ toPoint pk ≠ 0 ∧ Wallet.Cheetah.Curve.n • toPoint pk = 0 ∧
      0 < c ∧ c < Wallet.Cheetah.Curve.n ∧ 0 < s ∧ s < Wallet.Cheetah.Curve.n ∧
      toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) ≠ 0 ∧
      s • generatorCurvePoint =
        toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) + c • toPoint pk ∧
      c = Wallet.Cheetah.Schnorr.truncGOrder (Wallet.Tip5.hashVarlen
        ((Wallet.Instance.pointLimbs (toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s))).map
            Fin.val ++ (Wallet.Instance.pointLimbs (toPoint pk)).map Fin.val ++ m)) :=
  verifyStrict_sound (verifyStrict_based hv) hv

theorem verifyStrict_sound_G' {pk : Pt} {m : List Nat} {c s : Nat}
    (hv : Wallet.Cheetah.Schnorr.verifyStrict pk m c s = true)
    (hG : toPoint pk ∈ AddSubgroup.zmultiples generatorCurvePoint) :
    ∃ r : Wallet.Instance.G, (r : CheetahCurveAffine.Point) =
        toPoint (Wallet.Cheetah.Schnorr.recomputeR pk c s) ∧ r ≠ 0 ∧
      (s : ZMod Wallet.Cheetah.Curve.n) • Wallet.Instance.g =
        r + (c : ZMod Wallet.Cheetah.Curve.n) • (⟨toPoint pk, hG⟩ : Wallet.Instance.G) ∧
      c = Wallet.Cheetah.Schnorr.truncGOrder (Wallet.Tip5.hashVarlen
        ((Wallet.Instance.ptLimbs r).map Fin.val ++
          (Wallet.Instance.ptLimbs ⟨toPoint pk, hG⟩).map Fin.val ++ m)) :=
  verifyStrict_sound_G (verifyStrict_based hv) hv hG

/-! ## One accepted form -/

/-- Accepted scalars `c`, `s` lie strictly between `0` and `n`. -/
theorem verifyStrict_scalars {pk : Pt} {m : List Nat} {c s : Nat}
    (hv : verifyStrict pk m c s = true) :
    0 < c ∧ c < Wallet.Cheetah.Curve.n ∧ 0 < s ∧ s < Wallet.Cheetah.Curve.n := by
  obtain ⟨-, -, -, -, -, h⟩ := strict_parts hv
  simp only [Wallet.Cheetah.Schnorr.verify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- A residue mod `n` has at most one representative in `[0, n)`. -/
theorem scalar_repr_unique {a b : Nat} (ha : a < Wallet.Cheetah.Curve.n)
    (hb : b < Wallet.Cheetah.Curve.n) (h : a ≡ b [MOD Wallet.Cheetah.Curve.n]) : a = b := by
  have := h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- Two valid finite points with the same Mathlib point are equal as limb vectors. -/
theorem pt_repr_unique {P Q : Pt} (hP : Valid P) (hQ : Valid Q) (hPi : P.inf = false)
    (hQi : Q.inf = false) (h : toPoint P = toPoint Q) : P = Q := by
  have hx := xy_eq_pointLimbs hP hPi
  have hy := xy_eq_pointLimbs hQ hQi
  rw [h, ← hy] at hx
  obtain ⟨⟨a0, a1, a2, a3, a4, a5⟩, ⟨b0, b1, b2, b3, b4, b5⟩, i⟩ := P
  obtain ⟨⟨c0, c1, c2, c3, c4, c5⟩, ⟨d0, d1, d2, d3, d4, d5⟩, j⟩ := Q
  simp only [xy, Wallet.Cheetah.F6.toList] at hx
  simp only at hPi hQi
  simp_all

/-- An accepted public key has a unique accepted representation of its point. -/
theorem pk_repr_unique {pk pk' : Pt} {m m' : List Nat} {c s c' s' : Nat}
    (hv : verifyStrict pk m c s = true) (hv' : verifyStrict pk' m' c' s' = true)
    (h : toPoint pk = toPoint pk') : pk = pk' := by
  obtain ⟨hval, -⟩ := verifyStrict_sound' hv
  obtain ⟨hval', -⟩ := verifyStrict_sound' hv'
  exact pt_repr_unique hval hval' (strict_parts hv).2.2.1 (strict_parts hv').2.2.1 h

/-- Fixed `pk`, `m`, `c`: two accepted `s, s'` that recompute the same commitment point are equal.
(`s` itself is not determined by `(pk, m, c)` without collision resistance of the challenge hash.) -/
theorem accepted_s_unique {pk : Pt} {m : List Nat} {c s s' : Nat}
    (hv : verifyStrict pk m c s = true) (hv' : verifyStrict pk m c s' = true)
    (hR : toPoint (recomputeR pk c s) = toPoint (recomputeR pk c s')) : s = s' := by
  obtain ⟨-, -, -, -, -, -, -, -, heq, -⟩ := verifyStrict_sound' hv
  obtain ⟨-, -, -, -, -, -, -, -, heq', -⟩ := verifyStrict_sound' hv'
  obtain ⟨-, -, -, hs⟩ := verifyStrict_scalars hv
  obtain ⟨-, -, -, hs'⟩ := verifyStrict_scalars hv'
  rw [hR, ← heq'] at heq
  have hm := (nsmul_eq_nsmul_iff_modEq (x := generatorCurvePoint)).1 heq
  rw [NockchainTx.Cheetah.generator_exact_order] at hm
  exact scalar_repr_unique hs hs' hm

/-- Same, with the commitments equal as limb vectors. -/
theorem accepted_s_unique_of_R_eq {pk : Pt} {m : List Nat} {c s s' : Nat}
    (hv : verifyStrict pk m c s = true) (hv' : verifyStrict pk m c s' = true)
    (hR : recomputeR pk c s = recomputeR pk c s') : s = s' :=
  accepted_s_unique hv hv' (by rw [hR])

/-! ## canonical rejections -/

theorem verifyStrict_rejects_noncanonical_pk {pk : Pt} {m : List Nat} {c s : Nat}
    (h : basedPt pk = false) : verifyStrict pk m c s = false := by
  simp [verifyStrict, h]

theorem verifyStrict_rejects_id_pk {m : List Nat} {c s : Nat} :
    verifyStrict Wallet.Cheetah.Curve.id m c s = false := by
  simp [verifyStrict, Wallet.Cheetah.Curve.id]

theorem verifyStrict_rejects_inf_pk {pk : Pt} {m : List Nat} {c s : Nat} (h : pk.inf = true) :
    verifyStrict pk m c s = false := by
  simp [verifyStrict, h]

theorem verifyStrict_rejects_offcurve {pk : Pt} {m : List Nat} {c s : Nat}
    (h : onCurve pk = false) : verifyStrict pk m c s = false := by
  simp [verifyStrict, h]

/-- `verifyStrict` rejects a public key that is not `n`-torsion (`[n] pk ≠ O`). Despite the name, this is
"not n-torsion ⇒ reject"; it equals "not in ⟨G⟩ ⇒ reject" only once n-torsion = ⟨G⟩ is proved (open
question 10: needs n² ∤ #E, via the Weil pairing or a point count). -/
theorem verifyStrict_rejects_not_in_G {pk : Pt} {m : List Nat} {c s : Nat}
    (h : chScal Wallet.Cheetah.Curve.n pk ≠ Wallet.Cheetah.Curve.id) :
    verifyStrict pk m c s = false := by
  simp [verifyStrict, h]

theorem verifyStrict_rejects_R_id {pk : Pt} {m : List Nat} {c s : Nat}
    (h : (recomputeR pk c s).inf = true) : verifyStrict pk m c s = false := by
  simp [verifyStrict, h]

end Wallet.Canon
