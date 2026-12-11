import NockchainTx.CheetahField

/-!
# Jacobian/affine coordinate correspondence (GAP-008 items 3–5)

The pinned sources (`ztd/three.hoon` `ch-add`/`ch-double`/`ch-scal`/`verify` and the
`nockchain-math` jet) compute in affine coordinates; `NockchainTx.Cheetah.Point` is the Lean
model's Jacobian evaluator.  This module proves the two agree on the *admitted* domain: every based
input, including off-curve points, with the Jacobian `none` matching exactly the affine
zero-denominator bail.

`Represents p a` says the Jacobian point `p` denotes the affine point `a`: `Z = 0` denotes any
affine point flagged infinite (whatever coordinates it carries), and `Z ≠ 0` denotes
`(X / Z², Y / Z³)`.  No curve equation is used anywhere; the correspondence is a rational identity
in the field `Ext` proved in `CheetahField`.

The low-level verifier theorem in this module carries one hypothesis: the generator multiple
`sig · G` is finite.  When it is infinite, pinned Hoon hashes the coordinates carried by the
negated other summand, which need not be canonical, while the Jacobian evaluator canonicalises
infinity. `CheetahOrder` proves the generator has exact order `groupOrder`, discharges the
hypothesis for every canonical signature scalar, and publishes unconditional verifier and batch
theorems. Keeping the conditional core here makes the coordinate proof independent of the curve
equation and generator-order proof.
-/
-- Modified from the original: ported from Lean/Mathlib v4.31 to v4.35 (proof scripts only).

namespace NockchainTx.Cheetah

open NockchainTx.Canonical.V1

/-! ## Except helpers -/

theorem except_bind_ok {α β : Type} (v : α) (f : α → Except ArithmeticError β) :
    (Except.ok v >>= f) = f v := rfl

theorem except_bind_error {α β : Type} (e : ArithmeticError) (f : α → Except ArithmeticError β) :
    (Except.error e >>= f) = Except.error e := rfl

/-! ## Closed forms of the affine reference -/

theorem affine_doubleWith_eq (inverse : Affine.Inverse) (a : AffinePoint) :
    Affine.doubleWith inverse a =
      if a.inf || a.y = F6.zero then .ok Affine.identity
      else if F6.scale 2 a.y = F6.zero then .error .divisionByZero
      else
        let slope := ((F6.scale 3 (F6.square a.x)).add F6.one).mul (inverse (F6.scale 2 a.y))
        let x := slope.square.sub (F6.scale 2 a.x)
        .ok { x, y := (slope.mul (F6.sub a.x x)).sub a.y, inf := false } := by
  unfold Affine.doubleWith Affine.divWith
  split_ifs <;> rfl

theorem affine_addWith_eq (inverse : Affine.Inverse) (a b : AffinePoint) :
    Affine.addWith inverse a b =
      if a.inf then .ok b
      else if b.inf then .ok a
      else if a = Affine.neg b then .ok Affine.identity
      else if a = b then Affine.doubleWith inverse a
      else if F6.sub a.x b.x = F6.zero then .error .divisionByZero
      else
        let slope := (F6.sub a.y b.y).mul (inverse (F6.sub a.x b.x))
        let x := slope.square.sub (F6.add a.x b.x)
        .ok { x, y := (slope.mul (F6.sub a.x x)).sub a.y, inf := false } := by
  unfold Affine.addWith Affine.divWith
  split_ifs <;> rfl

/-! ## Based points -/

theorem zero_based : F6.zero.based prime = true := by
  simp [Belt6.based, F6.zero, prime_pos]

theorem affine_based_iff (a : AffinePoint) :
    a.based prime = true ↔ a.x.based prime = true ∧ a.y.based prime = true := by
  simp [SchnorrPubkey.based]

/-- All three Jacobian coordinates are reduced. -/
def Point.Based (p : Point) : Prop :=
  p.x.based prime = true ∧ p.y.based prime = true ∧ p.z.based prime = true

theorem infinity_based : Point.infinity.Based := ⟨zero_based, one_based, zero_based⟩

theorem identity_based : Affine.identity.based prime = true := by
  simp [SchnorrPubkey.based, Affine.identity, zero_based, one_based]

theorem affine_neg_based {a : AffinePoint} (ha : a.based prime = true) :
    (Affine.neg a).based prime = true := by
  rw [affine_based_iff] at ha ⊢
  exact ⟨ha.1, neg_based _⟩

theorem point_neg_based {p : Point} (hp : p.Based) : p.neg.Based :=
  ⟨hp.1, neg_based _, hp.2.2⟩

theorem ofAffine_based {a : AffinePoint} (ha : a.based prime = true) : (Point.ofAffine a).Based := by
  rw [affine_based_iff] at ha
  unfold Point.ofAffine
  split_ifs
  · exact infinity_based
  · exact ⟨ha.1, ha.2, one_based⟩

theorem double_based (p : Point) : p.double.Based := by
  unfold Point.double
  split_ifs
  · exact infinity_based
  · exact ⟨sub_based _ _, sub_based _ _, scale_based _ _⟩

theorem generator_based : generator.based prime = true := by decide +kernel

/-- Limb equality of based vectors is field equality. -/
theorem based_eq_iff {u v : F6} (hu : u.based prime = true) (hv : v.based prime = true) :
    u = v ↔ toExt u = toExt v :=
  ⟨fun h => h ▸ rfl, eq_of_toExt_eq hu hv⟩

theorem two_ne_zero_ext : (2 : Ext) ≠ 0 := by
  intro h
  have hscale : toExt (F6.scale 2 F6.one) = 0 := by
    rw [toExt_scale, toExt_one, Nat.cast_ofNat, h, zero_mul]
  have := (toExt_eq_zero_iff (scale_based _ _)).1 hscale
  have h0 := congrArg Belt6.limb0 this
  simp [F6.scale, F6.one, F6.zero, F6.mulB, prime_eq] at h0

theorem toExt_fermatInverse {v : F6} (hv : toExt v ≠ 0) :
    toExt (Affine.fermatInverse v) = (toExt v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← toExt_mul]
  exact toExt_fermatInverse_mul hv

/-! ## The representation relation -/

/-- `p` denotes `a`.  `Z = 0` denotes every affine point flagged infinite, whatever coordinates it
carries; `Z ≠ 0` denotes the finite point `(X / Z², Y / Z³)`. -/
def Represents (p : Point) (a : AffinePoint) : Prop :=
  if a.inf = true then toExt p.z = 0
  else toExt p.z ≠ 0 ∧ toExt a.x * toExt p.z ^ 2 = toExt p.x ∧ toExt a.y * toExt p.z ^ 3 = toExt p.y

/-- The loop invariant: both sides based and related. -/
def Rel (p : Point) (a : AffinePoint) : Prop :=
  p.Based ∧ a.based prime = true ∧ Represents p a

/-- Jacobian `none` is exactly the affine zero-denominator bail; successes are related. -/
def ResultRel : Option Point → Affine.Result AffinePoint → Prop
  | some r, .ok c => Rel r c
  | none, .error _ => True
  | _, _ => False

theorem represents_of_inf {p : Point} {a : AffinePoint} (h : Represents p a) (ha : a.inf = true) :
    toExt p.z = 0 := by
  unfold Represents at h
  rwa [if_pos ha] at h

theorem represents_of_finite {p : Point} {a : AffinePoint} (h : Represents p a)
    (ha : a.inf = false) :
    toExt p.z ≠ 0 ∧ toExt a.x * toExt p.z ^ 2 = toExt p.x ∧ toExt a.y * toExt p.z ^ 3 = toExt p.y := by
  unfold Represents at h
  rwa [if_neg (by simp [ha])] at h

theorem represents_infinity {a : AffinePoint} (ha : a.inf = true) :
    Represents Point.infinity a := by
  unfold Represents
  rw [if_pos ha]
  exact toExt_zero

theorem rel_infinity_identity : Rel Point.infinity Affine.identity :=
  ⟨infinity_based, identity_based, represents_infinity rfl⟩

theorem rel_ofAffine {a : AffinePoint} (ha : a.based prime = true) : Rel (Point.ofAffine a) a := by
  refine ⟨ofAffine_based ha, ha, ?_⟩
  unfold Point.ofAffine Represents
  cases hinf : a.inf
  · simp only [Bool.false_eq_true, ↓reduceIte, toExt_one]
    exact ⟨one_ne_zero, by ring, by ring⟩
  · simp only [↓reduceIte, Point.infinity, toExt_zero]

theorem rel_neg {p : Point} {a : AffinePoint} (h : Rel p a) : Rel p.neg (Affine.neg a) := by
  obtain ⟨hp, ha, hpa⟩ := h
  refine ⟨point_neg_based hp, affine_neg_based ha, ?_⟩
  unfold Represents at hpa ⊢
  simp only [Affine.neg, Point.neg]
  by_cases hinf : a.inf = true
  · simp only [hinf, ↓reduceIte] at hpa ⊢
    simpa using hpa
  · simp only [hinf, ↓reduceIte] at hpa ⊢
    obtain ⟨hz, hx, hy⟩ := hpa
    refine ⟨hz, hx, ?_⟩
    rw [toExt_neg, toExt_neg, neg_mul, hy]

/-- The z-coordinate of a based point vanishes as a limb vector iff the affine side is infinite. -/
theorem rel_z_zero_iff {p : Point} {a : AffinePoint} (h : Rel p a) :
    p.z = F6.zero ↔ a.inf = true := by
  obtain ⟨hp, _, hpa⟩ := h
  rw [← toExt_eq_zero_iff hp.2.2]
  cases hinf : a.inf
  · simp only [Bool.false_eq_true, iff_false]
    exact (represents_of_finite hpa hinf).1
  · simp only [iff_true]
    exact represents_of_inf hpa hinf

/-! ## Doubling -/

theorem rel_double {p : Point} {a : AffinePoint} (h : Rel p a) :
    ∃ b, Affine.doubleWith Affine.fermatInverse a = .ok b ∧ Rel p.double b := by
  obtain ⟨hp, ha, hpa⟩ := h
  have hzero := rel_z_zero_iff ⟨hp, ha, hpa⟩
  rw [affine_doubleWith_eq]
  cases hinf : a.inf
  · have hzl : p.z ≠ F6.zero := fun e => by simp [hinf] at hzero; exact hzero e
    obtain ⟨hz, hx, hy⟩ := represents_of_finite hpa hinf
    have hax : a.x.based prime = true := ((affine_based_iff a).1 ha).1
    have hay : a.y.based prime = true := ((affine_based_iff a).1 ha).2
    by_cases hy0 : a.y = F6.zero
    · have hpy : p.y = F6.zero := by
        rw [based_eq_iff hp.2.1 zero_based, toExt_zero, ← hy, hy0, toExt_zero, zero_mul]
      refine ⟨Affine.identity, by simp [hy0], ?_⟩
      unfold Point.double
      rw [if_pos (by simp [hpy])]
      exact rel_infinity_identity
    · have hayf : toExt a.y ≠ 0 := fun e => hy0 ((toExt_eq_zero_iff hay).1 e)
      have hpy : p.y ≠ F6.zero := by
        intro e
        have := (toExt_eq_zero_iff hp.2.1).2 e
        rw [← hy] at this
        exact hayf ((mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hz))
      have h2 := two_ne_zero_ext
      have hden : F6.scale 2 a.y ≠ F6.zero := by
        intro e
        have := (toExt_eq_zero_iff (scale_based _ _)).2 e
        rw [toExt_scale, Nat.cast_ofNat] at this
        exact mul_ne_zero h2 hayf this
      have hdenf : toExt (F6.scale 2 a.y) ≠ 0 := fun e => hden ((toExt_eq_zero_iff (scale_based _ _)).1 e)
      refine ⟨_, by rw [if_neg (by simp [hy0]), if_neg hden], ?_⟩
      refine ⟨double_based p, ?_, ?_⟩
      · rw [affine_based_iff]
        exact ⟨sub_based _ _, sub_based _ _⟩
      · unfold Point.double
        rw [if_neg (by simp [hzl, hpy])]
        unfold Represents
        simp only [Bool.false_eq_true, ↓reduceIte, toExt_sub, toExt_add, toExt_mul, toExt_square,
          toExt_scale, toExt_one, Nat.cast_ofNat, toExt_fermatInverse hdenf]
        rw [← hx, ← hy]
        refine ⟨?_, ?_, ?_⟩
        · exact mul_ne_zero h2 (mul_ne_zero (mul_ne_zero hayf (pow_ne_zero _ hz)) hz)
        · field_simp
          ring
        · field_simp
          ring
  · have hz : p.z = F6.zero := hzero.2 hinf
    refine ⟨Affine.identity, by simp, ?_⟩
    unfold Point.double
    rw [if_pos (by simp [hz])]
    exact rel_infinity_identity

/-! ## Addition -/

theorem rel_add {p q : Point} {a b : AffinePoint} (h1 : Rel p a) (h2 : Rel q b) :
    ResultRel (p.add? q) (Affine.addWith Affine.fermatInverse a b) := by
  have hz1 := rel_z_zero_iff h1
  have hz2 := rel_z_zero_iff h2
  obtain ⟨hp, ha, hpa⟩ := h1
  obtain ⟨hq, hb, hqb⟩ := h2
  rw [affine_addWith_eq]
  cases hainf : a.inf
  · cases hbinf : b.inf
    · -- both finite
      have hzl1 : p.z ≠ F6.zero := fun e => by simp [hainf] at hz1; exact hz1 e
      have hzl2 : q.z ≠ F6.zero := fun e => by simp [hbinf] at hz2; exact hz2 e
      obtain ⟨hz1f, hx1, hy1⟩ := represents_of_finite hpa hainf
      obtain ⟨hz2f, hx2, hy2⟩ := represents_of_finite hqb hbinf
      have hax : a.x.based prime = true := ((affine_based_iff a).1 ha).1
      have hay : a.y.based prime = true := ((affine_based_iff a).1 ha).2
      have hbx : b.x.based prime = true := ((affine_based_iff b).1 hb).1
      have hby : b.y.based prime = true := ((affine_based_iff b).1 hb).2
      have h2 := two_ne_zero_ext
      have hZ12 : toExt p.z ^ 2 * toExt q.z ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hz1f) (pow_ne_zero _ hz2f)
      have hZ13 : toExt p.z ^ 3 * toExt q.z ^ 3 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hz1f) (pow_ne_zero _ hz2f)
      -- the Jacobian branch conditions in field terms
      have hu : F6.mul p.x (F6.square q.z) = F6.mul q.x (F6.square p.z) ↔ toExt a.x = toExt b.x := by
        rw [based_eq_iff (mul_based _ _) (mul_based _ _), toExt_mul, toExt_mul, toExt_square,
          toExt_square, ← hx1, ← hx2]
        constructor
        · intro h
          exact mul_right_cancel₀ hZ12 (by linear_combination h)
        · intro h
          rw [h]
          ring
      have hsneg : F6.mul p.y (F6.mul q.z (F6.square q.z)) =
          F6.neg (F6.mul q.y (F6.mul p.z (F6.square p.z))) ↔ toExt a.y = -toExt b.y := by
        rw [based_eq_iff (mul_based _ _) (neg_based _), toExt_neg, toExt_mul, toExt_mul, toExt_mul,
          toExt_mul, toExt_square, toExt_square, ← hy1, ← hy2]
        constructor
        · intro h
          exact mul_right_cancel₀ hZ13 (by linear_combination h)
        · intro h
          rw [h]
          ring
      have hseq : F6.mul p.y (F6.mul q.z (F6.square q.z)) =
          F6.mul q.y (F6.mul p.z (F6.square p.z)) ↔ toExt a.y = toExt b.y := by
        rw [based_eq_iff (mul_based _ _) (mul_based _ _), toExt_mul, toExt_mul, toExt_mul,
          toExt_mul, toExt_square, toExt_square, ← hy1, ← hy2]
        constructor
        · intro h
          exact mul_right_cancel₀ hZ13 (by linear_combination h)
        · intro h
          rw [h]
          ring
      -- the affine branch conditions in field terms
      have haneg : a = Affine.neg b ↔ toExt a.x = toExt b.x ∧ toExt a.y = -toExt b.y := by
        cases a; cases b
        simp only [Affine.neg, SchnorrPubkey.mk.injEq] at hainf hbinf ⊢
        rw [based_eq_iff hax hbx, based_eq_iff hay (neg_based _), toExt_neg]
        simp [hainf, hbinf]
      have haeq : a = b ↔ toExt a.x = toExt b.x ∧ toExt a.y = toExt b.y := by
        cases a; cases b
        simp only [SchnorrPubkey.mk.injEq] at hainf hbinf ⊢
        rw [based_eq_iff hax hbx, based_eq_iff hay hby]
        simp [hainf, hbinf]
      have hden : F6.sub a.x b.x = F6.zero ↔ toExt a.x = toExt b.x := by
        rw [based_eq_iff (sub_based _ _) zero_based, toExt_sub, toExt_zero, sub_eq_zero]
      simp only [Point.add?]
      rw [if_neg hzl1, if_neg hzl2, if_neg (show ¬ (false = true) by simp),
        if_neg (show ¬ (false = true) by simp)]
      by_cases hxeq : toExt a.x = toExt b.x
      · rw [if_pos (hu.2 hxeq)]
        by_cases hyneg : toExt a.y = -toExt b.y
        · rw [if_pos (hsneg.2 hyneg), if_pos (haneg.2 ⟨hxeq, hyneg⟩)]
          exact rel_infinity_identity
        · rw [if_neg (fun e => hyneg (hsneg.1 e)), if_neg (fun e => hyneg (haneg.1 e).2)]
          by_cases hyeq : toExt a.y = toExt b.y
          · rw [if_pos (hseq.2 hyeq), if_pos (haeq.2 ⟨hxeq, hyeq⟩)]
            obtain ⟨c, hc, hrel⟩ := rel_double ⟨hp, ha, hpa⟩
            rw [hc]
            exact hrel
          · rw [if_neg (fun e => hyeq (hseq.1 e)), if_neg (fun e => hyeq (haeq.1 e).2),
              if_pos (hden.2 hxeq)]
            trivial
      · rw [if_neg (fun e => hxeq (hu.1 e)), if_neg (fun e => hxeq (haneg.1 e).1),
          if_neg (fun e => hxeq (haeq.1 e).1), if_neg (fun e => hxeq (hden.1 e))]
        have hdenf : toExt (F6.sub a.x b.x) ≠ 0 := by
          rw [toExt_sub, sub_ne_zero]
          exact hxeq
        have hxne : toExt a.x - toExt b.x ≠ 0 := sub_ne_zero.2 hxeq
        have hxne' : toExt b.x - toExt a.x ≠ 0 := sub_ne_zero.2 (Ne.symm hxeq)
        refine ⟨⟨sub_based _ _, sub_based _ _, mul_based _ _⟩, ?_, ?_⟩
        · rw [affine_based_iff]
          exact ⟨sub_based _ _, sub_based _ _⟩
        · unfold Represents
          simp only [Bool.false_eq_true, ↓reduceIte, toExt_sub, toExt_add, toExt_mul, toExt_square,
            toExt_scale, Nat.cast_ofNat, toExt_fermatInverse hdenf]
          rw [← hx1, ← hy1, ← hx2, ← hy2]
          refine ⟨?_, ?_, ?_⟩
          · have : (((toExt p.z + toExt q.z) ^ 2 - toExt p.z ^ 2) - toExt q.z ^ 2) *
                (toExt b.x * toExt q.z ^ 2 * toExt p.z ^ 2 - toExt a.x * toExt p.z ^ 2 * toExt q.z ^ 2) =
                2 * toExt p.z ^ 3 * toExt q.z ^ 3 * (toExt b.x - toExt a.x) := by ring
            rw [this]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hz1f))
              (pow_ne_zero _ hz2f)) hxne'
          · field_simp
            ring
          · field_simp
            ring
    · -- right infinite: both return the left operand
      have hz : q.z = F6.zero := hz2.2 hbinf
      unfold Point.add?
      rw [if_neg (fun e => by simp [hainf] at hz1; exact hz1 e), if_pos hz,
        if_neg (show ¬ (false = true) by simp), if_pos (show true = true from rfl)]
      exact ⟨hp, ha, hpa⟩
  · -- left infinite: both return the right operand
    have hz : p.z = F6.zero := hz1.2 hainf
    unfold Point.add?
    rw [if_pos hz, if_pos (show true = true from rfl)]
    exact ⟨hq, hb, hqb⟩

/-! ## The scalar loop -/

theorem rel_scalarLoop (n : Nat) {base acc : Point} {b c : AffinePoint} (hb : Rel base b)
    (hc : Rel acc c) :
    ResultRel (Point.scalarLoop? n base acc) (Affine.scalarLoop Affine.fermatInverse n b c) := by
  induction n using Nat.strong_induction_on generalizing base acc b c with
  | _ n ih =>
    rw [Point.scalarLoop?, Affine.scalarLoop]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte]
      exact hc
    · simp only [h0, ↓reduceIte]
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num)
      obtain ⟨d, hd, hreld⟩ := rel_double hb
      by_cases heven : n % 2 = 0
      · simp only [heven, ↓reduceIte, except_bind_ok, hd]
        exact ih _ hlt hreld hc
      · simp only [heven, ↓reduceIte]
        have hstep := rel_add hc hb
        cases hjac : acc.add? base with
        | none =>
          rw [hjac] at hstep
          cases haff : Affine.addWith Affine.fermatInverse c b with
          | error e => simp only [except_bind_error]; trivial
          | ok r => rw [haff] at hstep; exact hstep.elim
        | some next =>
          rw [hjac] at hstep
          cases haff : Affine.addWith Affine.fermatInverse c b with
          | error e => rw [haff] at hstep; exact hstep.elim
          | ok r =>
            rw [haff] at hstep
            simp only [except_bind_ok, hd]
            exact ih _ hlt hreld hstep

theorem rel_scalarMul (n : Nat) {a : AffinePoint} (ha : a.based prime = true) :
    ResultRel (Point.scalarMul? n (Point.ofAffine a)) (Affine.scalarWith Affine.fermatInverse n a) :=
  rel_scalarLoop n (rel_ofAffine ha) rel_infinity_identity

/-! ## Reading a Jacobian result back -/

theorem affine?_of_ne_zero {p : Point} (hz : p.z ≠ F6.zero) :
    p.affine? = some (SchnorrPubkey.mk (F6.mul p.x (F6.square (Affine.fermatInverse p.z)))
      (F6.mul p.y (F6.mul (F6.square (Affine.fermatInverse p.z)) (Affine.fermatInverse p.z)))
      false) := by
  simp only [Point.affine?, hz, Affine.fermatInverse_boundary _ hz]
  rfl

theorem affine?_of_zero {p : Point} (hz : p.z = F6.zero) : p.affine? = some Affine.identity := by
  simp only [Point.affine?, hz]
  rfl

/-- A related finite affine point is exactly what `affine?` reads back. -/
theorem affine?_eq_of_rel {p : Point} {a : AffinePoint} (h : Rel p a) (hinf : a.inf = false) :
    p.affine? = some a := by
  obtain ⟨hp, ha, hpa⟩ := h
  have hzl : p.z ≠ F6.zero := fun e => by
    have := (rel_z_zero_iff ⟨hp, ha, hpa⟩).1 e
    simp [hinf] at this
  obtain ⟨hz, hx, hy⟩ := represents_of_finite hpa hinf
  rw [affine?_of_ne_zero hzl]
  congr 1
  cases a
  simp only at hinf hx hy
  simp only [SchnorrPubkey.mk.injEq]
  rw [affine_based_iff] at ha
  refine ⟨?_, ?_, hinf.symm⟩
  · rw [based_eq_iff (mul_based _ _) ha.1, toExt_mul, toExt_square, toExt_fermatInverse hz, ← hx]
    field_simp
  · rw [based_eq_iff (mul_based _ _) ha.2, toExt_mul, toExt_mul, toExt_square,
      toExt_fermatInverse hz, ← hy]
    field_simp

/-- A successful affine sum whose left operand is finite is canonical when infinite. -/
theorem affine_addWith_inf_canonical {inverse : Affine.Inverse} {a b c : AffinePoint}
    (ha : a.inf = false) (h : Affine.addWith inverse a b = .ok c) (hc : c.inf = true) :
    c = Affine.identity := by
  rw [affine_addWith_eq] at h
  rw [if_neg (by simp [ha])] at h
  split_ifs at h with hb hneg heq hden
  · cases h; simp [ha] at hc
  · cases h; rfl
  · rw [affine_doubleWith_eq] at h
    split_ifs at h with h1 h2
    · cases h; rfl
    · cases h; simp at hc
  · cases h; simp at hc

/-! ## The verifier -/

/-- `sig · G` is finite. `CheetahOrder.generatorMultipleFinite_of_range` discharges this for every
`0 < sig < groupOrder`. -/
def GeneratorMultipleFinite (sig : Nat) : Prop :=
  ∀ P, Affine.scalarWith Affine.fermatInverse sig generator = .ok P → P.inf = false

/-- The Jacobian verifier agrees with the pinned affine source, arithmetic bails included, on
every based input whenever the generator multiple is finite. -/
theorem verifyResult_eq_verifyWith_of_generatorMultipleFinite (pubkey : AffinePoint)
    (message : V1.Digest)
    (signature : SchnorrSignature) (hfin : GeneratorMultipleFinite (t8ToScalar signature.sig)) :
    verifyResult pubkey message signature =
      Affine.verifyWith Affine.fermatInverse pubkey message signature := by
  simp only [verifyResult, Affine.verifyWith]
  split_ifs with hbased hrange
  · rfl
  · rfl
  · have hpb : pubkey.based prime = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbased
      exact hbased.1
    have hP := rel_scalarMul (t8ToScalar signature.sig) generator_based
    have hN := rel_scalarMul (t8ToScalar signature.chal) hpb
    cases hjp : Point.scalarMul? (t8ToScalar signature.sig) (Point.ofAffine generator) with
    | none =>
      rw [hjp] at hP
      cases hap : Affine.scalarWith Affine.fermatInverse (t8ToScalar signature.sig) generator with
      | error e =>
        rw [hap] at hP
        simp only [except_bind_error]
      | ok P => rw [hap] at hP; exact hP.elim
    | some positive =>
      rw [hjp] at hP
      cases hap : Affine.scalarWith Affine.fermatInverse (t8ToScalar signature.sig) generator with
      | error e => rw [hap] at hP; exact hP.elim
      | ok P =>
        rw [hap] at hP
        simp only [except_bind_ok]
        cases hjn : Point.scalarMul? (t8ToScalar signature.chal) (Point.ofAffine pubkey) with
        | none =>
          rw [hjn] at hN
          cases han : Affine.scalarWith Affine.fermatInverse (t8ToScalar signature.chal) pubkey with
          | error e =>
            rw [han] at hN
            simp only [except_bind_error]
          | ok N => rw [han] at hN; exact hN.elim
        | some negative =>
          rw [hjn] at hN
          cases han : Affine.scalarWith Affine.fermatInverse (t8ToScalar signature.chal) pubkey with
          | error e => rw [han] at hN; exact hN.elim
          | ok N =>
            rw [han] at hN
            simp only [except_bind_ok]
            have hsum := rel_add hP (rel_neg hN)
            cases hjs : positive.add? negative.neg with
            | none =>
              rw [hjs] at hsum
              cases has : Affine.addWith Affine.fermatInverse P (Affine.neg N) with
              | error e =>
                rw [has] at hsum
                simp only [except_bind_error]
              | ok S => rw [has] at hsum; exact hsum.elim
            | some sum =>
              rw [hjs] at hsum
              cases has : Affine.addWith Affine.fermatInverse P (Affine.neg N) with
              | error e => rw [has] at hsum; exact hsum.elim
              | ok S =>
                rw [has] at hsum
                simp only [except_bind_ok]
                have hPfin : P.inf = false := hfin P hap
                cases hSinf : S.inf
                · rw [affine?_eq_of_rel hsum hSinf]
                  rfl
                · have hSid : S = Affine.identity := affine_addWith_inf_canonical hPfin has hSinf
                  have hz : sum.z = F6.zero := (rel_z_zero_iff hsum).2 hSinf
                  rw [affine?_of_zero hz, hSid]
                  rfl

/-- Acceptance projection of the same correspondence. -/
theorem verify_eq_rejectOnError_verifyWith_of_generatorMultipleFinite (pubkey : AffinePoint)
    (message : V1.Digest)
    (signature : SchnorrSignature) (hfin : GeneratorMultipleFinite (t8ToScalar signature.sig)) :
    verify pubkey message signature =
      rejectOnError (Affine.verifyWith Affine.fermatInverse pubkey message signature) := by
  rw [verify, verifyResult_eq_verifyWith_of_generatorMultipleFinite pubkey message signature hfin]

/-- The ordered batch agrees job by job under the same hypothesis. -/
theorem batchVerifyResult_eq_batchWith_of_generatorMultipleFinite (jobs : List SignatureJob)
    (hfin : ∀ job ∈ jobs, GeneratorMultipleFinite (t8ToScalar job.signature.sig)) :
    batchVerifyResult jobs = Affine.batchWith Affine.fermatInverse jobs := by
  unfold batchVerifyResult Affine.batchWith
  induction jobs with
  | nil => rfl
  | cons job rest ih =>
    simp only [allResults]
    rw [verifyResult_eq_verifyWith_of_generatorMultipleFinite job.pubkey job.message job.signature
      (hfin job (by simp))]
    cases Affine.verifyWith Affine.fermatInverse job.pubkey job.message job.signature with
    | error e => rfl
    | ok valid =>
      cases valid
      · rfl
      · exact ih (fun j hj => hfin j (by simp [hj]))

end NockchainTx.Cheetah
