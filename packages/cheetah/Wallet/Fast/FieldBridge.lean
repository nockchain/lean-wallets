/-
  Wallet/Fast/FieldBridge.lean — the ONE Mathlib-side bridge of the fast layer.
  The spec F_p^6 (`Wallet.Cheetah.F6`, Nat limbs) is evaluated into the Mathlib field `Ext = F_p[x]/(x^6 - 7)` of
  `NockchainTx.CheetahField` by `ev := toExt ∘ conv`.  This gives, with NO kernel evaluation of big constants:
   * `ev` is a ring homomorphism for every spec op, on ALL inputs (the spec ops reduce mod p);
   * `ev (inv f) = (ev f)⁻¹` on all inputs (`inv 0 = 0` is `0⁻¹ = 0`);
   * every spec op returns a based vector (`SB`), and `ev` is injective on based vectors (`ev_inj`).
  `fe f := ev (toSpec f)` is the same for fast values under `Valid`.  Everything fast-EXEC stays Mathlib-free; only the
  proof modules `F6InvProofs`, `CurveProofs`, ... import this file.
-/
import Wallet.Fast.F6Proofs
import Wallet.Bridge.Field
set_option autoImplicit false

namespace Wallet.Fast
namespace FB
open NockchainTx.Cheetah NockchainTx.Canonical.V1

/-- The spec field element type. -/
abbrev SF6 := Wallet.Cheetah.F6

/-- Evaluation of a spec limb vector in the Mathlib field `Ext`. -/
noncomputable def ev (f : SF6) : Ext := toExt (Wallet.Bridge.conv f)

/-- Every limb is a base-field element. -/
def SB (f : SF6) : Prop :=
  f.a0 < Wallet.Cheetah.p ∧ f.a1 < Wallet.Cheetah.p ∧ f.a2 < Wallet.Cheetah.p ∧ f.a3 < Wallet.Cheetah.p ∧
    f.a4 < Wallet.Cheetah.p ∧ f.a5 < Wallet.Cheetah.p

theorem hp : 0 < Wallet.Cheetah.p := by unfold Wallet.Cheetah.p; decide

theorem based_of_SB {f : SF6} (h : SB f) : (Wallet.Bridge.conv f).based prime = true := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have e : Wallet.Cheetah.p = prime := rfl
  rw [e] at h0 h1 h2 h3 h4 h5
  simp [Belt6.based, Wallet.Bridge.conv, h0, h1, h2, h3, h4, h5]

theorem ev_inj {f g : SF6} (hf : SB f) (hg : SB g) (h : ev f = ev g) : f = g :=
  Wallet.Bridge.conv_injective (eq_of_toExt_eq (based_of_SB hf) (based_of_SB hg) h)

/-! ### `ev` is a homomorphism (unconditional) -/

theorem ev_add (f g : SF6) : ev (Wallet.Cheetah.F6.add f g) = ev f + ev g := by
  simp only [ev, Wallet.Bridge.conv_add, toExt_add]

theorem ev_neg (f : SF6) : ev (Wallet.Cheetah.F6.neg f) = -ev f := by
  simp only [ev, Wallet.Bridge.conv_neg, toExt_neg]

theorem ev_sub (f g : SF6) : ev (Wallet.Cheetah.F6.sub f g) = ev f - ev g := by
  simp only [ev, Wallet.Bridge.conv_sub, toExt_sub]

theorem ev_scal (c : Nat) (f : SF6) : ev (Wallet.Cheetah.F6.scal c f) = (c : Ext) * ev f := by
  simp only [ev, Wallet.Bridge.conv_scal, toExt_scale]

theorem ev_mul (f g : SF6) : ev (Wallet.Cheetah.F6.mul f g) = ev f * ev g :=
  Wallet.Bridge.toExt_conv_mul f g

theorem ev_square (f : SF6) : ev (Wallet.Cheetah.F6.square f) = ev f * ev f := ev_mul f f

theorem ev_zero : ev Wallet.Cheetah.F6.zero = 0 := by
  simp only [ev, Wallet.Bridge.conv_zero, toExt_zero]

theorem ev_one : ev Wallet.Cheetah.F6.one = 1 := by
  simp only [ev, Wallet.Bridge.conv_one, toExt_one]

theorem ev_pow (b : SF6) (e : Nat) : ev (Wallet.Cheetah.F6.pow b e) = ev b ^ e :=
  (Wallet.Bridge.powBy_spec b e).2

theorem pow_ne : Wallet.Cheetah.p ^ 6 - 2 ≠ 0 := by unfold Wallet.Cheetah.p; decide +kernel

/-- The spec's Fermat inverse is the field inverse of `Ext` (including `0 ↦ 0`), on all inputs. -/
theorem ev_inv (f : SF6) : ev (Wallet.Cheetah.F6.inv f) = (ev f)⁻¹ := by
  by_cases h : ev f = 0
  · have := ev_pow f (Wallet.Cheetah.p ^ 6 - 2)
    unfold Wallet.Cheetah.F6.inv
    rw [this, h, inv_zero]
    exact zero_pow pow_ne
  · exact Wallet.Bridge.toExt_conv_inv h

theorem ev_div (f g : SF6) : ev (Wallet.Cheetah.F6.div f g) = ev f * (ev g)⁻¹ := by
  rw [Wallet.Cheetah.F6.div, ev_mul, ev_inv]

/-! ### Spec ops return based vectors -/

theorem SB_zero : SB Wallet.Cheetah.F6.zero := by
  unfold SB Wallet.Cheetah.F6.zero Wallet.Cheetah.p; decide

theorem SB_one : SB Wallet.Cheetah.F6.one := by
  unfold SB Wallet.Cheetah.F6.one Wallet.Cheetah.p; decide

theorem SB_add (f g : SF6) : SB (Wallet.Cheetah.F6.add f g) := by
  simp only [SB, Wallet.Cheetah.F6.add, Wallet.Cheetah.Fp.add, Nat.mod_lt _ hp, and_self]

theorem SB_neg (f : SF6) : SB (Wallet.Cheetah.F6.neg f) := by
  simp only [SB, Wallet.Cheetah.F6.neg, Wallet.Cheetah.Fp.neg, Nat.mod_lt _ hp, and_self]

theorem SB_sub (f g : SF6) : SB (Wallet.Cheetah.F6.sub f g) := SB_add _ _

theorem SB_scal (c : Nat) (f : SF6) : SB (Wallet.Cheetah.F6.scal c f) := by
  simp only [SB, Wallet.Cheetah.F6.scal, Wallet.Cheetah.Fp.mul, Nat.mod_lt _ hp, and_self]

theorem SB_mul (f g : SF6) : SB (Wallet.Cheetah.F6.mul f g) := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := f
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := g
  rw [F6.spec_mul_eq]
  simp only [SB, Nat.mod_lt _ hp, and_self]

theorem SB_square (f : SF6) : SB (Wallet.Cheetah.F6.square f) := SB_mul _ _

theorem SB_pow {b : SF6} (hb : SB b) (e : Nat) : SB (Wallet.Cheetah.F6.pow b e) :=
  (Fp.powBy_map id Wallet.Cheetah.F6.mul Wallet.Cheetah.F6.mul Wallet.Cheetah.F6.one Wallet.Cheetah.F6.one SB
    SB_one (fun x y _ _ => SB_mul x y) (fun _ _ _ _ => rfl) rfl e b hb).2

theorem SB_inv {f : SF6} (hf : SB f) : SB (Wallet.Cheetah.F6.inv f) := SB_pow hf _

theorem SB_div {f g : SF6} (hg : SB g) : SB (Wallet.Cheetah.F6.div f g) := SB_mul _ _

/-! ### Fast values -/

/-- Evaluation of a fast value. -/
noncomputable def fe (f : F6) : Ext := ev (F6.toSpec f)

theorem SB_toSpec {f : F6} (h : F6.Valid f) : SB (F6.toSpec f) := h

theorem toSpec_inj {f g : F6} (h : F6.toSpec f = F6.toSpec g) : f = g := by
  cases f; cases g
  simp only [F6.toSpec, Wallet.Cheetah.F6.mk.injEq, UInt64.toNat_inj] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  subst h0 h1 h2 h3 h4 h5
  rfl

theorem fe_inj {f g : F6} (hf : F6.Valid f) (hg : F6.Valid g) (h : fe f = fe g) : f = g :=
  toSpec_inj (ev_inj (SB_toSpec hf) (SB_toSpec hg) h)

theorem fe_zero : fe F6.zero = 0 := by
  have := (F6.zero_refines).1
  simp only [fe, this, ev_zero]

theorem fe_one : fe F6.one = 1 := by
  have := (F6.one_refines).1
  simp only [fe, this, ev_one]

theorem fe_add {f g : F6} (hf : F6.Valid f) (hg : F6.Valid g) : fe (F6.add f g) = fe f + fe g := by
  simp only [fe, (F6.add_refines f g hf hg).1, ev_add]

theorem fe_sub {f g : F6} (hf : F6.Valid f) (hg : F6.Valid g) : fe (F6.sub f g) = fe f - fe g := by
  simp only [fe, (F6.sub_refines f g hf hg).1, ev_sub]

theorem fe_neg {f : F6} (hf : F6.Valid f) : fe (F6.neg f) = -fe f := by
  simp only [fe, (F6.neg_refines f hf).1, ev_neg]

theorem fe_mul {f g : F6} (hf : F6.Valid f) (hg : F6.Valid g) : fe (F6.mul f g) = fe f * fe g := by
  simp only [fe, (F6.mul_refines f g hf hg).1, ev_mul]

theorem fe_square {f : F6} (hf : F6.Valid f) : fe (F6.square f) = fe f * fe f := by
  simp only [fe, (F6.square_refines f hf).1, ev_square]

theorem fe_eq_zero_iff {f : F6} (hf : F6.Valid f) : fe f = 0 ↔ f = F6.zero := by
  constructor
  · intro h; exact fe_inj hf F6.zero_refines.2 (h.trans fe_zero.symm)
  · rintro rfl; exact fe_zero

/-- `beq` decides equality of the evaluations. -/
theorem beq_iff {f g : F6} : F6.beq f g = true ↔ f = g := by
  rw [F6.beq_eq]
  simp only [decide_eq_true_eq]
  exact ⟨toSpec_inj, fun h => h ▸ rfl⟩

theorem beq_fe {f g : F6} (hf : F6.Valid f) (hg : F6.Valid g) : F6.beq f g = true ↔ fe f = fe g :=
  beq_iff.trans ⟨fun h => h ▸ rfl, fe_inj hf hg⟩

theorem beq_zero_fe {f : F6} (hf : F6.Valid f) : F6.beq f F6.zero = true ↔ fe f = 0 :=
  (beq_fe hf F6.zero_refines.2).trans (by rw [fe_zero])

theorem two_ne_zero_ext : (2 : Ext) ≠ 0 := by
  intro h
  have e : ev ⟨2, 0, 0, 0, 0, 0⟩ = ev Wallet.Cheetah.F6.zero := by
    rw [ev_zero, ← h]
    simp only [ev, Wallet.Bridge.conv, toExt_expand]
    simp
  have := ev_inj (f := ⟨2, 0, 0, 0, 0, 0⟩) (g := Wallet.Cheetah.F6.zero)
    (by unfold SB Wallet.Cheetah.p; decide) SB_zero e
  simp [Wallet.Cheetah.F6.zero] at this

end FB
end Wallet.Fast
