/-
  Wallet/Fast/F6InvProofs.lean — the norm-based fast `F6.inv` (= `invNorm`, run-time checked, fallback `invFermat`)
  refines the spec's Fermat inverse on every valid input, including `inv 0 = 0`.  Mathlib side (imports FieldBridge).
  Method: on the checked branch `a·t = (n,0,0,0,0,0)` and `n'·n ≡ 1`, so `n'·t` is an inverse of `a` in the field `Ext`,
  hence equals `ev (inv a) = (ev a)⁻¹`; both are based vectors, so they are equal.  No Frobenius theory is used.
-/
import Wallet.Fast.FieldBridge
set_option autoImplicit false

namespace Wallet.Fast
namespace F6
open NockchainTx.Cheetah FB

theorem ev_ofNat (n : Nat) : ev ⟨n, 0, 0, 0, 0, 0⟩ = (n : Ext) := by
  simp only [ev, Wallet.Bridge.conv, toExt_expand]
  simp

/-- Uniqueness of inverses at the spec level: `a·T = (n,0,…,0)` and `n'·n ≡ 1` give `n'·T = inv a`. -/
theorem spec_inv_of_norm (a T : Cheetah.F6) (ha : SB a) (n n' : Nat)
    (hP : Cheetah.F6.mul a T = ⟨n, 0, 0, 0, 0, 0⟩) (hn : n' * n % Cheetah.p = 1) :
    Cheetah.F6.scal n' T = Cheetah.F6.inv a := by
  have hni : (n' : Ext) * (n : Ext) = 1 := by
    have h := ext_natCast_mod (n' * n)
    have hn' : n' * n % prime = 1 := hn
    rw [hn'] at h
    push_cast at h
    exact h.symm
  have hprod : ev a * ev T = (n : Ext) := by
    rw [← ev_mul, hP, ev_ofNat]
  have hA : ev a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    rw [← hprod, mul_zero] at hni
    exact zero_ne_one hni
  apply ev_inj (SB_scal _ _) (SB_inv ha)
  rw [ev_scal, ev_inv]
  apply eq_inv_of_mul_eq_one_right
  rw [← mul_assoc, mul_comm (ev a), mul_assoc, hprod, hni]

theorem invNorm_refines (f : F6) (hf : Valid f) :
    toSpec (invNorm f) = Cheetah.F6.inv (toSpec f) ∧ Valid (invNorm f) := by
  have ht := normCofactor_valid f hf
  have hPm := mul_refines f (normCofactor f) hf ht
  unfold invNorm
  dsimp only
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
    have hs := scal_refines (Fp.inv (mul f (normCofactor f)).a0) (normCofactor f)
    refine ⟨?_, hs.2⟩
    rw [hs.1]
    apply spec_inv_of_norm _ _ (SB_toSpec hf) (mul f (normCofactor f)).a0.toNat
    · rw [← hPm.1]
      simp only [toSpec, h1, h2, h3, h4, h5]
      rfl
    · have := congrArg UInt64.toNat h6
      rw [Fp.toNat_mul] at this
      exact this
  · exact invFermat_refines f hf

theorem inv_refines (f : F6) (hf : Valid f) :
    toSpec (inv f) = Cheetah.F6.inv (toSpec f) ∧ Valid (inv f) := invNorm_refines f hf

theorem div_refines (f g : F6) (hf : Valid f) (hg : Valid g) :
    toSpec (div f g) = Cheetah.F6.div (toSpec f) (toSpec g) ∧ Valid (div f g) := by
  obtain ⟨i1, i2⟩ := inv_refines g hg
  obtain ⟨m1, m2⟩ := mul_refines f (inv g) hf i2
  exact ⟨by rw [div, m1, i1]; rfl, m2⟩

end F6

namespace FB
/-- Evaluation of the fast inverse: the field inverse (`0 ↦ 0`). -/
theorem fe_inv {f : F6} (hf : F6.Valid f) : fe (F6.inv f) = (fe f)⁻¹ := by
  simp only [fe, (F6.inv_refines f hf).1, ev_inv]
end FB
end Wallet.Fast
