/-
  Wallet.PQ.LmsShape — shape facts forced by `LmsParams.verify` (RFC 8554 Alg. 6a steps 2c, 2g) and the
  RFC 8554 Tables 1-2 typecode characterisation (SHA-256, n = 32 only).  No Wire dependency.
-/
import Wallet.PQ.Serial
set_option autoImplicit false

namespace Wallet.PQ.LmsParams

/-- Shape of an encodable signature with respect to a set P. -/
def SigShape {n : ℕ} (P : LmsParams n) (σ : LmsSig n) : Prop :=
  σ.lmsType = P.typecode ∧ σ.ots.typecode = P.ots.typecode ∧ σ.q < 2 ^ P.h ∧
    σ.ots.y.length = P.ots.p ∧ σ.path.length = P.h

theorem verify_shape {n : ℕ} (P : LmsParams n) (h : LmsHash n) (pk : LmsPub n) (m : List UInt8) (σ : LmsSig n)
    (hv : P.verify h pk m σ = true) :
    pk.lmsType = P.typecode ∧ pk.otsType = P.ots.typecode ∧ P.SigShape σ := by
  unfold verify at hv
  by_cases hw : P.wf pk σ = true
  · simp only [hw, ite_true] at hv
    cases hc : P.ots.candidate h pk.I σ.q m σ.ots with
    | none => rw [hc] at hv; exact absurd hv (by simp)
    | some Kc =>
      unfold LmotsParams.candidate at hc
      by_cases hcond : σ.ots.typecode = P.ots.typecode ∧ σ.ots.y.length = P.ots.p
      · unfold wf at hw
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
        exact ⟨h1, h2, h3, hcond.1, h4, hcond.2, h5⟩
      · simp only [hcond, ite_false] at hc; exact absurd hc (by simp)
  · simp only [hw] at hv
    exact absurd hv (by simp)

theorem verify_typecode_ne {n : ℕ} (P : LmsParams n) (h : LmsHash n) (pk : LmsPub n) (m : List UInt8)
    (σ : LmsSig n) (hne : σ.lmsType ≠ P.typecode ∨ σ.ots.typecode ≠ P.ots.typecode) :
    P.verify h pk m σ = false := by
  by_contra hv
  have := (verify_shape P h pk m σ (by simpa using hv)).2.2
  rcases hne with hne | hne
  · exact hne this.1
  · exact hne this.2.1

end Wallet.PQ.LmsParams

namespace Wallet.PQ.LmsParams

open Wallet.PQ in
theorem _root_.Wallet.PQ.lmotsSha256N32OfTypecode_rfc (c : ℕ) (o : LmotsParams 32) :
    lmotsSha256N32OfTypecode c = some o ↔
      ∃ j < 4, c = 1 + j ∧ o = lmotsSha256N32 ([1, 2, 4, 8].getD j 0) := by
  constructor
  · intro h
    unfold lmotsSha256N32OfTypecode at h
    split_ifs at h with h1 h2 h3 h4
    · exact ⟨0, by omega, by omega, (Option.some.inj h).symm⟩
    · exact ⟨1, by omega, by omega, (Option.some.inj h).symm⟩
    · exact ⟨2, by omega, by omega, (Option.some.inj h).symm⟩
    · exact ⟨3, by omega, by omega, (Option.some.inj h).symm⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    interval_cases j <;> rfl

open Wallet.PQ in
theorem _root_.Wallet.PQ.lmsSha256M32OfTypecodes_rfc (lc oc : ℕ) (P : LmsParams 32) :
    lmsSha256M32OfTypecodes lc oc = some P ↔
      ∃ i < 5, ∃ j < 4, lc = 5 + i ∧ oc = 1 + j ∧
        P = lmsSha256M32 ([5, 10, 15, 20, 25].getD i 0) (lmotsSha256N32 ([1, 2, 4, 8].getD j 0)) := by
  constructor
  · intro h
    unfold lmsSha256M32OfTypecodes at h
    cases ho : lmotsSha256N32OfTypecode oc with
    | none => rw [ho] at h; exact absurd h (by simp)
    | some ots =>
      rw [ho] at h
      obtain ⟨j, hj, hoc, hots⟩ := (lmotsSha256N32OfTypecode_rfc oc ots).1 ho
      subst hots
      simp only at h
      split_ifs at h with h1 h2 h3 h4 h5
      · exact ⟨0, by omega, j, hj, by omega, hoc, (Option.some.inj h).symm⟩
      · exact ⟨1, by omega, j, hj, by omega, hoc, (Option.some.inj h).symm⟩
      · exact ⟨2, by omega, j, hj, by omega, hoc, (Option.some.inj h).symm⟩
      · exact ⟨3, by omega, j, hj, by omega, hoc, (Option.some.inj h).symm⟩
      · exact ⟨4, by omega, j, hj, by omega, hoc, (Option.some.inj h).symm⟩
  · rintro ⟨i, hi, j, hj, rfl, rfl, rfl⟩
    interval_cases i <;> interval_cases j <;> rfl

end Wallet.PQ.LmsParams
