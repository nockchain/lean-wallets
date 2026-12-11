/-
  Wallet.PQ.Scheme — `lmsScheme: Wallet.SigScheme` and its correctness.
  `sign sk m` signs at leaf `sk.q` with the randomizer `sk.C` carried in the key; the state update (`q ← q+1`, fresh `C`)
  is the wallet's responsibility.  `keyOf` is total.
-/
import Wallet.SigScheme
import Wallet.PQ.Lms
import Wallet.PQ.Hash.Sha256
set_option autoImplicit false

namespace Wallet.PQ

/-- LMS over any `LmsHash`, as the deterministic interface. -/
def lmsScheme {n : ℕ} (h : LmsHash n) (P : LmsParams n) : Wallet.SigScheme where
  PK := LmsPub n
  SK := LmsSec n
  Sig := LmsSig n
  Msg := List UInt8
  keyOf sk := some (P.pub h sk.I sk.seed)
  sign sk m := if sk.q < 2 ^ P.h then some (P.signAt h sk sk.q sk.C m) else none
  verify := P.verify h

theorem lmsScheme_sign_none_iff {n : ℕ} (h : LmsHash n) (P : LmsParams n) (sk : LmsSec n) (m : List UInt8) :
    (lmsScheme h P).sign sk m = none ↔ 2 ^ P.h ≤ sk.q := by
  simp only [lmsScheme]
  split_ifs with hq <;> simp [hq] <;> omega

/-- Correctness holds for every parameter set (it needs only `a_i ≤ w-1`, true by construction). -/
theorem lmsScheme_correct' {n : ℕ} (h : LmsHash n) (P : LmsParams n) : (lmsScheme h P).Correct := by
  intro sk m σ pk hs hk
  simp only [lmsScheme] at hs hk ⊢
  split_ifs at hs with hq
  · cases hs
    cases hk
    exact P.verify_signAt h sk.I sk.seed sk rfl rfl sk.q hq sk.C m

/-- **`lmsScheme_correct`** . -/
theorem lmsScheme_correct {n : ℕ} (h : LmsHash n) (P : LmsParams n) (_hP : P.Valid) :
    (lmsScheme h P).Correct := lmsScheme_correct' h P

/-- Reader's alias for the RFC 8554 Algorithm 6a equation. -/
theorem lmsVerify_eq_rfc {n : ℕ} (h : LmsHash n) (P : LmsParams n) (pk : LmsPub n) (m : List UInt8)
    (σ : LmsSig n) : P.verify h pk m σ = P.verifyRfc h pk m σ := P.lmsVerify_eq_rfc h pk m σ

theorem ots_correct {n : ℕ} (h : LmsHash n) (P : LmotsParams n) (I : Ident) (seed : Dig n) (q : ℕ) (C : Dig n)
    (m : List UInt8) : P.candidate h I q m (P.sign h I seed q C m) = some (P.pubKey h I seed q) :=
  P.ots_correct h I seed q C m



end Wallet.PQ
