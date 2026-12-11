/-
  Wallet.PQ.Alg — `lmsAlg: SignatureAlg ProbComp …`, the index-explicit VCVio form of LMS.
  The message space is `Leaf P × List UInt8`: the signer's leaf is part of the query; signing signs at the queried leaf
  with a uniformly sampled randomizer `C`; verification checks `σ.q = q` and LMS verification.
  Because the leaf type is `Fin (2^h)`, every message of the game has `q < 2^h`, so VCVio's `PerfectlyComplete` (which
  quantifies over all messages) is exactly the honest statement; no restriction is needed.
-/
import Wallet.PQ.Scheme
import Wallet.PQ.Hash.Tip5
import VCVio.CryptoFoundations.SignatureAlg
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg

namespace Wallet.PQ

/-- Leaves of the tree. -/
abbrev Leaf {n : ℕ} (P : LmsParams n) := Fin (2 ^ P.h)

/-- LMS as a VCVio signature algorithm (index-explicit; the wallet state machine chooses `q`). -/
noncomputable def lmsAlg {n : ℕ} (h : LmsHash n) (P : LmsParams n) :
    SignatureAlg ProbComp (Leaf P × List UInt8) (LmsPub n) (LmsSec n) (LmsSig n) where
  keygen := do
    let I ← $ᵗ Ident
    let seed ← $ᵗ Dig n
    pure (P.pub h I seed, ⟨I, seed, 0, Dig.zero n⟩)
  sign _pk sk qm := do
    let C ← $ᵗ Dig n
    pure (P.signAt h sk qm.1.val C qm.2)
  verify pk qm σ := pure (decide (σ.q = qm.1.val) && P.verify h pk qm.2 σ)

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

theorem lmsAlg_sign_eq (pk : LmsPub n) (sk : LmsSec n) (q : Leaf P) (m : List UInt8) :
    (lmsAlg h P).sign pk sk (q, m) = (fun C => P.signAt h sk q.val C m) <$> ($ᵗ Dig n : ProbComp (Dig n)) := by
  simp [lmsAlg, map_eq_bind_pure_comp]

theorem lmsAlg_verify_eq (pk : LmsPub n) (q : Leaf P) (m : List UInt8) (σ : LmsSig n) :
    (lmsAlg h P).verify pk (q, m) σ = pure (decide (σ.q = q.val) && P.verify h pk m σ) := rfl

/-- Keygen: public key is the pk of the sampled `(I, SEED)`. -/
theorem lmsAlg_keygen_eq :
    (lmsAlg h P).keygen = (do
      let I ← $ᵗ Ident
      let seed ← $ᵗ Dig n
      pure (P.pub h I seed, (⟨I, seed, 0, Dig.zero n⟩ : LmsSec n))) := rfl

theorem lmsAlg_perfectlyComplete : (lmsAlg h P).PerfectlyComplete ProbCompRuntime.probComp := by
  rintro ⟨q, m⟩
  have key : ∀ (I : Ident) (seed C : Dig n),
      (decide ((P.signAt h (⟨I, seed, 0, Dig.zero n⟩ : LmsSec n) q.val C m).q = q.val) &&
        P.verify h (P.pub h I seed) m (P.signAt h (⟨I, seed, 0, Dig.zero n⟩ : LmsSec n) q.val C m)) = true := by
    intro I seed C
    rw [P.verify_signAt h I seed _ rfl rfl q.val q.isLt C m]
    simp [LmsParams.signAt]
  have e : (do
      let (pk, sk) ← (lmsAlg h P).keygen
      let sig ← (lmsAlg h P).sign pk sk (q, m)
      (lmsAlg h P).verify pk (q, m) sig) =
      (do
        let _ ← ($ᵗ Ident : ProbComp Ident)
        let _ ← ($ᵗ Dig n : ProbComp (Dig n))
        let _ ← ($ᵗ Dig n : ProbComp (Dig n))
        pure true) := by
    simp [lmsAlg, key]
  rw [e]
  simp



end Wallet.PQ
