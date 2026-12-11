import Wallet.Cheetah.SchnorrHash
import Wallet.Tx.AuthTier3
import Wallet.Instance.Euf
import Mathlib.Tactic.NormNum

/-! # Transport: the random-oracle executable scheme `cheetahStdH H_RO` (pieces 3–5)

`cheetahStdRO := cheetahStdH H_RO` is the executable Cheetah Schnorr signer with its Tip5 hash slot
filled by the random oracle `List (Fin p) →ₒ Dig` under the per-limb reduction `reindexIn`
(= Tip5's real input reading) and the digest reader `reindexOut` (= `List.ofFn (·.val)`,
whose `truncGOrder` is definitionally `Wallet.Refine.encode`).  The multi-key hybrid
(`multiKey_le_sum_rom`) applies to it verbatim, since its key generation is the same lifted uniform
sampler as the deployed scheme.  The identification of real Tip5 with a random oracle is NOT a Lean hypothesis or axiom — it is the
replacement of `pure ∘ hashVarlen` by `H_RO`, justified only in prose by the faithfulness
lemmas (`Wallet.Tip5.hashVarlen_mod_P`, `digestOf_lt`).
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Cheetah.Schnorr

namespace Wallet.Tx.Auth

variable [SampleableType Wallet.Refine.Dig]

theorem p_pos : 0 < p := by unfold Wallet.Cheetah.p; norm_num

/-- The random-oracle hash slot: reduce each input limb mod `p` (= Tip5's real reading), query the
random oracle `List (Fin p) →ₒ Dig`, and read the 5-limb digest back as `List ℕ`. -/
noncomputable def H_RO :
    List Nat → OracleComp (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) (List Nat) :=
  fun l => do
    let d ← (query (spec := unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig))
      (.inr (l.map fun x => (⟨x % p, Nat.mod_lt _ p_pos⟩ : Fin p))) :
      OracleComp _ Wallet.Refine.Dig)
    pure (List.ofFn fun i => (d i).val)

/-- The random-oracle executable Cheetah Schnorr scheme. -/
noncomputable def cheetahStdRO :
    SignatureAlg (OracleComp (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)))
      (List Nat) Pt (List Nat) (Nat × Nat) :=
  cheetahStdH H_RO

/-- The `ProbComp` key generator of the executable scheme (its lifted form is `cheetahStdRO.keygen`). -/
noncomputable def cheetahKeygenP : SignatureAlg ProbComp (List Nat) Pt (List Nat) (Nat × Nat) where
  keygen := do
    let k ← $ᵗ (ZMod Wallet.Cheetah.Curve.n)
    pure (Wallet.Cheetah.Curve.chScal k.val Wallet.Cheetah.Curve.gen,
      List.ofFn fun i => (Wallet.Followup.deployedSkLimbs k i).val)
  sign _ _ _ := pure (0, 0)
  verify _ _ _ := pure false

/-- **Headline, part 1 (the random-oracle hybrid for the executable scheme — fully proved, no
hypothesis).**  The multi-key EUF-CMA advantage of `A` against `N = m + 1` honest keys of the
executable RO scheme `cheetahStdRO` is at most the sum of the `N` single-user advantages of the
reductions `single cheetahStdRO A i`.  This is `multiKey_le_sum_rom` at `cheetahStdRO`; its
keygen is the lifted uniform sampler `cheetahKeygenP`, so `hlift` is `rfl`. -/
theorem multiKey_le_sum_cheetahStdRO {m : ℕ}
    (A : Wallet.Tx.Auth.MultiKeyAdversary cheetahStdRO (m + 1)) :
    multiKeyAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) A ≤
      ∑ i, unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig))
        (Wallet.Tx.Auth.Tier3.single cheetahStdRO A i) :=
  Wallet.Tx.Auth.Tier3.multiKey_le_sum_rom cheetahStdRO cheetahKeygenP rfl ∅ A

end Wallet.Tx.Auth
