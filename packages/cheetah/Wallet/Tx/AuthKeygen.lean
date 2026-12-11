import Wallet.Tx.AuthTransport

/-! # Keygen-mixture core for the transport (step A0)

`cheetahStdRO`'s key generation samples the scalar `k` over **all** of `ZMod n` (including `k = 0`),
while the model `deployedDet` samples a **nonzero** scalar.  The two keygens agree unless `k = 0`,
which happens with probability `1/n` per key; over the `m + 1` honest keys the mixture slack is
`(m + 1)/n` by a union bound (`keygen_zero_prob` + `sum_keygen_slack`).  This is the exact `(m+1)/n`
term of the headline, discharged by an identical-until-bad hop on the `k = 0` keygen event.
-/

set_option autoImplicit false

open OracleComp OracleSpec Wallet.Cheetah Wallet.Cheetah.Curve
open scoped ENNReal BigOperators

namespace Wallet.Tx.Auth

/-- **A0 core.**  A uniform `ZMod n` key is `0` with probability exactly `1/n` — the per-key
keygen-mixture mass. -/
theorem keygen_zero_prob :
    Pr{let k ← $ᵗ (ZMod Wallet.Cheetah.Curve.n)}[k = 0] = (Wallet.Cheetah.Curve.n : ℝ≥0∞)⁻¹ := by
  haveI : NeZero Wallet.Cheetah.Curve.n := ⟨Wallet.Instance.fact_prime_n.out.ne_zero⟩
  rw [SampleableType.prEvent_uniformSample]
  simp [Finset.filter_eq', ZMod.card]

/-- **A0 sum.**  The per-key `1/n` keygen slack summed over the `m + 1` honest keys is `(m+1)/n` —
the exact keygen-mixture term of the multi-key headline. -/
theorem sum_keygen_slack (m : ℕ) :
    ∑ _i : Fin (m + 1), (Wallet.Cheetah.Curve.n : ℝ≥0∞)⁻¹ =
      ((m : ℝ≥0∞) + 1) / (Wallet.Cheetah.Curve.n : ℝ≥0∞) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
  push_cast
  ring

end Wallet.Tx.Auth
