import NockchainTx.CheetahOrder

/-!
# Cheetah parameters: the base prime

Reuses the Lucas certificate of `NockchainTx.Cheetah.prime_prime` (kernel-checked).
-/

namespace Wallet.Params

/-- The Goldilocks prime `p = 2^64 - 2^32 + 1` is prime (kernel-checked Lucas certificate,
witness 7, `p - 1 = 2^32 * 3 * 5 * 17 * 257 * 65537`). -/
theorem p_prime : Nat.Prime 18446744069414584321 := by
  have h := NockchainTx.Cheetah.prime_prime
  rwa [NockchainTx.Cheetah.prime_eq] at h

end Wallet.Params
