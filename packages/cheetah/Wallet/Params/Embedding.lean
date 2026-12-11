import Wallet.Params.Basic

/-!
# Embedding degree of the Cheetah group order

With `q = p^6` and `n` the (prime) group order, the multiplicative order of `q` modulo `n` is
`(n - 1) / 18 = 5 * P249 > 2^250`.  All facts are kernel-checked (`decide +kernel` on `powMod`).
The direct statement "no `k < 2^250` has `n ∣ q^k - 1`" follows from the order equality.
-/

namespace Wallet.Params

open NockchainTx.Cheetah

/-- The Cheetah group order. -/
abbrev n : Nat :=
  55610362957290864006699123731285679659474893560816383126640993521607086746831

/-- `P249 = (n - 1) / 90`, prime (the reference certificate in `CheetahOrder`). -/
abbrev P249 : Nat :=
  617892921747676266741101374792063107327498817342404256962677705795634297187

theorem n_eq : groupOrder = n := rfl

theorem n_prime : Nat.Prime n := groupOrder_prime

theorem P249_prime : Nat.Prime P249 := prime_617892921747676266741101374792063107327498817342404256962677705795634297187

/-- The candidate embedding degree `k = (n - 1) / 18`. -/
abbrev k : Nat :=
  3089464608738381333705506873960315536637494086712021284813388528978171485935

theorem k_eq : k = (n - 1) / 18 := by norm_num

theorem k_factor : k = 5 * P249 := by norm_num

theorem k_gt : 2 ^ 250 < k := by norm_num

theorem q_pow_k : (((18446744069414584321 ^ 6 : Nat)) : ZMod n) ^ k = 1 := by
  rw [zmodPow_eq_one_iff n _ k (by norm_num) (by decide +kernel)]
  decide +kernel

theorem q_pow_k_div5 : (((18446744069414584321 ^ 6 : Nat)) : ZMod n) ^ (k / 5) ≠ 1 := by
  rw [Ne, zmodPow_eq_one_iff n _ _ (by norm_num) (by decide +kernel)]
  decide +kernel

theorem q_pow_k_divP249 : (((18446744069414584321 ^ 6 : Nat)) : ZMod n) ^ (k / P249) ≠ 1 := by
  rw [Ne, zmodPow_eq_one_iff n _ _ (by norm_num) (by decide +kernel)]
  decide +kernel

/-- The multiplicative order of `p^6` modulo the group order is exactly `(n-1)/18`. -/
theorem embedding_order :
    orderOf (((18446744069414584321 ^ 6 : Nat)) : ZMod n) = (n - 1) / 18 := by
  rw [← k_eq]
  have : Fact n.Prime := ⟨n_prime⟩
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) q_pow_k ?_
  intro r hr hdvd
  rw [k_factor] at hdvd ⊢
  rcases (Nat.Prime.dvd_mul hr).1 hdvd with h5 | hP
  · have : r = 5 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h5
    subst this
    have := q_pow_k_div5
    rwa [k_factor] at this
  · have : r = P249 := (Nat.prime_dvd_prime_iff_eq hr P249_prime).1 hP
    subst this
    have := q_pow_k_divP249
    rwa [k_factor] at this

/-- Embedding degree `> 2^250`: no `0 < j < 2^250` has `n ∣ (p^6)^j - 1`. -/
theorem embedding_degree_large :
    ∀ j : Nat, 0 < j → j < 2 ^ 250 → ¬ (n ∣ (18446744069414584321 ^ 6) ^ j - 1) := by
  intro j hj hjlt hdvd
  have : Fact n.Prime := ⟨n_prime⟩
  have h1 : 1 ≤ (18446744069414584321 ^ 6) ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hz : (((18446744069414584321 ^ 6 : Nat)) : ZMod n) ^ j = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' _ 1 n).2
      ((Nat.modEq_iff_dvd' h1).2 hdvd).symm
    simpa using this
  have := orderOf_le_of_pow_eq_one hj hz
  rw [embedding_order] at this
  have hk := k_gt
  rw [k_eq] at hk
  omega

end Wallet.Params
