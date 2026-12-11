import Wallet.Params.Primes
import Wallet.Params.Embedding

/-!
# Cofactor and quadratic twist of the Cheetah curve: arithmetic facts

CLAIM LABELS.
* NOT kernel-checked (Sage 9.5 `E.cardinality()` via PARI SEA):
  `curveCard` is the order `#E(F_{p^6})` of the Cheetah curve. Point counting is out of scope here.
* Kernel-checked below: the stated factorisations multiply out, every listed factor is prime
  (Lucas certificates in `Wallet.Params.Primes`), `curveCard = h * n`, and
  `curveCard + twistCard = 2 * p^6 + 2` (the twist order is defined as the right-hand side minus
  `curveCard`, so this identity is the arithmetic consistency of the Sage numbers).
-/

namespace Wallet.Params

/-- `#E(F_{p^6})` as computed by Sage (NOT kernel-checked as the curve order). -/
abbrev curveCard : Nat :=
  39402006141350512473373051550956862238057064441100873236175653175294391087266801759100731275759467840677123787392470

/-- Twist order as listed (Sage/ECM; NOT kernel-checked as the twist order). -/
abbrev twistCard : Nat :=
  39402006141350512473373051550956862238057064441100873236165904385045070597711503414021181831411683820762393765411374

abbrev P97 : Nat := 86621679593707472449686472361
abbrev P95 : Nat := 29369154608775654897114205433
abbrev P287 : Nat :=
  223601976666913148532398089120886101575454553929079671735989704519146384604414660366213

/-- Cofactor `h = #E / n`. -/
abbrev cofactor : Nat := 708537115134665106932687062569690615370

theorem P97_prime : Nat.Prime P97 := prime_86621679593707472449686472361
theorem P95_prime : Nat.Prime P95 := prime_29369154608775654897114205433
theorem P287_prime : Nat.Prime P287 :=
  prime_223601976666913148532398089120886101575454553929079671735989704519146384604414660366213

theorem cofactor_factorization : cofactor = 2 * 5 * 29 * 181 * 155833 * P97 := by norm_num

theorem cofactor_factors_prime :
    Nat.Prime 2 ∧ Nat.Prime 5 ∧ Nat.Prime 29 ∧ Nat.Prime 181 ∧ Nat.Prime 155833 ∧ Nat.Prime P97 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, P97_prime⟩

theorem curveCard_eq : curveCard = cofactor * n := by norm_num

theorem twist_factorization : twistCard = 2 * 3 * P95 * P287 := by norm_num

theorem twist_factors_prime :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime P95 ∧ Nat.Prime P287 :=
  ⟨by norm_num, by norm_num, P95_prime, P287_prime⟩

theorem card_add_twist : curveCard + twistCard = 2 * (18446744069414584321 ^ 6) + 2 := by
  norm_num

end Wallet.Params
