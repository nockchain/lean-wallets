import NockchainTx.CheetahOrder

/-!
# Pratt/Lucas certificates for the prime factors of the Cheetah cofactor and twist

Each `theorem prime_N` below with `N > 10^6` is a kernel-checked Lucas certificate (witness found by Sage 9.5;
the certificate itself is checked by `decide +kernel` on `powMod`, no `native_decide`).
Small primes (< 10^6) use `norm_num`.
-/

namespace Wallet.Params

open NockchainTx.Cheetah

theorem lucas_cert (n w : Nat) (factors : List Nat) (h1 : 1 < n) (hlt : n < 2 ^ 512)
    (hfactor : n - 1 = factors.prod)
    (hprimes : ∀ q ∈ factors, q.Prime)
    (hpow : powMod w (n - 1) n = 1)
    (hproper : factors.all (fun q => decide (powMod w ((n - 1) / q) n ≠ 1)) = true) :
    n.Prime := by
  refine lucas_primality_of_factors n w factors hfactor hprimes ?_ ?_
  · rw [zmodPow_eq_one_iff n w _ h1 (by omega)]
    exact hpow
  · intro q hq
    rw [Ne, zmodPow_eq_one_iff n w _ h1 (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    have := List.all_eq_true.1 hproper q hq
    simpa using this

theorem prime_3 : Nat.Prime 3 := Nat.prime_three

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_89 : Nat.Prime 89 := by norm_num

theorem prime_17 : Nat.Prime 17 := by norm_num

theorem prime_1021 : Nat.Prime 1021 := by norm_num

theorem prime_41981479 : Nat.Prime 41981479 := by
  refine lucas_cert 41981479 7 [2, 3, 7, 11, 89, 1021]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, prime_3, prime_7, prime_11, prime_89, prime_1021]
  · decide +kernel
  · decide +kernel

theorem prime_67 : Nat.Prime 67 := by norm_num

theorem prime_71 : Nat.Prime 71 := by norm_num

theorem prime_2557 : Nat.Prime 2557 := by norm_num

theorem prime_37 : Nat.Prime 37 := by norm_num

theorem prime_223 : Nat.Prime 223 := by norm_num

theorem prime_31 : Nat.Prime 31 := by norm_num

theorem prime_18973 : Nat.Prime 18973 := by norm_num

theorem prime_93081539 : Nat.Prime 93081539 := by
  refine lucas_cert 93081539 2 [2, 11, 223, 18973]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, prime_11, prime_223, prime_18973]
  · decide +kernel
  · decide +kernel

theorem prime_148517925019153 : Nat.Prime 148517925019153 := by
  refine lucas_cert 148517925019153 5 [2, 2, 2, 2, 3, 13, 2557, 93081539]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_13, prime_2557, prime_93081539]
  · decide +kernel
  · decide +kernel

theorem prime_6726673859967477677 : Nat.Prime 6726673859967477677 := by
  refine lucas_cert 6726673859967477677 2 [2, 2, 13, 13, 67, 148517925019153]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_13, prime_13, prime_67, prime_148517925019153]
  · decide +kernel
  · decide +kernel

theorem prime_29369154608775654897114205433 : Nat.Prime 29369154608775654897114205433 := by
  refine lucas_cert 29369154608775654897114205433 3 [2, 2, 2, 13, 41981479, 6726673859967477677]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_13, prime_41981479, prime_6726673859967477677]
  · decide +kernel
  · decide +kernel

theorem prime_23 : Nat.Prime 23 := by norm_num

theorem prime_43 : Nat.Prime 43 := by norm_num

theorem prime_1873 : Nat.Prime 1873 := by norm_num

theorem prime_585173899 : Nat.Prime 585173899 := by
  refine lucas_cert 585173899 3 [2, 3, 3, 17, 1021, 1873]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, prime_3, prime_3, prime_17, prime_1021, prime_1873]
  · decide +kernel
  · decide +kernel

theorem prime_1279 : Nat.Prime 1279 := by norm_num

theorem prime_151 : Nat.Prime 151 := by norm_num

theorem prime_1151 : Nat.Prime 1151 := by norm_num

theorem prime_19 : Nat.Prime 19 := by norm_num

theorem prime_113 : Nat.Prime 113 := by norm_num

theorem prime_30059 : Nat.Prime 30059 := by norm_num

theorem prime_1462799592521 : Nat.Prime 1462799592521 := by
  refine lucas_cert 1462799592521 3 [2, 2, 2, 5, 7, 151, 1151, 30059]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_7, prime_151, prime_1151, prime_30059]
  · decide +kernel
  · decide +kernel

theorem prime_3741841357668719 : Nat.Prime 3741841357668719 := by
  refine lucas_cert 3741841357668719 7 [2, 1279, 1462799592521]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl
    exacts [Nat.prime_two, prime_1279, prime_1462799592521]
  · decide +kernel
  · decide +kernel

theorem prime_86621679593707472449686472361 : Nat.Prime 86621679593707472449686472361 := by
  refine lucas_cert 86621679593707472449686472361 3 [2, 2, 2, 5, 23, 43, 585173899, 3741841357668719]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_5, prime_23, prime_43, prime_585173899, prime_3741841357668719]
  · decide +kernel
  · decide +kernel

theorem prime_47 : Nat.Prime 47 := by norm_num

theorem prime_941 : Nat.Prime 941 := by norm_num

theorem prime_5647 : Nat.Prime 5647 := by norm_num

theorem prime_397 : Nat.Prime 397 := by norm_num

theorem prime_11117 : Nat.Prime 11117 := by norm_num

theorem prime_1883330971 : Nat.Prime 1883330971 := by
  refine lucas_cert 1883330971 2 [2, 3, 5, 5647, 11117]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, prime_3, prime_5, prime_5647, prime_11117]
  · decide +kernel
  · decide +kernel

theorem prime_1489 : Nat.Prime 1489 := by norm_num

theorem prime_149 : Nat.Prime 149 := by norm_num

theorem prime_15199 : Nat.Prime 15199 := by norm_num

theorem prime_182389 : Nat.Prime 182389 := by norm_num

theorem prime_53 : Nat.Prime 53 := by norm_num

theorem prime_246133 : Nat.Prime 246133 := by norm_num

theorem prime_355416053 : Nat.Prime 355416053 := by
  refine lucas_cert 355416053 2 [2, 2, 19, 19, 246133]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_19, prime_19, prime_246133]
  · decide +kernel
  · decide +kernel

theorem prime_3474824543011033669 : Nat.Prime 3474824543011033669 := by
  refine lucas_cert 3474824543011033669 2 [2, 2, 3, 3, 1489, 182389, 355416053]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_1489, prime_182389, prime_355416053]
  · decide +kernel
  · decide +kernel

theorem prime_1297 : Nat.Prime 1297 := by norm_num

theorem prime_97 : Nat.Prime 97 := by norm_num

theorem prime_571 : Nat.Prime 571 := by norm_num

theorem prime_1993933 : Nat.Prime 1993933 := by
  refine lucas_cert 1993933 5 [2, 2, 3, 3, 97, 571]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_97, prime_571]
  · decide +kernel
  · decide +kernel

theorem prime_502471117 : Nat.Prime 502471117 := by
  refine lucas_cert 502471117 37 [2, 2, 3, 3, 7, 1993933]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_3, prime_3, prime_7, prime_1993933]
  · decide +kernel
  · decide +kernel

theorem prime_41 : Nat.Prime 41 := by norm_num

theorem prime_83 : Nat.Prime 83 := by norm_num

theorem prime_5023 : Nat.Prime 5023 := by norm_num

theorem prime_1828373 : Nat.Prime 1828373 := by
  refine lucas_cert 1828373 2 [2, 2, 7, 13, 5023]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_7, prime_13, prime_5023]
  · decide +kernel
  · decide +kernel

theorem prime_3642119017 : Nat.Prime 3642119017 := by
  refine lucas_cert 3642119017 5 [2, 2, 2, 3, 83, 1828373]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_83, prime_1828373]
  · decide +kernel
  · decide +kernel

theorem prime_137 : Nat.Prime 137 := by norm_num

theorem prime_101 : Nat.Prime 101 := by norm_num

theorem prime_191 : Nat.Prime 191 := by norm_num

theorem prime_2293 : Nat.Prime 2293 := by norm_num

theorem prime_3511 : Nat.Prime 3511 := by norm_num

theorem prime_126847191589 : Nat.Prime 126847191589 := by
  refine lucas_cert 126847191589 2 [2, 2, 3, 13, 101, 2293, 3511]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_3, prime_13, prime_101, prime_2293, prime_3511]
  · decide +kernel
  · decide +kernel

theorem prime_107 : Nat.Prime 107 := by norm_num

theorem prime_157 : Nat.Prime 157 := by norm_num

theorem prime_1499 : Nat.Prime 1499 := by norm_num

theorem prime_5407 : Nat.Prime 5407 := by norm_num

theorem prime_4814425243 : Nat.Prime 4814425243 := by
  refine lucas_cert 4814425243 3 [2, 3, 3, 3, 11, 1499, 5407]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, prime_3, prime_3, prime_3, prime_11, prime_1499, prime_5407]
  · decide +kernel
  · decide +kernel

theorem prime_57773102917 : Nat.Prime 57773102917 := by
  refine lucas_cert 57773102917 5 [2, 2, 3, 4814425243]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_3, prime_4814425243]
  · decide +kernel
  · decide +kernel

theorem prime_108844525895629 : Nat.Prime 108844525895629 := by
  refine lucas_cert 108844525895629 2 [2, 2, 3, 157, 57773102917]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_3, prime_157, prime_57773102917]
  · decide +kernel
  · decide +kernel

theorem prime_2612268621495097 : Nat.Prime 2612268621495097 := by
  refine lucas_cert 2612268621495097 7 [2, 2, 2, 3, 108844525895629]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, Nat.prime_two, prime_3, prime_108844525895629]
  · decide +kernel
  · decide +kernel

theorem prime_16770764549998522741 : Nat.Prime 16770764549998522741 := by
  refine lucas_cert 16770764549998522741 7 [2, 2, 3, 5, 107, 2612268621495097]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_3, prime_5, prime_107, prime_2612268621495097]
  · decide +kernel
  · decide +kernel

theorem prime_4080208168449994864918043616011183 : Nat.Prime 4080208168449994864918043616011183 := by
  refine lucas_cert 4080208168449994864918043616011183 5 [2, 7, 137, 126847191589, 16770764549998522741]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, prime_7, prime_137, prime_126847191589, prime_16770764549998522741]
  · decide +kernel
  · decide +kernel

theorem prime_174325146328985902076700361979837689750196287435948514503 : Nat.Prime 174325146328985902076700361979837689750196287435948514503 := by
  refine lucas_cert 174325146328985902076700361979837689750196287435948514503 3 [2, 3, 3, 1297, 502471117, 3642119017, 4080208168449994864918043616011183]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, prime_3, prime_3, prime_1297, prime_502471117, prime_3642119017, prime_4080208168449994864918043616011183]
  · decide +kernel
  · decide +kernel

theorem prime_223601976666913148532398089120886101575454553929079671735989704519146384604414660366213 : Nat.Prime 223601976666913148532398089120886101575454553929079671735989704519146384604414660366213 := by
  refine lucas_cert 223601976666913148532398089120886101575454553929079671735989704519146384604414660366213 2 [2, 2, 7, 7, 1883330971, 3474824543011033669, 174325146328985902076700361979837689750196287435948514503]
    (by norm_num) (by decide +kernel) (by norm_num) ?_ ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Nat.prime_two, Nat.prime_two, prime_7, prime_7, prime_1883330971, prime_3474824543011033669, prime_174325146328985902076700361979837689750196287435948514503]
  · decide +kernel
  · decide +kernel

end Wallet.Params
