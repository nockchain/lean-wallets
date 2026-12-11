/-
  Wallet/PQ/Kat/SlhFloor.lean — executed tier (`#guard`, interpreter; no native_decide) plus one kernel theorem.

  Each value of `securityBoundEval vp128s.params (256^16) 2 1 qh qs` (VCVio `BoundEval.lean:27`)
  is pinned to one binary order:
    qh = 2^64, qs in {2^10, 2^20, 2^64}: 1/2^63 < v <= 1/2^62;   qh = 2^80, qs = 2^10: 1/2^47 < v <= 1/2^46.
  `slhFloor_eq` (kernel-checked) ties the evaluator to the symbolic `securityBound` used by `slh_bound`.
-/
import Wallet.PQ.OrSlh
import HashSig.SLHDSA.Security.BoundEval
set_option autoImplicit false

open SLHDSA SLHDSA.Security KeyedHash.Covering Wallet.PQ.OrSlh

namespace Wallet.PQ.Kat.SlhFloor

#guard securityBoundEval vp128s.params (256 ^ 16) 2 1 (2 ^ 64) (2 ^ 10) ≤ 1 / 2 ^ 62
#guard 1 / 2 ^ 63 < securityBoundEval vp128s.params (256 ^ 16) 2 1 (2 ^ 64) (2 ^ 10)
#guard securityBoundEval vp128s.params (256 ^ 16) 2 1 (2 ^ 64) (2 ^ 20) ≤ 1 / 2 ^ 62
#guard 1 / 2 ^ 63 < securityBoundEval vp128s.params (256 ^ 16) 2 1 (2 ^ 64) (2 ^ 20)
#guard securityBoundEval vp128s.params (256 ^ 16) 2 1 (2 ^ 64) (2 ^ 64) ≤ 1 / 2 ^ 62
#guard 1 / 2 ^ 63 < securityBoundEval vp128s.params (256 ^ 16) 2 1 (2 ^ 64) (2 ^ 64)
#guard securityBoundEval vp128s.params (256 ^ 16) 2 1 (2 ^ 80) (2 ^ 10) ≤ 1 / 2 ^ 46
#guard 1 / 2 ^ 47 < securityBoundEval vp128s.params (256 ^ 16) 2 1 (2 ^ 80) (2 ^ 10)

/-- The evaluator denotes the symbolic bound of `slh_bound`. -/
theorem slhFloor_eq (qh qs : ℕ) :
    rationalValue (securityBoundEval vp128s.params (256 ^ 16) 2 1 qh qs) =
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  rationalValue_securityBoundEval vp128s.params (by norm_num) 2 1 qh qs

end Wallet.PQ.Kat.SlhFloor
