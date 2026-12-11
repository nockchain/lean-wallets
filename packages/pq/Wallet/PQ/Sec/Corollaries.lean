/-
  Wallet.PQ.Sec.Corollaries — `lms_euf_cma_residual` for the wrapped counter and restore-aware
  wallets, with the `LeafDistinct` hypothesis discharged.
-/
import Wallet.PQ.Sec.Residual
import Wallet.PQ.StateGame
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash
open scoped ENNReal

namespace Wallet.PQ
section cor
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- Residual bound for the counter wallet; no `LeafDistinct` hypothesis. -/
theorem lms_euf_cma_residual_counter (hP : P.Valid) (A : CounterAdversary (n := n)) :
    unforgeableAdvantage ProbCompRuntime.probComp (counterWrap h P A) ≤
      SM_DT_RTCR_Advantage (Bmsg h P (counterWrap h P A)) +
        SM_DT_TCR_Advantage (Bchain h P (counterWrap h P A)) +
        SM_DT_TCR_Advantage (Bpk h P (counterWrap h P A)) +
        SM_DT_TCR_Advantage (Bleaf h P (counterWrap h P A)) +
        SM_DT_TCR_Advantage (Bintr h P (counterWrap h P A)) +
        ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
          chainPreAdv h P (counterWrap h P A) q i :=
  lms_euf_cma_residual h P (counterWrap h P A) hP (counterWrap_leafDistinct h P A)

/-- Residual bound for the restore-aware wallet; only `WalletReleased`. -/
theorem lms_euf_cma_residual_wallet (hP : P.Valid) (A : WalletAdversary (n := n))
    (hR : WalletReleased P A) :
    unforgeableAdvantage ProbCompRuntime.probComp (walletWrap h P A) ≤
      SM_DT_RTCR_Advantage (Bmsg h P (walletWrap h P A)) +
        SM_DT_TCR_Advantage (Bchain h P (walletWrap h P A)) +
        SM_DT_TCR_Advantage (Bpk h P (walletWrap h P A)) +
        SM_DT_TCR_Advantage (Bleaf h P (walletWrap h P A)) +
        SM_DT_TCR_Advantage (Bintr h P (walletWrap h P A)) +
        ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
          chainPreAdv h P (walletWrap h P A) q i :=
  lms_euf_cma_residual h P (walletWrap h P A) hP (walletWrap_leafDistinct h P A hR)

end cor
end Wallet.PQ
