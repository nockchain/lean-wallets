/-
  Wallet.PQ.Sec.Corollaries3 — the SHA-256 counter and restore-aware
  wallet results with `Valid` and `p ≤ 2^16` discharged; the only hypothesis is the wallet's own.
-/
import Wallet.PQ.Sec.Corollaries2
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash PRFScheme
open scoped ENNReal

namespace Wallet.PQ

/-- SHA-256 counter wallet: no hypothesis beyond the RFC 8554 parameter choice. -/
theorem lms_euf_cma_sha256_counter (hh : ℕ) (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25)
    (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)
    (A : CounterAdversary (n := 32)) :
    unforgeableAdvantage ProbCompRuntime.probComp (counterWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) ≤
      prfAdvantage (seedPrf sha256Hash) (Bprf sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (counterWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      SM_DT_RTCR_Advantage (Bmsg sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (counterWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      SM_DT_TCR_Advantage (Bchain sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (counterWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      SM_DT_TCR_Advantage (Bpk sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (counterWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      SM_DT_TCR_Advantage (Bleaf sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (counterWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      SM_DT_TCR_Advantage (Bintr sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (counterWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      ∑ q ∈ Finset.range (2 ^ (lmsSha256M32 hh (lmotsSha256N32 lw)).h), ∑ i ∈ Finset.range (lmsSha256M32 hh (lmotsSha256N32 lw)).ots.p,
        (∑ α ∈ Finset.range ((lmsSha256M32 hh (lmotsSha256N32 lw)).ots.w - 1),
            SM_DT_PRE_Advantage (Bpre sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (counterWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) q i α) +
         ∑ k ∈ Finset.range ((lmsSha256M32 hh (lmotsSha256N32 lw)).ots.w - 2),
            SM_DT_UD_Advantage (Bud sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (counterWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) q i k)) := by
  have hP : (lmsSha256M32 hh (lmotsSha256N32 lw)).Valid := by
    rcases hhh with rfl | rfl | rfl | rfl | rfl
    · exact lms_valid_h5 lw hlw
    · exact lms_valid_h10 lw hlw
    · exact lms_valid_h15 lw hlw
    · exact lms_valid_h20 lw hlw
    · exact lms_valid_h25 lw hlw
  have hp16 : (lmsSha256M32 hh (lmotsSha256N32 lw)).ots.p ≤ 2 ^ 16 := lms_p_le_16 lw hlw
  exact lms_euf_cma_counter sha256Hash _ hP hp16 A

/-- SHA-256 restore-aware wallet: only `WalletReleased`. -/
theorem lms_euf_cma_sha256_wallet (hh : ℕ) (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25)
    (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)
    (A : WalletAdversary (n := 32))
    (hR : WalletReleased (lmsSha256M32 hh (lmotsSha256N32 lw)) A) :
    unforgeableAdvantage ProbCompRuntime.probComp (walletWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) ≤
      prfAdvantage (seedPrf sha256Hash) (Bprf sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (walletWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      SM_DT_RTCR_Advantage (Bmsg sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (walletWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      SM_DT_TCR_Advantage (Bchain sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (walletWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      SM_DT_TCR_Advantage (Bpk sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (walletWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      SM_DT_TCR_Advantage (Bleaf sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (walletWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      SM_DT_TCR_Advantage (Bintr sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (walletWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A)) +
      ∑ q ∈ Finset.range (2 ^ (lmsSha256M32 hh (lmotsSha256N32 lw)).h), ∑ i ∈ Finset.range (lmsSha256M32 hh (lmotsSha256N32 lw)).ots.p,
        (∑ α ∈ Finset.range ((lmsSha256M32 hh (lmotsSha256N32 lw)).ots.w - 1),
            SM_DT_PRE_Advantage (Bpre sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (walletWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) q i α) +
         ∑ k ∈ Finset.range ((lmsSha256M32 hh (lmotsSha256N32 lw)).ots.w - 2),
            SM_DT_UD_Advantage (Bud sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) (walletWrap sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) q i k)) := by
  have hP : (lmsSha256M32 hh (lmotsSha256N32 lw)).Valid := by
    rcases hhh with rfl | rfl | rfl | rfl | rfl
    · exact lms_valid_h5 lw hlw
    · exact lms_valid_h10 lw hlw
    · exact lms_valid_h15 lw hlw
    · exact lms_valid_h20 lw hlw
    · exact lms_valid_h25 lw hlw
  have hp16 : (lmsSha256M32 hh (lmotsSha256N32 lw)).ots.p ≤ 2 ^ 16 := lms_p_le_16 lw hlw
  exact lms_euf_cma_wallet sha256Hash _ hP hp16 A hR

end Wallet.PQ
