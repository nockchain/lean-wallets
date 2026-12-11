/-
  Wallet.PQ.Sec.Corollaries2 — `lms_euf_cma` for the wrapped counter and restore-aware wallets,
  and the SHA-256 instance over the RFC 8554 parameter sets with `Valid` and `p ≤ 2^16` discharged.
-/
import Wallet.PQ.Sec.Euf
import Wallet.PQ.Sec.Corollaries
import Wallet.PQ.Hash.Sha256
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash PRFScheme
open scoped ENNReal

namespace Wallet.PQ
section cor2
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- `lms_euf_cma` for the counter wallet; no `LeafDistinct` hypothesis. -/
theorem lms_euf_cma_counter (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : CounterAdversary (n := n)) :
    unforgeableAdvantage ProbCompRuntime.probComp (counterWrap h P A) ≤
      prfAdvantage (seedPrf h) (Bprf h P (counterWrap h P A)) +
      SM_DT_RTCR_Advantage (Bmsg h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bchain h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bpk h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bleaf h P (counterWrap h P A)) +
      SM_DT_TCR_Advantage (Bintr h P (counterWrap h P A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (counterWrap h P A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (counterWrap h P A) q i k)) :=
  lms_euf_cma h P (counterWrap h P A) hP hp16 (counterWrap_leafDistinct h P A)

/-- `lms_euf_cma` for the restore-aware wallet; only `WalletReleased`. -/
theorem lms_euf_cma_wallet (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) (A : WalletAdversary (n := n))
    (hR : WalletReleased P A) :
    unforgeableAdvantage ProbCompRuntime.probComp (walletWrap h P A) ≤
      prfAdvantage (seedPrf h) (Bprf h P (walletWrap h P A)) +
      SM_DT_RTCR_Advantage (Bmsg h P (walletWrap h P A)) +
      SM_DT_TCR_Advantage (Bchain h P (walletWrap h P A)) +
      SM_DT_TCR_Advantage (Bpk h P (walletWrap h P A)) +
      SM_DT_TCR_Advantage (Bleaf h P (walletWrap h P A)) +
      SM_DT_TCR_Advantage (Bintr h P (walletWrap h P A)) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P (walletWrap h P A) q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P (walletWrap h P A) q i k)) :=
  lms_euf_cma h P (walletWrap h P A) hP hp16 (walletWrap_leafDistinct h P A hR)

end cor2

theorem lms_valid_h15 (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) :
    (lmsSha256M32 15 (lmotsSha256N32 lw)).Valid := by
  rcases hlw with rfl | rfl | rfl | rfl <;> decide
theorem lms_valid_h20 (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) :
    (lmsSha256M32 20 (lmotsSha256N32 lw)).Valid := by
  rcases hlw with rfl | rfl | rfl | rfl <;> decide
theorem lms_valid_h25 (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) :
    (lmsSha256M32 25 (lmotsSha256N32 lw)).Valid := by
  rcases hlw with rfl | rfl | rfl | rfl <;> decide

theorem lms_p_le_16 (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) :
    (lmotsSha256N32 lw).p ≤ 2 ^ 16 := by
  rcases hlw with rfl | rfl | rfl | rfl <;> decide

/-- **`lms_euf_cma_sha256`** the SHA-256 instance over RFC 8554 Table 2 (h ∈ {5,10,15,20,25}) with
LMOTS_SHA256_N32_W{1,2,4,8}; `Valid` and `p ≤ 2^16` are discharged, only leaf-distinctness remains. -/
theorem lms_euf_cma_sha256 (hh : ℕ) (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25)
    (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)
    (A : UnforgeableAdversary (lmsAlg sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))))
    (hA : ∀ pk, LeafDistinct (lmsSha256M32 hh (lmotsSha256N32 lw)) (A.main pk)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      prfAdvantage (seedPrf sha256Hash) (Bprf sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) +
      SM_DT_RTCR_Advantage (Bmsg sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) +
      SM_DT_TCR_Advantage (Bchain sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) +
      SM_DT_TCR_Advantage (Bpk sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) +
      SM_DT_TCR_Advantage (Bleaf sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) +
      SM_DT_TCR_Advantage (Bintr sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A) +
      ∑ q ∈ Finset.range (2 ^ (lmsSha256M32 hh (lmotsSha256N32 lw)).h),
        ∑ i ∈ Finset.range (lmsSha256M32 hh (lmotsSha256N32 lw)).ots.p,
        (∑ α ∈ Finset.range ((lmsSha256M32 hh (lmotsSha256N32 lw)).ots.w - 1),
            SM_DT_PRE_Advantage (Bpre sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A q i α) +
         ∑ k ∈ Finset.range ((lmsSha256M32 hh (lmotsSha256N32 lw)).ots.w - 2),
            SM_DT_UD_Advantage (Bud sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) A q i k)) := by
  have hP : (lmsSha256M32 hh (lmotsSha256N32 lw)).Valid := by
    rcases hhh with rfl | rfl | rfl | rfl | rfl
    · exact lms_valid_h5 lw hlw
    · exact lms_valid_h10 lw hlw
    · exact lms_valid_h15 lw hlw
    · exact lms_valid_h20 lw hlw
    · exact lms_valid_h25 lw hlw
  have hp16 : (lmsSha256M32 hh (lmotsSha256N32 lw)).ots.p ≤ 2 ^ 16 := lms_p_le_16 lw hlw
  exact lms_euf_cma sha256Hash _ A hP hp16 hA

end Wallet.PQ
