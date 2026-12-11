/-
  Wallet.PQ.Sec.Euf — `chainPre_sum_le` and the
  composed EUF-CMA theorem `lms_euf_cma`.
-/
import Wallet.PQ.Sec.Residual
import Wallet.PQ.Sec.ReducePrf
import Wallet.PQ.Sec.ReducePreUd
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash PRFScheme
open scoped ENNReal

namespace Wallet.PQ
section euf
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n) (A : UnforgeableAdversary (lmsAlg h P))

theorem chainPre_sum_le (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) :
    ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i ≤
      prfAdvantage (seedPrf h) (Bprf h P A) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P A q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P A q i k)) :=
  (chainPre_sum_le_G1 h P A).trans (add_le_add le_rfl (Finset.sum_le_sum fun q hq =>
    Finset.sum_le_sum fun i hi =>
      G1_hit_le h P A q i hP hp16 (Finset.mem_range.1 hq) (Finset.mem_range.1 hi)))

/-- **`lms_euf_cma`** (the per-leaf proof): EUF-CMA advantage of a leaf-distinct adversary is bounded by the PRF advantage
on the seed, rTCR/TCR advantages of the node/message reductions, and the SM-DT-PRE / SM-DT-UD advantages of the
chain hybrids. -/
theorem lms_euf_cma (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16)
    (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      prfAdvantage (seedPrf h) (Bprf h P A) + SM_DT_RTCR_Advantage (Bmsg h P A) +
      SM_DT_TCR_Advantage (Bchain h P A) + SM_DT_TCR_Advantage (Bpk h P A) +
      SM_DT_TCR_Advantage (Bleaf h P A) + SM_DT_TCR_Advantage (Bintr h P A) +
      ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p,
        (∑ α ∈ Finset.range (P.ots.w - 1), SM_DT_PRE_Advantage (Bpre h P A q i α) +
         ∑ k ∈ Finset.range (P.ots.w - 2), SM_DT_UD_Advantage (Bud h P A q i k)) :=
  calc _ ≤ _ := lms_euf_cma_residual h P A hP hA
    _ ≤ _ := add_le_add le_rfl (chainPre_sum_le h P A hP hp16)
    _ = _ := by ac_rfl

end euf
end Wallet.PQ
