/-
  Wallet.PQ.Sec.Residual — assembly of the stage-1 bound
  `lms_euf_cma_residual`: EUF-CMA advantage ≤ rTCR(Bmsg) + TCR(Bchain) + TCR(Bpk) + TCR(Bleaf) + TCR(Bintr)
  + ∑_{q<2^h} ∑_{i<p} chainPreAdv q i, from `euf_le_kinds_win` and the per-kind reductions.
-/
import Wallet.PQ.Sec.ReducePkLeaf
import Wallet.PQ.Sec.ReduceChain
import Wallet.PQ.Sec.ReduceNode
set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg TweakableHash
open scoped ENNReal

namespace Wallet.PQ

section residual
variable {n : ℕ} (h : LmsHash n) (P : LmsParams n) (A : UnforgeableAdversary (lmsAlg h P))

theorem msgWinPr_le_msgCollPr : msgWinPr h P A ≤ msgCollPr h P A :=
  prEvent_mono_of_support _ _ _ fun _ _ hz => hz.1

/-- Stage-1 bound with the node-kind term left abstract: any bound `X` on the winning `nodeTcr` probability. -/
theorem lms_euf_cma_residual_of_node (hP : P.Valid) (hA : ∀ pk, LeafDistinct P (A.main pk))
    (X : ℝ≥0∞) (hX : nodeTcrWinPr h P A ≤ X) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      SM_DT_RTCR_Advantage (Bmsg h P A) + SM_DT_TCR_Advantage (Bchain h P A) +
        SM_DT_TCR_Advantage (Bpk h P A) + SM_DT_TCR_Advantage (Bleaf h P A) + X +
        ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i := by
  refine (euf_le_kinds_win h P A hP hA).trans ?_
  have h1 := (msgWinPr_le_msgCollPr h P A).trans (msgCollPr_le h P A hA)
  have h2 := chainTcrWinPr_le h P hP A hA
  have h3 := pkTcrWinPr_le h P hP A hA
  have h4 := leafTcrWinPr_le h P hP A hA
  gcongr

/-- **`lms_euf_cma_residual`** (the residual form [kernel, classical adversary, C uniform per signature, leaf-distinct
adversaries]): EUF-CMA advantage ≤ rTCR(Bmsg) + TCR(Bchain) + TCR(Bpk) + TCR(Bleaf) + TCR(Bintr)
+ ∑_{q<2^h} ∑_{i<p} chainPreAdv q i.  The `chainPreAdv` residual is NOT reduced to a hash assumption here (`lms_euf_cma` does that). -/
theorem lms_euf_cma_residual (hP : P.Valid) (hA : ∀ pk, LeafDistinct P (A.main pk)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      SM_DT_RTCR_Advantage (Bmsg h P A) + SM_DT_TCR_Advantage (Bchain h P A) +
        SM_DT_TCR_Advantage (Bpk h P A) + SM_DT_TCR_Advantage (Bleaf h P A) +
        SM_DT_TCR_Advantage (Bintr h P A) +
        ∑ q ∈ Finset.range (2 ^ P.h), ∑ i ∈ Finset.range P.ots.p, chainPreAdv h P A q i :=
  lms_euf_cma_residual_of_node h P A hP hA _ (nodeTcrWinPr_le h P hP A hA)

end residual
end Wallet.PQ
