import Wallet.PQ.AxiomsOr
set_option autoImplicit false

/-!
# the OR-combiner over `ProbComp` without the `KeygenSwap` hypothesis
-/

open OracleComp OracleSpec SignatureAlg MeasureTheory Wallet.PQ.Or

namespace Wallet.PQ.OrProb

variable {M PK₁ SK₁ T₁ PK₂ SK₂ T₂ : Type}

theorem keygenSwap_probComp (S₁ : SignatureAlg ProbComp M PK₁ SK₁ T₁)
    (S₂ : SignatureAlg ProbComp M PK₂ SK₂ T₂) :
    KeygenSwap S₁ S₂ ProbCompRuntime.probComp := by
  intro R _ f
  exact evalDist_bind_bind_swap_of_uniform S₁.keygen S₂.keygen f

theorem orAlg_euf_cma_probComp (S₁ : SignatureAlg ProbComp M PK₁ SK₁ T₁)
    (S₂ : SignatureAlg ProbComp M PK₂ SK₂ T₂) (pol : M → Bool)
    (A : UnforgeableAdversary (orAlg S₁ S₂ pol))
    (v₁ : PK₁ → M → T₁ → Bool) (v₂ : PK₂ → M → T₂ → Bool) (d₁ : T₁) (d₂ : T₂)
    (hv₁ : ∀ pk m σ, S₁.verify pk m σ = pure (v₁ pk m σ))
    (hv₂ : ∀ pk m σ, S₂.verify pk m σ = pure (v₂ pk m σ)) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      unforgeableAdvantage ProbCompRuntime.probComp (left S₁ S₂ pol A d₁) +
        unforgeableAdvantage ProbCompRuntime.probComp (right S₁ S₂ pol A d₂) :=
  orAlg_euf_cma S₁ S₂ pol A v₁ v₂ d₁ d₂ hv₁ hv₂ _ (keygenSwap_probComp S₁ S₂)

end Wallet.PQ.OrProb

namespace Wallet.PQ.OrInst
open Wallet.PQ.OrProb

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

theorem lmsOr_euf_cma' (pol : Leaf P × List UInt8 → Bool)
    (A : UnforgeableAdversary (lmsOr h P pol)) (d : LmsSig n) :
    unforgeableAdvantage ProbCompRuntime.probComp A ≤
      unforgeableAdvantage ProbCompRuntime.probComp (left (lmsAlg h P) (lmsAlg h P) pol A d) +
        unforgeableAdvantage ProbCompRuntime.probComp (right (lmsAlg h P) (lmsAlg h P) pol A d) :=
  lmsOr_euf_cma h P pol A d (keygenSwap_probComp _ _)

end Wallet.PQ.OrInst
