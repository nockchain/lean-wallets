import Wallet.PQ.OrDeploy
import Wallet.PQ.Wallet.Kdf
set_option autoImplicit false
set_option linter.constructorNameAsVariable false

/-!
# The deployed PK.seed distribution (MA-1 conditioned) for the SLH-DSA branch

The key rule (§3.2, MA-1) is modelled as drawing PK.seed uniform *conditioned on* `¬ ma1Reject`. All headlines take
`pkSeedDist` as a parameter (the bound does not depend on it); here it is instantiated at the deployed
distribution. Only abstract `Fintype` instances are used; the 2^128 seeds are never enumerated.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security SLHDSA.Concrete
open Wallet.PQ.OrSlh Wallet.PQ.Kdf Wallet.PQ.OrKey Wallet.PQ.RomLift Wallet.PQ.RomRt Wallet.PQ.RomQB
  Wallet.PQ.OrSlhDet Wallet.PQ.OrDeploy
open scoped ENNReal
open TweakableHash PRFScheme

namespace Wallet.PQ.OrSlhMa1

/-- The MA-1 acceptance predicate on a PK.seed. -/
abbrev ma1Ok (s : slhCore.PkSeed) : Prop := ma1RejectW s.toList = false

/-- A concrete accepted seed (`0xFF` bytes). -/
def seedOk : slhCore.PkSeed := Vector.replicate 16 (0xFF : UInt8)

theorem seedOk_ok : ma1Ok seedOk := by
  unfold ma1Ok seedOk
  decide

instance : Fintype slhCore.PkSeed := inferInstanceAs (Fintype (Bytes vp128s.params.n))

instance : Nonempty {s : slhCore.PkSeed // ma1Ok s} := ⟨⟨seedOk, seedOk_ok⟩⟩

/-- Uniform sampler on the MA-1-accepted PK.seeds (abstract `ofFintype`; no enumeration). -/
noncomputable instance ma1Sampleable : SampleableType {s : slhCore.PkSeed // ma1Ok s} :=
  SampleableType.subtype slhCore.PkSeed ma1Ok

/-- The deployed PK.seed distribution: uniform over seeds with `ma1RejectW = false`. -/
noncomputable def ma1PkSeedDist : ProbComp slhCore.PkSeed :=
  Subtype.val <$> ($ᵗ {s : slhCore.PkSeed // ma1Ok s})

theorem ma1PkSeedDist_support : ∀ s ∈ support ma1PkSeedDist, ma1RejectW s.toList = false := by
  intro s hs
  unfold ma1PkSeedDist at hs
  rw [support_map] at hs
  obtain ⟨x, _, rfl⟩ := hs
  exact x.2

/-- **Deployed headline at the deployed key distribution** (`deployedOr_euf_cma_det` at `ma1PkSeedDist`). -/
theorem deployedOr_euf_cma_det_ma1 {n : ℕ} (h : LmsHash n) (P : LmsParams n) (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (A : DeployedAdv P (slhS optRand ma1PkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand ma1PkSeedDist) A).RomQueryBound
      qh qs)
    (hA : ∀ pk, IsQueryBound
      ((liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand ma1PkSeedDist) A).main pk)
      ([] : List (Leaf P)) (af P) (ac P)) :
    deployedAdvantage h P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand ma1PkSeedDist)
        (ProbCompRuntime.rom (hashSpec slhCore)) A ≤
      (prfAdvantage (seedPrf h)
          (BprfDet h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand ma1PkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand ma1PkSeedDist) A) d₁))) +
        prfAdvantage (seedPrf h)
          (BprfWin h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand ma1PkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand ma1PkSeedDist) A) d₁)))) +
        lmsRhs h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand ma1PkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand ma1PkSeedDist) A) d₁)))) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  Wallet.PQ.OrDeploy.deployedOr_euf_cma_det h P hP hpC optRand ma1PkSeedDist A d₁ d₂ qh qs hb hA

end Wallet.PQ.OrSlhMa1
