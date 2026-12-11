import Wallet.PQ.OrSlh
import Wallet.PQ.Sec.PrfC
set_option autoImplicit false

/-!
# the two-branch lock with the deterministic-randomiser LMS branch

`lmsSlhOrDet` is `lmsSlhOr` with `lmsAlgDet` (`C_q := seedPrf (I, (q, 0xFFFD))`) in place of `lmsAlg`.
The ROM OR-combiner is generic in the left scheme; only the LMS bound (`lms_euf_cma_det`) and the leaf
transfer are restated for `lmsAlgDet`. Caveats as in `lms_euf_cma_det`.
-/

open OracleComp OracleSpec SignatureAlg SLHDSA SLHDSA.Security SLHDSA.Concrete
open Wallet.PQ.OrKey Wallet.PQ.RomLift Wallet.PQ.RomRt Wallet.PQ.RomQB Wallet.PQ.OrSlh
open scoped ENNReal
open TweakableHash PRFScheme

namespace Wallet.PQ.OrSlhDet

section lms

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- The two-branch lock with the deterministic-randomiser LMS branch. -/
noncomputable abbrev lmsSlhOrDet (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed) :=
  orAlgK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) (pol P) (msg₁ P)
    (msg₂ (P := P))

/-- Leaf-distinctness transfer for the deterministic-randomiser lock. -/
theorem leafDistinct_simRo_leftK_det (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : UnforgeableAdversary (lmsSlhOrDet h P optRand pkSeedDist)) (d₁ : LmsSig n)
    (hA : ∀ pk, IsQueryBound (A.main pk) ([] : List (Leaf P)) (af P) (ac P)) (pk : LmsPub n) :
    LeafDistinct P ((simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol P) (msg₁ P) (msg₂ (P := P)) A d₁)).main pk) := by
  unfold LeafDistinct simRo
  simp only [StateT.run'_eq, isQueryBound_map_iff]
  refine roAdvImpl_bound P _ _ _ ?_
  refine isQueryBound_liftM_bind (sb := (Leaf P × List UInt8) →ₒ LmsSig n) (lf P) (lc P)
    (fun _ _ => trivial) (fun _ _ => rfl) _ _ _ fun b => ?_
  rw [isQueryBound_map_iff]
  exact leftImplK_bound P _ _ _ _ _ _ (hA _)

/-- **Headline for the deterministic-randomiser lock.** Keyed (tx-byte) advantage is at most the
`lms_euf_cma_det` bound at the derived adversary `simRo (leftK A)` plus the SLH-DSA-SHA2-128s ROM bound.
Hypotheses: `P.Valid`, `p ≤ 0xFFFD`, `A.RomQueryBound qh qs`, per-leaf freshness of `A`'s `some q` signing queries. -/
theorem lmsSlhOrDet_euf_cma' (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : UnforgeableAdversary (lmsSlhOrDet h P optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ) (hb : A.RomQueryBound qh qs)
    (hA : ∀ pk, IsQueryBound (A.main pk) ([] : List (Leaf P)) (af P) (ac P)) :
    keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd A ≤
      (prfAdvantage (seedPrf h)
          (BprfDet h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P)) A d₁))) +
        prfAdvantage (seedPrf h)
          (BprfWin h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P)) A d₁)))) +
        lmsRhs h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P)) A d₁)))) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs := by
  have h1 := orK_euf_cma_rom (hashSpec slhCore) ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
    (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P)) A Prod.snd Prod.snd (List.drop 2)
    (fun m => rfl) (fun m => by simp [msg₂]) d₁ d₂
    (keygenSwap_rom (hashSpec slhCore) _ _ (lmsAlgDet h P).keygen rfl)
  refine h1.trans (add_le_add ?_ ?_)
  · rw [romLift_adv_eq]
    refine (lms_euf_cma_det h P hP hpC _ (leafDistinct_simRo_leftK_det h P optRand pkSeedDist A d₁ hA)).trans ?_
    unfold lmsRhs
    simp only [add_assoc]
    exact le_rfl
  · exact slh_bound optRand pkSeedDist _ (romQueryBound_rightK_lift _ _ _ _ _ A d₂ hb)

end lms

/-- **SHA-256 instance** of `lmsSlhOrDet_euf_cma'`: `Valid` and `p ≤ 0xFFFD` discharged. -/
theorem lmsSlhOrDet_euf_cma_sha256' (hh : ℕ)
    (hhh : hh = 5 ∨ hh = 10 ∨ hh = 15 ∨ hh = 20 ∨ hh = 25)
    (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : UnforgeableAdversary (lmsSlhOrDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw)) optRand pkSeedDist))
    (d₁ : LmsSig 32) (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : A.RomQueryBound qh qs)
    (hA : ∀ pk, IsQueryBound (A.main pk) ([] : List (Leaf (lmsSha256M32 hh (lmotsSha256N32 lw))))
      (af (lmsSha256M32 hh (lmotsSha256N32 lw))) (ac (lmsSha256M32 hh (lmotsSha256N32 lw)))) :
    keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd A ≤
      (prfAdvantage (seedPrf sha256Hash)
          (BprfDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))
            (simRo (leftK ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))).map
              (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (pol (lmsSha256M32 hh (lmotsSha256N32 lw)))
              (msg₁ (lmsSha256M32 hh (lmotsSha256N32 lw)))
              (msg₂ (P := lmsSha256M32 hh (lmotsSha256N32 lw))) A d₁))) +
        prfAdvantage (seedPrf sha256Hash)
          (BprfWin sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))
            (toRand sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))
              (simRo (leftK ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))).map
                (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
                (pol (lmsSha256M32 hh (lmotsSha256N32 lw)))
                (msg₁ (lmsSha256M32 hh (lmotsSha256N32 lw)))
                (msg₂ (P := lmsSha256M32 hh (lmotsSha256N32 lw))) A d₁)))) +
        lmsRhs sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))
          (toRand sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))
            (simRo (leftK ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 lw))).map
              (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (pol (lmsSha256M32 hh (lmotsSha256N32 lw)))
              (msg₁ (lmsSha256M32 hh (lmotsSha256N32 lw)))
              (msg₂ (P := lmsSha256M32 hh (lmotsSha256N32 lw))) A d₁)))) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs := by
  have hP : (lmsSha256M32 hh (lmotsSha256N32 lw)).Valid := by
    rcases hhh with rfl | rfl | rfl | rfl | rfl
    · exact lms_valid_h5 lw hlw
    · exact lms_valid_h10 lw hlw
    · exact lms_valid_h15 lw hlw
    · exact lms_valid_h20 lw hlw
    · exact lms_valid_h25 lw hlw
  exact lmsSlhOrDet_euf_cma' sha256Hash _ hP (lms_p_le_cTag lw hlw) optRand pkSeedDist A d₁ d₂ qh qs hb hA

end Wallet.PQ.OrSlhDet
