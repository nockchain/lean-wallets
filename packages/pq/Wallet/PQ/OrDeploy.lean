import Wallet.PQ.OrSlhDet
set_option autoImplicit false

/-!
# the game-level `getD` bridge

The verifier `deployedVerify` takes the LMS leaf `q` from the signature itself and has no `Option` leaf:
`deployedVerify` checks `P.verify` (the RFC 8554 Algorithm 6a verifier, `lmsVerify_eq_rfc`) on an `inl`
signature and the SLH-DSA check on `msg₂` of the bytes on an `inr` signature. The adversary of the
deployed game outputs `(bytes, signature)`; it wins iff `deployedVerify` accepts and the bytes were never
signed (freshness on bytes, as in the keyed game). `liftD A` runs `A` and attaches the policy that
selects the leaf named in the signature, so `deployed_le_keyed` reduces the deployed game to the keyed one
(`orAlgK`, `getD`) for which `lmsSlhOr_euf_cma'` and `lmsSlhOrDet_euf_cma'` are proved.
-/

open OracleComp OracleSpec SignatureAlg SLHDSA SLHDSA.Security SLHDSA.Concrete
open Wallet.PQ.OrKey Wallet.PQ.RomLift Wallet.PQ.RomRt Wallet.PQ.RomQB Wallet.PQ.OrSlh
  Wallet.PQ.OrSlhDet
open scoped ENNReal
open TweakableHash PRFScheme

namespace Wallet.PQ.OrDeploy

theorem verify_q_lt {n : ℕ} (h : LmsHash n) (P : LmsParams n) (pk : LmsPub n) (b : List UInt8)
    (σ : LmsSig n) (hv : P.verify h pk b σ = true) : σ.q < 2 ^ P.h := by
  unfold LmsParams.verify at hv
  split_ifs at hv with hw
  simp only [LmsParams.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
  exact hw.1.2

section generic

open scoped Classical

variable {ι : Type} {spec : OracleSpec ι} {n : ℕ} (h : LmsHash n) (P : LmsParams n)
  {SK₁ PK₂ SK₂ T₂ : Type}
  (S₁ : SignatureAlg (OracleComp spec) (Leaf P × List UInt8) (LmsPub n) SK₁ (LmsSig n))
  (S₂ : SignatureAlg (OracleComp spec) (List UInt8) PK₂ SK₂ T₂)

/-- The deployed verifier: the leaf is the one in the LMS signature (no `Option` leaf). -/
def deployedVerify (pk : LmsPub n × PK₂) (b : List UInt8) :
    (LmsSig n ⊕ T₂) → OracleComp spec Bool
  | .inl σ => pure (P.verify h pk.1 b σ)
  | .inr τ => S₂.verify pk.2 (msg₂ (P := P) (none, b)) τ

/-- Adversary of the deployed game: it outputs the transaction bytes and a signature. -/
structure DeployedAdv (_S₂ : SignatureAlg (OracleComp spec) (List UInt8) PK₂ SK₂ T₂) where
  main : (LmsPub n × PK₂) →
    OracleComp (spec + (M P →ₒ (LmsSig n ⊕ T₂))) (List UInt8 × (LmsSig n ⊕ T₂))

/-- The branch policy that selects the leaf named in the signature, if it is in range. -/
def polOf : (LmsSig n ⊕ T₂) → Option (Leaf P)
  | .inl σ => if hq : σ.q < 2 ^ P.h then some ⟨σ.q, hq⟩ else none
  | .inr _ => none

/-- The deployed experiment: same key generation, signing oracle and lock as the keyed experiment of
`orAlgK S₁ S₂ …`; the adversary wins iff `deployedVerify` accepts and the bytes are fresh. -/
noncomputable def deployedExperiment (A : DeployedAdv P S₂) :
    OracleComp spec Bool := do
  let (pk, sk) ← (orAlgK S₁ S₂ (pol P) (msg₁ P) (msg₂ (P := P))).keygen
  let ((b, σ), log) ← (orAlgK S₁ S₂ (pol P) (msg₁ P) (msg₂ (P := P))).runWithSigningOracle pk sk
    (A.main pk)
  let v ← deployedVerify h P S₂ pk b σ
  return !decide (b ∈ log.map (fun e => e.1.2)) && v

noncomputable def deployedAdvantage (rt : ProbCompRuntime (OracleComp spec))
    (A : DeployedAdv P S₂) : ENNReal :=
  rt.evalDist (deployedExperiment h P S₁ S₂ A) {true}

/-- The lift of a deployed adversary to a keyed adversary: it outputs `((polOf σ, b), σ)`. -/
def liftD (A : DeployedAdv P S₂) :
    UnforgeableAdversary (orAlgK S₁ S₂ (pol P) (msg₁ P) (msg₂ (P := P))) where
  main pk := (fun r => ((polOf P r.2, r.1), r.2)) <$> A.main pk

end generic

section bridge

open scoped Classical

variable {σ' : Type} {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t : hs.Domain, SampleableType (hs.Range t)]
  {n : ℕ} (h : LmsHash n) (P : LmsParams n) {SK₁ PK₂ SK₂ T₂ : Type}
  (S₁ : SignatureAlg (OracleComp (unifSpec + hs)) (Leaf P × List UInt8) (LmsPub n) SK₁ (LmsSig n))
  (S₂ : SignatureAlg (OracleComp (unifSpec + hs)) (List UInt8) PK₂ SK₂ T₂)

omit [DecidableEq ι] [∀ t : hs.Domain, SampleableType (hs.Range t)] in
theorem run'_bind_le {σ α : Type} (impl : QueryImpl (unifSpec + hs) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + hs) α) (k k₁ : α → OracleComp (unifSpec + hs) Bool) (s : σ)
    (hk : ∀ x s', 𝒟[(simulateQ impl (k x)).run' s'] {true} ≤
        𝒟[(simulateQ impl (k₁ x)).run' s'] {true}) :
    𝒟[(simulateQ impl (oa >>= k)).run' s] {true} ≤
      𝒟[(simulateQ impl (oa >>= k₁)).run' s] {true} := by
  have := run'_bind_le_add impl oa k k₁ (fun _ => (pure false : OracleComp (unifSpec + hs) Bool)) s
    (fun x s' => by
      refine (hk x s').trans ?_
      exact le_self_add)
  simpa using this

omit [DecidableEq ι] [∀ t : hs.Domain, SampleableType (hs.Range t)] in
theorem pure_le (impl : QueryImpl (unifSpec + hs) (StateT σ' ProbComp)) (a b : Bool)
    (hab : a = true → b = true) (s : σ') :
    𝒟[(simulateQ impl (pure a : OracleComp (unifSpec + hs) Bool)).run' s] {true} ≤
      𝒟[(simulateQ impl (pure b : OracleComp (unifSpec + hs) Bool)).run' s] {true} := by
  have := tail_mono impl (pure () : OracleComp (unifSpec + hs) Unit) (fun _ => a) (fun _ => b)
    (fun _ => hab) s
  simpa using this

variable (hv : ∀ (pk : LmsPub n) (q : Leaf P) (b : List UInt8) (σ : LmsSig n),
  S₁.verify pk (q, b) σ = pure (decide (σ.q = q.val) && P.verify h pk b σ))

include hv

omit [DecidableEq ι] [∀ t : hs.Domain, SampleableType (hs.Range t)] in
/-- Pointwise tail comparison: whatever the deployed verifier accepts, the keyed verifier at
`(polOf σ, b)` accepts too (same freshness list). -/
theorem tail_le (impl : QueryImpl (unifSpec + hs) (StateT σ' ProbComp)) (pk : LmsPub n × PK₂)
    (b : List UInt8) (sg : LmsSig n ⊕ T₂) (L : List (List UInt8)) (s : σ') :
    𝒟[(simulateQ impl (deployedVerify h P S₂ pk b sg >>= fun v =>
        (pure (!decide (b ∈ L) && v) : OracleComp (unifSpec + hs) Bool))).run' s] {true} ≤
      𝒟[(simulateQ impl ((orAlgK S₁ S₂ (pol P) (msg₁ P) (msg₂ (P := P))).verify pk
          (polOf P sg, b) sg >>= fun v =>
        (pure (!decide (b ∈ L) && v) : OracleComp (unifSpec + hs) Bool))).run' s] {true} := by
  rcases sg with σ | τ
  · rw [orAlgK_verify_inl]
    have e : msg₁ P (polOf P (Sum.inl σ : LmsSig n ⊕ T₂), b) =
        ((polOf P (Sum.inl σ : LmsSig n ⊕ T₂)).getD 0, b) := rfl
    rw [e, hv]
    simp only [deployedVerify, pure_bind]
    refine pure_le _ _ _ ?_ _
    intro hb
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hb ⊢
    refine ⟨hb.1, ?_, hb.2⟩
    have hq := verify_q_lt h P _ _ _ hb.2
    simp [polOf, hq]
  · rw [orAlgK_verify_inr]
    exact le_rfl

/-- **Bridge.** In the ROM, the deployed game is no easier to win than the keyed game (`getD`
policy, freshness on bytes) played by `liftD A`. -/
theorem deployed_le_keyed (A : DeployedAdv P S₂) :
    deployedAdvantage h P S₁ S₂ (ProbCompRuntime.rom hs) A ≤
      keyedAdvantage (ProbCompRuntime.rom hs) Prod.snd (liftD P S₁ S₂ A) := by
  unfold deployedAdvantage keyedAdvantage
  rw [ProbCompRuntime.rom_evalDist, ProbCompRuntime.rom_evalDist]
  have e : keyedUnforgeableExperiment Prod.snd (liftD P S₁ S₂ A) =
      ((orAlgK S₁ S₂ (pol P) (msg₁ P) (msg₂ (P := P))).keygen >>= fun a =>
        (orAlgK S₁ S₂ (pol P) (msg₁ P) (msg₂ (P := P))).runWithSigningOracle a.1 a.2
          (A.main a.1) >>= fun z =>
        (orAlgK S₁ S₂ (pol P) (msg₁ P) (msg₂ (P := P))).verify a.1 (polOf P z.1.2, z.1.1) z.1.2 >>=
          fun v => pure (!decide (z.1.1 ∈ z.2.map (fun e => e.1.2)) && v)) := by
    simp only [keyedUnforgeableExperiment, liftD, Wire.runWithSigningOracle_map, bind_map_left]
    refine bind_congr fun a => bind_congr fun z => ?_
    rcases z with ⟨⟨b, σ⟩, log⟩
    simp only [Prod.map]
    congr!
  have d : deployedExperiment h P S₁ S₂ A =
      ((orAlgK S₁ S₂ (pol P) (msg₁ P) (msg₂ (P := P))).keygen >>= fun a =>
        (orAlgK S₁ S₂ (pol P) (msg₁ P) (msg₂ (P := P))).runWithSigningOracle a.1 a.2
          (A.main a.1) >>= fun z =>
        deployedVerify h P S₂ a.1 z.1.1 z.1.2 >>=
          fun v => pure (!decide (z.1.1 ∈ z.2.map (fun e => e.1.2)) && v)) := rfl
  rw [e, d]
  refine run'_bind_le _ _ _ _ _ fun a s' => ?_
  refine run'_bind_le _ _ _ _ _ fun z s'' => ?_
  exact tail_le h P S₁ S₂ hv _ _ _ _ _ _

end bridge

section corollaries

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- The ROM lift of `lmsAlg` has the verifier shape `deployed_le_keyed` needs. -/
theorem lmsAlg_map_verify (pk : LmsPub n) (q : Leaf P) (b : List UInt8) (σ : LmsSig n) :
    ((lmsAlg h P).map (liftRom (hashSpec slhCore))).verify pk (q, b) σ =
      pure (decide (σ.q = q.val) && P.verify h pk b σ) := by
  change liftRom (hashSpec slhCore) ((lmsAlg h P).verify pk (q, b) σ) = _
  rw [lmsAlg_verify_eq]
  simp

/-- Same for the deterministic-randomiser scheme (`lmsAlgDet_verify_eq`). -/
theorem lmsAlgDet_map_verify (pk : LmsPub n) (q : Leaf P) (b : List UInt8) (σ : LmsSig n) :
    ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))).verify pk (q, b) σ =
      pure (decide (σ.q = q.val) && P.verify h pk b σ) := by
  change liftRom (hashSpec slhCore) ((lmsAlgDet h P).verify pk (q, b) σ) = _
  rw [lmsAlgDet_verify_eq, lmsAlg_verify_eq]
  simp

/-- **Deployed-game headline, random randomiser `C`.** Advantage of a deployed adversary (leaf taken from
the LMS signature, no `Option` leaf, freshness on bytes) against the two-branch lock is at most the LMS
bound for `simRo (leftK (liftD A))` plus the SLH-DSA-SHA2-128s ROM bound. Hypotheses on `liftD A`. -/
theorem deployedOr_euf_cma (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : DeployedAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A).RomQueryBound
      qh qs)
    (hA : ∀ pk, IsQueryBound
      ((liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A).main pk)
      ([] : List (Leaf P)) (af P) (ac P)) :
    deployedAdvantage h P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (ProbCompRuntime.rom (hashSpec slhCore)) A ≤
      lmsRhs h P (simRo (leftK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol P) (msg₁ P) (msg₂ (P := P))
        (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A) d₁)) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  (deployed_le_keyed h P _ (slhS optRand pkSeedDist) (lmsAlg_map_verify h P) A).trans
    (lmsSlhOr_euf_cma' h P hP hp16 optRand pkSeedDist _ d₁ d₂ qh qs hb hA)

/-- **Deployed-game headline, deterministic randomiser** `C_q := seedPrf (I, (q, 0xFFFD))`. -/
theorem deployedOr_euf_cma_det (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : DeployedAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A).RomQueryBound
      qh qs)
    (hA : ∀ pk, IsQueryBound
      ((liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A).main pk)
      ([] : List (Leaf P)) (af P) (ac P)) :
    deployedAdvantage h P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (ProbCompRuntime.rom (hashSpec slhCore)) A ≤
      (prfAdvantage (seedPrf h)
          (BprfDet h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A) d₁))) +
        prfAdvantage (seedPrf h)
          (BprfWin h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A) d₁)))) +
        lmsRhs h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A) d₁)))) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  (deployed_le_keyed h P _ (slhS optRand pkSeedDist) (lmsAlgDet_map_verify h P) A).trans
    (lmsSlhOrDet_euf_cma' h P hP hpC optRand pkSeedDist _ d₁ d₂ qh qs hb hA)


/-- **SHA-256 instance of the deployed-game headline.** `LMS_SHA256_M32` at height 5 or 10 with LMOTS W = 4,
`Valid` and `p ≤ cTag` discharged; `pkSeedDist` stays general. -/
theorem deployedOr_euf_cma_det_sha256 (hh : ℕ) (hhh : hh = 5 ∨ hh = 10)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : DeployedAdv (lmsSha256M32 hh (lmotsSha256N32 4)) (slhS optRand pkSeedDist)) (d₁ : LmsSig 32)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD (lmsSha256M32 hh (lmotsSha256N32 4)) ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4))).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A).RomQueryBound
      qh qs)
    (hA : ∀ pk, IsQueryBound
      ((liftD (lmsSha256M32 hh (lmotsSha256N32 4)) ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4))).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A).main pk)
      ([] : List (Leaf (lmsSha256M32 hh (lmotsSha256N32 4)))) (af (lmsSha256M32 hh (lmotsSha256N32 4))) (ac (lmsSha256M32 hh (lmotsSha256N32 4)))) :
    deployedAdvantage sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4)) ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4))).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (ProbCompRuntime.rom (hashSpec slhCore)) A ≤
      (prfAdvantage (seedPrf sha256Hash)
          (BprfDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4)) (simRo (leftK ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4))).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol (lmsSha256M32 hh (lmotsSha256N32 4))) (msg₁ (lmsSha256M32 hh (lmotsSha256N32 4))) (msg₂ (P := lmsSha256M32 hh (lmotsSha256N32 4)))
            (liftD (lmsSha256M32 hh (lmotsSha256N32 4)) ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4))).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A) d₁))) +
        prfAdvantage (seedPrf sha256Hash)
          (BprfWin sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4)) (toRand sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4)) (simRo (leftK ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4))).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol (lmsSha256M32 hh (lmotsSha256N32 4))) (msg₁ (lmsSha256M32 hh (lmotsSha256N32 4))) (msg₂ (P := lmsSha256M32 hh (lmotsSha256N32 4)))
            (liftD (lmsSha256M32 hh (lmotsSha256N32 4)) ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4))).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A) d₁)))) +
        lmsRhs sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4)) (toRand sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4)) (simRo (leftK ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4))).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol (lmsSha256M32 hh (lmotsSha256N32 4))) (msg₁ (lmsSha256M32 hh (lmotsSha256N32 4))) (msg₂ (P := lmsSha256M32 hh (lmotsSha256N32 4)))
            (liftD (lmsSha256M32 hh (lmotsSha256N32 4)) ((lmsAlgDet sha256Hash (lmsSha256M32 hh (lmotsSha256N32 4))).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist) A) d₁)))) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs := by
  have hP : (lmsSha256M32 hh (lmotsSha256N32 4)).Valid := by
    rcases hhh with rfl | rfl
    · exact lms_valid_h5 4 (Or.inr (Or.inr (Or.inl rfl)))
    · exact lms_valid_h10 4 (Or.inr (Or.inr (Or.inl rfl)))
  exact deployedOr_euf_cma_det sha256Hash _ hP (lms_p_le_cTag 4 (Or.inr (Or.inr (Or.inl rfl))))
    optRand pkSeedDist A d₁ d₂ qh qs hb hA

end corollaries

end Wallet.PQ.OrDeploy
