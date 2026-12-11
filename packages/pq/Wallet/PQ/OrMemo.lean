import Wallet.PQ.OrDeploy
set_option autoImplicit false

/-!
# memo-counter, OR side: a host that picks `q`, with an arbitrary byte-keyed memo policy

The adversary of the deployed two-branch lock (`OrCounterAdv`) asks for a branch (`true` = LMS,
`false` = SLH-DSA) and message bytes, never a leaf.  The host (`orMemoImpl`) keeps a memo keyed by
(branch, bytes) in an ARBITRARY policy (`MemoPolicy`: abstract state,
`lookup`, `store`, no hypotheses).  A hit returns the cached signature with no oracle query.  A miss on
the LMS branch takes the fresh counter value `c` (refused at `c >= 2^h`, no wrap); a miss on the SLH
branch forwards to the SLH signing oracle.  Hash and uniform queries pass through unchanged.

`orMemoCounterWrap_af` : for every adversary and every policy, the per-leaf `IsQueryBound af ac`
holds for `liftD (orMemoCounterWrap A)`; the four `*_memo` corollaries are single applications of the
existing headlines with that hypothesis removed (`RomQueryBound` stays).

Caveats: the miss step (query, store, increment) is atomic in the model (host: the self-verify step under the signer lock,
executed tier only); one key, one process, one journal; the game is the wrapped game (by definition);
no restore.  Not kernel-checked here: anything about the host's real lookup/persistence.
-/

open OracleComp OracleSpec SignatureAlg SLHDSA SLHDSA.Security SLHDSA.Concrete
open Wallet.PQ.OrKey Wallet.PQ.RomLift Wallet.PQ.RomRt Wallet.PQ.RomQB Wallet.PQ.OrSlh
  Wallet.PQ.OrSlhDet Wallet.PQ.OrDeploy
open scoped ENNReal
open TweakableHash PRFScheme

namespace Wallet.PQ.OrMemo

/-- An abstract memo policy over cached values `σ`, keyed by (branch, bytes): a state, an initial state,
a lookup and a store.  No hypothesis on either operation (full, single-record, evicting and no-memo
hosts are all instances). -/
structure MemoPolicy (σ : Type) where
  St : Type
  init : St
  lookup : St → Bool × List UInt8 → Option σ
  store : St → Bool × List UInt8 → σ → St

/-- The full memo: every `((branch, bytes), σ)` kept, newest first. -/
def fullMemo (σ : Type) : MemoPolicy σ where
  St := List ((Bool × List UInt8) × σ)
  init := []
  lookup s k := ((s.find? (fun e => decide (e.1 = k))).map (·.2))
  store s k v := (k, v) :: s

/-- The no-memo policy (every request is a miss). -/
def noMemo (σ : Type) : MemoPolicy σ where
  St := Unit
  init := ()
  lookup _ _ := none
  store _ _ _ := ()

section generic

variable {ι : Type} {spec : OracleSpec ι} {n : ℕ} (P : LmsParams n) {SK₁ PK₂ SK₂ T₂ : Type}
  (S₁ : SignatureAlg (OracleComp spec) (Leaf P × List UInt8) (LmsPub n) SK₁ (LmsSig n))
  (S₂ : SignatureAlg (OracleComp spec) (List UInt8) PK₂ SK₂ T₂)

/-- OR host adversary: it asks for a branch (`true` = LMS, `false` = SLH) and bytes, never a leaf. -/
structure OrCounterAdv (_P : LmsParams n) (_S₂ : SignatureAlg (OracleComp spec) (List UInt8) PK₂ SK₂ T₂) where
  main : (LmsPub n × PK₂) →
    OracleComp (spec + ((Bool × List UInt8) →ₒ Option (LmsSig n ⊕ T₂))) (List UInt8 × (LmsSig n ⊕ T₂))

/-- The signing step of the host on a request `(b, m)` in state `(c, st)`. -/
noncomputable def orMemoStep (pol : MemoPolicy (LmsSig n ⊕ T₂)) (b : Bool) (m : List UInt8)
    (s : ℕ × pol.St) : OracleComp (spec + (M P →ₒ (LmsSig n ⊕ T₂)))
      (Option (LmsSig n ⊕ T₂) × (ℕ × pol.St)) :=
  match pol.lookup s.2 (b, m) with
  | some σ => pure (some σ, s)
  | none =>
    if b then
      (if hc : s.1 < 2 ^ P.h then do
        let σ ← liftM ((spec + (M P →ₒ (LmsSig n ⊕ T₂))).query (.inr (some ⟨s.1, hc⟩, m)))
        pure (some σ, (s.1 + 1, pol.store s.2 (b, m) σ))
      else pure (none, s))
    else do
      let τ ← liftM ((spec + (M P →ₒ (LmsSig n ⊕ T₂))).query (.inr (none, m)))
      pure (some τ, (s.1, pol.store s.2 (b, m) τ))

/-- The host handler: hash/uniform queries pass through, signing requests go through `orMemoStep`. -/
noncomputable def orMemoImpl (pol : MemoPolicy (LmsSig n ⊕ T₂)) :
    QueryImpl (spec + ((Bool × List UInt8) →ₒ Option (LmsSig n ⊕ T₂)))
      (StateT (ℕ × pol.St) (OracleComp (spec + (M P →ₒ (LmsSig n ⊕ T₂))))) :=
  fun t => match t with
  | .inl t => fun s => do
      let u ← liftM ((spec + (M P →ₒ (LmsSig n ⊕ T₂))).query (.inl t))
      pure (u, s)
  | .inr (b, m) => fun s => orMemoStep P pol b m s

/-- The deployed adversary obtained from a counter adversary and a memo policy. -/
noncomputable def orMemoCounterWrapPol (pol : MemoPolicy (LmsSig n ⊕ T₂))
    (A : OrCounterAdv P S₂) : DeployedAdv P S₂ where
  main pk := (fun r => r.1) <$> (simulateQ (orMemoImpl P pol) (A.main pk)).run (0, pol.init)

/-- The named instance: the full memo. -/
noncomputable def orMemoCounterWrap (A : OrCounterAdv P S₂) : DeployedAdv P S₂ :=
  orMemoCounterWrapPol P S₂ (fullMemo (LmsSig n ⊕ T₂)) A

private theorem orMemoImpl_bound (pol : MemoPolicy (LmsSig n ⊕ T₂)) {α : Type}
    (oa : OracleComp (spec + ((Bool × List UInt8) →ₒ Option (LmsSig n ⊕ T₂))) α)
    (c : ℕ) (st : pol.St) (l : List (Leaf P)) (hl : ∀ q ∈ l, q.val < c) :
    IsQueryBound ((simulateQ (orMemoImpl P pol) oa).run (c, st)) l (af P) (ac P) := by
  induction oa using OracleComp.inductionOn generalizing c st l with
  | pure x => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind, StateT.run_bind]
    rcases t with t | ⟨b, m⟩
    · show IsQueryBound ((do
        let u ← liftM ((spec + (M P →ₒ (LmsSig n ⊕ T₂))).query (.inl t))
        pure (u, (c, st))) >>= fun p => (simulateQ (orMemoImpl P pol) (k p.1)).run p.2) _ _ _
      rw [bind_assoc]
      simp only [pure_bind]
      rw [isQueryBound_query_bind_iff]
      exact ⟨trivial, fun u => ih u c st l hl⟩
    · show IsQueryBound (orMemoStep P pol b m (c, st) >>=
        fun p => (simulateQ (orMemoImpl P pol) (k p.1)).run p.2) _ _ _
      unfold orMemoStep
      rcases hfind : pol.lookup st (b, m) with _ | σ
      · cases b
        · simp only [Bool.false_eq_true, ite_false, bind_assoc, pure_bind]
          rw [isQueryBound_query_bind_iff]
          refine ⟨?_, fun u => ih _ _ _ _ hl⟩
          intro q hq; exact absurd hq (by simp)
        · simp only [ite_true]
          by_cases hc : c < 2 ^ P.h
          · simp only [hc, dite_eq_left_of_eq_true, bind_assoc, pure_bind]
            rw [isQueryBound_query_bind_iff]
            refine ⟨?_, fun u => ih _ _ _ _ ?_⟩
            · intro q hq
              have hq' : q = ⟨c, hc⟩ := (Option.some.inj hq).symm
              subst hq'
              intro hm; exact absurd (hl _ hm) (lt_irrefl _)
            · intro q hq
              simp only [ac, List.mem_cons] at hq
              rcases hq with rfl | hq
              · exact Nat.lt_succ_self _
              · exact Nat.lt_succ_of_lt (hl q hq)
          · simp only [hc, dite_eq_right_of_eq_false, pure_bind]
            exact ih _ _ _ _ hl
      · simp only [pure_bind]
        exact ih _ _ _ _ hl

/-- **(ii) discharged at the deployed adversary**, for every policy: the per-leaf bound
`af`/`ac` holds for `liftD (orMemoCounterWrapPol pol A)`. -/
theorem orMemoCounterWrapPol_af (pol : MemoPolicy (LmsSig n ⊕ T₂)) (A : OrCounterAdv P S₂) :
    ∀ pk, IsQueryBound ((liftD P S₁ S₂ (orMemoCounterWrapPol P S₂ pol A)).main pk)
      ([] : List (Leaf P)) (af P) (ac P) := by
  intro pk
  simp only [liftD, orMemoCounterWrapPol, isQueryBound_map_iff]
  exact orMemoImpl_bound P pol _ 0 pol.init [] (by simp)

/-- **(ii) discharged**, full-memo instance. -/
theorem orMemoCounterWrap_af (A : OrCounterAdv P S₂) :
    ∀ pk, IsQueryBound ((liftD P S₁ S₂ (orMemoCounterWrap P S₂ A)).main pk)
      ([] : List (Leaf P)) (af P) (ac P) :=
  orMemoCounterWrapPol_af P S₁ S₂ _ A

end generic

section corollaries

variable {n : ℕ} (h : LmsHash n) (P : LmsParams n)

/-- Deployed headline, deterministic `C`, host picks `q` (full memo); only `RomQueryBound` remains. -/
theorem deployedOr_euf_cma_det_memo (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : OrCounterAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
      (orMemoCounterWrap P (slhS optRand pkSeedDist) A)).RomQueryBound qh qs) :
    deployedAdvantage h P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (ProbCompRuntime.rom (hashSpec slhCore)) (orMemoCounterWrap P (slhS optRand pkSeedDist) A) ≤
      (prfAdvantage (seedPrf h)
          (BprfDet h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrap P (slhS optRand pkSeedDist) A)) d₁))) +
        prfAdvantage (seedPrf h)
          (BprfWin h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrap P (slhS optRand pkSeedDist) A)) d₁)))) +
        lmsRhs h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrap P (slhS optRand pkSeedDist) A)) d₁)))) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  deployedOr_euf_cma_det h P hP hpC optRand pkSeedDist _ d₁ d₂ qh qs hb
    (orMemoCounterWrap_af P _ (slhS optRand pkSeedDist) A)

/-- Deployed headline, random `C`, host picks `q` (full memo); only `RomQueryBound` remains. -/
theorem deployedOr_euf_cma_memo (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : OrCounterAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
      (orMemoCounterWrap P (slhS optRand pkSeedDist) A)).RomQueryBound qh qs) :
    deployedAdvantage h P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (ProbCompRuntime.rom (hashSpec slhCore)) (orMemoCounterWrap P (slhS optRand pkSeedDist) A) ≤
      lmsRhs h P (simRo (leftK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol P) (msg₁ P) (msg₂ (P := P))
        (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
          (orMemoCounterWrap P (slhS optRand pkSeedDist) A)) d₁)) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  deployedOr_euf_cma h P hP hp16 optRand pkSeedDist _ d₁ d₂ qh qs hb
    (orMemoCounterWrap_af P _ (slhS optRand pkSeedDist) A)

/-- Keyed game at the lifted memo-host adversary, deterministic `C`. -/
theorem lmsSlhOrDet_euf_cma'_memo (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : OrCounterAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
      (orMemoCounterWrap P (slhS optRand pkSeedDist) A)).RomQueryBound qh qs) :
    keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd
        (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
          (orMemoCounterWrap P (slhS optRand pkSeedDist) A)) ≤
      (prfAdvantage (seedPrf h)
          (BprfDet h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrap P (slhS optRand pkSeedDist) A)) d₁))) +
        prfAdvantage (seedPrf h)
          (BprfWin h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrap P (slhS optRand pkSeedDist) A)) d₁)))) +
        lmsRhs h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrap P (slhS optRand pkSeedDist) A)) d₁)))) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  lmsSlhOrDet_euf_cma' h P hP hpC optRand pkSeedDist _ d₁ d₂ qh qs hb
    (orMemoCounterWrap_af P _ (slhS optRand pkSeedDist) A)

/-- Keyed game at the lifted memo-host adversary, random `C`. -/
theorem lmsSlhOr_euf_cma'_memo (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (A : OrCounterAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
      (orMemoCounterWrap P (slhS optRand pkSeedDist) A)).RomQueryBound qh qs) :
    keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd
        (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
          (orMemoCounterWrap P (slhS optRand pkSeedDist) A)) ≤
      lmsRhs h P (simRo (leftK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol P) (msg₁ P) (msg₂ (P := P))
        (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
          (orMemoCounterWrap P (slhS optRand pkSeedDist) A)) d₁)) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  lmsSlhOr_euf_cma' h P hP hp16 optRand pkSeedDist _ d₁ d₂ qh qs hb
    (orMemoCounterWrap_af P _ (slhS optRand pkSeedDist) A)


/-- Deployed headline, deterministic `C`, host picks `q` (arbitrary memo policy); only `RomQueryBound` remains. -/
theorem deployedOr_euf_cma_det_memoPol (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (mpol : MemoPolicy (LmsSig n ⊕ _)) (A : OrCounterAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
      (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)).RomQueryBound qh qs) :
    deployedAdvantage h P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (ProbCompRuntime.rom (hashSpec slhCore)) (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A) ≤
      (prfAdvantage (seedPrf h)
          (BprfDet h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)) d₁))) +
        prfAdvantage (seedPrf h)
          (BprfWin h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)) d₁)))) +
        lmsRhs h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)) d₁)))) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  deployedOr_euf_cma_det h P hP hpC optRand pkSeedDist _ d₁ d₂ qh qs hb
    (orMemoCounterWrapPol_af P _ (slhS optRand pkSeedDist) mpol A)

/-- Deployed headline, random `C`, host picks `q` (arbitrary memo policy); only `RomQueryBound` remains. -/
theorem deployedOr_euf_cma_memoPol (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (mpol : MemoPolicy (LmsSig n ⊕ _)) (A : OrCounterAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
      (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)).RomQueryBound qh qs) :
    deployedAdvantage h P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (ProbCompRuntime.rom (hashSpec slhCore)) (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A) ≤
      lmsRhs h P (simRo (leftK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol P) (msg₁ P) (msg₂ (P := P))
        (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
          (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)) d₁)) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  deployedOr_euf_cma h P hP hp16 optRand pkSeedDist _ d₁ d₂ qh qs hb
    (orMemoCounterWrapPol_af P _ (slhS optRand pkSeedDist) mpol A)

/-- Keyed game at the lifted memo-host adversary, deterministic `C`. -/
theorem lmsSlhOrDet_euf_cma'_memoPol (hP : P.Valid) (hpC : P.ots.p ≤ cTag)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (mpol : MemoPolicy (LmsSig n ⊕ _)) (A : OrCounterAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
      (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)).RomQueryBound qh qs) :
    keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd
        (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
          (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)) ≤
      (prfAdvantage (seedPrf h)
          (BprfDet h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)) d₁))) +
        prfAdvantage (seedPrf h)
          (BprfWin h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)) d₁)))) +
        lmsRhs h P (toRand h P (simRo (leftK ((lmsAlgDet h P).map (liftRom (hashSpec slhCore)))
            (slhS optRand pkSeedDist) (pol P) (msg₁ P) (msg₂ (P := P))
            (liftD P ((lmsAlgDet h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
              (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)) d₁)))) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  lmsSlhOrDet_euf_cma' h P hP hpC optRand pkSeedDist _ d₁ d₂ qh qs hb
    (orMemoCounterWrapPol_af P _ (slhS optRand pkSeedDist) mpol A)

/-- Keyed game at the lifted memo-host adversary, random `C`. -/
theorem lmsSlhOr_euf_cma'_memoPol (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16)
    (optRand : PublicKeyCore slhCore → ProbComp slhCore.Y)
    (pkSeedDist : ProbComp slhCore.PkSeed)
    (mpol : MemoPolicy (LmsSig n ⊕ _)) (A : OrCounterAdv P (slhS optRand pkSeedDist)) (d₁ : LmsSig n)
    (d₂ : GeneralScheme.SignatureCore vp128s slhCore) (qh qs : ℕ)
    (hb : (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
      (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)).RomQueryBound qh qs) :
    keyedAdvantage (ProbCompRuntime.rom (hashSpec slhCore)) Prod.snd
        (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
          (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)) ≤
      lmsRhs h P (simRo (leftK ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
        (pol P) (msg₁ P) (msg₂ (P := P))
        (liftD P ((lmsAlg h P).map (liftRom (hashSpec slhCore))) (slhS optRand pkSeedDist)
          (orMemoCounterWrapPol P (slhS optRand pkSeedDist) mpol A)) d₁)) +
      securityBound vp128s.params (256 ^ 16) 2 1 qh qs :=
  lmsSlhOr_euf_cma' h P hP hp16 optRand pkSeedDist _ d₁ d₂ qh qs hb
    (orMemoCounterWrapPol_af P _ (slhS optRand pkSeedDist) mpol A)

end corollaries

end Wallet.PQ.OrMemo
