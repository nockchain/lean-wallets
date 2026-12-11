import VCVio.CryptoFoundations.FiatShamir.Sigma.Security
import Wallet.Sep.SecuritySep

/-!
# SUF-CMA of Fiat-Shamir signatures with unique responses

Strong unforgeability (VCVio `SignatureAlg.strongUnforgeableExperiment`: the adversary wins with
any verifying pair `(m, σ)` the signing oracle did not return) for the Fiat-Shamir transform of a
Σ-protocol with unique responses and a simulator whose transcripts verify, with **the same bound
as EUF-CMA** (`Wallet.Sep.euf_cma_bound_sep`).

Route (no copy of VCVio's CMA-to-NMA chain):

1. `sufAdvantage_eq`: the real SUF experiment is the direct real game `cmaReal` against `sufAdv`
   (pair logger, verification, pair freshness);
2. `sufAdv_H3_bound`: VCVio's generic H3 hop (real → simulated signing), loss
   `qS ζ + qS (qS + qH) β`;
3. `cmaSim_sufAdv_le`: in the simulated game a routing wrapper `routeAdv` turns the SUF adversary
   into a message-fresh EUF adversary over tagged messages `M × Option ℕ` with no loss (state
   ornament `projR`/`InvR`; unique responses close the case of a reused commitment);
4. VCVio's H5 fork boundary `cmaSim_signedFreshAdv_le_fork` for `routeAdv adv`;
5. `Wallet.Sep.nma_to_hard_relation_bound_sep` (separated forking) over `M × Option ℕ`.

Main results: `suf_cma_to_nma`, `suf_cma_bound_sep`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec FiatShamir FiatShamir.Stateful SignatureAlg
open OracleComp.ProgramLogic.Relational
open scoped ENNReal

namespace Wallet.Refine.Suf

section fresh

open scoped Classical in
/-- SUF freshness of a final pair against the signing log, elaborated exactly as in
`SignatureAlg.strongUnforgeableExperiment`. -/
noncomputable def sufFresh {M S : Type} (log : QueryLog (M →ₒ S)) (msg : M) (sig : S) : Bool :=
  !signingLogContains log msg sig

theorem sufFresh_eq_true_iff {M S : Type} (log : QueryLog (M →ₒ S)) (msg : M) (sig : S) :
    sufFresh log msg sig = true ↔ (⟨msg, sig⟩ : (_ : M) × S) ∉ log := by
  classical
  simp [sufFresh, signingLogContains]

end fresh

section defs

variable (M Commit Chal Resp Stmt : Type)

/-- Adversary-side logger on the named CMA interface: forwards every query and records each
signing query together with the returned signature. -/
def pairLogImpl : QueryImpl (cmaSpec M Commit Chal Resp Stmt)
    (StateT (QueryLog (M →ₒ (Commit × Resp))) (OracleComp (cmaSpec M Commit Chal Resp Stmt)))
  | .unif n => do
      let r ← (((cmaSpec M Commit Chal Resp Stmt).query (.unif n)) :
        OracleComp (cmaSpec M Commit Chal Resp Stmt) (Fin (n + 1)))
      pure r
  | .ro mc => do
      let r ← (((cmaSpec M Commit Chal Resp Stmt).query (.ro mc)) :
        OracleComp (cmaSpec M Commit Chal Resp Stmt) Chal)
      pure r
  | .sign m => do
      let log ← get
      let sig ← (((cmaSpec M Commit Chal Resp Stmt).query (.sign m)) :
        OracleComp (cmaSpec M Commit Chal Resp Stmt) (Commit × Resp))
      set (log ++ [(⟨m, sig⟩ : (_ : M) × (Commit × Resp))])
      pure sig
  | .pk => do
      let pk ← (((cmaSpec M Commit Chal Resp Stmt).query .pk) :
        OracleComp (cmaSpec M Commit Chal Resp Stmt) Stmt)
      pure pk

end defs

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable (σ : SigmaProtocol Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)

/-- SUF-CMA adversaries against the Fiat-Shamir scheme. -/
abbrev SufAdversary := StrongUnforgeableAdversary (FiatShamir.inROM σ hr M)

/-- The candidate part of the SUF adversary in the named CMA game: fetch the key, run the
adversary with its signing pairs logged. -/
def sufCandidate (adv : SufAdversary σ hr M) :
    OracleComp (cmaSpec M Commit Chal Resp Stmt)
      ((Stmt × (M × (Commit × Resp))) × QueryLog (M →ₒ (Commit × Resp))) := do
  let pk ← (((cmaSpec M Commit Chal Resp Stmt).query .pk) :
    OracleComp (cmaSpec M Commit Chal Resp Stmt) Stmt)
  let z ← (simulateQ (pairLogImpl M Commit Chal Resp Stmt)
    (liftM (adv.main pk) : OracleComp (cmaSpec M Commit Chal Resp Stmt) _)).run []
  pure ((pk, z.1), z.2)

/-- The SUF check: verification of the final pair and pair freshness. -/
noncomputable def sufVerify
    (p : (Stmt × (M × (Commit × Resp))) × QueryLog (M →ₒ (Commit × Resp))) :
    OracleComp (cmaSpec M Commit Chal Resp Stmt) Bool := do
  let v ← (liftM ((FiatShamir.inROM σ hr M).verify p.1.1 p.1.2.1 p.1.2.2) :
    OracleComp (cmaSpec M Commit Chal Resp Stmt) Bool)
  pure (sufFresh p.2 p.1.2.1 p.1.2.2 && v)

/-- The SUF adversary as a Boolean computation in the named CMA game. -/
noncomputable def sufAdv (adv : SufAdversary σ hr M) :
    OracleComp (cmaSpec M Commit Chal Resp Stmt) Bool :=
  sufCandidate σ hr M adv >>= sufVerify σ hr M

variable [DecidableEq M] [DecidableEq Commit] [SampleableType Chal]

/-! ## One-step behaviour of the direct games -/

section steps

theorem cmaSim_run_unif (simT : Stmt → ProbComp (Commit × Chal × Resp)) (n : ℕ)
    (s : CmaState M Commit Chal Stmt Wit) :
    (cmaSim M Commit Chal hr simT (.unif n)).run s =
      (fun r => (r, s)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rcases s with ⟨⟨log, cache, kp⟩, bad⟩
  simp [cmaSim, cmaToNma, nma, nmaPublic, cmaFrame, cmaOuterLens, cmaNmaLens,
    QueryImpl.Stateful.linkWith, QueryImpl.Stateful.Frame.linkReshape]

theorem cmaSim_run_ro (simT : Stmt → ProbComp (Commit × Chal × Resp)) (mc : M × Commit)
    (log : List M) (cache : RoCache M Commit Chal) (kp : Option (Stmt × Wit)) (bad : Bool) :
    (cmaSim M Commit Chal hr simT (.ro mc)).run ((log, cache, kp), bad) =
      (match cache mc with
       | some r => pure (r, ((log, cache, kp), bad))
       | none => do
          let r ← ($ᵗ Chal : ProbComp Chal)
          pure (r, ((log, cache.cacheQuery mc r, kp), bad))) := by
  cases h : cache mc <;>
  simp [cmaSim, cmaToNma, nma, nmaPublic, cmaFrame, cmaOuterLens, cmaNmaLens,
    QueryImpl.Stateful.linkWith, QueryImpl.Stateful.Frame.linkReshape, h]

theorem nma_simulateQ_liftM_unif_run {α : Type} (oa : ProbComp α)
    (s : NmaState M Commit Chal Stmt Wit) :
    (simulateQ (nma M Commit Chal hr)
      (liftM oa : OracleComp (nmaSpec M Commit Chal Stmt) α)).run s =
      (fun a => (a, s)) <$> oa := by
  simpa using
    QueryImpl.Stateful.simulateQ_liftComp_run_of_query
      (h := nma M Commit Chal hr)
      (fun t s => by
        change
          (fun p : unifSpec.Range t × NmaState M Commit Chal Stmt Wit =>
              (p.1, p.2)) <$>
              ((fun a : unifSpec.Range t => (a, s)) <$>
                (liftM (unifSpec.query t) : ProbComp (unifSpec.Range t))) =
            (fun a : unifSpec.Range t => (a, s)) <$>
              (liftM (unifSpec.query t) : ProbComp (unifSpec.Range t))
        simp [Functor.map_map])
      oa s

theorem cmaSim_run_sign (simT : Stmt → ProbComp (Commit × Chal × Resp)) (m : M)
    (log : List M) (cache : RoCache M Commit Chal) (pk : Stmt) (sk : Wit) (bad : Bool) :
    (cmaSim M Commit Chal hr simT (.sign m)).run ((log, cache, some (pk, sk)), bad) =
      (do
        let t ← simT pk
        match cache (m, t.1) with
        | some _ => pure ((t.1, t.2.2), ((log ++ [m], cache, some (pk, sk)), true))
        | none => pure ((t.1, t.2.2),
            ((log ++ [m], cache.cacheQuery (m, t.1) t.2.1, some (pk, sk)), bad))) := by
  simp [cmaSim, cmaToNma, cmaSignSim, nma, nmaPublic, nmaProgram, cmaFrame, cmaOuterLens,
    cmaNmaLens, QueryImpl.Stateful.linkWith, QueryImpl.Stateful.Frame.linkReshape,
    nma_simulateQ_liftM_unif_run]
  refine bind_congr fun t => ?_
  cases h : cache (m, t.1) <;> simp

end steps

/-! ## The M-world composite handler -/

section mworld

variable (simT : Stmt → ProbComp (Commit × Chal × Resp))

/-- `cmaSim` with the adversary-side pair logger, flattened. -/
noncomputable abbrev simLogImpl :
    QueryImpl (cmaSpec M Commit Chal Resp Stmt)
      (StateT (QueryLog (M →ₒ (Commit × Resp)) × CmaState M Commit Chal Stmt Wit) ProbComp) :=
  ((cmaSim M Commit Chal hr simT).mapStateTBase (pairLogImpl M Commit Chal Resp Stmt)).flattenStateT

/-- The same on source queries. -/
noncomputable def simLogSrc :
    QueryImpl (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp))
      (StateT (QueryLog (M →ₒ (Commit × Resp)) × CmaState M Commit Chal Stmt Wit) ProbComp)
  | .inl (.inl n) => simLogImpl hr M simT (.unif n)
  | .inl (.inr mc) => simLogImpl hr M simT (.ro mc)
  | .inr m => simLogImpl hr M simT (.sign m)

theorem simLogImpl_liftM_query
    (t : (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp)).Domain) :
    simulateQ (simLogImpl hr M simT)
      (liftM (liftM ((SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal)
        (Resp := Resp)).query t) : OracleComp (SourceCmaSpec (M := M) (Commit := Commit)
          (Chal := Chal) (Resp := Resp)) _) :
        OracleComp (cmaSpec M Commit Chal Resp Stmt) _) = simLogSrc hr M simT t := by
  rcases t with (n | mc) | m
  · change simulateQ (simLogImpl hr M simT)
      (liftM ((cmaSpec M Commit Chal Resp Stmt).query (.unif n))) = _
    rw [simulateQ_spec_query]; rfl
  · change simulateQ (simLogImpl hr M simT)
      (liftM ((cmaSpec M Commit Chal Resp Stmt).query (.ro mc))) = _
    rw [simulateQ_spec_query]; rfl
  · change simulateQ (simLogImpl hr M simT)
      (liftM ((cmaSpec M Commit Chal Resp Stmt).query (.sign m))) = _
    rw [simulateQ_spec_query]; rfl

section flat

variable {S : Type} (H : QueryImpl (cmaSpec M Commit Chal Resp Stmt) (StateT S ProbComp))

theorem pairLog_flat_unif (n : ℕ) (log : QueryLog (M →ₒ (Commit × Resp))) (s : S) :
    (((H.mapStateTBase (pairLogImpl M Commit Chal Resp Stmt)).flattenStateT) (.unif n)).run
      (log, s) = (fun z => (z.1, (log, z.2))) <$> (H (.unif n)).run s := by
  simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, pairLogImpl]

theorem pairLog_flat_ro (mc : M × Commit) (log : QueryLog (M →ₒ (Commit × Resp))) (s : S) :
    (((H.mapStateTBase (pairLogImpl M Commit Chal Resp Stmt)).flattenStateT) (.ro mc)).run
      (log, s) = (fun z => (z.1, (log, z.2))) <$> (H (.ro mc)).run s := by
  simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, pairLogImpl]

theorem pairLog_flat_sign (m : M) (log : QueryLog (M →ₒ (Commit × Resp))) (s : S) :
    (((H.mapStateTBase (pairLogImpl M Commit Chal Resp Stmt)).flattenStateT) (.sign m)).run
      (log, s) = (fun z => (z.1, (log ++ [⟨m, z.1⟩], z.2))) <$> (H (.sign m)).run s := by
  simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, pairLogImpl]

theorem pairLog_flat_pk (log : QueryLog (M →ₒ (Commit × Resp))) (s : S) :
    (((H.mapStateTBase (pairLogImpl M Commit Chal Resp Stmt)).flattenStateT) .pk).run
      (log, s) = (fun z => (z.1, (log, z.2))) <$> (H .pk).run s := by
  simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, pairLogImpl]

end flat

theorem simLogSrc_unif (n : ℕ) (log : QueryLog (M →ₒ (Commit × Resp)))
    (s : CmaState M Commit Chal Stmt Wit) :
    (simLogSrc hr M simT (.inl (.inl n))).run (log, s) =
      (fun r => (r, (log, s))) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rw [simLogSrc, simLogImpl, pairLog_flat_unif, cmaSim_run_unif, Functor.map_map]

theorem simLogSrc_ro (mc : M × Commit) (log : QueryLog (M →ₒ (Commit × Resp)))
    (l : List M) (cache : RoCache M Commit Chal) (kp : Option (Stmt × Wit)) (bad : Bool) :
    (simLogSrc hr M simT (.inl (.inr mc))).run (log, ((l, cache, kp), bad)) =
      (match cache mc with
       | some r => pure (r, (log, ((l, cache, kp), bad)))
       | none => do
          let r ← ($ᵗ Chal : ProbComp Chal)
          pure (r, (log, ((l, cache.cacheQuery mc r, kp), bad)))) := by
  rw [simLogSrc, simLogImpl, pairLog_flat_ro, cmaSim_run_ro]
  cases cache mc <;> simp

theorem simLogSrc_sign (m : M) (log : QueryLog (M →ₒ (Commit × Resp)))
    (l : List M) (cache : RoCache M Commit Chal) (pk : Stmt) (sk : Wit) (bad : Bool) :
    (simLogSrc hr M simT (.inr m)).run (log, ((l, cache, some (pk, sk)), bad)) =
      (do
        let t ← simT pk
        match cache (m, t.1) with
        | some _ => pure ((t.1, t.2.2), (log ++ [⟨m, (t.1, t.2.2)⟩],
            ((l ++ [m], cache, some (pk, sk)), true)))
        | none => pure ((t.1, t.2.2), (log ++ [⟨m, (t.1, t.2.2)⟩],
            ((l ++ [m], cache.cacheQuery (m, t.1) t.2.1, some (pk, sk)), bad)))) := by
  rw [simLogSrc, simLogImpl, pairLog_flat_sign, cmaSim_run_sign, map_bind]
  refine bind_congr fun t => ?_
  cases cache (m, t.1) <;> simp

end mworld

/-! ## The routing adversary (M' = M × Option ℕ) -/

section route

variable (Commit Resp : Type)

/-- State of the routing adversary. `route mc = some i`: the pair `mc` is the commitment of the
`i`-th signature (routed to the tagged message `(m, some i)`); `queried mc`: the adversary asked the
random oracle at `mc` while it was routed to `(m, none)`; `log` and `bad` are bookkeeping for the
projection to the `M` world. -/
structure RouteState where
  route : M × Commit → Option ℕ
  queried : M × Commit → Bool
  ctr : ℕ
  log : QueryLog (M →ₒ (Commit × Resp))
  bad : Bool

/-- Initial routing state. -/
def RouteState.init : RouteState M Commit Resp :=
  ⟨fun _ => none, fun _ => false, 0, [], false⟩

end route

/-- The routing handler: runs a SUF adversary against the scheme over tagged messages
`M × Option ℕ`. The `i`-th signing query for `m` becomes the signing query `(m, some i)`; a hash
query `(m, c)` goes to `((m, some i), c)` if `(m, c)` is the commitment of the `i`-th signature
(and had not been hashed before), otherwise to `((m, none), c)`. -/
def routeImpl :
    QueryImpl (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp))
      (StateT (RouteState M Commit Resp)
        (OracleComp (SourceCmaSpec (M := M × Option ℕ) (Commit := Commit) (Chal := Chal)
          (Resp := Resp))))
  | .inl (.inl n) => do
      let r ← (liftM ((SourceCmaSpec (M := M × Option ℕ) (Commit := Commit) (Chal := Chal)
        (Resp := Resp)).query (.inl (.inl n))) : OracleComp (SourceCmaSpec (M := M × Option ℕ) (Commit := Commit) (Chal := Chal)
        (Resp := Resp)) _)
      pure r
  | .inl (.inr mc) => do
      let rs ← get
      let r ← (liftM ((SourceCmaSpec (M := M × Option ℕ) (Commit := Commit) (Chal := Chal)
        (Resp := Resp)).query (.inl (.inr ((mc.1, rs.route mc), mc.2)))) : OracleComp (SourceCmaSpec (M := M × Option ℕ) (Commit := Commit) (Chal := Chal)
        (Resp := Resp)) _)
      set { rs with queried := if rs.route mc = none then Function.update rs.queried mc true
        else rs.queried }
      pure r
  | .inr m => do
      let rs ← get
      let sig ← (liftM ((SourceCmaSpec (M := M × Option ℕ) (Commit := Commit) (Chal := Chal)
        (Resp := Resp)).query (.inr (m, some rs.ctr))) : OracleComp (SourceCmaSpec (M := M × Option ℕ) (Commit := Commit) (Chal := Chal)
        (Resp := Resp)) (Commit × Resp))
      let fresh : Bool := (rs.route (m, sig.1)).isNone && !rs.queried (m, sig.1)
      set ({ route := if fresh then Function.update rs.route (m, sig.1) (some rs.ctr)
                else rs.route,
              queried := rs.queried, ctr := rs.ctr + 1,
              log := rs.log ++ [⟨m, sig⟩], bad := rs.bad || !fresh } :
        RouteState M Commit Resp)
      pure sig

/-- The EUF adversary over tagged messages built from a SUF adversary: run it under
`routeImpl`; the final pair `(m, (c, s))` becomes `((m, route (m, c)), (c, s))`. -/
def routeAdv (adv : SufAdversary σ hr M) : SourceAdversary σ hr (M × Option ℕ) where
  main pk := (fun z : (M × (Commit × Resp)) × RouteState M Commit Resp =>
      (((z.1.1, z.2.route (z.1.1, z.1.2.1)), z.1.2) : (M × Option ℕ) × (Commit × Resp))) <$>
    (simulateQ (routeImpl M) (adv.main pk)).run (RouteState.init M Commit Resp)

/-! ## The M'-world composite handler -/

section mpworld

variable (simT : Stmt → ProbComp (Commit × Chal × Resp))

section flat

variable {S : Type} (H : QueryImpl (cmaSpec (M × Option ℕ) Commit Chal Resp Stmt) (StateT S ProbComp))

theorem signLog_flat_unif (n : ℕ) (l : List (M × Option ℕ)) (s : S) :
    (((H.mapStateTBase (cmaSignLogImpl (M := (M × Option ℕ)) (Commit := Commit) (Chal := Chal)
      (Resp := Resp) (Stmt := Stmt))).flattenStateT) (CmaQuery.unif n : CmaQuery (M × Option ℕ) Commit)).run
      (l, s) = (fun z => (z.1, (l, z.2))) <$> (H (CmaQuery.unif n : CmaQuery (M × Option ℕ) Commit)).run s := by
  simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, cmaSignLogImpl]

theorem signLog_flat_ro (mc : (M × Option ℕ) × Commit) (l : List (M × Option ℕ)) (s : S) :
    (((H.mapStateTBase (cmaSignLogImpl (M := (M × Option ℕ)) (Commit := Commit) (Chal := Chal)
      (Resp := Resp) (Stmt := Stmt))).flattenStateT) (CmaQuery.ro mc : CmaQuery (M × Option ℕ) Commit)).run
      (l, s) = (fun z => (z.1, (l, z.2))) <$> (H (CmaQuery.ro mc : CmaQuery (M × Option ℕ) Commit)).run s := by
  simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, cmaSignLogImpl]

theorem signLog_flat_sign (m : (M × Option ℕ)) (l : List (M × Option ℕ)) (s : S) :
    (((H.mapStateTBase (cmaSignLogImpl (M := (M × Option ℕ)) (Commit := Commit) (Chal := Chal)
      (Resp := Resp) (Stmt := Stmt))).flattenStateT) (CmaQuery.sign m : CmaQuery (M × Option ℕ) Commit)).run
      (l, s) = (fun z => (z.1, (l ++ [m], z.2))) <$> (H (CmaQuery.sign m : CmaQuery (M × Option ℕ) Commit)).run s := by
  simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, cmaSignLogImpl]

end flat

/-- `cmaSim` over tagged messages with the message logger of `signedCandidateAdv`, flattened. -/
noncomputable abbrev simSignLogImpl :
    QueryImpl (cmaSpec (M × Option ℕ) Commit Chal Resp Stmt)
      (StateT (List (M × Option ℕ) × CmaState (M × Option ℕ) Commit Chal Stmt Wit) ProbComp) :=
  ((cmaSim (M × Option ℕ) Commit Chal hr simT).mapStateTBase
    (cmaSignLogImpl (M := (M × Option ℕ)) (Commit := Commit) (Chal := Chal) (Resp := Resp)
      (Stmt := Stmt))).flattenStateT

/-- The same on source queries over tagged messages. -/
noncomputable def simSignLogSrc :
    QueryImpl (SourceCmaSpec (M := (M × Option ℕ)) (Commit := Commit) (Chal := Chal) (Resp := Resp))
      (StateT (List (M × Option ℕ) × CmaState (M × Option ℕ) Commit Chal Stmt Wit) ProbComp)
  | .inl (.inl n) => simSignLogImpl hr M simT (.unif n)
  | .inl (.inr mc) => simSignLogImpl hr M simT (.ro mc)
  | .inr m => simSignLogImpl hr M simT (.sign m)

theorem simSignLogImpl_liftM_query
    (t : (SourceCmaSpec (M := (M × Option ℕ)) (Commit := Commit) (Chal := Chal) (Resp := Resp)).Domain) :
    simulateQ (simSignLogImpl hr M simT)
      (liftM (liftM ((SourceCmaSpec (M := (M × Option ℕ)) (Commit := Commit) (Chal := Chal)
        (Resp := Resp)).query t) : OracleComp (SourceCmaSpec (M := (M × Option ℕ))
          (Commit := Commit) (Chal := Chal) (Resp := Resp)) _) :
        OracleComp (cmaSpec (M × Option ℕ) Commit Chal Resp Stmt) _) = simSignLogSrc hr M simT t := by
  rcases t with (n | mc) | m
  · change simulateQ (simSignLogImpl hr M simT)
      (liftM ((cmaSpec (M × Option ℕ) Commit Chal Resp Stmt).query (.unif n))) = _
    rw [simulateQ_spec_query]; rfl
  · change simulateQ (simSignLogImpl hr M simT)
      (liftM ((cmaSpec (M × Option ℕ) Commit Chal Resp Stmt).query (.ro mc))) = _
    rw [simulateQ_spec_query]; rfl
  · change simulateQ (simSignLogImpl hr M simT)
      (liftM ((cmaSpec (M × Option ℕ) Commit Chal Resp Stmt).query (.sign m))) = _
    rw [simulateQ_spec_query]; rfl

/-- The routed composite: the routing adversary on top of `simSignLogSrc`, flattened. -/
noncomputable abbrev routedImpl :
    QueryImpl (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp))
      (StateT (RouteState M Commit Resp × (List (M × Option ℕ) × CmaState (M × Option ℕ) Commit Chal Stmt Wit))
        ProbComp) :=
  ((simSignLogSrc hr M simT).mapStateTBase (routeImpl M)).flattenStateT

theorem simSignLogSrc_unif (n : ℕ) (l : List (M × Option ℕ))
    (s : CmaState (M × Option ℕ) Commit Chal Stmt Wit) :
    (simSignLogSrc hr M simT (.inl (.inl n))).run (l, s) =
      (fun r => (r, (l, s))) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rw [simSignLogSrc, simSignLogImpl, signLog_flat_unif, cmaSim_run_unif, Functor.map_map]

theorem simSignLogSrc_ro (mc : (M × Option ℕ) × Commit) (l : List (M × Option ℕ))
    (l' : List (M × Option ℕ)) (cache : RoCache (M × Option ℕ) Commit Chal) (kp : Option (Stmt × Wit)) (bad : Bool) :
    (simSignLogSrc hr M simT (.inl (.inr mc))).run (l, ((l', cache, kp), bad)) =
      (match cache mc with
       | some r => pure (r, (l, ((l', cache, kp), bad)))
       | none => do
          let r ← ($ᵗ Chal : ProbComp Chal)
          pure (r, (l, ((l', cache.cacheQuery mc r, kp), bad)))) := by
  rw [simSignLogSrc, simSignLogImpl, signLog_flat_ro, cmaSim_run_ro]
  cases cache mc <;> simp

theorem simSignLogSrc_sign (m : (M × Option ℕ)) (l : List (M × Option ℕ))
    (l' : List (M × Option ℕ)) (cache : RoCache (M × Option ℕ) Commit Chal) (pk : Stmt) (sk : Wit) (bad : Bool) :
    (simSignLogSrc hr M simT (.inr m)).run (l, ((l', cache, some (pk, sk)), bad)) =
      (do
        let t ← simT pk
        match cache (m, t.1) with
        | some _ => pure ((t.1, t.2.2), (l ++ [m], ((l' ++ [m], cache, some (pk, sk)), true)))
        | none => pure ((t.1, t.2.2), (l ++ [m],
            ((l' ++ [m], cache.cacheQuery (m, t.1) t.2.1, some (pk, sk)), bad)))) := by
  rw [simSignLogSrc, simSignLogImpl, signLog_flat_sign, cmaSim_run_sign, map_bind]
  refine bind_congr fun t => ?_
  cases cache (m, t.1) <;> simp

theorem routedImpl_unif (n : ℕ) (rs : RouteState M Commit Resp) (l : List (M × Option ℕ))
    (s : CmaState (M × Option ℕ) Commit Chal Stmt Wit) :
    (routedImpl hr M simT (.inl (.inl n))).run (rs, (l, s)) =
      (fun r => (r, (rs, (l, s)))) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp only [routedImpl, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, routeImpl]
  simp
  rw [simSignLogSrc_unif, Functor.map_map]

theorem routedImpl_ro (mc : M × Commit) (rs : RouteState M Commit Resp) (l : List (M × Option ℕ))
    (l' : List (M × Option ℕ)) (cache : RoCache (M × Option ℕ) Commit Chal) (kp : Option (Stmt × Wit)) (bad : Bool) :
    (routedImpl hr M simT (.inl (.inr mc))).run (rs, (l, ((l', cache, kp), bad))) =
      (match cache ((mc.1, rs.route mc), mc.2) with
       | some r => pure (r, ({ rs with queried := (if rs.route mc = none then Function.update rs.queried mc true else rs.queried) }, (l, ((l', cache, kp), bad))))
       | none => do
          let r ← ($ᵗ Chal : ProbComp Chal)
          pure (r, ({ rs with queried := (if rs.route mc = none then Function.update rs.queried mc true else rs.queried) },
            (l, ((l', cache.cacheQuery ((mc.1, rs.route mc), mc.2) r, kp), bad))))) := by
  simp only [routedImpl, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, routeImpl]
  simp
  rw [simSignLogSrc_ro]
  cases cache ((mc.1, rs.route mc), mc.2) <;> simp

theorem routedImpl_sign (m : M) (rs : RouteState M Commit Resp) (l : List (M × Option ℕ))
    (l' : List (M × Option ℕ)) (cache : RoCache (M × Option ℕ) Commit Chal) (pk : Stmt) (sk : Wit) (bad : Bool)
    (hfresh : ∀ c, cache ((m, some rs.ctr), c) = none) :
    (routedImpl hr M simT (.inr m)).run (rs, (l, ((l', cache, some (pk, sk)), bad))) =
      (do
        let t ← simT pk
        let fresh : Bool := (rs.route (m, t.1)).isNone && !rs.queried (m, t.1)
        pure ((t.1, t.2.2),
          (({ route := if fresh then Function.update rs.route (m, t.1) (some rs.ctr)
                else rs.route,
              queried := rs.queried, ctr := rs.ctr + 1,
              log := rs.log ++ [⟨m, (t.1, t.2.2)⟩], bad := rs.bad || !fresh } :
              RouteState M Commit Resp),
            (l ++ [(m, some rs.ctr)], ((l' ++ [(m, some rs.ctr)],
              cache.cacheQuery ((m, some rs.ctr), t.1) t.2.1, some (pk, sk)), bad))))) := by
  simp only [routedImpl, QueryImpl.flattenStateT, QueryImpl.mapStateTBase, routeImpl]
  simp
  rw [simSignLogSrc_sign]
  simp [hfresh]

end mpworld

/-! ## Projection of the routed world onto the M world -/

section proj

/-- The `M`-world cache seen through the routing map. -/
def cacheProj (route : M × Commit → Option ℕ) (c : RoCache (M × Option ℕ) Commit Chal) :
    RoCache M Commit Chal :=
  QueryCache.ofFn fun mc => c ((mc.1, route mc), mc.2)

omit [DecidableEq M] [DecidableEq Commit] [SampleableType Chal] in
@[simp] theorem cacheProj_apply (route : M × Commit → Option ℕ)
    (c : RoCache (M × Option ℕ) Commit Chal) (mc : M × Commit) :
    cacheProj M route c mc = c ((mc.1, route mc), mc.2) := rfl

theorem cacheProj_cacheQuery_route (route : M × Commit → Option ℕ)
    (c : RoCache (M × Option ℕ) Commit Chal) (mc : M × Commit) (r : Chal) :
    cacheProj M route (c.cacheQuery ((mc.1, route mc), mc.2) r) =
      (cacheProj M route c).cacheQuery mc r := by
  refine QueryCache.ext fun mc' => ?_
  by_cases h : mc' = mc
  · subst h; simp [QueryCache.cacheQuery_self]
  · have hne : ((mc'.1, route mc'), mc'.2) ≠ ((mc.1, route mc), mc.2) := by
      intro he
      apply h
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.1.1 he.2
    simp [QueryCache.cacheQuery_of_ne _ _ hne, QueryCache.cacheQuery_of_ne _ _ h]

theorem cacheProj_cacheQuery_tag (route : M × Commit → Option ℕ) (ctr : ℕ)
    (hlt : ∀ mc i, route mc = some i → i < ctr)
    (c : RoCache (M × Option ℕ) Commit Chal) (m : M) (d : Commit) (r : Chal) :
    cacheProj M route (c.cacheQuery ((m, some ctr), d) r) = cacheProj M route c := by
  refine QueryCache.ext fun mc' => ?_
  have hne : ((mc'.1, route mc'), mc'.2) ≠ ((m, some ctr), d) := by
    intro he
    simp only [Prod.mk.injEq] at he
    exact absurd (hlt mc' ctr he.1.2) (lt_irrefl _)
  simp [QueryCache.cacheQuery_of_ne _ _ hne]

theorem cacheProj_update (route : M × Commit → Option ℕ) (ctr : ℕ)
    (hlt : ∀ mc i, route mc = some i → i < ctr)
    (c : RoCache (M × Option ℕ) Commit Chal) (m : M) (d : Commit) (r : Chal) :
    cacheProj M (Function.update route (m, d) (some ctr)) (c.cacheQuery ((m, some ctr), d) r) =
      (cacheProj M route c).cacheQuery (m, d) r := by
  refine QueryCache.ext fun mc' => ?_
  by_cases h : mc' = (m, d)
  · subst h
    have hu : Function.update route (m, d) (some ctr) (m, d) = some ctr := Function.update_self _ _ _
    rw [cacheProj_apply]
    erw [hu]
    simp only [QueryCache.cacheQuery_self]
  · have hne : ((mc'.1, route mc'), mc'.2) ≠ ((m, some ctr), d) := by
      intro he
      simp only [Prod.mk.injEq] at he
      exact absurd (hlt mc' ctr he.1.2) (lt_irrefl _)
    rw [cacheProj_apply, Function.update_of_ne h, QueryCache.cacheQuery_of_ne _ _ hne,
      QueryCache.cacheQuery_of_ne _ _ h, cacheProj_apply]

/-- Routed-world state. -/
abbrev RState (M Commit Chal Resp Stmt Wit : Type) := RouteState M Commit Resp ×
  (List (M × Option ℕ) × CmaState (M × Option ℕ) Commit Chal Stmt Wit)

/-- Projection of a routed-world state to the `M` world. -/
def projR (x : RState M Commit Chal Resp Stmt Wit) :
    QueryLog (M →ₒ (Commit × Resp)) × CmaState M Commit Chal Stmt Wit :=
  (x.1.log, ((x.2.2.1.1.map Prod.fst, cacheProj M x.1.route x.2.2.1.2.1, x.2.2.1.2.2), x.1.bad))

/-- Invariant of the routed world (fixed key pair). -/
structure InvR (pk : Stmt) (sk : Wit) (x : RState M Commit Chal Resp Stmt Wit) :
    Prop where
  key : x.2.2.1.2.2 = some (pk, sk)
  lt : ∀ mc i, x.1.route mc = some i → i < x.1.ctr
  free : ∀ m d j, x.1.ctr ≤ j → x.2.2.1.2.1 ((m, some j), d) = none
  signed : ∀ mc i, x.1.route mc = some i → ∃ ch π, x.2.2.1.2.1 ((mc.1, some i), mc.2) = some ch ∧
    (⟨mc.1, (mc.2, π)⟩ : (_ : M) × (Commit × Resp)) ∈ x.1.log ∧ σ.verify pk mc.2 ch π = true
  queried : ∀ mc, x.1.route mc = none →
    (x.2.2.1.2.1 ((mc.1, none), mc.2)).isSome = x.1.queried mc
  tagged : ∀ y ∈ x.2.1, y.2.isSome

end proj

section ornament

variable (simT : Stmt → ProbComp (Commit × Chal × Resp))

theorem proj_unif (n : ℕ) (x : RState M Commit Chal Resp Stmt Wit) :
    Prod.map id (projR M) <$> (routedImpl hr M simT (.inl (.inl n))).run x =
      (simLogSrc hr M simT (.inl (.inl n))).run (projR M x) := by
  obtain ⟨rs, l, s⟩ := x
  rw [routedImpl_unif]
  simp only [projR]
  rw [simLogSrc_unif, Functor.map_map]
  rfl

theorem proj_ro (mc : M × Commit) (x : RState M Commit Chal Resp Stmt Wit) :
    Prod.map id (projR M) <$> (routedImpl hr M simT (.inl (.inr mc))).run x =
      (simLogSrc hr M simT (.inl (.inr mc))).run (projR M x) := by
  obtain ⟨rs, l, ⟨l', c, kp⟩, b⟩ := x
  rw [routedImpl_ro]
  simp only [projR]
  rw [simLogSrc_ro]
  simp only [cacheProj_apply]
  cases h : c ((mc.1, rs.route mc), mc.2) with
  | some r => simp [projR]
  | none => simp [projR, cacheProj_cacheQuery_route]

theorem proj_sign (pk : Stmt) (sk : Wit) (m : M) (x : RState M Commit Chal Resp Stmt Wit)
    (hx : InvR σ M pk sk x) :
    Prod.map id (projR M) <$> (routedImpl hr M simT (.inr m)).run x =
      (simLogSrc hr M simT (.inr m)).run (projR M x) := by
  obtain ⟨rs, l, ⟨l', c, kp⟩, b⟩ := x
  obtain ⟨hkp, hlt, hfree, hsig, hq, htag⟩ := hx
  simp only at hkp hlt hfree hsig hq htag
  subst hkp
  rw [routedImpl_sign hr M simT m rs l l' c pk sk b (fun d => hfree m d rs.ctr le_rfl)]
  simp only [projR]
  rw [simLogSrc_sign]
  simp only [map_bind, map_pure]
  refine bind_congr fun t => ?_
  rcases hr0 : rs.route (m, t.1) with _ | i
  · cases hq0 : rs.queried (m, t.1)
    · have hc : c ((m, none), t.1) = none := by
        have := hq (m, t.1) hr0
        rw [hq0] at this
        simpa using this
      simp [projR, hr0, hq0, hc, cacheProj_update M rs.route rs.ctr hlt]
      erw [hr0, hc]
    · have hc : (c ((m, none), t.1)).isSome := by
        have := hq (m, t.1) hr0
        rw [hq0] at this
        exact this
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hc
      simp [projR, hr0, hq0, hv, cacheProj_cacheQuery_tag M rs.route rs.ctr hlt]
      erw [hr0, hv]
  · obtain ⟨ch, π, hch, -, -⟩ := hsig (m, t.1) i hr0
    simp [projR, hr0, hch, cacheProj_cacheQuery_tag M rs.route rs.ctr hlt]
    erw [hr0, hch]

end ornament

section preserve

variable (simT : Stmt → ProbComp (Commit × Chal × Resp))

omit [SampleableType Chal] in
theorem cacheQuery_apply_of_some {c : RoCache (M × Option ℕ) Commit Chal}
    {t t' : (M × Option ℕ) × Commit} {v r : Chal} (h' : c t' = some v) (h : c t = none) :
    (c.cacheQuery t r) t' = some v := by
  have hne : t' ≠ t := by
    rintro rfl
    rw [h] at h'
    exact absurd h' (by simp)
  rw [QueryCache.cacheQuery_of_ne _ _ hne, h']

theorem pres_unif (pk : Stmt) (sk : Wit) (n : ℕ) (x : RState M Commit Chal Resp Stmt Wit)
    (hx : InvR σ M pk sk x) :
    ∀ y ∈ support ((routedImpl hr M simT (.inl (.inl n))).run x), InvR σ M pk sk y.2 := by
  obtain ⟨rs, l, s⟩ := x
  intro y hy
  rw [routedImpl_unif] at hy
  simp only [support_map, Set.mem_image] at hy
  obtain ⟨r, -, rfl⟩ := hy
  exact hx

theorem pres_ro (pk : Stmt) (sk : Wit) (mc : M × Commit) (x : RState M Commit Chal Resp Stmt Wit)
    (hx : InvR σ M pk sk x) :
    ∀ y ∈ support ((routedImpl hr M simT (.inl (.inr mc))).run x), InvR σ M pk sk y.2 := by
  obtain ⟨rs, l, ⟨l', c, kp⟩, b⟩ := x
  obtain ⟨hkp, hlt, hfree, hsig, hq, htag⟩ := hx
  simp only at hkp hlt hfree hsig hq htag
  intro y hy
  rw [routedImpl_ro] at hy
  cases hc : c ((mc.1, rs.route mc), mc.2) with
  | some v =>
    rw [hc] at hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨hkp, hlt, hfree, hsig, fun mc' hmc' => ?_, htag⟩
    simp only at hmc' ⊢
    by_cases h : mc' = mc
    · subst h
      rw [hmc'] at hc
      simp [hmc', hc]
    · by_cases hr : rs.route mc = none
      · simp [hr, Function.update_of_ne h, hq mc' hmc']
      · simp [hr, hq mc' hmc']
  | none =>
    rw [hc] at hy
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨r, -, rfl⟩ := hy
    refine ⟨hkp, hlt, fun m d j hj => ?_, fun mc' i hi => ?_, fun mc' hmc' => ?_, htag⟩
    · simp only at hj ⊢
      have hne : ((m, some j), d) ≠ ((mc.1, rs.route mc), mc.2) := by
        intro he
        simp only [Prod.mk.injEq] at he
        obtain ⟨⟨rfl, hj'⟩, rfl⟩ := he
        exact absurd (hlt mc j hj'.symm) (by omega)
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hfree m d j hj
    · obtain ⟨ch, π, hch, hlog, hv⟩ := hsig mc' i hi
      exact ⟨ch, π, cacheQuery_apply_of_some M hch hc, hlog, hv⟩
    · simp only at hmc' ⊢
      by_cases h : mc' = mc
      · subst h
        simp only [hmc', ite_true, Function.update_self]
        rw [QueryCache.isSome_cacheQuery_apply_iff]
        left
        simp [hmc']
      · have hne : ((mc'.1, none), mc'.2) ≠ ((mc.1, rs.route mc), mc.2) := by
          intro he
          simp only [Prod.mk.injEq] at he
          exact h (Prod.ext he.1.1 he.2)
        rw [QueryCache.cacheQuery_of_ne _ _ hne]
        by_cases hr : rs.route mc = none
        · simp [hr, Function.update_of_ne h, hq mc' hmc']
        · simp [hr, hq mc' hmc']

theorem pres_sign (pk : Stmt) (sk : Wit)
    (hsimv : ∀ t ∈ support (simT pk), σ.verify pk t.1 t.2.1 t.2.2 = true)
    (m : M) (x : RState M Commit Chal Resp Stmt Wit) (hx : InvR σ M pk sk x) :
    ∀ y ∈ support ((routedImpl hr M simT (.inr m)).run x), InvR σ M pk sk y.2 := by
  obtain ⟨rs, l, ⟨l', c, kp⟩, b⟩ := x
  obtain ⟨hkp, hlt, hfree, hsig, hq, htag⟩ := hx
  simp only at hkp hlt hfree hsig hq htag
  subst hkp
  intro y hy
  rw [routedImpl_sign hr M simT m rs l l' c pk sk b (fun d => hfree m d rs.ctr le_rfl)] at hy
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have hnew : c ((m, some rs.ctr), t.1) = none := hfree m t.1 rs.ctr le_rfl
  have hfree' : ∀ m' d j, rs.ctr + 1 ≤ j →
      (c.cacheQuery ((m, some rs.ctr), t.1) t.2.1) ((m', some j), d) = none := by
    intro m' d j hj
    have hne : ((m', some j), d) ≠ ((m, some rs.ctr), t.1) := by
      intro he
      simp only [Prod.mk.injEq, Option.some.injEq] at he
      omega
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact hfree m' d j (by omega)
  have htag' : ∀ y ∈ l ++ [(m, some rs.ctr)], y.2.isSome := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htag y hy
    · simp only [List.mem_singleton] at hy
      subst hy
      rfl
  have hold : ∀ mc i, rs.route mc = some i → ∃ ch π,
      (c.cacheQuery ((m, some rs.ctr), t.1) t.2.1) ((mc.1, some i), mc.2) = some ch ∧
      (⟨mc.1, (mc.2, π)⟩ : (_ : M) × (Commit × Resp)) ∈ rs.log ++ [⟨m, (t.1, t.2.2)⟩] ∧
      σ.verify pk mc.2 ch π = true := by
    intro mc i h
    obtain ⟨ch, π, hch, hlog, hv⟩ := hsig mc i h
    exact ⟨ch, π, cacheQuery_apply_of_some M hch hnew, List.mem_append_left _ hlog, hv⟩
  have hqold : ∀ mc, rs.route mc = none →
      ((c.cacheQuery ((m, some rs.ctr), t.1) t.2.1) ((mc.1, none), mc.2)).isSome =
        rs.queried mc := by
    intro mc h
    have hne : ((mc.1, none), mc.2) ≠ ((m, some rs.ctr), t.1) := by
      intro he
      simp only [Prod.mk.injEq] at he
      exact absurd he.1.2 (by simp)
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    exact hq mc h
  by_cases hf : ((rs.route (m, t.1)).isNone && !rs.queried (m, t.1)) = true
  · refine ⟨rfl, fun mc i h => ?_, hfree', fun mc i h => ?_, fun mc h => ?_, htag'⟩
    · simp only [hf, ite_true] at h ⊢
      by_cases hmc : mc = (m, t.1)
      · subst hmc
        simp at h
        omega
      · rw [Function.update_of_ne hmc] at h
        exact Nat.lt_succ_of_lt (hlt mc i h)
    · simp only [hf, ite_true] at h ⊢
      by_cases hmc : mc = (m, t.1)
      · subst hmc
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        refine ⟨t.2.1, t.2.2, ?_, List.mem_append_right _ (List.mem_singleton_self _), hsimv t ht⟩
        exact QueryCache.cacheQuery_self _ _ _
      · rw [Function.update_of_ne hmc] at h
        exact hold mc i h
    · simp only [hf, ite_true] at h ⊢
      by_cases hmc : mc = (m, t.1)
      · subst hmc
        simp at h
      · rw [Function.update_of_ne hmc] at h
        exact hqold mc h
  · refine ⟨rfl, fun mc i h => ?_, hfree', fun mc i h => ?_, fun mc h => ?_, htag'⟩
    · simp only [hf] at h ⊢
      exact Nat.lt_succ_of_lt (hlt mc i h)
    · simp only [hf] at h ⊢
      exact hold mc i h
    · simp only [hf] at h ⊢
      exact hqold mc h

end preserve

section runs

variable (simT : Stmt → ProbComp (Commit × Chal × Resp))

theorem cmaSim_run_pk_none (l : List M) (cache : RoCache M Commit Chal) (bad : Bool) :
    (cmaSim M Commit Chal hr simT .pk).run ((l, cache, none), bad) =
      (fun ps : Stmt × Wit => (ps.1, ((l, cache, some ps), bad))) <$>
        (hr.gen : ProbComp (Stmt × Wit)) := by
  simp [cmaSim, cmaToNma, nma, nmaPublic, cmaFrame, cmaOuterLens, cmaNmaLens,
    QueryImpl.Stateful.linkWith, QueryImpl.Stateful.Frame.linkReshape]

theorem cmaSim_verify_run' (pk : Stmt) (msg : M) (c : Commit) (z : Resp) (f : Bool → Bool)
    (l : List M) (cache : RoCache M Commit Chal) (kp : Option (Stmt × Wit)) (bad : Bool) :
    (simulateQ (cmaSim M Commit Chal hr simT)
      ((liftM ((FiatShamir.inROM σ hr M).verify pk msg (c, z)) :
        OracleComp (cmaSpec M Commit Chal Resp Stmt) Bool) >>= fun v => pure (f v))).run'
        ((l, cache, kp), bad) =
      (match cache (msg, c) with
       | some ch => pure (f (σ.verify pk c ch z))
       | none => (fun ch => f (σ.verify pk c ch z)) <$> ($ᵗ Chal : ProbComp Chal)) := by
  have hq : (liftM ((FiatShamir.inROM σ hr M).verify pk msg (c, z)) :
      OracleComp (cmaSpec M Commit Chal Resp Stmt) Bool) =
      (fun ch => σ.verify pk c ch z) <$>
        (((cmaSpec M Commit Chal Resp Stmt).query (.ro (msg, c))) :
          OracleComp (cmaSpec M Commit Chal Resp Stmt) Chal) := by
    simp [FiatShamir]
    rfl
  rw [hq]
  simp only [bind_map_left, simulateQ_bind, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run'_eq, StateT.run_bind]
  rw [cmaSim_run_ro]
  cases cache (msg, c) <;> simp

end runs

section worlds

variable (simT : Stmt → ProbComp (Commit × Chal × Resp))

theorem simLog_run_liftM {α : Type}
    (oa : OracleComp (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp)) α)
    (log : QueryLog (M →ₒ (Commit × Resp))) (st : CmaState M Commit Chal Stmt Wit) :
    (simulateQ (cmaSim M Commit Chal hr simT)
      ((simulateQ (pairLogImpl M Commit Chal Resp Stmt)
        (liftM oa : OracleComp (cmaSpec M Commit Chal Resp Stmt) α)).run log)).run st =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (simLogSrc hr M simT) oa).run (log, st) := by
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    QueryImpl.simulateQ_liftM_eq_of_query (simLogImpl hr M simT) (simLogSrc hr M simT)
      (simLogImpl_liftM_query hr M simT)]

theorem mWorld_eq (adv : SufAdversary σ hr M) :
    (cmaSim M Commit Chal hr simT).runProb (cmaInit M Commit Chal Stmt Wit) (sufAdv σ hr M adv) =
      (hr.gen : ProbComp (Stmt × Wit)) >>= fun ps =>
        (simulateQ (simLogSrc hr M simT) (adv.main ps.1)).run ([], (([], ∅, some ps), false)) >>=
          fun y => (simulateQ (cmaSim M Commit Chal hr simT)
            (sufVerify σ hr M ((ps.1, y.1), y.2.1))).run' y.2.2 := by
  unfold QueryImpl.Stateful.runProb QueryImpl.Stateful.run sufAdv sufCandidate
  simp only [StateT.run'_eq, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc, simulateQ_pure, StateT.run_pure,
    pure_bind]
  rw [show cmaInit M Commit Chal Stmt Wit = (([], ∅, none), false) from rfl, cmaSim_run_pk_none]
  simp only [bind_map_left, map_bind]
  refine bind_congr fun ps => ?_
  rw [simLog_run_liftM, bind_map_left]

theorem routed_run_liftM {α : Type}
    (oa : OracleComp (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp)) α)
    (rs : RouteState M Commit Resp) (l : List (M × Option ℕ))
    (st : CmaState (M × Option ℕ) Commit Chal Stmt Wit) :
    (simulateQ (cmaSim (M × Option ℕ) Commit Chal hr simT)
      ((simulateQ (cmaSignLogImpl (M := M × Option ℕ) (Commit := Commit) (Chal := Chal)
          (Resp := Resp) (Stmt := Stmt))
        (liftM ((simulateQ (routeImpl M) oa).run rs) :
          OracleComp (cmaSpec (M × Option ℕ) Commit Chal Resp Stmt) (α × _))).run l)).run st =
      (fun z => (((z.1, z.2.1), z.2.2.1), z.2.2.2)) <$>
        (simulateQ (routedImpl hr M simT) oa).run (rs, (l, st)) := by
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    QueryImpl.simulateQ_liftM_eq_of_query (simSignLogImpl hr M simT) (simSignLogSrc hr M simT)
      (simSignLogImpl_liftM_query hr M simT),
    OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, Functor.map_map]

theorem mpWorld_eq (adv : SufAdversary σ hr M) :
    (cmaSim (M × Option ℕ) Commit Chal hr simT).runProb
        (cmaInit (M × Option ℕ) Commit Chal Stmt Wit)
        (signedFreshAdv σ hr (M × Option ℕ) (routeAdv σ hr M adv)) =
      (hr.gen : ProbComp (Stmt × Wit)) >>= fun ps =>
        (simulateQ (routedImpl hr M simT) (adv.main ps.1)).run
            (RouteState.init M Commit Resp, ([], (([], ∅, some ps), false))) >>= fun y =>
          (simulateQ (cmaSim (M × Option ℕ) Commit Chal hr simT)
            (verifyFreshComp σ hr (M × Option ℕ)
              ((ps.1, ((y.1.1, y.2.1.route (y.1.1, y.1.2.1)), y.1.2)), y.2.2.1))).run' y.2.2.2 := by
  unfold QueryImpl.Stateful.runProb QueryImpl.Stateful.run signedFreshAdv signedCandidateAdv
    candidateAdv postKeygenCandidateAdv routeAdv
  simp only [StateT.run'_eq, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc, simulateQ_pure, StateT.run_pure,
    pure_bind]
  have hpk : (simulateQ (cmaSim (M × Option ℕ) Commit Chal hr simT)
      ((cmaSignLogImpl (M := M × Option ℕ) (Commit := Commit) (Chal := Chal) (Resp := Resp)
        (Stmt := Stmt) .pk).run [])).run (cmaInit (M × Option ℕ) Commit Chal Stmt Wit) =
      (fun ps : Stmt × Wit => ((ps.1, ([] : List (M × Option ℕ))), (([], ∅, some ps), false))) <$>
        (hr.gen : ProbComp (Stmt × Wit)) := by
    simp only [cmaSignLogImpl, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_pure, bind_pure_comp, simulateQ_map, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_map]
    rw [show cmaInit (M × Option ℕ) Commit Chal Stmt Wit = (([], ∅, none), false) from rfl,
      cmaSim_run_pk_none, Functor.map_map]
  rw [hpk]
  simp only [bind_map_left, map_bind]
  refine bind_congr fun ps => ?_
  simp only [liftM_map, simulateQ_map, StateT.run_map, map_bind, bind_map_left]
  rw [routed_run_liftM, bind_map_left]

end worlds

/-! ## Step 3: the simulated SUF game is dominated by the simulated EUF game over tagged
messages -/

section step3

variable (simT : Stmt → ProbComp (Commit × Chal × Resp))

/-- Every simulated transcript verifies. -/
def SimVerifies : Prop :=
  ∀ pk, ∀ t ∈ support (simT pk), σ.verify pk t.1 t.2.1 t.2.2 = true

omit [DecidableEq M] [DecidableEq Commit] [SampleableType Chal] in
theorem cacheProj_empty (route : M × Commit → Option ℕ) :
    cacheProj M route (∅ : RoCache (M × Option ℕ) Commit Chal) = ∅ := by
  refine QueryCache.ext fun mc => ?_
  rfl

theorem invR_init (pk : Stmt) (sk : Wit) :
    InvR σ M pk sk ((RouteState.init M Commit Resp, ([], (([], ∅, some (pk, sk)), false))) :
      RState M Commit Chal Resp Stmt Wit) := by
  refine ⟨rfl, fun _ _ h => ?_, fun _ _ _ _ => rfl, fun _ _ h => ?_, fun _ _ => rfl, ?_⟩
  · simp [RouteState.init] at h
  · simp [RouteState.init] at h
  · simp

theorem final_le (hur : σ.UniqueResponses) (pk : Stmt) (sk : Wit)
    (y : (M × (Commit × Resp)) × RState M Commit Chal Resp Stmt Wit)
    (hy : InvR σ M pk sk y.2) :
    Pr{let x ← (simulateQ (cmaSim M Commit Chal hr simT)
        (sufVerify σ hr M ((pk, y.1), (projR M y.2).1))).run' (projR M y.2).2}[x = true] ≤
      Pr{let x ← (simulateQ (cmaSim (M × Option ℕ) Commit Chal hr simT)
        (verifyFreshComp σ hr (M × Option ℕ)
          ((pk, ((y.1.1, y.2.1.route (y.1.1, y.1.2.1)), y.1.2)), y.2.2.1))).run' y.2.2.2}[
            x = true] := by
  obtain ⟨⟨m, c, z⟩, rs, l, ⟨l', cache, kp⟩, b⟩ := y
  obtain ⟨hkp, hlt, hfree, hsig, hq, htag⟩ := hy
  simp only at hkp hlt hfree hsig hq htag
  simp only [sufVerify, verifyFreshComp, projR]
  rw [cmaSim_verify_run', cmaSim_verify_run']
  simp only [cacheProj_apply]
  have himp : ∀ ch, (∀ ch0, cache ((m, rs.route (m, c)), c) = some ch0 → ch0 = ch) →
      (sufFresh rs.log m (c, z) && σ.verify pk c ch z) = true →
      (!decide ((m, rs.route (m, c)) ∈ l) && σ.verify pk c ch z) = true := by
    intro ch hcons h
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨?_, h.2⟩
    cases hrt : rs.route (m, c) with
    | none =>
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hmem
      simpa using htag _ hmem
    | some i =>
      exfalso
      obtain ⟨ch0, π, hch0, hlog, hv⟩ := hsig (m, c) i hrt
      have hcc : ch0 = ch := hcons ch0 (by rw [hrt]; exact hch0)
      subst hcc
      have hzπ : z = π := hur pk c ch0 z π h.2 hv
      subst hzπ
      exact (sufFresh_eq_true_iff _ _ _).mp h.1 hlog
  cases hc : cache ((m, rs.route (m, c)), c) with
  | some ch =>
    refine prEvent_pure_le_pure _ _ _ _ fun h => ?_
    have := himp ch (fun ch0 h0 => by rw [hc] at h0; exact (Option.some.inj h0).symm) h
    simpa using this
  | none =>
    refine prEvent_map_le_map _ _ _ _ _ fun ch h => ?_
    have := himp ch (fun ch0 h0 => by rw [hc] at h0; exact absurd h0 (by simp)) h
    simpa using this

/-- **Step 3.** In the simulated game, the SUF adversary wins no more often than the routed EUF
adversary over tagged messages wins its (message-fresh) simulated game. -/
theorem cmaSim_sufAdv_le (hur : σ.UniqueResponses) (hsimv : SimVerifies σ simT)
    (adv : SufAdversary σ hr M) :
    Pr{let x ← ((cmaSim M Commit Chal hr simT).runProb (cmaInit M Commit Chal Stmt Wit)
        (sufAdv σ hr M adv))}[x = true] ≤
      Pr{let x ← ((cmaSim (M × Option ℕ) Commit Chal hr simT).runProb
        (cmaInit (M × Option ℕ) Commit Chal Stmt Wit)
        (signedFreshAdv σ hr (M × Option ℕ) (routeAdv σ hr M adv)))}[x = true] := by
  rw [mWorld_eq, mpWorld_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun ps _ => ?_
  let x₀ : RState M Commit Chal Resp Stmt Wit :=
    (RouteState.init M Commit Resp, ([], (([], ∅, some ps), false)))
  have hx₀ : InvR σ M ps.1 ps.2 x₀ := invR_init σ M ps.1 ps.2
  have hproj₀ : projR M x₀ = ([], (([], ∅, some ps), false)) := by
    simp [x₀, projR, RouteState.init, cacheProj_empty]
  have hinv : ∀ t s, InvR σ M ps.1 ps.2 s →
      ∀ y ∈ support ((routedImpl hr M simT t).run s), InvR σ M ps.1 ps.2 y.2 := by
    rintro ((n | mc) | m) s hs
    · exact pres_unif σ hr M simT ps.1 ps.2 n s hs
    · exact pres_ro σ hr M simT ps.1 ps.2 mc s hs
    · exact pres_sign σ hr M simT ps.1 ps.2 (hsimv ps.1) m s hs
  have hproj : ∀ t s, InvR σ M ps.1 ps.2 s →
      Prod.map id (projR M) <$> (routedImpl hr M simT t).run s =
        (simLogSrc hr M simT t).run (projR M s) := by
    rintro ((n | mc) | m) s hs
    · exact proj_unif hr M simT n s
    · exact proj_ro hr M simT mc s
    · exact proj_sign σ hr M simT ps.1 ps.2 m s hs
  rw [← hproj₀, ← OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' _ _ _ _ hinv hproj _
    x₀ hx₀, bind_map_left]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun y hy => ?_
  have hyinv := OracleComp.simulateQ_run_preserves_inv_of_query _ _ hinv _ x₀ hx₀ y hy
  exact final_le σ hr M simT hur ps.1 ps.2 y hyinv

end step3

/-! ## Step 2: the H3 hop (real signing → simulated signing) for the SUF adversary -/

section step2

/-- Logging signing pairs preserves the joint signing/hash query bound. -/
theorem pairLogImpl_cmaSignHashQueryBound {α : Type}
    (A : OracleComp (cmaSpec M Commit Chal Resp Stmt) α)
    (log : QueryLog (M →ₒ (Commit × Resp))) (qS qH : ℕ)
    (hA : cmaSignHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (Resp := Resp) (Stmt := Stmt) A qS qH) :
    cmaSignHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (Resp := Resp) (Stmt := Stmt)
      ((simulateQ (pairLogImpl M Commit Chal Resp Stmt) A).run log) qS qH := by
  constructor
  · exact OracleComp.IsQueryBoundP.simulateQ_run_StateT_of_step hA.1
      (fun t s => by cases t <;> simp [pairLogImpl, IsCostlyQuery]) log
  · exact OracleComp.IsQueryBoundP.simulateQ_run_StateT_of_step hA.2
      (fun t s => by cases t <;> simp [pairLogImpl, IsHashQuery]) log

/-- Lifting a source computation into the named CMA interface preserves its budget. -/
theorem liftSrc_cmaSignHashQueryBound {α : Type}
    (oa : OracleComp (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp)) α)
    (qS qH : ℕ)
    (hQ : signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := oa) qS qH) :
    cmaSignHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (Resp := Resp) (Stmt := Stmt)
      (liftM oa : OracleComp (cmaSpec M Commit Chal Resp Stmt) α) qS qH := by
  rw [signHashQueryBound] at hQ
  constructor
  · exact OracleComp.IsQueryBoundP.liftComp_subSpec
      (superSpec := cmaSpec M Commit Chal Resp Stmt)
      (q := IsCostlyQuery (M := M) (Commit := Commit) (Chal := Chal)
        (Resp := Resp) (Stmt := Stmt))
      (hpq := by rintro ((n | mc) | m) <;> simp [IsCostlyQuery, SubSpec.onQuery]) hQ.1
  · exact OracleComp.IsQueryBoundP.liftComp_subSpec
      (superSpec := cmaSpec M Commit Chal Resp Stmt)
      (q := IsHashQuery (M := M) (Commit := Commit) (Chal := Chal)
        (Resp := Resp) (Stmt := Stmt))
      (hpq := by rintro ((n | mc) | m) <;> simp [IsHashQuery, SubSpec.onQuery]) hQ.2

theorem sufCandidate_cmaSignHashQueryBound (adv : SufAdversary σ hr M) (qS qH : ℕ)
    (hQ : ∀ pk, signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    cmaSignHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (Resp := Resp) (Stmt := Stmt) (sufCandidate σ hr M adv) qS qH := by
  have hz := fun pk => pairLogImpl_cmaSignHashQueryBound M
    (liftM (adv.main pk) : OracleComp (cmaSpec M Commit Chal Resp Stmt) _) [] qS qH
    (liftSrc_cmaSignHashQueryBound M (adv.main pk) qS qH (hQ pk))
  unfold sufCandidate
  constructor
  · rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [IsCostlyQuery]), fun pk => ?_⟩
    simpa [IsCostlyQuery] using (hz pk).1
  · rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [IsHashQuery]), fun pk => ?_⟩
    simpa [IsHashQuery] using (hz pk).2

theorem sufVerify_expectedQuerySlack_eq_zero
    (G : QueryImpl (cmaSpec M Commit Chal Resp Stmt)
      (StateT (CmaData M Commit Chal Stmt Wit × Bool) (OracleComp unifSpec)))
    (ε : CmaData M Commit Chal Stmt Wit → ℝ≥0∞)
    (p : (Stmt × (M × (Commit × Resp))) × QueryLog (M →ₒ (Commit × Resp)))
    (qS : ℕ) (s : CmaData M Commit Chal Stmt Wit × Bool) :
    expectedQuerySlack G
      (IsCostlyQuery (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp) (Stmt := Stmt))
      ε (sufVerify σ hr M p) qS s = 0 := by
  rcases p with ⟨⟨pk, msg, sig⟩, log⟩
  rcases sig with ⟨c, resp⟩
  rcases s with ⟨s, bad⟩
  cases bad
  · change expectedQuerySlack G
        (IsCostlyQuery (M := M) (Commit := Commit) (Chal := Chal)
          (Resp := Resp) (Stmt := Stmt))
        ε
        (liftM ((cmaSpec M Commit Chal Resp Stmt).query (.ro (msg, c))) >>= fun a =>
          pure (sufFresh log msg (c, resp) && σ.verify pk c a resp))
        qS (s, false) = 0
    rw [expectedQuerySlack_query_bind, expectedQuerySlackStep_free] <;> simp [IsCostlyQuery]
  · simp [sufVerify, expectedQuerySlack_bad_eq_zero]

/-- **Step 2 (H3).** Replacing real signing by HVZK simulation costs the EUF-CMA loss. -/
theorem sufAdv_H3_bound (adv : SufAdversary σ hr M)
    (simT : Stmt → ProbComp (Commit × Chal × Resp)) (ζ_zk β : ℝ≥0∞)
    (hHVZK : σ.HVZK simT ζ_zk) (hCommit : σ.simCommitPredictability simT β)
    (qS qH : ℕ)
    (hQ : ∀ pk, signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    cmaH3Advantage M Commit Chal σ hr simT (sufAdv σ hr M adv) ≤
      (qS : ℝ≥0∞) * ζ_zk + (qS : ℝ≥0∞) * ((qS : ℝ≥0∞) + qH) * β := by
  have hcand := sufCandidate_cmaSignHashQueryBound σ hr M adv qS qH hQ
  have h_cost_candidate := cmaH3ExpectedLoss_le_queryBounds M Commit Chal σ hr ζ_zk β
    (sufCandidate σ hr M adv) hcand.1 hcand.2
  have h_cost_bind :
      cmaH3ExpectedLoss M Commit Chal σ hr ζ_zk β (sufAdv σ hr M adv) qS =
        cmaH3ExpectedLoss M Commit Chal σ hr ζ_zk β (sufCandidate σ hr M adv) qS := by
    simp only [sufAdv, cmaH3ExpectedLoss]
    exact expectedQuerySlack_bind_eq_of_right_zero
      (cmaReal M Commit Chal σ hr)
      (cmaH3Costly (M := M) (Commit := Commit) (Chal := Chal)
        (Resp := Resp) (Stmt := Stmt))
      (cmaSignEpsCore M Commit Chal ζ_zk β)
      (sufCandidate σ hr M adv) (sufVerify σ hr M)
      (fun x q p => sufVerify_expectedQuerySlack_eq_zero σ hr M
        (G := cmaReal M Commit Chal σ hr) (ε := cmaSignEpsCore M Commit Chal ζ_zk β) x q p)
      qS (cmaInit M Commit Chal Stmt Wit)
  have hver : ∀ p, (sufVerify σ hr M p).IsQueryBoundP
      (cmaH3Costly (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp) (Stmt := Stmt))
      0 := by
    rintro ⟨⟨pk, msg, sig⟩, log⟩
    rcases sig with ⟨c, resp⟩
    change OracleComp.IsQueryBoundP
      (liftM ((cmaSpec M Commit Chal Resp Stmt).query (.ro (msg, c))) >>= fun a =>
        pure (sufFresh log msg (c, resp) && σ.verify pk c a resp)) _ 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp [IsCostlyQuery]), fun u => by simp⟩
  have hcostly : (sufAdv σ hr M adv).IsQueryBoundP
      (cmaH3Costly (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp) (Stmt := Stmt))
      qS := by
    simpa [sufAdv] using isQueryBoundP_bind hcand.1 (fun p _ => hver p)
  exact cmaReal_cmaSim_advantage_le_H3_bound_of_expectedQuerySlack
    M Commit Chal σ hr simT ζ_zk β (sufAdv σ hr M adv) qS
    ((qS : ℝ≥0∞) * ζ_zk + (qS : ℝ≥0∞) * ((qS : ℝ≥0∞) + qH) * β)
    (cmaH3StepFacts_of_hvzk_predictability M Commit Chal σ hr simT ζ_zk β hHVZK hCommit)
    (cmaH3RunFacts_of_queryBound_expectedLoss M Commit Chal σ hr ζ_zk β (sufAdv σ hr M adv) qS
      _ hcostly (by rw [h_cost_bind]; exact h_cost_candidate))

end step2

section routeBound

theorem routeAdv_signHashQueryBound (adv : SufAdversary σ hr M) (qS qH : ℕ)
    (hQ : ∀ pk, signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    ∀ pk, signHashQueryBound (M := M × Option ℕ) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := (routeAdv σ hr M adv).main pk) qS qH := by
  intro pk
  obtain ⟨hs, hh⟩ := hQ pk
  constructor
  · simp only [routeAdv, isQueryBoundP_map_iff]
    refine hs.simulateQ_run_of_step ?_ ?_ _
    · rintro (t | m) ht s
      · simp at ht
      · simp [routeImpl, isQueryBoundP_query_bind_iff]
    · rintro ((n | mc) | m) ht s
      · simp [routeImpl, isQueryBoundP_query_bind_iff]
      · simp [routeImpl, isQueryBoundP_query_bind_iff]
      · simp at ht
  · simp only [routeAdv, isQueryBoundP_map_iff]
    refine hh.simulateQ_run_of_step ?_ ?_ _
    · rintro ((n | mc) | m) ht s
      · simp at ht
      · simp [routeImpl, isQueryBoundP_query_bind_iff]
      · simp at ht
    · rintro ((n | mc) | m) ht s
      · simp [routeImpl, isQueryBoundP_query_bind_iff]
      · simp at ht
      · simp [routeImpl, isQueryBoundP_query_bind_iff]

end routeBound

/-! ## Step 1: the real SUF experiment is the direct real game against `sufAdv` -/

section step1

theorem cmaReal_run_unif (n : ℕ) (s : CmaState M Commit Chal Stmt Wit) :
    (cmaReal M Commit Chal σ hr (.unif n)).run s =
      (fun r => (r, s)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rcases s with ⟨⟨log, cache, kp⟩, bad⟩
  simp [cmaReal, cmaRealSourceFull]

theorem cmaReal_run_ro (mc : M × Commit)
    (log : List M) (cache : RoCache M Commit Chal) (kp : Option (Stmt × Wit)) (bad : Bool) :
    (cmaReal M Commit Chal σ hr (.ro mc)).run ((log, cache, kp), bad) =
      (match cache mc with
       | some r => pure (r, ((log, cache, kp), bad))
       | none => do
          let r ← ($ᵗ Chal : ProbComp Chal)
          pure (r, ((log, cache.cacheQuery mc r, kp), bad))) := by
  cases h : cache mc <;> simp [cmaReal, cmaRealSourceFull, h]

theorem cmaReal_run_sign (m : M)
    (log : List M) (cache : RoCache M Commit Chal) (pk : Stmt) (sk : Wit) (bad : Bool) :
    (cmaReal M Commit Chal σ hr (.sign m)).run ((log, cache, some (pk, sk)), bad) =
      (do
        let cp ← σ.commit pk sk
        match cache (m, cp.1) with
        | some ch => do
            let π ← σ.respond pk sk cp.2 ch
            pure ((cp.1, π), ((log ++ [m], cache, some (pk, sk)), bad))
        | none => do
            let ch ← ($ᵗ Chal : ProbComp Chal)
            let π ← σ.respond pk sk cp.2 ch
            pure ((cp.1, π), ((log ++ [m], cache.cacheQuery (m, cp.1) ch, some (pk, sk)), bad))) := by
  simp only [cmaReal, cmaRealSourceFull, StateT.run_mk]
  refine bind_congr fun cp => ?_
  cases h : cache (m, cp.1) <;> simp [h]

theorem cmaReal_run_pk_none (l : List M) (cache : RoCache M Commit Chal) (bad : Bool) :
    (cmaReal M Commit Chal σ hr .pk).run ((l, cache, none), bad) =
      (fun ps : Stmt × Wit => (ps.1, ((l, cache, some ps), bad))) <$>
        (hr.gen : ProbComp (Stmt × Wit)) := by
  simp [cmaReal]

/-- `cmaReal` with the adversary-side pair logger, flattened. -/
noncomputable abbrev realLogImpl :
    QueryImpl (cmaSpec M Commit Chal Resp Stmt)
      (StateT (QueryLog (M →ₒ (Commit × Resp)) × CmaState M Commit Chal Stmt Wit) ProbComp) :=
  ((cmaReal M Commit Chal σ hr).mapStateTBase (pairLogImpl M Commit Chal Resp Stmt)).flattenStateT

/-- The same on source queries. -/
noncomputable def realLogSrc :
    QueryImpl (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp))
      (StateT (QueryLog (M →ₒ (Commit × Resp)) × CmaState M Commit Chal Stmt Wit) ProbComp)
  | .inl (.inl n) => realLogImpl σ hr M (.unif n)
  | .inl (.inr mc) => realLogImpl σ hr M (.ro mc)
  | .inr m => realLogImpl σ hr M (.sign m)

theorem realLogImpl_liftM_query
    (t : (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp)).Domain) :
    simulateQ (realLogImpl σ hr M)
      (liftM (liftM ((SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal)
        (Resp := Resp)).query t) : OracleComp (SourceCmaSpec (M := M) (Commit := Commit)
          (Chal := Chal) (Resp := Resp)) _) :
        OracleComp (cmaSpec M Commit Chal Resp Stmt) _) = realLogSrc σ hr M t := by
  rcases t with (n | mc) | m
  · change simulateQ (realLogImpl σ hr M)
      (liftM ((cmaSpec M Commit Chal Resp Stmt).query (.unif n))) = _
    rw [simulateQ_spec_query]; rfl
  · change simulateQ (realLogImpl σ hr M)
      (liftM ((cmaSpec M Commit Chal Resp Stmt).query (.ro mc))) = _
    rw [simulateQ_spec_query]; rfl
  · change simulateQ (realLogImpl σ hr M)
      (liftM ((cmaSpec M Commit Chal Resp Stmt).query (.sign m))) = _
    rw [simulateQ_spec_query]; rfl

theorem realLogSrc_unif (n : ℕ) (log : QueryLog (M →ₒ (Commit × Resp)))
    (s : CmaState M Commit Chal Stmt Wit) :
    (realLogSrc σ hr M (.inl (.inl n))).run (log, s) =
      (fun r => (r, (log, s))) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  rw [realLogSrc, realLogImpl, pairLog_flat_unif, cmaReal_run_unif, Functor.map_map]

theorem realLogSrc_ro (mc : M × Commit) (log : QueryLog (M →ₒ (Commit × Resp)))
    (l : List M) (cache : RoCache M Commit Chal) (kp : Option (Stmt × Wit)) (bad : Bool) :
    (realLogSrc σ hr M (.inl (.inr mc))).run (log, ((l, cache, kp), bad)) =
      (match cache mc with
       | some r => pure (r, (log, ((l, cache, kp), bad)))
       | none => do
          let r ← ($ᵗ Chal : ProbComp Chal)
          pure (r, (log, ((l, cache.cacheQuery mc r, kp), bad)))) := by
  rw [realLogSrc, realLogImpl, pairLog_flat_ro, cmaReal_run_ro]
  cases cache mc <;> simp

theorem realLogSrc_sign (m : M) (log : QueryLog (M →ₒ (Commit × Resp)))
    (l : List M) (cache : RoCache M Commit Chal) (pk : Stmt) (sk : Wit) (bad : Bool) :
    (realLogSrc σ hr M (.inr m)).run (log, ((l, cache, some (pk, sk)), bad)) =
      (do
        let cp ← σ.commit pk sk
        match cache (m, cp.1) with
        | some ch => do
            let π ← σ.respond pk sk cp.2 ch
            pure ((cp.1, π), (log ++ [⟨m, (cp.1, π)⟩], ((l ++ [m], cache, some (pk, sk)), bad)))
        | none => do
            let ch ← ($ᵗ Chal : ProbComp Chal)
            let π ← σ.respond pk sk cp.2 ch
            pure ((cp.1, π), (log ++ [⟨m, (cp.1, π)⟩],
              ((l ++ [m], cache.cacheQuery (m, cp.1) ch, some (pk, sk)), bad)))) := by
  rw [realLogSrc, realLogImpl, pairLog_flat_sign, cmaReal_run_sign, map_bind]
  refine bind_congr fun cp => ?_
  cases cache (m, cp.1) <;> simp

theorem real_run_liftM {α : Type}
    (oa : OracleComp (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp)) α)
    (log : QueryLog (M →ₒ (Commit × Resp))) (st : CmaState M Commit Chal Stmt Wit) :
    (simulateQ (cmaReal M Commit Chal σ hr)
      ((simulateQ (pairLogImpl M Commit Chal Resp Stmt)
        (liftM oa : OracleComp (cmaSpec M Commit Chal Resp Stmt) α)).run log)).run st =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (realLogSrc σ hr M) oa).run (log, st) := by
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT,
    QueryImpl.simulateQ_liftM_eq_of_query (realLogImpl σ hr M) (realLogSrc σ hr M)
      (realLogImpl_liftM_query σ hr M)]

theorem rWorld_eq (adv : SufAdversary σ hr M) :
    (cmaReal M Commit Chal σ hr).runProb (cmaInit M Commit Chal Stmt Wit) (sufAdv σ hr M adv) =
      (hr.gen : ProbComp (Stmt × Wit)) >>= fun ps =>
        (simulateQ (realLogSrc σ hr M) (adv.main ps.1)).run ([], (([], ∅, some ps), false)) >>=
          fun y => (simulateQ (cmaReal M Commit Chal σ hr)
            (sufVerify σ hr M ((ps.1, y.1), y.2.1))).run' y.2.2 := by
  unfold QueryImpl.Stateful.runProb QueryImpl.Stateful.run sufAdv sufCandidate
  simp only [StateT.run'_eq, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc, simulateQ_pure, StateT.run_pure,
    pure_bind]
  rw [show cmaInit M Commit Chal Stmt Wit = (([], ∅, none), false) from rfl, cmaReal_run_pk_none]
  simp only [bind_map_left, map_bind]
  refine bind_congr fun ps => ?_
  rw [real_run_liftM, bind_map_left]

theorem cmaReal_verify_run' (pk : Stmt) (msg : M) (c : Commit) (z : Resp) (f : Bool → Bool)
    (l : List M) (cache : RoCache M Commit Chal) (kp : Option (Stmt × Wit)) (bad : Bool) :
    (simulateQ (cmaReal M Commit Chal σ hr)
      ((liftM ((FiatShamir.inROM σ hr M).verify pk msg (c, z)) :
        OracleComp (cmaSpec M Commit Chal Resp Stmt) Bool) >>= fun v => pure (f v))).run'
        ((l, cache, kp), bad) =
      (match cache (msg, c) with
       | some ch => pure (f (σ.verify pk c ch z))
       | none => (fun ch => f (σ.verify pk c ch z)) <$> ($ᵗ Chal : ProbComp Chal)) := by
  have hq : (liftM ((FiatShamir.inROM σ hr M).verify pk msg (c, z)) :
      OracleComp (cmaSpec M Commit Chal Resp Stmt) Bool) =
      (fun ch => σ.verify pk c ch z) <$>
        (((cmaSpec M Commit Chal Resp Stmt).query (.ro (msg, c))) :
          OracleComp (cmaSpec M Commit Chal Resp Stmt) Chal) := by
    simp [FiatShamir]
    rfl
  rw [hq]
  simp only [bind_map_left, simulateQ_bind, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run'_eq, StateT.run_bind]
  rw [cmaReal_run_ro]
  cases cache (msg, c) <;> simp

/-! ### The random-oracle side -/

section writer

variable {ι : Type} {spec : OracleSpec ι} {X τ : Type}

/-- A `WriterT`-over-`StateT` handler with its writer log moved into the state. -/
def writerToState (H : QueryImpl spec (WriterT (List X) (StateT τ ProbComp))) :
    QueryImpl spec (StateT (List X × τ) ProbComp) := fun t =>
  StateT.mk fun s => (fun z => (z.1.1, (s.1 ++ z.1.2, z.2))) <$> ((H t).run.run s.2)

theorem writerToState_run (H : QueryImpl spec (WriterT (List X) (StateT τ ProbComp)))
    {α : Type} (oa : OracleComp spec α) (w : List X) (c : τ) :
    (fun z => (z.1.1, (w ++ z.1.2, z.2))) <$> ((simulateQ H oa).run.run c) =
      (simulateQ (writerToState H) oa).run (w, c) := by
  induction oa using OracleComp.inductionOn generalizing w c with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, WriterT.run_bind', StateT.run_bind, map_bind, StateT.run_map]
    simp only [writerToState, StateT.run_mk, bind_map_left]
    refine bind_congr fun z => ?_
    rw [← ih z.1.1 (w ++ z.1.2) z.2]
    simp [Functor.map_map, List.append_assoc]

end writer

/-- The real signing-oracle handler of `runWithSigningOracle`. -/
noncomputable abbrev implW (pk : Stmt) (sk : Wit) :=
  ((unifSpec + (M × Commit →ₒ Chal)).passthrough +
    (FiatShamir.inROM σ hr M).signingOracle pk sk :
    QueryImpl (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp))
      (WriterT (QueryLog (M →ₒ (Commit × Resp))) (OracleComp (unifSpec + (M × Commit →ₒ Chal)))))

/-- The real signing oracle under the lazy random oracle, log in the state. -/
noncomputable abbrev romSt (pk : Stmt) (sk : Wit) :
    QueryImpl (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp))
      (StateT (QueryLog (M →ₒ (Commit × Resp)) × RoCache M Commit Chal) ProbComp) :=
  writerToState (((M × Commit →ₒ Chal).romImpl).writerTMapBase (implW σ hr M pk sk))

theorem romSt_unif (pk : Stmt) (sk : Wit) (n : ℕ) (log : QueryLog (M →ₒ (Commit × Resp)))
    (c : RoCache M Commit Chal) :
    (romSt σ hr M pk sk (.inl (.inl n))).run (log, c) =
      (fun r => (r, (log, c))) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := by
  simp [romSt, writerToState, implW, unifFwdImpl, QueryImpl.liftTarget_apply, Functor.map_map]

theorem romSt_ro (pk : Stmt) (sk : Wit) (mc : M × Commit) (log : QueryLog (M →ₒ (Commit × Resp)))
    (c : RoCache M Commit Chal) :
    (romSt σ hr M pk sk (.inl (.inr mc))).run (log, c) =
      (match c mc with
       | some r => pure (r, (log, c))
       | none => do
          let r ← ($ᵗ Chal : ProbComp Chal)
          pure (r, (log, c.cacheQuery mc r))) := by
  simp [romSt, writerToState, implW]
  cases h : c mc <;> simp [h]

theorem romSt_sign (pk : Stmt) (sk : Wit) (m : M) (log : QueryLog (M →ₒ (Commit × Resp)))
    (c : RoCache M Commit Chal) :
    (romSt σ hr M pk sk (.inr m)).run (log, c) =
      (do
        let cp ← σ.commit pk sk
        match c (m, cp.1) with
        | some ch => do
            let π ← σ.respond pk sk cp.2 ch
            pure ((cp.1, π), (log ++ [⟨m, (cp.1, π)⟩], c))
        | none => do
            let ch ← ($ᵗ Chal : ProbComp Chal)
            let π ← σ.respond pk sk cp.2 ch
            pure ((cp.1, π), (log ++ [⟨m, (cp.1, π)⟩], c.cacheQuery (m, cp.1) ch))) := by
  simp [romSt, writerToState, implW, SignatureAlg.signingOracle, FiatShamir]
  have hl : ∀ {β : Type} (pc : ProbComp β) (c' : RoCache M Commit Chal),
      (simulateQ (M × Commit →ₒ Chal).romImpl
        (monadLift pc : OracleComp (unifSpec + (M × Commit →ₒ Chal)) β)).run c' =
        (·, c') <$> pc := fun pc c' => OracleSpec.simulateQ_romImpl_liftM_run pc c'
  simp only [hl, bind_map_left]
  refine bind_congr fun cp => ?_
  cases h : c (m, cp.1) <;> simp [h, hl]

end step1

section step1b

/-- Projection of the direct real game (with pair log) to the random-oracle state. -/
def projReal (x : QueryLog (M →ₒ (Commit × Resp)) × CmaState M Commit Chal Stmt Wit) :
    QueryLog (M →ₒ (Commit × Resp)) × RoCache M Commit Chal :=
  (x.1, x.2.1.2.1)

theorem real_proj_step (pk : Stmt) (sk : Wit)
    (t : (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp)).Domain)
    (x : QueryLog (M →ₒ (Commit × Resp)) × CmaState M Commit Chal Stmt Wit)
    (hx : x.2.1.2.2 = some (pk, sk)) :
    Prod.map id (projReal M) <$> (realLogSrc σ hr M t).run x =
      (romSt σ hr M pk sk t).run (projReal M x) := by
  obtain ⟨log, ⟨l, cache, kp⟩, bad⟩ := x
  simp only at hx
  subst hx
  rcases t with (n | mc) | m
  · rw [realLogSrc_unif, romSt_unif, Functor.map_map]; rfl
  · rw [realLogSrc_ro, romSt_ro]
    cases h : cache mc <;> simp [projReal, h]
  · rw [realLogSrc_sign, romSt_sign]
    simp only [map_bind]
    refine bind_congr fun cp => ?_
    cases h : cache (m, cp.1) <;> simp [projReal, h]

theorem real_pres (pk : Stmt) (sk : Wit)
    (t : (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp)).Domain)
    (x : QueryLog (M →ₒ (Commit × Resp)) × CmaState M Commit Chal Stmt Wit)
    (hx : x.2.1.2.2 = some (pk, sk)) :
    ∀ y ∈ support ((realLogSrc σ hr M t).run x), y.2.2.1.2.2 = some (pk, sk) := by
  obtain ⟨log, ⟨l, cache, kp⟩, bad⟩ := x
  simp only at hx
  subst hx
  intro y hy
  rcases t with (n | mc) | m
  · rw [realLogSrc_unif] at hy
    simp only [support_map, Set.mem_image] at hy
    obtain ⟨r, -, rfl⟩ := hy
    rfl
  · rw [realLogSrc_ro] at hy
    cases h : cache mc with
    | some v =>
      rw [h] at hy
      simp only [support_pure, Set.mem_singleton_iff] at hy
      subst hy; rfl
    | none =>
      rw [h] at hy
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
      obtain ⟨r, -, rfl⟩ := hy
      rfl
  · rw [realLogSrc_sign] at hy
    simp only [support_bind, Set.mem_iUnion] at hy
    obtain ⟨cp, -, hy⟩ := hy
    cases h : cache (m, cp.1) with
    | some v =>
      rw [h] at hy
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
      obtain ⟨π, -, rfl⟩ := hy
      rfl
    | none =>
      rw [h] at hy
      simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
      obtain ⟨ch, -, π, -, rfl⟩ := hy
      rfl

theorem rom_verify_run' (pk : Stmt) (msg : M) (c : Commit) (z : Resp) (f : Bool → Bool)
    (cache : RoCache M Commit Chal) :
    (simulateQ (M × Commit →ₒ Chal).romImpl
      ((FiatShamir.inROM σ hr M).verify pk msg (c, z) >>= fun v => pure (f v))).run' cache =
      (match cache (msg, c) with
       | some ch => pure (f (σ.verify pk c ch z))
       | none => (fun ch => f (σ.verify pk c ch z)) <$> ($ᵗ Chal : ProbComp Chal)) := by
  simp [FiatShamir]
  cases h : cache (msg, c) <;> simp [h]

end step1b

section step1c

omit [DecidableEq M] [DecidableEq Commit] [SampleableType Chal] in
/-- The lazy random oracle does not depend on the `DecidableEq` instance of its domain
(`FiatShamir.runtime` carries the classical one). -/
theorem romImpl_decEq_congr {ι : Type} (hs : OracleSpec ι) [∀ t, SampleableType (hs.Range t)]
    (i₁ i₂ : DecidableEq ι) :
    @OracleSpec.romImpl ι hs i₁ _ = @OracleSpec.romImpl ι hs i₂ _ := by
  cases Subsingleton.elim i₁ i₂
  rfl

theorem rom_runWithSigningOracle (pk : Stmt) (sk : Wit) {α : Type}
    (oa : OracleComp (SourceCmaSpec (M := M) (Commit := Commit) (Chal := Chal) (Resp := Resp)) α)
    (c : RoCache M Commit Chal) :
    (simulateQ (M × Commit →ₒ Chal).romImpl
      ((FiatShamir.inROM σ hr M).runWithSigningOracle pk sk oa)).run c =
      ((simulateQ (((M × Commit →ₒ Chal).romImpl).writerTMapBase (implW σ hr M pk sk)) oa).run).run
        c := by
  rw [SignatureAlg.runWithSigningOracle_def, QueryImpl.simulateQ_writerTMapBase_run]

/-- **Step 1.** The SUF-CMA advantage in the random-oracle runtime is the winning probability of
`sufAdv` in the direct real CMA game. -/
theorem sufAdvantage_eq (adv : SufAdversary σ hr M) :
    strongUnforgeableAdvantage (FiatShamir.runtime M) adv =
      𝒟[(cmaReal M Commit Chal σ hr).runProb (cmaInit M Commit Chal Stmt Wit)
        (sufAdv σ hr M adv)] {true} := by
  let : MeasurableSpace (Stmt × Wit) := ⊤
  rw [rWorld_eq]
  unfold strongUnforgeableAdvantage strongUnforgeableExperiment
  rw [show (FiatShamir.inROM σ hr M).keygen = liftM (hr.gen : ProbComp (Stmt × Wit)) from rfl,
    FiatShamir.runtime_evalDist_bind_liftComp, evalDist_bind_of_discrete]
  apply congrArg (fun μ : MeasureTheory.Measure Bool => μ {true})
  apply MeasureTheory.Measure.bind_congr_right
  filter_upwards [] with ps
  rcases ps with ⟨pk, sk⟩
  rw [FiatShamir.runtime_eq_runtimeWithCache_empty, FiatShamir.runtimeWithCache_evalDist,
    romImpl_decEq_congr (M × Commit →ₒ Chal) _ instDecidableEqProd]
  congr 1
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
  rw [rom_runWithSigningOracle]
  have hw := writerToState_run (((M × Commit →ₒ Chal).romImpl).writerTMapBase
    (implW σ hr M pk sk)) (adv.main pk) [] (∅ : RoCache M Commit Chal)
  have hx₀ : projReal M (([] : QueryLog (M →ₒ (Commit × Resp))),
      ((([] : List M), (∅ : RoCache M Commit Chal), some (pk, sk)), false)) = ([], ∅) := rfl
  have horn := OracleComp.map_run_simulateQ_eq_of_query_map_eq_inv' (realLogSrc σ hr M)
    (romSt σ hr M pk sk) (fun x => x.2.1.2.2 = some (pk, sk)) (projReal M)
    (fun t x hx => real_pres σ hr M pk sk t x hx)
    (fun t x hx => real_proj_step σ hr M pk sk t x hx) (adv.main pk)
    (([] : QueryLog (M →ₒ (Commit × Resp))),
      ((([] : List M), (∅ : RoCache M Commit Chal), some (pk, sk)), false)) rfl
  rw [hx₀] at horn
  simp only [List.nil_append] at hw
  let K : (M × (Commit × Resp)) × (QueryLog (M →ₒ (Commit × Resp)) × RoCache M Commit Chal) →
      ProbComp Bool := fun a => (simulateQ (M × Commit →ₒ Chal).romImpl
        ((FiatShamir.inROM σ hr M).verify pk a.1.1 a.1.2 >>= fun v =>
          pure (sufFresh a.2.1 a.1.1 a.1.2 && v))).run' a.2.2
  have hK : ((simulateQ (((M × Commit →ₒ Chal).romImpl).writerTMapBase (implW σ hr M pk sk))
        (adv.main pk)).run.run ∅ >>= fun a => K (a.1.1, (a.1.2, a.2))) =
        (simulateQ (realLogSrc σ hr M) (adv.main pk)).run
          ([], (([], ∅, some (pk, sk)), false)) >>= fun y => K (y.1, projReal M y.2) := by
    calc _ = ((fun z : ((M × (Commit × Resp)) × QueryLog (M →ₒ (Commit × Resp))) ×
            RoCache M Commit Chal => (z.1.1, (z.1.2, z.2))) <$>
          (simulateQ (((M × Commit →ₒ Chal).romImpl).writerTMapBase (implW σ hr M pk sk))
            (adv.main pk)).run.run ∅) >>= K := (bind_map_left _ _ _).symm
      _ = _ := by rw [hw, ← horn, bind_map_left]; rfl
  refine (bind_congr fun a => ?_).trans (hK.trans (bind_congr fun y => ?_))
  · simp [K, sufFresh, StateT.run'_eq, simulateQ_bind, StateT.run_bind]
  · obtain ⟨⟨m, c, z⟩, log, ⟨l, cache, kp⟩, b⟩ := y
    simp only [K, projReal]
    rw [rom_verify_run']
    exact (cmaReal_verify_run' σ hr M pk m c z _ l cache kp b).symm

end step1c

/-! ## Assembly: SUF-CMA → forkable NMA → witness extraction -/

section assembly

/-- **SUF-CMA to forkable NMA.** For a Fiat-Shamir signature over a Σ-protocol with unique
responses and a simulator whose transcripts verify, the SUF-CMA advantage of `adv` is at most the
fork advantage of the CMA-to-NMA reduction applied to the routed EUF adversary `routeAdv adv` over
tagged messages `M × Option ℕ`, plus the same simulation loss as in EUF-CMA. -/
theorem suf_cma_to_nma [SampleableType Stmt] [SampleableType Wit] [Finite Stmt]
    [Finite Chal] [Inhabited Chal]
    (simT : Stmt → ProbComp (Commit × Chal × Resp)) (ζ_zk : ℝ≥0∞) (hHVZK : σ.HVZK simT ζ_zk)
    (β : ℝ≥0∞) (hPredSim : σ.simCommitPredictability simT β)
    (hur : σ.UniqueResponses) (hsimv : SimVerifies σ simT)
    (adv : SufAdversary σ hr M) (qS qH : ℕ)
    (hQ : ∀ pk, signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    strongUnforgeableAdvantage (FiatShamir.runtime M) adv ≤
      Fork.advantage σ hr (M × Option ℕ)
          (cmaToNmaAdv σ hr (M × Option ℕ) simT (routeAdv σ hr M adv)) qH +
        (qS : ℝ≥0∞) * ζ_zk + (qS : ℝ≥0∞) * (qS + qH) * β := by
  have hH3 := sufAdv_H3_bound σ hr M adv simT ζ_zk β hHVZK hPredSim qS qH hQ
  have h3 := cmaSim_sufAdv_le σ hr M simT hur hsimv adv
  have h5 := cmaSim_signedFreshAdv_le_fork σ hr (M × Option ℕ) (routeAdv σ hr M adv) simT qS qH
    (routeAdv_signHashQueryBound σ hr M adv qS qH hQ)
  calc strongUnforgeableAdvantage (FiatShamir.runtime M) adv
      = 𝒟[(cmaReal M Commit Chal σ hr).runProb (cmaInit M Commit Chal Stmt Wit)
          (sufAdv σ hr M adv)] {true} := sufAdvantage_eq σ hr M adv
    _ ≤ 𝒟[(cmaSim M Commit Chal hr simT).runProb (cmaInit M Commit Chal Stmt Wit)
          (sufAdv σ hr M adv)] {true} +
        ((qS : ℝ≥0∞) * ζ_zk + (qS : ℝ≥0∞) * ((qS : ℝ≥0∞) + qH) * β) :=
      (MeasureTheory.Measure.apply_true_le_add_boolDist _ _).trans (add_le_add le_rfl hH3)
    _ ≤ Fork.advantage σ hr (M × Option ℕ)
          (cmaToNmaAdv σ hr (M × Option ℕ) simT (routeAdv σ hr M adv)) qH +
        ((qS : ℝ≥0∞) * ζ_zk + (qS : ℝ≥0∞) * ((qS : ℝ≥0∞) + qH) * β) :=
      add_le_add (by simpa only [prEvent_eq_evalDist_singleton] using h3.trans h5) le_rfl
    _ = _ := (add_assoc _ _ _).symm

/-- **SUF-CMA bound for Fiat-Shamir with separated special soundness** (the SUF analogue of
`Wallet.Sep.euf_cma_bound_sep`, with the same loss terms). The named reduction is the separated
witness finder of `Wallet.Sep` applied to the routed adversary `routeAdv adv` over tagged
messages. -/
theorem suf_cma_bound_sep {Chal' : Type} [DecidableEq Chal']
    [Finite Stmt] [SampleableType Stmt] [SampleableType Wit] [Fintype Chal] [Inhabited Chal]
    (sep : Chal → Chal') (κ : ℕ)
    (hss : σ.SpeciallySoundSep sep)
    (hκ : ∀ c' : Chal', (Finset.univ.filter fun c : Chal => sep c = c').card ≤ κ)
    (simT : Stmt → ProbComp (Commit × Chal × Resp))
    (ζ_zk : ℝ≥0∞) (hhvzk : σ.HVZK simT ζ_zk)
    (β : ℝ≥0∞) (hPredSim : σ.simCommitPredictability simT β)
    (hur : σ.UniqueResponses) (hsimv : SimVerifies σ simT)
    (adv : SufAdversary σ hr M) (qS qH : ℕ)
    (hQ : ∀ pk, signHashQueryBound (M := M) (Commit := Commit) (Chal := Chal)
      (S' := Commit × Resp) (oa := adv.main pk) qS qH) :
    let eps := strongUnforgeableAdvantage (FiatShamir.runtime M) adv -
      ((qS : ℝ≥0∞) * ζ_zk + (qS : ℝ≥0∞) * (qS + qH) * β)
    eps * (eps / (qH + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Chal) ≤
      Pr{let x ← (hardRelationExperiment hr
        (Wallet.Sep.cmaReductionSep σ hr (M × Option ℕ) sep simT (routeAdv σ hr M adv) qH))}[
          x = true] := by
  have hAdv := suf_cma_to_nma σ hr M simT ζ_zk hhvzk β hPredSim hur hsimv adv qS qH hQ
  refine le_trans ?_ (Wallet.Sep.nma_to_hard_relation_bound_sep σ hr (M × Option ℕ) sep κ hκ hss
    (cmaToNmaAdv σ hr (M × Option ℕ) simT (routeAdv σ hr M adv)) qH)
  gcongr <;> exact tsub_le_iff_right.mpr (by simpa [add_assoc] using hAdv)

end assembly

end Wallet.Refine.Suf
