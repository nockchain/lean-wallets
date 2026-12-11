import VCVio.CryptoFoundations.SignatureAlg
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
set_option autoImplicit false

/-!
# lazy-RO simulation

An adversary in the random-oracle model against a `ProbComp` scheme lifted into
`OracleComp (unifSpec + hs)` becomes a plain `ProbComp` adversary against the scheme, with exactly
the same advantage (it samples the random oracle lazily itself).
-/

open OracleComp OracleSpec SignatureAlg MeasureTheory

namespace Wallet.PQ.RomLift

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι}
  [∀ t : hs.Domain, SampleableType (hs.Range t)] {M PK SK T : Type}

/-- The adversary-side handler: uniform and signing queries are forwarded, hash queries are
answered by the lazy random oracle on the cache state. -/
noncomputable def roAdvImpl (hs : OracleSpec ι) [∀ t : hs.Domain, SampleableType (hs.Range t)]
    (M T : Type) :
    QueryImpl ((unifSpec + hs) + (M →ₒ T))
      (StateT hs.QueryCache (OracleComp (unifSpec + (M →ₒ T))))
  | .inl (.inl n) =>
      (liftM (query (spec := unifSpec + (M →ₒ T)) (.inl n) :
        OracleComp (unifSpec + (M →ₒ T)) (Fin (n + 1))) :
        StateT hs.QueryCache (OracleComp (unifSpec + (M →ₒ T))) _)
  | .inl (.inr t) =>
      StateT.mk fun c =>
        (liftM ((hs.randomOracle t).run c) :
          OracleComp (unifSpec + (M →ₒ T)) (hs.Range t × hs.QueryCache))
  | .inr m =>
      (liftM (query (spec := unifSpec + (M →ₒ T)) (.inr m) :
        OracleComp (unifSpec + (M →ₒ T)) T) :
        StateT hs.QueryCache (OracleComp (unifSpec + (M →ₒ T))) _)

/-- The lift of a `ProbComp` scheme into the ROM interface. -/
noncomputable abbrev liftRom (hs : OracleSpec ι) : ProbComp →ᵐ OracleComp (unifSpec + hs) :=
  MonadHom.ofLift ProbComp (OracleComp (unifSpec + hs))

/-- The `ProbComp` adversary simulating the lazy random oracle from the empty cache. -/
noncomputable def simRo {S : SignatureAlg ProbComp M PK SK T}
    (A : UnforgeableAdversary (S.map (liftRom hs))) : UnforgeableAdversary S :=
  ⟨fun pk => (simulateQ (roAdvImpl hs M T) (A.main pk)).run' ∅⟩

theorem signingOracle_run_rom (S : SignatureAlg ProbComp M PK SK T) (pk : PK) (sk : SK) (m : M)
    (c : hs.QueryCache) :
    (simulateQ hs.romImpl ((S.map (liftRom hs)).signingOracle pk sk m).run).run c =
      (fun a => (a, c)) <$> (S.signingOracle pk sk m).run := by
  simp [SignatureAlg.signingOracle, QueryImpl.withLogging_apply, simulateQ_romImpl_liftM_run]

theorem run_romImpl_runWithSigningOracle_lift (S : SignatureAlg ProbComp M PK SK T) (pk : PK)
    (sk : SK) {α : Type} (oa : OracleComp ((unifSpec + hs) + (M →ₒ T)) α)
    (c : hs.QueryCache) :
    (simulateQ hs.romImpl ((S.map (liftRom hs)).runWithSigningOracle pk sk oa)).run c =
      (fun z => ((z.1.1, z.2), z.1.2)) <$>
        S.runWithSigningOracle pk sk ((simulateQ (roAdvImpl hs M T) oa).run c) := by
  induction oa using OracleComp.inductionOn generalizing c with
  | pure a => simp [SignatureAlg.runWithSigningOracle]
  | query_bind t k ih =>
    simp only [SignatureAlg.runWithSigningOracle, OracleSpec.passthrough,
      QueryImpl.passthrough_add] at ih
    rcases t with (n | t) | m
    · simp [SignatureAlg.runWithSigningOracle, roAdvImpl, unifFwdImpl, OracleSpec.passthrough]
      exact bind_congr fun a => ih a c
    · simp [SignatureAlg.runWithSigningOracle, OracleSpec.passthrough, roAdvImpl,
        QueryImpl.simulateQ_add_liftM_left, writerT_run_simulateQ_liftTarget]
      exact bind_congr fun a => ih a.1 a.2
    · simp [SignatureAlg.runWithSigningOracle, roAdvImpl, OracleSpec.passthrough,
        signingOracle_run_rom, ih]

theorem runWithSigningOracle_map (S : SignatureAlg ProbComp M PK SK T) (pk : PK) (sk : SK)
    {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + (M →ₒ T)) α) :
    S.runWithSigningOracle pk sk (f <$> oa) =
      (fun z => (f z.1, z.2)) <$> S.runWithSigningOracle pk sk oa := by
  simp [SignatureAlg.runWithSigningOracle]

theorem romLift_experiment_eq (S : SignatureAlg ProbComp M PK SK T)
    (A : UnforgeableAdversary (S.map (liftRom hs))) :
    (simulateQ hs.romImpl (unforgeableExperiment A)).run' ∅ =
      unforgeableExperiment (simRo A) := by
  unfold unforgeableExperiment
  simp [simulateQ_bind, StateT.run'_eq, StateT.run_bind, simulateQ_romImpl_liftM_run,
    run_romImpl_runWithSigningOracle_lift, simRo, runWithSigningOracle_map]

/-- The simulation is exact: the ROM advantage of `A` against the lifted scheme equals the `ProbComp`
advantage of the lazy-RO simulating adversary `simRo A` against the scheme. -/
theorem romLift_adv_eq (S : SignatureAlg ProbComp M PK SK T)
    (A : UnforgeableAdversary (S.map (liftRom hs))) :
    unforgeableAdvantage (ProbCompRuntime.rom hs) A =
      unforgeableAdvantage ProbCompRuntime.probComp (simRo A) := by
  unfold unforgeableAdvantage
  rw [ProbCompRuntime.rom_evalDist, romLift_experiment_eq, ProbCompRuntime.probComp_evalDist]

end Wallet.PQ.RomLift
