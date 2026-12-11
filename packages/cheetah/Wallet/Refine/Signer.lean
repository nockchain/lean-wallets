import Wallet.Refine.Deployed
import VCVio.CryptoFoundations.SignatureAlg.TranscriptCongr

/-!
# Signer identification for the deployed form (item 1)

`Wallet.Refine.Deployed.deployed` signs by running the model signer and then querying the random
oracle a second time at `(m, R)`. Under the caching random oracle the second query returns the
challenge the model signer already used, so this is the signer that computes
`c = encode (H (m, R))` once and answers `(c, r + c * sk)` (`direct`). Proved here:

* `romImpl_query_query`: two consecutive queries at the same point, from any cache, are one query;
* `sign_run_eq`: the two signers are the same computation in the random-oracle model, from any
  cache;
* `unforgeableAdvantage_direct_eq`: the two schemes have the same EUF-CMA advantage, for every
  adversary (via VCVio's `evalDist_simulateQ_run_unforgeableTranscriptExperiment_congr`).

The statements hold for every decidable-equality instance on the hash domain (the Fiat-Shamir
runtime uses a classical one).
-/

open OracleComp OracleSpec FiatShamir Schnorr SignatureAlg
open scoped ENNReal

namespace Wallet.Refine.Signer

open Wallet.Refine.Deployed

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) (M : Type) [DecidableEq M]

/-- The deployed signer written directly: commit `R = r • g`, `c = encode (H (m, R))`,
`s = r + c * sk`. -/
def direct : SignatureAlg (OracleComp (unifSpec + (M × G →ₒ Dig))) M G F (F × F) where
  keygen := (deployed F G g encode M).keygen
  sign pk sk msg := do
    let ce ← (monadLift ((restrictedSigma F G g encode).commit pk sk) :
      OracleComp (unifSpec + (M × G →ₒ Dig)) (G × F))
    let d ← HasQuery.query (spec := (M × G →ₒ Dig)) (msg, ce.1)
    pure (encode d, ce.2 + encode d * sk)
  verify := (deployed F G g encode M).verify

omit [Fintype F] [DecidableEq F] [DecidableEq G] [DecidableEq M] in
/-- Two consecutive random-oracle queries at one point are one query, from any cache. -/
theorem romImpl_query_query (hdec : DecidableEq (M × G)) {β : Type} (x : M × G)
    (k : Dig → Dig → OracleComp (unifSpec + (M × G →ₒ Dig)) β)
    (s : (M × G →ₒ Dig).QueryCache) :
    (simulateQ (M × G →ₒ Dig).romImpl
        (HasQuery.query (spec := (M × G →ₒ Dig)) x >>= fun ω =>
          HasQuery.query (spec := (M × G →ₒ Dig)) x >>= fun d => k ω d)).run s =
      (simulateQ (M × G →ₒ Dig).romImpl
        (HasQuery.query (spec := (M × G →ₒ Dig)) x >>= fun ω => k ω ω)).run s := by
  have hq : (HasQuery.query (spec := (M × G →ₒ Dig)) x :
      OracleComp (unifSpec + (M × G →ₒ Dig)) Dig) =
      liftM ((unifSpec + (M × G →ₒ Dig)).query (Sum.inr x)) := rfl
  simp only [hq, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, romImpl_apply_inr,
    randomOracle.run_eq]
  cases hs : s x with
  | some u =>
    simp only [pure_bind, randomOracle.run_eq, hs]
  | none =>
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun u => ?_
    simp only [randomOracle.run_eq, QueryCache.cacheQuery_self, pure_bind]

/-- **Signer identification.** In the random-oracle model, from any cache, the deployed signer
(model signer, then a second query) is the direct signer. -/
theorem sign_run_eq (hdec : DecidableEq (M × G)) (pk : G) (sk : F) (msg : M)
    (s : (M × G →ₒ Dig).QueryCache) :
    (simulateQ (M × G →ₒ Dig).romImpl ((deployed F G g encode M).sign pk sk msg)).run s =
      (simulateQ (M × G →ₒ Dig).romImpl ((direct F G g encode M).sign pk sk msg)).run s := by
  simp only [deployed, direct, model, Wallet.Sep.SchnorrSep.scheme, FiatShamir, restrictedSigma,
    SigmaProtocol.restrictChallenges, ChallengeVerifyProtocol.restrictChallenges, sigma,
    bind_assoc, monadLift_pure, pure_bind, simulateQ_bind, StateT.run_bind]
  refine bind_congr fun ce => ?_
  have h := romImpl_query_query G M hdec (msg, ce.1.1)
    (fun ω d => pure (encode d, ce.1.2 + encode ω * sk)) ce.2
  simpa only [simulateQ_bind, StateT.run_bind] using h

/-- The deployed and direct schemes have the same EUF-CMA advantage. -/
theorem unforgeableAdvantage_direct_eq (adv : UnforgeableAdversary (deployed F G g encode M)) :
    unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M)
        (⟨adv.main⟩ : UnforgeableAdversary (direct F G g encode M)) =
      unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) M) adv := by
  let : MeasurableSpace (UnforgeableTranscript M G F (F × F) × (M × G →ₒ Dig).QueryCache) := ⊤
  simp only [unforgeableAdvantage, FiatShamir.runtime, FiatShamir.runtimeWithCache,
    ProbCompRuntime.rom_evalDist, ← map_wins_unforgeableTranscriptExperiment, simulateQ_map,
    StateT.run'_eq, StateT.run_map, Functor.map_map]
  congr 1
  refine EvalDistEq.evalDist_eq (EvalDistEq.map (EvalDistEq.symm (EvalDistEq.of_evalDist_eq ?_)) _)
  refine evalDist_simulateQ_run_unforgeableTranscriptExperiment_congr _ ?_ ?_ ?_ adv _
  · intro s _; rfl
  · intro pk sk msg s _; rw [sign_run_eq F G g encode M _ pk sk msg s]
  · intro pk msg sig s _; rfl

end Wallet.Refine.Signer
