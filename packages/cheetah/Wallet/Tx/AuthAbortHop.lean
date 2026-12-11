import Wallet.Tx.AuthWire
import Wallet.Tx.AuthAbort
import Wallet.Refine.MaxRatio
import Wallet.Refine.NonceShared

/-! # Shared interface for the sign-abort hop (step A — defs only)

The model-side sign-abort hop (`cheetahStdDet` vs the non-aborting `deployedDet`) is charged in the
fresh-nonce world W1, where the per-query abort probability is the exact `9/p⁴`.  The accounting
splits by **which randomness controls the event**, into two independent halves over the **same** W1
run `freshRun`:

* `abortNonce` (nonce `= 0`, read off an entry as `s = c·sk` since `s = nonce + c·sk` in W1) —
  bounded `≤ qS · 3/p⁴` by the per-step Hazard lemma (`prEvent_simulateQ_run_le_sum_of_isQueryBoundP`),
  because the nonce is a fresh uniform digest (`$ᵗ Dig`) drawn inside each signing step, so its
  `= 0` probability is state-independent;
* `abortChalS` (challenge `= 0` **or** `s = 0`) — bounded `≤ qS · 6/p⁴` by a marginal
  random-oracle-union argument (`prEvent_freshBadQuery_le` / `prEvent_tableQueryLog_bad_le`), because
  **both** events are conditions on the challenge digest `c = encode(RO cell)` — `c = 0` directly, and
  `s = 0 ⟺ c = -r·sk⁻¹` (for `sk ≠ 0`) — whose per-step probability is not state-independent (the
  cell may be cached) but whose marginal is `3/p⁴` per target, i.e. `6/p⁴` for the two targets
  `{0, -r·sk⁻¹}` per challenge cell.

Their union is `abortEvent`, and `qS · 3/p⁴ + qS · 6/p⁴ = abortBound qS = qS · 9/p⁴` exactly (no
rider).  This file pins the shared definitions both halves build against; each half is proved
separately and then combined.  The sub-events are read off a W1 transcript entry `⟨m, (c, s)⟩` with
`c = e.2.1`, `s = e.2.2`, the key `sk = z.1.sk`.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Instance Wallet.Refine
open Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared Wallet.Refine.MaxRatio

namespace Wallet.Tx.Auth.AbortHop

variable [SampleableType Wallet.Refine.Dig]

/-- A W1 unforgeability transcript at the deployed Cheetah parameters. -/
abbrev Transcript :=
  UnforgeableTranscript (Msg (Fin p)) Wallet.Instance.G (ZMod Wallet.Cheetah.Curve.n)
    (ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n)

/-- The shared random-oracle cache of the W1 run (limb lists to Tip5 digests). -/
abbrev Cache := (List (Fin p) →ₒ Wallet.Refine.Dig).QueryCache

/-- The reindexed adversary program (as fed to the W1 experiment). -/
abbrev AdvMain :=
  Wallet.Instance.G → OracleComp ((unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) +
    (Msg (Fin p) →ₒ (ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n)))
    (Msg (Fin p) × (ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n))

/-- **The W1 (fresh-nonce) experiment run** at the deployed Cheetah parameters: the deployed scheme
with a fresh uniform nonce digest per signing query, simulated over the shared random oracle from the
empty cache.  Both abort halves are events of this run. -/
noncomputable def freshRun (main : AdvMain) : ProbComp (Transcript × Cache) :=
  (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
    (unforgeableTranscriptExperiment
      (sigAlg := freshNonce (ZMod Wallet.Cheetah.Curve.n) Wallet.Instance.G Wallet.Instance.g
        Wallet.Refine.encode Wallet.Instance.ptLimbs) ⟨main⟩)).run ∅

/-- **Challenge/`s`-abort sub-event** (`chal = 0 ∨ s = 0`): some signing-log entry `⟨m, (c, s)⟩` has
`c = 0` or `s = 0`.  Both are conditions on the challenge digest (`c = 0` directly, `s = 0 ⟺
c = -r·sk⁻¹`), so both are bounded by `qS · 6/p⁴` via the marginal random-oracle-union argument
(step C). -/
def abortChalS (z : Transcript × Cache) : Prop := ∃ e ∈ z.1.log, e.2.1 = 0 ∨ e.2.2 = 0

/-- **Nonce-abort sub-event** (`nonce = 0`): some signing-log entry `⟨m, (c, s)⟩` has `s = c · sk`,
which is exactly `nonce = 0` since `s = nonce + c·sk` in W1.  The nonce is a fresh uniform digest, so
this is bounded by `qS · 3/p⁴` via the per-step Hazard lemma (step B). -/
def abortNonce (z : Transcript × Cache) : Prop :=
  ∃ e ∈ z.1.log, e.2.2 = e.2.1 * z.1.sk

/-- **The full W1 per-query abort event**, the union of the two halves; its probability is bounded
by `abortBound qS = qS · 9/p⁴` (step B `⊔` step C). -/
def abortEvent (z : Transcript × Cache) : Prop := abortNonce z ∨ abortChalS z

end Wallet.Tx.Auth.AbortHop
