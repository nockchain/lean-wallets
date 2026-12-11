-- Split from Wallet/Tx/VerifyTx.lean: executable definitions only (Mathlib-free; same names and namespace). The Props and theorems stay in Wallet/Tx/VerifyTx.lean, which imports this module.

import Wallet.Tx.Exec.Valid
import Wallet.Cheetah.Schnorr

set_option autoImplicit false

/-! # `verifyTx` = `Valid` + `verifyStrict` on every signature job

`sigJobs c tx` lists, for every spend of `tx`, each `(pk, message limbs, c, s)` that the chain
batch-verifies (`verify-signatures:spend-1` on the `%1` pkh witness map, `verify-signatures:spend-0` on the
legacy signature map; `%0` is included).  The message is the spend's sig-hash (`Wallet.Tx.sigHashSem`),
`c`/`s` are the reference `t8ToScalar` of the two `Belt8`s, `pk` is the reference `SchnorrPubkey` as a `Wallet.Cheetah.Pt`.
A noun that fails to decode contributes no job (then `validB` is already false: `checkSignatures = false`).

`verifyTx` then additionally runs `verifyStrict` (on-curve, `pk ∈ ⟨G⟩`, `R ≠ id`) on every job.  The pk
conclusions of `verifyTx_pk_valid` are therefore CONCLUDED from the checks of `verifyStrict`, not assumed.

## LIMIT / vacuity
Non-vacuity of `verifyTx c tx = true` for the concrete `ed1Params` is EXECUTED only (corpus `#guard`s in
Wallet/Tx/Exec/Witness.lean and the `r4Check` guards in Wallet/Tx/Sound.lean); the generic `verifyWithB` form is
proved non-vacuous at toy parameters by `toy_verify_parts` (Wallet/Tx/VerifyTx.lean:144).  No kernel witness at the
concrete parameters, so the `verifyTx_*` theorems are CONDITIONALLY non-vacuous.  `sigJobs = []` is possible
(`%tim` locks, 0-of-n `%pkh`), then the signature conjuncts are empty (correct semantics). -/

namespace Wallet.Tx
open NockchainTx

/-! ## Converters from the reference types -/

/-- The reference's six-limb field element as `Wallet.Cheetah.F6`. -/
def f6OfBelt (b : NockchainTx.Cheetah.F6) : Wallet.Cheetah.F6 :=
  ⟨b.limb0, b.limb1, b.limb2, b.limb3, b.limb4, b.limb5⟩

/-- The reference's affine point / `SchnorrPubkey` as `Wallet.Cheetah.Pt` (inverse of `Wallet.Bridge.convPt`). -/
def ptOfPubkey (k : NockchainTx.Cheetah.AffinePoint) : Wallet.Cheetah.Pt :=
  ⟨f6OfBelt k.x, f6OfBelt k.y, k.inf⟩

/-! ## Signature jobs -/

/-- A signature job: `(pk, message limbs, chal, sig)`. -/
abbrev Job : Type := Wallet.Cheetah.Pt × List Nat × Nat × Nat

def jobOf (msg : List Nat) (k : NockchainTx.Cheetah.AffinePoint)
    (s : Canonical.V1.SchnorrSignature) : Job :=
  (ptOfPubkey k, msg, Cheetah.t8ToScalar s.chal, Cheetah.t8ToScalar s.sig)

/-- Jobs of one spend: its legacy signature map (`%0`) or its witness pkh map (`%1`), all on the spend's sig-hash. -/
def spendJobs (sp : V1.Spend) : List Job :=
  let msg := (sigHashSem sp).limbs
  match sp.authorization with
  | .legacy sig =>
      match Canonical.V1.legacySignature? sig with
      | none => []
      | some s => (Cheetah.legacyEntries s).map fun e => jobOf msg e.1 e.2
  | .witness w =>
      match Canonical.V1.pkhSignature? w.pkhSignature with
      | none => []
      | some s => (Cheetah.pkhEntries s).map fun e => jobOf msg e.2.pubkey e.2.signature

/-- Every `(pk, msg, c, s)` that `sigJobs` lists for `tx`.  (`c` is unused: the sig-hash does
not depend on the context; the argument is kept for the stated interface.) -/
def sigJobs (_c : TxCtx) (tx : V1.RawTx) : List Job :=
  tx.spends.flatMap spendJobs

def strictJob (j : Job) : Bool :=
  Wallet.Cheetah.Schnorr.verifyStrict j.1 j.2.1 j.2.2.1 j.2.2.2

/-! ## `verifyTx` (generic over the parameters, then instantiated) -/

def verifyWithB (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) : Bool :=
  validWithB P c tx && (sigJobs c tx).all strictJob

def verifyTx (c : TxCtx) (tx : V1.RawTx) : Bool :=
  validB c tx && (sigJobs c tx).all strictJob

/-! ## Consequences of `verifyStrict` on the jobs -/

/-! ## Conservation (chain side, §4.2) -/

/-! ## Vacuity: kernel witness for the generic form (toy parameters) -/

end Wallet.Tx

