-- Split from Wallet/Tx/Witness.lean: executable definitions only (Mathlib-free; same names and namespace). The Props and theorems stay in Wallet/Tx/Witness.lean, which imports this module.

import Wallet.Tx.Exec.VerifyTx
import Nock.Jam

set_option autoImplicit false

/-! # Corpus transactions satisfy `Valid` / `verifyTx`

`decodeCase` cues a corpus jam `[raw-tx notes height]`, decodes with the reference canonical decoders and projects
with `Canonical.V1.rawTxToSemantic?`; the context is `ed1Ctx height notes`.  The `#guard`s are EXECUTED
(interpreter), not kernel-checked. -/

namespace Wallet.Tx.Witness
open NockchainTx Wallet.Tx

/-- Hoon `(list nnote)`: `~` or `[i t]`. -/
def noteList? : Nock.Noun → Option (List Canonical.V1.VersionedNote)
  | .atom 0 => some []
  | .cell h t => do
      let n ← Canonical.V1.versionedNote? h
      let r ← noteList? t
      pure (n :: r)
  | _ => none

/-- Total decoder of a corpus jam. -/
def decodeCase (bytes : List Nat) : Option (TxCtx × V1.RawTx) :=
  match Nock.Jam.cueBytes bytes with
  | .error _ => none
  | .ok (.cell raw (.cell notes (.atom height))) => do
      let r ← Canonical.V1.rawTx? raw
      let ns ← noteList? notes
      let tx ← Canonical.V1.rawTxToSemantic? r
      pure (ed1Ctx height ns, tx)
  | .ok _ => none

def run (f : TxCtx → V1.RawTx → Bool) (bytes : List Nat) : Bool :=
  match decodeCase bytes with
  | some (c, tx) => f c tx
  | none => false

/-- decoded, hashesDefined, refValid, ed1Extra, validB, verifyTx, sigJobs nonempty -/
def checks (b : List Nat) : List Bool :=
  [ (decodeCase b).isSome,
    run hashesDefinedB b,
    run (fun c tx => refValidB (ed1Params c) c tx) b,
    run (fun c tx => ed1ExtraB (ed1Params c) c tx) b,
    run validB b,
    run verifyTx b,
    run (fun c tx => !(sigJobs c tx).isEmpty) b ]

end Wallet.Tx.Witness


namespace Wallet.Tx.Witness

/-- The verdict function of the byte-level verifier, by definition: `none` = undecodable input (reject),
`some b` = the verdict of `Wallet.Tx.verifyTx` on the decoded `(ctx, tx)`. -/
def verifyCase (bytes : List Nat) : Option Bool :=
  (decodeCase bytes).map fun (c, tx) => Wallet.Tx.verifyTx c tx

end Wallet.Tx.Witness
