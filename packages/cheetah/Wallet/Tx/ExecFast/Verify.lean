/-
  Wallet/Tx/ExecFast/Verify.lean — the `wallet-verify-tx` verdict with the FAST Tip5 in the note / transaction hashing
  (parser decoders' z-set aptness checks, `validB`, sig-hash / tx-id): `verifyTxBytesFast2`.  Same shape as
  `Wallet.Tx.Bytes.verifyTxBytesFast`; every hashing def is the `[HashOps]` copy of `Wallet.Tx.ExecFast.Defs` instantiated at
  `HashOps.fast`.  Equality with the proved constants for ALL inputs: `Wallet.Tx.ExecFast.Proofs.verifyTxBytesFast2_eq`.
  Mathlib-free.
-/
import Wallet.Tx.ExecFast.Defs
import Wallet.Tx.Exec.BytesFast
set_option autoImplicit false

namespace Wallet.Tx
open Wallet.Tx.ExecFast

def verifyTxFast2 (c : TxCtx) (tx : NockchainTx.V1.RawTx) : Bool :=
  @validBF HashOps.fast c tx && (@sigJobsF HashOps.fast c tx).all strictJobFast

end Wallet.Tx

namespace Wallet.Tx.Bytes
open Wallet.Tx Wallet.Tx.ExecFast

def verifyTxBytesFast2 (b : ByteArray) : Except RejectReason Bool :=
  match @parseTxF HashOps.fast b with
  | .error e => .error e
  | .ok (c, tx) => .ok (Wallet.Tx.verifyTxFast2 c tx)

end Wallet.Tx.Bytes
