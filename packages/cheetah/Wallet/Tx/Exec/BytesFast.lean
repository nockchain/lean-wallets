/-
  Wallet/Tx/Exec/BytesFast.lean — fast-switch: the `wallet-verify-tx` verdict on the fast layer.  Same
  parser and `validB` as `Wallet.Tx.Bytes.verifyTxBytes`; each signature job is checked with
  `Wallet.Fast.Verify.verifyStrict`.  Mathlib-free.  Equality with the proved constant, for ALL inputs:
  `Wallet.Fast.SwitchProofs.verifyTxBytesFast_eq`.
-/
import Wallet.Tx.Exec.Bytes
import Wallet.Fast.Verify
set_option autoImplicit false

namespace Wallet.Tx
open NockchainTx

def strictJobFast (j : Job) : Bool :=
  Wallet.Fast.Verify.verifyStrict j.1 j.2.1 j.2.2.1 j.2.2.2

def verifyTxFast (c : TxCtx) (tx : V1.RawTx) : Bool :=
  validB c tx && (sigJobs c tx).all strictJobFast

end Wallet.Tx

namespace Wallet.Tx.Bytes
open NockchainTx Wallet.Tx

def verifyTxBytesFast (b : ByteArray) : Except RejectReason Bool :=
  match parseTx b with
  | .error e => .error e
  | .ok (c, tx) => .ok (Wallet.Tx.verifyTxFast c tx)

end Wallet.Tx.Bytes
