/-
  Wallet/Fast/SwitchProofs.lean — fast-switch: the binaries' fast verdict functions equal the proved constants on ALL
  inputs, so every theorem about `verifyBytes` / `verifyTx` / `verifyTxBytes` holds of what the binaries now run.
  No hypotheses (by `VP.verifyStrict_eq`).
-/
import Wallet.Fast.VerifyProofs
import Wallet.Bytes.ExecFast
import Wallet.Tx.Exec.BytesFast
set_option autoImplicit false

namespace Wallet.Fast.SwitchProofs
open NockchainTx

theorem verifyBytesFast_eq (b : ByteArray) :
    Wallet.Bytes.verifyBytesFast b = Wallet.Bytes.verifyBytes b := by
  unfold Wallet.Bytes.verifyBytesFast Wallet.Bytes.verifyBytes
  simp only [VP.verifyStrict_eq]

theorem strictJobFast_eq : Wallet.Tx.strictJobFast = Wallet.Tx.strictJob := by
  funext j
  unfold Wallet.Tx.strictJobFast Wallet.Tx.strictJob
  exact VP.verifyStrict_eq _ _ _ _

theorem verifyTxFast_eq (c : Wallet.Tx.TxCtx) (tx : V1.RawTx) :
    Wallet.Tx.verifyTxFast c tx = Wallet.Tx.verifyTx c tx := by
  unfold Wallet.Tx.verifyTxFast Wallet.Tx.verifyTx
  rw [strictJobFast_eq]

theorem verifyTxBytesFast_eq (b : ByteArray) :
    Wallet.Tx.Bytes.verifyTxBytesFast b = Wallet.Tx.Bytes.verifyTxBytes b := by
  have h : Wallet.Tx.verifyTxFast = Wallet.Tx.verifyTx := funext fun c => funext fun tx => verifyTxFast_eq c tx
  unfold Wallet.Tx.Bytes.verifyTxBytesFast Wallet.Tx.Bytes.verifyTxBytes
  rw [h]
  rcases Wallet.Tx.Bytes.parseTx b with e | ⟨c, tx⟩ <;> rfl

end Wallet.Fast.SwitchProofs

#print axioms Wallet.Fast.SwitchProofs.verifyBytesFast_eq
#print axioms Wallet.Fast.SwitchProofs.strictJobFast_eq
#print axioms Wallet.Fast.SwitchProofs.verifyTxFast_eq
#print axioms Wallet.Fast.SwitchProofs.verifyTxBytesFast_eq

-- re-elaboration marker: forces the `#print axioms` rows to be printed
