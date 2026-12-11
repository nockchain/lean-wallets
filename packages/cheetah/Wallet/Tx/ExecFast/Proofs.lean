/-
  Wallet/Tx/ExecFast/Proofs.lean — the fast-hash `wallet-verify-tx` verdict equals the proved constants, no hypotheses.

  * `HashOps.fast = HashOps.spec`: `hashVarlen` by `Fast.Tip5.hashVarlen_eq` + `Tip5Bridge.hashVarlen_eq`; the total `hashTen`
    by cases on `length = 10` (`Fast.Tip5.hash10_eq` + `Tip5Bridge.hashTen_eq`, else the reference by definition).
  * the `[HashOps]` copies at `HashOps.spec` are the reference / the Exec defs by `rfl` (textual copies).
-/
import Wallet.Tx.ExecFast.Verify
import Wallet.Tx.ExecFast.DefsEq
import Wallet.Fast.SwitchProofs
import Wallet.Fast.Tip5TenProofs
import Wallet.Tip5Bridge
set_option autoImplicit false

namespace Wallet.Tx.ExecFast.Proofs
open Wallet.Tx.ExecFast

theorem fast_eq_spec : HashOps.fast = HashOps.spec := by
  have hv : Wallet.Fast.Tip5.hashVarlen = NockchainTx.Tip5.hashVarlen := by
    funext inp
    rw [Wallet.Fast.Tip5.hashVarlen_eq, Wallet.Tip5Bridge.hashVarlen_eq]
  have ht : (fun inp : List Nat => if inp.length = 10 then Wallet.Fast.Tip5.hash10 inp else NockchainTx.Tip5.hashTen inp)
      = NockchainTx.Tip5.hashTen := by
    funext inp
    by_cases h : inp.length = 10
    · simp only [h, ↓reduceIte, Wallet.Fast.Tip5.hash10_eq, Wallet.Tip5Bridge.hashTen_eq inp h]
    · simp only [h, ↓reduceIte]
  unfold HashOps.fast HashOps.spec
  rw [hv, ht]

theorem verifyTxFast2_eq (c : TxCtx) (tx : NockchainTx.V1.RawTx) : verifyTxFast2 c tx = verifyTxFast c tx := by
  unfold verifyTxFast2 verifyTxFast
  rw [fast_eq_spec, DefsEq.validBF_spec, DefsEq.sigJobsF_spec]

theorem verifyTxBytesFast2_eq (b : ByteArray) :
    Wallet.Tx.Bytes.verifyTxBytesFast2 b = Wallet.Tx.Bytes.verifyTxBytesFast b := by
  unfold Wallet.Tx.Bytes.verifyTxBytesFast2 Wallet.Tx.Bytes.verifyTxBytesFast
  rw [fast_eq_spec, DefsEq.parseTxF_spec]
  rcases Wallet.Tx.Bytes.parseTx b with e | ⟨c, tx⟩
  · rfl
  · simp only [verifyTxFast2_eq]

/-- Chained to the proved constant (`verifyTxBytes`). -/
theorem verifyTxBytesFast2_eq_verifyTxBytes (b : ByteArray) :
    Wallet.Tx.Bytes.verifyTxBytesFast2 b = Wallet.Tx.Bytes.verifyTxBytes b :=
  (verifyTxBytesFast2_eq b).trans (Wallet.Fast.SwitchProofs.verifyTxBytesFast_eq b)

end Wallet.Tx.ExecFast.Proofs

#print axioms Wallet.Tx.ExecFast.Proofs.fast_eq_spec
#print axioms Wallet.Tx.ExecFast.Proofs.verifyTxFast2_eq
#print axioms Wallet.Tx.ExecFast.Proofs.verifyTxBytesFast2_eq
#print axioms Wallet.Tx.ExecFast.Proofs.verifyTxBytesFast2_eq_verifyTxBytes
