import Wallet.Tx.ExecFast.Proofs
import Wallet.Fast.Tip5TenProofs

/-! `#print axioms` for the fast-tx-hash (phase 2) rows.  Every row must be a subset of {propext, Classical.choice, Quot.sound}. -/

#print axioms Wallet.Fast.Tip5.hash10_eq
#print axioms Wallet.Tx.ExecFast.Proofs.fast_eq_spec
#print axioms Wallet.Tx.ExecFast.DefsEq.parseTxF_spec
#print axioms Wallet.Tx.ExecFast.DefsEq.validBF_spec
#print axioms Wallet.Tx.ExecFast.DefsEq.sigJobsF_spec
#print axioms Wallet.Tx.ExecFast.Proofs.verifyTxFast2_eq
#print axioms Wallet.Tx.ExecFast.Proofs.verifyTxBytesFast2_eq
#print axioms Wallet.Tx.ExecFast.Proofs.verifyTxBytesFast2_eq_verifyTxBytes
