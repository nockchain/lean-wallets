import Wallet.Tx.Auth
import Wallet.Tx.AuthHybrid
import Wallet.Tx.AuthVacuity

/-! Axiom footprint of this module group (expected: a subset of propext, Classical.choice, Quot.sound). -/

#print axioms Wallet.Tx.Auth.mkRun_selfLog
#print axioms Wallet.Tx.Auth.mkRun_map
#print axioms Wallet.Tx.Auth.multiKeyEUF_one
#print axioms Wallet.Tx.Auth.forgedPkh_forgedAuth
#print axioms Wallet.Tx.Auth.pick_spec
#print axioms Wallet.Tx.Auth.txAdvantage_le_multiKey
#print axioms Wallet.Tx.Auth.tx_auth_of_multiKeyEUF_generic
#print axioms Wallet.Tx.Auth.tx_auth_of_multiKeyEUF
#print axioms Wallet.Tx.Auth.tx_pkh_auth_of_multiKeyEUF
#print axioms Wallet.Tx.Auth.Hybrid.keygenN_insert
#print axioms Wallet.Tx.Auth.Hybrid.mem_proj
#print axioms Wallet.Tx.Auth.Hybrid.run_simulateQ_id
#print axioms Wallet.Tx.Auth.Hybrid.run_hyb
#print axioms Wallet.Tx.Auth.Hybrid.run_liftM_bind
#print axioms Wallet.Tx.Auth.Hybrid.run_single
#print axioms Wallet.Tx.Auth.Hybrid.multiKey_le_sum
#print axioms Wallet.Tx.Auth.Hybrid.multiKeyEUF_of_single
#print axioms Wallet.Tx.Auth.Hybrid.cheetahStd_multiKeyEUF_of_single
#print axioms Wallet.Tx.Auth.generatorCurvePoint_ne_zero
#print axioms Wallet.Tx.Auth.pkValid_gen
#print axioms Wallet.Tx.Auth.exists_pkValid_keys

-- re-elaboration marker: forces the `#print axioms` rows to be printed
