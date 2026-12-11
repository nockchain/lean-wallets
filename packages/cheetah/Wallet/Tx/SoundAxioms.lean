import Wallet.Tx.Sound

/-! Axiom footprint of this module group (expected: a subset of propext, Classical.choice, Quot.sound). -/

#print axioms Wallet.Tx.Sound.sigHashSem_agree
#print axioms Wallet.Tx.Sound.sigHashSem_agree_legacy
#print axioms Wallet.Tx.Sound.sigHashSem_eq_chain
#print axioms Wallet.Tx.Sound.spend1?_seedsOK
#print axioms Wallet.Tx.Sound.bounded_of_digest
#print axioms Wallet.Tx.Sound.pkhSignature_keys_nodup
#print axioms Wallet.Tx.Sound.accepted_pkh_check
#print axioms Wallet.Tx.Sound.verifyTx_pkh_authorized
#print axioms Wallet.Tx.Sound.pkh_conclusion_trivial_at_zero
#print axioms Wallet.Tx.Sound.pkh_conclusion_nonempty
#print axioms Wallet.Tx.Sound.toy_pkh_m1

-- re-elaboration marker: forces the `#print axioms` rows to be printed
