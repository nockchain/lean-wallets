import Wallet.Tx.PlanCons

/-! Axiom footprint of nodes `t2-plan-model` / `t2-plan-cons` (expected: a subset of propext, Classical.choice, Quot.sound). -/

#print axioms Wallet.Tx.Plan.allocStep_spec
#print axioms Wallet.Tx.Plan.alloc_fold
#print axioms Wallet.Tx.Plan.allocate_spec
#print axioms Wallet.Tx.Plan.putSpend_fresh
#print axioms Wallet.Tx.Plan.sw_spec
#print axioms Wallet.Tx.Plan.commit_inv
#print axioms Wallet.Tx.Plan.processV1_inv
#print axioms Wallet.Tx.Plan.processV0_inv
#print axioms Wallet.Tx.Plan.runLoops_inv
#print axioms Wallet.Tx.Plan.planTx_conserves
#print axioms Wallet.Tx.Plan.planTx_ref_value
#print axioms Wallet.Tx.Plan.ex_witness
#print axioms Wallet.Tx.Plan.ex_hyps
#print axioms Wallet.Tx.Plan.ex_conserves
#print axioms Wallet.Tx.Plan.plan41_ne
#print axioms Wallet.Tx.Plan.refund41_fails_perNote
#print axioms Wallet.Tx.Plan.refund41_assert
#print axioms Wallet.Tx.Plan.fee9_fails
#print axioms Wallet.Tx.Plan.wrongRecipient_fails
#print axioms Wallet.Tx.Plan.insufficient_none
#print axioms Wallet.Tx.Plan.wrongSigner_none
#print axioms Wallet.Tx.Plan.lowFee_none
#print axioms Wallet.Tx.Plan.lowFee_allowed
#print axioms Wallet.Tx.Plan.dup_seed_example
#print axioms Wallet.Tx.Plan.v0_skip_example
