import Wallet.PQ.Sec.ReduceMsg
import Wallet.PQ.Sec.Kinds
import Wallet.PQ.Sec.ReduceChain
import Wallet.PQ.Sec.ReduceGen
import Wallet.PQ.Sec.ReducePkLeaf
import Wallet.PQ.Sec.ReduceNode
import Wallet.PQ.Sec.Residual
set_option autoImplicit false

#print axioms Wallet.PQ.msg_sim
#print axioms Wallet.PQ.msg_exp_eq
#print axioms Wallet.PQ.msgCollPr_le
#print axioms Wallet.PQ.ots_w_le
#print axioms Wallet.PQ.win_q_lt
#print axioms Wallet.PQ.fwCands_chainTcr_q
#print axioms Wallet.PQ.fwCands_pkTcr_q
#print axioms Wallet.PQ.fwCands_leafTcr_q
#print axioms Wallet.PQ.euf_le_kinds_win
#print axioms Wallet.PQ.walkChain_run
#print axioms Wallet.PQ.allProg_run
#print axioms Wallet.PQ.choose_run
#print axioms Wallet.PQ.chain_exp_eq
#print axioms Wallet.PQ.chainTcrWinPr_le
#print axioms Wallet.PQ.qLoop_run
#print axioms Wallet.PQ.gen_exp_eq
#print axioms Wallet.PQ.pk_exp_eq
#print axioms Wallet.PQ.pkTcrWinPr_le
#print axioms Wallet.PQ.leaf_exp_eq
#print axioms Wallet.PQ.leafTcrWinPr_le
#print axioms Wallet.PQ.lvlStep_run
#print axioms Wallet.PQ.climb_run
#print axioms Wallet.PQ.nodeProg_run
#print axioms Wallet.PQ.node_exp_eq
#print axioms Wallet.PQ.nodeTcrWinPr_le
#print axioms Wallet.PQ.msgWinPr_le_msgCollPr
#print axioms Wallet.PQ.lms_euf_cma_residual_of_node
#print axioms Wallet.PQ.lms_euf_cma_residual
