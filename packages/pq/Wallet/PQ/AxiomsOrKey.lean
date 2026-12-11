import Wallet.PQ.OrKey
import Wallet.PQ.RomRt
set_option autoImplicit false

/-! axiom rows. -/

#print axioms Wallet.PQ.OrKey.orAlgK
#print axioms Wallet.PQ.OrKey.orAlgK_keygen
#print axioms Wallet.PQ.OrKey.orAlgK_verify_inl
#print axioms Wallet.PQ.OrKey.orAlgK_verify_inr
#print axioms Wallet.PQ.OrKey.keyedUnforgeableExperiment
#print axioms Wallet.PQ.OrKey.keyedAdvantage
#print axioms Wallet.PQ.OrKey.keyedUnforgeableExperiment_id
#print axioms Wallet.PQ.OrKey.keyedAdvantage_id
#print axioms Wallet.PQ.OrKey.keyedAdvantage_le_unforgeableAdvantage
#print axioms Wallet.PQ.OrKey.leftImplK
#print axioms Wallet.PQ.OrKey.rightImplK
#print axioms Wallet.PQ.OrKey.run_leftImplK
#print axioms Wallet.PQ.OrKey.run_rightImplK
#print axioms Wallet.PQ.OrKey.leftK
#print axioms Wallet.PQ.OrKey.rightK
#print axioms Wallet.PQ.OrKey.jointTailK
#print axioms Wallet.PQ.OrKey.jointK
#print axioms Wallet.PQ.OrKey.jointKR
#print axioms Wallet.PQ.OrKey.freshK
#print axioms Wallet.PQ.OrKey.freshL
#print axioms Wallet.PQ.OrKey.freshR
#print axioms Wallet.PQ.OrKey.tailOrK
#print axioms Wallet.PQ.OrKey.tailLK
#print axioms Wallet.PQ.OrKey.tailRK
#print axioms Wallet.PQ.OrKey.keyed_exp_eq
#print axioms Wallet.PQ.OrKey.leftK_tail
#print axioms Wallet.PQ.OrKey.rightK_tail
#print axioms Wallet.PQ.OrKey.leftK_exp
#print axioms Wallet.PQ.OrKey.rightK_exp
#print axioms Wallet.PQ.OrKey.freshK_imp_freshL
#print axioms Wallet.PQ.OrKey.freshK_imp_freshR
#print axioms Wallet.PQ.RomRt.run'_bind
#print axioms Wallet.PQ.RomRt.run'_bind_le_add
#print axioms Wallet.PQ.RomRt.tail_mono
#print axioms Wallet.PQ.RomRt.KeygenSwap
#print axioms Wallet.PQ.RomRt.keygenSwap_rom
#print axioms Wallet.PQ.RomRt.orK_euf_cma_rom
