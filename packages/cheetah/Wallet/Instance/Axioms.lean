import Wallet.Instance.Group
import Wallet.Instance.Limbs
import Wallet.Instance.Euf

/-! Axiom footprint of nodes `zmodModule` + `euf-cheetah` (expected: propext, Classical.choice, Quot.sound). -/

#print axioms Wallet.Instance.fact_prime_n
#print axioms Wallet.Instance.smul_g_bijective
#print axioms Wallet.Instance.ptLimbs_injective
#print axioms Wallet.Instance.ptLimbs_length
#print axioms Wallet.Instance.extLimbs_toExt
#print axioms Wallet.Instance.cheetah_euf_cma
#print axioms Wallet.Instance.cheetah_det_euf_cma
#print axioms Wallet.Instance.cheetah_det_euf_cma_closed
#print axioms Wallet.Instance.n_eq
#print axioms Wallet.Instance.p_eq
#print axioms Wallet.Instance.extCoeffs_injective
#print axioms Wallet.Instance.not_equation_zero_one
