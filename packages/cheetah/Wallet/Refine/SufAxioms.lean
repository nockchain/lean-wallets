import Wallet.Refine.Suf

/-! # `#print axioms` for node SUF-CMA: every row must be std3 (`propext`, `Classical.choice`,
`Quot.sound`) or a subset. -/

-- generic Fiat-Shamir SUF-CMA (SufCore)
#print axioms Wallet.Refine.Suf.sufAdvantage_eq
#print axioms Wallet.Refine.Suf.sufAdv_H3_bound
#print axioms Wallet.Refine.Suf.cmaSim_sufAdv_le
#print axioms Wallet.Refine.Suf.routeAdv_signHashQueryBound
#print axioms Wallet.Refine.Suf.suf_cma_to_nma
#print axioms Wallet.Refine.Suf.suf_cma_bound_sep
-- Schnorr with the non-injective challenge encoding (Suf)
#print axioms Wallet.Refine.Suf.SchnorrSuf.restrictedSim_verifies
#print axioms Wallet.Refine.Suf.SchnorrSuf.schnorr_trunc_suf_cma
