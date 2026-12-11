import Wallet.Cheetah.SchnorrV2
import Wallet.Bridge.SignV2
import Wallet.Instance.EufV2

/-! # `#print axioms` for the v2 nonce: every row must be std3 (`propext`, `Classical.choice`,
`Quot.sound`) or a subset. -/

-- spec (Mathlib-free)
#print axioms Wallet.Cheetah.SchnorrV2.sign_eq_signBody
#print axioms Wallet.Cheetah.SchnorrV2.signV2_of_skOf
#print axioms Wallet.Cheetah.SchnorrV2.v2Input_ne_v2Input
#print axioms Wallet.Cheetah.SchnorrV2.v2Input_ne_v1Input
#print axioms Wallet.Cheetah.SchnorrV2.v2Input_ne_chalInput
#print axioms Wallet.Cheetah.SchnorrV2.v1Input_ne_chalInput
#print axioms Wallet.Cheetah.SchnorrV2.v2Input_injective
-- v2 signatures verify under the unchanged verifier
#print axioms Wallet.Bridge.SignV2.onCurve_of_valid
#print axioms Wallet.Bridge.SignV2.chScalAux_inf
#print axioms Wallet.Bridge.SignV2.signBody_verifies
#print axioms Wallet.Bridge.SignV2.signV2_verifies
#print axioms Wallet.Bridge.SignV2.sign_verifies
-- distribution
#print axioms Wallet.Refine.NonceV2.pairEquiv_val
#print axioms Wallet.Refine.NonceV2.card_upper
#print axioms Wallet.Refine.NonceV2.card_lower
#print axioms Wallet.Refine.NonceV2.nsV2_eq
#print axioms Wallet.Refine.NonceV2.prEvent_nsV2
#print axioms Wallet.Refine.NonceV2.tv_nsV2_le
#print axioms Wallet.Refine.NonceV2.nV2_div_lt
#print axioms Wallet.Refine.NonceV2.tv_nsV2_lt
#print axioms Wallet.Refine.NonceV2.qS_tv_lt
#print axioms Wallet.Refine.NonceV2.low5_ofFn
#print axioms Wallet.Refine.NonceV2.nonceV2_tie
#print axioms Wallet.Refine.NonceV2.nonceLimbsV2_ne_limbs
#print axioms Wallet.Refine.NonceV2.nonceLimbsV2_ne_nonceLimbs
#print axioms Wallet.Refine.NonceV2.nonceLimbsV2_tags_ne
#print axioms Wallet.Refine.NonceV2.nonceLimbsV2_injective
-- the additive hybrid
#print axioms Wallet.Refine.Hybrid.prEvent_le_add_tv
#print axioms Wallet.Refine.Hybrid.tv_bind_le
#print axioms Wallet.Refine.Hybrid.run_tv
#print axioms Wallet.Refine.Hybrid.experiment_tv
#print axioms Wallet.Refine.Hybrid.hybrid_withNonce
#print axioms Wallet.Refine.NonceV2.fresh_v2_le_uniform
-- W0 → W1 for two nonce points, BAD₂, key finder, composition
#print axioms Wallet.Refine.NonceSharedV2.dominated2
#print axioms Wallet.Refine.NonceSharedV2.det_le_fresh_or_bad_v2
#print axioms Wallet.Refine.NonceV2Euf.bad2_le_adv_queried
#print axioms Wallet.Refine.NonceV2Euf.advq2_le_skFinderV2
#print axioms Wallet.Refine.NonceV2Euf.romQueryBound_skFinderV2
#print axioms Wallet.Refine.NonceV2Euf.det_euf_cma_v2
#print axioms Wallet.Refine.NonceV2Euf.qS_mul_tv_lt
-- real curve, vacuity
#print axioms Wallet.Instance.tagV2_ne
#print axioms Wallet.Instance.cheetah_det_euf_cma_v2
#print axioms Wallet.Instance.oneSignAdv_bound
#print axioms Wallet.Instance.oneSignAdv_distinct
#print axioms Wallet.Instance.cheetah_det_euf_cma_v2_inhabited
