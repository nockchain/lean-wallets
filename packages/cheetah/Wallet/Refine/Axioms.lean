import Wallet.Refine.TruncFibre
import Wallet.Refine.KeyPrefix
import Wallet.Refine.Deployed
import Wallet.Refine.Signer
import Wallet.Refine.Keygen
import Wallet.Refine.Full
import Wallet.Refine.KeyPrefixGame
import Wallet.Refine.Nonce
import Wallet.Refine.MaxRatio
import Wallet.Refine.NonceShared
import Wallet.Refine.DetEuf
import Wallet.Refine.NonceBad
import Wallet.Refine.SkFinder

/-! Axiom footprint of this module group (expected: propext, Classical.choice, Quot.sound). -/

#print axioms Wallet.Refine.p4_lt_three_n
#print axioms Wallet.Refine.two_n_lt_p4
#print axioms Wallet.Refine.card_fibre_le
#print axioms Wallet.Refine.card_dig
#print axioms Wallet.Refine.kappa_div_card
#print axioms Wallet.Refine.KeyPrefix.run'_simulateQ_route
#print axioms Wallet.Refine.KeyPrefix.rom_evalDist_route
#print axioms Wallet.Refine.Deployed.run_signImpl
#print axioms Wallet.Refine.Deployed.unforgeableAdvantage_le
#print axioms Wallet.Refine.Deployed.signHashQueryBound_reduce
#print axioms Wallet.Refine.Deployed.deployed_euf_cma
#print axioms Wallet.Refine.Signer.romImpl_query_query
#print axioms Wallet.Refine.Signer.sign_run_eq
#print axioms Wallet.Refine.Signer.unforgeableAdvantage_direct_eq
#print axioms Wallet.Refine.Keygen.sum_nonzero_le
#print axioms Wallet.Refine.Keygen.unforgeableAdvantage_withNonzeroKey_le
#print axioms Wallet.Refine.Full.deployed_euf_cma_full
#print axioms Wallet.Refine.Full.card_fibre_le_zmod
#print axioms Wallet.Refine.Full.deployed_euf_cma_full_trunc
#print axioms Wallet.Refine.KeyPrefixGame.mem_prefixLog_iff
#print axioms Wallet.Refine.KeyPrefixGame.run_prefixImpl
#print axioms Wallet.Refine.KeyPrefixGame.unforgeableExperiment_prefixAdv
#print axioms Wallet.Refine.KeyPrefixGame.romQueryBound_prefixAdv
#print axioms Wallet.Refine.KeyPrefixGame.unforgeableAdvantage_rom_eq
#print axioms Wallet.Refine.KeyPrefixGame.limbs_injective
#print axioms Wallet.Refine.KeyPrefixGame.not_clash
#print axioms Wallet.Refine.KeyPrefixGame.romQueryBound_wrap
#print axioms Wallet.Refine.KeyPrefixGame.advantage_limb_le
#print axioms Wallet.Refine.KeyPrefixGame.deployed_euf_cma_keyprefixed
#print axioms Wallet.Refine.KeyPrefixGame.deployed_euf_cma_keyprefixed_trunc
#print axioms Wallet.Refine.Nonce.nonceLimbs_length
#print axioms Wallet.Refine.Nonce.nonceLimbs_ne_limbs
#print axioms Wallet.Refine.Nonce.nonceLimbs_injective
#print axioms Wallet.Refine.Nonce.rho_eq
#print axioms Wallet.Refine.Nonce.fibre_div_card_le
#print axioms Wallet.Refine.Nonce.rho_bounds
#print axioms Wallet.Refine.MaxRatio.Dom.bind
#print axioms Wallet.Refine.MaxRatio.Dom.map_uniform
#print axioms Wallet.Refine.MaxRatio.run_dom
#print axioms Wallet.Refine.MaxRatio.experiment_dom
#print axioms Wallet.Refine.MaxRatio.sign_deployedLimb
#print axioms Wallet.Refine.MaxRatio.max_ratio
#print axioms Wallet.Refine.MaxRatio.one_le_rho
#print axioms Wallet.Refine.MaxRatio.dom_trunc
#print axioms Wallet.Refine.MaxRatio.max_ratio_trunc
#print axioms Wallet.Refine.NonceShared.run_simulateQ_fuse
#print axioms Wallet.Refine.NonceShared.experiment_eq
#print axioms Wallet.Refine.NonceShared.H1m_proj
#print axioms Wallet.Refine.NonceShared.enc_run_merge
#print axioms Wallet.Refine.NonceShared.dominated
#print axioms Wallet.Refine.NonceShared.run_H0_le
#print axioms Wallet.Refine.NonceShared.det_le_fresh_or_bad
#print axioms Wallet.Refine.DetEuf.deployed_det_euf_cma
#print axioms Wallet.Refine.NonceBad.enc_run_keeps
#print axioms Wallet.Refine.NonceBad.logged_inv
#print axioms Wallet.Refine.NonceBad.bad_le_adv_queried
#print axioms Wallet.Refine.NonceBad.bad_W1_le
#print axioms Wallet.Refine.NonceBad.deployed_det_euf_cma_advq
#print axioms Wallet.Refine.SkFinder.run_simulateQ_logImpl
#print axioms Wallet.Refine.SkFinder.forge_verifies
#print axioms Wallet.Refine.SkFinder.advq_le_key
#print axioms Wallet.Refine.SkFinder.advq_le_skFinder
#print axioms Wallet.Refine.SkFinder.romQueryBound_skFinder
#print axioms Wallet.Refine.SkFinder.deployed_det_euf_cma_closed
