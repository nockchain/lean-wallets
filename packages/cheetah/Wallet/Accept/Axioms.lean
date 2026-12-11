import Wallet

/-! # Axiom footprint of the headline theorems, in one fresh module

This module prints the axiom rows of the headline theorems and, in addition, those of
`Wallet/Keys/Axioms.lean` and `Wallet/Followup2/Axioms.lean` (Lake does not replay the messages of
modules it reuses), so that one elaboration of this module shows all of them (expected: a subset of
propext, Classical.choice, Quot.sound). It contains no statements.
-/

-- the EUF-CMA bound EUF-CMA → DLog (ROM, forking), deployed instance
#print axioms Wallet.Sep.euf_cma_bound_sep
#print axioms Wallet.Sep.SchnorrSep.schnorr_trunc_euf_cma
#print axioms Wallet.Instance.cheetah_euf_cma
#print axioms Wallet.Instance.cheetah_det_euf_cma_closed
#print axioms Wallet.Instance.cheetah_det_euf_cma_closed_deployed
#print axioms Wallet.Refine.KeyPrefixGame.deployed_euf_cma_keyprefixed_trunc
-- nonce reduction
#print axioms Wallet.Instance.cheetah_det_every_event
#print axioms Wallet.Followup.det_every_event
-- verify soundness, curve parameters, torsion
#print axioms Wallet.Bridge.verifyStrict_sound_G
#print axioms Wallet.Torsion.nTorsion_iff
#print axioms Wallet.Torsion.verifyStrict_sound_G''
#print axioms Wallet.Params.p_prime
#print axioms Wallet.Params.embedding_degree_large
#print axioms NockchainTx.Cheetah.groupOrder_prime
-- canonicity / binding
#print axioms Wallet.Canon.verifyStrict_sound_G'
#print axioms Wallet.Bytes.parseRequest_inj
#print axioms Wallet.SigHash.extract_sound
#print axioms Wallet.SigHash.Game.spend_binding'
-- sign tie (Wallet/Followup2/Axioms.lean)
#print axioms Wallet.Followup2.ofScalar_limbs
#print axioms Wallet.Followup2.rep32_ofScalar
#print axioms Wallet.Followup2.skOf_ofScalar
#print axioms Wallet.Followup2.nonce_preimage_tie
#print axioms Wallet.Followup2.nonce_preimage_tie_bridge
#print axioms Wallet.Followup2.sign_preimage
#print axioms Wallet.Followup2.chScal_ne_inf
#print axioms Wallet.Followup2.nonce_preimage_tie_bridge'
-- key derivation slip10/bip39 (Wallet/Keys/Axioms.lean)
#print axioms Wallet.Keys.bip39_iff
#print axioms Wallet.Keys.bip39_roundtrip
#print axioms Wallet.Keys.bip39_accept_sound
#print axioms Wallet.Keys.derivePath_det
#print axioms Wallet.Keys.fromSeed_det
#print axioms Wallet.Keys.toSeed_det
#print axioms Wallet.Keys.derivePath_append
#print axioms Wallet.Keys.fromSeed_prv_lt
#print axioms Wallet.Keys.derivePrivate_valid
#print axioms Wallet.Keys.derivePublic_valid
#print axioms Wallet.Keys.derive_valid
#print axioms Wallet.Keys.derivePath_valid
