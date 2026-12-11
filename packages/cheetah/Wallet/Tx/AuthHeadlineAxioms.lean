import Wallet.Tx.AuthHeadline
import Wallet.Tx.AuthKeygenMix
import Wallet.Tx.AuthMarginal
import Wallet.Tx.AuthVerifyBridge
import Wallet.Tx.LiftRouting
import Wallet.Tx.WireEufDomAdv
import Wallet.Tx.AuthHeadlineNonvac
import Wallet.Tx.AuthCanon
import Wallet.Tx.AuthEncode
import Wallet.Fast.SwitchProofs
import Wallet.Fast.VerifyProofs

/-! # Axiom audit for the executable-scheme transport headline

Axiom rows for the keystone: the multi-key headline for the executable random-oracle
Cheetah scheme `cheetahStdRO` and every lemma on its critical path (per-key exec → model hop,
the raw `AgreeUntilBad` / `DominatedUntilBad` sign-abort hop, the two abort halves, the keygen
mixture, the verify bridge, the domain-restricted wire transport, and the plumbing helpers).
Every row must be `[propext, Classical.choice, Quot.sound]` or a subset.  The identification of real
Tip5 with a random oracle is not a Lean statement and never a Lean hypothesis.  This is a separate
file so that a whole-library build elaborates it and prints every row.
-/

-- headline
#print axioms Wallet.Tx.Auth.multiKey_cheetahStdRO_le
#print axioms Wallet.Tx.Auth.perKey_exec
-- per-key: executable RO scheme → model-term abort signer
#print axioms Wallet.Tx.Auth.exec_le_stdDet
#print axioms Wallet.Tx.Auth.verify_le_wire
#print axioms Wallet.Tx.Auth.rwso_RO_eq_stdDet
#print axioms Wallet.Tx.Auth.signWith_HRO_eq
-- sign-abort hop (hDom)
#print axioms Wallet.Tx.Auth.stdDet_le_detRun
#print axioms Wallet.Tx.Auth.stdDet_le_wire
#print axioms Wallet.Tx.Auth.wire_le_detRun
#print axioms Wallet.Tx.Auth.stdDet_agreeUntilBad_wire
#print axioms Wallet.Tx.Auth.model_chal_run
#print axioms Wallet.Tx.Auth.offabort_output
-- per-key combination (one Pr[BAD]) and abort halves
#print axioms Wallet.Tx.Auth.AbortHop.perKey_of_dom
#print axioms Wallet.Tx.Auth.AbortHop.win_le
#print axioms Wallet.Tx.Auth.AbortHop.abortEvent_le_slack
#print axioms Wallet.Tx.Auth.AbortHop.sum_abortSlack
#print axioms Wallet.Tx.Auth.AbortHop.abortNonce_le
#print axioms Wallet.Tx.Auth.AbortHop.abortChalS_le
#print axioms Wallet.Tx.Auth.prEvent_encode_eq_zero
#print axioms Wallet.Tx.Auth.prEvent_encode_le
-- keygen mixture
#print axioms Wallet.Tx.Auth.keygen_zero_prob
#print axioms Wallet.Tx.Auth.sum_keygen_slack
#print axioms Wallet.Tx.Auth.keygenN_bad_le
-- verify bridge (hash-independent curve part)
#print axioms Wallet.Cheetah.Schnorr.verifyStrictWith_eq_map
#print axioms Wallet.Cheetah.Schnorr.verifyStrictCurve_of_digest
-- wire transport
#print axioms Wallet.Tx.Auth.cheetahWire_le_reduceU
#print axioms SignatureAlg.Wire.unforgeableAdvantage_le_dom
-- plumbing helpers
#print axioms Wallet.Tx.Auth.prEvent_bind_drop_snd
#print axioms Wallet.Tx.LiftRouting.simulateQ_add_left_congrLift_liftM_query_inr
-- (a) non-vacuity: one adversary meeting hforge/hquery/hQ/hD; tx-canonical message domain
#print axioms Wallet.Tx.Auth.headline_nonvacuous
#print axioms Wallet.Tx.Auth.nonvac_hforge
#print axioms Wallet.Tx.Auth.nonvac_hquery
#print axioms Wallet.Tx.Auth.nonvac_hQ
#print axioms Wallet.Tx.Auth.nonvac_hD
#print axioms Wallet.Tx.Auth.canon_of_digest5
#print axioms Wallet.Tx.Auth.canon_toDigest5
#print axioms Wallet.Tx.Auth.msgOf_inj_on_canon
#print axioms Wallet.Tx.Auth.canon_replicate
-- (b) honest public-key / signature encodings (condition P), incl. the coordinate-level pin
#print axioms Wallet.Tx.Auth.toPoint_pkEncode
#print axioms Wallet.Tx.Auth.pkEncode_smul
#print axioms Wallet.Tx.Auth.pkEncode_injective
#print axioms Wallet.Tx.Auth.pkEncode_eq_coords
#print axioms Wallet.Tx.Auth.sigEncode_injective
-- (d) fast-switch equalities, unchanged by this work
#print axioms Wallet.Fast.SwitchProofs.verifyBytesFast_eq
#print axioms Wallet.Fast.SwitchProofs.strictJobFast_eq
#print axioms Wallet.Fast.SwitchProofs.verifyTxFast_eq
#print axioms Wallet.Fast.SwitchProofs.verifyTxBytesFast_eq
#print axioms Wallet.Fast.VP.verifyStrict_eq
