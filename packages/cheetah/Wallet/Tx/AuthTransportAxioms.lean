import Wallet.Tx.AuthTransport
import Wallet.Cheetah.Tip5Hash
import Wallet.Tx.WireEuf
import Wallet.Tx.AuthCanon
import Wallet.Tx.WireEufDom
import Wallet.Tx.WireEufDomAdv
import Wallet.Tx.AuthWire
import Wallet.Tx.AuthAbort
import Wallet.Tx.AuthCurveBridge

/-! # Axiom audit for the transport (faithfulness, ties, and the headline).

Every row below must be `[propext, Classical.choice, Quot.sound]` (std3).  These make the whole
transport result citable in one whole-library build: the Tip5 faithfulness lemmas, the
parametric-hash `Id` ties and the `cheetahStd` tie, the random-oracle hybrid sum bound (part 1), and
the headline per-key / multi-key bound for the executable random-oracle scheme (part 2).
-/

-- Tip5 faithfulness
#print axioms Wallet.Tip5.hashVarlen_mod_P
#print axioms Wallet.Tip5.digestOf_lt
#print axioms Wallet.Tip5.hashVarlen_lt
#print axioms Wallet.Cheetah.p_eq_tip5P

-- Parametric-hash signer: the `Id` ties and the `cheetahStd` tie
#print axioms Wallet.Cheetah.Schnorr.signWith_Id
#print axioms Wallet.Cheetah.Schnorr.verifyWith_Id
#print axioms Wallet.Cheetah.Schnorr.verifyStrictWith_Id
#print axioms Wallet.Tx.Auth.cheetahStd_eq_cheetahStdH

-- Transport part 1: the random-oracle hybrid sum bound for the executable scheme
#print axioms Wallet.Tx.Auth.multiKey_le_sum_cheetahStdRO

-- Generic EUF-CMA analogue of the canonical wire transport (keystone for part 2)
#print axioms SignatureAlg.Wire.fresh_msg
#print axioms SignatureAlg.Wire.unforgeableExperiment_reduce
#print axioms SignatureAlg.Wire.prEvent_unforgeableExperiment_le
#print axioms SignatureAlg.Wire.unforgeableAdvantage_le

-- Condition P: honest pkEnc (pinned to the real representation, not a DLog oracle) + injective sigEnc
#print axioms Wallet.Tx.Auth.toPoint_pkEncode
#print axioms Wallet.Tx.Auth.pkEncode_smul
#print axioms Wallet.Tx.Auth.pkEncode_injective
#print axioms Wallet.Tx.Auth.sigEncode_injective

-- Condition 5: canonical message domain + tx-canonical lemma + domain injectivity of the message map
#print axioms Wallet.Tx.Auth.canon_of_digest5
#print axioms Wallet.Tx.Auth.canon_toDigest5
#print axioms Wallet.Tx.Auth.msgOf_inj_on_canon

-- Condition 2: pkEncode is the explicit coordinate encoding (audit-honest, point-level)
#print axioms Wallet.Tx.Auth.pkEncode_eq_coords

-- Crux sub-lemma: domain-restricted freshness (msgOf is not globally injective)
#print axioms SignatureAlg.Wire.fresh_msg_dom

-- Crux step (B): the domain-restricted EUF-CMA wire advantage bound and its supports
#print axioms SignatureAlg.Wire.fst_mem_support_runWithSigningOracle
#print axioms SignatureAlg.Wire.holds_log_canon_run
#print axioms SignatureAlg.Wire.prEvent_unforgeableExperiment_le_dom
#print axioms SignatureAlg.Wire.unforgeableAdvantage_le_dom

-- Headline frame: the wire presentation of `deployedDet` and the (B) bound at the real parameters
#print axioms Wallet.Tx.Auth.cheetahWire_le_reduceU

-- Step (A1) exact-constant core: the sign-abort slack `abortBound` and its exact digest-fibre probs
#print axioms Wallet.Tx.Auth.prEvent_encode_eq_zero
#print axioms Wallet.Tx.Auth.prEvent_encode_le
#print axioms Wallet.Tx.Auth.abortBound_succ

-- Shared point-limb bridge (sign-equality + verify bridge): reindexIn (xy P) = pointLimbs (toPoint P)
#print axioms Wallet.Tx.Auth.reindexIn_xy
#print axioms Wallet.Tx.Auth.reindexIn_nonceInput
#print axioms Wallet.Tx.Auth.toPoint_chScal_encode
#print axioms Wallet.Tx.Auth.reindexIn_canon
