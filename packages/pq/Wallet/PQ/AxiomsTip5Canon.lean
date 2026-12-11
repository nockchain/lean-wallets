import Wallet.PQ.Hash.Tip5Canon
import NockchainTx.Tip5Canon
import NockchainTx.Tip5CanonV1
import NockchainTx.Tip5CanonKat
import Wallet.PQ.Kat.Tip5Canon
set_option autoImplicit false

-- T1 core: NockchainTx/Tip5Canon.lean
#print axioms NockchainTx.Tip5Canon.P
#print axioms NockchainTx.Tip5Canon.P_eq
#print axioms NockchainTx.Tip5Canon.P_pos
#print axioms NockchainTx.Tip5Canon.CDigest
#print axioms NockchainTx.Tip5Canon.toList
#print axioms NockchainTx.Tip5Canon.ofList?
#print axioms NockchainTx.Tip5Canon.ofListMod
#print axioms NockchainTx.Tip5Canon.toList_length
#print axioms NockchainTx.Tip5Canon.getElem_toList
#print axioms NockchainTx.Tip5Canon.toList_lt
#print axioms NockchainTx.Tip5Canon.ofList?_toList
#print axioms NockchainTx.Tip5Canon.toList_of_ofList?
#print axioms NockchainTx.Tip5Canon.ofList?_isSome_iff
#print axioms NockchainTx.Tip5Canon.toList_injective
#print axioms NockchainTx.Tip5Canon.ofList?_map_take
#print axioms NockchainTx.Tip5Canon.ofListMod_eq
#print axioms NockchainTx.Tip5Canon.instDecidableEqCDigest
#print axioms NockchainTx.Tip5Canon.instBEqCDigest
#print axioms NockchainTx.Tip5Canon.instReprCDigest
-- T1 bridge: NockchainTx/Tip5CanonV1.lean
#print axioms NockchainTx.Tip5Canon.prime_eq_P
#print axioms NockchainTx.Tip5Canon.toV1
#print axioms NockchainTx.Tip5Canon.digestOfLimbs_limbs
#print axioms NockchainTx.Tip5Canon.digestOfLimbs_limbs'
#print axioms NockchainTx.Tip5Canon.toV1_limbs
#print axioms NockchainTx.Tip5Canon.ofV1?
#print axioms NockchainTx.Tip5Canon.ofV1?_isSome_iff
#print axioms NockchainTx.Tip5Canon.ofV1?_toV1
#print axioms NockchainTx.Tip5Canon.toV1_ofV1?
#print axioms NockchainTx.Tip5Canon.toV1_injective
#print axioms NockchainTx.Tip5Canon.listAt_lt
#print axioms NockchainTx.Tip5Canon.digestOfLimbs_based
#print axioms NockchainTx.Tip5Canon.demont_lt
#print axioms NockchainTx.Tip5Canon.map_demont_lt
#print axioms NockchainTx.Tip5Canon.hashVarlen_based
#print axioms NockchainTx.Tip5Canon.hashTen_based
#print axioms NockchainTx.Tip5Canon.hashVarlen?_canon
#print axioms NockchainTx.Tip5Canon.hashTenDigest_canon
-- T2: Wallet/PQ/Hash/Tip5Canon.lean
#print axioms Wallet.PQ.Tip5Canon.P_bridge
#print axioms Wallet.PQ.Tip5Canon.instNeZeroP
#print axioms Wallet.PQ.Tip5Canon.instFintypeCDigest
#print axioms Wallet.PQ.Tip5Canon.instSampleableCDigest
#print axioms Wallet.PQ.Tip5Canon.card_cdigest
#print axioms Wallet.PQ.Tip5Canon.be8_length
#print axioms Wallet.PQ.Tip5Canon.toNat_toUInt8
#print axioms Wallet.PQ.Tip5Canon.be8_injective
#print axioms Wallet.PQ.Tip5Canon.digestBytes_injective
#print axioms Wallet.PQ.Tip5Canon.lt_two64_of_lt_P
#print axioms Wallet.PQ.Tip5Canon.toDig
#print axioms Wallet.PQ.Tip5Canon.toDig_toList
#print axioms Wallet.PQ.Tip5Canon.toDig_injective
#print axioms Wallet.PQ.Tip5Canon.beVal_eight
#print axioms Wallet.PQ.Tip5Canon.chunks8
#print axioms Wallet.PQ.Tip5Canon.beVal_be8
#print axioms Wallet.PQ.Tip5Canon.chunks8_append_be8
#print axioms Wallet.PQ.Tip5Canon.chunks8_digestBytes
#print axioms Wallet.PQ.Tip5Canon.be8_beVal
#print axioms Wallet.PQ.Tip5Canon.digestBytes_chunks8
#print axioms Wallet.PQ.Tip5Canon.ofDig?
#print axioms Wallet.PQ.Tip5Canon.ofDig?_toDig
#print axioms Wallet.PQ.Tip5Canon.toDig_of_ofDig?
#print axioms Wallet.PQ.Tip5Canon.montRed_lt
#print axioms Wallet.PQ.Tip5Canon.digestOf_canon
#print axioms Wallet.PQ.Tip5Canon.hashVarlen_canon
#print axioms Wallet.PQ.Tip5Canon.tip5S
#print axioms Wallet.PQ.Tip5Canon.toList_tip5S
#print axioms Wallet.PQ.Tip5Canon.tip5_hd_eq
#print axioms Wallet.PQ.Tip5Canon.canonical
#print axioms Wallet.PQ.Tip5Canon.range_toDig
#print axioms Wallet.PQ.Tip5Canon.tip5_hd_canonical
