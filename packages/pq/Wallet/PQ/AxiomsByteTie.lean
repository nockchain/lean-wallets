/-
  Wallet.PQ.AxiomsByteTie — `#print axioms` rows for the byte-tie files.
  One row per theorem of the eight imported byte-tie and wire files.
-/
import Wallet.PQ.LmsShape
import Wallet.PQ.Wire
import Wallet.PQ.ABI.ByteTie
import Wallet.PQ.ABI.ByteTieWitness
import Wallet.PQ.ByteTieBipS2
import Wallet.PQ.WireN24
import Wallet.PQ.WireTip5
import Wallet.PQ.ABI.SlhByteTie

-- Wallet/PQ/LmsShape.lean
#print axioms Wallet.PQ.LmsParams.verify_shape
#print axioms Wallet.PQ.LmsParams.verify_typecode_ne
#print axioms Wallet.PQ.lmotsSha256N32OfTypecode_rfc
#print axioms Wallet.PQ.lmsSha256M32OfTypecodes_rfc

-- Wallet/PQ/Wire.lean
#print axioms Wallet.PQ.Wire.toNat_toUInt8
#print axioms Wallet.PQ.Wire.fromBE_four
#print axioms Wallet.PQ.Wire.readU32_u32str
#print axioms Wallet.PQ.Wire.readU32_canonical
#print axioms Wallet.PQ.Wire.takeBytes_append
#print axioms Wallet.PQ.Wire.takeBytes_canonical
#print axioms Wallet.PQ.Wire.listToDig_toList
#print axioms Wallet.PQ.Wire.listToDig_some
#print axioms Wallet.PQ.Wire.readNDig_roundtrip
#print axioms Wallet.PQ.Wire.readNDig_canonical
#print axioms Wallet.PQ.Wire.decodePub_encodePub
#print axioms Wallet.PQ.Wire.encodePub_of_decodePub
#print axioms Wallet.PQ.Wire.decodePub_injective
#print axioms Wallet.PQ.Wire.decodeSig_encodeSig
#print axioms Wallet.PQ.Wire.encodeSig_of_decodeSig
#print axioms Wallet.PQ.Wire.decodeSig_injective
#print axioms Wallet.PQ.Wire.flatMap_toList_length
#print axioms Wallet.PQ.Wire.encodePub_length
#print axioms Wallet.PQ.Wire.encodeSig_length_raw
#print axioms Wallet.PQ.Wire.encodeSig_length
#print axioms Wallet.PQ.Wire.verifyBytesN_iff_decode
#print axioms Wallet.PQ.Wire.verifyBytesN_iff

-- Wallet/PQ/ABI/ByteTie.lean
#print axioms Wallet.PQ.ABI.sha256N32Table_ok
#print axioms Wallet.PQ.ABI.readNDig32_eq
#print axioms Wallet.PQ.ABI.decodeOtsSigBody_eq
#print axioms Wallet.PQ.decodeLmsPub_eq_wire
#print axioms Wallet.PQ.decodeLmsSig_eq_wire
#print axioms Wallet.PQ.Signer.encodeLmsPub_eq_wire
#print axioms Wallet.PQ.Signer.encodeOtsSig_eq_wire
#print axioms Wallet.PQ.Signer.encodeLmsSig_eq_wire
#print axioms Wallet.PQ.ABI.verifyBytes_eq_wire
#print axioms Wallet.PQ.Kat.AcvpH5.verifyLmsBytes_eq_abi
#print axioms Wallet.PQ.ABI.verifyBytes_iff
#print axioms Wallet.PQ.ABI.verifyBytes_iff_decode
#print axioms Wallet.PQ.ABI.decodeLmsPub_encode
#print axioms Wallet.PQ.ABI.decodeLmsSig_encode
#print axioms Wallet.PQ.ABI.decodeLmsPub_canonical
#print axioms Wallet.PQ.ABI.decodeLmsSig_canonical
#print axioms Wallet.PQ.ABI.u32str_length
#print axioms Wallet.PQ.ABI.take_u32
#print axioms Wallet.PQ.ABI.drop_u32
#print axioms Wallet.PQ.ABI.fromBE_u32str
#print axioms Wallet.PQ.ABI.u32str_inj
#print axioms Wallet.PQ.ABI.decodePub_lt
#print axioms Wallet.PQ.ABI.decodePub_codes
#print axioms Wallet.PQ.ABI.encodeSig_bytes
#print axioms Wallet.PQ.ABI.verifyBytes_pk_length
#print axioms Wallet.PQ.ABI.verifyBytes_sig_length
#print axioms Wallet.PQ.ABI.verifyBytes_sig_length_w4
#print axioms Wallet.PQ.ABI.verifyBytes_sig_length_unique
#print axioms Wallet.PQ.ABI.verifyBytes_trailing_sig
#print axioms Wallet.PQ.ABI.verifyBytes_trailing_pk
#print axioms Wallet.PQ.ABI.verifyBytes_short_sig
#print axioms Wallet.PQ.ABI.verifyBytes_wrong_path_length
#print axioms Wallet.PQ.ABI.verifyBytes_unknown_typecode
#print axioms Wallet.PQ.ABI.verifyBytes_typecode_mismatch
#print axioms Wallet.PQ.ABI.verifyBytes_ots_typecode_mismatch
#print axioms Wallet.PQ.ABI.verifyBytes_lms_typecode_mismatch_w4
#print axioms Wallet.PQ.ABI.u32pair_eq
#print axioms Wallet.PQ.ABI.bipAllowed_iff
#print axioms Wallet.PQ.ABI.verifyBip_iff
#print axioms Wallet.PQ.ABI.bip_key
#print axioms Wallet.PQ.ABI.verifyBip_iff_sets
#print axioms Wallet.PQ.ABI.verifyBip_lengths
#print axioms Wallet.PQ.ABI.verifyBip_paramsOf

-- Wallet/PQ/ABI/ByteTieWitness.lean
#print axioms Wallet.PQ.ABI.verifyBytes_eq_kat
#print axioms Wallet.PQ.ABI.sv1Pk_decode
#print axioms Wallet.PQ.ABI.sv1Sig_decode
#print axioms Wallet.PQ.ABI.sv2Pk_decode
#print axioms Wallet.PQ.ABI.sv2Sig_decode
#print axioms Wallet.PQ.ABI.sg1Pk_decode
#print axioms Wallet.PQ.ABI.sg1Sig_decode
#print axioms Wallet.PQ.ABI.sg2Pk_decode
#print axioms Wallet.PQ.ABI.sg2Sig_decode

-- Wallet/PQ/ByteTieBipS2.lean
#print axioms Wallet.PQ.Kat.BipS2.encodeLmsPub_eq_wire
#print axioms Wallet.PQ.Kat.BipS2.encodeOtsSig_eq_wire
#print axioms Wallet.PQ.Kat.BipS2.encodeLmsSig_eq_wire

-- Wallet/PQ/WireN24.lean
#print axioms Wallet.PQ.sha256N24Table_ok
#print axioms Wallet.PQ.readNDig24_eq
#print axioms Wallet.PQ.decodeLmsPub24_eq_wire
#print axioms Wallet.PQ.decodeOtsSigBody24_eq_wire
#print axioms Wallet.PQ.decodeLmsSig24_eq_wire
#print axioms Wallet.PQ.verifyLmsBytes24_eq_wire
#print axioms Wallet.PQ.decodeLmsPub24_canonical
#print axioms Wallet.PQ.decodeLmsPub24_encode
#print axioms Wallet.PQ.decodeLmsSig24_canonical
#print axioms Wallet.PQ.decodeLmsSig24_encode
#print axioms Wallet.PQ.verifyLmsBytes24_iff

-- Wallet/PQ/WireTip5.lean
#print axioms Wallet.PQ.tip5W4Table_ok
#print axioms Wallet.PQ.Kat.Tip5Vec.readNDig40_eq
#print axioms Wallet.PQ.Kat.Tip5Vec.decodeLmsPub40_eq_wire
#print axioms Wallet.PQ.Kat.Tip5Vec.decodeOtsSigBody40_eq_wire
#print axioms Wallet.PQ.Kat.Tip5Vec.decodeLmsSig40_eq_wire
#print axioms Wallet.PQ.Kat.Tip5Vec.verifyTip5Bytes_eq_wire
#print axioms Wallet.PQ.Kat.Tip5Vec.encodeLmsPub_eq_wire
#print axioms Wallet.PQ.Kat.Tip5Vec.encodeOtsSig_eq_wire
#print axioms Wallet.PQ.Kat.Tip5Vec.encodeLmsSig_eq_wire
#print axioms Wallet.PQ.Kat.Tip5Vec.decodeLmsPub40_canonical
#print axioms Wallet.PQ.Kat.Tip5Vec.decodeLmsPub40_encode
#print axioms Wallet.PQ.Kat.Tip5Vec.decodeLmsSig40_canonical
#print axioms Wallet.PQ.Kat.Tip5Vec.decodeLmsSig40_encode
#print axioms Wallet.PQ.Kat.Tip5Vec.verifyTip5Bytes_iff

-- Wallet/PQ/ABI/SlhByteTie.lean
#print axioms Wallet.PQ.ABI.verifyPure_nil_eq
#print axioms Wallet.PQ.ABI.slhVerifyBytes_iff_verifyPure
#print axioms Wallet.PQ.ABI.slhVerifyBytes_iff
