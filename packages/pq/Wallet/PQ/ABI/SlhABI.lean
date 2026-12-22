/-
  Wallet.PQ.ABI.SlhABI — SLH-DSA-SHA2-128s verify in the libwallet_pq C ABI.
  abiSlhVerify_eq ties the ABI to the concrete verifyPure (sha2Primitives); verifyPure is tied to the OR theorems' ROM slhS only by executed differentials, not by a theorem.
    wallet_pq_slh_verify(pub32, sig7856, msg) = 1 byte, 1 = valid, 0 = invalid / undecodable (any other length).
  Pure mode, empty context: verifyPure ctx [] checks the FIPS 205 message 0x00 ‖ 0x00 ‖ msg (encodePureMessage [] msg),
  so the ABI is called on the RAW message m (the OR lock's msg₂ = 0x00 ‖ 0x00 ‖ m is built inside verifyPure).
  The imports exclude Wallet.PQ.Hash.Tip5Canon (its Fintype instance OOMs a compiled exe at startup).
-/
import Wallet.PQ.ABI.ABICore
import HashSig.SLHDSA.External
import HashSig.SLHDSA.Concrete.Codec
set_option autoImplicit false

namespace Wallet.PQ.ABI
open SLHDSA SLHDSA.External SLHDSA.Concrete

abbrev vp128s : ValidatedParams := FipsParameterSet.SLHDSA_SHA2_128s.validatedParams
abbrev prims128s : Primitives vp128s.params := sha2Primitives vp128s.params
abbrev wire128s : CoreWireCodec vp128s.params prims128s.core := sha2WireCodec vp128s.params

/-- SLH-DSA-SHA2-128s pure verify (empty context) on wire bytes: decode pk and sig, then `verifyPure`. -/
def slhVerifyBytes (pk sig msg : List UInt8) : Bool :=
  match decodePublicKey wire128s pk, decodeSignature vp128s wire128s sig with
  | .ok pk, .ok sig => verifyPure vp128s prims128s msg sig [] pk
  | _, _ => false

@[export wallet_pq_slh_verify]
def abiSlhVerify (pub sig msg : ByteArray) : ByteArray :=
  ofList [if slhVerifyBytes pub.data.toList sig.data.toList msg.data.toList then 1 else 0]

end Wallet.PQ.ABI
