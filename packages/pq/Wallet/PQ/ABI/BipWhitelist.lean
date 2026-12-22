/-
  Wallet.PQ.ABI.BipWhitelist: MA-1 BIP whitelist predicate (`H5/W4` and `H10/W4`) and
  whitelisted LMS byte verifier (`verifyBip`), kept free of `Kat.*` and `Tip5Canon` imports
  so production C ABI modules (`HardenedABI`) never transitively import test vectors.
-/
import Wallet.PQ.ABI.ABICore
set_option autoImplicit false

namespace Wallet.PQ.ABI
open Wallet.PQ

/-- Eight-byte prefix check of the BIP whitelist: LMS H5 or H10 with LM-OTS W4 (type pairs (5,3), (6,3)). -/
def bipAllowed (pk : List UInt8) : Bool :=
  pk.take 8 == u32str 5 ++ u32str 3 || pk.take 8 == u32str 6 ++ u32str 3

/-- MA-1 whitelisted LMS byte verifier (`bipAllowed pk && verifyBytes pk sig msg`). -/
def verifyBip (pk sig msg : List UInt8) : Bool := bipAllowed pk && verifyBytes pk sig msg

end Wallet.PQ.ABI
