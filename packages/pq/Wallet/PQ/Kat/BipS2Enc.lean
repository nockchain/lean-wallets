/-
  Wallet.PQ.Kat.BipS2Enc — RFC 8554 §4.5 / §5.3 / §5.4 wire encoders for the BipS2 KAT module.
  Split out from `Wallet.PQ.Kat.BipS2` so `Wallet.PQ.ByteTieBipS2`, `PqWallet`, and `PqWalletAxioms`
  can verify the three `rfl` encoder-tie lemmas without elaborating the interpreted H5/H10 LMS signing
  `#guard`s. The full KAT suite in `Wallet.PQ.Kat.BipS2` imports this file and remains in `PqWalletKat`
  (part of the default `lake build`).
-/
import Wallet.PQ.Lms
set_option autoImplicit false

namespace Wallet.PQ.Kat.BipS2
open Wallet.PQ

/-- RFC 8554 §5.3 LMS public key: `u32str(lms_type) ‖ u32str(ots_type) ‖ I ‖ T[1]`. -/
def encodeLmsPub (pk : LmsPub 32) : List UInt8 :=
  u32str pk.lmsType ++ u32str pk.otsType ++ pk.I.toList ++ pk.T1.toList

/-- RFC 8554 §4.5 LM-OTS signature: `u32str(type) ‖ C ‖ y[0] ‖ … ‖ y[p-1]`. -/
def encodeOtsSig (σ : OtsSig 32) : List UInt8 :=
  u32str σ.typecode ++ σ.C.toList ++ σ.y.flatMap (fun d => d.toList)

/-- RFC 8554 §5.4 LMS signature: `u32str(q) ‖ ots_sig ‖ u32str(lms_type) ‖ path[0] ‖ … ‖ path[h-1]`. -/
def encodeLmsSig (σ : LmsSig 32) : List UInt8 :=
  u32str σ.q ++ encodeOtsSig σ.ots ++ u32str σ.lmsType ++ σ.path.flatMap (fun d => d.toList)

end Wallet.PQ.Kat.BipS2
