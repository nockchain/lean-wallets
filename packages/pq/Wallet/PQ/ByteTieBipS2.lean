/-
  Wallet.PQ.ByteTieBipS2 — equality rows for the BipS2 sign-KAT encoders.
  Three kernel `rfl` rows tie the BipS2 sign-KAT encoders (Kat/BipS2Enc.lean:15 / :19 / :23, imported by
  Kat/BipS2.lean) to the generic encoders of `Wallet/PQ/Wire.lean` (`Wire.*`).
-/
import Wallet.PQ.Wire
import Wallet.PQ.Kat.BipS2Enc
set_option autoImplicit false

namespace Wallet.PQ.Kat.BipS2
open Wallet.PQ

theorem encodeLmsPub_eq_wire (pk : LmsPub 32) : encodeLmsPub pk = Wire.encodePub pk := rfl

theorem encodeOtsSig_eq_wire (σ : OtsSig 32) : encodeOtsSig σ = Wire.encodeOts σ := rfl

theorem encodeLmsSig_eq_wire (σ : LmsSig 32) : encodeLmsSig σ = Wire.encodeSig σ := rfl

end Wallet.PQ.Kat.BipS2
