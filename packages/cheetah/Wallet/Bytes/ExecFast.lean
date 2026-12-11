/-
  Wallet/Bytes/ExecFast.lean — fast-switch: the `wallet-verify` verdict on the fast layer.  Same parser as
  `Wallet.Bytes.verifyBytes`, with `Wallet.Fast.Verify.verifyStrict` in place of the spec `verifyStrict`.  Mathlib-free.
  Equality with the proved constant, for ALL inputs: `Wallet.Fast.SwitchProofs.verifyBytesFast_eq`.
-/
import Wallet.Bytes.Exec
import Wallet.Fast.Verify
set_option autoImplicit false

namespace Wallet.Bytes

/-- The byte-level verifier on the fast layer: parse then `Fast.Verify.verifyStrict`. -/
def verifyBytesFast (b : ByteArray) : Except String Bool :=
  parseRequest b >>= fun r => pure (Wallet.Fast.Verify.verifyStrict r.pk r.m r.c r.s)

end Wallet.Bytes
