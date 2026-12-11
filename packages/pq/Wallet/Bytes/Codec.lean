/-
  Wallet/Bytes/Codec.lean — Cheetah-free big-endian byte decoding helper used by the PQ serial
  decoder (`Wallet.PQ.Serial`).  No imports.
-/
set_option autoImplicit false

namespace Wallet.Bytes

/-- Big-endian value of a byte list. -/
def fromBE (l : List UInt8) : Nat := l.foldl (fun a b => a * 256 + b.toNat) 0

end Wallet.Bytes
