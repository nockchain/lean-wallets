/-
  Wallet/Tx/ExecFast/Ops.lean — the two Tip5 primitives the transaction hashing is built from, as a record.
  `HashOps.spec` is the reference `NockchainTx.Tip5.hashTen` / `hashVarlen`; `HashOps.fast` runs the `UInt64` layer
  (`Wallet.Fast.Tip5.hash10` / `hashVarlen`).  `hashTen` of the fast ops is total: the fast path on exactly ten limbs,
  the reference otherwise (never reached by the digest code, which always passes `left.limbs ++ right.limbs`).
  Equality `HashOps.fast = HashOps.spec`: `Wallet.Tx.ExecFast.Proofs`.  Mathlib-free.
-/
import NockchainTx.Tip5Defs
import Wallet.Fast.Tip5
import Wallet.Fast.Tip5Ten
set_option autoImplicit false
set_option warn.classDefReducibility false

namespace Wallet.Tx.ExecFast

class HashOps where
  hashTen : List Nat → List Nat
  hashVarlen : List Nat → List Nat

def HashOps.spec : HashOps :=
  { hashTen := NockchainTx.Tip5.hashTen, hashVarlen := NockchainTx.Tip5.hashVarlen }

def HashOps.fast : HashOps :=
  { hashTen := fun inp => if inp.length = 10 then Wallet.Fast.Tip5.hash10 inp else NockchainTx.Tip5.hashTen inp
    hashVarlen := Wallet.Fast.Tip5.hashVarlen }

end Wallet.Tx.ExecFast
