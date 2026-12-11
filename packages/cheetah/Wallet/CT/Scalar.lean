/-
  Wallet/CT/Scalar.lean — the shared INTERFACE for secret scalars on the constant-time path (ladder, mod-n).
  A scalar is four `UInt64` limbs, little-endian; `toNat` is the refinement map to the Nat spec.  `limb`/`bit` index by a
  PUBLIC position only (the `match` is on the public limb number, never on limb values).  Mathlib-free.
  Shared interface: importers do not edit it.
-/
set_option autoImplicit false

namespace Wallet.CT

/-- A 256-bit scalar as four little-endian 64-bit limbs. -/
structure Scalar where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64

namespace Scalar

/-- Refinement map to `Nat`. -/
def toNat (k : Scalar) : Nat :=
  k.l0.toNat + 2 ^ 64 * k.l1.toNat + 2 ^ 128 * k.l2.toNat + 2 ^ 192 * k.l3.toNat

/-- Limb `j` (PUBLIC `j`; `j ≥ 3` gives the top limb). -/
@[inline] def limb (k : Scalar) (j : Nat) : UInt64 :=
  match j with
  | 0 => k.l0
  | 1 => k.l1
  | 2 => k.l2
  | _ => k.l3

/-- Bit `i < 256` as a word in {0,1} (PUBLIC `i`). -/
@[inline] def bit (k : Scalar) (i : Nat) : UInt64 :=
  (k.limb (i / 64) >>> (i % 64).toUInt64) &&& 1

/-- The zero scalar. -/
def zero : Scalar := ⟨0, 0, 0, 0⟩

/-- Embedding of a Nat (truncated to 256 bits); used only in specs and tests, never on the secret path. -/
def ofNat (n : Nat) : Scalar :=
  ⟨(n % 2 ^ 64).toUInt64, (n / 2 ^ 64 % 2 ^ 64).toUInt64, (n / 2 ^ 128 % 2 ^ 64).toUInt64, (n / 2 ^ 192 % 2 ^ 64).toUInt64⟩

end Scalar
end Wallet.CT
