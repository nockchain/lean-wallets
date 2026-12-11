/-
  Wallet.PQ.Hash — the abstract hash `H`,
  domain-separated by prefixes; every derived view below is a fixed prefix layout over `H`.
  A structure (not a typeclass) so that two instances can coexist and every theorem names its instance.
-/
import Wallet.PQ.Bytes
import Mathlib.Data.Vector.Basic
set_option autoImplicit false

namespace Wallet.PQ

structure LmsHash (n : ℕ) where
  H : List UInt8 → List UInt8
  H_len : ∀ x, (H x).length = n

/-- `n`-byte digests. -/
abbrev Dig (n : ℕ) := List.Vector UInt8 n
/-- The 16-byte key identifier `I`. -/
abbrev Ident := List.Vector UInt8 16

/-- The all-zero digest (filler for out-of-range reads; never reached on length-checked signatures). -/
def Dig.zero (n : ℕ) : Dig n := ⟨List.replicate n 0, List.length_replicate⟩

namespace LmsHash
variable {n : ℕ} (h : LmsHash n)

/-- `H` as a map into `Dig n`. -/
def hd (x : List UInt8) : Dig n := ⟨h.H x, h.H_len x⟩

/-- Chain step `F`: `H(I ‖ u32str(q) ‖ u16str(i) ‖ u8str(j) ‖ x)` (RFC 8554 Alg. 1, 4b). -/
def F (I : Ident) (q i j : ℕ) (x : Dig n) : Dig n :=
  h.hd (I.toList ++ u32str q ++ u16str i ++ u8str j ++ x.toList)

/-- OTS public-key compression: `H(I ‖ u32str(q) ‖ u16str(D_PBLC) ‖ z_0 ‖ … ‖ z_{p-1})`. -/
def Kpk (I : Ident) (q : ℕ) (zs : List (Dig n)) : Dig n :=
  h.hd (I.toList ++ u32str q ++ u16str D_PBLC ++ (zs.map (·.toList)).flatten)

/-- Message hash: `H(I ‖ u32str(q) ‖ u16str(D_MESG) ‖ C ‖ m)`. -/
def Q (I : Ident) (q : ℕ) (C : Dig n) (m : List UInt8) : Dig n :=
  h.hd (I.toList ++ u32str q ++ u16str D_MESG ++ C.toList ++ m)

/-- Leaf hash: `H(I ‖ u32str(r) ‖ u16str(D_LEAF) ‖ K)`, `r = 2^h + q`. -/
def leaf (I : Ident) (r : ℕ) (K : Dig n) : Dig n :=
  h.hd (I.toList ++ u32str r ++ u16str D_LEAF ++ K.toList)

/-- Interior hash: `H(I ‖ u32str(r) ‖ u16str(D_INTR) ‖ left ‖ right)`. -/
def node (I : Ident) (r : ℕ) (l rr : Dig n) : Dig n :=
  h.hd (I.toList ++ u32str r ++ u16str D_INTR ++ l.toList ++ rr.toList)

/-- Secret-chain-start derivation (RFC 8554 Appendix A): `x_q[i] = H(I ‖ u32str(q) ‖ u16str(i) ‖ u8str(0xff) ‖ SEED)`. -/
def prf (I : Ident) (seed : Dig n) (q i : ℕ) : Dig n :=
  h.hd (I.toList ++ u32str q ++ u16str i ++ u8str 0xff ++ seed.toList)

end LmsHash
end Wallet.PQ
