/-
  Wallet.PQ.Hash.Sha256 — the SHA-256 instance `LmsHash 32`, over VCVio's pure-Lean (FFI-free) `sha256`.
-/
import Wallet.PQ.Hash
import VCVio.Algorithms.Sha2
set_option autoImplicit false

namespace Wallet.PQ

/-- SHA-256 as an `LmsHash 32`. -/
def sha256Hash : LmsHash 32 where
  H x := (VCVio.Algorithms.Sha2.sha256 ⟨x.toArray⟩).data.toList
  H_len x := by
    have := VCVio.Algorithms.Sha2.sha256_size ⟨x.toArray⟩
    rw [Array.length_toList]
    exact this

end Wallet.PQ
