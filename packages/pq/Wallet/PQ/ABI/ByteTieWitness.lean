/-
  Wallet.PQ.ABI.ByteTieWitness — honest witness for `Wallet.PQ.ABI.verifyBytes`.
  * `verifyBytes sv1/sv2/sg1/sg2 = true` is EXECUTED, not kernel-checked: the `#guard`s at Kat/AcvpH5.lean
    :219 / :397 / :1603 / :1771 run `Kat.AcvpH5.verifyLmsBytes`, and the kernel row
    `Wallet.PQ.Kat.AcvpH5.verifyLmsBytes_eq_abi` (rfl, ABI/ByteTie.lean) carries them to `ABI.verifyBytes`.
  * The decode projections below are kernel-checked (`decide +kernel`: kernel reduction, no native code, no axiom).
    sv1, sg1, sg2 are LMS_SHA256_M32_H5 / LMOTS_SHA256_N32_W4 (types 5/3, path 5); sv2 is H10 / W4 (6/3, path 10).
-/
import Wallet.PQ.ABI.ByteTie
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace Wallet.PQ.ABI
open Wallet.PQ Wallet.PQ.Kat.AcvpH5

/-- Projection of a decoded public key: (lms type, ots type, leftover bytes). -/
def pubProj (r : Option (LmsPub 32 × List UInt8)) : Option (ℕ × ℕ × ℕ) :=
  r.map fun r => (r.1.lmsType, r.1.otsType, r.2.length)

/-- Projection of a decoded signature: (q, ots type, lms type, y count, path count, leftover bytes). -/
def sigProj (r : Option (LmsSig 32 × List UInt8)) : Option (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  r.map fun r => (r.1.q, r.1.ots.typecode, r.1.lmsType, r.1.ots.y.length, r.1.path.length, r.2.length)

theorem verifyBytes_eq_kat (pk sig msg : List UInt8) :
    Wallet.PQ.ABI.verifyBytes pk sig msg = Wallet.PQ.Kat.AcvpH5.verifyLmsBytes pk sig msg := rfl

theorem sv1Pk_decode : pubProj (decodeLmsPub sv1Pk) = some (5, 3, 0) := by decide +kernel
theorem sv1Sig_decode : sigProj (decodeLmsSig sv1Sig) = some (30, 3, 5, 67, 5, 0) := by decide +kernel
theorem sv2Pk_decode : pubProj (decodeLmsPub sv2Pk) = some (6, 3, 0) := by decide +kernel
theorem sv2Sig_decode : sigProj (decodeLmsSig sv2Sig) = some (974, 3, 6, 67, 10, 0) := by decide +kernel
theorem sg1Pk_decode : pubProj (decodeLmsPub sg1Pk) = some (5, 3, 0) := by decide +kernel
theorem sg1Sig_decode : sigProj (decodeLmsSig sg1Sig) = some (29, 3, 5, 67, 5, 0) := by decide +kernel
theorem sg2Pk_decode : pubProj (decodeLmsPub sg2Pk) = some (5, 3, 0) := by decide +kernel
theorem sg2Sig_decode : sigProj (decodeLmsSig sg2Sig) = some (5, 3, 5, 67, 5, 0) := by decide +kernel

end Wallet.PQ.ABI
