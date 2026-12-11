/-
  NockchainTx/Tip5CanonKat.lean

  WALLET-AUTHORED, not part of the vendored split.  Limb KATs for `Tip5Canon.CDigest` (executed `#guard` tier).
  Imports ONLY `NockchainTx.Tip5Canon` , so it can be vendored verbatim next to `Tip5Canon.lean`.
  Literal limb vectors only; hash-agreement guards live in the bridge files.
-/
import NockchainTx.Tip5Canon
set_option autoImplicit false

namespace NockchainTx
namespace Tip5Canon

/-- Round trip: accepted, and the limbs come back unchanged. -/
def kAccepts (l : List Nat) : Bool := (ofList? l).map toList == some l

/-- Rejected by the checked constructor. -/
def kRejects (l : List Nat) : Bool := (ofList? l).isNone

/-- `P - 1`, the largest canonical limb. -/
def kPm1 : Nat := 18446744069414584320

-- Accept vectors.
#guard kPm1 + 1 = P
#guard kAccepts [0, 0, 0, 0, 0]
#guard kAccepts [kPm1, kPm1, kPm1, kPm1, kPm1]
#guard kAccepts [1, 2, 3, 4, 5]
#guard kAccepts [2 ^ 56 - 1, 2 ^ 32, 2 ^ 63, kPm1, 0]

-- Reject vectors: limb = P at each position 0..4 (catches an off-by-index check).
#guard kRejects [P, 0, 0, 0, 0]
#guard kRejects [0, P, 0, 0, 0]
#guard kRejects [0, 0, P, 0, 0]
#guard kRejects [0, 0, 0, P, 0]
#guard kRejects [0, 0, 0, 0, P]
-- Limb 2^64 - 1 at position 0, and 2^64.
#guard kRejects [2 ^ 64 - 1, 0, 0, 0, 0]
#guard kRejects [2 ^ 64, 0, 0, 0, 0]
-- Wrong lengths.
#guard kRejects []
#guard kRejects [0, 0, 0, 0]
#guard kRejects [0, 0, 0, 0, 0, 0]

-- The total constructor reduces modulo P and agrees with the checked one on accepted input.
#guard toList (ofListMod [1, 2, 3, 4, 5]) == [1, 2, 3, 4, 5]
#guard toList (ofListMod [P, P + 1, 2 * P + 7, 0, kPm1]) == [0, 1, 7, 0, kPm1]
#guard toList (ofListMod [1, 2]) == [1, 2, 0, 0, 0]

end Tip5Canon
end NockchainTx
