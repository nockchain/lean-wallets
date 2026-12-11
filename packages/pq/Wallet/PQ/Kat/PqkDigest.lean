/-
  Wallet.PQ.Kat.PqkDigest — PIN guards for the `%pqk` digests and the
  `wallet_pq_pqk_digests` export. Executed checks (#guard), not kernel-checked. Not linked into libwallet_pq_abi.so.
  Literals: fixed test vectors from the proposed Nockchain `%pqk` lock specification.
  PIN_ROOT pins the proposed `Lock::V2` OR-lock root matching the Hoon literal
  [Rust=Hoon executed].
-/
import Wallet.PQ.ABI.ABI
set_option autoImplicit false

namespace Wallet.PQ.PqkDigest.Kat
open Wallet.PQ.PqkDigest Wallet.PQ.ABI

/-- 0x00..=0x37 -/
def lmsB : List UInt8 := (List.range 56).map Nat.toUInt8
/-- 0x40..=0x5f -/
def slhB : List UInt8 := (List.range 32).map (fun i => (0x40 + i).toUInt8)

def PIN_H_LMS : List Nat :=
  [1656961979937018760, 3031919314063144154, 5474697032163957383, 6137490739318957406, 15457414816550093243]
def PIN_H_SLH : List Nat :=
  [15261738224368908191, 9173303993668713037, 2017106274788018985, 385252920011929496, 14867444709058957823]
/-- hex 0x3daa7f4daead52e1 0xdcd0a66fdb331799 0xe444ef79f281f2f5 0x7bf9b8c5d5371ee6 0x64265e67676b9873 -/
def PIN_ROOT : List Nat :=
  [4443503953974219489, 15911400482849101721, 16448535046102577909, 8933374495691316966, 7216559251117545587]
def PIN_FIRST : List Nat :=
  [15380448960531375744, 15052795580017079040, 12330668890013960455, 13378881564451051895, 42012050480501178]

-- 1, 2, 3, 9: the PIN literals
#guard (hPk tagLmsSha lmsB).limbs = PIN_H_LMS
#guard (hPk tagSlhSha slhB).limbs = PIN_H_SLH
#guard (firstNameOf (lockRootV2 (hPk tagLmsSha lmsB) (hPk tagSlhSha slhB))).limbs = PIN_FIRST
-- 9: lock root pin
#guard (lockRootV2 (hPk tagLmsSha lmsB) (hPk tagSlhSha slhB)).limbs = PIN_ROOT
-- 4: the export bytes (h_lms ‖ h_slh ‖ root ‖ first)
#guard (abiPqkDigests (ofList lmsB) (ofList slhB)).data.toList =
  Wallet.PQ.Tip5Pack.digestBytes PIN_H_LMS ++ Wallet.PQ.Tip5Pack.digestBytes PIN_H_SLH ++
    Wallet.PQ.Tip5Pack.digestBytes PIN_ROOT ++ Wallet.PQ.Tip5Pack.digestBytes PIN_FIRST
-- 5: mutation check: flipping byte 0 of the LMS bytes changes H(lms)
#guard (hPk tagLmsSha ((lmsB.head! ^^^ 1) :: lmsB.tail)).limbs != (hPk tagLmsSha lmsB).limbs
-- 6: mutation check: swapping p/q changes the root and the first-name
#guard (lockRootV2 (hPk tagSlhSha slhB) (hPk tagLmsSha lmsB) != lockRootV2 (hPk tagLmsSha lmsB) (hPk tagSlhSha slhB)) &&
  (firstNameOf (lockRootV2 (hPk tagSlhSha slhB) (hPk tagLmsSha lmsB)) !=
    firstNameOf (lockRootV2 (hPk tagLmsSha lmsB) (hPk tagSlhSha slhB)))
-- 7, 8: fail-closed lengths
#guard (abiPqkDigests (ofList (lmsB.take 55)) (ofList slhB)).size = 0
#guard (abiPqkDigests (ofList lmsB) (ofList (slhB ++ [0]))).size = 0

end Wallet.PQ.PqkDigest.Kat
