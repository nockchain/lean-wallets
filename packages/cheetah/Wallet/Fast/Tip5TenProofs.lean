/-
  Wallet/Fast/Tip5TenProofs.lean — `Fast.Tip5.hash10 xs = Wallet.Tip5.hash10 xs` for EVERY `xs : List Nat` (no length hypothesis).
-/
import Wallet.Fast.Tip5Proofs
import Wallet.Fast.Tip5Ten
set_option autoImplicit false

namespace Wallet.Fast
namespace Tip5

theorem initFixedTail_map : initFixedTail.map UInt64.toNat = Wallet.Tip5.initFixed.drop Wallet.Tip5.RATE := by
  decide +kernel

theorem hash10_eq (inp : List Nat) : hash10 inp = Wallet.Tip5.hash10 inp := by
  unfold hash10 hash10W Wallet.Tip5.hash10
  apply digestOf_refines
  have h := permute_refines ((inp.map montify ++ initFixedTail).toArray)
    ((inp.map Wallet.Tip5.montify) ++ Wallet.Tip5.initFixed.drop Wallet.Tip5.RATE) (by
      unfold Rel
      rw [List.toList_toArray, List.map_append, map_montify_rel, initFixedTail_map])
  exact h

end Tip5
end Wallet.Fast
