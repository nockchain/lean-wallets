import Wallet.Tx.AuthTier3

/-! # Axiom audit for the tier-3 multi-key EUF-CMA hybrid (`Wallet.Tx.AuthTier3`)

`#print axioms` for the generic hybrid, the keygen-reorder structural facts (for `probComp` and the
random-oracle runtime `rom`), and the tier-1 per-key composition.  Expected: only the standard
Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorryAx`, no `native_decide`,
no new axiom. -/

open Wallet.Tx.Auth.Tier3

#print axioms multiKey_le_sum'
#print axioms multiKeyEUF_of_single'
#print axioms hkg_probComp
#print axioms keygenN_liftM
#print axioms hkg_rom
#print axioms rom_verify_reindex
#print axioms multiKey_le_sum_rom
#print axioms cheetahStd_multiKeyEUF_of_single'
#print axioms Wallet.Instance.multiKey_le_sum_forking
#print axioms Wallet.Instance.multiKey_single_forking
#print axioms Wallet.Instance.multiKey_le_sum_forking_det
#print axioms Wallet.Instance.multiKey_single_forking_det
