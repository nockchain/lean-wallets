import Wallet.Tx.Witness

/-! No kernel-checked theorem in `Wallet.Tx.Witness` (the checks there are executed `#guard`s).  The
kernel witness for `Valid` was attempted and not completed (memory).  Axioms of the decoder, for the record: -/
#print axioms Wallet.Tx.Witness.decodeCase
