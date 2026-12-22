/-
  Wallet.PQ.ABI.PqkMsgABI — production C ABI export for the canonical 56-byte
  per-input `%pqk` signing message (`wallet_pq_pqk_msg`), separated from legacy
  exports in `Wallet.PQ.ABI.ABI`.
-/
import Wallet.PQ.ABI.ABICore
set_option autoImplicit false

namespace Wallet.PQ.ABI

@[export wallet_pq_pqk_msg]
def abiPqkMsg (sighash : ByteArray) : ByteArray := pqkMsgImpl sighash

end Wallet.PQ.ABI
