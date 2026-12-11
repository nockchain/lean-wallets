import Wallet.Tx.Exec.Witness
import Wallet.Tx.VerifyTx
import Wallet.Tx.WitnessData
import Nock.Jam

set_option autoImplicit false

/-! # Corpus transactions satisfy `Valid` / `verifyTx`

`decodeCase` cues a corpus jam `[raw-tx notes height]`, decodes with the reference canonical decoders and projects
with `Canonical.V1.rawTxToSemantic?`; the context is `ed1Ctx height notes`.  The `#guard`s are EXECUTED
(interpreter), not kernel-checked. -/

namespace Wallet.Tx.Witness
open NockchainTx Wallet.Tx

#eval ["h000", "h003", "h004", "h008", "m009"].zip
  [checks bytes_h000, checks bytes_h003, checks bytes_h004, checks bytes_h008, checks bytes_m009]

#guard checks bytes_h000 == [true, true, true, true, true, true, true]
#guard checks bytes_h003 == [true, true, true, true, true, true, true]
#guard checks bytes_h004 == [true, true, true, true, true, true, true]
#guard checks bytes_h008 == [true, true, true, true, true, true, true]
#guard (decodeCase bytes_m009).isSome
#guard run verifyTx bytes_m009 == false

end Wallet.Tx.Witness

