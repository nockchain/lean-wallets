import Wallet.Tx.Exec.Sem
import NockchainTx.SpendBinding
import NockchainTx.MixedNoteHashBinding
import NockchainTx.CanonicalValidationCorrespondence
import NockchainTx.Cheetah

set_option autoImplicit false

/-! # Concrete semantic hash parameters (helper for `Wallet.Tx.Valid`)

The reference `V1.Parameters` takes `noteHash`, `txId`, `signatureHash` as parameters over the *semantic*
(list-backed) projection; his own code only supplies canonical (z-map/z-set) versions
(`Tip5Tx.spend1SignatureDigest?`, `Tip5Tx.rawTxDigest?`, `Tip5Tx.mixedNoteDigest?`).  This file
rebuilds the canonical z-sets/z-maps from the semantic lists with `ZTree.gasSet?` (Hoon `gas:z-in`,
the same boundary the reference uses for `semanticDerivedSourceHash`) and calls its canonical digests.
Every function is `Option`-valued; the total versions default to `0` outside the domain, so
`Wallet.Tx.Valid` ALSO requires the `Option` form to be `some` (see `HashesDefined`).
[Nothing here is kernel-proved correct against Hoon; faithfulness is by construction.] -/

namespace Wallet.Tx
open NockchainTx

end Wallet.Tx

