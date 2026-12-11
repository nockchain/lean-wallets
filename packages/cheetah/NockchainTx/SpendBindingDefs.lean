-- Split from NockchainTx/SpendBinding.lean (Nock Pure, Apache-2.0): the one executable def, Mathlib-free. See NOTICE.
import NockchainTx.Tip5TxDefs

namespace NockchainTx
namespace Tip5Tx

/-- `validate:output`'s check value, `hash-hashable [leaf+& (hashable:source src) leaf+~]`.
    Zero is only a fallback for out-of-field sources, which structural validation rejects. -/
def semanticSourceHash (source : Source) : Digest := (sourceNameDigest? source).getD 0

end Tip5Tx
end NockchainTx
