-- Split from Wallet/Tx/Sem.lean: executable definitions only (Mathlib-free; same names and namespace). The Props and theorems stay in Wallet/Tx/Sem.lean, which imports this module.

import NockchainTx.Tip5TxDefs
import NockchainTx.CheetahDefs
import NockchainTx.CanonicalDefs
import NockchainTx.CurrentV1Defs
import NockchainTx.MixedNoteHashBindingDefs
import NockchainTx.SpendBindingDefs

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

/-- The canonical seed z-set of a semantic seed list, WITHOUT stripping `outputSource`
(the signing preimage commits to it, `Tip5Tx.seedsSignatureHashable?`). -/
def seedsCanonical? (seeds : List V1.Seed) : Option Canonical.V1.Seeds := do
  let cs ← seeds.mapM Tip5Tx.seedFromSemantic?
  Canonical.V1.ZTree.gasSet? Canonical.V1.seedNoun .empty cs

/-- Hoon `sig-hash:spend` (tx-engine-1.hoon:772; spend-1 :1109-1113, spend-0 :1014-1018): the digest of
(seed z-set, fee).  The witness / legacy signature is not in the preimage, so a dummy one is used. -/
def sigHashSem? (sp : V1.Spend) : Option V1.Digest := do
  let seeds ← seedsCanonical? sp.seeds
  Tip5Tx.spend1SignatureDigest?
    { witness := { lockMerkleProof := .atom 0, pkhSignature := .atom 0, hax := .empty }
      seeds, fee := sp.fee }

def sigHashSem (sp : V1.Spend) : V1.Digest := (sigHashSem? sp).getD 0

/-- Semantic spend → canonical spend (witness nouns are retained verbatim by the semantic layer). -/
def spendCanonical? (sp : V1.Spend) : Option Canonical.V1.Spend := do
  let seeds ← seedsCanonical? sp.seeds
  match sp.authorization with
  | .legacy sig =>
      let s ← Canonical.V1.legacySignature? sig
      pure (.legacy { signature := s, seeds, fee := sp.fee })
  | .witness w =>
      let hax ← Canonical.V1.ZTree.gasSet?
        (fun e : V1.Digest × Nock.Noun => Canonical.V1.digestNoun e.1) .empty
        (w.hax.map fun e => (e.hash, e.value))
      pure (.witness
        { witness := { lockMerkleProof := w.lockMerkleProof, pkhSignature := w.pkhSignature, hax }
          seeds, fee := sp.fee })

/-- Hoon `id:raw-tx` (tx-engine-1.hoon:1470-1474): digest of `[%1 spends]`; the stored id is not hashed
(`Tip5Tx.rawTxDigest_ignores_stored_id`). -/
def txIdSem? (spends : List V1.Spend) : Option V1.Digest := do
  let cs ← spends.mapM fun sp => (fun s => (sp.input, s)) <$> spendCanonical? sp
  let tree ← Canonical.V1.ZTree.gasSet?
    (fun e : V1.Name × Canonical.V1.Spend => Canonical.V1.nameNoun e.1) .empty cs
  Tip5Tx.rawTxDigest? { version := 1, id := 0, spends := tree }

def txIdSem (spends : List V1.Spend) : V1.Digest := (txIdSem? spends).getD 0

/-- Hash table of the supplied canonical parent notes (the reference checked `mixedNoteHashes?`). -/
def noteTable? (notes : List Canonical.V1.VersionedNote) : Option (List (V1.Note × V1.Digest)) :=
  Tip5Tx.mixedNoteHashes? notes

/-- `hash:nnote` on the semantic projection of the supplied canonical parents (legacy v0 notes
cannot be hashed from the semantic projection alone: it drops timelock/source, so the hash is looked
up in the table built from the canonical notes). -/
def noteHashSem (notes : List Canonical.V1.VersionedNote) (n : V1.Note) : V1.Digest :=
  Tip5Tx.mixedNoteHash ((noteTable? notes).getD []) n

end Wallet.Tx

