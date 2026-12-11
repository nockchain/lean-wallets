-- Split from NockchainTx/Tip5Tx.lean (Nock Pure, Apache-2.0): definitions only, Mathlib-free. No def changed except that `private` was dropped from helper defs the proof module also uses. See NOTICE.

import NockchainTx.CanonicalDefs
import NockchainTx.Tip5Defs

/-
# Exact mixed V0/V1 transaction hashables over TIP5

This module transcribes the canonical `HashHashable` structures used by Nockchain's V0 and V1 raw
transaction IDs at commit `ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`. Lock-Merkle proofs,
spend conditions, PKH signatures, legacy signatures, V0 parent notes, and the complete outer-V0
ID/signing chains are decoded and hashed directly.
-/

namespace NockchainTx
namespace Tip5Tx

open Nock
open Tip5

abbrev Digest := NockchainTx.V1.Digest
abbrev Source := NockchainTx.V1.Source
abbrev NoteData := NockchainTx.Canonical.V1.NoteData
abbrev Seed := NockchainTx.Canonical.V1.Seed
abbrev Seeds := NockchainTx.Canonical.V1.Seeds
abbrev Witness := NockchainTx.Canonical.V1.Witness
abbrev Name := NockchainTx.V1.Name
abbrev Spend := NockchainTx.Canonical.V1.Spend
abbrev Spends := NockchainTx.Canonical.V1.Spends
abbrev RawTx := NockchainTx.Canonical.V1.RawTx
abbrev ZMap := NockchainTx.Canonical.V1.ZMap
abbrev ZSet := NockchainTx.Canonical.V1.ZSet
abbrev LockPrimitive := NockchainTx.Canonical.V1.LockPrimitive
abbrev SpendCondition := NockchainTx.Canonical.V1.SpendCondition
abbrev MerkleProof := NockchainTx.Canonical.V1.MerkleProof
abbrev LockMerkleProof := NockchainTx.Canonical.V1.LockMerkleProof
abbrev PkhSignature := NockchainTx.Canonical.V1.PkhSignature
abbrev LegacySignature := NockchainTx.Canonical.V1.LegacySignature
abbrev LegacyLock := NockchainTx.Canonical.V1.LegacyLock
abbrev LegacyTimelockRange := NockchainTx.Canonical.V1.LegacyTimelockRange
abbrev LegacyTimelockIntent := NockchainTx.Canonical.V1.LegacyTimelockIntent
abbrev LegacyTimelock := NockchainTx.Canonical.V1.LegacyTimelock
abbrev LegacyNote := NockchainTx.Canonical.V1.LegacyNote
abbrev LegacySeed := NockchainTx.Canonical.V1.LegacySeed
abbrev LegacySeeds := NockchainTx.Canonical.V1.LegacySeeds
abbrev LegacySpend := NockchainTx.Canonical.V1.LegacySpend
abbrev LegacyInput := NockchainTx.Canonical.V1.LegacyInput
abbrev LegacyInputs := NockchainTx.Canonical.V1.LegacyInputs
abbrev LegacyRawTx := NockchainTx.Canonical.V1.LegacyRawTx

def digestSetHashable : ZSet Digest → Hashable :=
  NockchainTx.Canonical.V1.digestSetHashable

def optionalNatHashable : Option Nat → Hashable :=
  NockchainTx.Canonical.V1.optionalNatHashable

def sourceHashable (source : Source) : Hashable :=
  .pair (.digest source.hash) (.leaf (.atom (if source.isCoinbase then 0 else 1)))

/-- Exact `first:nname` used when a raw seed lock root becomes the first digest of an output note
    name: `hash-hashable [leaf+& hash+lock]`. -/
def nameFirstDigest (lockRoot : Digest) : Digest :=
  (Hashable.pair (.leaf (.atom 0)) (.digest lockRoot)).hash

def nameHashable (name : Name) : Hashable :=
  .tuple [
    .digest name.lockRoot,
    .digest name.sourceHash,
    .leaf (.atom 0)]

def pkhHashable : NockchainTx.Canonical.V1.Pkh → Hashable :=
  NockchainTx.Canonical.V1.pkhHashable

def timHashable : NockchainTx.Canonical.V1.Tim → Hashable :=
  NockchainTx.Canonical.V1.timHashable

def lockPrimitiveHashable : LockPrimitive → Hashable :=
  NockchainTx.Canonical.V1.lockPrimitiveHashable

def spendConditionHashable : SpendCondition → Hashable :=
  NockchainTx.Canonical.V1.spendConditionHashable

def digestListHashable : List Digest → Hashable
  | [] => .leaf (.atom 0)
  | digest :: digests => .pair (.digest digest) (digestListHashable digests)

def merkleProofHashable (proof : MerkleProof) : Hashable :=
  .pair (.digest proof.root) (digestListHashable proof.path)

def lockMerkleProofHashable? : LockMerkleProof → Option Hashable
  | .full spendCondition axis proof => do
      let spendCondition ← spendConditionHashable spendCondition |>.hash?
      let merkleProof ← merkleProofHashable proof |>.hash?
      return .tuple [
        .leaf (.atom NockchainTx.Canonical.V1.fullTag),
        .digest spendCondition,
        .leaf (.atom axis),
        .digest merkleProof]
  | .stub spendCondition _axis proof => do
      let spendCondition ← spendConditionHashable spendCondition |>.hash?
      let merkleProof ← merkleProofHashable proof |>.hash?
      let sentinel : Digest := {
        limb0 := 1_988_594_973_584_463_658
        limb1 := 8_158_631_336_633_700_141
        limb2 := 2_161_567_007_650_232_260
        limb3 := 460_329_990_575_991_155
        limb4 := 8_368_574_252_173_164_961 }
      return .tuple [.digest spendCondition, .digest sentinel, .digest merkleProof]

def pkhSignatureHashable? : PkhSignature → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node (pkh, value) left right => do
      let pubkey ← Tip5.hashNoun? value.pubkey.noun
      let left ← pkhSignatureHashable? left
      let right ← pkhSignatureHashable? right
      return .tuple [
        .pair (.digest pkh) <|
          .pair (.digest pubkey) (.leaf value.signature.noun),
        left,
        right]

/-- Exact recursive `hashable:signature:v0`.  The public key is recursively TIP5-hashed, while
    the two-scalar Schnorr signature remains the leaf payload committed by the enclosing hash. -/
def legacySignatureHashable? : LegacySignature → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node (pubkey, signature) left right => do
      let pubkey ← Tip5.hashNoun? pubkey.noun
      let left ← legacySignatureHashable? left
      let right ← legacySignatureHashable? right
      return .tuple [
        .pair (.digest pubkey) (.leaf signature.noun),
        left,
        right]

/-! ### Exact V0 note hashing used by `%0` parent binding -/

def legacyPubkeysHashable? : ZSet NockchainTx.Canonical.V1.SchnorrPubkey → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node pubkey left right => do
      let pubkey ← Tip5.hashNoun? pubkey.noun
      let left ← legacyPubkeysHashable? left
      let right ← legacyPubkeysHashable? right
      return .tuple [.digest pubkey, left, right]

def legacyLockHashable? (lock : LegacyLock) : Option Hashable := do
  let pubkeys ← legacyPubkeysHashable? lock.pubkeys
  return .pair (.leaf (.atom lock.threshold)) pubkeys

def legacyTimelockRangeHashable (range : LegacyTimelockRange) : Hashable :=
  .pair (optionalNatHashable range.min) (optionalNatHashable range.max)

def legacyTimelockIntentHashable (intent : LegacyTimelockIntent) : Hashable :=
  .pair (.leaf (.atom 0)) <| .pair
    (legacyTimelockRangeHashable intent.absolute)
    (legacyTimelockRangeHashable intent.relative)

def legacyTimelockHashable : LegacyTimelock → Hashable
  | none => .leaf (.atom 0)
  | some intent => legacyTimelockIntentHashable intent

/-- Exact `hashable:nnote:v0`: the nested note head and tail are retained, and the timelock,
    name, lock, and source are independently hashed before entering the outer tree. -/
def legacyNoteHashable? (note : LegacyNote) : Option Hashable := do
  let timelock ← (legacyTimelockHashable note.timelock).hash?
  let name ← (nameHashable note.name).hash?
  let lock ← legacyLockHashable? note.lock >>= Hashable.hash?
  let source ← (sourceHashable note.source).hash?
  return .pair
    (.tuple [
      .leaf (.atom note.version),
      .leaf (.atom note.originPage),
      .digest timelock])
    (.tuple [
      .digest name,
      .digest lock,
      .digest source,
      .leaf (.atom note.assets)])

def legacyNoteDigest? (note : LegacyNote) : Option Digest :=
  legacyNoteHashable? note >>= Hashable.hash?

/-! ### Exact outer-V0 transaction and signature preimages -/

/-- Hoon `hashable-unit:source:v0`.  The unit cell is retained in the signing preimage; its
    payload is not replaced by a digest at this layer. -/
def legacyOptionalSourceHashable : Option Source → Hashable
  | none => .leaf (.atom 0)
  | some source => .pair (.leaf (.atom 0)) (sourceHashable source)

/-- Exact `hashable:seed:v0`.  `outputSource` is deliberately absent to break the cycle between
    an output note's source and the transaction identifier that creates it. -/
def legacySeedHashable? (seed : LegacySeed) : Option Hashable := do
  let recipient ← legacyLockHashable? seed.recipient
  return .tuple [
    recipient,
    legacyTimelockHashable seed.timelockIntent,
    .leaf (.atom seed.gift),
    .digest seed.parentHash]

/-- Exact `sig-hashable:seed:v0`.  Unlike the transaction-ID preimage, this commits to the
    optional output-source constraint that the signer authorizes. -/
def legacySeedSignatureHashable? (seed : LegacySeed) : Option Hashable := do
  let recipient ← legacyLockHashable? seed.recipient
  return .tuple [
    legacyOptionalSourceHashable seed.outputSource,
    recipient,
    legacyTimelockHashable seed.timelockIntent,
    .leaf (.atom seed.gift),
    .digest seed.parentHash]

def legacySeedsHashable? : LegacySeeds → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node seed left right => do
      let seed ← legacySeedHashable? seed
      let left ← legacySeedsHashable? left
      let right ← legacySeedsHashable? right
      return .tuple [seed, left, right]

def legacySeedsSignatureHashable? : LegacySeeds → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node seed left right => do
      let seed ← legacySeedSignatureHashable? seed
      let left ← legacySeedsSignatureHashable? left
      let right ← legacySeedsSignatureHashable? right
      return .tuple [seed, left, right]

/-- Exact hashable encoding of the V0 optional-signature unit.  Keeping this match outside the
    caller's `do` continuation also makes the intended unit boundary explicit to Lean's parser. -/
def legacyOptionalSignatureHashable? : Option LegacySignature → Option Hashable
  | none => some (.leaf (.atom 0))
  | some signature => do
      let signature ← legacySignatureHashable? signature
      return .pair (.leaf (.atom 0)) signature

/-- Exact `hashable:spend:v0`, including the Hoon unit encoding around an optional signature. -/
def legacySpendHashable? (spend : LegacySpend) : Option Hashable := do
  let signature ← legacyOptionalSignatureHashable? spend.signature
  let seeds ← legacySeedsHashable? spend.seeds
  return .tuple [signature, seeds, .leaf (.atom spend.fee)]

/-- Hoon `sig-hash:spend:v0`: signatures authorize the source-sensitive seed tree and fee, but
    cannot circularly sign themselves. -/
def legacySpendSignatureDigest? (spend : LegacySpend) : Option Digest := do
  let seeds ← legacySeedsSignatureHashable? spend.seeds
  (Hashable.pair seeds (.leaf (.atom spend.fee))).hash?

def legacyInputHashable? (input : LegacyInput) : Option Hashable := do
  let note ← legacyNoteHashable? input.note
  let spend ← legacySpendHashable? input.spend
  return .pair note spend

/-- Exact recursive `hashable:inputs:v0`.  The retained z-map shape and both key and value
    hashables are part of the transaction-ID preimage. -/
def legacyInputsHashable? : LegacyInputs → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node (name, input) left right => do
      let input ← legacyInputHashable? input
      let left ← legacyInputsHashable? left
      let right ← legacyInputsHashable? right
      return .tuple [
        .pair (nameHashable name) input,
        left,
        right]

/-- Exact preimage of `compute-id:raw-tx:v0`.  The stored identifier is intentionally absent. -/
def legacyRawTxIdHashable? (raw : LegacyRawTx) : Option Hashable := do
  let inputs ← legacyInputsHashable? raw.inputs
  return .tuple [
    inputs,
    legacyTimelockRangeHashable raw.timelockRange,
    .leaf (.atom raw.totalFees)]

def legacyRawTxComputedId? (raw : LegacyRawTx) : Option Digest :=
  legacyRawTxIdHashable? raw >>= Hashable.hash?

/-- The exact `check-field` and `check-id` fragment of `validate:raw-tx:v0`. -/
def legacyRawTxIdValid (raw : LegacyRawTx) : Bool :=
  raw.id.based Tip5.prime && legacyRawTxComputedId? raw == some raw.id

def noteDataHashable : NoteData → Hashable
  | .empty => .leaf (.atom 0)
  | .node (key, value) left right =>
      .tuple [
        .pair (.leaf (.atom key)) (.ofNoun value),
        noteDataHashable left,
        noteDataHashable right]

def seedHashable? (seed : Seed) : Option Hashable := do
  let noteData ← (noteDataHashable seed.noteData).hash?
  return .tuple [
    .digest seed.lockRoot,
    .digest noteData,
    .leaf (.atom seed.gift),
    .digest seed.parentHash]

def seedsHashable? : Seeds → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node seed left right => do
      let seed ← seedHashable? seed
      let left ← seedsHashable? left
      let right ← seedsHashable? right
      return .tuple [seed, left, right]

/-- Rebuild the Hoon seed z-set after stripping every optional output-source constraint.  This is
    the concrete `turn tap` + `gas:z-in` boundary used by `tx::build-outputs`. -/
def canonicalNormalizedSeeds? (seeds : List Seed) : Option Seeds :=
  NockchainTx.Canonical.V1.ZTree.gasSet? NockchainTx.Canonical.V1.seedNoun .empty
    (seeds.map NockchainTx.Canonical.V1.Seed.normalized)

/-- Exact `new-v1:nname` last-component digest for a source value. -/
def sourceNameDigest? (source : Source) : Option Digest :=
  (.tuple [
    .leaf (.atom 0),
    sourceHashable source,
    .leaf (.atom 0)] : Hashable).hash?

def derivedSourceNameDigest? (seedSetDigest : Digest) : Option Digest :=
  sourceNameDigest? { hash := seedSetDigest, isCoinbase := false }

/-- Complete concrete source-name derivation from an arbitrary canonical-seed contribution list:
    normalize, canonicalize/deduplicate as a z-set, hash the exact tree, then domain-separate the
    resulting non-coinbase source. -/
def derivedSourceHash? (seeds : List Seed) : Option Digest := do
  let normalized ← canonicalNormalizedSeeds? seeds
  let seedSetDigest ← seedsHashable? normalized >>= Hashable.hash?
  derivedSourceNameDigest? seedSetDigest

/-- Reconstruct a canonical note-data z-map from the semantic transaction-order projection.  A
    duplicate key is rejected because such note data cannot pass current V1 structural validation. -/
def noteDataFromSemantic? (data : NockchainTx.V1.NoteData) : Option NoteData :=
  if data.keys.Nodup then
    NockchainTx.Canonical.V1.ZTree.gasSet? (fun entry : Nat × Nock.Noun => .atom entry.1)
      .empty (data.map fun entry => (entry.key, entry.value))
  else
    none

def seedFromSemantic? (seed : NockchainTx.V1.Seed) : Option Seed := do
  return {
    outputSource := seed.outputSource
    lockRoot := seed.lockRoot
    noteData := ← noteDataFromSemantic? seed.noteData
    gift := seed.gift
    parentHash := seed.parentHash }

/-- Concrete source-name derivation at the semantic `Parameters` boundary. -/
def semanticDerivedSourceHash? (seeds : List NockchainTx.V1.Seed) : Option Digest := do
  let canonicalSeeds ← seeds.mapM seedFromSemantic?
  derivedSourceHash? canonicalSeeds

/-- Total consensus parameter operation. Zero is a fallback for inputs outside the checked
    derivation's domain. `SourceHashDefinedness` proves it is unreachable after acceptance under
    the source field modulus and note-data size configuration. -/
def semanticDerivedSourceHash (seeds : List NockchainTx.V1.Seed) : Digest :=
  (semanticDerivedSourceHash? seeds).getD 0

def withConcreteDerivedSourceHash (params : NockchainTx.V1.Parameters) :
    NockchainTx.V1.Parameters :=
  { params with derivedSourceHash := semanticDerivedSourceHash }

/-! ### Spend-1 signing digest -/

def optionalSourceHashable : Option Source → Hashable
  | none => .leaf (.atom 0)
  | some source => .pair (.leaf (.atom 0)) (sourceHashable source)

/-- Unlike transaction-ID seed hashing, the signing preimage commits to `outputSource`. -/
def seedSignatureHashable? (seed : Seed) : Option Hashable := do
  let noteData ← (noteDataHashable seed.noteData).hash?
  return .tuple [
    optionalSourceHashable seed.outputSource,
    .digest seed.lockRoot,
    .digest noteData,
    .leaf (.atom seed.gift),
    .digest seed.parentHash]

def seedsSignatureHashable? : Seeds → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node seed left right => do
      let seed ← seedSignatureHashable? seed
      let left ← seedsSignatureHashable? left
      let right ← seedsSignatureHashable? right
      return .tuple [seed, left, right]

/-- Hoon `sig-hash:spend-1`: TIP5 of the signing seed tree paired with the fee. -/
def spend1SignatureDigest? (spend : NockchainTx.Canonical.V1.Spend1) : Option Digest := do
  let seeds ← seedsSignatureHashable? spend.seeds
  (Hashable.pair seeds (Hashable.leaf (.atom spend.fee))).hash?

/-- Hoon `sig-hash:spend-0` uses the same seed-and-fee signing preimage as `%1`. -/
def spend0SignatureDigest? (spend : NockchainTx.Canonical.V1.Spend0) : Option Digest := do
  let seeds ← seedsSignatureHashable? spend.seeds
  (Hashable.pair seeds (Hashable.leaf (.atom spend.fee))).hash?

def haxHashable : ZMap Digest Noun → Hashable
  | .empty => .leaf (.atom 0)
  | .node (hash, value) left right =>
      .tuple [
        .pair (.digest hash) (.ofNoun value),
        haxHashable left,
        haxHashable right]

def witnessHashable? (witness : Witness) : Option Hashable := do
  let lockMerkleProof ← NockchainTx.Canonical.V1.lockMerkleProof? witness.lockMerkleProof
  let lockMerkleProof ← lockMerkleProofHashable? lockMerkleProof >>= Hashable.hash?
  let pkhSignature ← NockchainTx.Canonical.V1.pkhSignature? witness.pkhSignature
  let pkhSignature ← pkhSignatureHashable? pkhSignature >>= Hashable.hash?
  let hax ← (haxHashable witness.hax).hash?
  return .tuple [
    .digest lockMerkleProof,
    .digest pkhSignature,
    .digest hax,
    .leaf (.atom 0)]

def spendHashable? : Spend → Option Hashable
  | .legacy spend => do
      let signature ← legacySignatureHashable? spend.signature
      let seeds ← seedsHashable? spend.seeds
      return .pair (.leaf (.atom 0)) <| .tuple [
        signature,
        seeds,
        .leaf (.atom spend.fee)]
  | .witness spend => do
      let witness ← witnessHashable? spend.witness
      let seeds ← seedsHashable? spend.seeds
      return .pair (.leaf (.atom 1)) <| .tuple [
        witness,
        seeds,
        .leaf (.atom spend.fee)]

def spendsHashable? : Spends → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node (name, spend) left right => do
      let spend ← spendHashable? spend
      let left ← spendsHashable? left
      let right ← spendsHashable? right
      return .tuple [
        .pair (nameHashable name) spend,
        left,
        right]

def rawTxHashable? (raw : RawTx) : Option Hashable := do
  let spends ← spendsHashable? raw.spends
  return .pair (.leaf (.atom 1)) spends

def rawTxDigest? (raw : RawTx) : Option Digest :=
  (rawTxHashable? raw).bind Tip5.Hashable.hash?

end Tip5Tx
end NockchainTx

