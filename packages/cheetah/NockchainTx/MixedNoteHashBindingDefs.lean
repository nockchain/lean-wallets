-- Split from NockchainTx/MixedNoteHashBinding.lean (Nock Pure, Apache-2.0): definitions only, Mathlib-free. No def changed except that `private` was dropped from helper defs the proof module also uses. See NOTICE.

import NockchainTx.NoteHashBindingDefs

/-
Checked V0/V1 note hashing and finite collision reduction. Legacy canonical representatives
retain timelock/source and the public-key tree until hashing; no reconstruction from the
lossy semantic projection or global TIP5 injectivity is assumed.
-/
namespace NockchainTx.Tip5Tx
open Nock Tip5

/-- Expose the public-key noun hashes cached by the legacy z-set encoding. -/
def legacyPubkeysBindingTree : ZSet Canonical.V1.SchnorrPubkey → Hashable
  | .empty => .leaf (.atom 0)
  | .node key left right =>
      .tuple [.leaf key.noun, legacyPubkeysBindingTree left, legacyPubkeysBindingTree right]

def legacyLockBindingTree (lock : LegacyLock) : Hashable :=
  .pair (.leaf (.atom lock.threshold)) (legacyPubkeysBindingTree lock.pubkeys)

/-- Expand every cached layer in the exact nested V0 note encoding. -/
def legacyNoteBindingTree (note : LegacyNote) : Hashable :=
  .pair (.tuple [.leaf (.atom 0), .leaf (.atom note.originPage), legacyTimelockHashable note.timelock])
    (.tuple [nameHashable note.name, legacyLockBindingTree note.lock,
      sourceHashable note.source, .leaf (.atom note.assets)])

def mixedNoteDigest? : Canonical.V1.VersionedNote → Option V1.Digest
  | .legacy note => legacyNoteDigest? note
  | .witness note => currentNoteDigest? note

def mixedNoteBindingTree : Canonical.V1.VersionedNote → Hashable
  | .legacy note => legacyNoteBindingTree note
  | .witness note => currentNoteBindingTree note

/-- Executable input-domain invariant: field bounds on the expanded encoding, plus the
    explicit V1 version tag. This checks no cryptographic collision property. -/
def mixedNoteHashDomain (note : Canonical.V1.VersionedNote) : Bool :=
  (mixedNoteBindingTree note).based && match note with
    | .legacy _ => true
    | .witness note => note.version == 1

/-- Checked finite table for both input-note versions, sharing the V1 adapter machinery. -/
def mixedNoteHashes? (notes : List Canonical.V1.VersionedNote) : Option (List (V1.Note × V1.Digest)) :=
  NoteHashTable.build? Canonical.V1.versionedNoteToSemantic mixedNoteDigest? notes

def mixedNoteHash? (table : List (V1.Note × V1.Digest)) (note : V1.Note) : Option V1.Digest :=
  NoteHashTable.lookup? table note

def mixedNoteHash (table : List (V1.Note × V1.Digest)) (note : V1.Note) : V1.Digest :=
  (mixedNoteHash? table note).getD 0

def mixedNoteHashesCover (table : List (V1.Note × V1.Digest)) (scope : List V1.Note) : Bool :=
  scope.all fun note => (mixedNoteHash? table note).isSome

end NockchainTx.Tip5Tx

