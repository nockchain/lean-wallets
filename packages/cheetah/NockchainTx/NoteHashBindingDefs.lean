-- Split from NockchainTx/NoteHashBinding.lean (Nock Pure, Apache-2.0): definitions only, Mathlib-free. No def changed except that `private` was dropped from helper defs the proof module also uses. See NOTICE.

import NockchainTx.Tip5TxDefs

/-
Concrete V1 note hashing on a finite, explicitly covered input domain. The canonical
representatives retain metadata shape; no global hash injectivity or semantic reconstruction
is assumed. The checked table machinery is shared with MixedNoteHashBinding; the original
V1 adapter remains a specialization, with legacy and cross-version binding proved there.
-/
namespace NockchainTx.Tip5Tx
open Nock Tip5

/-- Checked transcription of `nnote-1.hashable` and `nnote-1.hash`. The source mold fixes
    version 1; reject manually constructed records outside that mold as well. -/
def currentNoteDigest? (note : Canonical.V1.Note) : Option V1.Digest := do
  if note.version != 1 then none else do
    let name ← (nameHashable note.name).hash?
    let data ← (noteDataHashable note.noteData).hash?
    (Hashable.tuple [.leaf (.atom 1), .leaf (.atom note.originPage),
      .digest name, .digest data, .leaf (.atom note.assets)]).hash?

/-- Expand both cached hashes so the transcript includes all primitive calls. -/
def currentNoteBindingTree (note : Canonical.V1.Note) : Hashable :=
  .tuple [.leaf (.atom 1), .leaf (.atom note.originPage),
    nameHashable note.name, noteDataHashable note.noteData, .leaf (.atom note.assets)]

/-! ## Shared checked finite table, independent of the canonical representation -/

namespace NoteHashTable
variable {α : Type} (project : α → V1.Note) (digest? : α → Option V1.Digest)

def entries? (notes : List α) : Option (List (V1.Note × V1.Digest)) :=
  notes.mapM fun note => (digest? note).map fun digest =>
    (project note, digest)

/-- Checked lookup exposes absence rather than treating the total adapter's default as a hash. -/
def lookup? (table : List (V1.Note × V1.Digest)) (note : V1.Note) : Option V1.Digest :=
  (table.find? (fun entry => entry.1 == note)).map (·.2)

/-- Reject ambiguous projections: all representatives of the same semantic note must have
    the same checked digest. Identical repeated notes are allowed, including across states. -/
def build? (notes : List α) : Option (List (V1.Note × V1.Digest)) := do
  let table ← entries? project digest? notes
  if table.all (fun entry => lookup? table entry.1 == some entry.2) then some table else none

/-- Total adapter for `V1.Parameters.noteHash`; binding theorems exclude this fallback by coverage. -/
def lookup (table : List (V1.Note × V1.Digest)) (note : V1.Note) : V1.Digest :=
  (lookup? table note).getD 0

/-- Executable finite-domain coverage check; it does not assert collision freedom. -/
def covers (table : List (V1.Note × V1.Digest)) (scope : List V1.Note) : Bool :=
  scope.all fun note => (lookup? table note).isSome

end NoteHashTable

/-- The original V1 API specializes the shared checked table. -/
def currentNoteHashes? (notes : List Canonical.V1.Note) : Option (List (V1.Note × V1.Digest)) :=
  NoteHashTable.build? Canonical.V1.noteToSemantic currentNoteDigest? notes

def currentNoteHash? (table : List (V1.Note × V1.Digest)) (note : V1.Note) : Option V1.Digest :=
  NoteHashTable.lookup? table note

def currentNoteHash (table : List (V1.Note × V1.Digest)) (note : V1.Note) : V1.Digest :=
  (currentNoteHash? table note).getD 0

def currentNoteHashesCover (table : List (V1.Note × V1.Digest)) (scope : List V1.Note) : Bool :=
  scope.all fun note => (currentNoteHash? table note).isSome

end NockchainTx.Tip5Tx

