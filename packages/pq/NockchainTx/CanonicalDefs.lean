-- Split from NockchainTx/Canonical.lean (Nock Pure, Apache-2.0): definitions only, Mathlib-free. Definitions are unchanged except that `private` was dropped from helper defs the proof module also uses and the binders of `hMapPayload?` were made explicit (see the "Modified from the original" line below and NOTICE).

import Nock.Jam
import NockchainTx.Tip5Defs
import NockchainTx.LegacyV0Defs

/-
# Canonical Nockchain transaction nouns

Typed projections for the byte-level mixed V0/V1 fixture boundary. `Nock.Jam` owns serialization;
this module recognizes V0/V1 notes, the V1 transaction, spend, witness, hashlock, seed, source,
name, z-tree, digest-keyed h-tree, accumulator, and result shapes justified by the pinned Hoon
schemas. It also provides exact decoders for
the cryptographic hash inputs retained as nouns by the semantic witness: lock-Merkle proofs, spend
conditions, pubkeys, and PKH signatures. Canonical z-map/set and h-map decoders additionally
enforce their Hoon `apt` search-order and heap-order predicates.
-/
-- Modified from the original: ported from Lean/Mathlib v4.31 to v4.35 (proof scripts only; hMapPayload? binders made explicit: {κ υ : Type u_1}, same universe the auto-bound variables forced).

namespace NockchainTx.Canonical

open Nock

/-- Decode a proper Hoon list terminated by atom zero. -/
def properList? : Noun → Option (List Noun)
  | .atom 0 => some []
  | .cell head tail => (properList? tail).map (head :: ·)
  | .atom _ => none

/-- Does a noun contain this atom?  Used for schema-level fixture observations only. -/
def containsAtom (value : Nat) : Noun → Bool
  | .atom candidate => candidate == value
  | .cell head tail => containsAtom value head || containsAtom value tail

/-- Five-field digest tuple used by current V1 names and transaction IDs. -/
def digest? : Noun → Option (List Nat)
  | .cell (.atom a) (.cell (.atom b) (.cell (.atom c) (.cell (.atom d) (.atom e)))) =>
      some [a, b, c, d, e]
  | _ => none

structure NoteV1 where
  version : Nat
  originPage : Nat
  name : Noun
  noteData : Noun
  assets : Nat
deriving Repr, DecidableEq

/-- Decode the five-field right-associated V1 note noun. -/
def noteV1? : Noun → Option NoteV1
  | .cell (.atom version)
      (.cell (.atom originPage) (.cell name (.cell noteData (.atom assets)))) =>
      some { version, originPage, name, noteData, assets }
  | _ => none

def noteListV1? (noun : Noun) : Option (List NoteV1) := do
  let notes ← properList? noun
  notes.mapM noteV1?

structure RawTxEnvelope where
  version : Nat
  id : List Nat
  spends : Noun
deriving Repr, DecidableEq

/-- Decode `[version id spends]`, leaving the z-map of spends structurally intact. -/
def rawTxEnvelope? : Noun → Option RawTxEnvelope
  | .cell (.atom version) (.cell id spends) => do
      let limbs ← digest? id
      return { version, id := limbs, spends }
  | _ => none

structure TaggedSix where
  tag : Nat
  values : List Nat
deriving Repr, DecidableEq

/-- Decode the legacy six-value word-count oracle envelope at the anchor. -/
def taggedSix? : Noun → Option TaggedSix
  | .cell (.atom tag)
      (.cell (.atom a) (.cell (.atom b) (.cell (.atom c)
        (.cell (.atom d) (.cell (.atom e) (.atom f)))))) =>
      some { tag, values := [a, b, c, d, e, f] }
  | _ => none

/-- Decode the list of `[name hash]` entries used by the spend-1 signature-hash oracle. -/
def namedHashes? (noun : Noun) : Option (List (Noun × List Nat)) := do
  let entries ← properList? noun
  entries.mapM fun entry =>
    match entry with
    | .cell name hash => do
        let limbs ← digest? hash
        return (name, limbs)
    | _ => none

/-! ## Exact V1 transaction tree schema -/

namespace V1

open NockchainTx.V1

/-- Structural representation shared by current `z-map` and `z-set` nouns.  Keeping the branches
    is essential: their traversal order participates in transaction hashing and seed merging. -/
inductive ZTree (α : Type) where
  | empty
  | node (value : α) (left right : ZTree α)
deriving Repr, DecidableEq

namespace ZTree

/-- Membership by the consensus noun key rather than the Lean payload representation.  This is
    the extensional notion relevant to Hoon `z-set`, whose equality test is noun equality. -/
def HasKey (valueNoun : α → Noun) (key : Noun) : ZTree α → Prop
  | .empty => False
  | .node value left right =>
      key = valueNoun value ∨ HasKey valueNoun key left ∨ HasKey valueNoun key right

def size : ZTree α → Nat
  | .empty => 0
  | .node _ left right => 1 + left.size + right.size

/-- Exact order of `~(tap z-by ...)` and `~(tap z-in ...)` in `hoon/common/zoon.hoon`:
    right subtree, root, then left subtree. -/
def tapAcc : ZTree α → List α → List α
  | .empty, acc => acc
  | .node value left right, acc => right.tapAcc (value :: left.tapAcc acc)

def tap (tree : ZTree α) : List α := tree.tapAcc []

/-- Leaf count of Hoon's `rep z-by` reduction when each map payload contributes `payloadWords`.
    `rep` folds every payload into one product ending in a single null atom, so treap shape drops
    out of this count. -/
def repWordCount (payloadWords : α → Nat) (tree : ZTree α) : Nat :=
  (tree.tap.map payloadWords).sum + 1

/-- Leaf count of the encoded z-tree noun itself.  Each node contributes its payload and every
    binary tree with `size` nodes contributes `size + 1` null-branch atoms. -/
def nounWordCount (payloadWords : α → Nat) (tree : ZTree α) : Nat :=
  (tree.tap.map payloadWords).sum + tree.size + 1

/-- Order currently exposed by Nockchain Rust's owned `ZTree::into_outputs`.  It is intentionally
    named separately from Hoon `tap`; transaction semantics use `tap`. -/
def rustEntries : ZTree α → List α
  | .empty => []
  | .node value left right => value :: left.rustEntries ++ right.rustEntries

/-- Re-encode a retained z-tree without changing its consensus-significant branch shape. -/
def toNoun (valueNoun : α → Noun) : ZTree α → Noun
  | .empty => .atom 0
  | .node value left right =>
      .cell (valueNoun value) (.cell (left.toNoun valueNoun) (right.toNoun valueNoun))

end ZTree

abbrev ZMap (κ υ : Type) := ZTree (κ × υ)
abbrev ZSet (α : Type) := ZTree α

/-- Strictly decode `[payload left right]` nodes with atom-zero as the only empty marker. -/
def zTree? (payload? : Noun → Option α) : Noun → Option (ZTree α)
  | .atom 0 => some .empty
  | .atom _ => none
  | .cell payload (.cell left right) => do
      let value ← payload? payload
      let leftTree ← zTree? payload? left
      let rightTree ← zTree? payload? right
      return .node value leftTree rightTree
  | .cell _ (.atom _) => none
termination_by noun => noun.size
decreasing_by
  all_goals
    simp [Noun.size]
    omega

def zMap? (key? : Noun → Option κ) (value? : Noun → Option υ) (noun : Noun) :
    Option (ZMap κ υ) :=
  zTree? (fun payload =>
    match payload with
    | .cell key value => return (← key? key, ← value? value)
    | _ => none) noun

def zSet? (value? : Noun → Option α) (noun : Noun) : Option (ZSet α) :=
  zTree? value? noun

/-! ### Canonical z-tree ordering -/

/-- Extract the ordering key from a structurally valid z-tree root. -/
def zTreeRootKey? (key? : Noun → Option Noun) : Noun → Option (Option Noun)
  | .atom 0 => some none
  | .cell payload (.cell _ _) => return some (← key? payload)
  | _ => none

/-- Strict form of Hoon's weak `gor-tip`/`mor-tip` orders. `apt` explicitly combines each weak
    comparison with noun inequality. -/
def strictOrder? (order? : Noun → Noun → Option Bool) (left right : Noun) : Option Bool := do
  return (← order? left right) && left != right

/-- Exact recursive bounds-and-heap check shared by `apt:z-by` and `apt:z-in` in
    `hoon/common/zoon.hoon`. `lower`/`upper` are search-order bounds; direct children must also be
    strictly below their parent in `mor-tip` priority. -/
def zTreeAptBounds? (key? : Noun → Option Noun) :
    Option Noun → Option Noun → Noun → Option Bool
  | _, _, .atom 0 => some true
  | lower, upper, .cell payload (.cell left right) => do
      let key ← key? payload
      let lowerOkay ← match lower with
        | none => some true
        | some lowerKey => strictOrder? NockchainTx.Tip5.gorTip? lowerKey key
      let upperOkay ← match upper with
        | none => some true
        | some upperKey => strictOrder? NockchainTx.Tip5.gorTip? key upperKey
      let leftRoot ← zTreeRootKey? key? left
      let leftHeapOkay ← match leftRoot with
        | none => some true
        | some leftKey => strictOrder? NockchainTx.Tip5.morTip? key leftKey
      let rightRoot ← zTreeRootKey? key? right
      let rightHeapOkay ← match rightRoot with
        | none => some true
        | some rightKey => strictOrder? NockchainTx.Tip5.morTip? key rightKey
      let leftOkay ← zTreeAptBounds? key? lower (some key) left
      let rightOkay ← zTreeAptBounds? key? (some key) upper right
      return lowerOkay && upperOkay && leftHeapOkay && rightHeapOkay && leftOkay && rightOkay
  | _, _, _ => none
termination_by _ _ noun => noun.size
decreasing_by
  all_goals
    simp [Noun.size]
    omega

def zTreeApt? (key? : Noun → Option Noun) (noun : Noun) : Option Bool :=
  zTreeAptBounds? key? none none noun

def zMapKeyNoun? : Noun → Option Noun
  | .cell key _ => some key
  | _ => none

/-- Decode a z-map only when its raw key tree satisfies Hoon's `apt:z-by` mold predicate. -/
def zMapApt? (key? : Noun → Option κ) (value? : Noun → Option υ) (noun : Noun) :
    Option (ZMap κ υ) := do
  if ← zTreeApt? zMapKeyNoun? noun then
    zMap? key? value? noun
  else
    none

/-- Decode a z-set only when its raw item tree satisfies Hoon's `apt:z-in` mold predicate. -/
def zSetApt? (value? : Noun → Option α) (noun : Noun) : Option (ZSet α) := do
  if ← zTreeApt? some noun then zSet? value? noun else none

namespace ZTree

/-- Typed form of canonical `z-set` validity. Search ordering and heap priority are stated against
    every descendant, which is equivalent to Hoon's direct-child `apt` checks by transitivity and
    makes the rotation boundary explicit. -/
def ValidTreap (valueNoun : α → Noun) : ZTree α → Prop
  | .empty => True
  | .node value left right =>
      ValidTreap valueNoun left ∧
      ValidTreap valueNoun right ∧
      (∀ ⦃key⦄, HasKey valueNoun key left →
        strictOrder? NockchainTx.Tip5.gorTip? key (valueNoun value) = some true) ∧
      (∀ ⦃key⦄, HasKey valueNoun key right →
        strictOrder? NockchainTx.Tip5.gorTip? (valueNoun value) key = some true) ∧
      (∀ ⦃key⦄, HasKey valueNoun key left →
        strictOrder? NockchainTx.Tip5.morTip? (valueNoun value) key = some true) ∧
      (∀ ⦃key⦄, HasKey valueNoun key right →
        strictOrder? NockchainTx.Tip5.morTip? (valueNoun value) key = some true)

def lowerBoundCheck? (lower : Option Noun) (key : Noun) : Option Bool :=
  match lower with
  | none => some true
  | some lowerKey => strictOrder? NockchainTx.Tip5.gorTip? lowerKey key

def upperBoundCheck? (upper : Option Noun) (key : Noun) : Option Bool :=
  match upper with
  | none => some true
  | some upperKey => strictOrder? NockchainTx.Tip5.gorTip? key upperKey

def rootHeapCheck? (valueNoun : α → Noun) (root : Noun) : ZTree α → Option Bool
  | .empty => some true
  | .node value _ _ => strictOrder? NockchainTx.Tip5.morTip? root (valueNoun value)

/-- Executable transcription of Hoon `put:z-in`, parameterized by the exact noun used for set
    equality and `gor-tip`/`mor-tip` ordering.  Comparator failure is explicit because TIP5 noun
    ordering is defined only for field-based inputs. -/
def putSet? (valueNoun : α → Noun) (value : α) : ZTree α → Option (ZTree α)
  | .empty => some (.node value .empty .empty)
  | .node current left right =>
      if valueNoun value = valueNoun current then
        some (.node current left right)
      else do
        if ← NockchainTx.Tip5.gorTip? (valueNoun value) (valueNoun current) then
          match ← left.putSet? valueNoun value with
          | .empty => none
          | .node child childLeft childRight =>
              if ← NockchainTx.Tip5.morTip? (valueNoun current) (valueNoun child) then
                return .node current (.node child childLeft childRight) right
              else
                return .node child childLeft (.node current childRight right)
        else
          match ← right.putSet? valueNoun value with
          | .empty => none
          | .node child childLeft childRight =>
              if ← NockchainTx.Tip5.morTip? (valueNoun current) (valueNoun child) then
                return .node current left (.node child childLeft childRight)
              else
                return .node child (.node current left childLeft) childRight

/-- Hoon `gas:z-in`: insert a list from head to tail into an existing canonical set tree. -/
def gasSet? (valueNoun : α → Noun) : ZTree α → List α → Option (ZTree α)
  | tree, [] => some tree
  | tree, value :: values => do
      let tree ← tree.putSet? valueNoun value
      tree.gasSet? valueNoun values

end ZTree

def atom? : Noun → Option Nat
  | .atom value => some value
  | .cell _ _ => none

def digest? : Noun → Option Digest
  | .cell (.atom a) (.cell (.atom b) (.cell (.atom c) (.cell (.atom d) (.atom e)))) =>
      some { limb0 := a, limb1 := b, limb2 := c, limb3 := d, limb4 := e }
  | _ => none

/-- Hoon booleans encode `%.y` as zero and `%.n` as one. -/
def hoonBool? : Noun → Option Bool
  | .atom 0 => some true
  | .atom 1 => some false
  | _ => none

def source? : Noun → Option Source
  | .cell hash bool => return { hash := ← digest? hash, isCoinbase := ← hoonBool? bool }
  | _ => none

def digestNoun (digest : Digest) : Noun :=
  .cell (.atom digest.limb0) <| .cell (.atom digest.limb1) <|
    .cell (.atom digest.limb2) <| .cell (.atom digest.limb3) (.atom digest.limb4)

def sourceNoun (source : Source) : Noun :=
  .cell (digestNoun source.hash) (.atom (if source.isCoinbase then 0 else 1))

def unit? (value? : Noun → Option α) : Noun → Option (Option α)
  | .atom 0 => some none
  | .cell (.atom 0) value => return some (← value? value)
  | _ => none

def name? : Noun → Option Name
  | .cell first (.cell last (.atom 0)) =>
      return { lockRoot := ← digest? first, sourceHash := ← digest? last }
  | _ => none

def nameNoun (name : Name) : Noun :=
  .cell (digestNoun name.lockRoot) (.cell (digestNoun name.sourceHash) (.atom 0))

abbrev NoteData := ZMap Nat Noun

def noteData? (noun : Noun) : Option NoteData :=
  zMapApt? atom? some noun

structure Note where
  version : Nat
  originPage : Nat
  name : Name
  noteData : NoteData
  assets : Nat
deriving Repr, DecidableEq

def note? : Noun → Option Note
  | .cell (.atom 1)
      (.cell (.atom originPage) (.cell name (.cell noteData (.atom assets)))) =>
      return {
        version := 1
        originPage
        name := ← name? name
        noteData := ← noteData? noteData
        assets }
  | _ => none

def noteList? (noun : Noun) : Option (List Note) := do
  let notes ← properList? noun
  notes.mapM note?

structure Seed where
  outputSource : Option Source
  lockRoot : Digest
  noteData : NoteData
  gift : Nat
  parentHash : Digest
deriving Repr, DecidableEq

namespace Seed

/-- Hoon output-name derivation strips the optional declared output source before rebuilding the
    canonical seed set. -/
def normalized (seed : Seed) : Seed := { seed with outputSource := none }

end Seed

def noteDataNoun (data : NoteData) : Noun :=
  data.toNoun fun (key, value) => .cell (.atom key) value

def optionalSourceNoun : Option Source → Noun
  | none => .atom 0
  | some source => .cell (.atom 0) (sourceNoun source)

/-- Exact noun used as the item key of Hoon's V1 seed z-set. -/
def seedNoun (seed : Seed) : Noun :=
  .cell (optionalSourceNoun seed.outputSource) <|
    .cell (digestNoun seed.lockRoot) <|
      .cell (noteDataNoun seed.noteData) <|
        .cell (.atom seed.gift) (digestNoun seed.parentHash)

def seed? : Noun → Option Seed
  | .cell outputSource
      (.cell lockRoot (.cell noteData (.cell (.atom gift) parentHash))) =>
      return {
        outputSource := ← unit? source? outputSource
        lockRoot := ← digest? lockRoot
        noteData := ← noteData? noteData
        gift
        parentHash := ← digest? parentHash }
  | _ => none

abbrev Seeds := ZSet Seed

def seeds? (noun : Noun) : Option Seeds := zSetApt? seed? noun

/-! ## Cryptographic witness hashable schemas -/

structure Belt6 where
  limb0 : Nat
  limb1 : Nat
  limb2 : Nat
  limb3 : Nat
  limb4 : Nat
  limb5 : Nat
deriving Repr, DecidableEq

namespace Belt6

def based (bound : Nat) (value : Belt6) : Bool :=
  [value.limb0, value.limb1, value.limb2, value.limb3, value.limb4, value.limb5].all
    (· < bound)

def noun (value : Belt6) : Noun :=
  .cell (.atom value.limb0) <| .cell (.atom value.limb1) <|
    .cell (.atom value.limb2) <| .cell (.atom value.limb3) <|
      .cell (.atom value.limb4) (.atom value.limb5)

end Belt6

def belt6? : Noun → Option Belt6
  | .cell (.atom a) (.cell (.atom b) (.cell (.atom c)
      (.cell (.atom d) (.cell (.atom e) (.atom f))))) =>
      some { limb0 := a, limb1 := b, limb2 := c, limb3 := d, limb4 := e, limb5 := f }
  | _ => none

structure Belt8 where
  limb0 : Nat
  limb1 : Nat
  limb2 : Nat
  limb3 : Nat
  limb4 : Nat
  limb5 : Nat
  limb6 : Nat
  limb7 : Nat
deriving Repr, DecidableEq

namespace Belt8

def based (bound : Nat) (value : Belt8) : Bool :=
  [value.limb0, value.limb1, value.limb2, value.limb3,
    value.limb4, value.limb5, value.limb6, value.limb7].all (· < bound)

def noun (value : Belt8) : Noun :=
  .cell (.atom value.limb0) <| .cell (.atom value.limb1) <|
    .cell (.atom value.limb2) <| .cell (.atom value.limb3) <|
      .cell (.atom value.limb4) <| .cell (.atom value.limb5) <|
        .cell (.atom value.limb6) (.atom value.limb7)

end Belt8

def belt8? : Noun → Option Belt8
  | .cell (.atom a) (.cell (.atom b) (.cell (.atom c) (.cell (.atom d)
      (.cell (.atom e) (.cell (.atom f) (.cell (.atom g) (.atom h))))))) =>
      some {
        limb0 := a, limb1 := b, limb2 := c, limb3 := d
        limb4 := e, limb5 := f, limb6 := g, limb7 := h }
  | _ => none

structure SchnorrPubkey where
  x : Belt6
  y : Belt6
  inf : Bool
deriving Repr, DecidableEq

namespace SchnorrPubkey

def based (fieldModulus : Nat) (pubkey : SchnorrPubkey) : Bool :=
  pubkey.x.based fieldModulus && pubkey.y.based fieldModulus

def noun (pubkey : SchnorrPubkey) : Noun :=
  .cell pubkey.x.noun (.cell pubkey.y.noun (.atom (if pubkey.inf then 0 else 1)))

end SchnorrPubkey

def schnorrPubkey? : Noun → Option SchnorrPubkey
  | .cell x (.cell y inf) => return {
      x := ← belt6? x
      y := ← belt6? y
      inf := ← hoonBool? inf }
  | _ => none

structure SchnorrSignature where
  chal : Belt8
  sig : Belt8
deriving Repr, DecidableEq

namespace SchnorrSignature

/-- Hoon's `based:belt-schnorr` requires canonical base-2^32 digits, a stronger condition than
    merely inhabiting the Goldilocks field. -/
def based (signature : SchnorrSignature) : Bool :=
  signature.chal.based (2 ^ 32) && signature.sig.based (2 ^ 32)

def noun (signature : SchnorrSignature) : Noun :=
  .cell signature.chal.noun signature.sig.noun

end SchnorrSignature

def schnorrSignature? : Noun → Option SchnorrSignature
  | .cell chal sig => return { chal := ← belt8? chal, sig := ← belt8? sig }
  | _ => none

/-- Exact V0 signature map used by the `%0` arm of a V1 transaction. -/
abbrev LegacySignature := ZMap SchnorrPubkey SchnorrSignature

def legacySignature? (noun : Noun) : Option LegacySignature :=
  zMapApt? schnorrPubkey? schnorrSignature? noun

def legacySignatureNoun (signature : LegacySignature) : Noun :=
  signature.toNoun fun (pubkey, sig) => .cell pubkey.noun sig.noun

/-- Recursive `based:signature:v0`, including canonical 32-bit Schnorr limbs. -/
def legacySignatureBased (fieldModulus : Nat) : LegacySignature → Bool
  | .empty => true
  | .node (pubkey, signature) left right =>
      pubkey.based fieldModulus && signature.based &&
        legacySignatureBased fieldModulus left && legacySignatureBased fieldModulus right

/-- Canonical V0 m-of-n lock retained by the V1 transaction engine for `%0` validation. -/
structure LegacyLock where
  threshold : Nat
  pubkeys : ZSet SchnorrPubkey
deriving Repr, DecidableEq

def legacyLock? : Noun → Option LegacyLock
  | .cell (.atom threshold) pubkeys =>
      return { threshold, pubkeys := ← zSetApt? schnorrPubkey? pubkeys }
  | _ => none

def legacyLockToSemantic (lock : LegacyLock) : NockchainTx.V1.LegacyLock :=
  { threshold := lock.threshold, pubkeys := lock.pubkeys.tap.map SchnorrPubkey.noun }

def legacyLockNoun (lock : LegacyLock) : Noun :=
  .cell (.atom lock.threshold) (lock.pubkeys.toNoun SchnorrPubkey.noun)

/-- Exact V0 absolute/relative page range.  The two ranges share a noun representation even though
    Rust gives their wrapped page values distinct nominal types. -/
structure LegacyTimelockRange where
  min : Option Nat
  max : Option Nat
deriving Repr, DecidableEq

def legacyTimelockRange? : Noun → Option LegacyTimelockRange
  | .cell min max => return { min := ← unit? atom? min, max := ← unit? atom? max }
  | _ => none

def unitNoun (valueNoun : α → Noun) : Option α → Noun
  | none => .atom 0
  | some value => .cell (.atom 0) (valueNoun value)

def legacyTimelockRangeNoun (range : LegacyTimelockRange) : Noun :=
  .cell (unitNoun (fun value => .atom value) range.min)
    (unitNoun (fun value => .atom value) range.max)

structure LegacyTimelockIntent where
  absolute : LegacyTimelockRange
  relative : LegacyTimelockRange
deriving Repr, DecidableEq

abbrev LegacyTimelock := Option LegacyTimelockIntent

def legacyTimelockIntent? : Noun → Option LegacyTimelockIntent
  | .cell absolute relative => return {
      absolute := ← legacyTimelockRange? absolute
      relative := ← legacyTimelockRange? relative }
  | _ => none

def legacyTimelock? (noun : Noun) : Option LegacyTimelock :=
  unit? legacyTimelockIntent? noun

def legacyTimelockIntentNoun (intent : LegacyTimelockIntent) : Noun :=
  .cell (legacyTimelockRangeNoun intent.absolute)
    (legacyTimelockRangeNoun intent.relative)

def legacyTimelockNoun (timelock : LegacyTimelock) : Noun :=
  unitNoun legacyTimelockIntentNoun timelock

/-- Hoon's `timelock` refinement excludes the non-null intent whose four bounds are all absent.
    The pinned Rust decoder and Hoon's executable `based` gate do not enforce the refinement, so
    decoding remains intentionally broader and this predicate records it separately. -/
def LegacyTimelock.wellFormed : LegacyTimelock → Bool
  | none => true
  | some intent =>
      intent.absolute.min.isSome || intent.absolute.max.isSome ||
        intent.relative.min.isSome || intent.relative.max.isSome

def LegacyTimelockRange.constructorNormalized (range : LegacyTimelockRange) : Bool :=
  range.min != some 0 && range.max != some 0

/-- `new:timelock-range` canonicalizes `[~ 0]` to `~`; decoded nouns need not have passed through
    that constructor.  A constructor-normalized timelock also satisfies the outer refinement. -/
def LegacyTimelock.constructorNormalized : LegacyTimelock → Bool
  | none => true
  | some intent =>
      LegacyTimelock.wellFormed (some intent) &&
        intent.absolute.constructorNormalized && intent.relative.constructorNormalized

/-- Exact V0 note noun admitted by the mixed V1 balance.  Its nested head is the discriminator
    used by both `nnote` in Hoon and `Note::from_noun` in pinned Rust. -/
structure LegacyNote where
  originPage : Nat
  timelock : LegacyTimelock
  name : Name
  lock : LegacyLock
  source : Source
  assets : Nat
deriving Repr, DecidableEq

def LegacyNote.version (_note : LegacyNote) : Nat := 0

def legacyNote? : Noun → Option LegacyNote
  | .cell (.cell (.atom 0) (.cell (.atom originPage) timelock))
      (.cell name (.cell lock (.cell source (.atom assets)))) =>
      return {
        originPage
        timelock := ← legacyTimelock? timelock
        name := ← name? name
        lock := ← legacyLock? lock
        source := ← source? source
        assets }
  | _ => none

def legacyNoteNoun (note : LegacyNote) : Noun :=
  .cell
    (.cell (.atom 0)
      (.cell (.atom note.originPage) (legacyTimelockNoun note.timelock)))
    (.cell (nameNoun note.name)
      (.cell (legacyLockNoun note.lock)
        (.cell (sourceNoun note.source) (.atom note.assets))))

/-- Projection into the executable mixed ledger keeps every field consulted by `%0`: origin,
    name, assets, and the exact canonical lock traversal.  Timelock and source remain on the
    canonical note because `%0` uses them only through the parent-note digest. -/
def legacyNoteToSemantic (note : LegacyNote) : NockchainTx.V1.Note :=
  { originPage := note.originPage
    name := note.name
    noteData := []
    assets := note.assets
    kind := .legacy (legacyLockToSemantic note.lock) }

/-- Mixed-note decoding follows pinned Rust's exact outer discriminator before invoking the
    version-specific decoder. -/
inductive VersionedNote where
  | legacy (note : LegacyNote)
  | witness (note : Note)
deriving Repr, DecidableEq

def versionedNote? : Noun → Option VersionedNote
  | noun@(.cell (.cell _ _) _) => legacyNote? noun |>.map .legacy
  | noun@(.cell (.atom _) _) => note? noun |>.map .witness
  | _ => none

/-! ## Exact legacy V0 transaction schema -/

/-- V0 seed: optional source, recipient m-of-n lock, timelock intent, gift, and parent hash. -/
structure LegacySeed where
  outputSource : Option Source
  recipient : LegacyLock
  timelockIntent : LegacyTimelock
  gift : Nat
  parentHash : Digest
deriving Repr, DecidableEq

def legacySeed? : Noun → Option LegacySeed
  | .cell outputSource
      (.cell recipient (.cell timelockIntent (.cell (.atom gift) parentHash))) =>
      return {
        outputSource := ← unit? source? outputSource
        recipient := ← legacyLock? recipient
        timelockIntent := ← legacyTimelock? timelockIntent
        gift
        parentHash := ← digest? parentHash }
  | _ => none

abbrev LegacySeeds := ZSet LegacySeed

def legacySeeds? (noun : Noun) : Option LegacySeeds := zSetApt? legacySeed? noun

structure LegacySpend where
  signature : Option LegacySignature
  seeds : LegacySeeds
  fee : Nat
deriving Repr, DecidableEq

def legacySpend? : Noun → Option LegacySpend
  | .cell signature (.cell seeds (.atom fee)) =>
      return {
        signature := ← unit? legacySignature? signature
        seeds := ← legacySeeds? seeds
        fee }
  | _ => none

structure LegacyInput where
  note : LegacyNote
  spend : LegacySpend
deriving Repr, DecidableEq

def legacyInput? : Noun → Option LegacyInput
  | .cell note spend =>
      return { note := ← legacyNote? note, spend := ← legacySpend? spend }
  | _ => none

abbrev LegacyInputs := ZMap Name LegacyInput

def legacyInputs? (noun : Noun) : Option LegacyInputs :=
  zMapApt? name? legacyInput? noun

structure LegacyRawTx where
  id : Digest
  inputs : LegacyInputs
  timelockRange : LegacyTimelockRange
  totalFees : Nat
deriving Repr, DecidableEq

def legacyRawTx? : Noun → Option LegacyRawTx
  | .cell id (.cell inputs (.cell timelockRange (.atom totalFees))) =>
      return {
        id := ← digest? id
        inputs := ← legacyInputs? inputs
        timelockRange := ← legacyTimelockRange? timelockRange
        totalFees }
  | _ => none

structure LegacyOutput where
  note : LegacyNote
  seeds : LegacySeeds
deriving Repr, DecidableEq

def legacyOutput? : Noun → Option LegacyOutput
  | .cell note seeds =>
      return { note := ← legacyNote? note, seeds := ← legacySeeds? seeds }
  | _ => none

abbrev LegacyOutputs := ZMap LegacyLock LegacyOutput

def legacyOutputs? (noun : Noun) : Option LegacyOutputs :=
  zMapApt? legacyLock? legacyOutput? noun

structure TxV0 where
  version : Nat
  raw : LegacyRawTx
  totalSize : Nat
  outputs : LegacyOutputs
deriving Repr, DecidableEq

def txV0? : Noun → Option TxV0
  | .cell (.atom 0) (.cell raw (.cell (.atom totalSize) outputs)) =>
      return {
        version := 0
        raw := ← legacyRawTx? raw
        totalSize
        outputs := ← legacyOutputs? outputs }
  | _ => none

def legacyTimelockRangeToV0 (range : LegacyTimelockRange) : NockchainTx.V0.TimelockRange :=
  { min := range.min, max := range.max }

def shiftBound (origin : Nat) : Option Nat → Option Nat
  | none => none
  | some bound => some (origin + bound)

/-- Hoon `fix-absolute:timelock:v0`, projected to the range consumed by the outer transition. -/
def legacyTimelockFixedAt (origin : Nat) : LegacyTimelock → NockchainTx.V0.TimelockRange
  | none => {}
  | some intent =>
      let relative : NockchainTx.V0.TimelockRange :=
        { min := shiftBound origin intent.relative.min
          max := shiftBound origin intent.relative.max }
      (legacyTimelockRangeToV0 intent.absolute).merge relative

def legacyInputEntryToV0 (entry : Name × LegacyInput) : NockchainTx.V0.Input :=
  { key := entry.1
    note := legacyNoteToSemantic entry.2.note
    fixedTimelock := legacyTimelockFixedAt entry.2.note.originPage entry.2.note.timelock
    fee := entry.2.spend.fee }

def txV0ToPrepared (tx : TxV0) : NockchainTx.V0.PreparedTx :=
  { id := tx.raw.id
    totalSize := tx.totalSize
    totalFees := tx.raw.totalFees
    timelockRange := legacyTimelockRangeToV0 tx.raw.timelockRange
    inputs := tx.raw.inputs.tap.map legacyInputEntryToV0
    outputs := tx.outputs.tap.map fun (_, output) => legacyNoteToSemantic output.note }

def legacyRawTxToV0 (noun : Noun) (raw : LegacyRawTx) (encodedSize : Nat) :
    NockchainTx.V0.RawTx :=
  { noun, id := raw.id, encodedSize, totalFees := raw.totalFees }

structure PkhSignatureValue where
  pubkey : SchnorrPubkey
  signature : SchnorrSignature
deriving Repr, DecidableEq

def pkhSignatureValue? : Noun → Option PkhSignatureValue
  | .cell pubkey signature => return {
      pubkey := ← schnorrPubkey? pubkey
      signature := ← schnorrSignature? signature }
  | _ => none

abbrev PkhSignature := ZMap Digest PkhSignatureValue

def pkhSignature? (noun : Noun) : Option PkhSignature :=
  zMapApt? digest? pkhSignatureValue? noun

namespace PkhSignatureValue

/-- `based:pkh-signature-value` is a validation condition, not an extra branch in the hashable
    function.  Public-key coordinates are Goldilocks-field elements; Schnorr scalar digits use
    the stricter base-2^32 bound encoded by `SchnorrSignature.based`. -/
def based (fieldModulus : Nat) (value : PkhSignatureValue) : Bool :=
  value.pubkey.based fieldModulus && value.signature.based

end PkhSignatureValue

/-- Recursive counterpart of Hoon's `based:pkh-signature` over the retained z-map shape. -/
def pkhSignatureBased (fieldModulus : Nat) : PkhSignature → Bool
  | .empty => true
  | .node (key, value) left right =>
      key.based fieldModulus && value.based fieldModulus &&
        pkhSignatureBased fieldModulus left && pkhSignatureBased fieldModulus right

structure TimRange where
  min : Option Nat
  max : Option Nat
deriving Repr, DecidableEq

def timRange? : Noun → Option TimRange
  | .cell min max => return { min := ← unit? atom? min, max := ← unit? atom? max }
  | _ => none

structure Tim where
  relative : TimRange
  absolute : TimRange
deriving Repr, DecidableEq

def tim? : Noun → Option Tim
  | .cell relative absolute => return {
      relative := ← timRange? relative
      absolute := ← timRange? absolute }
  | _ => none

structure Pkh where
  threshold : Nat
  hashes : ZSet Digest
deriving Repr, DecidableEq

def pkh? : Noun → Option Pkh
  | .cell (.atom threshold) hashes => return {
      threshold
      hashes := ← zSetApt? digest? hashes }
  | _ => none

inductive LockPrimitive where
  | pkh (value : Pkh)
  | tim (value : Tim)
  | hax (hashes : ZSet Digest)
  | burn
deriving Repr, DecidableEq

def pkhTag : Nat := 6_843_248
def timTag : Nat := 7_170_420
def haxTag : Nat := 7_889_256
def burnTag : Nat := 7_238_242
def fullTag : Nat := 1_819_047_270

def lockPrimitive? : Noun → Option LockPrimitive
  | .cell (.atom tag) payload =>
      if tag = pkhTag then .pkh <$> pkh? payload
      else if tag = timTag then .tim <$> tim? payload
      else if tag = haxTag then .hax <$> zSetApt? digest? payload
      else if tag = burnTag && payload = .atom 0 then some .burn
      else none
  | _ => none

abbrev SpendCondition := List LockPrimitive

def spendCondition? (noun : Noun) : Option SpendCondition := do
  let primitives ← properList? noun
  primitives.mapM lockPrimitive?

/-! Spend-condition hashing is shared by transaction-ID reconstruction and contextual Merkle
    verification. Keeping this grammar beside the canonical z-tree types lets the semantic model
    retain and recompute the exact treap-shaped digest instead of trusting a cached value. -/

def digestSetHashable : ZSet Digest → NockchainTx.Tip5.Hashable
  | .empty => .leaf (.atom 0)
  | .node digest left right =>
      .tuple [.digest digest, digestSetHashable left, digestSetHashable right]

def optionalNatHashable : Option Nat → NockchainTx.Tip5.Hashable
  | none => .leaf (.atom 0)
  | some value => .pair (.leaf (.atom 0)) (.leaf (.atom value))

def pkhHashable (pkh : Pkh) : NockchainTx.Tip5.Hashable :=
  .pair (.leaf (.atom pkh.threshold)) (digestSetHashable pkh.hashes)

def timHashable (tim : Tim) : NockchainTx.Tip5.Hashable :=
  .pair
    (.pair (optionalNatHashable tim.relative.min) (optionalNatHashable tim.relative.max))
    (.pair (optionalNatHashable tim.absolute.min) (optionalNatHashable tim.absolute.max))

def lockPrimitiveHashable : LockPrimitive → NockchainTx.Tip5.Hashable
  | .pkh value => .pair (.leaf (.atom pkhTag)) (pkhHashable value)
  | .tim value => .pair (.leaf (.atom timTag)) (timHashable value)
  | .hax hashes => .pair (.leaf (.atom haxTag)) (digestSetHashable hashes)
  | .burn => .pair (.leaf (.atom burnTag)) (.leaf (.atom 0))

def spendConditionHashable : SpendCondition → NockchainTx.Tip5.Hashable
  | [] => .leaf (.atom 0)
  | primitive :: primitives =>
      .pair (lockPrimitiveHashable primitive) (spendConditionHashable primitives)

def spendConditionDigest? (condition : SpendCondition) : Option Digest :=
  (spendConditionHashable condition).hash?

structure MerkleProof where
  root : Digest
  path : List Digest
deriving Repr, DecidableEq

def merkleProof? : Noun → Option MerkleProof
  | .cell root path => do
      let root ← digest? root
      let path ← properList? path
      return { root, path := ← path.mapM digest? }
  | _ => none

inductive LockMerkleProof where
  | full (spendCondition : SpendCondition) (axis : Nat) (proof : MerkleProof)
  | stub (spendCondition : SpendCondition) (axis : Nat) (proof : MerkleProof)
deriving Repr, DecidableEq

def lockMerkleProof? : Noun → Option LockMerkleProof
  | .cell (.atom version) (.cell spendCondition (.cell (.atom axis) proof)) => do
      if version != fullTag then none
      return .full (← spendCondition? spendCondition) axis (← merkleProof? proof)
  | .cell spendCondition (.cell (.atom axis) proof) =>
      return .stub (← spendCondition? spendCondition) axis (← merkleProof? proof)
  | _ => none

structure Witness where
  lockMerkleProof : Noun
  pkhSignature : Noun
  hax : ZMap Digest Noun
deriving Repr, DecidableEq

/-- Decode the exact witness tuple and require its dynamic `tim` slot to be null, as the Hoon
    type does.  This is deliberately stricter than the pinned Rust decoder, which currently
    ignores the final field (recorded as `DISC-001`). -/
def witness? : Noun → Option Witness
  | .cell lockMerkleProof
      (.cell pkhSignature (.cell hax (.atom 0))) =>
      return {
        lockMerkleProof
        pkhSignature
        hax := ← zMapApt? digest? some hax }
  | _ => none

structure Spend0 where
  signature : LegacySignature
  seeds : Seeds
  fee : Nat
deriving Repr, DecidableEq

structure Spend1 where
  witness : Witness
  seeds : Seeds
  fee : Nat
deriving Repr, DecidableEq

inductive Spend where
  | legacy (spend : Spend0)
  | witness (spend : Spend1)
deriving Repr, DecidableEq

namespace Spend

def tag : Spend → Nat
  | .legacy _ => 0
  | .witness _ => 1

def seeds : Spend → Seeds
  | .legacy spend => spend.seeds
  | .witness spend => spend.seeds

def fee : Spend → Nat
  | .legacy spend => spend.fee
  | .witness spend => spend.fee

def haxCount : Spend → Nat
  | .legacy _ => 0
  | .witness spend => spend.witness.hax.size

end Spend

def spend0? : Noun → Option Spend0
  | .cell signature (.cell seeds (.atom fee)) =>
      return { signature := ← legacySignature? signature, seeds := ← seeds? seeds, fee }
  | _ => none

def spend1? : Noun → Option Spend1
  | .cell witness (.cell seeds (.atom fee)) =>
      return { witness := ← witness? witness, seeds := ← seeds? seeds, fee }
  | _ => none

def spend? : Noun → Option Spend
  | .cell (.atom 0) spend => return .legacy (← spend0? spend)
  | .cell (.atom 1) spend => return .witness (← spend1? spend)
  | _ => none

abbrev Spends := ZMap Name Spend

structure RawTx where
  version : Nat
  id : Digest
  spends : Spends
deriving Repr, DecidableEq

def rawTx? : Noun → Option RawTx
  | .cell (.atom 1) (.cell id spends) =>
      return { version := 1, id := ← digest? id, spends := ← zMapApt? name? spend? spends }
  | _ => none

/-! ## Exact digest-keyed accumulator and result nouns -/

/-- The tagged empty leaf used by `h-map` in pinned `common/h-zoon.hoon`.  Hoon cords are
    little-endian atoms, so `%hmap` is `0x70616d68`. -/
def hmapTag : Nat := 1_885_433_192

/-- Exact structural representation of a digest-keyed Hoon `h-map`.  It is intentionally distinct
    from `ZTree`: even their empty leaves differ (`%hmap` versus zero). -/
inductive HTree (α : Type) where
  | empty
  | node (value : α) (left right : HTree α)
deriving Repr, DecidableEq

namespace HTree

def size : HTree α → Nat
  | .empty => 0
  | .node _ left right => 1 + left.size + right.size

/-- Exact order of `~(tap h-by ...)` in pinned `common/h-zoon.hoon`: the right subtree,
    the root item, and then the left subtree.  This deliberately retains the Hoon order instead
    of relying on the constructor order of the Lean tree. -/
def tapAcc : HTree α → List α → List α
  | .empty, acc => acc
  | .node value left right, acc => right.tapAcc (value :: left.tapAcc acc)

def tap (tree : HTree α) : List α := tree.tapAcc []

/-- Keys in exact `tap:h-by` order, defined recursively so canonical decoding proofs do not need to
    reason through an accumulator. -/
def keys : HTree (κ × υ) → List κ
  | .empty => []
  | .node entry left right => right.keys ++ entry.1 :: left.keys

/-- Extensional lookup after exact Hoon `tap`.  On an `apt` tree the key is unique, so this agrees
    with the search-order-optimized `get:h-by` while remaining independent of treap shape. -/
def lookup [BEq κ] (tree : HTree (κ × υ)) (key : κ) : Option υ :=
  (tree.tap.find? fun entry => entry.1 == key).map Prod.snd

/-- Re-encode the exact `[item left right]` treap shape, including `%hmap` empty leaves. -/
def toNoun (valueNoun : α → Noun) : HTree α → Noun
  | .empty => .atom hmapTag
  | .node value left right =>
      .cell (valueNoun value) (.cell (left.toNoun valueNoun) (right.toNoun valueNoun))

end HTree

abbrev HMap (κ υ : Type) := HTree (κ × υ)

/-- Strictly decode `hmap-tree`: `%hmap` is the only empty marker and every node is the exact
    three-tuple `[item left right]`. -/
def hTree? (payload? : Noun → Option α) : Noun → Option (HTree α)
  | .atom tag => if tag = hmapTag then some .empty else none
  | .cell payload (.cell left right) => do
      let value ← payload? payload
      let leftTree ← hTree? payload? left
      let rightTree ← hTree? payload? right
      return .node value leftTree rightTree
  | .cell _ (.atom _) => none
termination_by noun => noun.size
decreasing_by
  all_goals
    simp [Noun.size]
    omega

def hMapPayload?.{u_1} {κ υ : Type u_1} (key? : Noun → Option κ) (value? : Noun → Option υ) :
    Noun → Option (κ × υ)
  | .cell key value => return (← key? key, ← value? value)
  | _ => none

def hMap? (key? : Noun → Option κ) (value? : Noun → Option υ) (noun : Noun) :
    Option (HMap κ υ) :=
  hTree? (hMapPayload? key? value?) noun

/-- Decode the key domain admitted by `checked-hashed:h-zoon`: either one direct digest or a
    digest list other than the forbidden singleton-list spelling.  Empty digest lists are retained
    because the generic Hoon mold admits them; the concrete `nname` and `tx-id` decoders below do
    not. -/
def hashedDigests? (noun : Noun) : Option (List Digest) :=
  match digest? noun with
  | some digest => some [digest]
  | none => do
      let values ← properList? noun
      let digests ← values.mapM digest?
      if digests.length = 1 then none else some digests

/-- Numeric order of the atom produced by `digest-to-atom`: limb 4 is most significant. -/
def digestGorGreater (left right : Digest) : Bool :=
  if left.limb4 != right.limb4 then left.limb4 > right.limb4
  else if left.limb3 != right.limb3 then left.limb3 > right.limb3
  else if left.limb2 != right.limb2 then left.limb2 > right.limb2
  else if left.limb1 != right.limb1 then left.limb1 > right.limb1
  else left.limb0 > right.limb0

/-- `mor-hip` applies `digest-to-atom` after reversing the five limbs, so limb 0 is most
    significant. -/
def digestMorGreater (left right : Digest) : Bool :=
  if left.limb0 != right.limb0 then left.limb0 > right.limb0
  else if left.limb1 != right.limb1 then left.limb1 > right.limb1
  else if left.limb2 != right.limb2 then left.limb2 > right.limb2
  else if left.limb3 != right.limb3 then left.limb3 > right.limb3
  else left.limb4 > right.limb4

/-- Strict lexicographic digest-list comparison used by both `gor-hip` and `mor-hip`.  If one list
    is an equal prefix of the other, the longer list wins exactly as in Hoon. -/
def digestListGreater (digestGreater : Digest → Digest → Bool) :
    List Digest → List Digest → Bool
  | [], _ => false
  | _ :: _, [] => true
  | left :: lefts, right :: rights =>
      if left = right then digestListGreater digestGreater lefts rights
      else digestGreater left right

def gorHip? (left right : Noun) : Option Bool := do
  return digestListGreater digestGorGreater (← hashedDigests? left) (← hashedDigests? right)

def morHip? (left right : Noun) : Option Bool := do
  return digestListGreater digestMorGreater (← hashedDigests? left) (← hashedDigests? right)

def hMapRootKey? : Noun → Option (Option Noun)
  | .atom tag => if tag = hmapTag then some none else none
  | .cell (.cell key _) (.cell _ _) => some (some key)
  | _ => none

def hTreeLowerBoundOkay? (lower : Option Noun) (key : Noun) : Option Bool :=
  match lower with
  | none => some true
  | some lowerKey => return (← gorHip? key lowerKey) && key != lowerKey

def hTreeUpperBoundOkay? (upper : Option Noun) (key : Noun) : Option Bool :=
  match upper with
  | none => some true
  | some upperKey => return (← gorHip? upperKey key) && upperKey != key

def hTreeChildHeapOkay? (key : Noun) (childRoot : Option Noun) : Option Bool :=
  match childRoot with
  | none => some true
  | some childKey => return (← morHip? key childKey) && key != childKey

/-- Exact `apt:h-by` check: digest-key validation, strict search bounds under `gor-hip`, and strict
    direct-child heap priority under `mor-hip`. -/
def hTreeAptBounds? : Option Noun → Option Noun → Noun → Option Bool
  | _, _, .atom tag => if tag = hmapTag then some true else none
  | lower, upper, .cell (.cell key _) (.cell left right) => do
      let _ ← hashedDigests? key
      let lowerOkay ← hTreeLowerBoundOkay? lower key
      let upperOkay ← hTreeUpperBoundOkay? upper key
      let leftRoot ← hMapRootKey? left
      let leftHeapOkay ← hTreeChildHeapOkay? key leftRoot
      let rightRoot ← hMapRootKey? right
      let rightHeapOkay ← hTreeChildHeapOkay? key rightRoot
      -- `h-by.put` descends through Hoon's `l` arm when the new key is `gor-hip` greater.
      -- Consequently `l` inherits the current key as its lower bound, while `r` inherits it as
      -- its upper bound.  This is the reverse of a conventional left-smaller search tree and is
      -- why `tap:h-by` traverses `r`, root, then `l`.
      let leftOkay ← hTreeAptBounds? (some key) upper left
      let rightOkay ← hTreeAptBounds? lower (some key) right
      return lowerOkay && upperOkay && leftHeapOkay && rightHeapOkay && leftOkay && rightOkay
  | _, _, _ => none
termination_by _ _ noun => noun.size
decreasing_by
  all_goals
    simp [Noun.size]
    omega

def hTreeApt? (noun : Noun) : Option Bool := hTreeAptBounds? none none noun

/-- Raw search keys in exact `tap:h-by` order.  This is intentionally defined on nouns so the
    uniqueness proof applies before either the balance-name or transaction-ID decoder runs. -/
def hMapKeyNouns : Noun → List Noun
  | .cell (.cell key _) (.cell left right) =>
      hMapKeyNouns right ++ key :: hMapKeyNouns left
  | _ => []
termination_by noun => noun.size
decreasing_by
  all_goals
    simp [Noun.size]
    omega

/-- Everything accepted by exact Hoon `apt:h-by` has unique raw keys.  The stronger lower/upper
    clauses are the induction invariant: every retained bound applies to every descendant, not
    merely the subtree root. -/
structure HTreeAptFacts (lower upper : Option Noun) (noun : Noun) : Prop where
  keysNodup : (hMapKeyNouns noun).Nodup
  lower : ∀ bound, lower = some bound → ∀ key ∈ hMapKeyNouns noun,
    gorHip? key bound = some true ∧ key ≠ bound
  upper : ∀ bound, upper = some bound → ∀ key ∈ hMapKeyNouns noun,
    gorHip? bound key = some true ∧ bound ≠ key

/-- Decode a digest-keyed map only after its raw tree passes pinned Hoon's `apt:h-by`. -/
def hMapApt? (key? : Noun → Option κ) (value? : Noun → Option υ) (noun : Noun) :
    Option (HMap κ υ) := do
  if ← hTreeApt? noun then hMap? key? value? noun else none

/-- A validated V1 output stored in `tx:v1`: the output note is still the mixed `nnote` type. -/
structure Output where
  note : VersionedNote
  seeds : Seeds
deriving Repr, DecidableEq

def output? : Noun → Option Output
  | .cell note seeds => return { note := ← versionedNote? note, seeds := ← seeds? seeds }
  | _ => none

abbrev Outputs := ZSet Output

def outputs? (noun : Noun) : Option Outputs := zSetApt? output? noun

/-- Exact V1 arm of the common validated `tx` union: `[1 raw-tx total-size outputs]`. -/
structure TxV1 where
  version : Nat
  raw : RawTx
  totalSize : Nat
  outputs : Outputs
deriving Repr, DecidableEq

def txV1? : Noun → Option TxV1
  | .cell (.atom 1) (.cell raw (.cell (.atom totalSize) outputs)) =>
      return { version := 1, raw := ← rawTx? raw, totalSize, outputs := ← outputs? outputs }
  | _ => none

inductive VersionedTx where
  | legacy (tx : TxV0)
  | current (tx : TxV1)
deriving Repr, DecidableEq

namespace VersionedTx

def version : VersionedTx → Nat
  | .legacy _ => 0
  | .current _ => 1

def totalSize : VersionedTx → Nat
  | .legacy tx => tx.totalSize
  | .current tx => tx.totalSize

def id : VersionedTx → Digest
  | .legacy tx => tx.raw.id
  | .current tx => tx.raw.id

end VersionedTx

def versionedTx? : Noun → Option VersionedTx
  | noun@(.cell (.atom 0) _) => txV0? noun |>.map .legacy
  | noun@(.cell (.atom 1) _) => txV1? noun |>.map .current
  | _ => none

abbrev Balance := HMap Name VersionedNote
abbrev Transactions (τ : Type) := HMap Digest τ

/-- Exact common `tx-acc` tuple.  The transaction decoder stays parameterized so V1-only historical
    fixtures and the complete V0/V1 union can share the same accumulator implementation. -/
structure TxAccumulator (τ : Type) where
  balance : Balance
  height : Nat
  fees : Nat
  size : Nat
  txs : Transactions τ
deriving Repr, DecidableEq

def txAccumulator? (tx? : Noun → Option τ) : Noun → Option (TxAccumulator τ)
  | .cell balance
      (.cell (.atom height) (.cell (.atom fees) (.cell (.atom size) txs))) =>
      return {
        balance := ← hMapApt? name? versionedNote? balance
        height
        fees
        size
        txs := ← hMapApt? digest? tx? txs }
  | _ => none

inductive TxResult (τ : Type) where
  | success (accumulator : TxAccumulator τ)
  | failure (reason : Nat)
deriving Repr, DecidableEq

/-- Exact `(reason tx-acc)` noun: Hoon `%.y` is zero, `%.n` is one, and the rejection payload is
    constrained by `term` to an atom. -/
def txResult? (tx? : Noun → Option τ) : Noun → Option (TxResult τ)
  | .cell (.atom 0) accumulator => return .success (← txAccumulator? tx? accumulator)
  | .cell (.atom 1) (.atom reason) => some (.failure reason)
  | _ => none

def txV1Result? : Noun → Option (TxResult TxV1) := txResult? txV1?

def versionedTxResult? : Noun → Option (TxResult VersionedTx) :=
  txResult? versionedTx?

namespace RejectionCode

/-- `%v1-tx-before-activation` as a Hoon `@tas` atom. -/
def v1TxBeforeActivation : Nat :=
  10_577_590_996_067_717_417_261_508_660_629_282_669_807_469_833_533_337_974

/-- `%v0-tx-after-cutoff` as a Hoon `@tas` atom. -/
def v0TxAfterCutoff : Nat := 8_920_310_115_460_348_173_769_048_411_267_089_438_683_254

/-- `%v1-insufficient-fee` as a Hoon `@tas` atom. -/
def v1InsufficientFee : Nat := 2_261_208_375_151_932_003_557_867_158_437_396_201_434_067_318

/-- `%v1-output-already-exists` as a Hoon `@tas` atom. -/
def v1OutputAlreadyExists : Nat :=
  2_830_945_568_617_723_364_253_549_046_224_408_614_581_811_629_562_692_186_486

/-- `%v1-input-missing` as a Hoon `@tas` atom. -/
def v1InputMissing : Nat := 137_483_775_020_250_467_430_979_891_699_169_177_974

/-- `%v1-note-data-exceeds-max-size` as a Hoon `@tas` atom. -/
def v1NoteDataExceedsMaxSize : Nat :=
  2_735_846_092_543_704_668_614_250_453_472_347_460_628_550_135_989_803_224_179_447_134_237_046

/-- `%v1-spend-version-mismatch` as a Hoon `@tas` atom. -/
def v1SpendVersionMismatch : Nat :=
  655_257_200_461_588_866_782_423_756_535_966_726_809_271_355_752_175_264_149_878

/-- `%v1-spend-0-verify-failed` as a Hoon `@tas` atom. -/
def v1Spend0VerifyFailed : Nat :=
  2_461_707_305_098_129_683_483_755_866_943_768_838_568_283_076_167_186_854_262

/-- `%v1-spend-0-gifts-failed` as a Hoon `@tas` atom. -/
def v1Spend0GiftsFailed : Nat :=
  9_616_044_160_539_569_068_205_683_976_807_548_342_179_641_338_597_552_502

/-- `%v1-spend-1-parent-hash-failed` as a Hoon `@tas` atom. -/
def v1Spend1ParentHashFailed : Nat :=
  2_706_675_806_136_514_825_358_866_571_526_245_107_344_557_086_613_516_845_175_793_938_936_182

/-- `%v1-spend-1-lock-failed` as a Hoon `@tas` atom. -/
def v1Spend1LockFailed : Nat :=
  37_562_672_502_107_691_630_795_991_114_682_584_683_285_037_001_290_102

/-- `%v1-spend-1-gifts-failed` as a Hoon `@tas` atom. -/
def v1Spend1GiftsFailed : Nat :=
  9_616_044_160_539_569_068_205_683_976_807_553_064_546_124_208_242_766_198

/-- `%v1-tx-invalid` as a Hoon `@tas` atom.  This outer cord intentionally collapses several
    raw/validated-transaction failures, including invalid signatures. -/
def v1TxInvalid : Nat := 7_955_443_201_700_413_950_786_773_266_806

/-- `%v0-tx-invalid` as a Hoon `@tas` atom. -/
def v0TxInvalid : Nat := 7_955_443_201_700_413_950_786_773_266_550

/-- `%v0-timelock-failed` as a Hoon `@tas` atom. -/
def v0TimelockFailed : Nat := 8_745_741_216_025_243_427_324_106_726_485_043_882_831_990

/-- `%v0-output-already-exists` as a Hoon `@tas` atom. -/
def v0OutputAlreadyExists : Nat :=
  2_830_945_568_617_723_364_253_549_046_224_408_614_581_811_629_562_692_186_230

/-- `%v0-input-missing` as a Hoon `@tas` atom. -/
def v0InputMissing : Nat := 137_483_775_020_250_467_430_979_891_699_169_177_718

/-- `%process-crashed-non-deterministic` as a Hoon `@tas` atom.  The public common transaction
    processor returns this when its internal `mule` catches a source-level bail. -/
def processCrashedNonDeterministic : Nat :=
  11_511_115_434_398_312_613_713_106_004_208_225_063_883_249_805_412_920_825_602_638_874_611_120_381_850_224

end RejectionCode

inductive KnownRejection where
  | v1TxBeforeActivation
  | v0TxAfterCutoff
  | v1InsufficientFee
  | v1OutputAlreadyExists
  | v1InputMissing
  | v1NoteDataExceedsMaxSize
  | v1SpendVersionMismatch
  | v1Spend0VerifyFailed
  | v1Spend0GiftsFailed
  | v1Spend1ParentHashFailed
  | v1Spend1LockFailed
  | v1Spend1GiftsFailed
  | v1TxInvalid
  | v0TxInvalid
  | v0TimelockFailed
  | v0OutputAlreadyExists
  | v0InputMissing
  | processCrashedNonDeterministic
deriving Repr, DecidableEq

def knownRejection? (reason : Nat) : Option KnownRejection :=
  if reason = RejectionCode.v1TxBeforeActivation then some .v1TxBeforeActivation
  else if reason = RejectionCode.v0TxAfterCutoff then some .v0TxAfterCutoff
  else if reason = RejectionCode.v1InsufficientFee then some .v1InsufficientFee
  else if reason = RejectionCode.v1OutputAlreadyExists then some .v1OutputAlreadyExists
  else if reason = RejectionCode.v1InputMissing then some .v1InputMissing
  else if reason = RejectionCode.v1NoteDataExceedsMaxSize then some .v1NoteDataExceedsMaxSize
  else if reason = RejectionCode.v1SpendVersionMismatch then some .v1SpendVersionMismatch
  else if reason = RejectionCode.v1Spend0VerifyFailed then some .v1Spend0VerifyFailed
  else if reason = RejectionCode.v1Spend0GiftsFailed then some .v1Spend0GiftsFailed
  else if reason = RejectionCode.v1Spend1ParentHashFailed then some .v1Spend1ParentHashFailed
  else if reason = RejectionCode.v1Spend1LockFailed then some .v1Spend1LockFailed
  else if reason = RejectionCode.v1Spend1GiftsFailed then some .v1Spend1GiftsFailed
  else if reason = RejectionCode.v1TxInvalid then some .v1TxInvalid
  else if reason = RejectionCode.v0TxInvalid then some .v0TxInvalid
  else if reason = RejectionCode.v0TimelockFailed then some .v0TimelockFailed
  else if reason = RejectionCode.v0OutputAlreadyExists then some .v0OutputAlreadyExists
  else if reason = RejectionCode.v0InputMissing then some .v0InputMissing
  else if reason = RejectionCode.processCrashedNonDeterministic then
    some .processCrashedNonDeterministic
  else none

namespace KnownRejection

/-- Bridge exact Hoon rejection cords back to the executable V1 semantic reasons when the cord
    belongs to the inner V1 processor rather than the outer version dispatcher. -/
def v1Reason? : KnownRejection → Option NockchainTx.V1.RejectReason
  | .v1TxBeforeActivation => none
  | .v0TxAfterCutoff => none
  | .v1InsufficientFee => some .insufficientFee
  | .v1OutputAlreadyExists => some .outputAlreadyExists
  | .v1InputMissing => some .inputMissing
  | .v1NoteDataExceedsMaxSize => some .noteDataExceedsMaxSize
  | .v1SpendVersionMismatch => some .spendVersionMismatch
  | .v1Spend0VerifyFailed => some .legacyVerifyFailed
  | .v1Spend0GiftsFailed => some .legacyGiftsAndFeeMismatch
  | .v1Spend1ParentHashFailed => some .parentHashMismatch
  | .v1Spend1LockFailed => some .lockFailed
  | .v1Spend1GiftsFailed => some .currentGiftsAndFeeMismatch
  | .v1TxInvalid | .v0TxInvalid | .v0TimelockFailed |
      .v0OutputAlreadyExists | .v0InputMissing | .processCrashedNonDeterministic => none

/-- Bridge exact inner-V0 rejection cords to the concrete outer V0 transition reasons. -/
def v0Reason? : KnownRejection → Option NockchainTx.V0.RejectReason
  | .v0TxInvalid => some .invalidTransaction
  | .v0TimelockFailed => some .timelockFailed
  | .v0OutputAlreadyExists => some .outputAlreadyExists
  | .v0InputMissing => some .inputMissing
  | .v1TxBeforeActivation | .v0TxAfterCutoff | .v1TxInvalid | .v1InsufficientFee |
      .v1OutputAlreadyExists | .v1InputMissing | .v1NoteDataExceedsMaxSize |
      .v1SpendVersionMismatch | .v1Spend0VerifyFailed | .v1Spend0GiftsFailed |
      .v1Spend1ParentHashFailed | .v1Spend1LockFailed | .v1Spend1GiftsFailed |
      .processCrashedNonDeterministic => none

end KnownRejection

def noteDataToSemantic (data : NoteData) : NockchainTx.V1.NoteData :=
  data.tap.map fun (key, value) => { key, value }

def noteDataWordCount (data : NoteData) : Nat :=
  data.repWordCount fun (_, value) => 1 + value.leaves

def haxToSemantic (hax : ZMap Digest Noun) : List NockchainTx.V1.HaxPreimage :=
  hax.tap.map fun (hash, value) => { hash, value }

def noteToSemantic (note : Note) : NockchainTx.V1.Note :=
  { originPage := note.originPage
    name := note.name
    noteData := noteDataToSemantic note.noteData
    assets := note.assets }

def versionedNoteToSemantic : VersionedNote → NockchainTx.V1.Note
  | .legacy note => legacyNoteToSemantic note
  | .witness note => noteToSemantic note

def seedToSemantic (seed : Seed) : NockchainTx.V1.Seed :=
  { outputSource := seed.outputSource
    lockRoot := seed.lockRoot
    noteData := noteDataToSemantic seed.noteData
    gift := seed.gift
    parentHash := seed.parentHash }

def timRangeToSemantic (range : TimRange) : NockchainTx.V1.TimRange :=
  { min := range.min, max := range.max }

def timToSemantic (tim : Tim) : NockchainTx.V1.Tim :=
  { relative := timRangeToSemantic tim.relative
    absolute := timRangeToSemantic tim.absolute }

def digestTreeToSemantic : ZSet Digest → NockchainTx.V1.DigestTree
  | .empty => .empty
  | .node digest left right =>
      .node digest (digestTreeToSemantic left) (digestTreeToSemantic right)

def pkhToSemantic (pkh : Pkh) : NockchainTx.V1.Pkh :=
  { threshold := pkh.threshold, hashes := digestTreeToSemantic pkh.hashes }

def lockPrimitiveToSemantic : LockPrimitive → NockchainTx.V1.LockPrimitive
  | .pkh value => .pkh (pkhToSemantic value)
  | .tim value => .tim (timToSemantic value)
  | .hax hashes => .hax (digestTreeToSemantic hashes)
  | .burn => .burn

def spendConditionToSemantic (condition : SpendCondition) : NockchainTx.V1.SpendCondition :=
  condition.map lockPrimitiveToSemantic

/-! ### Canonical/semantic lock-hash agreement -/

/-- Exact TIP5 operations used to interpret the semantic lock model. PKH verification does not
    participate in spend-condition hashing, so its value is intentionally irrelevant here. -/
def exactLockHashOperations : NockchainTx.V1.LockOperations :=
  { hashPair := NockchainTx.Tip5.hashTenDigest
    verifyPkh := fun _ _ _ => false
    verifyLegacy := fun _ _ _ => false
    hashNoun := NockchainTx.Tip5.Hashable.hashNounRecursive }

/-- Decode the revealed LMP while crossing into the semantic engine so lock kind and primitives
    remain available to contextual validation instead of being hidden behind a Boolean oracle. -/
def witnessToSemantic? (witness : Witness) : Option NockchainTx.V1.Witness := do
  let proof ← lockMerkleProof? witness.lockMerkleProof
  let pkhSignature ← pkhSignature? witness.pkhSignature
  if !pkhSignatureBased NockchainTx.Tip5.prime pkhSignature then none
  let (proofKind, spendCondition, axis, merkleProof) :=
    match proof with
    | .stub condition axis proof =>
        (NockchainTx.V1.LockProofKind.stub, condition, axis, proof)
    | .full condition axis proof =>
        (NockchainTx.V1.LockProofKind.full, condition, axis, proof)
  return {
    proofKind
    spendCondition := spendConditionToSemantic spendCondition
    axis
    merkleProof := { root := merkleProof.root, path := merkleProof.path }
    lockMerkleProof := witness.lockMerkleProof
    pkhSignature := witness.pkhSignature
    hax := haxToSemantic witness.hax
    tim := 0 }

/-- Cross either exact spend-union arm into the mixed semantic engine.  Canonical decoding retains
    the legacy z-map shape, and this projection additionally enforces V0 signature `based` before
    exposing its noun to the dependency-light verifier boundary. -/
def spendToSemantic? (input : Name) : Spend → Option NockchainTx.V1.Spend
  | .legacy spend => do
      if !legacySignatureBased NockchainTx.Tip5.prime spend.signature then none
      return {
        input
        authorization := .legacy (legacySignatureNoun spend.signature)
        seeds := spend.seeds.tap.map seedToSemantic
        fee := spend.fee }
  | .witness spend => do
      let witness ← witnessToSemantic? spend.witness
      return {
        input
        authorization := .witness witness
        seeds := spend.seeds.tap.map seedToSemantic
        fee := spend.fee }

def rawTxToSemantic? (raw : RawTx) : Option NockchainTx.V1.RawTx := do
  let spends ← raw.spends.tap.mapM fun (input, spend) => spendToSemantic? input spend
  return { id := raw.id, spends }

end V1

end NockchainTx.Canonical

