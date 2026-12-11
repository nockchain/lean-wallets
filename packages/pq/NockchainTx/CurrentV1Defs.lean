-- Split from NockchainTx/CurrentV1.lean (Nock Pure, Apache-2.0): definitions only, Mathlib-free. No def changed except that `private` was dropped from helper defs the proof module also uses. See NOTICE.

import Nock.Tree

/-
# Current Nockchain V1 transaction semantics

Source anchor: `nockchain/nockchain@ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`.

This is an executable model of the value-flow and state-transition core in
`hoon/common/tx-engine-1.hoon` and `hoon/common/tx-engine.hoon`.  It models V1 notes, seeds, spends,
the legacy-note-to-V1 `%0` bridge, lock-root output aggregation, contextual validation, minimum
fees, and atomic UTXO-set updates.

Transaction-wide hashes and cryptographic checks remain explicit parameters of this semantic
module; the companion canonical, TIP5, and Cheetah layers supply their exact implementations.
Fee sizing and lock control are concrete; the companion `Dispatch` layer supplies the outer
V0/V1 activation and common accumulator. Note-data values reuse `Nock.Noun`
and the modular `BoundedBy` predicate from the full-Nock research: current consensus requires every
noun leaf used in transaction hashing to be a field element.
-/
-- Modified from the original: ported from Lean/Mathlib v4.31 to v4.35 (proof scripts only).

namespace NockchainTx
namespace V1

abbrev PageNumber := Nat
abbrev Coins := Nat
abbrev NoteDataKey := Nat

/-- A current TIP5 digest is exactly five field limbs.  The transaction layer does not assign
    cryptographic meaning to those limbs; hashing remains behind `Parameters`, but digest shape is
    no longer collapsed to an unstructured natural-number token. -/
structure Digest where
  limb0 : Nat
  limb1 : Nat
  limb2 : Nat
  limb3 : Nat
  limb4 : Nat
deriving Repr, DecidableEq, Inhabited

namespace Digest

def limbs (digest : Digest) : List Nat :=
  [digest.limb0, digest.limb1, digest.limb2, digest.limb3, digest.limb4]

def based (fieldModulus : Nat) (digest : Digest) : Bool :=
  digest.limbs.all fun limb => decide (limb < fieldModulus)

end Digest

/-- Convenient small witnesses retain their old numeral notation while denoting an exact
    five-limb digest `[n, 0, 0, 0, 0]`. -/
instance (n : Nat) : OfNat Digest n where
  ofNat := { limb0 := n, limb1 := 0, limb2 := 0, limb3 := 0, limb4 := 0 }

/-- The value committed by a seed's optional output-source constraint. -/
structure Source where
  hash : Digest
  isCoinbase : Bool
deriving Repr, DecidableEq, Inhabited

/-- Semantic projection of a V1 note name.  Both fields are already domain-separated digests.
    `lockRoot` is retained as the model's historical field name, but denotes Hoon's `first:nname`
    digest rather than a seed's raw lock root; `sourceHash` denotes `last:nname`. -/
structure Name where
  lockRoot : Digest
  sourceHash : Digest
deriving Repr, DecidableEq, Inhabited

structure NoteDataEntry where
  key : NoteDataKey
  value : Nock.Noun
deriving Repr, DecidableEq, Inhabited

abbrev NoteData := List NoteDataEntry

namespace NoteData

def keys (data : NoteData) : List NoteDataKey := data.map (·.key)

/-- Executable counterpart of the full-Nock research predicate `BoundedBy`. -/
def nounIsBased (fieldModulus : Nat) : Nock.Noun → Bool
  | .atom value => decide (value < fieldModulus)
  | .cell left right => nounIsBased fieldModulus left && nounIsBased fieldModulus right

/-- `max-noun-logical-nodes` (`hoon/common/ztd/one.hoon:812`). -/
def maxNounLogicalNodes : Nat := 1_048_576

/-- Exact `based-noun-with-budget` (`ztd/one.hoon:818-830`): a preorder walk in which every atom
    and cell costs one node, failing when the budget is exhausted on entry and stopping at the
    first unbased head.  Returns the verdict and the remaining budget. -/
def basedNounWithBudget (fieldModulus : Nat) : Nock.Noun → Nat → Bool × Nat
  | _, 0 => (false, 0)
  | .atom value, remaining + 1 => (decide (value < fieldModulus), remaining)
  | .cell left right, remaining + 1 =>
      let head := basedNounWithBudget fieldModulus left remaining
      if head.1 then basedNounWithBudget fieldModulus right head.2 else (false, head.2)

/-- Exact `based-noun` (`ztd/one.hoon:813-817`), which the note-data and hashlock-preimage checks
    of `tx-engine-1.hoon` call. -/
def basedNoun (fieldModulus : Nat) (noun : Nock.Noun) : Bool :=
  (basedNounWithBudget fieldModulus noun maxNounLogicalNodes).1

/-- Field-based noun validity shared with the modular/full-Nock research.  Values go through the
    budgeted `based-noun` that `tx-engine-1.hoon` calls. -/
def isBased (fieldModulus : Nat) (data : NoteData) : Bool :=
  data.keys.Nodup && data.all fun entry =>
    decide (entry.key < fieldModulus) &&
      basedNoun fieldModulus entry.value

/-- Insert with the same right-biased collision policy as `~(uni z-by left) right`. -/
def put (entry : NoteDataEntry) (data : NoteData) : NoteData :=
  entry :: data.filter fun existing => existing.key != entry.key

/-- Right-biased union, abstracting only from the canonical z-map tree shape. -/
def merge (left right : NoteData) : NoteData := right.foldl (fun data entry => data.put entry) left

/-- Exact `num-of-leaves:shape` of Hoon's `rep z-by` note-data reduction.  The fold starts at the
    null atom and prepends `[key value]` for each entry, so tree balance does not participate. -/
def wordCount (data : NoteData) : Nat :=
  (data.map fun entry => 1 + entry.value.leaves).sum + 1

end NoteData

/-- The m-of-n lock retained by a V0 note while it is spent through a V1 `%0` spend.  Public keys
    remain nouns in this dependency-light semantic layer; the canonical/Cheetah layer decodes and
    verifies their exact affine-point representation. -/
structure LegacyLock where
  threshold : Nat
  pubkeys : List Nock.Noun
deriving Repr, DecidableEq, Inhabited

namespace LegacyLock

def based (fieldModulus : Nat) (lock : LegacyLock) : Bool :=
  decide (lock.threshold ≤ 255) && decide (lock.pubkeys.length ≤ 255) && lock.pubkeys.Nodup &&
    lock.pubkeys.all (NoteData.nounIsBased fieldModulus)

end LegacyLock

/-- The two note families admitted by the pinned V1 balance. -/
inductive NoteKind where
  | legacy (lock : LegacyLock)
  | witness
deriving Repr, DecidableEq, Inhabited

/-- A UTXO in the mixed V0/V1 balance consumed by the V1 transaction engine.  V0-only fields not
    consulted by `%0` contextual validation are outside this state slice. -/
structure Note where
  originPage : PageNumber
  name : Name
  noteData : NoteData
  assets : Coins
  kind : NoteKind := .witness
deriving Repr, DecidableEq, Inhabited

/-- A V1 seed carries value from one parent note toward an output lock root.  `outputSource` is the
    already-hashed semantic projection of Hoon's optional source constraint. -/
structure Seed where
  outputSource : Option Source := none
  lockRoot : Digest
  noteData : NoteData := []
  gift : Coins
  parentHash : Digest
deriving Repr, DecidableEq, Inhabited

namespace Seed

def normalized (seed : Seed) : Seed := { seed with outputSource := none }

def based (fieldModulus : Nat) (seed : Seed) : Bool :=
  (match seed.outputSource with
    | none => true
    | some source => source.hash.based fieldModulus) &&
    seed.lockRoot.based fieldModulus && seed.noteData.isBased fieldModulus &&
    decide (seed.gift < fieldModulus) && seed.parentHash.based fieldModulus

end Seed

/-- One hashlock preimage entry from the witness's canonical z-map. -/
structure HaxPreimage where
  hash : Digest
  value : Nock.Noun
deriving Repr, DecidableEq, Inhabited

/-! ## V1 lock semantics

The Hoon lock checker receives the current page, the input note's origin page, a spend signature
hash, and the witness. TIP5 compression, recursive noun hashing, and PKH/Schnorr verification are
supplied operations; Merkle traversal, condition hashing, first-name binding, protocol-fund
routing, primitive dispatch, conjunction, timelock arithmetic, hashlock lookup, burn rejection,
and the Bythos full-proof gate are concrete.
-/

structure TimRange where
  min : Option PageNumber := none
  max : Option PageNumber := none
deriving Repr, DecidableEq, Inhabited

namespace TimRange

def based (fieldModulus : Nat) (range : TimRange) : Bool :=
  (match range.min with
    | none => true
    | some value => decide (value < fieldModulus)) &&
  (match range.max with
    | none => true
    | some value => decide (value < fieldModulus))

end TimRange

structure Tim where
  relative : TimRange := {}
  absolute : TimRange := {}
deriving Repr, DecidableEq, Inhabited

namespace Tim

/-- Executable counterpart of `Satisfied`, used by contextual lock validation. -/
def satisfied (now since : PageNumber) (tim : Tim) : Bool :=
  (match tim.relative.min with
    | none => true
    | some value => decide (since + value ≤ now)) &&
  ((match tim.relative.max with
      | none => true
      | some value => decide (now ≤ since + value)) &&
    ((match tim.absolute.min with
        | none => true
        | some value => decide (value ≤ now)) &&
      (match tim.absolute.max with
        | none => true
        | some value => decide (now ≤ value))))

def relativeOnly (min max : Option PageNumber) : Tim :=
  { relative := { min, max } }

def absoluteOnly (min max : Option PageNumber) : Tim :=
  { absolute := { min, max } }

def based (fieldModulus : Nat) (tim : Tim) : Bool :=
  tim.relative.based fieldModulus && tim.absolute.based fieldModulus

end Tim

inductive DigestTree where
  | empty
  | node (value : Digest) (left right : DigestTree)
deriving Repr, DecidableEq, Inhabited

namespace DigestTree

/-- Accumulator form of Hoon `tap` order for z-sets: right subtree, root, left subtree. -/
def tapAcc : DigestTree → List Digest → List Digest
  | .empty, acc => acc
  | .node value left right, acc => right.tapAcc (value :: left.tapAcc acc)

def tap (tree : DigestTree) : List Digest := tree.tapAcc []

def based (fieldModulus : Nat) (tree : DigestTree) : Bool :=
  let values := tree.tap
  values.Nodup && values.all (Digest.based fieldModulus)

end DigestTree

structure Pkh where
  threshold : Nat
  hashes : DigestTree
deriving Repr, DecidableEq, Inhabited

namespace Pkh

def based (fieldModulus : Nat) (pkh : Pkh) : Bool :=
  decide (pkh.threshold < fieldModulus) && pkh.hashes.based fieldModulus

end Pkh

inductive LockPrimitive where
  | pkh (value : Pkh)
  | tim (value : Tim)
  | hax (hashes : DigestTree)
  | burn
deriving Repr, DecidableEq, Inhabited

namespace LockPrimitive

def based (fieldModulus : Nat) : LockPrimitive → Bool
  | .pkh value => value.based fieldModulus
  | .tim value => value.based fieldModulus
  | .hax hashes => hashes.based fieldModulus
  | .burn => true

end LockPrimitive

abbrev SpendCondition := List LockPrimitive

namespace SpendCondition

def based (fieldModulus : Nat) (condition : SpendCondition) : Bool :=
  condition.all (LockPrimitive.based fieldModulus)

end SpendCondition

inductive LockProofKind where
  | stub
  | full
deriving Repr, DecidableEq, Inhabited

/-- The proof root is the committed lock-tree root; `path` lists sibling digests from the revealed
    spend-condition leaf upward. -/
structure MerkleProof where
  root : Digest := 0
  path : List Digest := []
deriving Repr, DecidableEq, Inhabited

namespace MerkleProof

def based (fieldModulus : Nat) (proof : MerkleProof) : Bool :=
  proof.root.based fieldModulus && proof.path.all (Digest.based fieldModulus)

/-- Consume one sibling per axis edge. Even axes are left children; odd axes are right children.
    Returning the residual axis makes short and overlong paths fail closed in `verify`. -/
def climb (hashPair : Digest → Digest → Digest) :
    Nat → Digest → List Digest → Option (Nat × Digest)
  | axis, leaf, [] => some (axis, leaf)
  | axis, leaf, sibling :: path =>
      if axis ≤ 1 then
        none
      else if axis % 2 = 0 then
        climb hashPair (axis / 2) (hashPair leaf sibling) path
      else
        climb hashPair ((axis - 1) / 2) (hashPair sibling leaf) path

/-- Exact executable shape of Hoon `verify-merk-proof:merkle`. -/
def verify (hashPair : Digest → Digest → Digest) (leaf : Digest) (axis : Nat)
    (proof : MerkleProof) : Bool :=
  match climb hashPair axis leaf proof.path with
  | some (1, computedRoot) => computedRoot == proof.root
  | _ => false

end MerkleProof

/-- Pinned `protocol-fund-address` at Nockchain commit
    `ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`. -/
def protocolFundAddress : Digest :=
  { limb0 := 13_130_133_062_073_903_951
    limb1 := 1_191_984_430_015_599_204
    limb2 := 17_319_250_990_710_904_412
    limb3 := 17_420_827_555_783_266_508
    limb4 := 11_944_284_716_063_472_062 }

/-- Pinned `fund-note-firstname` for the exceptional protocol-fund recovery path. -/
def fundNoteFirstName : Digest :=
  { limb0 := 6_139_911_769_483_382_741
    limb1 := 12_121_992_084_557_217_086
    limb2 := 17_637_793_540_960_197_804
    limb3 := 11_620_351_453_333_851_244
    limb4 := 10_824_671_861_832_611_580 }

/-- Semantic V1 witness envelope. The lock-Merkle proof and PKH signature retain their exact nouns
    here so the transition interface stays independent of one cryptographic implementation. The
    canonical/TIP5 layer separately types and hashes both sub-schemas. -/
structure Witness where
  proofKind : LockProofKind := .stub
  spendCondition : SpendCondition := []
  axis : Nat := 1
  merkleProof : MerkleProof := {}
  lockMerkleProof : Nock.Noun
  pkhSignature : Nock.Noun
  hax : List HaxPreimage
  tim : Nat := 0
deriving Repr, DecidableEq, Inhabited

namespace Witness

def empty : Witness :=
  { lockMerkleProof := .atom 0
    pkhSignature := .atom 0
    hax := [] }

/-- Exact leaf count of the retained Hoon z-map noun.  Every digest/value node contributes its
    payload leaves, and a binary tree with `n` nodes has `n + 1` null branches. -/
def haxWordCount (hax : List HaxPreimage) : Nat :=
  (hax.map fun entry => 5 + entry.value.leaves).sum + hax.length + 1

/-- Exact `num-of-leaves:shape` of a V1 witness `[lmp pkh-signature hax ~]`. -/
def wordCount (witness : Witness) : Nat :=
  witness.lockMerkleProof.leaves + witness.pkhSignature.leaves +
    haxWordCount witness.hax + 1

def based (fieldModulus : Nat) (witness : Witness) : Bool :=
  decide (witness.tim = 0) && witness.spendCondition.based fieldModulus &&
    decide (witness.axis < fieldModulus) && witness.merkleProof.based fieldModulus &&
    (witness.hax.map (·.hash)).Nodup &&
    NoteData.nounIsBased fieldModulus witness.lockMerkleProof &&
    NoteData.nounIsBased fieldModulus witness.pkhSignature &&
    witness.hax.all fun entry =>
      entry.hash.based fieldModulus && NoteData.basedNoun fieldModulus entry.value

end Witness

/-- Cryptographic operations called by the concrete lock semantics. Merkle traversal, first-name
    derivation, protocol-fund constants/binding, and activation routing are ordinary Lean data and
    predicates; only TIP5 compression, recursive noun hashing, and PKH/Schnorr checking remain
    operations. -/
structure LockOperations where
  hashPair : Digest → Digest → Digest
  verifyPkh : Pkh → Digest → Nock.Noun → Bool
  verifyLegacy : LegacyLock → Digest → Nock.Noun → Bool
  hashNoun : Nock.Noun → Digest
  /-- Hoon `verify-signatures:spend-1`: batch-verify every witness PKH entry against the spend
      signing digest during raw transaction validation.  The pinned source runs this before any
      note lookup and independently of whether the revealed spend condition uses `%pkh`. -/
  verifyPkhSignatures : Digest → Nock.Noun → Bool := fun _ _ => true
  /-- Hoon `verify-signatures:spend-0`: batch-verify every legacy signature-map entry against the
      spend signing digest during raw transaction validation. -/
  verifyLegacySignatures : Digest → Nock.Noun → Bool := fun _ _ => true

/-- In the pinned source the raw batch verifier is a conjunct of both contextual checkers
    (`verify:spend-0` and `check:pkh`), so a faithful instantiation cannot accept a lock or legacy
    policy whose signatures the raw stage rejects.  `Cheetah.lockOperations` satisfies both laws. -/
structure LockOperations.SignatureCoherent (operations : LockOperations) : Prop where
  pkh : ∀ policy message signature,
    operations.verifyPkh policy message signature = true →
      operations.verifyPkhSignatures message signature = true
  legacy : ∀ lock message signature,
    operations.verifyLegacy lock message signature = true →
      operations.verifyLegacySignatures message signature = true

def hashLeaf (operations : LockOperations) (value : Nat) : Digest :=
  operations.hashNoun (.atom value)

namespace DigestTree

/-- Hash the retained canonical z-set tree as Hoon `hashable:z-set`. -/
def hash (operations : LockOperations) : DigestTree → Digest
  | .empty => hashLeaf operations 0
  | .node value left right =>
      operations.hashPair value
        (operations.hashPair (left.hash operations) (right.hash operations))

end DigestTree

def optionalNatHash (operations : LockOperations) : Option Nat → Digest
  | none => hashLeaf operations 0
  | some value => operations.hashPair (hashLeaf operations 0) (hashLeaf operations value)

def Tim.hash (operations : LockOperations) (tim : Tim) : Digest :=
  operations.hashPair
    (operations.hashPair (optionalNatHash operations tim.relative.min)
      (optionalNatHash operations tim.relative.max))
    (operations.hashPair (optionalNatHash operations tim.absolute.min)
      (optionalNatHash operations tim.absolute.max))

def Pkh.hash (operations : LockOperations) (pkh : Pkh) : Digest :=
  operations.hashPair (hashLeaf operations pkh.threshold) (pkh.hashes.hash operations)

def pkhTag : Nat := 6_843_248
def timTag : Nat := 7_170_420
def haxTag : Nat := 7_889_256
def burnTag : Nat := 7_238_242

def LockPrimitive.hash (operations : LockOperations) : LockPrimitive → Digest
  | .pkh value => operations.hashPair (hashLeaf operations pkhTag) (value.hash operations)
  | .tim value => operations.hashPair (hashLeaf operations timTag) (value.hash operations)
  | .hax hashes => operations.hashPair (hashLeaf operations haxTag) (hashes.hash operations)
  | .burn => operations.hashPair (hashLeaf operations burnTag) (hashLeaf operations 0)

def SpendCondition.hash (operations : LockOperations) : SpendCondition → Digest
  | [] => hashLeaf operations 0
  | primitive :: primitives =>
      operations.hashPair (primitive.hash operations) (hash operations primitives)

def lockFirstName (operations : LockOperations) (merkleRoot : Digest) : Digest :=
  operations.hashPair (hashLeaf operations 0) merkleRoot

structure LockContext where
  now : PageNumber
  since : PageNumber
  sigHash : Digest
  witness : Witness
  bythosPhase : PageNumber

def haxSatisfied (hashNoun : Nock.Noun → Digest) (witness : List HaxPreimage)
    (required : List Digest) : Bool :=
  required.all fun hash =>
    match witness.find? fun entry => entry.hash == hash with
    | none => false
    | some entry => hashNoun entry.value == hash

namespace LockPrimitive

def satisfied (operations : LockOperations) (ctx : LockContext) : LockPrimitive → Bool
  | .pkh value => operations.verifyPkh value ctx.sigHash ctx.witness.pkhSignature
  | .tim value => value.satisfied ctx.now ctx.since
  | .hax hashes => haxSatisfied operations.hashNoun ctx.witness.hax hashes.tap
  | .burn => false

end LockPrimitive

namespace SpendCondition

def satisfied (operations : LockOperations) (ctx : LockContext)
    (condition : SpendCondition) : Bool :=
  condition.all (LockPrimitive.satisfied operations ctx)

end SpendCondition

def LockContext.satisfied (operations : LockOperations) (lockRoot : Digest)
    (ctx : LockContext) : Bool :=
  let primitivesSatisfied := ctx.witness.spendCondition.satisfied operations ctx
  let spendConditionHash := ctx.witness.spendCondition.hash operations
  if lockRoot = fundNoteFirstName then
    spendConditionHash == protocolFundAddress && primitivesSatisfied
  else
      (match ctx.witness.proofKind with
        | .stub => true
        | .full => decide (ctx.bythosPhase ≤ ctx.now)) &&
      (match ctx.witness.proofKind with
        | .stub => decide (ctx.witness.axis = 1)
        | .full => true) &&
      lockFirstName operations ctx.witness.merkleProof.root == lockRoot &&
      ctx.witness.merkleProof.verify operations.hashPair spendConditionHash
        ctx.witness.axis &&
      primitivesSatisfied

/-- Authorization payload selected by the Hoon `%0`/`%1` spend union.  The legacy signature noun
    retains its exact z-map tree because both transaction hashing and word-count fees depend on it. -/
inductive SpendAuthorization where
  | legacy (signature : Nock.Noun)
  | witness (witness : Witness)
deriving Repr, DecidableEq, Inhabited

namespace SpendAuthorization

def based (fieldModulus : Nat) : SpendAuthorization → Bool
  | .legacy signature => NoteData.nounIsBased fieldModulus signature
  | .witness wit => Witness.based fieldModulus wit

def wordCount : SpendAuthorization → Nat
  | .legacy signature => signature.leaves
  | .witness wit => Witness.wordCount wit

end SpendAuthorization

/-- One entry in the Hoon `z-map nname spend`, including either exact spend-union arm. -/
structure Spend where
  input : Name
  authorization : SpendAuthorization
  seeds : List Seed
  fee : Coins
deriving Repr, DecidableEq, Inhabited

namespace Spend

def gifts (spend : Spend) : Coins := (spend.seeds.map (·.gift)).sum

def based (fieldModulus : Nat) (spend : Spend) : Bool :=
  !spend.seeds.isEmpty && spend.seeds.Nodup &&
    spend.input.lockRoot.based fieldModulus && spend.input.sourceHash.based fieldModulus &&
    spend.authorization.based fieldModulus &&
    decide (spend.fee < fieldModulus) && spend.seeds.all (Seed.based fieldModulus)

end Spend

structure RawTx where
  id : Digest
  spends : List Spend
deriving Repr, DecidableEq, Inhabited

namespace RawTx

def inputs (tx : RawTx) : List Name := tx.spends.map (·.input)

def allSeeds (tx : RawTx) : List Seed := tx.spends.flatMap (·.seeds)

def totalGifts (tx : RawTx) : Coins := (tx.spends.map Spend.gifts).sum

def totalFees (tx : RawTx) : Coins := (tx.spends.map (·.fee)).sum

def based (fieldModulus : Nat) (tx : RawTx) : Bool :=
  tx.id.based fieldModulus && !tx.spends.isEmpty && tx.inputs.Nodup &&
    tx.spends.all (Spend.based fieldModulus)

end RawTx

structure Output where
  note : Note
  /-- Seed contribution trace in transaction traversal order.  Hoon serializes this field as a
      canonical z-set, so exact correspondence is by unique membership rather than list order once
      seeds arrive through distinct spends.  `derivedSourceHash` is responsible for hashing the
      canonical set represented by this collection. -/
  seeds : List Seed
deriving Repr, DecidableEq, Inhabited

namespace Output

/-- The raw lock root represented by an output's nonempty seed contribution trace.  The default
    is irrelevant for `buildOutputs`, whose partition theorem proves that every output is
    nonempty. -/
def rawLockRoot (output : Output) : Digest :=
  match output.seeds with
  | [] => 0
  | seed :: _ => seed.lockRoot

end Output

abbrev Ledger := List Note

namespace Ledger

def lookup (ledger : Ledger) (name : Name) : Option Note := ledger.find? fun note => note.name == name

def contains (ledger : Ledger) (name : Name) : Bool := (ledger.lookup name).isSome

def erase (ledger : Ledger) (name : Name) : Ledger := ledger.filter fun note => note.name != name

def names (ledger : Ledger) : List Name := ledger.map (·.name)

/-- Total value held by the live-note projection of Hoon's balance map. -/
def totalAssets (ledger : Ledger) : Coins := (ledger.map (·.assets)).sum

end Ledger

/-- Consensus operations that remain outside this transaction-state slice.  Note-data leaf
    counting and Bythos fee arithmetic are concrete below; hash and lock operations remain explicit
    abstraction boundaries. -/
structure Parameters where
  fieldModulus : Nat
  bythosPhase : PageNumber
  parentHashPhase : PageNumber
  maxNoteDataSize : Nat
  minimumFeeFloor : Coins
  baseFee : Coins
  inputFeeDivisor : Nat
  noteHash : Note → Digest
  /-- Hoon `first:nname`: domain-separate and hash a seed lock root before storing it in a note
      name.  The identity default preserves lightweight examples that abstract from TIP5. -/
  nameFirstHash : Digest → Digest := id
  /-- Hash the canonical seed set represented by the supplied semantic collection.  Callers pass
      transaction traversal order; a concrete implementation must canonicalize and deduplicate as
      Hoon's `z-set` does before hashing. -/
  derivedSourceHash : List Seed → Digest
  sourceHash : Source → Digest
  txId : List Spend → Digest
  signatureHash : Spend → Digest
  lockOperations : LockOperations

inductive RejectReason where
  | malformedTransaction
  | transactionIdMismatch
  /-- Hoon `verify-signatures:spends` failed inside `validate:raw-tx`, before any contextual
      note lookup.  Retaining this stage separately is what makes the public cord projection a
      function: the later `legacyVerifyFailed` and `lockFailed` reasons can only arise once every
      raw signature has verified. -/
  | rawSignatureInvalid
  | noteDataExceedsMaxSize
  | inputMissing
  | spendVersionMismatch
  | legacyVerifyFailed
  | parentHashMismatch
  | lockFailed
  | legacyGiftsAndFeeMismatch
  | currentGiftsAndFeeMismatch
  | insufficientFee
  | outputSourceMismatch
  | outputAlreadyExists
deriving Repr, DecidableEq, Inhabited

namespace RejectReason

/-- Stable external name for corpus observations.  These names describe the Lean abstraction
    corresponding to the Hoon engine's rejection cords. -/
def code : RejectReason → String
  | .malformedTransaction => "malformed-transaction"
  | .transactionIdMismatch => "transaction-id-mismatch"
  | .rawSignatureInvalid => "raw-signature-invalid"
  | .noteDataExceedsMaxSize => "note-data-exceeds-max-size"
  | .inputMissing => "input-missing"
  | .spendVersionMismatch => "spend-version-mismatch"
  | .legacyVerifyFailed => "legacy-verify-failed"
  | .parentHashMismatch => "parent-hash-mismatch"
  | .lockFailed => "lock-failed"
  | .legacyGiftsAndFeeMismatch => "gifts-and-fee-mismatch"
  | .currentGiftsAndFeeMismatch => "gifts-and-fee-mismatch"
  | .insufficientFee => "insufficient-fee"
  | .outputSourceMismatch => "output-source-mismatch"
  | .outputAlreadyExists => "output-already-exists"

end RejectReason

structure State where
  ledger : Ledger
  height : PageNumber
  fees : Coins := 0
deriving Repr, DecidableEq, Inhabited

namespace State

/-- Assets still spendable in the ledger plus fees already accumulated by the transaction engine. -/
def accountedAssets (state : State) : Coins := state.ledger.totalAssets + state.fees

end State

def outputName (params : Parameters) (lockRoot : Digest) (seeds : List Seed) : Name :=
  { lockRoot := params.nameFirstHash lockRoot
    sourceHash := params.derivedSourceHash (seeds.map Seed.normalized) }

/-- Transaction-order right-biased note-data fold for a nonempty seed contribution trace. -/
def aggregateSeedNoteData : List Seed → NoteData
  | [] => []
  | seed :: seeds => seeds.foldl (fun data next => data.merge next.noteData) seed.noteData

def singletonOutput
    (params : Parameters) (height : PageNumber) (seed : Seed) : Output :=
  { note :=
      { originPage := height
        name := outputName params seed.lockRoot [seed]
        noteData := seed.noteData
        assets := seed.gift }
    seeds := [seed] }

def appendSeed (params : Parameters) (output : Output) (seed : Seed) : Output :=
  let seeds := output.seeds ++ [seed]
  { note :=
      { output.note with
        name := outputName params seed.lockRoot seeds
        noteData := output.note.noteData.merge seed.noteData
        assets := output.note.assets + seed.gift }
    seeds := seeds }

namespace Output

end Output

def insertSeed
    (params : Parameters) (height : PageNumber) (seed : Seed) : List Output → List Output
  | [] => [singletonOutput params height seed]
  | output :: outputs =>
      if output.seeds.any fun existing => existing.lockRoot == seed.lockRoot then
        appendSeed params output seed :: outputs
      else
        output :: insertSeed params height seed outputs

/-- `tx::build-outputs`: group every seed in the transaction by lock root, merging assets and
    right-biased note data and deriving one source hash from the normalized seed collection. -/
def buildOutputs (params : Parameters) (height : PageNumber) (tx : RawTx) : List Output :=
  tx.allSeeds.foldl (fun outputs seed => insertSeed params height seed outputs) []

def contributionsAt (root : Digest) : List Output → List Seed
  | [] => []
  | output :: outputs =>
      (if output.rawLockRoot = root then output.seeds else []) ++ contributionsAt root outputs

/-- Pre-Bythos output charging: count each seed's note data before cross-spend aggregation. -/
def legacySeedWordCount (tx : RawTx) : Nat :=
  (tx.allSeeds.map fun seed => NoteData.wordCount seed.noteData).sum

/-- Bythos output charging: count the note data stored on each lock-root-aggregated output. -/
def mergedSeedWordCount (params : Parameters) (height : PageNumber) (tx : RawTx) : Nat :=
  ((buildOutputs params height tx).map fun output =>
    NoteData.wordCount output.note.noteData).sum

def seedWordCount (params : Parameters) (height : PageNumber) (tx : RawTx) : Nat :=
  if params.bythosPhase ≤ height then
    mergedSeedWordCount params height tx
  else
    legacySeedWordCount tx

/-- Both sides of the Bythos boundary charge the exact encoded authorization noun: the legacy
    signature z-map for `%0`, or `[lmp pkh-signature hax ~]` for `%1`. -/
def witnessWordCount (tx : RawTx) : Nat :=
  (tx.spends.map fun spend => spend.authorization.wordCount).sum

def effectiveBaseFee (params : Parameters) (height : PageNumber) : Coins :=
  if params.bythosPhase ≤ height then params.baseFee else 2 * params.baseFee

def witnessFeeDivisor (params : Parameters) (height : PageNumber) : Nat :=
  if params.bythosPhase ≤ height then params.inputFeeDivisor else 1

/-- Exact `calculate-min-fee:spends`: phase-gated seed aggregation, doubled legacy base fee,
    phase-gated input discount, and the consensus minimum floor. -/
def minimumFee (params : Parameters) (height : PageNumber) (tx : RawTx) : Coins :=
  let baseFee := effectiveBaseFee params height
  let seedFee := seedWordCount params height tx * baseFee
  let witnessFee := witnessWordCount tx * baseFee / witnessFeeDivisor params height
  max (seedFee + witnessFee) params.minimumFeeFloor

def totalOutputAssets (outputs : List Output) : Coins := (outputs.map (·.note.assets)).sum

/-- Total value named by a spend list in the pre-transaction ledger.  Missing inputs contribute
    zero only to keep this projection total; successful contextual validation proves every lookup
    is present. -/
def totalInputAssets (ledger : Ledger) : List Spend → Coins
  | [] => 0
  | spend :: spends =>
      ((ledger.lookup spend.input).map (·.assets)).getD 0 +
        totalInputAssets ledger spends

namespace Output

def sourceConstraintsHold (params : Parameters) (output : Output) : Bool :=
  output.seeds.all fun seed =>
    match seed.outputSource with
    | none => true
    | some expected => params.sourceHash expected == output.note.name.sourceHash

end Output

def mergedNoteDataWithinLimit
    (params : Parameters) (height : PageNumber) (tx : RawTx) : Bool :=
  (buildOutputs params height tx).all fun output =>
    NoteData.wordCount output.note.noteData ≤ params.maxNoteDataSize

def parentHashesHold (params : Parameters) (height : PageNumber) (note : Note)
    (spend : Spend) : Bool :=
  height < params.parentHashPhase || spend.seeds.all fun seed => seed.parentHash == params.noteHash note

/-- `%0` inherited the V0 replay guard and therefore binds every seed to its parent note at every
    height; the later Logos activation only gates `%1` spends. -/
def legacyParentHashesHold (params : Parameters) (note : Note) (spend : Spend) : Bool :=
  spend.seeds.all fun seed => seed.parentHash == params.noteHash note

/-- Construct the exact dynamic context used by Hoon `check:check-context` and evaluate its
    concrete gate/primitive structure against the note's committed lock root. -/
def lockSatisfied (params : Parameters) (height : PageNumber) (note : Note)
    (spend : Spend) (witness : Witness) : Bool :=
  let ctx : LockContext :=
    { now := height
      since := note.originPage
      sigHash := params.signatureHash spend
      witness
      bythosPhase := params.bythosPhase }
  ctx.satisfied params.lockOperations note.name.lockRoot

def validateSpend (params : Parameters) (height : PageNumber) (ledger : Ledger)
    (spend : Spend) : Except RejectReason Unit :=
  match ledger.lookup spend.input with
  | none => .error .inputMissing
  | some note =>
      match note.kind, spend.authorization with
      | .legacy lock, .legacy signature =>
          if !legacyParentHashesHold params note spend then
            .error .legacyVerifyFailed
          else if !params.lockOperations.verifyLegacy lock (params.signatureHash spend) signature then
            .error .legacyVerifyFailed
          else if spend.gifts + spend.fee ≠ note.assets then
            .error .legacyGiftsAndFeeMismatch
          else
            .ok ()
      | .witness, .witness witness =>
          if !parentHashesHold params height note spend then
            .error .parentHashMismatch
          else if !lockSatisfied params height note spend witness then
            .error .lockFailed
          else if spend.gifts + spend.fee ≠ note.assets then
            .error .currentGiftsAndFeeMismatch
          else
            .ok ()
      | _, _ => .error .spendVersionMismatch

def validateSpends (params : Parameters) (height : PageNumber) (ledger : Ledger) :
    List Spend → Except RejectReason Unit
  | [] => .ok ()
  | spend :: spends => do
      validateSpend params height ledger spend
      validateSpends params height ledger spends

def validateContext (params : Parameters) (state : State) (tx : RawTx) :
    Except RejectReason Unit := do
  if !mergedNoteDataWithinLimit params state.height tx then
    throw .noteDataExceedsMaxSize
  validateSpends params state.height state.ledger tx.spends

/-- Hoon `verify-signatures:spends` for one spend: `%0` spends batch-verify every legacy
    signature-map entry and `%1` spends batch-verify every witness PKH entry, both against the
    spend signing digest.  Neither arm consults the input note, so this is a raw-stage check. -/
def Spend.rawSignaturesValid (params : Parameters) (spend : Spend) : Bool :=
  match spend.authorization with
  | .legacy signature =>
      params.lockOperations.verifyLegacySignatures (params.signatureHash spend) signature
  | .witness witness =>
      params.lockOperations.verifyPkhSignatures (params.signatureHash spend) witness.pkhSignature

/-- Hoon `verify-signatures:spends` over the complete spend map. -/
def RawTx.rawSignaturesValid (params : Parameters) (tx : RawTx) : Bool :=
  tx.spends.all (Spend.rawSignaturesValid params)

/-- Hoon `validate:raw-tx`: field-boundedness and basic spend shape (`based`), the stored
    transaction ID against the recomputed one, and the raw batch signature stage
    (`validate:spends`).  Every failure here is reported publicly as the broad `%v1-tx-invalid`
    cord; the three semantic reasons retain the source sub-stage. -/
def validateStructure (params : Parameters) (tx : RawTx) : Except RejectReason Unit :=
  if !tx.based params.fieldModulus then
    .error .malformedTransaction
  else if tx.id != params.txId tx.spends then
    .error .transactionIdMismatch
  else if !tx.rawSignaturesValid params then
    .error .rawSignatureInvalid
  else
    .ok ()

def addOutputs : Ledger → List Output → Except RejectReason Ledger
  | ledger, [] => .ok ledger
  | ledger, output :: outputs =>
      if ledger.contains output.note.name then
        .error .outputAlreadyExists
      else
        addOutputs (output.note :: ledger) outputs

def consumeInputs : Ledger → List Spend → Except RejectReason Ledger
  | ledger, [] => .ok ledger
  | ledger, spend :: spends =>
      if ledger.contains spend.input then
        consumeInputs (ledger.erase spend.input) spends
      else
        .error .inputMissing

/-- Pure model of `tx-acc::v1-to-v1`.  Failed validation returns no successor state, so additions
    and removals are committed atomically exactly as in the functional Hoon accumulator. -/
def process (params : Parameters) (state : State) (tx : RawTx) : Except RejectReason State := do
  match validateStructure params tx with
  | .error reason => .error reason
  | .ok _ =>
      let outputs := buildOutputs params state.height tx
      if !outputs.all (Output.sourceConstraintsHold params) then
        .error .outputSourceMismatch
      else
        match validateContext params state tx with
        | .error reason => .error reason
        | .ok _ =>
            if tx.totalFees < minimumFee params state.height tx then
              .error .insufficientFee
            else
              match addOutputs state.ledger outputs with
              | .error reason => .error reason
              | .ok withOutputs =>
                  match consumeInputs withOutputs tx.spends with
                  | .error reason => .error reason
                  | .ok finalLedger =>
                      .ok { state with
                        ledger := finalLedger
                        fees := state.fees + tx.totalFees }

end V1
end NockchainTx

