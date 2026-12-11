/-
  Wallet/Tx/ExecFast/Defs.lean — the note/transaction hashing path, parameterised by `HashOps`.

  Every def here is a TEXTUAL COPY (same namespace as the original, name + `F`) of a vendored / Exec def that reaches the reference
  `Tip5.hashTen` / `hashVarlen`, with (a) each reaching callee renamed to its `F` copy, (b) `Hashable` field-notation
  `.hash` / `.hash?` made explicit, and (c) `hashTenF` / `hashVarlenF` = the `[HashOps]` fields.  `[HashOps]` is a section
  variable, so every def takes it as an instance argument.  Instantiating at `HashOps.spec` is definitionally the reference
  (equality: `Wallet.Tx.ExecFast.Proofs`).  Mathlib-free.  NockchainTx/* itself is untouched.
-/
import NockchainTx.Tip5TxDefs
import NockchainTx.CheetahDefs
import NockchainTx.NoteHashBindingDefs
import NockchainTx.MixedNoteHashBindingDefs
import NockchainTx.SpendBindingDefs
import Wallet.Tx.Exec.Bytes
import Wallet.Tx.Exec.VerifyTx
import Wallet.Tx.ExecFast.Ops
set_option autoImplicit true

open Wallet.Tx.ExecFast (HashOps)
variable [H : HashOps]

namespace NockchainTx.Tip5
def hashTenF (input : List Nat) : List Nat := H.hashTen input
def hashVarlenF (input : List Nat) : List Nat := H.hashVarlen input
end NockchainTx.Tip5


/-! ## NockchainTx.Tip5Defs -/

namespace NockchainTx.Tip5
open Nock
open NockchainTx.V1
def hashTenDigestF (left right : Digest) : Digest :=
  digestOfLimbs (hashTenF (left.limbs ++ right.limbs))
end NockchainTx.Tip5

namespace NockchainTx.Tip5
open Nock
open NockchainTx.V1
def hashNounF (noun : Noun) : Digest :=
  digestOfLimbs (hashVarlenF ((nounLeaves noun).length :: (nounLeaves noun ++ nounDyck noun)))
end NockchainTx.Tip5

namespace NockchainTx.Tip5
open Nock
open NockchainTx.V1
def hashNoun?F (noun : Noun) : Option Digest :=
  if nounHashInputBased noun then some (hashNounF noun) else none
end NockchainTx.Tip5

namespace NockchainTx.Tip5
open Nock
open NockchainTx.V1
/-- Hoon's `gor-tip`: order by the TIP5 noun digest, with `dor-tip` as collision fallback. -/
def gorTip?F (left right : Noun) : Option Bool := do
  let leftTip ← hashNoun?F left
  let rightTip ← hashNoun?F right
  return if leftTip = rightTip then dorTip left right else digestLess leftTip rightTip
end NockchainTx.Tip5

namespace NockchainTx.Tip5
open Nock
open NockchainTx.V1
/-- Hoon's `mor-tip`: order by a second TIP5 compression of the noun digest. -/
def morTip?F (left right : Noun) : Option Bool := do
  let leftTip ← hashNoun?F left
  let rightTip ← hashNoun?F right
  let leftDouble := hashTenDigestF leftTip leftTip
  let rightDouble := hashTenDigestF rightTip rightTip
  return if leftDouble = rightDouble then dorTip left right else digestLess leftDouble rightDouble
end NockchainTx.Tip5

namespace NockchainTx.Tip5.Hashable
open Nock
open NockchainTx.V1
def hashF : Hashable → Digest
  | .leaf noun => hashNounF noun
  | .digest value => value
  | .pair left right => hashTenDigestF (Hashable.hashF left) (Hashable.hashF right)
end NockchainTx.Tip5.Hashable

namespace NockchainTx.Tip5.Hashable
open Nock
open NockchainTx.V1
/-- Checked hashable entrypoint. The total `hashF` above is its arithmetic extension outside the
    consensus field-based input domain. -/
def hash?F (value : Hashable) : Option Digest :=
  if value.based then some (Hashable.hashF value) else none
end NockchainTx.Tip5.Hashable

namespace NockchainTx.Tip5.Hashable
open Nock
open NockchainTx.V1
/-- Hoon `hashF-hashable (hashable noun)`, used by V1 `%hax`.  This is intentionally distinct
    from `Tip5.hashNounF`: the latter models `hashF-noun-varlen`, while this function hashes each
    atom with the variable-length sponge and combines cells with `hashF-ten-cell`. -/
def hashNounRecursiveF (noun : Noun) : Digest :=
  (Hashable.hashF (ofNoun noun))
end NockchainTx.Tip5.Hashable

/-! ## NockchainTx.CanonicalDefs -/

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
/-- Exact recursive bounds-and-heap checkF shared by `apt:z-by` and `apt:z-in` in
    `hoon/common/zoon.hoon`. `lower`/`upper` are search-order bounds; direct children must also be
    strictly below their parent in `mor-tip` priority. -/
def zTreeAptBounds?F (key? : Noun → Option Noun) :
    Option Noun → Option Noun → Noun → Option Bool
  | _, _, .atom 0 => some true
  | lower, upper, .cell payload (.cell left right) => do
      let key ← key? payload
      let lowerOkay ← match lower with
        | none => some true
        | some lowerKey => strictOrder? NockchainTx.Tip5.gorTip?F lowerKey key
      let upperOkay ← match upper with
        | none => some true
        | some upperKey => strictOrder? NockchainTx.Tip5.gorTip?F key upperKey
      let leftRoot ← zTreeRootKey? key? left
      let leftHeapOkay ← match leftRoot with
        | none => some true
        | some leftKey => strictOrder? NockchainTx.Tip5.morTip?F key leftKey
      let rightRoot ← zTreeRootKey? key? right
      let rightHeapOkay ← match rightRoot with
        | none => some true
        | some rightKey => strictOrder? NockchainTx.Tip5.morTip?F key rightKey
      let leftOkay ← zTreeAptBounds?F key? lower (some key) left
      let rightOkay ← zTreeAptBounds?F key? (some key) upper right
      return lowerOkay && upperOkay && leftHeapOkay && rightHeapOkay && leftOkay && rightOkay
  | _, _, _ => none
termination_by _ _ noun => noun.size
decreasing_by
  all_goals
    simp [Noun.size]
    omega
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def zTreeApt?F (key? : Noun → Option Noun) (noun : Noun) : Option Bool :=
  zTreeAptBounds?F key? none none noun
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
/-- Decode a z-map only when its raw key tree satisfies Hoon's `apt:z-by` mold predicate. -/
def zMapApt?F (key? : Noun → Option κ) (value? : Noun → Option υ) (noun : Noun) :
    Option (ZMap κ υ) := do
  if ← zTreeApt?F zMapKeyNoun? noun then
    zMap? key? value? noun
  else
    none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
/-- Decode a z-set only when its raw item tree satisfies Hoon's `apt:z-in` mold predicate. -/
def zSetApt?F (value? : Noun → Option α) (noun : Noun) : Option (ZSet α) := do
  if ← zTreeApt?F some noun then zSet? value? noun else none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1.ZTree
open Nock
open NockchainTx.V1
/-- Executable transcription of Hoon `put:z-in`, parameterized by the exact noun used for set
    equality and `gor-tip`/`mor-tip` ordering.  Comparator failure is explicit (`none`): the model's TIP5 noun
    ordering is defined only for field-based inputs. -/
def putSet?F (valueNoun : α → Noun) (value : α) : ZTree α → Option (ZTree α)
  | .empty => some (.node value .empty .empty)
  | .node current left right =>
      if valueNoun value = valueNoun current then
        some (.node current left right)
      else do
        if ← NockchainTx.Tip5.gorTip?F (valueNoun value) (valueNoun current) then
          match ← putSet?F valueNoun value left with
          | .empty => none
          | .node child childLeft childRight =>
              if ← NockchainTx.Tip5.morTip?F (valueNoun current) (valueNoun child) then
                return .node current (.node child childLeft childRight) right
              else
                return .node child childLeft (.node current childRight right)
        else
          match ← putSet?F valueNoun value right with
          | .empty => none
          | .node child childLeft childRight =>
              if ← NockchainTx.Tip5.morTip?F (valueNoun current) (valueNoun child) then
                return .node current left (.node child childLeft childRight)
              else
                return .node child (.node current left childLeft) childRight
end NockchainTx.Canonical.V1.ZTree

namespace NockchainTx.Canonical.V1.ZTree
open Nock
open NockchainTx.V1
/-- Hoon `gas:z-in`: insert a list from head to tail into an existing canonical set tree. -/
def gasSet?F (valueNoun : α → Noun) : ZTree α → List α → Option (ZTree α)
  | tree, [] => some tree
  | tree, value :: values => do
      let tree ← putSet?F valueNoun value tree
      gasSet?F valueNoun tree values
end NockchainTx.Canonical.V1.ZTree

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def noteData?F (noun : Noun) : Option NoteData :=
  zMapApt?F atom? some noun
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def note?F : Noun → Option Note
  | .cell (.atom 1)
      (.cell (.atom originPage) (.cell name (.cell noteData (.atom assets)))) =>
      return {
        version := 1
        originPage
        name := ← name? name
        noteData := ← noteData?F noteData
        assets }
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def seed?F : Noun → Option Seed
  | .cell outputSource
      (.cell lockRoot (.cell noteData (.cell (.atom gift) parentHash))) =>
      return {
        outputSource := ← unit? source? outputSource
        lockRoot := ← digest? lockRoot
        noteData := ← noteData?F noteData
        gift
        parentHash := ← digest? parentHash }
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def seeds?F (noun : Noun) : Option Seeds := zSetApt?F seed?F noun
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def legacySignature?F (noun : Noun) : Option LegacySignature :=
  zMapApt?F schnorrPubkey? schnorrSignature? noun
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def legacyLock?F : Noun → Option LegacyLock
  | .cell (.atom threshold) pubkeys =>
      return { threshold, pubkeys := ← zSetApt?F schnorrPubkey? pubkeys }
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def legacyNote?F : Noun → Option LegacyNote
  | .cell (.cell (.atom 0) (.cell (.atom originPage) timelock))
      (.cell name (.cell lock (.cell source (.atom assets)))) =>
      return {
        originPage
        timelock := ← legacyTimelock? timelock
        name := ← name? name
        lock := ← legacyLock?F lock
        source := ← source? source
        assets }
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def versionedNote?F : Noun → Option VersionedNote
  | noun@(.cell (.cell _ _) _) => legacyNote?F noun |>.map .legacy
  | noun@(.cell (.atom _) _) => note?F noun |>.map .witness
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def pkhSignature?F (noun : Noun) : Option PkhSignature :=
  zMapApt?F digest? pkhSignatureValue? noun
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def pkh?F : Noun → Option Pkh
  | .cell (.atom threshold) hashes => return {
      threshold
      hashes := ← zSetApt?F digest? hashes }
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def lockPrimitive?F : Noun → Option LockPrimitive
  | .cell (.atom tag) payload =>
      if tag = pkhTag then .pkh <$> pkh?F payload
      else if tag = timTag then .tim <$> tim? payload
      else if tag = haxTag then .hax <$> zSetApt?F digest? payload
      else if tag = burnTag && payload = .atom 0 then some .burn
      else none
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def spendCondition?F (noun : Noun) : Option SpendCondition := do
  let primitives ← properList? noun
  primitives.mapM lockPrimitive?F
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def lockMerkleProof?F : Noun → Option LockMerkleProof
  | .cell (.atom version) (.cell spendCondition (.cell (.atom axis) proof)) => do
      if version != fullTag then none
      return .full (← spendCondition?F spendCondition) axis (← merkleProof? proof)
  | .cell spendCondition (.cell (.atom axis) proof) =>
      return .stub (← spendCondition?F spendCondition) axis (← merkleProof? proof)
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
/-- Decode the exact witness tuple and require its dynamic `tim` slot to be null (the shape of the
    transcribed witness type). -/
def witness?F : Noun → Option Witness
  | .cell lockMerkleProof
      (.cell pkhSignature (.cell hax (.atom 0))) =>
      return {
        lockMerkleProof
        pkhSignature
        hax := ← zMapApt?F digest? some hax }
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def spend0?F : Noun → Option Spend0
  | .cell signature (.cell seeds (.atom fee)) =>
      return { signature := ← legacySignature?F signature, seeds := ← seeds?F seeds, fee }
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def spend1?F : Noun → Option Spend1
  | .cell witness (.cell seeds (.atom fee)) =>
      return { witness := ← witness?F witness, seeds := ← seeds?F seeds, fee }
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def spend?F : Noun → Option Spend
  | .cell (.atom 0) spend => return .legacy (← spend0?F spend)
  | .cell (.atom 1) spend => return .witness (← spend1?F spend)
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def rawTx?F : Noun → Option RawTx
  | .cell (.atom 1) (.cell id spends) =>
      return { version := 1, id := ← digest? id, spends := ← zMapApt?F name? spend?F spends }
  | _ => none
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
/-- Decode the revealed LMP while crossing into the semantic engine so lock kind and primitives
    remain available to contextual validation instead of being hidden behind a Boolean oracle. -/
def witnessToSemantic?F (witness : Witness) : Option NockchainTx.V1.Witness := do
  let proof ← lockMerkleProof?F witness.lockMerkleProof
  let pkhSignature ← pkhSignature?F witness.pkhSignature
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
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
/-- Cross either exact spend-union arm into the mixed semantic engine.  Canonical decoding retains
    the legacy z-map shape, and this projection additionally enforces V0 signature `based` before
    exposing its noun to the dependency-light verifier boundary. -/
def spendToSemantic?F (input : Name) : Spend → Option NockchainTx.V1.Spend
  | .legacy spend => do
      if !legacySignatureBased NockchainTx.Tip5.prime spend.signature then none
      return {
        input
        authorization := .legacy (legacySignatureNoun spend.signature)
        seeds := spend.seeds.tap.map seedToSemantic
        fee := spend.fee }
  | .witness spend => do
      let witness ← witnessToSemantic?F spend.witness
      return {
        input
        authorization := .witness witness
        seeds := spend.seeds.tap.map seedToSemantic
        fee := spend.fee }
end NockchainTx.Canonical.V1

namespace NockchainTx.Canonical.V1
open Nock
open NockchainTx.V1
def rawTxToSemantic?F (raw : RawTx) : Option NockchainTx.V1.RawTx := do
  let spends ← raw.spends.tap.mapM fun (input, spend) => spendToSemantic?F input spend
  return { id := raw.id, spends }
end NockchainTx.Canonical.V1

/-! ## NockchainTx.Tip5TxDefs -/

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Exact `first:nname` used when a raw seed lock root becomes the first digest of an output note
    name: `hashF-hashable [leaf+& hashF+lock]`. -/
def nameFirstDigestF (lockRoot : Digest) : Digest :=
  (Hashable.hashF (Hashable.pair (.leaf (.atom 0)) (.digest lockRoot)))
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def lockMerkleProofHashable?F : LockMerkleProof → Option Hashable
  | .full spendCondition axis proof => do
      let spendCondition ← Hashable.hash?F (spendConditionHashable spendCondition)
      let merkleProof ← Hashable.hash?F (merkleProofHashable proof)
      return .tuple [
        .leaf (.atom NockchainTx.Canonical.V1.fullTag),
        .digest spendCondition,
        .leaf (.atom axis),
        .digest merkleProof]
  | .stub spendCondition _axis proof => do
      let spendCondition ← Hashable.hash?F (spendConditionHashable spendCondition)
      let merkleProof ← Hashable.hash?F (merkleProofHashable proof)
      let sentinel : Digest := {
        limb0 := 1_988_594_973_584_463_658
        limb1 := 8_158_631_336_633_700_141
        limb2 := 2_161_567_007_650_232_260
        limb3 := 460_329_990_575_991_155
        limb4 := 8_368_574_252_173_164_961 }
      return .tuple [.digest spendCondition, .digest sentinel, .digest merkleProof]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def pkhSignatureHashable?F : PkhSignature → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node (pkh, value) left right => do
      let pubkey ← Tip5.hashNoun?F value.pubkey.noun
      let left ← pkhSignatureHashable?F left
      let right ← pkhSignatureHashable?F right
      return .tuple [
        .pair (.digest pkh) <|
          .pair (.digest pubkey) (.leaf value.signature.noun),
        left,
        right]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Exact recursive `hashable:signature:v0`.  The public key is recursively TIP5-hashed, while
    the two-scalar Schnorr signature remains the leaf payload committed by the enclosing hashF. -/
def legacySignatureHashable?F : LegacySignature → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node (pubkey, signature) left right => do
      let pubkey ← Tip5.hashNoun?F pubkey.noun
      let left ← legacySignatureHashable?F left
      let right ← legacySignatureHashable?F right
      return .tuple [
        .pair (.digest pubkey) (.leaf signature.noun),
        left,
        right]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def legacyPubkeysHashable?F : ZSet NockchainTx.Canonical.V1.SchnorrPubkey → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node pubkey left right => do
      let pubkey ← Tip5.hashNoun?F pubkey.noun
      let left ← legacyPubkeysHashable?F left
      let right ← legacyPubkeysHashable?F right
      return .tuple [.digest pubkey, left, right]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def legacyLockHashable?F (lock : LegacyLock) : Option Hashable := do
  let pubkeys ← legacyPubkeysHashable?F lock.pubkeys
  return .pair (.leaf (.atom lock.threshold)) pubkeys
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Exact `hashable:nnote:v0`: the nested note head and tail are retained, and the timelock,
    name, lock, and source are independently hashed before entering the outer tree. -/
def legacyNoteHashable?F (note : LegacyNote) : Option Hashable := do
  let timelock ← (Hashable.hash?F (legacyTimelockHashable note.timelock))
  let name ← (Hashable.hash?F (nameHashable note.name))
  let lock ← legacyLockHashable?F note.lock >>= Hashable.hash?F
  let source ← (Hashable.hash?F (sourceHashable note.source))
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
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def legacyNoteDigest?F (note : LegacyNote) : Option Digest :=
  legacyNoteHashable?F note >>= Hashable.hash?F
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def seedHashable?F (seed : Seed) : Option Hashable := do
  let noteData ← (Hashable.hash?F (noteDataHashable seed.noteData))
  return .tuple [
    .digest seed.lockRoot,
    .digest noteData,
    .leaf (.atom seed.gift),
    .digest seed.parentHash]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def seedsHashable?F : Seeds → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node seed left right => do
      let seed ← seedHashable?F seed
      let left ← seedsHashable?F left
      let right ← seedsHashable?F right
      return .tuple [seed, left, right]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Rebuild the Hoon seed z-set after stripping every optional output-source constraint.  This is
    the concrete `turn tap` + `gas:z-in` boundary used by `tx::build-outputs`. -/
def canonicalNormalizedSeeds?F (seeds : List Seed) : Option Seeds :=
  NockchainTx.Canonical.V1.ZTree.gasSet?F NockchainTx.Canonical.V1.seedNoun .empty
    (seeds.map NockchainTx.Canonical.V1.Seed.normalized)
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Exact `new-v1:nname` last-component digest for a source value. -/
def sourceNameDigest?F (source : Source) : Option Digest :=
  (Hashable.hash?F (.tuple [
    .leaf (.atom 0),
    sourceHashable source,
    .leaf (.atom 0)] : Hashable))
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def derivedSourceNameDigest?F (seedSetDigest : Digest) : Option Digest :=
  sourceNameDigest?F { hash := seedSetDigest, isCoinbase := false }
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Complete concrete source-name derivation from an arbitrary canonical-seed contribution list:
    normalize, canonicalize/deduplicate as a z-set, hashF the exact tree, then domain-separate the
    resulting non-coinbase source. -/
def derivedSourceHash?F (seeds : List Seed) : Option Digest := do
  let normalized ← canonicalNormalizedSeeds?F seeds
  let seedSetDigest ← seedsHashable?F normalized >>= Hashable.hash?F
  derivedSourceNameDigest?F seedSetDigest
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Reconstruct a canonical note-data z-map from the semantic transaction-order projection.  A
    duplicate key is rejected because such note data cannot pass current V1 structural validation. -/
def noteDataFromSemantic?F (data : NockchainTx.V1.NoteData) : Option NoteData :=
  if data.keys.Nodup then
    NockchainTx.Canonical.V1.ZTree.gasSet?F (fun entry : Nat × Nock.Noun => .atom entry.1)
      .empty (data.map fun entry => (entry.key, entry.value))
  else
    none
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def seedFromSemantic?F (seed : NockchainTx.V1.Seed) : Option Seed := do
  return {
    outputSource := seed.outputSource
    lockRoot := seed.lockRoot
    noteData := ← noteDataFromSemantic?F seed.noteData
    gift := seed.gift
    parentHash := seed.parentHash }
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Concrete source-name derivation at the semantic `Parameters` boundary. -/
def semanticDerivedSourceHash?F (seeds : List NockchainTx.V1.Seed) : Option Digest := do
  let canonicalSeeds ← seeds.mapM seedFromSemantic?F
  derivedSourceHash?F canonicalSeeds
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Total consensus parameter operation. Zero is a fallback for inputs outside the checked
    derivation's domain. `SourceHashDefinedness` proves it is unreachable after acceptance under
    the source field modulus and note-data size configuration. -/
def semanticDerivedSourceHashF (seeds : List NockchainTx.V1.Seed) : Digest :=
  (semanticDerivedSourceHash?F seeds).getD 0
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Unlike transaction-ID seed hashing, the signing preimage commits to `outputSource`. -/
def seedSignatureHashable?F (seed : Seed) : Option Hashable := do
  let noteData ← (Hashable.hash?F (noteDataHashable seed.noteData))
  return .tuple [
    optionalSourceHashable seed.outputSource,
    .digest seed.lockRoot,
    .digest noteData,
    .leaf (.atom seed.gift),
    .digest seed.parentHash]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def seedsSignatureHashable?F : Seeds → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node seed left right => do
      let seed ← seedSignatureHashable?F seed
      let left ← seedsSignatureHashable?F left
      let right ← seedsSignatureHashable?F right
      return .tuple [seed, left, right]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Hoon `sig-hashF:spend-1`: TIP5 of the signing seed tree paired with the fee. -/
def spend1SignatureDigest?F (spend : NockchainTx.Canonical.V1.Spend1) : Option Digest := do
  let seeds ← seedsSignatureHashable?F spend.seeds
  (Hashable.hash?F (Hashable.pair seeds (Hashable.leaf (.atom spend.fee))))
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def witnessHashable?F (witness : Witness) : Option Hashable := do
  let lockMerkleProof ← NockchainTx.Canonical.V1.lockMerkleProof?F witness.lockMerkleProof
  let lockMerkleProof ← lockMerkleProofHashable?F lockMerkleProof >>= Hashable.hash?F
  let pkhSignature ← NockchainTx.Canonical.V1.pkhSignature?F witness.pkhSignature
  let pkhSignature ← pkhSignatureHashable?F pkhSignature >>= Hashable.hash?F
  let hax ← (Hashable.hash?F (haxHashable witness.hax))
  return .tuple [
    .digest lockMerkleProof,
    .digest pkhSignature,
    .digest hax,
    .leaf (.atom 0)]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def spendHashable?F : Spend → Option Hashable
  | .legacy spend => do
      let signature ← legacySignatureHashable?F spend.signature
      let seeds ← seedsHashable?F spend.seeds
      return .pair (.leaf (.atom 0)) <| .tuple [
        signature,
        seeds,
        .leaf (.atom spend.fee)]
  | .witness spend => do
      let witness ← witnessHashable?F spend.witness
      let seeds ← seedsHashable?F spend.seeds
      return .pair (.leaf (.atom 1)) <| .tuple [
        witness,
        seeds,
        .leaf (.atom spend.fee)]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def spendsHashable?F : Spends → Option Hashable
  | .empty => some (.leaf (.atom 0))
  | .node (name, spend) left right => do
      let spend ← spendHashable?F spend
      let left ← spendsHashable?F left
      let right ← spendsHashable?F right
      return .tuple [
        .pair (nameHashable name) spend,
        left,
        right]
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def rawTxHashable?F (raw : RawTx) : Option Hashable := do
  let spends ← spendsHashable?F raw.spends
  return .pair (.leaf (.atom 1)) spends
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def rawTxDigest?F (raw : RawTx) : Option Digest :=
  (rawTxHashable?F raw).bind Tip5.Hashable.hash?F
end NockchainTx.Tip5Tx

/-! ## NockchainTx.CheetahDefs -/

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
def challengeF (scalar pubkey : AffinePoint) (message : Digest) : Nat :=
  let input := F6.limbs scalar.x ++ F6.limbs scalar.y ++ F6.limbs pubkey.x ++
    F6.limbs pubkey.y ++ message.limbs
  truncateToGroupOrder (NockchainTx.Tip5.digestOfLimbs (NockchainTx.Tip5.hashVarlenF input))
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
/-- Executable Jacobian verifier retaining the arithmetic outcome. `CheetahCoordinates` proves the
    coordinate formulas agree with the affine source under its explicit finiteness condition, and
    `CheetahOrder` discharges that condition for every accepted signature scalar. -/
def verifyResultF (pubkey : AffinePoint) (message : Digest)
    (signature : SchnorrSignature) : SignatureResult :=
  if !pubkey.based prime || !signature.based then .ok false
  else
    let chal := t8ToScalar signature.chal
    let sig := t8ToScalar signature.sig
    if chal = 0 || groupOrder ≤ chal || sig = 0 || groupOrder ≤ sig then .ok false
    else
      match (Point.ofAffine generator).scalarMul? sig,
          (Point.ofAffine pubkey).scalarMul? chal with
      | some positive, some negative =>
        match positive.add? negative.neg with
        | none => .error .divisionByZero
        | some sum =>
          match sum.affine? with
          | none => .error .divisionByZero
          | some scalar => .ok (challengeF scalar pubkey message == chal)
      | _, _ => .error .divisionByZero
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
/-- Acceptance projection; use `verifyResultF` when arithmetic bails are observable. -/
def verifyF (pubkey : AffinePoint) (message : Digest) (signature : SchnorrSignature) : Bool :=
  rejectOnError (verifyResultF pubkey message signature)
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
def pubkeyHashF (pubkey : AffinePoint) : Digest :=
  NockchainTx.Tip5.hashNounF pubkey.noun
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
def hashesMatchF (entries : List (Digest × PkhSignatureValue)) : Bool :=
  entries.all fun entry => pubkeyHashF entry.2.pubkey == entry.1
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
def signaturesValidF (message : Digest)
    (entries : List (Digest × PkhSignatureValue)) : Bool :=
  entries.all fun entry => verifyF entry.2.pubkey message entry.2.signature
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
def legacySignaturesValidF (message : Digest)
    (entries : List (SchnorrPubkey × SchnorrSignature)) : Bool :=
  entries.all fun entry => verifyF entry.1 message entry.2
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
def checkLegacyTypedF (lock : NockchainTx.V1.LegacyLock) (message : Digest)
    (signature : LegacySignature) : Bool :=
  legacyLockBased lock && legacySignatureBased prime signature &&
    legacyPolicySatisfied lock (legacyEntries signature) &&
    legacySignaturesValidF message (legacyEntries signature)
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
/-- Decode the exact canonical V0 signature z-map before applying its inherited m-of-n rule. -/
def checkLegacyF (lock : NockchainTx.V1.LegacyLock) (message : Digest)
    (signatureNoun : Nock.Noun) : Bool :=
  match legacySignature?F signatureNoun with
  | none => false
  | some signature => checkLegacyTypedF lock message signature
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
/-- Direct counterpart of `checkF:pkh` (transcribed), with the exact-`m` (not `at least m`) policy. -/
def checkTypedF (policy : NockchainTx.V1.Pkh) (message : Digest)
    (signature : PkhSignature) : Bool :=
  let entries := pkhEntries signature
  pkhSignatureBased prime signature &&
    (entries.length == policy.threshold) &&
    permitted policy entries &&
    hashesMatchF entries &&
    signaturesValidF message entries
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
/-- Decode the exact canonical z-map before entering the typed `%pkh` checker. -/
def checkF (policy : NockchainTx.V1.Pkh) (message : Digest) (signatureNoun : Nock.Noun) : Bool :=
  match pkhSignature?F signatureNoun with
  | none => false
  | some signature => checkTypedF policy message signature
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
/-- Exact `verifyF-signatures:spend-1` on the typed PKH witness map: every entry's Schnorr signature
    verifies against the spend signing digest.  Policy count, permitted hashes, and hashF agreement
    are contextual (`checkF:pkh`) and deliberately absent here. -/
def checkSignaturesTypedF (message : Digest) (signature : PkhSignature) : Bool :=
  pkhSignatureBased prime signature && signaturesValidF message (pkhEntries signature)
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
/-- Decode the canonical PKH witness map before the raw batch checkF. -/
def checkSignaturesF (message : Digest) (signatureNoun : Nock.Noun) : Bool :=
  match pkhSignature?F signatureNoun with
  | none => false
  | some signature => checkSignaturesTypedF message signature
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
/-- Exact `verifyF-signatures:spend-0` on the typed legacy signature map. -/
def checkLegacySignaturesTypedF (message : Digest) (signature : LegacySignature) : Bool :=
  legacySignatureBased prime signature && legacySignaturesValidF message (legacyEntries signature)
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
/-- Decode the canonical V0 signature z-map before the raw batch checkF. -/
def checkLegacySignaturesF (message : Digest) (signatureNoun : Nock.Noun) : Bool :=
  match legacySignature?F signatureNoun with
  | none => false
  | some signature => checkLegacySignaturesTypedF message signature
end NockchainTx.Cheetah

namespace NockchainTx.Cheetah
open NockchainTx.V1
open NockchainTx.Canonical.V1
/-- Exact cryptographic operations for canonical V1 lock replay. -/
def lockOperationsF : NockchainTx.V1.LockOperations :=
  { hashPair := NockchainTx.Tip5.hashTenDigestF
    verifyPkh := checkF
    verifyLegacy := checkLegacyF
    hashNoun := NockchainTx.Tip5.Hashable.hashNounRecursiveF
    verifyPkhSignatures := checkSignaturesF
    verifyLegacySignatures := checkLegacySignaturesF }
end NockchainTx.Cheetah

/-! ## NockchainTx.NoteHashBindingDefs -/

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Checked transcription of `nnote-1.hashable` and `nnote-1.hash`. The source mold fixes
    version 1; reject manually constructed records outside that mold as well. -/
def currentNoteDigest?F (note : Canonical.V1.Note) : Option V1.Digest := do
  if note.version != 1 then none else do
    let name ← (Hashable.hash?F (nameHashable note.name))
    let data ← (Hashable.hash?F (noteDataHashable note.noteData))
    (Hashable.hash?F (Hashable.tuple [.leaf (.atom 1), .leaf (.atom note.originPage),
      .digest name, .digest data, .leaf (.atom note.assets)]))
end NockchainTx.Tip5Tx

/-! ## NockchainTx.MixedNoteHashBindingDefs -/

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
def mixedNoteDigest?F : Canonical.V1.VersionedNote → Option V1.Digest
  | .legacy note => legacyNoteDigest?F note
  | .witness note => currentNoteDigest?F note
end NockchainTx.Tip5Tx

namespace NockchainTx.Tip5Tx
open Nock
open Tip5
/-- Checked finite table for both input-note versions, sharing the V1 adapter machinery. -/
def mixedNoteHashes?F (notes : List Canonical.V1.VersionedNote) : Option (List (V1.Note × V1.Digest)) :=
  NoteHashTable.build? Canonical.V1.versionedNoteToSemantic mixedNoteDigest?F notes
end NockchainTx.Tip5Tx

/-! ## NockchainTx.SpendBindingDefs -/

namespace NockchainTx.Tip5Tx
/-- `validate:output`'s checkF value, `hashF-hashable [leaf+& (hashable:source src) leaf+~]`.
    Zero is only a fallback for out-of-field sources, which structural validation rejects. -/
def semanticSourceHashF (source : Source) : Digest := (sourceNameDigest?F source).getD 0
end NockchainTx.Tip5Tx

/-! ## Wallet.Tx.Exec.Sem -/

namespace Wallet.Tx
open NockchainTx
/-- The canonical seed z-set of a semantic seed list, WITHOUT stripping `outputSource`
(the signing preimage commits to it, `Tip5Tx.seedsSignatureHashable?F`). -/
def seedsCanonical?F (seeds : List V1.Seed) : Option Canonical.V1.Seeds := do
  let cs ← seeds.mapM Tip5Tx.seedFromSemantic?F
  Canonical.V1.ZTree.gasSet?F Canonical.V1.seedNoun .empty cs
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
/-- Hoon `sig-hashF:spend` (tx-engine-1.hoon:772; spend-1 :1109-1113, spend-0 :1014-1018): the digest of
(seed z-set, fee).  The witness / legacy signature is not in the preimage, so a dummy one is used. -/
def sigHashSem?F (sp : V1.Spend) : Option V1.Digest := do
  let seeds ← seedsCanonical?F sp.seeds
  Tip5Tx.spend1SignatureDigest?F
    { witness := { lockMerkleProof := .atom 0, pkhSignature := .atom 0, hax := .empty }
      seeds, fee := sp.fee }
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
def sigHashSemF (sp : V1.Spend) : V1.Digest := (sigHashSem?F sp).getD 0
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
/-- Semantic spend → canonical spend (witness nouns are retained verbatim by the semantic layer). -/
def spendCanonical?F (sp : V1.Spend) : Option Canonical.V1.Spend := do
  let seeds ← seedsCanonical?F sp.seeds
  match sp.authorization with
  | .legacy sig =>
      let s ← Canonical.V1.legacySignature?F sig
      pure (.legacy { signature := s, seeds, fee := sp.fee })
  | .witness w =>
      let hax ← Canonical.V1.ZTree.gasSet?F
        (fun e : V1.Digest × Nock.Noun => Canonical.V1.digestNoun e.1) .empty
        (w.hax.map fun e => (e.hash, e.value))
      pure (.witness
        { witness := { lockMerkleProof := w.lockMerkleProof, pkhSignature := w.pkhSignature, hax }
          seeds, fee := sp.fee })
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
/-- Hoon `id:raw-tx` (tx-engine-1.hoon:1470-1474): digest of `[%1 spends]`; the stored id is not hashed
(`Tip5Tx.rawTxDigest_ignores_stored_id`). -/
def txIdSem?F (spends : List V1.Spend) : Option V1.Digest := do
  let cs ← spends.mapM fun sp => (fun s => (sp.input, s)) <$> spendCanonical?F sp
  let tree ← Canonical.V1.ZTree.gasSet?F
    (fun e : V1.Name × Canonical.V1.Spend => Canonical.V1.nameNoun e.1) .empty cs
  Tip5Tx.rawTxDigest?F { version := 1, id := 0, spends := tree }
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
def txIdSemF (spends : List V1.Spend) : V1.Digest := (txIdSem?F spends).getD 0
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
/-- Hash table of the supplied canonical parent notes (the reference checked `mixedNoteHashes?F`). -/
def noteTable?F (notes : List Canonical.V1.VersionedNote) : Option (List (V1.Note × V1.Digest)) :=
  Tip5Tx.mixedNoteHashes?F notes
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
/-- `hashF:nnote` on the semantic projection of the supplied canonical parents (legacy v0 notes
cannot be hashed from the semantic projection alone: it drops timelock/source, so the hashF is looked
up in the table built from the canonical notes). -/
def noteHashSemF (notes : List Canonical.V1.VersionedNote) (n : V1.Note) : V1.Digest :=
  Tip5Tx.mixedNoteHash ((noteTable?F notes).getD []) n
end Wallet.Tx

/-! ## Wallet.Tx.Exec.Valid -/

namespace Wallet.Tx
open NockchainTx
/-- Parameters derived from the context.  Fixed fields: field modulus (Tip5 prime), `min-fee=256`
(tx-engine-1.hoon:496), `base-fee=(bex 14)` (:498), `input-fee-divisor=4` (:500); hashes
and lock operations are the reference concrete Tip5 / Cheetah (`Wallet.Tx.Sem`, `Cheetah.lockOperationsF`). -/
def ed1ParamsF (c : TxCtx) : V1.Parameters :=
  { fieldModulus := Tip5.prime
    bythosPhase := c.bythosPhase
    parentHashPhase := c.parentHashPhase
    maxNoteDataSize := c.maxNoteDataSize
    minimumFeeFloor := 256
    baseFee := 2 ^ 14
    inputFeeDivisor := 4
    noteHash := noteHashSemF c.notes
    nameFirstHash := Tip5Tx.nameFirstDigestF
    derivedSourceHash := Tip5Tx.semanticDerivedSourceHashF
    sourceHash := Tip5Tx.semanticSourceHashF
    txId := txIdSemF
    signatureHash := sigHashSemF
    lockOperations := Cheetah.lockOperationsF }
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
def hashesDefinedBF (c : TxCtx) (tx : V1.RawTx) : Bool :=
  (noteTable?F c.notes).isSome && (txIdSem?F tx.spends).isSome &&
    tx.spends.all fun sp => (sigHashSem?F sp).isSome
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
def ed1ExtraBF (P : V1.Parameters) (c : TxCtx) (tx : V1.RawTx) : Bool :=
  hashesDefinedBF c tx && tx.spends.all (spendOverlayB P c)
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
def validBF (c : TxCtx) (tx : V1.RawTx) : Bool :=
  refValidB (ed1ParamsF c) c tx && ed1ExtraBF (ed1ParamsF c) c tx
end Wallet.Tx

/-! ## Wallet.Tx.Exec.VerifyTx -/

namespace Wallet.Tx
open NockchainTx
/-- Jobs of one spend: its legacy signature map (`%0`) or its witness pkh map (`%1`), all on the spend's sig-hashF. -/
def spendJobsF (sp : V1.Spend) : List Job :=
  let msg := (sigHashSemF sp).limbs
  match sp.authorization with
  | .legacy sig =>
      match Canonical.V1.legacySignature?F sig with
      | none => []
      | some s => (Cheetah.legacyEntries s).map fun e => jobOf msg e.1 e.2
  | .witness w =>
      match Canonical.V1.pkhSignature?F w.pkhSignature with
      | none => []
      | some s => (Cheetah.pkhEntries s).map fun e => jobOf msg e.2.pubkey e.2.signature
end Wallet.Tx

namespace Wallet.Tx
open NockchainTx
/-- Every `(pk, msg, c, s)` that the signature jobs list for `tx`.  (`c` is unused: the sig-hashF does
not depend on the context; the argument is kept for the stated interface.) -/
def sigJobsF (_c : TxCtx) (tx : V1.RawTx) : List Job :=
  tx.spends.flatMap spendJobsF
end Wallet.Tx

/-! ## Wallet.Tx.Exec.Witness -/

namespace Wallet.Tx.Witness
open NockchainTx
open Wallet.Tx
/-- Hoon `(list nnote)`: `~` or `[i t]`. -/
def noteList?F : Nock.Noun → Option (List Canonical.V1.VersionedNote)
  | .atom 0 => some []
  | .cell h t => do
      let n ← Canonical.V1.versionedNote?F h
      let r ← noteList?F t
      pure (n :: r)
  | _ => none
end Wallet.Tx.Witness

/-! ## Wallet.Tx.Exec.Bytes -/

namespace Wallet.Tx.Bytes
open NockchainTx
open Wallet.Tx
/-- The decoder of `Wallet.Tx.Witness.decodeCase`, after the cue. -/
def decodeNounF : Nock.Noun → Option (TxCtx × V1.RawTx)
  | .cell raw (.cell notes (.atom height)) => do
      let r ← Canonical.V1.rawTx?F raw
      let ns ← Wallet.Tx.Witness.noteList?F notes
      let tx ← Canonical.V1.rawTxToSemantic?F r
      pure (ed1Ctx height ns, tx)
  | _ => none
end Wallet.Tx.Bytes

namespace Wallet.Tx.Bytes
open NockchainTx
open Wallet.Tx
/-- Parse, keeping the cued noun (the noun determines the bytes; see `parseTxN_inj`). -/
def parseTxNF (b : ByteArray) : Except RejectReason (Nock.Noun × TxCtx × V1.RawTx) :=
  match parseNoun b.data.toList with
  | .error e => .error e
  | .ok n =>
    match decodeNounF n with
    | none => .error .decode
    | some x => .ok (n, x)
end Wallet.Tx.Bytes

namespace Wallet.Tx.Bytes
open NockchainTx
open Wallet.Tx
def parseTxF (b : ByteArray) : Except RejectReason (TxCtx × V1.RawTx) :=
  match parseTxNF b with
  | .error e => .error e
  | .ok (_, x) => .ok x
end Wallet.Tx.Bytes

