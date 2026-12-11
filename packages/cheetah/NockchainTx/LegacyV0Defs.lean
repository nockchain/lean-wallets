-- Split from NockchainTx/LegacyV0.lean (Nock Pure, Apache-2.0): definitions only, Mathlib-free. No def changed except that `private` was dropped from helper defs the proof module also uses. See NOTICE.

import NockchainTx.CurrentV1Defs

/-
# Legacy V0 transaction transition

Source anchor: `nockchain/nockchain@ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`,
`hoon/common/tx-engine.hoon:1278-1337` and `hoon/common/tx-engine-0.hoon`.

This module makes the common engine's outer V0 state transition concrete while retaining
preparation and validation as generic parameters for reusable transition theorems.  The companion
`LegacyV0Concrete` module instantiates both operations from the exact decoded raw transaction,
Cheetah verification, strict V0 input policy, and height-dependent output construction.  The
returned transaction is independently checked here for every structural and value fact needed by
the state machine.  Output insertion, exact-note input consumption, fee accumulation, timelock
enforcement, failure ordering, and atomicity are executable Lean definitions.
-/

namespace NockchainTx
namespace V0

open V1

structure TimelockRange where
  min : Option PageNumber := none
  max : Option PageNumber := none
deriving Repr, DecidableEq, Inhabited

namespace TimelockRange

def mergeLower : Option PageNumber → Option PageNumber → Option PageNumber
  | none, bound | bound, none => bound
  | some left, some right => some (Nat.max left right)

def mergeUpper : Option PageNumber → Option PageNumber → Option PageNumber
  | none, bound | bound, none => bound
  | some left, some right => some (Nat.min left right)

/-- Hoon `merge:timelock-range`: lower bounds intersect by maximum and upper bounds by minimum. -/
def merge (left right : TimelockRange) : TimelockRange :=
  { min := mergeLower left.min right.min
    max := mergeUpper left.max right.max }

def satisfied (height : PageNumber) (range : TimelockRange) : Bool :=
  (match range.min with | none => true | some bound => decide (bound ≤ height)) &&
  (match range.max with | none => true | some bound => decide (height ≤ bound))

end TimelockRange

/-- A V0 input retains the exact note expected at its key, the absolute range obtained by fixing
    that note's relative timelock at its origin page, and the fee carried by its signed spend. -/
structure Input where
  key : Name
  note : Note
  fixedTimelock : TimelockRange := {}
  fee : Coins := 0
deriving Repr, DecidableEq, Inhabited

def totalInputAssets (inputs : List Input) : Coins :=
  (inputs.map (·.note.assets)).sum

def totalInputFees (inputs : List Input) : Coins :=
  (inputs.map (·.fee)).sum

def totalOutputAssets (outputs : List Note) : Coins :=
  (outputs.map (·.assets)).sum

structure RawTx where
  noun : Nock.Noun
  id : Digest := 0
  encodedSize : Nat := 0
  totalFees : Coins := 0
deriving Repr, DecidableEq, Inhabited

/-- Result of Hoon `new:tx:v0`: inputs retain their expected notes and outputs are already born at
    the accumulator height.  `structurallyValidFor` below independently checks every fact needed
    to make the outer mutation value-safe. -/
structure PreparedTx where
  id : Digest
  totalSize : Nat
  totalFees : Coins
  timelockRange : TimelockRange
  inputs : List Input
  outputs : List Note
deriving Repr, DecidableEq, Inhabited

namespace PreparedTx

def inputNames (tx : PreparedTx) : List Name := tx.inputs.map (·.key)
def outputNames (tx : PreparedTx) : List Name := tx.outputs.map (·.name)
def inputAssets (tx : PreparedTx) : Coins := totalInputAssets tx.inputs
def outputAssets (tx : PreparedTx) : Coins := totalOutputAssets tx.outputs
def inputFees (tx : PreparedTx) : Coins := totalInputFees tx.inputs
def mergedTimelock (tx : PreparedTx) : TimelockRange :=
  tx.inputs.foldl (fun range input => range.merge input.fixedTimelock) {}

def noDuplicates [BEq α] : List α → Bool
  | [] => true
  | value :: values => !values.contains value && noDuplicates values

/-- Facts enforced by V0 raw/transaction validation and output construction that are relevant to
    the outer state transition.  Signature and TIP5 computation stay behind `Parameters.validate`;
    their concrete implementations are checked by the canonical/Cheetah layers. -/
def structurallyValidFor (tx : PreparedTx) (raw : RawTx) : Bool :=
  tx.id == raw.id &&
  tx.totalSize == raw.encodedSize &&
  tx.totalFees == raw.totalFees &&
  !tx.inputs.isEmpty &&
  noDuplicates tx.inputNames &&
  noDuplicates tx.outputNames &&
  tx.inputs.all (fun input => input.key == input.note.name) &&
  tx.timelockRange == tx.mergedTimelock &&
  tx.totalFees == tx.inputFees &&
  tx.inputAssets == tx.outputAssets + tx.totalFees

end PreparedTx

/-- Operations not expressible without choosing the exact TIP5 and Cheetah implementation.
    `prepare` corresponds to `new:tx:v0`; `validate` covers raw structure, IDs, signatures, output
    source constraints, and encoded-size validation before the concrete outer mutation begins. -/
structure Parameters where
  prepare : PageNumber → RawTx → PreparedTx
  validate : PageNumber → RawTx → PreparedTx → Bool

inductive RejectReason where
  | invalidTransaction
  | outputAlreadyExists
  | inputMissing
  | timelockFailed
deriving Repr, DecidableEq, Inhabited

namespace RejectReason

def code : RejectReason → String
  | .invalidTransaction => "tx-invalid"
  | .outputAlreadyExists => "output-already-exists"
  | .inputMissing => "input-missing"
  | .timelockFailed => "timelock-failed"

end RejectReason

structure State where
  ledger : Ledger
  fees : Coins := 0
deriving Repr, DecidableEq, Inhabited

namespace State

def accountedAssets (state : State) : Coins := state.ledger.totalAssets + state.fees

end State

def addOutputs : Ledger → List Note → Except RejectReason Ledger
  | ledger, [] => .ok ledger
  | ledger, output :: outputs =>
      if ledger.contains output.name then
        .error .outputAlreadyExists
      else
        addOutputs (output :: ledger) outputs

def consumeInputs : Ledger → Coins → List Input →
    Except RejectReason (Ledger × Coins)
  | ledger, fees, [] => .ok (ledger, fees)
  | ledger, fees, input :: inputs =>
      match ledger.lookup input.key with
      | none => .error .inputMissing
      | some actual =>
          if actual = input.note then
            consumeInputs (ledger.erase input.key) (fees + input.fee) inputs
          else
            .error .inputMissing

/-! ### Lookup calculus of the legacy mutation

Mirrors the V1 calculus in `Commutation.lean` for the private legacy helpers, so that the outer
transition can be described name by name and shown extensional in the ledger. -/

/-- The note a V0 output list would create under a name, if any. -/
def outputLookup (outputs : List Note) (name : Name) : Option Note :=
  outputs.find? fun note => note.name == name

/-- Concrete outer `v0-to-v0` transition.  The source order is significant: validation, all output
    insertions, all exact-note input consumptions, then the aggregate timelock check.  Because the
    function is pure, any rejection returns no partially mutated state. -/
def process (params : Parameters) (state : State) (height : PageNumber) (raw : RawTx) :
    Except RejectReason State :=
  let tx := params.prepare height raw
  if params.validate height raw tx then
    if tx.structurallyValidFor raw then
      match addOutputs state.ledger tx.outputs with
      | .error reason => .error reason
      | .ok withOutputs =>
          match consumeInputs withOutputs state.fees tx.inputs with
          | .error reason => .error reason
          | .ok (ledger, fees) =>
              if tx.timelockRange.satisfied height then
                .ok { ledger, fees }
              else
                .error .timelockFailed
    else
      .error .invalidTransaction
  else
    .error .invalidTransaction

/-! ### Lookup calculus of the outer transition -/

end V0
end NockchainTx

