/-
# Executable V1 transaction examples

Small witnesses for the modeled consensus branches.  These are Lean-level executable checks, not a
claim of byte-level conformance with the Hoon implementation.
-/

import NockchainTx.CurrentV1

namespace NockchainTx
namespace V1.Examples

def params : Parameters where
  fieldModulus := 97
  bythosPhase := 0
  parentHashPhase := 0
  maxNoteDataSize := 16
  minimumFeeFloor := 2
  baseFee := 0
  inputFeeDivisor := 1
  noteHash := fun _ => 9
  derivedSourceHash := fun _ => 42
  sourceHash := (·.hash)
  txId := fun _ => 7
  signatureHash := fun _ => 0
  lockOperations :=
    { hashPair := fun _ _ => 1
      verifyPkh := fun _ _ _ => true
      verifyLegacy := fun _ _ _ => true
      hashNoun := fun _ => 0 }

def inputName : Name := { lockRoot := 1, sourceHash := 2 }

def inputNote : Note :=
  { originPage := 10
    name := inputName
    noteData := []
    assets := 10 }

def seed : Seed :=
  { lockRoot := 3
    gift := 8
    parentHash := 9 }

def spend : Spend :=
  { input := inputName
    authorization := .witness Witness.empty
    seeds := [seed]
    fee := 2 }

def tx : RawTx := { id := 7, spends := [spend] }

def state : State := { ledger := [inputNote], height := 100 }

def outputNote : Note :=
  { originPage := 100
    name := { lockRoot := 3, sourceHash := 42 }
    noteData := []
    assets := 8 }

example : process params state tx =
    .ok { ledger := [outputNote], height := 100, fees := 2 } := by
  rfl

example : validateSpend params 100 [] spend = .error .inputMissing := by
  rfl

def badParentSpend : Spend := { spend with seeds := [{ seed with parentHash := 8 }] }

example : validateSpend params 100 [inputNote] badParentSpend = .error .parentHashMismatch := by
  rfl

def unbalancedSpend : Spend := { spend with seeds := [{ seed with gift := 7 }] }

example : validateSpend params 100 [inputNote] unbalancedSpend =
    .error .currentGiftsAndFeeMismatch := by
  rfl

def mergeSeedA : Seed :=
  { lockRoot := 5
    noteData := [{ key := 1, value := .atom 11 }]
    gift := 4
    parentHash := 9 }

def mergeSeedB : Seed :=
  { lockRoot := 5
    noteData := [{ key := 1, value := .atom 12 }]
    gift := 5
    parentHash := 9 }

def mergeSpendA : Spend :=
  { spend with
    seeds := [mergeSeedA]
    fee := 6 }

def mergeSpendB : Spend :=
  { spend with
    input := { lockRoot := 6, sourceHash := 7 }
    seeds := [mergeSeedB]
    fee := 5 }

def mergeTx : RawTx := { id := 7, spends := [mergeSpendA, mergeSpendB] }

/-- Seeds from separate spends with the same lock root form one output; assets add and the later
    canonical seed wins a duplicate note-data key, matching z-map `uni`. -/
example : buildOutputs params 100 mergeTx =
    [{ note :=
        { originPage := 100
          name := { lockRoot := 5, sourceHash := 42 }
          noteData := [{ key := 1, value := .atom 12 }]
          assets := 9 }
       seeds := [mergeSeedA, mergeSeedB] }] := by
  rfl

/-- Hoon verifies every witness signature during raw validation even when the revealed spend
    condition contains no `%pkh` primitive.  With the same empty-condition witness that the
    successful `tx` example uses, an operation set whose raw batch verifier rejects still passes
    the contextual check, and only the raw stage rejects the transaction. -/
def unsignedHashlockGap : Parameters :=
  { params with
    lockOperations := { params.lockOperations with verifyPkhSignatures := fun _ _ => false } }

example : validateContext unsignedHashlockGap state tx = .ok () := by
  rfl

example : tx.rawSignaturesValid unsignedHashlockGap = false := by
  rfl

example : process unsignedHashlockGap state tx = .error .rawSignatureInvalid := by
  rfl

end V1.Examples
end NockchainTx
