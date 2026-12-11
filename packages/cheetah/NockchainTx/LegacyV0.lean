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
-- Modified from the original: definitions moved into NockchainTx/LegacyV0Defs.lean, which this file imports (`private` dropped on helper defs the proof module also uses).

import NockchainTx.LegacyV0Defs
import NockchainTx.CurrentV1

namespace NockchainTx
namespace V0

open V1

namespace TimelockRange

def Satisfied (height : PageNumber) (range : TimelockRange) : Prop :=
  (match range.min with | none => True | some bound => bound ≤ height) ∧
  (match range.max with | none => True | some bound => height ≤ bound)

theorem satisfied_eq_true_iff (height : PageNumber) (range : TimelockRange) :
    range.satisfied height = true ↔ range.Satisfied height := by
  rcases range with ⟨min, max⟩
  cases min <;> cases max <;> simp [satisfied, Satisfied]

theorem empty_satisfied (height : PageNumber) :
    ({} : TimelockRange).satisfied height = true := by
  rfl

end TimelockRange

namespace PreparedTx

def StructurallyValidFor (tx : PreparedTx) (raw : RawTx) : Prop :=
  tx.structurallyValidFor raw = true

theorem structurallyValidFor_eq_true_iff (tx : PreparedTx) (raw : RawTx) :
    tx.structurallyValidFor raw = true ↔ tx.StructurallyValidFor raw := by
  rfl

theorem StructurallyValidFor.conserves (tx : PreparedTx) (raw : RawTx)
    (hvalid : tx.StructurallyValidFor raw) :
    tx.inputAssets = tx.outputAssets + tx.totalFees := by
  simp [StructurallyValidFor, structurallyValidFor] at hvalid
  aesop

theorem StructurallyValidFor.fees (tx : PreparedTx) (raw : RawTx)
    (hvalid : tx.StructurallyValidFor raw) : tx.totalFees = tx.inputFees := by
  simp [StructurallyValidFor, structurallyValidFor] at hvalid
  aesop

theorem StructurallyValidFor.rawMetadata (tx : PreparedTx) (raw : RawTx)
    (hvalid : tx.StructurallyValidFor raw) :
    tx.id = raw.id ∧ tx.totalSize = raw.encodedSize ∧ tx.totalFees = raw.totalFees := by
  simp [StructurallyValidFor, structurallyValidFor] at hvalid
  aesop

theorem StructurallyValidFor.inputs_ne_nil (tx : PreparedTx) (raw : RawTx)
    (hvalid : tx.StructurallyValidFor raw) : tx.inputs ≠ [] := by
  intro hnil
  simp [StructurallyValidFor, structurallyValidFor, hnil] at hvalid

end PreparedTx

namespace RejectReason

end RejectReason

namespace State

def WellFormed (state : State) : Prop := state.ledger.WellFormed
end State

private theorem addOutputs_totalAssets (ledger result : Ledger) (outputs : List Note)
    (hadd : addOutputs ledger outputs = .ok result) :
    result.totalAssets = ledger.totalAssets + totalOutputAssets outputs := by
  induction outputs generalizing ledger result with
  | nil =>
      simp only [addOutputs, Except.ok.injEq] at hadd
      subst result
      simp [totalOutputAssets]
  | cons output outputs ih =>
      simp only [addOutputs] at hadd
      split at hadd
      · contradiction
      · rw [ih (ledger := output :: ledger) (result := result) hadd]
        simp only [Ledger.totalAssets, totalOutputAssets, List.map_cons, List.sum_cons]
        ac_rfl

private theorem addOutputs_preserves_wellFormed (ledger result : Ledger)
    (outputs : List Note) (hledger : ledger.WellFormed)
    (hadd : addOutputs ledger outputs = .ok result) : result.WellFormed := by
  induction outputs generalizing ledger result with
  | nil =>
      simp only [addOutputs, Except.ok.injEq] at hadd
      subst result
      exact hledger
  | cons output outputs ih =>
      simp only [addOutputs] at hadd
      split at hadd <;> rename_i habsent
      · contradiction
      · apply ih (ledger := output :: ledger) (result := result) (hadd := hadd)
        unfold Ledger.WellFormed Ledger.names at hledger ⊢
        simp only [List.map_cons, List.nodup_cons]
        constructor
        · intro hmem
          have hpresent : ledger.contains output.name = true :=
            (Ledger.contains_eq_true_iff ledger output.name).2 hmem
          exact habsent hpresent
        · exact hledger

private theorem consumeInputs_totalAssets (ledger result : Ledger) (fees resultFees : Coins)
    (inputs : List Input) (hledger : ledger.WellFormed)
    (hconsume : consumeInputs ledger fees inputs = .ok (result, resultFees)) :
    result.totalAssets + totalInputAssets inputs = ledger.totalAssets := by
  induction inputs generalizing ledger result fees resultFees with
  | nil =>
      simp only [consumeInputs, Except.ok.injEq, Prod.mk.injEq] at hconsume
      rcases hconsume with ⟨rfl, rfl⟩
      simp [totalInputAssets]
  | cons input inputs ih =>
      simp only [consumeInputs] at hconsume
      cases hlookup : ledger.lookup input.key with
      | none => simp [hlookup] at hconsume
      | some actual =>
          simp only [hlookup] at hconsume
          split at hconsume <;> rename_i hnote
          · subst actual
            have hinduction := ih (ledger := ledger.erase input.key) (result := result)
              (fees := fees + input.fee) (resultFees := resultFees)
              (Ledger.erase_wellFormed ledger input.key hledger) hconsume
            have herase := Ledger.totalAssets_erase_lookup ledger input.key input.note
              hledger hlookup
            simp only [totalInputAssets, List.map_cons, List.sum_cons]
            calc
              result.totalAssets + (input.note.assets + totalInputAssets inputs) =
                  (result.totalAssets + totalInputAssets inputs) + input.note.assets := by
                ac_rfl
              _ = (ledger.erase input.key).totalAssets + input.note.assets := by
                rw [hinduction]
              _ = ledger.totalAssets := herase
          · contradiction

private theorem consumeInputs_fees (ledger result : Ledger) (fees resultFees : Coins)
    (inputs : List Input)
    (hconsume : consumeInputs ledger fees inputs = .ok (result, resultFees)) :
    resultFees = fees + totalInputFees inputs := by
  induction inputs generalizing ledger result fees resultFees with
  | nil =>
      simp only [consumeInputs, Except.ok.injEq, Prod.mk.injEq] at hconsume
      rcases hconsume with ⟨_, rfl⟩
      simp [totalInputFees]
  | cons input inputs ih =>
      simp only [consumeInputs] at hconsume
      cases hlookup : ledger.lookup input.key with
      | none => simp [hlookup] at hconsume
      | some actual =>
          simp only [hlookup] at hconsume
          split at hconsume
          · rw [ih (ledger := ledger.erase input.key) (result := result)
              (fees := fees + input.fee) (resultFees := resultFees) hconsume]
            simp only [totalInputFees, List.map_cons, List.sum_cons]
            ac_rfl
          · contradiction

private theorem consumeInputs_preserves_wellFormed (ledger result : Ledger)
    (fees resultFees : Coins) (inputs : List Input) (hledger : ledger.WellFormed)
    (hconsume : consumeInputs ledger fees inputs = .ok (result, resultFees)) :
    result.WellFormed := by
  induction inputs generalizing ledger result fees resultFees with
  | nil =>
      simp only [consumeInputs, Except.ok.injEq, Prod.mk.injEq] at hconsume
      exact hconsume.1 ▸ hledger
  | cons input inputs ih =>
      simp only [consumeInputs] at hconsume
      cases hlookup : ledger.lookup input.key with
      | none => simp [hlookup] at hconsume
      | some actual =>
          simp only [hlookup] at hconsume
          split at hconsume
          · exact ih (ledger := ledger.erase input.key) (result := result)
              (fees := fees + input.fee) (resultFees := resultFees)
              (Ledger.erase_wellFormed ledger input.key hledger) hconsume
          · contradiction

/-! ### Lookup calculus of the legacy mutation

Mirrors the V1 calculus in `Commutation.lean` for the private legacy helpers, so that the outer
transition can be described name by name and shown extensional in the ledger. -/

theorem outputLookup_nil (name : Name) : outputLookup [] name = none := rfl

theorem outputLookup_cons (output : Note) (outputs : List Note) (name : Name) :
    outputLookup (output :: outputs) name =
      if output.name = name then some output else outputLookup outputs name := by
  unfold outputLookup
  by_cases h : output.name = name
  · simp [h]
  · simp [h]

theorem outputLookup_eq_none_iff (outputs : List Note) (name : Name) :
    outputLookup outputs name = none ↔ name ∉ outputs.map (·.name) := by
  unfold outputLookup
  rw [List.find?_eq_none]
  constructor
  · intro h hmem
    obtain ⟨output, houtput, hname⟩ := List.mem_map.1 hmem
    exact h output houtput (by simp [hname])
  · intro h output houtput hname
    exact h (List.mem_map.2 ⟨output, houtput, by simpa using hname⟩)

private theorem addOutputs_ok_not_contains (ledger result : Ledger) (outputs : List Note)
    (h : addOutputs ledger outputs = .ok result) :
    ∀ output ∈ outputs, ledger.contains output.name = false := by
  induction outputs generalizing ledger with
  | nil => simp
  | cons output outputs ih =>
    intro candidate hcandidate
    simp only [addOutputs] at h
    split_ifs at h with hc
    rcases List.mem_cons.1 hcandidate with rfl | hrest
    · simpa using hc
    · have hnext := ih (output :: ledger) h candidate hrest
      rw [Ledger.contains_eq, Ledger.lookup_cons] at hnext
      rw [Ledger.contains_eq]
      split_ifs at hnext with heq
      · simp at hnext
      · exact hnext

private theorem addOutputs_ok_lookup (ledger result : Ledger) (outputs : List Note)
    (h : addOutputs ledger outputs = .ok result) (name : Name) :
    result.lookup name = (outputLookup outputs name).or (ledger.lookup name) := by
  induction outputs generalizing ledger result with
  | nil =>
    simp only [addOutputs, Except.ok.injEq] at h
    subst h
    simp [outputLookup_nil]
  | cons output outputs ih =>
    simp only [addOutputs] at h
    split_ifs at h with hc
    have hrest := ih (output :: ledger) result h
    have hnone : outputLookup outputs output.name = none := by
      rw [outputLookup_eq_none_iff]
      intro hmem
      obtain ⟨other, hother, hname⟩ := List.mem_map.1 hmem
      have := addOutputs_ok_not_contains (output :: ledger) result outputs h other hother
      rw [Ledger.contains_eq, Ledger.lookup_cons, if_pos hname.symm] at this
      simp at this
    rw [hrest, outputLookup_cons, Ledger.lookup_cons]
    by_cases hname : output.name = name
    · subst hname
      simp [hnone]
    · simp [hname]

private theorem addOutputs_ext (ledger ledger' result : Ledger) (outputs : List Note)
    (hagree : ∀ output ∈ outputs, ledger'.contains output.name = ledger.contains output.name)
    (h : addOutputs ledger outputs = .ok result) :
    ∃ result', addOutputs ledger' outputs = .ok result' := by
  induction outputs generalizing ledger ledger' result with
  | nil => exact ⟨ledger', rfl⟩
  | cons output outputs ih =>
    simp only [addOutputs] at h ⊢
    split_ifs at h with hc
    have hc' : ¬ ledger'.contains output.name = true := by
      rw [hagree output (by simp)]
      exact hc
    rw [if_neg hc']
    refine ih (output :: ledger) (output :: ledger') result ?_ h
    intro candidate hcandidate
    rw [Ledger.contains_eq, Ledger.contains_eq, Ledger.lookup_cons, Ledger.lookup_cons]
    by_cases hname : output.name = candidate.name
    · simp [hname]
    · simp only [hname, ↓reduceIte]
      rw [← Ledger.contains_eq, ← Ledger.contains_eq]
      exact hagree candidate (by simp [hcandidate])

private theorem consumeInputs_ok_lookup (ledger result : Ledger) (fees resultFees : Coins)
    (inputs : List Input)
    (h : consumeInputs ledger fees inputs = .ok (result, resultFees)) (name : Name) :
    result.lookup name =
      if name ∈ inputs.map (·.key) then none else ledger.lookup name := by
  induction inputs generalizing ledger fees with
  | nil =>
    simp only [consumeInputs, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons input inputs ih =>
    simp only [consumeInputs] at h
    cases hlookup : ledger.lookup input.key with
    | none => simp [hlookup] at h
    | some actual =>
      simp only [hlookup] at h
      split at h
      · have hrest := ih (ledger.erase input.key) (fees + input.fee) h
        rw [hrest, Ledger.lookup_erase]
        by_cases hmem : name ∈ inputs.map (·.key)
        · simp [hmem]
        · by_cases hname : input.key = name
          · subst hname
            simp
          · simp [hmem, hname, Ne.symm hname]
      · contradiction

private theorem consumeInputs_ok_lookup_input (ledger result : Ledger) (fees resultFees : Coins)
    (inputs : List Input)
    (h : consumeInputs ledger fees inputs = .ok (result, resultFees))
    (input : Input) (hmem : input ∈ inputs) :
    ledger.lookup input.key = some input.note := by
  induction inputs generalizing ledger fees with
  | nil => simp at hmem
  | cons head inputs ih =>
    simp only [consumeInputs] at h
    cases hlookup : ledger.lookup head.key with
    | none => simp [hlookup] at h
    | some actual =>
      simp only [hlookup] at h
      split at h <;> rename_i hnote
      · rcases List.mem_cons.1 hmem with rfl | hrest
        · rw [hlookup, hnote]
        · have htail := ih (ledger.erase head.key) (fees + head.fee) h hrest
          rw [Ledger.lookup_erase] at htail
          by_cases heq : head.key = input.key
          · rw [if_pos heq] at htail
            exact absurd htail (by simp)
          · rw [if_neg heq] at htail
            exact htail
      · contradiction

private theorem consumeInputs_ext (ledger ledger' result : Ledger) (fees resultFees : Coins)
    (inputs : List Input)
    (hagree : ∀ input ∈ inputs, ledger'.lookup input.key = ledger.lookup input.key)
    (h : consumeInputs ledger fees inputs = .ok (result, resultFees)) :
    ∃ result', consumeInputs ledger' fees inputs = .ok (result', resultFees) := by
  induction inputs generalizing ledger ledger' fees with
  | nil =>
    simp only [consumeInputs, Except.ok.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨ledger', rfl, h.2⟩
  | cons input inputs ih =>
    simp only [consumeInputs] at h ⊢
    rw [hagree input (by simp)]
    cases hlookup : ledger.lookup input.key with
    | none => simp [hlookup] at h
    | some actual =>
      simp only [hlookup] at h
      split at h <;> rename_i hnote
      · subst hnote
        have hagree' : ∀ candidate ∈ inputs,
            (ledger'.erase input.key).lookup candidate.key =
              (ledger.erase input.key).lookup candidate.key := by
          intro candidate hcandidate
          rw [Ledger.lookup_erase, Ledger.lookup_erase]
          by_cases hname : input.key = candidate.key
          · simp [hname]
          · simp only [hname, ↓reduceIte]
            exact hagree candidate (by simp [hcandidate])
        obtain ⟨result', hresult'⟩ :=
          ih (ledger.erase input.key) (ledger'.erase input.key) (fees + input.fee) hagree' h
        exact ⟨result', by simp [hresult']⟩
      · contradiction

/-- Successful outer V0 processing cannot bypass either the supplied cryptographic validator or
    the independently checked structural/value contract. -/
theorem process_ok_validated (params : Parameters) (state next : State)
    (height : PageNumber) (raw : RawTx)
    (hprocess : process params state height raw = .ok next) :
    let tx := params.prepare height raw
    params.validate height raw tx = true ∧ tx.StructurallyValidFor raw := by
  simp only [process] at hprocess
  split at hprocess <;> rename_i hvalidate
  · split at hprocess <;> rename_i hstructure
    · have hvalidateTrue : params.validate height raw (params.prepare height raw) = true := by
        simpa using hvalidate
      have hstructureTrue :
          (params.prepare height raw).structurallyValidFor raw = true := by
        simpa using hstructure
      exact ⟨hvalidateTrue,
        (PreparedTx.structurallyValidFor_eq_true_iff _ _).1 hstructureTrue⟩
    · contradiction
  · contradiction

/-- Success also binds the prepared transaction's registry key, charged size, and fees to the raw
    transaction passed to the common wrapper. -/
theorem process_ok_rawMetadata (params : Parameters) (state next : State)
    (height : PageNumber) (raw : RawTx)
    (hprocess : process params state height raw = .ok next) :
    let tx := params.prepare height raw
    tx.id = raw.id ∧ tx.totalSize = raw.encodedSize ∧ tx.totalFees = raw.totalFees := by
  have hvalidated := process_ok_validated params state next height raw hprocess
  exact PreparedTx.StructurallyValidFor.rawMetadata _ _ hvalidated.2

theorem process_ok_witness (params : Parameters) (state next : State)
    (height : PageNumber) (raw : RawTx)
    (hprocess : process params state height raw = .ok next) :
    ∃ tx withOutputs,
      tx = params.prepare height raw ∧
      params.validate height raw tx = true ∧
      tx.StructurallyValidFor raw ∧
      addOutputs state.ledger tx.outputs = .ok withOutputs ∧
      consumeInputs withOutputs state.fees tx.inputs = .ok (next.ledger, next.fees) ∧
      tx.timelockRange.satisfied height = true := by
  simp only [process] at hprocess
  split at hprocess <;> rename_i hvalidate
  · split at hprocess <;> rename_i hstructure
    · cases hadd : addOutputs state.ledger (params.prepare height raw).outputs with
      | error reason => simp [hadd] at hprocess
      | ok withOutputs =>
          rw [hadd] at hprocess
          cases hconsume : consumeInputs withOutputs state.fees
              (params.prepare height raw).inputs with
          | error reason => simp [hconsume] at hprocess
          | ok consumed =>
              rcases consumed with ⟨ledger, fees⟩
              simp only [hconsume] at hprocess
              cases htimelock :
                  (params.prepare height raw).timelockRange.satisfied height with
              | false => simp [htimelock] at hprocess
              | true =>
                  simp only [htimelock, if_true] at hprocess
                  have hnext : ({ ledger := ledger, fees := fees } : State) = next :=
                    Except.ok.inj hprocess
                  subst next
                  refine ⟨params.prepare height raw, withOutputs, rfl, ?_, ?_, hadd, ?_, ?_⟩
                  · simpa using hvalidate
                  · exact (PreparedTx.structurallyValidFor_eq_true_iff _ _).1
                      (by simpa using hstructure)
                  · simpa using hconsume
                  · exact htimelock
    · contradiction
  · contradiction

theorem process_ok_preserves_wellFormed (params : Parameters) (state next : State)
    (height : PageNumber) (raw : RawTx) (hwellFormed : state.WellFormed)
    (hprocess : process params state height raw = .ok next) : next.WellFormed := by
  obtain ⟨tx, withOutputs, _, _, _, hadd, hconsume, _⟩ :=
    process_ok_witness params state next height raw hprocess
  have houtputs := addOutputs_preserves_wellFormed state.ledger withOutputs tx.outputs
    hwellFormed hadd
  exact consumeInputs_preserves_wellFormed withOutputs next.ledger state.fees next.fees
    tx.inputs houtputs hconsume

/-- The concrete outer V0 mutation conserves live assets plus accumulated fees.  This is the
    important replacement for the old abstract branch's caller-supplied `Sound` assumption. -/
theorem process_ok_preserves_accountedAssets (params : Parameters) (state next : State)
    (height : PageNumber) (raw : RawTx) (hwellFormed : state.WellFormed)
    (hprocess : process params state height raw = .ok next) :
    next.accountedAssets = state.accountedAssets := by
  obtain ⟨tx, withOutputs, _, _, hvalid, hadd, hconsume, _⟩ :=
    process_ok_witness params state next height raw hprocess
  have houtputs : withOutputs.totalAssets =
      state.ledger.totalAssets + totalOutputAssets tx.outputs :=
    addOutputs_totalAssets state.ledger withOutputs tx.outputs hadd
  have houtputsWellFormed := addOutputs_preserves_wellFormed state.ledger withOutputs tx.outputs
    hwellFormed hadd
  have hinputs : next.ledger.totalAssets + totalInputAssets tx.inputs =
      withOutputs.totalAssets :=
    consumeInputs_totalAssets withOutputs next.ledger state.fees next.fees
      tx.inputs houtputsWellFormed hconsume
  have hfees : next.fees = state.fees + totalInputFees tx.inputs :=
    consumeInputs_fees withOutputs next.ledger state.fees next.fees tx.inputs hconsume
  have hconservation : totalInputAssets tx.inputs =
      totalOutputAssets tx.outputs + tx.totalFees :=
    PreparedTx.StructurallyValidFor.conserves tx raw hvalid
  have hfeeTotal : tx.totalFees = totalInputFees tx.inputs :=
    PreparedTx.StructurallyValidFor.fees tx raw hvalid
  unfold State.accountedAssets
  have hbalance : next.ledger.totalAssets +
      (totalOutputAssets tx.outputs + tx.totalFees) =
      state.ledger.totalAssets + totalOutputAssets tx.outputs := by
    calc
      next.ledger.totalAssets + (totalOutputAssets tx.outputs + tx.totalFees) =
          next.ledger.totalAssets + totalInputAssets tx.inputs := by rw [hconservation]
      _ = withOutputs.totalAssets := hinputs
      _ = state.ledger.totalAssets + totalOutputAssets tx.outputs := houtputs
  have hfinalAssets : next.ledger.totalAssets + tx.totalFees = state.ledger.totalAssets := by
    apply Nat.add_left_cancel
      (calc
        totalOutputAssets tx.outputs + (next.ledger.totalAssets + tx.totalFees) =
            next.ledger.totalAssets +
              (totalOutputAssets tx.outputs + tx.totalFees) := by ac_rfl
        _ = state.ledger.totalAssets + totalOutputAssets tx.outputs := hbalance
        _ = totalOutputAssets tx.outputs + state.ledger.totalAssets := by ac_rfl)
  rw [hfees, ← hfeeTotal]
  calc
    next.ledger.totalAssets + (state.fees + tx.totalFees) =
        (next.ledger.totalAssets + tx.totalFees) + state.fees := by ac_rfl
    _ = state.ledger.totalAssets + state.fees := by rw [hfinalAssets]

/-- A live first output rejects before any input can be consumed. -/
theorem process_head_output_collision_rejected (params : Parameters) (state : State)
    (height : PageNumber) (raw : RawTx) (output : Note) (outputs : List Note)
    (hvalidate : params.validate height raw (params.prepare height raw) = true)
    (hstructure : (params.prepare height raw).StructurallyValidFor raw)
    (houtputs : (params.prepare height raw).outputs = output :: outputs)
    (hcollision : state.ledger.contains output.name = true) :
    process params state height raw = .error .outputAlreadyExists := by
  simp [process, hvalidate,
    (PreparedTx.structurallyValidFor_eq_true_iff _ _).2 hstructure,
    houtputs, addOutputs, hcollision]

/-- The aggregate timelock is checked after all output and input mutations have succeeded, but a
    failed check still exposes no partially mutated state because the transition is pure. -/
theorem process_timelock_rejected (params : Parameters) (state : State)
    (height : PageNumber) (raw : RawTx) (tx : PreparedTx)
    (withOutputs ledger : Ledger) (fees : Coins)
    (hprepare : params.prepare height raw = tx)
    (hvalidate : params.validate height raw tx = true)
    (hstructure : tx.StructurallyValidFor raw)
    (houtputs : addOutputs state.ledger tx.outputs = .ok withOutputs)
    (hinputs : consumeInputs withOutputs state.fees tx.inputs = .ok (ledger, fees))
    (htimelock : tx.timelockRange.satisfied height = false) :
    process params state height raw = .error .timelockFailed := by
  simp [process, hprepare, hvalidate,
    (PreparedTx.structurallyValidFor_eq_true_iff _ _).2 hstructure,
    houtputs, hinputs, htimelock]


/-! ### Lookup calculus of the outer transition -/

/-- A successful legacy transition's ledger, name by name: every prepared input key is gone,
    every prepared output is present, and nothing else moved. -/
theorem process_ok_lookup (params : Parameters) (state next : State) (height : PageNumber)
    (raw : RawTx) (hprocess : process params state height raw = .ok next) (name : Name) :
    next.ledger.lookup name =
      if name ∈ (params.prepare height raw).inputNames then none
      else (outputLookup (params.prepare height raw).outputs name).or
        (state.ledger.lookup name) := by
  obtain ⟨tx, withOutputs, htx, _, _, hadd, hconsume, _⟩ :=
    process_ok_witness params state next height raw hprocess
  subst htx
  rw [consumeInputs_ok_lookup withOutputs next.ledger state.fees next.fees _ hconsume name,
    addOutputs_ok_lookup state.ledger withOutputs _ hadd name]
  rfl

/-- Every prepared input of a successful legacy transition is absent afterwards. -/
theorem process_ok_input_absent (params : Parameters) (state next : State)
    (height : PageNumber) (raw : RawTx) (input : Input)
    (hmem : input ∈ (params.prepare height raw).inputs)
    (hprocess : process params state height raw = .ok next) :
    next.ledger.lookup input.key = none := by
  rw [process_ok_lookup params state next height raw hprocess]
  have hname : input.key ∈ (params.prepare height raw).inputNames :=
    List.mem_map.2 ⟨input, hmem, rfl⟩
  rw [if_pos hname]

/-- Success requires every prepared input to be present in the pre-state as exactly the expected
    note, provided the input key is not also one of the transaction's own output names.  The
    legacy path inserts outputs before it checks each input's presence (`add-outputs` then
    `consume-inputs` in `v0-to-v0`), so in the model a transaction whose input key equals one of
    its output names could consume that fresh output instead; real names are hashes and the case
    needs a collision, but the model does not assume that, so the exclusion is explicit. -/
theorem process_ok_inputs_present (params : Parameters) (state next : State)
    (height : PageNumber) (raw : RawTx) (input : Input)
    (hmem : input ∈ (params.prepare height raw).inputs)
    (hdisjoint : input.key ∉ (params.prepare height raw).outputNames)
    (hprocess : process params state height raw = .ok next) :
    state.ledger.lookup input.key = some input.note := by
  obtain ⟨tx, withOutputs, htx, _, _, hadd, hconsume, _⟩ :=
    process_ok_witness params state next height raw hprocess
  subst htx
  have hwith := consumeInputs_ok_lookup_input withOutputs next.ledger state.fees next.fees _
    hconsume input hmem
  rw [addOutputs_ok_lookup state.ledger withOutputs _ hadd input.key] at hwith
  have hnone : outputLookup (params.prepare height raw).outputs input.key = none :=
    (outputLookup_eq_none_iff _ _).2 hdisjoint
  rw [hnone] at hwith
  simpa using hwith

/-- The legacy transition is extensional in the ledger: states that agree on every lookup and on
    fees succeed together, with equal fees and extensionally equal ledgers. -/
theorem process_ext (params : Parameters) (state state' next : State) (height : PageNumber)
    (raw : RawTx)
    (hagree : ∀ name, state'.ledger.lookup name = state.ledger.lookup name)
    (hfees : state'.fees = state.fees)
    (hprocess : process params state height raw = .ok next) :
    ∃ next', process params state' height raw = .ok next' ∧ next'.fees = next.fees ∧
      ∀ name, next'.ledger.lookup name = next.ledger.lookup name := by
  obtain ⟨tx, withOutputs, htx, hvalidate, hstructure, hadd, hconsume, htimelock⟩ :=
    process_ok_witness params state next height raw hprocess
  subst htx
  obtain ⟨withOutputs', hadd'⟩ := addOutputs_ext state.ledger state'.ledger withOutputs _
    (fun output _ => by rw [Ledger.contains_eq, Ledger.contains_eq, hagree]) hadd
  have hagreeWith : ∀ input ∈ (params.prepare height raw).inputs,
      withOutputs'.lookup input.key = withOutputs.lookup input.key := by
    intro input _
    rw [addOutputs_ok_lookup _ _ _ hadd', addOutputs_ok_lookup _ _ _ hadd, hagree]
  obtain ⟨ledger', hconsume'⟩ := consumeInputs_ext withOutputs withOutputs' next.ledger
    state.fees next.fees _ hagreeWith hconsume
  rw [← hfees] at hconsume'
  refine ⟨{ ledger := ledger', fees := next.fees }, ?_, rfl, ?_⟩
  · simp [process, hvalidate, (PreparedTx.structurallyValidFor_eq_true_iff _ _).2 hstructure,
      hadd', hconsume', htimelock]
  · intro name
    show ledger'.lookup name = next.ledger.lookup name
    rw [consumeInputs_ok_lookup _ _ _ _ _ hconsume' name,
      consumeInputs_ok_lookup _ _ _ _ _ hconsume name,
      addOutputs_ok_lookup _ _ _ hadd' name, addOutputs_ok_lookup _ _ _ hadd name, hagree]

end V0
end NockchainTx

