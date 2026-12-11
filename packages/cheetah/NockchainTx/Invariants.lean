import NockchainTx.Commutation

/-!
# Statement hardening for the headline ledger and ordering claims

The theorems here are mechanical corollaries of lemmas that already exist.  They close the gap
between how the ledger-safety and ordering results were summarized and what the cited theorems
literally say:

* replay and consumed-name absence at the dispatch level, for both versions, including the
  honest double-spend statement (`processMany_consumed_absent`);
* any-position output collision with the exact cord (`V1.process_output_collision_rejected`)
  and successor freshness (`V1.process_ok_outputs_fresh`);
* multi-transaction accounted-asset conservation (`processMany_ok_preserves_accountedAssets`);
* extensionality of the transition in the ledger for both versions (`process_equiv`) and the
  n-ary commutation corollary (`processMany_perm_independent`);
* the positive forward-order theorem for a dependent pair (`processMany_dependent_forward`).

Every statement is about the Lean transcription.  Nothing here narrows the structural caveat
that agreement with the pinned Hoon rests on the fixture refinements.
-/

namespace NockchainTx.V1

/-! ## Stages and mutation steps of a successful transition -/

theorem process_ok_validateStructure (params : Parameters) {state next : State} {tx : RawTx}
    (hprocess : process params state tx = .ok next) : validateStructure params tx = .ok () := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok u =>
    cases u
    rfl

/-- Structural acceptance requires at least one spend, so every successful transaction consumes
    at least one input. -/
theorem process_ok_spends_ne_nil (params : Parameters) {state next : State} {tx : RawTx}
    (hprocess : process params state tx = .ok next) : tx.spends ≠ [] := by
  have hbased :=
    ((validateStructure_ok_iff params tx).1 (process_ok_validateStructure params hprocess)).1
  intro hnil
  simp [RawTx.based, hnil] at hbased

/-- Exposes the two mutation steps of a successful transition together with the unchanged height
    and the exact fee update. -/
theorem process_ok_mutation (params : Parameters) {state next : State} {tx : RawTx}
    (hprocess : process params state tx = .ok next) :
    ∃ withOutputs,
      addOutputs state.ledger (buildOutputs params state.height tx) = .ok withOutputs ∧
      consumeInputs withOutputs tx.spends = .ok next.ledger ∧
      next.height = state.height ∧ next.fees = state.fees + tx.totalFees := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
    simp only [hstructure] at hprocess
    cases hsource :
        (buildOutputs params state.height tx).all (Output.sourceConstraintsHold params) with
    | false => simp [hsource] at hprocess
    | true =>
      simp only [hsource, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hprocess
      cases hcontext : validateContext params state tx with
      | error reason => simp [hcontext] at hprocess
      | ok _ =>
        simp only [hcontext] at hprocess
        by_cases hfee : tx.totalFees < minimumFee params state.height tx
        · simp [hfee] at hprocess
        · simp only [hfee, ↓reduceIte] at hprocess
          cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
          | error reason => simp [hadd] at hprocess
          | ok withOutputs =>
            simp only [hadd] at hprocess
            cases hconsume : consumeInputs withOutputs tx.spends with
            | error reason => simp [hconsume] at hprocess
            | ok finalLedger =>
              simp only [hconsume, Except.ok.injEq] at hprocess
              subst hprocess
              exact ⟨withOutputs, rfl, hconsume, rfl, rfl⟩

/-! ## Output collision at any position -/

/-- Output insertion has exactly one failure mode. -/
theorem addOutputs_error_eq {ledger : Ledger} {outputs : List Output} {reason : RejectReason}
    (h : addOutputs ledger outputs = .error reason) : reason = .outputAlreadyExists := by
  induction outputs generalizing ledger with
  | nil => simp [addOutputs] at h
  | cons output outputs ih =>
    simp only [addOutputs] at h
    split_ifs at h with hc
    · exact (Except.error.inj h).symm
    · exact ih h

/-- No successful transaction had a live output name in its pre-state, at any position. -/
theorem process_ok_outputs_fresh (params : Parameters) {state next : State} {tx : RawTx}
    (hprocess : process params state tx = .ok next) :
    ∀ output ∈ buildOutputs params state.height tx,
      state.ledger.contains output.note.name = false := by
  obtain ⟨_, hadd, _, _, _⟩ := process_ok_mutation params hprocess
  exact addOutputs_ok_not_contains hadd

/-- A live output name at any position rejects with exactly `outputAlreadyExists` once the
    structural, source, contextual, and fee stages pass.  This generalizes the head-only
    characterization `process_head_output_collision_rejected`. -/
theorem process_output_collision_rejected (params : Parameters) (state : State) (tx : RawTx)
    (output : Output)
    (hstructure : validateStructure params tx = .ok ())
    (hsource : (buildOutputs params state.height tx).all
      (Output.sourceConstraintsHold params) = true)
    (hcontext : validateContext params state tx = .ok ())
    (hfee : minimumFee params state.height tx ≤ tx.totalFees)
    (hmem : output ∈ buildOutputs params state.height tx)
    (hcollision : state.ledger.contains output.note.name = true) :
    process params state tx = .error .outputAlreadyExists := by
  have hnotfee : ¬tx.totalFees < minimumFee params state.height tx := Nat.not_lt_of_ge hfee
  cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
  | ok withOutputs =>
    have hfresh := addOutputs_ok_not_contains hadd output hmem
    simp [hcollision] at hfresh
  | error reason =>
    have hreason := addOutputs_error_eq hadd
    subst hreason
    simp [process, hstructure, hsource, hcontext, hnotfee, hadd]

/-! ## Extensionality of the current transition -/

/-- States that agree on height, fees, and every lookup succeed together with agreeing
    successors. -/
theorem process_ext (params : Parameters) {state state' next : State} {tx : RawTx}
    (hheight : state'.height = state.height) (hfees : state'.fees = state.fees)
    (hagree : ∀ name, state'.ledger.lookup name = state.ledger.lookup name)
    (hprocess : process params state tx = .ok next) :
    ∃ next', process params state' tx = .ok next' ∧ next'.height = next.height ∧
      next'.fees = next.fees ∧ ∀ name, next'.ledger.lookup name = next.ledger.lookup name := by
  obtain ⟨next', hprocess'⟩ := process_local params hheight (fun name _ => hagree name) hprocess
  obtain ⟨_, _, _, hheight₁, hfees₁⟩ := process_ok_mutation params hprocess
  obtain ⟨_, _, _, hheight₂, hfees₂⟩ := process_ok_mutation params hprocess'
  refine ⟨next', hprocess', by rw [hheight₂, hheight₁, hheight],
    by rw [hfees₂, hfees₁, hfees], ?_⟩
  intro name
  rw [process_ok_lookup params hprocess' name, process_ok_lookup params hprocess name, hheight,
    hagree]

end NockchainTx.V1

namespace NockchainTx.Dispatch

open NockchainTx.V1 (Name Note Ledger)

/-! ## Names a transaction reads and writes, for either version -/

def RawTx.inputNames (params : Parameters) (height : V1.PageNumber) : RawTx → List Name
  | .legacy tx => (params.legacy.prepare height tx).inputNames
  | .current tx => tx.inputs

def RawTx.outputNames (params : Parameters) (height : V1.PageNumber) : RawTx → List Name
  | .legacy tx => (params.legacy.prepare height tx).outputNames
  | .current tx => (V1.buildOutputs params.v1 height tx).map (·.note.name)

def RawTx.outputLookup (params : Parameters) (height : V1.PageNumber) :
    RawTx → Name → Option Note
  | .legacy tx, name => V0.outputLookup (params.legacy.prepare height tx).outputs name
  | .current tx, name => V1.outputLookup (V1.buildOutputs params.v1 height tx) name

theorem RawTx.outputLookup_eq_none_iff (params : Parameters) (height : V1.PageNumber)
    (raw : RawTx) (name : Name) :
    raw.outputLookup params height name = none ↔ name ∉ raw.outputNames params height := by
  cases raw with
  | legacy tx => exact V0.outputLookup_eq_none_iff _ _
  | current tx => exact V1.outputLookup_eq_none_iff _ _

/-- V1 validates every spend against the balance before it inserts outputs, so it needs no side
    condition.  The legacy path inserts outputs first and only then checks each input's presence,
    so in the model a legacy transaction one of whose input keys equals one of its own output
    names could consume that fresh output; real names are hashes and the case needs a collision,
    but the model does not assume that, so the exclusion is stated. -/
def RawTx.NoSelfSpend (params : Parameters) (height : V1.PageNumber) : RawTx → Prop
  | .legacy tx => ∀ name ∈ (params.legacy.prepare height tx).inputNames,
      name ∉ (params.legacy.prepare height tx).outputNames
  | .current _ => True

/-! ## The successor ledger, name by name, for either version -/

theorem process_ok_lookup (params : Parameters) {accumulator next : Accumulator} {raw : RawTx}
    (hprocess : process params accumulator raw = .ok next) (name : Name) :
    next.ledger.lookup name =
      if name ∈ raw.inputNames params accumulator.height then none
      else (raw.outputLookup params accumulator.height name).or
        (accumulator.ledger.lookup name) := by
  cases raw with
  | legacy tx =>
    obtain ⟨legacyNext, hlegacy, hledger, _⟩ :=
      process_legacy_ok_refines_v0 params accumulator next tx hprocess
    rw [hledger, V0.process_ok_lookup params.legacy _ _ _ _ hlegacy name]
    rfl
  | current tx =>
    obtain ⟨currentNext, hcurrent, hledger, _⟩ :=
      process_current_ok_refines_v1 params accumulator next tx hprocess
    rw [hledger, V1.process_ok_lookup params.v1 hcurrent name]
    rfl

/-- Every input name of a successful transaction is absent afterwards, in either version. -/
theorem process_ok_input_absent (params : Parameters) {accumulator next : Accumulator}
    {raw : RawTx} (hprocess : process params accumulator raw = .ok next) {name : Name}
    (hmem : name ∈ raw.inputNames params accumulator.height) :
    next.ledger.lookup name = none := by
  rw [process_ok_lookup params hprocess name, if_pos hmem]

/-- Success requires every input name to be live beforehand, in either version, under the
    legacy no-self-spend side condition. -/
theorem process_ok_inputs_present (params : Parameters) {accumulator next : Accumulator}
    {raw : RawTx} (hself : raw.NoSelfSpend params accumulator.height)
    (hprocess : process params accumulator raw = .ok next) {name : Name}
    (hmem : name ∈ raw.inputNames params accumulator.height) :
    ∃ note, accumulator.ledger.lookup name = some note := by
  cases raw with
  | legacy tx =>
    obtain ⟨legacyNext, hlegacy, _, _⟩ :=
      process_legacy_ok_refines_v0 params accumulator next tx hprocess
    have hmem' : name ∈ (params.legacy.prepare accumulator.height tx).inputs.map (·.key) := hmem
    have hself' : ∀ candidate ∈ (params.legacy.prepare accumulator.height tx).inputNames,
        candidate ∉ (params.legacy.prepare accumulator.height tx).outputNames := hself
    obtain ⟨input, hinput, rfl⟩ := List.mem_map.1 hmem'
    exact ⟨input.note, V0.process_ok_inputs_present params.legacy _ _ _ tx input hinput
      (hself' _ hmem) hlegacy⟩
  | current tx =>
    obtain ⟨currentNext, hcurrent, _, _⟩ :=
      process_current_ok_refines_v1 params accumulator next tx hprocess
    have hmem' : name ∈ tx.spends.map (·.input) := hmem
    obtain ⟨spend, hspend, rfl⟩ := List.mem_map.1 hmem'
    exact V1.process_ok_inputs_present params.v1 _ _ tx spend hspend hcurrent

theorem process_ok_inputNames_ne_nil (params : Parameters) {accumulator next : Accumulator}
    {raw : RawTx} (hprocess : process params accumulator raw = .ok next) :
    raw.inputNames params accumulator.height ≠ [] := by
  cases raw with
  | legacy tx =>
    obtain ⟨legacyNext, hlegacy, _, _⟩ :=
      process_legacy_ok_refines_v0 params accumulator next tx hprocess
    have hvalid := (V0.process_ok_validated params.legacy _ _ _ tx hlegacy).2
    have hinputs := V0.PreparedTx.StructurallyValidFor.inputs_ne_nil _ _ hvalid
    show (params.legacy.prepare accumulator.height tx).inputs.map (·.key) ≠ []
    simpa using hinputs
  | current tx =>
    obtain ⟨currentNext, hcurrent, _, _⟩ :=
      process_current_ok_refines_v1 params accumulator next tx hprocess
    have hspends := V1.process_ok_spends_ne_nil params.v1 hcurrent
    show tx.spends.map (·.input) ≠ []
    simpa using hspends

/-! ## Replay, for either version -/

/-- Replaying a successful transaction against its own successor cannot succeed, in either
    version: some input was consumed and success would need it live. -/
theorem process_ok_replay_rejected (params : Parameters) {accumulator next : Accumulator}
    {raw : RawTx} (hself : raw.NoSelfSpend params accumulator.height)
    (hprocess : process params accumulator raw = .ok next) :
    ∃ reason, process params next raw = .error reason := by
  cases hreplay : process params next raw with
  | error reason => exact ⟨reason, rfl⟩
  | ok next' =>
    exfalso
    have hheight := process_ok_height params accumulator next raw hprocess
    obtain ⟨name, hname⟩ :=
      List.exists_mem_of_ne_nil _ (process_ok_inputNames_ne_nil params hprocess)
    have habsent := process_ok_input_absent params hprocess hname
    have hself' : raw.NoSelfSpend params next.height := by
      rw [hheight]
      exact hself
    have hname' : name ∈ raw.inputNames params next.height := by
      rw [hheight]
      exact hname
    obtain ⟨note, hpresent⟩ := process_ok_inputs_present params hself' hreplay hname'
    rw [habsent] at hpresent
    cases hpresent

/-- For a current transaction the replay fails with exactly `%v1-input-missing` through the
    dispatch wrapper, lifting `V1.process_ok_replay_rejected`. -/
theorem process_current_replay_inputMissing (params : Parameters)
    {accumulator next : Accumulator} {tx : V1.RawTx}
    (hprocess : process params accumulator (.current tx) = .ok next) :
    process params next (.current tx) = .error (.currentFailed .inputMissing) := by
  have hactive := process_current_ok_active hprocess
  have hheight := process_ok_height params accumulator next _ hprocess
  obtain ⟨currentNext, hcurrent, hshape⟩ := process_current_ok_shape hprocess
  obtain ⟨_, _, _, hcurrentHeight, _⟩ := V1.process_ok_mutation params.v1 hcurrent
  obtain ⟨first, rest, hspends⟩ :=
    List.exists_cons_of_ne_nil (V1.process_ok_spends_ne_nil params.v1 hcurrent)
  have hreplay := V1.process_ok_replay_rejected params.v1 _ _ tx first rest hspends hcurrent
  have hstate : next.toV1State = currentNext := by
    rw [hshape]
    cases currentNext with
    | mk ledger height fees =>
      simp only [Accumulator.toV1State] at hcurrentHeight ⊢
      simp [hcurrentHeight]
  rw [← hstate] at hreplay
  exact process_current_error_refines_v1 params next tx .inputMissing (hheight ▸ hactive) hreplay

/-! ## Sequences -/

theorem processMany_append (params : Parameters) (accumulator final : Accumulator)
    (first second : List RawTx) :
    processMany params accumulator (first ++ second) = .ok final ↔
      ∃ middle, processMany params accumulator first = .ok middle ∧
        processMany params middle second = .ok final := by
  induction first generalizing accumulator with
  | nil => simp [processMany]
  | cons raw raws ih =>
    simp only [List.cons_append, processMany]
    cases hstep : process params accumulator raw with
    | error reason => simp
    | ok next => exact ih next

theorem processMany_pair_ok_iff (params : Parameters) (accumulator final : Accumulator)
    (first second : RawTx) :
    processMany params accumulator [first, second] = .ok final ↔
      ∃ middle, process params accumulator first = .ok middle ∧
        process params middle second = .ok final := by
  simp only [processMany]
  cases process params accumulator first with
  | error reason => simp
  | ok middle => cases hsecond : process params middle second <;> simp [hsecond]

theorem processMany_ok_height (params : Parameters) {accumulator final : Accumulator}
    {raws : List RawTx} (hprocess : processMany params accumulator raws = .ok final) :
    final.height = accumulator.height := by
  induction raws generalizing accumulator with
  | nil =>
    simp only [processMany, Except.ok.injEq] at hprocess
    subst hprocess
    rfl
  | cons raw raws ih =>
    simp only [processMany] at hprocess
    cases hstep : process params accumulator raw with
    | error reason => simp [hstep] at hprocess
    | ok next =>
      rw [hstep] at hprocess
      rw [ih hprocess, process_ok_height params accumulator next raw hstep]

/-- Accounted assets (live value plus accumulated fees) are conserved across any successful
    sequence from a well-formed accumulator, for either version. -/
theorem processMany_ok_preserves_accountedAssets (params : Parameters)
    {initial final : Accumulator} {raws : List RawTx} (hwellFormed : initial.WellFormed)
    (hprocess : processMany params initial raws = .ok final) :
    final.accountedAssets = initial.accountedAssets := by
  induction raws generalizing initial with
  | nil =>
    simp only [processMany, Except.ok.injEq] at hprocess
    subst hprocess
    rfl
  | cons raw raws ih =>
    simp only [processMany] at hprocess
    cases hstep : process params initial raw with
    | error reason => simp [hstep] at hprocess
    | ok middle =>
      rw [hstep] at hprocess
      obtain ⟨hwellFormed', hassets⟩ :=
        process_ok_preserves_wellFormed_and_assets params initial middle raw hwellFormed hstep
      rw [ih hwellFormed' hprocess, hassets]

/-- A name no transaction in a sequence creates stays absent once absent. -/
theorem processMany_absent_of_not_created (params : Parameters)
    {accumulator final : Accumulator} {raws : List RawTx}
    (hprocess : processMany params accumulator raws = .ok final) {name : Name}
    (habsent : accumulator.ledger.lookup name = none)
    (hnot : ∀ raw ∈ raws, name ∉ raw.outputNames params accumulator.height) :
    final.ledger.lookup name = none := by
  induction raws generalizing accumulator with
  | nil =>
    simp only [processMany, Except.ok.injEq] at hprocess
    subst hprocess
    exact habsent
  | cons raw raws ih =>
    simp only [processMany] at hprocess
    cases hstep : process params accumulator raw with
    | error reason => simp [hstep] at hprocess
    | ok next =>
      rw [hstep] at hprocess
      have hheight := process_ok_height params accumulator next raw hstep
      have hnext : next.ledger.lookup name = none := by
        rw [process_ok_lookup params hstep name]
        have hnone : raw.outputLookup params accumulator.height name = none :=
          (RawTx.outputLookup_eq_none_iff _ _ _ _).2 (hnot raw (by simp))
        rw [hnone, habsent]
        simp
      refine ih hprocess hnext ?_
      intro other hother
      rw [hheight]
      exact hnot other (by simp [hother])

/-- The honest double-spend statement: a name consumed by one transaction stays absent through
    any later successful sequence until some later transaction recreates it.  The model does not
    assume names cannot recur, so recreation is excluded by hypothesis rather than ruled out. -/
theorem processMany_consumed_absent (params : Parameters) {accumulator final : Accumulator}
    {before after : List RawTx} {raw : RawTx}
    (hprocess : processMany params accumulator (before ++ raw :: after) = .ok final)
    {name : Name} (hconsumed : name ∈ raw.inputNames params accumulator.height)
    (hnot : ∀ later ∈ after, name ∉ later.outputNames params accumulator.height) :
    final.ledger.lookup name = none := by
  obtain ⟨middle, hbefore, hrest⟩ :=
    (processMany_append params accumulator final before (raw :: after)).1 hprocess
  have hmiddleHeight := processMany_ok_height params hbefore
  simp only [processMany] at hrest
  cases hstep : process params middle raw with
  | error reason => simp [hstep] at hrest
  | ok next =>
    rw [hstep] at hrest
    have hnextHeight := process_ok_height params middle next raw hstep
    have habsent : next.ledger.lookup name = none :=
      process_ok_input_absent params hstep (by rw [hmiddleHeight]; exact hconsumed)
    exact processMany_absent_of_not_created params hrest habsent
      (fun later hlater => by rw [hnextHeight, hmiddleHeight]; exact hnot later hlater)

/-! ## Observable equality and extensionality of the transition -/

/-- Observable equality of accumulators: everything but the list order of the ledger. -/
structure Accumulator.Equiv (left right : Accumulator) : Prop where
  height : left.height = right.height
  fees : left.fees = right.fees
  size : left.size = right.size
  txs : left.txs = right.txs
  lookup : ∀ name, left.ledger.lookup name = right.ledger.lookup name

theorem Accumulator.Equiv.refl (accumulator : Accumulator) : Equiv accumulator accumulator :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem Accumulator.Equiv.symm {left right : Accumulator} (h : Equiv left right) :
    Equiv right left :=
  ⟨h.height.symm, h.fees.symm, h.size.symm, h.txs.symm, fun name => (h.lookup name).symm⟩

theorem Accumulator.Equiv.trans {left middle right : Accumulator} (h₁ : Equiv left middle)
    (h₂ : Equiv middle right) : Equiv left right :=
  ⟨h₁.height.trans h₂.height, h₁.fees.trans h₂.fees, h₁.size.trans h₂.size,
    h₁.txs.trans h₂.txs, fun name => (h₁.lookup name).trans (h₂.lookup name)⟩

/-- Observably equal accumulators succeed together on any transaction, either version, with
    observably equal successors. -/
theorem process_equiv (params : Parameters) {accumulator accumulator' next : Accumulator}
    {raw : RawTx} (hequiv : Accumulator.Equiv accumulator accumulator')
    (hprocess : process params accumulator raw = .ok next) :
    ∃ next', process params accumulator' raw = .ok next' ∧ Accumulator.Equiv next next' := by
  cases raw with
  | legacy tx =>
    have hactive : accumulator.height < params.v1Phase :=
      process_ok_version_active params accumulator next _ hprocess
    obtain ⟨legacyNext, hlegacy, _, _⟩ :=
      process_legacy_ok_refines_v0 params accumulator next tx hprocess
    obtain ⟨legacyNext', hlegacy', hfees', hlookup'⟩ := V0.process_ext params.legacy
      accumulator.toLegacyState accumulator'.toLegacyState legacyNext accumulator.height tx
      (fun name => (hequiv.lookup name).symm) hequiv.fees.symm hlegacy
    rw [hequiv.height] at hlegacy'
    have hactive' : accumulator'.height < params.v1Phase := hequiv.height ▸ hactive
    have hnext : next = { accumulator with
        ledger := legacyNext.ledger
        fees := legacyNext.fees
        size := accumulator.size + tx.encodedSize
        txs := accumulator.txs.put tx.id
          { id := tx.id
            version := .v0
            originHeight := accumulator.height
            encodedSize := tx.encodedSize } } :=
      Except.ok.inj (hprocess.symm.trans
        (process_legacy_ok_of_v0 params accumulator tx legacyNext hactive hlegacy))
    subst hnext
    refine ⟨_, process_legacy_ok_of_v0 params accumulator' tx legacyNext' hactive' hlegacy', ?_⟩
    exact ⟨hequiv.height, hfees'.symm, by simp [hequiv.size],
      by rw [hequiv.txs, hequiv.height], fun name => (hlookup' name).symm⟩
  | current tx =>
    have hactive : params.v1Phase ≤ accumulator.height := process_current_ok_active hprocess
    obtain ⟨currentNext, hcurrent, hshape⟩ := process_current_ok_shape hprocess
    obtain ⟨currentNext', hcurrent', _, hfees', hlookup'⟩ := V1.process_ext params.v1
      (state := accumulator.toV1State) (state' := accumulator'.toV1State)
      hequiv.height.symm hequiv.fees.symm (fun name => (hequiv.lookup name).symm) hcurrent
    have hactive' : params.v1Phase ≤ accumulator'.height := hequiv.height ▸ hactive
    subst hshape
    refine ⟨_, process_current_ok_of_v1 params accumulator' tx currentNext' hactive' hcurrent', ?_⟩
    exact ⟨hequiv.height, hfees'.symm, by simp [hequiv.size],
      by rw [hequiv.txs, hequiv.height], fun name => (hlookup' name).symm⟩

theorem processMany_equiv (params : Parameters) {accumulator accumulator' final : Accumulator}
    {raws : List RawTx} (hequiv : Accumulator.Equiv accumulator accumulator')
    (hprocess : processMany params accumulator raws = .ok final) :
    ∃ final', processMany params accumulator' raws = .ok final' ∧
      Accumulator.Equiv final final' := by
  induction raws generalizing accumulator accumulator' with
  | nil =>
    simp only [processMany, Except.ok.injEq] at hprocess
    subst hprocess
    exact ⟨accumulator', rfl, hequiv⟩
  | cons raw raws ih =>
    simp only [processMany] at hprocess
    cases hstep : process params accumulator raw with
    | error reason => simp [hstep] at hprocess
    | ok next =>
      rw [hstep] at hprocess
      obtain ⟨next', hstep', hequiv'⟩ := process_equiv params hequiv hstep
      obtain ⟨final', hprocess', hfinal⟩ := ih hequiv' hprocess
      refine ⟨final', ?_, hfinal⟩
      simp only [processMany, hstep']
      exact hprocess'

/-! ## n-ary commutation of pairwise-independent current transactions -/

/-- Any permutation of a pairwise-independent list of current transactions yields an observably
    equal accumulator.  This is the n-ary corollary of `processMany_swap_independent`; it is
    still restricted to current transactions, because `Independent` is. -/
theorem processMany_perm_independent (params : Parameters) {accumulator final : Accumulator}
    {raws raws' : List V1.RawTx} (hperm : raws.Perm raws')
    (hpair : raws.Pairwise (Independent params accumulator.height))
    (hprocess : processMany params accumulator (raws.map .current) = .ok final) :
    ∃ final', processMany params accumulator (raws'.map .current) = .ok final' ∧
      Accumulator.Equiv final final' := by
  induction hperm generalizing accumulator final with
  | nil =>
    simp only [List.map_nil, processMany, Except.ok.injEq] at hprocess
    subst hprocess
    exact ⟨accumulator, rfl, Accumulator.Equiv.refl accumulator⟩
  | cons head _ ih =>
    simp only [List.map_cons, processMany] at hprocess ⊢
    cases hstep : process params accumulator (.current head) with
    | error reason => simp [hstep] at hprocess
    | ok middle =>
      rw [hstep] at hprocess
      have hheight := process_ok_height params accumulator middle _ hstep
      have hpair' := (List.pairwise_cons.1 hpair).2
      rw [← hheight] at hpair'
      exact ih hpair' hprocess
  | swap x y rest =>
    have hsplit : (y :: x :: rest).map RawTx.current =
        [RawTx.current y, RawTx.current x] ++ rest.map RawTx.current := rfl
    have hsplit' : (x :: y :: rest).map RawTx.current =
        [RawTx.current x, RawTx.current y] ++ rest.map RawTx.current := rfl
    rw [hsplit] at hprocess
    obtain ⟨middle, hyx, hrest⟩ :=
      (processMany_append params accumulator final _ _).1 hprocess
    have hindependent : Independent params accumulator.height y x :=
      (List.pairwise_cons.1 hpair).1 x (by simp)
    obtain ⟨middle', hxy, hheight, hfees, hsize, htxs, hlookup⟩ :=
      processMany_swap_independent params accumulator middle y x hindependent hyx
    have hequiv : Accumulator.Equiv middle middle' :=
      ⟨hheight.symm, hfees.symm, hsize.symm, htxs.symm, fun name => (hlookup name).symm⟩
    obtain ⟨final', hfinal', hfinal⟩ := processMany_equiv params hequiv hrest
    refine ⟨final', ?_, hfinal⟩
    rw [hsplit']
    exact (processMany_append params accumulator final' _ _).2 ⟨middle', hxy, hfinal'⟩
  | trans h₁ _ ih₁ ih₂ =>
    obtain ⟨middle, hmiddle, hequiv₁⟩ := ih₁ hpair hprocess
    have hpair₂ := h₁.pairwise hpair (fun h => h.symm)
    obtain ⟨final', hfinal', hequiv₂⟩ := ih₂ hpair₂ hmiddle
    exact ⟨final', hfinal', hequiv₁.trans hequiv₂⟩

/-! ## Forward order of a dependent pair -/

/-- The positive direction of order dependence: after the parent succeeds, the output the child
    names is live as exactly the built note, and the pair in forward order succeeds precisely when
    the child is valid against the parent's successor. -/
theorem processMany_dependent_forward (params : Parameters) {accumulator middle : Accumulator}
    {first second : V1.RawTx} {output : V1.Output} {name : Name}
    (houtput : output ∈ V1.buildOutputs params.v1 accumulator.height first)
    (hname : name = output.note.name)
    (hfirst : process params accumulator (.current first) = .ok middle) :
    middle.ledger.lookup name = some output.note ∧
      ∀ final, processMany params accumulator [.current first, .current second] = .ok final ↔
        process params middle (.current second) = .ok final := by
  obtain ⟨currentNext, hcurrent, hledger, _⟩ :=
    process_current_ok_refines_v1 params accumulator middle first hfirst
  refine ⟨?_, fun final => ?_⟩
  · rw [hledger, hname]
    exact V1.process_ok_output_present params.v1 _ _ first output houtput hcurrent
  · rw [processMany_pair_ok_iff]
    constructor
    · rintro ⟨middle', hmiddle', hsecond⟩
      rw [hfirst] at hmiddle'
      obtain rfl := Except.ok.inj hmiddle'
      exact hsecond
    · intro hsecond
      exact ⟨middle, hfirst, hsecond⟩

end NockchainTx.Dispatch
