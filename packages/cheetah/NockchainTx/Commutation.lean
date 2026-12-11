import NockchainTx.Dispatch

/-!
# Commutation of independent transactions

`V1.process` reads the ledger only at the transaction's own input names (through `lookup` in
`validateSpend`) and output names (through `contains` in `addOutputs`), and writes only those names
(`consumeInputs` erases inputs, `addOutputs` prepends outputs).  This module proves that locality
and lifts it to `Dispatch.processMany`: two current transactions whose touched names are disjoint
and whose ids differ yield, in either order, accumulators with the same height, fees, size, and
registry, and extensionally equal ledgers.

The ledger is a list, so the two orders produce different list orders; the conclusion is stated
through `lookup`, which is what every consumer of the ledger uses.
-/

namespace NockchainTx.V1

/-! ## Lookup calculus -/

/- The basic `lookup_cons`, `lookup_erase_self`, `lookup_erase`, and `contains_eq` lemmas live in
   the `Ledger` namespace of `CurrentV1.lean` so that the legacy engine can share them. -/

/-! ## Output insertion -/

/-- The note an output list would create under a name, if any. -/
def outputLookup (outputs : List Output) (name : Name) : Option Note :=
  (outputs.find? fun output => output.note.name == name).map (·.note)

theorem outputLookup_nil (name : Name) : outputLookup [] name = none := rfl

theorem outputLookup_cons (output : Output) (outputs : List Output) (name : Name) :
    outputLookup (output :: outputs) name =
      if output.note.name = name then some output.note else outputLookup outputs name := by
  unfold outputLookup
  by_cases h : output.note.name = name
  · simp [h]
  · simp [h]

theorem outputLookup_eq_none_iff (outputs : List Output) (name : Name) :
    outputLookup outputs name = none ↔ name ∉ outputs.map (·.note.name) := by
  unfold outputLookup
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h hmem
    obtain ⟨output, houtput, hname⟩ := List.mem_map.1 hmem
    exact h output houtput (by simp [hname])
  · intro h output houtput hname
    exact h (List.mem_map.2 ⟨output, houtput, by simpa using hname⟩)

theorem addOutputs_ok_not_contains {ledger result : Ledger} {outputs : List Output}
    (h : addOutputs ledger outputs = .ok result) :
    ∀ output ∈ outputs, ledger.contains output.note.name = false := by
  induction outputs generalizing ledger with
  | nil => simp
  | cons output outputs ih =>
    intro candidate hcandidate
    simp only [addOutputs] at h
    split_ifs at h with hc
    rcases List.mem_cons.1 hcandidate with rfl | hrest
    · simpa using hc
    · have hnext := ih h candidate hrest
      rw [Ledger.contains_eq, Ledger.lookup_cons] at hnext
      rw [Ledger.contains_eq]
      split_ifs at hnext with heq
      · simp at hnext
      · exact hnext

theorem addOutputs_ok_lookup {ledger result : Ledger} {outputs : List Output}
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
    have hrest := ih h
    have hnone : outputLookup outputs output.note.name = none := by
      rw [outputLookup_eq_none_iff]
      intro hmem
      obtain ⟨other, hother, hname⟩ := List.mem_map.1 hmem
      have := addOutputs_ok_not_contains h other hother
      rw [Ledger.contains_eq, Ledger.lookup_cons, if_pos hname.symm] at this
      simp at this
    rw [hrest, outputLookup_cons, Ledger.lookup_cons]
    by_cases hname : output.note.name = name
    · subst hname
      simp [hnone]
    · simp [hname]

theorem addOutputs_ext {ledger ledger' result : Ledger} {outputs : List Output}
    (hagree : ∀ output ∈ outputs,
      ledger'.contains output.note.name = ledger.contains output.note.name)
    (h : addOutputs ledger outputs = .ok result) :
    ∃ result', addOutputs ledger' outputs = .ok result' := by
  induction outputs generalizing ledger ledger' result with
  | nil => exact ⟨ledger', rfl⟩
  | cons output outputs ih =>
    simp only [addOutputs] at h ⊢
    split_ifs at h with hc
    have hc' : ¬ ledger'.contains output.note.name = true := by
      rw [hagree output (by simp)]
      exact hc
    rw [if_neg hc']
    refine ih ?_ h
    intro candidate hcandidate
    rw [Ledger.contains_eq, Ledger.contains_eq, Ledger.lookup_cons, Ledger.lookup_cons]
    by_cases hname : output.note.name = candidate.note.name
    · simp [hname]
    · simp only [hname, ↓reduceIte]
      rw [← Ledger.contains_eq, ← Ledger.contains_eq]
      exact hagree candidate (by simp [hcandidate])

/-! ## Input consumption -/

theorem consumeInputs_ok_lookup {ledger result : Ledger} {spends : List Spend}
    (h : consumeInputs ledger spends = .ok result) (name : Name) :
    result.lookup name =
      if name ∈ spends.map (·.input) then none else ledger.lookup name := by
  induction spends generalizing ledger result with
  | nil =>
    simp only [consumeInputs, Except.ok.injEq] at h
    subst h
    simp
  | cons spend spends ih =>
    simp only [consumeInputs] at h
    split_ifs at h with hc
    have hrest := ih h
    rw [hrest, Ledger.lookup_erase]
    by_cases hmem : name ∈ spends.map (·.input)
    · simp [hmem]
    · by_cases hname : spend.input = name
      · subst hname
        simp
      · simp [hmem, hname, Ne.symm hname]

theorem consumeInputs_ext {ledger ledger' result : Ledger} {spends : List Spend}
    (hagree : ∀ spend ∈ spends, ledger'.contains spend.input = ledger.contains spend.input)
    (h : consumeInputs ledger spends = .ok result) :
    ∃ result', consumeInputs ledger' spends = .ok result' := by
  induction spends generalizing ledger ledger' result with
  | nil => exact ⟨ledger', rfl⟩
  | cons spend spends ih =>
    simp only [consumeInputs] at h ⊢
    split_ifs at h with hc
    have hc' : ledger'.contains spend.input = true := by
      rw [hagree spend (by simp)]
      exact hc
    rw [if_pos hc']
    refine ih ?_ h
    intro candidate hcandidate
    rw [Ledger.contains_eq, Ledger.contains_eq, Ledger.lookup_erase, Ledger.lookup_erase]
    by_cases hname : spend.input = candidate.input
    · simp [hname]
    · simp only [hname, ↓reduceIte]
      rw [← Ledger.contains_eq, ← Ledger.contains_eq]
      exact hagree candidate (by simp [hcandidate])

/-! ## Contextual validation reads only the inputs -/

theorem validateSpend_ext (params : Parameters) (height : PageNumber) {ledger ledger' : Ledger}
    (spend : Spend) (hagree : ledger'.lookup spend.input = ledger.lookup spend.input) :
    validateSpend params height ledger' spend = validateSpend params height ledger spend := by
  unfold validateSpend
  rw [hagree]

theorem validateSpends_ext (params : Parameters) (height : PageNumber) {ledger ledger' : Ledger}
    (spends : List Spend)
    (hagree : ∀ spend ∈ spends, ledger'.lookup spend.input = ledger.lookup spend.input) :
    validateSpends params height ledger' spends = validateSpends params height ledger spends := by
  induction spends with
  | nil => rfl
  | cons spend spends ih =>
    simp only [validateSpends]
    rw [validateSpend_ext params height spend (hagree spend (by simp)),
      ih (fun other hother => hagree other (by simp [hother]))]

theorem validateContext_ext (params : Parameters) {state state' : State} (tx : RawTx)
    (hheight : state'.height = state.height)
    (hagree : ∀ spend ∈ tx.spends, state'.ledger.lookup spend.input = state.ledger.lookup spend.input) :
    validateContext params state' tx = validateContext params state tx := by
  unfold validateContext
  rw [hheight, validateSpends_ext params state.height tx.spends hagree]

/-! ## Locality of the transition -/

/-- Names a transaction reads or writes: its inputs and its output names at the given height. -/
def RawTx.touched (params : Parameters) (height : PageNumber) (tx : RawTx) : List Name :=
  tx.inputs ++ (buildOutputs params height tx).map (·.note.name)

theorem mem_touched_of_input {params : Parameters} {height : PageNumber} {tx : RawTx}
    {name : Name} (h : name ∈ tx.inputs) : name ∈ tx.touched params height := by
  unfold RawTx.touched
  exact List.mem_append_left _ h

theorem mem_touched_of_output {params : Parameters} {height : PageNumber} {tx : RawTx}
    {name : Name} (h : name ∈ (buildOutputs params height tx).map (·.note.name)) :
    name ∈ tx.touched params height := by
  unfold RawTx.touched
  exact List.mem_append_right _ h

/-- A successful transition's ledger, name by name. -/
theorem process_ok_lookup (params : Parameters) {state next : State} {tx : RawTx}
    (hprocess : process params state tx = .ok next) (name : Name) :
    next.ledger.lookup name =
      if name ∈ tx.inputs then none
      else (outputLookup (buildOutputs params state.height tx) name).or (state.ledger.lookup name) := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
    simp only [hstructure] at hprocess
    cases hsource : (buildOutputs params state.height tx).all (Output.sourceConstraintsHold params) with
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
              simp only [RawTx.inputs]
              rw [consumeInputs_ok_lookup hconsume name]
              by_cases hmem : name ∈ tx.spends.map (·.input)
              · simp [hmem]
              · simp only [hmem, ↓reduceIte]
                exact addOutputs_ok_lookup hadd name

/-- The transition depends on the ledger only at the touched names. -/
theorem process_local (params : Parameters) {state state' next : State} {tx : RawTx}
    (hheight : state'.height = state.height)
    (hagree : ∀ name ∈ tx.touched params state.height,
      state'.ledger.lookup name = state.ledger.lookup name)
    (hprocess : process params state tx = .ok next) :
    ∃ next', process params state' tx = .ok next' := by
  have hinputs : ∀ spend ∈ tx.spends, state'.ledger.lookup spend.input = state.ledger.lookup spend.input :=
    fun spend hspend => hagree _ (mem_touched_of_input (List.mem_map.2 ⟨spend, hspend, rfl⟩))
  have houtputs : ∀ output ∈ buildOutputs params state.height tx,
      state'.ledger.contains output.note.name = state.ledger.contains output.note.name := by
    intro output houtput
    rw [Ledger.contains_eq, Ledger.contains_eq,
      hagree _ (mem_touched_of_output (List.mem_map.2 ⟨output, houtput, rfl⟩))]
  unfold process at hprocess ⊢
  rw [hheight]
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
    simp only [hstructure] at hprocess ⊢
    cases hsource : (buildOutputs params state.height tx).all (Output.sourceConstraintsHold params) with
    | false => simp [hsource] at hprocess
    | true =>
      simp only [hsource, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hprocess ⊢
      rw [validateContext_ext params tx hheight hinputs]
      cases hcontext : validateContext params state tx with
      | error reason => simp [hcontext] at hprocess
      | ok _ =>
        simp only [hcontext] at hprocess ⊢
        by_cases hfee : tx.totalFees < minimumFee params state.height tx
        · simp [hfee] at hprocess
        · simp only [hfee, ↓reduceIte] at hprocess ⊢
          cases hadd : addOutputs state.ledger (buildOutputs params state.height tx) with
          | error reason => simp [hadd] at hprocess
          | ok withOutputs =>
            simp only [hadd] at hprocess
            obtain ⟨withOutputs', hadd'⟩ := addOutputs_ext houtputs hadd
            simp only [hadd']
            cases hconsume : consumeInputs withOutputs tx.spends with
            | error reason => simp [hconsume] at hprocess
            | ok finalLedger =>
              have hconsumeAgree : ∀ spend ∈ tx.spends,
                  withOutputs'.contains spend.input = withOutputs.contains spend.input := by
                intro spend hspend
                rw [Ledger.contains_eq, Ledger.contains_eq, addOutputs_ok_lookup hadd,
                  addOutputs_ok_lookup hadd', hinputs spend hspend]
              obtain ⟨finalLedger', hconsume'⟩ := consumeInputs_ext hconsumeAgree hconsume
              simp only [hconsume']
              exact ⟨_, rfl⟩

/-! ## The lock checker evaluates nothing about successor data

`lockSatisfied` builds a `LockContext` from the height, the note's origin page, the spend's signing
digest, and the witness; the spend enters only through `params.signatureHash spend`.  So the four
lock primitives agree on any two spends with the same signing digest, and in particular on a spend
and any replacement of its seeds' note data that keeps that digest.  In the concrete engine the
digest is TIP5 of the unsigned spend, so a data change needs a fresh signature; the lemmas say the
primitives evaluate nothing about the data beyond the key holder's willingness to sign it. -/

theorem lockSatisfied_eq_context (params : Parameters) (height : PageNumber) (note : Note)
    (spend : Spend) (witness : Witness) :
    lockSatisfied params height note spend witness =
      LockContext.satisfied params.lockOperations note.name.lockRoot
        { now := height
          since := note.originPage
          sigHash := params.signatureHash spend
          witness
          bythosPhase := params.bythosPhase } := rfl

theorem lockSatisfied_signatureHash_congr (params : Parameters) (height : PageNumber)
    (note : Note) {spend spend' : Spend} (witness : Witness)
    (hsig : params.signatureHash spend' = params.signatureHash spend) :
    lockSatisfied params height note spend' witness =
      lockSatisfied params height note spend witness := by
  unfold lockSatisfied
  rw [hsig]

/-- Replace every seed's note data, keeping everything else. -/
def Spend.withNoteData (f : Seed → NoteData) (spend : Spend) : Spend :=
  { spend with seeds := spend.seeds.map fun seed => { seed with noteData := f seed } }

theorem Spend.gifts_withNoteData (f : Seed → NoteData) (spend : Spend) :
    (spend.withNoteData f).gifts = spend.gifts := by
  simp [Spend.withNoteData, Spend.gifts, List.map_map, Function.comp_def]

theorem parentHashesHold_withNoteData (params : Parameters) (height : PageNumber) (note : Note)
    (f : Seed → NoteData) (spend : Spend) :
    parentHashesHold params height note (spend.withNoteData f) =
      parentHashesHold params height note spend := by
  simp [parentHashesHold, Spend.withNoteData, List.all_map, Function.comp_def]

theorem legacyParentHashesHold_withNoteData (params : Parameters) (note : Note)
    (f : Seed → NoteData) (spend : Spend) :
    legacyParentHashesHold params note (spend.withNoteData f) =
      legacyParentHashesHold params note spend := by
  simp [legacyParentHashesHold, Spend.withNoteData, List.all_map, Function.comp_def]

/-- Contextual validation of a spend agrees with that of any note-data replacement that keeps the
signing digest: the primitives, the parent binding, and value conservation read no note data. -/
theorem validateSpend_withNoteData (params : Parameters) (height : PageNumber) (ledger : Ledger)
    (f : Seed → NoteData) (spend : Spend)
    (hsig : params.signatureHash (spend.withNoteData f) = params.signatureHash spend) :
    validateSpend params height ledger (spend.withNoteData f) =
      validateSpend params height ledger spend := by
  have hinput : (spend.withNoteData f).input = spend.input := rfl
  have hauth : (spend.withNoteData f).authorization = spend.authorization := rfl
  have hfee : (spend.withNoteData f).fee = spend.fee := rfl
  have hlock : ∀ note witness, lockSatisfied params height note (spend.withNoteData f) witness =
      lockSatisfied params height note spend witness :=
    fun note witness => lockSatisfied_signatureHash_congr params height note witness hsig
  have hparent : ∀ note, parentHashesHold params height note (spend.withNoteData f) =
      parentHashesHold params height note spend :=
    fun note => parentHashesHold_withNoteData params height note f spend
  have hlegacy : ∀ note, legacyParentHashesHold params note (spend.withNoteData f) =
      legacyParentHashesHold params note spend :=
    fun note => legacyParentHashesHold_withNoteData params note f spend
  unfold validateSpend
  simp only [hinput, hauth, hfee, hsig, hlock, hparent, hlegacy, Spend.gifts_withNoteData]

end NockchainTx.V1

namespace NockchainTx.Dispatch

open NockchainTx.V1 (Name Ledger)

/-- Two current transactions are independent at a height when their ids differ and neither reads
or writes a name the other touches. -/
structure Independent (params : Parameters) (height : V1.PageNumber) (a b : V1.RawTx) : Prop where
  ids : a.id ≠ b.id
  disjoint : ∀ name ∈ a.touched params.v1 height, name ∉ b.touched params.v1 height

theorem Independent.symm {params : Parameters} {height : V1.PageNumber} {a b : V1.RawTx}
    (h : Independent params height a b) : Independent params height b a :=
  ⟨h.ids.symm, fun name hb ha => h.disjoint name ha hb⟩

theorem process_current_ok_active {params : Parameters} {accumulator next : Accumulator}
    {tx : V1.RawTx} (hprocess : process params accumulator (.current tx) = .ok next) :
    params.v1Phase ≤ accumulator.height := by
  by_contra hlt
  simp [process, Nat.lt_of_not_le hlt] at hprocess

/-- The exact successor of a successful current transition. -/
theorem process_current_ok_shape {params : Parameters} {accumulator next : Accumulator}
    {tx : V1.RawTx} (hprocess : process params accumulator (.current tx) = .ok next) :
    ∃ currentNext, V1.process params.v1 accumulator.toV1State tx = .ok currentNext ∧
      next = { accumulator with
        ledger := currentNext.ledger
        fees := currentNext.fees
        size := accumulator.size + params.v1EncodedSize tx
        txs := accumulator.txs.put tx.id
          { id := tx.id
            version := .v1
            originHeight := accumulator.height
            encodedSize := params.v1EncodedSize tx } } := by
  have hactive := process_current_ok_active hprocess
  obtain ⟨currentNext, hcurrent, _, _⟩ := process_current_ok_refines_v1 params accumulator next tx hprocess
  refine ⟨currentNext, hcurrent, ?_⟩
  have := process_current_ok_of_v1 params accumulator tx currentNext hactive hcurrent
  rw [hprocess] at this
  exact Except.ok.inj this

theorem Registry.put_comm (registry : Registry) {idA idB : V1.Digest} (hne : idA ≠ idB)
    (txA txB : RegisteredTx) :
    (registry.put idA txA).put idB txB = (registry.put idB txB).put idA txA := by
  funext candidate
  simp only [Registry.put]
  by_cases hA : candidate = idA
  · subst hA
    simp [hne]
  · by_cases hB : candidate = idB
    · subst hB
      simp [Ne.symm hne]
    · simp [hA, hB]

/-- Independent current transactions commute: the reverse order succeeds with the same height,
fees, size, and registry, and an extensionally equal ledger. -/
theorem processMany_swap_independent (params : Parameters) (acc accAB : Accumulator)
    (a b : V1.RawTx) (hind : Independent params acc.height a b)
    (hab : processMany params acc [.current a, .current b] = .ok accAB) :
    ∃ accBA, processMany params acc [.current b, .current a] = .ok accBA ∧
      accBA.height = accAB.height ∧ accBA.fees = accAB.fees ∧ accBA.size = accAB.size ∧
      accBA.txs = accAB.txs ∧ ∀ name, accBA.ledger.lookup name = accAB.ledger.lookup name := by
  -- A then B
  simp only [processMany] at hab
  cases hA : process params acc (.current a) with
  | error reason => simp [hA] at hab
  | ok accA =>
    simp only [hA] at hab
    cases hB : process params accA (.current b) with
    | error reason => simp [hB] at hab
    | ok accAB' =>
      simp only [hB, Except.ok.injEq] at hab
      subst hab
      have hactive := process_current_ok_active hA
      obtain ⟨nA, hnA, hshapeA⟩ := process_current_ok_shape hA
      obtain ⟨nAB, hnAB, hshapeAB⟩ := process_current_ok_shape hB
      have hheightA : accA.height = acc.height := by rw [hshapeA]
      -- name-level facts about A applied at acc
      have hlookA : ∀ name, accA.ledger.lookup name =
          if name ∈ a.inputs then none
          else (V1.outputLookup (V1.buildOutputs params.v1 acc.height a) name).or (acc.ledger.lookup name) := by
        intro name
        rw [hshapeA]
        exact V1.process_ok_lookup params.v1 hnA name
      -- B applied directly at acc
      have hagreeB : ∀ name ∈ b.touched params.v1 (accA.toV1State).height,
          (acc.toV1State).ledger.lookup name = (accA.toV1State).ledger.lookup name := by
        intro name hname
        simp only [Accumulator.toV1State, hheightA] at hname ⊢
        rw [hlookA name]
        have hnotA : name ∉ a.touched params.v1 acc.height :=
          fun h => hind.disjoint name h hname
        have hnotInput : name ∉ a.inputs := fun h => hnotA (V1.mem_touched_of_input h)
        have hnotOutput : V1.outputLookup (V1.buildOutputs params.v1 acc.height a) name = none :=
          (V1.outputLookup_eq_none_iff _ _).2 fun h => hnotA (V1.mem_touched_of_output h)
        simp [hnotInput, hnotOutput]
      obtain ⟨nB, hnB⟩ := V1.process_local params.v1 (state := accA.toV1State) (state' := acc.toV1State)
        (by simp [Accumulator.toV1State, hheightA]) hagreeB hnAB
      have hB' := process_current_ok_of_v1 params acc b nB hactive hnB
      set accB : Accumulator := { acc with
        ledger := nB.ledger
        fees := nB.fees
        size := acc.size + params.v1EncodedSize b
        txs := acc.txs.put b.id
          { id := b.id, version := .v1, originHeight := acc.height,
            encodedSize := params.v1EncodedSize b } } with haccB
      have hlookB : ∀ name, accB.ledger.lookup name =
          if name ∈ b.inputs then none
          else (V1.outputLookup (V1.buildOutputs params.v1 acc.height b) name).or (acc.ledger.lookup name) :=
        fun name => V1.process_ok_lookup params.v1 hnB name
      -- A applied at accB
      have hagreeA : ∀ name ∈ a.touched params.v1 (acc.toV1State).height,
          (accB.toV1State).ledger.lookup name = (acc.toV1State).ledger.lookup name := by
        intro name hname
        simp only [Accumulator.toV1State] at hname ⊢
        rw [hlookB name]
        have hnotB : name ∉ b.touched params.v1 acc.height := hind.disjoint name hname
        have hnotInput : name ∉ b.inputs := fun h => hnotB (V1.mem_touched_of_input h)
        have hnotOutput : V1.outputLookup (V1.buildOutputs params.v1 acc.height b) name = none :=
          (V1.outputLookup_eq_none_iff _ _).2 fun h => hnotB (V1.mem_touched_of_output h)
        simp [hnotInput, hnotOutput]
      obtain ⟨nBA, hnBA⟩ := V1.process_local params.v1 (state := acc.toV1State) (state' := accB.toV1State)
        (by simp [Accumulator.toV1State, haccB]) hagreeA hnA
      have hA' := process_current_ok_of_v1 params accB a nBA (by simp [haccB, hactive]) hnBA
      refine ⟨{ accB with
        ledger := nBA.ledger
        fees := nBA.fees
        size := accB.size + params.v1EncodedSize a
        txs := accB.txs.put a.id
          { id := a.id, version := .v1, originHeight := accB.height,
            encodedSize := params.v1EncodedSize a } }, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [processMany, hB', hA']
      · simp [hshapeAB, hshapeA, haccB]
      · -- fees
        show nBA.fees = accAB'.fees
        rw [hshapeAB]
        show nBA.fees = nAB.fees
        have hfA := V1.process_ok_fees params.v1 acc.toV1State nA a hnA
        have hfAB := V1.process_ok_fees params.v1 accA.toV1State nAB b hnAB
        have hfB := V1.process_ok_fees params.v1 acc.toV1State nB b hnB
        have hfBA := V1.process_ok_fees params.v1 accB.toV1State nBA a hnBA
        simp only [Accumulator.toV1State] at hfA hfAB hfB hfBA
        rw [hshapeA] at hfAB
        simp only [haccB] at hfBA
        simp only at hfAB hfBA
        rw [hfBA, hfAB, hfB, hfA]
        exact Nat.add_right_comm _ _ _
      · show accB.size + params.v1EncodedSize a = accAB'.size
        rw [hshapeAB]
        show accB.size + params.v1EncodedSize a = accA.size + params.v1EncodedSize b
        rw [hshapeA]
        simp only [haccB]
        omega
      · show accB.txs.put a.id _ = accAB'.txs
        rw [hshapeAB]
        show accB.txs.put a.id _ = accA.txs.put b.id _
        rw [hshapeA]
        exact Registry.put_comm acc.txs hind.ids.symm _ _
      · intro name
        have hlookAB : nAB.ledger.lookup name =
            if name ∈ b.inputs then none
            else (V1.outputLookup (V1.buildOutputs params.v1 acc.height b) name).or (accA.ledger.lookup name) := by
          have := V1.process_ok_lookup params.v1 hnAB name
          simpa [Accumulator.toV1State, hheightA] using this
        have hlookBA : nBA.ledger.lookup name =
            if name ∈ a.inputs then none
            else (V1.outputLookup (V1.buildOutputs params.v1 acc.height a) name).or (accB.ledger.lookup name) := by
          have := V1.process_ok_lookup params.v1 hnBA name
          simpa [Accumulator.toV1State, haccB] using this
        rw [hshapeAB]
        show nBA.ledger.lookup name = nAB.ledger.lookup name
        rw [hlookBA, hlookAB, hlookA name, hlookB name]
        have hdisj := hind.disjoint
        by_cases hbIn : name ∈ b.inputs
        · have hnotA : name ∉ a.touched params.v1 acc.height :=
            fun h => hdisj name h (V1.mem_touched_of_input hbIn)
          have h1 : name ∉ a.inputs := fun h => hnotA (V1.mem_touched_of_input h)
          have h2 : V1.outputLookup (V1.buildOutputs params.v1 acc.height a) name = none :=
            (V1.outputLookup_eq_none_iff _ _).2 fun h => hnotA (V1.mem_touched_of_output h)
          simp [hbIn, h1, h2]
        · by_cases haIn : name ∈ a.inputs
          · have hnotB : name ∉ b.touched params.v1 acc.height :=
              hdisj name (V1.mem_touched_of_input haIn)
            have h2 : V1.outputLookup (V1.buildOutputs params.v1 acc.height b) name = none :=
              (V1.outputLookup_eq_none_iff _ _).2 fun h => hnotB (V1.mem_touched_of_output h)
            simp [hbIn, haIn, h2]
          · simp only [hbIn, haIn, ↓reduceIte]
            cases hoB : V1.outputLookup (V1.buildOutputs params.v1 acc.height b) name with
            | none => simp
            | some noteB =>
              have hmemB : name ∈ (V1.buildOutputs params.v1 acc.height b).map (·.note.name) := by
                by_contra hnot
                rw [← V1.outputLookup_eq_none_iff] at hnot
                simp [hnot] at hoB
              have hnotA : name ∉ a.touched params.v1 acc.height :=
                fun h => hdisj name h (V1.mem_touched_of_output hmemB)
              have h2 : V1.outputLookup (V1.buildOutputs params.v1 acc.height a) name = none :=
                (V1.outputLookup_eq_none_iff _ _).2 fun h => hnotA (V1.mem_touched_of_output h)
              simp [h2]

end NockchainTx.Dispatch
