/-
Exact canonical note payloads through add-before-consume ledger mutation. The balance treap
layout is abstracted to a traversal of retained values; this is not a treap implementation.
Output construction and correspondence to an exact recorded result remain explicit boundaries.
-/
-- Modified from the original: ported from Lean/Mathlib v4.31 to v4.35 (proof scripts only).
import NockchainTx.OutputNoteHashDomain

namespace NockchainTx.CanonicalLedger
open Canonical.V1

abbrev Notes := List VersionedNote

def name (note : VersionedNote) : V1.Name := (versionedNoteToSemantic note).name

def project (notes : Notes) : V1.Ledger := notes.map versionedNoteToSemantic

def lookup (notes : Notes) (key : V1.Name) : Option VersionedNote :=
  notes.find? fun note => name note == key

def erase (notes : Notes) (key : V1.Name) : Notes :=
  notes.filter fun note => name note != key

/-- Payload effect of fresh output insertion. Caller-supplied output notes are retained exactly;
    this helper neither validates transactions nor constructs canonical output notes. -/
def addOutputs : Notes → Notes → Except V1.RejectReason Notes
  | notes, [] => .ok notes
  | notes, output :: outputs =>
    if (lookup notes (name output)).isSome then .error .outputAlreadyExists
    else addOutputs (output :: notes) outputs

def consumeInputs : Notes → List V1.Name → Except V1.RejectReason Notes
  | notes, [] => .ok notes
  | notes, key :: keys =>
    if (lookup notes key).isSome then consumeInputs (erase notes key) keys
    else .error .inputMissing

def mutate (notes outputs : Notes) (inputs : List V1.Name) : Except V1.RejectReason Notes :=
  match addOutputs notes outputs with
  | .error reason => .error reason
  | .ok added => consumeInputs added inputs

private def projectResult : Except V1.RejectReason Notes → Except V1.RejectReason V1.Ledger
  | .ok notes => .ok (project notes)
  | .error reason => .error reason

theorem project_lookup (notes : Notes) (key : V1.Name) :
    (project notes).lookup key = (lookup notes key).map versionedNoteToSemantic := by
  simp only [project, V1.Ledger.lookup, List.find?_map, lookup, name, Function.comp_def]

private theorem project_contains (notes : Notes) (key : V1.Name) :
    (project notes).contains key = (lookup notes key).isSome := by
  rw [V1.Ledger.contains, project_lookup]
  simp

theorem project_erase (notes : Notes) (key : V1.Name) :
    project (erase notes key) = (project notes).erase key := by
  simp only [project, erase, V1.Ledger.erase, List.filter_map, name, Function.comp_def]

/-- Exact success and rejection correspondence for insertion, once output projections agree. -/
theorem addOutputs_project (notes outputs : Notes) (semantic : List V1.Output)
    (he : project outputs = semantic.map (·.note)) :
    projectResult (addOutputs notes outputs) = V1.addOutputs (project notes) semantic := by
  induction outputs generalizing notes semantic with
  | nil =>
    cases semantic with
    | nil => rfl
    | cons output rest => simp [project] at he
  | cons output outputs ih =>
    cases semantic with
    | nil => simp [project] at he
    | cons item rest =>
      simp only [project, List.map_cons, List.cons.injEq] at he
      simp only [addOutputs, V1.addOutputs, ← he.1, project_contains, name]
      by_cases h : (lookup notes (versionedNoteToSemantic output).name).isSome = true
      · simp only [h, ↓reduceIte]
        rfl
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        simpa only [project, List.map_cons, he.1] using ih (output :: notes) rest he.2

/-- Exact success and rejection correspondence for deletion, including missing/repeated inputs. -/
theorem consumeInputs_project (notes : Notes) (spends : List V1.Spend) :
    projectResult (consumeInputs notes (spends.map (·.input))) =
      V1.consumeInputs (project notes) spends := by
  induction spends generalizing notes with
  | nil => rfl
  | cons spend spends ih =>
    simp only [List.map_cons, consumeInputs, V1.consumeInputs, project_contains]
    split
    · rw [ih, project_erase]
    · rfl

/-- Semantic acceptance lifts to exact payload mutation for any supplied output representatives
    with the right projections. No canonical reconstruction from semantic notes is assumed. -/
theorem process_ok_lifts (params : V1.Parameters) (state next : V1.State) (tx : V1.RawTx)
    (notes outputs : Notes) (hi : state.ledger = project notes)
    (ho : project outputs = (V1.buildOutputs params state.height tx).map (·.note))
    (hp : V1.process params state tx = .ok next) :
    ∃ result, mutate notes outputs tx.inputs = .ok result ∧ project result = next.ledger := by
  obtain ⟨added, hadd, hconsume, _, _⟩ := V1.process_ok_mutation params hp
  rw [hi] at hadd
  have ha := addOutputs_project notes outputs _ ho
  rw [hadd] at ha
  cases hc : addOutputs notes outputs with
  | error reason => simp [hc, projectResult] at ha
  | ok canonicalAdded =>
    simp only [hc, projectResult, Except.ok.injEq] at ha
    have hd := consumeInputs_project canonicalAdded tx.spends
    rw [ha, hconsume] at hd
    cases hr : consumeInputs canonicalAdded tx.inputs with
    | error reason => simp [V1.RawTx.inputs] at hr; simp [hr, projectResult] at hd
    | ok result =>
      refine ⟨result, by simp [mutate, hc, hr], ?_⟩
      change projectResult (consumeInputs canonicalAdded tx.inputs) = .ok next.ledger at hd
      simpa only [hr, projectResult, Except.ok.injEq] using hd

private theorem lookup_cons (note : VersionedNote) (notes : Notes) (key : V1.Name) :
    lookup (note :: notes) key = if name note = key then some note else lookup notes key := by
  by_cases h : name note = key <;> simp [lookup, h]

private theorem lookup_erase (notes : Notes) (removed key : V1.Name) :
    lookup (erase notes removed) key = if key = removed then none else lookup notes key := by
  induction notes with
  | nil => simp [lookup, erase]
  | cons note notes ih =>
    simp only [erase] at ih ⊢
    by_cases hn : name note = removed <;> by_cases hk : name note = key <;>
      simp_all [lookup_cons]

private theorem addOutputs_ok_retains {notes outputs result : Notes}
    (h : addOutputs notes outputs = .ok result) {key : V1.Name} {note : VersionedNote}
    (hn : lookup notes key = some note) : lookup result key = some note := by
  induction outputs generalizing notes with
  | nil =>
    simp only [addOutputs, Except.ok.injEq] at h
    subst result
    exact hn
  | cons output outputs ih =>
    simp only [addOutputs] at h
    split at h
    · cases h
    · rename_i hfresh
      apply ih h
      have hne : name output ≠ key := by
        intro he
        simp [he, hn] at hfresh
      simpa [lookup_cons, hne] using hn

private theorem consumeInputs_ok_lookup {notes result : Notes} {inputs : List V1.Name}
    (h : consumeInputs notes inputs = .ok result) (key : V1.Name) :
    lookup result key = if key ∈ inputs then none else lookup notes key := by
  induction inputs generalizing notes with
  | nil =>
    simp only [consumeInputs, Except.ok.injEq] at h
    subst result
    simp
  | cons input inputs ih =>
    simp only [consumeInputs] at h
    split at h
    · rw [ih h, lookup_erase]
      by_cases hi : key = input <;> by_cases hs : key ∈ inputs <;> simp [hi, hs]
    · cases h

/-- A single add-before-consume step cannot replace a live canonical note at the same name. -/
theorem mutate_ok_shared_identity {notes outputs result : Notes} {inputs : List V1.Name}
    (h : mutate notes outputs inputs = .ok result) {key : V1.Name} {first second : VersionedNote}
    (hf : lookup notes key = some first) (hs : lookup result key = some second) : first = second := by
  cases ha : addOutputs notes outputs with
  | error reason => simp [mutate, ha] at h
  | ok added =>
    simp only [mutate, ha] at h
    have hkeep := addOutputs_ok_retains ha hf
    rw [consumeInputs_ok_lookup h key, hkeep] at hs
    split at hs
    · cases hs
    · exact Option.some.inj hs

private theorem lookup_of_mem {notes : Notes} (hu : (notes.map name).Nodup)
    {note : VersionedNote} (hm : note ∈ notes) : lookup notes (name note) = some note := by
  induction notes with
  | nil => cases hm
  | cons head notes ih =>
    simp only [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.mp hm with rfl | hm
    · simp [lookup_cons]
    · have hne : name head ≠ name note := by
        intro he
        exact hu.1 (List.mem_map.mpr ⟨note, hm, he.symm⟩)
      simpa only [lookup_cons, hne, ↓reduceIte] using ih hu.2 hm

private theorem addOutputs_preserves (P : VersionedNote → Prop) {notes outputs result : Notes}
    (h : addOutputs notes outputs = .ok result)
    (hi : ∀ note ∈ notes, P note) (ho : ∀ note ∈ outputs, P note) :
    ∀ note ∈ result, P note := by
  induction outputs generalizing notes with
  | nil =>
    simp only [addOutputs, Except.ok.injEq] at h
    subst result
    exact hi
  | cons output outputs ih =>
    simp only [addOutputs] at h
    split at h
    · cases h
    · apply ih h
      · intro note hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ho note (by simp)
        · exact hi note hm
      · intro note hm
        exact ho note (List.mem_cons_of_mem _ hm)

private theorem consumeInputs_preserves (P : VersionedNote → Prop) {notes result : Notes}
    {inputs : List V1.Name} (h : consumeInputs notes inputs = .ok result)
    (hi : ∀ note ∈ notes, P note) : ∀ note ∈ result, P note := by
  induction inputs generalizing notes with
  | nil =>
    simp only [consumeInputs, Except.ok.injEq] at h
    subst result
    exact hi
  | cons key keys ih =>
    simp only [consumeInputs] at h
    split at h
    · exact ih h (fun note hm => hi note (List.mem_filter.mp hm).1)
    · cases h

/-- Mutation retains every note payload invariant supplied by the old ledger and new outputs. -/
theorem mutate_preserves (P : VersionedNote → Prop) {notes outputs result : Notes}
    {inputs : List V1.Name} (h : mutate notes outputs inputs = .ok result)
    (hi : ∀ note ∈ notes, P note) (ho : ∀ note ∈ outputs, P note) :
    ∀ note ∈ result, P note := by
  cases ha : addOutputs notes outputs with
  | error reason => simp [mutate, ha] at h
  | ok added =>
    simp only [mutate, ha] at h
    exact consumeInputs_preserves P h (addOutputs_preserves P ha hi ho)

end NockchainTx.CanonicalLedger

namespace NockchainTx.Tip5Tx
open Canonical.V1 CanonicalDispatch

private theorem balanceNotes_names_nodup (balance : Balance)
    (hw : (balanceToLedger balance).WellFormed) :
    ((balanceNotes balance).map CanonicalLedger.name).Nodup := by
  simpa only [V1.Ledger.WellFormed, V1.Ledger.names, balanceToLedger, balanceNotes,
    List.map_map, Function.comp_def, CanonicalLedger.name] using hw

/-- Exact canonical successor values, modulo balance traversal order, discharge immediate
    pre/post compatibility. Equal semantic projections alone cannot replace this correspondence. -/
theorem canonicalMutation_balanceHashesCompatible (first second : Balance)
    (outputs result : CanonicalLedger.Notes) (inputs : List V1.Name)
    (hf : (balanceToLedger first).WellFormed) (hs : (balanceToLedger second).WellFormed)
    (hm : CanonicalLedger.mutate (balanceNotes first) outputs inputs = .ok result)
    (he : (balanceNotes second).Perm result) : BalanceHashesCompatible first second := by
  have huf := balanceNotes_names_nodup first hf
  have hus := (he.map CanonicalLedger.name).nodup_iff.mp (balanceNotes_names_nodup second hs)
  intro a ha b hb hab
  have hla := CanonicalLedger.lookup_of_mem huf ha
  have hlb := CanonicalLedger.lookup_of_mem hus (he.mem_iff.mp hb)
  have hn : CanonicalLedger.name a = CanonicalLedger.name b := congrArg V1.Note.name hab
  rw [← hn] at hlb
  exact congrArg mixedNoteDigest? (CanonicalLedger.mutate_ok_shared_identity hm hla hlb)

/-- Domain validity is preserved on the exact canonical values, including unchanged V0 fields. -/
theorem canonicalMutation_balanceHashDomain (first second : Balance)
    (outputs result : CanonicalLedger.Notes) (inputs : List V1.Name)
    (hm : CanonicalLedger.mutate (balanceNotes first) outputs inputs = .ok result)
    (he : (balanceNotes second).Perm result)
    (hi : balanceHashDomain first = true)
    (ho : outputs.all mixedNoteHashDomain = true) : balanceHashDomain second = true := by
  apply List.all_eq_true.mpr
  intro note hn
  exact CanonicalLedger.mutate_preserves (fun n => mixedNoteHashDomain n = true) hm
    (List.all_eq_true.mp hi) (List.all_eq_true.mp ho) note (he.mem_iff.mp hn)

/-- For decoded immediate pre/post states, exact mutation correspondence replaces independent
    successor-domain and overlap-compatibility assumptions. The primitive collision scope stays
    finite; arbitrary related histories require a further identity argument. -/
theorem decoded_canonicalMutation_jointNoteHash_collisionFree (params : V1.Parameters)
    (firstNoun secondNoun : Nock.Noun) (first second : TxAccumulator VersionedTx)
    (firstTx secondTx : V1.RawTx) (outputs result : CanonicalLedger.Notes) (inputs : List V1.Name)
    (hf : coherentVersionedTxAccumulator? firstNoun = some first)
    (hs : coherentVersionedTxAccumulator? secondNoun = some second)
    (hm : CanonicalLedger.mutate (balanceNotes first.balance) outputs inputs = .ok result)
    (he : (balanceNotes second.balance).Perm result)
    (hi : balanceHashDomain first.balance = true)
    (ho : outputs.all mixedNoteHashDomain = true)
    (hcf : NoCollisionOn (mixedNoteQueries (balanceNotes first.balance ++ balanceNotes second.balance))) :
    ∃ table, jointBalanceNoteHashes? first.balance second.balance = some table ∧
      BridgeWithdrawal.ReassemblyNoteHashCollisionFree
        { params with noteHash := mixedNoteHash table }
        (versionedAccumulatorToDispatch first).toV1State firstTx
        (versionedAccumulatorToDispatch second).toV1State secondTx := by
  apply decoded_jointBalanceNoteHash_collisionFree params firstNoun secondNoun first second
    firstTx secondTx hf hs hi
    (canonicalMutation_balanceHashDomain first.balance second.balance outputs result inputs hm he hi ho)
    _ hcf
  exact canonicalMutation_balanceHashesCompatible first.balance second.balance outputs result inputs
    (coherentVersionedTxAccumulator?_refines firstNoun first hf).coherent.1
    (coherentVersionedTxAccumulator?_refines secondNoun second hs).coherent.1 hm he

end NockchainTx.Tip5Tx
