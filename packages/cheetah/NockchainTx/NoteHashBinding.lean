/-
Concrete V1 note hashing on a finite, explicitly covered input domain. The canonical
representatives retain metadata shape; no global hash injectivity or semantic reconstruction
is assumed. The checked table machinery is shared with MixedNoteHashBinding; the original
V1 adapter remains a specialization, with legacy and cross-version binding proved there.
-/
-- Modified from the original: definitions moved into NockchainTx/NoteHashBindingDefs.lean, which this file imports (`private` dropped on helper defs the proof module also uses).
import NockchainTx.NoteHashBindingDefs
import NockchainTx.BridgeWithdrawalRecognition

namespace NockchainTx.Tip5Tx
open Nock Tip5

theorem currentNoteBindingTree_hash {note : Canonical.V1.Note} {digest : V1.Digest}
    (h : currentNoteDigest? note = some digest) :
    (currentNoteBindingTree note).hash = digest := by
  unfold currentNoteDigest? at h
  split at h
  · cases h
  · cases hn : (nameHashable note.name).hash? with
    | none => simp [hn] at h
    | some name =>
      cases hd : (noteDataHashable note.noteData).hash? with
      | none => simp [hn, hd] at h
      | some data =>
        simp only [hn, hd] at h
        have he := Hashable.hash?_eq_some h
        simpa only [currentNoteBindingTree, Hashable.tuple, hash_pair, hash_leaf, hash_digest,
          Hashable.hash?_eq_some hn, Hashable.hash?_eq_some hd] using he

/-- Equality of checked V1 hashes binds the semantic projection unless a primitive call
    collides in these two expanded encodings. No uniqueness of semantic reconstruction needed. -/
theorem currentNoteDigest?_binding {first second : Canonical.V1.Note} {digest : V1.Digest}
    (hf : currentNoteDigest? first = some digest)
    (hs : currentNoteDigest? second = some digest)
    (hcf : NoCollisionBetween (currentNoteBindingTree first) (currentNoteBindingTree second)) :
    Canonical.V1.noteToSemantic first = Canonical.V1.noteToSemantic second := by
  have he := (currentNoteBindingTree_hash hf).trans (currentNoteBindingTree_hash hs).symm
  change NoCollisionBetween (.pair _ (.pair _ (.pair _ (.pair _ _))))
    (.pair _ (.pair _ (.pair _ (.pair _ _)))) at hcf
  have htail := (hcf.pair_injective he).2
  obtain ⟨horigin, hrest⟩ := hcf.right.pair_injective htail
  obtain ⟨hname, hlast⟩ := hcf.right.right.pair_injective hrest
  obtain ⟨hdata, hassets⟩ := hcf.right.right.right.pair_injective hlast
  have ho := Noun.atom.inj (hcf.right.left.leaf_injective horigin)
  have ha := Noun.atom.inj (hcf.right.right.right.right.leaf_injective hassets)
  have hd := noteDataHashable_hash_injective _ _ hcf.right.right.right.left hdata
  have hncf := hcf.right.right.left
  obtain ⟨hlock, hsource⟩ := hncf.pair_injective hname
  have hsource := (hncf.right.pair_injective hsource).1
  have hn : first.name = second.name := by
    exact congrArg₂ V1.Name.mk hlock hsource
  simp only [Canonical.V1.noteToSemantic, ho, ha, hd, hn]

/-! ## Shared checked finite table, independent of the canonical representation -/

namespace NoteHashTable
variable {α : Type} (project : α → V1.Note) (digest? : α → Option V1.Digest)

private theorem build?_checked {notes : List α}
    {table : List (V1.Note × V1.Digest)} (h : build? project digest? notes = some table) :
    entries? project digest? notes = some table ∧
      ∀ entry ∈ table, lookup? table entry.1 = some entry.2 := by
  unfold build? at h
  cases ht : entries? project digest? notes with
  | none => simp [ht] at h
  | some entries =>
    cases hc : entries.all (fun entry => lookup? entries entry.1 == some entry.2) with
    | false => simp [ht, hc] at h
    | true =>
      have he : entries = table := by simpa [ht, hc] using h
      subst table
      exact ⟨rfl, fun entry he => by simpa using List.all_eq_true.mp hc entry he⟩

private theorem build?_mem {notes : List α}
    {table : List (V1.Note × V1.Digest)} (h : build? project digest? notes = some table)
    {entry : V1.Note × V1.Digest} (hm : entry ∈ table) :
    ∃ note ∈ notes, project note = entry.1 ∧
      digest? note = some entry.2 := by
  replace h := (build?_checked project digest? h).1
  induction notes generalizing table with
  | nil => simp [entries?] at h; subst table; simp at hm
  | cons note rest ih =>
    cases hn : digest? note with
    | none => simp [entries?, List.mapM_cons, hn] at h
    | some digest =>
      cases hr : entries? project digest? rest with
      | none => simp [entries?, List.mapM_cons, hn, show rest.mapM _ = _ from hr] at h
      | some tail =>
        simp [entries?, List.mapM_cons, hn, show rest.mapM _ = _ from hr] at h
        subst table
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨note, by simp, rfl, hn⟩
        · obtain ⟨other, ho, he, hh⟩ := ih hm hr
          exact ⟨other, by simp [ho], he, hh⟩

/-- Successful construction agrees with every supplied representative, even if the semantic
    projection is not unique. This is checked independently of collision freedom. -/
theorem build?_agrees {notes : List α}
    {table : List (V1.Note × V1.Digest)} (ht : build? project digest? notes = some table)
    {note : α} (hm : note ∈ notes) :
    ∃ digest, digest? note = some digest ∧
      lookup? table (project note) = some digest := by
  obtain ⟨hentries, hagree⟩ := build?_checked project digest? ht
  have hmem : ∃ digest, (project note, digest) ∈ table ∧
      digest? note = some digest := by
    clear ht hagree
    induction notes generalizing table with
    | nil => simp at hm
    | cons head rest ih =>
      cases hh : digest? head with
      | none => simp [entries?, List.mapM_cons, hh] at hentries
      | some digest =>
        cases hr : entries? project digest? rest with
        | none => simp [entries?, List.mapM_cons, hh,
            show rest.mapM _ = _ from hr] at hentries
        | some tail =>
          simp [entries?, List.mapM_cons, hh,
            show rest.mapM _ = _ from hr] at hentries
          subst table
          rcases List.mem_cons.mp hm with rfl | hm
          · exact ⟨digest, by simp, hh⟩
          · obtain ⟨other, ho, hh⟩ := ih hm hr
            exact ⟨other, by simp [ho], hh⟩
  obtain ⟨digest, hm, hd⟩ := hmem
  exact ⟨digest, hd, hagree _ hm⟩

/-- Every represented note is covered after successful construction. -/
theorem build?_covers {notes : List α}
    {table : List (V1.Note × V1.Digest)} (ht : build? project digest? notes = some table) :
    covers table (notes.map project) = true := by
  apply List.all_eq_true.mpr
  intro note hn
  obtain ⟨canonical, hc, rfl⟩ := List.mem_map.mp hn
  obtain ⟨digest, -, hd⟩ := build?_agrees project digest? ht hc
  simp [hd]

/-- A successful lookup is a real checked hash of a supplied representative with this projection. -/
theorem lookup?_witness {notes : List α}
    {table : List (V1.Note × V1.Digest)} (ht : build? project digest? notes = some table)
    {note : V1.Note} {digest : V1.Digest} (h : lookup? table note = some digest) :
    ∃ canonical ∈ notes, project canonical = note ∧
      digest? canonical = some digest := by
  unfold lookup? at h
  cases hf : table.find? (fun entry => entry.1 == note) with
  | none => simp [hf] at h
  | some entry =>
    have he : entry.1 = note := by simpa using List.find?_some hf
    have hd : entry.2 = digest := by simpa [hf] using h
    obtain ⟨canonical, hc, hp, hh⟩ := build?_mem project digest? ht (List.mem_of_find?_eq_some hf)
    exact ⟨canonical, hc, hp.trans he, by simpa [hd] using hh⟩

/-- Relabeling canonical representatives preserves the checked table computation. -/
theorem build?_map {β : Type} (f : β → α) (notes : List β) :
    build? project digest? (notes.map f) =
      build? (fun note => project (f note)) (fun note => digest? (f note)) notes := by
  simp [build?, entries?, Function.comp_def]

/-- Hash success and projection consistency are independent of cryptographic collision freedom. -/
def Defined (notes : List α) : Prop := ∀ note ∈ notes, ∃ digest, digest? note = some digest

def Consistent (notes : List α) : Prop :=
  ∀ first ∈ notes, ∀ second ∈ notes, project first = project second → digest? first = digest? second

private theorem lookup?_of_mem {table : List (V1.Note × V1.Digest)}
    {note : V1.Note} {digest : V1.Digest} (hm : (note, digest) ∈ table)
    (hc : ∀ entry ∈ table, entry.1 = note → entry.2 = digest) :
    lookup? table note = some digest := by
  induction table with
  | nil => simp at hm
  | cons head tail ih =>
    by_cases he : head.1 = note
    · simp [lookup?, he, hc head (by simp) he]
    · have htail : (note, digest) ∈ tail := by
        rcases List.mem_cons.mp hm with h | h
        · exact (he (congrArg Prod.fst h).symm).elim
        · exact h
      simpa [lookup?, he] using ih htail (fun entry hm => hc entry (by simp [hm]))

/-- Exact constructor boundary: checked-domain success and consistency are both necessary
    and sufficient. The projection need not be globally injective. -/
theorem build?_exists_iff (notes : List α) :
    (∃ table, build? project digest? notes = some table) ↔
      Defined digest? notes ∧ Consistent project digest? notes := by
  constructor
  · rintro ⟨table, ht⟩
    constructor
    · intro note hm
      obtain ⟨digest, hd, -⟩ := build?_agrees project digest? ht hm
      exact ⟨digest, hd⟩
    · intro first hf second hs he
      obtain ⟨fd, hfd, hfl⟩ := build?_agrees project digest? ht hf
      obtain ⟨sd, hsd, hsl⟩ := build?_agrees project digest? ht hs
      exact hfd.trans (hfl.symm.trans ((congrArg (lookup? table) he).trans (hsl.trans hsd.symm)))
  · rintro ⟨hd, hc⟩
    let table := notes.map fun note => (project note, (digest? note).getD 0)
    have he : entries? project digest? notes = some table := by
      dsimp [table]
      induction notes with
      | nil => rfl
      | cons note rest ih =>
        obtain ⟨digest, hh⟩ := hd note (by simp)
        have hr := ih (fun n hn => hd n (by simp [hn]))
          (fun a ha b hb => hc a (by simp [ha]) b (by simp [hb]))
        simp [entries?, List.mapM_cons, hh, show rest.mapM _ = _ from hr]
    have hcheck : table.all (fun entry => lookup? table entry.1 == some entry.2) = true := by
      apply List.all_eq_true.mpr
      intro entry hm
      obtain ⟨note, hn, rfl⟩ := List.mem_map.mp hm
      apply beq_iff_eq.mpr
      apply lookup?_of_mem (List.mem_map.mpr ⟨note, hn, rfl⟩)
      intro other ho hp
      obtain ⟨candidate, hm, rfl⟩ := List.mem_map.mp ho
      exact congrArg (fun result => result.getD 0) (hc candidate hm note hn hp)
    exact ⟨table, by simp [build?, he, hcheck]⟩

end NoteHashTable

theorem currentNoteHashes?_agrees {notes : List Canonical.V1.Note}
    {table : List (V1.Note × V1.Digest)} (ht : currentNoteHashes? notes = some table)
    {note : Canonical.V1.Note} (hm : note ∈ notes) :
    ∃ digest, currentNoteDigest? note = some digest ∧
      currentNoteHash? table (Canonical.V1.noteToSemantic note) = some digest :=
  NoteHashTable.build?_agrees Canonical.V1.noteToSemantic currentNoteDigest? ht hm

theorem currentNoteHashes?_covers {notes : List Canonical.V1.Note}
    {table : List (V1.Note × V1.Digest)} (ht : currentNoteHashes? notes = some table) :
    currentNoteHashesCover table (notes.map Canonical.V1.noteToSemantic) = true :=
  NoteHashTable.build?_covers Canonical.V1.noteToSemantic currentNoteDigest? ht

theorem currentNoteHash?_witness {notes : List Canonical.V1.Note}
    {table : List (V1.Note × V1.Digest)} (ht : currentNoteHashes? notes = some table)
    {note : V1.Note} {digest : V1.Digest} (h : currentNoteHash? table note = some digest) :
    ∃ canonical ∈ notes, Canonical.V1.noteToSemantic canonical = note ∧
      currentNoteDigest? canonical = some digest :=
  NoteHashTable.lookup?_witness Canonical.V1.noteToSemantic currentNoteDigest? ht h

/-- The primitive-call scope includes only the supplied canonical V1 representatives. -/
def currentNoteQueries (notes : List Canonical.V1.Note) : List HashQuery :=
  notes.flatMap fun note => (currentNoteBindingTree note).queries

private theorem currentNoteQueries_between {notes : List Canonical.V1.Note}
    (hcf : NoCollisionOn (currentNoteQueries notes)) {first second : Canonical.V1.Note}
    (hf : first ∈ notes) (hs : second ∈ notes) :
    NoCollisionBetween (currentNoteBindingTree first) (currentNoteBindingTree second) := by
  have hmem : ∀ q ∈ (currentNoteBindingTree first).queries ++
      (currentNoteBindingTree second).queries, q ∈ currentNoteQueries notes := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_flatMap.mpr ⟨first, hf, hq⟩
    · exact List.mem_flatMap.mpr ⟨second, hs, hq⟩
  intro q hq r hr he
  exact hcf q (hmem q hq) r (hmem r hr) he

/-- Concrete finite binding. Table construction and coverage prevent zero/default values or
    failed checked hashes from satisfying this theorem as if they were real note hashes. -/
theorem currentNoteHash_binding {notes : List Canonical.V1.Note}
    {table : List (V1.Note × V1.Digest)} (ht : currentNoteHashes? notes = some table)
    {scope : List V1.Note} (hcover : currentNoteHashesCover table scope = true)
    (hcf : NoCollisionOn (currentNoteQueries notes))
    {first second : V1.Note} (hf : first ∈ scope) (hs : second ∈ scope)
    (he : currentNoteHash table first = currentNoteHash table second) : first = second := by
  have hfirst := List.all_eq_true.mp hcover first hf
  have hsecond := List.all_eq_true.mp hcover second hs
  cases hd : currentNoteHash? table first with
  | none => simp [hd] at hfirst
  | some digest =>
    cases he' : currentNoteHash? table second with
    | none => simp [he'] at hsecond
    | some other =>
      have heq : digest = other := by simpa [currentNoteHash, hd, he'] using he
      subst other
      obtain ⟨a, ha, hap, hah⟩ := currentNoteHash?_witness ht hd
      obtain ⟨b, hb, hbp, hbh⟩ := currentNoteHash?_witness ht he'
      exact hap.symm.trans ((currentNoteDigest?_binding hah hbh
        (currentNoteQueries_between hcf ha hb)).trans hbp)

/-- Instantiate the transaction-local parameter contract with the concrete adapter. -/
theorem currentNoteHash_collisionFree (params : V1.Parameters) (state : V1.State) (tx : V1.RawTx)
    {notes : List Canonical.V1.Note} {table : List (V1.Note × V1.Digest)}
    (ht : currentNoteHashes? notes = some table)
    (hcover : currentNoteHashesCover table (BridgeCredit.spentNotes state tx) = true)
    (hcf : NoCollisionOn (currentNoteQueries notes)) :
    BridgeCredit.NoteHashCollisionFree { params with noteHash := currentNoteHash table } state tx := by
  intro first hf second hs he
  exact currentNoteHash_binding ht hcover hcf hf hs he

/-- Cross-state pairs require coverage and primitive collision freedom for the union. -/
theorem currentNoteHash_reassemblyCollisionFree (params : V1.Parameters)
    (signedState : V1.State) (signed : V1.RawTx) (variantState : V1.State) (variant : V1.RawTx)
    {notes : List Canonical.V1.Note} {table : List (V1.Note × V1.Digest)}
    (ht : currentNoteHashes? notes = some table)
    (hcover : currentNoteHashesCover table
      (BridgeCredit.spentNotes signedState signed ++ BridgeCredit.spentNotes variantState variant) = true)
    (hcf : NoCollisionOn (currentNoteQueries notes)) :
    BridgeWithdrawal.ReassemblyNoteHashCollisionFree
      { params with noteHash := currentNoteHash table } signedState signed variantState variant := by
  intro first hf second hs he
  exact currentNoteHash_binding ht hcover hcf hf hs he

/-- Any remaining reassembly note collision is witnessed among actual primitive calls in the
    finite canonical input scope, once construction and coverage have been checked. -/
theorem currentNoteHash_reassemblyCollision_reduces (params : V1.Parameters)
    (signedState : V1.State) (signed : V1.RawTx) (variantState : V1.State) (variant : V1.RawTx)
    {notes : List Canonical.V1.Note} {table : List (V1.Note × V1.Digest)}
    (ht : currentNoteHashes? notes = some table)
    (hcover : currentNoteHashesCover table
      (BridgeCredit.spentNotes signedState signed ++ BridgeCredit.spentNotes variantState variant) = true)
    (hcollision : BridgeWithdrawal.ReassemblyNoteHashCollision
      { params with noteHash := currentNoteHash table } signedState signed variantState variant) :
    CollisionOn (currentNoteQueries notes) := by
  apply (collisionOn_iff_not_noCollisionOn _).mpr
  intro hcf
  exact (BridgeWithdrawal.reassemblyNoteHashCollision_iff_not_collisionFree _ _ _ _ _).mp
    hcollision (currentNoteHash_reassemblyCollisionFree params signedState signed variantState variant
      ht hcover hcf)

end NockchainTx.Tip5Tx

