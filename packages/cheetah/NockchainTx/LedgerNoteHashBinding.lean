/-
Canonical ledger provenance for finite note-hash tables. Decoded ledger uniqueness supplies
within-state consistency, lookup membership supplies coverage, and cross-state compatibility
remains an explicit, exact condition. Structural decoding alone is not a hash-domain proof.
-/
import NockchainTx.MixedNoteHashBinding
import NockchainTx.CanonicalDispatch

namespace NockchainTx.Tip5Tx
open Canonical.V1 CanonicalDispatch

/-- Retain canonical note identity until checked hashing has completed. -/
def balanceNotes (balance : Balance) : List VersionedNote := balance.tap.map (·.2)

def balanceNoteHashes? (balance : Balance) : Option (List (V1.Note × V1.Digest)) :=
  mixedNoteHashes? (balanceNotes balance)

def BalanceHashesDefined (balance : Balance) : Prop :=
  NoteHashTable.Defined mixedNoteDigest? (balanceNotes balance)

/-- Structural field-domain checks, separate from canonical tree ordering and coherence. -/
def balanceHashDomain (balance : Balance) : Bool := (balanceNotes balance).all mixedNoteHashDomain

theorem balanceHashDomain_defined {balance : Balance} (h : balanceHashDomain balance = true) :
    BalanceHashesDefined balance := by
  intro note hn
  exact mixedNoteDigest?_defined_of_domain (List.all_eq_true.mp h note hn)

/-- The checked accumulator's existing name uniqueness rules out ambiguous projections within
    one balance. This requires no cryptographic collision premise. -/
theorem balanceNotes_consistent (balance : Balance)
    (hwf : (balanceToLedger balance).WellFormed) :
    NoteHashTable.Consistent versionedNoteToSemantic mixedNoteDigest? (balanceNotes balance) := by
  have hn : ((balanceNotes balance).map fun note => (versionedNoteToSemantic note).name).Nodup := by
    simpa [balanceNotes, balanceToLedger, V1.Ledger.WellFormed, V1.Ledger.names,
      List.map_map, Function.comp_def] using hwf
  intro first hf second hs he
  have heq := List.inj_on_of_nodup_map hn hf hs (congrArg V1.Note.name he)
  exact congrArg mixedNoteDigest? heq

/-- On a well-formed projected balance, the only remaining constructor condition is checked
    hash definedness. Name uniqueness already supplies projection consistency. -/
theorem balanceNoteHashes?_exists_iff (balance : Balance)
    (hwf : (balanceToLedger balance).WellFormed) :
    (∃ table, balanceNoteHashes? balance = some table) ↔ BalanceHashesDefined balance := by
  change (∃ table, NoteHashTable.build? _ _ _ = some table) ↔ _
  rw [NoteHashTable.build?_exists_iff]
  exact and_iff_left (balanceNotes_consistent balance hwf)

/-- Every actually looked-up input belongs to the canonical balance's projected notes.
    Missing inputs add no note to this scope; their rejection is a separate consensus check. -/
theorem spentNotes_subset_balance (balance : Balance) (state : V1.State) (tx : V1.RawTx)
    (hledger : state.ledger = balanceToLedger balance) :
    BridgeCredit.spentNotes state tx ⊆ (balanceNotes balance).map versionedNoteToSemantic := by
  intro note hm
  obtain ⟨spend, -, hlookup⟩ := List.mem_filterMap.mp hm
  have hn := List.mem_of_find?_eq_some hlookup
  simpa [hledger, balanceNotes, balanceToLedger, List.map_map, Function.comp_def] using hn

/-- The caller supplies no independent coverage assertion after building from the balance. -/
theorem balanceNoteHashes?_covers_spent (balance : Balance) (state : V1.State) (tx : V1.RawTx)
    (hledger : state.ledger = balanceToLedger balance)
    {table : List (V1.Note × V1.Digest)} (ht : balanceNoteHashes? balance = some table) :
    mixedNoteHashesCover table (BridgeCredit.spentNotes state tx) = true := by
  apply List.all_eq_true.mpr
  intro note hn
  exact List.all_eq_true.mp (mixedNoteHashes?_covers ht) note
    (spentNotes_subset_balance balance state tx hledger hn)

/-- The existing checked decoder discharges ledger uniqueness; hash-domain validity is separate. -/
theorem decoded_balanceNoteHashes_exists (noun : Nock.Noun)
    (accumulator : TxAccumulator VersionedTx)
    (hdecoded : coherentVersionedTxAccumulator? noun = some accumulator)
    (hdomain : balanceHashDomain accumulator.balance = true) :
    ∃ table, balanceNoteHashes? accumulator.balance = some table := by
  apply (balanceNoteHashes?_exists_iff accumulator.balance _).mpr (balanceHashDomain_defined hdomain)
  exact (coherentVersionedTxAccumulator?_refines noun accumulator hdecoded).coherent.1

/-- Constructor and input-coverage obligations are discharged together for a checked prestate. -/
theorem decoded_balanceNoteHash_collisionFree (params : V1.Parameters) (noun : Nock.Noun)
    (accumulator : TxAccumulator VersionedTx) (tx : V1.RawTx)
    (hdecoded : coherentVersionedTxAccumulator? noun = some accumulator)
    (hdomain : balanceHashDomain accumulator.balance = true)
    (hcf : NoCollisionOn (mixedNoteQueries (balanceNotes accumulator.balance))) :
    ∃ table, balanceNoteHashes? accumulator.balance = some table ∧
      BridgeCredit.NoteHashCollisionFree { params with noteHash := mixedNoteHash table }
        (versionedAccumulatorToDispatch accumulator).toV1State tx := by
  obtain ⟨table, ht⟩ := decoded_balanceNoteHashes_exists noun accumulator hdecoded hdomain
  exact ⟨table, ht, mixedNoteHash_collisionFree params _ tx ht
    (balanceNoteHashes?_covers_spent accumulator.balance _ tx rfl ht) hcf⟩

/-- Only overlapping semantic projections across states need agree. Equal names with different
    semantic notes are not forced to have the same hash. -/
def BalanceHashesCompatible (first second : Balance) : Prop :=
  ∀ a ∈ balanceNotes first, ∀ b ∈ balanceNotes second,
    versionedNoteToSemantic a = versionedNoteToSemantic b → mixedNoteDigest? a = mixedNoteDigest? b

def balanceHashesCompatible? (first second : Balance) : Bool :=
  (balanceNotes first).all fun a => (balanceNotes second).all fun b =>
    if versionedNoteToSemantic a == versionedNoteToSemantic b then mixedNoteDigest? a == mixedNoteDigest? b
    else true

theorem balanceHashesCompatible?_eq_true_iff (first second : Balance) :
    balanceHashesCompatible? first second = true ↔ BalanceHashesCompatible first second := by
  classical
  simp [balanceHashesCompatible?, BalanceHashesCompatible, List.all_eq_true, imp_iff_not_or]

def jointBalanceNoteHashes? (first second : Balance) : Option (List (V1.Note × V1.Digest)) :=
  mixedNoteHashes? (balanceNotes first ++ balanceNotes second)

private theorem balanceNotes_append_consistent (first second : Balance)
    (hf : (balanceToLedger first).WellFormed) (hs : (balanceToLedger second).WellFormed)
    (hc : BalanceHashesCompatible first second) :
    NoteHashTable.Consistent versionedNoteToSemantic mixedNoteDigest?
      (balanceNotes first ++ balanceNotes second) := by
  intro a ha b hb he
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · exact balanceNotes_consistent first hf a ha b hb he
  · exact hc a ha b hb he
  · exact (hc b hb a ha he.symm).symm
  · exact balanceNotes_consistent second hs a ha b hb he

/-- Exact cross-state boundary. Individual coherence does not imply overlap compatibility. -/
theorem jointBalanceNoteHashes?_exists_iff (first second : Balance)
    (hf : (balanceToLedger first).WellFormed) (hs : (balanceToLedger second).WellFormed) :
    (∃ table, jointBalanceNoteHashes? first second = some table) ↔
      BalanceHashesDefined first ∧ BalanceHashesDefined second ∧ BalanceHashesCompatible first second := by
  change (∃ table, NoteHashTable.build? _ _ _ = some table) ↔ _
  rw [NoteHashTable.build?_exists_iff]
  constructor
  · rintro ⟨hd, hc⟩
    exact ⟨fun n hn => hd n (List.mem_append_left _ hn),
      fun n hn => hd n (List.mem_append_right _ hn),
      fun a ha b hb => hc a (List.mem_append_left _ ha) b (List.mem_append_right _ hb)⟩
  · rintro ⟨hdf, hds, hc⟩
    refine ⟨?_, balanceNotes_append_consistent first second hf hs hc⟩
    intro note hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hdf note hm
    · exact hds note hm

/-- Both lookups are covered by the union built from their actual canonical balances. -/
theorem jointBalanceNoteHashes?_covers_spent (first second : Balance)
    (firstState : V1.State) (firstTx : V1.RawTx) (secondState : V1.State) (secondTx : V1.RawTx)
    (hf : firstState.ledger = balanceToLedger first) (hs : secondState.ledger = balanceToLedger second)
    {table : List (V1.Note × V1.Digest)} (ht : jointBalanceNoteHashes? first second = some table) :
    mixedNoteHashesCover table
      (BridgeCredit.spentNotes firstState firstTx ++ BridgeCredit.spentNotes secondState secondTx) = true := by
  apply List.all_eq_true.mpr
  intro note hn
  apply List.all_eq_true.mp (mixedNoteHashes?_covers ht) note
  rw [List.map_append, List.mem_append]
  rcases List.mem_append.mp hn with hn | hn
  · exact Or.inl (spentNotes_subset_balance first firstState firstTx hf hn)
  · exact Or.inr (spentNotes_subset_balance second secondState secondTx hs hn)

/-- Checked prestates discharge joint construction and coverage once their hash domains and
    overlap compatibility are supplied. The collision premise remains finite. -/
theorem decoded_jointBalanceNoteHash_collisionFree (params : V1.Parameters)
    (firstNoun secondNoun : Nock.Noun) (first second : TxAccumulator VersionedTx)
    (firstTx secondTx : V1.RawTx)
    (hf : coherentVersionedTxAccumulator? firstNoun = some first)
    (hs : coherentVersionedTxAccumulator? secondNoun = some second)
    (hdf : balanceHashDomain first.balance = true) (hds : balanceHashDomain second.balance = true)
    (hc : BalanceHashesCompatible first.balance second.balance)
    (hcf : NoCollisionOn (mixedNoteQueries (balanceNotes first.balance ++ balanceNotes second.balance))) :
    ∃ table, jointBalanceNoteHashes? first.balance second.balance = some table ∧
      BridgeWithdrawal.ReassemblyNoteHashCollisionFree
        { params with noteHash := mixedNoteHash table }
        (versionedAccumulatorToDispatch first).toV1State firstTx
        (versionedAccumulatorToDispatch second).toV1State secondTx := by
  obtain ⟨table, ht⟩ := (jointBalanceNoteHashes?_exists_iff first.balance second.balance
    (coherentVersionedTxAccumulator?_refines firstNoun first hf).coherent.1
    (coherentVersionedTxAccumulator?_refines secondNoun second hs).coherent.1).mpr
      ⟨balanceHashDomain_defined hdf, balanceHashDomain_defined hds, hc⟩
  exact ⟨table, ht, mixedNoteHash_reassemblyCollisionFree params _ firstTx _ secondTx ht
    (jointBalanceNoteHashes?_covers_spent first.balance second.balance _ firstTx _ secondTx rfl rfl ht) hcf⟩

/-- Keeping the same canonical representative at every shared name is sufficient compatibility.
    This is an identity invariant, not a consequence of decoding two unrelated states. -/
theorem balanceHashesCompatible_of_shared_identity (first second : Balance)
    (hf : BalanceCoherent first) (hs : BalanceCoherent second)
    (hu : first.keys.Nodup) (hv : second.keys.Nodup)
    (hidentity : ∀ name a b, first.lookup name = some a → second.lookup name = some b → a = b) :
    BalanceHashesCompatible first second := by
  intro a ha b hb he
  obtain ⟨ea, hma, rfl⟩ := List.mem_map.mp ha
  obtain ⟨eb, hmb, rfl⟩ := List.mem_map.mp hb
  have hname : ea.1 = eb.1 := (hf ea hma).symm.trans ((congrArg V1.Note.name he).trans (hs eb hmb))
  have hla := HTree.lookup_eq_some_of_mem first ea hu hma
  have hlb := HTree.lookup_eq_some_of_mem second eb hv hmb
  rw [← hname] at hlb
  exact congrArg mixedNoteDigest? (hidentity ea.1 ea.2 eb.2 hla hlb)

end NockchainTx.Tip5Tx
