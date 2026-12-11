/-
# Canonical accumulator projection into dispatch semantics

This bridge keeps the exact `%hmap` treap in `Canonical` and projects only its observable state
into the extensional `Dispatch` model.  The source anchor is
`nockchain/nockchain@ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`, in particular
`hoon/common/h-zoon.hoon:+tap` and `hoon/common/tx-engine.hoon:+process`.
-/

import NockchainTx.Canonical
import NockchainTx.Dispatch

namespace NockchainTx.CanonicalDispatch

open NockchainTx.Canonical.V1

def putRegistryEntries (registry : NockchainTx.Dispatch.Registry)
    (entries : List (NockchainTx.V1.Digest × NockchainTx.Dispatch.RegisteredTx)) :
    NockchainTx.Dispatch.Registry :=
  entries.foldl (fun registry entry => registry.put entry.1 entry.2) registry

def registryEntryLookup
    (entries : List (NockchainTx.V1.Digest × NockchainTx.Dispatch.RegisteredTx))
    (id : NockchainTx.V1.Digest) : Option NockchainTx.Dispatch.RegisteredTx :=
  (entries.find? fun entry => entry.1 == id).map Prod.snd

theorem putRegistryEntries_lookup_not_mem (registry : NockchainTx.Dispatch.Registry)
    (entries : List (NockchainTx.V1.Digest × NockchainTx.Dispatch.RegisteredTx))
    (id : NockchainTx.V1.Digest) (absent : id ∉ entries.map Prod.fst) :
    (putRegistryEntries registry entries).lookup id = registry.lookup id := by
  induction entries generalizing registry with
  | nil => rfl
  | cons entry entries ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at absent
      rw [putRegistryEntries]
      simp only [List.foldl_cons]
      change (putRegistryEntries (registry.put entry.1 entry.2) entries).lookup id =
        registry.lookup id
      rw [ih (registry.put entry.1 entry.2) absent.2]
      exact NockchainTx.Dispatch.Registry.lookup_put_ne registry entry.1 id entry.2 absent.1

/-- Folding a duplicate-free canonical entry traversal through the extensional registry preserves
    lookup for every key.  The fallback clause makes the theorem reusable over nonempty initial
    registries; the exact canonical projections below instantiate it with `Registry.empty`. -/
theorem putRegistryEntries_lookup (registry : NockchainTx.Dispatch.Registry)
    (entries : List (NockchainTx.V1.Digest × NockchainTx.Dispatch.RegisteredTx))
    (id : NockchainTx.V1.Digest) (unique : (entries.map Prod.fst).Nodup) :
    (putRegistryEntries registry entries).lookup id =
      (registryEntryLookup entries id).orElse fun _ => registry.lookup id := by
  induction entries generalizing registry with
  | nil => rfl
  | cons entry entries ih =>
      simp only [List.map_cons] at unique
      rw [List.nodup_cons] at unique
      by_cases hmatch : entry.1 = id
      · subst id
        rw [putRegistryEntries]
        simp only [List.foldl_cons]
        change (putRegistryEntries (registry.put entry.1 entry.2) entries).lookup entry.1 = _
        rw [putRegistryEntries_lookup_not_mem (registry.put entry.1 entry.2) entries entry.1
          unique.1]
        simp [registryEntryLookup, NockchainTx.Dispatch.Registry.lookup_put_self]
      · have idNe : id ≠ entry.1 := Ne.symm hmatch
        rw [putRegistryEntries]
        simp only [List.foldl_cons]
        change (putRegistryEntries (registry.put entry.1 entry.2) entries).lookup id = _
        rw [ih (registry.put entry.1 entry.2) unique.2]
        simp [registryEntryLookup, hmatch,
          NockchainTx.Dispatch.Registry.lookup_put_ne registry entry.1 id entry.2 idNe]

/-- Folding key/contained-ID-coherent entries preserves semantic registry coherence. -/
theorem putRegistryEntries_coherent (registry : NockchainTx.Dispatch.Registry)
    (entries : List (NockchainTx.V1.Digest × NockchainTx.Dispatch.RegisteredTx))
    (hregistry : registry.Coherent)
    (hentries : ∀ entry ∈ entries, entry.2.id = entry.1) :
    (putRegistryEntries registry entries).Coherent := by
  induction entries generalizing registry with
  | nil => exact hregistry
  | cons entry entries ih =>
      rw [putRegistryEntries]
      simp only [List.foldl_cons]
      apply ih (registry.put entry.1 entry.2)
      · exact NockchainTx.Dispatch.Registry.coherent_put registry entry.1 entry.2 hregistry
          (hentries entry (by simp))
      · intro tail htail
        exact hentries tail (by simp [htail])

/-- Forget only the canonical balance's treap shape.  Hoon's `tap` order is retained in the list
    projection, and every mixed V0/V1 note crosses through the already-defined semantic note
    projection. -/
def balanceToLedger (balance : Balance) : NockchainTx.V1.Ledger :=
  balance.tap.map fun (_, note) => versionedNoteToSemantic note

/-- State-level invariant maintained by the transaction engine: each balance h-map key equals the
    name carried by its note value.  `apt` proves key uniqueness, but deliberately says nothing
    about this key/value relation. -/
def BalanceCoherent (balance : Balance) : Prop :=
  ∀ entry ∈ balance.tap, (versionedNoteToSemantic entry.2).name = entry.1

def balanceCoherent? (balance : Balance) : Bool :=
  balance.tap.all fun entry => (versionedNoteToSemantic entry.2).name == entry.1

theorem balanceCoherent?_eq_true_iff (balance : Balance) :
    balanceCoherent? balance = true ↔ BalanceCoherent balance := by
  simp [balanceCoherent?, BalanceCoherent]

private theorem balanceEntries_lookup
    (entries : List (NockchainTx.V1.Name × VersionedNote))
    (coherent : ∀ entry ∈ entries, (versionedNoteToSemantic entry.2).name = entry.1)
    (name : NockchainTx.V1.Name) :
    NockchainTx.V1.Ledger.lookup
      (entries.map fun entry => versionedNoteToSemantic entry.2) name =
    ((entries.find? fun entry => entry.1 == name).map fun entry =>
      versionedNoteToSemantic entry.2) := by
  unfold NockchainTx.V1.Ledger.lookup
  rw [List.find?_map]
  apply congrArg (Option.map fun entry : NockchainTx.V1.Name × VersionedNote =>
    versionedNoteToSemantic entry.2)
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      have headCoherent := coherent entry (by simp)
      have tailCoherent : ∀ tailEntry ∈ entries,
          (versionedNoteToSemantic tailEntry.2).name = tailEntry.1 := by
        intro tailEntry htail
        exact coherent tailEntry (by simp [htail])
      simp only [List.find?_cons, Function.comp_apply, headCoherent]
      split <;> simp [ih tailCoherent]

/-- Semantic ledger lookup agrees with canonical balance-key lookup whenever the engine's
    key/value invariant holds. -/
theorem balanceToLedger_lookup (balance : Balance) (name : NockchainTx.V1.Name)
    (coherent : BalanceCoherent balance) :
    (balanceToLedger balance).lookup name =
      (balance.lookup name).map versionedNoteToSemantic := by
  simpa [balanceToLedger, HTree.lookup, Function.comp_def] using
    balanceEntries_lookup balance.tap coherent name

theorem balanceToLedger_names (balance : Balance) (coherent : BalanceCoherent balance) :
    (balanceToLedger balance).names = balance.keys := by
  simp only [balanceToLedger, NockchainTx.V1.Ledger.names, List.map_map]
  change (balance.tap.map fun entry => (versionedNoteToSemantic entry.2).name) = balance.keys
  rw [HTree.keys_eq_tap_map]
  exact List.map_congr_left coherent

theorem balanceToLedger_wellFormed (balance : Balance) (coherent : BalanceCoherent balance)
    (unique : balance.keys.Nodup) : (balanceToLedger balance).WellFormed := by
  rw [NockchainTx.V1.Ledger.WellFormed, balanceToLedger_names balance coherent]
  exact unique

theorem balanceToLedger_wellFormed_of_apt (noun : Nock.Noun) (balance : Balance)
    (decoded : hMapApt? name? versionedNote? noun = some balance)
    (coherent : BalanceCoherent balance) : (balanceToLedger balance).WellFormed := by
  exact balanceToLedger_wellFormed balance coherent
    (hMapApt?_name_keysNodup versionedNote? noun balance decoded)

theorem balanceToLedger_refines_of_apt (noun : Nock.Noun) (balance : Balance)
    (decoded : hMapApt? name? versionedNote? noun = some balance)
    (coherent : BalanceCoherent balance) :
    (∀ name, (balanceToLedger balance).lookup name =
      (balance.lookup name).map versionedNoteToSemantic) ∧
      (balanceToLedger balance).WellFormed := by
  exact ⟨fun name => balanceToLedger_lookup balance name coherent,
    balanceToLedger_wellFormed_of_apt noun balance decoded coherent⟩

theorem balanceToLedger_length (balance : Balance) :
    (balanceToLedger balance).length = balance.size := by
  simp [balanceToLedger, HTree.tap_length]

/-- The common Hoon `tx` payload does not retain a separate origin-height field.  At commit time,
    Dispatch observes the accumulator height and the V1 transaction's exact encoded size. -/
def registeredAt (height : NockchainTx.V1.PageNumber) (tx : TxV1) :
    NockchainTx.Dispatch.RegisteredTx :=
  { id := tx.raw.id, version := .v1, originHeight := height, encodedSize := tx.totalSize }

/-- Projection of the complete common V0/V1 transaction union.  The validated transaction payload
    remains in the canonical tree; every common registry field is preserved extensionally. -/
def registeredVersionedAt (height : NockchainTx.V1.PageNumber) (tx : VersionedTx) :
    NockchainTx.Dispatch.RegisteredTx :=
  match tx with
  | .legacy legacy =>
      { id := legacy.raw.id, version := .v0, originHeight := height,
        encodedSize := legacy.totalSize }
  | .current current =>
      { id := current.raw.id, version := .v1, originHeight := height,
        encodedSize := current.totalSize }

def transactionEntries (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions TxV1) :
    List (NockchainTx.V1.Digest × NockchainTx.Dispatch.RegisteredTx) :=
  transactions.tap.map fun (id, tx) => (id, registeredAt height tx)

theorem transactionEntries_length (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions TxV1) :
    (transactionEntries height transactions).length = transactions.size := by
  simp [transactionEntries, HTree.tap_length]

def versionedTransactionEntries (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions VersionedTx) :
    List (NockchainTx.V1.Digest × NockchainTx.Dispatch.RegisteredTx) :=
  transactions.tap.map fun (id, tx) => (id, registeredVersionedAt height tx)

def TransactionsCoherent (transactions : Transactions TxV1) : Prop :=
  ∀ entry ∈ transactions.tap, entry.2.raw.id = entry.1

def VersionedTransactionsCoherent (transactions : Transactions VersionedTx) : Prop :=
  ∀ entry ∈ transactions.tap, entry.2.id = entry.1

def transactionsCoherent? (transactions : Transactions TxV1) : Bool :=
  transactions.tap.all fun entry => entry.2.raw.id == entry.1

def versionedTransactionsCoherent? (transactions : Transactions VersionedTx) : Bool :=
  transactions.tap.all fun entry => entry.2.id == entry.1

theorem transactionsCoherent?_eq_true_iff (transactions : Transactions TxV1) :
    transactionsCoherent? transactions = true ↔ TransactionsCoherent transactions := by
  simp [transactionsCoherent?, TransactionsCoherent]

theorem versionedTransactionsCoherent?_eq_true_iff
    (transactions : Transactions VersionedTx) :
    versionedTransactionsCoherent? transactions = true ↔
      VersionedTransactionsCoherent transactions := by
  simp [versionedTransactionsCoherent?, VersionedTransactionsCoherent]

/-- A one-entry canonical tree can still violate the transaction engine's key/value invariant.
    This is the smallest typed witness separating treap `apt` from registry coherence. -/
theorem versionedTransactionsCoherent?_singleton_wrong_key
    (key : NockchainTx.V1.Digest) (tx : VersionedTx) (wrong : tx.id ≠ key) :
    versionedTransactionsCoherent? (.node (key, tx) .empty .empty) = false := by
  simp [versionedTransactionsCoherent?, HTree.tap, HTree.tapAcc, wrong]

/-- Semantic entrypoint for exact V1-only accumulators.  The underlying decoder remains the exact
    Hoon mold; this wrapper additionally checks the two engine-maintained key/value invariants
    required before forgetting canonical h-map shape. -/
def coherentTxAccumulator? (noun : Nock.Noun) : Option (TxAccumulator TxV1) := do
  let accumulator ← txAccumulator? txV1? noun
  if balanceCoherent? accumulator.balance && transactionsCoherent? accumulator.txs then
    some accumulator
  else
    none

/-- Complete common V0/V1 counterpart of `coherentTxAccumulator?`. -/
def coherentVersionedTxAccumulator? (noun : Nock.Noun) :
    Option (TxAccumulator VersionedTx) := do
  let accumulator ← txAccumulator? versionedTx? noun
  if balanceCoherent? accumulator.balance &&
      versionedTransactionsCoherent? accumulator.txs then
    some accumulator
  else
    none

/-- Exact common result decoding whose success arm is safe to project into extensional semantic
    state.  Failure cords retain the exact base mold because they carry no accumulator. -/
def coherentVersionedTxResult? : Nock.Noun → Option (TxResult VersionedTx)
  | .cell (.atom 0) accumulator =>
      (coherentVersionedTxAccumulator? accumulator).map TxResult.success
  | .cell (.atom 1) (.atom reason) => some (.failure reason)
  | _ => none

theorem coherentTxAccumulator?_sound (noun : Nock.Noun)
    (accumulator : TxAccumulator TxV1)
    (decoded : coherentTxAccumulator? noun = some accumulator) :
    txAccumulator? txV1? noun = some accumulator ∧
      BalanceCoherent accumulator.balance ∧ TransactionsCoherent accumulator.txs := by
  cases hbase : txAccumulator? txV1? noun with
  | none => simp [coherentTxAccumulator?, hbase] at decoded
  | some candidate =>
      cases hbalance : balanceCoherent? candidate.balance with
      | false => simp [coherentTxAccumulator?, hbase, hbalance] at decoded
      | true =>
          cases htxs : transactionsCoherent? candidate.txs with
          | false => simp [coherentTxAccumulator?, hbase, hbalance, htxs] at decoded
          | true =>
              simp [coherentTxAccumulator?, hbase, hbalance, htxs] at decoded
              subst accumulator
              exact ⟨rfl, (balanceCoherent?_eq_true_iff candidate.balance).1 hbalance,
                (transactionsCoherent?_eq_true_iff candidate.txs).1 htxs⟩

theorem coherentVersionedTxAccumulator?_sound (noun : Nock.Noun)
    (accumulator : TxAccumulator VersionedTx)
    (decoded : coherentVersionedTxAccumulator? noun = some accumulator) :
    txAccumulator? versionedTx? noun = some accumulator ∧
      BalanceCoherent accumulator.balance ∧
        VersionedTransactionsCoherent accumulator.txs := by
  cases hbase : txAccumulator? versionedTx? noun with
  | none => simp [coherentVersionedTxAccumulator?, hbase] at decoded
  | some candidate =>
      cases hbalance : balanceCoherent? candidate.balance with
      | false => simp [coherentVersionedTxAccumulator?, hbase, hbalance] at decoded
      | true =>
          cases htxs : versionedTransactionsCoherent? candidate.txs with
          | false =>
              simp [coherentVersionedTxAccumulator?, hbase, hbalance, htxs] at decoded
          | true =>
              simp [coherentVersionedTxAccumulator?, hbase, hbalance, htxs] at decoded
              subst accumulator
              exact ⟨rfl, (balanceCoherent?_eq_true_iff candidate.balance).1 hbalance,
                (versionedTransactionsCoherent?_eq_true_iff candidate.txs).1 htxs⟩

/-- A successful checked result exposes the checked accumulator noun used by the complete
    refinement theorem below. -/
theorem coherentVersionedTxResult?_success (noun : Nock.Noun)
    (accumulator : TxAccumulator VersionedTx)
    (decoded : coherentVersionedTxResult? noun = some (.success accumulator)) :
    ∃ accumulatorNoun,
      noun = .cell (.atom 0) accumulatorNoun ∧
        coherentVersionedTxAccumulator? accumulatorNoun = some accumulator := by
  cases noun with
  | atom value => simp [coherentVersionedTxResult?] at decoded
  | cell tag payload =>
      cases tag with
      | cell head tail => simp [coherentVersionedTxResult?] at decoded
      | atom tag =>
          cases tag with
          | zero =>
              simp only [coherentVersionedTxResult?, Option.map_eq_some_iff] at decoded
              obtain ⟨candidate, checked, successEq⟩ := decoded
              cases successEq
              exact ⟨payload, rfl, checked⟩
          | succ tag =>
              cases tag with
              | zero =>
                  cases payload <;> simp [coherentVersionedTxResult?] at decoded
              | succ tag => simp [coherentVersionedTxResult?] at decoded

theorem versionedTransactionEntries_length (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions VersionedTx) :
    (versionedTransactionEntries height transactions).length = transactions.size := by
  simp [versionedTransactionEntries, HTree.tap_length]

theorem transactionEntries_keys (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions TxV1) :
    (transactionEntries height transactions).map Prod.fst = transactions.keys := by
  rw [HTree.keys_eq_tap_map]
  simp [transactionEntries, List.map_map, Function.comp_def]

theorem versionedTransactionEntries_keys (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions VersionedTx) :
    (versionedTransactionEntries height transactions).map Prod.fst = transactions.keys := by
  rw [HTree.keys_eq_tap_map]
  simp [versionedTransactionEntries, List.map_map, Function.comp_def]

theorem transactionEntries_coherent (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions TxV1) (coherent : TransactionsCoherent transactions) :
    ∀ entry ∈ transactionEntries height transactions, entry.2.id = entry.1 := by
  intro entry hentry
  simp only [transactionEntries, List.mem_map] at hentry
  rcases hentry with ⟨source, hsource, rfl⟩
  simpa [registeredAt] using coherent source hsource

theorem versionedTransactionEntries_coherent (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions VersionedTx)
    (coherent : VersionedTransactionsCoherent transactions) :
    ∀ entry ∈ versionedTransactionEntries height transactions, entry.2.id = entry.1 := by
  intro entry hentry
  simp only [versionedTransactionEntries, List.mem_map] at hentry
  rcases hentry with ⟨⟨sourceId, sourceTx⟩, hsource, rfl⟩
  have hcoherent := coherent (sourceId, sourceTx) hsource
  cases sourceTx <;> simpa [registeredVersionedAt, VersionedTx.id] using hcoherent

theorem registryEntryLookup_transactions (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions TxV1) (id : NockchainTx.V1.Digest) :
    registryEntryLookup (transactionEntries height transactions) id =
      (transactions.lookup id).map (registeredAt height) := by
  simp [registryEntryLookup, transactionEntries, HTree.lookup, List.find?_map,
    Function.comp_def]

theorem registryEntryLookup_versionedTransactions (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions VersionedTx) (id : NockchainTx.V1.Digest) :
    registryEntryLookup (versionedTransactionEntries height transactions) id =
      (transactions.lookup id).map (registeredVersionedAt height) := by
  simp [registryEntryLookup, versionedTransactionEntries, HTree.lookup, List.find?_map,
    Function.comp_def]

/-- Extensional registry corresponding to the exact canonical treap.  Folding with
    `Dispatch.Registry.put` makes the projection use precisely the same last-write behavior as the
    common transaction commit.  Canonical `apt` excludes duplicate keys for decoded fixtures. -/
def transactionsToRegistry (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions TxV1) : NockchainTx.Dispatch.Registry :=
  putRegistryEntries NockchainTx.Dispatch.Registry.empty (transactionEntries height transactions)

def versionedTransactionsToRegistry (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions VersionedTx) : NockchainTx.Dispatch.Registry :=
  putRegistryEntries NockchainTx.Dispatch.Registry.empty
    (versionedTransactionEntries height transactions)

theorem transactionsToRegistry_coherent (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions TxV1) (coherent : TransactionsCoherent transactions) :
    (transactionsToRegistry height transactions).Coherent := by
  exact putRegistryEntries_coherent NockchainTx.Dispatch.Registry.empty
    (transactionEntries height transactions) NockchainTx.Dispatch.Registry.coherent_empty
    (transactionEntries_coherent height transactions coherent)

theorem versionedTransactionsToRegistry_coherent (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions VersionedTx)
    (coherent : VersionedTransactionsCoherent transactions) :
    (versionedTransactionsToRegistry height transactions).Coherent := by
  exact putRegistryEntries_coherent NockchainTx.Dispatch.Registry.empty
    (versionedTransactionEntries height transactions) NockchainTx.Dispatch.Registry.coherent_empty
    (versionedTransactionEntries_coherent height transactions coherent)

theorem transactionsToRegistry_empty (height : NockchainTx.V1.PageNumber) :
    transactionsToRegistry height (.empty : Transactions TxV1) =
      NockchainTx.Dispatch.Registry.empty := by
  rfl

/-- Universal shape-independent refinement from a key-unique canonical transaction h-map to the
    extensional dispatch registry. -/
theorem transactionsToRegistry_lookup (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions TxV1) (id : NockchainTx.V1.Digest)
    (unique : transactions.keys.Nodup) :
    (transactionsToRegistry height transactions).lookup id =
      (transactions.lookup id).map (registeredAt height) := by
  rw [transactionsToRegistry]
  have folded := putRegistryEntries_lookup NockchainTx.Dispatch.Registry.empty
    (transactionEntries height transactions) id
    (transactionEntries_keys height transactions ▸ unique)
  rw [folded, registryEntryLookup_transactions]
  simp [NockchainTx.Dispatch.Registry.empty, NockchainTx.Dispatch.Registry.lookup]

theorem versionedTransactionsToRegistry_lookup (height : NockchainTx.V1.PageNumber)
    (transactions : Transactions VersionedTx) (id : NockchainTx.V1.Digest)
    (unique : transactions.keys.Nodup) :
    (versionedTransactionsToRegistry height transactions).lookup id =
      (transactions.lookup id).map (registeredVersionedAt height) := by
  rw [versionedTransactionsToRegistry]
  have folded := putRegistryEntries_lookup NockchainTx.Dispatch.Registry.empty
    (versionedTransactionEntries height transactions) id
    (versionedTransactionEntries_keys height transactions ▸ unique)
  rw [folded, registryEntryLookup_versionedTransactions]
  simp [NockchainTx.Dispatch.Registry.empty, NockchainTx.Dispatch.Registry.lookup]

/-- Every transaction h-map admitted by the exact canonical decoder satisfies the premise of the
    universal fold refinement. -/
theorem transactionsToRegistry_lookup_of_apt (height : NockchainTx.V1.PageNumber)
    (noun : Nock.Noun) (transactions : Transactions TxV1)
    (decoded : hMapApt? digest? txV1? noun = some transactions)
    (id : NockchainTx.V1.Digest) :
    (transactionsToRegistry height transactions).lookup id =
      (transactions.lookup id).map (registeredAt height) := by
  exact transactionsToRegistry_lookup height transactions id
    (hMapApt?_digest_keysNodup txV1? noun transactions decoded)

theorem versionedTransactionsToRegistry_lookup_of_apt (height : NockchainTx.V1.PageNumber)
    (noun : Nock.Noun) (transactions : Transactions VersionedTx)
    (decoded : hMapApt? digest? versionedTx? noun = some transactions)
    (id : NockchainTx.V1.Digest) :
    (versionedTransactionsToRegistry height transactions).lookup id =
      (transactions.lookup id).map (registeredVersionedAt height) := by
  exact versionedTransactionsToRegistry_lookup height transactions id
    (hMapApt?_digest_keysNodup versionedTx? noun transactions decoded)

/-- Exact decoder acceptance supplies key uniqueness; engine key/value coherence then ensures that
    every validated transaction remains retrievable from the semantic registry by its contained
    raw transaction ID. -/
theorem transactionsToRegistry_contains_contained_id_of_apt
    (height : NockchainTx.V1.PageNumber) (noun : Nock.Noun)
    (transactions : Transactions TxV1)
    (decoded : hMapApt? digest? txV1? noun = some transactions)
    (coherent : TransactionsCoherent transactions) (entry : NockchainTx.V1.Digest × TxV1)
    (member : entry ∈ transactions.tap) :
    (transactionsToRegistry height transactions).lookup entry.2.raw.id =
      some (registeredAt height entry.2) := by
  have unique := hMapApt?_digest_keysNodup txV1? noun transactions decoded
  have canonicalLookup := HTree.lookup_eq_some_of_mem transactions entry unique member
  rw [coherent entry member]
  rw [transactionsToRegistry_lookup height transactions entry.1 unique, canonicalLookup]
  rfl

theorem versionedTransactionsToRegistry_contains_contained_id_of_apt
    (height : NockchainTx.V1.PageNumber) (noun : Nock.Noun)
    (transactions : Transactions VersionedTx)
    (decoded : hMapApt? digest? versionedTx? noun = some transactions)
    (coherent : VersionedTransactionsCoherent transactions)
    (entry : NockchainTx.V1.Digest × VersionedTx) (member : entry ∈ transactions.tap) :
    (versionedTransactionsToRegistry height transactions).lookup entry.2.id =
      some (registeredVersionedAt height entry.2) := by
  have unique := hMapApt?_digest_keysNodup versionedTx? noun transactions decoded
  have canonicalLookup := HTree.lookup_eq_some_of_mem transactions entry unique member
  rw [coherent entry member]
  rw [versionedTransactionsToRegistry_lookup height transactions entry.1 unique,
    canonicalLookup]
  rfl

/-- Observable semantic slice of an exact successful accumulator.  Fees, encoded size, height,
    balance membership, and transaction registry contents are all preserved; only treap shape and
    the version-specific validated transaction payloads remain in the canonical layer. -/
def accumulatorToDispatch (accumulator : TxAccumulator TxV1) :
    NockchainTx.Dispatch.Accumulator :=
  { ledger := balanceToLedger accumulator.balance
    height := accumulator.height
    fees := accumulator.fees
    size := accumulator.size
    txs := transactionsToRegistry accumulator.height accumulator.txs }

/-- Complete projection for accumulators whose canonical registry retains either transaction arm. -/
def versionedAccumulatorToDispatch (accumulator : TxAccumulator VersionedTx) :
    NockchainTx.Dispatch.Accumulator :=
  { ledger := balanceToLedger accumulator.balance
    height := accumulator.height
    fees := accumulator.fees
    size := accumulator.size
    txs := versionedTransactionsToRegistry accumulator.height accumulator.txs }

/-- Complete observable refinement after canonical h-map shape is forgotten.  The registered-value
    map is a parameter so the same statement covers V1-only and common V0/V1 accumulators. -/
structure AccumulatorRefines (canonical : TxAccumulator τ)
    (semantic : NockchainTx.Dispatch.Accumulator)
    (registeredTx : NockchainTx.V1.PageNumber → τ → NockchainTx.Dispatch.RegisteredTx) : Prop where
  balanceLookup : ∀ name,
    semantic.ledger.lookup name =
      (canonical.balance.lookup name).map versionedNoteToSemantic
  registryLookup : ∀ id,
    semantic.txs.lookup id =
      (canonical.txs.lookup id).map (registeredTx canonical.height)
  coherent : semantic.Coherent
  height : semantic.height = canonical.height
  fees : semantic.fees = canonical.fees
  size : semantic.size = canonical.size

/-- A successful coherence-checked exact decode discharges every premise of the V1-only
    canonical-to-semantic accumulator refinement. -/
theorem coherentTxAccumulator?_refines (noun : Nock.Noun)
    (accumulator : TxAccumulator TxV1)
    (decoded : coherentTxAccumulator? noun = some accumulator) :
    AccumulatorRefines accumulator (accumulatorToDispatch accumulator) registeredAt := by
  have sound := coherentTxAccumulator?_sound noun accumulator decoded
  obtain ⟨balanceNoun, txsNoun, balanceDecoded, txsDecoded⟩ :=
    txAccumulator?_map_decodes txV1? noun accumulator sound.1
  have balanceRefinement := balanceToLedger_refines_of_apt balanceNoun accumulator.balance
    balanceDecoded sound.2.1
  refine
    { balanceLookup := balanceRefinement.1
      registryLookup := ?_
      coherent := ?_
      height := rfl
      fees := rfl
      size := rfl }
  · intro id
    exact transactionsToRegistry_lookup_of_apt accumulator.height txsNoun accumulator.txs
      txsDecoded id
  · exact ⟨balanceRefinement.2,
      transactionsToRegistry_coherent accumulator.height accumulator.txs sound.2.2⟩

/-- Complete common V0/V1 accumulator refinement with no caller-supplied uniqueness or coherence
    assumptions: all are discharged by exact decoding plus the executable coherence checks. -/
theorem coherentVersionedTxAccumulator?_refines (noun : Nock.Noun)
    (accumulator : TxAccumulator VersionedTx)
    (decoded : coherentVersionedTxAccumulator? noun = some accumulator) :
    AccumulatorRefines accumulator (versionedAccumulatorToDispatch accumulator)
      registeredVersionedAt := by
  have sound := coherentVersionedTxAccumulator?_sound noun accumulator decoded
  obtain ⟨balanceNoun, txsNoun, balanceDecoded, txsDecoded⟩ :=
    txAccumulator?_map_decodes versionedTx? noun accumulator sound.1
  have balanceRefinement := balanceToLedger_refines_of_apt balanceNoun accumulator.balance
    balanceDecoded sound.2.1
  refine
    { balanceLookup := balanceRefinement.1
      registryLookup := ?_
      coherent := ?_
      height := rfl
      fees := rfl
      size := rfl }
  · intro id
    exact versionedTransactionsToRegistry_lookup_of_apt accumulator.height txsNoun accumulator.txs
      txsDecoded id
  · exact ⟨balanceRefinement.2,
      versionedTransactionsToRegistry_coherent accumulator.height accumulator.txs sound.2.2⟩

/-- The checked result entrypoint packages the complete refinement directly on its success arm. -/
theorem coherentVersionedTxResult?_refines (noun : Nock.Noun)
    (accumulator : TxAccumulator VersionedTx)
    (decoded : coherentVersionedTxResult? noun = some (.success accumulator)) :
    ∃ accumulatorNoun,
      noun = .cell (.atom 0) accumulatorNoun ∧
        AccumulatorRefines accumulator (versionedAccumulatorToDispatch accumulator)
          registeredVersionedAt := by
  obtain ⟨accumulatorNoun, nounEq, checked⟩ :=
    coherentVersionedTxResult?_success noun accumulator decoded
  exact ⟨accumulatorNoun, nounEq,
    coherentVersionedTxAccumulator?_refines accumulatorNoun accumulator checked⟩

/-- Any successful concrete V0 or V1 transition from a coherence-checked decoded accumulator
    preserves the complete semantic coherence invariant. -/
theorem coherentVersionedTxAccumulator?_process_preserves
    (noun : Nock.Noun) (accumulator : TxAccumulator VersionedTx)
    (decoded : coherentVersionedTxAccumulator? noun = some accumulator)
    (params : NockchainTx.Dispatch.Parameters) (raw : NockchainTx.Dispatch.RawTx)
    (next : NockchainTx.Dispatch.Accumulator)
    (processed : NockchainTx.Dispatch.process params
      (versionedAccumulatorToDispatch accumulator) raw = .ok next) :
    next.Coherent := by
  exact NockchainTx.Dispatch.process_ok_preserves_coherent params
    (versionedAccumulatorToDispatch accumulator) next raw
    (coherentVersionedTxAccumulator?_refines noun accumulator decoded).coherent processed

theorem coherentVersionedTxAccumulator?_processMany_preserves
    (noun : Nock.Noun) (accumulator : TxAccumulator VersionedTx)
    (decoded : coherentVersionedTxAccumulator? noun = some accumulator)
    (params : NockchainTx.Dispatch.Parameters) (raws : List NockchainTx.Dispatch.RawTx)
    (final : NockchainTx.Dispatch.Accumulator)
    (processed : NockchainTx.Dispatch.processMany params
      (versionedAccumulatorToDispatch accumulator) raws = .ok final) :
    final.Coherent := by
  exact NockchainTx.Dispatch.processMany_ok_preserves_coherent params
    (versionedAccumulatorToDispatch accumulator) final raws
    (coherentVersionedTxAccumulator?_refines noun accumulator decoded).coherent processed

@[simp] theorem versionedAccumulatorToDispatch_height
    (accumulator : TxAccumulator VersionedTx) :
    (versionedAccumulatorToDispatch accumulator).height = accumulator.height := rfl

@[simp] theorem versionedAccumulatorToDispatch_fees
    (accumulator : TxAccumulator VersionedTx) :
    (versionedAccumulatorToDispatch accumulator).fees = accumulator.fees := rfl

@[simp] theorem versionedAccumulatorToDispatch_size
    (accumulator : TxAccumulator VersionedTx) :
    (versionedAccumulatorToDispatch accumulator).size = accumulator.size := rfl

theorem versionedAccumulatorToDispatch_ledger_length
    (accumulator : TxAccumulator VersionedTx) :
    (versionedAccumulatorToDispatch accumulator).ledger.length = accumulator.balance.size := by
  exact balanceToLedger_length accumulator.balance

@[simp] theorem accumulatorToDispatch_height (accumulator : TxAccumulator TxV1) :
    (accumulatorToDispatch accumulator).height = accumulator.height := rfl

@[simp] theorem accumulatorToDispatch_fees (accumulator : TxAccumulator TxV1) :
    (accumulatorToDispatch accumulator).fees = accumulator.fees := rfl

@[simp] theorem accumulatorToDispatch_size (accumulator : TxAccumulator TxV1) :
    (accumulatorToDispatch accumulator).size = accumulator.size := rfl

theorem accumulatorToDispatch_ledger_length (accumulator : TxAccumulator TxV1) :
    (accumulatorToDispatch accumulator).ledger.length = accumulator.balance.size := by
  exact balanceToLedger_length accumulator.balance

end NockchainTx.CanonicalDispatch
