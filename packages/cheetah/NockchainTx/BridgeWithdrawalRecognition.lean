/-
# Source-scoped withdrawal recognition

This models the successor kernel rule for blocks at or after the coordinated activation height.
The older, deposit-first and all-input rule remains in `BridgeWithdrawal` for historical replay.
The reassembly theorems derive bridge-parent membership from accepted transactions after parent
binding, with collision freedom scoped to their looked-up inputs. The extractor itself does not
assume these facts. Block-level processing and activation dispatch remain separate boundaries.
-/

import NockchainTx.BridgeWithdrawalSigning

namespace NockchainTx
namespace BridgeWithdrawal

open V1

/-- Parent hashes of bridge-note spends in the accepted transaction. -/
def bridgeParentHashes (bridgeFirstName : Digest) (tx : RawTx) : List Digest :=
  tx.spends.filterMap fun spend =>
    if spend.input.lockRoot == bridgeFirstName then
      spend.seeds.head?.map (·.parentHash)
    else none

/-- The kernel recognises a tagged output only when every contributing seed is traceable to
    a bridge input. The nonempty check corresponds to the Hoon extractor's early return. -/
def sourceScopedOutput? (parents : List Digest) (output : Output) : Option Settlement :=
  if !output.seeds.isEmpty && output.seeds.all (fun seed => parents.contains seed.parentHash) then
    extract? [output]
  else none

/-- Every qualifying output yields a settlement, independently of deposit outputs or foreign
    inputs elsewhere in the same transaction. -/
def sourceScopedSettlements (bridgeFirstName : Digest) (tx : RawTx)
    (outputs : List Output) : List Settlement :=
  outputs.filterMap (sourceScopedOutput? (bridgeParentHashes bridgeFirstName tx))

theorem sourceScopedSettlements_iff {bridgeFirstName : Digest} {tx : RawTx}
    {outputs : List Output} {settlement : Settlement} :
    settlement ∈ sourceScopedSettlements bridgeFirstName tx outputs ↔
      ∃ output ∈ outputs,
        sourceScopedOutput? (bridgeParentHashes bridgeFirstName tx) output = some settlement := by
  exact List.mem_filterMap

theorem sourceScopedSettlements_of_output {bridgeFirstName : Digest} {tx : RawTx}
    {outputs : List Output} {output : Output} {settlement : Settlement}
    (houtput : output ∈ outputs)
    (hparents : output.seeds ≠ [] ∧
      ∀ seed ∈ output.seeds, seed.parentHash ∈ bridgeParentHashes bridgeFirstName tx)
    (hextract : extract? [output] = some settlement) :
    settlement ∈ sourceScopedSettlements bridgeFirstName tx outputs := by
  apply sourceScopedSettlements_iff.mpr
  have hall : output.seeds.all
      (fun seed => (bridgeParentHashes bridgeFirstName tx).contains seed.parentHash) = true := by
    apply List.all_eq_true.mpr
    intro seed hseed
    simpa using hparents.2 seed hseed
  have hguard : (!output.seeds.isEmpty && output.seeds.all
      (fun seed => (bridgeParentHashes bridgeFirstName tx).contains seed.parentHash)) = true := by
    exact Bool.and_eq_true_iff.mpr ⟨by simp [hparents.1], hall⟩
  exact ⟨output, houtput, by simp only [sourceScopedOutput?, hguard, if_true, hextract]⟩

/-- A foreign spend does not suppress an already qualified recipient output. This also covers a
    transaction containing an unrelated deposit, because deposit detection is independent. -/
theorem foreignSpendDoesNotHide {bridgeFirstName : Digest} {tx : RawTx}
    {outputs : List Output} {output : Output} {settlement : Settlement}
    (_foreign : ∃ spend ∈ tx.spends, spend.input.lockRoot ≠ bridgeFirstName)
    (houtput : output ∈ outputs)
    (hparents : output.seeds ≠ [] ∧
      ∀ seed ∈ output.seeds, seed.parentHash ∈ bridgeParentHashes bridgeFirstName tx)
    (hextract : extract? [output] = some settlement) :
    settlement ∈ sourceScopedSettlements bridgeFirstName tx outputs :=
  sourceScopedSettlements_of_output houtput hparents hextract

/-- Two distinct qualified outputs are both recorded. Their settlement names are distinct when
    the output names are distinct; no first-output choice discards the second withdrawal. -/
theorem twoQualifiedOutputsRecorded {bridgeFirstName : Digest} {tx : RawTx}
    {outputs : List Output} {first second : Output} {a b : Settlement}
    (hfirst : first ∈ outputs) (hsecond : second ∈ outputs)
    (hparentsFirst : first.seeds ≠ [] ∧
      ∀ seed ∈ first.seeds, seed.parentHash ∈ bridgeParentHashes bridgeFirstName tx)
    (hparentsSecond : second.seeds ≠ [] ∧
      ∀ seed ∈ second.seeds, seed.parentHash ∈ bridgeParentHashes bridgeFirstName tx)
    (ha : extract? [first] = some a) (hb : extract? [second] = some b) :
    a ∈ sourceScopedSettlements bridgeFirstName tx outputs ∧
      b ∈ sourceScopedSettlements bridgeFirstName tx outputs := by
  exact ⟨sourceScopedSettlements_of_output hfirst hparentsFirst ha,
    sourceScopedSettlements_of_output hsecond hparentsSecond hb⟩

/-- Every seed of an accepted bridge spend has the parent represented by its first seed. -/
theorem process_ok_bridgeSeedHasParent (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next)
    (hphase : params.parentHashPhase ≤ state.height)
    {bridgeFirstName : Digest} {spend : Spend} (hspend : spend ∈ tx.spends)
    (hbridge : spend.input.lockRoot = bridgeFirstName)
    {seed : Seed} (hseed : seed ∈ spend.seeds) :
    seed.parentHash ∈ bridgeParentHashes bridgeFirstName tx := by
  cases hseeds : spend.seeds with
  | nil => simp [hseeds] at hseed
  | cons first rest =>
      have hfirst : first ∈ spend.seeds := by simp [hseeds]
      obtain ⟨note, hnote, hparent⟩ :=
        BridgeCredit.process_ok_seed_parent params state next tx hprocess hphase hspend hseed
      obtain ⟨firstNote, hfirstNote, hfirstParent⟩ :=
        BridgeCredit.process_ok_seed_parent params state next tx hprocess hphase hspend hfirst
      have hsame : note = firstNote := Option.some.inj (hnote.symm.trans hfirstNote)
      have heq : seed.parentHash = first.parentHash := by
        rw [hparent, hsame]
        exact hfirstParent.symm
      apply List.mem_filterMap.mpr
      exact ⟨spend, hspend, by simp [hbridge, hseeds, heq]⟩

/-- At the bound-parent phase, every seed of an accepted signable proposal is represented by
    the first seed of its bridge input spend. This discharges the new extractor's source test for
    the signed proposal itself. -/
theorem SignableWithdrawal.signedSeedHasBridgeParent {intent : SigningIntent} {tx : RawTx}
    (hrule : SignableWithdrawal intent tx) (params : Parameters) (state next : State)
    (hprocess : process params state tx = .ok next)
    (hphase : params.parentHashPhase ≤ state.height)
    {seed : Seed} (hseed : seed ∈ tx.allSeeds) :
    seed.parentHash ∈ bridgeParentHashes intent.bridgeFirstName tx := by
  obtain ⟨spend, hspend, hseedSpend⟩ := List.mem_flatMap.mp
    (by simpa [RawTx.allSeeds] using hseed)
  exact process_ok_bridgeSeedHasParent params state next tx hprocess hphase hspend
    (hrule.bridgeInputs spend hspend) hseedSpend

/-- A signed proposal accepted after parent-hash activation pays its exact net amount, records
    that same settlement under source-scoped extraction, and has no deposit output. -/
theorem SignableWithdrawal.signedProposalSourceScopedRecorded {intent : SigningIntent}
    {tx : RawTx} (hrule : SignableWithdrawal intent tx)
    (params : Parameters) (state next : State)
    (hprocess : process params state tx = .ok next)
    (hphase : params.parentHashPhase ≤ state.height) :
    ∃ settlement,
      settlement ∈ sourceScopedSettlements intent.bridgeFirstName tx
        (buildOutputs params state.height tx) ∧
      settlement.dest = intent.recipientRoot ∧
      settlement.amount = intent.terms.net ∧
      (∃ output ∈ buildOutputs params state.height tx,
        output.note.name = settlement.name ∧
        next.ledger.lookup output.note.name = some output.note) ∧
      isDepositTx (buildOutputs params state.height tx) = false := by
  obtain ⟨spend, hspend⟩ := List.exists_mem_of_ne_nil _ hrule.nonempty
  obtain ⟨seed, hseed, hroot⟩ := hrule.eachSpendPaysRecipient spend hspend
  obtain ⟨output, houtput, houtRoot, -, -, -, hledger⟩ :=
    process_ok_seed_delivered params state next tx hprocess hspend hseed
  have hrecipient : output.rawLockRoot = intent.recipientRoot := houtRoot.trans hroot
  obtain ⟨hdata, hamount⟩ := hrule.recipientOutputExact params state.height houtput hrecipient
  have hgrouped := (buildOutputs_partitioned params state.height tx).1 output houtput
  have hparents : output.seeds ≠ [] ∧
      ∀ seed ∈ output.seeds,
        seed.parentHash ∈ bridgeParentHashes intent.bridgeFirstName tx := by
    refine ⟨hgrouped.1, ?_⟩
    intro other hother
    have hall : other ∈ tx.allSeeds := by
      rw [buildOutputs_output_seeds_eq_filter params state.height tx output houtput] at hother
      exact (List.mem_filter.mp hother).1
    exact hrule.signedSeedHasBridgeParent params state next hprocess hphase hall
  let settlement : Settlement :=
    { name := output.note.name, counterpart := intent.expectedInfo.beid,
      batchEnd := intent.expectedInfo.batchEnd, asOf := intent.expectedInfo.baseHash,
      dest := intent.expectedInfo.lockRoot, amount := output.note.assets }
  have hentry : WalletPin.entry? output.note.noteData withdrawKey =
      some intent.withdrawalValue := by
    simp [hdata, SigningIntent.recipientData, WalletPin.entry?]
  have hextract : extract? [output] = some settlement := by
    simp [extract?, carriesWithdrawal, hentry, hrule.withdrawalParses,
      settlement, hamount, hrule.netPositive]
  refine ⟨settlement, sourceScopedSettlements_of_output houtput hparents hextract,
    hrule.infoRoot, hamount, ⟨output, houtput, rfl, hledger⟩,
    hrule.noDepositOutput params state.height⟩

/-! ## Provenance across accepted reassembly -/

/-- Only notes actually looked up by these two transactions participate. The states may differ;
    collision freedom within each transaction separately would not cover cross-state pairs. -/
def ReassemblyNoteHashCollisionFree (params : Parameters)
    (signedState : State) (signed : RawTx) (variantState : State) (variant : RawTx) : Prop :=
  ∀ first ∈ BridgeCredit.spentNotes signedState signed ++ BridgeCredit.spentNotes variantState variant,
    ∀ second ∈ BridgeCredit.spentNotes signedState signed ++ BridgeCredit.spentNotes variantState variant,
      params.noteHash first = params.noteHash second → first = second

/-- A collision between two distinct notes in the finite reassembly scope. -/
def ReassemblyNoteHashCollision (params : Parameters)
    (signedState : State) (signed : RawTx) (variantState : State) (variant : RawTx) : Prop :=
  ∃ first ∈ BridgeCredit.spentNotes signedState signed ++ BridgeCredit.spentNotes variantState variant,
    ∃ second ∈ BridgeCredit.spentNotes signedState signed ++ BridgeCredit.spentNotes variantState variant,
      params.noteHash first = params.noteHash second ∧ first ≠ second

theorem reassemblyNoteHashCollision_iff_not_collisionFree (params : Parameters)
    (signedState : State) (signed : RawTx) (variantState : State) (variant : RawTx) :
    ReassemblyNoteHashCollision params signedState signed variantState variant ↔
      ¬ ReassemblyNoteHashCollisionFree params signedState signed variantState variant := by
  classical
  simp only [ReassemblyNoteHashCollision, ReassemblyNoteHashCollisionFree, not_forall, exists_prop]

theorem ReassemblyNoteHashCollisionFree.signed
    {params : Parameters} {signedState variantState : State} {signed variant : RawTx}
    (h : ReassemblyNoteHashCollisionFree params signedState signed variantState variant) :
    BridgeCredit.NoteHashCollisionFree params signedState signed := by
  intro first hf second hs heq
  exact h first (List.mem_append_left _ hf) second (List.mem_append_left _ hs) heq

theorem ReassemblyNoteHashCollisionFree.variant
    {params : Parameters} {signedState variantState : State} {signed variant : RawTx}
    (h : ReassemblyNoteHashCollisionFree params signedState signed variantState variant) :
    BridgeCredit.NoteHashCollisionFree params variantState variant := by
  intro first hf second hs heq
  exact h first (List.mem_append_right _ hf) second (List.mem_append_right _ hs) heq

/-- Equal bound parents identify the same input name across the two acceptance states.
    This does not assert that the complete spends, or the states, are equal. -/
theorem ReassemblyNoteHashCollisionFree.sameInput
    {params : Parameters} {signedState signedNext variantState variantNext : State}
    {signed variant : RawTx}
    (h : ReassemblyNoteHashCollisionFree params signedState signed variantState variant)
    (hsigned : process params signedState signed = .ok signedNext)
    (hvariant : process params variantState variant = .ok variantNext)
    (hphaseSigned : params.parentHashPhase ≤ signedState.height)
    (hphaseVariant : params.parentHashPhase ≤ variantState.height)
    {first second : Spend} (hfirst : first ∈ signed.spends) (hsecond : second ∈ variant.spends)
    {seed other : Seed} (hseed : seed ∈ first.seeds) (hother : other ∈ second.seeds)
    (hparent : seed.parentHash = other.parentHash) : first.input = second.input := by
  obtain ⟨note, hlookup, hn⟩ := BridgeCredit.process_ok_seed_parent params signedState signedNext
    signed hsigned hphaseSigned hfirst hseed
  obtain ⟨otherNote, hotherLookup, ho⟩ := BridgeCredit.process_ok_seed_parent params variantState
    variantNext variant hvariant hphaseVariant hsecond hother
  have heq : note = otherNote := h note
    (List.mem_append_left _ (List.mem_filterMap.mpr ⟨first, hfirst, hlookup⟩)) otherNote
    (List.mem_append_right _ (List.mem_filterMap.mpr ⟨second, hsecond, hotherLookup⟩))
    (hn.symm.trans (hparent.trans ho))
  rw [← BridgeCredit.Ledger.lookup_name hlookup,
    ← BridgeCredit.Ledger.lookup_name hotherLookup, heq]

/-- Canonical parent witnesses, bound in both states, establish bridge provenance for every
    variant contribution at the pinned root. No seed multiplicity premise is needed. -/
theorem SignableWithdrawal.canonicalSeedHasBridgeParent
    {params : Parameters} {intent : SigningIntent} {signed variant : RawTx}
    (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process params signedState signed = .ok signedNext)
    (hvariant : process params variantState variant = .ok variantNext)
    (hphaseSigned : params.parentHashPhase ≤ signedState.height)
    (hphaseVariant : params.parentHashPhase ≤ variantState.height)
    (hnotes : ReassemblyNoteHashCollisionFree params signedState signed variantState variant)
    {root : Digest} (hequal : CanonicalRootSeedsEqual signed variant root)
    {seed : Seed} (hseed : seed ∈ variant.allSeeds) (hroot : seed.lockRoot = root) :
    seed.parentHash ∈ bridgeParentHashes intent.bridgeFirstName variant := by
  obtain ⟨original, horiginal, -, hparent⟩ := hequal.seedParentWitness hseed hroot
  obtain ⟨first, hfirst, hfirstSeed⟩ := List.mem_flatMap.mp
    (by simpa [RawTx.allSeeds] using horiginal)
  obtain ⟨second, hsecond, hsecondSeed⟩ := List.mem_flatMap.mp
    (by simpa [RawTx.allSeeds] using hseed)
  have hinput := hnotes.sameInput hsigned hvariant hphaseSigned hphaseVariant
    hfirst hsecond hfirstSeed hsecondSeed hparent
  have hbridge : second.input.lockRoot = intent.bridgeFirstName := by
    rw [← hinput]
    exact hrule.bridgeInputs first hfirst
  exact process_ok_bridgeSeedHasParent params variantState variantNext variant hvariant
    hphaseVariant hsecond hbridge hsecondSeed

/-- A retained pinned signed seed discharges the source-scoped extractor's entire parent
    guard at that root, including nonemptiness. Unrelated outputs need no restriction. -/
theorem SignableWithdrawal.sharedSeedBridgeParents
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphaseSigned : params.parentHashPhase ≤ signedState.height)
    (hphaseVariant : params.parentHashPhase ≤ variantState.height)
    (hnotes : ReassemblyNoteHashCollisionFree params signedState signed variantState variant)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    {seed : Seed} (hseed : seed ∈ spend.seeds)
    (hcf : Tip5Tx.RootCollisionFree signed variant seed.lockRoot)
    {output : Output}
    (houtput : output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant)
    (hroot : output.rawLockRoot = seed.lockRoot) :
    output.seeds ≠ [] ∧ ∀ other ∈ output.seeds,
      other.parentHash ∈ bridgeParentHashes intent.bridgeFirstName variant := by
  have hequal := hrule.sharedSeedFixesRoot params hconfig hsigned hvariant
    hsignedSpend hvariantSpend hseed hcf
  refine ⟨((buildOutputs_partitioned _ _ _).1 output houtput).1, ?_⟩
  intro other hother
  rw [buildOutputs_output_seeds_eq_filter _ _ _ output houtput] at hother
  obtain ⟨hall, hr⟩ := List.mem_filter.mp hother
  exact hrule.canonicalSeedHasBridgeParent hsigned hvariant hphaseSigned hphaseVariant
    hnotes hequal hall (by simpa [hroot] using hr)

/-! ## Payment and recognition of the same output -/

/-- A recipient ledger output and its matching source-scoped extraction, including all decoded
    withdrawal fields and the payment lower bound. This does not claim block-level processing or
    the strict upper amount bound checked by `checkSettlement`. -/
def SourceScopedRecipientPaid (intent : SigningIntent) (params : Parameters)
    (state next : State) (tx : RawTx) : Prop :=
  ∃ output ∈ buildOutputs params state.height tx,
    output.rawLockRoot = intent.recipientRoot ∧ output.note.noteData = intent.recipientData ∧
      next.ledger.lookup output.note.name = some output.note ∧
      ∃ settlement ∈ sourceScopedSettlements intent.bridgeFirstName tx
          (buildOutputs params state.height tx),
        settlement.name = output.note.name ∧ settlement.amount = output.note.assets ∧
          settlement.counterpart = intent.expectedInfo.beid ∧
          settlement.batchEnd = intent.expectedInfo.batchEnd ∧
          settlement.asOf = intent.expectedInfo.baseHash ∧ settlement.dest = intent.recipientRoot ∧
          intent.terms.net ≤ settlement.amount

/-- Any retained signed spend guarantees that the source-scoped extractor records the recipient
    payment already proved in the ledger. Both states must bind parents; collisions are excluded
    only among the two source transcripts and the two transactions' looked-up input notes.
    Foreign inputs, deposits, and other withdrawals elsewhere need no exclusion premise. -/
theorem SignableWithdrawal.sharedSpendSourceScopedRecorded
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphaseSigned : params.parentHashPhase ≤ signedState.height)
    (hphaseVariant : params.parentHashPhase ≤ variantState.height)
    (hnotes : ReassemblyNoteHashCollisionFree params signedState signed variantState variant)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot) :
    SourceScopedRecipientPaid intent (Tip5Tx.withConcreteSourceHashes params)
      variantState variantNext variant := by
  obtain ⟨output, ho, hr, ha, hd, hl⟩ := hrule.sharedSpendPaysAtLeastNetWithMetadata params hconfig
    hsigned hvariant hphaseSigned hnotes.signed hsignedSpend hvariantSpend hcf
  obtain ⟨seed, hs, hroot, -, -⟩ := hrule.recipientSeedInSpend hsignedSpend
  have hc : Tip5Tx.RootCollisionFree signed variant seed.lockRoot := hroot.symm ▸ hcf
  have hp := hrule.sharedSeedBridgeParents params hconfig hsigned hvariant hphaseSigned
    hphaseVariant hnotes hsignedSpend hvariantSpend hs hc ho (hr.trans hroot.symm)
  let settlement : Settlement :=
    { name := output.note.name, counterpart := intent.expectedInfo.beid,
      batchEnd := intent.expectedInfo.batchEnd, asOf := intent.expectedInfo.baseHash,
      dest := intent.expectedInfo.lockRoot, amount := output.note.assets }
  have hentry : WalletPin.entry? output.note.noteData withdrawKey =
      some intent.withdrawalValue := by simp [hd, SigningIntent.recipientData, WalletPin.entry?]
  have hpositive : 0 < output.note.assets := lt_of_lt_of_le hrule.netPositive ha
  have hextract : extract? [output] = some settlement := by
    simp [extract?, carriesWithdrawal, hentry, hrule.withdrawalParses, settlement, hpositive]
  exact ⟨output, ho, hr, hd, hl, settlement,
    sourceScopedSettlements_of_output ho hp hextract, rfl, rfl, rfl, rfl, rfl, hrule.infoRoot, ha⟩

/-- The same payment/recognition guarantee, or a concrete collision within one of its finite
    hash scopes. Parent activation, acceptance, and the proposed signing rule remain explicit. -/
theorem SignableWithdrawal.sharedSpendSourceScopedRecorded_or_collision
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphaseSigned : params.parentHashPhase ≤ signedState.height)
    (hphaseVariant : params.parentHashPhase ≤ variantState.height)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends) :
    SourceScopedRecipientPaid intent (Tip5Tx.withConcreteSourceHashes params)
        variantState variantNext variant ∨
      Tip5Tx.RootCollision signed variant intent.recipientRoot ∨
        ReassemblyNoteHashCollision params signedState signed variantState variant := by
  classical
  by_cases hc : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot
  · by_cases hn : ReassemblyNoteHashCollisionFree params signedState signed variantState variant
    · exact Or.inl (hrule.sharedSpendSourceScopedRecorded params hconfig hsigned hvariant
        hphaseSigned hphaseVariant hn hsignedSpend hvariantSpend hc)
    · exact Or.inr (Or.inr ((reassemblyNoteHashCollision_iff_not_collisionFree
        params signedState signed variantState variant).mpr hn))
  · exact Or.inr (Or.inl ((Tip5Tx.rootCollision_iff_not_rootCollisionFree
      signed variant intent.recipientRoot).mpr hc))

/-- Variant normalized uniqueness strengthens the recorded payment to the exact net and makes
    its destination/amount check pass. This still does not model block-level stop policy. -/
theorem SignableWithdrawal.sourceScopedRecipientPaid_exact
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphaseSigned : params.parentHashPhase ≤ signedState.height)
    (hnotes : BridgeCredit.NoteHashCollisionFree params signedState signed)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot)
    (hnodup : CanonicalRootNodup variant intent.recipientRoot)
    (hpaid : SourceScopedRecipientPaid intent (Tip5Tx.withConcreteSourceHashes params)
      variantState variantNext variant) :
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧ output.note.noteData = intent.recipientData ∧
        variantNext.ledger.lookup output.note.name = some output.note ∧
        ∃ settlement ∈ sourceScopedSettlements intent.bridgeFirstName variant
            (buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant),
          settlement.name = output.note.name ∧ settlement.amount = output.note.assets ∧
            settlement.counterpart = intent.expectedInfo.beid ∧
            settlement.batchEnd = intent.expectedInfo.batchEnd ∧
            settlement.asOf = intent.expectedInfo.baseHash ∧ settlement.dest = intent.recipientRoot ∧
            settlement.amount = intent.terms.net ∧
            checkSettlement
              { beid := intent.expectedInfo.beid, dest := intent.recipientRoot,
                amountBurned := intent.terms.burned } settlement = true := by
  obtain ⟨output, ho, hr, hd, hl, settlement, hm, hn, ha, hc, hb, hasof, hdest, -⟩ := hpaid
  have hsignedNodup := hrule.canonicalRootNodup (Tip5Tx.withConcreteSourceHashes params)
    signedState signedNext hsigned hphaseSigned hnotes intent.recipientRoot
  have hequal := hrule.sharedSpendFixesRecipient params hconfig hsigned hvariant
    hsignedSpend hvariantSpend hcf
  have hsum := hequal.amountEqual hsignedNodup hnodup
  have hamount := (buildOutputs_per_root_aggregates (Tip5Tx.withConcreteSourceHashes params)
    variantState.height variant output ho).1
  have hexact : settlement.amount = intent.terms.net := by
    rw [ha, hamount, hr, ← hsum]
    exact hrule.recipientNetExact
  exact ⟨output, ho, hr, hd, hl, settlement, hm, hn, ha, hc, hb, hasof, hdest,
    hexact, hrule.checkExpectedSettlement settlement hdest hexact⟩

/-- Exact ledger payment and source-scoped recognition from the explicit pin-coherence boundary,
    with no separate normalized no-repeat premise. This does not derive coherence from decoding
    or consensus, and still does not assert block-level processing. -/
theorem SignableWithdrawal.sharedSpendSourceScopedExact_of_pinCoherent
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphaseSigned : params.parentHashPhase ≤ signedState.height)
    (hphaseVariant : params.parentHashPhase ≤ variantState.height)
    (hnotes : ReassemblyNoteHashCollisionFree params signedState signed variantState variant)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot)
    (hpins : RootPinCoherent variant intent.recipientRoot) :
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧ output.note.noteData = intent.recipientData ∧
        variantNext.ledger.lookup output.note.name = some output.note ∧
        ∃ settlement ∈ sourceScopedSettlements intent.bridgeFirstName variant
            (buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant),
          settlement.name = output.note.name ∧ settlement.amount = output.note.assets ∧
            settlement.counterpart = intent.expectedInfo.beid ∧
            settlement.batchEnd = intent.expectedInfo.batchEnd ∧
            settlement.asOf = intent.expectedInfo.baseHash ∧ settlement.dest = intent.recipientRoot ∧
            settlement.amount = intent.terms.net ∧
            checkSettlement
              { beid := intent.expectedInfo.beid, dest := intent.recipientRoot,
                amountBurned := intent.terms.burned } settlement = true := by
  have hnodup := (hrule.sharedSpendCanonicalNodup_iff_pinCoherent params hconfig hsigned hvariant
    hphaseVariant hnotes.variant hsignedSpend hvariantSpend hcf).mpr hpins
  have hpaid := hrule.sharedSpendSourceScopedRecorded params hconfig hsigned hvariant
    hphaseSigned hphaseVariant hnotes hsignedSpend hvariantSpend hcf
  exact hrule.sourceScopedRecipientPaid_exact params hconfig hsigned hvariant hphaseSigned
    hnotes.signed hsignedSpend hvariantSpend hcf hnodup hpaid

end BridgeWithdrawal
end NockchainTx
