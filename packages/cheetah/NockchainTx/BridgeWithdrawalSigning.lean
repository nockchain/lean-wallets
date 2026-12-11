/-
# Withdrawal signing rule

This is the signer-side rule for the source-pinned withdrawal design, not a transcription of the
historically pinned release validator. It is parameterized by the node's independently computed
fee terms and by the exact noun representing its configured bridge lock. External source comparison
and remaining correspondence obligations lie outside this standalone verification snapshot.
(See `BridgeWithdrawalRecognition` for the paired source-scoped recognition model.)
-/
-- Modified from the original: ported from Lean/Mathlib v4.31 to v4.35 (proof scripts only).

import NockchainTx.BridgeWithdrawal

namespace NockchainTx
namespace BridgeWithdrawal

open V1

/-- Values recomputed by each signer from its own withdrawal record and fee policy.  The bridge
    fee and miner fee are explicit inputs because this module does not transcribe the Rust fee
    calculation. -/
structure SigningTerms where
  burned : Nat
  bridgeFee : Nat
  minerFee : Nat
deriving Repr, DecidableEq

def SigningTerms.net (terms : SigningTerms) : Nat :=
  terms.burned - terms.bridgeFee - terms.minerFee

/-- Exact metadata and payment target which the signer expects.  `refundLockNoun` must be the
    encoded configured bridge lock; checking that encoding against the release branch is a
    source-correspondence obligation. -/
structure SigningIntent where
  bridgeRoot : Digest
  bridgeFirstName : Digest
  recipientRoot : Digest
  withdrawalValue : Nock.Noun
  expectedInfo : WithdrawInfo
  refundLockNoun : Nock.Noun
  terms : SigningTerms
deriving Repr, DecidableEq

def SigningIntent.recipientData (intent : SigningIntent) : NoteData :=
  [{ key := withdrawKey, value := intent.withdrawalValue }]

def SigningIntent.refundData (intent : SigningIntent) : NoteData :=
  [{ key := lockKey, value := intent.refundLockNoun }]

/-- A source pin computed from every seed paying this root in the proposed transaction. -/
def HasConcretePin (tx : RawTx) (seed : Seed) : Prop :=
  ∃ digest,
    Tip5Tx.seedSetDigest?
      ((tx.allSeeds.filter fun other => other.lockRoot == seed.lockRoot).map Seed.normalized) =
        some digest ∧
      seed.outputSource = some { hash := digest, isCoinbase := false }

/-- The signer-side rule. It requires exact note-data sets, a pin on every seed, and an
    independent fee/net calculation.  Every signed spend must carry a recipient seed: otherwise
    an arbitrary accepted transaction containing only a refund-only signed spend would not have a
    recipient pin, so the proposed "any signed spend" guarantee would be false. -/
structure SignableWithdrawal (intent : SigningIntent) (tx : RawTx) : Prop where
  nonempty : tx.spends ≠ []
  distinctRoots : intent.recipientRoot ≠ intent.bridgeRoot
  bridgeInputs : ∀ spend ∈ tx.spends, spend.input.lockRoot = intent.bridgeFirstName
  exactSeeds : ∀ seed ∈ tx.allSeeds,
    (seed.lockRoot = intent.recipientRoot ∧ seed.noteData = intent.recipientData) ∨
      (seed.lockRoot = intent.bridgeRoot ∧ seed.noteData = intent.refundData)
  eachSpendPaysRecipient : ∀ spend ∈ tx.spends,
    ∃ seed ∈ spend.seeds, seed.lockRoot = intent.recipientRoot
  withdrawalParses : withdrawInfo? intent.withdrawalValue = some intent.expectedInfo
  infoRoot : intent.expectedInfo.lockRoot = intent.recipientRoot
  pins : ∀ seed ∈ tx.allSeeds, HasConcretePin tx seed
  feeBound : intent.terms.bridgeFee + intent.terms.minerFee ≤ intent.terms.burned
  feesPositive : 0 < intent.terms.bridgeFee + intent.terms.minerFee
  minerFeeExact : tx.totalFees = intent.terms.minerFee
  recipientNetExact :
    ((tx.allSeeds.filter fun seed => seed.lockRoot == intent.recipientRoot).map (·.gift)).sum =
      intent.terms.net
  netPositive : 0 < intent.terms.net

/-- The expected net amount passes the bridge kernel's strict amount bound. -/
theorem SignableWithdrawal.netBelowBurned {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) : intent.terms.net < intent.terms.burned := by
  have hbound := h.feeBound
  have hpositive := h.feesPositive
  unfold SigningTerms.net
  omega

/-- A settlement with the expected destination and net amount passes the kernel's amount and
    destination check.  This is the per-settlement check, not block-level processing. -/
theorem SignableWithdrawal.checkExpectedSettlement {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) (settlement : Settlement)
    (hdest : settlement.dest = intent.recipientRoot)
    (hamount : settlement.amount = intent.terms.net) :
    checkSettlement
      { beid := intent.expectedInfo.beid, dest := intent.recipientRoot,
        amountBurned := intent.terms.burned } settlement = true := by
  apply (checkSettlement_iff _ _).2
  exact ⟨hdest, hamount ▸ h.netPositive, hamount ▸ h.netBelowBurned⟩

/-- The exact metadata rule rules out `%bridge` entries on the signed seeds. -/
theorem SignableWithdrawal.noBridgeSeed {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) {seed : Seed} (hseed : seed ∈ tx.allSeeds) :
    WalletPin.entry? seed.noteData WalletPin.bridgeKey = none := by
  have hw : (WalletPin.bridgeKey == withdrawKey) = false := by decide +kernel
  have hl : (WalletPin.bridgeKey == lockKey) = false := by decide +kernel
  rcases h.exactSeeds seed hseed with ⟨-, hdata⟩ | ⟨-, hdata⟩
  · simp only [hdata, SigningIntent.recipientData, WalletPin.entry?, List.find?_cons, hw]
    rfl
  · simp only [hdata, SigningIntent.refundData, WalletPin.entry?, List.find?_cons, hl]
    rfl

/-- If no input seed carries `%bridge`, merging outputs cannot create that key. -/
theorem noDepositOutput_of_noBridgeSeed (params : Parameters) (height : PageNumber) (tx : RawTx)
    (hseeds : ∀ seed ∈ tx.allSeeds,
      WalletPin.entry? seed.noteData WalletPin.bridgeKey = none) :
    isDepositTx (buildOutputs params height tx) = false := by
  cases hdeposit : isDepositTx (buildOutputs params height tx) with
  | false => rfl
  | true =>
      unfold isDepositTx at hdeposit
      obtain ⟨output, houtput, hkey⟩ := List.any_eq_true.mp hdeposit
      have hkey' : BridgeCredit.HasKey output.note.noteData WalletPin.bridgeKey :=
        (BridgeCredit.entry?_isSome_iff _ _).mp hkey
      obtain ⟨entry, hentry, hentryKey⟩ := hkey'
      rw [(buildOutputs_aggregates params height tx output houtput).2] at hentry
      obtain ⟨seed, hseedOutput, hseedEntry⟩ := mem_aggregate hentry
      rw [buildOutputs_output_seeds_eq_filter params height tx output houtput] at hseedOutput
      have hseed : seed ∈ tx.allSeeds := (List.mem_filter.mp hseedOutput).1
      have hseedKey : BridgeCredit.HasKey seed.noteData WalletPin.bridgeKey :=
        ⟨entry, hseedEntry, hentryKey⟩
      have hsome := (BridgeCredit.entry?_isSome_iff _ _).mpr hseedKey
      rw [hseeds seed hseed] at hsome
      cases hsome

/-- The exact signer metadata makes deposit-first dispatch inapplicable to the signed proposal. -/
theorem SignableWithdrawal.noDepositOutput {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) (params : Parameters) (height : PageNumber) :
    isDepositTx (buildOutputs params height tx) = false :=
  noDepositOutput_of_noBridgeSeed params height tx (fun _ hseed => h.noBridgeSeed hseed)

private theorem foldl_merge_singleton (entry : NoteDataEntry) :
    ∀ seeds : List Seed, (∀ seed ∈ seeds, seed.noteData = [entry]) →
      seeds.foldl (fun data next => NoteData.merge data next.noteData) [entry] = [entry]
  | [], _ => rfl
  | seed :: rest, hdata => by
      have hhead := hdata seed (List.mem_cons_self ..)
      have hrest : ∀ other ∈ rest, other.noteData = [entry] :=
        fun other hother => hdata other (List.mem_cons_of_mem _ hother)
      simp only [List.foldl_cons, hhead]
      have hmerge : NoteData.merge [entry] [entry] = [entry] := by
        simp [NoteData.merge, NoteData.put]
      rw [hmerge]
      exact foldl_merge_singleton entry rest hrest

private theorem aggregate_singleton {seeds : List Seed} {entry : NoteDataEntry}
    (hne : seeds ≠ []) (hdata : ∀ seed ∈ seeds, seed.noteData = [entry]) :
    aggregateSeedNoteData seeds = [entry] := by
  cases seeds with
  | nil => contradiction
  | cons head rest =>
      have hhead := hdata head (List.mem_cons_self ..)
      have hrest : ∀ seed ∈ rest, seed.noteData = [entry] :=
        fun seed hseed => hdata seed (List.mem_cons_of_mem _ hseed)
      simp only [aggregateSeedNoteData, hhead]
      exact foldl_merge_singleton entry rest hrest

/-- Every output at the recipient root of a signable proposal has exactly the expected metadata
    and net amount.  The source-shaped output fold does not depend on the order of identical
    metadata entries. -/
theorem SignableWithdrawal.recipientOutputExact {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) (params : Parameters) (height : PageNumber)
    {output : Output} (houtput : output ∈ buildOutputs params height tx)
    (hroot : output.rawLockRoot = intent.recipientRoot) :
    output.note.noteData = intent.recipientData ∧ output.note.assets = intent.terms.net := by
  have hgrouped := (buildOutputs_partitioned params height tx).1 output houtput
  have hdata : ∀ seed ∈ output.seeds, seed.noteData = intent.recipientData := by
    intro seed hseed
    have hseedRoot := hgrouped.2 seed hseed
    have hall : seed ∈ tx.allSeeds := by
      rw [buildOutputs_output_seeds_eq_filter params height tx output houtput] at hseed
      exact (List.mem_filter.mp hseed).1
    rcases h.exactSeeds seed hall with ⟨-, hsame⟩ | ⟨hrefund, -⟩
    · exact hsame
    · exact False.elim (h.distinctRoots (hroot.symm.trans (hseedRoot.symm.trans hrefund)))
  have hagg := buildOutputs_aggregates params height tx output houtput
  constructor
  · rw [hagg.2]
    exact aggregate_singleton hgrouped.1 (by simpa [SigningIntent.recipientData] using hdata)
  · rw [hagg.1, buildOutputs_output_seeds_eq_filter params height tx output houtput, hroot]
    exact h.recipientNetExact

/-- Under exact seed metadata, the only output carrying `%bridge-w` is the recipient-root
    output. -/
theorem SignableWithdrawal.withdrawalOutputRoot {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) (params : Parameters) (height : PageNumber)
    {output : Output} (houtput : output ∈ buildOutputs params height tx)
    (hcarries : carriesWithdrawal output = true) :
    output.rawLockRoot = intent.recipientRoot := by
  unfold carriesWithdrawal at hcarries
  cases hentry : WalletPin.entry? output.note.noteData withdrawKey with
  | none => simp [hentry] at hcarries
  | some value =>
      obtain ⟨entry, hentryMem, hkey, -⟩ := mem_of_entry? hentry
      rw [(buildOutputs_aggregates params height tx output houtput).2] at hentryMem
      obtain ⟨seed, hseedOutput, hseedEntry⟩ := mem_aggregate hentryMem
      have hgrouped := (buildOutputs_partitioned params height tx).1 output houtput
      have hseedRoot := hgrouped.2 seed hseedOutput
      have hall : seed ∈ tx.allSeeds := by
        rw [buildOutputs_output_seeds_eq_filter params height tx output houtput] at hseedOutput
        exact (List.mem_filter.mp hseedOutput).1
      rcases h.exactSeeds seed hall with ⟨hroot, -⟩ | ⟨-, hdata⟩
      · exact hseedRoot.symm.trans hroot
      · rw [hdata] at hseedEntry
        simp only [SigningIntent.refundData, List.mem_singleton] at hseedEntry
        subst entry
        simp [lockKey, withdrawKey] at hkey

/-- Exact `%bridge-w` metadata makes the destination named in every signed seed equal to that
    seed's own lock root, discharging the signer hypothesis of `process_ok_settlement`. -/
theorem SignableWithdrawal.namesOwnRoot {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) {seed : Seed} (hseed : seed ∈ tx.allSeeds) :
    NamesOwnRoot seed := by
  intro entry hentry hkey info hinfo
  rcases h.exactSeeds seed hseed with ⟨hroot, hdata⟩ | ⟨-, hdata⟩
  · rw [hdata] at hentry
    simp only [SigningIntent.recipientData, List.mem_singleton] at hentry
    subst entry
    have hsame : info = intent.expectedInfo := by
      rw [h.withdrawalParses] at hinfo
      exact Option.some.inj hinfo.symm
    rw [hsame, h.infoRoot]
    exact hroot.symm
  · rw [hdata] at hentry
    simp only [SigningIntent.refundData, List.mem_singleton] at hentry
    subst entry
    simp [lockKey, withdrawKey] at hkey

/-- An accepted signable proposal itself has exactly one recipient-root output, with the
    expected amount and metadata. The historical kernel extracts a settlement from it and cannot
    classify it as a deposit.  This says nothing yet about transactions assembled from a proper
    subset of its signed spends. -/
theorem SignableWithdrawal.signedProposalSettles {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) (params : Parameters) (state next : State)
    (hprocess : process params state tx = .ok next) :
    ∃ settlement,
      settlementOf? intent.bridgeFirstName tx (buildOutputs params state.height tx) =
        some settlement ∧
      settlement.dest = intent.recipientRoot ∧ settlement.amount = intent.terms.net := by
  obtain ⟨spend, hspend⟩ := List.exists_mem_of_ne_nil _ h.nonempty
  obtain ⟨seed, hseed, hroot⟩ := h.eachSpendPaysRecipient spend hspend
  obtain ⟨output, houtput, houtRoot, -, -, -, -⟩ :=
    process_ok_seed_delivered params state next tx hprocess hspend hseed
  have hrecipient : output.rawLockRoot = intent.recipientRoot := houtRoot.trans hroot
  obtain ⟨hdata, hamount⟩ := h.recipientOutputExact params state.height houtput hrecipient
  have hcarries : carriesWithdrawal output = true := by
    simp [carriesWithdrawal, hdata, SigningIntent.recipientData, WalletPin.entry?]
  have hall : tx.spends.all (fun spend => spend.input.lockRoot == intent.bridgeFirstName) =
      true := by
    apply List.all_eq_true.mpr
    intro spend hmem
    simpa using h.bridgeInputs spend hmem
  have hany : (buildOutputs params state.height tx).any carriesWithdrawal = true :=
    List.any_eq_true.mpr ⟨output, houtput, hcarries⟩
  have hwithdrawal :
      isWithdrawalTx intent.bridgeFirstName tx (buildOutputs params state.height tx) = true := by
    simp [isWithdrawalTx, hall, hany]
  have hfindSome :
      ((buildOutputs params state.height tx).find? carriesWithdrawal).isSome = true :=
    List.find?_isSome.2 ⟨output, houtput, hcarries⟩
  cases hfind : (buildOutputs params state.height tx).find? carriesWithdrawal with
  | none => simp [hfind] at hfindSome
  | some found =>
      have hfoundMem := List.mem_of_find?_eq_some hfind
      have hfoundCarries := List.find?_some hfind
      have hfoundRoot := h.withdrawalOutputRoot params state.height hfoundMem hfoundCarries
      obtain ⟨hfoundData, hfoundAmount⟩ :=
        h.recipientOutputExact params state.height hfoundMem hfoundRoot
      have hentry : WalletPin.entry? found.note.noteData withdrawKey =
          some intent.withdrawalValue := by
        simp [hfoundData, SigningIntent.recipientData, WalletPin.entry?]
      refine ⟨{ name := found.note.name, counterpart := intent.expectedInfo.beid,
                batchEnd := intent.expectedInfo.batchEnd,
                asOf := intent.expectedInfo.baseHash, dest := intent.expectedInfo.lockRoot,
                amount := found.note.assets }, ?_, h.infoRoot, hfoundAmount⟩
      simp [settlementOf?, h.noDepositOutput params state.height, hwithdrawal, extract?,
        hfind, hentry, h.withdrawalParses, hfoundAmount, h.netPositive]

/-- The settlement extracted from the signed proposal corresponds to a real ledger output. -/
theorem SignableWithdrawal.signedProposalPaidAndRecorded {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) (params : Parameters) (state next : State)
    (hprocess : process params state tx = .ok next) :
    ∃ settlement,
      settlementOf? intent.bridgeFirstName tx (buildOutputs params state.height tx) =
        some settlement ∧
      settlement.dest = intent.recipientRoot ∧ settlement.amount = intent.terms.net ∧
      ∃ output ∈ buildOutputs params state.height tx,
        output.rawLockRoot = intent.recipientRoot ∧
          next.ledger.lookup output.note.name = some output.note := by
  obtain ⟨settlement, hsettled, hdest, hamount⟩ :=
    h.signedProposalSettles params state next hprocess
  have hnames : ∀ seed ∈ tx.allSeeds, NamesOwnRoot seed :=
    fun _ hseed => h.namesOwnRoot hseed
  obtain ⟨-, output, houtput, hroot, -, -, hledger⟩ :=
    process_ok_settlement params state next tx hprocess intent.bridgeFirstName hsettled hnames
  exact ⟨settlement, hsettled, hdest, hamount, output, houtput, hroot.trans hdest, hledger⟩

/-- Every signed seed has an actual, non-coinbase output-source pin. -/
theorem SignableWithdrawal.seedPinned {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) {seed : Seed} (hseed : seed ∈ tx.allSeeds) :
    ∃ source, seed.outputSource = some source := by
  obtain ⟨digest, -, hpin⟩ := h.pins seed hseed
  exact ⟨{ hash := digest, isCoinbase := false }, hpin⟩

/-- Each signed spend anchors the recipient root.  This is the extra condition needed to make a
    claim about a transaction containing *any* one signed spend. -/
theorem SignableWithdrawal.recipientSeedInSpend {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) {spend : Spend} (hspend : spend ∈ tx.spends) :
    ∃ seed ∈ spend.seeds, seed.lockRoot = intent.recipientRoot ∧
      seed.noteData = intent.recipientData ∧ ∃ source, seed.outputSource = some source := by
  obtain ⟨seed, hseed, hroot⟩ := h.eachSpendPaysRecipient spend hspend
  have hall : seed ∈ tx.allSeeds := RawTx.mem_allSeeds hspend hseed
  rcases h.exactSeeds seed hall with ⟨-, hdata⟩ | ⟨hrefund, -⟩
  · exact ⟨seed, hseed, hroot, hdata, h.seedPinned hall⟩
  · exact False.elim (h.distinctRoots (hroot.symm.trans hrefund))

/-- The precise seed-set conclusion supplied by the concrete pin proof.  The canonical lists
    retain input order, but their normalized membership is the same; Hoon source hashing uses a
    canonical set. -/
def CanonicalRootSeedsEqual (first second : RawTx) (root : Digest) : Prop :=
  ∃ firstCanonical secondCanonical,
    ((first.allSeeds.filter fun seed => seed.lockRoot == root).map Seed.normalized).mapM
      Tip5Tx.seedFromSemantic? = some firstCanonical ∧
    ((second.allSeeds.filter fun seed => seed.lockRoot == root).map Seed.normalized).mapM
      Tip5Tx.seedFromSemantic? = some secondCanonical ∧
    ∀ canonicalSeed : Canonical.V1.Seed,
      canonicalSeed ∈ firstCanonical.map Canonical.V1.Seed.normalized ↔
        canonicalSeed ∈ secondCanonical.map Canonical.V1.Seed.normalized

/-- No repeated canonical seed contribution at one root.  This is separate from successful
    source hashing, which deduplicates a seed set before hashing it. -/
def CanonicalRootNodup (tx : RawTx) (root : Digest) : Prop :=
  ∀ canonical,
    ((tx.allSeeds.filter fun seed => seed.lockRoot == root).map Seed.normalized).mapM
      Tip5Tx.seedFromSemantic? = some canonical →
      (canonical.map Canonical.V1.Seed.normalized).Nodup

/-- Activated parent binding separates the seed traces of different accepted spends, unless
    the transaction's looked-up input notes collide under the configured note hash. -/
theorem process_ok_allSeeds_nodup (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next)
    (hphase : params.parentHashPhase ≤ state.height)
    (hnotes : BridgeCredit.NoteHashCollisionFree params state tx) : tx.allSeeds.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro spend hspend
    have hb := (V1.process_ok_hashing_bounds params state next tx hprocess).1
    simp only [RawTx.based, Bool.and_eq_true] at hb
    have hs := List.all_eq_true.mp hb.2 spend hspend
    simp only [Spend.based, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact hs.1.1.1.1.1.2
  · have hspends := (BridgeCredit.process_ok_inputs_nodup params state next tx hprocess).of_map
      (fun spend : Spend => spend.input)
    apply hspends.pairwise_of_forall_ne
    intro first hfirst second hsecond hne
    apply List.disjoint_left.mpr
    intro seed hf hs
    exact hne (BridgeCredit.process_ok_same_parent params state next tx hprocess hphase hnotes
      hfirst hsecond hf hs rfl)

/-- The proposed signing rule gives one metadata value and one exact pin for each root. -/
theorem SignableWithdrawal.sameRootFields {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) {first second : Seed}
    (hfirst : first ∈ tx.allSeeds) (hsecond : second ∈ tx.allSeeds)
    (hroot : first.lockRoot = second.lockRoot) :
    first.noteData = second.noteData ∧ first.outputSource = second.outputSource := by
  constructor
  · rcases h.exactSeeds first hfirst with ⟨hr, hd⟩ | ⟨hr, hd⟩ <;>
      rcases h.exactSeeds second hsecond with ⟨hr', hd'⟩ | ⟨hr', hd'⟩
    · exact hd.trans hd'.symm
    · exact False.elim (h.distinctRoots (hr.symm.trans (hroot.trans hr')))
    · exact False.elim (h.distinctRoots (hr'.symm.trans (hroot.symm.trans hr)))
    · exact hd.trans hd'.symm
  · obtain ⟨firstDigest, hf, hp⟩ := h.pins first hfirst
    obtain ⟨secondDigest, hs, hq⟩ := h.pins second hsecond
    rw [hroot, hs] at hf
    have hd := Option.some.inj hf
    rw [← hd] at hp
    exact hp.trans hq.symm

private theorem seedFromSemantic?_identityFields {seed : Seed} {canonical : Canonical.V1.Seed}
    (h : Tip5Tx.seedFromSemantic? seed = some canonical) :
    canonical.lockRoot = seed.lockRoot ∧ canonical.gift = seed.gift ∧
      canonical.parentHash = seed.parentHash := by
  unfold Tip5Tx.seedFromSemantic? at h
  cases hd : Tip5Tx.noteDataFromSemantic? seed.noteData with
  | none => simp [hd] at h
  | some data =>
      simp [hd] at h
      subst canonical
      exact ⟨rfl, rfl, rfl⟩

/-- Canonicalization and pin removal cannot identify two seeds of a signable proposal: its
    same-root metadata and pins are identical already, and conversion retains all other fields. -/
theorem SignableWithdrawal.eq_of_normalized_conversion {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) {first second : Seed}
    (hfirst : first ∈ tx.allSeeds) (hsecond : second ∈ tx.allSeeds)
    {firstCanonical secondCanonical : Canonical.V1.Seed}
    (hf : Tip5Tx.seedFromSemantic? first.normalized = some firstCanonical)
    (hs : Tip5Tx.seedFromSemantic? second.normalized = some secondCanonical)
    (heq : firstCanonical.normalized = secondCanonical.normalized) : first = second := by
  obtain ⟨hfr, hfg, hfp⟩ := seedFromSemantic?_identityFields hf
  obtain ⟨hsr, hsg, hsp⟩ := seedFromSemantic?_identityFields hs
  have hr : first.lockRoot = second.lockRoot :=
    hfr.symm.trans ((congrArg (·.lockRoot) heq).trans hsr)
  have hg : first.gift = second.gift := hfg.symm.trans ((congrArg (·.gift) heq).trans hsg)
  have hp : first.parentHash = second.parentHash :=
    hfp.symm.trans ((congrArg (·.parentHash) heq).trans hsp)
  obtain ⟨hd, ho⟩ := h.sameRootFields hfirst hsecond hr
  cases first
  cases second
  simp_all

private theorem mapM_mem_preimage {α β : Type} (f : α → Option β)
    {values : List α} {results : List β} (h : values.mapM f = some results)
    {result : β} (hresult : result ∈ results) : ∃ value ∈ values, f value = some result := by
  induction values generalizing results with
  | nil => simp at h; subst results; simp at hresult
  | cons value rest ih =>
      cases hv : f value with
      | none => simp [List.mapM_cons, hv] at h
      | some head =>
          cases hr : rest.mapM f with
          | none => simp [List.mapM_cons, hv, hr] at h
          | some tail =>
              simp [List.mapM_cons, hv, hr] at h
              subst results
              rcases List.mem_cons.mp hresult with rfl | ht
              · exact ⟨value, by simp, hv⟩
              · obtain ⟨v, hm, hf⟩ := ih hr ht
                exact ⟨v, by simp [hm], hf⟩

private theorem mapM_normalized_nodup {values : List Seed} {canonical : List Canonical.V1.Seed}
    (hnodup : values.Nodup)
    (hinj : ∀ first ∈ values, ∀ second ∈ values,
      ∀ cf cs, Tip5Tx.seedFromSemantic? first.normalized = some cf →
        Tip5Tx.seedFromSemantic? second.normalized = some cs → cf.normalized = cs.normalized →
          first = second)
    (hmap : (values.map Seed.normalized).mapM Tip5Tx.seedFromSemantic? = some canonical) :
    (canonical.map Canonical.V1.Seed.normalized).Nodup := by
  induction values generalizing canonical with
  | nil => simp at hmap; subst canonical; simp
  | cons value rest ih =>
      cases hv : Tip5Tx.seedFromSemantic? value.normalized with
      | none => simp [List.map_cons, List.mapM_cons, hv] at hmap
      | some head =>
          cases hr : (rest.map Seed.normalized).mapM Tip5Tx.seedFromSemantic? with
          | none => simp [List.map_cons, List.mapM_cons, hv, hr] at hmap
          | some tail =>
              simp [List.map_cons, List.mapM_cons, hv, hr] at hmap
              subst canonical
              rw [List.map_cons, List.nodup_cons]
              constructor
              · intro hmem
                obtain ⟨other, hm, he⟩ := List.mem_map.mp hmem
                obtain ⟨normal, hn, hc⟩ := mapM_mem_preimage _ hr hm
                obtain ⟨seed, hs, rfl⟩ := List.mem_map.mp hn
                have heq := hinj value (by simp) seed (by simp [hs]) head other hv hc he.symm
                exact (List.nodup_cons.mp hnodup).1 (heq.symm ▸ hs)
              · exact ih (List.nodup_cons.mp hnodup).2
                  (fun f hf s hs => hinj f (by simp [hf]) s (by simp [hs])) hr

/-- An accepted signable proposal has no repeated canonical normalized seed at any root,
    after parent binding activates and unless its spent-note hashes collide. This discharges
    the signed-side no-repeat premise without requiring arbitrary variants to be signable. -/
theorem SignableWithdrawal.canonicalRootNodup {intent : SigningIntent} {tx : RawTx}
    (h : SignableWithdrawal intent tx) (params : Parameters) (state next : State)
    (hprocess : process params state tx = .ok next)
    (hphase : params.parentHashPhase ≤ state.height)
    (hnotes : BridgeCredit.NoteHashCollisionFree params state tx) (root : Digest) :
    CanonicalRootNodup tx root := by
  intro canonical hc
  apply mapM_normalized_nodup
    ((process_ok_allSeeds_nodup params state next tx hprocess hphase hnotes).filter _) _ hc
  intro first hf second hs cf cs hcf hcs heq
  exact h.eq_of_normalized_conversion (List.mem_filter.mp hf).1 (List.mem_filter.mp hs).1
    hcf hcs heq

private theorem seedFromSemantic?_gift {seed : Seed} {canonical : Canonical.V1.Seed}
    (h : Tip5Tx.seedFromSemantic? seed = some canonical) : canonical.gift = seed.gift :=
  (seedFromSemantic?_identityFields h).2.1

private theorem mapM_seed_gifts {seeds : List Seed} {canonical : List Canonical.V1.Seed}
    (h : seeds.mapM Tip5Tx.seedFromSemantic? = some canonical) :
    canonical.map (·.gift) = seeds.map (·.gift) := by
  induction seeds generalizing canonical with
  | nil =>
      simp at h
      subst canonical
      rfl
  | cons seed rest ih =>
      cases hseed : Tip5Tx.seedFromSemantic? seed with
      | none => simp [List.mapM_cons, hseed] at h
      | some canonicalSeed =>
          cases hrest : rest.mapM Tip5Tx.seedFromSemantic? with
          | none => simp [List.mapM_cons, hseed, hrest] at h
          | some canonicalRest =>
              simp [List.mapM_cons, hseed, hrest] at h
              subst canonical
              simp [seedFromSemantic?_gift hseed, ih hrest]

private theorem normalized_conversion_gift_sum {seeds : List Seed}
    {canonical : List Canonical.V1.Seed}
    (h : (seeds.map Seed.normalized).mapM Tip5Tx.seedFromSemantic? = some canonical) :
    ((canonical.map Canonical.V1.Seed.normalized).map (·.gift)).sum =
      (seeds.map (·.gift)).sum := by
  simpa [List.map_map, Function.comp_def, Canonical.V1.Seed.normalized, Seed.normalized]
    using congrArg List.sum (mapM_seed_gifts h)

/-- Set equality bounds value from below when only the first canonical contribution trace is
    unique. Repeated contributions in the second trace cannot reduce its nonnegative sum. -/
theorem CanonicalRootSeedsEqual.amountLE {first second : RawTx} {root : Digest}
    (h : CanonicalRootSeedsEqual first second root)
    (hfirstNodup : CanonicalRootNodup first root) :
    ((first.allSeeds.filter fun seed => seed.lockRoot == root).map (·.gift)).sum ≤
      ((second.allSeeds.filter fun seed => seed.lockRoot == root).map (·.gift)).sum := by
  obtain ⟨fc, sc, hf, hs, hmem⟩ := h
  have hsub := List.subperm_of_subset (hfirstNodup fc hf) (fun seed hm => (hmem seed).mp hm)
  obtain ⟨middle, hp, hm⟩ := hsub
  have hle : ((fc.map Canonical.V1.Seed.normalized).map (·.gift)).sum ≤
      ((sc.map Canonical.V1.Seed.normalized).map (·.gift)).sum := by
    rw [← (hp.map (·.gift)).sum_eq]
    exact (hm.map (·.gift)).sum_le_sum (fun _ _ => Nat.zero_le _)
  simpa only [normalized_conversion_gift_sum hf, normalized_conversion_gift_sum hs] using hle

/-- Membership equality from a source pin implies equal recipient amounts when the two
    canonical normalized seed traces have no repeats.  That no-repeat premise is explicit:
    source hashing itself deduplicates, while the semantic output trace sums occurrences. -/
theorem CanonicalRootSeedsEqual.amountEqual {first second : RawTx} {root : Digest}
    (h : CanonicalRootSeedsEqual first second root)
    (hfirstNodup : CanonicalRootNodup first root)
    (hsecondNodup : CanonicalRootNodup second root) :
    ((first.allSeeds.filter fun seed => seed.lockRoot == root).map (·.gift)).sum =
      ((second.allSeeds.filter fun seed => seed.lockRoot == root).map (·.gift)).sum := by
  apply Nat.le_antisymm (h.amountLE hfirstNodup)
  obtain ⟨fc, sc, hf, hs, hmem⟩ := h
  have hreverse : CanonicalRootSeedsEqual second first root :=
    ⟨sc, fc, hs, hf, fun seed => (hmem seed).symm⟩
  exact hreverse.amountLE hsecondNodup

/-- A shared signed seed fixes the canonical seed set at its root in any two accepted
    transactions, under collision freedom for these two source transcripts and the concrete hash configuration. -/
theorem SignableWithdrawal.sharedSeedFixesRoot
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params) {intent : SigningIntent} {signed variant : RawTx}
    (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed =
      .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant =
      .ok variantNext)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends)
    (hvariantSpend : spend ∈ variant.spends)
    {seed : Seed} (hseed : seed ∈ spend.seeds)
    (hcf : Tip5Tx.RootCollisionFree signed variant seed.lockRoot) :
    CanonicalRootSeedsEqual signed variant seed.lockRoot := by
  have hall : seed ∈ signed.allSeeds := RawTx.mem_allSeeds hsignedSpend hseed
  obtain ⟨source, hpin⟩ := hrule.seedPinned hall
  exact Tip5Tx.concrete_pinned_seed_fixes_output params hconfig hsigned hvariant hcf
    hsignedSpend hseed hvariantSpend hseed hpin

/-- Because each signed spend has a recipient seed, retaining any signed spend in an accepted
    variant fixes the recipient's canonical seed set. -/
theorem SignableWithdrawal.sharedSpendFixesRecipient
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params) {intent : SigningIntent} {signed variant : RawTx}
    (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed =
      .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant =
      .ok variantNext)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends)
    (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot) :
    CanonicalRootSeedsEqual signed variant intent.recipientRoot := by
  obtain ⟨seed, hseed, hroot, -, -⟩ := hrule.recipientSeedInSpend hsignedSpend
  rw [← hroot] at hcf ⊢
  exact hrule.sharedSeedFixesRoot params hconfig hsigned hvariant hsignedSpend hvariantSpend hseed hcf

/-- Under no repeated canonical contributions at the recipient root, any accepted variant
    retaining one signed spend pays exactly the expected net amount to the recipient.  The
    no-repeat premises remain explicit. Concrete derivation follows from acceptance under
    `Tip5Tx.SourceHashConfig`. -/
theorem SignableWithdrawal.sharedSpendPaysExactNet
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params) {intent : SigningIntent} {signed variant : RawTx}
    (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed =
      .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant =
      .ok variantNext)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends)
    (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot)
    (hsignedNodup : CanonicalRootNodup signed intent.recipientRoot)
    (hvariantNodup : CanonicalRootNodup variant intent.recipientRoot) :
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧
        output.note.assets = intent.terms.net ∧
        variantNext.ledger.lookup output.note.name = some output.note := by
  have hcanonical := hrule.sharedSpendFixesRecipient params hconfig hsigned hvariant
    hsignedSpend hvariantSpend hcf
  have hamountEq := hcanonical.amountEqual hsignedNodup hvariantNodup
  obtain ⟨seed, hseed, hroot, -, -⟩ := hrule.recipientSeedInSpend hsignedSpend
  obtain ⟨output, houtput, houtRoot, -, -, -, hledger⟩ :=
    process_ok_seed_delivered (Tip5Tx.withConcreteSourceHashes params) variantState variantNext
      variant hvariant hvariantSpend hseed
  have houtputRoot : output.rawLockRoot = intent.recipientRoot := houtRoot.trans hroot
  have hagg := buildOutputs_per_root_aggregates (Tip5Tx.withConcreteSourceHashes params)
    variantState.height variant output houtput
  have hamount : output.note.assets = intent.terms.net := by
    calc
      output.note.assets =
          ((variant.allSeeds.filter fun other => other.lockRoot == intent.recipientRoot).map
            (·.gift)).sum := by simpa [houtputRoot] using hagg.1
      _ = ((signed.allSeeds.filter fun other => other.lockRoot == intent.recipientRoot).map
            (·.gift)).sum := hamountEq.symm
      _ = intent.terms.net := hrule.recipientNetExact
  exact ⟨output, houtput, houtputRoot, hamount, hledger⟩

/-- Any accepted transaction retaining one signed spend pays at least the proposal's net amount.
    Only the signed proposal needs activated parent binding and collision-free spent-note hashes.
    No normalized uniqueness premise is imposed on the variant. -/
theorem SignableWithdrawal.sharedSpendPaysAtLeastNet
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphase : params.parentHashPhase ≤ signedState.height)
    (hnotes : BridgeCredit.NoteHashCollisionFree params signedState signed)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot) :
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧ intent.terms.net ≤ output.note.assets ∧
        variantNext.ledger.lookup output.note.name = some output.note := by
  have hnodup := hrule.canonicalRootNodup (Tip5Tx.withConcreteSourceHashes params)
    signedState signedNext hsigned hphase hnotes intent.recipientRoot
  have hequal := hrule.sharedSpendFixesRecipient params hconfig hsigned hvariant
    hsignedSpend hvariantSpend hcf
  have hle := hequal.amountLE hnodup
  obtain ⟨seed, hseed, hroot, -, -⟩ := hrule.recipientSeedInSpend hsignedSpend
  obtain ⟨output, houtput, houtRoot, -, -, -, hledger⟩ :=
    process_ok_seed_delivered (Tip5Tx.withConcreteSourceHashes params) variantState variantNext
      variant hvariant hvariantSpend hseed
  have hr := houtRoot.trans hroot
  have hamount := (buildOutputs_per_root_aggregates (Tip5Tx.withConcreteSourceHashes params)
    variantState.height variant output houtput).1
  refine ⟨output, houtput, hr, ?_, hledger⟩
  rw [hamount, hr, ← hrule.recipientNetExact]
  exact hle

/-- Exact payment after parent binding, with only the variant's normalized uniqueness left as
    an explicit multiplicity premise. The signing rule supplies the proposal's uniqueness. -/
theorem SignableWithdrawal.sharedSpendPaysExactNet_of_parentBinding
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphase : params.parentHashPhase ≤ signedState.height)
    (hnotes : BridgeCredit.NoteHashCollisionFree params signedState signed)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot)
    (hvariantNodup : CanonicalRootNodup variant intent.recipientRoot) :
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧ output.note.assets = intent.terms.net ∧
        variantNext.ledger.lookup output.note.name = some output.note := by
  exact hrule.sharedSpendPaysExactNet params hconfig hsigned hvariant hsignedSpend hvariantSpend
    hcf (hrule.canonicalRootNodup (Tip5Tx.withConcreteSourceHashes params) signedState signedNext
      hsigned hphase hnotes intent.recipientRoot) hvariantNodup

/-- The payment lower bound, or a collision in the two recipient-source transcripts or among
    the signed proposal's looked-up input notes. No collision-freedom premise is assumed. -/
theorem SignableWithdrawal.sharedSpendPaysAtLeastNet_or_collision
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphase : params.parentHashPhase ≤ signedState.height)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends) :
    (∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧ intent.terms.net ≤ output.note.assets ∧
        variantNext.ledger.lookup output.note.name = some output.note) ∨
      Tip5Tx.RootCollision signed variant intent.recipientRoot ∨
        BridgeCredit.NoteHashCollision params signedState signed := by
  classical
  by_cases hc : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot
  · by_cases hn : BridgeCredit.NoteHashCollisionFree params signedState signed
    · exact Or.inl (hrule.sharedSpendPaysAtLeastNet params hconfig hsigned hvariant hphase hn
        hsignedSpend hvariantSpend hc)
    · exact Or.inr (Or.inr ((BridgeCredit.noteHashCollision_iff_not_collisionFree
        params signedState signed).mpr hn))
  · exact Or.inr (Or.inl ((Tip5Tx.rootCollision_iff_not_rootCollisionFree signed variant
      intent.recipientRoot).mpr hc))

/-- Exact recipient payment or a primitive collision in the two recipient-source transcripts.
    No-repeat remains explicit; source-hash definedness follows from acceptance and configuration. -/
theorem SignableWithdrawal.sharedSpendPaysExactNet_or_collision
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params) {intent : SigningIntent} {signed variant : RawTx}
    (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed =
      .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant =
      .ok variantNext)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends)
    (hvariantSpend : spend ∈ variant.spends)
    (hsignedNodup : CanonicalRootNodup signed intent.recipientRoot)
    (hvariantNodup : CanonicalRootNodup variant intent.recipientRoot) :
    (∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧
        output.note.assets = intent.terms.net ∧
        variantNext.ledger.lookup output.note.name = some output.note) ∨
      Tip5Tx.RootCollision signed variant intent.recipientRoot := by
  classical
  by_cases hc : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot
  · exact Or.inl (hrule.sharedSpendPaysExactNet params hconfig hsigned hvariant hsignedSpend
      hvariantSpend hc hsignedNodup hvariantNodup)
  · exact Or.inr ((Tip5Tx.rootCollision_iff_not_rootCollisionFree signed variant
      intent.recipientRoot).mpr hc)

/-- With the same pin and no-repeat premises, one retained signed spend suffices to preserve the
    exact recipient amount even when an outside spend makes the historical kernel omit settlement. -/
theorem SignableWithdrawal.sharedSpendForeignPaysButDoesNotSettle
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx}
    (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed =
      .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant =
      .ok variantNext)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends)
    (hvariantSpend : spend ∈ variant.spends)
    {foreign : Spend} (hforeign : foreign ∈ variant.spends)
    (hnotBridge : foreign.input.lockRoot ≠ intent.bridgeFirstName)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot)
    (hsignedNodup : CanonicalRootNodup signed intent.recipientRoot)
    (hvariantNodup : CanonicalRootNodup variant intent.recipientRoot) :
    settlementOf? intent.bridgeFirstName variant
      (buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant) = none ∧
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧
        output.note.assets = intent.terms.net ∧
        variantNext.ledger.lookup output.note.name = some output.note := by
  refine ⟨settlementOf?_none_of_foreign
    (outputs := buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant)
    hforeign hnotBridge, ?_⟩
  exact hrule.sharedSpendPaysExactNet params hconfig hsigned hvariant hsignedSpend hvariantSpend hcf
    hsignedNodup hvariantNodup

/-- An accepted transaction that includes *all* signed spends and an outside spend pays the
    recipient at least the expected net amount, but the current all-input bridge rule records no
    settlement.  The all-spends hypothesis is essential for this direct value argument; the
    shared-one-spend theorem above establishes canonical set equality under pin hypotheses. -/
theorem SignableWithdrawal.foreignAugmentationPaysButDoesNotSettle
    {intent : SigningIntent} {signed variant : RawTx}
    (hrule : SignableWithdrawal intent signed)
    (params : Parameters) (state next : State)
    (hprocess : process params state variant = .ok next)
    (hincluded : signed.spends.Sublist variant.spends)
    {foreign : Spend} (hforeign : foreign ∈ variant.spends)
    (hnotBridge : foreign.input.lockRoot ≠ intent.bridgeFirstName) :
    settlementOf? intent.bridgeFirstName variant (buildOutputs params state.height variant) =
      none ∧
    ∃ output ∈ buildOutputs params state.height variant,
      output.rawLockRoot = intent.recipientRoot ∧
        intent.terms.net ≤ output.note.assets ∧
        next.ledger.lookup output.note.name = some output.note := by
  have hnone := settlementOf?_none_of_foreign
    (outputs := buildOutputs params state.height variant) hforeign hnotBridge
  obtain ⟨spend, hspend⟩ := List.exists_mem_of_ne_nil _ hrule.nonempty
  obtain ⟨seed, hseed, hroot, -, -⟩ := hrule.recipientSeedInSpend hspend
  have hvariantSpend : spend ∈ variant.spends := hincluded.subset hspend
  obtain ⟨output, houtput, houtRoot, -, -, -, hledger⟩ :=
    process_ok_seed_delivered params state next variant hprocess hvariantSpend hseed
  have hpaid := paid_le_of_sublist hincluded intent.recipientRoot
  have hamount := (buildOutputs_per_root_aggregates params state.height variant output houtput).1
  have hnet : intent.terms.net ≤ output.note.assets := by
    rw [hamount, houtRoot, hroot]
    calc
      intent.terms.net =
          ((signed.allSeeds.filter fun seed => seed.lockRoot == intent.recipientRoot).map
            (·.gift)).sum := hrule.recipientNetExact.symm
      _ ≤ ((variant.allSeeds.filter fun seed => seed.lockRoot == intent.recipientRoot).map
            (·.gift)).sum := by simpa [BridgeCredit.paidTo, RawTx.allSeeds] using hpaid
  exact ⟨hnone, output, houtput, hroot ▸ houtRoot, hnet, hledger⟩

/-! ## Exact metadata at retained pinned roots -/

/-- Singleton metadata converts to exactly one canonical map entry. -/
theorem noteDataFromSemantic?_singleton (entry : NoteDataEntry) :
    Tip5Tx.noteDataFromSemantic? [entry] =
      some (.node (entry.key, entry.value) .empty .empty) := by
  simp [Tip5Tx.noteDataFromSemantic?, NoteData.keys, Canonical.V1.ZTree.gasSet?,
    Canonical.V1.ZTree.putSet?]

/-- Successful conversion to a singleton cannot hide extra keys or change its value.
    Duplicate semantic keys are rejected by conversion itself. -/
theorem noteDataFromSemantic?_eq_singleton {data : NoteData} (entry : NoteDataEntry)
    (h : Tip5Tx.noteDataFromSemantic? data =
      some (.node (entry.key, entry.value) .empty .empty)) : data = [entry] := by
  unfold Tip5Tx.noteDataFromSemantic? at h
  split at h
  next hnodup =>
    have hkeys (key : Nat) : key = entry.key ↔ key ∈ data.keys := by
      have hm := Canonical.V1.ZTree.gasSet?_empty_hasKey
        (fun item : Nat × Nock.Noun => .atom item.1)
        (data.map fun item => (item.key, item.value)) (.atom key) _ h
      simpa [Canonical.V1.ZTree.HasKey, NoteData.keys, List.map_map,
        Function.comp_def] using hm
    have hk := BridgeCredit.list_eq_singleton hnodup
      (fun key hm => (hkeys key).mpr hm) ((hkeys entry.key).mp rfl)
    have hl : data.length = 1 := by
      simpa [NoteData.keys] using congrArg List.length hk
    obtain ⟨actual, rfl⟩ := List.length_eq_one_iff.mp hl
    have hc : Tip5Tx.noteDataFromSemantic? [actual] =
        some (.node (entry.key, entry.value) .empty .empty) := by
      simpa [Tip5Tx.noteDataFromSemantic?, NoteData.keys] using h
    rw [noteDataFromSemantic?_singleton] at hc
    have he : actual.key = entry.key ∧ actual.value = entry.value := by simpa using hc
    cases actual
    cases entry
    simp_all
  next => simp at h

private theorem mapM_mem_image {α β : Type} (f : α → Option β)
    {values : List α} {results : List β} (h : values.mapM f = some results)
    {value : α} (hvalue : value ∈ values) : ∃ result ∈ results, f value = some result := by
  induction values generalizing results with
  | nil => simp at hvalue
  | cons head rest ih =>
      cases hh : f head with
      | none => simp [List.mapM_cons, hh] at h
      | some result =>
          cases ht : rest.mapM f with
          | none => simp [List.mapM_cons, hh, ht] at h
          | some tail =>
              simp [List.mapM_cons, hh, ht] at h
              subst results
              rcases List.mem_cons.mp hvalue with rfl | hv
              · exact ⟨result, by simp, hh⟩
              · obtain ⟨other, hm, hf⟩ := ih ht hv
                exact ⟨other, by simp [hm], hf⟩

private theorem seedFromSemantic?_noteData {seed : Seed} {canonical : Canonical.V1.Seed}
    (h : Tip5Tx.seedFromSemantic? seed = some canonical) :
    Tip5Tx.noteDataFromSemantic? seed.noteData = some canonical.noteData := by
  unfold Tip5Tx.seedFromSemantic? at h
  cases hd : Tip5Tx.noteDataFromSemantic? seed.noteData with
  | none => simp [hd] at h
  | some data =>
      simp [hd] at h
      subst canonical
      rfl

private theorem normalized_conversion_singleton {first second : Seed}
    {fc sc : Canonical.V1.Seed} (entry : NoteDataEntry)
    (hdata : first.noteData = [entry])
    (hf : Tip5Tx.seedFromSemantic? first.normalized = some fc)
    (hs : Tip5Tx.seedFromSemantic? second.normalized = some sc)
    (heq : fc.normalized = sc.normalized) : second.noteData = [entry] := by
  have hfd := seedFromSemantic?_noteData hf
  change Tip5Tx.noteDataFromSemantic? first.noteData = some fc.noteData at hfd
  rw [hdata, noteDataFromSemantic?_singleton] at hfd
  have hsd := seedFromSemantic?_noteData hs
  change Tip5Tx.noteDataFromSemantic? second.noteData = some sc.noteData at hsd
  have hd : fc.noteData = sc.noteData := congrArg (·.noteData) heq
  rw [← hd, ← Option.some.inj hfd] at hsd
  exact noteDataFromSemantic?_eq_singleton entry hsd

/-- Canonical seed membership equality transports exact singleton metadata back to every
    semantic contribution at the root. Seed order and repetition need no restriction. -/
theorem CanonicalRootSeedsEqual.seedSingletonMetadata {first second : RawTx} {root : Digest}
    (h : CanonicalRootSeedsEqual first second root) (entry : NoteDataEntry)
    (hdata : ∀ seed ∈ first.allSeeds, seed.lockRoot = root → seed.noteData = [entry])
    {seed : Seed} (hseed : seed ∈ second.allSeeds) (hroot : seed.lockRoot = root) :
    seed.noteData = [entry] := by
  obtain ⟨fc, sc, hf, hs, hmem⟩ := h
  have hm : seed.normalized ∈
      (second.allSeeds.filter fun other => other.lockRoot == root).map Seed.normalized := by
    exact List.mem_map.mpr ⟨seed, List.mem_filter.mpr ⟨hseed, by simpa using hroot⟩, rfl⟩
  obtain ⟨canonical, hcanonical, hc⟩ := mapM_mem_image _ hs hm
  have hin := (hmem canonical.normalized).mpr (List.mem_map.mpr ⟨canonical, hcanonical, rfl⟩)
  obtain ⟨firstCanonical, hfirstCanonical, heq⟩ := List.mem_map.mp hin
  obtain ⟨normal, hn, hfirst⟩ := mapM_mem_preimage _ hf hfirstCanonical
  obtain ⟨firstSeed, hfirstSeed, rfl⟩ := List.mem_map.mp hn
  have hfiltered := List.mem_filter.mp hfirstSeed
  exact normalized_conversion_singleton entry
    (hdata firstSeed hfiltered.1 (by simpa using hfiltered.2)) hfirst hc heq

/-- Every output at a bound root merges to the exact singleton, even with repeated seed
    contributions. This is a metadata statement, not an amount or recognition statement. -/
theorem CanonicalRootSeedsEqual.outputSingletonMetadata {first second : RawTx} {root : Digest}
    (h : CanonicalRootSeedsEqual first second root) (entry : NoteDataEntry)
    (hdata : ∀ seed ∈ first.allSeeds, seed.lockRoot = root → seed.noteData = [entry])
    (params : Parameters) (height : PageNumber) {output : Output}
    (houtput : output ∈ buildOutputs params height second) (hroot : output.rawLockRoot = root) :
    output.note.noteData = [entry] := by
  rw [(buildOutputs_aggregates params height second output houtput).2]
  apply aggregate_singleton ((buildOutputs_partitioned params height second).1 output houtput).1
  intro seed hseed
  rw [buildOutputs_output_seeds_eq_filter params height second output houtput] at hseed
  obtain ⟨hall, hr⟩ := List.mem_filter.mp hseed
  have hr' : seed.lockRoot = root := by simpa [hroot] using hr
  exact h.seedSingletonMetadata entry hdata hall hr'

/-- A retained signed seed fixes the exact metadata of every output at its root. The signing
    rule makes that metadata a singleton; source collision freedom is needed only at this root. -/
theorem SignableWithdrawal.sharedSeedOutputMetadata
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    {seed : Seed} (hseed : seed ∈ spend.seeds)
    (hcf : Tip5Tx.RootCollisionFree signed variant seed.lockRoot)
    {output : Output}
    (houtput : output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant)
    (hroot : output.rawLockRoot = seed.lockRoot) : output.note.noteData = seed.noteData := by
  have hall := RawTx.mem_allSeeds hsignedSpend hseed
  obtain ⟨entry, hentry⟩ : ∃ entry : NoteDataEntry, seed.noteData = [entry] := by
    rcases hrule.exactSeeds seed hall with ⟨-, hd⟩ | ⟨-, hd⟩
    · exact ⟨⟨withdrawKey, intent.withdrawalValue⟩, hd⟩
    · exact ⟨⟨lockKey, intent.refundLockNoun⟩, hd⟩
  have heq := hrule.sharedSeedFixesRoot params hconfig hsigned hvariant
    hsignedSpend hvariantSpend hseed hcf
  rw [hentry]
  apply heq.outputSingletonMetadata entry _ _ _ houtput hroot
  intro other hother hr
  exact (hrule.sameRootFields hother hall hr).1.trans hentry

/-- The metadata-preserving output exists in the accepted variant's successor ledger. No
    parent-phase, spent-note collision, or normalized uniqueness premise is required. -/
theorem SignableWithdrawal.sharedSeedMetadata
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    {seed : Seed} (hseed : seed ∈ spend.seeds)
    (hcf : Tip5Tx.RootCollisionFree signed variant seed.lockRoot) :
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = seed.lockRoot ∧ output.note.noteData = seed.noteData ∧
        variantNext.ledger.lookup output.note.name = some output.note := by
  obtain ⟨output, houtput, hr, -, -, -, hl⟩ :=
    process_ok_seed_delivered (Tip5Tx.withConcreteSourceHashes params) variantState variantNext
      variant hvariant hvariantSpend hseed
  exact ⟨output, houtput, hr, hrule.sharedSeedOutputMetadata params hconfig hsigned hvariant
    hsignedSpend hvariantSpend hseed hcf houtput hr, hl⟩

/-- Every retained signed spend anchors a recipient output with exactly the expected withdrawal
    metadata, including no additional key. Repeated seed contributions do not affect this result. -/
theorem SignableWithdrawal.sharedSpendRecipientMetadata
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot) :
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧ output.note.noteData = intent.recipientData ∧
        variantNext.ledger.lookup output.note.name = some output.note := by
  obtain ⟨seed, hs, hr, hd, -⟩ := hrule.recipientSeedInSpend hsignedSpend
  have hc : Tip5Tx.RootCollisionFree signed variant seed.lockRoot := hr.symm ▸ hcf
  obtain ⟨output, ho, hroot, hdata, hl⟩ := hrule.sharedSeedMetadata params hconfig hsigned hvariant
    hsignedSpend hvariantSpend hs hc
  exact ⟨output, ho, hroot.trans hr, hdata.trans hd, hl⟩

/-- Refund metadata is fixed only when the retained spend actually contains a refund seed.
    Recipient anchoring alone does not supply a refund-root pin. -/
theorem SignableWithdrawal.sharedSpendRefundMetadata
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    {seed : Seed} (hseed : seed ∈ spend.seeds) (hrefund : seed.lockRoot = intent.bridgeRoot)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.bridgeRoot) :
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.bridgeRoot ∧ output.note.noteData = intent.refundData ∧
        variantNext.ledger.lookup output.note.name = some output.note := by
  have hdata : seed.noteData = intent.refundData := by
    rcases hrule.exactSeeds seed (RawTx.mem_allSeeds hsignedSpend hseed) with ⟨hr, -⟩ | ⟨-, hd⟩
    · exact False.elim (hrule.distinctRoots (hr.symm.trans hrefund))
    · exact hd
  have hc : Tip5Tx.RootCollisionFree signed variant seed.lockRoot := hrefund.symm ▸ hcf
  obtain ⟨output, ho, hr, hd, hl⟩ := hrule.sharedSeedMetadata params hconfig hsigned hvariant
    hsignedSpend hvariantSpend hseed hc
  exact ⟨output, ho, hr.trans hrefund, hd.trans hdata, hl⟩

/-- Exact metadata delivery, or a collision in the two source transcripts for the retained
    seed's root. This covers either recipient or refund seeds without a collision assumption. -/
theorem SignableWithdrawal.sharedSeedMetadata_or_collision
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    {seed : Seed} (hseed : seed ∈ spend.seeds) :
    (∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = seed.lockRoot ∧ output.note.noteData = seed.noteData ∧
        variantNext.ledger.lookup output.note.name = some output.note) ∨
      Tip5Tx.RootCollision signed variant seed.lockRoot := by
  classical
  by_cases hc : Tip5Tx.RootCollisionFree signed variant seed.lockRoot
  · exact Or.inl (hrule.sharedSeedMetadata params hconfig hsigned hvariant
      hsignedSpend hvariantSpend hseed hc)
  · exact Or.inr ((Tip5Tx.rootCollision_iff_not_rootCollisionFree signed variant seed.lockRoot).mpr hc)

/-- Compose payment and metadata on the same ledger output. Multiplicity may change the
    amount above the net, but cannot change the singleton withdrawal metadata. -/
theorem SignableWithdrawal.sharedSpendPaysAtLeastNetWithMetadata
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphase : params.parentHashPhase ≤ signedState.height)
    (hnotes : BridgeCredit.NoteHashCollisionFree params signedState signed)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot) :
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧ intent.terms.net ≤ output.note.assets ∧
        output.note.noteData = intent.recipientData ∧
          variantNext.ledger.lookup output.note.name = some output.note := by
  obtain ⟨output, ho, hr, ha, hl⟩ := hrule.sharedSpendPaysAtLeastNet params hconfig
    hsigned hvariant hphase hnotes hsignedSpend hvariantSpend hcf
  obtain ⟨seed, hs, hroot, hd, -⟩ := hrule.recipientSeedInSpend hsignedSpend
  have hc : Tip5Tx.RootCollisionFree signed variant seed.lockRoot := hroot.symm ▸ hcf
  have hmetadata := hrule.sharedSeedOutputMetadata params hconfig hsigned hvariant
    hsignedSpend hvariantSpend hs hc ho (hr.trans hroot.symm)
  exact ⟨output, ho, hr, ha, hmetadata.trans hd, hl⟩

/-- Canonical membership preserves an exact parent-hash witness at the bound root. This
    transports a hash value, not yet the identity or bridge origin of the input note. -/
theorem CanonicalRootSeedsEqual.seedParentWitness {first second : RawTx} {root : Digest}
    (h : CanonicalRootSeedsEqual first second root)
    {seed : Seed} (hseed : seed ∈ second.allSeeds) (hroot : seed.lockRoot = root) :
    ∃ original ∈ first.allSeeds,
      original.lockRoot = root ∧ original.parentHash = seed.parentHash := by
  obtain ⟨fc, sc, hf, hs, hmem⟩ := h
  have hm : seed.normalized ∈
      (second.allSeeds.filter fun other => other.lockRoot == root).map Seed.normalized :=
    List.mem_map.mpr ⟨seed, List.mem_filter.mpr ⟨hseed, by simpa using hroot⟩, rfl⟩
  obtain ⟨canonical, hcanonical, hc⟩ := mapM_mem_image _ hs hm
  have hin := (hmem canonical.normalized).mpr (List.mem_map.mpr ⟨canonical, hcanonical, rfl⟩)
  obtain ⟨originalCanonical, hcanonicalMem, heq⟩ := List.mem_map.mp hin
  obtain ⟨normal, hn, ho⟩ := mapM_mem_preimage _ hf hcanonicalMem
  obtain ⟨original, hfiltered, rfl⟩ := List.mem_map.mp hn
  obtain ⟨hall, hr⟩ := List.mem_filter.mp hfiltered
  have hp := congrArg (·.parentHash) heq
  have horig := (seedFromSemantic?_identityFields ho).2.2
  have hother := (seedFromSemantic?_identityFields hc).2.2
  exact ⟨original, hall, by simpa using hr, horig.symm.trans (hp.trans hother)⟩

/-! ## The remaining representation condition for variants -/

/-- At one root, equal parent/gift contributions agree on their optional source. Pins may differ
    between different contributions. Canonical full-seed uniqueness alone does not imply this. -/
def RootPinCoherent (tx : RawTx) (root : Digest) : Prop :=
  ∀ first ∈ tx.allSeeds, first.lockRoot = root →
    ∀ second ∈ tx.allSeeds, second.lockRoot = root →
      first.parentHash = second.parentHash → first.gift = second.gift →
        first.outputSource = second.outputSource

/-- A uniform pin at the root is sufficient, though stronger than pin coherence. -/
theorem rootPinCoherent_of_uniform {tx : RawTx} {root : Digest} {source : Option Source}
    (h : ∀ seed ∈ tx.allSeeds, seed.lockRoot = root → seed.outputSource = source) :
    RootPinCoherent tx root := by
  intro first hf hr second hs hsroot _ _
  exact (h first hf hr).trans (h second hs hsroot).symm

private theorem mapM_nodup_preimage {α β : Type} {f : α → Option β}
    {values : List α} {results : List β} (h : values.mapM f = some results)
    (hnodup : results.Nodup) : values.Nodup := by
  induction values generalizing results with
  | nil => simp
  | cons value rest ih =>
      cases hv : f value with
      | none => simp [List.mapM_cons, hv] at h
      | some head =>
          cases hr : rest.mapM f with
          | none => simp [List.mapM_cons, hv, hr] at h
          | some tail =>
              simp [List.mapM_cons, hv, hr] at h
              subst results
              obtain ⟨hhead, htail⟩ := List.nodup_cons.mp hnodup
              refine List.nodup_cons.mpr ⟨?_, ih hr htail⟩
              intro hvalue
              obtain ⟨other, hm, ho⟩ := mapM_mem_image _ hr hvalue
              have heq : head = other := Option.some.inj (hv.symm.trans ho)
              exact hhead (heq.symm ▸ hm)

/-- With exact singleton metadata and unique full contributions, pin coherence is precisely the
    missing condition for normalized uniqueness. Definedness prevents a vacuous conversion claim.
    This is a representation theorem, not a claim that arbitrary accepted variants are coherent. -/
theorem canonicalRootNodup_iff_pinCoherent {tx : RawTx} {root : Digest} (entry : NoteDataEntry)
    (hdata : ∀ seed ∈ tx.allSeeds, seed.lockRoot = root → seed.noteData = [entry])
    (hfull : tx.allSeeds.Nodup)
    (hdefined : ∃ canonical,
      ((tx.allSeeds.filter fun seed => seed.lockRoot == root).map Seed.normalized).mapM
        Tip5Tx.seedFromSemantic? = some canonical) :
    CanonicalRootNodup tx root ↔ RootPinCoherent tx root := by
  constructor
  · intro hnodup first hf hr second hs hsroot hp hg
    obtain ⟨canonical, hc⟩ := hdefined
    have hnormal := mapM_nodup_preimage hc ((hnodup canonical hc).of_map
      Canonical.V1.Seed.normalized)
    have hfirst : first ∈ tx.allSeeds.filter (fun seed => seed.lockRoot == root) :=
      List.mem_filter.mpr ⟨hf, by simpa using hr⟩
    have hsecond : second ∈ tx.allSeeds.filter (fun seed => seed.lockRoot == root) :=
      List.mem_filter.mpr ⟨hs, by simpa using hsroot⟩
    have hd : first.noteData = second.noteData := (hdata first hf hr).trans (hdata second hs hsroot).symm
    have heq : first.normalized = second.normalized := by
      cases first
      cases second
      simp_all [Seed.normalized]
    exact congrArg (·.outputSource) (List.inj_on_of_nodup_map hnormal hfirst hsecond heq)
  · intro hpins canonical hc
    apply mapM_normalized_nodup (hfull.filter _) _ hc
    intro first hf second hs cf cs hcf hcs heq
    obtain ⟨hf, hr⟩ := List.mem_filter.mp hf
    obtain ⟨hs, hsroot⟩ := List.mem_filter.mp hs
    have hr' : first.lockRoot = root := by simpa using hr
    have hsroot' : second.lockRoot = root := by simpa using hsroot
    obtain ⟨-, hfg, hfp⟩ := seedFromSemantic?_identityFields hcf
    obtain ⟨-, hsg, hsp⟩ := seedFromSemantic?_identityFields hcs
    have hg : first.gift = second.gift := hfg.symm.trans ((congrArg (·.gift) heq).trans hsg)
    have hp : first.parentHash = second.parentHash :=
      hfp.symm.trans ((congrArg (·.parentHash) heq).trans hsp)
    have ho := hpins first hf hr' second hs hsroot' hp hg
    have hd : first.noteData = second.noteData := (hdata first hf hr').trans (hdata second hs hsroot').symm
    cases first
    cases second
    simp_all

/-- Acceptance supplies full-seed uniqueness in the variant after parent binding; the retained
    signed pin supplies definedness and exact metadata. Only pin coherence remains for no-repeat. -/
theorem SignableWithdrawal.sharedSeedCanonicalNodup_iff_pinCoherent
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphaseVariant : params.parentHashPhase ≤ variantState.height)
    (hnotesVariant : BridgeCredit.NoteHashCollisionFree params variantState variant)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    {seed : Seed} (hseed : seed ∈ spend.seeds)
    (hcf : Tip5Tx.RootCollisionFree signed variant seed.lockRoot) :
    CanonicalRootNodup variant seed.lockRoot ↔ RootPinCoherent variant seed.lockRoot := by
  have hall := RawTx.mem_allSeeds hsignedSpend hseed
  obtain ⟨entry, hentry⟩ : ∃ entry : NoteDataEntry, seed.noteData = [entry] := by
    rcases hrule.exactSeeds seed hall with ⟨-, hd⟩ | ⟨-, hd⟩
    · exact ⟨⟨withdrawKey, intent.withdrawalValue⟩, hd⟩
    · exact ⟨⟨lockKey, intent.refundLockNoun⟩, hd⟩
  have hequal := hrule.sharedSeedFixesRoot params hconfig hsigned hvariant
    hsignedSpend hvariantSpend hseed hcf
  have hdata : ∀ other ∈ variant.allSeeds, other.lockRoot = seed.lockRoot → other.noteData = [entry] := by
    intro other ho hr
    apply hequal.seedSingletonMetadata entry _ ho hr
    intro original hm hroot
    exact (hrule.sameRootFields hm hall hroot).1.trans hentry
  obtain ⟨_, canonical, _, hc, _⟩ := hequal
  exact canonicalRootNodup_iff_pinCoherent entry hdata
    (process_ok_allSeeds_nodup (Tip5Tx.withConcreteSourceHashes params) variantState variantNext
      variant hvariant hphaseVariant hnotesVariant) ⟨canonical, hc⟩

/-- Recipient specialization of the precise pin-coherence boundary. -/
theorem SignableWithdrawal.sharedSpendCanonicalNodup_iff_pinCoherent
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphaseVariant : params.parentHashPhase ≤ variantState.height)
    (hnotesVariant : BridgeCredit.NoteHashCollisionFree params variantState variant)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot) :
    CanonicalRootNodup variant intent.recipientRoot ↔ RootPinCoherent variant intent.recipientRoot := by
  obtain ⟨seed, hs, hr, -, -⟩ := hrule.recipientSeedInSpend hsignedSpend
  have hc : Tip5Tx.RootCollisionFree signed variant seed.lockRoot := hr.symm ▸ hcf
  simpa [hr] using hrule.sharedSeedCanonicalNodup_iff_pinCoherent params hconfig
    hsigned hvariant hphaseVariant hnotesVariant hsignedSpend hvariantSpend hs hc

/-- Replace opaque normalized no-repeat by the exact pin-coherence condition on the variant.
    Canonical decoding alone is not claimed to establish that condition. -/
theorem SignableWithdrawal.sharedSpendPaysExactNet_of_pinCoherent
    (params : Parameters) (hconfig : Tip5Tx.SourceHashConfig params)
    {intent : SigningIntent} {signed variant : RawTx} (hrule : SignableWithdrawal intent signed)
    {signedState signedNext variantState variantNext : State}
    (hsigned : process (Tip5Tx.withConcreteSourceHashes params) signedState signed = .ok signedNext)
    (hvariant : process (Tip5Tx.withConcreteSourceHashes params) variantState variant = .ok variantNext)
    (hphaseSigned : params.parentHashPhase ≤ signedState.height)
    (hphaseVariant : params.parentHashPhase ≤ variantState.height)
    (hnotesSigned : BridgeCredit.NoteHashCollisionFree params signedState signed)
    (hnotesVariant : BridgeCredit.NoteHashCollisionFree params variantState variant)
    {spend : Spend} (hsignedSpend : spend ∈ signed.spends) (hvariantSpend : spend ∈ variant.spends)
    (hcf : Tip5Tx.RootCollisionFree signed variant intent.recipientRoot)
    (hpins : RootPinCoherent variant intent.recipientRoot) :
    ∃ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) variantState.height variant,
      output.rawLockRoot = intent.recipientRoot ∧ output.note.assets = intent.terms.net ∧
        variantNext.ledger.lookup output.note.name = some output.note := by
  have hnodup := (hrule.sharedSpendCanonicalNodup_iff_pinCoherent params hconfig hsigned hvariant
    hphaseVariant hnotesVariant hsignedSpend hvariantSpend hcf).mpr hpins
  exact hrule.sharedSpendPaysExactNet_of_parentBinding params hconfig hsigned hvariant
    hphaseSigned hnotesSigned hsignedSpend hvariantSpend hcf hnodup

end BridgeWithdrawal
end NockchainTx
