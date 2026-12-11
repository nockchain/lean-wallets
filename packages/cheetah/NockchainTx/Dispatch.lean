/-
# Mixed transaction-version dispatch and accumulator registry

Source anchor: `nockchain/nockchain@ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`,
`hoon/common/tx-engine.hoon:607-735,1153-1402`.

This layer models the common transaction-engine wrapper around the version-specific V0 and V1
processors.  It owns the exact `v1-phase` cutoff and the common accumulator fields: balance,
height, fees, encoded transaction size, and the hash-keyed validated-transaction registry.

Both version branches refine concrete state transitions.  V0 cryptographic preparation remains
an explicit parameter, but `LegacyV0` independently checks its state-relevant contract and owns
output insertion, exact-note consumption, fees, timelocks, and rejection ordering.  The common
height, size, and registry updates are concrete for both versions.
-/

import NockchainTx.LegacyV0

namespace NockchainTx
namespace Dispatch

open V1

inductive TxVersion where
  | v0
  | v1
deriving Repr, DecidableEq, Inhabited

abbrev LegacyRawTx := V0.RawTx

inductive RawTx where
  | legacy (tx : LegacyRawTx)
  | current (tx : V1.RawTx)
deriving Repr, DecidableEq, Inhabited

namespace RawTx

def version : RawTx → TxVersion
  | .legacy _ => .v0
  | .current _ => .v1

end RawTx

/-- Observable common fields of Hoon's validated `tx` registry value.  The registry payload also
    retains version-specific raw transactions and outputs; those remain inside the branch models. -/
structure RegisteredTx where
  id : Digest
  version : TxVersion
  originHeight : PageNumber
  encodedSize : Nat
deriving Repr, DecidableEq, Inhabited

/-- Extensional finite-map view of Hoon's digest-keyed `h-map tx-id tx`.  Finiteness is irrelevant
    to lookup/update theorems; representing the map as a function avoids importing a second tree
    implementation whose balance and shape are deliberately unobservable here. -/
abbrev Registry := Digest → Option RegisteredTx

namespace Registry

def empty : Registry := fun _ => none

def lookup (registry : Registry) (id : Digest) : Option RegisteredTx := registry id

def put (registry : Registry) (id : Digest) (tx : RegisteredTx) : Registry :=
  fun candidate => if candidate = id then some tx else registry candidate

/-- The extensional registry retains the same key/contained-ID invariant as Hoon's
    `(h-map tx-id tx)`.  Keeping the ID in `RegisteredTx` makes this invariant observable after
    canonical tree shape has been forgotten. -/
def Coherent (registry : Registry) : Prop :=
  ∀ id tx, registry.lookup id = some tx → tx.id = id

theorem lookup_put_self (registry : Registry) (id : Digest) (tx : RegisteredTx) :
    lookup (put registry id tx) id = some tx := by
  simp [lookup, put]

theorem lookup_put_ne (registry : Registry) (id other : Digest) (tx : RegisteredTx)
    (hne : other ≠ id) :
    lookup (put registry id tx) other = lookup registry other := by
  simp [lookup, put, hne]

theorem coherent_empty : empty.Coherent := by
  intro id tx hlookup
  contradiction

theorem coherent_put (registry : Registry) (id : Digest) (tx : RegisteredTx)
    (hregistry : registry.Coherent) (hid : tx.id = id) : (registry.put id tx).Coherent := by
  intro candidate stored hlookup
  by_cases hcandidate : candidate = id
  · subst candidate
    rw [lookup_put_self] at hlookup
    cases hlookup
    exact hid
  · rw [lookup_put_ne registry id candidate tx hcandidate] at hlookup
    exact hregistry candidate stored hlookup

/-- Every stored transaction has one version.  The common Hoon mold is a V0/V1 union, but a
    process-reachable page accumulator is stronger because its height never changes. -/
def OnlyVersion (registry : Registry) (version : TxVersion) : Prop :=
  ∀ id tx, registry.lookup id = some tx → tx.version = version

theorem onlyVersion_empty (version : TxVersion) : empty.OnlyVersion version := by
  intro id tx hlookup
  contradiction

theorem onlyVersion_put (registry : Registry) (version : TxVersion) (id : Digest)
    (tx : RegisteredTx) (hregistry : registry.OnlyVersion version)
    (hversion : tx.version = version) : (registry.put id tx).OnlyVersion version := by
  intro candidate stored hlookup
  by_cases hcandidate : candidate = id
  · subst candidate
    rw [lookup_put_self] at hlookup
    cases hlookup
    exact hversion
  · rw [lookup_put_ne registry id candidate tx hcandidate] at hlookup
    exact hregistry candidate stored hlookup

end Registry

abbrev LegacyState := V0.State
abbrev LegacyOperations := V0.Parameters

structure Parameters where
  v1Phase : PageNumber
  v1 : V1.Parameters
  v1EncodedSize : V1.RawTx → Nat
  legacy : LegacyOperations

inductive RejectReason where
  | v0TxAfterCutoff
  | v1TxBeforeActivation
  | legacyFailed (reason : V0.RejectReason)
  | currentFailed (reason : V1.RejectReason)
deriving Repr, DecidableEq, Inhabited

namespace RejectReason

def code : RejectReason → String
  | .v0TxAfterCutoff => "v0-tx-after-cutoff"
  | .v1TxBeforeActivation => "v1-tx-before-activation"
  | .legacyFailed reason => "v0:" ++ reason.code
  | .currentFailed reason => "v1:" ++ reason.code

end RejectReason

/-- Exact common fields of Hoon `tx-acc`. -/
structure Accumulator where
  ledger : Ledger
  height : PageNumber
  fees : Coins := 0
  size : Nat := 0
  txs : Registry := Registry.empty

/-- Common public shape of `tx-acc::process`: either a successful common accumulator or the exact
    Hoon failure cord returned after the outer `mule` catch. -/
inductive PublicResult where
  | success (accumulator : Accumulator)
  | failure (reason : Nat)

namespace Accumulator

def toV1State (accumulator : Accumulator) : V1.State :=
  { ledger := accumulator.ledger
    height := accumulator.height
    fees := accumulator.fees }

def toLegacyState (accumulator : Accumulator) : LegacyState :=
  { ledger := accumulator.ledger, fees := accumulator.fees }

def WellFormed (accumulator : Accumulator) : Prop := accumulator.ledger.WellFormed

/-- State invariant needed to refine an exact canonical accumulator: live note names are unique,
    and every extensional registry key equals the ID retained by its transaction value. -/
def Coherent (accumulator : Accumulator) : Prop :=
  accumulator.WellFormed ∧ accumulator.txs.Coherent

def accountedAssets (accumulator : Accumulator) : Coins :=
  accumulator.ledger.totalAssets + accumulator.fees

end Accumulator

/-- V0 is active strictly before `v1Phase`; V1 is active at and after it. -/
def versionActive (v1Phase height : PageNumber) : TxVersion → Prop
  | .v0 => height < v1Phase
  | .v1 => v1Phase ≤ height

def requiredVersion (v1Phase height : PageNumber) : TxVersion :=
  if height < v1Phase then .v0 else .v1

theorem versionActive_iff_requiredVersion (v1Phase height : PageNumber) (version : TxVersion) :
    versionActive v1Phase height version ↔ version = requiredVersion v1Phase height := by
  cases version <;> simp [versionActive, requiredVersion]

theorem versionActive_exclusive (v1Phase height : PageNumber) :
    versionActive v1Phase height .v0 ↔ ¬versionActive v1Phase height .v1 := by
  simp [versionActive]

theorem v0_active_before (v1Phase height : PageNumber) (hbefore : height < v1Phase) :
    versionActive v1Phase height .v0 := hbefore

theorem v1_active_at (v1Phase : PageNumber) : versionActive v1Phase v1Phase .v1 := by
  simp [versionActive]

def txId (_params : Parameters) : RawTx → Digest
  | .legacy tx => tx.id
  | .current tx => tx.id

def encodedSize (params : Parameters) : RawTx → Nat
  | .legacy tx => tx.encodedSize
  | .current tx => params.v1EncodedSize tx

def registered (accumulator : Accumulator) (params : Parameters)
    (raw : RawTx) : RegisteredTx :=
  { id := txId params raw
    version := raw.version
    originHeight := accumulator.height
    encodedSize := encodedSize params raw }

private def commit (accumulator : Accumulator) (params : Parameters) (raw : RawTx)
    (ledger : Ledger) (fees : Coins) : Accumulator :=
  { accumulator with
    ledger := ledger
    fees := fees
    size := accumulator.size + encodedSize params raw
    txs := accumulator.txs.put (txId params raw) (registered accumulator params raw) }

/-- Exact common version gate followed by a version-specific transition.  Rejections have no
    successor, matching Hoon's pure `reason` result and therefore preserving accumulator atomicity. -/
def process (params : Parameters) (accumulator : Accumulator)
    (raw : RawTx) : Except RejectReason Accumulator :=
  match raw with
  | .legacy tx =>
      if params.v1Phase ≤ accumulator.height then
        .error .v0TxAfterCutoff
      else
        match V0.process params.legacy accumulator.toLegacyState accumulator.height tx with
        | .error reason => .error (.legacyFailed reason)
        | .ok next =>
            .ok (commit accumulator params raw next.ledger next.fees)
  | .current tx =>
      if accumulator.height < params.v1Phase then
        .error .v1TxBeforeActivation
      else
        match V1.process params.v1 accumulator.toV1State tx with
        | .error reason => .error (.currentFailed reason)
        | .ok next =>
            .ok (commit accumulator params raw next.ledger next.fees)

theorem process_legacy_at_or_after_cutoff (params : Parameters) (accumulator : Accumulator)
    (tx : LegacyRawTx) (hcutoff : params.v1Phase ≤ accumulator.height) :
    process params accumulator (.legacy tx) = .error .v0TxAfterCutoff := by
  simp [process, hcutoff]

/-- Expose the exact common-accumulator commit produced by a successful legacy transition.  This
    formulation is intentionally independent of the private implementation helper so concrete V0
    refinements can compare the entire successor, not merely its ledger and fees. -/
theorem process_legacy_ok_of_v0 (params : Parameters) (accumulator : Accumulator)
    (tx : LegacyRawTx) (next : V0.State)
    (hactive : accumulator.height < params.v1Phase)
    (hlegacy : V0.process params.legacy accumulator.toLegacyState accumulator.height tx =
      .ok next) :
    process params accumulator (.legacy tx) = .ok
      { accumulator with
        ledger := next.ledger
        fees := next.fees
        size := accumulator.size + tx.encodedSize
        txs := accumulator.txs.put tx.id
          { id := tx.id
            version := .v0
            originHeight := accumulator.height
            encodedSize := tx.encodedSize } } := by
  simp [process, Nat.not_le.mpr hactive, hlegacy, commit, encodedSize, txId, registered,
    RawTx.version]

theorem process_current_before_activation (params : Parameters) (accumulator : Accumulator)
    (tx : V1.RawTx) (hbefore : accumulator.height < params.v1Phase) :
    process params accumulator (.current tx) = .error .v1TxBeforeActivation := by
  simp [process, hbefore]

/-- Expose the complete common-accumulator commit produced by a successful current-version
    transition. -/
theorem process_current_ok_of_v1 (params : Parameters) (accumulator : Accumulator)
    (tx : V1.RawTx) (next : V1.State)
    (hactive : params.v1Phase ≤ accumulator.height)
    (hcurrent : V1.process params.v1 accumulator.toV1State tx = .ok next) :
    process params accumulator (.current tx) = .ok
      { accumulator with
        ledger := next.ledger
        fees := next.fees
        size := accumulator.size + params.v1EncodedSize tx
        txs := accumulator.txs.put tx.id
          { id := tx.id
            version := .v1
            originHeight := accumulator.height
            encodedSize := params.v1EncodedSize tx } } := by
  simp [process, Nat.not_lt.mpr hactive, hcurrent, commit, encodedSize, txId, registered,
    RawTx.version]

/-- Every current-version semantic rejection is preserved by the common dispatcher once V1 is
    active.  Hoon may serialize several such causes as the broader `%v1-tx-invalid` cord, but the
    semantic wrapper does not erase the narrower reason. -/
theorem process_current_error_refines_v1 (params : Parameters) (accumulator : Accumulator)
    (tx : V1.RawTx) (reason : V1.RejectReason)
    (hactive : params.v1Phase ≤ accumulator.height)
    (hreject : V1.process params.v1 accumulator.toV1State tx = .error reason) :
    process params accumulator (.current tx) = .error (.currentFailed reason) := by
  simp [process, Nat.not_lt.mpr hactive, hreject]

theorem process_ok_version_active (params : Parameters) (accumulator next : Accumulator)
    (raw : RawTx) (hprocess : process params accumulator raw = .ok next) :
    versionActive params.v1Phase accumulator.height raw.version := by
  cases raw with
  | legacy tx =>
      simp only [process] at hprocess
      split at hprocess <;> rename_i hcutoff
      · contradiction
      · simpa [versionActive, RawTx.version] using hcutoff
  | current tx =>
      simp only [process] at hprocess
      split at hprocess <;> rename_i hbefore
      · contradiction
      · simpa [versionActive, RawTx.version] using hbefore

theorem process_ok_version_eq_required (params : Parameters) (accumulator next : Accumulator)
    (raw : RawTx) (hprocess : process params accumulator raw = .ok next) :
    raw.version = requiredVersion params.v1Phase accumulator.height :=
  (versionActive_iff_requiredVersion _ _ _).1
    (process_ok_version_active params accumulator next raw hprocess)

theorem process_ok_height (params : Parameters) (accumulator next : Accumulator) (raw : RawTx)
    (hprocess : process params accumulator raw = .ok next) :
    next.height = accumulator.height := by
  cases raw with
  | legacy tx =>
      simp only [process] at hprocess
      split at hprocess
      · contradiction
      · cases hlegacy : V0.process params.legacy accumulator.toLegacyState accumulator.height tx with
        | error reason => simp [hlegacy] at hprocess
        | ok legacyNext =>
            simp [hlegacy, commit] at hprocess
            subst next
            rfl
  | current tx =>
      simp only [process] at hprocess
      split at hprocess
      · contradiction
      · cases hcurrent : V1.process params.v1 accumulator.toV1State tx with
        | error reason => simp [hcurrent] at hprocess
        | ok currentNext =>
            simp [hcurrent, commit] at hprocess
            subst next
            rfl

theorem process_ok_size (params : Parameters) (accumulator next : Accumulator) (raw : RawTx)
    (hprocess : process params accumulator raw = .ok next) :
    next.size = accumulator.size + encodedSize params raw := by
  cases raw with
  | legacy tx =>
      simp only [process] at hprocess
      split at hprocess
      · contradiction
      · cases hlegacy : V0.process params.legacy accumulator.toLegacyState accumulator.height tx with
        | error reason => simp [hlegacy] at hprocess
        | ok legacyNext =>
            simp [hlegacy, commit] at hprocess
            subst next
            rfl
  | current tx =>
      simp only [process] at hprocess
      split at hprocess
      · contradiction
      · cases hcurrent : V1.process params.v1 accumulator.toV1State tx with
        | error reason => simp [hcurrent] at hprocess
        | ok currentNext =>
            simp [hcurrent, commit] at hprocess
            subst next
            rfl

theorem process_ok_registry_self (params : Parameters) (accumulator next : Accumulator)
    (raw : RawTx) (hprocess : process params accumulator raw = .ok next) :
    next.txs.lookup (txId params raw) = some (registered accumulator params raw) := by
  cases raw with
  | legacy tx =>
      simp only [process] at hprocess
      split at hprocess
      · contradiction
      · cases hlegacy : V0.process params.legacy accumulator.toLegacyState accumulator.height tx with
        | error reason => simp [hlegacy] at hprocess
        | ok legacyNext =>
            simp [hlegacy, commit] at hprocess
            subst next
            exact Registry.lookup_put_self _ _ _
  | current tx =>
      simp only [process] at hprocess
      split at hprocess
      · contradiction
      · cases hcurrent : V1.process params.v1 accumulator.toV1State tx with
        | error reason => simp [hcurrent] at hprocess
        | ok currentNext =>
            simp [hcurrent, commit] at hprocess
            subst next
            exact Registry.lookup_put_self _ _ _

theorem process_ok_registry_preserves_other (params : Parameters)
    (accumulator next : Accumulator) (raw : RawTx) (other : Digest)
    (hne : other ≠ txId params raw)
    (hprocess : process params accumulator raw = .ok next) :
    next.txs.lookup other = accumulator.txs.lookup other := by
  cases raw with
  | legacy tx =>
      simp only [process] at hprocess
      split at hprocess
      · contradiction
      · cases hlegacy : V0.process params.legacy accumulator.toLegacyState accumulator.height tx with
        | error reason => simp [hlegacy] at hprocess
        | ok legacyNext =>
            simp [hlegacy, commit] at hprocess
            subst next
            exact Registry.lookup_put_ne _ _ _ _ hne

  | current tx =>
      simp only [process] at hprocess
      split at hprocess
      · contradiction
      · cases hcurrent : V1.process params.v1 accumulator.toV1State tx with
        | error reason => simp [hcurrent] at hprocess
        | ok currentNext =>
            simp [hcurrent, commit] at hprocess
            subst next
            exact Registry.lookup_put_ne _ _ _ _ hne

/-- A successful V0 or V1 commit preserves key/contained-ID coherence.  The only new entry is
    constructed by `registered`, whose retained ID is definitionally the commit key. -/
theorem process_ok_registry_coherent (params : Parameters)
    (accumulator next : Accumulator) (raw : RawTx)
    (hregistry : accumulator.txs.Coherent)
    (hprocess : process params accumulator raw = .ok next) :
    next.txs.Coherent := by
  intro id stored hlookup
  by_cases hkey : id = txId params raw
  · subst id
    have hself := process_ok_registry_self params accumulator next raw hprocess
    rw [hself] at hlookup
    cases hlookup
    rfl
  · have hpreserved := process_ok_registry_preserves_other params accumulator next raw id
      hkey hprocess
    rw [hpreserved] at hlookup
    exact hregistry id stored hlookup

/-- A successful commit preserves the stronger reachability invariant hidden by the mixed union
    mold: starting from a version-homogeneous registry, every entry still has the unique version
    admitted at the accumulator's immutable height. -/
theorem process_ok_registry_onlyVersion (params : Parameters)
    (accumulator next : Accumulator) (raw : RawTx)
    (hregistry : accumulator.txs.OnlyVersion
      (requiredVersion params.v1Phase accumulator.height))
    (hprocess : process params accumulator raw = .ok next) :
    next.txs.OnlyVersion (requiredVersion params.v1Phase accumulator.height) := by
  intro id stored hlookup
  by_cases hkey : id = txId params raw
  · subst id
    have hself := process_ok_registry_self params accumulator next raw hprocess
    rw [hself] at hlookup
    cases hlookup
    exact process_ok_version_eq_required params accumulator next raw hprocess
  · have hpreserved := process_ok_registry_preserves_other params accumulator next raw id
      hkey hprocess
    rw [hpreserved] at hlookup
    exact hregistry id stored hlookup

def processMany (params : Parameters) :
    Accumulator → List RawTx → Except RejectReason Accumulator
  | accumulator, [] => .ok accumulator
  | accumulator, raw :: raws =>
      match process params accumulator raw with
      | .error reason => .error reason
      | .ok next => processMany params next raws

/-- Successful processing preserves height and version homogeneity through an arbitrary sequence. -/
theorem processMany_ok_registry_onlyVersion (params : Parameters)
    (initial final : Accumulator) (raws : List RawTx)
    (hinitial : initial.txs.OnlyVersion
      (requiredVersion params.v1Phase initial.height))
    (hprocess : processMany params initial raws = .ok final) :
    final.height = initial.height ∧
    final.txs.OnlyVersion (requiredVersion params.v1Phase initial.height) := by
  induction raws generalizing initial final with
  | nil =>
      simp only [processMany, Except.ok.injEq] at hprocess
      subst final
      exact ⟨rfl, hinitial⟩
  | cons raw raws ih =>
      simp only [processMany] at hprocess
      cases hfirst : process params initial raw with
      | error reason => simp [hfirst] at hprocess
      | ok middle =>
          rw [hfirst] at hprocess
          have hheight := process_ok_height params initial middle raw hfirst
          have hmiddle := process_ok_registry_onlyVersion params initial middle raw hinitial hfirst
          have hmiddleAtOwnHeight : middle.txs.OnlyVersion
              (requiredVersion params.v1Phase middle.height) := by
            simpa [hheight] using hmiddle
          obtain ⟨hfinalHeight, hfinalRegistry⟩ :=
            ih middle final hmiddleAtOwnHeight hprocess
          exact ⟨hfinalHeight.trans hheight, by simpa [hheight] using hfinalRegistry⟩

/-- Any successful sequence starting with an empty registry remains version-homogeneous.  Thus an
    exact mixed V0/V1 registry noun is schema-valid but cannot be produced by `tx-acc::process`
    within one page. -/
theorem processMany_ok_empty_registry_onlyVersion (params : Parameters)
    (initial final : Accumulator) (raws : List RawTx)
    (hempty : initial.txs = Registry.empty)
    (hprocess : processMany params initial raws = .ok final) :
    final.height = initial.height ∧
    final.txs.OnlyVersion (requiredVersion params.v1Phase initial.height) := by
  apply processMany_ok_registry_onlyVersion params initial final raws
  · rw [hempty]
    exact Registry.onlyVersion_empty _
  · exact hprocess

/-- After two successful commits with distinct IDs, the second commit cannot dislodge the first
    registry entry.  This is the semantic preservation law exercised by the exact two-transaction
    `%hmap` fixture. -/
theorem process_two_ok_registry_first (params : Parameters)
    (initial middle final : Accumulator) (first second : RawTx)
    (hdistinct : txId params first ≠ txId params second)
    (hfirst : process params initial first = .ok middle)
    (hsecond : process params middle second = .ok final) :
    final.txs.lookup (txId params first) = some (registered initial params first) := by
  rw [process_ok_registry_preserves_other params middle final second
    (txId params first) hdistinct hsecond]
  exact process_ok_registry_self params initial middle first hfirst

/-- The common encoded-size accumulator is additive across two successful commits. -/
theorem process_two_ok_size (params : Parameters)
    (initial middle final : Accumulator) (first second : RawTx)
    (hfirst : process params initial first = .ok middle)
    (hsecond : process params middle second = .ok final) :
    final.size = initial.size + encodedSize params first + encodedSize params second := by
  rw [process_ok_size params middle final second hsecond,
    process_ok_size params initial middle first hfirst]

/-- A successful outer V0 transition contains an actual successful transition of the concrete V0
    processor; the wrapper cannot synthesize a balance or fee update. -/
theorem process_legacy_ok_refines_v0 (params : Parameters) (accumulator next : Accumulator)
    (tx : LegacyRawTx) (hprocess : process params accumulator (.legacy tx) = .ok next) :
    ∃ legacyNext,
      V0.process params.legacy accumulator.toLegacyState accumulator.height tx = .ok legacyNext ∧
      next.ledger = legacyNext.ledger ∧ next.fees = legacyNext.fees := by
  simp only [process] at hprocess
  split at hprocess
  · contradiction
  · cases hlegacy :
        V0.process params.legacy accumulator.toLegacyState accumulator.height tx with
    | error reason => simp [hlegacy] at hprocess
    | ok legacyNext =>
        simp [hlegacy, commit] at hprocess
        subst next
        exact ⟨legacyNext, rfl, rfl, rfl⟩

/-- A successful outer V1 transition contains an actual successful transition of the already-proved
    concrete V1 processor; the wrapper does not synthesize acceptance. -/
theorem process_current_ok_refines_v1 (params : Parameters) (accumulator next : Accumulator)
    (tx : V1.RawTx) (hprocess : process params accumulator (.current tx) = .ok next) :
    ∃ currentNext,
      V1.process params.v1 accumulator.toV1State tx = .ok currentNext ∧
      next.ledger = currentNext.ledger ∧ next.fees = currentNext.fees := by
  simp only [process] at hprocess
  split at hprocess
  · contradiction
  · cases hcurrent : V1.process params.v1 accumulator.toV1State tx with
    | error reason => simp [hcurrent] at hprocess
    | ok currentNext =>
        simp [hcurrent, commit] at hprocess
        subst next
        exact ⟨currentNext, rfl, rfl, rfl⟩

/-- Hoon keys the V1 registry insertion by `compute-id:raw-tx`, not by an unvalidated carried
    identifier.  Structural success makes those two identifiers equal. -/
theorem process_current_ok_registry_computed_id (params : Parameters)
    (accumulator next : Accumulator) (tx : V1.RawTx)
    (hprocess : process params accumulator (.current tx) = .ok next) :
    next.txs.lookup (params.v1.txId tx.spends) =
      some (registered accumulator params (.current tx)) := by
  obtain ⟨currentNext, hcurrent, _, _⟩ :=
    process_current_ok_refines_v1 params accumulator next tx hprocess
  have hid := V1.process_ok_transactionId params.v1 accumulator.toV1State currentNext tx hcurrent
  have hregistry := process_ok_registry_self params accumulator next (.current tx) hprocess
  simpa [txId, hid] using hregistry

theorem process_current_ok_preserves_wellFormed (params : Parameters)
    (accumulator next : Accumulator) (tx : V1.RawTx)
    (hwellFormed : accumulator.WellFormed)
    (hprocess : process params accumulator (.current tx) = .ok next) :
    next.WellFormed := by
  obtain ⟨currentNext, hcurrent, hledger, _⟩ :=
    process_current_ok_refines_v1 params accumulator next tx hprocess
  have hcore : accumulator.toV1State.WellFormed := hwellFormed
  have hnext := V1.process_ok_preserves_wellFormed params.v1 accumulator.toV1State currentNext tx
    hcore hcurrent
  simpa [Accumulator.WellFormed, V1.State.WellFormed, hledger] using hnext

theorem process_current_ok_preserves_accountedAssets (params : Parameters)
    (accumulator next : Accumulator) (tx : V1.RawTx)
    (hwellFormed : accumulator.WellFormed)
    (hprocess : process params accumulator (.current tx) = .ok next) :
    next.accountedAssets = accumulator.accountedAssets := by
  obtain ⟨currentNext, hcurrent, hledger, hfees⟩ :=
    process_current_ok_refines_v1 params accumulator next tx hprocess
  have hcore : accumulator.toV1State.WellFormed := hwellFormed
  have hassets := V1.process_ok_preserves_accountedAssets params.v1 accumulator.toV1State
    currentNext tx hcore hcurrent
  simpa [Accumulator.accountedAssets, Accumulator.toV1State, V1.State.accountedAssets,
    hledger, hfees] using hassets

/-- Both concrete version branches preserve map shape and accounted assets; the outer wrapper adds
    only size and registry metadata. -/
theorem process_ok_preserves_wellFormed_and_assets (params : Parameters)
    (accumulator next : Accumulator) (raw : RawTx)
    (hwellFormed : accumulator.WellFormed)
    (hprocess : process params accumulator raw = .ok next) :
    next.WellFormed ∧ next.accountedAssets = accumulator.accountedAssets := by
  cases raw with
  | legacy tx =>
      simp only [process] at hprocess
      split at hprocess
      · contradiction
      · cases hlegacyProcess :
          V0.process params.legacy accumulator.toLegacyState accumulator.height tx with
        | error reason => simp [hlegacyProcess] at hprocess
        | ok legacyNext =>
            have hnextWellFormed := V0.process_ok_preserves_wellFormed params.legacy
              accumulator.toLegacyState legacyNext accumulator.height tx hwellFormed hlegacyProcess
            have hassets := V0.process_ok_preserves_accountedAssets params.legacy
              accumulator.toLegacyState legacyNext accumulator.height tx hwellFormed hlegacyProcess
            simp [hlegacyProcess, commit] at hprocess
            subst next
            exact ⟨hnextWellFormed, hassets⟩
  | current tx =>
      exact ⟨process_current_ok_preserves_wellFormed params accumulator next tx hwellFormed hprocess,
        process_current_ok_preserves_accountedAssets params accumulator next tx hwellFormed hprocess⟩

/-- Both concrete version branches preserve the complete observable accumulator invariant. -/
theorem process_ok_preserves_coherent (params : Parameters)
    (accumulator next : Accumulator) (raw : RawTx)
    (hcoherent : accumulator.Coherent)
    (hprocess : process params accumulator raw = .ok next) :
    next.Coherent := by
  have hstate := process_ok_preserves_wellFormed_and_assets params accumulator next raw
    hcoherent.1 hprocess
  exact ⟨hstate.1, process_ok_registry_coherent params accumulator next raw hcoherent.2 hprocess⟩

theorem processMany_ok_preserves_coherent (params : Parameters)
    (initial final : Accumulator) (raws : List RawTx)
    (hinitial : initial.Coherent)
    (hprocess : processMany params initial raws = .ok final) :
    final.Coherent := by
  induction raws generalizing initial final with
  | nil =>
      simp only [processMany, Except.ok.injEq] at hprocess
      subst final
      exact hinitial
  | cons raw raws ih =>
      simp only [processMany] at hprocess
      cases hfirst : process params initial raw with
      | error reason => simp [hfirst] at hprocess
      | ok middle =>
          rw [hfirst] at hprocess
          exact ih middle final (process_ok_preserves_coherent params initial middle raw
            hinitial hfirst) hprocess

end Dispatch
end NockchainTx
