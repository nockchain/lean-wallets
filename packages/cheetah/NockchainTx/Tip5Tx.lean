/-
# Exact mixed V0/V1 transaction hashables over TIP5

This module transcribes the canonical `HashHashable` structures used by Nockchain's V0 and V1 raw
transaction IDs at commit `ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`. Lock-Merkle proofs,
spend conditions, PKH signatures, legacy signatures, V0 parent notes, and the complete outer-V0
ID/signing chains are decoded and hashed directly.
-/
-- Modified from the original: definitions moved into NockchainTx/Tip5TxDefs.lean, which this file imports (`private` dropped on helper defs the proof module also uses).

import NockchainTx.Tip5TxDefs
import NockchainTx.Canonical
import NockchainTx.Tip5

namespace NockchainTx
namespace Tip5Tx

open Nock
open Tip5

/-! ### Exact V0 note hashing used by `%0` parent binding -/

/-- The executable V0 decoder accepts the non-null/all-empty timelock value, and its
    digest is nevertheless distinct in construction from the null timelock: the former has an
    explicit unit tag and two range hashes while the latter is one null leaf. -/
theorem legacyTimelockHashable_some_empty_shape :
    legacyTimelockHashable (some {
      absolute := { min := none, max := none }
      relative := { min := none, max := none } }) =
      (.pair (.leaf (.atom 0)) <|
        .pair
          (.pair (.leaf (.atom 0)) (.leaf (.atom 0)))
          (.pair (.leaf (.atom 0)) (.leaf (.atom 0)))) := by
  rfl

/-- The stored `version` is not an oracle: `LegacyNote.version` is definitionally zero, matching
    the decoder's `%0` outer tag. -/
theorem legacyNoteHashable_version_zero (note : LegacyNote) :
    legacyNoteHashable? note = do
      let timelock ← (legacyTimelockHashable note.timelock).hash?
      let name ← (nameHashable note.name).hash?
      let lock ← legacyLockHashable? note.lock >>= Hashable.hash?
      let source ← (sourceHashable note.source).hash?
      return .pair
        (.tuple [.leaf (.atom 0), .leaf (.atom note.originPage), .digest timelock])
        (.tuple [.digest name, .digest lock, .digest source, .leaf (.atom note.assets)]) := by
  rfl

/-- Bridge theorem from the exact V0 noun hash to the semantic `%0` replay guard.  Once
    `Parameters.noteHash` is instantiated with the canonical digest, a singleton seed is accepted
    exactly when its stored parent equals that digest. -/
theorem legacyParentHashesHold_projected_singleton
    (note : LegacyNote) (digest : Digest) (_hashed : legacyNoteDigest? note = some digest)
    (params : NockchainTx.V1.Parameters)
    (hashesProjection : params.noteHash
      (NockchainTx.Canonical.V1.legacyNoteToSemantic note) = digest)
    (spend : NockchainTx.V1.Spend) (seed : NockchainTx.V1.Seed) :
    NockchainTx.V1.legacyParentHashesHold params
      (NockchainTx.Canonical.V1.legacyNoteToSemantic note)
      { spend with seeds := [seed] } = (seed.parentHash == digest) := by
  simp [NockchainTx.V1.legacyParentHashesHold, hashesProjection]

theorem legacyParentHashesHold_projected_rejects_mismatch
    (note : LegacyNote) (digest : Digest) (hashed : legacyNoteDigest? note = some digest)
    (params : NockchainTx.V1.Parameters)
    (hashesProjection : params.noteHash
      (NockchainTx.Canonical.V1.legacyNoteToSemantic note) = digest)
    (spend : NockchainTx.V1.Spend) (seed : NockchainTx.V1.Seed)
    (mismatch : seed.parentHash ≠ digest) :
    NockchainTx.V1.legacyParentHashesHold params
      (NockchainTx.Canonical.V1.legacyNoteToSemantic note)
      { spend with seeds := [seed] } = false := by
  rw [legacyParentHashesHold_projected_singleton note digest hashed params hashesProjection]
  simp [mismatch]

/-! ### Exact outer-V0 transaction and signature preimages -/

theorem legacySpendHashable_some_shape
    (signature : LegacySignature) (seeds : LegacySeeds) (fee : Nat) :
    legacySpendHashable? { signature := some signature, seeds, fee } = do
      let signature ← legacySignatureHashable? signature
      let seeds ← legacySeedsHashable? seeds
      return .tuple [
        .pair (.leaf (.atom 0)) signature,
        seeds,
        .leaf (.atom fee)] := by
  cases hsignature : legacySignatureHashable? signature <;>
    simp [legacySpendHashable?, legacyOptionalSignatureHashable?, hsignature]

theorem legacySpendHashable_none_shape (seeds : LegacySeeds) (fee : Nat) :
    legacySpendHashable? { signature := none, seeds, fee } = do
      let seeds ← legacySeedsHashable? seeds
      return .tuple [
        .leaf (.atom 0),
        seeds,
        .leaf (.atom fee)] := by
  rfl

/-- Transaction-ID construction cannot become self-referential through the serialized `id`. -/
theorem legacyRawTxComputedId_ignores_stored_id (raw : LegacyRawTx) (id : Digest) :
    legacyRawTxComputedId? { raw with id := id } = legacyRawTxComputedId? raw := by
  rfl

/-- Spend signing cannot become self-referential through the optional signature field. -/
theorem legacySpendSignatureDigest_ignores_signature
    (spend : LegacySpend) (signature : Option LegacySignature) :
    legacySpendSignatureDigest? { spend with signature := signature } =
      legacySpendSignatureDigest? spend := by
  rfl

/-- Consensus seed hashing ignores the optional source constraint exactly as the pinned Hoon
    comments require. -/
theorem legacySeedHashable_ignores_outputSource
    (seed : LegacySeed) (source : Option Source) :
    legacySeedHashable? { seed with outputSource := source } = legacySeedHashable? seed := by
  rfl

/-- The corresponding signing preimage structurally distinguishes no source constraint from a
    present one.  This is a statement about the preimage grammar and does not assume TIP5 is
    collision-free. -/
theorem legacySeedSignatureHashable_distinguishes_source_presence
    (seed : LegacySeed) (source : Source) (recipient : Hashable)
    (recipientHashable : legacyLockHashable? seed.recipient = some recipient) :
    legacySeedSignatureHashable? { seed with outputSource := none } ≠
      legacySeedSignatureHashable? { seed with outputSource := some source } := by
  simp [legacySeedSignatureHashable?, legacyOptionalSourceHashable, recipientHashable,
    Hashable.tuple]

theorem legacyRawTxIdValid_eq_true_iff (raw : LegacyRawTx) :
    legacyRawTxIdValid raw = true ↔
      raw.id.based Tip5.prime = true ∧ legacyRawTxComputedId? raw = some raw.id := by
  simp [legacyRawTxIdValid]

theorem legacyRawTxIdValid_rejects_unbased_id (raw : LegacyRawTx)
    (unbased : raw.id.based Tip5.prime = false) :
    legacyRawTxIdValid raw = false := by
  simp [legacyRawTxIdValid, unbased]

theorem legacyRawTxIdValid_rejects_mismatch (raw : LegacyRawTx) (computed : Digest)
    (computes : legacyRawTxComputedId? raw = some computed) (mismatch : computed ≠ raw.id) :
    legacyRawTxIdValid raw = false := by
  simp [legacyRawTxIdValid, computes, mismatch]

/-- Installing the exact recomputed digest produces a valid ID whenever that digest is field
    based.  The proof uses the universal non-circularity law, not an example transaction. -/
theorem legacyRawTxIdValid_with_computed_id (raw : LegacyRawTx) (computed : Digest)
    (computes : legacyRawTxComputedId? raw = some computed)
    (based : computed.based Tip5.prime = true) :
    legacyRawTxIdValid { raw with id := computed } = true := by
  simp [legacyRawTxIdValid, legacyRawTxComputedId_ignores_stored_id, computes, based]

theorem legacyRawTxIdValid_rejects_replaced_id (raw : LegacyRawTx)
    (computed wrong : Digest) (computes : legacyRawTxComputedId? raw = some computed)
    (wrongId : computed ≠ wrong) :
    legacyRawTxIdValid { raw with id := wrong } = false := by
  simp [legacyRawTxIdValid, legacyRawTxComputedId_ignores_stored_id, computes, wrongId]

/-- Repeating a canonical seed contribution does not change the normalized z-set or its source
    name, even when the two declarations carry different optional output sources. -/
theorem derivedSourceHash_duplicate_source_invariant (seed : Seed)
    (firstSource secondSource : Option Source) :
    derivedSourceHash?
        [{ seed with outputSource := firstSource }, { seed with outputSource := secondSource }] =
      derivedSourceHash? [seed] := by
  simp [derivedSourceHash?, canonicalNormalizedSeeds?, NockchainTx.Canonical.V1.Seed.normalized,
    NockchainTx.Canonical.V1.ZTree.gasSet?, NockchainTx.Canonical.V1.ZTree.putSet?]

/-- Any nonempty number of otherwise identical contributions collapses to one normalized seed,
    regardless of every declared optional output source. -/
theorem canonicalNormalizedSeeds_source_variants (seed : Seed)
    (source : Option Source) (sources : List (Option Source)) :
    canonicalNormalizedSeeds?
        ((source :: sources).map fun item => { seed with outputSource := item }) =
      canonicalNormalizedSeeds? [seed] := by
  simp only [canonicalNormalizedSeeds?, List.map_map, List.map_cons,
    NockchainTx.Canonical.V1.Seed.normalized]
  change NockchainTx.Canonical.V1.ZTree.gasSet? NockchainTx.Canonical.V1.seedNoun .empty
      (NockchainTx.Canonical.V1.Seed.normalized seed ::
        sources.map fun _ => NockchainTx.Canonical.V1.Seed.normalized seed) =
    NockchainTx.Canonical.V1.ZTree.gasSet? NockchainTx.Canonical.V1.seedNoun .empty
      [NockchainTx.Canonical.V1.Seed.normalized seed]
  simp [NockchainTx.Canonical.V1.ZTree.gasSet?, NockchainTx.Canonical.V1.ZTree.putSet?,
    NockchainTx.Canonical.V1.ZTree.gasSet?_replicate_singleton]

theorem derivedSourceHash_source_variants (seed : Seed)
    (source : Option Source) (sources : List (Option Source)) :
    derivedSourceHash?
        ((source :: sources).map fun item => { seed with outputSource := item }) =
      derivedSourceHash? [seed] := by
  unfold derivedSourceHash?
  rw [canonicalNormalizedSeeds_source_variants seed source sources]

/-- Canonical two-seed rebuilding is independent of contribution traversal order. -/
theorem canonicalNormalizedSeeds_two_commute (first second : Seed) :
    canonicalNormalizedSeeds? [first, second] =
      canonicalNormalizedSeeds? [second, first] := by
  let first' := NockchainTx.Canonical.V1.Seed.normalized first
  let second' := NockchainTx.Canonical.V1.Seed.normalized second
  change NockchainTx.Canonical.V1.ZTree.gasSet? NockchainTx.Canonical.V1.seedNoun .empty
      [first', second'] =
    NockchainTx.Canonical.V1.ZTree.gasSet? NockchainTx.Canonical.V1.seedNoun .empty
      [second', first']
  by_cases heq : NockchainTx.Canonical.V1.seedNoun second' =
      NockchainTx.Canonical.V1.seedNoun first'
  · have hseed := NockchainTx.Canonical.V1.seedNoun_injective heq
    rw [hseed]
  · have heqReverse : NockchainTx.Canonical.V1.seedNoun first' ≠
        NockchainTx.Canonical.V1.seedNoun second' := Ne.symm heq
    cases hgor : NockchainTx.Tip5.gorTip?
        (NockchainTx.Canonical.V1.seedNoun second')
        (NockchainTx.Canonical.V1.seedNoun first') with
    | none =>
        have hgorReverse := (NockchainTx.Tip5.gorTip?_swap_eq_none
          (NockchainTx.Canonical.V1.seedNoun second')
          (NockchainTx.Canonical.V1.seedNoun first')).mp hgor
        simp [NockchainTx.Canonical.V1.ZTree.gasSet?,
          NockchainTx.Canonical.V1.ZTree.putSet?, heq, heqReverse, hgor, hgorReverse]
    | some goesLeft =>
        have hgorReverse := NockchainTx.Tip5.gorTip?_swap_of_ne
          (NockchainTx.Canonical.V1.seedNoun second')
          (NockchainTx.Canonical.V1.seedNoun first') goesLeft heq hgor
        cases hmor : NockchainTx.Tip5.morTip?
            (NockchainTx.Canonical.V1.seedNoun first')
            (NockchainTx.Canonical.V1.seedNoun second') with
        | none =>
            have hmorReverse := (NockchainTx.Tip5.morTip?_swap_eq_none
              (NockchainTx.Canonical.V1.seedNoun first')
              (NockchainTx.Canonical.V1.seedNoun second')).mp hmor
            cases goesLeft <;>
              simp [NockchainTx.Canonical.V1.ZTree.gasSet?,
                NockchainTx.Canonical.V1.ZTree.putSet?, heq, heqReverse, hgor, hgorReverse, hmor,
                hmorReverse]
        | some staysRoot =>
            have hmorReverse := NockchainTx.Tip5.morTip?_swap_of_ne
              (NockchainTx.Canonical.V1.seedNoun first')
              (NockchainTx.Canonical.V1.seedNoun second') staysRoot (Ne.symm heq) hmor
            cases staysRoot <;> cases goesLeft <;>
              simp [NockchainTx.Canonical.V1.ZTree.gasSet?,
                NockchainTx.Canonical.V1.ZTree.putSet?, heq, heqReverse, hgor, hgorReverse, hmor,
                hmorReverse]

theorem derivedSourceHash_two_commute (first second : Seed) :
    derivedSourceHash? [first, second] = derivedSourceHash? [second, first] := by
  simp [derivedSourceHash?, canonicalNormalizedSeeds_two_commute first second]

/-- The same normalization/deduplication law holds when another contribution is interleaved
    between the two source variants, matching the `A,B,A` transaction shape. -/
theorem canonicalNormalizedSeeds_duplicate_interleaved (first second : Seed)
    (source : Option Source) :
    canonicalNormalizedSeeds?
        [first, second, { first with outputSource := source }] =
      canonicalNormalizedSeeds? [first, second] := by
  let first' := NockchainTx.Canonical.V1.Seed.normalized first
  let second' := NockchainTx.Canonical.V1.Seed.normalized second
  change NockchainTx.Canonical.V1.ZTree.gasSet? NockchainTx.Canonical.V1.seedNoun .empty
      [first', second', first'] =
    NockchainTx.Canonical.V1.ZTree.gasSet? NockchainTx.Canonical.V1.seedNoun .empty
      [first', second']
  by_cases heq : NockchainTx.Canonical.V1.seedNoun second' =
      NockchainTx.Canonical.V1.seedNoun first'
  · simp [NockchainTx.Canonical.V1.ZTree.gasSet?,
      NockchainTx.Canonical.V1.ZTree.putSet?, heq]
  · cases hgor : NockchainTx.Tip5.gorTip?
        (NockchainTx.Canonical.V1.seedNoun second')
        (NockchainTx.Canonical.V1.seedNoun first') with
    | none =>
        simp [NockchainTx.Canonical.V1.ZTree.gasSet?,
          NockchainTx.Canonical.V1.ZTree.putSet?, heq, hgor]
    | some goesLeft =>
        cases hmor : NockchainTx.Tip5.morTip?
            (NockchainTx.Canonical.V1.seedNoun first')
            (NockchainTx.Canonical.V1.seedNoun second') with
        | none =>
            cases goesLeft <;>
              simp [NockchainTx.Canonical.V1.ZTree.gasSet?,
                NockchainTx.Canonical.V1.ZTree.putSet?, heq, hgor, hmor]
        | some staysRoot =>
            cases staysRoot with
            | false =>
                have hgorReverse := NockchainTx.Tip5.gorTip?_swap_of_ne
                  (NockchainTx.Canonical.V1.seedNoun second')
                  (NockchainTx.Canonical.V1.seedNoun first') goesLeft heq hgor
                have hmorReverse := NockchainTx.Tip5.morTip?_swap_of_ne
                  (NockchainTx.Canonical.V1.seedNoun first')
                  (NockchainTx.Canonical.V1.seedNoun second') false (Ne.symm heq) hmor
                cases goesLeft <;>
                  simp [NockchainTx.Canonical.V1.ZTree.gasSet?,
                    NockchainTx.Canonical.V1.ZTree.putSet?, heq, hgor, hmor,
                    hgorReverse, hmorReverse]
            | true =>
                cases goesLeft <;>
                  simp [NockchainTx.Canonical.V1.ZTree.gasSet?,
                    NockchainTx.Canonical.V1.ZTree.putSet?, heq, hgor, hmor]

theorem derivedSourceHash_duplicate_interleaved (first second : Seed)
    (source : Option Source) :
    derivedSourceHash? [first, second, { first with outputSource := source }] =
      derivedSourceHash? [first, second] := by
  simp [derivedSourceHash?, canonicalNormalizedSeeds_duplicate_interleaved first second source]

theorem semanticDerivedSourceHash_two_commute (first second : NockchainTx.V1.Seed) :
    semanticDerivedSourceHash [first, second] = semanticDerivedSourceHash [second, first] := by
  cases hfirst : seedFromSemantic? first with
  | none => simp [semanticDerivedSourceHash, semanticDerivedSourceHash?, hfirst]
  | some firstCanonical =>
      cases hsecond : seedFromSemantic? second with
      | none => simp [semanticDerivedSourceHash, semanticDerivedSourceHash?, hfirst, hsecond]
      | some secondCanonical =>
          simp [semanticDerivedSourceHash, semanticDerivedSourceHash?, hfirst, hsecond,
            derivedSourceHash_two_commute firstCanonical secondCanonical]

theorem semanticDerivedSourceHash_duplicate_source_invariant (seed : NockchainTx.V1.Seed)
    (firstSource secondSource : Option Source) :
    semanticDerivedSourceHash
        [{ seed with outputSource := firstSource }, { seed with outputSource := secondSource }] =
      semanticDerivedSourceHash [seed] := by
  cases hdata : noteDataFromSemantic? seed.noteData with
  | none =>
      simp [semanticDerivedSourceHash, semanticDerivedSourceHash?, seedFromSemantic?, hdata]
  | some data =>
      let canonical : Seed :=
        { outputSource := seed.outputSource
          lockRoot := seed.lockRoot
          noteData := data
          gift := seed.gift
          parentHash := seed.parentHash }
      have hcanonical := congrArg (fun result => result.getD 0)
        (derivedSourceHash_duplicate_source_invariant canonical firstSource secondSource)
      simpa [semanticDerivedSourceHash, semanticDerivedSourceHash?, seedFromSemantic?, hdata,
        canonical] using hcanonical

/-- Semantic source hashing ignores an arbitrary nonempty family of declared source variants of
    the same contribution, not merely a fixed pair. -/
theorem semanticDerivedSourceHash_source_variants (seed : NockchainTx.V1.Seed)
    (source : Option Source) (sources : List (Option Source)) :
    semanticDerivedSourceHash
        ((source :: sources).map fun item => { seed with outputSource := item }) =
      semanticDerivedSourceHash [seed] := by
  cases hdata : noteDataFromSemantic? seed.noteData with
  | none =>
      simp [semanticDerivedSourceHash, semanticDerivedSourceHash?, seedFromSemantic?, hdata]
  | some data =>
      let canonical : Seed :=
        { outputSource := seed.outputSource
          lockRoot := seed.lockRoot
          noteData := data
          gift := seed.gift
          parentHash := seed.parentHash }
      have hsources : List.mapM seedFromSemantic?
            (sources.map fun item => { seed with outputSource := item }) =
          some (sources.map fun item => { canonical with outputSource := item }) := by
        induction sources with
        | nil => rfl
        | cons item sources ih =>
            simp [seedFromSemantic?, hdata, ih, canonical]
      have hcanonical := congrArg (fun result => result.getD 0)
        (derivedSourceHash_source_variants canonical source sources)
      simpa [semanticDerivedSourceHash, semanticDerivedSourceHash?, seedFromSemantic?, hdata,
        hsources, canonical] using hcanonical

theorem semanticDerivedSourceHash_duplicate_interleaved
    (first second : NockchainTx.V1.Seed) (source : Option Source) :
    semanticDerivedSourceHash [first, second, { first with outputSource := source }] =
      semanticDerivedSourceHash [first, second] := by
  cases hfirst : noteDataFromSemantic? first.noteData with
  | none =>
      simp [semanticDerivedSourceHash, semanticDerivedSourceHash?, seedFromSemantic?, hfirst]
  | some firstData =>
      cases hsecond : noteDataFromSemantic? second.noteData with
      | none =>
          simp [semanticDerivedSourceHash, semanticDerivedSourceHash?, seedFromSemantic?, hfirst,
            hsecond]
      | some secondData =>
          let firstCanonical : Seed :=
            { outputSource := first.outputSource
              lockRoot := first.lockRoot
              noteData := firstData
              gift := first.gift
              parentHash := first.parentHash }
          let secondCanonical : Seed :=
            { outputSource := second.outputSource
              lockRoot := second.lockRoot
              noteData := secondData
              gift := second.gift
              parentHash := second.parentHash }
          have hcanonical := congrArg (fun result => result.getD 0)
            (derivedSourceHash_duplicate_interleaved firstCanonical secondCanonical source)
          simpa [semanticDerivedSourceHash, semanticDerivedSourceHash?, seedFromSemantic?, hfirst,
            hsecond, firstCanonical, secondCanonical] using hcanonical

/-- The universal root-class theorem instantiated with the concrete normalization, z-set, TIP5,
    and source-name operation. -/
theorem buildOutputs_per_root_concrete_source (params : NockchainTx.V1.Parameters)
    (height : NockchainTx.V1.PageNumber) (tx : NockchainTx.V1.RawTx)
    (output : NockchainTx.V1.Output)
    (houtput : output ∈ NockchainTx.V1.buildOutputs
      (withConcreteDerivedSourceHash params) height tx) :
    output.note.name.sourceHash = semanticDerivedSourceHash
      ((tx.allSeeds.filter fun seed => seed.lockRoot == output.rawLockRoot).map
        NockchainTx.V1.Seed.normalized) := by
  exact (NockchainTx.V1.buildOutputs_per_root_derivation
    (withConcreteDerivedSourceHash params) height tx output houtput).2.2

/-! ### Spend-1 signing digest -/

theorem spend0_spend1_signature_digest_agree
    (signature : LegacySignature) (witness : Witness) (seeds : Seeds) (fee : Nat) :
    spend0SignatureDigest? { signature, seeds, fee } =
      spend1SignatureDigest? { witness, seeds, fee } := by
  rfl

/-- The legacy stub hashable intentionally omits its axis, matching the pinned consensus form. -/
theorem lockMerkleProof_stub_ignores_axis
    (spendCondition : SpendCondition) (firstAxis secondAxis : Nat) (proof : MerkleProof) :
    lockMerkleProofHashable? (.stub spendCondition firstAxis proof) =
      lockMerkleProofHashable? (.stub spendCondition secondAxis proof) := by
  rfl

/-- Consensus seed hashing deliberately omits the optional output-source constraint. -/
theorem seedHashable_ignores_outputSource (seed : Seed) (source : Option Source) :
    seedHashable? { seed with outputSource := source } = seedHashable? seed := by
  rfl

/-- The transaction identifier is recomputed from version and spends, never trusted from the
    serialized `id` field. -/
theorem rawTxDigest_ignores_stored_id (raw : RawTx) (id : Digest) :
    rawTxDigest? { raw with id := id } = rawTxDigest? raw := by
  rfl

end Tip5Tx
end NockchainTx

