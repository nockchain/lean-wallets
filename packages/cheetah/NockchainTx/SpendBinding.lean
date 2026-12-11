/-
# What a signed spend guarantees

A `%1` spend's signature covers its seeds and fee (`sig-hash:spend-1`), not the rest of the
transaction.  Whoever assembles the transaction may therefore place a signed spend beside spends
of their own.  This module states what the signer can still rely on in any accepted transaction:

* every seed's gift reaches an output locked to that seed's lock root, and that output is recorded
  in the ledger (`process_ok_seed_delivered`);
* the output's note data and name are *not* fixed by the signature: seeds from other spends at the
  same lock root are merged in, and a later seed's note-data entry wins
  (`buildOutputs_two_spends_duplicate_key_right_bias`);
* a seed that declares `output-source` fixes the output it joins: acceptance forces the declared
  source to be the source derived from every seed at that lock root
  (`process_ok_pinned_seed_source`), and with the concrete TIP5 derivation two accepted
  transactions carrying the same pinned seed have the same set of seeds at that root unless TIP5
  collides (`concrete_pinned_seed_fixes_output`).

The last point is what the wallet's deposit pinning relies on (`WalletPin`).
-/
-- Modified from the original: the definition `semanticSourceHash` moved into NockchainTx/SpendBindingDefs.lean, which this file imports.

import NockchainTx.SpendBindingDefs
import NockchainTx.CurrentV1
import NockchainTx.SourceHashDefinedness

namespace NockchainTx
namespace V1

/-! ## Acceptance-level guarantees -/

theorem RawTx.mem_allSeeds {tx : RawTx} {spend : Spend} {seed : Seed}
    (hspend : spend ∈ tx.spends) (hseed : seed ∈ spend.seeds) : seed ∈ tx.allSeeds := by
  simp only [RawTx.allSeeds, List.mem_flatMap]
  exact ⟨spend, hspend, hseed⟩

/-- Every output of an accepted transaction satisfies the `output-source` constraints of the
    seeds it merged (`validate:output`, `tx-engine-1.hoon:1392-1414` at `cbd9298f`). -/
theorem process_ok_sourceConstraintsHold (params : Parameters) (state next : State)
    (tx : RawTx) (hprocess : process params state tx = .ok next) :
    ∀ output ∈ buildOutputs params state.height tx,
      output.sourceConstraintsHold params = true := by
  unfold process at hprocess
  cases hstructure : validateStructure params tx with
  | error reason => simp [hstructure] at hprocess
  | ok _ =>
      simp only [hstructure] at hprocess
      by_cases hall :
          (buildOutputs params state.height tx).all (Output.sourceConstraintsHold params) = true
      · intro output hmem
        exact List.all_eq_true.1 hall output hmem
      · simp [hall] at hprocess

/-- **Gifts reach their lock roots.**  In an accepted transaction, each seed of each spend is
    merged into the one output whose lock root is the seed's own; that output carries at least the
    seed's gift, its name commits to that lock root, and it is recorded in the resulting ledger.
    Whoever assembled the transaction cannot move a signed gift to a different lock root. -/
theorem process_ok_seed_delivered (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next)
    {spend : Spend} (hspend : spend ∈ tx.spends) {seed : Seed} (hseed : seed ∈ spend.seeds) :
    ∃ output ∈ buildOutputs params state.height tx,
      output.rawLockRoot = seed.lockRoot ∧ seed ∈ output.seeds ∧
        seed.gift ≤ output.note.assets ∧
        output.note.name.lockRoot = params.nameFirstHash seed.lockRoot ∧
        next.ledger.lookup output.note.name = some output.note := by
  have hall := RawTx.mem_allSeeds hspend hseed
  have hroot : seed.lockRoot ∈ (buildOutputs params state.height tx).map Output.rawLockRoot :=
    (buildOutputs_rawLockRoot_mem_iff params state.height tx seed.lockRoot).2
      (List.mem_map.2 ⟨seed, hall, rfl⟩)
  obtain ⟨output, hmem, hraw⟩ := List.mem_map.1 hroot
  have hin : seed ∈ output.seeds := by
    rw [buildOutputs_output_seeds_eq_filter params state.height tx output hmem]
    simp [hall, hraw]
  refine ⟨output, hmem, hraw, hin, ?_, ?_, ?_⟩
  · rw [(buildOutputs_aggregates params state.height tx output hmem).1]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨seed, hin, rfl⟩)
  · rw [(buildOutputs_per_root_derivation params state.height tx output hmem).2.1, hraw]
  · exact process_ok_output_present params state next tx output hmem hprocess

/-- **A pin binds the output's source.**  If an accepted transaction contains a seed that
    declares `output-source = source`, the declared source hashes to the source that
    `build-outputs` derives from every seed paying that seed's lock root, across all spends. -/
theorem process_ok_pinned_seed_source (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next)
    {spend : Spend} (hspend : spend ∈ tx.spends) {seed : Seed} (hseed : seed ∈ spend.seeds)
    {source : Source} (hpin : seed.outputSource = some source) :
    params.sourceHash source =
      params.derivedSourceHash
        ((tx.allSeeds.filter fun other => other.lockRoot == seed.lockRoot).map
          Seed.normalized) := by
  obtain ⟨output, hmem, hraw, hin, -, -, -⟩ :=
    process_ok_seed_delivered params state next tx hprocess hspend hseed
  have hsource := process_ok_sourceConstraintsHold params state next tx hprocess output hmem
  unfold Output.sourceConstraintsHold at hsource
  have hseedOk := List.all_eq_true.1 hsource seed hin
  simp only [hpin, beq_iff_eq] at hseedOk
  rw [hseedOk, (buildOutputs_per_root_derivation params state.height tx output hmem).2.2, hraw]

end V1

/-! ## The concrete source derivation is injective unless TIP5 collides -/

namespace Tip5Tx

open Nock
open Tip5
open NockchainTx.Canonical.V1 (seedNoun seedNoun_injective)

/-- A concrete primitive call. Leaf and pair calls are distinct domains: a collision between
    them is also relevant to the encoding's binding. Cached digests are not hash calls. -/
inductive HashQuery where
  | leaf (noun : Noun)
  | pair (left right : Digest)
deriving DecidableEq, Repr

def HashQuery.hash : HashQuery → Digest
  | .leaf noun => hashNoun noun
  | .pair left right => hashTenDigest left right

/-- The finite primitive-call transcript of a hashable expression, including intermediate
    pair calls. Expanded encodings below expose hashes otherwise hidden behind cached digests. -/
def _root_.NockchainTx.Tip5.Hashable.queries : Hashable → List HashQuery
  | .leaf noun => [.leaf noun]
  | .digest _ => []
  | .pair left right => .pair left.hash right.hash :: (left.queries ++ right.queries)

/-- Injectivity only on this finite transcript, never over the concrete hash's entire domain. -/
def NoCollisionOn (queries : List HashQuery) : Prop :=
  ∀ a ∈ queries, ∀ b ∈ queries, a.hash = b.hash → a = b

/-- A witness names two distinct calls actually present in the supplied transcript. -/
def CollisionOn (queries : List HashQuery) : Prop :=
  ∃ a ∈ queries, ∃ b ∈ queries, a ≠ b ∧ a.hash = b.hash

theorem collisionOn_iff_not_noCollisionOn (queries : List HashQuery) :
    CollisionOn queries ↔ ¬ NoCollisionOn queries := by
  classical
  simp only [CollisionOn, NoCollisionOn, not_forall, exists_prop]
  grind

theorem noCollisionOn_singleton (query : HashQuery) : NoCollisionOn [query] := by
  intro a ha b hb _
  simpa using (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm

def NoCollisionBetween (first second : Hashable) : Prop :=
  NoCollisionOn (first.queries ++ second.queries)

theorem NoCollisionBetween.mono {first second a b : Hashable}
    (h : NoCollisionBetween first second)
    (ha : ∀ q ∈ a.queries, q ∈ first.queries)
    (hb : ∀ q ∈ b.queries, q ∈ second.queries) : NoCollisionBetween a b := by
  intro q hq r hr heq
  apply h q _ r _ heq
  · rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (ha q hq)
    · exact List.mem_append_right _ (hb q hq)
  · rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (ha r hr)
    · exact List.mem_append_right _ (hb r hr)

theorem NoCollisionBetween.left {a b c d : Hashable}
    (h : NoCollisionBetween (.pair a b) (.pair c d)) : NoCollisionBetween a c := by
  apply h.mono <;> intro q hq <;> simp [Tip5.Hashable.queries, hq]

theorem NoCollisionBetween.right {a b c d : Hashable}
    (h : NoCollisionBetween (.pair a b) (.pair c d)) : NoCollisionBetween b d := by
  apply h.mono <;> intro q hq <;> simp [Tip5.Hashable.queries, hq]

theorem NoCollisionBetween.pair_injective {a b c d : Hashable}
    (h : NoCollisionBetween (.pair a b) (.pair c d))
    (heq : (.pair a b : Hashable).hash = (.pair c d : Hashable).hash) :
    a.hash = c.hash ∧ b.hash = d.hash := by
  have he := h (.pair a.hash b.hash) (by simp [Tip5.Hashable.queries])
    (.pair c.hash d.hash) (by simp [Tip5.Hashable.queries]) heq
  exact HashQuery.pair.inj he

theorem NoCollisionBetween.leaf_injective {a b : Noun}
    (h : NoCollisionBetween (.leaf a) (.leaf b))
    (heq : hashNoun a = hashNoun b) : a = b := by
  exact HashQuery.leaf.inj (h (.leaf a) (by simp [Tip5.Hashable.queries])
    (.leaf b) (by simp [Tip5.Hashable.queries]) heq)

theorem NoCollisionBetween.leaf_ne_pair {a : Noun} {b c : Hashable}
    (h : NoCollisionBetween (.leaf a) (.pair b c)) :
    hashNoun a ≠ (.pair b c : Hashable).hash := by
  intro heq
  have he := h (.leaf a) (by simp [Tip5.Hashable.queries])
    (.pair b.hash c.hash) (by simp [Tip5.Hashable.queries]) heq
  cases he

theorem NoCollisionBetween.symm {a b : Hashable} (h : NoCollisionBetween a b) :
    NoCollisionBetween b a := by
  intro q hq r hr heq
  exact h q (by simpa only [List.mem_append, or_comm] using hq)
    r (by simpa only [List.mem_append, or_comm] using hr) heq

@[simp] theorem hash_leaf (noun : Noun) : (Hashable.leaf noun).hash = hashNoun noun := rfl
@[simp] theorem hash_digest (digest : Digest) : (Hashable.digest digest).hash = digest := rfl
@[simp] theorem hash_pair (left right : Hashable) :
    (Hashable.pair left right).hash = hashTenDigest left.hash right.hash := rfl
@[simp] theorem ofNoun_atom (value : Nat) : Hashable.ofNoun (.atom value) = .leaf (.atom value) :=
  rfl
@[simp] theorem ofNoun_cell (left right : Noun) :
    Hashable.ofNoun (.cell left right) = .pair (Hashable.ofNoun left) (Hashable.ofNoun right) :=
  rfl
@[simp] theorem tuple_three (a b c : Hashable) : Hashable.tuple [a, b, c] = .pair a (.pair b c) :=
  rfl
@[simp] theorem tuple_four (a b c d : Hashable) :
    Hashable.tuple [a, b, c, d] = .pair a (.pair b (.pair c d)) := rfl

theorem ofNoun_hash_injective (first second : Noun)
    (hcf : NoCollisionBetween (.ofNoun first) (.ofNoun second))
    (h : (Hashable.ofNoun first).hash = (Hashable.ofNoun second).hash) : first = second := by
  induction first generalizing second with
  | atom x =>
      cases second with
      | atom y => exact hcf.leaf_injective h
      | cell left right => exact (hcf.leaf_ne_pair h).elim
  | cell left right left_ih right_ih =>
      cases second with
      | atom y => exact (hcf.symm.leaf_ne_pair h.symm).elim
      | cell left' right' =>
          obtain ⟨hl, hr⟩ := hcf.pair_injective h
          rw [left_ih left' hcf.left hl, right_ih right' hcf.right hr]

theorem noteDataHashable_hash_injective (first second : NoteData)
    (hcf : NoCollisionBetween (noteDataHashable first) (noteDataHashable second))
    (h : (noteDataHashable first).hash = (noteDataHashable second).hash) : first = second := by
  induction first generalizing second with
  | empty =>
      cases second with
      | empty => rfl
      | node entry left right => exact (hcf.leaf_ne_pair h).elim
  | node entry left right left_ih right_ih =>
      obtain ⟨key, value⟩ := entry
      cases second with
      | empty => exact (hcf.symm.leaf_ne_pair h.symm).elim
      | node entry' left' right' =>
          obtain ⟨key', value'⟩ := entry'
          obtain ⟨hentry, hchildren⟩ := hcf.pair_injective h
          obtain ⟨hkey, hvalue⟩ := hcf.left.pair_injective hentry
          obtain ⟨hleft, hright⟩ := hcf.right.pair_injective hchildren
          have hk := Noun.atom.inj (hcf.left.left.leaf_injective hkey)
          rw [hk, ofNoun_hash_injective value value' hcf.left.right hvalue,
            left_ih left' hcf.right.left hleft, right_ih right' hcf.right.right hright]

theorem Hashable.hash?_eq_some {value : Hashable} {digest : Digest}
    (h : value.hash? = some digest) : value.hash = digest := by
  unfold Hashable.hash? at h
  split at h
  · exact Option.some.inj h
  · cases h

theorem seedHashable?_eq_some {seed : Seed} {hashable : Hashable}
    (h : seedHashable? seed = some hashable) :
    ∃ noteData, (noteDataHashable seed.noteData).hash? = some noteData ∧
      hashable = .tuple [.digest seed.lockRoot, .digest noteData, .leaf (.atom seed.gift),
        .digest seed.parentHash] := by
  cases hdata : (noteDataHashable seed.noteData).hash? with
  | none => simp [seedHashable?, hdata] at h
  | some noteData =>
      simp only [seedHashable?, hdata] at h
      exact ⟨noteData, rfl, (Option.some.inj h).symm⟩

/-- Expand the cached note-data digest so the binding transcript includes its primitive calls. -/
def seedBindingTree (seed : Seed) : Hashable :=
  .tuple [.digest seed.lockRoot, noteDataHashable seed.noteData,
    .leaf (.atom seed.gift), .digest seed.parentHash]

theorem seedBindingTree_hash {seed : Seed} {hashable : Hashable}
    (h : seedHashable? seed = some hashable) : (seedBindingTree seed).hash = hashable.hash := by
  obtain ⟨data, hdata, rfl⟩ := seedHashable?_eq_some h
  simp only [seedBindingTree, tuple_four, hash_pair, hash_digest, Hashable.hash?_eq_some hdata]

/-- Two seeds with the same seed hash agree on everything but their optional output source,
    provided there is no collision among the calls in these two expanded encodings. -/
theorem seedHashable?_hash_injective {first second : Seed}
    (hcf : NoCollisionBetween (seedBindingTree first) (seedBindingTree second))
    {firstHashable secondHashable : Hashable}
    (hfirst : seedHashable? first = some firstHashable)
    (hsecond : seedHashable? second = some secondHashable)
    (h : firstHashable.hash = secondHashable.hash) :
    first.normalized = second.normalized := by
  have he := (seedBindingTree_hash hfirst).trans (h.trans (seedBindingTree_hash hsecond).symm)
  obtain ⟨hroot, hrest⟩ := hcf.pair_injective he
  obtain ⟨hdata, hrest⟩ := hcf.right.pair_injective hrest
  obtain ⟨hgift, hparent⟩ := hcf.right.right.pair_injective hrest
  have hnoteData := noteDataHashable_hash_injective first.noteData second.noteData
    hcf.right.left hdata
  have hgift' := Noun.atom.inj (hcf.right.right.left.leaf_injective hgift)
  change first.lockRoot = second.lockRoot at hroot
  change first.parentHash = second.parentHash at hparent
  cases first
  cases second
  simp_all [NockchainTx.Canonical.V1.Seed.normalized]

/-- Every element of a seed tree has no output source. -/
def NormalizedTree : Seeds → Prop
  | .empty => True
  | .node seed left right =>
      seed.outputSource = none ∧ NormalizedTree left ∧ NormalizedTree right

theorem normalizedTree_of_hasKey :
    ∀ tree : Seeds,
      (∀ seed : Seed,
          NockchainTx.Canonical.V1.ZTree.HasKey seedNoun (seedNoun seed) tree →
            seed.outputSource = none) →
        NormalizedTree tree
  | .empty, _ => trivial
  | .node seed left right, h =>
      ⟨h seed (Or.inl rfl),
        normalizedTree_of_hasKey left fun other hother => h other (Or.inr (Or.inl hother)),
        normalizedTree_of_hasKey right fun other hother => h other (Or.inr (Or.inr hother))⟩

theorem Seed.normalized_self {seed : Seed} (h : seed.outputSource = none) :
    seed.normalized = seed := by
  cases seed
  simp_all [NockchainTx.Canonical.V1.Seed.normalized]

theorem seedsHashable?_node_eq_some {seed : Seed} {left right : Seeds} {hashable : Hashable}
    (h : seedsHashable? (.node seed left right) = some hashable) :
    ∃ seedH leftH rightH, seedHashable? seed = some seedH ∧ seedsHashable? left = some leftH ∧
      seedsHashable? right = some rightH ∧ hashable = .tuple [seedH, leftH, rightH] := by
  cases hseed : seedHashable? seed with
  | none => simp [seedsHashable?, hseed] at h
  | some seedH =>
      cases hleft : seedsHashable? left with
      | none => simp [seedsHashable?, hseed, hleft] at h
      | some leftH =>
          cases hright : seedsHashable? right with
          | none => simp [seedsHashable?, hseed, hleft, hright] at h
          | some rightH =>
              simp only [seedsHashable?, hseed, hleft, hright] at h
              exact ⟨seedH, leftH, rightH, rfl, rfl, rfl, (Option.some.inj h).symm⟩

/-- Every nested seed and note-data hash is expanded; no queried call hides behind a digest. -/
def seedsBindingTree : Seeds → Hashable
  | .empty => .leaf (.atom 0)
  | .node seed left right => .tuple [seedBindingTree seed, seedsBindingTree left, seedsBindingTree right]

theorem seedsBindingTree_hash {seeds : Seeds} {hashable : Hashable}
    (h : seedsHashable? seeds = some hashable) : (seedsBindingTree seeds).hash = hashable.hash := by
  induction seeds generalizing hashable with
  | empty => simpa [seedsHashable?, seedsBindingTree] using congrArg Tip5.Hashable.hash (Option.some.inj h)
  | node seed left right ihl ihr =>
      obtain ⟨seedH, leftH, rightH, hs, hl, hr, rfl⟩ := seedsHashable?_node_eq_some h
      simp only [seedsBindingTree, tuple_three, hash_pair, seedBindingTree_hash hs, ihl hl, ihr hr]

theorem seedsHashable?_hash_injective :
    ∀ (first second : Seeds) (firstHashable secondHashable : Hashable),
      NoCollisionBetween (seedsBindingTree first) (seedsBindingTree second) →
      NormalizedTree first → NormalizedTree second →
      seedsHashable? first = some firstHashable →
      seedsHashable? second = some secondHashable →
      firstHashable.hash = secondHashable.hash → first = second
  | .empty, .empty, _, _, _, _, _, _, _, _ => rfl
  | .empty, .node _ _ _, _, _, hcf, _, _, hfirst, hsecond, h => by
      exact (hcf.leaf_ne_pair
        ((seedsBindingTree_hash hfirst).trans (h.trans (seedsBindingTree_hash hsecond).symm))).elim
  | .node _ _ _, .empty, _, _, hcf, _, _, hfirst, hsecond, h => by
      exact (hcf.symm.leaf_ne_pair
        ((seedsBindingTree_hash hsecond).trans (h.symm.trans (seedsBindingTree_hash hfirst).symm))).elim
  | .node seed left right, .node seed' left' right', _, _,
      hcf, hnorm, hnorm', hfirst, hsecond, h => by
      have he := (seedsBindingTree_hash hfirst).trans (h.trans (seedsBindingTree_hash hsecond).symm)
      obtain ⟨seedH, leftH, rightH, hseedH, hleftH, hrightH, _⟩ :=
        seedsHashable?_node_eq_some hfirst
      obtain ⟨seedH', leftH', rightH', hseedH', hleftH', hrightH', _⟩ :=
        seedsHashable?_node_eq_some hsecond
      obtain ⟨hseed, hchildren⟩ := hcf.pair_injective he
      obtain ⟨hleft, hright⟩ := hcf.right.pair_injective hchildren
      have hs := (seedBindingTree_hash hseedH).symm.trans
        (hseed.trans (seedBindingTree_hash hseedH'))
      have hsame := seedHashable?_hash_injective hcf.left hseedH hseedH' hs
      rw [Seed.normalized_self hnorm.1, Seed.normalized_self hnorm'.1] at hsame
      rw [hsame,
        seedsHashable?_hash_injective left left' leftH leftH' hcf.right.left
          hnorm.2.1 hnorm'.2.1 hleftH hleftH'
          ((seedsBindingTree_hash hleftH).symm.trans (hleft.trans (seedsBindingTree_hash hleftH'))),
        seedsHashable?_hash_injective right right' rightH rightH' hcf.right.right
          hnorm.2.2 hnorm'.2.2 hrightH hrightH'
          ((seedsBindingTree_hash hrightH).symm.trans (hright.trans (seedsBindingTree_hash hrightH')))]

/-- The exact noncoinbase source-name encoding, with its seed-set digest expanded. -/
def sourceBindingTree (seeds : Seeds) : Hashable :=
  .tuple [.leaf (.atom 0), .pair (seedsBindingTree seeds) (.leaf (.atom 1)), .leaf (.atom 0)]

/-- The transcript is computed from the two particular canonical seed collections. Undefined
    derivations remain separate premises of the binding theorem. -/
def SourceCollisionFree (first second : List Seed) : Prop :=
  ∀ firstTree secondTree,
    canonicalNormalizedSeeds? first = some firstTree →
    canonicalNormalizedSeeds? second = some secondTree →
    NoCollisionBetween (sourceBindingTree firstTree) (sourceBindingTree secondTree)

/-- A primitive collision inside the two source derivations, not an existential collision
    elsewhere in the hash's domain. -/
def SourceCollision (first second : List Seed) : Prop :=
  ∃ firstTree secondTree,
    canonicalNormalizedSeeds? first = some firstTree ∧
    canonicalNormalizedSeeds? second = some secondTree ∧
    CollisionOn ((sourceBindingTree firstTree).queries ++ (sourceBindingTree secondTree).queries)

theorem sourceCollision_iff_not_sourceCollisionFree (first second : List Seed) :
    SourceCollision first second ↔ ¬ SourceCollisionFree first second := by
  classical
  simp only [SourceCollision, SourceCollisionFree, not_forall, exists_prop]
  simp only [NoCollisionBetween, collisionOn_iff_not_noCollisionOn]

theorem sourceBindingTree_hash {seeds : Seeds} {hashable : Hashable} {setDigest digest : Digest}
    (hs : seedsHashable? seeds = some hashable) (hh : hashable.hash? = some setDigest)
    (hd : derivedSourceNameDigest? setDigest = some digest) :
    (sourceBindingTree seeds).hash = digest := by
  simp only [derivedSourceNameDigest?, sourceNameDigest?] at hd
  have he := Hashable.hash?_eq_some hd
  simpa only [sourceBindingTree, sourceHashable, tuple_three, hash_pair, hash_leaf, hash_digest,
    seedsBindingTree_hash hs, Hashable.hash?_eq_some hh, Bool.false_eq_true, if_false] using he

theorem canonicalNormalizedSeeds?_normalizedTree {seeds : List Seed} {tree : Seeds}
    (h : canonicalNormalizedSeeds? seeds = some tree) : NormalizedTree tree := by
  apply normalizedTree_of_hasKey
  intro seed hkey
  have hmem := (NockchainTx.Canonical.V1.ZTree.gasSet?_empty_hasKey seedNoun
    (seeds.map NockchainTx.Canonical.V1.Seed.normalized) (seedNoun seed) tree h).1 hkey
  obtain ⟨other, hother, hnoun⟩ := List.mem_map.1 hmem
  obtain ⟨original, -, rfl⟩ := List.mem_map.1 hother
  rw [← seedNoun_injective hnoun]
  rfl

theorem mem_normalized_iff_hasKey {seeds : List Seed} {tree : Seeds}
    (h : canonicalNormalizedSeeds? seeds = some tree) (seed : Seed) :
    seed ∈ seeds.map NockchainTx.Canonical.V1.Seed.normalized ↔
      NockchainTx.Canonical.V1.ZTree.HasKey seedNoun (seedNoun seed) tree := by
  rw [NockchainTx.Canonical.V1.ZTree.gasSet?_empty_hasKey seedNoun
    (seeds.map NockchainTx.Canonical.V1.Seed.normalized) (seedNoun seed) tree h]
  constructor
  · intro hmem
    exact List.mem_map.2 ⟨seed, hmem, rfl⟩
  · intro hmem
    obtain ⟨other, hother, hnoun⟩ := List.mem_map.1 hmem
    rwa [← seedNoun_injective hnoun]

theorem derivedSourceHash?_eq_some {seeds : List Seed} {digest : Digest}
    (h : derivedSourceHash? seeds = some digest) :
    ∃ tree seedSet setDigest, canonicalNormalizedSeeds? seeds = some tree ∧
      seedsHashable? tree = some seedSet ∧ seedSet.hash? = some setDigest ∧
      derivedSourceNameDigest? setDigest = some digest := by
  cases htree : canonicalNormalizedSeeds? seeds with
  | none => simp [derivedSourceHash?, htree] at h
  | some tree =>
      cases hset : seedsHashable? tree with
      | none => simp [derivedSourceHash?, htree, hset] at h
      | some seedSet =>
          cases hdigest : seedSet.hash? with
          | none => simp [derivedSourceHash?, htree, hset, hdigest] at h
          | some setDigest =>
              simp [derivedSourceHash?, htree, hset, hdigest] at h
              exact ⟨tree, seedSet, setDigest, rfl, hset, hdigest, h⟩

/-- **Equal source digests mean equal seed sets**, conditional only on the finite transcripts
    of these two derivations. Order and repetition are irrelevant, as in the Hoon z-set. -/
theorem derivedSourceHash?_same_seeds {first second : List Seed}
    (hcf : SourceCollisionFree first second) {digest : Digest}
    (hfirst : derivedSourceHash? first = some digest)
    (hsecond : derivedSourceHash? second = some digest) (seed : Seed) :
    seed ∈ first.map NockchainTx.Canonical.V1.Seed.normalized ↔
      seed ∈ second.map NockchainTx.Canonical.V1.Seed.normalized := by
  obtain ⟨firstTree, firstH, firstSet, hfirstTree, hfirstH, hfirstDigest, hfirstName⟩ :=
    derivedSourceHash?_eq_some hfirst
  obtain ⟨secondTree, secondH, secondSet, hsecondTree, hsecondH, hsecondDigest, hsecondName⟩ :=
    derivedSourceHash?_eq_some hsecond
  have hc := hcf firstTree secondTree hfirstTree hsecondTree
  have he := (sourceBindingTree_hash hfirstH hfirstDigest hfirstName).trans
    (sourceBindingTree_hash hsecondH hsecondDigest hsecondName).symm
  have hrest := (hc.pair_injective he).2
  have hsource := (hc.right.pair_injective hrest).1
  have hset := (hc.right.left.pair_injective hsource).1
  have htree : firstTree = secondTree :=
    seedsHashable?_hash_injective firstTree secondTree firstH secondH hc.right.left.left
      (canonicalNormalizedSeeds?_normalizedTree hfirstTree)
      (canonicalNormalizedSeeds?_normalizedTree hsecondTree) hfirstH hsecondH
      ((seedsBindingTree_hash hfirstH).symm.trans (hset.trans (seedsBindingTree_hash hsecondH)))
  rw [mem_normalized_iff_hasKey hfirstTree, mem_normalized_iff_hasKey hsecondTree, htree]

/-- An actual binding failure exposes distinct primitive calls with equal digests in the two
    source transcripts. No collision-freedom hypothesis is needed for this reduction. -/
theorem derivedSourceHash?_same_seeds_or_collision {first second : List Seed} {digest : Digest}
    (hfirst : derivedSourceHash? first = some digest)
    (hsecond : derivedSourceHash? second = some digest) :
    (∀ seed : Seed, seed ∈ first.map NockchainTx.Canonical.V1.Seed.normalized ↔
      seed ∈ second.map NockchainTx.Canonical.V1.Seed.normalized) ∨ SourceCollision first second := by
  classical
  by_cases hc : SourceCollisionFree first second
  · exact Or.inl (derivedSourceHash?_same_seeds hc hfirst hsecond)
  · exact Or.inr ((sourceCollision_iff_not_sourceCollisionFree first second).mpr hc)

/-! ## Concrete source parameters -/

-- `semanticSourceHash` moved to NockchainTx/SpendBindingDefs.lean (Mathlib-free def module; see NOTICE).

/-- The transaction parameters with both source operations concrete. -/
def withConcreteSourceHashes (params : NockchainTx.V1.Parameters) :
    NockchainTx.V1.Parameters :=
  { params with derivedSourceHash := semanticDerivedSourceHash, sourceHash := semanticSourceHash }

/-- The canonical seed-set digest `hash:seeds` that `build-outputs` computes before naming an
    output, and that the wallet's deposit pin computes from the same seeds. -/
def seedSetDigest? (seeds : List NockchainTx.V1.Seed) : Option Digest := do
  let canonical ← seeds.mapM seedFromSemantic?
  let tree ← canonicalNormalizedSeeds? canonical
  let hashable ← seedsHashable? tree
  hashable.hash?

theorem semanticDerivedSourceHash?_eq_bind (seeds : List NockchainTx.V1.Seed) :
    semanticDerivedSourceHash? seeds = (seedSetDigest? seeds).bind derivedSourceNameDigest? := by
  cases hcanonical : seeds.mapM seedFromSemantic? with
  | none => simp [semanticDerivedSourceHash?, seedSetDigest?, hcanonical]
  | some canonical =>
      cases htree : canonicalNormalizedSeeds? canonical with
      | none =>
          simp [semanticDerivedSourceHash?, seedSetDigest?, derivedSourceHash?, hcanonical, htree]
      | some tree =>
          cases hset : seedsHashable? tree with
          | none =>
              simp [semanticDerivedSourceHash?, seedSetDigest?, derivedSourceHash?, hcanonical,
                htree, hset]
          | some hashable =>
              simp [semanticDerivedSourceHash?, seedSetDigest?, derivedSourceHash?, hcanonical,
                htree, hset]

theorem semanticDerivedSourceHash?_eq_some {seeds : List NockchainTx.V1.Seed} {digest : Digest}
    (h : semanticDerivedSourceHash? seeds = some digest) :
    ∃ canonical, seeds.mapM seedFromSemantic? = some canonical ∧
      derivedSourceHash? canonical = some digest := by
  cases hcanonical : seeds.mapM seedFromSemantic? with
  | none => simp [semanticDerivedSourceHash?, hcanonical] at h
  | some canonical =>
      simp [semanticDerivedSourceHash?, hcanonical] at h
      exact ⟨canonical, rfl, h⟩

/-- Collision freedom restricted to the two root-specific source transcripts. The semantic
    projection and canonicalization must succeed before a transcript is compared. -/
def RootCollisionFree (first second : NockchainTx.V1.RawTx) (root : Digest) : Prop :=
  ∀ firstCanonical secondCanonical,
    ((first.allSeeds.filter fun seed => seed.lockRoot == root).map
      NockchainTx.V1.Seed.normalized).mapM seedFromSemantic? = some firstCanonical →
    ((second.allSeeds.filter fun seed => seed.lockRoot == root).map
      NockchainTx.V1.Seed.normalized).mapM seedFromSemantic? = some secondCanonical →
    SourceCollisionFree firstCanonical secondCanonical

def RootCollision (first second : NockchainTx.V1.RawTx) (root : Digest) : Prop :=
  ∃ firstCanonical secondCanonical,
    ((first.allSeeds.filter fun seed => seed.lockRoot == root).map
      NockchainTx.V1.Seed.normalized).mapM seedFromSemantic? = some firstCanonical ∧
    ((second.allSeeds.filter fun seed => seed.lockRoot == root).map
      NockchainTx.V1.Seed.normalized).mapM seedFromSemantic? = some secondCanonical ∧
    SourceCollision firstCanonical secondCanonical

theorem rootCollision_iff_not_rootCollisionFree (first second : NockchainTx.V1.RawTx)
    (root : Digest) : RootCollision first second root ↔ ¬ RootCollisionFree first second root := by
  classical
  simp only [RootCollision, RootCollisionFree, not_forall, exists_prop,
    sourceCollision_iff_not_sourceCollisionFree]

/-- **A pin fixes the output's seeds (concrete).**  Two accepted transactions, possibly in
    different states, that both contain a seed declaring `output-source = source` have the same
    canonical seeds at that seed's lock root, once output sources are stripped, unless TIP5
    collides. Under `SourceHashConfig`, acceptance supplies concrete derivation at both roots;
    no per-transaction definedness premise remains. -/
theorem concrete_pinned_seed_fixes_output
    (params : NockchainTx.V1.Parameters) (hconfig : SourceHashConfig params)
    {firstState firstNext secondState secondNext : NockchainTx.V1.State}
    {firstTx secondTx : NockchainTx.V1.RawTx}
    (hfirst : NockchainTx.V1.process (withConcreteSourceHashes params) firstState firstTx =
      .ok firstNext)
    (hsecond : NockchainTx.V1.process (withConcreteSourceHashes params) secondState secondTx =
      .ok secondNext)
    {firstSpend secondSpend : NockchainTx.V1.Spend} {seed : NockchainTx.V1.Seed}
    (hcf : RootCollisionFree firstTx secondTx seed.lockRoot)
    (hfirstSpend : firstSpend ∈ firstTx.spends) (hfirstSeed : seed ∈ firstSpend.seeds)
    (hsecondSpend : secondSpend ∈ secondTx.spends) (hsecondSeed : seed ∈ secondSpend.seeds)
    {source : Source} (hpin : seed.outputSource = some source) :
    ∃ firstCanonical secondCanonical,
      ((firstTx.allSeeds.filter fun other => other.lockRoot == seed.lockRoot).map
        NockchainTx.V1.Seed.normalized).mapM seedFromSemantic? = some firstCanonical ∧
      ((secondTx.allSeeds.filter fun other => other.lockRoot == seed.lockRoot).map
        NockchainTx.V1.Seed.normalized).mapM seedFromSemantic? = some secondCanonical ∧
      ∀ canonicalSeed : Seed,
        canonicalSeed ∈ firstCanonical.map NockchainTx.Canonical.V1.Seed.normalized ↔
          canonicalSeed ∈ secondCanonical.map NockchainTx.Canonical.V1.Seed.normalized := by
  obtain ⟨firstDigest, hfirstDefined⟩ := process_ok_sourceHash_defined
    (withConcreteSourceHashes params) hconfig firstState firstNext firstTx hfirst seed.lockRoot
  obtain ⟨secondDigest, hsecondDefined⟩ := process_ok_sourceHash_defined
    (withConcreteSourceHashes params) hconfig secondState secondNext secondTx hsecond seed.lockRoot
  have hfirstSource := NockchainTx.V1.process_ok_pinned_seed_source _ _ _ _ hfirst hfirstSpend
    hfirstSeed hpin
  have hsecondSource := NockchainTx.V1.process_ok_pinned_seed_source _ _ _ _ hsecond
    hsecondSpend hsecondSeed hpin
  simp only [withConcreteSourceHashes, semanticDerivedSourceHash, hfirstDefined,
    hsecondDefined, Option.getD_some] at hfirstSource hsecondSource
  have hdigest : firstDigest = secondDigest := hfirstSource.symm.trans hsecondSource
  subst hdigest
  obtain ⟨firstCanonical, hfirstCanonical, hfirstHash⟩ :=
    semanticDerivedSourceHash?_eq_some hfirstDefined
  obtain ⟨secondCanonical, hsecondCanonical, hsecondHash⟩ :=
    semanticDerivedSourceHash?_eq_some hsecondDefined
  exact ⟨firstCanonical, secondCanonical, hfirstCanonical, hsecondCanonical,
    derivedSourceHash?_same_seeds
      (hcf firstCanonical secondCanonical hfirstCanonical hsecondCanonical) hfirstHash hsecondHash⟩

/-- A failed pin-binding claim yields a collision in these two source transcripts. -/
theorem concrete_pinned_seed_fixes_output_or_collision
    (params : NockchainTx.V1.Parameters) (hconfig : SourceHashConfig params)
    {firstState firstNext secondState secondNext : NockchainTx.V1.State}
    {firstTx secondTx : NockchainTx.V1.RawTx}
    (hfirst : NockchainTx.V1.process (withConcreteSourceHashes params) firstState firstTx =
      .ok firstNext)
    (hsecond : NockchainTx.V1.process (withConcreteSourceHashes params) secondState secondTx =
      .ok secondNext)
    {firstSpend secondSpend : NockchainTx.V1.Spend} {seed : NockchainTx.V1.Seed}
    (hfirstSpend : firstSpend ∈ firstTx.spends) (hfirstSeed : seed ∈ firstSpend.seeds)
    (hsecondSpend : secondSpend ∈ secondTx.spends) (hsecondSeed : seed ∈ secondSpend.seeds)
    {source : Source} (hpin : seed.outputSource = some source) :
    (∃ firstCanonical secondCanonical,
      ((firstTx.allSeeds.filter fun other => other.lockRoot == seed.lockRoot).map
        NockchainTx.V1.Seed.normalized).mapM seedFromSemantic? = some firstCanonical ∧
      ((secondTx.allSeeds.filter fun other => other.lockRoot == seed.lockRoot).map
        NockchainTx.V1.Seed.normalized).mapM seedFromSemantic? = some secondCanonical ∧
      ∀ canonicalSeed : Seed,
        canonicalSeed ∈ firstCanonical.map NockchainTx.Canonical.V1.Seed.normalized ↔
          canonicalSeed ∈ secondCanonical.map NockchainTx.Canonical.V1.Seed.normalized) ∨
      RootCollision firstTx secondTx seed.lockRoot := by
  classical
  by_cases hc : RootCollisionFree firstTx secondTx seed.lockRoot
  · exact Or.inl (concrete_pinned_seed_fixes_output params hconfig hfirst hsecond hc
      hfirstSpend hfirstSeed hsecondSpend hsecondSeed hpin)
  · exact Or.inr ((rootCollision_iff_not_rootCollisionFree firstTx secondTx seed.lockRoot).mpr hc)

/-! ## Regression boundaries for the scoped collision contract -/

private def paddedAtom (x : Nat) : List Nat :=
  (List.range 10).map fun i =>
    if i < 2 then montify (([1,x] : List Nat).getD i 0)
    else if i = 2 then montOne else 0

private theorem padded_alias : paddedAtom 0 = paddedAtom prime := by
  have hm : montify prime = montify 0 := by simp [montify]
  simp [paddedAtom, List.range_succ, hm]

theorem hashNoun_atom_zero_eq_prime : hashNoun (.atom 0) = hashNoun (.atom prime) := by
  unfold hashNoun
  simp only [nounLeaves, nounDyck, List.length_cons, List.length_nil,
    List.append_nil]
  unfold hashVarlen
  simp only [List.length_cons, List.length_nil, rate, Nat.reduceAdd, Nat.reduceDiv,
    Nat.reduceMul]
  conv_lhs =>
    arg 1
    arg 2
    arg 2
    arg 1
    ext state blockIndex
    arg 2
    arg 2
    arg 2
    change paddedAtom 0
    rw [padded_alias]
  conv_rhs =>
    arg 1
    arg 2
    arg 2
    arg 1
    ext state blockIndex
    arg 2
    arg 2
    arg 2
    change paddedAtom prime

/-- Regression for the removed global assumption: field reduction aliases two distinct atoms.
    The second atom is rejected by the checked consensus input domain. -/
theorem not_global_atom_hash_injective :
    ¬ (∀ x y : Nat, hashNoun (.atom x) = hashNoun (.atom y) → x = y) := by
  intro h
  have hz := h 0 prime hashNoun_atom_zero_eq_prime
  exact (by decide : (0 : Nat) ≠ prime) hz

theorem collisionOn_zero_prime : CollisionOn [.leaf (.atom 0), .leaf (.atom prime)] := by
  refine ⟨.leaf (.atom 0), by simp, .leaf (.atom prime), by simp, ?_, hashNoun_atom_zero_eq_prime⟩
  intro he
  have hz := Noun.atom.inj (HashQuery.leaf.inj he)
  exact (by decide : (0 : Nat) ≠ prime) hz

theorem noCollisionOn_zero_prime_rejected :
    ¬ NoCollisionOn [.leaf (.atom 0), .leaf (.atom prime)] :=
  (collisionOn_iff_not_noCollisionOn _).mp collisionOn_zero_prime

/-- The scoped condition is satisfiable even though collisions exist elsewhere. Repeating a
    call is harmless; two different inputs with equal outputs constitute a collision. -/
theorem noCollisionBetween_leaf_self (noun : Noun) :
    NoCollisionBetween (.leaf noun) (.leaf noun) := by
  intro a ha b hb _
  simp only [Tip5.Hashable.queries, List.mem_append, List.mem_singleton, or_self] at ha hb
  exact ha.trans hb.symm

/-- The expanded seed transcript retains calls hidden by the implementation's note-data cache. -/
theorem seedBindingTree_covers_noteData (seed : Seed) (query : HashQuery)
    (h : query ∈ (noteDataHashable seed.noteData).queries) :
    query ∈ (seedBindingTree seed).queries := by
  simp [seedBindingTree, Hashable.tuple, Tip5.Hashable.queries, h]

end Tip5Tx

/-! ## The wallet's deposit pin

A transcription of `+pin-deposit-sources` from `hoon/apps/wallet/lib/tx-builder.hoon`
over the semantic transaction model.  Spend and seed order are the model's list order;
Hoon traverses `z-map` and `z-set` order instead, which only changes which duplicate root is
order; Hoon traverses `z-map` and `z-set` order instead, which only changes which duplicate root is
listed first and the order of the seeds hashed, and the hash canonicalizes that set. -/

namespace WalletPin

open NockchainTx.V1

/-- The `%bridge` note-data key, the cord `'bridge'`. -/
def bridgeKey : NoteDataKey := 0x656764697262

/-- `(~(get z-by note-data) key)`. -/
def entry? (data : NoteData) (key : NoteDataKey) : Option Nock.Noun :=
  (data.find? fun entry => entry.key == key).map (·.value)

def allSeeds (spends : List Spend) : List Seed := spends.flatMap (·.seeds)

/-- The lock roots of seeds that carry a `%bridge` entry, without repeats. -/
def depositRoots (spends : List Spend) : List Digest :=
  ((allSeeds spends).filterMap fun seed =>
    if (entry? seed.noteData bridgeKey).isSome then some seed.lockRoot else none).dedup

/-- The seeds paying `root`, across every spend (`skim all-seeds`). -/
def mergedAt (spends : List Spend) (root : Digest) : List Seed :=
  (allSeeds spends).filter fun seed => seed.lockRoot == root

/-- The source for one deposit root: every seed paying that root must carry the same `%bridge`
    entry (or the wallet refuses the transaction), and the source is the seed-set digest of those
    seeds with output sources stripped. -/
def sourceFor? (spends : List Spend) (root : Digest) : Option Source :=
  match (mergedAt spends root).map fun seed => entry? seed.noteData bridgeKey with
  | [] => none
  | first :: rest =>
      if rest.all (· == first) then
        (Tip5Tx.seedSetDigest? ((mergedAt spends root).map Seed.normalized)).map fun digest =>
          { hash := digest, isCoinbase := false }
      else none

def pinSeed (sources : List (Digest × Source)) (seed : Seed) : Seed :=
  { seed with outputSource := sources.lookup seed.lockRoot }

/-- `+pin-deposit-sources`.  `none` is the wallet refusing to build the transaction. -/
def pin? (spends : List Spend) : Option (List Spend) :=
  match depositRoots spends with
  | [] => some spends
  | root :: roots => do
      let sources ← (root :: roots).mapM fun root => (sourceFor? spends root).map (root, ·)
      return spends.map fun spend => { spend with seeds := spend.seeds.map (pinSeed sources) }

theorem pinSeed_lockRoot (sources : List (Digest × Source)) (seed : Seed) :
    (pinSeed sources seed).lockRoot = seed.lockRoot := rfl

theorem pinSeed_normalized (sources : List (Digest × Source)) (seed : Seed) :
    (pinSeed sources seed).normalized = seed.normalized := rfl

theorem allSeeds_pinned (sources : List (Digest × Source)) (spends : List Spend) :
    allSeeds (spends.map fun spend => { spend with seeds := spend.seeds.map (pinSeed sources) }) =
      (allSeeds spends).map (pinSeed sources) := by
  induction spends with
  | nil => rfl
  | cons spend spends ih =>
      simp only [allSeeds, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
      rw [ih]

theorem filter_pinned_normalized (sources : List (Digest × Source)) (seeds : List Seed)
    (root : Digest) :
    ((seeds.map (pinSeed sources)).filter fun seed => seed.lockRoot == root).map
        Seed.normalized =
      (seeds.filter fun seed => seed.lockRoot == root).map Seed.normalized := by
  induction seeds with
  | nil => rfl
  | cons seed seeds ih =>
      by_cases hroot : seed.lockRoot = root
      · simp [pinSeed_lockRoot, hroot, ih, pinSeed_normalized]
      · simp [pinSeed_lockRoot, hroot, ih]

theorem mapM_sources_lookup {spends : List Spend} :
    ∀ (roots : List Digest) (sources : List (Digest × Source)),
      roots.mapM (fun root => (sourceFor? spends root).map (root, ·)) = some sources →
      ∀ root source, sources.lookup root = some source → sourceFor? spends root = some source
  | [], sources, h, root, source, hlookup => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      simp at hlookup
  | first :: rest, sources, h, root, source, hlookup => by
      rw [List.mapM_cons] at h
      cases hfirst : sourceFor? spends first with
      | none => simp [hfirst] at h
      | some firstSource =>
          cases hrest : rest.mapM (fun root => (sourceFor? spends root).map (root, ·)) with
          | none => simp [hfirst, hrest] at h
          | some restSources =>
              simp [hfirst, hrest] at h
              subst h
              by_cases hroot : root = first
              · subst hroot
                simp [List.lookup] at hlookup
                rw [hfirst, hlookup]
              · have hne : (root == first) = false := by simpa using hroot
                simp only [List.lookup, hne] at hlookup
                exact mapM_sources_lookup rest restSources hrest root source hlookup

theorem sourceFor?_eq_some {spends : List Spend} {root : Digest} {source : Source}
    (h : sourceFor? spends root = some source) :
    ∃ digest, Tip5Tx.seedSetDigest? ((mergedAt spends root).map Seed.normalized) =
          some digest ∧
      source = { hash := digest, isCoinbase := false } := by
  unfold sourceFor? at h
  split at h
  · cases h
  · split at h
    · obtain ⟨digest, hdigest, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨digest, hdigest, rfl⟩
    · cases h

/-- **The wallet's pins always pass.**  When `+pin-deposit-sources` succeeds on seeds that start
    without output sources (the wallet builds every seed with `output-source=~`), every output of
    the resulting transaction satisfies `validate:output`'s source check, whatever the number and
    order of spends.  A pinned wallet deposit is never rejected for its own pins. -/
theorem pin?_sourceConstraintsHold (params : Parameters) (height : PageNumber)
    {spends pinned : List Spend}
    (hfresh : ∀ seed ∈ allSeeds spends, seed.outputSource = none)
    (hpin : pin? spends = some pinned) (id : Digest) :
    ∀ output ∈ buildOutputs (Tip5Tx.withConcreteSourceHashes params) height
        { id, spends := pinned },
      output.sourceConstraintsHold (Tip5Tx.withConcreteSourceHashes params) = true := by
  intro output houtput
  have hseeds := buildOutputs_output_seeds_eq_filter _ height _ output houtput
  have hname := (buildOutputs_per_root_derivation _ height _ output houtput).2.2
  unfold Output.sourceConstraintsHold
  rw [List.all_eq_true]
  intro seed hseed
  rw [hseeds, List.mem_filter] at hseed
  obtain ⟨hmem, hroot⟩ := hseed
  have hroot : seed.lockRoot = output.rawLockRoot := by simpa using hroot
  unfold pin? at hpin
  split at hpin
  · -- no deposit: the wallet leaves every seed as built
    simp only [Option.some.injEq] at hpin
    subst hpin
    have hnone : seed.outputSource = none := hfresh seed (by simpa [allSeeds, RawTx.allSeeds]
      using hmem)
    simp [hnone]
  · rename_i root roots _
    cases hsources :
        (root :: roots).mapM (fun root => (sourceFor? spends root).map (root, ·)) with
    | none => simp [hsources] at hpin
    | some sources =>
        simp [hsources] at hpin
        subst hpin
        have hall : RawTx.allSeeds { id, spends := spends.map fun spend =>
            { spend with seeds := spend.seeds.map (pinSeed sources) } } =
              (allSeeds spends).map (pinSeed sources) := allSeeds_pinned sources spends
        rw [hall] at hmem hname
        obtain ⟨original, horiginal, rfl⟩ := List.mem_map.1 hmem
        cases hsource : sources.lookup original.lockRoot with
        | none => simp [pinSeed, hsource]
        | some source =>
            have hfound := mapM_sources_lookup (root :: roots) sources hsources
              original.lockRoot source hsource
            obtain ⟨digest, hdigest, rfl⟩ := sourceFor?_eq_some hfound
            rw [pinSeed_lockRoot] at hroot
            rw [filter_pinned_normalized, ← hroot] at hname
            change Tip5Tx.seedSetDigest? ((mergedAt spends original.lockRoot).map
              Seed.normalized) = some digest at hdigest
            unfold mergedAt at hdigest
            simp only [pinSeed, hsource, beq_iff_eq]
            rw [hname]
            simp only [Tip5Tx.withConcreteSourceHashes, Tip5Tx.semanticSourceHash,
              Tip5Tx.semanticDerivedSourceHash, Tip5Tx.semanticDerivedSourceHash?_eq_bind,
              hdigest, Option.bind_some, Tip5Tx.derivedSourceNameDigest?]

/-- The pin changes nothing but output sources: every spend keeps its input, authorization, fee,
    and seeds, and each seed keeps its lock root, note data, gift, and parent hash. -/
theorem pin?_only_sets_sources {spends pinned : List Spend} (hpin : pin? spends = some pinned) :
    pinned.map (fun spend => { spend with seeds := spend.seeds.map Seed.normalized }) =
      spends.map (fun spend => { spend with seeds := spend.seeds.map Seed.normalized }) := by
  unfold pin? at hpin
  split at hpin
  · simp only [Option.some.injEq] at hpin
    subst hpin
    rfl
  · rename_i root roots _
    cases hsources :
        (root :: roots).mapM (fun root => (sourceFor? spends root).map (root, ·)) with
    | none => simp [hsources] at hpin
    | some sources =>
        simp [hsources] at hpin
        subst hpin
        simp only [List.map_map]
        congr 1
        funext spend
        simp only [Function.comp_apply, List.map_map]
        congr 1

theorem mapM_none_of_mem {α β : Type} {f : α → Option β} :
    ∀ {items : List α} {item : α}, item ∈ items → f item = none → items.mapM f = none
  | first :: rest, item, hmem, hnone => by
      rw [List.mapM_cons]
      rcases List.mem_cons.1 hmem with rfl | hrest
      · simp [hnone]
      · cases hfirst : f first with
        | none => simp
        | some value => simp [mapM_none_of_mem hrest hnone]

/-- **The wallet refuses a mixed deposit output.**  If a seed carrying a `%bridge` entry and
    another seed paying the same lock root disagree on that entry (including when the other seed
    has none), the wallet builds no transaction. -/
theorem pin?_none_of_mixed {spends : List Spend} {tagged other : Seed}
    (htagged : tagged ∈ allSeeds spends) (hother : other ∈ allSeeds spends)
    (hroot : other.lockRoot = tagged.lockRoot)
    (hentry : (entry? tagged.noteData bridgeKey).isSome = true)
    (hdiffer : entry? other.noteData bridgeKey ≠ entry? tagged.noteData bridgeKey) :
    pin? spends = none := by
  have hdeposit : tagged.lockRoot ∈ depositRoots spends := by
    unfold depositRoots
    rw [List.mem_dedup, List.mem_filterMap]
    exact ⟨tagged, htagged, by simp [hentry]⟩
  have hsource : sourceFor? spends tagged.lockRoot = none := by
    unfold sourceFor?
    have htaggedMerged : tagged ∈ mergedAt spends tagged.lockRoot := by
      simp [mergedAt, htagged]
    have hotherMerged : other ∈ mergedAt spends tagged.lockRoot := by
      simp [mergedAt, hother, hroot]
    split
    · rfl
    · rename_i first rest hentries
      have htaggedEntry : entry? tagged.noteData bridgeKey ∈ first :: rest := by
        rw [← hentries]
        exact List.mem_map.2 ⟨tagged, htaggedMerged, rfl⟩
      have hotherEntry : entry? other.noteData bridgeKey ∈ first :: rest := by
        rw [← hentries]
        exact List.mem_map.2 ⟨other, hotherMerged, rfl⟩
      have hnotAll : rest.all (· == first) = false := by
        cases hall : rest.all (· == first) with
        | false => rfl
        | true =>
            exfalso
            have hall' : ∀ entry ∈ first :: rest, entry = first := by
              intro entry hentry'
              rcases List.mem_cons.1 hentry' with rfl | hrest
              · rfl
              · simpa using List.all_eq_true.1 hall entry hrest
            exact hdiffer ((hall' _ hotherEntry).trans (hall' _ htaggedEntry).symm)
      simp [hnotAll]
  unfold pin?
  split
  · rename_i hempty
    rw [hempty] at hdeposit
    simp at hdeposit
  · rename_i root roots hroots
    rw [hroots] at hdeposit
    rw [mapM_none_of_mem (f := fun root => (sourceFor? spends root).map (root, ·))
      hdeposit (by simp [hsource])]
    rfl

end WalletPin
end NockchainTx
