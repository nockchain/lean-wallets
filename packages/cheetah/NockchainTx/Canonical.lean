/-
# Canonical Nockchain transaction nouns

Typed projections for the byte-level mixed V0/V1 fixture boundary. `Nock.Jam` owns serialization;
this module recognizes V0/V1 notes, the V1 transaction, spend, witness, hashlock, seed, source,
name, z-tree, digest-keyed h-tree, accumulator, and result shapes justified by the pinned Hoon
schemas. It also provides exact decoders for
the cryptographic hash inputs retained as nouns by the semantic witness: lock-Merkle proofs, spend
conditions, pubkeys, and PKH signatures. Canonical z-map/set and h-map decoders additionally
enforce their Hoon `apt` search-order and heap-order predicates.
-/
-- Modified from the original: definitions moved into NockchainTx/CanonicalDefs.lean, which this file imports (`private` dropped on helper defs the proof module also uses); ported from Lean/Mathlib v4.31 to v4.35 (proof scripts only).

import NockchainTx.CanonicalDefs
import Nock.Jam
import NockchainTx.Tip5
import NockchainTx.LegacyV0

namespace NockchainTx.Canonical

open Nock

/-! ## Exact V1 transaction tree schema -/

namespace V1

open NockchainTx.V1

namespace ZTree

theorem tap_node (value : α) (left right : ZTree α) :
    (ZTree.node value left right).tap = right.tapAcc (value :: left.tap) := by
  rfl

theorem tapAcc_eq_tap_append (tree : ZTree α) (acc : List α) :
    tree.tapAcc acc = tree.tap ++ acc := by
  induction tree generalizing acc with
  | empty => rfl
  | node value left right left_ih right_ih =>
      change right.tapAcc (value :: left.tapAcc acc) =
        right.tapAcc (value :: left.tapAcc []) ++ acc
      rw [right_ih, right_ih, left_ih]
      rw [show left.tapAcc [] = left.tap from rfl]
      simp [List.append_assoc]

/-- Recursive noun-key membership agrees with membership in Hoon's consensus-significant `tap`
    traversal. -/
theorem hasKey_iff_mem_tap_map (valueNoun : α → Noun) (key : Noun) (tree : ZTree α) :
    HasKey valueNoun key tree ↔ key ∈ tree.tap.map valueNoun := by
  induction tree with
  | empty => simp only [HasKey, tap, tapAcc, List.map_nil, List.not_mem_nil]
  | node value left right left_ih right_ih =>
      rw [tap_node, tapAcc_eq_tap_append]
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      simp only [HasKey, left_ih, right_ih]
      aesop

theorem tapAcc_length (tree : ZTree α) (acc : List α) :
    (tree.tapAcc acc).length = tree.size + acc.length := by
  induction tree generalizing acc with
  | empty => simp [tapAcc, size]
  | node value left right left_ih right_ih =>
      simp only [tapAcc, right_ih, List.length_cons, left_ih, size]
      omega

theorem tap_length (tree : ZTree α) : tree.tap.length = tree.size := by
  simp [tap, tapAcc_length]

theorem nounWordCount_sub_repWordCount (payloadWords : α → Nat) (tree : ZTree α) :
    nounWordCount payloadWords tree = repWordCount payloadWords tree + tree.size := by
  simp [nounWordCount, repWordCount]
  omega

theorem toNoun_injective (valueNoun : α → Noun) (hvalue : Function.Injective valueNoun) :
    Function.Injective (toNoun valueNoun) := by
  intro first
  induction first with
  | empty =>
      intro second h
      cases second with
      | empty => rfl
      | node value left right => simp [toNoun] at h
  | node value left right left_ih right_ih =>
      intro second h
      cases second with
      | empty => simp [toNoun] at h
      | node secondValue secondLeft secondRight =>
          simp only [toNoun] at h
          injection h with hvalueNoun hbranches
          injection hbranches with hleft hright
          have hvalueEq := hvalue hvalueNoun
          have hleftEq := left_ih hleft
          have hrightEq := right_ih hright
          subst secondValue
          subst secondLeft
          subst secondRight
          rfl

theorem tapAcc_sum (weight : α → Nat) (tree : ZTree α) (acc : List α) :
    (tree.tapAcc acc |>.map weight).sum =
      (tree.tap.map weight).sum + (acc.map weight).sum := by
  induction tree generalizing acc with
  | empty => simp [tapAcc, tap]
  | node value left right left_ih right_ih =>
      change (List.map weight (right.tapAcc (value :: left.tapAcc acc))).sum =
        (List.map weight (right.tapAcc (value :: left.tapAcc []))).sum +
          (List.map weight acc).sum
      rw [right_ih, right_ih]
      simp only [List.map_cons, List.sum_cons]
      rw [left_ih, left_ih]
      simp only [List.map_nil, List.sum_nil, Nat.add_zero]
      omega

theorem nounWordCount_node (weight : α → Nat) (value : α) (left right : ZTree α) :
    nounWordCount weight (.node value left right) =
      weight value + nounWordCount weight left + nounWordCount weight right := by
  have htap :
      (List.map weight (ZTree.node value left right).tap).sum =
        (List.map weight right.tap).sum + weight value + (List.map weight left.tap).sum := by
    change (List.map weight (right.tapAcc (value :: left.tapAcc []))).sum = _
    rw [tapAcc_sum]
    simp only [List.map_cons, List.sum_cons]
    rw [tapAcc_sum]
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    omega
  change (List.map weight (ZTree.node value left right).tap).sum +
      (1 + left.size + right.size) + 1 =
    weight value + ((List.map weight left.tap).sum + left.size + 1) +
      ((List.map weight right.tap).sum + right.size + 1)
  rw [htap]
  omega

/-- Re-encoding preserves the exact noun leaf count used by `%0` input fees. -/
theorem toNoun_leaves (valueNoun : α → Noun) (tree : ZTree α) :
    (tree.toNoun valueNoun).leaves = tree.nounWordCount fun value => (valueNoun value).leaves := by
  induction tree with
  | empty => rfl
  | node value left right left_ih right_ih =>
      rw [toNoun, Noun.leaves, Noun.leaves, left_ih, right_ih, nounWordCount_node]
      omega

end ZTree

/-- Structural decoding is a left inverse of `toNoun` whenever it is a left inverse on payloads.
    Canonical `apt` ordering is deliberately a separate premise: the typed tree retains shape,
    but arbitrary inhabitants need not satisfy Hoon's search/heap ordering. -/
theorem ZTree.decode_toNoun (value? : Noun → Option α) (valueNoun : α → Noun)
    (payloadRoundtrip : ∀ value, value? (valueNoun value) = some value)
    (tree : ZTree α) : zTree? value? (tree.toNoun valueNoun) = some tree := by
  induction tree with
  | empty => simp [ZTree.toNoun, zTree?]
  | node value left right left_ih right_ih =>
      simp [ZTree.toNoun, zTree?, payloadRoundtrip, left_ih, right_ih]

/-- A successful structural decode re-encodes to the exact input noun whenever successful payload
    decodes preserve their input noun. -/
theorem ZTree.toNoun_of_decode (value? : Noun → Option α) (valueNoun : α → Noun)
    (payloadCanonical : ∀ noun value, value? noun = some value → valueNoun value = noun)
    (noun : Noun) (tree : ZTree α) (decoded : zTree? value? noun = some tree) :
    tree.toNoun valueNoun = noun := by
  induction tree generalizing noun with
  | empty =>
      cases noun with
      | atom n =>
          cases n with
          | zero => rfl
          | succ n => simp [zTree?] at decoded
      | cell payload branches =>
          cases branches with
          | atom n => simp [zTree?] at decoded
          | cell leftNoun rightNoun =>
              cases hpayload : value? payload with
              | none => simp [zTree?, hpayload] at decoded
              | some value =>
                  cases hleft : zTree? value? leftNoun with
                  | none => simp [zTree?, hpayload, hleft] at decoded
                  | some left =>
                      cases hright : zTree? value? rightNoun <;>
                        simp [zTree?, hpayload, hleft, hright] at decoded
  | node value left right left_ih right_ih =>
      cases noun with
      | atom n =>
          cases n <;> simp [zTree?] at decoded
      | cell payload branches =>
          cases branches with
          | atom n => simp [zTree?] at decoded
          | cell leftNoun rightNoun =>
              cases hpayload : value? payload with
              | none => simp [zTree?, hpayload] at decoded
              | some decodedValue =>
                  cases hleft : zTree? value? leftNoun with
                  | none => simp [zTree?, hpayload, hleft] at decoded
                  | some decodedLeft =>
                      cases hright : zTree? value? rightNoun with
                      | none => simp [zTree?, hpayload, hleft, hright] at decoded
                      | some decodedRight =>
                          simp [zTree?, hpayload, hleft, hright] at decoded
                          have hpayloadNoun :=
                            payloadCanonical payload decodedValue hpayload
                          rcases decoded with ⟨rfl, rfl, rfl⟩
                          rw [ZTree.toNoun, hpayloadNoun,
                            left_ih leftNoun hleft, right_ih rightNoun hright]

/-! ### Canonical z-tree ordering -/

private theorem strictOrder_order_true (order? : Noun → Noun → Option Bool)
    (left right : Noun) (h : strictOrder? order? left right = some true) :
    order? left right = some true := by
  cases horder : order? left right with
  | none => simp [strictOrder?, horder] at h
  | some result =>
      cases result with
      | false => simp [strictOrder?, horder] at h
      | true => rfl

private theorem strictOrder_ne (order? : Noun → Noun → Option Bool)
    (left right : Noun) (h : strictOrder? order? left right = some true) : left ≠ right := by
  intro heq
  subst right
  cases horder : order? left left <;> simp [strictOrder?, horder] at h

/-- The strict search order used by `apt:z-in` is transitive. -/
theorem strictGor_trans (left middle right : Noun)
    (hlm : strictOrder? NockchainTx.Tip5.gorTip? left middle = some true)
    (hmr : strictOrder? NockchainTx.Tip5.gorTip? middle right = some true) :
    strictOrder? NockchainTx.Tip5.gorTip? left right = some true := by
  have hgorLeft : NockchainTx.Tip5.gorTip? left middle = some true :=
    strictOrder_order_true _ _ _ hlm
  have hgorRight : NockchainTx.Tip5.gorTip? middle right = some true :=
    strictOrder_order_true _ _ _ hmr
  have hgor := NockchainTx.Tip5.gorTip?_trans left middle right hgorLeft hgorRight
  have hne : left ≠ right := by
    intro heq
    subst right
    have hneLeft : left ≠ middle := strictOrder_ne _ _ _ hlm
    have hswap := NockchainTx.Tip5.gorTip?_swap_of_ne left middle true hneLeft hgorLeft
    rw [hgorRight] at hswap
    simp at hswap
  simp [strictOrder?, hgor, hne]

/-- The strict priority order used by `apt:z-in` is transitive. -/
theorem strictMor_trans (left middle right : Noun)
    (hlm : strictOrder? NockchainTx.Tip5.morTip? left middle = some true)
    (hmr : strictOrder? NockchainTx.Tip5.morTip? middle right = some true) :
    strictOrder? NockchainTx.Tip5.morTip? left right = some true := by
  have hmorLeft : NockchainTx.Tip5.morTip? left middle = some true :=
    strictOrder_order_true _ _ _ hlm
  have hmorRight : NockchainTx.Tip5.morTip? middle right = some true :=
    strictOrder_order_true _ _ _ hmr
  have hmor := NockchainTx.Tip5.morTip?_trans left middle right hmorLeft hmorRight
  have hne : left ≠ right := by
    intro heq
    subst right
    have hneLeft : left ≠ middle := strictOrder_ne _ _ _ hlm
    have hswap := NockchainTx.Tip5.morTip?_swap_of_ne left middle true hneLeft hmorLeft
    rw [hmorRight] at hswap
    simp at hswap
  simp [strictOrder?, hmor, hne]

/-- Strict `gor-tip` order cannot hold in both directions. -/
theorem strictGor_asymm (left right : Noun)
    (forward : strictOrder? NockchainTx.Tip5.gorTip? left right = some true)
    (reverse : strictOrder? NockchainTx.Tip5.gorTip? right left = some true) : False := by
  have self := strictGor_trans left right left forward reverse
  exact (strictOrder_ne _ left left self) rfl

/-- Strict `mor-tip` priority cannot hold in both directions. -/
theorem strictMor_asymm (left right : Noun)
    (forward : strictOrder? NockchainTx.Tip5.morTip? left right = some true)
    (reverse : strictOrder? NockchainTx.Tip5.morTip? right left = some true) : False := by
  have self := strictMor_trans left right left forward reverse
  exact (strictOrder_ne _ left left self) rfl

theorem zMapApt?_sound (key? : Noun → Option κ) (value? : Noun → Option υ)
    (noun : Noun) (tree : ZMap κ υ) (decoded : zMapApt? key? value? noun = some tree) :
    zTreeApt? zMapKeyNoun? noun = some true := by
  cases aptResult : zTreeApt? zMapKeyNoun? noun with
  | none => simp [zMapApt?, aptResult] at decoded
  | some apt =>
      cases apt with
      | false => simp [zMapApt?, aptResult] at decoded
      | true => rfl

theorem zSetApt?_sound (value? : Noun → Option α) (noun : Noun) (tree : ZSet α)
    (decoded : zSetApt? value? noun = some tree) : zTreeApt? some noun = some true := by
  cases aptResult : zTreeApt? some noun with
  | none => simp [zSetApt?, aptResult] at decoded
  | some apt =>
      cases apt with
      | false => simp [zSetApt?, aptResult] at decoded
      | true => rfl

/-- A duplicate item in a direct child violates both strict search order and strict heap priority.
    This is the minimized malformed-tree witness used by the Rust differential test. -/
theorem zSetApt?_rejects_duplicate_left (value? : Noun → Option α) (key : Noun)
    (digest : Digest) (hashes : NockchainTx.Tip5.hashNoun? key = some digest) :
    zSetApt? value?
      (.cell key (.cell (.cell key (.cell (.atom 0) (.atom 0))) (.atom 0))) = none := by
  simp [zSetApt?, zTreeApt?, zTreeAptBounds?, zTreeRootKey?, strictOrder?,
    NockchainTx.Tip5.gorTip_self key digest hashes,
    NockchainTx.Tip5.morTip_self key digest hashes]

theorem zMapApt?_rejects_duplicate_left (key? : Noun → Option κ)
    (value? : Noun → Option υ) (key firstValue secondValue : Noun)
    (digest : Digest) (hashes : NockchainTx.Tip5.hashNoun? key = some digest) :
    zMapApt? key? value?
      (.cell (.cell key firstValue)
        (.cell
          (.cell (.cell key secondValue) (.cell (.atom 0) (.atom 0)))
          (.atom 0))) = none := by
  simp [zMapApt?, zTreeApt?, zTreeAptBounds?, zTreeRootKey?, zMapKeyNoun?, strictOrder?,
    NockchainTx.Tip5.gorTip_self key digest hashes,
    NockchainTx.Tip5.morTip_self key digest hashes]

namespace ZTree

/-- Typed validity plus the all-key lower and upper bounds represented by a raw recursive
    `apt:z-in` invocation. -/
def ValidTreapWithin (valueNoun : α → Noun) (lower upper : Option Noun)
    (tree : ZTree α) : Prop :=
  ValidTreap valueNoun tree ∧
  (∀ lowerKey, lower = some lowerKey → ∀ ⦃key⦄, HasKey valueNoun key tree →
    strictOrder? NockchainTx.Tip5.gorTip? lowerKey key = some true) ∧
  (∀ upperKey, upper = some upperKey → ∀ ⦃key⦄, HasKey valueNoun key tree →
    strictOrder? NockchainTx.Tip5.gorTip? key upperKey = some true)

private theorem optionAndSix_eq_true_iff (a b c d e f : Option Bool) :
    (do
      let a ← a
      let b ← b
      let c ← c
      let d ← d
      let e ← e
      let f ← f
      return a && b && c && d && e && f) = some true ↔
      a = some true ∧ b = some true ∧ c = some true ∧ d = some true ∧
        e = some true ∧ f = some true := by
  simp [Option.bind_eq_some_iff]

private theorem zTreeAptBounds?_toNoun_node_eq (valueNoun : α → Noun)
    (lower upper : Option Noun) (value : α) (left right : ZTree α) :
    zTreeAptBounds? some lower upper
        ((ZTree.node value left right).toNoun valueNoun) =
      (do
        let lowerOkay ← lowerBoundCheck? lower (valueNoun value)
        let upperOkay ← upperBoundCheck? upper (valueNoun value)
        let leftHeapOkay ← rootHeapCheck? valueNoun (valueNoun value) left
        let rightHeapOkay ← rootHeapCheck? valueNoun (valueNoun value) right
        let leftOkay ← zTreeAptBounds? some lower (some (valueNoun value))
          (left.toNoun valueNoun)
        let rightOkay ← zTreeAptBounds? some (some (valueNoun value)) upper
          (right.toNoun valueNoun)
        return lowerOkay && upperOkay && leftHeapOkay && rightHeapOkay && leftOkay && rightOkay) := by
  conv_lhs =>
    unfold ZTree.toNoun
    unfold zTreeAptBounds?
  cases lower <;> cases upper <;> cases left <;> cases right <;> rfl

private theorem zTreeAptBounds?_toNoun_node_iff (valueNoun : α → Noun)
    (lower upper : Option Noun) (value : α) (left right : ZTree α) :
    zTreeAptBounds? some lower upper
        ((ZTree.node value left right).toNoun valueNoun) = some true ↔
      lowerBoundCheck? lower (valueNoun value) = some true ∧
      upperBoundCheck? upper (valueNoun value) = some true ∧
      rootHeapCheck? valueNoun (valueNoun value) left = some true ∧
      rootHeapCheck? valueNoun (valueNoun value) right = some true ∧
      zTreeAptBounds? some lower (some (valueNoun value)) (left.toNoun valueNoun) =
        some true ∧
      zTreeAptBounds? some (some (valueNoun value)) upper (right.toNoun valueNoun) =
        some true := by
  rw [zTreeAptBounds?_toNoun_node_eq]
  exact optionAndSix_eq_true_iff _ _ _ _ _ _

private theorem heapOrdered_of_rootHeapCheck_of_valid (valueNoun : α → Noun)
    (root : Noun) (tree : ZTree α) (rootOkay : rootHeapCheck? valueNoun root tree = some true)
    (valid : ValidTreap valueNoun tree) (key : Noun) (present : HasKey valueNoun key tree) :
    strictOrder? NockchainTx.Tip5.morTip? root key = some true := by
  cases tree with
  | empty => simp [HasKey] at present
  | node value left right =>
      have direct : strictOrder? NockchainTx.Tip5.morTip? root (valueNoun value) =
          some true := by
        simpa [rootHeapCheck?] using rootOkay
      rcases valid with ⟨_, _, _, _, leftHeap, rightHeap⟩
      rcases present with hroot | hleft | hright
      · simpa [hroot] using direct
      · exact strictMor_trans root (valueNoun value) key direct (leftHeap hleft)
      · exact strictMor_trans root (valueNoun value) key direct (rightHeap hright)

private theorem rootHeapCheck_eq_true_of_heapOrdered (valueNoun : α → Noun)
    (root : Noun) (tree : ZTree α)
    (ordered : ∀ ⦃key⦄, HasKey valueNoun key tree →
      strictOrder? NockchainTx.Tip5.morTip? root key = some true) :
    rootHeapCheck? valueNoun root tree = some true := by
  cases tree with
  | empty => rfl
  | node value left right =>
      exact ordered (Or.inl rfl)

/-- On a canonical typed tree noun, the executable recursive bounds checker is equivalent to
    typed global search ordering, heap ordering, and the requested all-key bounds. -/
theorem zTreeAptBounds?_toNoun_eq_true_iff_validTreapWithin (valueNoun : α → Noun)
    (lower upper : Option Noun) (tree : ZTree α) :
    zTreeAptBounds? some lower upper (tree.toNoun valueNoun) = some true ↔
      ValidTreapWithin valueNoun lower upper tree := by
  induction tree generalizing lower upper with
  | empty =>
      simp [ZTree.toNoun, zTreeAptBounds?, ValidTreapWithin, ValidTreap, HasKey]
  | node value left right left_ih right_ih =>
      rw [zTreeAptBounds?_toNoun_node_iff]
      constructor
      · rintro ⟨lowerRoot, upperRoot, leftRootHeap, rightRootHeap, leftRaw, rightRaw⟩
        have leftWithin := (left_ih lower (some (valueNoun value))).mp leftRaw
        have rightWithin := (right_ih (some (valueNoun value)) upper).mp rightRaw
        rcases leftWithin with ⟨leftValid, leftLower, leftUpper⟩
        rcases rightWithin with ⟨rightValid, rightLower, rightUpper⟩
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨leftValid, rightValid, ?_, ?_, ?_, ?_⟩
          · intro key present
            exact leftUpper (valueNoun value) rfl present
          · intro key present
            exact rightLower (valueNoun value) rfl present
          · intro key present
            exact heapOrdered_of_rootHeapCheck_of_valid valueNoun (valueNoun value)
              left leftRootHeap leftValid key present
          · intro key present
            exact heapOrdered_of_rootHeapCheck_of_valid valueNoun (valueNoun value)
              right rightRootHeap rightValid key present
        · intro lowerKey hlower key present
          have lowerToRoot :
              strictOrder? NockchainTx.Tip5.gorTip? lowerKey (valueNoun value) = some true := by
            simpa [lowerBoundCheck?, hlower] using lowerRoot
          rcases present with hroot | hleft | hright
          · simpa [hroot] using lowerToRoot
          · exact leftLower lowerKey hlower hleft
          · exact strictGor_trans lowerKey (valueNoun value) key lowerToRoot
              (rightLower (valueNoun value) rfl hright)
        · intro upperKey hupper key present
          have rootToUpper :
              strictOrder? NockchainTx.Tip5.gorTip? (valueNoun value) upperKey = some true := by
            simpa [upperBoundCheck?, hupper] using upperRoot
          rcases present with hroot | hleft | hright
          · simpa [hroot] using rootToUpper
          · exact strictGor_trans key (valueNoun value) upperKey
              (leftUpper (valueNoun value) rfl hleft) rootToUpper
          · exact rightUpper upperKey hupper hright
      · rintro ⟨valid, lowerAll, upperAll⟩
        rcases valid with
          ⟨leftValid, rightValid, leftSearch, rightSearch, leftHeap, rightHeap⟩
        have lowerRoot : lowerBoundCheck? lower (valueNoun value) = some true := by
          cases lower with
          | none => rfl
          | some lowerKey => exact lowerAll lowerKey rfl (Or.inl rfl)
        have upperRoot : upperBoundCheck? upper (valueNoun value) = some true := by
          cases upper with
          | none => rfl
          | some upperKey => exact upperAll upperKey rfl (Or.inl rfl)
        have leftWithin : ValidTreapWithin valueNoun lower (some (valueNoun value)) left := by
          refine ⟨leftValid, ?_, ?_⟩
          · intro lowerKey hlower key present
            exact lowerAll lowerKey hlower (Or.inr (Or.inl present))
          · intro upperKey hupper key present
            cases hupper
            exact leftSearch present
        have rightWithin : ValidTreapWithin valueNoun (some (valueNoun value)) upper right := by
          refine ⟨rightValid, ?_, ?_⟩
          · intro lowerKey hlower key present
            cases hlower
            exact rightSearch present
          · intro upperKey hupper key present
            exact upperAll upperKey hupper (Or.inr (Or.inr present))
        exact ⟨lowerRoot, upperRoot,
          rootHeapCheck_eq_true_of_heapOrdered valueNoun (valueNoun value) left leftHeap,
          rootHeapCheck_eq_true_of_heapOrdered valueNoun (valueNoun value) right rightHeap,
          (left_ih lower (some (valueNoun value))).mpr leftWithin,
          (right_ih (some (valueNoun value)) upper).mpr rightWithin⟩

/-- The raw executable `apt:z-in` check accepts an encoded typed tree exactly when that tree
    satisfies the global `ValidTreap` invariant. -/
theorem zTreeApt?_toNoun_eq_true_iff_validTreap (valueNoun : α → Noun) (tree : ZTree α) :
    zTreeApt? some (tree.toNoun valueNoun) = some true ↔ ValidTreap valueNoun tree := by
  rw [show zTreeApt? some (tree.toNoun valueNoun) =
      zTreeAptBounds? some none none (tree.toNoun valueNoun) from rfl]
  rw [zTreeAptBounds?_toNoun_eq_true_iff_validTreapWithin]
  simp [ValidTreapWithin]

/-- Every raw noun accepted by the checked z-set decoder yields a typed globally valid treap,
    provided successful payload decoding preserves the exact consensus noun. -/
theorem zSetApt?_validTreap (value? : Noun → Option α) (valueNoun : α → Noun)
    (payloadCanonical : ∀ noun value, value? noun = some value → valueNoun value = noun)
    (noun : Noun) (tree : ZSet α) (decoded : zSetApt? value? noun = some tree) :
    tree.ValidTreap valueNoun := by
  have apt := zSetApt?_sound value? noun tree decoded
  have structural : zTree? value? noun = some tree := by
    simpa [zSetApt?, zSet?, apt] using decoded
  have canonical := ZTree.toNoun_of_decode value? valueNoun payloadCanonical noun tree structural
  apply (zTreeApt?_toNoun_eq_true_iff_validTreap valueNoun tree).mp
  simpa [canonical] using apt

/-- A typed valid treap with round-tripping payloads is accepted unchanged by the checked z-set
    decoder. -/
theorem zSetApt?_toNoun (value? : Noun → Option α) (valueNoun : α → Noun)
    (payloadRoundtrip : ∀ value, value? (valueNoun value) = some value)
    (tree : ZSet α) (valid : tree.ValidTreap valueNoun) :
    zSetApt? value? (tree.toNoun valueNoun) = some tree := by
  have apt := (zTreeApt?_toNoun_eq_true_iff_validTreap valueNoun tree).mpr valid
  have structural := ZTree.decode_toNoun value? valueNoun payloadRoundtrip tree
  simp [zSetApt?, zSet?, apt, structural]

/-- Successful insertion adds exactly the requested noun key and retains every old key.  Tree
    rotations affect shape but not extensional set membership. -/
theorem putSet?_hasKey (valueNoun : α → Noun) (value : α) (query : Noun)
    (tree result : ZTree α) (inserted : tree.putSet? valueNoun value = some result) :
    HasKey valueNoun query result ↔
      query = valueNoun value ∨ HasKey valueNoun query tree := by
  induction tree generalizing result with
  | empty =>
      simp [putSet?] at inserted
      subst result
      simp [HasKey]
  | node current left right left_ih right_ih =>
      by_cases hequal : valueNoun value = valueNoun current
      · simp [putSet?, hequal] at inserted
        subst result
        simp [HasKey, hequal]
      · cases hgor : NockchainTx.Tip5.gorTip? (valueNoun value) (valueNoun current) with
        | none => simp [putSet?, hequal, hgor] at inserted
        | some goLeft =>
            cases goLeft with
            | false =>
                cases hrecursive : right.putSet? valueNoun value with
                | none => simp [putSet?, hequal, hgor, hrecursive] at inserted
                | some child =>
                    cases child with
                    | empty => simp [putSet?, hequal, hgor, hrecursive] at inserted
                    | node child childLeft childRight =>
                        cases hmor : NockchainTx.Tip5.morTip?
                            (valueNoun current) (valueNoun child) with
                        | none =>
                            simp [putSet?, hequal, hgor, hrecursive, hmor] at inserted
                        | some keepRoot =>
                            cases keepRoot <;>
                              simp [putSet?, hequal, hgor, hrecursive, hmor] at inserted
                            all_goals
                              subst result
                              have hkeys := right_ih
                                (.node child childLeft childRight) hrecursive
                              simp only [HasKey] at hkeys ⊢
                              aesop

            | true =>
                cases hrecursive : left.putSet? valueNoun value with
                | none => simp [putSet?, hequal, hgor, hrecursive] at inserted
                | some child =>
                    cases child with
                    | empty => simp [putSet?, hequal, hgor, hrecursive] at inserted
                    | node child childLeft childRight =>
                        cases hmor : NockchainTx.Tip5.morTip?
                            (valueNoun current) (valueNoun child) with
                        | none =>
                            simp [putSet?, hequal, hgor, hrecursive, hmor] at inserted
                        | some keepRoot =>
                            cases keepRoot <;>
                              simp [putSet?, hequal, hgor, hrecursive, hmor] at inserted
                            all_goals
                              subst result
                              have hkeys := left_ih
                                (.node child childLeft childRight) hrecursive
                              simp only [HasKey] at hkeys ⊢
                              aesop

private theorem strictGor_of_true_of_ne (left right : Noun)
    (horder : NockchainTx.Tip5.gorTip? left right = some true) (hne : left ≠ right) :
    strictOrder? NockchainTx.Tip5.gorTip? left right = some true := by
  simp [strictOrder?, horder, hne]

private theorem strictGor_reverse_of_false_of_ne (left right : Noun)
    (horder : NockchainTx.Tip5.gorTip? left right = some false) (hne : left ≠ right) :
    strictOrder? NockchainTx.Tip5.gorTip? right left = some true := by
  have hreverse := NockchainTx.Tip5.gorTip?_swap_of_ne left right false hne horder
  simp [strictOrder?, hreverse, Ne.symm hne]

private theorem strictMor_of_true_of_ne (left right : Noun)
    (horder : NockchainTx.Tip5.morTip? left right = some true) (hne : left ≠ right) :
    strictOrder? NockchainTx.Tip5.morTip? left right = some true := by
  simp [strictOrder?, horder, hne]

private theorem strictMor_reverse_of_false_of_ne (left right : Noun)
    (horder : NockchainTx.Tip5.morTip? left right = some false) (hne : left ≠ right) :
    strictOrder? NockchainTx.Tip5.morTip? right left = some true := by
  have hreverse := NockchainTx.Tip5.morTip?_swap_of_ne left right false hne horder
  simp [strictOrder?, hreverse, Ne.symm hne]

/-- In the global-descendant formulation, a valid root has strictly better priority than every
    other key in its tree. -/
theorem ValidTreap.rootHeap_of_hasKey_ne (valueNoun : α → Noun) (value : α)
    (left right : ZTree α) (valid : ValidTreap valueNoun (.node value left right))
    (key : Noun) (present : HasKey valueNoun key (.node value left right))
    (different : key ≠ valueNoun value) :
    strictOrder? NockchainTx.Tip5.morTip? (valueNoun value) key = some true := by
  rcases valid with ⟨_, _, _, _, leftHeap, rightHeap⟩
  rcases present with hroot | hleft | hright
  · exact False.elim (different hroot)
  · exact leftHeap hleft
  · exact rightHeap hright

/-- A valid treap is canonical extensionally: two valid trees with the same consensus noun-key
    membership have identical encoded shape. No injectivity assumption on the Lean payload type is
    needed because z-set equality and serialization are defined on `valueNoun`. -/
theorem ValidTreap.toNoun_eq_of_hasKey_iff (valueNoun : α → Noun)
    (first second : ZTree α) (firstValid : ValidTreap valueNoun first)
    (secondValid : ValidTreap valueNoun second)
    (sameKeys : ∀ key, HasKey valueNoun key first ↔ HasKey valueNoun key second) :
    first.toNoun valueNoun = second.toNoun valueNoun := by
  induction first generalizing second with
  | empty =>
      cases second with
      | empty => rfl
      | node value left right =>
          have present : HasKey valueNoun (valueNoun value) (.node value left right) :=
            Or.inl rfl
          have := (sameKeys (valueNoun value)).mpr present
          simp [HasKey] at this
  | node firstValue firstLeft firstRight left_ih right_ih =>
      cases second with
      | empty =>
          have present : HasKey valueNoun (valueNoun firstValue)
              (.node firstValue firstLeft firstRight) := Or.inl rfl
          have := (sameKeys (valueNoun firstValue)).mp present
          simp [HasKey] at this
      | node secondValue secondLeft secondRight =>
          have secondRootInFirst : HasKey valueNoun (valueNoun secondValue)
              (.node firstValue firstLeft firstRight) :=
            (sameKeys (valueNoun secondValue)).mpr (Or.inl rfl)
          have firstRootInSecond : HasKey valueNoun (valueNoun firstValue)
              (.node secondValue secondLeft secondRight) :=
            (sameKeys (valueNoun firstValue)).mp (Or.inl rfl)
          have rootNounEq : valueNoun firstValue = valueNoun secondValue := by
            by_contra hdifferent
            have firstBeforeSecond :=
              ValidTreap.rootHeap_of_hasKey_ne valueNoun firstValue firstLeft firstRight
                firstValid (valueNoun secondValue) secondRootInFirst (Ne.symm hdifferent)
            have secondBeforeFirst :=
              ValidTreap.rootHeap_of_hasKey_ne valueNoun secondValue secondLeft secondRight
                secondValid (valueNoun firstValue) firstRootInSecond hdifferent
            exact strictMor_asymm (valueNoun firstValue) (valueNoun secondValue)
              firstBeforeSecond secondBeforeFirst
          rcases firstValid with
            ⟨firstLeftValid, firstRightValid, firstLeftSearch, firstRightSearch,
              _, _⟩
          rcases secondValid with
            ⟨secondLeftValid, secondRightValid, secondLeftSearch, secondRightSearch,
              _, _⟩
          have sameLeftKeys (key : Noun) :
              HasKey valueNoun key firstLeft ↔ HasKey valueNoun key secondLeft := by
            constructor
            · intro present
              have inSecond := (sameKeys key).mp (Or.inr (Or.inl present))
              rcases inSecond with atRoot | inLeft | inRight
              · have different := strictOrder_ne _ _ _ (firstLeftSearch present)
                exact False.elim (different (atRoot.trans rootNounEq.symm))
              · exact inLeft
              · have reverse : strictOrder? NockchainTx.Tip5.gorTip?
                    (valueNoun firstValue) key = some true := by
                  simpa [rootNounEq] using secondRightSearch inRight
                exact False.elim (strictGor_asymm key (valueNoun firstValue)
                  (firstLeftSearch present) reverse)
            · intro present
              have inFirst := (sameKeys key).mpr (Or.inr (Or.inl present))
              rcases inFirst with atRoot | inLeft | inRight
              · have different := strictOrder_ne _ _ _ (secondLeftSearch present)
                exact False.elim (different (atRoot.trans rootNounEq))
              · exact inLeft
              · have reverse : strictOrder? NockchainTx.Tip5.gorTip?
                    (valueNoun secondValue) key = some true := by
                  simpa [rootNounEq] using firstRightSearch inRight
                exact False.elim (strictGor_asymm key (valueNoun secondValue)
                  (secondLeftSearch present) reverse)
          have sameRightKeys (key : Noun) :
              HasKey valueNoun key firstRight ↔ HasKey valueNoun key secondRight := by
            constructor
            · intro present
              have inSecond := (sameKeys key).mp (Or.inr (Or.inr present))
              rcases inSecond with atRoot | inLeft | inRight
              · have different := strictOrder_ne _ _ _ (firstRightSearch present)
                exact False.elim (different (rootNounEq.trans atRoot.symm))
              · have reverse : strictOrder? NockchainTx.Tip5.gorTip?
                    key (valueNoun firstValue) = some true := by
                  simpa [rootNounEq] using secondLeftSearch inLeft
                exact False.elim (strictGor_asymm (valueNoun firstValue) key
                  (firstRightSearch present) reverse)
              · exact inRight
            · intro present
              have inFirst := (sameKeys key).mpr (Or.inr (Or.inr present))
              rcases inFirst with atRoot | inLeft | inRight
              · have different := strictOrder_ne _ _ _ (secondRightSearch present)
                exact False.elim (different (rootNounEq.symm.trans atRoot.symm))
              · have reverse : strictOrder? NockchainTx.Tip5.gorTip?
                    key (valueNoun secondValue) = some true := by
                  simpa [rootNounEq] using firstLeftSearch inLeft
                exact False.elim (strictGor_asymm (valueNoun secondValue) key
                  (secondRightSearch present) reverse)
              · exact inRight
          have leftNounEq :=
            left_ih secondLeft firstLeftValid secondLeftValid sameLeftKeys
          have rightNounEq :=
            right_ih secondRight firstRightValid secondRightValid sameRightKeys
          simp only [toNoun]
          rw [rootNounEq, leftNounEq, rightNounEq]

/-- If payload encoding is injective, extensional canonicality strengthens from encoded noun
    equality to equality of the typed trees themselves. -/
theorem ValidTreap.eq_of_hasKey_iff (valueNoun : α → Noun)
    (valueNoun_injective : Function.Injective valueNoun) (first second : ZTree α)
    (firstValid : ValidTreap valueNoun first) (secondValid : ValidTreap valueNoun second)
    (sameKeys : ∀ key, HasKey valueNoun key first ↔ HasKey valueNoun key second) :
    first = second :=
  ZTree.toNoun_injective valueNoun valueNoun_injective
    (ValidTreap.toNoun_eq_of_hasKey_iff valueNoun first second firstValid secondValid sameKeys)

/-- Hoon `put:z-in` preserves the typed global search and heap invariants, including both
    rotations. Comparator failure remains explicit in `putSet?`; this theorem applies whenever
    insertion succeeds. -/
theorem putSet?_preserves_validTreap (valueNoun : α → Noun) (value : α)
    (tree result : ZTree α) (valid : ValidTreap valueNoun tree)
    (inserted : tree.putSet? valueNoun value = some result) :
    ValidTreap valueNoun result := by
  induction tree generalizing result with
  | empty =>
      simp [putSet?] at inserted
      subst result
      simp [ValidTreap, HasKey]
  | node current left right left_ih right_ih =>
      rcases valid with
        ⟨leftValid, rightValid, leftSearch, rightSearch, leftHeap, rightHeap⟩
      by_cases hequal : valueNoun value = valueNoun current
      · simp [putSet?, hequal] at inserted
        subst result
        exact ⟨leftValid, rightValid, leftSearch, rightSearch, leftHeap, rightHeap⟩
      · cases hgor : NockchainTx.Tip5.gorTip? (valueNoun value) (valueNoun current) with
        | none => simp [putSet?, hequal, hgor] at inserted
        | some goLeft =>
            cases goLeft with
            | false =>
                have hinsertSearch :=
                  strictGor_reverse_of_false_of_ne
                    (valueNoun value) (valueNoun current) hgor hequal
                cases hrecursive : right.putSet? valueNoun value with
                | none => simp [putSet?, hequal, hgor, hrecursive] at inserted
                | some childTree =>
                    cases childTree with
                    | empty => simp [putSet?, hequal, hgor, hrecursive] at inserted
                    | node child childLeft childRight =>
                        have childValid :
                            ValidTreap valueNoun (.node child childLeft childRight) :=
                          right_ih (.node child childLeft childRight) rightValid hrecursive
                        have childKeys (key : Noun)
                            (present : HasKey valueNoun key (.node child childLeft childRight)) :
                            key = valueNoun value ∨ HasKey valueNoun key right :=
                          (putSet?_hasKey valueNoun value key right
                            (.node child childLeft childRight) hrecursive).1 present
                        have newRightSearch (key : Noun)
                            (present : HasKey valueNoun key (.node child childLeft childRight)) :
                            strictOrder? NockchainTx.Tip5.gorTip?
                              (valueNoun current) key = some true := by
                          rcases childKeys key present with hinsert | hold
                          · simpa [hinsert] using hinsertSearch
                          · exact rightSearch hold
                        have currentNeChild : valueNoun current ≠ valueNoun child := by
                          exact strictOrder_ne _ _ _
                            (newRightSearch (valueNoun child) (by exact Or.inl rfl))
                        cases hmor : NockchainTx.Tip5.morTip?
                            (valueNoun current) (valueNoun child) with
                        | none =>
                            simp [putSet?, hequal, hgor, hrecursive, hmor] at inserted
                        | some keepRoot =>
                            cases keepRoot with
                            | true =>
                                simp [putSet?, hequal, hgor, hrecursive, hmor] at inserted
                                subst result
                                have currentHeapChild :=
                                  strictMor_of_true_of_ne
                                    (valueNoun current) (valueNoun child) hmor currentNeChild
                                have newRightHeap (key : Noun)
                                    (present : HasKey valueNoun key
                                      (.node child childLeft childRight)) :
                                    strictOrder? NockchainTx.Tip5.morTip?
                                      (valueNoun current) key = some true := by
                                  by_cases hroot : key = valueNoun child
                                  · simpa [hroot] using currentHeapChild
                                  · exact strictMor_trans (valueNoun current)
                                      (valueNoun child) key currentHeapChild
                                      (ValidTreap.rootHeap_of_hasKey_ne valueNoun child
                                        childLeft childRight childValid key present hroot)
                                exact ⟨leftValid, childValid, leftSearch, newRightSearch,
                                  leftHeap, newRightHeap⟩
                            | false =>
                                simp [putSet?, hequal, hgor, hrecursive, hmor] at inserted
                                subst result
                                rcases childValid with
                                  ⟨childLeftValid, childRightValid, childLeftSearch,
                                    childRightSearch, childLeftHeap, childRightHeap⟩
                                have childHeapCurrent :=
                                  strictMor_reverse_of_false_of_ne
                                    (valueNoun current) (valueNoun child) hmor currentNeChild
                                have childIsInserted :
                                    valueNoun child = valueNoun value := by
                                  rcases childKeys (valueNoun child) (by exact Or.inl rfl) with
                                    hinsert | hold
                                  · exact hinsert
                                  · have htrue := strictOrder_order_true _ _ _ (rightHeap hold)
                                    rw [hmor] at htrue
                                    simp at htrue
                                have childLeftOld (key : Noun)
                                    (present : HasKey valueNoun key childLeft) :
                                    HasKey valueNoun key right := by
                                  rcases childKeys key (by exact Or.inr (Or.inl present)) with
                                    hinsert | hold
                                  · have hdifferent := strictOrder_ne _ _ _
                                      (childLeftSearch present)
                                    exact False.elim
                                      (hdifferent (hinsert.trans childIsInserted.symm))
                                  · exact hold
                                have currentNodeValid : ValidTreap valueNoun
                                    (.node current left childLeft) :=
                                  ⟨leftValid, childLeftValid, leftSearch,
                                    fun {key} present => rightSearch (childLeftOld key present),
                                    leftHeap,
                                    fun {key} present => rightHeap (childLeftOld key present)⟩
                                have newLeftSearch (key : Noun)
                                    (present : HasKey valueNoun key
                                      (.node current left childLeft)) :
                                    strictOrder? NockchainTx.Tip5.gorTip?
                                      key (valueNoun child) = some true := by
                                  rcases present with hcurrent | hleft | hchildLeft
                                  · subst key
                                    exact newRightSearch (valueNoun child) (by exact Or.inl rfl)
                                  · exact strictGor_trans key (valueNoun current)
                                      (valueNoun child) (leftSearch hleft)
                                      (newRightSearch (valueNoun child) (by exact Or.inl rfl))
                                  · exact childLeftSearch hchildLeft
                                have newLeftHeap (key : Noun)
                                    (present : HasKey valueNoun key
                                      (.node current left childLeft)) :
                                    strictOrder? NockchainTx.Tip5.morTip?
                                      (valueNoun child) key = some true := by
                                  rcases present with hcurrent | hleft | hchildLeft
                                  · simpa [hcurrent] using childHeapCurrent
                                  · exact strictMor_trans (valueNoun child)
                                      (valueNoun current) key childHeapCurrent (leftHeap hleft)
                                  · exact childLeftHeap hchildLeft
                                exact ⟨currentNodeValid, childRightValid, newLeftSearch,
                                  childRightSearch, newLeftHeap, childRightHeap⟩
            | true =>
                have hinsertSearch :=
                  strictGor_of_true_of_ne
                    (valueNoun value) (valueNoun current) hgor hequal
                cases hrecursive : left.putSet? valueNoun value with
                | none => simp [putSet?, hequal, hgor, hrecursive] at inserted
                | some childTree =>
                    cases childTree with
                    | empty => simp [putSet?, hequal, hgor, hrecursive] at inserted
                    | node child childLeft childRight =>
                        have childValid :
                            ValidTreap valueNoun (.node child childLeft childRight) :=
                          left_ih (.node child childLeft childRight) leftValid hrecursive
                        have childKeys (key : Noun)
                            (present : HasKey valueNoun key (.node child childLeft childRight)) :
                            key = valueNoun value ∨ HasKey valueNoun key left :=
                          (putSet?_hasKey valueNoun value key left
                            (.node child childLeft childRight) hrecursive).1 present
                        have newLeftSearch (key : Noun)
                            (present : HasKey valueNoun key (.node child childLeft childRight)) :
                            strictOrder? NockchainTx.Tip5.gorTip?
                              key (valueNoun current) = some true := by
                          rcases childKeys key present with hinsert | hold
                          · simpa [hinsert] using hinsertSearch
                          · exact leftSearch hold
                        have childNeCurrent : valueNoun child ≠ valueNoun current := by
                          exact strictOrder_ne _ _ _
                            (newLeftSearch (valueNoun child) (by exact Or.inl rfl))
                        cases hmor : NockchainTx.Tip5.morTip?
                            (valueNoun current) (valueNoun child) with
                        | none =>
                            simp [putSet?, hequal, hgor, hrecursive, hmor] at inserted
                        | some keepRoot =>
                            cases keepRoot with
                            | true =>
                                simp [putSet?, hequal, hgor, hrecursive, hmor] at inserted
                                subst result
                                have currentHeapChild :=
                                  strictMor_of_true_of_ne
                                    (valueNoun current) (valueNoun child) hmor
                                    (Ne.symm childNeCurrent)
                                have newLeftHeap (key : Noun)
                                    (present : HasKey valueNoun key
                                      (.node child childLeft childRight)) :
                                    strictOrder? NockchainTx.Tip5.morTip?
                                      (valueNoun current) key = some true := by
                                  by_cases hroot : key = valueNoun child
                                  · simpa [hroot] using currentHeapChild
                                  · exact strictMor_trans (valueNoun current)
                                      (valueNoun child) key currentHeapChild
                                      (ValidTreap.rootHeap_of_hasKey_ne valueNoun child
                                        childLeft childRight childValid key present hroot)
                                exact ⟨childValid, rightValid, newLeftSearch, rightSearch,
                                  newLeftHeap, rightHeap⟩
                            | false =>
                                simp [putSet?, hequal, hgor, hrecursive, hmor] at inserted
                                subst result
                                rcases childValid with
                                  ⟨childLeftValid, childRightValid, childLeftSearch,
                                    childRightSearch, childLeftHeap, childRightHeap⟩
                                have childHeapCurrent :=
                                  strictMor_reverse_of_false_of_ne
                                    (valueNoun current) (valueNoun child) hmor
                                    (Ne.symm childNeCurrent)
                                have childIsInserted :
                                    valueNoun child = valueNoun value := by
                                  rcases childKeys (valueNoun child) (by exact Or.inl rfl) with
                                    hinsert | hold
                                  · exact hinsert
                                  · have htrue := strictOrder_order_true _ _ _ (leftHeap hold)
                                    rw [hmor] at htrue
                                    simp at htrue
                                have childRightOld (key : Noun)
                                    (present : HasKey valueNoun key childRight) :
                                    HasKey valueNoun key left := by
                                  rcases childKeys key (by exact Or.inr (Or.inr present)) with
                                    hinsert | hold
                                  · have hdifferent := strictOrder_ne _ _ _
                                      (childRightSearch present)
                                    exact False.elim
                                      (hdifferent (childIsInserted.trans hinsert.symm))
                                  · exact hold
                                have currentNodeValid : ValidTreap valueNoun
                                    (.node current childRight right) :=
                                  ⟨childRightValid, rightValid,
                                    fun {key} present => leftSearch (childRightOld key present),
                                    rightSearch,
                                    fun {key} present => leftHeap (childRightOld key present),
                                    rightHeap⟩
                                have newRightSearch (key : Noun)
                                    (present : HasKey valueNoun key
                                      (.node current childRight right)) :
                                    strictOrder? NockchainTx.Tip5.gorTip?
                                      (valueNoun child) key = some true := by
                                  rcases present with hcurrent | hchildRight | hright
                                  · subst key
                                    exact newLeftSearch (valueNoun child) (by exact Or.inl rfl)
                                  · exact childRightSearch hchildRight
                                  · exact strictGor_trans (valueNoun child)
                                      (valueNoun current) key
                                      (newLeftSearch (valueNoun child) (by exact Or.inl rfl))
                                      (rightSearch hright)
                                have newRightHeap (key : Noun)
                                    (present : HasKey valueNoun key
                                      (.node current childRight right)) :
                                    strictOrder? NockchainTx.Tip5.morTip?
                                      (valueNoun child) key = some true := by
                                  rcases present with hcurrent | hchildRight | hright
                                  · simpa [hcurrent] using childHeapCurrent
                                  · exact childRightHeap hchildRight
                                  · exact strictMor_trans (valueNoun child)
                                      (valueNoun current) key childHeapCurrent (rightHeap hright)
                                exact ⟨childLeftValid, currentNodeValid, childLeftSearch,
                                  newRightSearch, childLeftHeap, newRightHeap⟩

/-- Every successful Hoon `gas:z-in` run preserves typed treap validity, regardless of insertion
    order or duplicate placement. -/
theorem gasSet?_preserves_validTreap (valueNoun : α → Noun) (values : List α)
    (tree result : ZTree α) (valid : ValidTreap valueNoun tree)
    (inserted : tree.gasSet? valueNoun values = some result) :
    ValidTreap valueNoun result := by
  induction values generalizing tree result with
  | nil =>
      simp [gasSet?] at inserted
      subst result
      exact valid
  | cons value values ih =>
      cases hput : tree.putSet? valueNoun value with
      | none => simp [gasSet?, hput] at inserted
      | some next =>
          have nextValid := putSet?_preserves_validTreap valueNoun value tree next valid hput
          exact ih next result nextValid (by simpa [gasSet?, hput] using inserted)

/-- A successful `gas:z-in` run contains exactly the old noun keys together with the noun keys in
    its input list. This is the extensional half of arbitrary permutation and deduplication. -/
theorem gasSet?_hasKey (valueNoun : α → Noun) (values : List α) (query : Noun)
    (tree result : ZTree α) (inserted : tree.gasSet? valueNoun values = some result) :
    HasKey valueNoun query result ↔
      query ∈ values.map valueNoun ∨ HasKey valueNoun query tree := by
  induction values generalizing tree result with
  | nil =>
      simp [gasSet?] at inserted
      subst result
      simp
  | cons value values ih =>
      cases hput : tree.putSet? valueNoun value with
      | none => simp [gasSet?, hput] at inserted
      | some next =>
          have htail := ih next result (by simpa [gasSet?, hput] using inserted)
          have hhead := putSet?_hasKey valueNoun value query tree next hput
          simp only [List.map_cons, List.mem_cons]
          aesop

/-- Any successful canonical set construction from empty is a valid treap. -/
theorem gasSet?_empty_validTreap (valueNoun : α → Noun) (values : List α)
    (result : ZTree α) (inserted : ZTree.empty.gasSet? valueNoun values = some result) :
    ValidTreap valueNoun result :=
  gasSet?_preserves_validTreap valueNoun values .empty result (by simp [ValidTreap]) inserted

/-- Canonical construction from empty has precisely the noun keys supplied by the input list. -/
theorem gasSet?_empty_hasKey (valueNoun : α → Noun) (values : List α) (query : Noun)
    (result : ZTree α) (inserted : ZTree.empty.gasSet? valueNoun values = some result) :
    HasKey valueNoun query result ↔ query ∈ values.map valueNoun := by
  simpa [HasKey] using gasSet?_hasKey valueNoun values query .empty result inserted

/-- Canonical construction from empty depends only on which consensus noun keys occur in the
    input, not their order, multiplicity, or Lean payload identity. -/
theorem gasSet?_empty_toNoun_eq_of_key_mem_iff (valueNoun : α → Noun)
    (firstValues secondValues : List α) (firstResult secondResult : ZTree α)
    (firstInserted : ZTree.empty.gasSet? valueNoun firstValues = some firstResult)
    (secondInserted : ZTree.empty.gasSet? valueNoun secondValues = some secondResult)
    (sameInputKeys : ∀ key,
      key ∈ firstValues.map valueNoun ↔ key ∈ secondValues.map valueNoun) :
    firstResult.toNoun valueNoun = secondResult.toNoun valueNoun := by
  apply ValidTreap.toNoun_eq_of_hasKey_iff valueNoun firstResult secondResult
    (gasSet?_empty_validTreap valueNoun firstValues firstResult firstInserted)
    (gasSet?_empty_validTreap valueNoun secondValues secondResult secondInserted)
  intro key
  rw [gasSet?_empty_hasKey valueNoun firstValues key firstResult firstInserted,
    gasSet?_empty_hasKey valueNoun secondValues key secondResult secondInserted]
  exact sameInputKeys key

/-- Any permutation of a successful `gas:z-in` input constructs the same canonical z-set noun. -/
theorem gasSet?_empty_toNoun_eq_of_perm (valueNoun : α → Noun)
    (firstValues secondValues : List α) (firstResult secondResult : ZTree α)
    (permuted : firstValues.Perm secondValues)
    (firstInserted : ZTree.empty.gasSet? valueNoun firstValues = some firstResult)
    (secondInserted : ZTree.empty.gasSet? valueNoun secondValues = some secondResult) :
    firstResult.toNoun valueNoun = secondResult.toNoun valueNoun := by
  apply gasSet?_empty_toNoun_eq_of_key_mem_iff valueNoun firstValues secondValues
    firstResult secondResult firstInserted secondInserted
  intro key
  exact (permuted.map valueNoun).mem_iff

/-- Inserting an additional payload anywhere in the input is a canonical-noun no-op whenever its
    encoded key already occurs elsewhere. The duplicate may be a different Lean value with the
    same `valueNoun`, covering heterogeneous and interleaved duplicate representations. -/
theorem gasSet?_empty_toNoun_eq_insert_duplicate (valueNoun : α → Noun)
    (before after : List α) (duplicate : α)
    (alreadyPresent : valueNoun duplicate ∈ (before ++ after).map valueNoun)
    (withDuplicate withoutDuplicate : ZTree α)
    (insertedWith : ZTree.empty.gasSet? valueNoun (before ++ duplicate :: after) =
      some withDuplicate)
    (insertedWithout : ZTree.empty.gasSet? valueNoun (before ++ after) =
      some withoutDuplicate) :
    withDuplicate.toNoun valueNoun = withoutDuplicate.toNoun valueNoun := by
  apply gasSet?_empty_toNoun_eq_of_key_mem_iff valueNoun
    (before ++ duplicate :: after) (before ++ after) withDuplicate withoutDuplicate
    insertedWith insertedWithout
  have duplicateInParts :
      valueNoun duplicate ∈ before.map valueNoun ∨
        valueNoun duplicate ∈ after.map valueNoun := by
    simpa [List.map_append] using alreadyPresent
  intro key
  simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
  aesop

/-- Once an item is the singleton root, any finite run of exact duplicates is a no-op.  This is
    the arbitrary-cardinality base case for the general z-set deduplication proof. -/
theorem gasSet?_replicate_singleton (valueNoun : α → Noun) (value : α) (count : Nat) :
    gasSet? valueNoun (.node value .empty .empty) (List.replicate count value) =
      some (.node value .empty .empty) := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp [List.replicate_succ, gasSet?, putSet?, ih]

end ZTree

theorem digestNoun_roundtrip (digest : Digest) : digest? (digestNoun digest) = some digest := by
  cases digest
  rfl

theorem digestNoun_injective : Function.Injective digestNoun := by
  intro first second h
  have hdecoded := congrArg digest? h
  rw [digestNoun_roundtrip, digestNoun_roundtrip] at hdecoded
  exact Option.some.inj hdecoded

theorem digest?_canonical (noun : Noun) (digest : Digest)
    (decoded : digest? noun = some digest) : digestNoun digest = noun := by
  cases noun with
  | atom value => simp [digest?] at decoded
  | cell a rest =>
      cases a with
      | cell _ _ => simp [digest?] at decoded
      | atom a =>
          cases rest with
          | atom _ => simp [digest?] at decoded
          | cell b rest =>
              cases b with
              | cell _ _ => simp [digest?] at decoded
              | atom b =>
                  cases rest with
                  | atom _ => simp [digest?] at decoded
                  | cell c rest =>
                      cases c with
                      | cell _ _ => simp [digest?] at decoded
                      | atom c =>
                          cases rest with
                          | atom _ => simp [digest?] at decoded
                          | cell d e =>
                              cases d with
                              | cell _ _ => simp [digest?] at decoded
                              | atom d =>
                                  cases e with
                                  | cell _ _ => simp [digest?] at decoded
                                  | atom e =>
                                      simp [digest?] at decoded
                                      subst digest
                                      rfl

theorem sourceNoun_roundtrip (source : Source) : source? (sourceNoun source) = some source := by
  rcases source with ⟨hash, isCoinbase⟩
  cases isCoinbase <;> simp [sourceNoun, source?, digestNoun_roundtrip, hoonBool?]

theorem sourceNoun_injective : Function.Injective sourceNoun := by
  intro first second h
  have hdecoded := congrArg source? h
  rw [sourceNoun_roundtrip, sourceNoun_roundtrip] at hdecoded
  exact Option.some.inj hdecoded

theorem nameNoun_roundtrip (name : Name) : name? (nameNoun name) = some name := by
  cases name
  simp [nameNoun, name?, digestNoun_roundtrip]

theorem name?_canonical (noun : Noun) (name : Name) (decoded : name? noun = some name) :
    nameNoun name = noun := by
  cases noun with
  | atom value => simp [name?] at decoded
  | cell first rest =>
      cases rest with
      | atom value => simp [name?] at decoded
      | cell last tail =>
          cases tail with
          | cell _ _ => simp [name?] at decoded
          | atom tail =>
              by_cases htail : tail = 0
              · subst tail
                cases hfirst : digest? first with
                | none => simp [name?, hfirst] at decoded
                | some firstDigest =>
                    cases hlast : digest? last with
                    | none => simp [name?, hfirst, hlast] at decoded
                    | some lastDigest =>
                        simp [name?, hfirst, hlast] at decoded
                        subst name
                        simp [nameNoun, digest?_canonical first firstDigest hfirst,
                          digest?_canonical last lastDigest hlast]
              · simp [name?, htail] at decoded

namespace Seed

end Seed

theorem noteDataNoun_injective : Function.Injective noteDataNoun := by
  apply ZTree.toNoun_injective
  rintro ⟨firstKey, firstValue⟩ ⟨secondKey, secondValue⟩ h
  injection h with hkey hvalue
  injection hkey with hkey
  subst secondKey
  subst secondValue
  rfl

theorem optionalSourceNoun_injective : Function.Injective optionalSourceNoun := by
  intro first second h
  cases first with
  | none => cases second <;> simp [optionalSourceNoun] at h ⊢
  | some firstSource =>
      cases second with
      | none => simp [optionalSourceNoun] at h
      | some secondSource =>
          simp only [optionalSourceNoun] at h
          injection h with _ hsources
          rw [sourceNoun_injective hsources]

theorem seedNoun_injective : Function.Injective seedNoun := by
  rintro ⟨firstSource, firstRoot, firstData, firstGift, firstParent⟩
    ⟨secondSource, secondRoot, secondData, secondGift, secondParent⟩ h
  simp only [seedNoun] at h
  injection h with hsource hrest
  injection hrest with hroot hrest
  injection hrest with hdata hrest
  injection hrest with hgift hparent
  injection hgift with hgift
  have hsource' := optionalSourceNoun_injective hsource
  have hroot' := digestNoun_injective hroot
  have hdata' := noteDataNoun_injective hdata
  have hparent' := digestNoun_injective hparent
  subst secondSource
  subst secondRoot
  subst secondData
  subst secondGift
  subst secondParent
  rfl

/-! ## Cryptographic witness hashable schemas -/

namespace Belt6

end Belt6

theorem belt6_noun_roundtrip (value : Belt6) : belt6? value.noun = some value := by
  cases value
  rfl

namespace Belt8

end Belt8

theorem belt8_noun_roundtrip (value : Belt8) : belt8? value.noun = some value := by
  cases value
  rfl

namespace SchnorrPubkey

end SchnorrPubkey

theorem schnorrPubkey_noun_roundtrip (pubkey : SchnorrPubkey) :
    schnorrPubkey? pubkey.noun = some pubkey := by
  rcases pubkey with ⟨x, y, inf⟩
  rcases x with ⟨x0, x1, x2, x3, x4, x5⟩
  rcases y with ⟨y0, y1, y2, y3, y4, y5⟩
  cases inf <;> rfl

namespace SchnorrSignature

end SchnorrSignature

theorem schnorrSignature_noun_roundtrip (signature : SchnorrSignature) :
    schnorrSignature? signature.noun = some signature := by
  rcases signature with ⟨chal, sig⟩
  rcases chal with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  rcases sig with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
  rfl

theorem legacySignatureNoun_leaves (signature : LegacySignature) :
    (legacySignatureNoun signature).leaves =
      signature.nounWordCount fun (pubkey, sig) => pubkey.noun.leaves + sig.noun.leaves := by
  simpa [legacySignatureNoun, Noun.leaves] using
    ZTree.toNoun_leaves (fun (pubkey, sig) => Noun.cell pubkey.noun sig.noun) signature

theorem legacyLockNoun_roundtrip (lock : LegacyLock)
    (apt : zTreeApt? some (lock.pubkeys.toNoun SchnorrPubkey.noun) = some true) :
    legacyLock? (legacyLockNoun lock) = some lock := by
  simp [legacyLock?, legacyLockNoun, zSetApt?, apt, zSet?,
    ZTree.decode_toNoun, schnorrPubkey_noun_roundtrip]

theorem legacyTimelockRangeNoun_roundtrip (range : LegacyTimelockRange) :
    legacyTimelockRange? (legacyTimelockRangeNoun range) = some range := by
  rcases range with ⟨min, max⟩
  cases min <;> cases max <;> rfl

theorem legacyTimelockIntentNoun_roundtrip (intent : LegacyTimelockIntent) :
    legacyTimelockIntent? (legacyTimelockIntentNoun intent) = some intent := by
  rcases intent with ⟨absolute, relative⟩
  simp [legacyTimelockIntentNoun, legacyTimelockIntent?,
    legacyTimelockRangeNoun_roundtrip]

theorem legacyTimelockNoun_roundtrip (timelock : LegacyTimelock) :
    legacyTimelock? (legacyTimelockNoun timelock) = some timelock := by
  cases timelock with
  | none => rfl
  | some intent => simp [legacyTimelock?, legacyTimelockNoun, unitNoun,
      legacyTimelockIntentNoun_roundtrip, unit?]

theorem legacyTimelock_some_empty_not_wellFormed :
    LegacyTimelock.wellFormed (some {
      absolute := { min := none, max := none }
      relative := { min := none, max := none } }) = false := by
  rfl

/-- Every apt canonical V0 note re-encodes and decodes without losing any identity-bearing field.
    The `apt` premise is essential: a raw `ZTree` value can represent a noncanonical search tree,
    whereas the decoder intentionally accepts only Hoon `z-set` trees. -/
theorem legacyNoteNoun_roundtrip (note : LegacyNote)
    (apt : zTreeApt? some (note.lock.pubkeys.toNoun SchnorrPubkey.noun) = some true) :
    legacyNote? (legacyNoteNoun note) = some note := by
  rcases note with ⟨originPage, timelock, name, lock, source, assets⟩
  simp [legacyNoteNoun, legacyNote?, legacyTimelockNoun_roundtrip,
    nameNoun_roundtrip, legacyLockNoun_roundtrip, apt, sourceNoun_roundtrip]

theorem legacyNoteToSemantic_preserves_identity (note : LegacyNote) :
    (legacyNoteToSemantic note).originPage = note.originPage ∧
    (legacyNoteToSemantic note).name = note.name ∧
    (legacyNoteToSemantic note).assets = note.assets ∧
    (legacyNoteToSemantic note).kind = .legacy (legacyLockToSemantic note.lock) := by
  simp [legacyNoteToSemantic]

theorem legacyNote?_rejects_nonzero_version (version originPage : Nat)
    (timelock name lock source : Noun) (assets : Nat) (nonzero : version ≠ 0) :
    legacyNote?
      (.cell (.cell (.atom version) (.cell (.atom originPage) timelock))
        (.cell name (.cell lock (.cell source (.atom assets))))) = none := by
  cases version with
  | zero => contradiction
  | succ version => rfl

theorem versionedNote?_legacy_roundtrip (note : LegacyNote)
    (apt : zTreeApt? some (note.lock.pubkeys.toNoun SchnorrPubkey.noun) = some true) :
    versionedNote? (legacyNoteNoun note) = some (.legacy note) := by
  change (legacyNote? (legacyNoteNoun note)).map VersionedNote.legacy = some (.legacy note)
  rw [legacyNoteNoun_roundtrip note apt]
  rfl

/-! ## Exact legacy V0 transaction schema -/

namespace PkhSignatureValue

end PkhSignatureValue

theorem pkhSignatureBased_rejects_noncanonical_signature
    (fieldModulus : Nat) (key : Digest) (value : PkhSignatureValue)
    (left right : PkhSignature)
    (signatureNotBased : value.signature.based = false) :
    pkhSignatureBased fieldModulus (.node (key, value) left right) = false := by
  simp [pkhSignatureBased, PkhSignatureValue.based, signatureNotBased]

/-! Spend-condition hashing is shared by transaction-ID reconstruction and contextual Merkle
    verification. Keeping this grammar beside the canonical z-tree types lets the semantic model
    retain and recompute the exact treap-shaped digest instead of trusting a cached value. -/

theorem lockMerkleProof_wrong_full_tag_rejected
    (spendCondition proof : Noun) (axis : Nat) :
    lockMerkleProof? (.cell (.atom (fullTag + 1))
      (.cell spendCondition (.cell (.atom axis) proof))) = none := by
  rfl

theorem witness_nonNull_tim_rejected (lockMerkleProof pkhSignature hax : Noun) (tim : Nat) :
    witness? (.cell lockMerkleProof
      (.cell pkhSignature (.cell hax (.atom (tim + 1))))) = none := by
  rfl

namespace Spend

end Spend

/-! ## Exact digest-keyed accumulator and result nouns -/

namespace HTree

theorem tapAcc_append (tree : HTree α) (acc : List α) :
    tree.tapAcc acc = tree.tap ++ acc := by
  induction tree generalizing acc with
  | empty => rfl
  | node value left right left_ih right_ih =>
      change right.tapAcc (value :: left.tapAcc acc) =
        right.tapAcc (value :: left.tapAcc []) ++ acc
      rw [right_ih, right_ih, left_ih, left_ih]
      simp

theorem tap_node (value : α) (left right : HTree α) :
    (HTree.node value left right).tap = right.tapAcc (value :: left.tap) := by
  rfl

theorem tapAcc_length (tree : HTree α) (acc : List α) :
    (tree.tapAcc acc).length = tree.size + acc.length := by
  induction tree generalizing acc with
  | empty => simp [tapAcc, size]
  | node value left right left_ih right_ih =>
      simp only [tapAcc, right_ih, List.length_cons, left_ih, size]
      omega

theorem tap_length (tree : HTree α) : tree.tap.length = tree.size := by
  simp [tap, tapAcc_length]

theorem keys_eq_tap_map (tree : HTree (κ × υ)) :
    tree.keys = tree.tap.map Prod.fst := by
  induction tree with
  | empty => rfl
  | node entry left right left_ih right_ih =>
      simp [keys, tap_node, tapAcc_append, left_ih, right_ih]

private theorem entries_lookup_eq_some [BEq κ] [LawfulBEq κ]
    (entries : List (κ × υ)) (entry : κ × υ) (unique : (entries.map Prod.fst).Nodup)
    (member : entry ∈ entries) :
    (entries.find? fun candidate => candidate.1 == entry.1).map Prod.snd = some entry.2 := by
  induction entries with
  | nil => simp at member
  | cons head entries ih =>
      simp only [List.map_cons] at unique
      rw [List.nodup_cons] at unique
      simp only [List.mem_cons] at member
      rcases member with rfl | member
      · simp
      · have keyNe : head.1 ≠ entry.1 := by
          intro heq
          apply unique.1
          rw [List.mem_map]
          exact ⟨entry, member, heq.symm⟩
        simp [keyNe, ih unique.2 member]

/-- In a key-unique canonical tree, every traversed entry is returned by lookup at its own key. -/
theorem lookup_eq_some_of_mem [BEq κ] [LawfulBEq κ] (tree : HTree (κ × υ))
    (entry : κ × υ) (unique : tree.keys.Nodup) (member : entry ∈ tree.tap) :
    tree.lookup entry.1 = some entry.2 := by
  apply entries_lookup_eq_some tree.tap entry
  · rwa [← tree.keys_eq_tap_map]
  · exact member

end HTree

/-- Structural decoding is a left inverse of exact `%hmap` encoding whenever the payload codec is
    itself a left inverse.  Canonical search/heap ordering remains a separate obligation. -/
theorem HTree.decode_toNoun (value? : Noun → Option α) (valueNoun : α → Noun)
    (payloadRoundtrip : ∀ value, value? (valueNoun value) = some value)
    (tree : HTree α) : hTree? value? (tree.toNoun valueNoun) = some tree := by
  induction tree with
  | empty => simp [HTree.toNoun, hTree?, hmapTag]
  | node value left right left_ih right_ih =>
      simp [HTree.toNoun, hTree?, payloadRoundtrip, left_ih, right_ih]

theorem hTree?_rejects_zTree_empty (payload? : Noun → Option α) :
    hTree? payload? (.atom 0) = none := by
  simp [hTree?, hmapTag]

/-- `gor-hip`'s digest comparison is strict: if `left` is greater than `right`, the reverse
    comparison is false. -/
theorem digestGorGreater_asymm (left right : NockchainTx.V1.Digest)
    (greater : digestGorGreater left right = true) :
    digestGorGreater right left = false := by
  rcases left with ⟨l0, l1, l2, l3, l4⟩
  rcases right with ⟨r0, r1, r2, r3, r4⟩
  by_cases h4 : l4 = r4
  · by_cases h3 : l3 = r3
    · by_cases h2 : l2 = r2
      · by_cases h1 : l1 = r1
        · have h4' := h4.symm
          have h3' := h3.symm
          have h2' := h2.symm
          have h1' := h1.symm
          simp [digestGorGreater, h4, h3, h2, h1] at greater
          simp [digestGorGreater, h4', h3', h2', h1']
          omega
        · have h4' := h4.symm
          have h3' := h3.symm
          have h2' := h2.symm
          have h1' := Ne.symm h1
          simp [digestGorGreater, h4, h3, h2, h1] at greater
          simp [digestGorGreater, h4', h3', h2', h1']
          omega
      · have h4' := h4.symm
        have h3' := h3.symm
        have h2' := Ne.symm h2
        simp [digestGorGreater, h4, h3, h2] at greater
        simp [digestGorGreater, h4', h3', h2']
        omega
    · have h4' := h4.symm
      have h3' := Ne.symm h3
      simp [digestGorGreater, h4, h3] at greater
      simp [digestGorGreater, h4', h3']
      omega
  · have h4' := Ne.symm h4
    simp [digestGorGreater, h4] at greater
    simp [digestGorGreater, h4']
    omega

private def digestGorRank (digest : NockchainTx.V1.Digest) :
    Nat × (Nat × (Nat × (Nat × Nat))) :=
  (digest.limb4, digest.limb3, digest.limb2, digest.limb1, digest.limb0)

private def digestGorRel : (Nat × (Nat × (Nat × (Nat × Nat)))) →
    (Nat × (Nat × (Nat × (Nat × Nat)))) → Prop :=
  Prod.Lex (· > ·) (Prod.Lex (· > ·) (Prod.Lex (· > ·) (Prod.Lex (· > ·) (· > ·))))

private theorem digestGorGreater_eq_gorRel (left right : NockchainTx.V1.Digest) :
    digestGorGreater left right = true ↔
      digestGorRel (digestGorRank left) (digestGorRank right) := by
  rcases left with ⟨l0, l1, l2, l3, l4⟩
  rcases right with ⟨r0, r1, r2, r3, r4⟩
  simp only [digestGorGreater, digestGorRank, digestGorRel, Prod.lex_def, bne_iff_ne]
  by_cases h4 : l4 = r4 <;> simp [h4]
  by_cases h3 : l3 = r3 <;> simp [h3]
  by_cases h2 : l2 = r2 <;> simp [h2]
  by_cases h1 : l1 = r1 <;> simp [h1]

theorem digestGorGreater_trans (left middle right : NockchainTx.V1.Digest)
    (leftMiddle : digestGorGreater left middle = true)
    (middleRight : digestGorGreater middle right = true) :
    digestGorGreater left right = true := by
  exact (digestGorGreater_eq_gorRel left right).2 <|
    Prod.Lex.trans ((digestGorGreater_eq_gorRel left middle).1 leftMiddle)
      ((digestGorGreater_eq_gorRel middle right).1 middleRight)

theorem digestGorGreater_irrefl (digest : NockchainTx.V1.Digest) :
    digestGorGreater digest digest = false := by
  cases greater : digestGorGreater digest digest with
  | false => rfl
  | true =>
      have reverse := digestGorGreater_asymm digest digest greater
      rw [greater] at reverse
      contradiction

theorem digestListGreater_asymm
    (greater : NockchainTx.V1.Digest → NockchainTx.V1.Digest → Bool)
    (greater_asymm : ∀ left right, greater left right = true → greater right left = false)
    (left right : List NockchainTx.V1.Digest)
    (hgreater : digestListGreater greater left right = true) :
    digestListGreater greater right left = false := by
  induction left generalizing right with
  | nil => simp [digestListGreater] at hgreater
  | cons left lefts ih =>
      cases right with
      | nil => simp [digestListGreater]
      | cons right rights =>
          by_cases heq : left = right
          · subst right
            simp only [digestListGreater, ↓reduceIte] at hgreater ⊢
            exact ih rights hgreater
          · have hne : right ≠ left := Ne.symm heq
            simp [digestListGreater, heq, hne] at hgreater ⊢
            exact greater_asymm left right hgreater

theorem digestListGreater_trans
    (greater : NockchainTx.V1.Digest → NockchainTx.V1.Digest → Bool)
    (greater_trans : ∀ left middle right, greater left middle = true →
      greater middle right = true → greater left right = true)
    (greater_irrefl : ∀ value, greater value value = false)
    (left middle right : List NockchainTx.V1.Digest)
    (leftMiddle : digestListGreater greater left middle = true)
    (middleRight : digestListGreater greater middle right = true) :
    digestListGreater greater left right = true := by
  induction left generalizing middle right with
  | nil => simp [digestListGreater] at leftMiddle
  | cons left lefts ih =>
      cases middle with
      | nil => simp [digestListGreater] at middleRight
      | cons middle middles =>
          cases right with
          | nil => simp [digestListGreater]
          | cons right rights =>
              by_cases leftMiddleEq : left = middle
              · subst middle
                simp only [digestListGreater, ↓reduceIte] at leftMiddle
                by_cases middleRightEq : left = right
                · subst right
                  simp only [digestListGreater, ↓reduceIte] at middleRight ⊢
                  exact ih middles rights leftMiddle middleRight
                · simp [digestListGreater, middleRightEq] at middleRight ⊢
                  exact middleRight
              · simp [digestListGreater, leftMiddleEq] at leftMiddle
                by_cases middleRightEq : middle = right
                · subst right
                  simp [digestListGreater, leftMiddleEq]
                  exact leftMiddle
                · simp [digestListGreater, middleRightEq] at middleRight
                  have leftRight := greater_trans left middle right leftMiddle middleRight
                  have leftRightNe : left ≠ right := by
                    intro heq
                    subst right
                    rw [greater_irrefl] at leftRight
                    contradiction
                  simp [digestListGreater, leftRightNe, leftRight]

/-- Successful strict comparison in one direction forces successful false comparison in the
    reverse direction for every key shape admitted by `checked-hashed:h-zoon`. -/
theorem gorHip?_asymm (left right : Noun) (greater : gorHip? left right = some true) :
    gorHip? right left = some false := by
  simp only [gorHip?] at greater ⊢
  cases hleft : hashedDigests? left with
  | none => simp [hleft] at greater
  | some leftDigests =>
      cases hright : hashedDigests? right with
      | none => simp [hleft, hright] at greater
      | some rightDigests =>
          simp [hleft, hright] at greater ⊢
          exact digestListGreater_asymm digestGorGreater digestGorGreater_asymm
            leftDigests rightDigests greater

theorem gorHip?_ne (left right : Noun) (greater : gorHip? left right = some true) :
    left ≠ right := by
  intro heq
  subst right
  have reverse := gorHip?_asymm left left greater
  rw [greater] at reverse
  contradiction

theorem gorHip?_trans (left middle right : Noun)
    (leftMiddle : gorHip? left middle = some true)
    (middleRight : gorHip? middle right = some true) :
    gorHip? left right = some true := by
  simp only [gorHip?] at leftMiddle middleRight ⊢
  cases hleft : hashedDigests? left with
  | none => simp [hleft] at leftMiddle
  | some leftDigests =>
      cases hmiddle : hashedDigests? middle with
      | none => simp [hleft, hmiddle] at leftMiddle
      | some middleDigests =>
          cases hright : hashedDigests? right with
          | none => simp [hmiddle, hright] at middleRight
          | some rightDigests =>
              simp [hleft, hmiddle] at leftMiddle
              simp [hmiddle, hright] at middleRight
              simp
              exact digestListGreater_trans digestGorGreater digestGorGreater_trans
                digestGorGreater_irrefl leftDigests middleDigests rightDigests leftMiddle
                middleRight

/-- The search-bound and recursive-check consequences of a successful nonempty `apt` step.  Heap
    priority is also checked by `hTreeAptBounds?`, but key uniqueness needs only these fields. -/
theorem hTreeAptBounds?_node_search_facts (lower upper : Option Noun)
    (key value left right : Noun)
    (hapt : hTreeAptBounds? lower upper
      (.cell (.cell key value) (.cell left right)) = some true) :
    (∀ bound, lower = some bound → gorHip? key bound = some true ∧ key ≠ bound) ∧
    (∀ bound, upper = some bound → gorHip? bound key = some true ∧ bound ≠ key) ∧
    hTreeAptBounds? (some key) upper left = some true ∧
    hTreeAptBounds? lower (some key) right = some true := by
  cases hhashed : hashedDigests? key with
  | none => simp [hTreeAptBounds?, hhashed] at hapt
  | some digests =>
      cases hlower : hTreeLowerBoundOkay? lower key with
      | none => simp [hTreeAptBounds?, hhashed, hlower] at hapt
      | some lowerOkay =>
          cases hupper : hTreeUpperBoundOkay? upper key with
          | none => simp [hTreeAptBounds?, hhashed, hlower, hupper] at hapt
          | some upperOkay =>
              cases hleftRoot : hMapRootKey? left with
              | none =>
                  simp [hTreeAptBounds?, hhashed, hlower, hupper, hleftRoot] at hapt
              | some leftRoot =>
                  cases hleftHeap : hTreeChildHeapOkay? key leftRoot with
                  | none =>
                      simp [hTreeAptBounds?, hhashed, hlower, hupper, hleftRoot,
                        hleftHeap] at hapt
                  | some leftHeapOkay =>
                      cases hrightRoot : hMapRootKey? right with
                      | none =>
                          simp [hTreeAptBounds?, hhashed, hlower, hupper, hleftRoot,
                            hrightRoot] at hapt
                      | some rightRoot =>
                          cases hrightHeap : hTreeChildHeapOkay? key rightRoot with
                          | none =>
                              simp [hTreeAptBounds?, hhashed, hlower, hupper, hleftRoot,
                                hrightRoot, hrightHeap] at hapt
                          | some rightHeapOkay =>
                              cases hleftApt : hTreeAptBounds? (some key) upper left with
                              | none =>
                                  simp [hTreeAptBounds?, hhashed, hlower, hupper, hleftRoot,
                                    hrightRoot, hleftApt] at hapt
                              | some leftOkay =>
                                  cases hrightApt : hTreeAptBounds? lower (some key) right with
                                  | none =>
                                      simp [hTreeAptBounds?, hhashed, hlower, hupper,
                                        hleftRoot, hrightRoot, hleftApt, hrightApt] at hapt
                                  | some rightOkay =>
                                      simp [hTreeAptBounds?, hhashed, hlower, hupper,
                                        hleftRoot, hleftHeap, hrightRoot, hrightHeap, hleftApt,
                                        hrightApt] at hapt
                                      rcases hapt with
                                        ⟨⟨⟨⟨⟨hlowerTrue, hupperTrue⟩, hleftHeapTrue⟩,
                                          hrightHeapTrue⟩, hleftTrue⟩, hrightTrue⟩
                                      subst lowerOkay
                                      subst upperOkay
                                      subst leftHeapOkay
                                      subst rightHeapOkay
                                      subst leftOkay
                                      subst rightOkay
                                      refine ⟨?_, ?_, rfl, rfl⟩
                                      · intro bound hlowerBound
                                        subst lower
                                        simp only [hTreeLowerBoundOkay?] at hlower
                                        cases hcomparison : gorHip? key bound with
                                        | none => simp [hcomparison] at hlower
                                        | some comparison =>
                                            simp [hcomparison] at hlower
                                            rcases hlower with ⟨rfl, hne⟩
                                            exact ⟨rfl, hne⟩
                                      · intro bound hupperBound
                                        subst upper
                                        simp only [hTreeUpperBoundOkay?] at hupper
                                        cases hcomparison : gorHip? bound key with
                                        | none => simp [hcomparison] at hupper
                                        | some comparison =>
                                            simp [hcomparison] at hupper
                                            rcases hupper with ⟨rfl, hne⟩
                                            exact ⟨rfl, hne⟩

theorem hTreeAptBounds?_facts (lower upper : Option Noun) (noun : Noun)
    (hapt : hTreeAptBounds? lower upper noun = some true) :
    HTreeAptFacts lower upper noun := by
  cases noun with
  | atom tag =>
      refine ⟨by simp [hMapKeyNouns], ?_, ?_⟩
      · intro bound hlower key hkey
        simp [hMapKeyNouns] at hkey
      · intro bound hupper key hkey
        simp [hMapKeyNouns] at hkey
  | cell head tail =>
      cases head with
      | atom value => simp [hTreeAptBounds?] at hapt
      | cell key value =>
          cases tail with
          | atom value => simp [hTreeAptBounds?] at hapt
          | cell left right =>
              have search := hTreeAptBounds?_node_search_facts lower upper key value left right hapt
              have leftFacts := hTreeAptBounds?_facts (some key) upper left search.2.2.1
              have rightFacts := hTreeAptBounds?_facts lower (some key) right search.2.2.2
              refine ⟨?_, ?_, ?_⟩
              · simp only [hMapKeyNouns]
                rw [List.nodup_append, List.nodup_cons]
                refine ⟨rightFacts.keysNodup, ⟨?_, leftFacts.keysNodup⟩, ?_⟩
                · intro hkey
                  have greater := (leftFacts.lower key rfl key hkey).1
                  exact (gorHip?_ne key key greater) rfl
                · intro rightKey hright other hother
                  simp only [List.mem_cons] at hother
                  rcases hother with rfl | hleft
                  · exact Ne.symm (rightFacts.upper other rfl rightKey hright).2
                  · intro heq
                    subst other
                    have rightOrder := (rightFacts.upper key rfl rightKey hright).1
                    have leftOrder := (leftFacts.lower key rfl rightKey hleft).1
                    have reverse := gorHip?_asymm rightKey key leftOrder
                    rw [rightOrder] at reverse
                    contradiction
              · intro bound hlowerBound item hitem
                simp only [hMapKeyNouns, List.mem_append, List.mem_cons] at hitem
                rcases hitem with hright | rfl | hleft
                · exact rightFacts.lower bound hlowerBound item hright
                · exact search.1 bound hlowerBound
                · have itemRoot := (leftFacts.lower key rfl item hleft).1
                  have rootBound := (search.1 bound hlowerBound).1
                  have itemBound := gorHip?_trans item key bound itemRoot rootBound
                  exact ⟨itemBound, gorHip?_ne item bound itemBound⟩
              · intro bound hupperBound item hitem
                simp only [hMapKeyNouns, List.mem_append, List.mem_cons] at hitem
                rcases hitem with hright | rfl | hleft
                · have boundRoot := (search.2.1 bound hupperBound).1
                  have rootItem := (rightFacts.upper key rfl item hright).1
                  have boundItem := gorHip?_trans bound key item boundRoot rootItem
                  exact ⟨boundItem, gorHip?_ne bound item boundItem⟩
                · exact search.2.1 bound hupperBound
                · exact leftFacts.upper bound hupperBound item hleft
termination_by noun.size
decreasing_by
  all_goals (simp_all [Noun.size]; omega)

theorem hTreeApt?_keysNodup (noun : Noun) (hapt : hTreeApt? noun = some true) :
    (hMapKeyNouns noun).Nodup := by
  exact (hTreeAptBounds?_facts none none noun hapt).keysNodup

theorem hMapApt?_sound (key? : Noun → Option κ) (value? : Noun → Option υ)
    (noun : Noun) (tree : HMap κ υ) (decoded : hMapApt? key? value? noun = some tree) :
    hTreeApt? noun = some true := by
  cases aptResult : hTreeApt? noun with
  | none => simp [hMapApt?, aptResult] at decoded
  | some apt =>
      cases apt with
      | false => simp [hMapApt?, aptResult] at decoded
      | true => rfl

/-- Exact h-map decoding preserves the raw key sequence after re-encoding each typed key.  The
    only required codec law is that successful key decoding identifies a canonical noun. -/
theorem hMap?_encoded_keys (key? : Noun → Option κ) (value? : Noun → Option υ)
    (keyNoun : κ → Noun)
    (keyCanonical : ∀ noun key, key? noun = some key → keyNoun key = noun)
    (noun : Noun) (tree : HMap κ υ) (decoded : hMap? key? value? noun = some tree) :
    tree.keys.map keyNoun = hMapKeyNouns noun := by
  cases noun with
  | atom tag =>
      by_cases htag : tag = hmapTag
      · subst tag
        simp [hMap?, hTree?, hmapTag] at decoded
        subst tree
        simp [HTree.keys, hMapKeyNouns]
      · simp [hMap?, hTree?, htag] at decoded
  | cell payload children =>
      cases children with
      | atom value => simp [hMap?, hTree?] at decoded
      | cell left right =>
          cases payload with
          | atom value => simp [hMap?, hTree?, hMapPayload?] at decoded
          | cell key value =>
              cases hkey : key? key with
              | none => simp [hMap?, hTree?, hMapPayload?, hkey] at decoded
              | some typedKey =>
                  cases hvalue : value? value with
                  | none => simp [hMap?, hTree?, hMapPayload?, hkey, hvalue] at decoded
                  | some typedValue =>
                      cases hleft : hMap? key? value? left with
                      | none =>
                          have hleftTree : hTree? (hMapPayload? key? value?) left = none := by
                            simpa [hMap?] using hleft
                          simp [hMap?, hTree?, hMapPayload?, hkey, hvalue, hleftTree] at decoded
                      | some leftTree =>
                          have hleftTree : hTree? (hMapPayload? key? value?) left =
                              some leftTree := by simpa [hMap?] using hleft
                          cases hright : hMap? key? value? right with
                          | none =>
                              have hrightTree : hTree? (hMapPayload? key? value?) right = none := by
                                simpa [hMap?] using hright
                              simp [hMap?, hTree?, hMapPayload?, hkey, hvalue, hleftTree,
                                hrightTree] at decoded
                          | some rightTree =>
                              have hrightTree : hTree? (hMapPayload? key? value?) right =
                                  some rightTree := by simpa [hMap?] using hright
                              simp [hMap?, hTree?, hMapPayload?, hkey, hvalue, hleftTree,
                                hrightTree] at decoded
                              subst tree
                              have leftKeys := hMap?_encoded_keys key? value? keyNoun
                                keyCanonical left leftTree hleft
                              have rightKeys := hMap?_encoded_keys key? value? keyNoun
                                keyCanonical right rightTree hright
                              simp [HTree.keys, hMapKeyNouns, leftKeys, rightKeys,
                                keyCanonical key typedKey hkey]
termination_by noun.size
decreasing_by
  all_goals (simp_all [Noun.size]; omega)

/-- Successful exact `apt` decoding transfers raw key uniqueness to the typed h-map. -/
theorem hMapApt?_keysNodup (key? : Noun → Option κ) (value? : Noun → Option υ)
    (keyNoun : κ → Noun)
    (keyCanonical : ∀ noun key, key? noun = some key → keyNoun key = noun)
    (noun : Noun) (tree : HMap κ υ) (decoded : hMapApt? key? value? noun = some tree) :
    tree.keys.Nodup := by
  have apt := hMapApt?_sound key? value? noun tree decoded
  have rawNodup := hTreeApt?_keysNodup noun apt
  have structural : hMap? key? value? noun = some tree := by
    simp [hMapApt?, apt] at decoded
    exact decoded
  have encodedKeys := hMap?_encoded_keys key? value? keyNoun keyCanonical noun tree structural
  rw [← encodedKeys] at rawNodup
  exact rawNodup.of_map keyNoun

theorem hMapApt?_digest_keysNodup (value? : Noun → Option υ) (noun : Noun)
    (tree : HMap Digest υ) (decoded : hMapApt? digest? value? noun = some tree) :
    tree.keys.Nodup := by
  exact hMapApt?_keysNodup digest? value? digestNoun digest?_canonical noun tree decoded

theorem hMapApt?_name_keysNodup (value? : Noun → Option υ) (noun : Noun)
    (tree : HMap Name υ) (decoded : hMapApt? name? value? noun = some tree) :
    tree.keys.Nodup := by
  exact hMapApt?_keysNodup name? value? nameNoun name?_canonical noun tree decoded

theorem hashedDigests?_digestNoun (digest : Digest) :
    hashedDigests? (digestNoun digest) = some [digest] := by
  simp [hashedDigests?, digestNoun_roundtrip]

theorem gorHip?_self_digest (digest : Digest) :
    gorHip? (digestNoun digest) (digestNoun digest) = some false := by
  simp [gorHip?, hashedDigests?_digestNoun, digestListGreater]

theorem morHip?_self_digest (digest : Digest) :
    morHip? (digestNoun digest) (digestNoun digest) = some false := by
  simp [morHip?, hashedDigests?_digestNoun, digestListGreater]

/-- A direct `l` child whose key is smaller under `gor-hip` must be rejected even when the
    independent `mor-hip` heap priority is valid.  This is the minimized regression for the two
    control-flow errors found while proving canonical-map lookup refinement: inline `match`
    branches previously returned before recursive checks, and the `l`/`r` search bounds were
    transcribed in conventional rather than Hoon treap orientation. -/
theorem hTreeApt?_rejects_wrong_left_search_order :
    let root : NockchainTx.V1.Digest := ⟨2, 0, 0, 0, 2⟩
    let wrongLeft : NockchainTx.V1.Digest := ⟨1, 0, 0, 0, 1⟩
    let empty : Noun := .atom hmapTag
    hTreeApt?
      (.cell (.cell (digestNoun root) (.atom 22))
        (.cell
          (.cell (.cell (digestNoun wrongLeft) (.atom 11)) (.cell empty empty))
          empty)) = some false := by
  simp [hTreeApt?, hTreeAptBounds?, hTreeLowerBoundOkay?, hTreeUpperBoundOkay?,
    hTreeChildHeapOkay?, hMapRootKey?, hashedDigests?_digestNoun, gorHip?, morHip?,
    digestListGreater, digestGorGreater, digestMorGreater, hmapTag]

/-- A duplicate digest in a direct child is rejected by the strict search and heap constraints,
    independently of either value decoder. -/
theorem hMapApt?_rejects_duplicate_left (key? : Noun → Option κ)
    (value? : Noun → Option υ) (digest : Digest) (firstValue secondValue : Noun) :
    hMapApt? key? value?
      (.cell (.cell (digestNoun digest) firstValue)
        (.cell
          (.cell (.cell (digestNoun digest) secondValue)
            (.cell (.atom hmapTag) (.atom hmapTag)))
          (.atom hmapTag))) = none := by
  simp [hMapApt?, hTreeApt?, hTreeAptBounds?, hMapRootKey?, hmapTag,
    hTreeLowerBoundOkay?, hTreeUpperBoundOkay?, hTreeChildHeapOkay?,
    hashedDigests?_digestNoun, gorHip?_self_digest, morHip?_self_digest]

namespace VersionedTx

end VersionedTx

/-- Successful common-accumulator decoding exposes the two exact `h-map` acceptance judgments.
    This bridge lets semantic refinement reuse the universal `apt` uniqueness theorems without
    changing the pinned Hoon mold or retaining raw component nouns in `TxAccumulator`. -/
theorem txAccumulator?_map_decodes (tx? : Noun → Option τ) (noun : Noun)
    (accumulator : TxAccumulator τ)
    (decoded : txAccumulator? tx? noun = some accumulator) :
    ∃ balanceNoun txsNoun,
      hMapApt? name? versionedNote? balanceNoun = some accumulator.balance ∧
      hMapApt? digest? tx? txsNoun = some accumulator.txs := by
  cases noun with
  | atom value => simp [txAccumulator?] at decoded
  | cell balance rest =>
      cases rest with
      | atom value => simp [txAccumulator?] at decoded
      | cell height rest =>
          cases height with
          | cell head tail => simp [txAccumulator?] at decoded
          | atom height =>
              cases rest with
              | atom value => simp [txAccumulator?] at decoded
              | cell fees rest =>
                  cases fees with
                  | cell head tail => simp [txAccumulator?] at decoded
                  | atom fees =>
                      cases rest with
                      | atom value => simp [txAccumulator?] at decoded
                      | cell size txs =>
                          cases size with
                          | cell head tail => simp [txAccumulator?] at decoded
                          | atom size =>
                              cases hbalance : hMapApt? name? versionedNote? balance with
                              | none => simp [txAccumulator?, hbalance] at decoded
                              | some decodedBalance =>
                                  cases htxs : hMapApt? digest? tx? txs with
                                  | none => simp [txAccumulator?, hbalance, htxs] at decoded
                                  | some decodedTxs =>
                                      simp [txAccumulator?, hbalance, htxs] at decoded
                                      subst accumulator
                                      exact ⟨balance, txs, hbalance, htxs⟩

namespace RejectionCode

end RejectionCode

theorem knownRejection?_v1_before :
    knownRejection? RejectionCode.v1TxBeforeActivation = some .v1TxBeforeActivation := by
  simp [knownRejection?]

theorem knownRejection?_v0_after :
    knownRejection? RejectionCode.v0TxAfterCutoff = some .v0TxAfterCutoff := by
  simp [knownRejection?, RejectionCode.v1TxBeforeActivation,
    RejectionCode.v0TxAfterCutoff]

theorem knownRejection?_insufficient_fee :
    knownRejection? RejectionCode.v1InsufficientFee = some .v1InsufficientFee := by
  simp [knownRejection?, RejectionCode.v1TxBeforeActivation,
    RejectionCode.v0TxAfterCutoff, RejectionCode.v1InsufficientFee]

theorem knownRejection?_output_already_exists :
    knownRejection? RejectionCode.v1OutputAlreadyExists = some .v1OutputAlreadyExists := by
  simp [knownRejection?, RejectionCode.v1TxBeforeActivation,
    RejectionCode.v0TxAfterCutoff, RejectionCode.v1InsufficientFee,
    RejectionCode.v1OutputAlreadyExists]

theorem knownRejection?_input_missing :
    knownRejection? RejectionCode.v1InputMissing = some .v1InputMissing := by
  simp [knownRejection?, RejectionCode.v1TxBeforeActivation,
    RejectionCode.v0TxAfterCutoff, RejectionCode.v1InsufficientFee,
    RejectionCode.v1OutputAlreadyExists, RejectionCode.v1InputMissing]

theorem knownRejection?_v1_tx_invalid :
    knownRejection? RejectionCode.v1TxInvalid = some .v1TxInvalid := by
  simp [knownRejection?, RejectionCode.v1TxBeforeActivation,
    RejectionCode.v0TxAfterCutoff, RejectionCode.v1InsufficientFee,
    RejectionCode.v1OutputAlreadyExists, RejectionCode.v1InputMissing,
    RejectionCode.v1NoteDataExceedsMaxSize, RejectionCode.v1SpendVersionMismatch,
    RejectionCode.v1Spend0VerifyFailed, RejectionCode.v1Spend0GiftsFailed,
    RejectionCode.v1Spend1ParentHashFailed, RejectionCode.v1Spend1LockFailed,
    RejectionCode.v1Spend1GiftsFailed,
    RejectionCode.v1TxInvalid]

theorem knownRejection?_v0_tx_invalid :
    knownRejection? RejectionCode.v0TxInvalid = some .v0TxInvalid := by
  simp [knownRejection?, RejectionCode.v1TxBeforeActivation,
    RejectionCode.v0TxAfterCutoff, RejectionCode.v1InsufficientFee,
    RejectionCode.v1OutputAlreadyExists, RejectionCode.v1InputMissing,
    RejectionCode.v1NoteDataExceedsMaxSize, RejectionCode.v1SpendVersionMismatch,
    RejectionCode.v1Spend0VerifyFailed, RejectionCode.v1Spend0GiftsFailed,
    RejectionCode.v1Spend1ParentHashFailed, RejectionCode.v1Spend1LockFailed,
    RejectionCode.v1Spend1GiftsFailed,
    RejectionCode.v1TxInvalid, RejectionCode.v0TxInvalid]

theorem knownRejection?_v0_output_already_exists :
    knownRejection? RejectionCode.v0OutputAlreadyExists = some .v0OutputAlreadyExists := by
  simp [knownRejection?, RejectionCode.v1TxBeforeActivation,
    RejectionCode.v0TxAfterCutoff, RejectionCode.v1InsufficientFee,
    RejectionCode.v1OutputAlreadyExists, RejectionCode.v1InputMissing,
    RejectionCode.v1NoteDataExceedsMaxSize, RejectionCode.v1SpendVersionMismatch,
    RejectionCode.v1Spend0VerifyFailed, RejectionCode.v1Spend0GiftsFailed,
    RejectionCode.v1Spend1ParentHashFailed, RejectionCode.v1Spend1LockFailed,
    RejectionCode.v1Spend1GiftsFailed,
    RejectionCode.v1TxInvalid, RejectionCode.v0TxInvalid, RejectionCode.v0TimelockFailed,
    RejectionCode.v0OutputAlreadyExists]

theorem knownRejection?_process_crashed :
    knownRejection? RejectionCode.processCrashedNonDeterministic =
      some .processCrashedNonDeterministic := by
  simp [knownRejection?, RejectionCode.v1TxBeforeActivation,
    RejectionCode.v0TxAfterCutoff, RejectionCode.v1InsufficientFee,
    RejectionCode.v1OutputAlreadyExists, RejectionCode.v1InputMissing,
    RejectionCode.v1NoteDataExceedsMaxSize, RejectionCode.v1SpendVersionMismatch,
    RejectionCode.v1Spend0VerifyFailed, RejectionCode.v1Spend0GiftsFailed,
    RejectionCode.v1Spend1ParentHashFailed, RejectionCode.v1Spend1LockFailed,
    RejectionCode.v1Spend1GiftsFailed,
    RejectionCode.v1TxInvalid, RejectionCode.v0TxInvalid, RejectionCode.v0TimelockFailed,
    RejectionCode.v0OutputAlreadyExists, RejectionCode.v0InputMissing,
    RejectionCode.processCrashedNonDeterministic]

namespace KnownRejection

end KnownRejection

theorem knownRejection?_output_already_exists_semantic :
    (knownRejection? RejectionCode.v1OutputAlreadyExists).bind KnownRejection.v1Reason? =
      some NockchainTx.V1.RejectReason.outputAlreadyExists := by
  rw [knownRejection?_output_already_exists]
  rfl

theorem knownRejection?_input_missing_semantic :
    (knownRejection? RejectionCode.v1InputMissing).bind KnownRejection.v1Reason? =
      some NockchainTx.V1.RejectReason.inputMissing := by
  rw [knownRejection?_input_missing]
  rfl

theorem knownRejection?_v0_output_already_exists_semantic :
    (knownRejection? RejectionCode.v0OutputAlreadyExists).bind KnownRejection.v0Reason? =
      some NockchainTx.V0.RejectReason.outputAlreadyExists := by
  rw [knownRejection?_v0_output_already_exists]
  rfl

theorem knownRejection?_v0_tx_invalid_semantic :
    (knownRejection? RejectionCode.v0TxInvalid).bind KnownRejection.v0Reason? =
      some NockchainTx.V0.RejectReason.invalidTransaction := by
  rw [knownRejection?_v0_tx_invalid]
  rfl

theorem txResult?_failure_exact (tx? : Noun → Option τ) (reason : Nat) :
    txResult? tx? (.cell (.atom 1) (.atom reason)) = some (.failure reason) := by
  rfl

theorem txResult?_rejects_cell_reason (tx? : Noun → Option τ) (left right : Noun) :
    txResult? tx? (.cell (.atom 1) (.cell left right)) = none := by
  rfl

/-- The semantic note-data projection retains exactly the leaf count charged by Hoon's
    `num-of-leaves:shape (rep z-by ...)`, independently of canonical treap shape. -/
theorem noteDataToSemantic_wordCount (data : NoteData) :
    NockchainTx.V1.NoteData.wordCount (noteDataToSemantic data) = noteDataWordCount data := by
  simp [NockchainTx.V1.NoteData.wordCount, noteDataToSemantic, noteDataWordCount,
    ZTree.repWordCount, List.map_map, Function.comp_def]

/-- Unlike note data, witnesses retain their hax z-map noun.  Its leaf count is the payload sum
    plus one null branch per node and the final empty-tree atom, independently of treap shape. -/
theorem haxToSemantic_wordCount (hax : ZMap Digest Noun) :
    NockchainTx.V1.Witness.haxWordCount (haxToSemantic hax) =
      hax.nounWordCount fun (_, value) => 5 + value.leaves := by
  simp [NockchainTx.V1.Witness.haxWordCount, haxToSemantic, ZTree.nounWordCount,
    List.map_map, Function.comp_def, ZTree.tap_length]

theorem digestTreeToSemantic_tapAcc (tree : ZSet Digest) (acc : List Digest) :
    (digestTreeToSemantic tree).tapAcc acc = tree.tapAcc acc := by
  induction tree generalizing acc with
  | empty => rfl
  | node digest left right left_ih right_ih =>
      simp [digestTreeToSemantic, NockchainTx.V1.DigestTree.tapAcc,
        ZTree.tapAcc, left_ih, right_ih]

theorem digestTreeToSemantic_tap (tree : ZSet Digest) :
    (digestTreeToSemantic tree).tap = tree.tap := by
  simp [NockchainTx.V1.DigestTree.tap, ZTree.tap, digestTreeToSemantic_tapAcc]

/-! ### Canonical/semantic lock-hash agreement -/

/-- Retaining the canonical z-set tree in the semantic model preserves its exact Hoon hashable
    digest, including treap shape rather than merely its traversal order. -/
theorem digestTreeToSemantic_hash (tree : ZSet Digest) :
    (digestTreeToSemantic tree).hash exactLockHashOperations =
      (digestSetHashable tree).hash := by
  induction tree with
  | empty => rfl
  | node digest left right left_ih right_ih =>
      change NockchainTx.Tip5.hashTenDigest digest
          (NockchainTx.Tip5.hashTenDigest
            ((digestTreeToSemantic left).hash exactLockHashOperations)
            ((digestTreeToSemantic right).hash exactLockHashOperations)) =
        NockchainTx.Tip5.hashTenDigest digest
          (NockchainTx.Tip5.hashTenDigest
            (digestSetHashable left).hash (digestSetHashable right).hash)
      rw [left_ih, right_ih]

theorem timToSemantic_hash (tim : Tim) :
    (timToSemantic tim).hash exactLockHashOperations = (timHashable tim).hash := by
  rcases tim with ⟨⟨relativeMin, relativeMax⟩, ⟨absoluteMin, absoluteMax⟩⟩
  cases relativeMin <;> cases relativeMax <;> cases absoluteMin <;> cases absoluteMax <;> rfl

theorem pkhToSemantic_hash (pkh : Pkh) :
    (pkhToSemantic pkh).hash exactLockHashOperations = (pkhHashable pkh).hash := by
  rcases pkh with ⟨threshold, hashes⟩
  change NockchainTx.Tip5.hashTenDigest
      (NockchainTx.Tip5.Hashable.hashNounRecursive (.atom threshold))
      ((digestTreeToSemantic hashes).hash exactLockHashOperations) =
    NockchainTx.Tip5.hashTenDigest (NockchainTx.Tip5.hashNoun (.atom threshold))
      (digestSetHashable hashes).hash
  rw [NockchainTx.Tip5.Hashable.hashNounRecursive_atom,
    digestTreeToSemantic_hash]

theorem lockPrimitiveToSemantic_hash (primitive : LockPrimitive) :
    (lockPrimitiveToSemantic primitive).hash exactLockHashOperations =
      (lockPrimitiveHashable primitive).hash := by
  cases primitive with
  | pkh value =>
      change NockchainTx.Tip5.hashTenDigest
          (NockchainTx.Tip5.Hashable.hashNounRecursive (.atom pkhTag))
          ((pkhToSemantic value).hash exactLockHashOperations) =
        NockchainTx.Tip5.hashTenDigest (NockchainTx.Tip5.hashNoun (.atom pkhTag))
          (pkhHashable value).hash
      rw [NockchainTx.Tip5.Hashable.hashNounRecursive_atom, pkhToSemantic_hash]
  | tim value =>
      change NockchainTx.Tip5.hashTenDigest
          (NockchainTx.Tip5.Hashable.hashNounRecursive (.atom timTag))
          ((timToSemantic value).hash exactLockHashOperations) =
        NockchainTx.Tip5.hashTenDigest (NockchainTx.Tip5.hashNoun (.atom timTag))
          (timHashable value).hash
      rw [NockchainTx.Tip5.Hashable.hashNounRecursive_atom, timToSemantic_hash]
  | hax hashes =>
      change NockchainTx.Tip5.hashTenDigest
          (NockchainTx.Tip5.Hashable.hashNounRecursive (.atom haxTag))
          ((digestTreeToSemantic hashes).hash exactLockHashOperations) =
        NockchainTx.Tip5.hashTenDigest (NockchainTx.Tip5.hashNoun (.atom haxTag))
          (digestSetHashable hashes).hash
      rw [NockchainTx.Tip5.Hashable.hashNounRecursive_atom,
        digestTreeToSemantic_hash]
  | burn => rfl

/-- The semantic engine recomputes exactly the digest committed by canonical transaction hashing;
    a hand-constructed semantic witness cannot substitute a cached or unrelated condition digest. -/
theorem spendConditionToSemantic_hash (condition : SpendCondition) :
    (spendConditionToSemantic condition).hash exactLockHashOperations =
      (spendConditionHashable condition).hash := by
  induction condition with
  | nil => rfl
  | cons primitive condition ih =>
      change NockchainTx.Tip5.hashTenDigest
          ((lockPrimitiveToSemantic primitive).hash exactLockHashOperations)
          ((spendConditionToSemantic condition).hash exactLockHashOperations) =
        NockchainTx.Tip5.hashTenDigest (lockPrimitiveHashable primitive).hash
          (spendConditionHashable condition).hash
      rw [lockPrimitiveToSemantic_hash, ih]

end V1

end NockchainTx.Canonical

