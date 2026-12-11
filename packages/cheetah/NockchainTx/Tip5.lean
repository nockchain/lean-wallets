/-
# Canonical Nockchain TIP5 and hashable nouns

Executable Lean transcription of the canonical seven-round TIP5 implementation at Nockchain
commit `ad00ce97c0ac04ea8c1a1e48517b2cd7a7ec00c0`.

The pinned Rust implementation uses Montgomery arithmetic and an optimized cyclotomic MDS.  This
model keeps the same Montgomery representation and byte lookup S-box, but uses the Rust test
suite's equivalent dense circulant MDS formula.  That makes the consensus mapping reviewable
without importing the implementation's signed-integer/Karatsuba optimization machinery.
-/
-- Modified from the original: definitions moved into NockchainTx/Tip5Defs.lean, which this file imports (`private` dropped on helper defs the proof module also uses).

import NockchainTx.Tip5Defs
import Mathlib.Data.Prod.Lex
import NockchainTx.CurrentV1

namespace NockchainTx
namespace Tip5

open Nock
open NockchainTx.V1

/-! ## Zoon noun ordering -/

private theorem natLess_swap_of_ne (left right : Nat) (hne : left ≠ right) :
    decide (right < left) = !(decide (left < right)) := by
  by_cases hless : left < right
  · have hnot : ¬right < left := by omega
    simp [hless, hnot]
  · have hreverse : right < left := by omega
    simp [hless, hreverse]

private theorem natLe_swap_of_ne (left right : Nat) (hne : left ≠ right) :
    decide (right ≤ left) = !(decide (left ≤ right)) := by
  by_cases hle : left ≤ right
  · have hnot : ¬right ≤ left := by omega
    simp [hle, hnot]
  · have hreverse : right ≤ left := by omega
    simp [hle, hreverse]

private theorem digestLess_swap_of_ne (left right : Digest) (hne : left ≠ right) :
    digestLess right left = !digestLess left right := by
  rcases left with ⟨a0, a1, a2, a3, a4⟩
  rcases right with ⟨b0, b1, b2, b3, b4⟩
  by_cases h4 : a4 = b4
  · subst b4
    by_cases h3 : a3 = b3
    · subst b3
      by_cases h2 : a2 = b2
      · subst b2
        by_cases h1 : a1 = b1
        · subst b1
          have h0 : a0 ≠ b0 := by
            intro heq
            subst b0
            exact hne rfl
          simpa [digestLess] using natLess_swap_of_ne a0 b0 h0
        · simpa [digestLess, h1, Ne.symm h1] using natLess_swap_of_ne a1 b1 h1
      · simpa [digestLess, h2, Ne.symm h2] using natLess_swap_of_ne a2 b2 h2
    · simpa [digestLess, h3, Ne.symm h3] using natLess_swap_of_ne a3 b3 h3
  · simpa [digestLess, h4, Ne.symm h4] using natLess_swap_of_ne a4 b4 h4

/-- Hoon's weak structural `dor-tip` becomes a strict complementary order on unequal nouns. -/
theorem dorTip_swap_of_ne (left right : Noun) (hne : left ≠ right) :
    dorTip right left = !dorTip left right := by
  induction left generalizing right with
  | atom left =>
      cases right with
      | atom right =>
          simpa [dorTip] using natLe_swap_of_ne left right (by simpa using hne)
      | cell rightHead rightTail => simp [dorTip]
  | cell leftHead leftTail head_ih tail_ih =>
      cases right with
      | atom right => simp [dorTip]
      | cell rightHead rightTail =>
          by_cases hhead : leftHead = rightHead
          · subst rightHead
            have htail : leftTail ≠ rightTail := by
              intro heq
              subst rightTail
              exact hne rfl
            simpa [dorTip] using tail_ih rightTail htail
          · have hhead' : rightHead ≠ leftHead := Ne.symm hhead
            simpa [dorTip, hhead, hhead'] using head_ih rightHead hhead

/-- Successful `gor-tip` comparisons reverse on unequal nouns. -/
theorem gorTip?_swap_of_ne (left right : Noun) (result : Bool) (hne : left ≠ right)
    (hresult : gorTip? left right = some result) :
    gorTip? right left = some (!result) := by
  cases hleft : hashNoun? left with
  | none => simp [gorTip?, hleft] at hresult
  | some leftTip =>
      cases hright : hashNoun? right with
      | none => simp [gorTip?, hleft, hright] at hresult
      | some rightTip =>
          by_cases htips : leftTip = rightTip
          · subst rightTip
            simp [gorTip?, hleft, hright] at hresult ⊢
            subst result
            exact dorTip_swap_of_ne left right hne
          · have htips' : rightTip ≠ leftTip := Ne.symm htips
            simp [gorTip?, hleft, hright, htips, htips'] at hresult ⊢
            subst result
            exact digestLess_swap_of_ne leftTip rightTip htips

theorem gorTip?_swap_eq_none (left right : Noun) :
    gorTip? left right = none ↔ gorTip? right left = none := by
  cases hleft : hashNoun? left <;> cases hright : hashNoun? right <;>
    simp [gorTip?, hleft, hright]

/-- Successful `mor-tip` comparisons reverse on unequal nouns. -/
theorem morTip?_swap_of_ne (left right : Noun) (result : Bool) (hne : left ≠ right)
    (hresult : morTip? left right = some result) :
    morTip? right left = some (!result) := by
  cases hleft : hashNoun? left with
  | none => simp [morTip?, hleft] at hresult
  | some leftTip =>
      cases hright : hashNoun? right with
      | none => simp [morTip?, hleft, hright] at hresult
      | some rightTip =>
          let leftDouble := hashTenDigest leftTip leftTip
          let rightDouble := hashTenDigest rightTip rightTip
          by_cases hdoubles : leftDouble = rightDouble
          · simp [morTip?, hleft, hright, leftDouble, rightDouble, hdoubles] at hresult ⊢
            subst result
            exact dorTip_swap_of_ne left right hne
          · have hdoubles' : rightDouble ≠ leftDouble := Ne.symm hdoubles
            simp [morTip?, hleft, hright, leftDouble, rightDouble, hdoubles,
              hdoubles'] at hresult ⊢
            subst result
            exact digestLess_swap_of_ne leftDouble rightDouble hdoubles

theorem morTip?_swap_eq_none (left right : Noun) :
    morTip? left right = none ↔ morTip? right left = none := by
  cases hleft : hashNoun? left <;> cases hright : hashNoun? right <;>
    simp [morTip?, hleft, hright]

private def digestLexKey (digest : Digest) :=
  toLex (digest.limb4,
    toLex (digest.limb3,
      toLex (digest.limb2,
        toLex (digest.limb1, digest.limb0))))

private theorem digestLess_eq_decide_lex (left right : Digest) :
    digestLess left right = decide (digestLexKey left < digestLexKey right) := by
  by_cases h4 : left.limb4 = right.limb4
  · by_cases h3 : left.limb3 = right.limb3
    · by_cases h2 : left.limb2 = right.limb2
      · by_cases h1 : left.limb1 = right.limb1
        · simp [digestLess, digestLexKey, Prod.Lex.toLex_lt_toLex, h4, h3, h2, h1]
        · simp [digestLess, digestLexKey, Prod.Lex.toLex_lt_toLex, h4, h3, h2, h1]
      · simp [digestLess, digestLexKey, Prod.Lex.toLex_lt_toLex, h4, h3, h2]
    · simp [digestLess, digestLexKey, Prod.Lex.toLex_lt_toLex, h4, h3]
  · simp [digestLess, digestLexKey, Prod.Lex.toLex_lt_toLex, h4]

/-- TIP5 digest comparison is a strict transitive order, realized as a five-limb lexicographic
    order with the most significant limb first. -/
theorem digestLess_trans (left middle right : Digest)
    (hlm : digestLess left middle = true) (hmr : digestLess middle right = true) :
    digestLess left right = true := by
  have hlm' : digestLexKey left < digestLexKey middle := by
    simpa only [digestLess_eq_decide_lex, decide_eq_true_eq] using hlm
  have hmr' : digestLexKey middle < digestLexKey right := by
    simpa only [digestLess_eq_decide_lex, decide_eq_true_eq] using hmr
  simpa only [digestLess_eq_decide_lex, decide_eq_true_eq] using lt_trans hlm' hmr'

/-- Hoon's structural collision fallback is a transitive weak lexicographic order. -/
theorem dorTip_trans (left middle right : Noun)
    (hlm : dorTip left middle = true) (hmr : dorTip middle right = true) :
    dorTip left right = true := by
  induction left generalizing middle right with
  | atom leftValue =>
      cases middle with
      | atom middleValue =>
          cases right with
          | atom rightValue => simp [dorTip] at hlm hmr ⊢; omega
          | cell rightHead rightTail => simp [dorTip]
      | cell middleHead middleTail =>
          cases right with
          | atom rightValue => simp [dorTip] at hmr
          | cell rightHead rightTail => simp [dorTip]
  | cell leftHead leftTail head_ih tail_ih =>
      cases middle with
      | atom middleValue => simp [dorTip] at hlm
      | cell middleHead middleTail =>
          cases right with
          | atom rightValue => simp [dorTip] at hmr
          | cell rightHead rightTail =>
              by_cases hlmHead : leftHead = middleHead
              · subst middleHead
                by_cases hmrHead : leftHead = rightHead
                · subst rightHead
                  have hlmTail : dorTip leftTail middleTail = true := by
                    simpa [dorTip] using hlm
                  have hmrTail : dorTip middleTail rightTail = true := by
                    simpa [dorTip] using hmr
                  simpa [dorTip] using tail_ih middleTail rightTail hlmTail hmrTail
                · simpa [dorTip, hmrHead] using hmr
              · by_cases hmrHead : middleHead = rightHead
                · subst rightHead
                  simpa [dorTip, hlmHead] using hlm
                · have hhead : dorTip leftHead rightHead = true :=
                    head_ih middleHead rightHead (by simpa [dorTip, hlmHead] using hlm)
                      (by simpa [dorTip, hmrHead] using hmr)
                  have hne : leftHead ≠ rightHead := by
                    intro heq
                    subst rightHead
                    have hswap := dorTip_swap_of_ne leftHead middleHead hlmHead
                    have hlmHeadValue : dorTip leftHead middleHead = true := by
                      simpa [dorTip, hlmHead] using hlm
                    have hmrHeadValue : dorTip middleHead leftHead = true := by
                      simpa [dorTip, hmrHead] using hmr
                    rw [hlmHeadValue, hmrHeadValue] at hswap
                    simp at hswap
                  simpa [dorTip, hne] using hhead

private theorem digestFallback_trans (left middle right : Noun)
    (leftKey middleKey rightKey : Digest)
    (hlm : (if leftKey = middleKey then dorTip left middle
      else digestLess leftKey middleKey) = true)
    (hmr : (if middleKey = rightKey then dorTip middle right
      else digestLess middleKey rightKey) = true) :
    (if leftKey = rightKey then dorTip left right else digestLess leftKey rightKey) = true := by
  by_cases hlmKey : leftKey = middleKey
  · subst middleKey
    by_cases hmrKey : leftKey = rightKey
    · subst rightKey
      simp [dorTip_trans left middle right (by simpa using hlm) (by simpa using hmr)]
    · simpa [hmrKey] using hmr
  · by_cases hmrKey : middleKey = rightKey
    · subst rightKey
      simpa [hlmKey] using hlm
    · have hleftMiddle : digestLess leftKey middleKey = true := by
        simpa [hlmKey] using hlm
      have hmiddleRight : digestLess middleKey rightKey = true := by
        simpa [hmrKey] using hmr
      have hleftRight : digestLess leftKey rightKey = true :=
        digestLess_trans leftKey middleKey rightKey hleftMiddle hmiddleRight
      have hlrKey : leftKey ≠ rightKey := by
        intro heq
        subst rightKey
        simp [digestLess] at hleftRight
      simpa [hlrKey] using hleftRight

/-- Successful `gor-tip` comparisons compose transitively across three hashable nouns. -/
theorem gorTip?_trans (left middle right : Noun)
    (hlm : gorTip? left middle = some true)
    (hmr : gorTip? middle right = some true) :
    gorTip? left right = some true := by
  cases hleft : hashNoun? left with
  | none => simp [gorTip?, hleft] at hlm
  | some leftKey =>
      cases hmiddle : hashNoun? middle with
      | none => simp [gorTip?, hleft, hmiddle] at hlm
      | some middleKey =>
          cases hright : hashNoun? right with
          | none => simp [gorTip?, hmiddle, hright] at hmr
          | some rightKey =>
              have hlm' : (if leftKey = middleKey then dorTip left middle
                  else digestLess leftKey middleKey) = true := by
                simpa [gorTip?, hleft, hmiddle] using hlm
              have hmr' : (if middleKey = rightKey then dorTip middle right
                  else digestLess middleKey rightKey) = true := by
                simpa [gorTip?, hmiddle, hright] using hmr
              have result := digestFallback_trans left middle right
                leftKey middleKey rightKey hlm' hmr'
              simpa [gorTip?, hleft, hright] using congrArg some result

private theorem morTip_eq_orderNounBy (left right : Noun) :
    morTip? left right = orderNounBy? priorityNoun? left right := by
  cases hleft : hashNoun? left <;> cases hright : hashNoun? right <;>
    simp [morTip?, orderNounBy?, priorityNoun?, hleft, hright]

private theorem orderNounBy?_trans (key? : Noun → Option Digest) (left middle right : Noun)
    (hlm : orderNounBy? key? left middle = some true)
    (hmr : orderNounBy? key? middle right = some true) :
    orderNounBy? key? left right = some true := by
  cases hleft : key? left with
  | none => simp [orderNounBy?, hleft] at hlm
  | some leftKey =>
      cases hmiddle : key? middle with
      | none => simp [orderNounBy?, hleft, hmiddle] at hlm
      | some middleKey =>
          cases hright : key? right with
          | none => simp [orderNounBy?, hmiddle, hright] at hmr
          | some rightKey =>
              have hlm' : (if leftKey = middleKey then dorTip left middle
                  else digestLess leftKey middleKey) = true := by
                simpa [orderNounBy?, hleft, hmiddle] using hlm
              have hmr' : (if middleKey = rightKey then dorTip middle right
                  else digestLess middleKey rightKey) = true := by
                simpa [orderNounBy?, hmiddle, hright] using hmr
              have result := digestFallback_trans left middle right
                leftKey middleKey rightKey hlm' hmr'
              simpa [orderNounBy?, hleft, hright] using congrArg some result

/-- Successful `mor-tip` priority comparisons compose transitively across three hashable nouns. -/
theorem morTip?_trans (left middle right : Noun)
    (hlm : morTip? left middle = some true)
    (hmr : morTip? middle right = some true) :
    morTip? left right = some true := by
  rw [morTip_eq_orderNounBy] at hlm hmr ⊢
  exact orderNounBy?_trans priorityNoun? left middle right hlm hmr

theorem dorTip_self (noun : Noun) : dorTip noun noun = true := by
  induction noun with
  | atom value => simp [dorTip]
  | cell head tail head_ih tail_ih => simp [dorTip, tail_ih]

theorem gorTip_self (noun : Noun) (digest : Digest)
    (hashes : hashNoun? noun = some digest) : gorTip? noun noun = some true := by
  simp [gorTip?, hashes, dorTip_self]

theorem morTip_self (noun : Noun) (digest : Digest)
    (hashes : hashNoun? noun = some digest) : morTip? noun noun = some true := by
  simp [morTip?, hashes, dorTip_self]

namespace Hashable

theorem hashNounRecursive_atom (value : Nat) :
    hashNounRecursive (.atom value) = hashNoun (.atom value) := by
  rfl

theorem hashNounRecursive_cell (left right : Noun) :
    hashNounRecursive (.cell left right) =
      hashTenDigest (hashNounRecursive left) (hashNounRecursive right) := by
  rfl

end Hashable

theorem nounLeaves_length (noun : Noun) : (nounLeaves noun).length = noun.leaves := by
  induction noun with
  | atom value => rfl
  | cell left right left_ih right_ih =>
      simp [nounLeaves, Noun.leaves, left_ih, right_ih]

theorem nounDyck_length_add_two (noun : Noun) :
    (nounDyck noun).length + 2 = 2 * noun.leaves := by
  induction noun with
  | atom value => rfl
  | cell left right left_ih right_ih =>
      simp only [nounDyck, List.length_cons, List.length_append, Noun.leaves]
      omega

end Tip5
end NockchainTx

