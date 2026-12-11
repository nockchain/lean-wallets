/-
# Universal jam/cue round-trip

Kernel-checked proof that the executable canonical encoder and decoder are mutual inverses on every
finite noun. The generalized induction relates (rather than equates) encoder and decoder reference
tables because canonical `jam` may inline a repeated small atom while `cue` records its new offset.
-/

import Nock.Jam

namespace Nock.Jam

/-!
The proof is deliberately split into three layers:

1. `rubList_matBits_append` proves the self-delimiting atom code locally.
2. `parse_encode` carries the encoder/decoder reference relation through arbitrary subtrees.
3. `bytesToBits_bitsToBytes_prefix` accounts for zero padding in the final byte.

The final theorem has no malformed-input claim: it applies only to bytes produced by `jamBytes`.
It maps to NockVM's `jam`/`cue` serialization boundary pinned by the Nockchain submodule.
-/

theorem natBitsLE_succ (value count : Nat) :
    natBitsLE value (count + 1) = value.testBit 0 :: natBitsLE (value / 2) count := by
  simp only [natBitsLE, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro index _
  exact Nat.testBit_succ value index

theorem readNatLEList_natBitsLE_mod (value count : Nat) (suffix : List Bool) :
    readNatLEList (natBitsLE value count ++ suffix) count =
      .ok (value % 2 ^ count, suffix) := by
  induction count generalizing value with
  | zero => simp [natBitsLE, readNatLEList, Nat.mod_one]
  | succ count ih =>
      rw [show count + 1 = count.succ by omega, natBitsLE_succ]
      simp only [List.cons_append, readNatLEList]
      rw [ih]
      rw [Nat.pow_succ]
      change Except.map (fun a : Nat × List Bool =>
          ((if value.testBit 0 then 1 else 0) + 2 * a.fst, a.snd))
          (Except.ok (value / 2 % 2 ^ count, suffix)) = _
      rw [Except.map]
      simp only [Nat.testBit_zero, decide_eq_true_eq]
      congr 2
      rw [Nat.mul_comm (2 ^ count) 2, Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one value with hzero | hone
      · simp [hzero]
      · simp [hone]

theorem readNatLEList_natBitsLE_of_lt {value count : Nat} (suffix : List Bool)
    (hvalue : value < 2 ^ count) :
    readNatLEList (natBitsLE value count ++ suffix) count = .ok (value, suffix) := by
  rw [readNatLEList_natBitsLE_mod, Nat.mod_eq_of_lt hvalue]

theorem zeroRunList_replicate (zeros : Nat) (suffix : List Bool) :
    zeroRunList (List.replicate zeros false ++ true :: suffix) = .ok (zeros, suffix) := by
  induction zeros with
  | zero => rfl
  | succ zeros ih =>
      simp only [List.replicate_succ, List.cons_append, zeroRunList]
      rw [ih]
      rfl

theorem bitWidth_pos {value : Nat} (hvalue : value ≠ 0) : 0 < bitWidth value := by
  simp [bitWidth, hvalue]

theorem lt_two_pow_bitWidth (value : Nat) : value < 2 ^ bitWidth value := by
  by_cases hvalue : value = 0
  · simp [hvalue, bitWidth]
  · simpa [bitWidth, hvalue] using (Nat.lt_log2_self (n := value))

theorem leading_bit_and_low_bits {value : Nat} (hvalue : value ≠ 0) :
    2 ^ (bitWidth value - 1) + value % 2 ^ (bitWidth value - 1) = value := by
  have hwidth : bitWidth value - 1 = value.log2 := by simp [bitWidth, hvalue]
  rw [hwidth]
  have hp_le : 2 ^ value.log2 ≤ value := Nat.log2_self_le hvalue
  have hlt : value < 2 ^ (value.log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at hlt
  have hsub : value - 2 ^ value.log2 < 2 ^ value.log2 := by omega
  rw [Nat.mod_eq_sub_mod hp_le, Nat.mod_eq_of_lt hsub]
  omega

theorem rubList_matBits_append (value : Nat) (suffix : List Bool) :
    rubList (matBits value ++ suffix) = .ok (value, (matBits value).length, suffix) := by
  by_cases hvalue : value = 0
  · subst value
    rfl
  · let width := bitWidth value
    let widthWidth := bitWidth width
    have hwidth : width ≠ 0 := Nat.ne_of_gt (bitWidth_pos hvalue)
    have hwidthWidth : widthWidth ≠ 0 := Nat.ne_of_gt (bitWidth_pos hwidth)
    have hvalue_lt : value < 2 ^ width := lt_two_pow_bitWidth value
    simp only [matBits, if_neg hvalue, List.append_assoc]
    simp only [rubList, List.singleton_append]
    rw [zeroRunList_replicate]
    change Except.bind
      (Except.ok (widthWidth,
        natBitsLE width (widthWidth - 1) ++ (natBitsLE value width ++ suffix)))
      (fun result => if result.fst = 0 then .ok (0, 1, result.snd) else do
        let lowRemaining ← readNatLEList result.snd (result.fst - 1)
        let decodedWidth := 2 ^ (result.fst - 1) + lowRemaining.fst
        let valueRemaining ← readNatLEList lowRemaining.snd decodedWidth
        return (valueRemaining.fst,
          result.fst + 1 + (result.fst - 1) + decodedWidth, valueRemaining.snd)) = _
    rw [Except.bind]
    rw [if_neg hwidthWidth]
    rw [readNatLEList_natBitsLE_mod]
    change (do
      let (value', remaining) ←
        readNatLEList (natBitsLE value width ++ suffix)
          (2 ^ (widthWidth - 1) + width % 2 ^ (widthWidth - 1))
      pure (value', widthWidth + 1 + (widthWidth - 1) +
        (2 ^ (widthWidth - 1) + width % 2 ^ (widthWidth - 1)), remaining)) = _
    rw [leading_bit_and_low_bits hwidth]
    rw [readNatLEList_natBitsLE_of_lt suffix hvalue_lt]
    change Except.map (fun result : Nat × List Bool =>
      (result.fst, widthWidth + 1 + (widthWidth - 1) + width, result.snd))
      (Except.ok (value, suffix)) = _
    rw [Except.map]
    congr 2
    simp only [List.length_append, List.length_replicate, List.length_cons,
      natBitsLE]
    simp only [List.length_map, List.length_range]
    simp only [width, widthWidth]
    congr 1
    omega

def ReferencesBefore (cursor : Nat) (references : References) : Prop :=
  ∀ noun offset, (noun, offset) ∈ references → offset < cursor

theorem referencesBefore_mono {cursor next : Nat} {references : References}
    (hcursor : cursor ≤ next) (hbefore : ReferencesBefore cursor references) :
    ReferencesBefore next references := by
  intro noun offset hmem
  exact Nat.lt_of_lt_of_le (hbefore noun offset hmem) hcursor

def ReferencesFrom (start : Nat) (old new : References) : Prop :=
  ∀ noun offset, (noun, offset) ∈ new → (noun, offset) ∈ old ∨ start ≤ offset

theorem encode_references_from (noun : Nock.Noun) (cursor : Nat)
    (references : JamReferences) :
    ReferencesFrom cursor references (encode noun cursor references).references := by
  induction noun generalizing cursor references with
  | atom value =>
      simp only [encode]
      split
      · intro target offset hmem
        exact Or.inl hmem
      · intro target offset hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with hnew | hold
        · exact Or.inr (by omega)
        · exact Or.inl hold
  | cell head tail headIH tailIH =>
      simp only [encode]
      split
      · intro target offset hmem
        exact Or.inl hmem
      · let headResult := encode head (cursor + 2) references
        let tailCursor := cursor + 2 + headResult.bits.length
        let tailResult := encode tail tailCursor headResult.references
        intro target offset hmem
        change (target, offset) ∈ (Nock.Noun.cell head tail, cursor) ::
          tailResult.references at hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with hparent | htail
        · exact Or.inr (by omega)
        · rcases tailIH tailCursor headResult.references target offset htail with
            hhead | htailNew
          · rcases headIH (cursor + 2) references target offset hhead with hold | hheadNew
            · exact Or.inl hold
            · exact Or.inr (by omega)
          · exact Or.inr (by
              dsimp only [tailCursor] at htailNew
              omega)

def OffsetFresh (offset : Nat) (references : References) : Prop :=
  ∀ noun, (noun, offset) ∉ references

theorem referencesFrom_trans {start next : Nat} {old middle new : References}
    (hstart : start ≤ next) (hmiddle : ReferencesFrom start old middle)
    (hnew : ReferencesFrom next middle new) : ReferencesFrom start old new := by
  intro noun offset hmem
  rcases hnew noun offset hmem with hmiddleMem | hoffset
  · exact hmiddle noun offset hmiddleMem
  · exact Or.inr (Nat.le_trans hstart hoffset)

theorem referencesFrom_fresh {cursor start : Nat} {old new : References}
    (hbefore : ReferencesBefore cursor old) (hcursor : cursor < start)
    (hfrom : ReferencesFrom start old new) : OffsetFresh cursor new := by
  intro noun hmem
  rcases hfrom noun cursor hmem with hold | hnew
  · have := hbefore noun cursor hold
    omega
  · omega

theorem encode_references_before (noun : Nock.Noun) (cursor : Nat)
    (references : JamReferences) (hbefore : ReferencesBefore cursor references) :
    ReferencesBefore (cursor + (encode noun cursor references).bits.length)
      (encode noun cursor references).references := by
  induction noun generalizing cursor references with
  | atom value =>
      simp only [encode]
      split
      · apply referencesBefore_mono (by omega) hbefore
      · intro target offset hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with hnew | hold
        · have htarget := hnew.1
          have hoffset := hnew.2
          subst target
          subst offset
          simp [atomJamBits]
        · have holdLt := hbefore target offset hold
          omega
  | cell head tail headIH tailIH =>
      simp only [encode]
      split
      · apply referencesBefore_mono (by omega) hbefore
      · let headResult := encode head (cursor + 2) references
        let tailCursor := cursor + 2 + headResult.bits.length
        let tailResult := encode tail tailCursor headResult.references
        have hbeforeHead : ReferencesBefore (cursor + 2) references :=
          referencesBefore_mono (by omega) hbefore
        have hhead := headIH (cursor + 2) references hbeforeHead
        have htail := tailIH tailCursor headResult.references (by
          dsimp only [tailCursor]
          exact hhead)
        intro target offset hmem
        change (target, offset) ∈ (Nock.Noun.cell head tail, cursor) ::
          tailResult.references at hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with hparent | htailMem
        · have htarget := hparent.1
          have hoffset := hparent.2
          subst target
          subst offset
          simp only [List.length_cons, List.length_append]
          omega
        · have htailLt := htail target offset htailMem
          simp only [List.length_cons, List.length_append]
          dsimp only [tailCursor, headResult, tailResult] at htailLt
          omega

def ReferencesRel (jamReferences cueReferences : References) : Prop :=
  ∀ noun offset, lookupJamReference noun jamReferences = some offset →
    lookupReference offset cueReferences = some noun

theorem lookupReference_mem {noun : Nock.Noun} {offset : Nat}
    {references : References} (hlookup : lookupReference offset references = some noun) :
    (noun, offset) ∈ references := by
  induction references with
  | nil => simp [lookupReference] at hlookup
  | cons entry references ih =>
      rcases entry with ⟨candidate, candidateOffset⟩
      simp only [lookupReference] at hlookup
      split at hlookup
      · rename_i heq
        subst offset
        simp only [Option.some.injEq] at hlookup
        subst noun
        simp
      · exact List.mem_cons_of_mem _ (ih hlookup)

theorem referencesRel_right_cons {jamReferences cueReferences : References}
    {noun : Nock.Noun} {cursor : Nat} (hrel : ReferencesRel jamReferences cueReferences)
    (hfresh : OffsetFresh cursor cueReferences) :
    ReferencesRel jamReferences ((noun, cursor) :: cueReferences) := by
  intro target offset hlookup
  have hold := hrel target offset hlookup
  have hmem := lookupReference_mem hold
  have hcursor_ne : cursor ≠ offset := by
    intro heq
    subst offset
    exact hfresh target hmem
  simp [lookupReference, hcursor_ne, hold]

theorem referencesRel_cons {jamReferences cueReferences : References}
    {noun : Nock.Noun} {cursor : Nat} (hrel : ReferencesRel jamReferences cueReferences)
    (hfresh : OffsetFresh cursor cueReferences) :
    ReferencesRel ((noun, cursor) :: jamReferences) ((noun, cursor) :: cueReferences) := by
  intro target offset hlookup
  simp only [lookupJamReference] at hlookup
  split at hlookup
  · rename_i heq
    subst target
    simp only [Option.some.injEq] at hlookup
    subst offset
    simp [lookupReference]
  · rename_i hne
    have hold := hrel target offset hlookup
    have hmem := lookupReference_mem hold
    have hcursor_ne : cursor ≠ offset := by
      intro heq
      subst offset
      exact hfresh target hmem
    simp [lookupReference, hcursor_ne, hold]

theorem parse_atomJamBits_append (value cursor fuel : Nat) (suffix : List Bool)
    (references : References) (hfuel : 0 < fuel) :
    parse fuel cursor (atomJamBits value ++ suffix) references =
      .ok (.atom value, cursor + (atomJamBits value).length, suffix,
        (.atom value, cursor) :: references) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
      simp [atomJamBits, parse, rubList_matBits_append]
      change Except.map (fun result : Nat × Nat × List Bool =>
        (Nock.Noun.atom result.fst, cursor + 1 + result.2.fst, result.2.snd,
          (Nock.Noun.atom result.fst, cursor) :: references))
        (Except.ok (value, (matBits value).length, suffix)) = _
      rw [Except.map]
      change Except.ok (Nock.Noun.atom value, cursor + 1 + (matBits value).length, suffix,
        (Nock.Noun.atom value, cursor) :: references) = _
      have hcursor : cursor + 1 + (matBits value).length =
          cursor + ((matBits value).length + 1) := by omega
      rw [hcursor]

theorem parse_backreferenceJamBits_append (noun : Nock.Noun) (offset cursor fuel : Nat)
    (suffix : List Bool) (references : References) (hfuel : 0 < fuel)
    (hlookup : lookupReference offset references = some noun) :
    parse fuel cursor (backreferenceJamBits offset ++ suffix) references =
      .ok (noun, cursor + (backreferenceJamBits offset).length, suffix, references) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
      simp [backreferenceJamBits, parse, rubList_matBits_append]
      change Except.bind (Except.ok (offset, (matBits offset).length, suffix)) _ = _
      rw [Except.bind]
      rw [hlookup]
      change Except.ok (noun, cursor + 2 + (matBits offset).length, suffix, references) = _
      have hcursor : cursor + 2 + (matBits offset).length =
          cursor + ((matBits offset).length + 1 + 1) := by omega
      rw [hcursor]

theorem parse_cellBits_append (head tail : Nock.Noun) (headBits tailBits : List Bool)
    (cursor childFuel afterHead afterTail : Nat) (suffix : List Bool)
    (references headReferences tailReferences : References)
    (hhead : parse childFuel (cursor + 2) (headBits ++ tailBits ++ suffix) references =
      .ok (head, afterHead, tailBits ++ suffix, headReferences))
    (htail : parse childFuel afterHead (tailBits ++ suffix) headReferences =
      .ok (tail, afterTail, suffix, tailReferences)) :
    parse (childFuel + 1) cursor
        ((true :: false :: (headBits ++ tailBits)) ++ suffix) references =
      .ok (.cell head tail, afterTail, suffix, (.cell head tail, cursor) :: tailReferences) := by
  simp only [List.cons_append, parse, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, if_false, if_true]
  rw [hhead]
  change Except.bind (Except.ok (head, afterHead, tailBits ++ suffix, headReferences))
    (fun headResult => do
      let tailResult ← parse childFuel headResult.2.fst headResult.2.2.fst headResult.2.2.snd
      pure (Nock.Noun.cell headResult.fst tailResult.fst, tailResult.2.fst,
        tailResult.2.2.fst, (Nock.Noun.cell headResult.fst tailResult.fst, cursor) ::
          tailResult.2.2.snd)) = _
  rw [Except.bind]
  rw [htail]
  change Except.map (fun result : Nock.Noun × Nat × List Bool × References =>
      (Nock.Noun.cell head result.fst, result.2.fst, result.2.2.fst,
        (Nock.Noun.cell head result.fst, cursor) :: result.2.2.snd))
      (Except.ok (tail, afterTail, suffix, tailReferences)) = _
  rw [Except.map]

theorem parse_encode (noun : Nock.Noun) (cursor : Nat)
    (jamReferences cueReferences : References) (fuel : Nat) (suffix : List Bool)
    (hrel : ReferencesRel jamReferences cueReferences)
    (hjamBefore : ReferencesBefore cursor jamReferences)
    (hcueBefore : ReferencesBefore cursor cueReferences)
    (hfuel : (encode noun cursor jamReferences).bits.length < fuel) :
    ∃ decodedReferences,
      parse fuel cursor ((encode noun cursor jamReferences).bits ++ suffix) cueReferences =
        .ok (noun, cursor + (encode noun cursor jamReferences).bits.length,
          suffix, decodedReferences) ∧
      ReferencesRel (encode noun cursor jamReferences).references decodedReferences ∧
      ReferencesBefore (cursor + (encode noun cursor jamReferences).bits.length)
        decodedReferences ∧
      ReferencesFrom cursor cueReferences decodedReferences := by
  induction noun generalizing cursor jamReferences cueReferences fuel suffix with
  | atom value =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [encode] at hfuel ⊢
          split
          · rename_i offset hlookup
            split
            · let decodedReferences := (Nock.Noun.atom value, cursor) :: cueReferences
              refine ⟨decodedReferences, ?_, ?_, ?_, ?_⟩
              · exact parse_atomJamBits_append value cursor (fuel + 1) suffix
                  cueReferences (by omega)
              · apply referencesRel_right_cons hrel
                intro target hmem
                have := hcueBefore target cursor hmem
                omega
              · intro target targetOffset hmem
                simp only [decodedReferences, List.mem_cons, Prod.mk.injEq] at hmem
                rcases hmem with hnew | hold
                · have hoffset := hnew.2
                  subst targetOffset
                  simp [atomJamBits]
                · have := hcueBefore target targetOffset hold
                  omega
              · intro target targetOffset hmem
                simp only [decodedReferences, List.mem_cons, Prod.mk.injEq] at hmem
                rcases hmem with hnew | hold
                · exact Or.inr (by omega)
                · exact Or.inl hold
            · refine ⟨cueReferences, ?_, hrel, ?_, ?_⟩
              · have hbackref := hrel (.atom value) offset hlookup
                exact parse_backreferenceJamBits_append (.atom value) offset cursor
                  (fuel + 1) suffix cueReferences (by omega) hbackref
              · apply referencesBefore_mono (by omega) hcueBefore
              · intro target targetOffset hmem
                exact Or.inl hmem
          · let decodedReferences := (Nock.Noun.atom value, cursor) :: cueReferences
            refine ⟨decodedReferences, ?_, ?_, ?_, ?_⟩
            · exact parse_atomJamBits_append value cursor (fuel + 1) suffix
                cueReferences (by omega)
            · apply referencesRel_cons hrel
              intro target hmem
              have := hcueBefore target cursor hmem
              omega
            · intro target targetOffset hmem
              simp only [decodedReferences, List.mem_cons, Prod.mk.injEq] at hmem
              rcases hmem with hnew | hold
              · have hoffset := hnew.2
                subst targetOffset
                simp [atomJamBits]
              · have := hcueBefore target targetOffset hold
                omega
            · intro target targetOffset hmem
              simp only [decodedReferences, List.mem_cons, Prod.mk.injEq] at hmem
              rcases hmem with hnew | hold
              · exact Or.inr (by omega)
              · exact Or.inl hold
  | cell head tail headIH tailIH =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          simp only [encode] at hfuel ⊢
          split
          · rename_i offset hlookup
            refine ⟨cueReferences, ?_, hrel, ?_, ?_⟩
            · have hbackref := hrel (.cell head tail) offset hlookup
              exact parse_backreferenceJamBits_append (.cell head tail) offset cursor
                (fuel + 1) suffix cueReferences (by omega) hbackref
            · apply referencesBefore_mono (by omega) hcueBefore
            · intro target targetOffset hmem
              exact Or.inl hmem
          · let headResult := encode head (cursor + 2) jamReferences
            rename_i hnone
            simp [hnone] at hfuel
            let tailCursor := cursor + 2 + headResult.bits.length
            let tailResult := encode tail tailCursor headResult.references
            have hjamBeforeHead : ReferencesBefore (cursor + 2) jamReferences :=
              referencesBefore_mono (by omega) hjamBefore
            have hcueBeforeHead : ReferencesBefore (cursor + 2) cueReferences :=
              referencesBefore_mono (by omega) hcueBefore
            have hheadFuel : headResult.bits.length < fuel := by
              dsimp only [headResult]
              omega
            obtain ⟨headCueReferences, hheadParse, hheadRel, hheadCueBefore, hheadFrom⟩ :=
              headIH (cursor + 2) jamReferences cueReferences fuel
                (tailResult.bits ++ suffix) hrel hjamBeforeHead hcueBeforeHead hheadFuel
            have hheadJamBefore :=
              encode_references_before head (cursor + 2) jamReferences hjamBeforeHead
            have htailFuel : tailResult.bits.length < fuel := by
              dsimp only [tailResult, tailCursor, headResult]
              omega
            obtain ⟨tailCueReferences, htailParse, htailRel, htailCueBefore, htailFrom⟩ :=
              tailIH tailCursor headResult.references headCueReferences fuel suffix hheadRel (by
                dsimp only [tailCursor, headResult]
                exact hheadJamBefore) (by
                dsimp only [tailCursor, headResult]
                exact hheadCueBefore) htailFuel
            let decodedReferences := (Nock.Noun.cell head tail, cursor) :: tailCueReferences
            refine ⟨decodedReferences, ?_, ?_, ?_, ?_⟩
            · have hparse := parse_cellBits_append head tail headResult.bits tailResult.bits
                cursor fuel (cursor + 2 + headResult.bits.length)
                (tailCursor + tailResult.bits.length) suffix cueReferences
                headCueReferences tailCueReferences (by
                  dsimp only [headResult, tailResult] at hheadParse ⊢
                  rw [List.append_assoc]
                  exact hheadParse) (by
                  dsimp only [tailCursor, headResult, tailResult] at htailParse ⊢
                  exact htailParse)
              dsimp only [decodedReferences]
              have hend : tailCursor + tailResult.bits.length =
                  cursor + (true :: false :: (headResult.bits ++ tailResult.bits)).length := by
                dsimp only [tailCursor]
                simp only [List.length_cons, List.length_append]
                omega
              rw [← hend]
              exact hparse
            · apply referencesRel_cons htailRel
              have htailFromOld : ReferencesFrom (cursor + 2) cueReferences
                  tailCueReferences := by
                exact referencesFrom_trans (by
                  dsimp only [tailCursor]
                  omega) hheadFrom htailFrom
              exact referencesFrom_fresh hcueBefore (by omega) htailFromOld
            · intro target targetOffset hmem
              simp only [decodedReferences, List.mem_cons, Prod.mk.injEq] at hmem
              rcases hmem with hparent | htailMem
              · have hoffset := hparent.2
                subst targetOffset
                simp only [List.length_cons, List.length_append]
                omega
              · have htailLt := htailCueBefore target targetOffset htailMem
                simp only [List.length_cons, List.length_append]
                dsimp only [tailCursor, headResult, tailResult] at htailLt
                omega
            · intro target targetOffset hmem
              simp only [decodedReferences, List.mem_cons, Prod.mk.injEq] at hmem
              rcases hmem with hparent | htailMem
              · exact Or.inr (by omega)
              · rcases htailFrom target targetOffset htailMem with hheadMem | htailNew
                · rcases hheadFrom target targetOffset hheadMem with hold | hheadNew
                  · exact Or.inl hold
                  · exact Or.inr (by omega)
                · exact Or.inr (by
                    dsimp only [tailCursor] at htailNew
                    omega)

theorem natBitsLE_packedByte (b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ : Bool) :
    natBitsLE (packedByte b₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇) 8 =
      [b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇] := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    cases b₄ <;> cases b₅ <;> cases b₆ <;> cases b₇ <;> decide

theorem bytesToBits_bitsToBytes_prefix : ∀ bits : List Bool,
    ∃ padding, (bytesToBits (bitsToBytes bits)).toList = bits ++ padding
  | [] => ⟨[], rfl⟩
  | [b₀] => ⟨[false, false, false, false, false, false, false], by
      simp [bitsToBytes, bytesToBits, natBitsLE_packedByte]⟩
  | [b₀, b₁] => ⟨[false, false, false, false, false, false], by
      simp [bitsToBytes, bytesToBits, natBitsLE_packedByte]⟩
  | [b₀, b₁, b₂] => ⟨[false, false, false, false, false], by
      simp [bitsToBytes, bytesToBits, natBitsLE_packedByte]⟩
  | [b₀, b₁, b₂, b₃] => ⟨[false, false, false, false], by
      simp [bitsToBytes, bytesToBits, natBitsLE_packedByte]⟩
  | [b₀, b₁, b₂, b₃, b₄] => ⟨[false, false, false], by
      simp [bitsToBytes, bytesToBits, natBitsLE_packedByte]⟩
  | [b₀, b₁, b₂, b₃, b₄, b₅] => ⟨[false, false], by
      simp [bitsToBytes, bytesToBits, natBitsLE_packedByte]⟩
  | [b₀, b₁, b₂, b₃, b₄, b₅, b₆] => ⟨[false], by
      simp [bitsToBytes, bytesToBits, natBitsLE_packedByte]⟩
  | b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: b₅ :: b₆ :: b₇ :: rest => by
      obtain ⟨padding, ih⟩ := bytesToBits_bitsToBytes_prefix rest
      refine ⟨padding, ?_⟩
      have ih' : (bitsToBytes rest).flatMap (fun byte => natBitsLE byte 8) =
          rest ++ padding := by simpa [bytesToBits] using ih
      simp [bitsToBytes, bytesToBits, natBitsLE_packedByte, ih']

theorem cueBytes_jamBytes (noun : Nock.Noun) :
    cueBytes (jamBytes noun) = .ok noun := by
  obtain ⟨padding, hpadding⟩ := bytesToBits_bitsToBytes_prefix (jamBits noun)
  let packedBits := bytesToBits (jamBytes noun)
  have hpacked : packedBits.toList = (encode noun 0 []).bits ++ padding := by
    simpa [packedBits, jamBytes, jamBits] using hpadding
  have hfuel : (encode noun 0 []).bits.length < packedBits.size + 1 := by
    have hlength := congrArg List.length hpacked
    rw [Array.length_toList] at hlength
    simp only [List.length_append] at hlength
    omega
  obtain ⟨decodedReferences, hparse, _, _, _⟩ :=
    parse_encode noun 0 [] [] (packedBits.size + 1) padding (by
      intro target offset hlookup
      simp [lookupJamReference] at hlookup) (by
      intro target offset hmem
      simp at hmem) (by
      intro target offset hmem
      simp at hmem) hfuel
  simp only [cueBytes]
  change (do
    let result ← parse (packedBits.size + 1) 0 packedBits.toList []
    pure result.fst) = .ok noun
  rw [hpacked, hparse]
  change Except.map (fun result : Nock.Noun × Nat × List Bool × References => result.fst)
    (Except.ok (noun, 0 + (encode noun 0 []).bits.length, padding, decodedReferences)) =
      .ok noun
  rw [Except.map]

end Nock.Jam
