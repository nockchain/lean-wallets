/-
# Bridge deposit crediting

A transcription of the release bridge's deposit extraction: `+extract-deposit-intent`,
`+credit-entries`, `+parse-recipient`, the bridge fee, and the stop decision taken in
`+incoming-nockchain-block`.  Source: `hoon/apps/bridge/nock.hoon` (per-seed deposit-crediting
release model; activation height 154,500, lines corresponding to deposit intent extraction and
incoming block dispatch).

The bridge sees one merged output per lock root.  Below the credit height it mints the merged
output's `%bridge` entry and full assets (pre-activation legacy behavior).  From that height it
credits each `%bridge` entry only with the seeds that carry it, plus, once parent hashes are bound,
untagged seeds whose spend tags exactly that entry; it mints when exactly one entry qualifies,
stops when several do, and otherwise leaves the value in the bridge wallet.

The main results are `extract_honest_deposit` (an output holding a deposit credited to one entry
mints to that entry's recipient or stops the bridge) and `process_ok_honest_deposit` (the same for
the depositor's spends in any accepted transaction, whatever else its assembler adds).  (External
differential conformance notes are not bundled in this standalone snapshot.)
-/

import NockchainTx.SpendBinding

namespace NockchainTx
namespace BridgeCredit

open V1

/-! ## Transcription -/

/-- The cord `%base`. -/
def baseTag : Nat := 0x65736162

/-- `+parse-recipient`: `;;(bridge-deposit-data …)` then `+based-to-evm-address`, under `mole`.
    The entry must be `[0 [%base [a [b c]]]]` with three field-based atoms. -/
def parseRecipient (fieldPrime : Nat) : Nock.Noun → Option Nat
  | .cell (.atom 0) (.cell (.atom tag) (.cell (.atom a) (.cell (.atom b) (.atom c)))) =>
      if tag == baseTag && decide (a < fieldPrime) && decide (b < fieldPrime) &&
          decide (c < fieldPrime) then
        some (a + fieldPrime * b + fieldPrime * fieldPrime * c)
      else
        none
  | _ => none

/-- The bridge state the extraction reads. -/
structure Config where
  fieldPrime : Nat
  /-- `(mul minimum-event-nocks nicks-per-nock)` -/
  minimumNicks : Nat
  nicksFeePerNock : Nat
  /-- `+deposit-seed-credit-height` -/
  creditHeight : Nat
  /-- `+parent-hash-binding-height` -/
  bindingHeight : Nat
  /-- `(first:nname bridge-lock-root)` -/
  bridgeFirstName : Digest

/-- A seed's `%bridge` entry. -/
def entry? (seed : Seed) : Option Nock.Noun := WalletPin.entry? seed.noteData WalletPin.bridgeKey

/-- The distinct `%bridge` entries carried by seeds with parent hash `parent`. -/
def spendEntries (seeds : List Seed) (parent : Digest) : List Nock.Noun :=
  ((seeds.filter fun seed => seed.parentHash == parent).filterMap entry?).dedup

/-- `credit-to` inside `+credit-entries`. -/
def creditTo (bound : Bool) (seeds : List Seed) (seed : Seed) : Option Nock.Noun :=
  match entry? seed with
  | some entry => some entry
  | none =>
      if bound then
        match spendEntries seeds seed.parentHash with
        | [entry] => some entry
        | _ => none
      else
        none

/-- One step of the `totals` fold: add `gift` to `entry`'s running total, or start it. -/
def addCredit (acc : List (Nock.Noun × Nat)) (entry : Nock.Noun) (gift : Nat) :
    List (Nock.Noun × Nat) :=
  if acc.any (·.1 == entry) then
    acc.map fun credit => (credit.1, if credit.1 == entry then credit.2 + gift else credit.2)
  else
    (entry, gift) :: acc

/-- `totals` inside `+credit-entries`. -/
def totals (bound : Bool) (seeds : List Seed) : List (Nock.Noun × Nat) :=
  seeds.foldl (fun acc seed =>
    match creditTo bound seeds seed with
    | none => acc
    | some entry => addCredit acc entry seed.gift) []

inductive Credited where
  | one (entry : Nock.Noun) (total : Nat)
  | count (qualifying : Nat)
deriving Repr, DecidableEq

def Config.qualifies (config : Config) (credit : Nock.Noun × Nat) : Bool :=
  decide (config.minimumNicks ≤ credit.2) && (parseRecipient config.fieldPrime credit.1).isSome

/-- `+credit-entries`. -/
def creditEntries (config : Config) (bound : Bool) (seeds : List Seed) : Credited :=
  match (totals bound seeds).filter config.qualifies with
  | [credit] => .one credit.1 credit.2
  | qualifying => .count qualifying.length

/-- `calculate:bridge-fee`: the fee per started nock. -/
def fee (config : Config) (total : Nat) : Nat :=
  config.nicksFeePerNock * (total / 65536 + if total % 65536 = 0 then 0 else 1)

inductive Outcome where
  | mint (recipient amount fee : Nat)
  /-- No deposit is recorded; the nocks stay in the bridge wallet. -/
  | skip
  /-- Several entries qualify: nothing is minted and the bridge stops after this block. -/
  | hung (qualifying : Nat)
  /-- `sub` underflows; the bridge's cause handler turns the crash into a stop. -/
  | crash
deriving Repr, DecidableEq

/-- The output the extraction selects: the first that meets the minimum, carries a merged
    `%bridge` entry, and is named for the bridge lock root. -/
def bridgeOutput? (config : Config) (outputs : List Output) : Option Output :=
  outputs.find? fun output =>
    decide (config.minimumNicks ≤ output.note.assets) &&
      (WalletPin.entry? output.note.noteData WalletPin.bridgeKey).isSome &&
      output.note.name.lockRoot == config.bridgeFirstName

/-- `+extract-deposit-intent`, with the recorded deposit or the reason for recording none. -/
def extract (config : Config) (height : Nat) (outputs : List Output) : Outcome :=
  match bridgeOutput? config outputs with
  | none => .skip
  | some output =>
      let credited :=
        if height < config.creditHeight then
          Credited.one
            ((WalletPin.entry? output.note.noteData WalletPin.bridgeKey).getD (.atom 0))
            output.note.assets
        else
          creditEntries config (decide (config.bindingHeight ≤ height)) output.seeds
      match credited with
      | .count 0 => .skip
      | .count qualifying => .hung qualifying
      | .one entry total =>
          match parseRecipient config.fieldPrime entry with
          | none => .skip
          | some recipient =>
              if total < fee config total then .crash
              else if total - fee config total = 0 then .skip
              else .mint recipient (total - fee config total) (fee config total)

end BridgeCredit
end NockchainTx

namespace NockchainTx
namespace BridgeCredit

open V1

/-! ## Crediting -/

/-- The total credited to `entry`: the gifts of the seeds `creditTo` assigns to it. -/
def creditOf (bound : Bool) (seeds : List Seed) (entry : Nock.Noun) : Nat :=
  ((seeds.filter fun seed => creditTo bound seeds seed == some entry).map (·.gift)).sum

/-- **Where credit comes from.**  A seed is credited to `entry` only if it carries `entry`, or,
    when parent hashes are bound, it carries no entry and a seed with the same parent hash carries
    `entry`. -/
theorem creditTo_source {bound : Bool} {seeds : List Seed} {seed : Seed} {entry : Nock.Noun}
    (h : creditTo bound seeds seed = some entry) :
    entry? seed = some entry ∨
      (bound = true ∧ entry? seed = none ∧
        ∃ other ∈ seeds, other.parentHash = seed.parentHash ∧ entry? other = some entry) := by
  unfold creditTo at h
  cases hentry : entry? seed with
  | some tagged =>
      rw [hentry] at h
      exact Or.inl h
  | none =>
      rw [hentry] at h
      right
      cases bound with
      | false => simp at h
      | true =>
          simp only [if_true] at h
          refine ⟨rfl, rfl, ?_⟩
          split at h
          · rename_i single hsingle
            simp only [Option.some.injEq] at h
            subst h
            have hmem : single ∈ spendEntries seeds seed.parentHash := by
              rw [hsingle]; exact List.mem_singleton_self _
            unfold spendEntries at hmem
            rw [List.mem_dedup, List.mem_filterMap] at hmem
            obtain ⟨other, hother, hotherEntry⟩ := hmem
            rw [List.mem_filter] at hother
            exact ⟨other, hother.1, by simpa using hother.2, hotherEntry⟩
          · cases h

/-- A seed with no entry whose parent hash no tagged seed shares credits nobody: a plain payment to
    the bridge address cannot be claimed by a deposit from another spend. -/
theorem creditTo_untagged_alone {bound : Bool} {seeds : List Seed} {seed : Seed}
    (hnone : entry? seed = none)
    (halone : ∀ other ∈ seeds, other.parentHash = seed.parentHash → entry? other = none) :
    creditTo bound seeds seed = none := by
  cases hcredit : creditTo bound seeds seed with
  | none => rfl
  | some entry =>
      rcases creditTo_source hcredit with htagged | ⟨-, -, other, hother, hparent, hotherEntry⟩
      · rw [hnone] at htagged; cases htagged
      · rw [halone other hother hparent] at hotherEntry; cases hotherEntry

/-- Seeds from spends with disjoint parent hashes do not see each other's entries. -/
theorem spendEntries_append_left {first second : List Seed} {parent : Digest}
    (hdisjoint : ∀ other ∈ second, other.parentHash ≠ parent) :
    spendEntries (first ++ second) parent = spendEntries first parent := by
  unfold spendEntries
  congr 1
  rw [List.filter_append]
  have hempty : (second.filter fun seed => seed.parentHash == parent) = [] := by
    rw [List.filter_eq_nil_iff]
    intro other hother
    simpa using hdisjoint other hother
  rw [hempty, List.append_nil]

theorem spendEntries_append_right {first second : List Seed} {parent : Digest}
    (hdisjoint : ∀ other ∈ first, other.parentHash ≠ parent) :
    spendEntries (first ++ second) parent = spendEntries second parent := by
  unfold spendEntries
  congr 1
  rw [List.filter_append]
  have hempty : (first.filter fun seed => seed.parentHash == parent) = [] := by
    rw [List.filter_eq_nil_iff]
    intro other hother
    simpa using hdisjoint other hother
  rw [hempty, List.nil_append]

/-- Two groups of seeds share no parent hash, as seeds of different spends do once parent hashes
    are bound (`accepted_credit_from_own_spend`). -/
def ParentDisjoint (first second : List Seed) : Prop :=
  ∀ seed ∈ first, ∀ other ∈ second, seed.parentHash ≠ other.parentHash

theorem creditTo_append_left {bound : Bool} {first second : List Seed} {seed : Seed}
    (hdisjoint : ParentDisjoint first second) (hseed : seed ∈ first) :
    creditTo bound (first ++ second) seed = creditTo bound first seed := by
  unfold creditTo
  rw [spendEntries_append_left fun other hother heq => hdisjoint seed hseed other hother heq.symm]

theorem creditTo_append_right {bound : Bool} {first second : List Seed} {seed : Seed}
    (hdisjoint : ParentDisjoint first second) (hseed : seed ∈ second) :
    creditTo bound (first ++ second) seed = creditTo bound second seed := by
  unfold creditTo
  rw [spendEntries_append_right fun other hother heq => hdisjoint other hother seed hseed heq]

theorem filter_map_sum_congr {seeds : List Seed} {p q : Seed → Bool}
    (h : ∀ seed ∈ seeds, p seed = q seed) :
    ((seeds.filter p).map (·.gift)).sum = ((seeds.filter q).map (·.gift)).sum := by
  rw [List.filter_congr h]

/-- **Credit is additive across spends.**  When two groups of seeds share no parent hash, each
    entry's credit in the merged output is the sum of its credits in the two groups: nothing one
    spend contributes changes what another spend's seeds are credited to. -/
theorem creditOf_append {bound : Bool} {first second : List Seed}
    (hdisjoint : ParentDisjoint first second) (entry : Nock.Noun) :
    creditOf bound (first ++ second) entry =
      creditOf bound first entry + creditOf bound second entry := by
  unfold creditOf
  rw [List.filter_append, List.map_append, List.sum_append]
  congr 1
  · apply filter_map_sum_congr
    intro seed hseed
    rw [creditTo_append_left hdisjoint hseed]
  · apply filter_map_sum_congr
    intro seed hseed
    rw [creditTo_append_right hdisjoint hseed]

/-- A group whose every seed carries `entry` is credited in full to `entry` and to nothing else. -/
theorem creditOf_all_tagged {bound : Bool} {seeds : List Seed} {entry : Nock.Noun}
    (htagged : ∀ seed ∈ seeds, entry? seed = some entry) (other : Nock.Noun) :
    creditOf bound seeds other = if other = entry then (seeds.map (·.gift)).sum else 0 := by
  have hcredit : ∀ seed ∈ seeds, creditTo bound seeds seed = some entry := by
    intro seed hseed
    unfold creditTo
    rw [htagged seed hseed]
  unfold creditOf
  by_cases hother : other = entry
  · subst hother
    rw [if_pos rfl, List.filter_eq_self.2]
    intro seed hseed
    simp [hcredit seed hseed]
  · rw [if_neg hother, List.filter_eq_nil_iff.2]
    · rfl
    · intro seed hseed
      simp [hcredit seed hseed, Ne.symm hother]

/-! ## The `totals` fold computes each entry's credit -/

/-- Credit over a processed prefix `pre` of the seeds. -/
def partialCredit (bound : Bool) (seeds pre : List Seed) (entry : Nock.Noun) : Nat :=
  ((pre.filter fun seed => creditTo bound seeds seed == some entry).map (·.gift)).sum

theorem partialCredit_nil (bound : Bool) (seeds : List Seed) (entry : Nock.Noun) :
    partialCredit bound seeds [] entry = 0 := rfl

theorem partialCredit_snoc (bound : Bool) (seeds pre : List Seed) (seed : Seed)
    (entry : Nock.Noun) :
    partialCredit bound seeds (pre ++ [seed]) entry =
      partialCredit bound seeds pre entry +
        if creditTo bound seeds seed = some entry then seed.gift else 0 := by
  unfold partialCredit
  rw [List.filter_append, List.map_append, List.sum_append]
  by_cases h : creditTo bound seeds seed = some entry <;> simp [h]

/-- The fold invariant: entries are listed once, exactly the entries some processed seed is
    credited to, each with its credit over the processed seeds. -/
structure TotalsInv (bound : Bool) (seeds pre : List Seed) (acc : List (Nock.Noun × Nat)) :
    Prop where
  nodup : (acc.map (·.1)).Nodup
  keys : ∀ entry, entry ∈ acc.map (·.1) ↔ ∃ seed ∈ pre, creditTo bound seeds seed = some entry
  values : ∀ credit ∈ acc, credit.2 = partialCredit bound seeds pre credit.1

theorem partialCredit_eq_zero {bound : Bool} {seeds pre : List Seed} {entry : Nock.Noun}
    (hnone : ¬ ∃ seed ∈ pre, creditTo bound seeds seed = some entry) :
    partialCredit bound seeds pre entry = 0 := by
  unfold partialCredit
  rw [List.filter_eq_nil_iff.2]
  · rfl
  · intro seed hseed hcredit
    exact hnone ⟨seed, hseed, by simpa using hcredit⟩

def totalsStep (bound : Bool) (seeds : List Seed) (acc : List (Nock.Noun × Nat)) (seed : Seed) :
    List (Nock.Noun × Nat) :=
  match creditTo bound seeds seed with
  | none => acc
  | some entry => addCredit acc entry seed.gift

theorem totals_eq_foldl (bound : Bool) (seeds : List Seed) :
    totals bound seeds = seeds.foldl (totalsStep bound seeds) [] := rfl

theorem totalsInv_step {bound : Bool} {seeds pre : List Seed} {acc : List (Nock.Noun × Nat)}
    (seed : Seed) (hinv : TotalsInv bound seeds pre acc) :
    TotalsInv bound seeds (pre ++ [seed]) (totalsStep bound seeds acc seed) := by
  unfold totalsStep
  cases hcredit : creditTo bound seeds seed with
  | none =>
      refine ⟨hinv.nodup, fun entry => ?_, fun credit hcred => ?_⟩
      · rw [hinv.keys entry]
        constructor
        · rintro ⟨other, hother, h⟩
          exact ⟨other, List.mem_append_left _ hother, h⟩
        · rintro ⟨other, hother, h⟩
          rcases List.mem_append.1 hother with hpre | hlast
          · exact ⟨other, hpre, h⟩
          · rw [List.mem_singleton] at hlast
            subst hlast
            rw [hcredit] at h
            cases h
      · rw [hinv.values credit hcred, partialCredit_snoc, hcredit]
        simp
  | some chosen =>
      dsimp only
      unfold addCredit
      by_cases hpresent : acc.any (·.1 == chosen) = true
      · rw [if_pos hpresent]
        have hkeys : (acc.map fun credit =>
              (credit.1, if credit.1 == chosen then credit.2 + seed.gift else credit.2)).map
              (·.1) = acc.map (·.1) := by
          simp [List.map_map, Function.comp_def]
        refine ⟨hkeys ▸ hinv.nodup, fun entry => ?_, fun credit hcred => ?_⟩
        · rw [hkeys, hinv.keys entry]
          constructor
          · rintro ⟨other, hother, h⟩
            exact ⟨other, List.mem_append_left _ hother, h⟩
          · rintro ⟨other, hother, h⟩
            rcases List.mem_append.1 hother with hpre | hlast
            · exact ⟨other, hpre, h⟩
            · rw [List.mem_singleton] at hlast
              subst hlast
              rw [hcredit] at h
              cases h
              obtain ⟨old, hold, holdKey⟩ := List.any_eq_true.1 hpresent
              have hmem : chosen ∈ acc.map (·.1) :=
                List.mem_map.2 ⟨old, hold, by simpa using holdKey⟩
              exact (hinv.keys chosen).1 hmem
        · obtain ⟨old, hold, rfl⟩ := List.mem_map.1 hcred
          rw [partialCredit_snoc, hcredit, ← hinv.values old hold]
          by_cases hkey : old.1 = chosen
          · simp [hkey]
          · simp [hkey, Ne.symm hkey]
      · rw [if_neg hpresent]
        have hfresh : chosen ∉ acc.map (·.1) := by
          intro hmem
          obtain ⟨old, hold, hkey⟩ := List.mem_map.1 hmem
          exact hpresent (List.any_eq_true.2 ⟨old, hold, by simp [hkey]⟩)
        refine ⟨?_, fun entry => ?_, fun credit hcred => ?_⟩
        · rw [List.map_cons, List.nodup_cons]
          exact ⟨hfresh, hinv.nodup⟩
        · simp only [List.map_cons, List.mem_cons]
          rw [hinv.keys entry]
          constructor
          · rintro (rfl | ⟨other, hother, h⟩)
            · exact ⟨seed, List.mem_append_right _ (List.mem_singleton_self _), hcredit⟩
            · exact ⟨other, List.mem_append_left _ hother, h⟩
          · rintro ⟨other, hother, h⟩
            rcases List.mem_append.1 hother with hpre | hlast
            · exact Or.inr ⟨other, hpre, h⟩
            · rw [List.mem_singleton] at hlast
              subst hlast
              rw [hcredit] at h
              exact Or.inl (Option.some.inj h).symm
        · rcases List.mem_cons.1 hcred with rfl | hold
          · rw [partialCredit_snoc, hcredit]
            have hzero : partialCredit bound seeds pre chosen = 0 :=
              partialCredit_eq_zero fun hexists => hfresh ((hinv.keys chosen).2 hexists)
            simp [hzero]
          · have hne : credit.1 ≠ chosen := by
              intro heq
              exact hfresh (heq ▸ List.mem_map.2 ⟨credit, hold, rfl⟩)
            rw [partialCredit_snoc, hcredit, ← hinv.values credit hold]
            simp [Ne.symm hne]

theorem totalsInv_foldl {bound : Bool} {seeds : List Seed} :
    ∀ (rest pre : List Seed) (acc : List (Nock.Noun × Nat)),
      TotalsInv bound seeds pre acc →
        TotalsInv bound seeds (pre ++ rest) (rest.foldl (totalsStep bound seeds) acc)
  | [], pre, acc, hinv => by simpa using hinv
  | seed :: rest, pre, acc, hinv => by
      have := totalsInv_foldl rest (pre ++ [seed]) _ (totalsInv_step seed hinv)
      simpa [List.append_assoc] using this

/-- **The Hoon fold is exact.**  `totals` lists each credited entry once, lists no other entry,
    and pairs each with `creditOf`. -/
theorem totals_spec (bound : Bool) (seeds : List Seed) :
    ((totals bound seeds).map (·.1)).Nodup ∧
      (∀ entry, entry ∈ (totals bound seeds).map (·.1) ↔
        ∃ seed ∈ seeds, creditTo bound seeds seed = some entry) ∧
      ∀ credit ∈ totals bound seeds, credit.2 = creditOf bound seeds credit.1 := by
  have hinv := totalsInv_foldl (bound := bound) (seeds := seeds) seeds [] []
    ⟨List.nodup_nil, by simp, by simp⟩
  rw [List.nil_append, ← totals_eq_foldl] at hinv
  exact ⟨hinv.nodup, hinv.keys, hinv.values⟩

/-! ## The decision -/

theorem list_eq_singleton {α : Type} {l : List α} {x : α} (hnodup : l.Nodup)
    (hall : ∀ y ∈ l, y = x) (hmem : x ∈ l) : l = [x] := by
  cases l with
  | nil => cases hmem
  | cons a rest =>
      have ha : a = x := hall a (List.mem_cons_self ..)
      subst ha
      cases rest with
      | nil => rfl
      | cons b rest =>
          have hb : b = a := hall b (by simp)
          subst hb
          simp at hnodup

theorem totals_nodup (bound : Bool) (seeds : List Seed) : (totals bound seeds).Nodup :=
  List.Nodup.of_map _ (totals_spec bound seeds).1

theorem mem_totals_of_credited {bound : Bool} {seeds : List Seed} {entry : Nock.Noun}
    (hcredited : ∃ seed ∈ seeds, creditTo bound seeds seed = some entry) :
    (entry, creditOf bound seeds entry) ∈ totals bound seeds := by
  obtain ⟨-, hkeys, hvalues⟩ := totals_spec bound seeds
  obtain ⟨credit, hcredit, hkey⟩ := List.mem_map.1 ((hkeys entry).2 hcredited)
  have hvalue := hvalues credit hcredit
  rw [hkey] at hvalue
  have : credit = (entry, creditOf bound seeds entry) := by
    ext
    · exact hkey
    · exact hvalue
  exact this ▸ hcredit

/-- **One qualifying entry mints.**  If `entry` is credited, qualifies, and no other credited
    entry qualifies, `+credit-entries` produces `entry` with its full credit. -/
theorem creditEntries_of_unique (config : Config) (bound : Bool) (seeds : List Seed)
    (entry : Nock.Noun)
    (hcredited : ∃ seed ∈ seeds, creditTo bound seeds seed = some entry)
    (hqualifies : config.qualifies (entry, creditOf bound seeds entry) = true)
    (hothers : ∀ other, other ≠ entry →
      (∃ seed ∈ seeds, creditTo bound seeds seed = some other) →
        config.qualifies (other, creditOf bound seeds other) = false) :
    creditEntries config bound seeds = .one entry (creditOf bound seeds entry) := by
  obtain ⟨-, hkeys, hvalues⟩ := totals_spec bound seeds
  have hsingle : (totals bound seeds).filter config.qualifies =
      [(entry, creditOf bound seeds entry)] := by
    apply list_eq_singleton ((totals_nodup bound seeds).filter _)
    · intro credit hcredit
      rw [List.mem_filter] at hcredit
      obtain ⟨hmem, hqual⟩ := hcredit
      have hvalue := hvalues credit hmem
      have hkeyed := (hkeys credit.1).1 (List.mem_map.2 ⟨credit, hmem, rfl⟩)
      by_cases hkey : credit.1 = entry
      · ext
        · exact hkey
        · rw [hvalue, hkey]
      · exfalso
        have hfalse := hothers credit.1 hkey hkeyed
        rw [show credit = (credit.1, creditOf bound seeds credit.1) from by
          ext
          · rfl
          · exact hvalue] at hqual
        rw [hfalse] at hqual
        cases hqual
    · exact List.mem_filter.2 ⟨mem_totals_of_credited hcredited, hqualifies⟩
  unfold creditEntries
  rw [hsingle]

/-- **Two qualifying entries stop the bridge.**  If two different credited entries both qualify,
    `+credit-entries` produces a count of at least two. -/
theorem creditEntries_of_two (config : Config) (bound : Bool) (seeds : List Seed)
    {first second : Nock.Noun} (hdiffer : first ≠ second)
    (hfirst : ∃ seed ∈ seeds, creditTo bound seeds seed = some first)
    (hsecond : ∃ seed ∈ seeds, creditTo bound seeds seed = some second)
    (hfirstQualifies : config.qualifies (first, creditOf bound seeds first) = true)
    (hsecondQualifies : config.qualifies (second, creditOf bound seeds second) = true) :
    ∃ qualifying, 2 ≤ qualifying ∧ creditEntries config bound seeds = .count qualifying := by
  have hmemFirst : (first, creditOf bound seeds first) ∈
      (totals bound seeds).filter config.qualifies :=
    List.mem_filter.2 ⟨mem_totals_of_credited hfirst, hfirstQualifies⟩
  have hmemSecond : (second, creditOf bound seeds second) ∈
      (totals bound seeds).filter config.qualifies :=
    List.mem_filter.2 ⟨mem_totals_of_credited hsecond, hsecondQualifies⟩
  have hlength : 2 ≤ ((totals bound seeds).filter config.qualifies).length := by
    have hne : (first, creditOf bound seeds first) ≠ (second, creditOf bound seeds second) := by
      intro h
      exact hdiffer (congrArg Prod.fst h)
    by_contra hshort
    have hlt : ((totals bound seeds).filter config.qualifies).length < 2 := by omega
    generalize ((totals bound seeds).filter config.qualifies) = qualifying at *
    match qualifying, hlt with
    | [], _ => cases hmemFirst
    | [only], _ =>
        rw [List.mem_singleton] at hmemFirst hmemSecond
        exact hne (hmemFirst.trans hmemSecond.symm)
  unfold creditEntries
  split
  · rename_i credit hsingle
    rw [hsingle] at hlength
    simp at hlength
  · exact ⟨_, hlength, rfl⟩

/-- `+credit-entries` either finds exactly one qualifying entry or reports how many qualify. -/
theorem creditEntries_cases (config : Config) (bound : Bool) (seeds : List Seed) :
    (∃ credit, (totals bound seeds).filter config.qualifies = [credit] ∧
        creditEntries config bound seeds = .one credit.1 credit.2) ∨
      ((∀ credit, (totals bound seeds).filter config.qualifies ≠ [credit]) ∧
        creditEntries config bound seeds =
          .count ((totals bound seeds).filter config.qualifies).length) := by
  unfold creditEntries
  split
  · rename_i credit hsingle
    exact Or.inl ⟨credit, hsingle, rfl⟩
  · rename_i hnot
    exact Or.inr ⟨fun credit h => hnot credit h, rfl⟩

/-! ## An honest deposit mints to its recipient or stops the bridge -/

/-- Seeds credited to `entry` add at least their gifts to its credit. -/
theorem creditOf_ge {bound : Bool} {seeds deposit : List Seed} {entry : Nock.Noun}
    (hsub : deposit.Sublist seeds)
    (hcredited : ∀ seed ∈ deposit, creditTo bound seeds seed = some entry) :
    (deposit.map (·.gift)).sum ≤ creditOf bound seeds entry := by
  unfold creditOf
  have hfilter : (deposit.filter fun seed => creditTo bound seeds seed == some entry) = deposit :=
    List.filter_eq_self.2 fun seed hseed => by simp [hcredited seed hseed]
  have hmapped := (hsub.filter fun seed => creditTo bound seeds seed == some entry).map (·.gift)
  rw [hfilter] at hmapped
  exact hmapped.sum_le_sum fun _ _ => Nat.zero_le _

/-- A seed carrying `entry` is credited to it. -/
theorem creditTo_of_tagged {bound : Bool} {seeds : List Seed} {seed : Seed} {entry : Nock.Noun}
    (h : entry? seed = some entry) : creditTo bound seeds seed = some entry := by
  unfold creditTo
  rw [h]

/-- **A depositor's untagged seeds count once parent hashes are bound.**  If every seed sharing
    `seed`'s parent hash carries `entry` or nothing, and one of them carries `entry`, then `seed`
    is credited to `entry`. -/
theorem creditTo_of_spend {seeds : List Seed} {seed : Seed} {entry : Nock.Noun}
    (hsame : ∀ other ∈ seeds, other.parentHash = seed.parentHash →
      entry? other = none ∨ entry? other = some entry)
    (htagged : ∃ other ∈ seeds, other.parentHash = seed.parentHash ∧ entry? other = some entry)
    (hentry : entry? seed = none ∨ entry? seed = some entry) :
    creditTo true seeds seed = some entry := by
  rcases hentry with hnone | hsome
  · have hentries : spendEntries seeds seed.parentHash = [entry] := by
      unfold spendEntries
      apply list_eq_singleton (List.nodup_dedup _)
      · intro found hfound
        rw [List.mem_dedup, List.mem_filterMap] at hfound
        obtain ⟨other, hother, hfound⟩ := hfound
        rw [List.mem_filter] at hother
        rcases hsame other hother.1 (by simpa using hother.2) with h | h
        · rw [h] at hfound
          cases hfound
        · rw [h] at hfound
          exact (Option.some.inj hfound).symm
      · rw [List.mem_dedup, List.mem_filterMap]
        obtain ⟨other, hother, hparent, hotherEntry⟩ := htagged
        exact ⟨other, List.mem_filter.2 ⟨hother, by simpa using hparent⟩, hotherEntry⟩
    unfold creditTo
    rw [hnone]
    simp [hentries]
  · exact creditTo_of_tagged hsome

/-- The fee constants leave every qualifying deposit something to mint: the minimum is at least
    one nock and the fee is under half a nock per nock.  The release defaults are a 100,000-nock
    minimum and 195 nicks per nock. -/
def Config.FeeSane (config : Config) : Prop :=
  65536 ≤ config.minimumNicks ∧ 2 * config.nicksFeePerNock < 65536

theorem fee_lt {config : Config} (hsane : config.FeeSane) {total : Nat}
    (htotal : config.minimumNicks ≤ total) : fee config total < total := by
  obtain ⟨hmin, hrate⟩ := hsane
  have hq : 1 ≤ total / 65536 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  have hround : (total / 65536 + if total % 65536 = 0 then 0 else 1) ≤ 2 * (total / 65536) := by
    split <;> omega
  unfold fee
  calc config.nicksFeePerNock * (total / 65536 + if total % 65536 = 0 then 0 else 1)
      ≤ config.nicksFeePerNock * (2 * (total / 65536)) := Nat.mul_le_mul_left _ hround
    _ = (2 * config.nicksFeePerNock) * (total / 65536) := by
      rw [← Nat.mul_assoc, Nat.mul_comm config.nicksFeePerNock 2]
    _ < 65536 * (total / 65536) := Nat.mul_lt_mul_of_pos_right hrate (by omega)
    _ ≤ total := Nat.mul_div_le total 65536

/-- **An honest deposit is minted to its recipient or stops the bridge.**  Suppose the extraction
    selects an output containing `deposit`, every deposit seed is credited to `entry`, `entry` names
    `recipient`, and the deposit alone meets the minimum.  From the credit height the block then
    either mints to `recipient` at least the deposit less the fee, or reports several qualifying
    entries, which stops the bridge.  Whatever other seeds the transaction adds to the output, it
    never mints to another recipient, never leaves the deposit silently in the bridge wallet, and
    never crashes. -/
theorem extract_honest_deposit (config : Config) (hsane : config.FeeSane) (height : Nat)
    (hheight : config.creditHeight ≤ height) (outputs : List Output) (output : Output)
    (hselect : bridgeOutput? config outputs = some output)
    (deposit : List Seed) (hsub : deposit.Sublist output.seeds) (entry : Nock.Noun)
    (hcredited : ∀ seed ∈ deposit,
      creditTo (decide (config.bindingHeight ≤ height)) output.seeds seed = some entry)
    (recipient : Nat) (hrecipient : parseRecipient config.fieldPrime entry = some recipient)
    (hmin : config.minimumNicks ≤ (deposit.map (·.gift)).sum) :
    (∃ total, (deposit.map (·.gift)).sum ≤ total ∧ 0 < total - fee config total ∧
        extract config height outputs =
          .mint recipient (total - fee config total) (fee config total)) ∨
      ∃ qualifying, 2 ≤ qualifying ∧ extract config height outputs = .hung qualifying := by
  have hge := creditOf_ge hsub hcredited
  have hnonempty : deposit ≠ [] := by
    rintro rfl
    have := hsane.1
    simp at hmin
    omega
  obtain ⟨first, hfirst⟩ := List.exists_mem_of_ne_nil deposit hnonempty
  have hcreditedSome : ∃ seed ∈ output.seeds,
      creditTo (decide (config.bindingHeight ≤ height)) output.seeds seed = some entry :=
    ⟨first, hsub.subset hfirst, hcredited first hfirst⟩
  have hqualifies : config.qualifies
      (entry, creditOf (decide (config.bindingHeight ≤ height)) output.seeds entry) = true := by
    simp only [Config.qualifies, hrecipient, Option.isSome_some, Bool.and_true, decide_eq_true_eq]
    exact le_trans hmin hge
  have hmem := List.mem_filter.2 ⟨mem_totals_of_credited hcreditedSome, hqualifies⟩
  unfold extract
  rw [hselect]
  simp only [if_neg (Nat.not_lt.2 hheight)]
  rcases creditEntries_cases config (decide (config.bindingHeight ≤ height)) output.seeds with
    ⟨credit, hsingle, hone⟩ | ⟨hnot, hcount⟩
  · rw [hsingle, List.mem_singleton] at hmem
    subst hmem
    rw [hone]
    dsimp only
    rw [hrecipient]
    dsimp only
    have hlt := fee_lt hsane (le_trans hmin hge)
    rw [if_neg (Nat.not_lt.2 hlt.le), if_neg (Nat.sub_ne_zero_of_lt hlt)]
    exact Or.inl ⟨_, hge, Nat.sub_pos_of_lt hlt, rfl⟩
  · have hpos : 0 < ((totals (decide (config.bindingHeight ≤ height)) output.seeds).filter
        config.qualifies).length := List.length_pos_of_mem hmem
    have hone : ((totals (decide (config.bindingHeight ≤ height)) output.seeds).filter
        config.qualifies).length ≠ 1 := by
      intro hlen
      obtain ⟨credit, hcredit⟩ := List.length_eq_one_iff.1 hlen
      exact hnot credit hcredit
    obtain ⟨extra, hextra⟩ : ∃ extra, ((totals (decide (config.bindingHeight ≤ height))
        output.seeds).filter config.qualifies).length = extra + 2 :=
      ⟨_, (Nat.sub_add_cancel (by omega : 2 ≤ _)).symm⟩
    rw [hcount, hextra]
    exact Or.inr ⟨extra + 2, by omega, rfl⟩

/-! ## From an accepted transaction -/

/-- `key` is present in `data`. -/
def HasKey (data : NoteData) (key : NoteDataKey) : Prop := ∃ entry ∈ data, entry.key = key

theorem entry?_isSome_iff (data : NoteData) (key : NoteDataKey) :
    (WalletPin.entry? data key).isSome = true ↔ HasKey data key := by
  unfold WalletPin.entry? HasKey
  rw [Option.isSome_map, List.find?_isSome]
  simp

theorem hasKey_put_of_hasKey {data : NoteData} {key : NoteDataKey} (added : NoteDataEntry)
    (h : HasKey data key) : HasKey (data.put added) key := by
  obtain ⟨found, hfound, hkey⟩ := h
  by_cases hadded : added.key = key
  · exact ⟨added, List.mem_cons_self .., hadded⟩
  · refine ⟨found, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨hfound, ?_⟩), hkey⟩
    simpa [hkey] using Ne.symm hadded

theorem hasKey_merge_left {key : NoteDataKey} :
    ∀ {left : NoteData} (right : NoteData), HasKey left key → HasKey (left.merge right) key
  | _, [], h => h
  | _, added :: rest, h => hasKey_merge_left (left := _) rest (hasKey_put_of_hasKey added h)

theorem hasKey_merge_right {key : NoteDataKey} :
    ∀ (left : NoteData) {right : NoteData}, HasKey right key → HasKey (left.merge right) key
  | _, [], h => by obtain ⟨_, hmem, _⟩ := h; cases hmem
  | left, added :: rest, h => by
      change HasKey ((left.put added).merge rest) key
      by_cases hadded : added.key = key
      · exact hasKey_merge_left rest ⟨added, List.mem_cons_self .., hadded⟩
      · obtain ⟨found, hfound, hkey⟩ := h
        rcases List.mem_cons.1 hfound with rfl | hrest
        · exact absurd hkey hadded
        · exact hasKey_merge_right _ ⟨found, hrest, hkey⟩

theorem hasKey_foldl_merge {key : NoteDataKey} :
    ∀ (seeds : List Seed) (data : NoteData),
      (HasKey data key ∨ ∃ seed ∈ seeds, HasKey seed.noteData key) →
        HasKey (seeds.foldl (fun data next => data.merge next.noteData) data) key
  | [], _, h => by
      rcases h with h | ⟨_, hmem, _⟩
      · exact h
      · cases hmem
  | seed :: rest, data, h => by
      apply hasKey_foldl_merge rest
      rcases h with h | ⟨found, hfound, hkey⟩
      · exact Or.inl (hasKey_merge_left _ h)
      · rcases List.mem_cons.1 hfound with rfl | hrest
        · exact Or.inl (hasKey_merge_right _ hkey)
        · exact Or.inr ⟨found, hrest, hkey⟩

/-- The merged note data of an output has every key some merged seed has. -/
theorem hasKey_aggregate {seeds : List Seed} {seed : Seed} {key : NoteDataKey}
    (hseed : seed ∈ seeds) (hkey : HasKey seed.noteData key) :
    HasKey (aggregateSeedNoteData seeds) key := by
  cases seeds with
  | nil => cases hseed
  | cons head rest =>
      apply hasKey_foldl_merge rest head.noteData
      rcases List.mem_cons.1 hseed with rfl | hrest
      · exact Or.inl hkey
      · exact Or.inr ⟨seed, hrest, hkey⟩

theorem Ledger.lookup_name {ledger : Ledger} {name : Name} {note : Note}
    (h : ledger.lookup name = some note) : note.name = name := by
  unfold Ledger.lookup at h
  simpa using List.find?_some h

theorem process_ok_inputs_nodup (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next) : tx.inputs.Nodup := by
  have hstructure : validateStructure params tx = .ok () := by
    unfold process at hprocess
    cases h : validateStructure params tx with
    | error reason => simp [h] at hprocess
    | ok _ => rfl
  have hbased := ((validateStructure_ok_iff params tx).1 hstructure).1
  unfold RawTx.based at hbased
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbased
  exact hbased.1.2

/-- Once parent hashes are bound, every seed of an accepted spend commits to the note it spends.
    `%0` spends are bound at every height. -/
theorem process_ok_seed_parent (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next)
    (hphase : params.parentHashPhase ≤ state.height)
    {spend : Spend} (hspend : spend ∈ tx.spends) {seed : Seed} (hseed : seed ∈ spend.seeds) :
    ∃ note, state.ledger.lookup spend.input = some note ∧
      seed.parentHash = params.noteHash note := by
  have hvalid := process_ok_validates_spend params state next tx spend hspend hprocess
  unfold validateSpend at hvalid
  cases hlookup : state.ledger.lookup spend.input with
  | none => simp [hlookup] at hvalid
  | some note =>
      refine ⟨note, rfl, ?_⟩
      simp only [hlookup] at hvalid
      split at hvalid
      · by_cases hbound : legacyParentHashesHold params note spend = true
        · unfold legacyParentHashesHold at hbound
          simpa using List.all_eq_true.1 hbound seed hseed
        · simp [hbound] at hvalid
      · by_cases hbound : parentHashesHold params state.height note spend = true
        · rw [parentHashesHold_at_or_after_phase params state.height note spend hphase] at hbound
          simpa using List.all_eq_true.1 hbound seed hseed
        · simp [hbound] at hvalid
      · cases hvalid

/-! ## Transaction-scoped hash assumptions

Only notes looked up for this transaction and lock roots present in its seeds matter. Collisions
elsewhere do not invalidate these premises. These definitions concern the parameter functions;
concrete TIP5 correspondence remains a separate boundary.
-/

def spentNotes (state : State) (tx : RawTx) : List Note :=
  tx.spends.filterMap fun spend => state.ledger.lookup spend.input

def NoteHashCollisionFree (params : Parameters) (state : State) (tx : RawTx) : Prop :=
  ∀ first ∈ spentNotes state tx, ∀ second ∈ spentNotes state tx,
    params.noteHash first = params.noteHash second → first = second

/-- Two distinct notes actually looked up for this transaction with the same hash. -/
def NoteHashCollision (params : Parameters) (state : State) (tx : RawTx) : Prop :=
  ∃ first ∈ spentNotes state tx, ∃ second ∈ spentNotes state tx,
    params.noteHash first = params.noteHash second ∧ first ≠ second

theorem noteHashCollision_iff_not_collisionFree (params : Parameters) (state : State)
    (tx : RawTx) : NoteHashCollision params state tx ↔ ¬ NoteHashCollisionFree params state tx := by
  classical
  simp only [NoteHashCollision, NoteHashCollisionFree, not_forall, exists_prop]

/-- No participating root other than the bridge root hashes to the bridge's first name. -/
def RootNameCollisionFree (params : Parameters) (tx : RawTx) (bridgeRoot : Digest) : Prop :=
  ∀ root ∈ tx.allSeeds.map (·.lockRoot),
    params.nameFirstHash root = params.nameFirstHash bridgeRoot → root = bridgeRoot

/-- A participating root distinct from the bridge root hashes to the same first name. -/
def RootNameCollision (params : Parameters) (tx : RawTx) (bridgeRoot : Digest) : Prop :=
  ∃ root ∈ tx.allSeeds.map (·.lockRoot),
    params.nameFirstHash root = params.nameFirstHash bridgeRoot ∧ root ≠ bridgeRoot

theorem rootNameCollision_iff_not_collisionFree (params : Parameters) (tx : RawTx)
    (bridgeRoot : Digest) :
    RootNameCollision params tx bridgeRoot ↔ ¬ RootNameCollisionFree params tx bridgeRoot := by
  classical
  simp only [RootNameCollision, RootNameCollisionFree, not_forall, exists_prop]

/-- **Seeds of different spends have different parent hashes.**  Once parent hashes are bound, two
    seeds of an accepted transaction with the same parent hash belong to the same spend, unless
    `noteHash` collides among its looked-up input notes. -/
theorem process_ok_same_parent (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next)
    (hphase : params.parentHashPhase ≤ state.height)
    (hnoteHash : NoteHashCollisionFree params state tx)
    {first second : Spend} (hfirst : first ∈ tx.spends) (hsecond : second ∈ tx.spends)
    {seed other : Seed} (hseed : seed ∈ first.seeds) (hother : other ∈ second.seeds)
    (hparent : seed.parentHash = other.parentHash) : first = second := by
  obtain ⟨note, hlookup, hnote⟩ :=
    process_ok_seed_parent params state next tx hprocess hphase hfirst hseed
  obtain ⟨otherNote, hotherLookup, hotherNote⟩ :=
    process_ok_seed_parent params state next tx hprocess hphase hsecond hother
  have hsame : note = otherNote := hnoteHash note
    (List.mem_filterMap.mpr ⟨first, hfirst, hlookup⟩) otherNote
    (List.mem_filterMap.mpr ⟨second, hsecond, hotherLookup⟩)
    (hnote.symm.trans (hparent.trans hotherNote))
  have hinputs : first.input = second.input := by
    rw [← Ledger.lookup_name hlookup, ← Ledger.lookup_name hotherLookup, hsame]
  exact List.inj_on_of_nodup_map (process_ok_inputs_nodup params state next tx hprocess)
    hfirst hsecond hinputs

/-- Without a collision assumption, equal parents imply the same spend or an actual collision
    between two notes looked up by this transaction. -/
theorem process_ok_same_parent_or_collision (params : Parameters) (state next : State)
    (tx : RawTx) (hprocess : process params state tx = .ok next)
    (hphase : params.parentHashPhase ≤ state.height)
    {first second : Spend} (hfirst : first ∈ tx.spends) (hsecond : second ∈ tx.spends)
    {seed other : Seed} (hseed : seed ∈ first.seeds) (hother : other ∈ second.seeds)
    (hparent : seed.parentHash = other.parentHash) :
    first = second ∨ NoteHashCollision params state tx := by
  classical
  by_cases hfree : NoteHashCollisionFree params state tx
  · exact Or.inl (process_ok_same_parent params state next tx hprocess hphase hfree
      hfirst hsecond hseed hother hparent)
  · exact Or.inr ((noteHashCollision_iff_not_collisionFree params state tx).mpr hfree)

/-- The seeds a group of spends pays to `root`. -/
def paidTo (spends : List Spend) (root : Digest) : List Seed :=
  (spends.flatMap (·.seeds)).filter (·.lockRoot == root)

/-- **An honest deposit in an accepted transaction mints to its recipient or stops the bridge.**
    `deposits` are the depositor's spends, in transaction order; together they pay the bridge lock
    root at least the minimum.  Each of their seeds there carries `entry`, or carries nothing and
    has a seed of the same spend there that carries `entry`, and `entry` names `recipient`.  Either
    every such seed carries `entry`, as every wallet builds deposits, or parent hashes are bound on
    L1 and in the bridge and `noteHash` does not collide.  Then, from the credit height, the bridge
    either mints to `recipient` at least the deposit less the fee, or stops.  This holds whatever
    spends the transaction's assembler adds, including seeds paying the bridge lock root with other
    `%bridge` entries.

    `hname` excludes first-name collisions with the bridge root only among this transaction's
    seed roots. The note-hash premise, needed only for untagged credit, covers its input notes. -/
theorem process_ok_honest_deposit (params : Parameters) (state next : State) (tx : RawTx)
    (hprocess : process params state tx = .ok next)
    (config : Config) (hsane : config.FeeSane) (hheight : config.creditHeight ≤ state.height)
    (bridgeRoot : Digest) (hfirstName : config.bridgeFirstName = params.nameFirstHash bridgeRoot)
    (hname : RootNameCollisionFree params tx bridgeRoot)
    (deposits : List Spend) (hdeposits : deposits.Sublist tx.spends)
    (entry : Nock.Noun) (recipient : Nat)
    (hrecipient : parseRecipient config.fieldPrime entry = some recipient)
    (hseeds : ∀ spend ∈ deposits, ∀ seed ∈ spend.seeds, seed.lockRoot = bridgeRoot →
      entry? seed = some entry ∨
        (entry? seed = none ∧
          ∃ other ∈ spend.seeds, other.lockRoot = bridgeRoot ∧ entry? other = some entry))
    (hmin : config.minimumNicks ≤ ((paidTo deposits bridgeRoot).map (·.gift)).sum)
    (hbinding : (∀ seed ∈ paidTo deposits bridgeRoot, entry? seed = some entry) ∨
      (config.bindingHeight ≤ state.height ∧ params.parentHashPhase ≤ state.height ∧
        NoteHashCollisionFree params state tx)) :
    let outputs := buildOutputs params state.height tx
    (∃ total, ((paidTo deposits bridgeRoot).map (·.gift)).sum ≤ total ∧
        0 < total - fee config total ∧
        extract config state.height outputs =
          .mint recipient (total - fee config total) (fee config total)) ∨
      ∃ qualifying, 2 ≤ qualifying ∧ extract config state.height outputs = .hung qualifying := by
  intro outputs
  have hmemPaid : ∀ {seed}, seed ∈ paidTo deposits bridgeRoot ↔
      ∃ spend ∈ deposits, seed ∈ spend.seeds ∧ seed.lockRoot = bridgeRoot := by
    intro seed
    simp only [paidTo, List.mem_filter, List.mem_flatMap, beq_iff_eq]
    constructor
    · rintro ⟨⟨spend, hspend, hseed⟩, hroot⟩
      exact ⟨spend, hspend, hseed, hroot⟩
    · rintro ⟨spend, hspend, hseed, hroot⟩
      exact ⟨⟨spend, hspend, hseed⟩, hroot⟩
  -- Some deposit seed carries `entry`.
  have hnonempty : paidTo deposits bridgeRoot ≠ [] := by
    intro hnil
    rw [hnil] at hmin
    have := hsane.1
    simp at hmin
    omega
  obtain ⟨tagged, taggedSpend, htaggedSpend, htaggedSeed, htaggedRoot, htaggedEntry⟩ :
      ∃ tagged, ∃ spend ∈ deposits, tagged ∈ spend.seeds ∧ tagged.lockRoot = bridgeRoot ∧
        entry? tagged = some entry := by
    obtain ⟨first, hfirst⟩ := List.exists_mem_of_ne_nil _ hnonempty
    obtain ⟨spend, hspend, hseed, hroot⟩ := hmemPaid.1 hfirst
    rcases hseeds spend hspend first hseed hroot with h | ⟨-, other, hother, hotherRoot, h⟩
    · exact ⟨first, spend, hspend, hseed, hroot, h⟩
    · exact ⟨other, spend, hspend, hother, hotherRoot, h⟩
  obtain ⟨output, houtput, hraw, htaggedIn, -, houtputName, -⟩ :=
    process_ok_seed_delivered params state next tx hprocess
      (hdeposits.subset htaggedSpend) htaggedSeed
  rw [htaggedRoot] at hraw houtputName
  have houtputSeeds : output.seeds = tx.allSeeds.filter (·.lockRoot == bridgeRoot) := by
    rw [buildOutputs_output_seeds_eq_filter params state.height tx output houtput, hraw]
  have hsub : (paidTo deposits bridgeRoot).Sublist output.seeds := by
    rw [houtputSeeds]
    exact (hdeposits.flatMap _).filter _
  have haggregate := buildOutputs_aggregates params state.height tx output houtput
  -- The extraction selects this output.
  have hpred : ∀ candidate ∈ outputs,
      (decide (config.minimumNicks ≤ candidate.note.assets) &&
        (WalletPin.entry? candidate.note.noteData WalletPin.bridgeKey).isSome &&
          candidate.note.name.lockRoot == config.bridgeFirstName) = true →
        candidate = output := by
    intro candidate hcandidate hsatisfies
    simp only [Bool.and_eq_true, beq_iff_eq] at hsatisfies
    have hcandidateName :=
      (buildOutputs_per_root_derivation params state.height tx candidate hcandidate).2.1
    have hroot : candidate.rawLockRoot = bridgeRoot :=
      hname _ ((buildOutputs_rawLockRoot_mem_iff params state.height tx _).mp
        (List.mem_map.mpr ⟨candidate, hcandidate, rfl⟩))
        (hcandidateName.symm.trans (hsatisfies.2.trans hfirstName))
    exact List.inj_on_of_nodup_map (buildOutputs_partitioned params state.height tx).2
      hcandidate houtput (hroot.trans hraw.symm)
  have hselect : bridgeOutput? config outputs = some output := by
    have hsatisfies : (decide (config.minimumNicks ≤ output.note.assets) &&
        (WalletPin.entry? output.note.noteData WalletPin.bridgeKey).isSome &&
          output.note.name.lockRoot == config.bridgeFirstName) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨?_, ?_⟩, houtputName.trans hfirstName.symm⟩
      · rw [haggregate.1]
        exact le_trans hmin ((hsub.map (·.gift)).sum_le_sum fun _ _ => Nat.zero_le _)
      · rw [entry?_isSome_iff, haggregate.2]
        apply hasKey_aggregate htaggedIn
        rw [← entry?_isSome_iff]
        change (entry? tagged).isSome = true
        rw [htaggedEntry]
        rfl
    have hsome : (bridgeOutput? config outputs).isSome = true := by
      unfold bridgeOutput?
      exact List.find?_isSome.2 ⟨output, houtput, hsatisfies⟩
    obtain ⟨found, hfound⟩ := Option.isSome_iff_exists.1 hsome
    rw [hfound]
    unfold bridgeOutput? at hfound
    have hfoundSatisfies := List.find?_some hfound
    rw [hpred found (List.mem_of_find?_eq_some hfound) hfoundSatisfies]
  -- Every deposit seed is credited to `entry`.
  have hcredited : ∀ seed ∈ paidTo deposits bridgeRoot,
      creditTo (decide (config.bindingHeight ≤ state.height)) output.seeds seed = some entry := by
    intro seed hseed
    obtain ⟨spend, hspend, hseedSpend, hseedRoot⟩ := hmemPaid.1 hseed
    rcases hseeds spend hspend seed hseedSpend hseedRoot with
      htag | ⟨huntagged, other, hother, hotherRoot, hotherEntry⟩
    · exact creditTo_of_tagged htag
    rcases hbinding with hall | ⟨hbound, hphase, hnoteHash⟩
    · rw [hall seed hseed] at huntagged
      cases huntagged
    have hspendTx := hdeposits.subset hspend
    rw [decide_eq_true hbound]
    apply creditTo_of_spend _ _ (Or.inl huntagged)
    · intro shared hshared hparent
      have hsharedAll : shared ∈ tx.allSeeds := by
        rw [houtputSeeds] at hshared
        exact (List.mem_filter.1 hshared).1
      obtain ⟨sharedSpend, hsharedSpend, hsharedSeed⟩ := List.mem_flatMap.1 hsharedAll
      have hsameSpend := process_ok_same_parent params state next tx hprocess hphase hnoteHash
        hsharedSpend hspendTx hsharedSeed hseedSpend hparent
      subst hsameSpend
      have hsharedRoot : shared.lockRoot = bridgeRoot := by
        rw [houtputSeeds] at hshared
        simpa using (List.mem_filter.1 hshared).2
      rcases hseeds sharedSpend hspend shared hsharedSeed hsharedRoot with h | ⟨h, -⟩
      · exact Or.inr h
      · exact Or.inl h
    · refine ⟨other, ?_, ?_, hotherEntry⟩
      · rw [houtputSeeds]
        exact List.mem_filter.2 ⟨RawTx.mem_allSeeds hspendTx hother, by simpa using hotherRoot⟩
      · obtain ⟨note, hlookup, hnote⟩ :=
          process_ok_seed_parent params state next tx hprocess hphase hspendTx hother
        obtain ⟨seedNote, hseedLookup, hseedNote⟩ :=
          process_ok_seed_parent params state next tx hprocess hphase hspendTx hseedSpend
        rw [hnote, hseedNote]
        rw [hlookup] at hseedLookup
        rw [Option.some.inj hseedLookup]
  exact extract_honest_deposit config hsane state.height hheight outputs output hselect
    (paidTo deposits bridgeRoot) hsub entry hcredited recipient hrecipient hmin

/-- Deposit protection without a collision-freedom premise: either the intended credit is
    recorded (or extraction stops), or two participating hash inputs collide. This is a logical
    reduction, not a computational security bound or a proof of Base execution. -/
theorem process_ok_honest_deposit_or_collision (params : Parameters) (state next : State)
    (tx : RawTx) (hprocess : process params state tx = .ok next)
    (config : Config) (hsane : config.FeeSane) (hheight : config.creditHeight ≤ state.height)
    (bridgeRoot : Digest) (hfirstName : config.bridgeFirstName = params.nameFirstHash bridgeRoot)
    (deposits : List Spend) (hdeposits : deposits.Sublist tx.spends)
    (entry : Nock.Noun) (recipient : Nat)
    (hrecipient : parseRecipient config.fieldPrime entry = some recipient)
    (hseeds : ∀ spend ∈ deposits, ∀ seed ∈ spend.seeds, seed.lockRoot = bridgeRoot →
      entry? seed = some entry ∨
        (entry? seed = none ∧
          ∃ other ∈ spend.seeds, other.lockRoot = bridgeRoot ∧ entry? other = some entry))
    (hmin : config.minimumNicks ≤ ((paidTo deposits bridgeRoot).map (·.gift)).sum)
    (hbinding : (∀ seed ∈ paidTo deposits bridgeRoot, entry? seed = some entry) ∨
      (config.bindingHeight ≤ state.height ∧ params.parentHashPhase ≤ state.height)) :
    let outputs := buildOutputs params state.height tx
    ((∃ total, ((paidTo deposits bridgeRoot).map (·.gift)).sum ≤ total ∧
        0 < total - fee config total ∧
        extract config state.height outputs =
          .mint recipient (total - fee config total) (fee config total)) ∨
      ∃ qualifying, 2 ≤ qualifying ∧ extract config state.height outputs = .hung qualifying) ∨
    RootNameCollision params tx bridgeRoot ∨ NoteHashCollision params state tx := by
  classical
  by_cases hname : RootNameCollisionFree params tx bridgeRoot
  · rcases hbinding with hall | ⟨hbound, hphase⟩
    · exact Or.inl (process_ok_honest_deposit params state next tx hprocess config hsane hheight
        bridgeRoot hfirstName hname deposits hdeposits entry recipient hrecipient hseeds hmin
        (Or.inl hall))
    · by_cases hnotes : NoteHashCollisionFree params state tx
      · exact Or.inl (process_ok_honest_deposit params state next tx hprocess config hsane hheight
          bridgeRoot hfirstName hname deposits hdeposits entry recipient hrecipient hseeds hmin
          (Or.inr ⟨hbound, hphase, hnotes⟩))
      · exact Or.inr (Or.inr ((noteHashCollision_iff_not_collisionFree params state tx).mpr hnotes))
  · exact Or.inr (Or.inl ((rootNameCollision_iff_not_collisionFree params tx bridgeRoot).mpr hname))

end BridgeCredit
end NockchainTx
