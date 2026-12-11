import Wallet.Tx.Plan

set_option autoImplicit false
set_option linter.dupNamespace false

/-! # Conservation theorems for `planTx`

See `Wallet.Tx.Plan` for the model and its `[MODEL-n]` labels.  Everything here is kernel-checked.

## What is and is not proved (read before quoting)
* All three conservation conjuncts are proved, with these refinements of the naive statements:
  1. per note: `Σ rawSeeds.gift + fee = n.assets` holds for the RAW seed list.  For the reference
     `Spend.gifts` (a sum over the seed SET) it holds iff no two seeds are equal, see
     `PSpend.seeds` and `dup_seed_example`: that is a genuine false case of the naive conjunct
     (`z-silt` at tx-builder.hoon:477 is modelled as merging identical seeds after the :474 assertion), so
     `planTx_ref_value` carries `rawSeeds.Nodup`.
  2. all three conjuncts need the note NAMES to be pairwise distinct (the model's `put` replaces; a duplicated
     name would drop a spend whose fee was already deducted).  This is a hypothesis `hnd`.
  3. fee fully paid is `Σ spend fees = a.fee` for the v1 path AND the v0 path (v0 skips a note with
     empty specs WITHOUT crediting its fee, so the equality still holds: the skipped note's fee is
     never deducted).  It does NOT say every note pays a share, nor that no note is skipped.
  4. `a.minFee p.spends ≤ a.fee ∨ a.allowLowFee = true` is concluded (the `minFee` is the
     abstract estimator of `[MODEL-6]`).
* Out of scope: note selection, the fee estimate, signing, hashing, `pin-deposit-sources`.
-/

namespace Wallet.Tx.Plan
open NockchainTx.V1

def rsum (r : Digest) (l : List Order) : Nat := (l.map fun o => if o.root = r then o.gift else 0).sum

/-- Σ over all seeds of the plan with lock root `r`. -/
def sspend (r : Digest) (sps : List PSpend) : Nat :=
  ((sps.flatMap (·.rawSeeds)).map fun s => if s.lockRoot = r then s.gift else 0).sum

/-! ## allocate-orders -/

theorem allocStep_spec (n o : List Order) (rem : Nat) (ord : Order) :
    gsum (allocStep (n, o, rem) ord).2.1 + (allocStep (n, o, rem) ord).2.2 = gsum o + rem ∧
    ∀ r, rsum r (allocStep (n, o, rem) ord).1 + rsum r (allocStep (n, o, rem) ord).2.1
      = rsum r n + rsum r o + (if ord.root = r then ord.gift else 0) := by
  unfold allocStep
  by_cases h0 : rem = 0
  · subst h0
    simp [gsum, rsum]
    intro r; split_ifs <;> omega
  · simp only [h0, ite_false]
    by_cases hl : rem < ord.gift
    · have hm := Nat.min_eq_right hl.le
      simp only [hm, hl, ite_true, gsum, List.map_cons, List.sum_cons]
      refine ⟨by omega, fun r => ?_⟩
      by_cases hr : ord.root = r <;> simp [hr, rsum] <;> omega
    · have hm := Nat.min_eq_left (not_lt.mp hl)
      simp only [hm, lt_self_iff_false, ite_false, gsum, List.map_cons, List.sum_cons]
      refine ⟨by omega, fun r => ?_⟩
      by_cases hr : ord.root = r <;> simp [hr, rsum] <;> omega

theorem alloc_fold (l : List Order) : ∀ (n o : List Order) (rem : Nat),
    gsum (l.foldl allocStep (n, o, rem)).2.1 + (l.foldl allocStep (n, o, rem)).2.2 = gsum o + rem ∧
    ∀ r, rsum r (l.foldl allocStep (n, o, rem)).1 + rsum r (l.foldl allocStep (n, o, rem)).2.1
      = rsum r n + rsum r o + rsum r l := by
  induction l with
  | nil => intro n o rem; simp [rsum]
  | cons ord l ih =>
    intro n o rem
    have h1 := allocStep_spec n o rem ord
    generalize hs : allocStep (n, o, rem) ord = res at h1
    obtain ⟨n', o', rem'⟩ := res
    obtain ⟨ha, hb⟩ := ih n' o' rem'
    simp only [List.foldl_cons, hs]
    refine ⟨by simp only at h1 ⊢; omega, ?_⟩
    intro r
    have := hb r
    have h2 := h1.2 r
    simp only [rsum, List.map_cons, List.sum_cons] at this h2 ⊢
    omega

theorem allocate_spec (orders : List Order) (assets : Nat) :
    gsum (allocate orders assets).2.1 + (allocate orders assets).2.2 = assets ∧
    ∀ r, rsum r (allocate orders assets).1 + rsum r (allocate orders assets).2.1 = rsum r orders := by
  have := alloc_fold orders [] [] assets
  unfold allocate
  refine ⟨by simpa [gsum] using this.1, fun r => by simpa [rsum] using this.2 r⟩

/-! ## Invariant of the note loop -/

/-- Loop invariant: fee accounting, per-root accounting, per-note equation. -/
def Inv (a : PlanArgs) (fee0 : Nat) (rr : Option Digest) (orders0 : List Order) (st : BState) : Prop :=
  (st.spends.map (·.fee)).sum + st.fee = fee0 ∧
  (∀ r, sspend r st.spends + rsum r st.orders
      = rsum r orders0 + (if some r = rr then st.refund else 0)) ∧
  (∀ sp ∈ st.spends, ∃ n ∈ a.notes, sp.input = n.name ∧
      (sp.rawSeeds.map (·.gift)).sum + sp.fee = n.assets)

theorem putSpend_fresh (l : List PSpend) (sp : PSpend) (h : ∀ x ∈ l, x.input ≠ sp.input) :
    putSpend l sp = l ++ [sp] := by
  unfold putSpend
  have : l.any (fun x => x.input == sp.input) = false := by
    simp only [List.any_eq_false, beq_iff_eq]
    exact fun x hx => h x hx
  simp [this]

theorem sw_spec (a : PlanArgs) (rr : Option Digest) (specs pending orders : List Order) (refund : Nat)
    (hal : ∀ r, rsum r pending + rsum r specs = rsum r orders) (sw : List Order)
    (hsw : (if refund = 0 then some specs else (refundOrder a rr refund).map (· :: specs)) = some sw) :
    ∀ r, rsum r pending + rsum r sw = rsum r orders + (if some r = rr then refund else 0) := by
  intro r
  by_cases h0 : refund = 0
  · simp [h0] at hsw
    subst hsw
    simp [h0, hal r]
  · simp only [h0, ite_false] at hsw
    unfold refundOrder at hsw
    cases rr with
    | none => simp at hsw
    | some r0 =>
      simp at hsw
      subst hsw
      have := hal r
      by_cases hr : r0 = r
      · subst hr
        have := hal r0
        simp only [rsum] at this ⊢
        simp
        omega
      · have hne : ¬ (some r = some r0) := fun h => hr (Option.some.inj h).symm
        have := hal r
        simp only [rsum] at this ⊢
        simp [hr, hne]
        omega

theorem commit_inv (a : PlanArgs) (fee0 : Nat) (rr : Option Digest) (orders0 : List Order)
    (n : PNote) (hn : n ∈ a.notes) (sw : List Order) (fp : Nat) (pending : List Order)
    (refundAmt : Nat) (st st' : BState)
    (hc : commit n sw fp pending refundAmt st = some st')
    (hfp : fp ≤ st.fee) (hfresh : ∀ sp ∈ st.spends, sp.input ≠ n.name)
    (hroot : ∀ r, rsum r pending + rsum r sw
        = rsum r st.orders + (if some r = rr then refundAmt else 0))
    (hI : Inv a fee0 rr orders0 st) :
    Inv a fee0 rr orders0 st' ∧ (∀ sp ∈ st'.spends, sp.input = n.name ∨ sp ∈ st.spends) := by
  unfold commit at hc
  cases hs : seedsFromSpecs n sw fp with
  | none => simp [hs] at hc
  | some seeds =>
    simp only [hs, Option.some.injEq] at hc
    subst hc
    unfold seedsFromSpecs at hs
    split_ifs at hs with hcond
    simp only [Option.some.injEq] at hs
    subst hs
    have hg : (((sw.map (seedOf n)).reverse).map (·.gift)).sum = gsum sw := by
      simp [gsum, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def, seedOf]
    have hr : ∀ r, (((sw.map (seedOf n)).reverse).map
        fun s => if s.lockRoot = r then s.gift else 0).sum = rsum r sw := by
      intro r
      simp [rsum, List.map_reverse, List.sum_reverse, List.map_map, Function.comp_def, seedOf]
      rfl
    obtain ⟨h1, h2, h3⟩ := hI
    rw [putSpend_fresh _ _ (fun x hx => hfresh x hx)]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      omega
    · intro r
      have := h2 r
      have h4 := hroot r
      have : sspend r (st.spends ++ [⟨n.name, (sw.map (seedOf n)).reverse, fp⟩])
          = sspend r st.spends + rsum r sw := by
        simp only [sspend, List.flatMap_append, List.map_append, List.sum_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [hr r]
      rw [this]
      simp only [Nat.add_assoc] at *
      split_ifs at * <;> omega
    · intro sp hsp
      rcases List.mem_append.mp hsp with h | h
      · exact h3 sp h
      · simp at h
        subst h
        exact ⟨n, hn, rfl, by show (((sw.map (seedOf n)).reverse).map (·.gift)).sum + fp = n.assets; rw [hg]; exact hcond.1.symm⟩
    · intro sp hsp
      rcases List.mem_append.mp hsp with h | h
      · exact Or.inr h
      · simp at h; subst h; exact Or.inl rfl

/-! ## The two note loops -/

theorem processV1_inv (a : PlanArgs) (rr : Option Digest) (fpn fee0 : Nat) (orders0 : List Order) :
    ∀ (ns : List PNote) (st st' : BState), (∀ n ∈ ns, n ∈ a.notes) → (ns.map (·.name)).Nodup →
      (∀ sp ∈ st.spends, sp.input ∉ ns.map (·.name)) → Inv a fee0 rr orders0 st →
      processV1 a rr fpn ns st = some st' → Inv a fee0 rr orders0 st' := by
  intro ns
  induction ns with
  | nil =>
    intro st st' _ _ _ hI h
    simp only [processV1, Option.some.injEq] at h
    subst h; exact hI
  | cons n ns ih =>
    intro st st' hsub hnd hfresh hI h
    have hn : n ∈ a.notes := hsub n (List.mem_cons_self ..)
    have hnd' : n.name ∉ ns.map (·.name) ∧ (ns.map (·.name)).Nodup :=
      List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
    cases hl : n.lock with
    | v0 m pks => simp [processV1, hl] at h
    | v1 c =>
      cases c with
      | none => simp [processV1, hl] at h
      | some cond =>
        simp only [processV1, hl] at h
        by_cases hs : signable a cond = false
        · rw [if_pos hs] at h; simp at h
        · rw [if_neg hs] at h
          by_cases ha0 : n.assets = 0
          · rw [if_pos ha0] at h; simp at h
          · rw [if_neg ha0] at h
            have hfp : min st.fee (min fpn (n.assets - 1)) ≤ st.fee := Nat.min_le_left _ _
            have spec := (allocate_spec st.orders (n.assets - min st.fee (min fpn (n.assets - 1)))).2
            generalize hA : allocate st.orders (n.assets - min st.fee (min fpn (n.assets - 1))) = A
              at h spec
            obtain ⟨pending, specs, refund⟩ := A
            dsimp only at h spec
            generalize hsw : (if refund = 0 then some specs
              else (refundOrder a rr refund).map (· :: specs)) = sw? at h
            cases sw? with
            | none => simp at h
            | some sw =>
              dsimp only at h
              cases hc : commit n sw (min st.fee (min fpn (n.assets - 1))) pending refund st with
              | none => simp [hc] at h
              | some st1 =>
                simp only [hc] at h
                have hfr : ∀ sp ∈ st.spends, sp.input ≠ n.name :=
                  fun sp hsp he => hfresh sp hsp (he ▸ List.mem_cons_self ..)
                obtain ⟨hI1, hmem⟩ := commit_inv a fee0 rr orders0 n hn sw _ pending refund st st1 hc
                  hfp hfr (sw_spec a rr specs pending st.orders refund spec sw hsw) hI
                refine ih st1 st' (fun m hm => hsub m (List.mem_cons_of_mem _ hm)) hnd'.2 ?_ hI1 h
                intro sp hsp
                rcases hmem sp hsp with h1 | h1
                · rw [h1]; exact hnd'.1
                · intro hin
                  exact hfresh sp h1 (List.mem_cons_of_mem _ hin)

theorem processV0_inv (a : PlanArgs) (rr : Option Digest) (pk : Digest) (fee0 : Nat)
    (orders0 : List Order) :
    ∀ (ns : List PNote) (st st' : BState), (∀ n ∈ ns, n ∈ a.notes) → (ns.map (·.name)).Nodup →
      (∀ sp ∈ st.spends, sp.input ∉ ns.map (·.name)) → Inv a fee0 rr orders0 st →
      processV0 a rr pk ns st = some st' → Inv a fee0 rr orders0 st' := by
  intro ns
  induction ns with
  | nil =>
    intro st st' _ _ _ hI h
    simp only [processV0, Option.some.injEq] at h
    subst h; exact hI
  | cons n ns ih =>
    intro st st' hsub hnd hfresh hI h
    have hn : n ∈ a.notes := hsub n (List.mem_cons_self ..)
    have hnd' : n.name ∉ ns.map (·.name) ∧ (ns.map (·.name)).Nodup :=
      List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
    cases hl : n.lock with
    | v1 c => simp [processV0, hl] at h
    | v0 m pks =>
      simp only [processV0, hl] at h
      by_cases hs : ¬ (pks = [pk] ∨ (m = 1 ∧ pk ∈ pks))
      · rw [if_pos hs] at h; simp at h
      · rw [if_neg hs] at h
        have hfp : min st.fee (allocate st.orders n.assets).2.2 ≤ st.fee := Nat.min_le_left _ _
        have spec := (allocate_spec st.orders n.assets).2
        generalize hA : allocate st.orders n.assets = A at h spec hfp
        obtain ⟨pending, specs, remainder⟩ := A
        dsimp only at h spec hfp
        generalize hsw : (if remainder - min st.fee remainder = 0 then some specs
          else (refundOrder a rr (remainder - min st.fee remainder)).map (· :: specs)) = sw? at h
        cases sw? with
        | none => simp at h
        | some sw =>
          dsimp only at h
          by_cases hsn : sw = []
          · rw [if_pos hsn] at h
            refine ih st st' (fun m hm => hsub m (List.mem_cons_of_mem _ hm)) hnd'.2 ?_ hI h
            intro sp hsp hin
            exact hfresh sp hsp (List.mem_cons_of_mem _ hin)
          · rw [if_neg hsn] at h
            cases hc : commit n sw (min st.fee remainder) pending (remainder - min st.fee remainder) st with
            | none => simp [hc] at h
            | some st1 =>
              simp only [hc] at h
              have hfr : ∀ sp ∈ st.spends, sp.input ≠ n.name :=
                fun sp hsp he => hfresh sp hsp (he ▸ List.mem_cons_self ..)
              obtain ⟨hI1, hmem⟩ := commit_inv a fee0 rr orders0 n hn sw _ pending _ st st1 hc
                hfp hfr (sw_spec a rr specs pending st.orders _ spec sw hsw) hI
              refine ih st1 st' (fun m hm => hsub m (List.mem_cons_of_mem _ hm)) hnd'.2 ?_ hI1 h
              intro sp hsp
              rcases hmem sp hsp with h1 | h1
              · rw [h1]; exact hnd'.1
              · intro hin
                exact hfresh sp h1 (List.mem_cons_of_mem _ hin)

/-! ## Main theorem -/

theorem runLoops_inv (a : PlanArgs) (pk : Digest) (fs : BState)
    (hnd : (a.notes.map (·.name)).Nodup) (h : runLoops a pk = some fs) :
    Inv a a.fee (refundRootOf a) a.orders fs := by
  have hI0 : ∀ rr : Option Digest, Inv a a.fee rr a.orders
      { spends := [], fee := a.fee, orders := a.orders, refund := 0 } := by
    intro rr
    refine ⟨by simp, fun r => by simp [sspend], by simp⟩
  unfold runLoops at h
  by_cases h0 : a.notes.all PNote.isV0 = true
  · rw [if_pos h0] at h
    have hr : refundRootOf a = a.refundV0 := by simp [refundRootOf, h0]
    rw [hr]
    cases hv : a.refundV0 with
    | none => simp [hv] at h
    | some _ =>
      simp only [hv] at h
      exact processV0_inv a _ pk a.fee a.orders a.notes _ _ (fun n hn => hn) hnd
        (by simp) (hI0 _) h
  · rw [if_neg h0] at h
    by_cases h1 : a.notes.all PNote.isV1 = true
    · rw [if_pos h1] at h
      have hr : refundRootOf a = a.refundV1 := by simp [refundRootOf, h0]
      rw [hr]
      exact processV1_inv a _ _ a.fee a.orders a.notes _ _ (fun n hn => hn) hnd
        (by simp) (hI0 _) h
    · rw [if_neg h1] at h; simp at h

theorem planTx_conserves (a : PlanArgs) (p : Plan) (hnd : (a.notes.map (·.name)).Nodup)
    (h : planTx a = some p) :
    (∀ sp ∈ p.spends, ∃ n ∈ a.notes, sp.input = n.name ∧
        (sp.rawSeeds.map (·.gift)).sum + sp.fee = n.assets) ∧
    (p.spends.map (·.fee)).sum = a.fee ∧
    (∀ r, sspend r p.spends = rsum r a.orders + (if some r = refundRootOf a then p.refund else 0)) ∧
    (a.minFee p.spends ≤ a.fee ∨ a.allowLowFee = true) := by
  unfold planTx at h
  by_cases hv : ordersValid a = false
  · rw [if_pos hv] at h; simp at h
  · rw [if_neg hv] at h
    cases hs : a.signerPks with
    | nil => simp [hs] at h
    | cons pk _ =>
      simp only [hs] at h
      cases hr : runLoops a pk with
      | none => simp [hr] at h
      | some fs =>
        simp only [hr] at h
        by_cases hc : fs.orders = [] ∧ fs.fee = 0
        · rw [if_pos hc] at h
          by_cases hf : a.fee < a.minFee fs.spends ∧ a.allowLowFee = false
          · rw [if_pos hf] at h; simp at h
          · rw [if_neg hf] at h
            simp only [Option.some.injEq] at h
            subst h
            obtain ⟨h1, h2, h3⟩ := runLoops_inv a pk fs hnd hr
            obtain ⟨ho, hfe⟩ := hc
            refine ⟨h3, by simpa [hfe] using h1, fun r => ?_, ?_⟩
            · have := h2 r
              simpa [ho, rsum] using this
            · by_contra hcon
              exact hf ⟨Nat.lt_of_not_le (fun x => hcon (Or.inl x)),
                Bool.eq_false_iff.mpr (fun x => hcon (Or.inr x))⟩
        · rw [if_neg hc] at h; simp at h

/-! ## Corollary: the reference value conjunct -/

/-- The planned spend as the reference `Spend`, for any (here abstract) authorization.  The seeds are the SET. -/
def PSpend.toSpend (sp : PSpend) (auth : SpendAuthorization) : Spend :=
  { input := sp.input, authorization := auth, seeds := sp.seeds, fee := sp.fee }

/-- Each planned spend whose seeds are pairwise distinct satisfies the reference `valueConserved`
(CurrentV1.lean:2019: `spend.gifts + spend.fee = note.assets`), which is exactly the
`currentGiftsAndFeeMismatch` check of `validateSpend`.  The `Nodup` hypothesis is necessary
(`dup_seed_example`) and is also required by `Spend.based`. -/
theorem planTx_ref_value (a : PlanArgs) (p : Plan) (hnd : (a.notes.map (·.name)).Nodup)
    (h : planTx a = some p) :
    ∀ sp ∈ p.spends, sp.rawSeeds.Nodup → ∀ auth : SpendAuthorization,
      ∃ n ∈ a.notes, sp.input = n.name ∧
        ∀ note : Note, note.assets = n.assets → valueConserved note (sp.toSpend auth) := by
  intro sp hsp hn auth
  obtain ⟨n, hnm, hname, hsum⟩ := (planTx_conserves a p hnd h).1 sp hsp
  refine ⟨n, hnm, hname, fun note hna => ?_⟩
  have hs : sp.seeds = sp.rawSeeds := List.dedup_eq_self.mpr hn
  unfold valueConserved Spend.gifts PSpend.toSpend
  simp only [hs, hna]
  exact hsum

/-! ## Vacuity checks (all by `decide`, abstract hashes) -/

def dg (n : Nat) : Digest := ⟨n, 0, 0, 0, 0⟩

def exNote : PNote :=
  { name := ⟨dg 1, dg 2⟩, hash := dg 3, assets := 100, lock := .v1 (some [.pkh 1 [dg 10]]) }

def pay (root : Nat) (gift : Nat) : Order := { kind := .pkh, root := dg root, gift := gift, nd := [] }

/-- One note of 100, `%pkh` m=1 lock containing the signer (pkh `dg 10` = `pkhOf (dg 9)`), one order
50 to `dg 20`, fee 10, refund root `dg 30`. -/
def exArgs : PlanArgs :=
  { notes := [exNote], orders := [pay 20 50], fee := 10, allowLowFee := false, signerPks := [dg 9],
    pkhOf := fun pk => dg (pk.limb0 + 1), refundV1 := some (dg 30), refundV0 := none, refundND := [],
    minBridge := 1, minFee := fun _ => 0 }

def exSeed (root gift : Nat) : Seed :=
  { outputSource := none, lockRoot := dg root, noteData := [], gift := gift, parentHash := dg 3 }

/-- The plan: seeds {50 -> recipient, 40 -> refund}, fee 10. -/
def exPlan : Plan :=
  { spends := [{ input := ⟨dg 1, dg 2⟩, rawSeeds := [exSeed 20 50, exSeed 30 40], fee := 10 }],
    refund := 40 }

theorem ex_witness : planTx exArgs = some exPlan := by decide

/-- The hypotheses of `planTx_conserves` are satisfied by `exArgs`/`exPlan`. -/
theorem ex_hyps : (exArgs.notes.map (·.name)).Nodup ∧ planTx exArgs = some exPlan :=
  ⟨by decide, ex_witness⟩

theorem ex_conserves :
    (∀ sp ∈ exPlan.spends, ∃ n ∈ exArgs.notes, sp.input = n.name ∧
        (sp.rawSeeds.map (·.gift)).sum + sp.fee = n.assets) ∧
    (exPlan.spends.map (·.fee)).sum = exArgs.fee ∧
    (∀ r, sspend r exPlan.spends
      = rsum r exArgs.orders + (if some r = refundRootOf exArgs then exPlan.refund else 0)) ∧
    (exArgs.minFee exPlan.spends ≤ exArgs.fee ∨ exArgs.allowLowFee = true) :=
  planTx_conserves exArgs exPlan ex_hyps.1 ex_witness

/-- The hand-built plan with refund 41. -/
def plan41 : Plan :=
  { spends := [{ input := ⟨dg 1, dg 2⟩, rawSeeds := [exSeed 20 50, exSeed 30 41], fee := 10 }],
    refund := 41 }

theorem plan41_ne : planTx exArgs ≠ some plan41 := by decide

/-- conjunct 1 rejects refund 41 -/
theorem refund41_fails_perNote :
    ¬ (∀ sp ∈ plan41.spends, ∃ n ∈ exArgs.notes, sp.input = n.name ∧
        (sp.rawSeeds.map (·.gift)).sum + sp.fee = n.assets) := by decide

/-- the modelled assertion (:474) itself rejects refund 41 -/
theorem refund41_assert : seedsFromSpecs exNote [pay 30 41, pay 20 50] 10 = none := by decide

/-- conjunct 2 pins `a.fee` (a plan paying fee 9 is rejected) -/
theorem fee9_fails : ¬ (([({ input := ⟨dg 1, dg 2⟩, rawSeeds := [exSeed 20 50, exSeed 30 41], fee := 9 } : PSpend)].map (·.fee)).sum = exArgs.fee) := by decide

/-- conjunct 3 distinguishes recipients: paying 50 to `dg 21` instead of `dg 20` fails at root `dg 20` -/
theorem wrongRecipient_fails :
    sspend (dg 20) [{ input := ⟨dg 1, dg 2⟩, rawSeeds := [exSeed 21 50, exSeed 30 40], fee := 10 }]
      ≠ rsum (dg 20) exArgs.orders + (if some (dg 20) = refundRootOf exArgs then 40 else 0) := by decide

/-- "Insufficient funds": a gift of 200 from a note of 100 gives `none` (orders left over, :256-261) -/
theorem insufficient_none : planTx { exArgs with orders := [pay 20 200] } = none := by decide

/-- an unsupported signer (pkh not in the lock) gives `none` (:304-311) -/
theorem wrongSigner_none : planTx { exArgs with signerPks := [dg 77] } = none := by decide

/-- low fee: with a min fee of 11 the plan is refused unless `allowLowFee` -/
theorem lowFee_none : planTx { exArgs with minFee := fun _ => 11 } = none := by decide
theorem lowFee_allowed : (planTx { exArgs with minFee := fun _ => 11, allowLowFee := true }).isSome = true := by
  decide

/-- Real false case of the naive per-note conjunct: gift 45 to `dg 30` and the refund (45) to `dg 30`
give two EQUAL seeds, merged by `z-silt`; the seed SET then carries only 45 (+10 fee = 55 ≠ 100).
The raw sum conserves (`planTx_conserves`), the set does not. -/
theorem dup_seed_example :
    (planTx { exArgs with orders := [pay 30 45] }).map
      (fun p => p.spends.map fun sp => (sp.seeds.map (·.gift)).sum + sp.fee) = some [55] := by decide

/-- v0 path: the second note is skipped (specs empty, its fee-portion is not credited); two spends,
fees sum to 10. -/
def v0Note (k assets : Nat) : PNote :=
  { name := ⟨dg k, dg 0⟩, hash := dg (k + 100), assets := assets, lock := .v0 1 [dg 9] }

def v0Args : PlanArgs :=
  { exArgs with notes := [v0Note 1 50, v0Note 2 3, v0Note 3 20], refundV0 := some (dg 30) }

theorem v0_skip_example :
    (planTx v0Args).map (fun p => (p.spends.length, (p.spends.map (·.fee)).sum)) = some (2, 10) := by
  decide

end Wallet.Tx.Plan
