/-
  Wallet.PQ.ChainView — a chain-view refinement of
  `CState.ViewHonest`.

  The assumption "no reorg deeper than D" becomes the named Prop `NoDeepReorg D vs` over a time-ordered list of views.
  The other two assumptions (the views are the true chain; the scan returns every depth-≥D witness of the key) stay OUTSIDE
  Lean, as host obligations.  A restore passes `confAt D view`, the leaves confirmed at depth ≥ D, never the
  shallow ones: `conf := onChain` raises the cap.
-/
import Wallet.PQ.StateCap
set_option autoImplicit false

namespace Wallet.PQ.ChainView

open Wallet.PQ

/-- One key's chain view: each LMS leaf seen on chain with its confirmation depth. -/
abbrev View := List (ℕ × ℕ)

/-- Leaves confirmed at depth `≥ D`. -/
def confAt (D : ℕ) (v : View) : List ℕ := (v.filter (fun e => decide (D ≤ e.2))).map Prod.fst

/-- No reorg deeper than `D` across a time-ordered list of views. -/
def NoDeepReorg (D : ℕ) (vs : List View) : Prop :=
  ∀ i j, i ≤ j → j < vs.length → ∀ x ∈ confAt D (vs.getD i []), x ∈ confAt D (vs.getD j [])

/-- Wallet operations that name the view they read. -/
inductive VOp
  | sign (m : List UInt8)
  | observe (i : ℕ)
  | restoreAt (d i : ℕ)

/-- A restore and an observation pass the depth-`≥ D` leaves of the view they read. -/
def VOp.toCOp (D : ℕ) (vs : List View) : VOp → COp
  | .sign m => .sign m
  | .observe i => .confirm (confAt D (vs.getD i []))
  | .restoreAt d i => .restoreFrom d (confAt D (vs.getD i []))

/-- Views are read in time order and exist. -/
def Ordered (vs : List View) : ℕ → List VOp → Prop
  | _, [] => True
  | c, .sign _ :: ops => Ordered vs c ops
  | c, .observe i :: ops => c ≤ i ∧ i < vs.length ∧ Ordered vs i ops
  | c, .restoreAt _ i :: ops => c ≤ i ∧ i < vs.length ∧ Ordered vs i ops

private theorem step_sign_conf (h K : ℕ) (s : CState) (m : List UInt8) :
    (s.step h K (.sign m)).2.conf = s.conf := by
  unfold CState.step
  split_ifs <;> rfl

private theorem honest_gen (h K D : ℕ) (vs : List View) (hR : NoDeepReorg D vs) (ops : List VOp) :
    ∀ (s : CState) (c : ℕ),
      (∀ x ∈ s.conf, ∀ j, c ≤ j → j < vs.length → x ∈ confAt D (vs.getD j [])) →
      Ordered vs c ops → CState.ViewHonest h K s (ops.map (VOp.toCOp D vs)) := by
  induction ops with
  | nil => intro s c _ _; exact trivial
  | cons op ops ih =>
    intro s c hinv hO
    cases op with
    | sign m =>
      refine ⟨trivial, ih _ c ?_ hO⟩
      intro x hx j hcj hj
      have hx' : x ∈ (s.step h K (.sign m)).2.conf := hx
      rw [step_sign_conf] at hx'
      exact hinv x hx' j hcj hj
    | observe i =>
      obtain ⟨hci, hi, hO'⟩ := hO
      refine ⟨trivial, ih _ i ?_ hO'⟩
      intro x hx j hij hj
      rcases List.mem_append.mp hx with hx | hx
      · exact hR i j hij hj x hx
      · exact hinv x hx j (le_trans hci hij) hj
    | restoreAt d i =>
      obtain ⟨hci, hi, hO'⟩ := hO
      refine ⟨fun x hx => hinv x hx i hci hi, ih _ i ?_ hO'⟩
      intro x hx j hij hj
      exact hR i j hij hj x hx

/-- **`NoDeepReorg` + time order imply `ViewHonest`** for the operation list read through the views. -/
theorem viewHonest_of_noDeepReorg (h K D : ℕ) (vs : List View) (ops : List VOp)
    (hR : NoDeepReorg D vs) (hO : Ordered vs 0 ops) :
    CState.ViewHonest h K CState.init (ops.map (VOp.toCOp D vs)) :=
  honest_gen h K D vs hR ops CState.init 0 (fun x hx => by simp [CState.init] at hx) hO

/-- Distinct leaves (and `< 2^h`) for a run read through the chain views. -/
theorem cap_leaves_nodup_views (h K D : ℕ) (vs : List View) (ops : List VOp)
    (hR : NoDeepReorg D vs) (hO : Ordered vs 0 ops) :
    (CState.run h K (ops.map (VOp.toCOp D vs))).2.Nodup ∧
      ∀ x ∈ (CState.run h K (ops.map (VOp.toCOp D vs))).2, x < 2 ^ h :=
  cap_leaves_nodup h K _ (viewHonest_of_noDeepReorg h K D vs ops hR hO)

/-! ### Executed traces (h = 5, K = 4)

`v0` has leaves 0..3 at depth 3 (shallow); the second view is after a depth-5 reorg that dropped them; the third has them re-confirmed (shallow again). -/

private def v0 : View := [(0, 3), (1, 3), (2, 3), (3, 3)]
private def vs3 : List View := [v0, [], v0]
private def trace : List VOp :=
  [.observe 0, .sign [], .sign [], .sign [], .sign [], .sign [], .sign [], .sign [], .sign [],
   .restoreAt 0 1, .observe 2, .sign []]

#guard confAt 10 [(0, 3), (1, 12), (2, 10)] = [1, 2]
-- mutation check: depth ignored (D = 0, shallow leaves count as confirmed): leaf 4 is issued twice after the shallow reorg
#guard (CState.run 5 4 (trace.map (VOp.toCOp 0 vs3))).2 = [0, 1, 2, 3, 4, 5, 6, 7, 4]
#guard !((CState.run 5 4 (trace.map (VOp.toCOp 0 vs3))).2).Nodup
example : ¬ NoDeepReorg 0 vs3 := by
  intro hR
  have := hR 0 1 (by decide) (by decide) 0 (by decide)
  simp [vs3, v0, confAt] at this
-- the same trace read at D = 10 (only deep leaves are passed): the cap blocks, no reuse
#guard (CState.run 5 4 (trace.map (VOp.toCOp 10 vs3))).2 = [0, 1, 2, 3]
#guard ((CState.run 5 4 (trace.map (VOp.toCOp 10 vs3))).2).Nodup
example : NoDeepReorg 10 vs3 := by
  intro i j _ _ x hx
  have e : ∀ k, confAt 10 (vs3.getD k []) = [] := by
    intro k
    rcases k with _ | _ | _ | k <;> simp [vs3, v0, confAt]
  rw [e i] at hx
  simp at hx

end Wallet.PQ.ChainView
