/-
  Wallet.PQ.RestoreWitness — the premises of the restore theorems are jointly satisfiable at a real
  shape (h = 5, K = 4, D = 10) with a NON-EMPTY deep set at the restore.
-/
import Wallet.PQ.ChainView
import Wallet.PQ.StateCapCor
set_option autoImplicit false

namespace Wallet.PQ.RestoreWitness

open Wallet.PQ Wallet.PQ.ChainView

/-- Leaves 0..3 are deep (depth 12 ≥ D = 10) from the first view on. -/
def deep : View := [(0, 12), (1, 12), (2, 12), (3, 12)]
/-- Time-ordered views: deep set [0..3]; then leaf 4 appears shallow; then leaf 4 reaches depth 10. -/
def vs : List View := [deep, deep ++ [(4, 2)], deep ++ [(4, 10)]]

/-- Observe view 0, issue 8 leaves (cap 4 + 4), restore from a stale disk value d = 2 reading view 1
(confirmed set [0,1,2,3]; leaf 4 is shallow and NOT passed), observe view 2, sign. -/
def ops : List VOp :=
  [.observe 0, .sign [], .sign [], .sign [], .sign [], .sign [], .sign [], .sign [], .sign [],
   .restoreAt 2 1, .observe 2, .sign []]

theorem witness_noDeepReorg : NoDeepReorg 10 vs := by
  intro i j hij hj x hx
  have hj3 : j < 3 := by simpa [vs] using hj
  interval_cases j <;> interval_cases i <;> first | (exfalso; omega) | (simp_all [vs, deep, confAt] <;> omega)

theorem witness_ordered : Ordered vs 0 ops := by
  simp [ops, Ordered, vs]

theorem witness_viewHonest :
    CState.ViewHonest 5 4 CState.init (ops.map (VOp.toCOp 10 vs)) :=
  viewHonest_of_noDeepReorg 5 4 10 vs ops witness_noDeepReorg witness_ordered

/-- The restore reads view 1, whose depth-≥10 set is non-empty. -/
theorem witness_nonempty : confAt 10 (vs.getD 1 []) ≠ [] := by
  simp [vs, deep, confAt]

theorem witness_nonempty_all : ∀ i, i < 3 → confAt 10 (vs.getD i []) ≠ [] := by
  intro i hi
  interval_cases i <;> simp [vs, deep, confAt]

#guard confAt 10 (vs.getD 1 []) = [0, 1, 2, 3]
#guard (CState.run 5 4 (ops.map (VOp.toCOp 10 vs))).2 = [0, 1, 2, 3, 4, 5, 6, 7, 8]
#guard ((CState.run 5 4 (ops.map (VOp.toCOp 10 vs))).2).Nodup
#guard ops.any (fun o => match o with | .restoreAt d _ => decide (0 < d) | _ => false)

example : (CState.run 5 4 (ops.map (VOp.toCOp 10 vs))).2.Nodup ∧
    ∀ x ∈ (CState.run 5 4 (ops.map (VOp.toCOp 10 vs))).2, x < 2 ^ 5 :=
  cap_leaves_nodup_views 5 4 10 vs ops witness_noDeepReorg witness_ordered

/-- `cap_released_not_onChain` at the witness: split the ops at the restore. -/
example : ∀ x ∈ (CState.run 5 4 ((ops.take 9).map (VOp.toCOp 10 vs))).2, x ∉ confAt 10 (vs.getD 1 []) →
    x < chainNext (confAt 10 (vs.getD 1 [])) + 4 :=
  cap_released_not_onChain 5 4 _ 2 _ ((ops.drop 10).map (VOp.toCOp 10 vs)) witness_viewHonest

/-! ### Honest StateCapCor traces  -/

private def msg : COp := .sign []

example : CState.ViewHonest 5 4 CState.init
    [msg, msg, msg, msg, .restoreFrom 0 [], .confirm [0, 1, 2, 3], msg] := by
  simp [CState.ViewHonest, CState.step, CState.init, msg]

example : CState.ViewHonest 5 4 CState.init
    [msg, msg, msg, msg, .restoreFrom 0 [], msg] := by
  simp [CState.ViewHonest, CState.step, CState.init, msg]

example : CState.ViewHonest 5 4 CState.init
    [msg, msg, msg, msg, msg] := by
  simp [CState.ViewHonest, CState.step, CState.init, msg]

end Wallet.PQ.RestoreWitness
