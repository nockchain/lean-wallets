/-
  Wallet.PQ.RestoreWitness2 — a second restore witness in which the disk value is ACTIVE
  (h = 5, K = 4, D = 10, d = 9 > chainNext of the confirmed set = 4), so the restored counter
  max d (chainNext conf) + K = 13 differs from the d = 0 value 8.  Signs after the restore issue leaf 13.
-/
import Wallet.PQ.ChainView
import Wallet.PQ.StateCapCor
set_option autoImplicit false

namespace Wallet.PQ.RestoreWitness2

open Wallet.PQ Wallet.PQ.ChainView

def deep : View := [(0, 12), (1, 12), (2, 12), (3, 12)]
/-- Leaves 4..9 reach depth 10 in the last view. -/
def late : View := [(4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)]
def vs : List View := [deep, deep ++ [(4, 2)], deep ++ late]

/-- Observe view 0, issue 8 leaves, restore with disk value `d` reading view 1 (confirmed [0,1,2,3]),
observe view 2 (confirmed [0..9]), sign. -/
def opsD (d : ℕ) : List VOp :=
  [.observe 0, .sign [], .sign [], .sign [], .sign [], .sign [], .sign [], .sign [], .sign [],
   .restoreAt d 1, .observe 2, .sign [], .sign []]

def ops : List VOp := opsD 9

theorem witness2_noDeepReorg : NoDeepReorg 10 vs := by
  intro i j hij hj x hx
  have hj3 : j < 3 := by simpa [vs] using hj
  interval_cases j <;> interval_cases i <;>
    first | (exfalso; omega) | (simp_all [vs, deep, late, confAt] <;> omega)

theorem witness2_ordered : Ordered vs 0 ops := by
  simp [ops, opsD, Ordered, vs]

theorem witness2_viewHonest :
    CState.ViewHonest 5 4 CState.init (ops.map (VOp.toCOp 10 vs)) :=
  viewHonest_of_noDeepReorg 5 4 10 vs ops witness2_noDeepReorg witness2_ordered

theorem witness2_nonempty : confAt 10 (vs.getD 1 []) ≠ [] := by
  simp [vs, deep, confAt]

/-- The counter right after the restore is `max 9 (chainNext [0,1,2,3]) + 4 = 13`, and the d = 0 value is 8. -/
theorem witness2_d_active :
    (CState.run 5 4 (((opsD 9).take 10).map (VOp.toCOp 10 vs))).1.next = 13 ∧
    (CState.run 5 4 (((opsD 0).take 10).map (VOp.toCOp 10 vs))).1.next = 8 ∧
    (13 : ℕ) ≠ 8 ∧
    chainNext (confAt 10 (vs.getD 1 [])) = 4 ∧ 4 < 9 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem witness2_leaves_nodup :
    (CState.run 5 4 (ops.map (VOp.toCOp 10 vs))).2.Nodup ∧
    ∀ x ∈ (CState.run 5 4 (ops.map (VOp.toCOp 10 vs))).2, x < 2 ^ 5 :=
  cap_leaves_nodup_views 5 4 10 vs ops witness2_noDeepReorg witness2_ordered

theorem witness2_released_not_onChain :
    ∀ x ∈ (CState.run 5 4 ((ops.take 9).map (VOp.toCOp 10 vs))).2, x ∉ confAt 10 (vs.getD 1 []) →
      x < chainNext (confAt 10 (vs.getD 1 [])) + 4 :=
  cap_released_not_onChain 5 4 _ 9 _ ((ops.drop 10).map (VOp.toCOp 10 vs)) witness2_viewHonest

#guard confAt 10 (vs.getD 1 []) = [0, 1, 2, 3]
#guard (CState.run 5 4 (ops.map (VOp.toCOp 10 vs))).2 = [0, 1, 2, 3, 4, 5, 6, 7, 13]
#guard (CState.run 5 4 (ops.map (VOp.toCOp 10 vs))).1.next = 14
#guard (CState.run 5 4 (((opsD 9).take 10).map (VOp.toCOp 10 vs))).1.next = 13
#guard (CState.run 5 4 (((opsD 0).take 10).map (VOp.toCOp 10 vs))).1.next = 8

end Wallet.PQ.RestoreWitness2
