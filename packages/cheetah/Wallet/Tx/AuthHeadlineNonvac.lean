import Wallet.Tx.AuthHeadline

/-! # Non-vacuity of the headline `multiKey_cheetahStdRO_le`

One concrete multi-key adversary (`m = 0`, one honest key) meeting all four hypotheses of the
headline jointly: `nonvacAdv` makes no query and outputs the fixed forgery
`(0, [0,0,0,0,0], (0, 0))`.  Its single-user reduction and structured reduction are both `pure`
(no keygen sampling at `keygenN _ 0`), so `hforge` is `canon_replicate`, `hquery` holds trivially,
`hQ` holds at `qH = 0`, `qSf = 0`, and `hD` holds with no signing query. -/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Refine Wallet.Refine.NonceShared

namespace Wallet.Tx.Auth

/-- The fixed canonical forgery message `[0, 0, 0, 0, 0]`. -/
def msg₀ : List Nat := List.replicate 5 0

/-- A one-key adversary with no queries returning the fixed forgery `(0, msg₀, (0, 0))`. -/
noncomputable def nonvacAdv : MultiKeyAdversary cheetahStdRO 1 where
  main _ := pure (0, msg₀, (0, 0))

theorem nonvac_single_main (i : Fin 1) (k : Pt) :
    (Tier3.single cheetahStdRO nonvacAdv i).main k = pure (msg₀, ((0 : Nat), (0 : Nat))) := by
  simp [Tier3.single, keygenN, nonvacAdv]

theorem nonvac_redMain (i : Fin 1) (pk : Wallet.Instance.G) :
    ∃ z, redMain (Tier3.single cheetahStdRO nonvacAdv i) pk = pure z := by
  simp [redMain, SignatureAlg.Wire.reduceU, nonvac_single_main]

theorem nonvac_hforge : ∀ i k, ∀ x ∈ support ((Tier3.single cheetahStdRO nonvacAdv i).main k),
    Canon x.1 := by
  intro i k x hx
  rw [nonvac_single_main, support_pure, Set.mem_singleton_iff] at hx
  subst hx
  exact canon_replicate

theorem nonvac_hquery : ∀ i k, AllQueriesSatisfy ((Tier3.single cheetahStdRO nonvacAdv i).main k)
    (Sum.elim (fun _ => True) Canon) := by
  intro i k
  rw [nonvac_single_main]
  simp

theorem nonvac_hQ : ∀ i, (⟨redMain (Tier3.single cheetahStdRO nonvacAdv i)⟩ :
    UnforgeableAdversary deployedDetI).RomQueryBound 0 ((fun _ => 0 : Fin 1 → ℕ) i) := by
  intro i pk
  obtain ⟨z, hz⟩ := nonvac_redMain i pk
  change IsQueryBoundP (redMain _ pk) _ 0 ∧ IsQueryBoundP (redMain _ pk) _ 0
  rw [hz]
  exact ⟨by simp, by simp⟩

theorem nonvac_hD : ∀ i pk, SignDistinct (redMain (Tier3.single cheetahStdRO nonvacAdv i) pk) := by
  intro i pk
  obtain ⟨z, hz⟩ := nonvac_redMain i pk
  rw [SignDistinct, hz]
  simp

/-- **The headline's four hypotheses are jointly satisfiable**, at `(nonvacAdv, qH = 0, qSf = 0)`. -/
theorem headline_nonvacuous :
    (∀ i k, ∀ x ∈ support ((Tier3.single cheetahStdRO nonvacAdv i).main k), Canon x.1) ∧
    (∀ i k, AllQueriesSatisfy ((Tier3.single cheetahStdRO nonvacAdv i).main k)
      (Sum.elim (fun _ => True) Canon)) ∧
    (∀ i, (⟨redMain (Tier3.single cheetahStdRO nonvacAdv i)⟩ :
      UnforgeableAdversary deployedDetI).RomQueryBound 0 ((fun _ => 0 : Fin 1 → ℕ) i)) ∧
    (∀ i pk, SignDistinct (redMain (Tier3.single cheetahStdRO nonvacAdv i) pk)) :=
  ⟨nonvac_hforge, nonvac_hquery, nonvac_hQ, nonvac_hD⟩

/-- The headline instantiated at the witness (type-checks the application). -/
example :=
  multiKey_cheetahStdRO_le nonvacAdv 0 (fun _ => 0) nonvac_hforge nonvac_hquery nonvac_hQ nonvac_hD

end Wallet.Tx.Auth

#print axioms Wallet.Tx.Auth.nonvac_hforge
#print axioms Wallet.Tx.Auth.nonvac_hquery
#print axioms Wallet.Tx.Auth.nonvac_hQ
#print axioms Wallet.Tx.Auth.nonvac_hD
#print axioms Wallet.Tx.Auth.headline_nonvacuous
