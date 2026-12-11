import Wallet.Tx.AuthHeadlineNonvac

/-! # Non-vacuity of the headline with a signing query

A one-key adversary (`m = 0`) that **uses the signing oracle**: `nonvacSignAdv` asks key `0` for one
signature on the canonical message `msg₁ = [1, 1, 1, 1, 1]`, ignores the answer, and outputs the
fixed forgery `(0, msg₀, (0, 0))` on the different canonical message `msg₀ = [0, 0, 0, 0, 0]`.

With one key the forgery index is `i = 0`, so `Tier3.single` forwards the signing query to the
reduction's own signing oracle (`sko 0 = none`), and `reduceU` translates it into exactly one
structured signing query on `msgOf msg₁`.  Key generation for the other keys is `keygenN _ 0 = pure`,
so no hash query is issued.  The headline's hypotheses therefore hold at `qH = 0`, `qSf = fun _ => 1`:
`hforge` (`msg₀` canonical), `hquery` (`msg₁` canonical), `hQ` (zero hash, one signing query), and
`hD` (a single signing query is trivially distinct). -/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Refine Wallet.Refine.NonceShared

namespace Wallet.Tx.Auth

/-- The canonical signing-query message `[1, 1, 1, 1, 1]`. -/
def msg₁ : List Nat := List.replicate 5 1

theorem one_lt_p : 1 < p := by unfold Wallet.Cheetah.p; norm_num

theorem canon_msg₁ : Canon msg₁ :=
  ⟨by simp [msg₁], by
    intro x hx
    simp only [msg₁, List.mem_replicate] at hx
    rw [hx.2]
    exact one_lt_p⟩

theorem msg₀_ne_msg₁ : msg₀ ≠ msg₁ := by decide

/-- A one-key adversary that makes one signing query to key `0` on `msg₁`, ignores the answer and
returns the fixed forgery `(0, msg₀, (0, 0))`. -/
noncomputable def nonvacSignAdv : MultiKeyAdversary cheetahStdRO 1 where
  main _ := do
    let _ ← (query (spec := (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) +
      MKSpec 1 (List Nat) (Nat × Nat)) (.inr ((0 : Fin 1), msg₁)) : OracleComp _ (Nat × Nat))
    pure (0, msg₀, (0, 0))

theorem nonvacSign_single_main (i : Fin 1) (k : Pt) :
    (Tier3.single cheetahStdRO nonvacSignAdv i).main k =
      (query (spec := (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) +
        (List Nat →ₒ (Nat × Nat))) (.inr msg₁) : OracleComp _ (Nat × Nat)) >>= fun _ =>
        pure (msg₀, ((0 : Nat), (0 : Nat))) := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [Tier3.single, keygenN, nonvacSignAdv, Tier3.hybImpl]

/-- The structured reduction makes exactly one signing query (on `msgOf msg₁`) and no other query. -/
theorem nonvacSign_redMain (i : Fin 1) (pk : Wallet.Instance.G) :
    ∃ z, redMain (Tier3.single cheetahStdRO nonvacSignAdv i) pk =
      (query (spec := (unifSpec + (List (Fin p) →ₒ Wallet.Refine.Dig)) +
        (Wallet.Refine.KeyPrefixGame.Msg (Fin p) →ₒ
          (ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n))) (.inr (msgOf msg₁)) :
        OracleComp _ _) >>= fun _ => pure z := by
  refine ⟨(msgOf msg₀, sigEnc.read ((0 : Nat), (0 : Nat))), ?_⟩
  simp [redMain, SignatureAlg.Wire.reduceU, nonvacSign_single_main, SignatureAlg.Wire.signingImpl]

theorem nonvacSign_hforge : ∀ i k,
    ∀ x ∈ support ((Tier3.single cheetahStdRO nonvacSignAdv i).main k), Canon x.1 := by
  intro i k x hx
  rw [nonvacSign_single_main] at hx
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact canon_replicate

theorem nonvacSign_hquery : ∀ i k,
    AllQueriesSatisfy ((Tier3.single cheetahStdRO nonvacSignAdv i).main k)
      (Sum.elim (fun _ => True) Canon) := by
  intro i k
  rw [nonvacSign_single_main]
  exact (allQueriesSatisfy_query_bind_iff _ _ _).2 ⟨canon_msg₁, fun _ => allQueriesSatisfy_pure _ _⟩

theorem nonvacSign_hQ : ∀ i, (⟨redMain (Tier3.single cheetahStdRO nonvacSignAdv i)⟩ :
    UnforgeableAdversary deployedDetI).RomQueryBound 0 ((fun _ => 1 : Fin 1 → ℕ) i) := by
  intro i pk
  obtain ⟨z, hz⟩ := nonvacSign_redMain i pk
  change IsQueryBoundP (redMain _ pk) _ 0 ∧ IsQueryBoundP (redMain _ pk) _ 1
  rw [hz]
  exact ⟨by simp [IsQueryBoundP, IsHashQuery], by simp [IsQueryBoundP, IsSignQuery]⟩

theorem nonvacSign_hD : ∀ i pk,
    SignDistinct (redMain (Tier3.single cheetahStdRO nonvacSignAdv i) pk) := by
  intro i pk
  obtain ⟨z, hz⟩ := nonvacSign_redMain i pk
  rw [SignDistinct, hz]
  simp [signFresh]

/-- **The witness genuinely signs:** the structured reduction does NOT meet a zero signing-query
bound, so `qSf = fun _ => 1` is tight and the signing oracle is actually used. -/
theorem nonvacSign_uses_signing : ∀ i pk,
    ¬ IsQueryBoundP (redMain (Tier3.single cheetahStdRO nonvacSignAdv i) pk)
      (IsSignQuery (hs := (List (Fin p) →ₒ Wallet.Refine.Dig))
        (M := Wallet.Refine.KeyPrefixGame.Msg (Fin p))
        (S := ZMod Wallet.Cheetah.Curve.n × ZMod Wallet.Cheetah.Curve.n)) 0 := by
  intro i pk
  obtain ⟨z, hz⟩ := nonvacSign_redMain i pk
  rw [hz]
  simp [IsQueryBoundP, IsSignQuery]

/-- **The headline's four hypotheses are jointly satisfiable by an adversary that makes a signing
query**, at `(nonvacSignAdv, qH = 0, qSf = fun _ => 1)`. -/
theorem headline_nonvacuous_sign :
    (∀ i k, ∀ x ∈ support ((Tier3.single cheetahStdRO nonvacSignAdv i).main k), Canon x.1) ∧
    (∀ i k, AllQueriesSatisfy ((Tier3.single cheetahStdRO nonvacSignAdv i).main k)
      (Sum.elim (fun _ => True) Canon)) ∧
    (∀ i, (⟨redMain (Tier3.single cheetahStdRO nonvacSignAdv i)⟩ :
      UnforgeableAdversary deployedDetI).RomQueryBound 0 ((fun _ => 1 : Fin 1 → ℕ) i)) ∧
    (∀ i pk, SignDistinct (redMain (Tier3.single cheetahStdRO nonvacSignAdv i) pk)) :=
  ⟨nonvacSign_hforge, nonvacSign_hquery, nonvacSign_hQ, nonvacSign_hD⟩

/-- The headline instantiated at the signing witness (type-checks the application). -/
example :=
  multiKey_cheetahStdRO_le nonvacSignAdv 0 (fun _ => 1) nonvacSign_hforge nonvacSign_hquery
    nonvacSign_hQ nonvacSign_hD

end Wallet.Tx.Auth

#print axioms Wallet.Tx.Auth.canon_msg₁
#print axioms Wallet.Tx.Auth.msg₀_ne_msg₁
#print axioms Wallet.Tx.Auth.nonvacSign_single_main
#print axioms Wallet.Tx.Auth.nonvacSign_redMain
#print axioms Wallet.Tx.Auth.nonvacSign_hforge
#print axioms Wallet.Tx.Auth.nonvacSign_hquery
#print axioms Wallet.Tx.Auth.nonvacSign_hQ
#print axioms Wallet.Tx.Auth.nonvacSign_hD
#print axioms Wallet.Tx.Auth.nonvacSign_uses_signing
#print axioms Wallet.Tx.Auth.headline_nonvacuous_sign
