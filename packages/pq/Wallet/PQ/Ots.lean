/-
  Wallet.PQ.Ots — LM-OTS (RFC 8554 §4): key generation (Alg. 1 with Appendix A derivation), signing (Alg. 3, the
  randomizer `C` is an explicit argument), candidate public key (Alg. 4b), and `ots_correct`.
-/
import Wallet.PQ.Hash
set_option autoImplicit false

namespace Wallet.PQ

/-- LM-OTS signature (typecode, randomizer `C`, `y[0..p-1]`; RFC 8554 §4.5). -/
structure OtsSig (n : ℕ) where
  typecode : ℕ
  C : Dig n
  y : List (Dig n)

namespace LmsHash
variable {n : ℕ} (h : LmsHash n)

/-- `k` chain steps starting at step index `a`: `x ↦ F(…, a+k-1, … F(…, a, x))` (the loop `j = a .. a+k-1`). -/
def chain (I : Ident) (q i : ℕ) : ℕ → ℕ → Dig n → Dig n
  | _, 0, x => x
  | a, k + 1, x => chain I q i (a + 1) k (h.F I q i a x)

theorem chain_add (I : Ident) (q i : ℕ) (k₁ k₂ : ℕ) :
    ∀ (a : ℕ) (x : Dig n), h.chain I q i a (k₁ + k₂) x = h.chain I q i (a + k₁) k₂ (h.chain I q i a k₁ x) := by
  induction k₁ with
  | zero => intro a x; simp [chain]
  | succ k ih =>
    intro a x
    have : k + 1 + k₂ = (k + k₂) + 1 := by omega
    rw [this]
    simp only [chain]
    rw [ih]
    have : a + 1 + k = a + (k + 1) := by omega
    rw [this]

end LmsHash

namespace LmotsParams
variable {n : ℕ} (P : LmotsParams n) (h : LmsHash n)

/-- The digits `a_i` for message `m` under randomizer `C`, leaf `q`. -/
def digitsOf (I : Ident) (q : ℕ) (C : Dig n) (m : List UInt8) (i : ℕ) : ℕ :=
  digit P (h.Q I q C m).toList i

/-- Secret chain starts `x_q[i]` (Appendix A). -/
def secret (_P : LmotsParams n) (I : Ident) (seed : Dig n) (q i : ℕ) : Dig n := h.prf I seed q i

/-- LM-OTS public key `K = H(I ‖ q ‖ D_PBLC ‖ y_0 ‖ … )` over fully hashed chains (Alg. 1). -/
def pubKey (I : Ident) (seed : Dig n) (q : ℕ) : Dig n :=
  h.Kpk I q ((List.range P.p).map fun i => h.chain I q i 0 (P.w - 1) (P.secret h I seed q i))

/-- LM-OTS signing (Alg. 3) with explicit randomizer `C`. -/
def sign (I : Ident) (seed : Dig n) (q : ℕ) (C : Dig n) (m : List UInt8) : OtsSig n :=
  { typecode := P.typecode, C := C
    y := (List.range P.p).map fun i =>
      h.chain I q i 0 (P.digitsOf h I q C m i) (P.secret h I seed q i) }

/-- Candidate public key (Alg. 4b): `none` on a wrong typecode or wrong number of chain values. -/
def candidate (I : Ident) (q : ℕ) (m : List UInt8) (σ : OtsSig n) : Option (Dig n) :=
  if σ.typecode = P.typecode ∧ σ.y.length = P.p then
    some (h.Kpk I q ((List.range P.p).map fun i =>
      h.chain I q i (P.digitsOf h I q σ.C m i) (P.w - 1 - P.digitsOf h I q σ.C m i) (σ.y.getD i (Dig.zero n))))
  else none

/-- **LM-OTS correctness**: the candidate key of an honest signature is the honest OTS public key. -/
theorem ots_correct (I : Ident) (seed : Dig n) (q : ℕ) (C : Dig n) (m : List UInt8) :
    P.candidate h I q m (P.sign h I seed q C m) = some (P.pubKey h I seed q) := by
  unfold candidate pubKey sign
  simp only [List.length_map, List.length_range, and_self, ite_true]
  congr 2
  apply List.map_congr_left
  intro i hi
  have hi' : i < P.p := List.mem_range.mp hi
  have hget : ((List.range P.p).map fun i =>
      h.chain I q i 0 (P.digitsOf h I q C m i) (P.secret h I seed q i)).getD i (Dig.zero n)
      = h.chain I q i 0 (P.digitsOf h I q C m i) (P.secret h I seed q i) := by
    simp [List.getD_eq_getElem?_getD, hi']
  simp only [hget]
  have ha : P.digitsOf h I q C m i ≤ P.w - 1 := digit_le _ _ _
  have e := h.chain_add I q i (P.digitsOf h I q C m i) (P.w - 1 - P.digitsOf h I q C m i) 0
    (P.secret h I seed q i)
  rw [Nat.zero_add] at e
  rw [← e]
  have e2 : P.digitsOf h I q C m i + (P.w - 1 - P.digitsOf h I q C m i) = P.w - 1 := by omega
  rw [e2]

end LmotsParams
end Wallet.PQ
