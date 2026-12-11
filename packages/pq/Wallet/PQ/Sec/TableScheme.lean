/-
  Wallet.PQ.Sec.TableScheme — the value-function scheme
  (`HV`, `pubKeyV`, `signV`, `leafValV`, `rootV`, `pubV`, `signAtV`, `realV`) with `rfl` bridges to the stage-1
  scheme, the cell byte-reduction lemmas (`u32str_mod` .. `chain_mod`), the PRF table `tabV`, and the hybrid value
  function `hybV`.  Kernel only; no probability.
-/
import Wallet.PQ.Sec.Kinds
set_option autoImplicit false

namespace Wallet.PQ

/-- A value function: `V q i j` is the value at position `j` of chain `i` of leaf `q`. -/
abbrev HV (n : ℕ) := ℕ → ℕ → ℕ → Dig n

/-- The real key's value function. -/
def realV {n : ℕ} (h : LmsHash n) (I : Ident) (seed : Dig n) : HV n :=
  fun q i j => h.chain I q i 0 j (h.prf I seed q i)

namespace LmotsParams
variable {n : ℕ} (P : LmotsParams n) (h : LmsHash n)

def pubKeyV (I : Ident) (V : HV n) (q : ℕ) : Dig n :=
  h.Kpk I q ((List.range P.p).map fun i => V q i (P.w - 1))

def signV (I : Ident) (V : HV n) (q : ℕ) (C : Dig n) (m : List UInt8) : OtsSig n :=
  { typecode := P.typecode, C := C, y := (List.range P.p).map fun i => V q i (P.digitsOf h I q C m i) }

theorem pubKeyV_real (I : Ident) (seed : Dig n) (q : ℕ) :
    P.pubKeyV h I (realV h I seed) q = P.pubKey h I seed q := rfl

theorem signV_real (I : Ident) (seed : Dig n) (q : ℕ) (C : Dig n) (m : List UInt8) :
    P.signV h I (realV h I seed) q C m = P.sign h I seed q C m := rfl
end LmotsParams

namespace LmsParams
variable {n : ℕ} (P : LmsParams n) (h : LmsHash n)

def leafValV (I : Ident) (V : HV n) (q : ℕ) : Dig n := h.leaf I (2 ^ P.h + q) (P.ots.pubKeyV h I V q)

def rootV (I : Ident) (V : HV n) : Dig n := PerfectMerkleTree.merkleRoot (P.leafValV h I V) (P.nodeFn h I) P.h 0

def pubV (I : Ident) (V : HV n) : LmsPub n := ⟨P.typecode, P.ots.typecode, I, P.rootV h I V⟩

def signAtV (I : Ident) (V : HV n) (q : ℕ) (C : Dig n) (m : List UInt8) : LmsSig n :=
  { q := q, ots := P.ots.signV h I V q C m, lmsType := P.typecode
    path := PerfectMerkleTree.authPath (P.leafValV h I V) (P.nodeFn h I) q P.h }

theorem pubV_real (I : Ident) (seed : Dig n) : P.pubV h I (realV h I seed) = P.pub h I seed := rfl

theorem signAtV_real (sk : LmsSec n) (q : ℕ) (C : Dig n) (m : List UInt8) :
    P.signAtV h sk.I (realV h sk.I sk.seed) q C m = P.signAt h sk q C m := rfl

theorem signAtV_C (I : Ident) (V : HV n) (q : ℕ) (C : Dig n) (m : List UInt8) :
    (P.signAtV h I V q C m).ots.C = C := rfl
end LmsParams

theorem honestChain_eq_realV {n : ℕ} (h : LmsHash n) (P : LmsParams n) (sk : LmsSec n) (q i j : ℕ) :
    honestChain h P sk q i j = realV h sk.I sk.seed q i j := rfl

/-! ### Byte reductions -/

theorem u32str_mod (x : ℕ) : u32str (x % 2 ^ 32) = u32str x := by
  have e1 : ((x % 2 ^ 32) >>> 24) % 256 = (x >>> 24) % 256 := by
    simp only [Nat.shiftRight_eq_div_pow]; omega
  have e2 : ((x % 2 ^ 32) >>> 16) % 256 = (x >>> 16) % 256 := by
    simp only [Nat.shiftRight_eq_div_pow]; omega
  have e3 : ((x % 2 ^ 32) >>> 8) % 256 = (x >>> 8) % 256 := by
    simp only [Nat.shiftRight_eq_div_pow]; omega
  have e4 : (x % 2 ^ 32) % 256 = x % 256 := by omega
  simp only [u32str, e1, e2, e3, e4]

theorem u16str_mod (x : ℕ) : u16str (x % 2 ^ 16) = u16str x := by
  have e1 : ((x % 2 ^ 16) >>> 8) % 256 = (x >>> 8) % 256 := by
    simp only [Nat.shiftRight_eq_div_pow]; omega
  have e2 : (x % 2 ^ 16) % 256 = x % 256 := by omega
  simp only [u16str, e1, e2]

namespace LmsHash
variable {n : ℕ} (h : LmsHash n)

theorem F_mod (I : Ident) (q i j : ℕ) (x : Dig n) :
    h.F I q i j x = h.F I (q % 2 ^ 32) (i % 2 ^ 16) j x := by
  simp only [F, u32str_mod, u16str_mod]

theorem prf_mod (I : Ident) (seed : Dig n) (q i : ℕ) :
    h.prf I seed q i = h.prf I seed (q % 2 ^ 32) (i % 2 ^ 16) := by
  simp only [prf, u32str_mod, u16str_mod]

theorem chain_mod (I : Ident) (q i : ℕ) :
    ∀ (k a : ℕ) (x : Dig n), h.chain I q i a k x = h.chain I (q % 2 ^ 32) (i % 2 ^ 16) a k x := by
  intro k
  induction k with
  | zero => intro a x; rfl
  | succ k ih => intro a x; simp only [chain]; rw [ih, F_mod h I q i a x]
end LmsHash

/-- The PRF domain: the `(q mod 2^32, i mod 2^16)` cells. -/
abbrev Cell := Fin (2 ^ 32) × Fin (2 ^ 16)

def cell (q i : ℕ) : Cell :=
  (⟨q % 2 ^ 32, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, ⟨i % 2 ^ 16, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

section Tab
variable {n : ℕ} (h : LmsHash n) (I : Ident)

def tabV (W : Cell → Dig n) : HV n :=
  fun q i j => h.chain I (cell q i).1.val (cell q i).2.val 0 j (W (cell q i))

def prfCells (seed : Dig n) : Cell → Dig n := fun c => h.prf I seed c.1.val c.2.val

theorem tabV_prf (seed : Dig n) : tabV h I (prfCells h I seed) = realV h I seed := by
  funext q i j
  show h.chain I (q % 2 ^ 32) (i % 2 ^ 16) 0 j (h.prf I seed (q % 2 ^ 32) (i % 2 ^ 16)) =
    h.chain I q i 0 j (h.prf I seed q i)
  rw [LmsHash.chain_mod h I q i, LmsHash.prf_mod h I seed q i]
end Tab

theorem cell_inj {n : ℕ} (P : LmsParams n) (hP : P.Valid) (hp16 : P.ots.p ≤ 2 ^ 16) {q q' i i' : ℕ}
    (hq : q < 2 ^ P.h) (hq' : q' < 2 ^ P.h) (hi : i < P.ots.p) (hi' : i' < P.ots.p) :
    cell q i = cell q' i' ↔ q = q' ∧ i = i' := by
  have h25 : 2 ^ P.h ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) hP.2
  have h32 : (2 : ℕ) ^ 25 < 2 ^ 32 := by norm_num
  constructor
  · intro e
    have e1 := congrArg (fun c : Cell => c.1.val) e
    have e2 := congrArg (fun c : Cell => c.2.val) e
    simp only [cell] at e1 e2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
    exact ⟨e1, e2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem two_le_w {n : ℕ} (P : LmsParams n) (hP : P.Valid) : 2 ≤ P.ots.w := by
  have hl : 0 < P.ots.lw := hP.1.2.1
  unfold LmotsParams.w
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ P.ots.lw := Nat.pow_le_pow_right (by norm_num) hl

/-! ### Hybrid value function -/

section Hyb
variable {n : ℕ} (h : LmsHash n) (I : Ident) (W : Cell → Dig n) (c : Cell)

def hybV (s : ℕ) (v : Dig n) : HV n := fun q i j =>
  if cell q i = c then (if s ≤ j then h.chain I c.1.val c.2.val s (j - s) v else Dig.zero n)
  else tabV h I W q i j

theorem hybV_zero {v : Dig n} : hybV h I W c 0 v = tabV h I (Function.update W c v) := by
  funext q i j
  unfold hybV tabV
  by_cases hc : cell q i = c
  · rw [if_pos hc, if_pos (Nat.zero_le _), hc]
    simp
  · rw [if_neg hc, Function.update_of_ne hc]

theorem hybV_succ_agree {s j : ℕ} {x : Dig n} (hj : s + 1 ≤ j) {q i : ℕ} :
    hybV h I W c (s + 1) (h.F I c.1.val c.2.val s x) q i j = hybV h I W c s x q i j := by
  unfold hybV
  by_cases hc : cell q i = c
  · rw [if_pos hc, if_pos hc, if_pos hj, if_pos (by omega)]
    have e : j - s = 1 + (j - (s + 1)) := by omega
    rw [e, LmsHash.chain_add]
    rfl
  · rw [if_neg hc, if_neg hc]

theorem hybV_agree_off {s s' : ℕ} {v v' : Dig n} {q i j : ℕ} (hne : cell q i ≠ c) :
    hybV h I W c s v q i j = hybV h I W c s' v' q i j := by
  unfold hybV
  rw [if_neg hne, if_neg hne]

theorem pubV_hyb_succ {P : LmsParams n} {s : ℕ} {x : Dig n} (hs : s + 1 ≤ P.ots.w - 1) :
    P.pubV h I (hybV h I W c (s + 1) (h.F I c.1.val c.2.val s x)) = P.pubV h I (hybV h I W c s x) := by
  have hk : ∀ q, P.ots.pubKeyV h I (hybV h I W c (s + 1) (h.F I c.1.val c.2.val s x)) q
      = P.ots.pubKeyV h I (hybV h I W c s x) q := by
    intro q
    unfold LmotsParams.pubKeyV
    simp only [hybV_succ_agree h I W c hs]
  have hl : P.leafValV h I (hybV h I W c (s + 1) (h.F I c.1.val c.2.val s x))
      = P.leafValV h I (hybV h I W c s x) := by
    funext q
    unfold LmsParams.leafValV
    rw [hk q]
  simp only [LmsParams.pubV, LmsParams.rootV, hl]
end Hyb

end Wallet.PQ
