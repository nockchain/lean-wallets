/-
  Wallet.PQ.Sec.Digits — the RFC 8554 digit string `Q ‖ Cksm(Q)` (read with `coef`, as computed by `digit`) is
  VCVio's big-endian `wotsFullDigits` of the message digits.
  Consequences: injectivity of the message digits in the n-byte string `Q`, and `wots_fullDigits_incomparable` applies
  to RFC digit strings (`rfcDigits_incomparable`).
-/
import Wallet.PQ.Bytes
import HashSig.SLHDSA.WotsChecksum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Wallet.PQ.Params
set_option autoImplicit false

namespace Wallet.PQ
open SLHDSA.WotsChecksum

theorem toUInt8_toNat (x : ℕ) : x.toUInt8.toNat = x % 256 := by
  simp [Nat.toUInt8]

theorem coef_eq_div_mod (S : List UInt8) (i lw : ℕ) :
    coef S i lw = ((S.getD (i * lw / 8) 0).toNat / 2 ^ (8 - (lw * (i % (8 / lw)) + lw))) % 2 ^ lw := by
  unfold coef
  rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- Reading the 16-bit tail `u16str S` after `n` bytes: digit `k` counted from the top of the 16 bits. -/
theorem coef_tail (Q : List UInt8) (n lw : ℕ) (hQ : Q.length = n) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8)
    (S : ℕ) (hS : S < 65536) (k : ℕ) (hk : k * lw < 16) :
    coef (Q ++ u16str S) (n * (8 / lw) + k) lw = S / 2 ^ (16 - lw * (k + 1)) % 2 ^ lw := by
  have e1 : (n * (8 / lw) + k) * lw / 8 = n + k * lw / 8 := by
    rcases hlw with rfl | rfl | rfl | rfl <;> omega
  have e2 : (n * (8 / lw) + k) % (8 / lw) = k % (8 / lw) := by
    rcases hlw with rfl | rfl | rfl | rfl <;> omega
  rw [coef_eq_div_mod, e1, e2]
  have e3 : (Q ++ u16str S).getD (n + k * lw / 8) 0 = (u16str S).getD (k * lw / 8) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, hQ]
  rw [e3]
  have hk16 : k < 16 := by rcases hlw with rfl | rfl | rfl | rfl <;> omega
  rcases hlw with rfl | rfl | rfl | rfl <;> (interval_cases k <;> simp [u16str, toUInt8_toNat, Nat.shiftRight_eq_div_pow] <;> omega)

/-! ### Per-byte injectivity of `coef` -/

theorem coef_byte (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) (Q : List UInt8) (k j : ℕ) (hj : j < 8 / lw) :
    coef Q (k * (8 / lw) + j) lw = (Q.getD k 0).toNat / 2 ^ (8 - (lw * j + lw)) % 2 ^ lw := by
  have e1 : (k * (8 / lw) + j) * lw / 8 = k := by
    rcases hlw with rfl | rfl | rfl | rfl <;> omega
  have e2 : (k * (8 / lw) + j) % (8 / lw) = j := by
    rcases hlw with rfl | rfl | rfl | rfl <;> omega
  rw [coef_eq_div_mod, e1, e2]

theorem byte_ext (lw : ℕ) (hlw : lw = 1 ∨ lw = 2 ∨ lw = 4 ∨ lw = 8) (b b' : ℕ) (hb : b < 256) (hb' : b' < 256)
    (h : ∀ j, j < 8 / lw → b / 2 ^ (8 - (lw * j + lw)) % 2 ^ lw = b' / 2 ^ (8 - (lw * j + lw)) % 2 ^ lw) :
    b = b' := by
  rcases hlw with rfl | rfl | rfl | rfl
  · have h0 : b / 128 % 2 = b' / 128 % 2 := h 0 (by norm_num)
    have h1 : b / 64 % 2 = b' / 64 % 2 := h 1 (by norm_num)
    have h2 : b / 32 % 2 = b' / 32 % 2 := h 2 (by norm_num)
    have h3 : b / 16 % 2 = b' / 16 % 2 := h 3 (by norm_num)
    have h4 : b / 8 % 2 = b' / 8 % 2 := h 4 (by norm_num)
    have h5 : b / 4 % 2 = b' / 4 % 2 := h 5 (by norm_num)
    have h6 : b / 2 % 2 = b' / 2 % 2 := h 6 (by norm_num)
    have h7 : b / 1 % 2 = b' / 1 % 2 := h 7 (by norm_num)
    omega
  · have h0 : b / 64 % 4 = b' / 64 % 4 := h 0 (by norm_num)
    have h1 : b / 16 % 4 = b' / 16 % 4 := h 1 (by norm_num)
    have h2 : b / 4 % 4 = b' / 4 % 4 := h 2 (by norm_num)
    have h3 : b / 1 % 4 = b' / 1 % 4 := h 3 (by norm_num)
    omega
  · have h0 : b / 16 % 16 = b' / 16 % 16 := h 0 (by norm_num)
    have h1 : b / 1 % 16 = b' / 1 % 16 := h 1 (by norm_num)
    omega
  · have h0 : b / 1 % 256 = b' / 1 % 256 := h 0 (by norm_num)
    omega

/-! ### Parameter facts -/

namespace LmotsParams
variable {n : ℕ} (P : LmotsParams n)

/-- The message digits `coef(Q, i, lw)`, `i < u`. -/
def msgDigits (Q : List UInt8) : List ℕ := (List.range P.u).map fun i => coef Q i P.lw

/-- The RFC digit string `a_0 … a_{p-1}` of `Q ‖ Cksm(Q)`. -/
def rfcDigits (Q : List UInt8) : List ℕ := (List.range P.p).map (digit P Q)

/-- The checksum sum `Σ_{i<u} (2^lw − 1 − coef(Q,i,lw))` (before the shift). -/
def ckSum (Q : List UInt8) : ℕ :=
  (List.range P.u).foldl (fun s i => s + (2 ^ P.lw - 1 - coef Q i P.lw)) 0

theorem lw_cases (hV : P.Valid) : P.lw = 1 ∨ P.lw = 2 ∨ P.lw = 4 ∨ P.lw = 8 := by
  obtain ⟨_, hpos, hdvd, _⟩ := hV
  have hle : P.lw ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
  generalize P.lw = l at hpos hdvd hle ⊢
  interval_cases l <;> simp_all <;> omega

theorem u_eq (hV : P.Valid) : P.u = n * (8 / P.lw) := by
  rcases P.lw_cases hV with h | h | h | h <;> simp only [LmotsParams.u, h] <;> omega

theorem idx_lt (hV : P.Valid) (i : ℕ) (hi : i < P.u) : i * P.lw / 8 < n := by
  have hu := P.u_eq hV
  rcases P.lw_cases hV with h | h | h | h <;> (rw [h] at hu ⊢; omega)

theorem w_eq : P.w = 2 ^ P.lw := rfl

theorem ls_add (hV : P.Valid) : P.ls + P.lw * P.v = 16 := by
  obtain ⟨_, _, _, _, h5⟩ := hV
  unfold LmotsParams.ls
  rw [Nat.mul_comm P.lw P.v]
  omega

theorem numeric_cond (hV : P.Valid) : P.u * (P.w - 1) < P.w ^ P.v := by
  obtain ⟨_, _, _, h4, _⟩ := hV
  rw [w_eq, ← pow_mul, Nat.mul_comm P.lw P.v]
  exact h4

theorem msgDigits_length (Q : List UInt8) : (P.msgDigits Q).length = P.u := by simp [msgDigits]

theorem msgDigits_lt (Q : List UInt8) : ∀ d ∈ P.msgDigits Q, d < P.w := by
  intro d hd
  simp only [msgDigits, List.mem_map, List.mem_range] at hd
  obtain ⟨i, _, rfl⟩ := hd
  exact coef_lt _ _ _

theorem foldl_add_map (f : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun s i => s + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, Nat.add_assoc]

theorem ckSum_eq (Q : List UInt8) : P.ckSum Q = wotsChecksumValue P.w (P.msgDigits Q) := by
  unfold ckSum msgDigits wotsChecksumValue
  rw [foldl_add_map, List.map_map, Nat.zero_add]
  rfl

theorem ckSum_lt (hV : P.Valid) (Q : List UInt8) : P.ckSum Q < 2 ^ (P.lw * P.v) := by
  have h1 : P.ckSum Q ≤ P.u * (P.w - 1) := by
    rw [ckSum_eq]
    exact wotsChecksumValue_le (P.msgDigits_length Q) (P.msgDigits_lt Q)
  obtain ⟨_, _, _, h4, _⟩ := hV
  rw [Nat.mul_comm P.lw P.v]
  omega

theorem cksm_eq (hV : P.Valid) (Q : List UInt8) : cksm P Q = P.ckSum Q * 2 ^ P.ls := by
  unfold cksm
  rw [Nat.shiftLeft_eq]
  apply Nat.mod_eq_of_lt
  have h1 := Nat.mul_lt_mul_of_pos_right (P.ckSum_lt hV Q) (Nat.two_pow_pos P.ls)
  rw [← pow_add, Nat.add_comm, P.ls_add hV] at h1
  exact lt_of_lt_of_eq h1 (by norm_num)

theorem digit_msg (hV : P.Valid) (Q : List UInt8) (hQ : Q.length = n) (i : ℕ) (hi : i < P.u) :
    digit P Q i = coef Q i P.lw := by
  unfold digit coef
  have h := P.idx_lt hV i hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hQ, h]

theorem digitsOfBaseW_eq_map (c w len : ℕ) :
    digitsOfBaseW c w len = (List.range len).map (fun k => c / w ^ (len - 1 - k) % w) := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [digitsOfBaseW]
    rw [ih]
    congr 1
    apply List.map_congr_left
    intro k _
    show c / w ^ (len - 1 - k) % w = c / w ^ (len + 1 - 1 - (k + 1)) % w
    rw [show len + 1 - 1 - (k + 1) = len - 1 - k by omega]

theorem digit_ck (hV : P.Valid) (Q : List UInt8) (hQ : Q.length = n) (k : ℕ) (hk : k < P.v) :
    digit P Q (P.u + k) = P.ckSum Q / P.w ^ (P.v - 1 - k) % P.w := by
  unfold digit
  rw [P.u_eq hV]
  have hc := P.ls_add hV
  have hS : cksm P Q < 65536 := by
    rw [cksm_eq P hV]
    have h1 := Nat.mul_lt_mul_of_pos_right (P.ckSum_lt hV Q) (Nat.two_pow_pos P.ls)
    rw [← pow_add, Nat.add_comm, hc] at h1
    exact lt_of_lt_of_eq h1 (by norm_num)
  have hkl : k * P.lw < 16 := by
    have : P.lw * (k + 1) ≤ P.lw * P.v := Nat.mul_le_mul_left _ hk
    have : P.lw * k + P.lw = P.lw * (k + 1) := by ring
    have : k * P.lw = P.lw * k := Nat.mul_comm _ _
    have : P.v * P.lw ≤ 16 := hV.2.2.2.2
    have : 0 < P.lw := hV.2.1
    have : P.v * P.lw = P.lw * P.v := Nat.mul_comm _ _
    omega
  rw [coef_tail Q n P.lw hQ (P.lw_cases hV) _ hS k hkl, cksm_eq P hV]
  have e : 16 - P.lw * (k + 1) = P.ls + P.lw * (P.v - 1 - k) := by
    have h1 : P.lw * (P.v - 1 - k) + P.lw * (k + 1) = P.lw * P.v := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  rw [e, pow_add, Nat.mul_comm (P.ckSum Q), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _), w_eq, ← pow_mul]

/-- **`rfcDigits_eq_wotsFullDigits`** — the RFC 8554 digit string of `Q ‖ Cksm(Q)` (read by `coef`, as in `digit`)
equals VCVio's big-endian `wotsFullDigits` of the message digits `coef(Q,i,lw)`, with `l₁ = u` message digits and
`l₂ = v` checksum digits; valid parameters give `u·(w−1) < w^v` (`numeric_cond`), the side condition of
`wots_fullDigits_incomparable`. -/
theorem rfcDigits_eq_wotsFullDigits (hV : P.Valid) (Q : List UInt8) (hQ : Q.length = n) :
    P.rfcDigits Q = wotsFullDigits (P.msgDigits Q) P.w P.u P.v := by
  unfold rfcDigits wotsFullDigits
  have hp : P.p = P.u + P.v := rfl
  rw [hp, List.range_add, List.map_append, List.map_map, ← P.ckSum_eq Q, digitsOfBaseW_eq_map]
  congr 1
  · unfold msgDigits
    apply List.map_congr_left
    intro i hi
    exact P.digit_msg hV Q hQ i (List.mem_range.mp hi)
  · apply List.map_congr_left
    intro k hk
    exact P.digit_ck hV Q hQ k (List.mem_range.mp hk)

/-! ### Injectivity of the message digits -/

theorem msgDigits_injective (hV : P.Valid) (Q Q' : List UInt8) (hQ : Q.length = n) (hQ' : Q'.length = n)
    (h : P.msgDigits Q = P.msgDigits Q') : Q = Q' := by
  have hc : ∀ i, i < P.u → coef Q i P.lw = coef Q' i P.lw := by
    intro i hi
    have := congrArg (fun l => l[i]?) h
    simpa [msgDigits, hi] using this
  have hu := P.u_eq hV
  have hlw := P.lw_cases hV
  apply List.ext_getElem (hQ.trans hQ'.symm)
  intro k hk hk'
  have hkn : k < n := by omega
  have hbyte : (Q.getD k 0).toNat = (Q'.getD k 0).toNat := by
    apply byte_ext P.lw hlw
    · exact (Q.getD k 0).toNat_lt
    · exact (Q'.getD k 0).toNat_lt
    · intro j hj
      have hlt : k * (8 / P.lw) + j < P.u := by
        have h1 := Nat.mul_le_mul_right (8 / P.lw) (Nat.succ_le_of_lt hkn)
        rw [Nat.succ_mul] at h1
        omega
      have := hc _ hlt
      rwa [coef_byte P.lw hlw Q k j hj, coef_byte P.lw hlw Q' k j hj] at this
  have e1 : Q.getD k 0 = Q[k] := by simp [List.getD_eq_getElem?_getD, hk]
  have e2 : Q'.getD k 0 = Q'[k] := by simp [List.getD_eq_getElem?_getD, hk']
  rw [e1, e2] at hbyte
  exact UInt8.toNat_inj.mp hbyte

/-! ### Positions where the digit strings differ -/

theorem exists_lt_of_not_forall₂ {l l' : List ℕ} (hlen : l.length = l'.length) (h : ¬ List.Forall₂ (· ≤ ·) l l') :
    ∃ i, ∃ (hi : i < l.length) (hi' : i < l'.length), l'[i] < l[i] := by
  by_contra hcon
  push_neg at hcon
  apply h
  rw [List.forall₂_iff_get]
  refine ⟨hlen, fun i h1 h2 => ?_⟩
  exact hcon i h1 h2

theorem rfcDigits_length (Q : List UInt8) : (P.rfcDigits Q).length = P.p := by simp [rfcDigits]

/-- `wots_fullDigits_incomparable` for RFC digit strings of two different `n`-byte strings. -/
theorem rfcDigits_incomparable (hV : P.Valid) (Q Q' : List UInt8) (hQ : Q.length = n) (hQ' : Q'.length = n)
    (hne : Q ≠ Q') :
    ¬ List.Forall₂ (· ≤ ·) (P.rfcDigits Q) (P.rfcDigits Q') ∧
      ¬ List.Forall₂ (· ≤ ·) (P.rfcDigits Q') (P.rfcDigits Q) := by
  rw [P.rfcDigits_eq_wotsFullDigits hV Q hQ, P.rfcDigits_eq_wotsFullDigits hV Q' hQ']
  exact wots_fullDigits_incomparable (P.msgDigits_length Q) (P.msgDigits_length Q')
    (P.msgDigits_lt Q) (P.msgDigits_lt Q') (P.numeric_cond hV)
    (fun h => hne (P.msgDigits_injective hV Q Q' hQ hQ' h))

/-- For different digests, some chain position has a strictly smaller digit for `Q'` than for `Q`
(and, symmetrically, the other way: apply with the arguments swapped). -/
theorem exists_digit_lt (hV : P.Valid) (Q Q' : List UInt8) (hQ : Q.length = n) (hQ' : Q'.length = n)
    (hne : Q ≠ Q') : ∃ i, i < P.p ∧ digit P Q' i < digit P Q i := by
  have h := (P.rfcDigits_incomparable hV Q Q' hQ hQ' hne).1
  obtain ⟨i, hi, hi', hlt⟩ := exists_lt_of_not_forall₂
    (by simp [rfcDigits_length]) h
  refine ⟨i, by simpa [rfcDigits_length] using hi, ?_⟩
  simpa [rfcDigits] using hlt

/-- Some digit is strictly below the top value `w − 1` (the checksum digits are all `0` if every message digit is
`w − 1`, and `w ≥ 2`). -/
theorem exists_digit_lt_top (hV : P.Valid) (Q : List UInt8) (hQ : Q.length = n) :
    ∃ i, i < P.p ∧ digit P Q i < P.w - 1 := by
  by_contra hcon
  push_neg at hcon
  have hw2 : 2 ≤ P.w := by
    have hpos := hV.2.1
    rw [w_eq]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ P.lw := Nat.pow_le_pow_right (by norm_num) hpos
  have hvpos : 0 < P.v := by
    by_contra hv0
    have hv : P.v = 0 := by omega
    have h := P.numeric_cond hV
    rw [hv] at h
    have hu : 0 < P.u := by
      rw [P.u_eq hV]
      have hn := hV.1
      have : 0 < 8 / P.lw := by
        have := P.lw_cases hV
        rcases this with h | h | h | h <;> rw [h] <;> norm_num
      exact Nat.mul_pos hn this
    have : 0 < P.u * (P.w - 1) := Nat.mul_pos hu (by omega)
    simp at h
    omega
  have hmsg : ∀ i, i < P.u → coef Q i P.lw = P.w - 1 := by
    intro i hi
    have h1 := hcon i (by have : P.p = P.u + P.v := rfl; omega)
    rw [P.digit_msg hV Q hQ i hi] at h1
    have := coef_le Q i P.lw
    have h3 : P.w - 1 = 2 ^ P.lw - 1 := rfl
    omega
  have hck : P.ckSum Q = 0 := by
    rw [ckSum_eq]
    unfold wotsChecksumValue msgDigits
    apply List.sum_eq_zero
    intro x hx
    simp only [List.map_map, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp [Function.comp, hmsg i hi]
  have h1 := hcon (P.u + (P.v - 1)) (by have : P.p = P.u + P.v := rfl; omega)
  rw [P.digit_ck hV Q hQ (P.v - 1) (by omega), hck] at h1
  simp at h1
  omega

end LmotsParams
end Wallet.PQ
