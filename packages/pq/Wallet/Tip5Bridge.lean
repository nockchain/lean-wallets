import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import NockchainTx.Tip5Defs
import Wallet.Tip5

/-!
# Bridge between the two Tip5 transcriptions

`NockchainTx.Tip5.hashVarlen` (Tip5Defs, Montgomery helpers, byte `/`,`%`, dense circulant MDS)
equals `Wallet.Tip5.hashVarlen` (plain `* % P`, shifts, rotated MDS row). One lemma per layer.
-/

set_option autoImplicit false

namespace Wallet.Tip5Bridge

open NockchainTx.Tip5 in
theorem prime_eq : NockchainTx.Tip5.prime = Wallet.Tip5.P := rfl

/-! ### constants -/

theorem rc_eq : ∀ i, i < 112 → NockchainTx.Tip5.listAt NockchainTx.Tip5.roundConstants i
    = Wallet.Tip5.roundConstants.getD i 0 * 2 ^ 64 % Wallet.Tip5.P := by decide +kernel

theorem mds_eq : ∀ r, r < 16 → ∀ c, c < 16 →
    NockchainTx.Tip5.listAt NockchainTx.Tip5.mdsFirstColumn ((r + 16 - c) % 16)
      = Wallet.Tip5.mds r c := by decide +kernel

/-! ### s-box -/

theorem R_cube : (Wallet.Tip5.Rinv : ZMod Wallet.Tip5.P) ^ 3 = 1 := by
  have h : Wallet.Tip5.Rinv ^ 3 % Wallet.Tip5.P = 1 % Wallet.Tip5.P := by decide +kernel
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).2 h
  simpa using this

theorem montPow7_eq (a : Nat) : NockchainTx.Tip5.montPow7 a = Wallet.Tip5.pow7 a := by
  have hc := R_cube
  have hi : NockchainTx.Tip5.montInverse = Wallet.Tip5.Rinv := rfl
  simp only [NockchainTx.Tip5.montPow7, NockchainTx.Tip5.montMul, Wallet.Tip5.pow7, hi, prime_eq]
  rw [← ZMod.natCast_eq_natCast_iff']
  simp only [Nat.cast_mul, ZMod.natCast_mod]
  linear_combination ((a : ZMod Wallet.Tip5.P) ^ 7 * ((Wallet.Tip5.Rinv : ZMod Wallet.Tip5.P) ^ 3 + 1)) * hc

theorem lookup_eq (v : Nat) : NockchainTx.Tip5.byteSubstitute v = Wallet.Tip5.lookupLane v := by
  unfold NockchainTx.Tip5.byteSubstitute Wallet.Tip5.lookupLane
  apply List.foldl_ext
  intro acc k _
  have h1 : (v >>> (8 * k)) &&& 255 = v / 2 ^ (8 * k) % 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod (v / 2 ^ (8 * k)) 8
  rw [h1, Nat.shiftLeft_eq]
  rfl

theorem sbox_eq (s : List Nat) : NockchainTx.Tip5.sbox s = Wallet.Tip5.sboxLayer s := by
  unfold NockchainTx.Tip5.sbox Wallet.Tip5.sboxLayer
  apply List.map_congr_left
  intro i _
  simp only [NockchainTx.Tip5.listAt, lookup_eq, montPow7_eq]
  rfl

/-! ### linear layer, round, permutation -/

theorem fold_mod (l : List Nat) (k x : Nat → Nat) (a b : Nat)
    (h : a = b % Wallet.Tip5.P) :
    l.foldl (fun acc c => (acc + k c * x c % Wallet.Tip5.P) % Wallet.Tip5.P) a
      = (l.foldl (fun acc c => acc + k c * x c) b) % Wallet.Tip5.P := by
  induction l generalizing a b with
  | nil => simpa using h
  | cons c l ih =>
    simp only [List.foldl_cons]
    apply ih
    subst h
    exact (Nat.add_mod _ _ _).symm

theorem mds_layer_eq (s : List Nat) : NockchainTx.Tip5.mds s = Wallet.Tip5.linearLayer s := by
  unfold NockchainTx.Tip5.mds Wallet.Tip5.linearLayer
  apply List.map_congr_left
  intro r hr
  have hr' : r < 16 := List.mem_range.1 hr
  have h1 := List.foldl_ext (l := List.range NockchainTx.Tip5.stateSize)
    (f := fun acc column => NockchainTx.Tip5.fieldAdd acc (NockchainTx.Tip5.fieldMul
      (NockchainTx.Tip5.listAt NockchainTx.Tip5.mdsFirstColumn
        ((r + NockchainTx.Tip5.stateSize - column) % NockchainTx.Tip5.stateSize))
      (NockchainTx.Tip5.listAt s column)))
    (g := fun acc column => (acc + Wallet.Tip5.mds r column * s.getD column 0 % Wallet.Tip5.P)
      % Wallet.Tip5.P) (a := 0) (by
    intro acc c hc
    have hc' : c < 16 := List.mem_range.1 hc
    simp only [NockchainTx.Tip5.fieldAdd, NockchainTx.Tip5.fieldMul, NockchainTx.Tip5.listAt,
      prime_eq]
    have := mds_eq r hr' c hc'
    simp only [NockchainTx.Tip5.listAt] at this
    have e : NockchainTx.Tip5.stateSize = 16 := rfl
    rw [e, this])
  rw [h1]
  exact fold_mod (List.range Wallet.Tip5.STATE) (Wallet.Tip5.mds r) (fun c => s.getD c 0) 0 0
    (by simp)

theorem round_eq (r : Nat) (hr : r < 7) (s : List Nat) :
    NockchainTx.Tip5.round r s = Wallet.Tip5.round r s := by
  unfold NockchainTx.Tip5.round Wallet.Tip5.round
  simp only [mds_layer_eq, sbox_eq]
  apply List.map_congr_left
  intro j hj
  have hj' : j < 16 := List.mem_range.1 hj
  have := rc_eq (r * 16 + j) (by omega)
  simp only [NockchainTx.Tip5.fieldAdd, NockchainTx.Tip5.listAt, prime_eq, Wallet.Tip5.rcMont,
    Wallet.Tip5.STATE] at this ⊢
  have e : NockchainTx.Tip5.stateSize = 16 := rfl
  rw [e, this]

theorem permute_eq (s : List Nat) :
    NockchainTx.Tip5.permute s = Wallet.Tip5.permute s := by
  unfold NockchainTx.Tip5.permute Wallet.Tip5.permute
  apply List.foldl_ext
  intro acc r hr
  exact round_eq r (List.mem_range.1 hr) acc

/-! ### sponge -/

theorem permute_length (s : List Nat) : (Wallet.Tip5.permute s).length = 16 := by
  unfold Wallet.Tip5.permute Wallet.Tip5.ROUNDS
  rw [show List.range 7 = List.range 6 ++ [6] from List.range_succ]
  rw [List.foldl_append]
  simp [Wallet.Tip5.round, Wallet.Tip5.STATE]

theorem absorb_eq (s blk : List Nat) (hs : s.length = 16) (hb : blk.length = 10) :
    NockchainTx.Tip5.absorbBlock s blk = Wallet.Tip5.absorbBlock s blk := by
  unfold NockchainTx.Tip5.absorbBlock Wallet.Tip5.absorbBlock
  rw [permute_eq]
  congr 1
  apply List.ext_getElem
  · simp [hs, hb, NockchainTx.Tip5.stateSize, Wallet.Tip5.RATE]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_append,
      NockchainTx.Tip5.listAt, NockchainTx.Tip5.rate, List.getElem_drop, hb]
    by_cases hi : i < 10
    · simp [hi, List.getD_eq_getElem?_getD, hb]
    · have hs' : i < s.length := by simp [NockchainTx.Tip5.stateSize] at h1; omega
      simp [hi, List.getD_eq_getElem?_getD, hs', Wallet.Tip5.RATE]
      congr 1
      omega

theorem sponge_eq (m : Nat) : ∀ (s L : List Nat), s.length = 16 → L.length = 10 * m →
    (List.range m).foldl (fun st b => NockchainTx.Tip5.absorbBlock st
      ((L.drop (b * NockchainTx.Tip5.rate)).take NockchainTx.Tip5.rate)) s
      = Wallet.Tip5.absorbFuel (m + 1) s L := by
  induction m with
  | zero =>
    intro s L _ hL
    have : L = [] := List.length_eq_zero_iff.1 (by simpa using hL)
    subst this
    simp [Wallet.Tip5.absorbFuel]
  | succ m ih =>
    intro s L hs hL
    have hne : L.isEmpty = false := by
      cases L with
      | nil => simp at hL
      | cons _ _ => rfl
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    have h10 : (L.take 10).length = 10 := by simp; omega
    have e0 : (L.drop (0 * NockchainTx.Tip5.rate)).take NockchainTx.Tip5.rate = L.take 10 := by
      simp [NockchainTx.Tip5.rate]
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Wallet.Tip5.absorbFuel, hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [e0, absorb_eq s _ hs h10]
    have hlen : (L.drop 10).length = 10 * m := by simp; omega
    have := ih (Wallet.Tip5.absorbBlock s (L.take 10)) (L.drop 10) (by
      unfold Wallet.Tip5.absorbBlock; exact permute_length _) hlen
    have eR : Wallet.Tip5.RATE = 10 := rfl
    rw [eR, ← this]
    apply List.foldl_ext
    intro a b _
    simp only [NockchainTx.Tip5.rate, List.drop_drop]
    congr 3
    omega

/-! ### padding, digest, hash -/

theorem pad_length (inp : List Nat) :
    (Wallet.Tip5.pad inp).length = 10 * (inp.length / 10 + 1) := by
  simp only [Wallet.Tip5.pad, Wallet.Tip5.RATE, List.length_append, List.length_replicate,
    List.length_singleton]
  omega

theorem pad_getD (inp : List Nat) (i : Nat) : (Wallet.Tip5.pad inp).getD i 0
    = if i < inp.length then inp.getD i 0 else if i = inp.length then 1 else 0 := by
  simp only [Wallet.Tip5.pad, List.getD_eq_getElem?_getD]
  by_cases a : i < inp.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left a]
    simp [a]
  · by_cases b : i = inp.length
    · subst b
      rw [List.getElem?_append_left (by simp), List.getElem?_append_right (le_refl _)]
      simp
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_replicate]
      simp only [a, b, ite_false]
      split_ifs <;> simp
theorem padded_eq (inp : List Nat) :
    (List.range ((inp.length / NockchainTx.Tip5.rate + 1) * NockchainTx.Tip5.rate)).map
      (fun index =>
        if index < inp.length then NockchainTx.Tip5.montify (NockchainTx.Tip5.listAt inp index)
        else if index = inp.length then NockchainTx.Tip5.montOne else 0)
    = (Wallet.Tip5.pad inp).map Wallet.Tip5.montify := by
  apply List.ext_getElem
  · simp [pad_length, NockchainTx.Tip5.rate, Nat.mul_comm]
  · intro i h1 h2
    have h3 : i < (Wallet.Tip5.pad inp).length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [show (Wallet.Tip5.pad inp)[i] = (Wallet.Tip5.pad inp).getD i 0 by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]; rfl, pad_getD]
    have hmf : ∀ x, Wallet.Tip5.montify x = NockchainTx.Tip5.montify x := fun x => by
      simp only [Wallet.Tip5.montify, NockchainTx.Tip5.montify, prime_eq]; rfl
    rw [hmf]
    by_cases a : i < inp.length
    · simp [a, NockchainTx.Tip5.listAt]
    · by_cases b : i = inp.length
      · subst b; simp [NockchainTx.Tip5.montify, NockchainTx.Tip5.montOne, NockchainTx.Tip5.prime]
      · simp [a, b, NockchainTx.Tip5.montify]

theorem demont_eq : NockchainTx.Tip5.demont = Wallet.Tip5.montRed := rfl

theorem hashVarlen_eq (inp : List Nat) :
    NockchainTx.Tip5.hashVarlen inp = Wallet.Tip5.hashVarlen inp := by
  unfold NockchainTx.Tip5.hashVarlen Wallet.Tip5.hashVarlen
  dsimp only
  rw [padded_eq]
  have hl : (((Wallet.Tip5.pad inp).map Wallet.Tip5.montify).length / Wallet.Tip5.RATE + 1)
      = (inp.length / NockchainTx.Tip5.rate + 1) + 1 := by
    simp only [List.length_map, pad_length, Wallet.Tip5.RATE, NockchainTx.Tip5.rate]
    omega
  have key := sponge_eq (inp.length / NockchainTx.Tip5.rate + 1) Wallet.Tip5.initVar
    ((Wallet.Tip5.pad inp).map Wallet.Tip5.montify) (by simp [Wallet.Tip5.initVar, Wallet.Tip5.STATE])
    (by simp [pad_length, NockchainTx.Tip5.rate])
  rw [hl, ← key, Wallet.Tip5.digestOf]
  rfl

theorem hashTen_eq (inp : List Nat) (h : inp.length = 10) :
    NockchainTx.Tip5.hashTen inp = Wallet.Tip5.hash10 inp := by
  unfold NockchainTx.Tip5.hashTen Wallet.Tip5.hash10
  dsimp only
  rw [permute_eq, Wallet.Tip5.digestOf, demont_eq]
  congr 3
  apply List.ext_getElem
  · simp [h, NockchainTx.Tip5.stateSize, Wallet.Tip5.initFixed, Wallet.Tip5.RATE]
  · intro i h1 h2
    have hmf : ∀ x, Wallet.Tip5.montify x = NockchainTx.Tip5.montify x := fun x => by
      simp only [Wallet.Tip5.montify, NockchainTx.Tip5.montify, prime_eq]; rfl
    simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.length_map, h,
      hmf, NockchainTx.Tip5.rate, NockchainTx.Tip5.listAt]
    by_cases hi : i < 10
    · simp [hi, List.getD_eq_getElem?_getD, h]
    · have hi16 : i < 16 := by simpa [NockchainTx.Tip5.stateSize] using h1
      have hi10 : 10 ≤ i := by omega
      have hr : Wallet.Tip5.RATE = 10 := rfl
      simp only [hi, hr, ite_false, List.getElem_drop, Wallet.Tip5.initFixed,
        NockchainTx.Tip5.montOne]
      interval_cases i <;> simp

#print axioms hashVarlen_eq
#print axioms hashTen_eq
#print axioms permute_eq
#print axioms prime_eq
#print axioms rc_eq
#print axioms mds_eq
#print axioms R_cube
#print axioms lookup_eq
#print axioms sbox_eq
#print axioms fold_mod
#print axioms mds_layer_eq
#print axioms round_eq
#print axioms permute_length
#print axioms absorb_eq
#print axioms pad_length
#print axioms pad_getD
#print axioms padded_eq
#print axioms demont_eq
#print axioms sponge_eq
#print axioms montPow7_eq

end Wallet.Tip5Bridge
