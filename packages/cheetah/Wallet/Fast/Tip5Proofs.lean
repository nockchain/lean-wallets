/-
  Wallet/Fast/Tip5Proofs.lean — `Fast.Tip5.hashVarlen xs = Wallet.Tip5.hashVarlen xs` for EVERY `xs : List Nat`.

  No precondition is needed: the spec's `montify` is `x * Rm % P`, which reduces any Nat, and the fast `montify` reduces first
  (`Fp.ofNat`); every later value is below p except the raw lane outputs of `lookupLane` (< 2^64), which `Fp.mul` handles
  because `Fp.mul` is exact mod p for ALL words.  (A precondition `xs[i] < p` is therefore not
  used.)

  Style: per layer (`sbox`, `linear`, round constants), then the round, the permutation and the sponge.  `Rel a l` says the
  word array `a` is the list `l` (as Nats).  No `decide`/`rfl` over the tables: they are the spec lists mapped by `Nat.toUInt64`
  (equal by construction); the only kernel decisions are `all (· < 256)` on the 256-entry byte table and `all (· < 2^64)` on the
  16 MDS entries (small Nat literals).  Core Lean only.
-/
import Wallet.Fast.FieldProofs
import Wallet.Fast.Tip5
set_option autoImplicit false

namespace Wallet.Fast
namespace Tip5
open Wallet.Cheetah (p)

theorem P_eq : Wallet.Tip5.P = p := rfl

/-- The word array `a` represents the Nat list `l`. -/
def Rel (a : State) (l : List Nat) : Prop := a.toList.map UInt64.toNat = l

theorem getD_rel {a : State} {l : List Nat} (h : Rel a l) (i : Nat) : (a.getD i 0).toNat = l.getD i 0 := by
  subst h
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_map, Array.getElem?_toList]
  cases a[i]? <;> simp

/-! ### Tables -/

theorem tab_getD (l : List Nat) (g : Nat → UInt64) (f : Nat → Nat) (hg : ∀ x ∈ l, (g x).toNat = f x)
    (h0 : f 0 = 0) (k : Nat) : (((l.map g).toArray).getD k 0).toNat = f (l.getD k 0) := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  simp only [List.getElem?_toArray, List.getElem?_map]
  cases h : l[k]? with
  | none => simpa using h0.symm
  | some x =>
    have hx : x ∈ l := List.mem_of_getElem? h
    simpa using hg x hx

theorem getD_lt_of_all (l : List Nat) (B : Nat) (h : ∀ x ∈ l, x < B) (hB : 0 < B) (k : Nat) : l.getD k 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => simpa using hB
  | some x => simpa using h x (List.mem_of_getElem? hk)

theorem lookupTable_lt : ∀ x ∈ Wallet.Tip5.lookupTable, x < 256 := by
  have : Wallet.Tip5.lookupTable.all (fun x => decide (x < 256)) = true := by decide +kernel
  simpa [List.all_eq_true] using this

theorem mdsRow0_lt : ∀ x ∈ Wallet.Tip5.mdsRow0, x < 2 ^ 64 := by
  have : Wallet.Tip5.mdsRow0.all (fun x => decide (x < 2 ^ 64)) = true := by decide +kernel
  simpa [List.all_eq_true] using this

theorem toNat_toUInt64 (x : Nat) (h : x < 2 ^ 64) : x.toUInt64.toNat = x := by
  simp only [Nat.toUInt64_eq]
  exact UInt64.toNat_ofNat_of_lt' (by simpa [UInt64.size] using h)

theorem lookupTab_getD (k : Nat) : (lookupTab.getD k 0).toNat = Wallet.Tip5.lookupTable.getD k 0 :=
  tab_getD _ Nat.toUInt64 id (fun x hx => toNat_toUInt64 x (Nat.lt_trans (lookupTable_lt x hx) (by decide))) rfl k

theorem mdsTab_getD (k : Nat) : (mdsTab.getD k 0).toNat = Wallet.Tip5.mdsRow0.getD k 0 :=
  tab_getD _ Nat.toUInt64 id (fun x hx => toNat_toUInt64 x (mdsRow0_lt x hx)) rfl k

theorem rcTab_getD (k : Nat) :
    (rcTab.getD k 0).toNat = (Wallet.Tip5.roundConstants.getD k 0 * 2 ^ 64) % p :=
  tab_getD _ (fun c => Fp.ofNat (c * 2 ^ 64)) (fun c => (c * 2 ^ 64) % p)
    (fun x _ => (Fp.ofNat_refines (x * 2 ^ 64)).1) (by simp) k

theorem rcTab_lt (k : Nat) : (rcTab.getD k 0).toNat < p := by
  rw [rcTab_getD]; exact Nat.mod_lt _ (by decide)

/-! ### lookupLane -/

theorem lookupTable_getD_lt (k : Nat) : Wallet.Tip5.lookupTable.getD k 0 < 256 :=
  getD_lt_of_all _ 256 lookupTable_lt (by decide) k

theorem lookup_step (x : UInt64) (acc : UInt64) (k : Nat) (hk : k < 8) (hacc : acc.toNat < 2 ^ (8 * k)) :
    (acc + (lookupTab.getD (((x >>> (8 * k).toUInt64) &&& 255).toNat) 0) <<< (8 * k).toUInt64).toNat =
      acc.toNat + (Wallet.Tip5.lookupTable.getD ((x.toNat >>> (8 * k)) &&& 255) 0) <<< (8 * k) ∧
    acc.toNat + (Wallet.Tip5.lookupTable.getD ((x.toNat >>> (8 * k)) &&& 255) 0) <<< (8 * k) < 2 ^ (8 * (k + 1)) := by
  have hs : (8 * k).toUInt64.toNat = 8 * k := toNat_toUInt64 _ (by omega)
  have hs64 : (8 * k) % 64 = 8 * k := by omega
  have hidx : ((x >>> (8 * k).toUInt64) &&& 255).toNat = (x.toNat >>> (8 * k)) &&& 255 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hs, hs64]; rfl
  rw [hidx]
  have ht := lookupTab_getD ((x.toNat >>> (8 * k)) &&& 255)
  have hq := lookupTable_getD_lt ((x.toNat >>> (8 * k)) &&& 255)
  generalize Wallet.Tip5.lookupTable.getD ((x.toNat >>> (8 * k)) &&& 255) 0 = q at ht hq
  generalize lookupTab.getD ((x.toNat >>> (8 * k)) &&& 255) 0 = t at ht
  have hw : 2 ^ (8 * k) * 256 ≤ 2 ^ 64 := by
    have : 2 ^ (8 * k) * 2 ^ 8 = 2 ^ (8 * k + 8) := (Nat.pow_add _ _ _).symm
    have h2 : 2 ^ (8 * k + 8) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hw8 : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
    rw [show 8 * (k + 1) = 8 * k + 8 by omega, Nat.pow_add]
  rw [Nat.shiftLeft_eq]
  have hqw : q * 2 ^ (8 * k) ≤ 255 * 2 ^ (8 * k) := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, by omega⟩
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, hs, hs64, ht, Nat.shiftLeft_eq]
  have : q * 2 ^ (8 * k) % 2 ^ 64 = q * 2 ^ (8 * k) := Nat.mod_eq_of_lt (by omega)
  rw [this]
  exact Nat.mod_eq_of_lt (by omega)

theorem lookupLane_fold (x : UInt64) (n : Nat) (hn : n ≤ 8) :
    ((List.range n).foldl
      (fun acc k => acc + (lookupTab.getD (((x >>> (8 * k).toUInt64) &&& 255).toNat) 0) <<< (8 * k).toUInt64) 0).toNat =
    (List.range n).foldl
      (fun acc k => acc + (Wallet.Tip5.lookupTable.getD ((x.toNat >>> (8 * k)) &&& 255) 0) <<< (8 * k)) 0 ∧
    (List.range n).foldl
      (fun acc k => acc + (Wallet.Tip5.lookupTable.getD ((x.toNat >>> (8 * k)) &&& 255) 0) <<< (8 * k)) 0 < 2 ^ (8 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize hacc : List.foldl (fun acc k => acc + (lookupTab.getD (((x >>> (8 * k).toUInt64) &&& 255).toNat) 0) <<<
      (8 * k).toUInt64) 0 (List.range n) = accF at i1
    have := lookup_step x accF n (by omega) (by omega)
    rw [i1] at this
    exact this

theorem lookupLane_refines (x : UInt64) : (lookupLane x).toNat = Wallet.Tip5.lookupLane x.toNat :=
  (lookupLane_fold x 8 (by decide)).1

/-! ### S-box layer -/

theorem pow7_refines (x : UInt64) : (pow7 x).toNat = Wallet.Tip5.pow7 x.toNat := by
  simp only [pow7, Wallet.Tip5.pow7, Fp.toNat_mul, P_eq]

theorem toArray_rel (f : Nat → UInt64) (g : Nat → Nat) (n : Nat) (h : ∀ i, i < n → (f i).toNat = g i) :
    Rel ((List.range n).map f).toArray ((List.range n).map g) := by
  unfold Rel
  rw [List.toList_toArray, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem sboxLayer_refines (s : State) (S : List Nat) (h : Rel s S) :
    Rel (sboxLayer s) (Wallet.Tip5.sboxLayer S) := by
  unfold sboxLayer Wallet.Tip5.sboxLayer
  have := toArray_rel (fun i => if i < 4 then lookupLane (s.getD i 0) else pow7 (s.getD i 0))
    (fun i => if i < Wallet.Tip5.SPLIT then Wallet.Tip5.lookupLane (S.getD i 0) else Wallet.Tip5.pow7 (S.getD i 0)) 16
    (by
      intro i _
      have hs := getD_rel h i
      by_cases hi : i < 4
      · simp only [hi, ite_true, Wallet.Tip5.SPLIT, lookupLane_refines, hs]
      · simp only [hi, ite_false, Wallet.Tip5.SPLIT, pow7_refines, hs])
  exact this

/-! ### Linear layer -/

theorem dot_gen (c v : Nat → UInt64) (M V : Nat → Nat) (js : List Nat)
    (h : ∀ j ∈ js, (c j).toNat = M j ∧ (v j).toNat = V j) (acc : UInt64) (accN : Nat) (ha : acc.toNat = accN % p) :
    (js.foldl (fun a j => Fp.add a (Fp.mul (c j) (v j))) acc).toNat = (js.foldl (fun a j => a + M j * V j) accN) % p := by
  induction js generalizing acc accN with
  | nil => simpa using ha
  | cons j js ih =>
    simp only [List.foldl_cons]
    obtain ⟨hc, hv⟩ := h j (List.mem_cons_self ..)
    apply ih (fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))
    have hacc : acc.toNat < p := by rw [ha]; exact Nat.mod_lt _ (by decide)
    rw [Fp.toNat_add _ _ hacc (Fp.mul_lt _ _), Fp.toNat_mul, hc, hv, ha]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]

theorem mdsC_refines (i j : Nat) : (mdsC i j).toNat = Wallet.Tip5.mds i j :=
  mdsTab_getD ((j + 16 - i % 16) % 16)

theorem getD_map_range (f : Nat → UInt64) (n i : Nat) :
    ((List.range n).map f).toArray.getD i 0 = if i < n then f i else 0 := by
  rw [Array.getD_eq_getD_getElem?]
  simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_range]
  by_cases hi : i < n <;> simp [hi]

theorem linearLayer_getD_lt (s : State) (i : Nat) : ((linearLayer s).getD i 0).toNat < p := by
  unfold linearLayer
  rw [getD_map_range]
  split
  · have := dot_gen (mdsC i) (fun j => s.getD j 0) (fun j => (mdsC i j).toNat) (fun j => (s.getD j 0).toNat)
      (List.range 16) (fun j _ => ⟨rfl, rfl⟩) 0 0 (by simp)
    rw [this]; exact Nat.mod_lt _ (by decide)
  · simp [p]

theorem linearLayer_refines (s : State) (S : List Nat) (h : Rel s S) :
    Rel (linearLayer s) (Wallet.Tip5.linearLayer S) := by
  unfold linearLayer Wallet.Tip5.linearLayer
  apply toArray_rel
  intro i _
  have := dot_gen (mdsC i) (fun j => s.getD j 0) (Wallet.Tip5.mds i) (fun j => S.getD j 0) (List.range 16)
    (fun j _ => ⟨mdsC_refines i j, getD_rel h j⟩) 0 0 (by simp)
  exact this

/-! ### Round, permutation -/

theorem round_refines (i : Nat) (s : State) (S : List Nat) (h : Rel s S) :
    Rel (round i s) (Wallet.Tip5.round i S) := by
  unfold round Wallet.Tip5.round
  have hb := linearLayer_refines _ _ (sboxLayer_refines s S h)
  apply toArray_rel
  intro j _
  have hl := linearLayer_getD_lt (sboxLayer s) j
  rw [Fp.toNat_add _ _ (rcTab_lt _) hl, rcTab_getD, getD_rel hb j]
  simp only [Wallet.Tip5.rcMont, Wallet.Tip5.STATE, P_eq]

theorem permute_refines (s : State) (S : List Nat) (h : Rel s S) :
    Rel (permute s) (Wallet.Tip5.permute S) := by
  unfold permute Wallet.Tip5.permute
  have gen : ∀ (is : List Nat) (st : State) (ST : List Nat), Rel st ST →
      Rel (is.foldl (fun st i => round i st) st) (is.foldl (fun st i => Wallet.Tip5.round i st) ST) := by
    intro is
    induction is with
    | nil => intro st ST hr; exact hr
    | cons i is ih => intro st ST hr; exact ih _ _ (round_refines i st ST hr)
  exact gen _ _ _ h

/-! ### Sponge -/

theorem initVar_rel : Rel initVar Wallet.Tip5.initVar := by
  unfold Rel initVar Wallet.Tip5.initVar
  simp [List.map_replicate, Wallet.Tip5.STATE]

theorem absorbBlock_refines (s : State) (S : List Nat) (blk : List UInt64) (B : List Nat) (h : Rel s S)
    (hb : blk.map UInt64.toNat = B) : Rel (absorbBlock s blk) (Wallet.Tip5.absorbBlock S B) := by
  unfold absorbBlock Wallet.Tip5.absorbBlock
  apply permute_refines
  unfold Rel at *
  rw [List.toList_toArray, List.map_append, hb, ← h, List.map_drop]
  rfl

theorem absorbFuel_refines (n : Nat) : ∀ (s : State) (S : List Nat) (l : List UInt64) (L : List Nat),
    Rel s S → l.map UInt64.toNat = L → Rel (absorbFuel n s l) (Wallet.Tip5.absorbFuel n S L) := by
  induction n with
  | zero => intro s S l L h _; exact h
  | succ n ih =>
    intro s S l L h hl
    subst hl
    simp only [absorbFuel, Wallet.Tip5.absorbFuel, List.isEmpty_map]
    by_cases he : l.isEmpty = true
    · simpa [he] using h
    · simp only [he, Bool.false_eq_true, ite_false]
      apply ih
      · exact absorbBlock_refines s S _ _ h (by rw [List.map_take]; rfl)
      · rw [List.map_drop]; rfl

theorem RATE_eq : Wallet.Tip5.RATE = 10 := rfl
theorem DIGLEN_eq : Wallet.Tip5.DIGLEN = 5 := rfl
theorem RINV_eq : RINV.toNat = Wallet.Tip5.Rinv := rfl

theorem montRed_one (a : UInt64) : (Fp.mul a RINV).toNat = Wallet.Tip5.montRed a.toNat := by
  rw [Fp.toNat_mul, RINV_eq]
  exact congrArg (fun n => a.toNat * Wallet.Tip5.Rinv % n) P_eq.symm

theorem montRed_rel : ∀ m : List UInt64,
    (m.map (fun a => Fp.mul a RINV)).map UInt64.toNat = (m.map UInt64.toNat).map Wallet.Tip5.montRed
  | [] => rfl
  | a :: m => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, montRed_one a, montRed_rel m]

theorem digest_list (l : List UInt64) :
    ((l.take 5).map (fun a => Fp.mul a RINV)).map UInt64.toNat =
      ((l.map UInt64.toNat).take Wallet.Tip5.DIGLEN).map Wallet.Tip5.montRed := by
  rw [DIGLEN_eq, ← List.map_take]
  exact montRed_rel _

theorem digestOf_refines (s : State) (S : List Nat) (h : Rel s S) :
    (digestOf s).map UInt64.toNat = Wallet.Tip5.digestOf S := by
  unfold Rel at h
  rw [← h]
  exact digest_list s.toList

theorem montify_refines (x : Nat) : (montify x).toNat = Wallet.Tip5.montify x := by
  unfold montify Wallet.Tip5.montify
  have h1 : (Fp.ofNat x).toNat = x % p := (Fp.ofNat_refines x).1
  rw [Fp.toNat_mul, h1, toNat_EPS, Wallet.Tip5.Rm_eq, P_eq]
  rw [Nat.mul_mod x, Nat.mul_mod (x % p), Nat.mod_mod]

theorem map_montify_rel : ∀ l : List Nat,
    (l.map montify).map UInt64.toNat = l.map Wallet.Tip5.montify
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.map_cons, List.map_cons, montify_refines x, map_montify_rel l]

theorem blocks_rel (inp : List Nat) :
    ((Wallet.Tip5.pad inp).map montify).map UInt64.toNat = (Wallet.Tip5.pad inp).map Wallet.Tip5.montify :=
  map_montify_rel (Wallet.Tip5.pad inp)

theorem fuel_eq (inp : List Nat) :
    ((Wallet.Tip5.pad inp).map montify).length / 10 + 1 =
      ((Wallet.Tip5.pad inp).map Wallet.Tip5.montify).length / Wallet.Tip5.RATE + 1 := by
  rw [List.length_map, List.length_map, RATE_eq]

theorem hashVarlenW_aux (inp : List Nat) :
    hashVarlenW inp = digestOf (absorbFuel (((Wallet.Tip5.pad inp).map Wallet.Tip5.montify).length / Wallet.Tip5.RATE + 1)
      initVar ((Wallet.Tip5.pad inp).map montify)) := by
  simp only [hashVarlenW]
  rw [← fuel_eq inp]

/-- **Refinement**: the fast Tip5 `hashVarlen` equals the spec on every input list (no precondition). -/
theorem hashVarlen_eq (inp : List Nat) : hashVarlen inp = Wallet.Tip5.hashVarlen inp := by
  unfold hashVarlen
  rw [hashVarlenW_aux]
  simp only [Wallet.Tip5.hashVarlen]
  exact digestOf_refines _ _ (absorbFuel_refines _ _ _ _ _ initVar_rel (blocks_rel inp))

end Tip5
end Wallet.Fast
