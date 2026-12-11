/-
  Wallet/Keys/Theorems.lean — kernel theorems for the key-derivation spec, std3 axioms only.
  The hashes are plain functions (no PRF / secrecy claim); the only hash fact used is `(sha256 l).length = 32`.

  (a) `bip39_iff`          : `mnemonicToEntropyW ws = some e ↔ entropyToWords e = some ws`   (checksum correctness)
      `bip39_roundtrip`    : `entropyToWords e = some ws → mnemonicToEntropyW ws = some e`
      `bip39_accept_sound` : acceptance ⇒ the words are the encoding of the recovered entropy, in particular the checksum matches
  (b) `derivePath_det`, `fromSeed_det`, `toSeed_det`: determinism, definitional.
  (c) `derivePath_append`  : `derivePath (p₁ ++ p₂) k = (derivePath p₁ k).bind (derivePath p₂)`  (Option-monad composition)
  (d) `fromSeed_prv_lt`, `derivePrivate_valid`, `derive_valid`, `derivePath_valid`, `derivePublic_valid`.
-/
import Wallet.Keys.Bip39
import Wallet.Keys.Slip10
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
set_option autoImplicit false

namespace Wallet.Keys

/-! ### byte / number lemmas -/

theorem ofBE_append_single (l : Bytes) (b : UInt8) : ofBE (l ++ [b]) = ofBE l * 256 + b.toNat := by
  simp [ofBE, List.foldl_append]

theorem ofBE_toBE (w x : Nat) : ofBE (toBE w x) = x % 256 ^ w := by
  induction w generalizing x with
  | zero => simp [toBE, ofBE, Nat.mod_one]
  | succ w ih =>
    have h1 : (UInt8.ofNat (x % 256)).toNat = x % 256 := by
      first
        | simp
        | exact UInt8.toNat_ofNat' ..
        | simp [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat]
    simp only [toBE, ofBE_append_single, ih, h1]
    rw [pow_succ, Nat.mul_comm (256 ^ w) 256, Nat.mod_mul]
    ring

theorem toBE_ofBE (l : Bytes) : toBE l.length (ofBE l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    have h1 : (ofBE l * 256 + b.toNat) / 256 = ofBE l := by omega
    have h2 : (ofBE l * 256 + b.toNat) % 256 = b.toNat := by omega
    simp only [ofBE_append_single, List.length_append, List.length_singleton, toBE, h1, h2, ih]
    simp [UInt8.ofNat_toNat]

theorem ofBE_lt (l : Bytes) : ofBE l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [ofBE]
  | append_singleton l b ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    rw [ofBE_append_single, List.length_append, List.length_singleton, pow_succ]
    nlinarith

theorem sha256_length (l : Bytes) : (sha256 l).length = 32 := by
  have := VCVio.Algorithms.Sha2.sha256_size (toBA l)
  unfold sha256
  rw [Array.length_toList]
  exact this

theorem checksum_lt (e : Bytes) (h : Bip39.csBits e.length ≤ 256) : Bip39.checksum e < 2 ^ Bip39.csBits e.length := by
  unfold Bip39.checksum
  have h1 := ofBE_lt (sha256 e)
  rw [sha256_length] at h1
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' h]
  calc ofBE (sha256 e) < 256 ^ 32 := h1
    _ = 2 ^ 256 := by norm_num

theorem pow_eq (N L cs : Nat) (h : 11 * N = 8 * L + cs) : 2048 ^ N = 256 ^ L * 2 ^ cs := by
  rw [show (2048 : Nat) = 2 ^ 11 by norm_num, show (256 : Nat) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
  rw [h]

/-! ### index packing -/

open Bip39 in
theorem idxs_length (n f : Nat) : (idxs n f).length = n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp [idxs, ih]

open Bip39 in
theorem idxs_lt (n f : Nat) : ∀ x ∈ idxs n f, x < 2048 := by
  induction n generalizing f with
  | zero => simp [idxs]
  | succ n ih =>
    intro x hx
    simp only [idxs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih _ x hx
    · exact Nat.mod_lt _ (by norm_num)

open Bip39 in
theorem fold_idxs (n f : Nat) :
    (idxs n f).foldl (fun acc i => acc * 2048 + i) 0 = f % 2048 ^ n := by
  induction n generalizing f with
  | zero => simp [idxs, Nat.mod_one]
  | succ n ih =>
    simp only [idxs, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    rw [pow_succ, Nat.mul_comm (2048 ^ n) 2048, Nat.mod_mul]
    ring

open Bip39 in
theorem idxs_fold (l : List Nat) (h : ∀ x ∈ l, x < 2048) :
    idxs l.length (l.foldl (fun acc i => acc * 2048 + i) 0) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    have hx : x < 2048 := h x (by simp)
    have hl : ∀ y ∈ l, y < 2048 := fun y hy => h y (by simp [hy])
    simp only [List.length_append, List.length_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, idxs]
    have h1 : ((l.foldl (fun acc i => acc * 2048 + i) 0) * 2048 + x) / 2048 = l.foldl (fun acc i => acc * 2048 + i) 0 := by omega
    have h2 : ((l.foldl (fun acc i => acc * 2048 + i) 0) * 2048 + x) % 2048 = x := by omega
    rw [h1, h2, ih hl]

theorem fold_lt (l : List Nat) (h : ∀ x ∈ l, x < 2048) :
    l.foldl (fun acc i => acc * 2048 + i) 0 < 2048 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    have hx : x < 2048 := h x (by simp)
    have hl : ∀ y ∈ l, y < 2048 := fun y hy => h y (by simp [hy])
    have := ih hl
    simp only [List.length_append, List.length_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    omega

/-! ### the word list -/

theorem wordList_length : wordList.length = 2048 := by decide +kernel

/-- The list is strictly increasing (2047 adjacent string comparisons, kernel `decide`). -/
theorem wordList_chain : List.IsChain (· < ·) wordList := by decide +kernel

theorem wordList_nodup : wordList.Nodup := by
  haveI : Trans (α := String) (· < ·) (· < ·) (· < ·) := ⟨String.lt_trans⟩
  haveI : Std.Irrefl (α := String) (· < ·) := ⟨String.lt_irrefl⟩
  exact (List.isChain_iff_pairwise.mp wordList_chain).nodup

theorem idxOf_some (w : String) : ∀ (l : List String) (k j : Nat), Bip39.idxOf w l k = some j →
    k ≤ j ∧ j - k < l.length ∧ l.getD (j - k) "" = w := by
  intro l
  induction l with
  | nil => intro k j h; simp [Bip39.idxOf] at h
  | cons x xs ih =>
    intro k j h
    unfold Bip39.idxOf at h
    by_cases hw : w = x
    · rw [if_pos hw] at h
      obtain rfl : k = j := Option.some.inj h
      simp [hw]
    · rw [if_neg hw] at h
      obtain ⟨h1, h2, h3⟩ := ih (k + 1) j h
      refine ⟨by omega, by simp; omega, ?_⟩
      have : j - k = (j - (k + 1)) + 1 := by omega
      rw [this, List.getD_cons_succ]
      exact h3

theorem idxOf_self : ∀ (l : List String), l.Nodup → ∀ (m : Nat), m < l.length → ∀ k,
    Bip39.idxOf (l.getD m "") l k = some (k + m) := by
  intro l
  induction l with
  | nil => intro _ m hm; simp at hm
  | cons x xs ih =>
    intro hnd m hm k
    rw [List.nodup_cons] at hnd
    cases m with
    | zero => simp [Bip39.idxOf]
    | succ m' =>
      have hm' : m' < xs.length := by simpa using hm
      have hne : xs.getD m' "" ≠ x := by
        intro heq
        apply hnd.1
        rw [← heq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm']
        simp only [Option.getD_some]
        exact List.getElem_mem hm'
      rw [List.getD_cons_succ]
      unfold Bip39.idxOf
      rw [if_neg hne, ih hnd.2 m' hm' (k + 1)]
      congr 1
      omega

theorem wordIndex_wordAt (i : Nat) (h : i < 2048) : Bip39.wordIndex (Bip39.wordAt i) = some i := by
  have := idxOf_self wordList wordList_nodup i (by rw [wordList_length]; exact h) 0
  simpa [Bip39.wordIndex, Bip39.wordAt] using this

theorem wordAt_wordIndex (w : String) (i : Nat) (h : Bip39.wordIndex w = some i) :
    Bip39.wordAt i = w ∧ i < 2048 := by
  obtain ⟨_, h2, h3⟩ := idxOf_some w wordList 0 i h
  rw [wordList_length] at h2
  exact ⟨by simpa [Bip39.wordAt] using h3, by omega⟩

theorem mapM_wordAt (is : List Nat) (h : ∀ x ∈ is, x < 2048) :
    (is.map Bip39.wordAt).mapM Bip39.wordIndex = some is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons, List.mapM_cons, wordIndex_wordAt i (h i (by simp)),
      ih (fun x hx => h x (by simp [hx]))]
    rfl

theorem mapM_inv : ∀ (ws : List String) (is : List Nat), ws.mapM Bip39.wordIndex = some is →
    is.length = ws.length ∧ ws = is.map Bip39.wordAt ∧ ∀ x ∈ is, x < 2048 := by
  intro ws
  induction ws with
  | nil =>
    intro is h
    obtain rfl : [] = is := Option.some.inj h
    simp
  | cons w ws ih =>
    intro is h
    rw [List.mapM_cons] at h
    cases hw : Bip39.wordIndex w with
    | none => rw [hw] at h; simp at h
    | some i =>
      rw [hw] at h
      cases hr : ws.mapM Bip39.wordIndex with
      | none => rw [hr] at h; simp at h
      | some is' =>
        rw [hr] at h
        obtain rfl : i :: is' = is := Option.some.inj h
        obtain ⟨a, b, c⟩ := ih is' hr
        obtain ⟨d, e⟩ := wordAt_wordIndex w i hw
        refine ⟨by simp [a], by simp [b, d], ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact e
        · exact c x hx

/-! ### BIP-39 parameters -/

theorem params_of_len (L : Nat) (h : Bip39.validLen L = true) :
    (12 ≤ (8 * L + L / 4) / 11 ∧ (8 * L + L / 4) / 11 ≤ 24 ∧ (8 * L + L / 4) / 11 % 3 = 0) ∧
    (8 * L + L / 4) / 11 / 3 = L / 4 ∧ (11 * ((8 * L + L / 4) / 11) - L / 4) / 8 = L ∧
    11 * ((8 * L + L / 4) / 11) = 8 * L + L / 4 ∧ L / 4 ≤ 256 := by
  simp only [Bip39.validLen, decide_eq_true_eq] at h
  obtain rfl | rfl | rfl | rfl | rfl : L = 16 ∨ L = 20 ∨ L = 24 ∨ L = 28 ∨ L = 32 := by omega
  all_goals decide

theorem params_of_count (n : Nat) (h1 : 12 ≤ n) (h2 : n ≤ 24) (h3 : n % 3 = 0) :
    Bip39.validLen ((11 * n - n / 3) / 8) = true ∧
    (8 * ((11 * n - n / 3) / 8) + ((11 * n - n / 3) / 8) / 4) / 11 = n ∧
    ((11 * n - n / 3) / 8) / 4 = n / 3 ∧ 8 * ((11 * n - n / 3) / 8) + n / 3 = 11 * n := by
  obtain rfl | rfl | rfl | rfl | rfl : n = 12 ∨ n = 15 ∨ n = 18 ∨ n = 21 ∨ n = 24 := by omega
  all_goals decide

/-! ### (a) checksum correctness -/

theorem bip39_roundtrip (e : Bytes) (ws : List String) (h : Bip39.entropyToWords e = some ws) :
    Bip39.mnemonicToEntropyW ws = some e := by
  unfold Bip39.entropyToWords at h
  split at h
  · rename_i hv
    obtain ⟨⟨hn1, hn2, hn3⟩, hcs, hEB, hN11, hc256⟩ := params_of_len e.length hv
    obtain rfl := Option.some.inj h
    simp only [Bip39.csBits] at *
    generalize hN : (8 * e.length + e.length / 4) / 11 = N at *
    have hc : Bip39.checksum e < 2 ^ (e.length / 4) := checksum_lt e hc256
    have hE := ofBE_lt e
    have hfull : Bip39.fullOf e = ofBE e * 2 ^ (e.length / 4) + Bip39.checksum e := rfl
    have hlt : Bip39.fullOf e < 2048 ^ N := by
      rw [pow_eq N e.length (e.length / 4) hN11, hfull]
      have : (ofBE e + 1) * 2 ^ (e.length / 4) ≤ 256 ^ e.length * 2 ^ (e.length / 4) :=
        Nat.mul_le_mul_right _ hE
      nlinarith
    have hdiv : Bip39.fullOf e / 2 ^ (e.length / 4) = ofBE e := by
      rw [hfull, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hc]; simp
    have hmod : Bip39.fullOf e % 2 ^ (e.length / 4) = Bip39.checksum e := by
      rw [hfull, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    unfold Bip39.mnemonicToEntropyW
    simp only [List.length_map, idxs_length, hn1, hn2, hn3, and_self, if_true]
    rw [mapM_wordAt _ (idxs_lt _ _)]
    simp only [fold_idxs, Nat.mod_eq_of_lt hlt, hcs, hEB, hdiv, toBE_ofBE, hmod]
    rw [if_pos]
    rfl
  · simp at h

theorem bip39_accept_sound (ws : List String) (e : Bytes) (h : Bip39.mnemonicToEntropyW ws = some e) :
    Bip39.entropyToWords e = some ws := by
  unfold Bip39.mnemonicToEntropyW at h
  split at h
  · rename_i hg
    obtain ⟨hn1, hn2, hn3⟩ := hg
    cases hm : ws.mapM Bip39.wordIndex with
    | none => rw [hm] at h; simp at h
    | some is =>
      rw [hm] at h
      obtain ⟨hil, hws, hlt⟩ := mapM_inv ws is hm
      simp only at h
      split at h
      · rename_i hc
        obtain rfl := Option.some.inj h
        obtain ⟨hv, hN, h4, h8⟩ := params_of_count ws.length hn1 hn2 hn3
        generalize hn : ws.length = n at *
        generalize hL : (11 * n - n / 3) / 8 = L at *
        generalize hfull : is.foldl (fun acc i => acc * 2048 + i) 0 = full at *
        have hfl : full < 2048 ^ n := by rw [← hfull, ← hil]; exact fold_lt is hlt
        have hlen : (toBE L (full / 2 ^ (n / 3))).length = L := toBE_length _ _
        have hdl : full / 2 ^ (n / 3) < 256 ^ L := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_eq n L (n / 3) (by omega)]
          exact hfl
        have hofbe : ofBE (toBE L (full / 2 ^ (n / 3))) = full / 2 ^ (n / 3) := by
          rw [ofBE_toBE, Nat.mod_eq_of_lt hdl]
        unfold Bip39.entropyToWords
        have hN' : (8 * L + n / 3) / 11 = n := by omega
        simp only [hlen, hv, if_true, Bip39.csBits, h4, hN, hN']
        have hfo : Bip39.fullOf (toBE L (full / 2 ^ (n / 3))) = full := by
          unfold Bip39.fullOf Bip39.checksum
          simp only [hlen, Bip39.csBits, h4, hofbe]
          rw [← hc]
          exact Nat.div_add_mod' full (2 ^ (n / 3))
        rw [hfo, ← hfull, ← hil, idxs_fold is hlt, hws]
      · simp at h
  · simp at h

theorem bip39_iff (ws : List String) (e : Bytes) :
    Bip39.mnemonicToEntropyW ws = some e ↔ Bip39.entropyToWords e = some ws :=
  ⟨bip39_accept_sound ws e, bip39_roundtrip e ws⟩

/-! ### (b) determinism (definitional) -/

theorem derivePath_det {p p' : List Nat} {k k' : Slip10.Key} (hp : p = p') (hk : k = k') :
    Slip10.derivePath p k = Slip10.derivePath p' k' := by subst hp; subst hk; rfl

theorem fromSeed_det {s s' : Bytes} {v v' : Nat} (hs : s = s') (hv : v = v') :
    Slip10.fromSeed s v = Slip10.fromSeed s' v' := by subst hs; subst hv; rfl

theorem toSeed_det {m m' p p' : String} (hm : m = m') (hp : p = p') :
    Bip39.toSeed m p = Bip39.toSeed m' p' := by subst hm; subst hp; rfl

/-! ### (c) path semantics -/

theorem derivePath_append (p₁ p₂ : List Nat) (k : Slip10.Key) :
    Slip10.derivePath (p₁ ++ p₂) k = (Slip10.derivePath p₁ k).bind (Slip10.derivePath p₂) := by
  induction p₁ generalizing k with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, Slip10.derivePath]
    cases Slip10.derive k i with
    | none => rfl
    | some k1 => exact ih k1

/-! ### (d) derived keys are valid scalars -/

theorem n_pos : 0 < Wallet.Cheetah.Curve.n := by
  unfold Wallet.Cheetah.Curve.n; norm_num

theorem masterLoop_lt : ∀ (f : Nat) (der : Bytes) (lr : Nat × Nat),
    Slip10.masterLoop f der = some lr → lr.1 < Wallet.Cheetah.Curve.n := by
  intro f
  induction f with
  | zero => intro der lr h; simp [Slip10.masterLoop] at h
  | succ f ih =>
    intro der lr h
    unfold Slip10.masterLoop at h
    dsimp only at h
    split at h
    · rename_i hl; obtain rfl := Option.some.inj h; exact hl
    · exact ih _ _ h

theorem fromSeed_prv_lt (s : Bytes) (v : Nat) (k : Slip10.Key) (h : Slip10.fromSeed s v = some k) :
    k.prv < Wallet.Cheetah.Curve.n := by
  unfold Slip10.fromSeed at h
  obtain ⟨lr, hlr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact masterLoop_lt _ _ _ hlr

theorem privLoop_valid (prv cad i : Nat) : ∀ (f l r : Nat) (kr : Nat × Nat),
    Slip10.privLoop prv cad i f l r = some kr → kr.1 ≠ 0 ∧ kr.1 < Wallet.Cheetah.Curve.n := by
  intro f
  induction f with
  | zero => intro l r kr h; simp [Slip10.privLoop] at h
  | succ f ih =>
    intro l r kr h
    unfold Slip10.privLoop at h
    dsimp only at h
    split at h
    · rename_i hv
      obtain rfl := Option.some.inj h
      exact ⟨hv.1, Nat.mod_lt _ n_pos⟩
    · exact ih _ _ _ h

theorem derivePrivate_valid (k : Slip10.Key) (i : Nat) (k' : Slip10.Key)
    (h : Slip10.derivePrivate k i = some k') :
    0 < k'.prv ∧ k'.prv < Wallet.Cheetah.Curve.n ∧ k'.pub = Wallet.Cheetah.Curve.chScal k'.prv Wallet.Cheetah.Curve.gen := by
  unfold Slip10.derivePrivate at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · try dsimp only at h
      obtain ⟨kr, hkr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := privLoop_valid _ _ _ _ _ _ _ hkr
      exact ⟨Nat.pos_of_ne_zero h1, h2, rfl⟩

theorem pubLoop_valid (pub : Wallet.Cheetah.Pt) (cad i : Nat) : ∀ (f l r : Nat) (pr : Wallet.Cheetah.Pt × Nat),
    Slip10.pubLoop pub cad i f l r = some pr → pr.1 ≠ Wallet.Cheetah.Curve.id := by
  intro f
  induction f with
  | zero => intro l r pr h; simp [Slip10.pubLoop] at h
  | succ f ih =>
    intro l r pr h
    unfold Slip10.pubLoop at h
    dsimp only at h
    split at h
    · rename_i hv; obtain rfl := Option.some.inj h; exact hv.2
    · exact ih _ _ _ h

/-- A derived public key is never the identity point (the code's rejection rule). -/
theorem derivePublic_valid (k : Slip10.Key) (i : Nat) (k' : Slip10.Key)
    (h : Slip10.derivePublic k i = some k') : k'.pub ≠ Wallet.Cheetah.Curve.id := by
  unfold Slip10.derivePublic at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · try dsimp only at h
      obtain ⟨pr, hpr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact pubLoop_valid _ _ _ _ _ _ _ hpr

theorem derive_valid (k : Slip10.Key) (i : Nat) (k' : Slip10.Key) (hk : k.prv ≠ 0)
    (h : Slip10.derive k i = some k') :
    0 < k'.prv ∧ k'.prv < Wallet.Cheetah.Curve.n ∧ k'.pub = Wallet.Cheetah.Curve.chScal k'.prv Wallet.Cheetah.Curve.gen := by
  unfold Slip10.derive at h
  rw [if_neg hk] at h
  exact derivePrivate_valid k i k' h

/-- Along any path, starting from a valid private key, every derived key is a valid scalar `0 < prv < n`. -/
theorem derivePath_valid (p : List Nat) : ∀ (k k' : Slip10.Key),
    0 < k.prv → k.prv < Wallet.Cheetah.Curve.n →
    Slip10.derivePath p k = some k' → 0 < k'.prv ∧ k'.prv < Wallet.Cheetah.Curve.n := by
  induction p with
  | nil =>
    intro k k' h1 h2 h
    obtain rfl := Option.some.inj h
    exact ⟨h1, h2⟩
  | cons i is ih =>
    intro k k' h1 h2 h
    simp only [Slip10.derivePath, Option.bind_eq_some_iff] at h
    obtain ⟨k1, hk1, hk'⟩ := h
    obtain ⟨a, b, _⟩ := derive_valid k i k1 (Nat.pos_iff_ne_zero.mp h1) hk1
    exact ih k1 k' a b hk'

end Wallet.Keys
