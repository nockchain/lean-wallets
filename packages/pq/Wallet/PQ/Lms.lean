/-
  Wallet.PQ.Lms — LMS (RFC 8554 §5): tree, key generation, signing at an explicit leaf, verification (Alg. 6a).
  The tree and the climb are VCVio's `PerfectMerkleTree` (`merkleRoot`, `authPath`, `climb`, `climb_authPath`), with the
  (height, index)-addressed node hash `nodeFn ht t = H(I ‖ u32str(2^(h-ht)+t) ‖ D_INTR ‖ …)`: node `(ht, t)` is RFC node
  number `r = 2^(h-ht)+t`.  `lmsVerify_eq_rfc` equates the climb with the literal RFC loop on node numbers.
-/
import Wallet.PQ.Ots
import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed.Option
set_option autoImplicit false

namespace Wallet.PQ
open PerfectMerkleTree

/-- LMS public key: `u32str(lms_type) ‖ u32str(otstype) ‖ I ‖ T[1]`. -/
structure LmsPub (n : ℕ) where
  lmsType : ℕ
  otsType : ℕ
  I : Ident
  T1 : Dig n

/-- LMS private key: identifier, seed, next leaf `q`, and the randomizer `C` to use for the next signature. -/
structure LmsSec (n : ℕ) where
  I : Ident
  seed : Dig n
  q : ℕ
  C : Dig n

/-- LMS signature: `u32str(q) ‖ lmots_signature ‖ u32str(type) ‖ path[0..h-1]`. -/
structure LmsSig (n : ℕ) where
  q : ℕ
  ots : OtsSig n
  lmsType : ℕ
  path : List (Dig n)

/-! ### Pure climb: leaf-first recursion -/

theorem climb_cons {Y : Type} (nh : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node a : Y) (auth : List Y) :
    climb nh idx node (a :: auth) =
      climb (fun ht t => nh (ht + 1) t) (idx / 2)
        (if idx % 2 = 0 then nh 1 (idx / 2) node a else nh 1 (idx / 2) a node) auth := by
  have h1 := climbM_cons (m := Id) (fun ht t l r => (nh ht t l r : Id Y)) idx node a auth
  have h2 := congrArg Id.run h1
  have h0 := idRun_climbM (fun ht t l r => (nh ht t l r : Id Y)) idx node (a :: auth)
  refine (h0.symm.trans h2 : climb nh idx node (a :: auth) = _).trans ?_
  split_ifs <;>
    exact idRun_climbM (fun ht t l r => (nh (ht + 1) t l r : Id Y)) (idx / 2) _ auth

/-- Literal RFC loop: `node_num` starts at `2^h + q`; each step hashes with `⌊node_num/2⌋` and path element on the
left iff `node_num` is odd. -/
def rfcClimb {Y : Type} (N : ℕ → Y → Y → Y) : ℕ → Y → List Y → Y
  | _, tmp, [] => tmp
  | r, tmp, a :: as => rfcClimb N (r / 2) (if r % 2 = 1 then N (r / 2) a tmp else N (r / 2) tmp a) as

theorem climb_rfc {Y : Type} (N : ℕ → Y → Y → Y) :
    ∀ (auth : List Y) (c idx : ℕ) (node : Y), auth.length ≤ c →
      climb (fun ht t => N (2 ^ (c - ht) + t)) idx node auth = rfcClimb N (2 ^ c + idx) node auth := by
  intro auth
  induction auth with
  | nil => intro c idx node _; rfl
  | cons a as ih =>
    intro c idx node hc
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by simp at hc; omega⟩
    rw [climb_cons]
    have hfun : (fun ht t => N (2 ^ (c' + 1 - (ht + 1)) + t)) = (fun ht t => N (2 ^ (c' - ht) + t)) := by
      funext ht t
      have : c' + 1 - (ht + 1) = c' - ht := by omega
      rw [this]
    simp only [hfun]
    rw [ih c' (idx / 2) _ (by simp at hc; omega)]
    have hr : (2 ^ (c' + 1) + idx) / 2 = 2 ^ c' + idx / 2 := by rw [pow_succ]; omega
    have hm : (2 ^ (c' + 1) + idx) % 2 = idx % 2 := by rw [pow_succ]; omega
    simp only [rfcClimb, hr, hm, Nat.add_sub_cancel]
    by_cases hp : idx % 2 = 0
    · simp [hp]
    · have : idx % 2 = 1 := by omega
      simp [this]

/-! ### The scheme -/

namespace LmsParams
variable {n : ℕ} (P : LmsParams n) (h : LmsHash n)

/-- Leaf `q` of the tree: `H(I ‖ u32str(2^h+q) ‖ D_LEAF ‖ K_q)`. -/
def leafVal (I : Ident) (seed : Dig n) (q : ℕ) : Dig n :=
  h.leaf I (2 ^ P.h + q) (P.ots.pubKey h I seed q)

/-- Address-indexed interior hash: node `(ht, t)` is RFC node number `2^(h-ht)+t`. -/
def nodeFn (I : Ident) (ht t : ℕ) (l r : Dig n) : Dig n := h.node I (2 ^ (P.h - ht) + t) l r

/-- `T[1]`. -/
def root (I : Ident) (seed : Dig n) : Dig n := merkleRoot (P.leafVal h I seed) (P.nodeFn h I) P.h 0

/-- Public key derived from `(I, SEED)`. -/
def pub (I : Ident) (seed : Dig n) : LmsPub n := ⟨P.typecode, P.ots.typecode, I, P.root h I seed⟩

/-- Sign at leaf `q` with explicit randomizer `C` (RFC 8554 §5.4.1; no state is touched). -/
def signAt (sk : LmsSec n) (q : ℕ) (C : Dig n) (m : List UInt8) : LmsSig n :=
  { q := q, ots := P.ots.sign h sk.I sk.seed q C m, lmsType := P.typecode
    path := authPath (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) q P.h }

/-- Shape checks of Alg. 6a: types agree with the key and the parameter set, `q < 2^h`, path length `h`. -/
def wf (pk : LmsPub n) (σ : LmsSig n) : Bool :=
  pk.lmsType == P.typecode && pk.otsType == P.ots.typecode && σ.lmsType == P.typecode &&
    decide (σ.q < 2 ^ P.h) && σ.path.length == P.h

/-- Verification (Alg. 6a), the climb being VCVio's. -/
def verify (pk : LmsPub n) (m : List UInt8) (σ : LmsSig n) : Bool :=
  if P.wf pk σ then
    match P.ots.candidate h pk.I σ.q m σ.ots with
    | none => false
    | some Kc => decide (climb (P.nodeFn h pk.I) σ.q (h.leaf pk.I (2 ^ P.h + σ.q) Kc) σ.path = pk.T1)
  else false

/-- Verification as the literal RFC loop on node numbers. -/
def verifyRfc (pk : LmsPub n) (m : List UInt8) (σ : LmsSig n) : Bool :=
  if P.wf pk σ then
    match P.ots.candidate h pk.I σ.q m σ.ots with
    | none => false
    | some Kc => decide (rfcClimb (h.node pk.I) (2 ^ P.h + σ.q) (h.leaf pk.I (2 ^ P.h + σ.q) Kc) σ.path = pk.T1)
  else false

/-- **`lmsVerify_eq_rfc`**: the VCVio-climb verifier is the RFC Algorithm 6a loop (no hypotheses). -/
theorem lmsVerify_eq_rfc (pk : LmsPub n) (m : List UInt8) (σ : LmsSig n) :
    P.verify h pk m σ = P.verifyRfc h pk m σ := by
  unfold verify verifyRfc
  by_cases hw : P.wf pk σ = true
  · simp only [hw, if_true]
    have hlen : σ.path.length = P.h := by
      simp only [wf, Bool.and_eq_true, beq_iff_eq] at hw; exact hw.2
    cases P.ots.candidate h pk.I σ.q m σ.ots with
    | none => rfl
    | some Kc =>
      simp only
      have := climb_rfc (h.node pk.I) σ.path P.h σ.q (h.leaf pk.I (2 ^ P.h + σ.q) Kc) hlen.le
      have e : (fun ht t => h.node pk.I (2 ^ (P.h - ht) + t)) = P.nodeFn h pk.I := rfl
      rw [e] at this
      rw [this]
  · simp [hw]

/-- Key-pair verification of an honest signature at any `q < 2^h`. -/
theorem verify_signAt (I : Ident) (seed : Dig n) (sk : LmsSec n) (hI : sk.I = I) (hs : sk.seed = seed)
    (q : ℕ) (hq : q < 2 ^ P.h) (C : Dig n) (m : List UInt8) :
    P.verify h (P.pub h I seed) m (P.signAt h sk q C m) = true := by
  subst hI hs
  have hw : P.wf (P.pub h sk.I sk.seed) (P.signAt h sk q C m) = true := by
    simp [wf, pub, signAt, hq]
  unfold verify
  rw [if_pos hw]
  simp only [pub, signAt]
  rw [LmotsParams.ots_correct]
  have := climb_authPath (P.leafVal h sk.I sk.seed) (P.nodeFn h sk.I) q P.h
  have hdiv : q / 2 ^ P.h = 0 := Nat.div_eq_of_lt hq
  rw [hdiv] at this
  exact decide_eq_true this

end LmsParams
end Wallet.PQ
