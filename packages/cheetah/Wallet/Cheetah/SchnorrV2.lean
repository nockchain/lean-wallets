/-
  Wallet/Cheetah/SchnorrV2.lean — the opt-in v2 signer: a WIDE deterministic nonce, verifier unchanged.
  Mathlib-free executable spec.  Definitions and list-shape facts only; `signV2_verifies` (needs the Mathlib curve
  bridge) is in `Wallet/Bridge/SignV2.lean`; the distribution and security facts are in `Wallet/Refine/NonceV2*.lean`.

  v1 (`Schnorr.sign`): r = trunc4(H(xy pk ++ m ++ sk)) mod n, a value < p^4 ≈ 2^256 (TV 0.036 from uniform).
  v2 (this file):                 r = (low5(H(1 :: pre)) + p^5 · low5(H(2 :: pre))) mod n,   pre = xy pk ++ m ++ sk,
  ten base-p limbs from two domain-separated `hashVarlen` digests, a value < p^10 ≈ 2^640 (TV ≤ n/p^10 < 2^-380).
  Everything after the nonce (R, challenge, s, the three zero guards) is the v1 body `signBody`, verbatim, so v2
  signatures are checked by the SAME `verifyStrict`: no fork.  The v1 path (`Schnorr.sign`) is untouched;
  `sign_eq_signBody` shows it is `signBody` at the v1 nonce.

  Domain separation: the two v2 nonce inputs are `1 :: pre` and `2 :: pre` (26 limbs),
  the v1 nonce input is `pre` (25 limbs), the challenge input is `xy R ++ xy pk ++ m` (29 limbs): pairwise distinct for
  every key and message (`v2Input_ne_v2Input`, `v2Input_ne_v1Input`, `v2Input_ne_chalInput`, `v1Input_ne_chalInput`).
-/
import Wallet.Cheetah.Schnorr
set_option autoImplicit false

namespace Wallet.Cheetah.SchnorrV2
open Wallet.Cheetah.Curve Wallet.Cheetah.Schnorr

/-- Domain-separation tags: the leading limb of the two v2 nonce inputs (both `< p`). -/
def tag0 : Nat := 1
def tag1 : Nat := 2

/-- All five digest limbs as a base-`p` integer (`< p^5` on a digest). -/
def low5 (a : List Nat) : Nat :=
  a.getD 0 0 + p * a.getD 1 0 + p ^ 2 * a.getD 2 0 + p ^ 3 * a.getD 3 0 + p ^ 4 * a.getD 4 0

/-- The shared nonce preimage `xy pk ++ m ++ sk` (as v1). -/
def pre (pk : Pt) (m skBelts : List Nat) : List Nat := xy pk ++ m ++ skBelts

/-- The `i`-th v2 nonce input: the tag as leading limb. -/
def v2Input (tag : Nat) (pk : Pt) (m skBelts : List Nat) : List Nat := tag :: pre pk m skBelts

/-- **The v2 nonce**: ten base-`p` limbs from two domain-separated Tip5 digests, reduced mod `n`. -/
def nonceV2 (pk : Pt) (m skBelts : List Nat) : Nat :=
  (low5 (Wallet.Tip5.hashVarlen (v2Input tag0 pk m skBelts)) +
    p ^ 5 * low5 (Wallet.Tip5.hashVarlen (v2Input tag1 pk m skBelts))) % n

/-- The signer after its nonce (shared by v1 and v2): `R = [nonce] G`, `chal = trunc(H(xy R ++ xy pk ++ m))`,
`s = nonce + chal · sk mod n`, `none` on invalid inputs or a zero guard (`nonce`, `chal` or `s` = 0). -/
def signBody (sk : Nat) (pk : Pt) (m : List Nat) (nonce : Nat) : Option (Nat × Nat) :=
  if nonce = 0 then none
  else
    let R := chScal nonce gen
    let chal := truncGOrder (Wallet.Tip5.hashVarlen (xy R ++ xy pk ++ m))
    if chal = 0 then none
    else
      let s := (nonce + chal * sk) % n
      if s = 0 then none else some (chal, s)

/-- **The v2 signer** (opt-in): the guards of `sign` on the key, then `signBody` at the v2 nonce. -/
def signV2 (skBelts : List Nat) (m : List Nat) : Option (Nat × Nat) :=
  match skOf skBelts with
  | none => none
  | some sk =>
    let pk := chScal sk gen
    signBody sk pk m (nonceV2 pk m skBelts)

/-- The deployed v1 signer is `signBody` at the v1 nonce (definitional). -/
theorem sign_eq_signBody (skBelts m : List Nat) :
    sign skBelts m = match skOf skBelts with
      | none => none
      | some sk => signBody sk (chScal sk gen) m
          (truncGOrder (Wallet.Tip5.hashVarlen (xy (chScal sk gen) ++ m ++ skBelts))) := by
  unfold sign signBody
  rfl

/-- `signV2` unfolded at an accepted key. -/
theorem signV2_of_skOf {skBelts : List Nat} {sk : Nat} (h : skOf skBelts = some sk) (m : List Nat) :
    signV2 skBelts m = signBody sk (chScal sk gen) m (nonceV2 (chScal sk gen) m skBelts) := by
  unfold signV2
  rw [h]

/-! ## Domain separation of the four hash inputs -/

theorem xy_length (P : Pt) : (xy P).length = 12 := rfl

theorem v2Input_length (tag : Nat) (pk : Pt) {m skBelts : List Nat} (hm : m.length = 5)
    (hs : skBelts.length = 8) : (v2Input tag pk m skBelts).length = 26 := by
  simp only [v2Input, pre, List.length_cons, List.length_append, xy_length, hm, hs]

theorem v1Input_length (pk : Pt) {m skBelts : List Nat} (hm : m.length = 5) (hs : skBelts.length = 8) :
    (xy pk ++ m ++ skBelts).length = 25 := by
  simp only [List.length_append, xy_length, hm, hs]

theorem chalInput_length (R pk : Pt) {m : List Nat} (hm : m.length = 5) :
    (xy R ++ xy pk ++ m).length = 29 := by
  simp only [List.length_append, xy_length, hm]

/-- The two v2 nonce inputs never coincide, for any keys and messages (distinct leading tags). -/
theorem v2Input_ne_v2Input (pk pk' : Pt) (m m' sk sk' : List Nat) :
    v2Input tag0 pk m sk ≠ v2Input tag1 pk' m' sk' := by
  intro h
  have := congrArg List.head? h
  simp [v2Input, tag0, tag1] at this

/-- A v2 nonce input is never a v1 nonce input (26 against 25 limbs). -/
theorem v2Input_ne_v1Input (tag : Nat) (pk pk' : Pt) {m m' sk sk' : List Nat} (hm : m.length = 5)
    (hs : sk.length = 8) (hm' : m'.length = 5) (hs' : sk'.length = 8) :
    v2Input tag pk m sk ≠ xy pk' ++ m' ++ sk' := by
  intro h
  have := congrArg List.length h
  rw [v2Input_length tag pk hm hs, v1Input_length pk' hm' hs'] at this
  exact absurd this (by decide)

/-- A v2 nonce input is never a challenge input (26 against 29 limbs). -/
theorem v2Input_ne_chalInput (tag : Nat) (pk R pk' : Pt) {m m' sk : List Nat} (hm : m.length = 5)
    (hs : sk.length = 8) (hm' : m'.length = 5) :
    v2Input tag pk m sk ≠ xy R ++ xy pk' ++ m' := by
  intro h
  have := congrArg List.length h
  rw [v2Input_length tag pk hm hs, chalInput_length R pk' hm'] at this
  exact absurd this (by decide)

/-- (v1, restated on lists) A v1 nonce input is never a challenge input (25 against 29 limbs). -/
theorem v1Input_ne_chalInput (pk R pk' : Pt) {m m' sk : List Nat} (hm : m.length = 5)
    (hs : sk.length = 8) (hm' : m'.length = 5) :
    xy pk ++ m ++ sk ≠ xy R ++ xy pk' ++ m' := by
  intro h
  have := congrArg List.length h
  rw [v1Input_length pk hm hs, chalInput_length R pk' hm'] at this
  exact absurd this (by decide)

/-- The v2 nonce input determines the key's `xy` limbs, the message and the secret-key limbs. -/
theorem v2Input_injective (tag : Nat) {pk pk' : Pt} {m m' sk sk' : List Nat} (hm : m.length = 5)
    (hm' : m'.length = 5) (h : v2Input tag pk m sk = v2Input tag pk' m' sk') :
    xy pk = xy pk' ∧ m = m' ∧ sk = sk' := by
  simp only [v2Input, pre, List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp only [List.length_append, xy_length, hm, hm'])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp only [xy_length])
  exact ⟨h3, h4, h2⟩

end Wallet.Cheetah.SchnorrV2
