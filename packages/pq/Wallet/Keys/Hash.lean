/-
  Wallet.Keys.Hash — hash layer for the key-derivation spec.

  SHA-256, SHA-512 and HMAC-SHA-512 are thin wrappers over VCVio's executable implementations
  (`VCVio.Algorithms.Sha2`, Apache-2.0).  PBKDF2-HMAC-SHA512 is ours: total, structural recursion.
  The hashes are PLAIN FUNCTIONS here: no PRF / secrecy / collision claim is made about them.
  Everything works on `List UInt8` (big-endian byte strings, first byte first), as the byte order of the
  FIPS / RFC definitions.
-/
import VCVio.Algorithms.Sha2
set_option autoImplicit false

namespace Wallet.Keys

abbrev Bytes := List UInt8

def toBA (l : Bytes) : ByteArray := ⟨l.toArray⟩

/-- SHA-256 (32 bytes). -/
def sha256 (l : Bytes) : Bytes := (VCVio.Algorithms.Sha2.sha256 (toBA l)).data.toList

/-- SHA-512 (64 bytes). -/
def sha512 (l : Bytes) : Bytes := (VCVio.Algorithms.Sha2.sha512 (toBA l)).data.toList

/-- HMAC-SHA-512 `hmacSha512 key msg` (64 bytes). -/
def hmacSha512 (key msg : Bytes) : Bytes :=
  (VCVio.Algorithms.Sha2.hmacSha512 (toBA key) (toBA msg)).data.toList

/-- Big-endian value of a byte string (first byte most significant). -/
def ofBE (l : Bytes) : Nat := l.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Big-endian bytes of `x` padded/truncated to exactly `w` bytes (`x mod 256^w`). -/
def toBE : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, x => toBE w (x / 256) ++ [UInt8.ofNat (x % 256)]

theorem toBE_length (w x : Nat) : (toBE w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [toBE, ih]

theorem toBE_inj_mod (w : Nat) : ∀ a b : Nat, toBE w a = toBE w b → a % 256 ^ w = b % 256 ^ w := by
  induction w with
  | zero => intro a b _; simp [Nat.mod_one]
  | succ w ih =>
    intro a b h
    simp only [toBE] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [toBE_length])
    have h3 := ih _ _ h1
    have h4 : a % 256 = b % 256 := by
      have := congrArg UInt8.toNat (List.singleton_inj.mp h2)
      simpa [UInt8.toNat_ofNat] using this
    rw [Nat.pow_succ', Nat.mod_mul, Nat.mod_mul, h3, h4]

theorem toBE_four_injective {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (h : toBE 4 a = toBE 4 b) : a = b := by
  have := toBE_inj_mod 4 a b h
  have e : (256:Nat) ^ 4 = 2 ^ 32 := by decide
  rw [e, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact this

/-- Bytewise xor, length of the shorter argument. -/
def xorBytes (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b

/-- Inner loop of PBKDF2: `c` more rounds `u := PRF pw u`, accumulating the xor of all `u`. -/
def pbkdf2Iter (pw : Bytes) : Nat → Bytes → Bytes → Bytes
  | 0, _, acc => acc
  | c + 1, u, acc =>
    let u' := hmacSha512 pw u
    pbkdf2Iter pw c u' (xorBytes acc u')

/-- Block `F(pw, salt, c, i)` of RFC 8018 (PRF = HMAC-SHA-512); `c ≥ 1` iterations (`c = 0` behaves as `c = 1`). -/
def pbkdf2Block (pw salt : Bytes) (c i : Nat) : Bytes :=
  let u1 := hmacSha512 pw (salt ++ toBE 4 i)
  pbkdf2Iter pw (c - 1) u1 u1

/-- PBKDF2-HMAC-SHA512 with password `pw`, `salt`, iteration count `c`, derived-key length `dkLen` bytes. -/
def pbkdf2 (pw salt : Bytes) (c dkLen : Nat) : Bytes :=
  ((List.range ((dkLen + 63) / 64)).flatMap fun k => pbkdf2Block pw salt c (k + 1)).take dkLen

end Wallet.Keys
