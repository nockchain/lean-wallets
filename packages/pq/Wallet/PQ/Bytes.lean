/-
  Wallet.PQ.Bytes — RFC 8554 byte conventions (§3.1, §4.3, §4.4): u32str/u16str/u8str, coef, Cksm, domain constants.
  Arguments are naturals reduced modulo the field width (all callers stay in range for valid parameters).
-/
import Wallet.PQ.Params
set_option autoImplicit false

namespace Wallet.PQ

/-- Big-endian 4-byte string. -/
def u32str (x : ℕ) : List UInt8 :=
  [((x >>> 24) % 256).toUInt8, ((x >>> 16) % 256).toUInt8, ((x >>> 8) % 256).toUInt8, (x % 256).toUInt8]
/-- Big-endian 2-byte string. -/
def u16str (x : ℕ) : List UInt8 := [((x >>> 8) % 256).toUInt8, (x % 256).toUInt8]
/-- One byte. -/
def u8str (x : ℕ) : List UInt8 := [(x % 256).toUInt8]

/-- Domain separators (RFC 8554 §4.3, §4.5, §5.3). -/
def D_PBLC : ℕ := 0x8080
def D_MESG : ℕ := 0x8181
def D_LEAF : ℕ := 0x8282
def D_INTR : ℕ := 0x8383

/-- `coef(S, i, w)` = `(2^w - 1) AND (byte(S, ⌊i·w/8⌋) >> (8 - (w·(i mod (8/w)) + w)))` (RFC 8554 §3.1.3). -/
def coef (S : List UInt8) (i lw : ℕ) : ℕ :=
  (2 ^ lw - 1) &&& ((S.getD (i * lw / 8) 0).toNat >>> (8 - (lw * (i % (8 / lw)) + lw)))

theorem coef_lt (S : List UInt8) (i lw : ℕ) : coef S i lw < 2 ^ lw := by
  unfold coef
  have h1 : (2 ^ lw - 1) &&& ((S.getD (i * lw / 8) 0).toNat >>> (8 - (lw * (i % (8 / lw)) + lw))) ≤ 2 ^ lw - 1 :=
    Nat.and_le_left
  have : 0 < 2 ^ lw := Nat.two_pow_pos lw
  omega

theorem coef_le (S : List UInt8) (i lw : ℕ) : coef S i lw ≤ 2 ^ lw - 1 := by
  have := coef_lt S i lw; omega

/-- `Cksm(S)` = `sum << ls` (16 bits), `sum = Σ_{i<u} (2^lw - 1 - coef(S,i,lw))` (RFC 8554 §4.4). -/
def cksm {n : ℕ} (P : LmotsParams n) (S : List UInt8) : ℕ :=
  (((List.range P.u).foldl (fun s i => s + (2 ^ P.lw - 1 - coef S i P.lw)) 0) <<< P.ls) % 65536

/-- The digit string `Q ‖ Cksm(Q)` read in `lw`-bit digits: `a_i = coef(Q ‖ u16str(Cksm Q), i, lw)`. -/
def digit {n : ℕ} (P : LmotsParams n) (Q : List UInt8) (i : ℕ) : ℕ :=
  coef (Q ++ u16str (cksm P Q)) i P.lw

theorem digit_le {n : ℕ} (P : LmotsParams n) (Q : List UInt8) (i : ℕ) : digit P Q i ≤ P.w - 1 :=
  coef_le _ _ _

end Wallet.PQ
