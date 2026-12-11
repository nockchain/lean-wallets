/-
  Wallet/Bytes/Verify.lean — the byte-level verifier (with the byte level of canonical form).

  INPUT FORMAT (one request, exactly 201 bytes, no framing, no trailing data):
    offset   0 (  1 byte ) : 0x01                       -- Rust `CheetahPoint` prefix
    offset   1 ( 48 bytes) : pk.y limbs y5, y4, ..., y0 -- 6 x u64 big-endian (high limb first)
    offset  49 ( 48 bytes) : pk.x limbs x5, x4, ..., x0 -- 6 x u64 big-endian
    offset  97 ( 40 bytes) : message digest m0, ..., m4 -- 5 x u64 big-endian, in list order
    offset 137 ( 32 bytes) : chal c                      -- u256 big-endian
    offset 169 ( 32 bytes) : sig  s                      -- u256 big-endian
  (offsets 0..96 are the 97-byte Rust pk encoding `0x01 || y5..y0 || x5..x0`; pk is never the point at infinity.)
  The parser REJECTS: length /= 201, first byte /= 0x01, any of the 17 limbs (12 pk, 5 digest) >= p.
  DECISION on scalars: every 32-byte value is a representable u256, so the parser passes c, s through; values with
  c or s not in (0, n) are rejected by `verifyStrict` (Canon.verifyStrict_scalars).  Hence one accepted byte form
  per accepted request (`parseRequest_inj`, `parseRequest_serialize`).
  Everything is total (structural recursion over lists; no `partial`, no JSON).
-/
import Wallet.Bytes.Exec
import Wallet.Canon.Canon
set_option autoImplicit false

namespace Wallet.Bytes
open Wallet.Cheetah (Pt F6 p)
open Wallet.Cheetah.Schnorr

/-- Every field fits its width. -/
def Fits : List Nat → List Nat → Prop
  | [], [] => True
  | w :: ws, x :: xs => x < 256 ^ w ∧ Fits ws xs
  | _, _ => False

theorem be_length (k x : Nat) : (be k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [be, ih]

theorem fromBE_append_one (l : List UInt8) (b : UInt8) :
    fromBE (l ++ [b]) = fromBE l * 256 + b.toNat := by
  simp [fromBE, List.foldl_append]

theorem fromBE_be {k x : Nat} (hx : x < 256 ^ k) : fromBE (be k x) = x := by
  induction k generalizing x with
  | zero => simp at hx; simp [be, fromBE, hx]
  | succ k ih =>
    have h1 : x / 256 < 256 ^ k := by
      rw [pow_succ] at hx; exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx)
    rw [be, fromBE_append_one, ih h1]
    have : (UInt8.ofNat (x % 256)).toNat = x % 256 := by simp [Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 256 > 0))]
    rw [this]; omega

theorem be_fromBE : ∀ (l : List UInt8), be l.length (fromBE l) = l := by
  intro l
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    have hb : b.toNat < 256 := b.toBitVec.isLt
    rw [List.length_append, List.length_singleton, be, fromBE_append_one]
    have h1 : (fromBE l * 256 + b.toNat) / 256 = fromBE l := by omega
    have h2 : (fromBE l * 256 + b.toNat) % 256 = b.toNat := by omega
    rw [h1, h2, ih]; simp

theorem encode_decode : ∀ (ws : List Nat) (l : List UInt8), l.length = ws.sum →
    encodeFields ws (decodeFields ws l) = l := by
  intro ws
  induction ws with
  | nil => intro l h; have : l = [] := by simpa using h
           subst this; rfl
  | cons w ws ih =>
    intro l h
    simp only [List.sum_cons] at h
    have hw : (l.take w).length = w := by simp; omega
    have := ih (l.drop w) (by simp; omega)
    simp only [decodeFields, encodeFields]
    rw [this]
    have h3 := be_fromBE (l.take w)
    rw [hw] at h3
    rw [h3]; exact List.take_append_drop w l

theorem decode_encode : ∀ (ws fs : List Nat), Fits ws fs →
    decodeFields ws (encodeFields ws fs) = fs ∧ (encodeFields ws fs).length = ws.sum := by
  intro ws
  induction ws with
  | nil => intro fs h; cases fs <;> simp_all [Fits, decodeFields, encodeFields]
  | cons w ws ih =>
    intro fs h
    cases fs with
    | nil => simp [Fits] at h
    | cons x xs =>
      obtain ⟨hx, hr⟩ := h
      obtain ⟨ih1, ih2⟩ := ih xs hr
      refine ⟨?_, ?_⟩
      · simp only [encodeFields, decodeFields]
        rw [List.take_left' (be_length w x), List.drop_left' (be_length w x), fromBE_be hx, ih1]
      · simp [encodeFields, be_length, ih2]

theorem reqFields_ofFields {fs : List Nat} {r : Request} (h : ofFields fs = some r) : reqFields r = fs := by
  unfold ofFields at h
  split at h
  · obtain rfl := Option.some.inj h; rfl
  · cases h

theorem widths_sum : widths.sum = 200 := by decide

/-- Accepted list inputs are exactly the serialization of the parsed request. -/
theorem parseList_ok {l : List UInt8} {r : Request} (h : parseList l = .ok r) :
    serializeList r = l := by
  have hlen : l.length = 201 := by
    by_contra hh; simp [parseList, hh] at h
  rcases l with _ | ⟨a, tl⟩
  · simp at hlen
  have ha : a = 1 := by
    by_contra hh; simp [parseList, hlen, hh] at h
  subst ha
  have htl : tl.length = 200 := by simpa using hlen
  have hof : ofFields (decodeFields widths tl) = some r := by
    rcases hf : ofFields (decodeFields widths tl) with _ | r'
    · simp [parseList, hlen, hf] at h
      split at h <;> cases h
    · simp [parseList, hlen, hf] at h
      split at h
      · cases h
      · cases h; rfl
  simp only [serializeList, reqFields_ofFields hof, encode_decode widths tl (by rw [widths_sum, htl])]

/-- Canonical requests: the ones the parser can produce. -/
def Canon (r : Request) : Prop :=
  r.pk.inf = false ∧ r.m.length = 5 ∧ (∀ x ∈ (reqFields r).take 17, x < p) ∧ r.c < 2 ^ 256 ∧ r.s < 2 ^ 256

theorem p_lt : p < 256 ^ 8 := by decide

theorem parseList_serializeList {r : Request} (hC : Canon r) : parseList (serializeList r) = .ok r := by
  obtain ⟨⟨⟨x0, x1, x2, x3, x4, x5⟩, ⟨y0, y1, y2, y3, y4, y5⟩, inf⟩, m, c, s⟩ := r
  obtain ⟨hinf, hm, hp, hc, hs⟩ := hC
  simp only at hinf hm hc hs
  subst hinf
  rcases m with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | ⟨m3, _ | ⟨m4, _ | ⟨m5, m6⟩⟩⟩⟩⟩⟩ <;> simp at hm
  simp only [reqFields, List.cons_append, List.nil_append, List.take, List.mem_cons, forall_eq_or_imp,
    List.not_mem_nil, or_false, forall_eq] at hp
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17⟩ := hp
  have hfit : Fits widths (reqFields ⟨⟨⟨x0, x1, x2, x3, x4, x5⟩, ⟨y0, y1, y2, y3, y4, y5⟩, false⟩,
      [m0, m1, m2, m3, m4], c, s⟩) := by
    simp only [reqFields, widths, List.replicate, List.cons_append, List.nil_append, Fits]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      first | exact lt_trans ‹_› p_lt | assumption
  obtain ⟨hd, hl⟩ := decode_encode _ _ hfit
  have hlen : (serializeList ⟨⟨⟨x0, x1, x2, x3, x4, x5⟩, ⟨y0, y1, y2, y3, y4, y5⟩, false⟩,
      [m0, m1, m2, m3, m4], c, s⟩).length = 201 := by
    simp only [serializeList, List.length_cons, hl, widths_sum]
  unfold parseList
  rw [if_neg (by omega)]
  simp only [serializeList, List.head?_cons, ne_eq, not_true_eq_false, if_false, List.tail_cons, hd]
  simp [reqFields, ofFields, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17]

theorem parseRequest_inj {b₁ b₂ : ByteArray} {r : Request} (h1 : parseRequest b₁ = .ok r)
    (h2 : parseRequest b₂ = .ok r) : b₁ = b₂ := by
  have e1 := parseList_ok h1
  have e2 := parseList_ok h2
  have : b₁.data.toList = b₂.data.toList := by rw [← e1, ← e2]
  exact ByteArray.ext (Array.toList_inj.1 this)

theorem parseRequest_serialize {r : Request} (hC : Canon r) : parseRequest (serialize r) = .ok r := by
  simp [parseRequest, serialize, parseList_serializeList hC]

theorem serialize_parseRequest {b : ByteArray} {r : Request} (h : parseRequest b = .ok r) : serialize r = b := by
  have := parseList_ok h
  apply ByteArray.ext
  simp [serialize, this]

theorem verifyBytes_spec {b : ByteArray} (h : verifyBytes b = .ok true) :
    ∃ r, parseRequest b = .ok r ∧ verifyStrict r.pk r.m r.c r.s = true := by
  unfold verifyBytes at h
  cases hp : parseRequest b with
  | error e => simp [hp] at h
  | ok r => exact ⟨r, rfl, by simpa [hp] using h⟩

theorem verifyBytes_sound {b : ByteArray} (h : verifyBytes b = .ok true) :
    ∃ r, parseRequest b = .ok r ∧
      ∃ hv : verifyStrict r.pk r.m r.c r.s = true,
        type_of% (Wallet.Canon.verifyStrict_sound' hv) := by
  obtain ⟨r, hp, hv⟩ := verifyBytes_spec h
  exact ⟨r, hp, hv, Wallet.Canon.verifyStrict_sound' hv⟩

end Wallet.Bytes
