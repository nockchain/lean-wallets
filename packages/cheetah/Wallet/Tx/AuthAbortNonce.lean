import Wallet.Tx.AuthAbortHop
import VCVio.OracleComp.QueryTracking.QueryBound.Hazard

/-! # The nonce-abort half of the sign-abort hop (step B)

This file proves `abortNonce_le`: in the W1 (fresh-nonce) run `freshRun`, the probability that some
signing-log entry `⟨m, (c, s)⟩` has `s = c · sk` — i.e. the fresh nonce `r = s - c·sk` was `0` — is
at most `qS · 3/p⁴` for an adversary making at most `qS` signing queries.

The nonce digest is a fresh uniform `$ᵗ Dig` drawn *inside* each signing step and encoded to the
scalar `r = encode d`, independently of the challenge; the signature's `s`-component is always
`s = r + c · sk` (`signAt`-output support fact), so the per-step abort event is exactly
`encode d = 0`, whose probability from an arbitrary state is `3/p⁴` (`prEvent_encode_eq_zero`).
The per-query events add up through the adaptive birthday (Hazard) bound
`OracleComp.prEvent_simulateQ_run_le_sum_of_isQueryBoundP`, charged on `IsSignQuery`, threaded
through `experiment_eq`'s keygen-then-fused-run form of the W1 experiment.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open Wallet.Cheetah Wallet.Cheetah.Curve Wallet.Instance Wallet.Refine
open Wallet.Refine.KeyPrefixGame Wallet.Refine.NonceShared Wallet.Refine.MaxRatio
open Wallet.Tx.Auth
open scoped ENNReal

namespace Wallet.Tx.Auth.AbortHop

/-! ## The signing step always outputs `s = r + c · sk` -/

section support

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)

omit [SampleableType F] [Fintype F] [DecidableEq F] [SampleableType G] [DecidableEq G]
  [DecidableEq L] in
/-- The signing step `limbBody` is the challenge query, post-composed with `c ↦ (c, r + c · sk)`:
its second output component is `r + (first component) · sk`. -/
theorem limbBody_eq_map (pk : G) (sk : F) (m : Msg L) (r : F) :
    limbBody F G g encode ptLimbs pk sk m r =
      (fun c => (c, r + c * sk)) <$>
        simulateQ ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl)
          (encode <$> HasQuery.query (spec := Pt G L →ₒ Dig) ((pk, m), r • g)) := by
  rw [limbBody, ← simulateQ_map]
  congr 1

omit [SampleableType F] [Fintype F] [DecidableEq F] [SampleableType G] [DecidableEq G] in
/-- Every reachable output `w` of a run of the signing step has `w.1.2 = r + w.1.1 · sk`. -/
theorem limbBody_run_output (pk : G) (sk : F) (m : Msg L) (r : F)
    (c : (List L →ₒ Dig).QueryCache) (w : (F × F) × (List L →ₒ Dig).QueryCache)
    (hw : w ∈ support
      ((simulateQ (List L →ₒ Dig).romImpl (limbBody F G g encode ptLimbs pk sk m r)).run c)) :
    w.1.2 = r + w.1.1 * sk := by
  rw [limbBody_eq_map, simulateQ_map] at hw
  simp only [StateT.run_map, support_map] at hw
  obtain ⟨z, _, rfl⟩ := hw
  rfl

omit [SampleableType F] [Fintype F] [DecidableEq F] [SampleableType G] [DecidableEq G] in
/-- Every reachable output `z` of a logged signing step `signAt` at nonce `r` has
`z.1.2 = r + z.1.1 · sk` and logs the signature as its last entry. -/
theorem signAt_output (pk : G) (sk : F) (m : Msg L) (r : F) (st : St F L Dig)
    (z : (F × F) × St F L Dig)
    (hz : z ∈ support (signAt F G g encode ptLimbs pk sk m r st)) :
    z.1.2 = r + z.1.1 * sk ∧ z.2.2 = st.2 ++ [⟨m, z.1⟩] := by
  rw [signAt, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨limbBody_run_output F G g encode ptLimbs pk sk m r st.1 w hw, rfl⟩

end support

/-! ## The nonce-abort bound -/

/-- **Nonce-abort bound (transport, step B).**  In the W1 fresh-nonce run, the probability
that some signing-log entry reads off a zero nonce (`s = c · sk`) is at most `qS · 3/p⁴`. -/
theorem abortNonce_le (main : AdvMain) (qH qS : ℕ)
    (hQ : (⟨main⟩ : UnforgeableAdversary (freshNonce (ZMod n) G g encode ptLimbs)).RomQueryBound qH qS) :
    Pr{let z ← freshRun main}[abortNonce z] ≤ (qS : ℝ≥0∞) * (3 / (p : ℝ≥0∞) ^ 4) := by
  rw [freshRun, experiment_eq]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ (fun k _ => ?_)
  rw [prEvent_map]
  -- The per-key fused run, with the abort event read off the log in the state.
  set bad : St (ZMod n) (Fin p) Wallet.Refine.Dig → Prop :=
    fun s => ∃ e ∈ s.2, e.2.2 = e.2.1 * k.1.2 with hbad
  -- The sign-query budget transfers from the adversary to `postMain`.
  have hq : IsQueryBoundP (postMain (freshNonce (ZMod n) G g encode ptLimbs) k.1.1 main)
      (IsSignQuery (hs := List (Fin p) →ₒ Wallet.Refine.Dig) (M := Msg (Fin p))
        (S := ZMod n × ZMod n)) qS := by
    rw [postMain]
    refine (isQueryBoundP_bind (hQ k.1.1).2 (fun out _ => ?_)).mono (le_of_eq (add_zero qS))
    rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_simulateQ_zero _ (fun t => by simp [liftAmb, IsSignQuery])
  refine le_trans (prEvent_simulateQ_run_le_sum_of_isQueryBoundP
    (H1 (ZMod n) G g encode ptLimbs k.1.1 k.1.2)
    (IsSignQuery (hs := List (Fin p) →ₒ Wallet.Refine.Dig) (M := Msg (Fin p)) (S := ZMod n × ZMod n))
    (fun _ => 0) (fun _ => True) bad (fun _ => 3 / (p : ℝ≥0∞) ^ 4) (monotone_const)
    (fun t s _ z _ => trivial) ?hfree ?hcnt ?hcharged
    (postMain (freshNonce (ZMod n) G g encode ptLimbs) k.1.1 main) hq (k.2, []) trivial ?hb) ?hsum
  case hb => simp [hbad]
  case hcnt => intro t s _ _ _ z _; exact Nat.zero_le _
  case hfree =>
    rintro (u | mm) s ht _ hb z hz
    · refine ⟨rfl, ?_⟩
      rw [fuse_inl_run] at hz
      simp only [support_map, Set.mem_image] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact hb
    · exact absurd (by simp [IsSignQuery] : IsSignQuery (Sum.inr mm)) ht
  case hcharged =>
    rintro (u | mm) s ht _ hb
    · simp only [IsSignQuery] at ht
    · rw [H1_inr]
      refine le_trans (prEvent_bind_le_prEvent_of_support _ _ (fun d => encode d = 0)
        (fun z : (ZMod n × ZMod n) × St (ZMod n) (Fin p) Wallet.Refine.Dig => bad z.2)
        (fun d _ hd => ?_)) (le_of_eq prEvent_encode_eq_zero)
      refine prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz => ?_)
      obtain ⟨hs1, hs2⟩ := signAt_output (ZMod n) G g encode ptLimbs k.1.1 k.1.2 mm (encode d) s z hz
      rintro ⟨e, he, heq⟩
      rw [hs2, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hb ⟨e, he, heq⟩
      · apply hd
        have h2 : encode d + z.1.1 * k.1.2 = (0 : ZMod n) + z.1.1 * k.1.2 := by
          rw [zero_add, ← hs1]; exact heq
        exact add_right_cancel h2
  case hsum =>
    refine le_of_eq ?_
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

#print axioms Wallet.Tx.Auth.AbortHop.abortNonce_le
