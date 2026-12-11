import Wallet.Tx.AuthMarginal
import Wallet.Tx.AuthKeygen

/-! # Keygen-mixture union bound over the `m + 1` honest keys (step A0-full)

The multi-key headline draws `m + 1` honest keys with `keygenN`.  The keygen-mixture hop
replaces each key's full-`ZMod n` draw by the model's nonzero draw, with a bad event `bad k`
(`k = 0`) per key.  `keygenN_bad_le` bounds the probability that **any** of the `m + 1` keys is bad
by `(m + 1) · Pr[bad k]` — the generic union bound over independent keys — proved by induction on
the key count, splitting the first key (`Fin.cons`, `Fin.exists_fin_succ`) from the rest and
marginalizing the unused draw on each side with `prEvent_bind_drop_snd` (drop the suffix for the
first key) and `prEvent_bind_eq_of_forall_eq` (drop the prefix for the later keys).  Combined with
`keygen_zero_prob` (`Pr[k = 0] = 1/n`) this gives the exact `(m + 1)/n` keygen-mixture term.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg
open scoped ENNReal BigOperators

namespace Wallet.Tx.Auth

variable {M PK SK S : Type}

/-- **A0 union bound.**  The probability that any of the `N` independently generated keys satisfies
the per-key bad event `bad` is at most `N · Pr[bad]`.  Generic over the signature algebra; the
multi-key instance takes `bad k := (k = 0)` and `N := m + 1`, giving the `(m + 1)/n` keygen-mixture
slack via `keygen_zero_prob`. -/
theorem keygenN_bad_le (alg : SignatureAlg ProbComp M PK SK S) (bad : PK → Prop) :
    ∀ N : ℕ, Pr{let ks ← keygenN alg N}[∃ i, bad (ks.1 i)] ≤
      (N : ℝ≥0∞) * Pr{let k ← alg.keygen}[bad k.1]
  | 0 => by
      simp only [keygenN, Nat.cast_zero, zero_mul]
      refine le_of_eq (prEvent_eq_zero_of_forall_not _ _ ?_)
      rintro z ⟨i, _⟩; exact i.elim0
  | N + 1 => by
      have ih := keygenN_bad_le alg bad N
      rw [keygenN]
      set Ma' : ProbComp ((PK × SK) × ((Fin N → PK) × (Fin N → SK))) :=
        alg.keygen >>= fun k => keygenN alg N >>= fun ks' => pure (k, ks') with hMa
      have hmap : (alg.keygen >>= fun k => keygenN alg N >>= fun ks' =>
            pure (Fin.cons k.1 ks'.1, Fin.cons k.2 ks'.2) :
            ProbComp ((Fin (N+1) → PK) × (Fin (N+1) → SK))) =
          (fun p : (PK × SK) × ((Fin N → PK) × (Fin N → SK)) =>
            (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2 p.2.2)) <$> Ma' := by
        rw [hMa]; simp only [map_bind, map_pure]
      rw [hmap, prEvent_map]
      have hsplit : ∀ p : (PK × SK) × ((Fin N → PK) × (Fin N → SK)),
          (∃ i, bad ((Fin.cons p.1.1 p.2.1 : Fin (N+1) → PK) i)) ↔
            bad p.1.1 ∨ ∃ j, bad (p.2.1 j) := by
        intro p; rw [Fin.exists_fin_succ]; simp [Fin.cons_zero, Fin.cons_succ]
      rw [prEvent_congr Ma' _ (fun p => bad p.1.1 ∨ ∃ j, bad (p.2.1 j)) hsplit]
      refine (prEvent_or_le Ma' _ _).trans ?_
      -- first key: marginalize the (unused) suffix `keygenN N`
      have ha : Pr{let p ← Ma'}[bad p.1.1] = Pr{let k ← alg.keygen}[bad k.1] := by
        have heq : Pr{let p ← Ma'}[bad p.1.1] =
            Pr{let x ← alg.keygen; let _ ← keygenN alg N}[bad x.1] := by
          congr 1
          rw [hMa]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        rw [heq, prEvent_bind_drop_snd alg.keygen (keygenN alg N) (fun z : PK × SK => bad z.1)]
      -- later keys: marginalize the (unused) prefix `keygen`, then the induction hypothesis
      have hb : Pr{let p ← Ma'}[∃ j, bad (p.2.1 j)] =
          Pr{let ks' ← keygenN alg N}[∃ j, bad (ks'.1 j)] := by
        have heqb : Pr{let p ← Ma'}[∃ j, bad (p.2.1 j)] =
            Pr{let ks' ← (alg.keygen >>= fun _ => keygenN alg N)}[∃ j, bad (ks'.1 j)] := by
          congr 1
          rw [hMa]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
        rw [heqb]
        exact prEvent_bind_eq_of_forall_eq alg.keygen (prEvent_true_eq_one _)
          (fun _ => keygenN alg N) (fun ks' => ∃ j, bad (ks'.1 j)) (fun _ => rfl)
      rw [ha, hb, Nat.cast_succ]
      calc Pr{let k ← alg.keygen}[bad k.1] + Pr{let ks' ← keygenN alg N}[∃ j, bad (ks'.1 j)]
          ≤ Pr{let k ← alg.keygen}[bad k.1] + (N : ℝ≥0∞) * Pr{let k ← alg.keygen}[bad k.1] := by
            gcongr
        _ = ((N : ℝ≥0∞) + 1) * Pr{let k ← alg.keygen}[bad k.1] := by
            rw [add_mul, one_mul]; exact add_comm _ _

end Wallet.Tx.Auth

-- std3 verification
#print axioms Wallet.Tx.Auth.keygenN_bad_le
