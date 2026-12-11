import Wallet.Tx.AuthAbort

/-! # Marginalization helper: drop an unused lossless inner draw from a prefix event

`prEvent_bind_drop_snd` discharges the recurring "unused-inner-lossless-draw + union-through-bind"
friction in the abort-hop assembly (A0-full's `keygenN` recursion, the `reduceU` `win ∨ abort`
extension): a second, unused draw `my` after the kept draw `mx` does not change the probability of a
prefix event `q x` (every `ProbComp` is lossless, so the inner `my >>= fun _ => pure x` is `=ᵈ pure x`).
-/

set_option autoImplicit false

namespace Wallet.Tx.Auth

open OracleComp

/-- Dropping an unused lossless inner draw from a prefix event: a second draw `my` after the kept
draw `mx`, whose result is discarded, leaves the probability of a prefix event `q x` unchanged. -/
theorem prEvent_bind_drop_snd {α β : Type} (mx : ProbComp α) (my : ProbComp β) (q : α → Prop) :
    Pr{let x ← mx; let _ ← my}[q x] = Pr{let x ← mx}[q x] := by
  have hD : (mx >>= fun x => my >>= fun _ => pure x) =ᵈ mx :=
    (EvalDistEq.bind_right mx fun x => EvalDistEq.bind_const my (pure x)).trans (by rw [bind_pure])
  rw [← EvalDistEq.prEvent_eq hD q]
  congr 1
  simp only [bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]

end Wallet.Tx.Auth

-- std3 verification
#print axioms Wallet.Tx.Auth.prEvent_bind_drop_snd
