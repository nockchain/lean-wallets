import Wallet.Tx.WireEuf

/-! # Domain-restricted wire freshness (crux sub-lemma)

`SignatureAlg.Wire.fresh_msg_dom` — the message-level freshness transport when the message map is
injective only on a **canonical domain** `Canon`.  The full transport needs this (not the
global-injectivity `fresh_msg`) because `msgOf : List ℕ → Msg (Fin p)` cannot be globally injective;
freshness transports exactly on the canonical messages the adversary is restricted to.
-/

set_option autoImplicit false

open OracleSpec OracleComp

namespace SignatureAlg.Wire

variable {ι : Type} {spec : OracleSpec ι} {M E PK WPK SK S WS : Type}

/-- **Freshness on a canonical domain.** If `message` is injective on `Canon`, the forged message is
`Canon`, and every logged message is `Canon`, then a fresh wire message stays fresh in the decoded
structured log. -/
theorem fresh_msg_dom {Canon : E → Prop} (message : E → M)
    (hinj : ∀ a b, Canon a → Canon b → message a = message b → a = b)
    (sig : CanonicalEncoding S WS) (log : QueryLog (E →ₒ WS)) (msg : E)
    (hmsg : Canon msg) (hlog : ∀ e ∈ log, Canon e.1)
    (hfresh : msg ∉ log.map (fun e => e.1)) :
    message msg ∉ (decodeLog message sig log).map (fun e => e.1) := by
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨elem, helem, heq⟩ := hm
  simp only [decodeLog, List.mem_filterMap] at helem
  obtain ⟨⟨m, r⟩, hlog', hdec⟩ := helem
  cases hd : sig.decode r with
  | none => rw [hd] at hdec; simp at hdec
  | some s =>
    rw [hd] at hdec
    have he : elem = ⟨message m, s⟩ := (Option.some.inj hdec).symm
    rw [he] at heq
    have hmc : Canon m := hlog ⟨m, r⟩ hlog'
    have hmm : m = msg := hinj m msg hmc hmsg (by simpa using heq)
    subst hmm
    exact hfresh (List.mem_map.2 ⟨⟨m, r⟩, hlog', rfl⟩)

end SignatureAlg.Wire
