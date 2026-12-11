/-
  Wallet/SigHash/Rom.lean — birthday bound: birthday bound for collisions of a random oracle on an arbitrary input type.

  Game: an adversary with a total budget of `q` queries to `O : I →ₒ Dig` outputs two inputs `x y`; the game then
  queries `O` on both (two extra queries).  Success: `x ≠ y ∧ O x = O y`.  Bound (from VCVio's
  `prEvent_logCollision_le_birthday_total` on the query log): `Pr[success] ≤ (q+2)^2 / (2 |Dig|)`.
  (For `q ≥ 5` this is `≤ q^2/|Dig|`; the `+2` is the verification queries, not hidden.)

  LABEL (cache-less model): this game runs plain `OracleComp` semantics, where EVERY query is a fresh uniform
  sample (no cache), so the oracle is not a function and the adversary's queries reveal nothing about the two
  verification answers.  It is a generic log-collision bound, NOT a random-oracle security statement.  The
  spend binding ROM statement is `Wallet.SigHash.Game.spend_binding'` (lazy consistent RO via `cachingOracle`);
  nothing there depends on this file.
-/
import VCVio.OracleComp.QueryTracking.Birthday
set_option autoImplicit false

open OracleSpec OracleComp
open scoped ENNReal OracleSpec.PrimitiveQuery

namespace Wallet.SigHash.Rom

/-- The logged run of `oa >>= k` ends with a logged run of `k r` for some `r`: its log is `L ++` that log. -/
theorem logged_bind_suffix {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (oa : OracleComp spec α) (k : α → OracleComp spec β) :
    ∀ z ∈ support ((simulateQ loggingOracle (oa >>= k)).run),
      ∃ r, ∃ zz ∈ support ((simulateQ loggingOracle (k r)).run),
        z.1 = zz.1 ∧ ∃ L : QueryLog spec, z.2 = L ++ zz.2 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro z hz
    refine ⟨x, z, ?_, rfl, [], by simp⟩
    simpa using hz
  | query_bind t mx ih =>
    intro z hz
    rw [bind_assoc, run_simulateQ_loggingOracle_query_bind, support_bind] at hz
    simp only [Set.mem_iUnion, support_map] at hz
    obtain ⟨u, _, z', hz', rfl⟩ := hz
    obtain ⟨r, zz, hzz, h1, L, h2⟩ := ih u z' hz'
    exact ⟨r, zz, hzz, by simpa using h1, ⟨t, u⟩ :: L, by simp [h2]⟩

variable {I Dig : Type}

/-- Output the adversary's pair, then query the oracle on both components. -/
def collGame (adv : OracleComp (I →ₒ Dig) (I × I)) : OracleComp (I →ₒ Dig) (I × I × Dig × Dig) :=
  adv >>= fun p =>
    ((I →ₒ Dig).query p.1 : OracleComp (I →ₒ Dig) Dig) >>= fun a =>
      ((I →ₒ Dig).query p.2 : OracleComp (I →ₒ Dig) Dig) >>= fun b => pure (p.1, p.2, a, b)

/-- The two verification queries log exactly `[(x,a),(y,b)]`. -/
theorem tail_log (p : I × I) :
    ∀ z ∈ support ((simulateQ loggingOracle
        (((I →ₒ Dig).query p.1 : OracleComp (I →ₒ Dig) Dig) >>= fun a =>
          ((I →ₒ Dig).query p.2 : OracleComp (I →ₒ Dig) Dig) >>= fun b => pure (p.1, p.2, a, b))).run),
      ∃ a b : Dig, z.1 = (p.1, p.2, a, b) ∧
        z.2 = [(⟨p.1, a⟩ : (_ : I) × Dig), ⟨p.2, b⟩] := by
  intro z hz
  rw [run_simulateQ_loggingOracle_query_bind, support_bind] at hz
  simp only [Set.mem_iUnion, support_map] at hz
  obtain ⟨a, _, z', hz', rfl⟩ := hz
  rw [run_simulateQ_loggingOracle_query_bind, support_bind] at hz'
  simp only [Set.mem_iUnion, support_map] at hz'
  obtain ⟨b, _, z'', hz'', rfl⟩ := hz'
  simp only [simulateQ_pure, WriterT.run_pure', support_pure, Set.mem_singleton_iff] at hz''
  subst hz''
  exact ⟨a, b, rfl, rfl⟩

/-- A successful game run yields a collision in the query log. -/
theorem game_success_log_collision (adv : OracleComp (I →ₒ Dig) (I × I))
    (z : (I × I × Dig × Dig) × QueryLog (I →ₒ Dig))
    (hz : z ∈ support ((simulateQ loggingOracle (collGame adv)).run))
    (hne : z.1.1 ≠ z.1.2.1) (heq : z.1.2.2.1 = z.1.2.2.2) : LogHasCollision z.2 := by
  obtain ⟨p, zz, hzz, h1, L, h2⟩ := logged_bind_suffix adv _ z hz
  obtain ⟨a, b, e1, e2⟩ := tail_log p zz hzz
  rw [e1] at h1
  rw [e2] at h2
  rw [h1] at hne heq
  simp only at hne heq
  apply LogHasCollision.of_mem (q1 := (⟨p.1, a⟩ : (_ : I) × Dig)) (q2 := ⟨p.2, b⟩)
  · exact fun h => hne (congrArg Sigma.fst h)
  · rw [h2]; simp
  · rw [h2]; simp
  · exact heq_of_eq heq

/-- **Birthday bound for a random oracle on any input type** (`birthday bound` core): an adversary with at most `q`
oracle queries outputs `x ≠ y` with `O x = O y` with probability at most `(q+2)^2 / (2 |Dig|)`. -/
theorem collision_probability [Inhabited I] [Fintype Dig] [UniformAnswerMeasure (I →ₒ Dig)]
    (adv : OracleComp (I →ₒ Dig) (I × I)) (q : ℕ) (hq : IsTotalQueryBound adv q) :
    Pr{let r ← collGame adv}[r.1 ≠ r.2.1 ∧ r.2.2.1 = r.2.2.2] ≤
      (((q + 2 : ℕ) : ℝ≥0∞) ^ 2) / (2 * (Fintype.card Dig : ℝ≥0∞)) := by
  have htail : ∀ p : I × I, IsTotalQueryBound
      (((I →ₒ Dig).query p.1 : OracleComp (I →ₒ Dig) Dig) >>= fun a =>
        ((I →ₒ Dig).query p.2 : OracleComp (I →ₒ Dig) Dig) >>= fun b => pure (p.1, p.2, a, b)) 2 := by
    intro p
    rw [isTotalQueryBound_query_bind_iff]
    refine ⟨by norm_num, fun a => ?_⟩
    rw [isTotalQueryBound_query_bind_iff]
    exact ⟨by norm_num, fun b => trivial⟩
  have hbound : IsTotalQueryBound (collGame adv) (q + 2) := isTotalQueryBound_bind hq htail
  have hrange : ∀ t : I, Fintype.card ((I →ₒ Dig).Range default) ≤ Fintype.card ((I →ₒ Dig).Range t) :=
    fun _ => le_rfl
  have hlog := prEvent_logCollision_le_birthday_total (collGame adv) (q + 2) hbound hrange
  have hmap : Pr{let z ← (simulateQ loggingOracle (collGame adv)).run}[z.1.1 ≠ z.1.2.1 ∧ z.1.2.2.1 = z.1.2.2.2] =
      Pr{let r ← collGame adv}[r.1 ≠ r.2.1 ∧ r.2.2.1 = r.2.2.2] := by
    conv_rhs => rw [← loggingOracle.fst_map_run_simulateQ (collGame adv)]
    rw [prEvent_map]
  rw [← hmap]
  refine le_trans (prEvent_mono_of_support _ _ _ fun z hz hp => ?_) hlog
  exact game_success_log_collision adv z hz hp.1 hp.2

end Wallet.SigHash.Rom
