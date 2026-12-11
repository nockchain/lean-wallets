import Wallet.Refine.NonceSharedV2
import Wallet.Refine.SkFinder

/-!
# EUF-CMA of the v2 deterministic signer, no `ρ ^ qS`

Composition, at the deployed parameters (limbs `Fin p`, digests `Fin 5 → Fin p`, scalars `ZMod n`):

* W0 → W1 (`NonceSharedV2.det_le_fresh_or_bad_v2`, distinct signing messages):
  `Pr[win | W0] ≤ Pr[win ∨ BAD₂ | W1]`, W1 = a fresh digest pair per signature;
* W1 → W2 (`NonceV2.fresh_v2_le_uniform`, the additive hybrid):
  `Pr[win ∨ BAD₂ | W1] ≤ Pr[win ∨ BAD₂ | W2] + qS · n / p¹⁰`, W2 = `deployedLimb` (uniform nonce);
* `BAD₂` in W2 is an adversary event (`bad2_le_adv_queried`, from `NonceBad.logged_inv`), bounded by
  the advantage of the explicit key finder `skFinderV2` (`advq2_le_skFinderV2`, as `SkFinder`);
* the EUF-CMA bound (`deployed_euf_cma_keyprefixed_trunc`) for the forger against W2 and for `skFinderV2`.

`det_euf_cma_v2` / `Wallet.Instance.cheetah_det_euf_cma_v2`:
`ε₀ ≤ ε₂ + ε_F + qS · n / p¹⁰`, with `ε₂`, `ε_F` under the forking bound against named DLog
reductions. `qS_mul_tv_lt`: for `qS ≤ 2⁴⁰` the nonce term is `< 2⁻³⁰⁰`.
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg DiffieHellman
open scoped ENNReal

namespace Wallet.Refine.NonceV2Euf

open Wallet.Refine.KeyPrefixGame Wallet.Refine.MaxRatio Wallet.Refine.Nonce
  Wallet.Refine.NonceShared Wallet.Refine.NonceBad Wallet.Refine.SkFinder
  Wallet.Refine.NonceV2 Wallet.Refine.NonceSharedV2

/-! ## `BAD₂` is an adversary event -/

section logged

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)
  (skLimbs : F → Fin 8 → L) (t₀ t₁ : L)

/-- **`BAD₂` is an adversary event.** For a scheme with the keys of `deployedLimb` that signs as
`ns >>= limbBody`, `P ∨ BAD₂` on the transcript and final cache has probability at most `P ∨ ADVQ₂`
(the adversary program queried a v2 nonce point of the true key) in the logged experiment. -/
theorem bad2_le_adv_queried (hlen : ∀ x, (ptLimbs x).length = 12)
    (alg : SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F (F × F))
    (ns : ProbComp F)
    (hsign : ∀ pk sk m, alg.sign pk sk m =
      (liftM ns : OracleComp (unifSpec + (List L →ₒ Dig)) F) >>=
        limbBody F G g encode ptLimbs pk sk m)
    (hkey : alg.keygen = (deployedLimb F G g encode ptLimbs).keygen)
    (main : G → OracleComp ((unifSpec + (List L →ₒ Dig)) + (Msg L →ₒ (F × F))) (Msg L × (F × F)))
    (P : UnforgeableTranscript (Msg L) G F (F × F) × (List L →ₒ Dig).QueryCache → Prop) :
    Pr{let z ← (simulateQ (List L →ₒ Dig).romImpl
        (unforgeableTranscriptExperiment (sigAlg := alg) ⟨main⟩)).run ∅}[
        P z ∨ ∃ b m, (z.2 (pt2 ptLimbs t₀ t₁ z.1.pk (skLimbs z.1.sk) b m)).isSome] ≤
      Pr{let z ← loggedExp F G alg main}[
        P (z.1, z.2.1) ∨ ∃ b m, pt2 ptLimbs t₀ t₁ z.1.pk (skLimbs z.1.sk) b m ∈ z.2.2] := by
  rw [experiment_eq, loggedExp]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun k hk => ?_
  rw [prEvent_map, prEvent_map, ← OracleComp.extendState_run_proj_eq _ hashAux _ _ [],
    prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun z hz h => ?_
  rcases h with h | ⟨b, m, hm⟩
  · exact Or.inl h
  · refine Or.inr ⟨b, m, ?_⟩
    have hx : ∀ t, limbs ptLimbs t ≠ pt2 ptLimbs t₀ t₁ k.1.1 (skLimbs k.1.2) b m :=
      fun t h => nonceLimbsV2_ne_limbs ptLimbs hlen _ _ m _ t h.symm
    refine logged_inv F G g encode ptLimbs alg ns hsign k.1.1 k.1.2 _ ((k.2, []), [])
      (fun x hx' hkx => ?_) z hz _ hx hm
    rw [hkey] at hk
    rw [keygen_keeps F G g encode ptLimbs hx' k hk] at hkx
    exact absurd hkx (by simp)

end logged

/-! ## The v2 key finder -/

section finder

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)
  (skLimbs : F → Fin 8 → L) (t₀ t₁ : L)

open Classical in
/-- Scan the logged limb-list queries for a v2 nonce point of a key `sk'` with `sk' • g = pk`. -/
noncomputable def findSkV2 (pk : G) (log : List (List L)) : Option F :=
  if h : ∃ sk' : F, sk' • g = pk ∧ ∃ b m, pt2 ptLimbs t₀ t₁ pk (skLimbs sk') b m ∈ log then
    some h.choose else none

omit [SampleableType F] [DecidableEq F] [SampleableType G] [DecidableEq L] in
theorem findSkV2_spec {pk : G} {sk : F} {log : List (List L)} (hpk : sk • g = pk)
    (h : ∃ b m, pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b m ∈ log) :
    ∃ sk', findSkV2 F G g ptLimbs skLimbs t₀ t₁ pk log = some sk' ∧ sk' • g = pk := by
  have he : ∃ sk' : F, sk' • g = pk ∧ ∃ b m, pt2 ptLimbs t₀ t₁ pk (skLimbs sk') b m ∈ log :=
    ⟨sk, hpk, h⟩
  exact ⟨he.choose, by rw [findSkV2, dif_pos he], he.choose_spec.1⟩

/-- The v2 finder's last step: if a key was found, sign a message never submitted for signing
honestly with it (uniform nonce, one limb-oracle query); otherwise return the forger's output. -/
noncomputable def finishV2 (pk : G) (out : Msg L × (F × F)) (lg : Lg L) :
    OracleComp (AS F L Dig) (Msg L × (F × F)) :=
  match findSkV2 F G g ptLimbs skLimbs t₀ t₁ pk lg.1 with
  | some sk' => (fun σ => (freshMsg lg.2 out.1, σ)) <$>
      simulateQ (liftAmb (M := Msg L) (S := F × F))
        ((deployedLimb F G g encode ptLimbs).sign pk sk' (freshMsg lg.2 out.1))
  | none => pure out

/-- **The v2 key finder**: run the forger logged, look for a v2 nonce point of a key matching `pk`,
and if one is found forge honestly on a fresh message. -/
noncomputable def skFinderV2 (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) :
    UnforgeableAdversary (deployedLimb F G g encode ptLimbs) where
  main pk := (simulateQ logImpl (adv.main pk)).run ([], []) >>= fun z =>
    finishV2 F G g encode ptLimbs skLimbs t₀ t₁ pk z.1 z.2

/-- **The coupling, per key** (as `SkFinder.advq_le_key`). -/
theorem advq2_le_key (hlen : ∀ x, (ptLimbs x).length = 12) [Fintype L]
    (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) {qS : ℕ}
    (hS : ∀ pk, IsQueryBoundP (adv.main pk)
      (IsSignQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F)) qS)
    (hqS : qS < Fintype.card (Msg L)) (pk : G) (sk : F) (hpk : pk = sk • g)
    (c₀ : (List L →ₒ Dig).QueryCache) :
    Pr{let z ← (simulateQ (HL F G (deployedLimb F G g encode ptLimbs) pk sk)
        (postMain (deployedLimb F G g encode ptLimbs) pk adv.main)).run ((c₀, []), [])}[
        ∃ b m, pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b m ∈ z.2.2] ≤
      Pr{let z ← (simulateQ (H2 F G g encode ptLimbs pk sk)
        (postMain (deployedLimb F G g encode ptLimbs) pk
          (skFinderV2 F G g encode ptLimbs skLimbs t₀ t₁ adv).main)).run (c₀, [])}[
        z.1.1.1 ∉ z.2.2.map (fun e => e.1) ∧ z.1.2 = true] := by
  have hL : Pr{let z ← (simulateQ (HL F G (deployedLimb F G g encode ptLimbs) pk sk)
        (postMain (deployedLimb F G g encode ptLimbs) pk adv.main)).run ((c₀, []), [])}[
        ∃ b m, pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b m ∈ z.2.2] ≤
      Pr{let y ← (simulateQ (HL F G (deployedLimb F G g encode ptLimbs) pk sk)
        (adv.main pk)).run ((c₀, []), [])}[
          ∃ b m, pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b m ∈ y.2.2] := by
    rw [postMain, simulateQ_bind, StateT.run_bind]
    refine prEvent_bind_le_of_support _ _ _ _ fun y _ z hz hP => ?_
    obtain ⟨b, m, hm⟩ := hP
    refine ⟨b, m, ?_⟩
    rcases y with ⟨⟨m', c, s⟩, st⟩
    simp only [verify_eq, simulateQ_map, simulateQ_spec_query, liftAmb, StateT.run_map,
      support_map, Set.mem_image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨x, hx, rfl⟩ := hw
    have hx' := (QueryImpl.mem_support_extendState_run_iff _ _ _ _ _).1 hx
    simp only [hx'.2, hashAux] at hm
    rcases List.mem_cons.1 hm with h | h
    · exact absurd h (nonceLimbsV2_ne_limbs ptLimbs hlen _ _ _ _ _)
    · exact h
  have hP : Pr{let y ← (simulateQ (HL F G (deployedLimb F G g encode ptLimbs) pk sk)
        (adv.main pk)).run ((c₀, []), [])}[
          ∃ b m, pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b m ∈ y.2.2] =
      Pr{let y ← (simulateQ (HX F G g encode ptLimbs pk sk) (adv.main pk)).run ((c₀, []), ([], []))}[
        ∃ b m, pt2 ptLimbs t₀ t₁ pk (skLimbs sk) b m ∈ y.2.2.1] := by
    have h := HX_proj F G g encode ptLimbs pk sk (adv.main pk) ((c₀, []), ([], []))
    dsimp only at h
    rw [← h, prEvent_map]
    rfl
  have hR : postMain (deployedLimb F G g encode ptLimbs) pk
      (skFinderV2 F G g encode ptLimbs skLimbs t₀ t₁ adv).main =
      (simulateQ logImpl (adv.main pk)).run ([], []) >>= fun y =>
        (finishV2 F G g encode ptLimbs skLimbs t₀ t₁ pk y.1 y.2 >>= fun out =>
          (fun v => (out, v)) <$> simulateQ (liftAmb (M := Msg L) (S := F × F))
            ((deployedLimb F G g encode ptLimbs).verify pk out.1 out.2)) := by
    simp only [postMain, skFinderV2, bind_assoc]
  rw [hR, simulateQ_bind, StateT.run_bind, run_simulateQ_logImpl, bind_map_left]
  refine hL.trans (hP.le.trans (prEvent_le_prEvent_bind_of_support _ _ _ _ fun y hy hadvq => ?_))
  rw [prEvent_eq_one_iff]
  intro z hz
  obtain ⟨sk', hfind, hsk'⟩ := findSkV2_spec F G g ptLimbs skLimbs t₀ t₁ hpk.symm hadvq
  have hlen' := HX_len F G g encode ptLimbs pk sk (adv.main pk) (hS pk) _ y hy
  have hex : ∃ m, m ∉ y.2.2.2 := exists_not_mem (by simp only [List.length_nil] at hlen'; omega)
  have hinv := HX_inv F G g encode ptLimbs pk sk (adv.main pk) _ (by simp) y hy
  have hfresh : freshMsg y.2.2.2 y.1.1 ∉ y.2.2.2 := freshMsg_not_mem _ hex
  have hV : ((fun σ => (freshMsg y.2.2.2 y.1.1, σ)) <$>
        simulateQ (liftAmb (M := Msg L) (S := F × F))
        ((deployedLimb F G g encode ptLimbs).sign pk sk' (freshMsg y.2.2.2 y.1.1)) >>= fun out =>
          (fun v => (out, v)) <$> simulateQ (liftAmb (M := Msg L) (S := F × F))
            ((deployedLimb F G g encode ptLimbs).verify pk out.1 out.2)) =
      simulateQ (liftAmb (M := Msg L) (S := F × F))
        ((deployedLimb F G g encode ptLimbs).sign pk sk' (freshMsg y.2.2.2 y.1.1) >>= fun σ =>
          (fun b => ((freshMsg y.2.2.2 y.1.1, σ), b)) <$>
            (deployedLimb F G g encode ptLimbs).verify pk (freshMsg y.2.2.2 y.1.1) σ) := by
    simp [simulateQ_bind, simulateQ_map, bind_map_left]
  simp only [finishV2, hfind] at hz
  rw [hV, run_H2_liftAmb, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨h1, h2⟩ := forge_verifies F G g encode ptLimbs hsk' _ _ w hw
  refine ⟨?_, h2⟩
  dsimp only
  rw [h1]
  intro hmem
  obtain ⟨e, he, hee⟩ := List.mem_map.1 hmem
  exact hfresh (hee ▸ hinv e he)

/-- **`Pr[ADVQ₂ | W2]` is a key-recovery advantage**: at most the EUF-CMA advantage of
`skFinderV2 adv` against `deployedLimb`, when `adv` makes at most `qS < |Msg|` signing queries. -/
theorem advq2_le_skFinderV2 (hlen : ∀ x, (ptLimbs x).length = 12) [Fintype L]
    (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) {qS : ℕ}
    (hS : ∀ pk, IsQueryBoundP (adv.main pk)
      (IsSignQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F)) qS)
    (hqS : qS < Fintype.card (Msg L)) :
    Pr{let z ← loggedExp F G (deployedLimb F G g encode ptLimbs) adv.main}[
        ∃ b m, pt2 ptLimbs t₀ t₁ z.1.pk (skLimbs z.1.sk) b m ∈ z.2.2] ≤
      unforgeableAdvantage (ProbCompRuntime.rom (List L →ₒ Dig))
        (skFinderV2 F G g encode ptLimbs skLimbs t₀ t₁ adv) := by
  rw [unforgeableAdvantage_rom_eq, experiment_eq, loggedExp]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun k hk => ?_
  rw [prEvent_map, prEvent_map]
  refine (advq2_le_key F G g encode ptLimbs skLimbs t₀ t₁ hlen adv hS hqS k.1.1 k.1.2
    (keygen_pk F G g encode ptLimbs k hk) k.2).trans (prEvent_mono _ _ _ fun z hz => ?_)
  rw [UnforgeableTranscript.wins_eq_true_iff]
  exact hz

/-- The v2 finder's last step makes at most one limb-oracle query and no signing query. -/
theorem finishV2_bound (pk : G) (out : Msg L × (F × F)) (lg : Lg L) :
    IsQueryBoundP (finishV2 F G g encode ptLimbs skLimbs t₀ t₁ pk out lg)
        (IsHashQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F)) 1 ∧
      IsQueryBoundP (finishV2 F G g encode ptLimbs skLimbs t₀ t₁ pk out lg)
        (IsSignQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F)) 0 := by
  unfold finishV2
  split
  · rename_i sk' _
    simp only [isQueryBoundP_map_iff]
    refine ⟨?_, isQueryBoundP_simulateQ_zero _ fun t => by simp [liftAmb, IsSignQuery]⟩
    refine IsQueryBoundP.simulateQ_of_step
      (p := fun t => IsHashQuery (hs := List L →ₒ Dig) (M := Msg L) (S := F × F) (.inl t)) ?_
      (fun t ht => by simp [liftAmb]) (fun t ht => by simp [liftAmb, ht])
    rw [sign_deployedLimb]
    simpa using isQueryBoundP_bind (isQueryBoundP_liftM_unif F (Dig := Dig) (L := L) _)
      (m := 1) fun r _ => by
        rw [limbBody_eq, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
        exact fun _ => Nat.one_pos
  · exact ⟨trivial, trivial⟩

/-- **The v2 finder's budget**: `qS` signing and `qH + 1` limb-oracle queries. -/
theorem romQueryBound_skFinderV2 (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs))
    {qH qS : ℕ} (hQ : adv.RomQueryBound qH qS) :
    (skFinderV2 F G g encode ptLimbs skLimbs t₀ t₁ adv).RomQueryBound (qH + 1) qS := by
  intro pk
  obtain ⟨hh, hs⟩ := hQ pk
  have hlog : ∀ (p : (AS F L Dig).Domain → Prop) [DecidablePred p] (n : ℕ),
      IsQueryBoundP (adv.main pk) p n →
        IsQueryBoundP ((simulateQ logImpl (adv.main pk)).run ([], [])) p n := fun p _ n h =>
    h.simulateQ_run_of_step (fun t ht s => by simp [logImpl, isQueryBoundP_map_iff, ht])
      (fun t ht s => by simp [logImpl, isQueryBoundP_map_iff, ht]) _
  refine ⟨isQueryBoundP_bind (hlog _ _ hh) fun z _ =>
    (finishV2_bound F G g encode ptLimbs skLimbs t₀ t₁ pk z.1 z.2).1, ?_⟩
  have h2 := isQueryBoundP_bind (hlog _ _ hs) fun z _ =>
    (finishV2_bound F G g encode ptLimbs skLimbs t₀ t₁ pk z.1 z.2).2
  rw [add_zero] at h2
  exact h2

end finder

/-! ## The composed bound at the deployed parameters -/

section trunc

open Wallet.Cheetah Wallet.Cheetah.Curve

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

variable (G' : Type) [SampleableType (ZMod n)]
  [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
  [SampleableType Wallet.Refine.Dig]

/-- **EUF-CMA of the v2 deterministic signer, closed, with no `ρ ^ qS`.** For a forger `adv`
against `deployedDetV2` (nonce `encodeV2 (H(t₀ :: xy pk ++ m ++ sk), H(t₁ :: xy pk ++ m ++ sk))` on
the shared limb oracle, `t₀ ≠ t₁`) with at most `qS` signing and `qH` hash queries, pairwise
distinct signing messages and `qS < p ^ 5`, with `adv₂` the same program against the uniform-nonce
scheme `deployedLimb` and `advF = skFinderV2 adv₂` (`qS` signing, `qH + 1` hash queries):

1. `ε₀ ≤ ε₂ + ε_F + qS · n / p¹⁰` (`N = p⁵ · p⁵`);
2. the forking bound for `adv₂`: with `e₂ := ε₂ - (1/n + qS (2 qS + qH) / n)`,
   `e₂ (e₂ / (qH + qS + 1) - 3 / p ^ 4) ≤ Pr[the reduction of wrap adv₂ solves DLog]`;
3. the forking bound for `advF`: with `e_F := ε_F - (1/n + qS (2 qS + qH + 1) / n)`,
   `e_F (e_F / (qH + 1 + qS + 1) - 3 / p ^ 4) ≤ Pr[the reduction of wrap advF solves DLog]`. -/
theorem det_euf_cma_v2 [Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (hpt : Function.Injective ptLimbs) (skLimbs : ZMod n → Fin 8 → Fin p) (t₀ t₁ : Fin p)
    (ht : t₀ ≠ t₁)
    (adv : UnforgeableAdversary
      (deployedDetV2 (ZMod n) G' g' Wallet.Refine.encode encodeV2 ptLimbs skLimbs t₀ t₁))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) (hD : ∀ pk, SignDistinct (adv.main pk))
    (hqS : qS < p ^ 5) :
    let adv₂ : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) :=
      ⟨adv.main⟩
    let advF := skFinderV2 (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs t₀ t₁ adv₂
    let eps₂ := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv₂
    let epsF := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) advF
    let e₂ := eps₂ - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    let eF := epsF - ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + 1 + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv ≤
        eps₂ + epsF + qS * ((n : ℝ≥0∞) / (N : ℝ≥0∞)) ∧
      e₂ * (e₂ / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs adv₂).main⟩) (qH + qS))}[
              x = true] ∧
      eF * (eF / ((qH + 1 + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
        Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
          Wallet.Refine.encode (G' × Msg (Fin p))
          (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
            ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs advF).main⟩) (qH + 1 + qS))}[
              x = true] := by
  intro adv₂ advF eps₂ epsF e₂ eF
  have hcard : qS < Fintype.card (Msg (Fin p)) := by
    simpa [Msg, Fintype.card_fun, Fintype.card_fin] using hqS
  refine ⟨?_, deployed_euf_cma_keyprefixed_trunc G' g' hg ptLimbs hlen hpt adv₂ qS qH hQ,
    deployed_euf_cma_keyprefixed_trunc G' g' hg ptLimbs hlen hpt advF qS (qH + 1)
      (romQueryBound_skFinderV2 (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs t₀ t₁ adv₂ hQ)⟩
  -- W0 → W1 (shared oracle against fresh pairs)
  have h0 := det_le_fresh_or_bad_v2 (ZMod n) G' g' Wallet.Refine.encode encodeV2 ptLimbs skLimbs
    t₀ t₁ hlen ht adv hD (fun z => z.wins = true)
  -- W1 → W2 (additive hybrid) on `win ∨ BAD₂`
  have h1 := fresh_v2_le_uniform G' g' ptLimbs adv₂ qH qS hQ (fun z => z.1.wins = true ∨
    ∃ b m, (z.2 (pt2 ptLimbs t₀ t₁ z.1.pk (skLimbs z.1.sk) b m)).isSome)
  -- `BAD₂` in W2 is the key finder's advantage
  have h2 := bad2_le_adv_queried (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs t₀ t₁ hlen
    (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) ($ᵗ ZMod n)
    (sign_deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs) rfl adv.main (fun _ => False)
  have h3 := advq2_le_skFinderV2 (ZMod n) G' g' Wallet.Refine.encode ptLimbs skLimbs t₀ t₁ hlen
    adv₂ (fun pk => (hQ pk).2) hcard
  have hbad : Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment adv₂)).run ∅}[
        ∃ b m, (z.2 (pt2 ptLimbs t₀ t₁ z.1.pk (skLimbs z.1.sk) b m)).isSome] ≤ epsF :=
    (prEvent_mono _ _ _ fun z h => Or.inr h).trans
      (h2.trans ((prEvent_mono _ _ _ fun z h => h.resolve_left id).trans h3))
  have hwin : Pr{let z ← (simulateQ (List (Fin p) →ₒ Wallet.Refine.Dig).romImpl
        (unforgeableTranscriptExperiment adv₂)).run ∅}[z.1.wins = true] = eps₂ :=
    (unforgeableAdvantage_rom_eq adv₂).symm
  rw [unforgeableAdvantage_rom_eq]
  refine h0.trans (h1.trans ?_)
  gcongr
  exact (prEvent_or_le _ _ _).trans (add_le_add hwin.le hbad)

omit [SampleableType (ZMod n)] [SampleableType Wallet.Refine.Dig] in
/-- **The nonce term is negligible**: for `qS ≤ 2⁴⁰`, `qS · n / p¹⁰ < 2⁻³⁰⁰`. -/
theorem qS_mul_tv_lt {qS : ℕ} (hqS : qS ≤ 2 ^ 40) :
    (qS : ℝ≥0∞) * ((n : ℝ≥0∞) / (N : ℝ≥0∞)) < 1 / ((2 ^ 300 : ℕ) : ℝ≥0∞) :=
  lt_of_le_of_lt (by gcongr) qS_tv_lt

end trunc

end Wallet.Refine.NonceV2Euf
