import Wallet.Refine.Full
import VCVio.CryptoFoundations.SignatureAlg.Routed

/-!
# Key prefixing at the level of the EUF-CMA game (part C)

The modelled Cheetah signer hashes the limb list `xy R ++ xy pk ++ m` (12 + 12 + 5 limbs) with one
random oracle on limb lists. `KeyPrefix.lean` covers only the scheme's own queries. Here the whole
game is transferred, by **re-pinning the model to key-prefixed messages**: the model scheme is
`deployedFull` over the message space `G × Msg` (a message is a pair `(pk, m)`), hashing
`((pk, m), R)`, and the deployed scheme is its key-prefixed form (`keyPrefix`) with every typed
hash query encoded into a limb list by **one fixed, key-independent, injective** encoding
`limbEncoding` (`((pk, m), R) ↦ ptLimbs R ++ ptLimbs pk ++ m`).

* `limbs_injective`: the encoding is injective for an injective `ptLimbs` of fixed length 12.
* `limbEncoding`: the `RandomOracleEncoding` (route = left inverse on the image, trunc = id,
  complete = keep the typed answer; built with `RandomOracleEncoding.ofSplit`, tail `Unit`).
  `not_clash`: no clash is possible.
* `keyPrefix`, `prefixAdv`: the key-prefix transform and the adversary wrapper that prefixes its
  own `pk` to every signing query and to its forgery; `mem_prefixLog_iff` (freshness transfers)
  and `unforgeableExperiment_prefixAdv` (the two experiments are the same computation).
* `advantage_limb_le`: the advantage of a deployed limb-hashing adversary (random oracle on limb
  lists) is at most the advantage of `wrap adv` against the model over `G × Msg` (random oracle on
  `((pk, m), R)`), with the same `qS`, `qH` (`romQueryBound_wrap`).
* `deployed_euf_cma_keyprefixed`: composed with `Full.deployed_euf_cma_full`.

Raw hash queries of the adversary need no separate table: the router of the encoding
(`RandomOracleEncoding.tableRouter`) answers a limb list in the image by the model oracle at the
decoded point (completed, here unchanged) and any other list by its own lazy random oracle on the
limb domain.

## VCVio aae1c9cb lemmas used

* `RandomOracleEncoding.prEvent_simulateQ_romImpl_run_unforgeableTranscriptExperiment_le`
  (Routed.lean:639), with `Ek := fun _ => E` so `hE` is `rfl`.
* `RandomOracleEncoding.ofSplit` (Encoded.lean:132), `RandomOracleEncoding.Clash` (Encoded:299).
* `romQueryBound_route_tableRouter` (Routed.lean:561), `IsQueryBoundP.simulateQ_of_step`,
  `isQueryBoundP_congr_pred`, `isQueryBoundP_map_iff`.
* `map_wins_unforgeableTranscriptExperiment` (Transcript.lean:167), `ProbCompRuntime.rom_evalDist`,
  `prEvent_eq_evalDist_singleton`, `prEvent_map`, `prEvent_congr`.
* `Wire.runWithSigningOracle_map`, `QueryLog.wasQueried_eq_decide_mem_map_fst`.

Scope (labels): single user; the group, the field and `ptLimbs` are generic (the Cheetah instance
must supply `ptLimbs` injective of length 12 on the points that occur, incl. the identity);
digests are modelled as `Fin 5 → L` with canonical limbs (canonicity not discharged here).
-/

set_option autoImplicit false

open OracleComp OracleSpec SignatureAlg DiffieHellman
open scoped ENNReal

namespace Wallet.Refine.KeyPrefixGame

/-! ## The key-prefix transform and the adversary wrapper -/

section prefixing

variable {ι : Type} {spec : OracleSpec ι} {PK M SK S : Type}

/-- The key-prefixed form of a scheme over messages `PK × M`: sign and verify `m` as `(pk, m)`. -/
def keyPrefix (alg : SignatureAlg (OracleComp spec) (PK × M) PK SK S) :
    SignatureAlg (OracleComp spec) M PK SK S where
  keygen := alg.keygen
  sign pk sk m := alg.sign pk sk (pk, m)
  verify pk m σ := alg.verify pk (pk, m) σ

/-- Forward ambient queries; send a signing query `m` as `(pk, m)`. -/
def prefixImpl (pk : PK) :
    QueryImpl (spec + (M →ₒ S)) (OracleComp (spec + (PK × M →ₒ S)))
  | .inl t => (query (spec := spec + (PK × M →ₒ S)) (.inl t) : OracleComp _ _)
  | .inr m => (query (spec := spec + (PK × M →ₒ S)) (.inr (pk, m)) : OracleComp _ S)

/-- The wrapper: an adversary against the key-prefixed scheme becomes an adversary against the
scheme over `PK × M` that prefixes its own `pk` to every signing query and to its forgery. -/
def prefixAdv {alg : SignatureAlg (OracleComp spec) (PK × M) PK SK S}
    (adv : UnforgeableAdversary (keyPrefix alg)) : UnforgeableAdversary alg where
  main pk := (fun out : M × S => ((pk, out.1), out.2)) <$>
    simulateQ (prefixImpl pk) (adv.main pk)

/-- A signing log with `pk` prefixed to every message. -/
def prefixLog (pk : PK) (log : QueryLog (M →ₒ S)) : QueryLog (PK × M →ₒ S) :=
  log.map fun e => ⟨(pk, e.1), e.2⟩

/-- **Freshness transfers**: `(pk, m)` is in the prefixed log iff `m` is in the log. -/
theorem mem_prefixLog_iff (pk : PK) (log : QueryLog (M →ₒ S)) (m : M) :
    (pk, m) ∈ (prefixLog pk log).map (fun e => e.1) ↔ m ∈ log.map (fun e => e.1) := by
  simp [prefixLog]

/-- The wrapped signing stage is the key-prefixed signing stage with the log prefixed. -/
theorem run_prefixImpl (alg : SignatureAlg (OracleComp spec) (PK × M) PK SK S) (pk : PK) (sk : SK)
    {α : Type} (oa : OracleComp (spec + (M →ₒ S)) α) :
    alg.runWithSigningOracle pk sk (simulateQ (prefixImpl pk) oa) =
      (fun z => (z.1, prefixLog pk z.2)) <$> (keyPrefix alg).runWithSigningOracle pk sk oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [runWithSigningOracle, prefixLog]
  | query_bind t k ih =>
    simp only [runWithSigningOracle, signingOracle, QueryImpl.passthrough_add] at ih
    cases t with
    | inl t =>
      simp [runWithSigningOracle, prefixImpl, signingOracle, QueryImpl.passthrough_add, ih]
    | inr m =>
      simp [runWithSigningOracle, prefixImpl, signingOracle, keyPrefix, QueryImpl.passthrough_add,
        ih, prefixLog]

open scoped Classical in
/-- **The wrapper is exact**: its experiment against the scheme over `PK × M` is the experiment of
the original adversary against the key-prefixed scheme. -/
theorem unforgeableExperiment_prefixAdv (alg : SignatureAlg (OracleComp spec) (PK × M) PK SK S)
    (adv : UnforgeableAdversary (keyPrefix alg)) :
    unforgeableExperiment (prefixAdv adv) = unforgeableExperiment adv := by
  simp only [unforgeableExperiment, prefixAdv, Wire.runWithSigningOracle_map, run_prefixImpl,
    bind_map_left]
  change alg.keygen >>= _ = alg.keygen >>= _
  refine bind_congr fun keys => bind_congr fun w => ?_
  simp [keyPrefix, QueryLog.wasQueried_eq_decide_mem_map_fst, mem_prefixLog_iff]

end prefixing

section bounds

variable {ι : Type} {hs : OracleSpec ι} {PK M SK S : Type}

/-- The wrapper keeps the hash and signing budgets. -/
theorem romQueryBound_prefixAdv {alg : SignatureAlg (OracleComp (unifSpec + hs)) (PK × M) PK SK S}
    {adv : UnforgeableAdversary (keyPrefix alg)} {qh qs : ℕ} (h : adv.RomQueryBound qh qs) :
    (prefixAdv adv).RomQueryBound qh qs := by
  intro pk
  obtain ⟨hh, hsq⟩ := h pk
  refine ⟨?_, ?_⟩ <;> simp only [prefixAdv, isQueryBoundP_map_iff]
  · refine hh.simulateQ_of_step ?_ ?_
    · rintro ((n | x) | m) ht <;> simp [prefixImpl, IsHashQuery, isQueryBoundP_query_iff] at ht ⊢
    · rintro ((n | x) | m) ht <;> simp [prefixImpl, IsHashQuery, isQueryBoundP_query_iff] at ht ⊢
  · refine hsq.simulateQ_of_step ?_ ?_
    · rintro ((n | x) | m) ht <;> simp [prefixImpl, IsSignQuery, isQueryBoundP_query_iff] at ht ⊢
    · rintro ((n | x) | m) ht <;> simp [prefixImpl, IsSignQuery, isQueryBoundP_query_iff] at ht ⊢

/-- The random-oracle runtime does not depend on the `DecidableEq` instance of the domain. -/
theorem rom_decEq_congr [∀ t, SampleableType (hs.Range t)] (i₁ i₂ : DecidableEq ι)
    (c : hs.QueryCache) :
    @ProbCompRuntime.rom ι hs i₁ _ c = @ProbCompRuntime.rom ι hs i₂ _ c := by
  cases Subsingleton.elim i₁ i₂
  rfl

/-- The advantage in the random-oracle runtime is the winning probability of the transcript. -/
theorem unforgeableAdvantage_rom_eq [DecidableEq ι] [∀ t, SampleableType (hs.Range t)]
    {alg : SignatureAlg (OracleComp (unifSpec + hs)) M PK SK S} (adv : UnforgeableAdversary alg) :
    unforgeableAdvantage (ProbCompRuntime.rom hs) adv =
      Pr{let z ← (simulateQ hs.romImpl (unforgeableTranscriptExperiment adv)).run ∅}[
        z.1.wins = true] := by
  rw [unforgeableAdvantage, ProbCompRuntime.rom_evalDist, ← map_wins_unforgeableTranscriptExperiment,
    simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
    ← prEvent_eq_evalDist_singleton, prEvent_map]

end bounds

/-! ## The limb encoding -/

section encoding

variable {G L : Type} (ptLimbs : G → List L)

/-- Message digests: five limbs. -/
abbrev Msg (L : Type) := Fin 5 → L

/-- The typed hash points of the model over key-prefixed messages: `((pk, m), R)`. -/
abbrev Pt (G L : Type) := (G × Msg L) × G

/-- The deployed hash input: `xy R ++ xy pk ++ m`. -/
def limbs (t : Pt G L) : List L := ptLimbs t.2 ++ ptLimbs t.1.1 ++ List.ofFn t.1.2

/-- The limb encoding is injective for an injective point encoding of fixed length 12. -/
theorem limbs_injective (hlen : ∀ x, (ptLimbs x).length = 12)
    (hinj : Function.Injective ptLimbs) : Function.Injective (limbs ptLimbs) := by
  rintro ⟨⟨pk, m⟩, R⟩ ⟨⟨pk', m'⟩, R'⟩ h
  simp only [limbs] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hlen])
  obtain ⟨h3, h4⟩ := List.append_inj h1 (by simp [hlen])
  rw [hinj h3, hinj h4, List.ofFn_injective h2]

open Classical in
/-- Decoding: the left inverse of `limbs` on its image, `none` off the image. -/
noncomputable def limbRoute (x : List L) : Option (Pt G L) :=
  if h : ∃ t, limbs ptLimbs t = x then some h.choose else none

theorem limbs_eq_of_limbRoute_eq_some {x : List L} {t : Pt G L} (h : limbRoute ptLimbs x = some t) :
    limbs ptLimbs t = x := by
  unfold limbRoute at h
  split_ifs at h with hx
  · cases h; exact hx.choose_spec

theorem isSome_limbRoute_limbs (t : Pt G L) : (limbRoute ptLimbs (limbs ptLimbs t)).isSome := by
  unfold limbRoute
  split_ifs with h
  · rfl
  · exact absurd ⟨t, rfl⟩ h

variable (Dig : Type) [SampleableType Dig]

/-- **The fixed limb encoding** of the model oracle on `((pk, m), R)` into the random oracle on
limb lists: encode by `limbs`, decode by `limbRoute`, typed answer = the whole digest. It does not
depend on the game's key. -/
noncomputable def limbEncoding : RandomOracleEncoding (Pt G L →ₒ Dig) (List L) Dig :=
  RandomOracleEncoding.ofSplit (Tail := fun _ => Unit) (limbs ptLimbs) (limbRoute ptLimbs)
    (fun h => limbs_eq_of_limbRoute_eq_some ptLimbs h) (isSome_limbRoute_limbs ptLimbs)
    (fun _ => (Equiv.prodPUnit Dig).symm)

/-- No two typed points share an encoding, so no clash ever happens. -/
theorem not_clash (hinj : Function.Injective (limbs ptLimbs)) (c : (Pt G L →ₒ Dig).QueryCache) :
    ¬ (limbEncoding ptLimbs Dig).Clash c := by
  rintro ⟨q, q', hne, -, -, h⟩
  exact hne (hinj h)

end encoding

/-! ## The deployed limb-hashing scheme and the game-level transfer -/

section game

open Wallet.Refine.Full Wallet.Refine.Deployed Wallet.Refine.Keygen

variable (F : Type) [Field F] [SampleableType F] [Fintype F] [DecidableEq F]
variable (G : Type) [AddCommGroup G] [Module F G] [SampleableType G] [DecidableEq G]
variable {Dig : Type} [SampleableType Dig]
variable (g : G) (encode : Dig → F) {L : Type} [DecidableEq L] (ptLimbs : G → List L)

/-- The model: the deployed-form scheme over key-prefixed messages `G × Msg L`. -/
noncomputable abbrev model := deployedFull F G g encode (G × Msg L)

/-- **The deployed limb-hashing scheme**: the key-prefixed model with every hash query
`((pk, m), R)` sent to the random oracle on limb lists at `ptLimbs R ++ ptLimbs pk ++ m`. -/
noncomputable abbrev deployedLimb :
    SignatureAlg (OracleComp (unifSpec + (List L →ₒ Dig))) (Msg L) G F (F × F) :=
  (keyPrefix (model F G g encode (L := L))).map
    (simulateQ' ((limbEncoding ptLimbs Dig).encodeImpl ∘ₛ liftTypedImpl))

/-- The routed adversary: raw limb-list queries answered by the router of `limbEncoding`. -/
noncomputable def routed (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) :
    UnforgeableAdversary (keyPrefix (model F G g encode (L := L))) :=
  (adv.mapOracles liftRawImpl
    (sigAlg' := (keyPrefix (model F G g encode (L := L))).map (simulateQ' liftTypedImpl))).route
    (sigAlg := keyPrefix (model F G g encode (L := L)))
    (fun _ => (limbEncoding ptLimbs Dig).tableRouter) ∅

/-- The wrapped adversary against the model over `G × Msg L`. -/
noncomputable def wrap (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) :
    UnforgeableAdversary (model F G g encode (L := L)) :=
  prefixAdv (routed F G g encode ptLimbs adv)

/-- The wrapped adversary keeps the hash and signing budgets of the deployed adversary. -/
theorem romQueryBound_wrap (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs))
    {qh qs : ℕ} (h : adv.RomQueryBound qh qs) :
    (wrap F G g encode ptLimbs adv).RomQueryBound qh qs :=
  romQueryBound_prefixAdv (RandomOracleEncoding.romQueryBound_route_tableRouter
    (Ek := fun _ => limbEncoding ptLimbs Dig) h ∅)

/-- **Game-level key prefixing.** The EUF-CMA advantage of a deployed limb-hashing adversary
(random oracle on limb lists) is at most that of the wrapped adversary against the model over
key-prefixed messages (random oracle on `((pk, m), R)`). -/
theorem advantage_limb_le (hinj : Function.Injective (limbs ptLimbs))
    (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) :
    unforgeableAdvantage (ProbCompRuntime.rom (List L →ₒ Dig)) adv ≤
      unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) (G × Msg L))
        (wrap F G g encode ptLimbs adv) := by
  have h1 := RandomOracleEncoding.prEvent_simulateQ_romImpl_run_unforgeableTranscriptExperiment_le
    (limbEncoding ptLimbs Dig) (sigAlg := keyPrefix (model F G g encode (L := L))) adv
    (Ek := fun _ => limbEncoding ptLimbs Dig) (fun _ _ => rfl) (fun z => z.wins = true)
  have h2 := unforgeableAdvantage_rom_eq (hs := (Pt G L →ₒ Dig)) (routed F G g encode ptLimbs adv)
  have h3 : unforgeableAdvantage (FiatShamir.runtime (Commit := G) (Chal := Dig) (G × Msg L))
      (wrap F G g encode ptLimbs adv) =
      unforgeableAdvantage (ProbCompRuntime.rom (Pt G L →ₒ Dig)) (routed F G g encode ptLimbs adv) := by
    -- `FiatShamir.runtime` carries the classical `DecidableEq` instance on the hash domain
    rw [show FiatShamir.runtime (Commit := G) (Chal := Dig) (G × Msg L) =
      ProbCompRuntime.rom (Pt G L →ₒ Dig) from rom_decEq_congr _ _ _]
    simp only [unforgeableAdvantage, wrap, unforgeableExperiment_prefixAdv]
  rw [unforgeableAdvantage_rom_eq, h3, h2]
  refine h1.trans (prEvent_mono _ _ _ ?_)
  exact fun z hz => hz.resolve_right (not_clash ptLimbs Dig hinj z.2)

omit [Field F] [SampleableType F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
  [SampleableType G] [DecidableEq G] [SampleableType Dig] in
/-- The budget in the form used by `Full.deployed_euf_cma_full`. -/
theorem signHashQueryBound_of_romQueryBound {M S : Type}
    {alg : SignatureAlg (OracleComp (unifSpec + (M × G →ₒ Dig))) M G F S}
    {adv : UnforgeableAdversary alg} {qh qs : ℕ} (h : adv.RomQueryBound qh qs) (pk : G) :
    FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := Dig) (S' := S)
      (oa := adv.main pk) qs qh := by
  obtain ⟨hh, hsq⟩ := h pk
  refine ⟨(isQueryBoundP_congr_pred ?_).1 hsq, (isQueryBoundP_congr_pred ?_).1 hh⟩
  · rintro ((n | x) | m) <;> simp [IsSignQuery]
  · rintro ((n | x) | m) <;> simp [IsHashQuery]

/-- **EUF-CMA of the deployed limb-hashing scheme.** For a forger against the deployed scheme
(random oracle on limb lists, hash input `ptLimbs R ++ ptLimbs pk ++ m`) making `qS` signing and
`qH` hash queries, with `ε` its advantage,
`ε' := ε - (1/|F| + qS (2 qS + qH) / |F|)` satisfies
`ε' (ε' / (qH + qS + 1) - κ / |Dig|) ≤ Pr[the named reduction of wrap adv solves DLog]`. -/
theorem deployed_euf_cma_keyprefixed [Fintype Dig] [Inhabited Dig]
    (hg : Function.Bijective (· • g : F → G)) (κ : ℕ)
    (hκ : ∀ c : F, (Finset.univ.filter fun d : Dig => encode d = c).card ≤ κ)
    (hlen : ∀ x, (ptLimbs x).length = 12) (hpt : Function.Injective ptLimbs)
    (adv : UnforgeableAdversary (deployedLimb F G g encode ptLimbs)) (qS qH : ℕ)
    (hQ : adv.RomQueryBound qH qS) :
    let eps := unforgeableAdvantage (ProbCompRuntime.rom (List L →ₒ Dig)) adv -
      ((Fintype.card F : ℝ≥0∞)⁻¹ +
        (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((Fintype.card F : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Dig) ≤
      Pr{let x ← dlogExperiment g (Wallet.Sep.SchnorrSep.dlogReductionSep F G g encode (G × Msg L)
        (reduce F G g encode (G × Msg L) ⟨(wrap F G g encode ptLimbs adv).main⟩) (qH + qS))}[
          x = true] := by
  intro eps
  have h := deployed_euf_cma_full F G g encode (G × Msg L) hg κ hκ (wrap F G g encode ptLimbs adv)
    qS qH (signHashQueryBound_of_romQueryBound F G (romQueryBound_wrap F G g encode ptLimbs adv hQ))
  refine le_trans ?_ h
  have hle := advantage_limb_le F G g encode ptLimbs (limbs_injective ptLimbs hlen hpt) adv
  gcongr
  all_goals exact tsub_le_tsub_right hle _

end game

section trunc

open Wallet.Cheetah Wallet.Cheetah.Curve

attribute [local irreducible] Wallet.Cheetah.p Wallet.Cheetah.Curve.n

variable (G' : Type) [SampleableType (ZMod n)]
  [AddCommGroup G'] [Module (ZMod n) G'] [SampleableType G'] [DecidableEq G']
  [SampleableType Wallet.Refine.Dig]

/-- **The deployed limb-hashing bound at the deployed `trunc-g-order` encoding**: limbs in
`Fin p`, digests `Fin 5 → Fin p`, scalars `ZMod n`, so `κ / |Dig| = 3 / p ^ 4`. -/
theorem deployed_euf_cma_keyprefixed_trunc [hn : Fact (Nat.Prime n)] (g' : G')
    (hg : Function.Bijective (· • g' : ZMod n → G'))
    (ptLimbs : G' → List (Fin p)) (hlen : ∀ x, (ptLimbs x).length = 12)
    (hpt : Function.Injective ptLimbs)
    (adv : UnforgeableAdversary (deployedLimb (ZMod n) G' g' Wallet.Refine.encode ptLimbs))
    (qS qH : ℕ) (hQ : adv.RomQueryBound qH qS) :
    let eps := unforgeableAdvantage (ProbCompRuntime.rom (List (Fin p) →ₒ Wallet.Refine.Dig)) adv -
      ((n : ℝ≥0∞)⁻¹ + (qS : ℝ≥0∞) * (qS + (qH + qS : ℕ)) * ((n : ℝ≥0∞)⁻¹))
    eps * (eps / ((qH + qS : ℕ) + 1 : ENNReal) - 3 / (p : ℝ≥0∞) ^ 4) ≤
      Pr{let x ← dlogExperiment g' (Wallet.Sep.SchnorrSep.dlogReductionSep (ZMod n) G' g'
        Wallet.Refine.encode (G' × Msg (Fin p))
        (Deployed.reduce (ZMod n) G' g' Wallet.Refine.encode (G' × Msg (Fin p))
          ⟨(wrap (ZMod n) G' g' Wallet.Refine.encode ptLimbs adv).main⟩) (qH + qS))}[x = true] := by
  have h := deployed_euf_cma_keyprefixed (ZMod n) G' g' Wallet.Refine.encode ptLimbs hg (3 * p)
    Wallet.Refine.card_fibre_le hlen hpt adv qS qH hQ
  rw [Wallet.Refine.kappa_div_card, ZMod.card] at h
  exact h

end trunc

end Wallet.Refine.KeyPrefixGame
