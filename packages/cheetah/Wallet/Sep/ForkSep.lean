/-
  Adapted from VCVio (https://github.com/Verified-zkEVM/VCVio, commit aae1c9cb),
  file VCVio/CryptoFoundations/FiatShamir/Sigma/Fork.lean. License: Apache-2.0.
  Upstream copyright: Copyright (c) 2024 Devon Tuma. All rights reserved. Released under Apache 2.0
  license as described in the LICENSE file of VCVio.
  Modified from the original: the declarations marked "adapted from" below are copies that use the
  separated fork `Wallet.Sep.contextForkSep` and a separation map `sep : Chal → Chal'` in place of the
  upstream fork and challenge-inequality; they live in namespace `Wallet.Sep`.
-/
import VCVio.CryptoFoundations.FiatShamir.Sigma.Fork
import Wallet.Sep.ReplayForkSep

/-!
# Fiat-Shamir replay forking with separated challenges

Copies of `FiatShamir.Fork.runTrace_target_eq_of_mem_contextFork` and
`FiatShamir.Fork.replayForkingBound` (VCVio aae1c9cb
`VCVio/CryptoFoundations/FiatShamir/Sigma/Fork.lean:1225,1364`) for the separated fork
`Wallet.Sep.contextForkSep`. See the header comment of `Wallet/Sep/ReplayForkSep.lean`.
-/

open OracleComp OracleSpec FiatShamir FiatShamir.Fork
open scoped ENNReal
open scoped OracleSpec.PrimitiveQuery

attribute [local implicit_reducible] FreeMonoid PFunctor.Idx

namespace Wallet.Sep

variable {Stmt Wit Commit PrvState Chal Resp : Type} {rel : Stmt → Wit → Bool}
variable (σ : SigmaProtocol Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (M : Type)
variable {Chal' : Type} [DecidableEq Chal']

/-- If two successful separated forks select the same fork index, their forgery targets agree.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/FiatShamir/Sigma/Fork.lean:1225,
-- Apache-2.0 -/
lemma runTrace_target_eq_of_mem_contextForkSep
    [DecidableEq M] [DecidableEq Commit] [SampleableType Chal]
    (sep : Chal → Chal')
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) (pk : Stmt)
    (x₁ x₂ : Trace Commit Chal Resp M)
    (s : Fin (qH + 1))
    (hsup : some (x₁, x₂) ∈ support (contextForkSep (runTrace σ hr M nmaAdv pk)
      (fun j : ℕ ⊕ Unit => match j with | .inl _ => 0 | .inr () => qH) (Sum.inr ()) sep
      (forkPoint Commit Chal Resp M qH)))
    (h₁ : forkPoint Commit Chal Resp M qH x₁ = some s)
    (h₂ : forkPoint Commit Chal Resp M qH x₂ = some s) :
    x₁.target = x₂.target := by
  let qb : ℕ ⊕ Unit → ℕ := fun j => match j with | .inl _ => 0 | .inr () => qH
  let cf := forkPoint Commit Chal Resp M qH
  let main := runTrace σ hr M nmaAdv pk
  obtain ⟨path, s', located, second, hpath, hcf₁,
      _hne, _hcf₂, hx₁, hx₂⟩ :=
    contextForkSep_success main qb (Sum.inr ()) sep cf hsup
  have hs' : s' = s := by
    apply Option.some.inj
    calc
      some s' = cf (PFunctor.FreeM.output main path) := hcf₁.symm
      _ = cf x₁ := by rw [hx₁]
      _ = some s := h₁
  subst s'
  let commonLog : QueryLog (wrappedSpec Chal) := located.occurrence.before
  have hfirst := replayPathResult_mem_support_replayFirstRun main path hpath
  have hsecond := replayPathResult_mem_support_replayFirstRun main second.path
    (mem_support_replayFirstPath main second.path)
  have hxlog₁ : (x₁, (replayPathResult main path).2) ∈
      support (replayFirstRun main) := by
    simpa [replayPathResult, pathLogResult, hx₁] using hfirst
  have hxlog₂ : (x₂, (replayPathResult main second.path).2) ∈
      support (replayFirstRun main) := by
    simpa [replayPathResult, pathLogResult, hx₂] using hsecond
  have hlog₁ : (replayPathResult main path).2 =
      commonLog ++
        (⟨Sum.inr (), located.completion.answer⟩ ::
          (replayPathResult (located.occurrence.resume
            located.completion.answer) located.completion.suffix).2) := by
    have htrace := congrArg
      (fun p : PFunctor.FreeM.Path main =>
        (show QueryLog (wrappedSpec Chal) from
          PFunctor.FreeM.Path.trace main p)) located.path_eq
    calc
      (replayPathResult main path).2
          = (replayPathResult main located.completion.path).2 := htrace.symm
      _ = _ := by
        change PFunctor.FreeM.Path.trace main located.completion.path =
          List.append
            (show PFunctor.TraceList (wrappedSpec Chal).toPFunctor from
              commonLog)
            (⟨Sum.inr (), located.completion.answer⟩ ::
              PFunctor.FreeM.Path.trace
                (located.occurrence.resume located.completion.answer)
                located.completion.suffix)
        unfold commonLog
        exact PFunctor.FreeM.Cursor.Occurrence.trace_plug
          located.occurrence located.completion.answer
            located.completion.suffix
  have hlog₂ : (replayPathResult main second.path).2 =
      commonLog ++
        (⟨Sum.inr (), second.answer⟩ ::
          (replayPathResult (located.occurrence.resume second.answer)
            second.suffix).2) := by
    change PFunctor.FreeM.Path.trace main second.path =
      List.append
        (show PFunctor.TraceList (wrappedSpec Chal).toPFunctor from
          commonLog)
        (⟨Sum.inr (), second.answer⟩ ::
          PFunctor.FreeM.Path.trace
            (located.occurrence.resume second.answer) second.suffix)
    unfold commonLog
    exact PFunctor.FreeM.Cursor.Occurrence.trace_plug
      located.occurrence second.answer second.suffix
  have htakeEq := runTrace_queryLog_take_eq σ hr M (Resp := Resp) nmaAdv pk
    (x₁ := x₁) (x₂ := x₂)
    (outerLog₁ := (replayPathResult main path).2)
    (outerLog₂ := (replayPathResult main second.path).2)
    hxlog₁ hxlog₂
    (p := commonLog)
    (v₁ := located.completion.answer) (v₂ := second.answer)
    (rest₁ := (replayPathResult (located.occurrence.resume
      located.completion.answer) located.completion.suffix).2)
    (rest₂ := (replayPathResult (located.occurrence.resume second.answer)
      second.suffix).2) hlog₁ hlog₂
  have hprefixCount : commonLog.countQ
      (fun x => x = Sum.inr ()) = (↑s : ℕ) := by
    calc
      commonLog.countQ (fun x => x = Sum.inr ()) =
          PFunctor.TraceList.occurrences (P := (wrappedSpec Chal).toPFunctor)
            (Sum.inr ())
            (show PFunctor.TraceList (wrappedSpec Chal).toPFunctor from
              commonLog) := QueryLog.countQ_eq_occurrences commonLog (Sum.inr ())
      _ = (↑s : ℕ) := by
        simp [commonLog]
  rw [hprefixCount] at htakeEq
  have htgt₁ : x₁.queryLog[(↑s : ℕ)]? = some x₁.target :=
    forkPoint_getElem?_eq_some_target (M := M) (Commit := Commit) (Resp := Resp)
      (Chal := Chal) h₁
  have htgt₂ : x₂.queryLog[(↑s : ℕ)]? = some x₂.target :=
    forkPoint_getElem?_eq_some_target (M := M) (Commit := Commit) (Resp := Resp)
      (Chal := Chal) h₂
  have hgetElemTake (l : List (M × Commit)) :
      (l.take ((↑s : ℕ) + 1))[(↑s : ℕ)]? = l[(↑s : ℕ)]? :=
    List.getElem?_take_of_lt (Nat.lt_succ_self _)
  apply Option.some.inj
  rw [← htgt₁, ← htgt₂, ← hgetElemTake x₁.queryLog,
    ← hgetElemTake x₂.queryLog, htakeEq]

/-- Managed-RO replay-fork bound with separated challenges.
-- adapted from VCVio aae1c9cb VCVio/CryptoFoundations/FiatShamir/Sigma/Fork.lean:1364,
-- Apache-2.0 -/
theorem replayForkingBoundSep
    [DecidableEq M] [DecidableEq Commit]
    [SampleableType Chal] [Fintype Chal]
    [UniformAnswerMeasure (wrappedSpec Chal)]
    (sep : Chal → Chal') (κ : ℕ)
    (hκ : ∀ c' : Chal', (Finset.univ.filter fun c : Chal => sep c = c').card ≤ κ)
    (nmaAdv : SignatureAlg.ManagedRoNmaAdversary
      (FiatShamir.inROM σ hr M))
    (qH : ℕ) (pk : Stmt)
    (P_out : Trace Commit Chal Resp M →
      QueryLog (unifSpec + (Unit →ₒ Chal)) → Prop)
    (hP : ∀ {x log},
      (x, log) ∈ support (replayFirstRun (runTrace σ hr M nmaAdv pk)) →
      P_out x log)
    (hreach : CfReachable (runTrace σ hr M nmaAdv pk)
      (fun j : ℕ ⊕ Unit => match j with | .inl _ => 0 | .inr () => qH) (Sum.inr ())
      (forkPoint Commit Chal Resp M qH)) :
    let wrappedMain := runTrace σ hr M nmaAdv pk
    let cf := forkPoint Commit Chal Resp M qH
    let qb : ℕ ⊕ Unit → ℕ := fun j => match j with | .inl _ => 0 | .inr () => qH
    let acc := Pr{let x ← wrappedMain}[(cf x).isSome]
    acc * (acc / (qH + 1 : ENNReal) - (κ : ℝ≥0∞) / Fintype.card Chal) ≤
      Pr{let r ← contextForkSep wrappedMain qb (Sum.inr ()) sep cf}[
          ∃ (x₁ x₂ : Trace Commit Chal Resp M)
            (s : Fin (qH + 1)) (log₁ log₂ : QueryLog (unifSpec + (Unit →ₒ Chal))),
            r = some (x₁, x₂) ∧
            cf x₁ = some s ∧
            cf x₂ = some s ∧
            (∃ ω₁ ω₂ : Chal,
              QueryLog.getQueryValue? log₁ (Sum.inr ()) ↑s = some ω₁ ∧
              QueryLog.getQueryValue? log₂ (Sum.inr ()) ↑s = some ω₂ ∧
              sep ω₁ ≠ sep ω₂) ∧
            P_out x₁ log₁ ∧
            P_out x₂ log₂] := by
  intro wrappedMain cf qb acc
  classical
  refine (?_ : _ ≤ Pr{let r ← contextForkSep wrappedMain qb (Sum.inr ()) sep cf}[
      r.isSome]).trans (prEvent_mono_of_support _ _ _ fun r hr hisSome => ?_)
  · have h := le_prEvent_isSome_contextForkSep (main := wrappedMain) (qb := qb)
      (i := Sum.inr ()) (g := sep) (κ := κ) (hκ := hκ) (cf := cf) hreach.toPathCfReachable
    have hcard : Fintype.card ((wrappedSpec Chal).Range (Sum.inr ())) = Fintype.card Chal :=
      Fintype.card_congr' rfl
    rw [hcard] at h
    simpa only [acc, prEvent_isSome_eq_sum, show qb (Sum.inr ()) = qH from rfl,
      Nat.cast_add, Nat.cast_one] using h
  · rcases r with _ | ⟨x₁, x₂⟩
    · simp at hisSome
    obtain ⟨log₁, log₂, s, hcf₁, hcf₂, hP₁, hP₂, hneq⟩ :=
      contextForkSep_propertyTransfer (main := wrappedMain) (qb := qb) (i := Sum.inr ())
        (g := sep) (cf := cf) (P_out := P_out) (hP := hP) hr
    exact ⟨x₁, x₂, s, log₁, log₂, rfl, hcf₁, hcf₂, hneq, hP₁, hP₂⟩

end Wallet.Sep
