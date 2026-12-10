module

public import CslibFrontier.Languages.Probabilistic.UntilBad
public import PaperLib.InformationTheory.Cryptography.KeyExchange.ImpagliazzoRudich.HeavyQuery

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identical-Until-Bad Hitting Invariance and One-Round Heavy-Query Attack

This module establishes hitting-probability invariance for random-oracle completions via
`Cslib.OracleComp.IdenticalUntilBad.bad_eq` (`eager_complete_hit_eq_of_agree_outside`), and applies
it to prove the exact one-round (2-turn) key-recovery theorem (`heavyQueryEve_oneRound_success_ge`)
and its Markov-truncated strict `ProbOracleComp.IsQueryBounded` attack
(`heavyQueryEve_oneRound_truncated_attack`).

## References

- R. Impagliazzo and S. Rudich, *Limits on the provable consequences of one-way permutations*,
  STOC 1989, pp. 44–61, doi:10.1145/73007.73012, OpenAlex:W2004881597.
- B. Barak and M. Mahmoody, *Merkle Puzzles Are Optimal — An O(n²)-Query Attack on Any Key
  Exchange from a Random Oracle*, CRYPTO 2009, LNCS, pp. 374–390,
  doi:10.1007/978-3-642-03356-8_22, OpenAlex:W2100993438.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.KeyExchange

namespace ROMKeyAgreement

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal NNReal

variable {Query Digest Msg Key : Type}

/-! ### Identical-Until-Bad Hitting Invariance -/

/-- Overlay cache `c` on top of a fixed base cache `E_base`. -/
@[expose] def roOverlayCache (E_base c : ROCache Query Digest) : ROCache Query Digest :=
  fun x => (c x).or (E_base x)

/-- Lazy random-oracle handler over base cache `E_base` latching `true` on hitting `S`. -/
@[expose] noncomputable def roHitOverlayHandler [Fintype Digest] [Nonempty Digest]
    [DecidableEq Query] (E_base : ROCache Query Digest) (S : Finset Query) :
    (q : Query) → StateT (ROCache Query Digest × Bool) PMF Digest :=
  fun q ⟨c, hit⟩ =>
    let hit' := hit || decide (q ∈ S)
    match roOverlayCache E_base c q with
    | some d => PMF.pure (d, (c, hit'))
    | none => (PMF.uniformOfFintype Digest).map fun d => (d, (Function.update c q (some d), hit'))

/-- Two overlay handlers whose base caches agree outside `S` are `IdenticalUntilBad` for the
hitting flag `·.2 = true`. -/
theorem roHitOverlay_identicalUntilBad [Fintype Digest] [Nonempty Digest] [DecidableEq Query]
    (E₁ E₂ : ROCache Query Digest) (S : Finset Query)
    (hagree : ∀ q, q ∉ S → E₁ q = E₂ q) :
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (roHitOverlayHandler E₁ S))
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
        (roHitOverlayHandler E₂ S))
      (fun st : ROCache Query Digest × Bool => st.2 = true) where
  agree q st hst a st' hst' := by
    cases q with
    | inl n => rfl
    | inr q =>
      rcases st with ⟨c, hit⟩; rcases st' with ⟨c', hit'⟩
      dsimp only at hst hst'
      have hhit' : hit' = false := Bool.eq_false_iff.mpr hst'
      by_cases hq : q ∈ S
      · have h1 : (roHitOverlayHandler E₁ S q (c, hit)) (a, (c', hit')) = 0 := by
          simp only [roHitOverlayHandler, hq, decide_true, Bool.or_true]
          cases roOverlayCache E₁ c q <;> simp [hhit']
        have h2 : (roHitOverlayHandler E₂ S q (c, hit)) (a, (c', hit')) = 0 := by
          simp only [roHitOverlayHandler, hq, decide_true, Bool.or_true]
          cases roOverlayCache E₂ c q <;> simp [hhit']
        simpa [OracleComp.sumHandler] using h1.trans h2.symm
      · have hov : roOverlayCache E₁ c q = roOverlayCache E₂ c q := by
          simp [roOverlayCache, hagree q hq]
        simp [OracleComp.sumHandler, roHitOverlayHandler, hov]
  absorb_first q st hst x hx := by
    cases q with
    | inl n =>
      simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; exact hst
    | inr q =>
      rcases st with ⟨c, hit⟩; dsimp only at hst
      simp only [OracleComp.sumHandler, roHitOverlayHandler, hst, Bool.true_or] at hx
      cases h : roOverlayCache E₁ c q
      · simp only [h, PMF.mem_support_map_iff] at hx
        rcases hx with ⟨_, _, rfl⟩; rfl
      · simp only [h, PMF.mem_support_pure_iff] at hx
        subst hx; rfl
  absorb_second q st hst x hx := by
    cases q with
    | inl n =>
      simp only [OracleComp.sumHandler, StateT.lift, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
      rcases hx with ⟨_, _, rfl⟩; exact hst
    | inr q =>
      rcases st with ⟨c, hit⟩; dsimp only at hst
      simp only [OracleComp.sumHandler, roHitOverlayHandler, hst, Bool.true_or] at hx
      cases h : roOverlayCache E₂ c q
      · simp only [h, PMF.mem_support_map_iff] at hx
        rcases hx with ⟨_, _, rfl⟩; rfl
      · simp only [h, PMF.mem_support_pure_iff] at hx
        subst hx; rfl

/-- Overlay handler maps onto lazy `RandomOracle.answer` with hitting flag. -/
private theorem roHitOverlay_eq_hitLazy [Fintype Digest] [Nonempty Digest] [DecidableEq Query]
    {α : Type} (E_base : ROCache Query Digest) (S : Finset Query)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    (ProbOracleComp.runWith (roHitOverlayHandler E_base S) prog
        (roEmptyCache Query Digest, false)).map (fun p => p.2.2) =
      (ProbOracleComp.runWith
        (fun q ⟨c, hit⟩ => (Cslib.RandomOracle.answer (roUniformDist Query Digest) q c).map
          fun (d, c') => (d, (c', hit || decide (q ∈ S))))
        prog (E_base, false)).map (fun p => p.2.2) := by
  let hitLazy : Query → StateT (ROCache Query Digest × Bool) PMF Digest :=
    fun q ⟨c, hit⟩ => (Cslib.RandomOracle.answer (roUniformDist Query Digest) q c).map
      fun (d, c') => (d, (c', hit || decide (q ∈ S)))
  have hmap := ProbOracleComp.runWith_map_state (roHitOverlayHandler E_base S) hitLazy
    (fun (c, hit) => (roOverlayCache E_base c, hit))
    (fun q ⟨c, hit⟩ => by
      simp only [roHitOverlayHandler, hitLazy]
      cases h : roOverlayCache E_base c q with
      | some d => rw [Cslib.RandomOracle.answer_of_some _ _ _ _ h]; simp [PMF.pure_map]
      | none =>
        rw [Cslib.RandomOracle.answer_of_none _ _ _ h]
        simp only [roUniformDist, PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.map · _) (funext fun d => ?_)
        have hupd : roOverlayCache E_base (Function.update c q (some d)) =
            Function.update (roOverlayCache E_base c) q (some d) := by
          funext z; rcases eq_or_ne z q with rfl | hne
          · simp [roOverlayCache]
          · simp [roOverlayCache, Function.update_of_ne hne]
        simp [hupd])
    prog (roEmptyCache Query Digest, false)
  have hbase : roOverlayCache E_base (roEmptyCache Query Digest) = E_base := by
    funext x; simp [roOverlayCache, roEmptyCache]
  dsimp only at hmap
  rw [hbase] at hmap
  simpa [PMF.map_comp, Function.comp_def] using congrArg (PMF.map fun p => p.2.2) hmap

/-- Eager completion from base cache `E_base` hits target set `S` with the exact same probability
as `roHitOverlayHandler E_base S` reaching `hit = true`. -/
theorem eager_complete_hit_eq_overlay [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] {α : Type}
    (E_base : ROCache Query Digest) (S : Finset Query)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E_base).bind fun H =>
      (roRunLog H prog).map fun (_, tr) => decide (∃ x ∈ roLogQueries tr, x ∈ S)) =
    (ProbOracleComp.runWith (roHitOverlayHandler E_base S) prog
      (roEmptyCache Query Digest, false)).map (fun p => p.2.2) := by
  rw [roHitOverlay_eq_hitLazy]
  let hitLazy : Query → StateT (ROCache Query Digest × Bool) PMF Digest :=
    fun q ⟨c, hit⟩ => (Cslib.RandomOracle.answer (roUniformDist Query Digest) q c).map
      fun (d, c') => (d, (c', hit || decide (q ∈ S)))
  let hitEager : Query → StateT ((Query → Digest) × Bool) PMF Digest :=
    fun q ⟨H, hit⟩ => PMF.pure (H q, (H, hit || decide (q ∈ S)))
  let relate : ROCache Query Digest × Bool → PMF ((Query → Digest) × Bool) :=
    fun ⟨c, hit⟩ => (Cslib.RandomOracle.complete (roUniformDist Query Digest) c).map (·, hit)
  have hsim := ProbOracleComp.runWith_simulation hitLazy hitEager relate
    (fun q ⟨c, hit⟩ => by
      have hstep := Cslib.RandomOracle.answer_complete (roUniformDist Query Digest) c q
      have h1 := congrArg (PMF.map fun (d, H) => (d, (H, hit || decide (q ∈ S)))) hstep
      simpa only [hitLazy, hitEager, relate, PMF.map_bind, PMF.bind_map, PMF.map_comp,
        PMF.monad_bind_eq_bind, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using h1)
    prog (E_base, false)
  have hlhs : (((ProbOracleComp.runWith hitLazy prog (E_base, false)).bind
      fun (a, st) => (relate st).map (a, ·)).map fun (_, _, hit) => hit) =
      (ProbOracleComp.runWith hitLazy prog (E_base, false)).map (fun p => p.2.2) := by
    rw [PMF.map_bind]; simp only [relate, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ⟨_, c, hit⟩ => ?_)
    change (Cslib.RandomOracle.complete (roUniformDist Query Digest) c).map
      (Function.const _ hit) = PMF.pure hit
    exact PMF.map_const _ hit
  have hsim' := congrArg (PMF.map fun (_, _, hit) => hit) hsim
  rw [← hlhs, hsim']
  simp only [relate, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun H => ?_)
  have hlog := ProbOracleComp.runWith_map_state (roLogHandler H) hitEager
    (fun log => (H, decide (∃ x ∈ roLogQueries log, x ∈ S)))
    (fun q log => by
      have hq_iff : (∃ x ∈ roLogQueries (log ++ [(q, H q)]), x ∈ S) ↔
          (∃ x ∈ roLogQueries log, x ∈ S) ∨ q ∈ S := by
        simp only [roLogQueries, List.map_append, List.map_cons, List.map_nil,
          List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          mem_union, mem_singleton]
        exact ⟨fun ⟨x, hx, hxS⟩ => hx.elim (fun h => .inl ⟨x, h, hxS⟩) (fun h => .inr (h ▸ hxS)),
          fun h => h.elim (fun ⟨x, hx, hxS⟩ => ⟨x, .inl hx, hxS⟩) (fun hqS => ⟨q, .inr rfl, hqS⟩)⟩
      by_cases h1 : ∃ x ∈ roLogQueries log, x ∈ S <;> by_cases h2 : q ∈ S <;>
        simp [roLogHandler, hitEager, PMF.pure_map, hq_iff, h1, h2])
    prog []
  have hlog' := congrArg (PMF.map fun (_, _, hit) => hit) hlog
  simpa [roRunLog, PMF.map_comp, Function.comp_def, roLogQueries] using hlog'

/-- **Hitting-Probability Invariance** (via `IdenticalUntilBad.bad_eq`): if base caches `E₁` and
`E₂` agree outside `S`, then any oracle program `prog` hits `S` with the exact same probability
under `complete E₁` and `complete E₂`. -/
theorem eager_complete_hit_eq_of_agree_outside [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] {α : Type}
    (E₁ E₂ : ROCache Query Digest) (S : Finset Query)
    (hagree : ∀ q, q ∉ S → E₁ q = E₂ q)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E₁).bind fun H =>
      (roRunLog H prog).map fun (_, tr) => decide (∃ x ∈ roLogQueries tr, x ∈ S)) true =
    ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E₂).bind fun H =>
      (roRunLog H prog).map fun (_, tr) => decide (∃ x ∈ roLogQueries tr, x ∈ S)) true := by
  rw [eager_complete_hit_eq_overlay E₁ S prog, eager_complete_hit_eq_overlay E₂ S prog]
  have hbad := (roHitOverlay_identicalUntilBad E₁ E₂ S hagree).bad_eq prog
    (roEmptyCache Query Digest, false)
  have hconv : ∀ (E : ROCache Query Digest),
      ((ProbOracleComp.runWith (roHitOverlayHandler E S) prog
        (roEmptyCache Query Digest, false)).map fun p => p.2.2) true =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
          (roHitOverlayHandler E S)) prog).run (roEmptyCache Query Digest, false)).toOuterMeasure
        {x | x.2.2 = true} := fun E => by
    rw [← ProbOracleComp.runWith_eq_run_interpret, PMF.toOuterMeasure_apply, PMF.map_apply]
    refine tsum_congr fun x => ?_
    by_cases hx : x.2.2 = true
    · simp [hx]
    · simp [hx]
  rw [hconv E₁, hconv E₂]; exact hbad

/-! ### One-Round Attack Helper Lemmas -/

/-- Extend a cache `E` with a consistent log `tr`. -/
@[expose] def extendCacheByLog [DecidableEq Query]
    (E : ROCache Query Digest) : List (Query × Digest) → ROCache Query Digest
  | [] => E
  | (q, d) :: rest => Function.update (extendCacheByLog E rest) q (some d)

/-- `extendCacheByLog` agrees with `E` outside `roLogQueries tr` and on all `H₀`-consistent
entries already in `E`. -/
private theorem extendCacheByLog_agree_outside [DecidableEq Query]
    (E : ROCache Query Digest) (tr : List (Query × Digest)) (H₀ : Query → Digest)
    (hE : roAgreesCache H₀ E) (htr : roAgreesLog H₀ tr)
    (q : Query) (hq : q ∈ roLogQueries tr → (E q).isSome) :
    extendCacheByLog E tr q = E q := by
  induction tr with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨q', d'⟩
    have hrest : roAgreesLog H₀ rest := fun e he => htr e (by simp [he])
    rcases eq_or_ne q q' with rfl | hne
    · simp only [extendCacheByLog, Function.update_self]
      have hisSome : (E q).isSome := hq (by simp [roLogQueries])
      rcases Option.isSome_iff_exists.mp hisSome with ⟨d0, hd0⟩
      rw [hd0, ← hE q d0 hd0, htr (q, d') (by simp)]
    · simp only [extendCacheByLog, Function.update_of_ne hne]
      refine ih hrest fun h => hq ?_
      simp only [roLogQueries, List.map_cons, List.toFinset_cons, mem_insert]
      exact Or.inr h

/-- If `H₀` agrees with both `E` and `tr`, then `roAgreesCache H (extendCacheByLog E tr)` holds iff
`roAgreesCache H E ∧ roAgreesLog H tr`. -/
private theorem roAgreesCache_extendCacheByLog_iff [DecidableEq Query]
    (E : ROCache Query Digest) (tr : List (Query × Digest))
    (H₀ H : Query → Digest) (hE : roAgreesCache H₀ E) (htr : roAgreesLog H₀ tr) :
    roAgreesCache H (extendCacheByLog E tr) ↔ roAgreesCache H E ∧ roAgreesLog H tr := by
  induction tr generalizing H with
  | nil => simp [extendCacheByLog, roAgreesLog]
  | cons p rest ih =>
    rcases p with ⟨q', d'⟩
    have hq' : H₀ q' = d' := htr (q', d') (by simp)
    have hrest : roAgreesLog H₀ rest := fun e he => htr e (by simp [he])
    have ihH := ih H hrest
    have ih0 := ih H₀ hrest
    constructor
    · intro h
      have hHq' : H q' = d' := h q' d' (by simp [extendCacheByLog])
      have hsub : roAgreesCache H (extendCacheByLog E rest) := by
        intro y d hy
        rcases eq_or_ne y q' with rfl | hne
        · rw [hHq', ← hq', (ih0.mpr ⟨hE, hrest⟩) y d hy]
        · exact h y d (by simpa [extendCacheByLog, Function.update_of_ne hne] using hy)
      obtain ⟨h1, h2⟩ := ihH.mp hsub
      exact ⟨h1, fun e he => by
        rcases List.mem_cons.mp he with rfl | he'
        · exact hHq'
        · exact h2 e he'⟩
    · rintro ⟨h1, h2⟩ y d hy
      rcases eq_or_ne y q' with rfl | hne
      · simp only [extendCacheByLog, Function.update_self, Option.some.injEq] at hy
        rw [← hy]; exact h2 (y, d') (by simp)
      · simp only [extendCacheByLog, Function.update_of_ne hne] at hy
        exact (ihH.mpr ⟨h1, fun e he => h2 e (by simp [he])⟩) y d hy

/-- Conditioning `roUniformOracle` on `roAgreesCache H E` equals `complete E`. -/
private theorem uniform_agrees_sum_eq_complete [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest]
    (E : ROCache Query Digest) (f : (Query → Digest) → ℝ) :
    open scoped Classical in
    (∑ H : Query → Digest, if roAgreesCache H E then
      (roUniformOracle Query Digest H).toReal * f H else 0) =
    ((roUniformOracle Query Digest).toOuterMeasure {H | roAgreesCache H E}).toReal *
      ∑ H : Query → Digest,
        ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E) H).toReal * f H := by
  classical
  rw [roAgreesCache_prob_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [roComplete_apply_eq E H]
  by_cases hE : roAgreesCache H E
  · simp only [hE, ↓reduceIte, roUniformOracle, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_pow, Fintype.card_fun]
    have hle : (roCacheDom E).card ≤ Fintype.card Query := Finset.card_le_univ _
    have hexp : Fintype.card Query =
        (roCacheDom E).card + (Fintype.card Query - (roCacheDom E).card) := by omega
    rw [hexp, pow_add, Nat.cast_mul, mul_inv, Nat.cast_pow, Nat.cast_pow,
      Nat.add_sub_cancel_left]; ring
  · simp [hE]

/-- When Alice speaks on turn `0`, every `BobRun` of length `1` other than the idle run has weight
`0`. -/
private theorem oneRound_bobRun_weight_zero (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg] [DecidableEq P.StateB]
    (hk1 : 1 ≤ P.rounds) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (T1 : Fin 1 → Msg) (vB1 : BobRun P 1 hk1)
    (hne : vB1 ≠ ⟨fun _ => P.initB, fun _ => BoundedLog.nil⟩) :
    bobRunWeight P 1 hk1 T1 vB1 = 0 := by
  have hne_st : vB1.state 0 ≠ P.initB ∨ vB1.state 1 ≠ vB1.state 0 := by
    by_contra hall; push Not at hall; apply hne
    rcases hall with ⟨h0, h1⟩
    cases vB1 with
    | mk st lg =>
      dsimp only at h0 h1
      simp only [BobRun.mk.injEq]
      refine ⟨funext fun i => by fin_cases i <;> [exact h0; exact h1.trans h0], funext fun r => ?_⟩
      have hb0 : P.bobTurnBound ⟨r.1, lt_of_lt_of_le r.2 hk1⟩ = 0 := by
        fin_cases r; simp [bobTurnBound, hsp0]
      cases hlr : lg r with
      | mk e hl =>
        rw [hb0] at hl
        simp [BoundedLog.nil, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
  rcases hne_st with h0 | h1
  · simp [bobRunWeight, h0]
  · simp [bobRunWeight, hsp0, h1]

/-- Expand the `complete E`-bind hitting probability into a finite sum over `H`. -/
private theorem oneRound_hit_bind_eq [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] {α : Type}
    (E : ROCache Query Digest) (S : Finset Query)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    (∑ H, ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E) H).toReal *
      (((roRunLog H prog).map fun (_, tr) =>
        decide (∃ q ∈ roLogQueries tr, q ∈ S)) true).toReal) =
    (((Cslib.RandomOracle.complete (roUniformDist Query Digest) E).bind fun H =>
      (roRunLog H prog).map fun (_, tr) =>
        decide (∃ q ∈ roLogQueries tr, q ∈ S)) true).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul.symm

/-- Applying `eager_complete_hit_eq_of_agree_outside` to a fixed Alice turn-0 run `vA1`. -/
private theorem oneRound_hit_indep_of_vA1 (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    {hk1 : 1 ≤ P.rounds} (E1 : ROCache Query Digest)
    (progB : ProbOracleComp (ROSpec Query Digest) (Msg × P.StateB))
    (vA1 : AliceRun P 1 hk1) :
    open scoped Classical in
    (∑ H : Query → Digest, if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
        (roUniformOracle Query Digest H).toReal *
          (((roRunLog H progB).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
      else 0) =
    ((roUniformOracle Query Digest).toOuterMeasure
      {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog}).toReal *
      (((Cslib.RandomOracle.complete (roUniformDist Query Digest) E1).bind fun H =>
        (roRunLog H progB).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal := by
  classical
  by_cases hex : ∃ H0, roAgreesCache H0 E1 ∧ roAgreesLog H0 vA1.allLog
  · rcases hex with ⟨H0, hH0E, hH0A⟩
    let EA := extendCacheByLog E1 vA1.allLog
    have hiff := fun H => roAgreesCache_extendCacheByLog_iff E1 vA1.allLog H0 H hH0E hH0A
    have hset : {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog} =
        {H | roAgreesCache H EA} := Set.ext fun H => (hiff H).symm
    rw [hset]
    have hsum_eq : (∑ H, if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
        (roUniformOracle Query Digest H).toReal *
          (((roRunLog H progB).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0) =
        ∑ H, if roAgreesCache H EA then (roUniformOracle Query Digest H).toReal *
          (((roRunLog H progB).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0 := Finset.sum_congr rfl fun H _ => by simp only [EA, hiff H]
    rw [hsum_eq, uniform_agrees_sum_eq_complete EA]; congr 1
    rw [oneRound_hit_bind_eq EA (vA1.queries \ roCacheDom E1) progB]
    refine congrArg ENNReal.toReal (eager_complete_hit_eq_of_agree_outside EA E1
      (vA1.queries \ roCacheDom E1) (fun q hq => ?_) progB)
    refine extendCacheByLog_agree_outside E1 vA1.allLog H0 hH0E hH0A q fun hmem => ?_
    by_contra hn; exact hq (mem_sdiff.mpr ⟨hmem, by simpa [roCacheDom] using hn⟩)
  · push Not at hex
    have hL0 : (∑ H, if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
        (roUniformOracle Query Digest H).toReal *
          (((roRunLog H progB).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0) = 0 := Finset.sum_eq_zero fun H _ => by
      have : ¬ (roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog) := fun h => hex H h.1 h.2
      simp [this]
    have hR0 : ((roUniformOracle Query Digest).toOuterMeasure
        {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog}).toReal = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      exact Finset.sum_eq_zero fun H _ => by
        have : H ∉ {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog} := fun h => hex H h.1 h.2
        simp [this]
    rw [hL0, hR0, zero_mul]

/-- Fixed-oracle marginalization of `execPrefix` onto a fixed turn-0 transcript and Alice run. -/
private theorem oneRound_alice_exec_marginal (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (m0 : Msg) (vA1 : AliceRun P 1 hk1) (H : Query → Digest) :
    (∑ T : Fin P.rounds → Msg, ∑ vA : AliceRun P P.rounds le_rfl,
      ∑ vB : BobRun P P.rounds le_rfl,
        if truncateTranscript hk1 T = (fun _ => m0) ∧ truncateAliceRun hk1 vA = vA1 then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
    ∑ vB1 : BobRun P 1 hk1, (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal := by
  classical
  have heq := congrArg (fun p => (p.toOuterMeasure
      {y : (Fin 1 → Msg) × AliceRun P 1 hk1 × BobRun P 1 hk1 |
        y.1 = (fun _ => m0) ∧ y.2.1 = vA1}).toReal) (map_truncate_execPrefix P hk1 le_rfl H)
  rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at heq
  simp only [Fintype.sum_prod_type] at heq
  have hR : (∑ T1 : Fin 1 → Msg, ∑ vA1' : AliceRun P 1 hk1, ∑ vB1 : BobRun P 1 hk1,
      if (T1, vA1', vB1) ∈ {y | y.1 = (fun _ => m0) ∧ y.2.1 = vA1} then
        (execPrefix P 1 hk1 H (T1, vA1', vB1)).toReal else 0) =
      ∑ vB1 : BobRun P 1 hk1, (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal := by
    rw [Finset.sum_eq_single (fun _ => m0)]
    · rw [Finset.sum_eq_single vA1]
      · exact Finset.sum_congr rfl fun _ _ => by simp
      · intro _ _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro _ _ ht; exact Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by
      simp only [truncateAliceRun, Set.mem_preimage, Set.mem_ofPred_eq]; congr 1).trans
    (heq.trans ((Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by congr 1).trans hR))

/-- Marginal turn-0 fiber sum equals the sum of `realRunWithCacheProb` over turn-0 Bob runs. -/
private theorem oneRound_alice_marginal_sum (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (m0 : Msg) (E1 : ROCache Query Digest) (vA1 : AliceRun P 1 hk1) :
    open scoped Classical in
    (∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
        truncateAliceRun hk1 x.2.2.1 = vA1 then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) =
      ∑ vB1 : BobRun P 1 hk1, realRunWithCacheProb P 1 hk1 E1 (fun _ => m0) vA1 vB1 := by
  classical
  let μ := fullPrefixLaw P P.rounds le_rfl
  simp only [Fintype.sum_prod_type]
  have hstep1 : (∑ H, ∑ T, ∑ vA, ∑ vB, if roAgreesCache H E1 ∧
        truncateTranscript hk1 T = (fun _ => m0) ∧ truncateAliceRun hk1 vA = vA1 then
        (μ (H, T, vA, vB)).toReal else 0) =
      ∑ H, if roAgreesCache H E1 then (roUniformOracle Query Digest H).toReal *
        ∑ vB1, (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal else 0 := by
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hH : roAgreesCache H E1
    · simp only [hH, true_and, ↓reduceIte, ← oneRound_alice_exec_marginal P hk1 m0 vA1 H,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by
          simp only [μ, fullPrefixLaw, Cslib.Probability.PMF.bind_map_prodMk_apply,
            ENNReal.toReal_mul]; split_ifs <;> ring
    · simp [hH]
  rw [hstep1]
  have hsw : (∑ H, if roAgreesCache H E1 then (roUniformOracle Query Digest H).toReal *
        ∑ vB1, (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal else 0) =
      ∑ vB1, ∑ H, if roAgreesCache H E1 then (roUniformOracle Query Digest H).toReal *
        (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hH : roAgreesCache H E1 <;> simp [hH, Finset.mul_sum]
  rw [hsw]; refine Finset.sum_congr rfl fun vB1 _ => ?_
  unfold realRunWithCacheProb
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.sum_eq_single (fun _ => m0, vA1, vB1)]
  · simp only [Set.mem_ofPred_eq, and_true, fullPrefixLaw,
      Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginal turn-0 weight identity for `vA1` under `fullPrefixLaw`. -/
private theorem oneRound_alice_marginal_weight (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (m0 : Msg) (E1 : ROCache Query Digest) (vA1 : AliceRun P 1 hk1) :
    open scoped Classical in
    (aliceRunWeight P 1 hk1 (fun _ => m0) vA1).toReal *
      ((roUniformOracle Query Digest).toOuterMeasure
        {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog}).toReal =
    ∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
        truncateAliceRun hk1 x.2.2.1 = vA1 then
      (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
  classical
  rw [oneRound_alice_marginal_sum P hk1 m0 E1 vA1]
  let vB0 : BobRun P 1 hk1 := ⟨fun _ => P.initB, fun _ => BoundedLog.nil⟩
  rw [Finset.sum_eq_single vB0]
  · rw [realRunWithCacheProb_eq]
    have hB0_wt : bobRunWeight P 1 hk1 (fun _ => m0) vB0 = 1 := by simp [bobRunWeight, vB0, hsp0]
    have hB0_log : ∀ H, roAgreesLog H vB0.allLog := fun _ => by
      simp [BobRun.allLog, vB0, BoundedLog.nil, roAgreesLog]
    have hset : {H | roAgreesLog H vA1.allLog ∧ roAgreesLog H vB0.allLog ∧ roAgreesCache H E1} =
        {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog} :=
      Set.ext fun _ => by simp [hB0_log, and_comm]
    simp [hB0_wt, hset]
  · intro vB1 _ hne
    rw [realRunWithCacheProb_eq, oneRound_bobRun_weight_zero P hk1 hsp0 _ vB1 hne]; simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Inner turn-1 probability identity for a fixed Alice turn-0 run `vA1`. -/
private theorem oneRound_exec2_hit_inner (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (hk2 : 2 ≤ P.rounds) (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (m0 : Msg) (E1 : ROCache Query Digest) (H : Query → Digest)
    (vA1 : AliceRun P 1 (by omega)) :
    let hk1 : 1 ≤ P.rounds := by omega
    let vB0 : BobRun P 1 hk1 := ⟨fun _ => P.initB, fun _ => BoundedLog.nil⟩
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    (((roRunLog H progB).map fun ((m, sB'), raw) =>
        (Fin.snoc (fun _ : Fin 1 => m0) m,
          vA1.snoc vA1.lastState BoundedLog.nil,
          vB0.snoc sB' (if hlen : raw.length ≤ P.bobTurnBound ⟨1, by omega⟩ then
            ⟨raw, hlen⟩ else BoundedLog.nil))).toOuterMeasure
      {p : (Fin 2 → Msg) × AliceRun P 2 hk2 × BobRun P 2 hk2 |
        p.1 ⟨0, by omega⟩ = m0 ∧
        HasIntersection p.2.1.queries p.2.2.queries (roCacheDom E1)}).toReal =
    (((roRunLog H progB).map fun (_, tr) =>
      decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal := by
  classical
  intro hk1 vB0 progB
  congr 1
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.map_apply]
  refine tsum_congr fun ⟨⟨m, sB'⟩, raw⟩ => ?_
  by_cases hmem : ((m, sB'), raw) ∈ (roRunLog H progB).support
  · have hlen : raw.length ≤ P.bobTurnBound ⟨1, by omega⟩ := by
      simpa [bobTurnBound, hsp1] using roRunLog_length_le_of_isQueryBounded H
        (P.bobStep_bounded ⟨1, by omega⟩ P.initB [m0] hsp1) hmem
    have hqA : (vA1.snoc (hk := hk2) vA1.lastState BoundedLog.nil).queries = vA1.queries := by
      ext x
      simp only [AliceRun.queries, roLogQueries, AliceRun.allLog, AliceRun.snoc,
        List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.flatMap_map]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, BoundedLog.nil, List.append_nil]
    have hqB : (vB0.snoc (hk := hk2) sB' ⟨raw, hlen⟩).queries = roLogQueries raw := by
      ext x
      simp only [BobRun.queries, roLogQueries, BobRun.allLog, BobRun.snoc,
        List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.flatMap_map]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      simp [vB0, BoundedLog.nil]
    have hiff_int : HasIntersection vA1.queries (roLogQueries raw) (roCacheDom E1) ↔
        ∃ q ∈ roLogQueries raw, q ∈ vA1.queries \ roCacheDom E1 := by
      simp only [HasIntersection, mem_sdiff]
      exact ⟨fun ⟨q, h1, h2, h3⟩ => ⟨q, h2, h1, h3⟩, fun ⟨q, h2, h1, h3⟩ => ⟨q, h1, h2, h3⟩⟩
    have hm0 : (Fin.snoc (α := fun _ : Fin 2 => Msg) (fun _ : Fin 1 => m0) m) ⟨0, by omega⟩ = m0 :=
      Fin.snoc_castSucc (α := fun _ : Fin 2 => Msg) m (fun _ : Fin 1 => m0) (0 : Fin 1)
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, hlen, ↓reduceDIte,
      hm0, hqA, hqB, true_and, hiff_int]
    by_cases hh : ∃ q ∈ roLogQueries raw, q ∈ vA1.queries \ roCacheDom E1 <;> simp
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]

/-- Pointwise fixed-oracle factorization of the turn-1 hitting event at prefix length `2`. -/
private theorem oneRound_exec2_hit_eq_two (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [DecidableEq Digest]
    [Finite Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Finite P.StateB]
    (hk2 : 2 ≤ P.rounds) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true) (m0 : Msg) (E1 : ROCache Query Digest)
    (H : Query → Digest) :
    open scoped Classical in
    let hk1 : 1 ≤ P.rounds := by omega
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    ((execPrefix P 2 hk2 H).toOuterMeasure
      {p | p.1 ⟨0, by omega⟩ = m0 ∧
        HasIntersection p.2.1.queries p.2.2.queries (roCacheDom E1)}).toReal =
    ∑ vA1 : AliceRun P 1 hk1, (aliceRunWeight P 1 hk1 (fun _ => m0) vA1).toReal *
      if roAgreesLog H vA1.allLog then
        (((roRunLog H progB).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
      else 0 := by
  classical
  have := Fintype.ofFinite Msg
  have := Fintype.ofFinite P.StateB
  intro hk1 progB
  rw [execPrefix, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _))]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => m0)]
  · refine Finset.sum_congr rfl fun vA1 _ => ?_
    let vB0 : BobRun P 1 hk1 := ⟨fun _ => P.initB, fun _ => BoundedLog.nil⟩
    rw [Finset.sum_eq_single vB0]
    · simp only [hsp1, Bool.true_eq_false, ↓reduceDIte, ENNReal.toReal_mul]
      have hB0_wt : bobRunWeight P 1 hk1 (fun _ => m0) vB0 = 1 := by simp [bobRunWeight, vB0, hsp0]
      have hB0_log : roAgreesLog H vB0.allLog := by
        simp [BobRun.allLog, vB0, BoundedLog.nil, roAgreesLog]
      rw [execPrefix_apply P 1 hk1 H (fun _ => m0) vA1 vB0, hB0_wt, mul_one]
      by_cases hAgA : roAgreesLog H vA1.allLog
      · simp only [hAgA, hB0_log, and_self, ↓reduceIte, one_mul]
        have hList : List.ofFn (fun _ : Fin 1 => m0) = [m0] := rfl
        rw [hList, show vB0.lastState = P.initB from rfl]
        exact congrArg (_ * ·) (oneRound_exec2_hit_inner P hk2 hsp1 m0 E1 H vA1)
      · simp [hAgA]
    · intro vB1 _ hne
      rw [execPrefix_apply, oneRound_bobRun_weight_zero P hk1 hsp0 _ vB1 hne]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro T1 _ hne
    have hmne : T1 0 ≠ m0 := fun h => hne (funext fun i => by fin_cases i; exact h)
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    simp only [hsp1, Bool.true_eq_false, ↓reduceDIte, ENNReal.toReal_eq_zero_iff, mul_eq_zero]
    left; right; rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro p hp hmem; simp only [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨_, _, rfl⟩; exact hmne (by simpa [Fin.snoc_castSucc] using hmem.1)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pointwise fixed-oracle factorization of the turn-1 hitting event when `P.rounds = 2`. -/
private theorem oneRound_exec2_hit_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [DecidableEq Digest]
    [Finite Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Finite P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true) (m0 : Msg) (E1 : ROCache Query Digest)
    (H : Query → Digest) :
    open scoped Classical in
    let hk1 : 1 ≤ P.rounds := by omega
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    ((execPrefix P P.rounds le_rfl H).toOuterMeasure
      {p | p.1 ⟨0, by omega⟩ = m0 ∧
        HasIntersection p.2.1.queries p.2.2.queries (roCacheDom E1)}).toReal =
    ∑ vA1 : AliceRun P 1 hk1, (aliceRunWeight P 1 hk1 (fun _ => m0) vA1).toReal *
      if roAgreesLog H vA1.allLog then
        (((roRunLog H progB).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
      else 0 := by
  have hgen (n : ℕ) (hn : n ≤ P.rounds) (h2 : n = 2) :
      open scoped Classical in
      let hk1 : 1 ≤ P.rounds := by omega
      let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
      ((execPrefix P n hn H).toOuterMeasure
        {p | p.1 ⟨0, by omega⟩ = m0 ∧
          HasIntersection p.2.1.queries p.2.2.queries (roCacheDom E1)}).toReal =
      ∑ vA1 : AliceRun P 1 hk1, (aliceRunWeight P 1 hk1 (fun _ => m0) vA1).toReal *
        if roAgreesLog H vA1.allLog then
          (((roRunLog H progB).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0 := by
    subst h2; exact oneRound_exec2_hit_eq_two P hn hsp0 hsp1 m0 E1 H
  exact hgen P.rounds le_rfl hR

/-- Marginalized Alice turn-0 query weight is at most `realPrefixQueryProb`. -/
private theorem oneRound_alice_query_sum_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (m0 : Msg) (E1 : ROCache Query Digest) (q : Query) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ vA1 : AliceRun P 1 hk1, if q ∈ vA1.queries then
      ∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
        truncateAliceRun hk1 x.2.2.1 = vA1 then (μ x).toReal else 0 else 0) ≤
    realPrefixQueryProb P 1 hk1 E1 (fun _ => m0) q := by
  classical
  intro μ
  have hpull : (∑ vA1 : AliceRun P 1 hk1, if q ∈ vA1.queries then
      ∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
        truncateAliceRun hk1 x.2.2.1 = vA1 then (μ x).toReal else 0 else 0) =
      ∑ vA1 : AliceRun P 1 hk1, ∑ x, if q ∈ vA1.queries then
        if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
          truncateAliceRun hk1 x.2.2.1 = vA1 then (μ x).toReal else 0 else 0 :=
    Finset.sum_congr rfl fun vA1 _ => by by_cases h : q ∈ vA1.queries <;> simp [h]
  rw [hpull, realPrefixQueryProb, Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_eq_single (truncateAliceRun hk1 x.2.2.1)]
  · by_cases h1 : q ∈ (truncateAliceRun hk1 x.2.2.1).queries
    · by_cases h2 : roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0)
      · simp only [h1, h2.1, h2.2, mem_union,
          truncateAliceRun_queries_subset hk1 x.2.2.1 h1, true_or, and_self, ↓reduceIte, μ]
        exact le_rfl
      · simp only [h1, ↓reduceIte]
        have h2' : ¬ (roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
            True) := fun h => h2 ⟨h.1, h.2.1⟩
        rw [ite_eq_right h2']; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    · simp only [h1, ↓reduceIte]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  · intro vA1 _ hne; by_cases hq' : q ∈ vA1.queries <;> simp [hq', Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Indicator union bound for Bob hitting an unqueried Alice query. -/
private theorem oneRound_hit_indicator_le [DecidableEq Query]
    (Q_p Q_A Q_E : Finset Query) {c : ℝ} (hc : 0 ≤ c) :
    (if ∃ q ∈ Q_p, q ∈ Q_A \ Q_E then c else 0) ≤
      c * ∑ q ∈ Q_p \ Q_E, if q ∈ Q_A then (1 : ℝ) else 0 := by
  by_cases hex : ∃ q ∈ Q_p, q ∈ Q_A \ Q_E
  · simp only [hex, ↓reduceIte]
    rcases hex with ⟨q, hqp, hqA⟩; rcases mem_sdiff.mp hqA with ⟨hqA', hqE⟩
    have h1 : (1 : ℝ) ≤ ∑ q' ∈ Q_p \ Q_E, if q' ∈ Q_A then (1 : ℝ) else 0 := by
      simpa [hqA'] using Finset.single_le_sum (f := fun q' => if q' ∈ Q_A then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (mem_sdiff.mpr ⟨hqp, hqE⟩)
    exact le_mul_of_one_le_right hc h1
  · simp only [hex, ↓reduceIte]
    exact mul_nonneg hc (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

/-- Reindex `∑ vA1, w vA1 * (c * ∑ q ∈ S, if q ∈ Q vA1 then 1 else 0)` by swapping `vA1` and `q`. -/
private theorem oneRound_swap_query_sum {α : Type*} [Fintype α] [DecidableEq Query]
    (S : Finset Query) (Q : α → Finset Query) (w : α → ℝ) (c : ℝ) :
    (∑ a : α, w a * (c * ∑ q ∈ S, if q ∈ Q a then (1 : ℝ) else 0)) =
      c * ∑ q ∈ S, ∑ a : α, if q ∈ Q a then w a else 0 := by
  have h1 : (∑ a : α, w a * (c * ∑ q ∈ S, if q ∈ Q a then (1 : ℝ) else 0)) =
      ∑ a : α, ∑ q ∈ S, c * (if q ∈ Q a then w a else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [h1, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

/-- Pointwise bound on the union-bound expectation for a fixed Bob execution log `p`. -/
private theorem oneRound_log_union_bound (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hk2 : 2 ≤ P.rounds) (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) (m0 : Msg) (E1 : ROCache Query Digest) (H : Query → Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E1,
      realPrefixQueryProb P 1 (by omega) E1 (fun _ => m0) q ≤
        δ * realPrefixCacheProb P 1 (by omega) E1 (fun _ => m0))
    (p : (Msg × P.StateB) × List (Query × Digest)) :
    open scoped Classical in
    let hk1 : 1 ≤ P.rounds := by omega
    let μ := fullPrefixLaw P P.rounds le_rfl
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    (∑ vA1 : AliceRun P 1 hk1,
      (∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
          truncateAliceRun hk1 x.2.2.1 = vA1 then (μ x).toReal else 0) *
        if ∃ q ∈ roLogQueries p.2, q ∈ vA1.queries \ roCacheDom E1 then
          (roRunLog H progB p).toReal else 0) ≤
      (roRunLog H progB p).toReal *
        ((P.bobBudget : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0)) := by
  classical
  intro hk1 μ progB
  by_cases hmem : p ∈ (roRunLog H progB).support
  · have hlen : p.2.length ≤ P.bobBudget := by
      have h1 := roRunLog_length_le_of_isQueryBounded H
        (P.bobStep_bounded ⟨1, by omega⟩ P.initB [m0] hsp1) hmem
      have h2 : P.bobTurnBound ⟨1, by omega⟩ ≤ P.bobBudget :=
        Finset.single_le_sum (f := P.bobTurnBound) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      exact h1.trans (by simpa [bobTurnBound, hsp1] using h2)
    have hcard_p : (roLogQueries p.2 \ roCacheDom E1).card ≤ P.bobBudget :=
      (Finset.card_le_card Finset.sdiff_subset).trans
        ((List.toFinset_card_le _).trans (by simpa using hlen))
    calc _ ≤ ∑ vA1, (∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
              truncateAliceRun hk1 x.2.2.1 = vA1 then (μ x).toReal else 0) *
            ((roRunLog H progB p).toReal *
              ∑ q ∈ roLogQueries p.2 \ roCacheDom E1, if q ∈ vA1.queries then 1 else 0) :=
          Finset.sum_le_sum fun vA1 _ => mul_le_mul_of_nonneg_left
            (oneRound_hit_indicator_le (roLogQueries p.2) vA1.queries (roCacheDom E1)
              ENNReal.toReal_nonneg)
            (Finset.sum_nonneg fun _ _ => by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      _ = (roRunLog H progB p).toReal * ∑ q ∈ roLogQueries p.2 \ roCacheDom E1,
            ∑ vA1, if q ∈ vA1.queries then
              ∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
                truncateAliceRun hk1 x.2.2.1 = vA1 then (μ x).toReal else 0 else 0 :=
          oneRound_swap_query_sum (roLogQueries p.2 \ roCacheDom E1) AliceRun.queries _ _
      _ ≤ (roRunLog H progB p).toReal * ∑ q ∈ roLogQueries p.2 \ roCacheDom E1,
            δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq =>
            (oneRound_alice_query_sum_le P hk1 m0 E1 q).trans
              (hnoHeavy q (mem_sdiff.mp hq).2)) ENNReal.toReal_nonneg
      _ ≤ (roRunLog H progB p).toReal *
            ((P.bobBudget : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr hcard_p) (mul_nonneg hδ (Finset.sum_nonneg fun _ _ => by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]))) ENNReal.toReal_nonneg
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem]

/-- Rewrite the fiber real-intersection sum in terms of Alice's turn-0 run `vA1` and Bob's hit
probability. -/
private theorem oneRound_real_inter_lhs_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true) (m0 : Msg) (E1 : ROCache Query Digest) :
    open scoped Classical in
    let hk1 : 1 ≤ P.rounds := by omega
    let μ := fullPrefixLaw P P.rounds le_rfl
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    (∑ x, if roAgreesCache x.1 E1 ∧ x.2.1 ⟨0, by omega⟩ = m0 ∧
        HasIntersection x.2.2.1.queries x.2.2.2.queries (roCacheDom E1) then
      (μ x).toReal else 0) =
    ∑ vA1 : AliceRun P 1 hk1, (aliceRunWeight P 1 hk1 (fun _ => m0) vA1).toReal *
      ∑ H : Query → Digest, if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
        (roUniformOracle Query Digest H).toReal *
          (((roRunLog H progB).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
      else 0 := by
  classical
  intro hk1 μ progB
  simp only [Fintype.sum_prod_type]
  have hH (H : Query → Digest) :
      (∑ T, ∑ vA, ∑ vB, if roAgreesCache H E1 ∧ T ⟨0, by omega⟩ = m0 ∧
          HasIntersection vA.queries vB.queries (roCacheDom E1) then
          (μ (H, T, vA, vB)).toReal else 0) =
      ∑ vA1 : AliceRun P 1 hk1, (aliceRunWeight P 1 hk1 (fun _ => m0) vA1).toReal *
        if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
          (roUniformOracle Query Digest H).toReal *
            (((roRunLog H progB).map fun (_, tr) =>
              decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0 := by
    by_cases hHE : roAgreesCache H E1
    · simp only [hHE, true_and]
      have hstep1 : (∑ T, ∑ vA, ∑ vB, if T ⟨0, by omega⟩ = m0 ∧
          HasIntersection vA.queries vB.queries (roCacheDom E1) then
          (μ (H, T, vA, vB)).toReal else 0) =
          (roUniformOracle Query Digest H).toReal *
            ((execPrefix P P.rounds le_rfl H).toOuterMeasure
              {p | p.1 ⟨0, by omega⟩ = m0 ∧
                HasIntersection p.2.1.queries p.2.2.queries (roCacheDom E1)}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by
            simp only [Set.mem_ofPred_eq, μ, fullPrefixLaw,
              Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
            split_ifs <;> ring
      rw [hstep1, oneRound_exec2_hit_eq P hR hsp0 hsp1 m0 E1 H, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    · simp [hHE]
  simp_rw [hH]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

/-- Expand `complete E1` hitting probability into a sum over `H` and `tsum` over execution logs. -/
private theorem oneRound_complete_hit_expand [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest] {α : Type}
    (E1 : ROCache Query Digest) (S : Finset Query)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    (((Cslib.RandomOracle.complete (roUniformDist Query Digest) E1).bind fun H =>
      (roRunLog H prog).map fun (_, tr) =>
        decide (∃ q ∈ roLogQueries tr, q ∈ S)) true).toReal =
    ∑ H : Query → Digest,
      ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E1) H).toReal *
        ∑' p : α × List (Query × Digest),
          if ∃ q ∈ roLogQueries p.2, q ∈ S then (roRunLog H prog p).toReal else 0 := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [ENNReal.toReal_mul]; congr 1
  rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun _ => by split_ifs <;> simp [PMF.apply_ne_top])]
  exact tsum_congr fun p => by
    by_cases hp : ∃ q ∈ roLogQueries p.2, q ∈ S <;> simp [hp]

/-- Per-oracle inner bound for `oneRound_real_inter_fiber_le`. -/
private theorem oneRound_real_inter_per_oracle_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hk2 : 2 ≤ P.rounds) (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) (m0 : Msg) (E1 : ROCache Query Digest) (H : Query → Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E1,
      realPrefixQueryProb P 1 (by omega) E1 (fun _ => m0) q ≤
        δ * realPrefixCacheProb P 1 (by omega) E1 (fun _ => m0)) :
    open scoped Classical in
    let hk1 : 1 ≤ P.rounds := by omega
    let μ := fullPrefixLaw P P.rounds le_rfl
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    (∑ vA1 : AliceRun P 1 hk1,
      (∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
          truncateAliceRun hk1 x.2.2.1 = vA1 then (μ x).toReal else 0) *
        ∑' p, if ∃ q ∈ roLogQueries p.2, q ∈ vA1.queries \ roCacheDom E1 then
          (roRunLog H progB p).toReal else 0) ≤
      (P.bobBudget : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0) := by
  classical
  intro hk1 μ progB
  have hbase : Summable fun p => (roRunLog H progB p).toReal :=
    ENNReal.summable_toReal (by rw [(roRunLog H progB).tsum_coe]; exact ENNReal.one_ne_top)
  have hsumm (vA1 : AliceRun P 1 hk1) :
      Summable fun p : (Msg × P.StateB) × List (Query × Digest) =>
        (∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
            truncateAliceRun hk1 x.2.2.1 = vA1 then (μ x).toReal else 0) *
          if ∃ q ∈ roLogQueries p.2, q ∈ vA1.queries \ roCacheDom E1 then
            (roRunLog H progB p).toReal else 0 :=
    Summable.mul_left _ (Summable.of_nonneg_of_le
      (fun _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]) hbase)
  dsimp only [μ] at hsumm
  simp_rw [← tsum_mul_left]
  refine (Finset.sum_congr rfl fun _ _ => tsum_congr fun _ =>
    congrArg₂ (· * ·) (Finset.sum_congr rfl fun _ _ => by congr 1) (by congr 1)).le.trans
    ((Summable.tsum_finsetSum (fun vA1 _ => hsumm vA1)).symm.le.trans ?_)
  have htsum1 : (∑' p, (roRunLog H progB p).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun _ => PMF.apply_ne_top _ _), (roRunLog H progB).tsum_coe,
      ENNReal.toReal_one]
  have hub := oneRound_log_union_bound P hk2 hsp1 δ hδ m0 E1 H hnoHeavy
  dsimp only at hub
  calc _ ≤ ∑' p, (roRunLog H progB p).toReal *
        ((P.bobBudget : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0)) :=
      Summable.tsum_le_tsum (fun p =>
          (Finset.sum_congr rfl fun _ _ =>
            congrArg₂ (· * ·) (Finset.sum_congr rfl fun _ _ => by congr 1)
              (by congr 1)).le.trans (hub p))
        (summable_sum fun vA1 _ => hsumm vA1) (hbase.mul_right _)
    _ = (P.bobBudget : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0) := by
      rw [tsum_mul_right, htsum1, one_mul]

/-- Per-`(m0, E1)` fiber bound for one-round (`rounds = 2`, Alice then Bob) real intersection. -/
private theorem oneRound_real_inter_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) (m0 : Msg) (E1 : ROCache Query Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E1,
      realPrefixQueryProb P 1 (by omega) E1 (fun _ => m0) q ≤
        δ * realPrefixCacheProb P 1 (by omega) E1 (fun _ => m0)) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, if roAgreesCache x.1 E1 ∧ x.2.1 ⟨0, by omega⟩ = m0 ∧
        HasIntersection x.2.2.1.queries x.2.2.2.queries (roCacheDom E1) then
      (μ x).toReal else 0) ≤
      (P.bobBudget : ℝ) * δ * realPrefixCacheProb P 1 (by omega) E1 (fun _ => m0) := by
  classical
  intro μ
  have hk1 : 1 ≤ P.rounds := by omega
  have hk2 : 2 ≤ P.rounds := by omega
  let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
  rw [oneRound_real_inter_lhs_eq P hR hsp0 hsp1 m0 E1]
  dsimp only
  simp_rw [oneRound_hit_indep_of_vA1 P E1, ← mul_assoc,
    oneRound_alice_marginal_weight P hk1 hsp0 m0 E1,
    oneRound_complete_hit_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcomplete1 : ∑ H : Query → Digest,
      ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E1) H).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      show (∑ H, Cslib.RandomOracle.complete (roUniformDist Query Digest) E1 H) = 1 from by
        simpa [tsum_fintype] using
          (Cslib.RandomOracle.complete (roUniformDist Query Digest) E1).tsum_coe,
      ENNReal.toReal_one]
  calc _ ≤ ∑ H : Query → Digest,
          ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E1) H).toReal *
            ((P.bobBudget : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0)) := by
        refine Finset.sum_le_sum fun H _ => ?_
        have hpull : (∑ vA1 : AliceRun P 1 hk1,
            (∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
                truncateAliceRun hk1 x.2.2.1 = vA1 then
              (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) *
              (((Cslib.RandomOracle.complete (roUniformDist Query Digest) E1) H).toReal *
                ∑' p, if ∃ q ∈ roLogQueries p.2, q ∈ vA1.queries \ roCacheDom E1 then
                  (roRunLog H progB p).toReal else 0)) =
            ((Cslib.RandomOracle.complete (roUniformDist Query Digest) E1) H).toReal *
              ∑ vA1 : AliceRun P 1 hk1,
                (∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => m0) ∧
                    truncateAliceRun hk1 x.2.2.1 = vA1 then
                  (fullPrefixLaw P P.rounds le_rfl x).toReal else 0) *
                  ∑' p, if ∃ q ∈ roLogQueries p.2, q ∈ vA1.queries \ roCacheDom E1 then
                    (roRunLog H progB p).toReal else 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hper := oneRound_real_inter_per_oracle_le P hk2 hsp1 δ hδ m0 E1 H hnoHeavy
        dsimp only at hper
        refine (Finset.sum_congr rfl fun _ _ =>
          congrArg₂ (· * ·) (Finset.sum_congr rfl fun _ _ => by congr 1)
            (congrArg _ (tsum_congr fun _ => by congr 1))).le.trans
          (hpull.le.trans (mul_le_mul_of_nonneg_left hper ENNReal.toReal_nonneg))
    _ = (P.bobBudget : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0) := by
        rw [← Finset.sum_mul, hcomplete1, one_mul]

/-! ### One-Round Key-Recovery Theorem and Markov-Truncated Attack -/

/-- Monotonicity of `HasIntersection` from round `1` to the final cache of a 2-turn protocol. -/
private theorem oneRound_inter_mono (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (δ : ℝ) :
    open scoped Classical in
    let hk1 : 1 ≤ P.rounds := by omega
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal *
      (if HasIntersection x.2.2.1.queries x.2.2.2.queries
          (roCacheDom (heavyQueryEve P δ x.1 x.2.1)) then 1 else 0)) ≤
      (∑ x, (μ x).toReal *
        (if HasIntersection x.2.2.1.queries x.2.2.2.queries
            (roCacheDom (evePrefixCache P (heavyQueryPick P δ) x.1 x.2.1 1 hk1)) then 1 else 0)) :=
  by
    classical
    intro hk1 μ
    have hdom (H : Query → Digest) (T : Fin P.rounds → Msg) :
        roCacheDom (evePrefixCache P (heavyQueryPick P δ) H T 1 hk1) ⊆
          roCacheDom (heavyQueryEve P δ H T) := by
      have hgen (n : ℕ) (hn : n ≤ P.rounds) (h2 : n = 2) :
          roCacheDom (evePrefixCache P (heavyQueryPick P δ) H T 1 hk1) ⊆
            roCacheDom (evePrefixCache P (heavyQueryPick P δ) H T n hn) := by
        subst h2
        exact evePhaseLoop_dom_subset _ H (Fintype.card Query) _
      exact hgen P.rounds le_rfl hR
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rcases h1 with ⟨q, hqA, hqB, hqE⟩
      exact ⟨q, hqA, hqB, fun hmem => hqE (hdom x.1 x.2.1 hmem)⟩
    · norm_num
    · exact le_rfl

/-- After round 1 completes on a valid cache `E1`, no uncached query remains `δ`-heavy. -/
private theorem heavyQueryEve_round1_no_heavy (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (δ : ℝ) (T : Fin P.rounds → Msg) (T_1 : Fin 1 → Msg)
    (E1 : ROCache Query Digest)
    (hT : truncateTranscript hk1 T = T_1)
    (hv : evePrefixValid P (heavyQueryPick P δ) T 1 hk1 E1)
    (q : Query) (hq : q ∉ roCacheDom E1) :
    realPrefixQueryProb P 1 hk1 E1 (fun _ => T_1 0) q ≤
      δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => T_1 0) := by
  classical
  have hT1eq : T_1 = fun _ => T_1 0 := funext fun i => by fin_cases i; rfl
  let H0 : Query → Digest := fun x => (E1 x).getD (Classical.choice inferInstance)
  have hEq : evePrefixCache P (heavyQueryPick P δ) H0 T 1 hk1 = E1 :=
    (evePrefixCache_eq_iff P (heavyQueryPick P δ) H0 T 1 hk1 E1).mpr
      ⟨hv, fun x d hx => by simp [H0, hx]⟩
  have hhalted := evePhaseLoop_halted
    (heavyQueryPick P δ ⟨0, by omega⟩ (truncateTranscript hk1 T))
    H0 (Fintype.card Query) (roEmptyCache Query Digest) (Nat.sub_le _ _)
  have hev : evePhaseLoop (heavyQueryPick P δ ⟨0, by omega⟩ (truncateTranscript hk1 T)) H0
      (Fintype.card Query) (roEmptyCache Query Digest) = E1 := hEq
  rw [hev, hT, hT1eq] at hhalted
  have hnone : E1 q = none := by simpa [roCacheDom, Option.isSome_iff_ne_none] using hq
  by_contra hgt; push Not at hgt
  have hex' : ∃ q', E1 q' = none ∧
      δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => T_1 0) ≤
        realPrefixQueryProb P 1 hk1 E1 (fun _ => T_1 0) q' := ⟨q, hnone, hgt.le⟩
  have hp : heavyQueryPick P δ ⟨0, by omega⟩ (fun _ => T_1 0) E1 =
      some (Classical.choose hex') := by unfold heavyQueryPick; simp [hex']
  exact hhalted _ hp (Classical.choose_spec hex').1

/-- Per-valid-fiber specialization of `oneRound_real_inter_fiber_le`. -/
private theorem oneRound_valid_fiber_inter_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) (T : Fin P.rounds → Msg) (T_1 : Fin 1 → Msg) (E1 : ROCache Query Digest)
    (hT : truncateTranscript (by omega : 1 ≤ P.rounds) T = T_1)
    (hv : evePrefixValid P (heavyQueryPick P δ) T 1 (by omega) E1) :
    open scoped Classical in
    let hk1 : 1 ≤ P.rounds := by omega
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = T_1 then
      (μ x).toReal * (if HasIntersection x.2.2.1.queries x.2.2.2.queries (roCacheDom E1)
        then 1 else 0) else 0) ≤
      (P.bobBudget : ℝ) * δ *
        ∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = T_1 then
          (μ x).toReal * (1 : ℝ) else 0 := by
  classical
  intro hk1 μ
  have hT1eq : T_1 = fun _ => T_1 0 := funext fun i => by fin_cases i; rfl
  rw [hT1eq]
  have hfib : (∑ x, if roAgreesCache x.1 E1 ∧
      truncateTranscript hk1 x.2.1 = (fun _ => T_1 0) then (μ x).toReal *
        (if HasIntersection x.2.2.1.queries x.2.2.2.queries (roCacheDom E1) then 1 else 0)
      else 0) =
      ∑ x, if roAgreesCache x.1 E1 ∧ x.2.1 ⟨0, by omega⟩ = T_1 0 ∧
          HasIntersection x.2.2.1.queries x.2.2.2.queries (roCacheDom E1) then
        (μ x).toReal else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have htr : truncateTranscript hk1 x.2.1 = (fun _ => T_1 0) ↔ x.2.1 ⟨0, by omega⟩ = T_1 0 :=
      ⟨fun h => by simpa [truncateTranscript] using congrFun h 0,
        fun h => funext fun i => by fin_cases i; exact h⟩
    by_cases h1 : roAgreesCache x.1 E1 <;> by_cases h2 : x.2.1 ⟨0, by omega⟩ = T_1 0 <;>
      by_cases h3 : HasIntersection x.2.2.1.queries x.2.2.2.queries (roCacheDom E1) <;>
      simp [htr, h1, h2, h3]
  have hZ : (∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = (fun _ => T_1 0)
      then (μ x).toReal * (1 : ℝ) else 0) =
      realPrefixCacheProb P 1 hk1 E1 (fun _ => T_1 0) := by
    unfold realPrefixCacheProb; exact Finset.sum_congr rfl fun _ _ => by simp only [mul_one, μ]
  rw [hfib, hZ]
  exact oneRound_real_inter_fiber_le P hR hsp0 hsp1 δ hδ (T_1 0) E1
    (heavyQueryEve_round1_no_heavy P hk1 δ T T_1 E1 hT hv)

/-- **One-Round Real-Intersection Bound**: for any 1-round (2-turn: Alice then Bob) protocol `P`,
`Pr_real[HasIntersection Q_A Q_B (roCacheDom (heavyQueryEve P δ H T))] ≤ P.bobBudget * δ`. -/
theorem heavyQueryEve_oneRound_real_intersection_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    open scoped Classical in
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x, (μ x).toReal *
      (if HasIntersection x.2.2.1.queries x.2.2.2.queries
          (roCacheDom (heavyQueryEve P δ x.1 x.2.1)) then 1 else 0)) ≤
      (P.bobBudget : ℝ) * δ := by
  classical
  intro μ
  have hk1 : 1 ≤ P.rounds := by omega
  refine (oneRound_inter_mono P hR δ).trans ?_
  have hpart := evePrefix_fiber_partition P (heavyQueryPick P δ) 1 hk1
    (fun _ _ E vA vB => if HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0)
  have hZpart := evePrefix_fiber_partition P (heavyQueryPick P δ) 1 hk1 (fun _ _ _ _ _ => (1 : ℝ))
  dsimp only at hpart hZpart
  have hsum1 : (∑ x, (μ x).toReal * (1 : ℝ)) = 1 := by
    simp only [mul_one]
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _),
      show (∑ x, μ x) = 1 from by simpa [tsum_fintype] using μ.tsum_coe, ENNReal.toReal_one]
  rw [hsum1] at hZpart
  refine (Finset.sum_congr rfl fun _ _ => by congr 1).le.trans (hpart.le.trans ?_)
  calc _ ≤ ∑ T_1 : Fin 1 → Msg, ∑ E1 : ROCache Query Digest,
          if ∃ T, truncateTranscript hk1 T = T_1 ∧
              evePrefixValid P (heavyQueryPick P δ) T 1 hk1 E1 then
            (P.bobBudget : ℝ) * δ *
              ∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = T_1 then
                (μ x).toReal * (1 : ℝ) else 0 else 0 := by
        refine Finset.sum_le_sum fun T_1 _ => Finset.sum_le_sum fun E1 _ => ?_
        split_ifs with hex
        · rcases hex with ⟨T, hT, hv⟩
          exact oneRound_valid_fiber_inter_le P hR hsp0 hsp1 δ hδ T T_1 E1 hT hv
        · exact le_rfl
    _ = (P.bobBudget : ℝ) * δ := by
        have hpull : ∀ T_1 E1,
            (if ∃ T, truncateTranscript hk1 T = T_1 ∧
                evePrefixValid P (heavyQueryPick P δ) T 1 hk1 E1 then
              (P.bobBudget : ℝ) * δ *
                ∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = T_1 then
                  (μ x).toReal * (1 : ℝ) else 0 else 0) =
            (P.bobBudget : ℝ) * δ *
              (if ∃ T, truncateTranscript hk1 T = T_1 ∧
                  evePrefixValid P (heavyQueryPick P δ) T 1 hk1 E1 then
                ∑ x, if roAgreesCache x.1 E1 ∧ truncateTranscript hk1 x.2.1 = T_1 then
                  (μ x).toReal * (1 : ℝ) else 0 else 0) := fun _ _ => by split_ifs <;> ring
        simp_rw [hpull, ← Finset.mul_sum]
        rw [(Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          split_ifs; · exact Finset.sum_congr rfl fun _ _ => by congr 1
          · rfl).trans hZpart.symm, mul_one]

/-- **One-Round Key-Recovery Theorem for `heavyQueryEve δ`**: for any 1-round (2-turn) protocol `P`
and `δ ≥ 0`, sampling `k_E` from Alice's independent posterior yields
`Pr[k_E = k_B] ≥ Pr[k_A = k_B] - P.totalBudget * δ`. -/
theorem heavyQueryEve_oneRound_success_ge (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prAgree := ∑ x, (μ x).toReal *
      (if P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
          P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0)
    let prEve := ∑ x, (μ x).toReal *
      alicePosteriorKeyProb P (heavyQueryEve P δ x.1 x.2.1) x.2.1
        (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1))
    prEve ≥ prAgree - (P.totalBudget : ℝ) * δ := by
  classical
  intro μ prAgree prEve
  have hrec := eve_key_recovery_ge P (heavyQueryEve P δ)
    (eveMultiRoundValid P (heavyQueryPick P δ))
    (fun H T E => eveMultiRoundCache_eq_iff P (heavyQueryPick P δ) H T E)
  have hreal := heavyQueryEve_oneRound_real_intersection_le P hR hsp0 hsp1 δ hδ
  have hindep := heavyQueryEve_indep_intersection_le P (by omega) δ hδ
  dsimp only at hrec hreal hindep
  have hreal' : (∑ x, (μ x).toReal *
      (if HasIntersection x.2.2.1.queries x.2.2.2.queries
          (roCacheDom (heavyQueryEve P δ x.1 x.2.1)) then 1 else 0)) ≤ (P.bobBudget : ℝ) * δ :=
    (Finset.sum_congr rfl fun _ _ => by congr 1).le.trans hreal
  have hbud : (P.aliceBudget : ℝ) * δ + (P.bobBudget : ℝ) * δ = (P.totalBudget : ℝ) * δ := by
    rw [← add_mul, show (P.aliceBudget : ℝ) + (P.bobBudget : ℝ) = (P.totalBudget : ℝ) from by
      exact_mod_cast P.aliceBudget_add_bobBudget]
  linarith

/-- **Markov-Truncated One-Round Attack**: truncating `heavyQueryEve` at
`Q_max = ⌈4 * q ^ 2 / ε ^ 2⌉` queries yields a strict `ProbOracleComp.IsQueryBounded` eavesdropper
achieving `Pr[k_E = k_B] ≥ Pr[k_A = k_B] - ε`. -/
theorem heavyQueryEve_oneRound_truncated_attack (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (ε : ℝ) (hε : 0 < ε) (hq : 0 < P.totalBudget) :
    let δ := ε / (2 * (P.totalBudget : ℝ))
    let Q_max := Nat.ceil (4 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2)
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prAgree := ∑ x, (μ x).toReal *
      (if P.aliceKey x.2.2.1.lastState (List.ofFn x.2.1) =
          P.bobKey x.2.2.2.lastState (List.ofFn x.2.1) then 1 else 0)
    let prTruncEve := ∑ x, (μ x).toReal *
      (((roRunLog x.1 (eveTruncatedOracleComp P (heavyQueryPick P δ) x.2.1 Q_max)).map
        Prod.fst) (heavyQueryEve P δ x.1 x.2.1)).toReal *
        alicePosteriorKeyProb P (heavyQueryEve P δ x.1 x.2.1) x.2.1
          (P.bobKey x.2.2.2.lastState (List.ofFn x.2.1))
    (∀ T, (eveTruncatedOracleComp P (heavyQueryPick P δ) T Q_max).IsQueryBounded Q_max) ∧
      prTruncEve ≥ prAgree - ε := by
  classical
  intro δ Q_max μ prAgree prTruncEve
  refine ⟨fun T => eveTruncatedOracleComp_isQueryBounded P _ T Q_max, ?_⟩
  have hqR : (0 : ℝ) < P.totalBudget := Nat.cast_pos.mpr hq
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hQ_ge : 4 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2 ≤ (Q_max : ℝ) := Nat.le_ceil _
  have hQ_pos : 0 < Q_max := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hQ_ge)
  have hsucc := heavyQueryEve_oneRound_success_ge P hR hsp0 hsp1 δ hδ.le
  have htail := heavyQueryEve_markov_tail P δ hδ Q_max hQ_pos
  have htail_le : (P.totalBudget : ℝ) / (δ * (Q_max : ℝ)) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hδ (Nat.cast_pos.mpr hQ_pos))]
    have h1 : (P.totalBudget : ℝ) / (ε / 2) = 4 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2 * δ := by
      simp only [δ]; field_simp; ring
    have h2 := mul_le_mul_of_nonneg_right hQ_ge hδ.le
    have h3 : (P.totalBudget : ℝ) ≤ (ε / 2) * ((Q_max : ℝ) * δ) := by
      rw [← div_le_iff₀' (by positivity : (0 : ℝ) < ε / 2)]; linarith
    linarith
  have hdiff := truncated_eve_recovery_loss_le P (heavyQueryEve P δ)
    (fun T => eveTruncatedOracleComp P (heavyQueryPick P δ) T Q_max) Q_max
    (fun H T hfit => eveTruncatedOracleComp_eq_of_card_le P (heavyQueryPick P δ) H T Q_max hfit)
  dsimp only at hsucc htail hdiff
  have hqd : (P.totalBudget : ℝ) * δ = ε / 2 := by simp only [δ]; field_simp
  linarith

end ROMKeyAgreement

end PaperLib.InformationTheory.Cryptography.KeyExchange
