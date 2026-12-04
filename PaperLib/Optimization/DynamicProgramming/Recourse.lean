/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.DynamicProgramming.Trajectory
public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Probability.MonteCarlo.SampleAverage
public import Mathlib.Analysis.Convex.Function

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Scenario-Batched Dynamic Programming Recourse and Bundled `FiniteHorizonDP` API

This module connects finite-horizon deterministic-transition dynamic programming to two-stage
stochastic optimization (`Optimization.recourseObjective`) and sample average approximation
(`ProbabilityTheory.saaIndexedObjective`), establishes block-diagonal scenario-batched min-plus
value decoupling, Wait-and-See lower bounds, and convexity/concavity preservation for
scenario-batched dynamic programming recourse, and provides the bundled
`Optimization.FiniteHorizonDP` API together with an explicit two-stage `WithTop ℝ` witness.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Optimization.scenarioDPRecourse`: scenario-weighted expected dynamic programming recourse
  objective across finite scenario space `Ω`.
* `Optimization.dpBatchedTransitionMatrix`, `Optimization.dpBatchedBackwardValue`: block-diagonal
  scenario-batched transition matrix and backward min-plus value recursion on `Ω × S t`.
* `Optimization.FiniteHorizonDP`: bundled finite-horizon dynamic program packaging state/action
  cardinalities, initial state, deterministic transition map, and stage costs, together with
  `FiniteHorizonDP.State`, `FiniteHorizonDP.Action`, `FiniteHorizonDP.transitionMatrix`,
  `FiniteHorizonDP.forwardValue`, `FiniteHorizonDP.transitionForwardValue`,
  `FiniteHorizonDP.backwardValue`, `FiniteHorizonDP.Trajectory`, `FiniteHorizonDP.trajectoryCost`,
  and `FiniteHorizonDP.chainMatrix`.
* `Optimization.twoStageWitnessDP`: explicit two-stage `FiniteHorizonDP 2 ℝ` instance built from
  `witnessStateCard`, `witnessActCard`, `witnessNextState`, and `witnessStageCost`.

## Main results

* `Optimization.scenarioDPRecourse_eq_recourseObjective`,
  `Optimization.scenarioDPRecourse_eq_recourseObjective_of_nonempty`,
  `Optimization.scenarioDPRecourse_uniformWeights_eq_saaIndexedObjective`: exact bridges from
  scenario-batched dynamic programming recourse to two-stage stochastic recourse and SAA.
* `Optimization.dpBatchedBackwardValue_eq`: block-diagonal decoupling of batched backward dynamic
  programming across scenarios.
* `Optimization.waitAndSeeVal_le_scenarioDPRecourse`: Wait-and-See perfect-information lower
  bound for scenario-batched dynamic programming recourse.
* `Optimization.convexOn_scenarioDPRecourse`, `Optimization.concaveOn_scenarioDPRecourse`:
  fixed-policy convexity preservation and general finite-action concavity preservation.
* `FiniteHorizonDP.forwardValue_eq_transitionForwardValue`,
  `FiniteHorizonDP.forwardValue_succ_eq_minPlusMulVec`,
  `FiniteHorizonDP.transitionForwardValue_eq_minPlusChainPropagate`,
  `FiniteHorizonDP.forwardValue_eq_inf_trajectoryCost`,
  `FiniteHorizonDP.backwardValue_eq_inf_forwardValue_last`: bundled min-plus transition collapse
  and forward–backward optimality theorems.
* `Optimization.twoStageWitnessDP_summary`: joint verification of forward, backward, and
  min-plus transition values on `twoStageWitnessDP`.

## References

* J. R. Birge and F. Louveaux, *Introduction to Stochastic Programming*, 2nd ed., Springer Series
  in Operations Research and Financial Engineering, Springer, New York, 2011, Ch. 3–4,
  doi:10.1007/978-1-4614-0237-4.
* D. P. Bertsekas, *Dynamic Programming and Optimal Control, Volume I*, 4th ed., Athena
  Scientific, Belmont, MA, 2017, Ch. 1–2, ISBN 978-1-886529-43-4.

## Tags

dynamic programming, stochastic programming, recourse, min-plus algebra, Bellman optimality
-/

public section

namespace Optimization

section PrivateHelpers

private lemma coe_untopD_zero {x : WithTop ℝ} (hx : x ≠ ⊤) :
    ((WithTop.untopD (0 : ℝ) x : ℝ) : WithTop ℝ) = x := by
  cases x with | top => exact absurd rfl hx | coe a => rfl

private lemma withTop_coe_le_of_le {x y : ℝ} (h : x ≤ y) : (x : WithTop ℝ) ≤ y :=
  WithTop.coe_le_coe.mpr h

private lemma finset_filter_inf_eq_ite {ι β : Type*} [SemilatticeInf β] [OrderTop β]
    (s : Finset ι) (p : ι → Prop) [DecidablePred p] (f : ι → β) :
    (s.filter p).inf f = s.inf fun x ↦ if p x then f x else ⊤ := by
  refine le_antisymm (Finset.le_inf fun x hx ↦ ?_) (Finset.le_inf fun x hx ↦ ?_)
  · by_cases hpx : p x
    · rw [ite_eq_left hpx]; exact Finset.inf_le (Finset.mem_filter.mpr ⟨hx, hpx⟩)
    · rw [ite_eq_right hpx]; exact le_top
  · rw [Finset.mem_filter] at hx; exact (Finset.inf_le hx.1).trans_eq (ite_eq_left hx.2)

private lemma fin2_inf_eq (f : Fin 2 → WithTop ℝ) (m : WithTop ℝ)
    (hm : m = f 0 ∨ m = f 1) (h0 : m ≤ f 0) (h1 : m ≤ f 1) : Finset.univ.inf f = m := by
  refine le_antisymm ?_ (Finset.le_inf fun i _ ↦ ?_)
  · rcases hm with rfl | rfl <;> exact Finset.inf_le (Finset.mem_univ _)
  · fin_cases i <;> assumption

private lemma fin3_inf_eq (f : Fin 3 → WithTop ℝ) (m : WithTop ℝ)
    (hm : m = f 0 ∨ m = f 1 ∨ m = f 2) (h0 : m ≤ f 0) (h1 : m ≤ f 1) (h2 : m ≤ f 2) :
    Finset.univ.inf f = m := by
  refine le_antisymm ?_ (Finset.le_inf fun i _ ↦ ?_)
  · rcases hm with rfl | rfl | rfl <;> exact Finset.inf_le (Finset.mem_univ _)
  · fin_cases i <;> assumption

private lemma dpBackwardValue_coe_untopD {T : ℕ} (S : Fin (T + 1) → Type*)
    (A : ∀ t : Fin T, S t.castSucc → Type*)
    (g : ∀ t : Fin T, (s : S t.castSucc) → A t s → S t.succ)
    [∀ t s, Fintype (A t s)] [∀ t s, Nonempty (A t s)]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → ℝ) (t : Fin (T + 1)) (s : S t) :
    ((WithTop.untopD (0 : ℝ) (dpBackwardValue S A g c t s) : ℝ) : WithTop ℝ) =
      dpBackwardValue S A g c t s :=
  coe_untopD_zero (dpBackwardValue_ne_top S A g c t s)

end PrivateHelpers

/-! ### 1. Scenario-batched stochastic DP recourse bridge -/

section ScenarioBatchedRecourse

variable {T : ℕ} (S : Fin (T + 1) → Type*) (A : ∀ t : Fin T, S t.castSucc → Type*)
  (g : ∀ t : Fin T, (s : S t.castSucc) → A t s → S t.succ)

/-- Scenario-weighted expected dynamic programming recourse objective across `Ω`. -/
@[expose] noncomputable def scenarioDPRecourse {Ω X : Type*} [Fintype Ω] (w : Ω → ℝ)
    [∀ t s, Fintype (A t s)] (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → ℝ)
    (s₀ : X → Ω → S 0) (x : X) : ℝ :=
  ∑ ω : Ω, w ω * WithTop.untopD (0 : ℝ) (dpBackwardValue S A g (c ω) 0 (s₀ x ω))

/-- Definitional formula for `Optimization.scenarioDPRecourse`. -/
lemma scenarioDPRecourse_def {Ω X : Type*} [Fintype Ω] (w : Ω → ℝ)
    [∀ t s, Fintype (A t s)] (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → ℝ)
    (s₀ : X → Ω → S 0) (x : X) : scenarioDPRecourse S A g w c s₀ x =
      ∑ ω : Ω, w ω * WithTop.untopD (0 : ℝ) (dpBackwardValue S A g (c ω) 0 (s₀ x ω)) := rfl

/-- Evaluation formula for `Optimization.scenarioDPRecourse`. -/
@[simp, grind =]
lemma scenarioDPRecourse_apply {Ω X : Type*} [Fintype Ω] (w : Ω → ℝ)
    [∀ t s, Fintype (A t s)] (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → ℝ)
    (s₀ : X → Ω → S 0) (x : X) : scenarioDPRecourse S A g w c s₀ x =
      ∑ ω : Ω, w ω * WithTop.untopD (0 : ℝ) (dpBackwardValue S A g (c ω) 0 (s₀ x ω)) := rfl

/-- **Stochastic programming recourse bridge**: when scenario DP backward values evaluate to
finite real values `(val ω : WithTop ℝ)`, `scenarioDPRecourse S A g w c s₀ x` equals
`Optimization.recourseObjective w (fun ω _ ↦ val ω) x`. -/
theorem scenarioDPRecourse_eq_recourseObjective {Ω X : Type*} [Fintype Ω] (w : Ω → ℝ)
    [∀ t s, Fintype (A t s)] (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → ℝ)
    (s₀ : X → Ω → S 0) (x : X) (val : Ω → ℝ)
    (hval : ∀ ω : Ω, dpBackwardValue S A g (c ω) 0 (s₀ x ω) = (val ω : WithTop ℝ)) :
    scenarioDPRecourse S A g w c s₀ x = recourseObjective w (fun ω _ ↦ val ω) x := by
  rw [scenarioDPRecourse_apply, recourseObjective_apply]
  exact Finset.sum_congr rfl fun ω _ ↦ by rw [hval ω, WithTop.untopD_coe]

/-- Unconditional recourse bridge and finiteness when every action set `A t s` is nonempty. -/
theorem scenarioDPRecourse_eq_recourseObjective_of_nonempty {Ω X : Type*} [Fintype Ω] (w : Ω → ℝ)
    [∀ t s, Fintype (A t s)] [∀ t s, Nonempty (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → ℝ)
    (s₀ : X → Ω → S 0) (x : X) :
    scenarioDPRecourse S A g w c s₀ x = recourseObjective w
      (fun ω y ↦ WithTop.untopD (0 : ℝ) (dpBackwardValue S A g (c ω) 0 (s₀ y ω))) x ∧
      ∀ ω : Ω,
        ((WithTop.untopD (0 : ℝ) (dpBackwardValue S A g (c ω) 0 (s₀ x ω)) : ℝ) : WithTop ℝ) =
          dpBackwardValue S A g (c ω) 0 (s₀ x ω) :=
  ⟨by rw [scenarioDPRecourse_apply, recourseObjective_apply],
   fun ω ↦ dpBackwardValue_coe_untopD S A g (c ω) 0 (s₀ x ω)⟩

/-- **Sample Average Approximation (SAA) bridge**: under `uniformWeights Ω`, when scenario DP
backward values evaluate to finite real values `(val ω : WithTop ℝ)`, `scenarioDPRecourse`
coincides with `ProbabilityTheory.saaIndexedObjective`. -/
theorem scenarioDPRecourse_uniformWeights_eq_saaIndexedObjective {Ω X : Type*} [Fintype Ω]
    [∀ t s, Fintype (A t s)] (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → ℝ)
    (s₀ : X → Ω → S 0) (x : X) (val : Ω → ℝ)
    (hval : ∀ ω : Ω, dpBackwardValue S A g (c ω) 0 (s₀ x ω) = (val ω : WithTop ℝ)) :
    scenarioDPRecourse S A g (uniformWeights Ω) c s₀ x =
      ProbabilityTheory.saaIndexedObjective (fun _ ω ↦ val ω) id x := by
  rw [scenarioDPRecourse_eq_recourseObjective S A g (uniformWeights Ω) c s₀ x val hval,
    recourseObjective_apply, ProbabilityTheory.saaIndexedObjective_apply]
  simp only [uniformWeights_apply, ← Finset.mul_sum]; rfl

/-- Block-diagonal scenario-batched transition matrix on `Ω × S t`. -/
@[expose] noncomputable def dpBatchedTransitionMatrix {α : Type*} [LinearOrder α]
    (Ω : Type*) [DecidableEq Ω] [∀ t s, Fintype (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (t : Fin T) (p : Ω × S t.castSucc) (q : Ω × S t.succ) : WithTop α :=
  if p.1 = q.1 then dpTransitionMatrix S A g (c p.1) t p.2 q.2 else ⊤

/-- Definitional formula for `Optimization.dpBatchedTransitionMatrix`. -/
lemma dpBatchedTransitionMatrix_def {α : Type*} [LinearOrder α]
    (Ω : Type*) [DecidableEq Ω] [∀ t s, Fintype (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (t : Fin T) (p : Ω × S t.castSucc) (q : Ω × S t.succ) :
    dpBatchedTransitionMatrix S A g Ω c t p q =
      if p.1 = q.1 then dpTransitionMatrix S A g (c p.1) t p.2 q.2 else ⊤ := rfl

/-- Entrywise evaluation of `Optimization.dpBatchedTransitionMatrix`. -/
@[simp, grind =]
lemma dpBatchedTransitionMatrix_apply {α : Type*} [LinearOrder α]
    (Ω : Type*) [DecidableEq Ω] [∀ t s, Fintype (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (t : Fin T) (p : Ω × S t.castSucc) (q : Ω × S t.succ) :
    dpBatchedTransitionMatrix S A g Ω c t p q =
      if p.1 = q.1 then dpTransitionMatrix S A g (c p.1) t p.2 q.2 else ⊤ := rfl

/-- Scenario-batched backward min-plus value propagation over `Ω × S t`. -/
@[expose] noncomputable def dpBatchedBackwardValue {α : Type*} [AddZeroClass α] [LinearOrder α]
    (Ω : Type*) [Fintype Ω] [DecidableEq Ω] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → α) :
    ∀ t : Fin (T + 1), Ω × S t → WithTop α :=
  Fin.reverseInduction (fun _ ↦ 0) fun t next p ↦
    Finset.univ.inf fun q : Ω × S t.succ ↦
      dpBatchedTransitionMatrix S A g Ω c t p q + next q

/-- Definitional formula for `Optimization.dpBatchedBackwardValue`. -/
lemma dpBatchedBackwardValue_def {α : Type*} [AddZeroClass α] [LinearOrder α]
    (Ω : Type*) [Fintype Ω] [DecidableEq Ω] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → α) : dpBatchedBackwardValue S A g Ω c =
      Fin.reverseInduction (fun _ ↦ 0) fun t next p ↦ Finset.univ.inf fun q : Ω × S t.succ ↦
        dpBatchedTransitionMatrix S A g Ω c t p q + next q := rfl

/-- Terminal-stage evaluation of `Optimization.dpBatchedBackwardValue`. -/
@[simp, grind =]
lemma dpBatchedBackwardValue_last {α : Type*} [AddZeroClass α] [LinearOrder α]
    (Ω : Type*) [Fintype Ω] [DecidableEq Ω] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → α) (p : Ω × S (Fin.last T)) :
    dpBatchedBackwardValue S A g Ω c (Fin.last T) p = 0 := by
  dsimp only [dpBatchedBackwardValue]; rw [Fin.reverseInduction_last]

/-- One-step backward propagation for `Optimization.dpBatchedBackwardValue`. -/
@[simp, grind =]
lemma dpBatchedBackwardValue_castSucc {α : Type*} [AddZeroClass α] [LinearOrder α]
    (Ω : Type*) [Fintype Ω] [DecidableEq Ω] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (t : Fin T) (p : Ω × S t.castSucc) :
    dpBatchedBackwardValue S A g Ω c t.castSucc p = Finset.univ.inf fun q : Ω × S t.succ ↦
      dpBatchedTransitionMatrix S A g Ω c t p q + dpBatchedBackwardValue S A g Ω c t.succ q := by
  dsimp only [dpBatchedBackwardValue]; rw [Fin.reverseInduction_castSucc]

/-- **Scenario-batched block-diagonal decoupling**: batched backward propagation over `Ω × S t`
decouples across scenarios as `dpBatchedBackwardValue S A g Ω c t (ω, s) =
dpBackwardValue S A g (c ω) t s`. -/
theorem dpBatchedBackwardValue_eq {α : Type*}
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    (Ω : Type*) [Fintype Ω] [DecidableEq Ω] [∀ t, Fintype (S t)] [∀ t s, Fintype (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → α)
    (t : Fin (T + 1)) (ω : Ω) (s : S t) :
    dpBatchedBackwardValue S A g Ω c t (ω, s) = dpBackwardValue S A g (c ω) t s := by
  induction t using Fin.reverseInduction with
  | last => simp
  | cast t ih =>
    rw [dpBatchedBackwardValue_castSucc, dpBackwardValue_castSucc_eq_transition]
    refine le_antisymm (Finset.le_inf fun s' _ ↦ ?_) (Finset.le_inf fun ⟨ω', s'⟩ _ ↦ ?_)
    · exact (Finset.inf_le (Finset.mem_univ (ω, s'))).trans_eq
        (by simp [dpBatchedTransitionMatrix_apply, ih s'])
    · by_cases hω : ω = ω'
      · subst hω
        exact (Finset.inf_le (Finset.mem_univ s')).trans_eq
          (by simp [dpBatchedTransitionMatrix_apply, ih s'])
      · simp [dpBatchedTransitionMatrix_apply, hω]

/-- **Wait-and-See lower bound for scenario DP recourse**: for nonempty feasible set `U : Set X`
and nonnegative weights `w : Ω → ℝ`, `waitAndSeeVal U w val ≤ scenarioDPRecourse S A g w c s₀ x`
for every `x ∈ U`. -/
theorem waitAndSeeVal_le_scenarioDPRecourse {Ω X : Type*} [Fintype Ω]
    {U : Set X} {w : Ω → ℝ} [∀ t s, Fintype (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → ℝ)
    (s₀ : X → Ω → S 0) (val : Ω → X → ℝ)
    (hw : ∀ ω : Ω, 0 ≤ w ω) (hBdd : ∀ ω : Ω, BddBelow (val ω '' U))
    (hval : ∀ (ω : Ω) (y : X), dpBackwardValue S A g (c ω) 0 (s₀ y ω) = (val ω y : WithTop ℝ))
    {x : X} (hx : x ∈ U) :
    waitAndSeeVal U w val ≤ scenarioDPRecourse S A g w c s₀ x := by
  have hle : waitAndSeeVal U w val ≤ recourseOptVal U w val :=
    waitAndSeeVal_le_recourseOptVal ⟨x, hx⟩ hw hBdd
  have hle2 : recourseOptVal U w val ≤ recourseObjective w val x :=
    recourseOptVal_le (bddBelow_recourseObjective hw hBdd) hx
  have heq : scenarioDPRecourse S A g w c s₀ x = recourseObjective w val x := by
    rw [scenarioDPRecourse_apply, recourseObjective_apply]
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [hval ω x, WithTop.untopD_coe]
  exact (hle.trans hle2).trans_eq heq.symm

private lemma convexOn_dpBackwardValue_untopD {X : Type*}
    [AddCommGroup X] [Module ℝ X] {U : Set X} (hU : Convex ℝ U)
    [∀ t s, Fintype (A t s)] [∀ t s, Subsingleton (A t s)] [∀ t s, Nonempty (A t s)]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → X → ℝ)
    (hc : ∀ t s a, ConvexOn ℝ U (c t s a)) (t : Fin (T + 1)) (s : S t) :
    ConvexOn ℝ U
      (fun x ↦ WithTop.untopD (0 : ℝ)
        (dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' x) t s)) := by
  induction t using Fin.reverseInduction with
  | last => simpa using convexOn_const (0 : ℝ) hU
  | cast t ih =>
    refine ⟨hU, fun x hx y hy u v hu hv huv ↦ ?_⟩
    dsimp only
    obtain ⟨a⟩ := ‹∀ t s, Nonempty (A t s)› t s
    have hval_a : ∀ z : X,
        dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' z) t.castSucc s =
          (c t s a z : WithTop ℝ) +
            dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' z) t.succ (g t s a) := by
      intro z; rw [dpBackwardValue_castSucc]
      exact le_antisymm (Finset.inf_le (Finset.mem_univ a))
        (Finset.le_inf fun a' _ ↦ Subsingleton.elim a a' ▸ le_rfl)
    have hreal : ∀ z : X,
        WithTop.untopD (0 : ℝ) (dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' z) t.castSucc s) =
          c t s a z + WithTop.untopD (0 : ℝ)
            (dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' z) t.succ (g t s a)) := by
      intro z
      rw [← WithTop.coe_inj, dpBackwardValue_coe_untopD, hval_a z, WithTop.coe_add,
        dpBackwardValue_coe_untopD]
    rw [hreal (u • x + v • y), hreal x, hreal y]
    have hc_conv := (hc t s a).2 hx hy hu hv huv
    have ih_conv := (ih (g t s a)).2 hx hy hu hv huv
    simp only [smul_eq_mul] at hc_conv ih_conv ⊢; nlinarith

/-- **Convexity preservation for fixed-policy scenario-batched DP recourse**: if `U : Set X` is
convex, `s₀ : Ω → S 0` is independent of `x`, each state has a unique admissible action, every
stage cost `c ω t s a` is convex in `x` on `U`, and all weights `w ω` are nonnegative, then
`x ↦ scenarioDPRecourse S A g w (fun ω t s a ↦ c ω t s a x) (fun _ ↦ s₀) x` is convex on `U`. -/
theorem convexOn_scenarioDPRecourse {Ω X : Type*} [Fintype Ω]
    [AddCommGroup X] [Module ℝ X] {U : Set X} (hU : Convex ℝ U) {w : Ω → ℝ}
    [∀ t s, Fintype (A t s)] [∀ t s, Subsingleton (A t s)] [∀ t s, Nonempty (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → X → ℝ)
    (s₀ : Ω → S 0) (hw : ∀ ω : Ω, 0 ≤ w ω) (hc : ∀ ω t s a, ConvexOn ℝ U (c ω t s a)) :
    ConvexOn ℝ U (fun x ↦
      scenarioDPRecourse S A g w (fun ω t s a ↦ c ω t s a x) (fun _ ↦ s₀) x) := by
  have heq :
      (fun x ↦ scenarioDPRecourse S A g w (fun ω t s a ↦ c ω t s a x) (fun _ ↦ s₀) x) =
        recourseObjective w (fun ω x ↦
          WithTop.untopD (0 : ℝ)
            (dpBackwardValue S A g (fun t s a ↦ c ω t s a x) 0 (s₀ ω))) := by
    ext x; rfl
  rw [heq]
  exact convexOn_recourseObjective hU hw fun ω ↦
    convexOn_dpBackwardValue_untopD S A g hU (c ω) (hc ω) 0 (s₀ ω)

private lemma concaveOn_dpBackwardValue_untopD {X : Type*}
    [AddCommGroup X] [Module ℝ X] {U : Set X} (hU : Convex ℝ U)
    [∀ t s, Fintype (A t s)] [∀ t s, Nonempty (A t s)]
    (c : ∀ t : Fin T, (s : S t.castSucc) → A t s → X → ℝ)
    (hc : ∀ t s a, ConcaveOn ℝ U (c t s a)) (t : Fin (T + 1)) (s : S t) :
    ConcaveOn ℝ U
      (fun x ↦ WithTop.untopD (0 : ℝ)
        (dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' x) t s)) := by
  induction t using Fin.reverseInduction with
  | last => simpa using concaveOn_const (0 : ℝ) hU
  | cast t ih =>
    refine ⟨hU, fun x hx y hy u v hu hv huv ↦ ?_⟩
    dsimp only
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset (A t s))
      Finset.univ_nonempty (fun a' ↦ (c t s a' (u • x + v • y) : WithTop ℝ) +
        dpBackwardValue S A g (fun t' s' a'' ↦ c t' s' a'' (u • x + v • y)) t.succ (g t s a'))
    have hreal_mid :
        WithTop.untopD (0 : ℝ)
            (dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' (u • x + v • y)) t.castSucc s) =
          c t s a (u • x + v • y) + WithTop.untopD (0 : ℝ)
            (dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' (u • x + v • y))
              t.succ (g t s a)) := by
      rw [← WithTop.coe_inj, dpBackwardValue_coe_untopD, dpBackwardValue_castSucc, ha,
        WithTop.coe_add, dpBackwardValue_coe_untopD]
    have hle_pt : ∀ z : X,
        WithTop.untopD (0 : ℝ) (dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' z) t.castSucc s) ≤
          c t s a z + WithTop.untopD (0 : ℝ)
            (dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' z) t.succ (g t s a)) := by
      intro z
      have hle : dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' z) t.castSucc s ≤
          (c t s a z : WithTop ℝ) +
            dpBackwardValue S A g (fun t' s' a' ↦ c t' s' a' z) t.succ (g t s a) := by
        rw [dpBackwardValue_castSucc]; exact Finset.inf_le (Finset.mem_univ a)
      rwa [← dpBackwardValue_coe_untopD S A g (fun t' s' a' ↦ c t' s' a' z) t.castSucc s,
        ← dpBackwardValue_coe_untopD S A g (fun t' s' a' ↦ c t' s' a' z) t.succ (g t s a),
        ← WithTop.coe_add, WithTop.coe_le_coe] at hle
    have hx_le := hle_pt x
    have hy_le := hle_pt y
    have hc_conc := (hc t s a).2 hx hy hu hv huv
    have ih_conc := (ih (g t s a)).2 hx hy hu hv huv
    rw [hreal_mid]
    simp only [smul_eq_mul] at hc_conc ih_conc ⊢; nlinarith

/-- **Concavity preservation for scenario-batched DP recourse**: if `U : Set X` is convex,
`s₀ : Ω → S 0` is independent of `x`, every action set `A t s` is nonempty, every stage cost
`c ω t s a` is concave in `x` on `U`, and all weights `w ω` are nonnegative, then
`x ↦ scenarioDPRecourse S A g w (fun ω t s a ↦ c ω t s a x) (fun _ ↦ s₀) x` is concave on `U`. -/
theorem concaveOn_scenarioDPRecourse {Ω X : Type*} [Fintype Ω]
    [AddCommGroup X] [Module ℝ X] {U : Set X} (hU : Convex ℝ U) {w : Ω → ℝ}
    [∀ t s, Fintype (A t s)] [∀ t s, Nonempty (A t s)]
    (c : Ω → ∀ t : Fin T, (s : S t.castSucc) → A t s → X → ℝ)
    (s₀ : Ω → S 0) (hw : ∀ ω : Ω, 0 ≤ w ω) (hc : ∀ ω t s a, ConcaveOn ℝ U (c ω t s a)) :
    ConcaveOn ℝ U (fun x ↦
      scenarioDPRecourse S A g w (fun ω t s a ↦ c ω t s a x) (fun _ ↦ s₀) x) := by
  refine ⟨hU, fun x hx y hy u v hu hv huv ↦ ?_⟩
  simp only [scenarioDPRecourse_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hconc := (concaveOn_dpBackwardValue_untopD S A g hU (c ω) (hc ω) 0 (s₀ ω)).2
    hx hy hu hv huv
  simp only [smul_eq_mul] at hconc
  nlinarith [hw ω]

end ScenarioBatchedRecourse

/-! ### 2. Bundled `FiniteHorizonDP` API and two-stage `WithTop ℝ` witness -/

section BundledDPAndWitness

/-- Bundled finite-horizon deterministic-transition dynamic program with horizon `T` and stage
costs valued in `α`. -/
structure FiniteHorizonDP (T : ℕ) (α : Type*) where
  /-- Number of states at each stage `t : Fin (T + 1)`. -/
  stateCard : Fin (T + 1) → ℕ
  /-- Distinguished initial state at stage `0`. -/
  initState : Fin (stateCard 0)
  /-- Admissible action count at stage `t : Fin T` and state `s`. -/
  actCard : ∀ t : Fin T, Fin (stateCard t.castSucc) → ℕ
  /-- Deterministic state transition map `(t, s, a) ↦ s'`. -/
  nextState : ∀ t : Fin T, (s : Fin (stateCard t.castSucc)) → Fin (actCard t s) →
    Fin (stateCard t.succ)
  /-- Stage cost function `(t, s, a) ↦ c`. -/
  stageCost : ∀ t : Fin T, (s : Fin (stateCard t.castSucc)) → Fin (actCard t s) → α

namespace FiniteHorizonDP

variable {T : ℕ} {α : Type*}

/-- State type `Fin (dp.stateCard t)` at stage `t`. -/
@[expose, reducible] def State (dp : FiniteHorizonDP T α) (t : Fin (T + 1)) : Type :=
  Fin (dp.stateCard t)

/-- Action type `Fin (dp.actCard t s)` at stage `t` and state `s`. -/
@[expose, reducible] def Action (dp : FiniteHorizonDP T α) (t : Fin T)
    (s : dp.State t.castSucc) : Type :=
  Fin (dp.actCard t s)

/-- Collapsed transition cost matrix of `dp` at stage `t : Fin T`. -/
@[expose] noncomputable def transitionMatrix [LinearOrder α] (dp : FiniteHorizonDP T α)
    (t : Fin T) : dp.State t.castSucc → dp.State t.succ → WithTop α :=
  dpTransitionMatrix dp.State dp.Action dp.nextState dp.stageCost t

/-- Definitional formula for `FiniteHorizonDP.transitionMatrix`. -/
lemma transitionMatrix_def [LinearOrder α] (dp : FiniteHorizonDP T α) (t : Fin T) :
    dp.transitionMatrix t = dpTransitionMatrix dp.State dp.Action dp.nextState dp.stageCost t := rfl

/-- Entrywise evaluation of `FiniteHorizonDP.transitionMatrix`. -/
@[simp, grind =]
lemma transitionMatrix_apply [LinearOrder α] (dp : FiniteHorizonDP T α) (t : Fin T)
    (s : dp.State t.castSucc) (s' : dp.State t.succ) :
    dp.transitionMatrix t s s' =
      (Finset.univ.filter fun a : dp.Action t s ↦ dp.nextState t s a = s').inf
        fun a ↦ (dp.stageCost t s a : WithTop α) :=
  dpTransitionMatrix_apply dp.State dp.Action dp.nextState dp.stageCost t s s'

/-- Action-level forward Bellman value function of `dp` initialized at `dp.initState`. -/
@[expose] noncomputable def forwardValue [AddZeroClass α] [LinearOrder α]
    (dp : FiniteHorizonDP T α) : ∀ t : Fin (T + 1), dp.State t → WithTop α :=
  dpForwardValue dp.State dp.Action dp.nextState dp.stageCost (pointInit dp.initState)

/-- Definitional formula for `FiniteHorizonDP.forwardValue`. -/
lemma forwardValue_def [AddZeroClass α] [LinearOrder α] (dp : FiniteHorizonDP T α) :
    dp.forwardValue =
      dpForwardValue dp.State dp.Action dp.nextState dp.stageCost (pointInit dp.initState) := rfl

/-- Initial-stage evaluation of `FiniteHorizonDP.forwardValue`. -/
@[simp, grind =]
lemma forwardValue_zero [AddZeroClass α] [LinearOrder α] (dp : FiniteHorizonDP T α) :
    dp.forwardValue 0 = pointInit dp.initState := rfl

/-- One-step recursion for `FiniteHorizonDP.forwardValue`. -/
@[simp, grind =]
lemma forwardValue_succ [AddZeroClass α] [LinearOrder α]
    (dp : FiniteHorizonDP T α) (t : Fin T) (s' : dp.State t.succ) :
    dp.forwardValue t.succ s' =
      Finset.univ.inf fun s : dp.State t.castSucc ↦
        (Finset.univ.filter fun a : dp.Action t s ↦ dp.nextState t s a = s').inf
          fun a ↦ dp.forwardValue t.castSucc s + (dp.stageCost t s a : WithTop α) :=
  dpForwardValue_succ dp.State dp.Action dp.nextState dp.stageCost (pointInit dp.initState) t s'

/-- State-to-state transition forward Bellman value function of `dp`. -/
@[expose] noncomputable def transitionForwardValue [AddZeroClass α] [LinearOrder α]
    (dp : FiniteHorizonDP T α) : ∀ t : Fin (T + 1), dp.State t → WithTop α :=
  dpTransitionForwardValue dp.State dp.Action dp.nextState dp.stageCost (pointInit dp.initState)

/-- Definitional formula for `FiniteHorizonDP.transitionForwardValue`. -/
lemma transitionForwardValue_def [AddZeroClass α] [LinearOrder α] (dp : FiniteHorizonDP T α) :
    dp.transitionForwardValue = dpTransitionForwardValue dp.State dp.Action dp.nextState
      dp.stageCost (pointInit dp.initState) := rfl

/-- Initial-stage evaluation of `FiniteHorizonDP.transitionForwardValue`. -/
@[simp, grind =]
lemma transitionForwardValue_zero [AddZeroClass α] [LinearOrder α] (dp : FiniteHorizonDP T α) :
    dp.transitionForwardValue 0 = pointInit dp.initState := rfl

/-- One-step recursion for `FiniteHorizonDP.transitionForwardValue`. -/
@[simp, grind =]
lemma transitionForwardValue_succ [AddZeroClass α] [LinearOrder α]
    (dp : FiniteHorizonDP T α) (t : Fin T) (s' : dp.State t.succ) :
    dp.transitionForwardValue t.succ s' = Finset.univ.inf fun s : dp.State t.castSucc ↦
      dp.transitionForwardValue t.castSucc s + dp.transitionMatrix t s s' := rfl

/-- Backward Bellman value-to-go function of `dp`. -/
@[expose] def backwardValue [AddZeroClass α] [LinearOrder α] (dp : FiniteHorizonDP T α) :
    ∀ t : Fin (T + 1), dp.State t → WithTop α :=
  dpBackwardValue dp.State dp.Action dp.nextState dp.stageCost

/-- Definitional formula for `FiniteHorizonDP.backwardValue`. -/
lemma backwardValue_def [AddZeroClass α] [LinearOrder α] (dp : FiniteHorizonDP T α) :
    dp.backwardValue = dpBackwardValue dp.State dp.Action dp.nextState dp.stageCost := rfl

/-- Terminal-stage evaluation of `FiniteHorizonDP.backwardValue`. -/
@[simp, grind =]
lemma backwardValue_last [AddZeroClass α] [LinearOrder α]
    (dp : FiniteHorizonDP T α) (s : dp.State (Fin.last T)) :
    dp.backwardValue (Fin.last T) s = 0 :=
  dpBackwardValue_last dp.State dp.Action dp.nextState dp.stageCost s

/-- One-step recursion for `FiniteHorizonDP.backwardValue`. -/
@[simp, grind =]
lemma backwardValue_castSucc [AddZeroClass α] [LinearOrder α]
    (dp : FiniteHorizonDP T α) (t : Fin T) (s : dp.State t.castSucc) :
    dp.backwardValue t.castSucc s =
      Finset.univ.inf fun a : dp.Action t s ↦
        (dp.stageCost t s a : WithTop α) + dp.backwardValue t.succ (dp.nextState t s a) :=
  dpBackwardValue_castSucc dp.State dp.Action dp.nextState dp.stageCost t s

/-- Admissible trajectories of `dp` up to stage `t`. -/
abbrev Trajectory (dp : FiniteHorizonDP T α) (t : Fin (T + 1)) : Type :=
  DPTrajectory dp.State dp.Action dp.nextState t

/-- Total trajectory cost along an admissible trajectory of `dp`. -/
@[expose] def trajectoryCost [AddCommMonoid α] (dp : FiniteHorizonDP T α) {t : Fin (T + 1)}
    (tr : dp.Trajectory t) : WithTop α :=
  dpTrajectoryCost dp.State dp.Action dp.nextState dp.stageCost (pointInit dp.initState) tr

/-- Definitional formula for `FiniteHorizonDP.trajectoryCost`. -/
lemma trajectoryCost_def [AddCommMonoid α] (dp : FiniteHorizonDP T α) {t : Fin (T + 1)}
    (tr : dp.Trajectory t) :
    dp.trajectoryCost tr = dpTrajectoryCost dp.State dp.Action dp.nextState dp.stageCost
      (pointInit dp.initState) tr := rfl

/-- Natural-number-indexed sequence of collapsed transition matrices of `dp`. -/
@[expose] noncomputable def chainMatrix [LinearOrder α] (dp : FiniteHorizonDP T α) :
    ∀ t : ℕ, Fin (dpDim dp.stateCard t) → Fin (dpDim dp.stateCard (t + 1)) → WithTop α :=
  dpChainMatrix dp.State dp.Action dp.nextState dp.stageCost dp.stateCard (fun _ ↦ Equiv.refl _)

/-- Action-level and transition-matrix forward values coincide on `dp`. -/
theorem forwardValue_eq_transitionForwardValue
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    (dp : FiniteHorizonDP T α) (t : Fin (T + 1)) (s : dp.State t) :
    dp.forwardValue t s = dp.transitionForwardValue t s :=
  dpForwardValue_eq_dpTransitionForwardValue dp.State dp.Action dp.nextState dp.stageCost
    (pointInit dp.initState) t s

/-- One-step forward value of `dp` equals `minPlusMulVec` by `dp.transitionMatrix`. -/
theorem forwardValue_succ_eq_minPlusMulVec
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    (dp : FiniteHorizonDP T α) (t : Fin T) :
    dp.forwardValue t.succ = minPlusMulVec (dp.transitionMatrix t) (dp.forwardValue t.castSucc) :=
  dpForwardValue_succ_eq_minPlusMulVec dp.State dp.Action dp.nextState dp.stageCost
    (pointInit dp.initState) t

/-- Transition-based forward value of `dp` equals `minPlusChainPropagate` along `dp.chainMatrix`. -/
theorem transitionForwardValue_eq_minPlusChainPropagate [AddCommMonoid α] [LinearOrder α]
    (dp : FiniteHorizonDP T α) (t : Fin (T + 1)) (s : dp.State t) :
    dp.transitionForwardValue t s =
      minPlusChainPropagate (dpDim dp.stateCard) dp.chainMatrix
        (pointInit dp.initState) t.1 (finCongr (dpDim_eq dp.stateCard t).symm s) :=
  dpTransitionForwardValue_eq_minPlusChainPropagate dp.State dp.Action dp.nextState dp.stageCost
    (pointInit dp.initState) dp.stateCard (fun _ ↦ Equiv.refl _) t s

/-- Forward value of `dp` equals the minimum trajectory cost over trajectories ending at `s`. -/
theorem forwardValue_eq_inf_trajectoryCost
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α]
    (dp : FiniteHorizonDP T α) (t : Fin (T + 1)) (s : dp.State t) :
    dp.forwardValue t s =
      (Finset.univ.filter fun tr : dp.Trajectory t ↦ tr.lastState = s).inf dp.trajectoryCost :=
  dpForwardValue_eq_inf_trajectoryCost dp.State dp.Action dp.nextState dp.stageCost
    (pointInit dp.initState) t s

/-- Forward–backward equivalence on `dp`: `dp.backwardValue 0 dp.initState` equals the minimum
terminal forward value `Finset.univ.inf (dp.forwardValue (Fin.last T))`. -/
theorem backwardValue_eq_inf_forwardValue_last
    [AddCommMonoid α] [LinearOrder α] [IsOrderedAddMonoid α] (dp : FiniteHorizonDP T α) :
    dp.backwardValue 0 dp.initState = Finset.univ.inf (dp.forwardValue (Fin.last T)) :=
  dpBackwardValue_eq_inf_forwardValue_last dp.State dp.Action dp.nextState dp.stageCost dp.initState

end FiniteHorizonDP

/-- Stage-wise state cardinalities `(3, 2, 2)` for `twoStageWitnessDP`. -/
@[expose, reducible]
def witnessStateCard : Fin 3 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2

/-- State-dependent action cardinalities for `twoStageWitnessDP`. -/
@[expose, reducible]
def witnessActCard : ∀ t : Fin 2, Fin (witnessStateCard t.castSucc) → ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => 3
  | ⟨0, _⟩, ⟨1, _⟩ => 3
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 2

/-- Deterministic transition map for `twoStageWitnessDP`. -/
@[expose] def witnessNextState (t : Fin 2) (s : Fin (witnessStateCard t.castSucc))
    (a : Fin (witnessActCard t s)) : Fin (witnessStateCard t.succ) :=
  ⟨if t.1 = 0 then
    if s.1 = 0 then (if a.1 ≤ 1 then 0 else 1) else (if a.1 = 0 then 0 else 1)
   else (if a.1 = 0 then 0 else 1),
   by rcases t with ⟨t, ht⟩; interval_cases t <;> dsimp [witnessStateCard] <;> split_ifs <;> omega⟩

/-- Stage cost function for `twoStageWitnessDP`. -/
@[expose] def witnessStageCost (t : Fin 2) (s : Fin (witnessStateCard t.castSucc))
    (a : Fin (witnessActCard t s)) : ℝ :=
  if t.1 = 0 then
    if s.1 = 0 then (if a.1 = 0 then 2 else if a.1 = 1 then 4 else 5)
    else if s.1 = 1 then (if a.1 = 0 then 4 else if a.1 = 1 then 3 else 1)
    else 3
  else if s.1 = 0 then (if a.1 = 0 then 3 else 2) else (if a.1 = 0 then 1 else 4)

/-- Explicit two-stage `FiniteHorizonDP 2 ℝ` witness with state counts `(3, 2, 2)`. -/
@[expose] def twoStageWitnessDP : FiniteHorizonDP 2 ℝ where
  stateCard := witnessStateCard
  initState := 0
  actCard := witnessActCard
  nextState := witnessNextState
  stageCost := witnessStageCost

/-- Stage-0 collapsed transition matrix of `twoStageWitnessDP` evaluates to
`![![2, 5], ![4, 1], ![3, 3]]`. -/
theorem twoStageWitnessDP_transitionMatrix_zero :
    twoStageWitnessDP.transitionMatrix 0 =
      (![![2, 5], ![4, 1], ![3, 3]] : Fin 3 → Fin 2 → WithTop ℝ) := by
  ext s s'; rw [FiniteHorizonDP.transitionMatrix_apply, finset_filter_inf_eq_ite]
  fin_cases s <;> fin_cases s'
  · exact fin3_inf_eq _ 2 (Or.inl rfl) le_rfl
      (withTop_coe_le_of_le (by dsimp [twoStageWitnessDP, witnessStageCost]; norm_num)) le_top
  · exact fin3_inf_eq _ 5 (Or.inr (Or.inr rfl)) le_top le_top le_rfl
  · exact fin3_inf_eq _ 4 (Or.inl rfl) le_rfl le_top le_top
  · exact fin3_inf_eq _ 1 (Or.inr (Or.inr rfl)) le_top
      (withTop_coe_le_of_le (by dsimp [twoStageWitnessDP, witnessStageCost]; norm_num)) le_rfl
  · exact fin2_inf_eq _ 3 (Or.inl rfl) le_rfl le_top
  · exact fin2_inf_eq _ 3 (Or.inr rfl) le_top le_rfl

/-- Stage-1 collapsed transition matrix of `twoStageWitnessDP` evaluates to
`![![3, 2], ![1, 4]]`. -/
theorem twoStageWitnessDP_transitionMatrix_one :
    twoStageWitnessDP.transitionMatrix 1 = (![![3, 2], ![1, 4]] : Fin 2 → Fin 2 → WithTop ℝ) := by
  ext s s'; rw [FiniteHorizonDP.transitionMatrix_apply, finset_filter_inf_eq_ite]
  fin_cases s <;> fin_cases s'
  · exact fin2_inf_eq _ 3 (Or.inl rfl) le_rfl le_top
  · exact fin2_inf_eq _ 2 (Or.inr rfl) le_top le_rfl
  · exact fin2_inf_eq _ 1 (Or.inl rfl) le_rfl le_top
  · exact fin2_inf_eq _ 4 (Or.inr rfl) le_top le_rfl

/-- Stage-1 forward value vector of `twoStageWitnessDP` equals `![2, 5]`. -/
theorem twoStageWitnessDP_forwardValue_one :
    twoStageWitnessDP.forwardValue 1 = (![2, 5] : Fin 2 → WithTop ℝ) := by
  have h := FiniteHorizonDP.forwardValue_succ_eq_minPlusMulVec twoStageWitnessDP 0
  rw [twoStageWitnessDP_transitionMatrix_zero] at h
  have h0 :
      twoStageWitnessDP.forwardValue (0 : Fin 2).castSucc = pointInit twoStageWitnessDP.initState :=
    FiniteHorizonDP.forwardValue_zero twoStageWitnessDP
  rw [h0] at h
  have hvec :
      minPlusMulVec (![![2, 5], ![4, 1], ![3, 3]] : Fin 3 → Fin 2 → WithTop ℝ)
        (pointInit (0 : Fin 3)) = ![2, 5] := by
    ext j; rw [minPlusMulVec_apply]; fin_cases j
    · refine fin3_inf_eq _ 2 (Or.inl (by simp)) (by simp) (by simp) (by simp)
    · refine fin3_inf_eq _ 5 (Or.inl (by simp)) (by simp) (by simp) (by simp)
  exact h.trans hvec

/-- Terminal forward value vector of `twoStageWitnessDP` equals `![5, 4]`. -/
theorem twoStageWitnessDP_forwardValue_last :
    twoStageWitnessDP.forwardValue (Fin.last 2) = (![5, 4] : Fin 2 → WithTop ℝ) := by
  have h := FiniteHorizonDP.forwardValue_succ_eq_minPlusMulVec twoStageWitnessDP 1
  rw [twoStageWitnessDP_transitionMatrix_one] at h
  have h1 :
      twoStageWitnessDP.forwardValue (1 : Fin 2).castSucc = (![2, 5] : Fin 2 → WithTop ℝ) :=
    twoStageWitnessDP_forwardValue_one
  rw [h1] at h
  have hvec :
      minPlusMulVec (![![3, 2], ![1, 4]] : Fin 2 → Fin 2 → WithTop ℝ) ![2, 5] = ![5, 4] := by
    ext j; rw [minPlusMulVec_apply]; fin_cases j
    · refine fin2_inf_eq _ 5 (Or.inl (by simp; norm_num)) (by simp; norm_num) ?_
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact withTop_coe_le_of_le (by norm_num)
    · refine fin2_inf_eq _ 4 (Or.inl (by simp; norm_num)) (by simp; norm_num) ?_
      simp only [Fin.isValue, Matrix.cons_val_one]
      exact withTop_coe_le_of_le (by norm_num)
  exact h.trans hvec

/-- Stage-1 backward value vector of `twoStageWitnessDP` equals `![2, 1]`. -/
theorem twoStageWitnessDP_backwardValue_one :
    twoStageWitnessDP.backwardValue 1 = (![2, 1] : Fin 2 → WithTop ℝ) := by
  ext s
  have hs := FiniteHorizonDP.backwardValue_castSucc twoStageWitnessDP 1 s
  have hlast : ∀ x : twoStageWitnessDP.State (Fin.succ 1),
      twoStageWitnessDP.backwardValue (Fin.succ 1) x = 0 :=
    FiniteHorizonDP.backwardValue_last twoStageWitnessDP
  simp_rw [hlast, add_zero] at hs
  refine hs.trans ?_
  dsimp only [FiniteHorizonDP.State, twoStageWitnessDP, witnessStateCard] at s ⊢
  fin_cases s <;> dsimp only [witnessActCard, witnessNextState, witnessStageCost]
  · exact fin2_inf_eq _ 2 (Or.inr (by norm_num)) (withTop_coe_le_of_le (by norm_num)) (by norm_num)
  · exact fin2_inf_eq _ 1 (Or.inl (by norm_num)) (by norm_num) (withTop_coe_le_of_le (by norm_num))

/-- Stage-0 backward value vector of `twoStageWitnessDP` equals `![4, 2, 4]`. -/
theorem twoStageWitnessDP_backwardValue_zero :
    twoStageWitnessDP.backwardValue 0 = (![4, 2, 4] : Fin 3 → WithTop ℝ) := by
  have h1 : ∀ x : twoStageWitnessDP.State (Fin.succ 0),
      twoStageWitnessDP.backwardValue (Fin.succ 0) x = (![2, 1] : Fin 2 → WithTop ℝ) x :=
    fun x ↦ congrFun twoStageWitnessDP_backwardValue_one x
  ext s
  have hs := FiniteHorizonDP.backwardValue_castSucc twoStageWitnessDP 0 s
  simp_rw [h1] at hs
  refine hs.trans ?_
  dsimp only [FiniteHorizonDP.State, twoStageWitnessDP, witnessStateCard] at s ⊢
  fin_cases s <;> dsimp only [witnessActCard, witnessNextState, witnessStageCost]
  · exact fin3_inf_eq _ 4 (Or.inl (by norm_num)) (by norm_num)
      (withTop_coe_le_of_le (by norm_num)) (withTop_coe_le_of_le (by norm_num))
  · exact fin3_inf_eq _ 2 (Or.inr (Or.inr (by norm_num)))
      (withTop_coe_le_of_le (by norm_num)) (withTop_coe_le_of_le (by norm_num)) (by norm_num)
  · exact fin2_inf_eq _ 4 (Or.inr (by norm_num)) (withTop_coe_le_of_le (by norm_num)) (by norm_num)

/-- **Joint verification on `twoStageWitnessDP`**: action-level forward values coincide with
transition-based forward values and `minPlusMulVec` updates at every stage, and
`backwardValue 0 initState = Finset.univ.inf (forwardValue (Fin.last 2)) = 4`. -/
theorem twoStageWitnessDP_summary :
    (∀ t s, twoStageWitnessDP.forwardValue t s = twoStageWitnessDP.transitionForwardValue t s) ∧
    (∀ t : Fin 2, twoStageWitnessDP.forwardValue t.succ =
      minPlusMulVec (twoStageWitnessDP.transitionMatrix t)
        (twoStageWitnessDP.forwardValue t.castSucc)) ∧
    twoStageWitnessDP.backwardValue 0 twoStageWitnessDP.initState = 4 ∧
    Finset.univ.inf (twoStageWitnessDP.forwardValue (Fin.last 2)) = 4 ∧
    twoStageWitnessDP.backwardValue 0 twoStageWitnessDP.initState =
      Finset.univ.inf (twoStageWitnessDP.forwardValue (Fin.last 2)) := by
  have hback0 : twoStageWitnessDP.backwardValue 0 twoStageWitnessDP.initState = 4 := by
    rw [twoStageWitnessDP_backwardValue_zero]; rfl
  have hinf_last : Finset.univ.inf (twoStageWitnessDP.forwardValue (Fin.last 2)) = 4 := by
    rw [twoStageWitnessDP_forwardValue_last]
    exact fin2_inf_eq _ 4 (Or.inr rfl) (withTop_coe_le_of_le (by norm_num)) le_rfl
  exact ⟨twoStageWitnessDP.forwardValue_eq_transitionForwardValue,
    twoStageWitnessDP.forwardValue_succ_eq_minPlusMulVec,
    hback0, hinf_last, hback0.trans hinf_last.symm⟩

end BundledDPAndWitness

end Optimization
