/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Control.FiniteHorizonMDP.LinearProgramming
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Lexicographic Dynamic Programming and Parametric Bellman Regularity

This module develops lexicographic secondary-objective dynamic programming and parametric Bellman
value regularity for finite-horizon controlled Markov decision processes (MDPs) on top of
`PaperLib.Probability.Control.FiniteHorizonMDP.LinearProgramming`:

1. **Lexicographic constrained dynamic programming**: backward recursion `lexMinValue`,
   `lexMaxValue`, and `lexMaxTerminalValue` optimizing a secondary cumulative or terminal
   objective `M₂` over primary `bellmanValue M₁`-optimal action sets, together with measurable
   greedy selectors `lexMinPolicy`, `lexMaxPolicy`, and `lexMaxTerminalPolicy`. The primary and
   secondary MDPs `M₁` and `M₂` may have distinct transition kernels (`M₁.kernel` vs `M₂.kernel`).
2. **Parametric MDP value regularity**: for `parametricMDP` and `parametricBellmanValue` with
   affine stage and terminal perturbations $\ell_k^\lambda = \ell_k + \lambda c_k$ and
   $g_\lambda = g + \lambda c_N$, `parametricBellmanValue` shifts affinely under terminal
   constants, is concave and globally Lipschitz in $\lambda$, and attains its maximum on every
   nonempty compact interval $[a, b]$ and (under the general Slater strict-feasibility condition
   `expectedTrajCost (M.withCosts cStage cTerm ...) π₀ x₀ < 0`) on $[0, \infty)$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.negCosts`, `PaperLib.ProbabilityTheory.lexMinValue`,
  `PaperLib.ProbabilityTheory.lexMaxValue`, `PaperLib.ProbabilityTheory.lexMinPolicy`,
  `PaperLib.ProbabilityTheory.lexMaxPolicy`: negated-cost MDP wrapper, backward lexicographic
  secondary value functions, and measurable lexicographic greedy Markov policies.
- `PaperLib.ProbabilityTheory.terminalRewardMDP`,
  `PaperLib.ProbabilityTheory.lexMaxTerminalValue`,
  `PaperLib.ProbabilityTheory.lexMaxTerminalPolicy`: zero-stage-cost terminal reward MDP and
  lexicographic terminal-reward optimization over primary Bellman-optimal actions.

## Main results

- `PaperLib.ProbabilityTheory.policyEval_lexMinPolicy`,
  `PaperLib.ProbabilityTheory.lexMinValue_le_policyEval_of_isGreedy`,
  `PaperLib.ProbabilityTheory.expectedTrajCost_lexMinPolicy`,
  `PaperLib.ProbabilityTheory.lexMinValue_zero_le_expectedTrajCost_of_isGreedy`,
  `PaperLib.ProbabilityTheory.policyEval_lexMaxPolicy`,
  `PaperLib.ProbabilityTheory.policyEval_le_lexMaxValue_of_isGreedy`: optimality of
  lexicographic Markov policies over all primary-greedy Markov policies.
- `PaperLib.ProbabilityTheory.expectedTrajTerminal_lexMaxTerminalPolicy`,
  `PaperLib.ProbabilityTheory.expectedTrajTerminal_le_of_isGreedy`: lexicographic terminal reward
  optimality over all primary-greedy Markov policies.
- `PaperLib.ProbabilityTheory.parametricBellmanValue_add_const_terminal`,
  `PaperLib.ProbabilityTheory.concaveOn_parametricBellmanValue`,
  `PaperLib.ProbabilityTheory.lipschitzWith_parametricBellmanValue`,
  `PaperLib.ProbabilityTheory.exists_lipschitzWith_parametricBellmanValue`,
  `PaperLib.ProbabilityTheory.exists_isMaxOn_parametricBellmanValue_Icc`,
  `PaperLib.ProbabilityTheory.exists_isMaxOn_parametricBellmanValue_Ici_of_strictlyFeasible`:
  affine shift, concavity, global Lipschitz continuity, compact-interval attainment, and Slater
  dual attainment on $[0, \infty)$.

## References

- O. Hernández-Lerma and J. B. Lasserre, *Discrete-Time Markov Control Processes: Basic Optimality
  Criteria*, Springer, New York, 1996, DOI 10.1007/978-1-4612-0729-0.
- M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming*, John Wiley
  & Sons, New York, 1994, DOI 10.1002/9780470316887.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, Princeton, NJ, 1970,
  DOI 10.1515/9781400873173.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

section LexicographicDP

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Finite-horizon MDP obtained by negating both the stage and terminal costs of `M`. -/
def negCosts {N : ℕ} (M : KernelMDP X U N) : KernelMDP X U N :=
  M.withCosts (fun k x u ↦ -M.stageCost k x u) (fun x ↦ -M.terminalCost x)
    (fun k u ↦ (M.measurable_stageCost k u).neg) M.measurable_terminalCost.neg

@[simp] lemma negCosts_kernel {N : ℕ} (M : KernelMDP X U N) :
    (negCosts M).kernel = M.kernel := by rfl

@[simp] lemma negCosts_stageCost {N : ℕ} (M : KernelMDP X U N) (k : Fin N) (x : X) (u : U) :
    (negCosts M).stageCost k x u = -M.stageCost k x u := by rfl

@[simp] lemma negCosts_terminalCost {N : ℕ} (M : KernelMDP X U N) (x : X) :
    (negCosts M).terminalCost x = -M.terminalCost x := by rfl

@[simp] lemma negCosts_tail {N : ℕ} (M : KernelMDP X U (N + 1)) :
    (negCosts M).tail = negCosts M.tail := by rfl

instance isRegularMDP_negCosts [TopologicalSpace U] {N : ℕ} (M : KernelMDP X U N)
    [hM : IsRegularMDP M] : IsRegularMDP (negCosts M) :=
  IsRegularMDP.withCosts M _ _ _ _ (fun k x ↦ (hM.stageCost_continuous k x).neg)
    (fun k ↦ have ⟨C, hC⟩ := hM.stageCost_bounded k; ⟨C, fun x u ↦ by simpa using hC x u⟩)
    (have ⟨C, hC⟩ := hM.terminalCost_bounded; ⟨C, fun x ↦ by simpa using hC x⟩)

private lemma policyEval_negCosts :
    ∀ {N : ℕ} (M : KernelMDP X U N) (π : DetMarkovPolicy X U N) (k : Fin (N + 1)) (x : X),
      policyEval (negCosts M) π k x = - policyEval M π k x
  | 0, _, _, _, _ => rfl
  | n + 1, M, π, k, x => by
      cases k using Fin.cases with
      | zero =>
          have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
          rw [h0, policyEval_castSucc, policyEval_castSucc]
          simp only [negCosts_stageCost, negCosts_kernel]
          change -M.stageCost 0 x (π.act 0 x) +
            ∫ y, policyEval (negCosts M.tail) π.tail 0 y ∂(M.kernel (x, π.act 0 x)) =
            -(M.stageCost 0 x (π.act 0 x) +
              ∫ y, policyEval M.tail π.tail 0 y ∂(M.kernel (x, π.act 0 x)))
          simp_rw [policyEval_negCosts M.tail π.tail 0]; rw [integral_neg]; ring
      | succ j => exact policyEval_negCosts M.tail π.tail j x

/-- Backward lexicographic secondary minimum value $\widetilde{J}_k^{\,\min}(x)$ over primary
`bellmanValue M₁`-optimal action sets. -/
noncomputable def lexMinValue [TopologicalSpace U] :
    ∀ {N : ℕ} (M₁ M₂ : KernelMDP X U N) [IsRegularMDP M₁] [IsRegularMDP M₂],
      Fin (N + 1) → X → ℝ
  | 0, _, M₂, _, _, _ => M₂.terminalCost
  | _ + 1, M₁, M₂, _, _, k => Fin.cases (fun x ↦ lexCaratheodoryMinVal (bellmanQ M₁ 0)
      (fun x' u ↦ M₂.stageCost 0 x' u +
        ∫ y, lexMinValue M₁.tail M₂.tail 0 y ∂(M₂.kernel (x', u))) x)
      (lexMinValue M₁.tail M₂.tail) k

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lexMinValue` at positive horizon. -/
lemma lexMinValue_def [TopologicalSpace U] {N : ℕ} (M₁ M₂ : KernelMDP X U (N + 1))
    [IsRegularMDP M₁] [IsRegularMDP M₂] (k : Fin (N + 2)) (x : X) :
    lexMinValue M₁ M₂ k x = Fin.cases (fun x' ↦ lexCaratheodoryMinVal (bellmanQ M₁ 0)
      (fun x'' u ↦ M₂.stageCost 0 x'' u +
        ∫ y, lexMinValue M₁.tail M₂.tail 0 y ∂(M₂.kernel (x'', u))) x')
      (lexMinValue M₁.tail M₂.tail) k x := by rfl

/-- Step-shift identity for `PaperLib.ProbabilityTheory.lexMinValue`. -/
theorem lexMinValue_succ [TopologicalSpace U] {N : ℕ} (M₁ M₂ : KernelMDP X U (N + 1))
    [IsRegularMDP M₁] [IsRegularMDP M₂] (k : Fin (N + 1)) (x : X) :
    lexMinValue M₁ M₂ k.succ x = lexMinValue M₁.tail M₂.tail k x := by rfl

@[simp] theorem lexMinValue_last [TopologicalSpace U] :
    ∀ {N : ℕ} (M₁ M₂ : KernelMDP X U N) [IsRegularMDP M₁] [IsRegularMDP M₂] (x : X),
      lexMinValue M₁ M₂ (Fin.last N) x = M₂.terminalCost x
  | 0, _, _, _, _, _ => rfl
  | _ + 1, M₁, M₂, _, _, x => lexMinValue_last M₁.tail M₂.tail x

private lemma lexMinValue_castSucc_eq [TopologicalSpace U] :
    ∀ {N : ℕ} (M₁ M₂ : KernelMDP X U N) [IsRegularMDP M₁] [IsRegularMDP M₂]
      (k : Fin N) (x : X), lexMinValue M₁ M₂ k.castSucc x = lexCaratheodoryMinVal (bellmanQ M₁ k)
        (fun x' u ↦ M₂.stageCost k x' u + ∫ y, lexMinValue M₁ M₂ k.succ y ∂(M₂.kernel (x', u))) x
  | 0, _, _, _, _, k, _ => k.elim0
  | _ + 1, M₁, M₂, _, _, k, x => by
      cases k using Fin.cases with
      | zero => rfl
      | succ j => exact lexMinValue_castSucc_eq M₁.tail M₂.tail j x

theorem lexMinValue_castSucc [TopologicalSpace U] {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] (k : Fin N) (x : X) :
    lexMinValue M₁ M₂ k.castSucc x = sInf ((fun u ↦ M₂.stageCost k x u +
      ∫ y, lexMinValue M₁ M₂ k.succ y ∂(M₂.kernel (x, u))) ''
      caratheodoryArgminSet (bellmanQ M₁ k) x) := by
  rw [lexMinValue_castSucc_eq, lexCaratheodoryMinVal_def]

/-- Backward lexicographic secondary maximum value $\widetilde{J}_k^{\,\max}(x)$ over primary
`bellmanValue M₁`-optimal action sets. -/
noncomputable def lexMaxValue [TopologicalSpace U] {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] (k : Fin (N + 1)) (x : X) : ℝ :=
  -lexMinValue M₁ (negCosts M₂) k x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lexMaxValue`. -/
lemma lexMaxValue_def [TopologicalSpace U] {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] (k : Fin (N + 1)) (x : X) :
    lexMaxValue M₁ M₂ k x = -lexMinValue M₁ (negCosts M₂) k x := by rfl

/-- Step-shift identity for `PaperLib.ProbabilityTheory.lexMaxValue`. -/
theorem lexMaxValue_succ [TopologicalSpace U] {N : ℕ} (M₁ M₂ : KernelMDP X U (N + 1))
    [IsRegularMDP M₁] [IsRegularMDP M₂] (k : Fin (N + 1)) (x : X) :
    lexMaxValue M₁ M₂ k.succ x = lexMaxValue M₁.tail M₂.tail k x := by rfl

@[simp] theorem lexMaxValue_last [TopologicalSpace U] {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] (x : X) :
    lexMaxValue M₁ M₂ (Fin.last N) x = M₂.terminalCost x := by
  rw [lexMaxValue_def, lexMinValue_last, negCosts_terminalCost, neg_neg]

section PolishLex

variable [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]

private lemma lexMinValue_measurable_and_bounded :
    ∀ {N : ℕ} (M₁ M₂ : KernelMDP X U N) [IsRegularMDP M₁] [IsRegularMDP M₂],
      (∀ k, Measurable (lexMinValue M₁ M₂ k)) ∧ ∃ C : ℝ, ∀ k x, |lexMinValue M₁ M₂ k x| ≤ C
  | 0, _, M₂, _, hM₂ => have ⟨C, hC⟩ := hM₂.terminalCost_bounded
      ⟨fun _ ↦ M₂.measurable_terminalCost, ⟨C, fun _ x ↦ hC x⟩⟩
  | N + 1, M₁, M₂, _, hM₂ => by
      obtain ⟨h_tm, C_t, hC_t⟩ := lexMinValue_measurable_and_bounded M₁.tail M₂.tail
      have ⟨C₀, hC₀⟩ := hM₂.stageCost_bounded 0
      let Q₂₀ : X → U → ℝ := fun x u ↦
        M₂.stageCost 0 x u + ∫ y, lexMinValue M₁.tail M₂.tail 0 y ∂(M₂.kernel (x, u))
      have hQ_m : ∀ u, Measurable fun x ↦ Q₂₀ x u := fun u ↦ (M₂.measurable_stageCost 0 u).add
        (((h_tm 0).stronglyMeasurable.integral_kernel).measurable.comp
          (measurable_id.prodMk measurable_const))
      have hQ_c : ∀ x, Continuous (Q₂₀ x) := fun x ↦ (hM₂.stageCost_continuous 0 x).add
        (continuous_integral_of_setwise_continuous (fun u ↦ M₂.kernel (x, u))
          (hM₂.kernel_setwise_continuous x) (h_tm 0) ⟨C_t, hC_t 0⟩)
      have hV₀_m := measurable_lexCaratheodoryMinVal (bellmanQ M₁ 0) Q₂₀
        (measurable_bellmanQ M₁ 0) (continuous_bellmanQ M₁ 0) hQ_m hQ_c
      have hQ_b : ∀ x u, |Q₂₀ x u| ≤ C₀ + max C_t 0 := fun x u ↦
        (abs_add_le _ _).trans (add_le_add (hC₀ x u) (abs_integral_le_of_bounded _ (hC_t 0)))
      have hV₀_b : ∀ x, |lexMinValue M₁ M₂ 0 x| ≤ C₀ + max C_t 0 := fun x ↦ by
        obtain ⟨u₀, hu₀⟩ := nonempty_caratheodoryArgminSet (bellmanQ M₁ 0)
          (continuous_bellmanQ M₁ 0) x
        change |lexCaratheodoryMinVal (bellmanQ M₁ 0) Q₂₀ x| ≤ C₀ + max C_t 0
        exact abs_le.mpr ⟨le_csInf ((nonempty_caratheodoryArgminSet (bellmanQ M₁ 0)
          (continuous_bellmanQ M₁ 0) x).image _) fun y ⟨u, _, hy⟩ ↦
            hy ▸ (abs_le.mp (hQ_b x u)).1,
          (lexCaratheodoryMinVal_le (bellmanQ M₁ 0) Q₂₀ hQ_c x hu₀).trans
            (abs_le.mp (hQ_b x u₀)).2⟩
      refine ⟨Fin.cases hV₀_m h_tm, ⟨max (C₀ + max C_t 0) C_t, fun k x ↦ ?_⟩⟩
      cases k using Fin.cases with
      | zero => exact (hV₀_b x).trans (le_max_left _ _)
      | succ j => exact (hC_t j x).trans (le_max_right _ _)

theorem measurable_lexMinValue {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] (k : Fin (N + 1)) :
    Measurable (lexMinValue M₁ M₂ k) := (lexMinValue_measurable_and_bounded M₁ M₂).1 k

theorem bounded_lexMinValue {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] :
    ∃ C : ℝ, ∀ k x, |lexMinValue M₁ M₂ k x| ≤ C := (lexMinValue_measurable_and_bounded M₁ M₂).2

theorem lexMaxValue_castSucc {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [hM₂ : IsRegularMDP M₂] (k : Fin N) (x : X) :
    lexMaxValue M₁ M₂ k.castSucc x = sSup ((fun u ↦ M₂.stageCost k x u +
      ∫ y, lexMaxValue M₁ M₂ k.succ y ∂(M₂.kernel (x, u))) ''
      caratheodoryArgminSet (bellmanQ M₁ k) x) := by
  rw [lexMaxValue_def, lexMinValue_castSucc]; let S := caratheodoryArgminSet (bellmanQ M₁ k) x
  have hS_ne := nonempty_caratheodoryArgminSet (bellmanQ M₁ k) (continuous_bellmanQ M₁ k) x
  let f : U → ℝ := fun u ↦ M₂.stageCost k x u +
    ∫ y, lexMaxValue M₁ M₂ k.succ y ∂(M₂.kernel (x, u))
  have hf_neg : (fun u ↦ (negCosts M₂).stageCost k x u +
      ∫ y, lexMinValue M₁ (negCosts M₂) k.succ y ∂((negCosts M₂).kernel (x, u))) =
      fun u ↦ -f u := by
    ext u
    have h_eq : (fun y ↦ lexMinValue M₁ (negCosts M₂) k.succ y) =
        fun y ↦ -lexMaxValue M₁ M₂ k.succ y := funext fun y ↦ by
      rw [lexMaxValue_def, neg_neg]
    rw [h_eq, integral_neg, negCosts_stageCost, negCosts_kernel]
    dsimp only [f]; ring
  change -sInf ((fun u ↦ (negCosts M₂).stageCost k x u +
    ∫ y, lexMinValue M₁ (negCosts M₂) k.succ y ∂((negCosts M₂).kernel (x, u))) '' S) = sSup (f '' S)
  rw [hf_neg]
  have ⟨C₁, hC₁⟩ := hM₂.stageCost_bounded k; have ⟨C₂, hC₂⟩ := bounded_lexMinValue M₁ (negCosts M₂)
  have hf_bdd : ∀ u, |f u| ≤ C₁ + max C₂ 0 := fun u ↦
    (abs_add_le _ _).trans (add_le_add (hC₁ x u) (abs_integral_le_of_bounded _ fun y ↦ by
      rw [lexMaxValue_def, abs_neg]; exact hC₂ k.succ y))
  refine le_antisymm ?_ (csSup_le (hS_ne.image f) fun y ⟨u, hu, hy⟩ ↦ hy ▸ le_neg.mpr
    (csInf_le ⟨-(C₁ + max C₂ 0), fun z ⟨v, _, hz⟩ ↦ hz ▸ neg_le_neg (abs_le.mp (hf_bdd v)).2⟩
      ⟨u, hu, rfl⟩))
  rw [neg_le]; exact le_csInf (hS_ne.image _) fun y ⟨u, hu, hy⟩ ↦ hy ▸ neg_le_neg
    (le_csSup ⟨C₁ + max C₂ 0, fun z ⟨v, _, hz⟩ ↦ hz ▸ (abs_le.mp (hf_bdd v)).2⟩ ⟨u, hu, rfl⟩)

theorem measurable_lexMaxValue {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] (k : Fin (N + 1)) : Measurable (lexMaxValue M₁ M₂ k) := by
  change Measurable fun x ↦ -lexMinValue M₁ (negCosts M₂) k x
  exact (measurable_lexMinValue M₁ (negCosts M₂) k).neg

theorem bounded_lexMaxValue {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] : ∃ C : ℝ, ∀ k x, |lexMaxValue M₁ M₂ k x| ≤ C := by
  have ⟨C, hC⟩ := bounded_lexMinValue M₁ (negCosts M₂)
  exact ⟨C, fun k x ↦ by rw [lexMaxValue_def, abs_neg]; exact hC k x⟩

/-- Deterministic Markov policy minimizing the secondary objective `M₂` pointwise over primary
`bellmanValue M₁`-optimal action sets. -/
noncomputable def lexMinPolicy {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [hM₂ : IsRegularMDP M₂] : DetMarkovPolicy X U N where
  act k := lexCaratheodorySelector (bellmanQ M₁ k)
    (fun x u ↦ M₂.stageCost k x u + ∫ y, lexMinValue M₁ M₂ k.succ y ∂(M₂.kernel (x, u)))
    (measurable_bellmanQ M₁ k) (continuous_bellmanQ M₁ k)
    (fun u ↦ (M₂.measurable_stageCost k u).add
      ((MeasureTheory.StronglyMeasurable.integral_kernel
        (measurable_lexMinValue M₁ M₂ k.succ).stronglyMeasurable).measurable.comp
        (measurable_id.prodMk measurable_const)))
    (fun x ↦ have ⟨C, hC⟩ := bounded_lexMinValue M₁ M₂; (hM₂.stageCost_continuous k x).add
      (continuous_integral_of_setwise_continuous (fun u ↦ M₂.kernel (x, u))
        (hM₂.kernel_setwise_continuous x) (measurable_lexMinValue M₁ M₂ k.succ) ⟨C, hC k.succ⟩))
  measurable_act _ := measurable_lexCaratheodorySelector _ _ _ _ _ _

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lexMinPolicy`. -/
lemma lexMinPolicy_def {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [hM₂ : IsRegularMDP M₂] (k : Fin N) :
    (lexMinPolicy M₁ M₂).act k = lexCaratheodorySelector (bellmanQ M₁ k)
      (fun x u ↦ M₂.stageCost k x u + ∫ y, lexMinValue M₁ M₂ k.succ y ∂(M₂.kernel (x, u)))
      (measurable_bellmanQ M₁ k) (continuous_bellmanQ M₁ k)
      (fun u ↦ (M₂.measurable_stageCost k u).add
        ((MeasureTheory.StronglyMeasurable.integral_kernel
          (measurable_lexMinValue M₁ M₂ k.succ).stronglyMeasurable).measurable.comp
          (measurable_id.prodMk measurable_const)))
      (fun x ↦ have ⟨C, hC⟩ := bounded_lexMinValue M₁ M₂; (hM₂.stageCost_continuous k x).add
        (continuous_integral_of_setwise_continuous (fun u ↦ M₂.kernel (x, u))
          (hM₂.kernel_setwise_continuous x) (measurable_lexMinValue M₁ M₂ k.succ)
          ⟨C, hC k.succ⟩)) := by rfl

theorem lexMinPolicy_isGreedy {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] :
    IsBellmanGreedyPolicy M₁ (bellmanValue M₁) (lexMinPolicy M₁ M₂) := by
  rw [isBellmanGreedyPolicy_iff]; intro k x
  change bellmanQ M₁ k x ((lexMinPolicy M₁ M₂).act k x) = sInf (Set.range (bellmanQ M₁ k x))
  rw [← bellmanValue_castSucc M₁ k x]; refine le_antisymm ?_ (bellmanValue_le_bellmanQ M₁ k x _)
  rw [bellmanValue_castSucc_eq_caratheodoryMinVal, ← mem_caratheodoryArgminSet_iff,
    lexMinPolicy_def]
  exact lexCaratheodorySelector_mem_argmin _ _ _ _ _ _ x

omit [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U] in
private lemma policyEval_eq_lexMinValue_of_spec :
    ∀ {N : ℕ} (M₁ M₂ : KernelMDP X U N) [IsRegularMDP M₁] [IsRegularMDP M₂]
      {π : DetMarkovPolicy X U N} (_ : ∀ (k : Fin N) (x : X), M₂.stageCost k x (π.act k x) +
        ∫ y, lexMinValue M₁ M₂ k.succ y ∂(M₂.kernel (x, π.act k x)) =
        lexMinValue M₁ M₂ k.castSucc x) (k : Fin (N + 1)) (x : X),
      policyEval M₂ π k x = lexMinValue M₁ M₂ k x
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, M₁, M₂, _, _, π, hπ, k, x => by
      have h_ih := policyEval_eq_lexMinValue_of_spec M₁.tail M₂.tail (π := π.tail)
        (fun j y ↦ hπ j.succ y)
      cases k using Fin.cases with
      | zero =>
          change M₂.stageCost 0 x (π.act 0 x) +
            ∫ y, policyEval M₂.tail π.tail 0 y ∂(M₂.kernel (x, π.act 0 x)) = _
          simp_rw [h_ih 0]; exact hπ 0 x
      | succ j => exact h_ih j x

theorem policyEval_lexMinPolicy {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] (k : Fin (N + 1)) (x : X) :
    policyEval M₂ (lexMinPolicy M₁ M₂) k x = lexMinValue M₁ M₂ k x := by
  refine policyEval_eq_lexMinValue_of_spec M₁ M₂ (fun j y ↦ ?_) k x
  rw [lexMinPolicy_def]
  exact (lexCaratheodorySelector_spec (bellmanQ M₁ j) _ _ _ _ _ y).trans
    (lexMinValue_castSucc_eq M₁ M₂ j y).symm

theorem lexMinValue_le_policyEval_of_isGreedy :
    ∀ {N : ℕ} (M₁ M₂ : KernelMDP X U N) [IsRegularMDP M₁] [IsRegularMDP M₂]
      {π : DetMarkovPolicy X U N}, IsBellmanGreedyPolicy M₁ (bellmanValue M₁) π →
      ∀ (k : Fin (N + 1)) (x : X), lexMinValue M₁ M₂ k x ≤ policyEval M₂ π k x
  | 0, _, _, _, _, _, _, _, _ => le_rfl
  | N + 1, M₁, M₂, _, hM₂, π, hπ, k, x => by
      have hπ_t : IsBellmanGreedyPolicy M₁.tail (bellmanValue M₁.tail) π.tail := by
        rw [isBellmanGreedyPolicy_iff] at hπ ⊢; exact fun j y ↦ hπ j.succ y
      have h_ih := lexMinValue_le_policyEval_of_isGreedy M₁.tail M₂.tail hπ_t
      cases k using Fin.cases with
      | zero =>
          have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
          have h_arg : π.act 0 x ∈ caratheodoryArgminSet (bellmanQ M₁ 0) x := by
            rw [mem_caratheodoryArgminSet_iff, ← bellmanValue_castSucc_eq_caratheodoryMinVal,
              bellmanValue_castSucc, bellmanQ_def]
            exact le_of_eq ((isBellmanGreedyPolicy_iff M₁ (bellmanValue M₁) π).mp hπ 0 x)
          have ⟨C_lm, hC_lm⟩ := bounded_lexMinValue M₁.tail M₂.tail
          let Q₂ : X → U → ℝ := fun z u ↦
            M₂.stageCost 0 z u + ∫ y, lexMinValue M₁.tail M₂.tail 0 y ∂(M₂.kernel (z, u))
          have h_cont : ∀ z, Continuous (Q₂ z) := fun z ↦ (hM₂.stageCost_continuous 0 z).add
            (continuous_integral_of_setwise_continuous (fun u ↦ M₂.kernel (z, u))
              (hM₂.kernel_setwise_continuous z) (measurable_lexMinValue M₁.tail M₂.tail 0)
              ⟨C_lm, hC_lm 0⟩)
          refine (lexCaratheodoryMinVal_le (bellmanQ M₁ 0) Q₂ h_cont x h_arg).trans ?_
          rw [h0, policyEval_castSucc]
          have ⟨C_pe, hC_pe⟩ := bounded_policyEval M₂.tail (fun j ↦ hM₂.stageCost_bounded j.succ)
            hM₂.terminalCost_bounded π.tail
          exact add_le_add le_rfl (integral_mono
            (integrable_of_bounded_measurable _ (measurable_lexMinValue M₁.tail M₂.tail 0)
              ⟨C_lm, hC_lm 0⟩) (integrable_of_bounded_measurable _ (measurable_policyEval M₂.tail
              (fun j y ↦ hM₂.stageCost_continuous j.succ y) π.tail 0) ⟨C_pe, hC_pe 0⟩) (h_ih 0))
      | succ j => exact h_ih j x

theorem expectedTrajCost_lexMinPolicy {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [hM₂ : IsRegularMDP M₂] (x₀ : X) :
    expectedTrajCost M₂ (lexMinPolicy M₁ M₂) x₀ = lexMinValue M₁ M₂ 0 x₀ := by
  rw [← policyEval_zero_eq_expectedTrajCost M₂ hM₂.stageCost_continuous
    hM₂.stageCost_bounded hM₂.terminalCost_bounded]
  exact policyEval_lexMinPolicy M₁ M₂ 0 x₀

theorem lexMinValue_zero_le_expectedTrajCost_of_isGreedy {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [hM₂ : IsRegularMDP M₂] {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M₁ (bellmanValue M₁) π) (x₀ : X) :
    lexMinValue M₁ M₂ 0 x₀ ≤ expectedTrajCost M₂ π x₀ := by
  rw [← policyEval_zero_eq_expectedTrajCost M₂ hM₂.stageCost_continuous
    hM₂.stageCost_bounded hM₂.terminalCost_bounded]
  exact lexMinValue_le_policyEval_of_isGreedy M₁ M₂ hπ 0 x₀

/-- Deterministic Markov policy maximizing the secondary objective `M₂` pointwise over primary
`bellmanValue M₁`-optimal action sets. -/
noncomputable def lexMaxPolicy {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] : DetMarkovPolicy X U N :=
  lexMinPolicy M₁ (negCosts M₂)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lexMaxPolicy`. -/
lemma lexMaxPolicy_def {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] :
    lexMaxPolicy M₁ M₂ = lexMinPolicy M₁ (negCosts M₂) := by rfl

theorem lexMaxPolicy_isGreedy {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] :
    IsBellmanGreedyPolicy M₁ (bellmanValue M₁) (lexMaxPolicy M₁ M₂) := by
  rw [lexMaxPolicy_def]
  exact lexMinPolicy_isGreedy M₁ (negCosts M₂)

theorem policyEval_lexMaxPolicy {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] (k : Fin (N + 1)) (x : X) :
    policyEval M₂ (lexMaxPolicy M₁ M₂) k x = lexMaxValue M₁ M₂ k x := by
  have h_ev := policyEval_lexMinPolicy M₁ (negCosts M₂) k x
  rw [policyEval_negCosts] at h_ev
  rw [lexMaxPolicy_def, lexMaxValue_def, ← h_ev, neg_neg]

theorem policyEval_le_lexMaxValue_of_isGreedy {N : ℕ} (M₁ M₂ : KernelMDP X U N)
    [IsRegularMDP M₁] [IsRegularMDP M₂] {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M₁ (bellmanValue M₁) π) (k : Fin (N + 1)) (x : X) :
    policyEval M₂ π k x ≤ lexMaxValue M₁ M₂ k x := by
  have h_le := lexMinValue_le_policyEval_of_isGreedy M₁ (negCosts M₂) hπ k x
  rw [policyEval_negCosts] at h_le
  rw [lexMaxValue_def]; linarith

end PolishLex

/-- Finite-horizon MDP with zero stage costs and terminal cost $g$. -/
def terminalRewardMDP {N : ℕ} (M : KernelMDP X U N)
    (g : X → ℝ) (hg_meas : Measurable g) : KernelMDP X U N :=
  M.withCosts (fun _ _ _ ↦ 0) g (fun _ _ ↦ measurable_const) hg_meas

@[simp] lemma terminalRewardMDP_kernel {N : ℕ} (M : KernelMDP X U N)
    (g : X → ℝ) (hg_meas : Measurable g) :
    (terminalRewardMDP M g hg_meas).kernel = M.kernel := by rfl

@[simp] lemma terminalRewardMDP_stageCost {N : ℕ} (M : KernelMDP X U N)
    (g : X → ℝ) (hg_meas : Measurable g) (k : Fin N) (x : X) (u : U) :
    (terminalRewardMDP M g hg_meas).stageCost k x u = 0 := by rfl

@[simp] lemma terminalRewardMDP_terminalCost {N : ℕ} (M : KernelMDP X U N)
    (g : X → ℝ) (hg_meas : Measurable g) (x : X) :
    (terminalRewardMDP M g hg_meas).terminalCost x = g x := by rfl

@[simp] lemma terminalRewardMDP_tail {N : ℕ} (M : KernelMDP X U (N + 1))
    (g : X → ℝ) (hg_meas : Measurable g) :
    (terminalRewardMDP M g hg_meas).tail = terminalRewardMDP M.tail g hg_meas := by rfl

lemma isRegularMDP_terminalRewardMDP [TopologicalSpace U] {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M] (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) : IsRegularMDP (terminalRewardMDP M g hg_meas) :=
  IsRegularMDP.withCosts M _ g _ hg_meas (fun _ _ ↦ continuous_const)
    (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) hg_bdd

lemma expectedTrajCost_terminalRewardMDP {N : ℕ} (M : KernelMDP X U N)
    (g : X → ℝ) (hg_meas : Measurable g) (π : DetMarkovPolicy X U N) (x₀ : X) :
    expectedTrajCost (terminalRewardMDP M g hg_meas) π x₀ =
      expectedTrajTerminal M.kernel g π x₀ := by
  rw [expectedTrajCost_def, expectedTrajTerminal_def]
  simp only [terminalRewardMDP_terminalCost, terminalRewardMDP_stageCost,
    terminalRewardMDP_kernel, Finset.sum_const_zero, add_zero]

/-- Maximum expected terminal reward $g(X_N)$ achievable from step $k$ and state $x$ among
deterministic Markov policies greedy for `bellmanValue M`. -/
noncomputable def lexMaxTerminalValue [TopologicalSpace U] {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M] (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (k : Fin (N + 1)) (x : X) : ℝ :=
  @lexMaxValue X U _ _ _ N M (terminalRewardMDP M g hg_meas) _
    (isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd) k x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lexMaxTerminalValue`. -/
lemma lexMaxTerminalValue_def [TopologicalSpace U] {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M] (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (k : Fin (N + 1)) (x : X) :
    lexMaxTerminalValue M g hg_meas hg_bdd k x =
      @lexMaxValue X U _ _ _ N M (terminalRewardMDP M g hg_meas) _
        (isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd) k x := by rfl

/-- Step-shift identity for `PaperLib.ProbabilityTheory.lexMaxTerminalValue`. -/
theorem lexMaxTerminalValue_succ [TopologicalSpace U] {N : ℕ}
    (M : KernelMDP X U (N + 1)) [IsRegularMDP M] (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (k : Fin (N + 1)) (x : X) :
    lexMaxTerminalValue M g hg_meas hg_bdd k.succ x =
      lexMaxTerminalValue M.tail g hg_meas hg_bdd k x := by rfl

@[simp] theorem lexMaxTerminalValue_last [TopologicalSpace U] {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M] (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (x : X) :
    lexMaxTerminalValue M g hg_meas hg_bdd (Fin.last N) x = g x := by
  have _ := isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd
  rw [lexMaxTerminalValue_def, lexMaxValue_last, terminalRewardMDP_terminalCost]

section PolishLexTerminal

variable [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]

theorem lexMaxTerminalValue_castSucc {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (k : Fin N) (x : X) :
    lexMaxTerminalValue M g hg_meas hg_bdd k.castSucc x = sSup ((fun u ↦
      ∫ y, lexMaxTerminalValue M g hg_meas hg_bdd k.succ y ∂(M.kernel (x, u))) ''
      caratheodoryArgminSet (bellmanQ M k) x) := by
  have _ := isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd
  rw [lexMaxTerminalValue_def, lexMaxValue_castSucc]
  simp only [terminalRewardMDP_stageCost, terminalRewardMDP_kernel, zero_add]; rfl

theorem measurable_lexMaxTerminalValue {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (k : Fin (N + 1)) : Measurable (lexMaxTerminalValue M g hg_meas hg_bdd k) := by
  have _ := isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd
  exact measurable_lexMaxValue M (terminalRewardMDP M g hg_meas) k

theorem bounded_lexMaxTerminalValue {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    ∃ C : ℝ, ∀ k x, |lexMaxTerminalValue M g hg_meas hg_bdd k x| ≤ C := by
  have _ := isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd
  exact bounded_lexMaxValue M (terminalRewardMDP M g hg_meas)

/-- Deterministic Markov policy maximizing expected terminal reward $g(X_N)$ among all
`bellmanValue M`-greedy deterministic Markov policies. -/
noncomputable def lexMaxTerminalPolicy {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    DetMarkovPolicy X U N :=
  @lexMaxPolicy X U _ _ _ _ _ _ _ N M (terminalRewardMDP M g hg_meas) _
    (isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.lexMaxTerminalPolicy`. -/
lemma lexMaxTerminalPolicy_def {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    lexMaxTerminalPolicy M g hg_meas hg_bdd =
      @lexMaxPolicy X U _ _ _ _ _ _ _ N M (terminalRewardMDP M g hg_meas) _
        (isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd) := by rfl

theorem lexMaxTerminalPolicy_isGreedy {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    IsBellmanGreedyPolicy M (bellmanValue M) (lexMaxTerminalPolicy M g hg_meas hg_bdd) := by
  have _ := isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd
  rw [lexMaxTerminalPolicy_def]
  exact lexMaxPolicy_isGreedy M (terminalRewardMDP M g hg_meas)

theorem expectedTrajTerminal_lexMaxTerminalPolicy {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (x₀ : X) :
    expectedTrajTerminal M.kernel g (lexMaxTerminalPolicy M g hg_meas hg_bdd) x₀ =
      lexMaxTerminalValue M g hg_meas hg_bdd 0 x₀ := by
  have h_reg := isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd
  rw [← expectedTrajCost_terminalRewardMDP M g hg_meas,
    ← policyEval_zero_eq_expectedTrajCost (terminalRewardMDP M g hg_meas)
      h_reg.stageCost_continuous h_reg.stageCost_bounded h_reg.terminalCost_bounded]
  exact policyEval_lexMaxPolicy M (terminalRewardMDP M g hg_meas) 0 x₀

theorem expectedTrajTerminal_le_of_isGreedy {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) {π : DetMarkovPolicy X U N}
    (hπ : IsBellmanGreedyPolicy M (bellmanValue M) π) (x₀ : X) :
    expectedTrajTerminal M.kernel g π x₀ ≤ lexMaxTerminalValue M g hg_meas hg_bdd 0 x₀ := by
  have h_reg := isRegularMDP_terminalRewardMDP M g hg_meas hg_bdd
  rw [← expectedTrajCost_terminalRewardMDP M g hg_meas,
    ← policyEval_zero_eq_expectedTrajCost (terminalRewardMDP M g hg_meas)
      h_reg.stageCost_continuous h_reg.stageCost_bounded h_reg.terminalCost_bounded]
  exact policyEval_le_lexMaxValue_of_isGreedy M (terminalRewardMDP M g hg_meas) hπ 0 x₀

end PolishLexTerminal

end LexicographicDP

section ParametricRegularity

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U] [TopologicalSpace U]

@[simp] theorem parametricBellmanValue_last {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (cStage : Fin N → X → U → ℝ)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
    (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    (lam : ℝ) (x : X) :
    parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
      cTerm hcTerm_meas hcTerm_bdd lam (Fin.last N) x = M.terminalCost x + lam * cTerm x := by
  have _ := isRegularMDP_parametricMDP M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd lam
  rw [← bellmanValue_parametricMDP_eq M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd lam, bellmanValue_last]; rfl

theorem parametricBellmanValue_castSucc {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (cStage : Fin N → X → U → ℝ)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
    (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    (lam : ℝ) (k : Fin N) (x : X) :
    parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
      cTerm hcTerm_meas hcTerm_bdd lam k.castSucc x =
      sInf (Set.range fun u : U ↦ M.stageCost k x u + lam * cStage k x u +
        ∫ y, parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
          cTerm hcTerm_meas hcTerm_bdd lam k.succ y ∂(M.kernel (x, u))) := by
  have _ := isRegularMDP_parametricMDP M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd lam
  rw [← bellmanValue_parametricMDP_eq M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd lam, bellmanValue_castSucc]; rfl

lemma bellmanValue_congr_costs :
    ∀ {N : ℕ} (M₁ M₂ : KernelMDP X U N) [IsRegularMDP M₁] [IsRegularMDP M₂],
      M₁.kernel = M₂.kernel → M₁.stageCost = M₂.stageCost → M₁.terminalCost = M₂.terminalCost →
      ∀ (k : Fin (N + 1)) (x : X), bellmanValue M₁ k x = bellmanValue M₂ k x
  | 0, _, _, _, _, _, _, h_term, _, x => congr_fun h_term x
  | N + 1, M₁, M₂, _, _, h_ker, h_stage, h_term, k, x => by
      have h_ih := bellmanValue_congr_costs M₁.tail M₂.tail h_ker
        (congr_arg (fun f (j : Fin N) ↦ f j.succ) h_stage) h_term
      cases k using Fin.cases with
      | zero =>
          have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
          rw [h0, bellmanValue_castSucc, bellmanValue_castSucc]
          congr 2; ext u; simp only [bellmanQ_def, h_ker, h_stage]; congr 2; ext y; exact h_ih 0 y
      | succ j => exact h_ih j x

lemma parametricBellmanValue_congr {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (cS₁ cS₂ : Fin N → X → U → ℝ) (hcS : ∀ j y u, cS₁ j y u = cS₂ j y u)
    (h1 : ∀ k u, Measurable fun x ↦ cS₁ k x u) (h3 : ∀ k x, Continuous (cS₁ k x))
    (h4 : ∀ k, ∃ C : ℝ, ∀ x u, |cS₁ k x u| ≤ C)
    (cT₁ cT₂ : X → ℝ) (hcT : ∀ y, cT₁ y = cT₂ y)
    (h2 : Measurable cT₁) (h5 : ∃ C : ℝ, ∀ x, |cT₁ x| ≤ C)
    (h1' : ∀ k u, Measurable fun x ↦ cS₂ k x u) (h3' : ∀ k x, Continuous (cS₂ k x))
    (h4' : ∀ k, ∃ C : ℝ, ∀ x u, |cS₂ k x u| ≤ C)
    (h2' : Measurable cT₂) (h5' : ∃ C : ℝ, ∀ x, |cT₂ x| ≤ C)
    (lam : ℝ) (k : Fin (N + 1)) (x : X) :
    parametricBellmanValue M cS₁ h1 h3 h4 cT₁ h2 h5 lam k x =
      parametricBellmanValue M cS₂ h1' h3' h4' cT₂ h2' h5' lam k x := by
  have _ := isRegularMDP_parametricMDP M cS₁ h1 h3 h4 cT₁ h2 h5 lam
  have _ := isRegularMDP_parametricMDP M cS₂ h1' h3' h4' cT₂ h2' h5' lam
  exact bellmanValue_congr_costs (parametricMDP M cS₁ h1 cT₁ h2 lam)
    (parametricMDP M cS₂ h1' cT₂ h2' lam) rfl
    (funext fun j ↦ funext fun y ↦ funext fun u ↦ by
      rw [parametricMDP_stageCost, parametricMDP_stageCost, hcS j y u])
    (funext fun y ↦ by rw [parametricMDP_terminalCost, parametricMDP_terminalCost, hcT y]) k x

section PolishParametric

variable [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]

lemma bellmanValue_add_const_terminal :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] (a : ℝ)
      (h_term : Measurable fun x ↦ a + M.terminalCost x)
      (h_bdd : ∃ C : ℝ, ∀ x, |a + M.terminalCost x| ≤ C) (k : Fin (N + 1)) (x : X),
      @bellmanValue X U _ _ _ N
        (M.withCosts M.stageCost (fun x ↦ a + M.terminalCost x) M.measurable_stageCost h_term)
        (IsRegularMDP.withCosts M M.stageCost (fun x ↦ a + M.terminalCost x)
          M.measurable_stageCost h_term ‹IsRegularMDP M›.stageCost_continuous
          ‹IsRegularMDP M›.stageCost_bounded h_bdd) k x = a + bellmanValue M k x
  | 0, _, _, _, _, _, _, _ => rfl
  | N + 1, M, hM, a, h_term, h_bdd, k, x => by
      let M' := M.withCosts M.stageCost (fun x ↦ a + M.terminalCost x) M.measurable_stageCost h_term
      have hM' : IsRegularMDP M' := IsRegularMDP.withCosts M M.stageCost
        (fun x ↦ a + M.terminalCost x) M.measurable_stageCost h_term
        hM.stageCost_continuous hM.stageCost_bounded h_bdd
      have h_ih : ∀ j y, bellmanValue M'.tail j y = a + bellmanValue M.tail j y := fun j y ↦ by
        have _ := IsRegularMDP.withCosts M.tail M.tail.stageCost
          (fun z ↦ a + M.tail.terminalCost z) M.tail.measurable_stageCost h_term
          (fun i z ↦ hM.stageCost_continuous i.succ z) (fun i ↦ hM.stageCost_bounded i.succ) h_bdd
        rw [bellmanValue_congr_costs M'.tail _ rfl rfl rfl]
        exact bellmanValue_add_const_terminal M.tail a h_term h_bdd j y
      cases k using Fin.cases with
      | zero =>
          have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
          rw [h0, bellmanValue_castSucc, bellmanValue_castSucc]
          have hQ_eq : (fun u ↦ @bellmanQ X U _ _ _ (N + 1) M' hM' 0 x u) =
              fun u ↦ bellmanQ M 0 x u + a := by
            ext u
            change M.stageCost 0 x u + ∫ y, bellmanValue M'.tail 0 y ∂(M.kernel (x, u)) =
              M.stageCost 0 x u +
                ∫ y, bellmanValue M (0 : Fin (N + 1)).succ y ∂(M.kernel (x, u)) + a
            have h_tail_eq : ∀ y, bellmanValue M'.tail 0 y =
                a + bellmanValue M (0 : Fin (N + 1)).succ y := fun y ↦ h_ih 0 y
            simp_rw [h_tail_eq]; have ⟨C, hC⟩ := bounded_bellmanValue M
            have h_int := integrable_of_bounded_measurable (M.kernel (x, u))
              (measurable_bellmanValue M (0 : Fin (N + 1)).succ) ⟨C, hC _⟩
            rw [integral_add (integrable_const a) h_int, MeasureTheory.integral_const]
            simp only [smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
            ring
          change sInf (Set.range (fun u ↦ @bellmanQ X U _ _ _ (N + 1) M' hM' 0 x u)) =
            a + sInf (Set.range (bellmanQ M 0 x))
          rw [hQ_eq]
          obtain ⟨u₀, hu₀⟩ := exists_isMinOn_caratheodory (bellmanQ M 0) (continuous_bellmanQ M 0) x
          have h_bdd_Qa : BddBelow (Set.range fun u ↦ bellmanQ M 0 x u + a) :=
            ⟨bellmanQ M 0 x u₀ + a, Set.forall_mem_range.mpr fun v ↦
              add_le_add_left (hu₀ (Set.mem_univ v)) a⟩
          refine le_antisymm ((csInf_le h_bdd_Qa ⟨u₀, rfl⟩).trans ?_) ?_
          · exact (add_comm (bellmanQ M 0 x u₀) a).le.trans (add_le_add_right
              (le_csInf (Set.range_nonempty _)
                (Set.forall_mem_range.mpr fun v ↦ hu₀ (Set.mem_univ v))) a)
          · rw [add_comm]
            refine add_le_of_le_sub_right (le_sub_iff_add_le.mpr (le_csInf
              (Set.range_nonempty fun u ↦ bellmanQ M 0 x u + a)
              (Set.forall_mem_range.mpr fun v ↦ add_le_add_left (csInf_le
                ⟨bellmanQ M 0 x u₀, Set.forall_mem_range.mpr fun w ↦ hu₀ (Set.mem_univ w)⟩
                ⟨v, rfl⟩) a)))
      | succ j => exact h_ih j x

theorem parametricBellmanValue_add_const_terminal {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M] (cStage : Fin N → X → U → ℝ)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C)
    (cTerm : X → ℝ) (a : ℝ) (hcTerm_meas : Measurable cTerm)
    (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    (hcTerm'_meas : Measurable fun x ↦ a + cTerm x)
    (hcTerm'_bdd : ∃ C : ℝ, ∀ x, |a + cTerm x| ≤ C) (lam : ℝ) (k : Fin (N + 1)) (x : X) :
    parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
      (fun x ↦ a + cTerm x) hcTerm'_meas hcTerm'_bdd lam k x =
      lam * a + parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
        cTerm hcTerm_meas hcTerm_bdd lam k x := by
  let M_lam := parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam
  have h_reg := isRegularMDP_parametricMDP M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd lam
  have h_reg' := isRegularMDP_parametricMDP M cStage hcStage_meas hcStage_cont hcStage_bdd
    (fun x ↦ a + cTerm x) hcTerm'_meas hcTerm'_bdd lam
  have h_term_meas : Measurable fun z ↦ lam * a + M_lam.terminalCost z :=
    measurable_const.add M_lam.measurable_terminalCost
  have h_term_bdd : ∃ C : ℝ, ∀ z, |lam * a + M_lam.terminalCost z| ≤ C := by
    have ⟨C, hC⟩ := h_reg.terminalCost_bounded
    exact ⟨|lam * a| + C, fun z ↦ (abs_add_le _ _).trans (add_le_add_right (hC z) _)⟩
  have h_reg_plus := IsRegularMDP.withCosts M_lam M_lam.stageCost
    (fun z ↦ lam * a + M_lam.terminalCost z) M_lam.measurable_stageCost h_term_meas
    h_reg.stageCost_continuous h_reg.stageCost_bounded h_term_bdd
  have h_congr := bellmanValue_congr_costs
    (parametricMDP M cStage hcStage_meas (fun x ↦ a + cTerm x) hcTerm'_meas lam)
    (M_lam.withCosts M_lam.stageCost (fun z ↦ lam * a + M_lam.terminalCost z)
      M_lam.measurable_stageCost h_term_meas)
    rfl (funext fun j ↦ funext fun y ↦ funext fun u ↦ by simp [M_lam])
    (funext fun z ↦ by simp [M_lam]; ring) k x
  rw [← bellmanValue_parametricMDP_eq M cStage hcStage_meas hcStage_cont hcStage_bdd
    (fun x ↦ a + cTerm x) hcTerm'_meas hcTerm'_bdd lam, h_congr]
  exact bellmanValue_add_const_terminal M_lam (lam * a) h_term_meas h_term_bdd k x

theorem concaveOn_parametricBellmanValue :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] (cStage : Fin N → X → U → ℝ)
      (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
      (hcStage_cont : ∀ k x, Continuous (cStage k x))
      (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
      (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
      (k : Fin (N + 1)) (x : X),
      ConcaveOn ℝ Set.univ (fun lam ↦ parametricBellmanValue M cStage hcStage_meas hcStage_cont
        hcStage_bdd cTerm hcTerm_meas hcTerm_bdd lam k x)
  | 0, M, _, _, _, _, _, cTerm, _, _, k, x => by
      obtain rfl : k = Fin.last 0 := Fin.eq_zero k
      refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b _ _ hab ↦ ?_⟩
      simp only [parametricBellmanValue_last, smul_eq_mul]
      linear_combination (M.terminalCost x) * hab
  | N + 1, M, _, cStage, hcS_m, hcS_c, hcS_b, cTerm, hcT_m, hcT_b, k, x => by
      have h_ih := concaveOn_parametricBellmanValue M.tail (fun i ↦ cStage i.succ)
        (fun i ↦ hcS_m i.succ) (fun i ↦ hcS_c i.succ) (fun i ↦ hcS_b i.succ) cTerm hcT_m hcT_b
      cases k using Fin.cases with
      | zero =>
          refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
          let lam := a * lam₁ + b * lam₂
          let V := parametricBellmanValue M.tail (fun i ↦ cStage i.succ)
            (fun i ↦ hcS_m i.succ) (fun i ↦ hcS_c i.succ) (fun i ↦ hcS_b i.succ)
            cTerm hcT_m hcT_b
          have hV_mb : ∀ μ, Measurable (V μ 0) ∧ ∃ C : ℝ, ∀ y, |V μ 0 y| ≤ C := fun μ ↦ by
            have _ := isRegularMDP_parametricMDP M.tail (fun i ↦ cStage i.succ)
              (fun i ↦ hcS_m i.succ) (fun i ↦ hcS_c i.succ) (fun i ↦ hcS_b i.succ)
              cTerm hcT_m hcT_b μ
            have ⟨C, hC⟩ := bounded_bellmanValue (parametricMDP M.tail (fun i ↦ cStage i.succ)
              (fun i ↦ hcS_m i.succ) cTerm hcT_m μ)
            exact ⟨measurable_bellmanValue _ 0, C, hC 0⟩
          have h_V_eq : ∀ μ y, parametricBellmanValue M cStage hcS_m hcS_c hcS_b
              cTerm hcT_m hcT_b μ (0 : Fin (N + 1)).succ y = V μ 0 y := fun μ y ↦ by
            have _ := isRegularMDP_parametricMDP M cStage hcS_m hcS_c hcS_b
              cTerm hcT_m hcT_b μ
            have _ := isRegularMDP_parametricMDP M.tail (fun i ↦ cStage i.succ)
              (fun i ↦ hcS_m i.succ) (fun i ↦ hcS_c i.succ) (fun i ↦ hcS_b i.succ)
              cTerm hcT_m hcT_b μ
            exact bellmanValue_congr_costs _ _ rfl rfl rfl 0 y
          have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
          rw [h0, parametricBellmanValue_castSucc]; simp_rw [h_V_eq]
          refine le_csInf (Set.range_nonempty fun u : U ↦
              M.stageCost 0 x u + lam * cStage 0 x u + ∫ y, V lam 0 y ∂(M.kernel (x, u))) ?_
          rintro _ ⟨u, rfl⟩; let ν := M.kernel (x, u)
          have h_int₁ := integrable_of_bounded_measurable ν (hV_mb lam₁).1 (hV_mb lam₁).2
          have h_int₂ := integrable_of_bounded_measurable ν (hV_mb lam₂).1 (hV_mb lam₂).2
          have h_int := integrable_of_bounded_measurable ν (hV_mb lam).1 (hV_mb lam).2
          have h_int_le : a * ∫ y, V lam₁ 0 y ∂ν + b * ∫ y, V lam₂ 0 y ∂ν ≤ ∫ y, V lam 0 y ∂ν := by
            rw [← integral_const_mul, ← integral_const_mul,
              ← integral_add (h_int₁.const_mul a) (h_int₂.const_mul b)]
            exact integral_mono ((h_int₁.const_mul a).add (h_int₂.const_mul b)) h_int fun y ↦
              (h_ih 0 y).2 (Set.mem_univ lam₁) (Set.mem_univ lam₂) ha hb hab
          have h_le : ∀ μ, parametricBellmanValue M cStage hcS_m hcS_c hcS_b
              cTerm hcT_m hcT_b μ 0 x ≤
              M.stageCost 0 x u + μ * cStage 0 x u + ∫ y, V μ 0 y ∂ν := fun μ ↦ by
            have _ := isRegularMDP_parametricMDP M cStage hcS_m hcS_c hcS_b
              cTerm hcT_m hcT_b μ
            exact bellmanValue_le_bellmanQ _ 0 x u
          have h_stage : a * (M.stageCost 0 x u + lam₁ * cStage 0 x u) +
              b * (M.stageCost 0 x u + lam₂ * cStage 0 x u) =
              M.stageCost 0 x u + lam * cStage 0 x u := by
            linear_combination (M.stageCost 0 x u) * hab
          change a * parametricBellmanValue M cStage hcS_m hcS_c hcS_b
              cTerm hcT_m hcT_b lam₁ 0 x +
            b * parametricBellmanValue M cStage hcS_m hcS_c hcS_b
              cTerm hcT_m hcT_b lam₂ 0 x ≤ _
          calc
            a * parametricBellmanValue M cStage hcS_m hcS_c hcS_b cTerm hcT_m hcT_b lam₁ 0 x +
              b * parametricBellmanValue M cStage hcS_m hcS_c hcS_b cTerm hcT_m hcT_b lam₂ 0 x
              ≤ a * (M.stageCost 0 x u + lam₁ * cStage 0 x u + ∫ y, V lam₁ 0 y ∂ν) +
                  b * (M.stageCost 0 x u + lam₂ * cStage 0 x u + ∫ y, V lam₂ 0 y ∂ν) :=
                  add_le_add (mul_le_mul_of_nonneg_left (h_le lam₁) ha)
                    (mul_le_mul_of_nonneg_left (h_le lam₂) hb)
            _ = (a * (M.stageCost 0 x u + lam₁ * cStage 0 x u) +
                  b * (M.stageCost 0 x u + lam₂ * cStage 0 x u)) +
                  (a * ∫ y, V lam₁ 0 y ∂ν + b * ∫ y, V lam₂ 0 y ∂ν) := by ring
            _ ≤ M.stageCost 0 x u + lam * cStage 0 x u + ∫ y, V lam 0 y ∂ν :=
                  add_le_add (le_of_eq h_stage) h_int_le
      | succ j => exact h_ih j x

omit [MeasurableSpace U] [PolishSpace U] [BorelSpace U] in
private lemma abs_caratheodoryMinVal_sub_le {f g : U → ℝ} (hf : Continuous f) (hg : Continuous g)
    {B : ℝ} (hfg : ∀ u, |f u - g u| ≤ B) : |sInf (Set.range f) - sInf (Set.range g)| ≤ B := by
  obtain ⟨u₂, hu₂⟩ := exists_isMinOn_caratheodory (fun _ : Unit ↦ g) (fun _ ↦ hg) ()
  obtain ⟨u₁, hu₁⟩ := exists_isMinOn_caratheodory (fun _ : Unit ↦ f) (fun _ ↦ hf) ()
  have h₁ : sInf (Set.range f) ≤ sInf (Set.range g) + B :=
    (csInf_le ⟨f u₁, Set.forall_mem_range.mpr fun v ↦ hu₁ (Set.mem_univ v)⟩ ⟨u₂, rfl⟩).trans
      ((by linarith [(abs_le.mp (hfg u₂)).2] : f u₂ ≤ g u₂ + B).trans (add_le_add
        (le_csInf (Set.range_nonempty g) (Set.forall_mem_range.mpr fun v ↦ hu₂ (Set.mem_univ v)))
        le_rfl))
  have h₂ : sInf (Set.range g) ≤ sInf (Set.range f) + B :=
    (csInf_le ⟨g u₂, Set.forall_mem_range.mpr fun v ↦ hu₂ (Set.mem_univ v)⟩ ⟨u₁, rfl⟩).trans
      ((by linarith [(abs_le.mp (hfg u₁)).1] : g u₁ ≤ f u₁ + B).trans (add_le_add
        (le_csInf (Set.range_nonempty f) (Set.forall_mem_range.mpr fun v ↦ hu₁ (Set.mem_univ v)))
        le_rfl))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma abs_parametricBellmanValue_sub_le :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] (cStage : Fin N → X → U → ℝ)
      (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
      (hcStage_cont : ∀ k x, Continuous (cStage k x))
      (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
      (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
      (CStage : Fin N → ℝ) (CTerm : ℝ)
      (_hCStage : ∀ k x u, |cStage k x u| ≤ CStage k) (_hCTerm : ∀ x, |cTerm x| ≤ CTerm)
      (lam₁ lam₂ : ℝ) (k : Fin (N + 1)) (x : X),
      |parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
        cTerm hcTerm_meas hcTerm_bdd lam₁ k x -
       parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
        cTerm hcTerm_meas hcTerm_bdd lam₂ k x| ≤ (CTerm + ∑ j : Fin N, CStage j) * |lam₁ - lam₂|
  | 0, M, _, _, _, _, _, cTerm, _, _, _, CTerm, _hCStage, hCTerm, lam₁, lam₂, k, x => by
      have h0 : k = Fin.last 0 := Fin.eq_zero k
      rw [h0, parametricBellmanValue_last, parametricBellmanValue_last]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rw [show (M.terminalCost x + lam₁ * cTerm x) - (M.terminalCost x + lam₂ * cTerm x) =
        cTerm x * (lam₁ - lam₂) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (hCTerm x) (abs_nonneg _)
  | N + 1, M, _, cStage, hcS_m, hcS_c, hcS_b, cTerm, hcT_m, hcT_b,
      CStage, CTerm, hCStage, hCTerm, lam₁, lam₂, k, x => by
      have h_ih := abs_parametricBellmanValue_sub_le M.tail (fun i ↦ cStage i.succ)
        (fun i ↦ hcS_m i.succ) (fun i ↦ hcS_c i.succ) (fun i ↦ hcS_b i.succ) cTerm hcT_m hcT_b
        (fun i ↦ CStage i.succ) CTerm (fun i ↦ hCStage i.succ) hCTerm lam₁ lam₂
      have hC₀_nonneg : 0 ≤ CStage 0 := (abs_nonneg (cStage 0 x (Classical.arbitrary U))).trans
        (hCStage 0 x (Classical.arbitrary U))
      have h_sum : ∑ j : Fin (N + 1), CStage j = CStage 0 + ∑ j : Fin N, CStage j.succ :=
        Fin.sum_univ_succ CStage
      cases k using Fin.cases with
      | zero =>
          have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
          rw [h0, parametricBellmanValue_castSucc, parametricBellmanValue_castSucc]
          have _ := isRegularMDP_parametricMDP M cStage hcS_m hcS_c hcS_b cTerm hcT_m hcT_b lam₁
          have _ := isRegularMDP_parametricMDP M cStage hcS_m hcS_c hcS_b cTerm hcT_m hcT_b lam₂
          refine abs_caratheodoryMinVal_sub_le
            (continuous_bellmanQ (parametricMDP M cStage hcS_m cTerm hcT_m lam₁) 0 x)
            (continuous_bellmanQ (parametricMDP M cStage hcS_m cTerm hcT_m lam₂) 0 x) fun u ↦ ?_
          let V := parametricBellmanValue M.tail (fun i ↦ cStage i.succ)
            (fun i ↦ hcS_m i.succ) (fun i ↦ hcS_c i.succ) (fun i ↦ hcS_b i.succ)
            cTerm hcT_m hcT_b
          have hV_int : ∀ μ, Integrable (V μ 0) (M.kernel (x, u)) := fun μ ↦ by
            have _ := isRegularMDP_parametricMDP M.tail (fun i ↦ cStage i.succ)
              (fun i ↦ hcS_m i.succ) (fun i ↦ hcS_c i.succ) (fun i ↦ hcS_b i.succ)
              cTerm hcT_m hcT_b μ
            have ⟨B, hB⟩ := bounded_bellmanValue (parametricMDP M.tail (fun i ↦ cStage i.succ)
              (fun i ↦ hcS_m i.succ) cTerm hcT_m μ)
            exact integrable_of_bounded_measurable _ (measurable_bellmanValue _ 0) ⟨B, hB 0⟩
          have h_sub_int : ∫ y, V lam₁ 0 y ∂(M.kernel (x, u)) -
              ∫ y, V lam₂ 0 y ∂(M.kernel (x, u)) =
              ∫ y, (V lam₁ 0 y - V lam₂ 0 y) ∂(M.kernel (x, u)) :=
            (integral_sub (hV_int lam₁) (hV_int lam₂)).symm
          have h_diff :
              (M.stageCost 0 x u + lam₁ * cStage 0 x u + ∫ y, V lam₁ 0 y ∂(M.kernel (x, u))) -
              (M.stageCost 0 x u + lam₂ * cStage 0 x u + ∫ y, V lam₂ 0 y ∂(M.kernel (x, u))) =
              cStage 0 x u * (lam₁ - lam₂) + ∫ y, (V lam₁ 0 y - V lam₂ 0 y) ∂(M.kernel (x, u)) := by
            rw [← h_sub_int]; ring
          change |(M.stageCost 0 x u + lam₁ * cStage 0 x u + ∫ y, V lam₁ 0 y ∂(M.kernel (x, u))) -
            (M.stageCost 0 x u + lam₂ * cStage 0 x u + ∫ y, V lam₂ 0 y ∂(M.kernel (x, u)))| ≤ _
          rw [h_diff]; refine (abs_add_le _ _).trans ?_
          have h_nn : 0 ≤ (CTerm + ∑ j : Fin N, CStage j.succ) * |lam₁ - lam₂| :=
            (abs_nonneg _).trans (h_ih 0 x)
          have h_int_bdd := (abs_integral_le_of_bounded (M.kernel (x, u))
            fun y ↦ h_ih 0 y).trans (max_eq_left h_nn).le
          calc
            |cStage 0 x u * (lam₁ - lam₂)| + |∫ y, _ ∂(M.kernel (x, u))|
              ≤ CStage 0 * |lam₁ - lam₂| +
                  (CTerm + ∑ j : Fin N, CStage j.succ) * |lam₁ - lam₂| := by
                  rw [abs_mul]; exact add_le_add
                    (mul_le_mul_of_nonneg_right (hCStage 0 x u) (abs_nonneg _)) h_int_bdd
            _ = (CTerm + ∑ j : Fin (N + 1), CStage j) * |lam₁ - lam₂| := by rw [h_sum]; ring
      | succ j =>
          refine (h_ih j x).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
          rw [h_sum]; linarith

theorem lipschitzWith_parametricBellmanValue {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M] (cStage : Fin N → X → U → ℝ)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
    (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    (CStage : Fin N → ℝ) (CTerm : ℝ)
    (hCStage : ∀ k x u, |cStage k x u| ≤ CStage k) (hCTerm : ∀ x, |cTerm x| ≤ CTerm)
    (k : Fin (N + 1)) (x : X) :
    LipschitzWith (NNReal.mk (max (CTerm + ∑ j : Fin N, CStage j) 0) (le_max_right _ _))
      (fun lam ↦ parametricBellmanValue M cStage hcStage_meas hcStage_cont hcStage_bdd
        cTerm hcTerm_meas hcTerm_bdd lam k x) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro lam₁ lam₂; simp only [Real.dist_eq, NNReal.coe_mk]
  exact (abs_parametricBellmanValue_sub_le M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd CStage CTerm hCStage hCTerm lam₁ lam₂ k x).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

theorem exists_lipschitzWith_parametricBellmanValue {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M] (cStage : Fin N → X → U → ℝ)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
    (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C) :
    ∃ K : ℝ≥0, ∀ (k : Fin (N + 1)) (x : X),
      LipschitzWith K (fun lam ↦ parametricBellmanValue M cStage hcStage_meas hcStage_cont
        hcStage_bdd cTerm hcTerm_meas hcTerm_bdd lam k x) := by
  classical
  let CStage : Fin N → ℝ := fun k ↦ Classical.choose (hcStage_bdd k)
  have hCStage : ∀ k x u, |cStage k x u| ≤ CStage k :=
    fun k ↦ Classical.choose_spec (hcStage_bdd k)
  let CTerm : ℝ := Classical.choose hcTerm_bdd
  have hCTerm : ∀ x, |cTerm x| ≤ CTerm := Classical.choose_spec hcTerm_bdd
  exact ⟨NNReal.mk (max (CTerm + ∑ j : Fin N, CStage j) 0) (le_max_right _ _),
    fun k x ↦ lipschitzWith_parametricBellmanValue M cStage hcStage_meas hcStage_cont
      hcStage_bdd cTerm hcTerm_meas hcTerm_bdd CStage CTerm hCStage hCTerm k x⟩

/-- Attainment of the maximum of `parametricBellmanValue` over any nonempty compact interval
$[a, b]$. -/
theorem exists_isMaxOn_parametricBellmanValue_Icc {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M] (cStage : Fin N → X → U → ℝ)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
    (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    (k : Fin (N + 1)) (x : X) {a b : ℝ} (hab : a ≤ b) :
    ∃ lamStar ∈ Set.Icc a b,
      IsMaxOn (fun lam ↦ parametricBellmanValue M cStage hcStage_meas hcStage_cont
        hcStage_bdd cTerm hcTerm_meas hcTerm_bdd lam k x) (Set.Icc a b) lamStar := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_parametricBellmanValue M cStage hcStage_meas
    hcStage_cont hcStage_bdd cTerm hcTerm_meas hcTerm_bdd
  exact isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    (hK k x).continuous.continuousOn

omit [CompactSpace U] [Nonempty U] in
private lemma integral_parametric_cost {N : ℕ} (M : KernelMDP X U N) [hM : IsRegularMDP M]
    (cStage : Fin N → X → U → ℝ) (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
    (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C) (lam : ℝ)
    (μ : Measure ((Fin N → X × U) × X)) [IsFiniteMeasure μ] :
    (∫ ω : (Fin N → X × U) × X,
      ((parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam).terminalCost ω.2 +
        ∑ k : Fin N, (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam).stageCost
          k (ω.1 k).1 (ω.1 k).2) ∂μ) =
      (∫ ω : (Fin N → X × U) × X,
        (M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2) ∂μ) +
        lam * ∫ ω : (Fin N → X × U) × X,
          ((M.withCosts cStage cTerm hcStage_meas hcTerm_meas).terminalCost ω.2 +
            ∑ k : Fin N, (M.withCosts cStage cTerm hcStage_meas hcTerm_meas).stageCost
              k (ω.1 k).1 (ω.1 k).2) ∂μ := by
  let Mc := M.withCosts cStage cTerm hcStage_meas hcTerm_meas
  have h_eq : (fun ω : (Fin N → X × U) × X ↦
      (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam).terminalCost ω.2 +
        ∑ k : Fin N, (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam).stageCost
          k (ω.1 k).1 (ω.1 k).2) =
      fun ω : (Fin N → X × U) × X ↦
        (M.terminalCost ω.2 + ∑ k : Fin N, M.stageCost k (ω.1 k).1 (ω.1 k).2) +
          lam * (Mc.terminalCost ω.2 + ∑ k : Fin N, Mc.stageCost k (ω.1 k).1 (ω.1 k).2) := by
    ext ω
    simp only [Mc, KernelMDP.withCosts_terminalCost, KernelMDP.withCosts_stageCost,
      parametricMDP_terminalCost, parametricMDP_stageCost, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  rw [h_eq]
  have hΦ_int := integrable_of_bounded_measurable μ
    (measurable_trajCostIntegrand M hM.stageCost_continuous)
    (bounded_trajCostIntegrand M hM.stageCost_bounded hM.terminalCost_bounded)
  have hΨ_int := integrable_of_bounded_measurable μ
    (measurable_trajCostIntegrand Mc hcStage_cont)
    (bounded_trajCostIntegrand Mc hcStage_bdd hcTerm_bdd)
  rw [integral_add hΦ_int (hΨ_int.const_mul lam), integral_const_mul]

omit [CompactSpace U] [Nonempty U] in
/-- Affine decomposition of expected cumulative trajectory cost for `parametricMDP` under
arbitrary bounded Carathéodory stage perturbations `cStage` and bounded measurable terminal
perturbation `cTerm`. -/
lemma expectedTrajCost_parametric {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (cStage : Fin N → X → U → ℝ) (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
    (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    (lam : ℝ) (π : DetMarkovPolicy X U N) (x₀ : X) :
    expectedTrajCost (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam) π x₀ =
      expectedTrajCost M π x₀ +
        lam * expectedTrajCost (M.withCosts cStage cTerm hcStage_meas hcTerm_meas) π x₀ := by
  simp only [expectedTrajCost_def, parametricMDP_kernel, KernelMDP.withCosts_kernel]
  exact integral_parametric_cost M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd lam _

omit [CompactSpace U] [Nonempty U] in
/-- Affine decomposition of expected mixed trajectory cost for `parametricMDP` under arbitrary
bounded Carathéodory stage perturbations `cStage` and bounded measurable terminal perturbation
`cTerm`. -/
lemma expectedMixedCost_parametric {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (cStage : Fin N → X → U → ℝ) (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
    (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    (lam : ℝ) (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N))
    (x₀ : X) :
    expectedMixedCost (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam) ν x₀ =
      expectedMixedCost M ν x₀ +
        lam * expectedMixedCost (M.withCosts cStage cTerm hcStage_meas hcTerm_meas) ν x₀ := by
  have h_mc : expectedMixedCost
      (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam) ν x₀ =
      ∫ ω : (Fin N → X × U) × X,
        ((parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam).terminalCost ω.2 +
          ∑ k : Fin N, (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam).stageCost
            k (ω.1 k).1 (ω.1 k).2) ∂mixedTrajMeasure M.kernel ν x₀ := rfl
  have h_wc : expectedMixedCost (M.withCosts cStage cTerm hcStage_meas hcTerm_meas) ν x₀ =
      ∫ ω : (Fin N → X × U) × X,
        ((M.withCosts cStage cTerm hcStage_meas hcTerm_meas).terminalCost ω.2 +
          ∑ k : Fin N, (M.withCosts cStage cTerm hcStage_meas hcTerm_meas).stageCost
            k (ω.1 k).1 (ω.1 k).2) ∂mixedTrajMeasure M.kernel ν x₀ := rfl
  rw [h_mc, h_wc, expectedMixedCost_def]
  exact integral_parametric_cost M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd lam _

omit [CompactSpace U] [Nonempty U] in
/-- Affine decomposition of expected causal trajectory cost for `parametricMDP` under arbitrary
bounded Carathéodory stage perturbations `cStage` and bounded measurable terminal perturbation
`cTerm`. -/
lemma expectedCausalCost_parametric {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (cStage : Fin N → X → U → ℝ) (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
    (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    (lam : ℝ) (κ : CausalPolicy X U N) (x₀ : X) :
    expectedCausalCost (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam) κ x₀ =
      expectedCausalCost M κ x₀ +
        lam * expectedCausalCost (M.withCosts cStage cTerm hcStage_meas hcTerm_meas) κ x₀ := by
  simp only [expectedCausalCost_def, parametricMDP_kernel, KernelMDP.withCosts_kernel]
  exact integral_parametric_cost M cStage hcStage_meas hcStage_cont hcStage_bdd
    cTerm hcTerm_meas hcTerm_bdd lam _

/-- Attainment of the global maximum of `parametricBellmanValue` on $[0, \infty)$ under the
Slater strict-feasibility condition
`expectedTrajCost (M.withCosts cStage cTerm hcStage_meas hcTerm_meas) π₀ x₀ < 0`. -/
theorem exists_isMaxOn_parametricBellmanValue_Ici_of_strictlyFeasible {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M] (cStage : Fin N → X → U → ℝ)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ cStage k x u)
    (hcStage_cont : ∀ k x, Continuous (cStage k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |cStage k x u| ≤ C) (cTerm : X → ℝ)
    (hcTerm_meas : Measurable cTerm) (hcTerm_bdd : ∃ C : ℝ, ∀ x, |cTerm x| ≤ C)
    (x₀ : X) (π₀ : DetMarkovPolicy X U N)
    (h_strict : expectedTrajCost (M.withCosts cStage cTerm hcStage_meas hcTerm_meas) π₀ x₀ < 0) :
    ∃ lamStar ∈ Set.Ici 0,
      IsMaxOn (fun lam ↦ parametricBellmanValue M cStage hcStage_meas hcStage_cont
        hcStage_bdd cTerm hcTerm_meas hcTerm_bdd lam 0 x₀) (Set.Ici 0) lamStar := by
  let φ : ℝ → ℝ := fun lam ↦ parametricBellmanValue M cStage hcStage_meas hcStage_cont
    hcStage_bdd cTerm hcTerm_meas hcTerm_bdd lam 0 x₀
  let η : ℝ := -expectedTrajCost (M.withCosts cStage cTerm hcStage_meas hcTerm_meas) π₀ x₀
  have hη : 0 < η := neg_pos.mpr h_strict
  let lamMax : ℝ := max ((expectedTrajCost M π₀ x₀ - φ 0) / η) 0
  obtain ⟨lamStar, h_mem, h_max⟩ := exists_isMaxOn_parametricBellmanValue_Icc M cStage
    hcStage_meas hcStage_cont hcStage_bdd cTerm hcTerm_meas hcTerm_bdd 0 x₀ (le_max_right _ _)
  refine ⟨lamStar, h_mem.1, fun lam hlam ↦ ?_⟩
  by_cases h_le : lam ≤ lamMax
  · exact h_max ⟨hlam, h_le⟩
  · push Not at h_le
    have h_mul_lt : expectedTrajCost M π₀ x₀ - φ 0 < η * lam :=
      (div_lt_iff₀' hη).mp ((le_max_left _ _).trans_lt h_le)
    have _ := isRegularMDP_parametricMDP M cStage hcStage_meas hcStage_cont hcStage_bdd
      cTerm hcTerm_meas hcTerm_bdd lam
    have h_phi_le : φ lam ≤ expectedTrajCost
        (parametricMDP M cStage hcStage_meas cTerm hcTerm_meas lam) π₀ x₀ := by
      dsimp only [φ]
      rw [← bellmanValue_parametricMDP_eq M cStage hcStage_meas hcStage_cont hcStage_bdd
        cTerm hcTerm_meas hcTerm_bdd lam]
      exact bellmanValue_zero_le_expectedTrajCost _ π₀ x₀
    rw [expectedTrajCost_parametric M cStage hcStage_meas hcStage_cont hcStage_bdd
      cTerm hcTerm_meas hcTerm_bdd] at h_phi_le
    have h_phi_lt : φ lam < φ 0 := by
      have h_neg : expectedTrajCost (M.withCosts cStage cTerm hcStage_meas hcTerm_meas) π₀ x₀ =
          -η := by simp [η]
      rw [h_neg] at h_phi_le
      linarith
    exact h_phi_lt.le.trans (h_max ⟨le_rfl, le_max_right _ _⟩)

lemma lexMinValue_congr_and_const_terminal :
    ∀ {N : ℕ} (M₁ M₁' M₂ M₂' : KernelMDP X U N)
      [IsRegularMDP M₁] [IsRegularMDP M₁'] [IsRegularMDP M₂] [IsRegularMDP M₂'] (c₁ : ℝ),
      M₁.kernel = M₁'.kernel → M₁.stageCost = M₁'.stageCost →
      (∀ x, M₁'.terminalCost x = c₁ + M₁.terminalCost x) →
      M₂.kernel = M₂'.kernel → M₂.stageCost = M₂'.stageCost → M₂.terminalCost = M₂'.terminalCost →
      ∀ (k : Fin (N + 1)) (x : X), lexMinValue M₁ M₂ k x = lexMinValue M₁' M₂' k x
  | 0, _, _, M₂, M₂', _, _, _, _, _, _, _, _, _, _, h₂_term, k, x => by
      have h0 : k = Fin.last 0 := Fin.eq_zero k
      rw [h0, lexMinValue_last, lexMinValue_last]; exact congr_fun h₂_term x
  | N + 1, M₁, M₁', M₂, M₂', hM₁, _, _, _, c₁, h₁_ker, h₁_stage, h₁_term,
      h₂_ker, h₂_stage, h₂_term, k, x => by
      have h_ih := lexMinValue_congr_and_const_terminal M₁.tail M₁'.tail M₂.tail M₂'.tail c₁
        h₁_ker (congr_arg (fun f (j : Fin N) ↦ f j.succ) h₁_stage) h₁_term
        h₂_ker (congr_arg (fun f (j : Fin N) ↦ f j.succ) h₂_stage) h₂_term
      cases k using Fin.cases with
      | zero =>
          have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
          rw [h0, lexMinValue_castSucc, lexMinValue_castSucc]
          have h_term_meas : Measurable fun z ↦ c₁ + M₁.terminalCost z :=
            measurable_const.add M₁.measurable_terminalCost
          have h_term_bdd : ∃ C : ℝ, ∀ z, |c₁ + M₁.terminalCost z| ≤ C := by
            have ⟨C, hC⟩ := hM₁.terminalCost_bounded
            exact ⟨|c₁| + C, fun z ↦ (abs_add_le _ _).trans (add_le_add le_rfl (hC z))⟩
          have _ := IsRegularMDP.withCosts M₁ M₁.stageCost
            (fun z ↦ c₁ + M₁.terminalCost z) M₁.measurable_stageCost h_term_meas
            hM₁.stageCost_continuous hM₁.stageCost_bounded h_term_bdd
          have h_bv_eq : ∀ (j : Fin (N + 2)) y, bellmanValue M₁' j y = c₁ + bellmanValue M₁ j y :=
            fun j y ↦ by
              rw [← bellmanValue_congr_costs
                (M₁.withCosts M₁.stageCost (fun z ↦ c₁ + M₁.terminalCost z)
                  M₁.measurable_stageCost h_term_meas)
                M₁' h₁_ker h₁_stage (funext h₁_term).symm j y]
              exact bellmanValue_add_const_terminal M₁ c₁ h_term_meas h_term_bdd j y
          have h_q_eq : ∀ u, bellmanQ M₁' 0 x u = c₁ + bellmanQ M₁ 0 x u := fun u ↦ by
            simp only [bellmanQ_def, h₁_ker, h₁_stage, h_bv_eq]
            have ⟨C, hC⟩ := bounded_bellmanValue M₁
            have h_int := integrable_of_bounded_measurable (M₁.kernel (x, u))
              (measurable_bellmanValue M₁ (0 : Fin (N + 1)).succ) ⟨C, hC _⟩
            rw [← h₁_ker, integral_add (integrable_const c₁) h_int, MeasureTheory.integral_const]
            simp only [smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
            ring
          have h_arg_eq : caratheodoryArgminSet (bellmanQ M₁ 0) x =
              caratheodoryArgminSet (bellmanQ M₁' 0) x := by
            ext u; simp only [mem_caratheodoryArgminSet_iff,
              ← bellmanValue_castSucc_eq_caratheodoryMinVal, ← h0, h_q_eq, h_bv_eq 0 x]
            constructor <;> intro h <;> linarith
          rw [h_arg_eq]; congr 2; ext u; simp only [h₂_ker, h₂_stage]; congr 2; ext y
          exact h_ih 0 y
      | succ j => exact h_ih j x

lemma lexMaxTerminalValue_congr_and_const_terminal {N : ℕ}
    (M₁ M₁' : KernelMDP X U N) [IsRegularMDP M₁] [IsRegularMDP M₁'] (c₁ : ℝ)
    (h₁_ker : M₁.kernel = M₁'.kernel) (h₁_stage : M₁.stageCost = M₁'.stageCost)
    (h₁_term : ∀ x, M₁'.terminalCost x = c₁ + M₁.terminalCost x)
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (k : Fin (N + 1)) (x : X) :
    lexMaxTerminalValue M₁ g hg_meas hg_bdd k x = lexMaxTerminalValue M₁' g hg_meas hg_bdd k x := by
  have _ := isRegularMDP_terminalRewardMDP M₁ g hg_meas hg_bdd
  have _ := isRegularMDP_terminalRewardMDP M₁' g hg_meas hg_bdd
  rw [lexMaxTerminalValue_def, lexMaxTerminalValue_def, lexMaxValue_def, lexMaxValue_def]
  congr 1
  exact lexMinValue_congr_and_const_terminal M₁ M₁'
    (negCosts (terminalRewardMDP M₁ g hg_meas)) (negCosts (terminalRewardMDP M₁' g hg_meas))
    c₁ h₁_ker h₁_stage h₁_term h₁_ker
    (funext fun j ↦ funext fun y ↦ funext fun u ↦ by
      simp [negCosts_stageCost, terminalRewardMDP_stageCost])
    rfl k x

end PolishParametric

end ParametricRegularity

end PaperLib.ProbabilityTheory
