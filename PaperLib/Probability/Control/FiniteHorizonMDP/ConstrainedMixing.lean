/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Control.FiniteHorizonMDP.Parametric

import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sequences

/-!
# Directional Derivatives and Constrained Mixing in Parametric Finite-Horizon MDPs

This module establishes the directional derivatives of `parametricBellmanValue` with respect to
terminal cost perturbations $c_N = -g$ and proves zero-duality-gap optimality of two-policy
randomized mixtures for terminal-constrained finite-horizon controlled MDPs:

1. **Right and left directional derivatives**: backward induction on `parametricBellmanValue`
   for $c_k \equiv 0$, $c_N = -g$ yields
   $$\lim_{\varepsilon \downarrow 0}
     \frac{J_k^{\lambda + \varepsilon}(x) - J_k^\lambda(x)}{\varepsilon}
     = -\widetilde{J}_k^{\,\max,\lambda}(x)$$
   (`ProbabilityTheory.tendsto_parametricBellmanValue_rightDeriv`) together with the corresponding
   left directional derivative (`ProbabilityTheory.tendsto_parametricBellmanValue_leftDeriv`).
2. **Complementary slackness and two-policy mixing**: at any dual multiplier
   $\lambda^\star \ge 0$ maximizing $\lambda \mapsto J_0^\lambda(x_0)$, the lexicographic
   terminal-maximizing policy $\pi^v$ satisfies $\mathbb{E}_{x_0}^{\pi^v}[g(X_N)] \ge \alpha$
   (`ProbabilityTheory.le_expectedTrajTerminal_lexMax_of_isMaxOn`), while for $\lambda^\star > 0$
   the lexicographic primary-cost-minimizing policy $\pi^c$ satisfies
   $\mathbb{E}_{x_0}^{\pi^c}[g(X_N)] \le \alpha$
   (`ProbabilityTheory.expectedTrajTerminal_lexMin_le_of_isMaxOn_of_pos`). Mixing $\pi^v$ and
   $\pi^c$ with calibrated weight $p \in [0, 1]$ attains exact terminal expectation $\alpha$ and
   global cost optimality across all Markov, mixed Markov, and causal policies
   (`ProbabilityTheory.optimal_mixedPolicy_mix_spec`,
   `ProbabilityTheory.exists_optimal_mixedPolicy_of_isMaxOn`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `ProbabilityTheory.tendsto_parametricBellmanValue_rightDeriv`: right directional derivative of
  `parametricBellmanValue` with respect to terminal perturbations $c_N = -g$.
- `ProbabilityTheory.tendsto_parametricBellmanValue_leftDeriv`: left directional derivative of
  `parametricBellmanValue` with respect to terminal perturbations $c_N = -g$.
- `ProbabilityTheory.le_expectedTrajTerminal_lexMax_of_isMaxOn`: primal feasibility of the
  lexicographic terminal-maximizing greedy policy $\pi^v$ at any dual maximizer
  $\lambda^\star \ge 0$.
- `ProbabilityTheory.expectedTrajTerminal_lexMin_le_of_isMaxOn_of_pos`: complementary slackness
  of the lexicographic primary-cost-minimizing greedy policy $\pi^c$ when $\lambda^\star > 0$.
- `ProbabilityTheory.exists_optimal_markovPolicy_of_isMaxOn`: deterministic Markov optimality when
  $\pi^c$ is already feasible.
- `ProbabilityTheory.optimal_mixedPolicy_mix_spec`: calibrated two-policy randomized mixture
  optimality when $\mathbb{E}_{x_0}^{\pi^c}[g(X_N)] < \alpha$.
- `ProbabilityTheory.exists_optimal_mixedPolicy_of_isMaxOn`: global zero-duality-gap optimality of
  mixed Markov policies across Markov, mixed, and causal policies.

## References

- E. Altman, *Constrained Markov Decision Processes* (1999), Chapman & Hall/CRC, Boca Raton, FL.
- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case* (1978),
  Academic Press, New York, ISBN 0-12-093260-1.
- M. L. Puterman, *Markov Decision Processes: Discrete Stochastic Dynamic Programming* (1994),
  Wiley, New York, DOI 10.1002/9780470316887.

## Tags

Markov decision process, constrained MDP, directional derivative, complementary slackness, policy
mixing
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

section DirectionalDerivatives

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

private noncomputable def negTermMDP {N : ℕ} (M : KernelMDP X U N)
    (g : X → ℝ) (hg_meas : Measurable g) (lam : ℝ) : KernelMDP X U N :=
  parametricMDP M 0 (fun _ _ ↦ measurable_const) (fun y ↦ -g y) hg_meas.neg lam

@[simp] private lemma negTermMDP_stageCost {N : ℕ} (M : KernelMDP X U N)
    (g : X → ℝ) (hg_meas : Measurable g) (lam : ℝ) (k : Fin N) (x : X) (u : U) :
    (negTermMDP M g hg_meas lam).stageCost k x u = M.stageCost k x u := by
  change M.stageCost k x u + lam * 0 = M.stageCost k x u; ring

@[simp] private lemma negTermMDP_terminalCost {N : ℕ} (M : KernelMDP X U N)
    (g : X → ℝ) (hg_meas : Measurable g) (lam : ℝ) (x : X) :
    (negTermMDP M g hg_meas lam).terminalCost x = M.terminalCost x + lam * (-g x) := rfl

private lemma isRegularMDP_negTermMDP [TopologicalSpace U] {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (lam : ℝ) : IsRegularMDP (negTermMDP M g hg_meas lam) :=
  isRegularMDP_parametricMDP M 0 (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
    (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun y ↦ -g y) hg_meas.neg
    (have ⟨C, hC⟩ := hg_bdd; ⟨C, fun y ↦ by simpa using hC y⟩) lam

private noncomputable def negTermVal [TopologicalSpace U] {N : ℕ} (M : KernelMDP X U N)
    [IsRegularMDP M] (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (lam : ℝ) (k : Fin (N + 1)) (x : X) : ℝ :=
  @bellmanValue X U _ _ _ N (negTermMDP M g hg_meas lam)
    (isRegularMDP_negTermMDP M g hg_meas hg_bdd lam) k x

private lemma parametricBellmanValue_zero_neg_eq [TopologicalSpace U] {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M] (g : X → ℝ) (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (h1 : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u)
    (h3 : ∀ k x, Continuous ((0 : Fin N → X → U → ℝ) k x))
    (h4 : ∀ k, ∃ C : ℝ, ∀ x u, |(0 : Fin N → X → U → ℝ) k x u| ≤ C)
    (h2 : Measurable fun y ↦ -g y) (h5 : ∃ C : ℝ, ∀ y, |-g y| ≤ C)
    (μ : ℝ) (k : Fin (N + 1)) (x : X) :
    parametricBellmanValue M 0 h1 h3 h4 (fun y ↦ -g y) h2 h5 μ k x =
      negTermVal M g hg_meas hg_bdd μ k x :=
  parametricBellmanValue_congr M 0 0 (fun _ _ _ ↦ rfl) h1 h3 h4
    (fun y ↦ -g y) (fun y ↦ -g y) (fun _ ↦ rfl) h2 h5
    (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
    (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) hg_meas.neg
    (have ⟨C, hC⟩ := hg_bdd; ⟨C, fun y ↦ by simpa using hC y⟩) μ k x

private lemma abs_negTermVal_sub_le [TopologicalSpace U] [PolishSpace U] [CompactSpace U]
    [Nonempty U] [BorelSpace U] {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) {Cg : ℝ} (hCg : ∀ x, |g x| ≤ Cg)
    (μ₁ μ₂ : ℝ) (k : Fin (N + 1)) (x : X) :
    |negTermVal M g hg_meas ⟨Cg, hCg⟩ μ₁ k x - negTermVal M g hg_meas ⟨Cg, hCg⟩ μ₂ k x| ≤
      max Cg 0 * |μ₁ - μ₂| := by
  have hg_neg_bdd : ∃ C : ℝ, ∀ y, |-g y| ≤ C := ⟨Cg, fun y ↦ by simpa using hCg y⟩
  have h_lip := abs_parametricBellmanValue_sub_le M 0 (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
    (fun z ↦ -g z) hg_meas.neg hg_neg_bdd (fun _ ↦ 0) (max Cg 0) (fun _ _ _ ↦ by simp)
    (fun z ↦ (abs_neg (g z)).symm ▸ (hCg z).trans (le_max_left Cg 0)) μ₁ μ₂ k x
  simp only [Finset.sum_const_zero, add_zero] at h_lip
  have h_nv : ∀ ν', parametricBellmanValue M 0 (fun _ _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
      (fun z ↦ -g z) hg_meas.neg hg_neg_bdd ν' k x =
      negTermVal M g hg_meas ⟨Cg, hCg⟩ ν' k x := fun ν' ↦ by
    have _ := isRegularMDP_negTermMDP M g hg_meas ⟨Cg, hCg⟩ ν'
    have _ := isRegularMDP_parametricMDP M 0 (fun _ _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
      (fun z ↦ -g z) hg_meas.neg hg_neg_bdd ν'
    exact bellmanValue_congr_costs _ _ rfl rfl rfl k x
  rwa [h_nv μ₁, h_nv μ₂] at h_lip

variable [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]

private lemma concave_slope_anti {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (lam : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (f (lam + b) - f lam) / b ≤ (f (lam + a) - f lam) / a := by
  rcases eq_or_lt_of_le hab with rfl | h_lt
  · exact le_rfl
  · have h_slope := hf.slope_anti_adjacent (Set.mem_univ lam) (Set.mem_univ (lam + b))
      (lt_add_of_pos_right lam ha) (by linarith : lam + a < lam + b)
    rw [show (lam + b) - (lam + a) = b - a by ring, show (lam + a) - lam = a by ring] at h_slope
    have h_ba : 0 < b - a := sub_pos.mpr h_lt
    have h_mul := mul_le_mul_of_nonneg_left h_slope h_ba.le
    rw [mul_div_cancel₀ _ h_ba.ne'] at h_mul
    have h_add : f (lam + b) - f lam ≤ b * ((f (lam + a) - f lam) / a) := by
      calc
        f (lam + b) - f lam = (f (lam + b) - f (lam + a)) + (f (lam + a) - f lam) := by ring
        _ ≤ (b - a) * ((f (lam + a) - f lam) / a) + (f (lam + a) - f lam) :=
            add_le_add h_mul le_rfl
        _ = (b - a) * ((f (lam + a) - f lam) / a) + a * ((f (lam + a) - f lam) / a) := by
            rw [mul_div_cancel₀ _ ha.ne']
        _ = b * ((f (lam + a) - f lam) / a) := by ring
    exact (div_le_iff₀ (ha.trans h_lt)).mpr (by simpa [mul_comm] using h_add)

private lemma tendsto_nhdsGT_of_antitoneOn_Ioi {dq : ℝ → ℝ}
    (h_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → dq b ≤ dq a)
    (h_bdd : BddAbove (dq '' Set.Ioi 0)) : ∃ L : ℝ, Filter.Tendsto dq (𝓝[>] 0) (𝓝 L) := by
  let L : ℝ := sSup (dq '' Set.Ioi 0)
  refine ⟨L, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨δ, hδ_pos, rfl⟩, hy_lt⟩ := exists_lt_of_lt_csSup
    (⟨dq 1, 1, zero_lt_one, rfl⟩ : (dq '' Set.Ioi 0).Nonempty) (sub_lt_self L hε)
  refine ⟨δ, hδ_pos, fun x hx_pos hx_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_dist
  have h_le_L : dq x ≤ L := le_csSup h_bdd ⟨x, hx_pos, rfl⟩
  have h_ge_dq : dq δ ≤ dq x := h_anti hx_pos hx_dist.le
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma bellmanQ_zero_sub_eq {N : ℕ} (M : KernelMDP X U (N + 1)) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (μ₁ μ₂ : ℝ) (x : X) (u : U) :
    @bellmanQ X U _ _ _ (N + 1) (negTermMDP M g hg_meas μ₁)
      (isRegularMDP_negTermMDP M g hg_meas hg_bdd μ₁) 0 x u -
    @bellmanQ X U _ _ _ (N + 1) (negTermMDP M g hg_meas μ₂)
      (isRegularMDP_negTermMDP M g hg_meas hg_bdd μ₂) 0 x u =
      ∫ y, (negTermVal M g hg_meas hg_bdd μ₁ (0 : Fin (N + 1)).succ y -
        negTermVal M g hg_meas hg_bdd μ₂ (0 : Fin (N + 1)).succ y) ∂(M.kernel (x, u)) := by
  have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd μ₁
  have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd μ₂
  have _ := isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd μ₁
  have _ := isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd μ₂
  have ⟨B₁, hB₁⟩ := bounded_bellmanValue (negTermMDP M.tail g hg_meas μ₁)
  have ⟨B₂, hB₂⟩ := bounded_bellmanValue (negTermMDP M.tail g hg_meas μ₂)
  have h_int₁ := integrable_of_bounded_measurable (M.kernel (x, u))
    (measurable_bellmanValue (negTermMDP M.tail g hg_meas μ₁) 0) ⟨B₁, hB₁ 0⟩
  have h_int₂ := integrable_of_bounded_measurable (M.kernel (x, u))
    (measurable_bellmanValue (negTermMDP M.tail g hg_meas μ₂) 0) ⟨B₂, hB₂ 0⟩
  have h_tail_eq : ∀ (μ : ℝ) (y : X), @bellmanValue X U _ _ _ N (negTermMDP M.tail g hg_meas μ)
      (isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd μ) 0 y =
      negTermVal M g hg_meas hg_bdd μ (0 : Fin (N + 1)).succ y := fun μ y ↦ by
    have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd μ
    have _ := isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd μ
    unfold negTermVal; exact bellmanValue_congr_costs _ _ rfl rfl rfl 0 y
  have h_sub_int : ∫ y, bellmanValue (negTermMDP M.tail g hg_meas μ₁) 0 y ∂(M.kernel (x, u)) -
      ∫ y, bellmanValue (negTermMDP M.tail g hg_meas μ₂) 0 y ∂(M.kernel (x, u)) =
      ∫ y, (negTermVal M g hg_meas hg_bdd μ₁ (0 : Fin (N + 1)).succ y -
        negTermVal M g hg_meas hg_bdd μ₂ (0 : Fin (N + 1)).succ y) ∂(M.kernel (x, u)) := by
    rw [← integral_sub h_int₁ h_int₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← h_tail_eq μ₁ y, ← h_tail_eq μ₂ y]
  change (M.stageCost 0 x u + μ₁ * ((0 : Fin (N + 1) → X → U → ℝ) 0 x u) +
      ∫ y, bellmanValue (negTermMDP M.tail g hg_meas μ₁) 0 y ∂(M.kernel (x, u))) -
      (M.stageCost 0 x u + μ₂ * ((0 : Fin (N + 1) → X → U → ℝ) 0 x u) +
      ∫ y, bellmanValue (negTermMDP M.tail g hg_meas μ₂) 0 y ∂(M.kernel (x, u))) = _
  have h0 : (0 : Fin (N + 1) → X → U → ℝ) 0 x u = 0 := rfl
  rw [← h_sub_int, h0]; ring

private lemma tendsto_integral_negTermVal_div {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (lam : ℝ) (k : Fin (N + 1)) (μ : Measure X) [IsProbabilityMeasure μ]
    (h_ih : ∀ y, Filter.Tendsto (fun eps : ℝ ↦
      (negTermVal M g hg_meas hg_bdd (lam + eps) k y -
       negTermVal M g hg_meas hg_bdd lam k y) / eps) (𝓝[>] 0)
      (𝓝 (- @lexMaxTerminalValue X U _ _ _ N (negTermMDP M g hg_meas lam)
        (isRegularMDP_negTermMDP M g hg_meas hg_bdd lam) g hg_meas hg_bdd k y))) :
    Filter.Tendsto (fun eps : ℝ ↦
      ∫ y, (negTermVal M g hg_meas hg_bdd (lam + eps) k y -
       negTermVal M g hg_meas hg_bdd lam k y) / eps ∂μ) (𝓝[>] 0)
      (𝓝 (- ∫ y, @lexMaxTerminalValue X U _ _ _ N (negTermMDP M g hg_meas lam)
        (isRegularMDP_negTermMDP M g hg_meas hg_bdd lam) g hg_meas hg_bdd k y ∂μ)) := by
  have ⟨Cg, hCg⟩ := hg_bdd; have _ := isRegularMDP_negTermMDP M g hg_meas ⟨Cg, hCg⟩ lam
  rw [← integral_neg]
  refine tendsto_integral_filter_of_norm_le_const ?_ ?_ (Filter.Eventually.of_forall h_ih)
  · refine Filter.Eventually.of_forall fun eps ↦ ?_
    have _ := isRegularMDP_negTermMDP M g hg_meas ⟨Cg, hCg⟩ (lam + eps)
    exact (((measurable_bellmanValue _ k).sub (measurable_bellmanValue _ k)).div_const
      eps).aestronglyMeasurable
  · refine ⟨max Cg 0, eventually_nhdsWithin_of_forall fun eps (heps : 0 < eps) ↦
      Filter.Eventually.of_forall fun y ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos heps]
    have h_lip := abs_negTermVal_sub_le M g hg_meas hCg (lam + eps) lam k y
    rw [add_sub_cancel_left, abs_of_pos heps] at h_lip
    exact (div_le_iff₀ heps).mpr (by simpa [mul_comm] using h_lip)

private lemma lexMaxTerminalValue_negTermMDP_succ {N : ℕ} (M : KernelMDP X U (N + 1))
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (lam : ℝ) [IsRegularMDP (negTermMDP M g hg_meas lam)]
    [IsRegularMDP (negTermMDP M.tail g hg_meas lam)] (k : Fin (N + 1)) (x : X) :
    lexMaxTerminalValue (negTermMDP M g hg_meas lam) g hg_meas hg_bdd k.succ x =
      lexMaxTerminalValue (negTermMDP M.tail g hg_meas lam) g hg_meas hg_bdd k x := by
  rw [lexMaxTerminalValue_succ]
  exact lexMaxTerminalValue_congr_and_const_terminal (negTermMDP M g hg_meas lam).tail
    (negTermMDP M.tail g hg_meas lam) 0 rfl
    (funext fun j ↦ funext fun z ↦ funext fun u ↦ by
      rw [KernelMDP.tail_stageCost, negTermMDP_stageCost, negTermMDP_stageCost,
        KernelMDP.tail_stageCost])
    (fun z ↦ by
      rw [KernelMDP.tail_terminalCost, negTermMDP_terminalCost, negTermMDP_terminalCost,
        KernelMDP.tail_terminalCost]; ring)
    g hg_meas hg_bdd k x

private lemma rightDeriv_upper {N : ℕ} (M : KernelMDP X U (N + 1)) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (lam : ℝ) (x : X) {L : ℝ}
    (hL : Filter.Tendsto (fun eps : ℝ ↦
      (negTermVal M g hg_meas hg_bdd (lam + eps) 0 x -
       negTermVal M g hg_meas hg_bdd lam 0 x) / eps) (𝓝[>] 0) (𝓝 L))
    (h_ih : ∀ y, Filter.Tendsto (fun eps : ℝ ↦
      (negTermVal M.tail g hg_meas hg_bdd (lam + eps) 0 y -
       negTermVal M.tail g hg_meas hg_bdd lam 0 y) / eps) (𝓝[>] 0)
      (𝓝 (- @lexMaxTerminalValue X U _ _ _ N (negTermMDP M.tail g hg_meas lam)
        (isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd lam) g hg_meas hg_bdd 0 y))) :
    L ≤ - @lexMaxTerminalValue X U _ _ _ (N + 1) (negTermMDP M g hg_meas lam)
      (isRegularMDP_negTermMDP M g hg_meas hg_bdd lam) g hg_meas hg_bdd 0 x := by
  let M_lam := negTermMDP M g hg_meas lam
  have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd lam
  have _ := isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd lam
  let π_v := lexMaxTerminalPolicy M_lam g hg_meas hg_bdd; let u_v := π_v.act 0 x
  have h_greedy := lexMaxTerminalPolicy_isGreedy M_lam g hg_meas hg_bdd
  have h_min_eq : bellmanQ M_lam 0 x u_v = negTermVal M g hg_meas hg_bdd lam 0 x := by
    have hg0 := (isBellmanGreedyPolicy_iff M_lam (bellmanValue M_lam) π_v).mp h_greedy 0 x
    change bellmanQ M_lam 0 x u_v = sInf (Set.range (bellmanQ M_lam 0 x)) at hg0
    rw [← bellmanValue_castSucc M_lam 0 x] at hg0; exact hg0
  have h_dq_le : ∀ eps : ℝ, 0 < eps →
      (negTermVal M g hg_meas hg_bdd (lam + eps) 0 x -
       negTermVal M g hg_meas hg_bdd lam 0 x) / eps ≤
      ∫ y, (negTermVal M.tail g hg_meas hg_bdd (lam + eps) 0 y -
        negTermVal M.tail g hg_meas hg_bdd lam 0 y) / eps ∂(M.kernel (x, u_v)) := fun eps heps ↦ by
    have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd (lam + eps)
    have h_le_q := bellmanValue_le_bellmanQ (negTermMDP M g hg_meas (lam + eps)) 0 x u_v
    change negTermVal M g hg_meas hg_bdd (lam + eps) 0 x ≤ _ at h_le_q
    have h_sub_eq := bellmanQ_zero_sub_eq M g hg_meas hg_bdd (lam + eps) lam x u_v
    rw [integral_div]; refine div_le_div_of_nonneg_right ?_ heps.le
    change _ ≤ ∫ y, (negTermVal M g hg_meas hg_bdd (lam + eps) (0 : Fin (N + 1)).succ y -
      negTermVal M g hg_meas hg_bdd lam (0 : Fin (N + 1)).succ y) ∂(M.kernel (x, u_v))
    linarith
  have h_int_lim := tendsto_integral_negTermVal_div M.tail g hg_meas hg_bdd
    lam 0 (M.kernel (x, u_v)) h_ih
  have h_R_eq_uv : ∫ y, lexMaxTerminalValue (negTermMDP M.tail g hg_meas lam) g hg_meas hg_bdd 0 y
      ∂(M.kernel (x, u_v)) = lexMaxTerminalValue M_lam g hg_meas hg_bdd 0 x := by
    have h_ev := expectedTrajTerminal_lexMaxTerminalPolicy M_lam g hg_meas hg_bdd x
    have h_ev_tail : ∀ y, expectedTrajTerminal M.kernel g π_v.tail y =
        lexMaxTerminalValue (negTermMDP M.tail g hg_meas lam) g hg_meas hg_bdd 0 y := by
      intro y; have _ := isRegularMDP_terminalRewardMDP M_lam g hg_meas hg_bdd
      have h_pe := policyEval_lexMaxPolicy M_lam
        (terminalRewardMDP M_lam g hg_meas) (0 : Fin (N + 1)).succ y
      have h_pe_tail : policyEval (terminalRewardMDP M_lam g hg_meas) π_v
          (0 : Fin (N + 1)).succ y = expectedTrajTerminal M.kernel g π_v.tail y := by
        change policyEval (terminalRewardMDP M_lam g hg_meas).tail π_v.tail 0 y =
          expectedTrajTerminal M_lam.tail.kernel g π_v.tail y
        rw [terminalRewardMDP_tail,
          policyEval_zero_eq_expectedTrajCost (terminalRewardMDP M_lam.tail g hg_meas)
            (fun j z ↦ by rw [funext (terminalRewardMDP_stageCost M_lam.tail g hg_meas j z)]
                          exact continuous_const)
            (fun j ↦ ⟨0, fun z u ↦ by rw [terminalRewardMDP_stageCost]; simp⟩)
            (by simpa only [terminalRewardMDP_terminalCost] using hg_bdd),
          expectedTrajCost_terminalRewardMDP M_lam.tail g hg_meas π_v.tail y]
      have h_pi : π_v = lexMaxPolicy M_lam (terminalRewardMDP M_lam g hg_meas) :=
        lexMaxTerminalPolicy_def M_lam g hg_meas hg_bdd
      rw [← h_pe_tail, h_pi, h_pe, ← lexMaxTerminalValue_def M_lam g hg_meas hg_bdd,
        lexMaxTerminalValue_negTermMDP_succ M g hg_meas hg_bdd lam 0 y]
    have h_ev' : expectedTrajTerminal M.kernel g π_v x =
        lexMaxTerminalValue M_lam g hg_meas hg_bdd 0 x := h_ev
    rw [← h_ev', expectedTrajTerminal_succ M.kernel hg_meas hg_bdd π_v x]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (h_ev_tail y).symm)
  rw [h_R_eq_uv] at h_int_lim
  exact le_of_tendsto_of_tendsto hL h_int_lim (eventually_nhdsWithin_of_forall h_dq_le)

private lemma rightDeriv_lower {N : ℕ} (M : KernelMDP X U (N + 1)) [hM : IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (lam : ℝ) (x : X) {L : ℝ}
    (hL : Filter.Tendsto (fun eps : ℝ ↦
      (negTermVal M g hg_meas hg_bdd (lam + eps) 0 x -
       negTermVal M g hg_meas hg_bdd lam 0 x) / eps) (𝓝[>] 0) (𝓝 L))
    (h_ih : ∀ y, Filter.Tendsto (fun eps : ℝ ↦
      (negTermVal M.tail g hg_meas hg_bdd (lam + eps) 0 y -
       negTermVal M.tail g hg_meas hg_bdd lam 0 y) / eps) (𝓝[>] 0)
      (𝓝 (- @lexMaxTerminalValue X U _ _ _ N (negTermMDP M.tail g hg_meas lam)
        (isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd lam) g hg_meas hg_bdd 0 y))) :
    - @lexMaxTerminalValue X U _ _ _ (N + 1) (negTermMDP M g hg_meas lam)
      (isRegularMDP_negTermMDP M g hg_meas hg_bdd lam) g hg_meas hg_bdd 0 x ≤ L := by
  have ⟨Cg, hCg⟩ := hg_bdd; let M_lam := negTermMDP M g hg_meas lam
  have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd lam
  have _ := isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd lam
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n, 0 < eps n := fun n ↦ by positivity
  have heps_tendsto : Filter.Tendsto eps Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h_min_exists : ∀ n : ℕ, ∃ u_n : U, IsMinOn (@bellmanQ X U _ _ _ (N + 1)
      (negTermMDP M g hg_meas (lam + eps n)) (isRegularMDP_negTermMDP M g hg_meas hg_bdd
        (lam + eps n)) 0 x) Set.univ u_n := fun n ↦ by
    have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd (lam + eps n)
    exact exists_isMinOn_caratheodory _ (continuous_bellmanQ _ 0) x
  choose u hu using h_min_exists
  obtain ⟨uStar, φ, φ_mono, hu_lim⟩ := CompactSpace.tendsto_subseq u
  have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
  have hu_val : ∀ n, negTermVal M g hg_meas hg_bdd (lam + eps n) 0 x =
      @bellmanQ X U _ _ _ (N + 1) (negTermMDP M g hg_meas (lam + eps n))
        (isRegularMDP_negTermMDP M g hg_meas hg_bdd (lam + eps n)) 0 x (u n) := fun n ↦ by
    have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd (lam + eps n)
    refine le_antisymm (bellmanValue_le_bellmanQ _ 0 x (u n)) ?_
    unfold negTermVal; rw [h0, bellmanValue_castSucc]
    exact le_csInf (Set.range_nonempty _) (Set.forall_mem_range.mpr fun v ↦ hu n (Set.mem_univ v))
  let K_lip : ℝ := max (max Cg 0 + ∑ _j : Fin (N + 1), (0 : ℝ)) 0
  have hK_nonneg : 0 ≤ K_lip := le_max_right _ _
  have h_lip_fn : ∀ k' x', LipschitzWith (NNReal.mk K_lip hK_nonneg)
      (fun μ' ↦ negTermVal M g hg_meas hg_bdd μ' k' x') := fun k' x' ↦
    lipschitzWith_parametricBellmanValue M 0 (fun _ _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
      (fun y ↦ -g y) hg_meas.neg ⟨Cg, fun y ↦ by simpa using hCg y⟩
      (fun _ ↦ 0) (max Cg 0) (fun _ _ _ ↦ by simp)
      (fun z ↦ (abs_neg (g z)).symm ▸ (hCg z).trans (le_max_left Cg 0)) k' x'
  have huStar_arg : uStar ∈ caratheodoryArgminSet (bellmanQ M_lam 0) x := by
    rw [mem_caratheodoryArgminSet_iff, ← bellmanValue_castSucc_eq_caratheodoryMinVal, ← h0]
    have h_w_lim : Filter.Tendsto (fun n ↦ negTermVal M g hg_meas hg_bdd (lam + eps (φ n)) 0 x +
        K_lip * eps (φ n)) Filter.atTop (𝓝 (negTermVal M g hg_meas hg_bdd lam 0 x)) := by
      simpa only [Function.comp_def, add_zero, mul_zero] using
        ((h_lip_fn 0 x).continuous.continuousAt.tendsto.comp ((tendsto_const_nhds (x := lam)).add
          (heps_tendsto.comp φ_mono.tendsto_atTop))).add
          ((tendsto_const_nhds (x := K_lip)).mul (heps_tendsto.comp φ_mono.tendsto_atTop))
    refine le_of_tendsto_of_tendsto
      ((continuous_bellmanQ (M := M_lam) 0 x).continuousAt.tendsto.comp hu_lim) h_w_lim
      (Filter.Eventually.of_forall fun n ↦ ?_)
    change bellmanQ M_lam 0 x (u (φ n)) ≤
      negTermVal M g hg_meas hg_bdd (lam + eps (φ n)) 0 x + K_lip * eps (φ n)
    rw [hu_val (φ n)]
    have h_sub_eq := bellmanQ_zero_sub_eq M g hg_meas hg_bdd lam (lam + eps (φ n)) x (u (φ n))
    have h_bdd_diff : ∀ y, |negTermVal M g hg_meas hg_bdd lam (0 : Fin (N + 1)).succ y -
        negTermVal M g hg_meas hg_bdd (lam + eps (φ n)) (0 : Fin (N + 1)).succ y| ≤
        K_lip * eps (φ n) := fun y ↦ by
      have h_dist := (h_lip_fn (0 : Fin (N + 1)).succ y).dist_le_mul lam (lam + eps (φ n))
      rwa [Real.dist_eq, Real.dist_eq, show lam - (lam + eps (φ n)) = -eps (φ n) by ring, abs_neg,
        abs_of_pos (heps_pos (φ n))] at h_dist
    have h_int_le := (le_abs_self _).trans
      ((abs_integral_le_of_bounded (M.kernel (x, u (φ n))) h_bdd_diff).trans
        (max_eq_left (mul_nonneg hK_nonneg (heps_pos (φ n)).le)).le)
    rw [← h_sub_eq] at h_int_le; linarith
  have h_delta_le : ∀ δ : ℝ, 0 < δ →
      ∫ y, (negTermVal M.tail g hg_meas hg_bdd (lam + δ) 0 y -
        negTermVal M.tail g hg_meas hg_bdd lam 0 y) / δ ∂(M.kernel (x, uStar)) ≤ L := by
    intro δ hδ
    have h_ge_dq : ∀ n : ℕ,
        ∫ y, (negTermVal M.tail g hg_meas hg_bdd (lam + eps (φ n)) 0 y -
          negTermVal M.tail g hg_meas hg_bdd lam 0 y) / eps (φ n) ∂(M.kernel (x, u (φ n))) ≤
          (negTermVal M g hg_meas hg_bdd (lam + eps (φ n)) 0 x -
           negTermVal M g hg_meas hg_bdd lam 0 x) / eps (φ n) := fun n ↦ by
      have h_le_q : negTermVal M g hg_meas hg_bdd lam 0 x ≤ bellmanQ M_lam 0 x (u (φ n)) :=
        bellmanValue_le_bellmanQ M_lam 0 x (u (φ n))
      have h_sub_eq := bellmanQ_zero_sub_eq M g hg_meas hg_bdd (lam + eps (φ n)) lam x (u (φ n))
      have h_uv := hu_val (φ n)
      rw [integral_div]; refine div_le_div_of_nonneg_right ?_ (heps_pos (φ n)).le
      change ∫ y, (negTermVal M g hg_meas hg_bdd (lam + eps (φ n)) (0 : Fin (N + 1)).succ y -
        negTermVal M g hg_meas hg_bdd lam (0 : Fin (N + 1)).succ y)
        ∂(M.kernel (x, u (φ n))) ≤ _; linarith
    have h_ev_le : ∀ᶠ n in Filter.atTop,
        ∫ y, (negTermVal M.tail g hg_meas hg_bdd (lam + δ) 0 y -
          negTermVal M.tail g hg_meas hg_bdd lam 0 y) / δ ∂(M.kernel (x, u (φ n))) ≤
          (negTermVal M g hg_meas hg_bdd (lam + eps (φ n)) 0 x -
           negTermVal M g hg_meas hg_bdd lam 0 x) / eps (φ n) := by
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (heps_tendsto.comp φ_mono.tendsto_atTop) δ hδ
      refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
      have h_eps_lt : eps (φ n) < δ := by
        have hd := hN₀ n hn; rw [Real.dist_eq, sub_zero] at hd
        dsimp only [Function.comp_def] at hd; rwa [abs_of_pos (heps_pos (φ n))] at hd
      have _ := isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd (lam + δ)
      have _ := isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd (lam + eps (φ n))
      have ⟨B₁, hB₁⟩ := bounded_bellmanValue (negTermMDP M.tail g hg_meas (lam + δ))
      have ⟨B₂, hB₂⟩ := bounded_bellmanValue (negTermMDP M.tail g hg_meas lam)
      have ⟨B₃, hB₃⟩ := bounded_bellmanValue (negTermMDP M.tail g hg_meas (lam + eps (φ n)))
      exact (integral_mono
        (((integrable_of_bounded_measurable _
            (measurable_bellmanValue (negTermMDP M.tail g hg_meas (lam + δ)) 0) ⟨B₁, hB₁ 0⟩).sub
          (integrable_of_bounded_measurable _
            (measurable_bellmanValue (negTermMDP M.tail g hg_meas lam) 0)
            ⟨B₂, hB₂ 0⟩)).div_const δ)
        (((integrable_of_bounded_measurable _
            (measurable_bellmanValue (negTermMDP M.tail g hg_meas (lam + eps (φ n))) 0)
            ⟨B₃, hB₃ 0⟩).sub
          (integrable_of_bounded_measurable _
            (measurable_bellmanValue (negTermMDP M.tail g hg_meas lam) 0)
            ⟨B₂, hB₂ 0⟩)).div_const (eps (φ n)))
        fun y ↦ concave_slope_anti (concaveOn_parametricBellmanValue M.tail 0
          (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
          (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun z ↦ -g z) hg_meas.neg
          ⟨Cg, fun z ↦ by simpa using hCg z⟩ 0 y)
          lam (heps_pos (φ n)) h_eps_lt.le).trans (h_ge_dq n)
    have h_cont_int : Continuous fun v : U ↦
        ∫ y, (negTermVal M.tail g hg_meas hg_bdd (lam + δ) 0 y -
          negTermVal M.tail g hg_meas hg_bdd lam 0 y) / δ ∂(M.kernel (x, v)) := by
      have _ := isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd (lam + δ)
      have ⟨B₁, hB₁⟩ := bounded_bellmanValue (negTermMDP M.tail g hg_meas (lam + δ))
      have ⟨B₂, hB₂⟩ := bounded_bellmanValue (negTermMDP M.tail g hg_meas lam)
      have h_eq_nv : ∀ (μ' : ℝ) (y : X), negTermVal M.tail g hg_meas hg_bdd μ' 0 y =
          @bellmanValue X U _ _ _ N (negTermMDP M.tail g hg_meas μ')
            (isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd μ') 0 y := fun μ' y ↦ by
        have _ := isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd μ'
        unfold negTermVal; exact bellmanValue_congr_costs _ _ rfl rfl rfl 0 y
      simp_rw [h_eq_nv]
      have h_bdd_int : ∃ C : ℝ, ∀ y : X,
          |(bellmanValue (negTermMDP M.tail g hg_meas (lam + δ)) 0 y -
            bellmanValue (negTermMDP M.tail g hg_meas lam) 0 y) / δ| ≤ C :=
        ⟨(B₁ + B₂) / δ, fun y ↦ by
          rw [abs_div, abs_of_pos hδ]
          exact div_le_div_of_nonneg_right
            ((abs_sub _ _).trans (add_le_add (hB₁ 0 y) (hB₂ 0 y))) hδ.le⟩
      exact continuous_integral_of_setwise_continuous (fun v : U ↦ M.kernel (x, v))
        (hM.kernel_setwise_continuous x)
        (((measurable_bellmanValue (negTermMDP M.tail g hg_meas (lam + δ)) 0).sub
          (measurable_bellmanValue (negTermMDP M.tail g hg_meas lam) 0)).div_const δ) h_bdd_int
    exact le_of_tendsto_of_tendsto (h_cont_int.continuousAt.tendsto.comp hu_lim)
      ((hL.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ heps_tendsto
        (Filter.Eventually.of_forall heps_pos))).comp φ_mono.tendsto_atTop) h_ev_le
  have h_neg_int_le := le_of_tendsto (tendsto_integral_negTermVal_div M.tail g hg_meas hg_bdd
    lam 0 (M.kernel (x, uStar)) h_ih) (eventually_nhdsWithin_of_forall h_delta_le)
  have h_le_R : ∫ y, lexMaxTerminalValue (negTermMDP M.tail g hg_meas lam)
      g hg_meas hg_bdd 0 y ∂(M.kernel (x, uStar)) ≤
      lexMaxTerminalValue M_lam g hg_meas hg_bdd 0 x := by
    have h_cast := lexMaxTerminalValue_castSucc M_lam g hg_meas hg_bdd 0 x
    have h_eq_succ : ∀ y, lexMaxTerminalValue M_lam g hg_meas hg_bdd (0 : Fin (N + 1)).succ y =
        lexMaxTerminalValue (negTermMDP M.tail g hg_meas lam) g hg_meas hg_bdd 0 y :=
      lexMaxTerminalValue_negTermMDP_succ M g hg_meas hg_bdd lam 0
    rw [← h0] at h_cast; rw [h_cast]; simp_rw [h_eq_succ]
    have ⟨C_lmt, hC_lmt⟩ := bounded_lexMaxTerminalValue
      (negTermMDP M.tail g hg_meas lam) g hg_meas hg_bdd
    refine le_csSup ⟨max C_lmt 0, ?_⟩ ⟨uStar, huStar_arg, rfl⟩
    rintro _ ⟨v, _, rfl⟩
    exact (le_abs_self _).trans (abs_integral_le_of_bounded _ fun y ↦ hC_lmt 0 y)
  linarith

private lemma tendsto_negTermVal_rightDeriv :
    ∀ {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M]
      (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
      (lam : ℝ) (k : Fin (N + 1)) (x : X),
      Filter.Tendsto (fun eps : ℝ ↦
        (negTermVal M g hg_meas hg_bdd (lam + eps) k x -
         negTermVal M g hg_meas hg_bdd lam k x) / eps)
        (𝓝[>] 0)
        (𝓝 (- @lexMaxTerminalValue X U _ _ _ N (negTermMDP M g hg_meas lam)
          (isRegularMDP_negTermMDP M g hg_meas hg_bdd lam) g hg_meas hg_bdd k x))
  | 0, M, _, g, hg_meas, hg_bdd, lam, k, x => by
      have h0 : k = Fin.last 0 := Fin.eq_zero k; rw [h0]
      have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd lam; rw [lexMaxTerminalValue_last]
      refine tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun eps (heps : 0 < eps) ↦ ?_)
      have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd (lam + eps)
      change -g x = (bellmanValue (negTermMDP M g hg_meas (lam + eps)) (Fin.last 0) x -
        bellmanValue (negTermMDP M g hg_meas lam) (Fin.last 0) x) / eps
      rw [bellmanValue_last, bellmanValue_last, negTermMDP_terminalCost, negTermMDP_terminalCost]
      field_simp [heps.ne']; ring
  | N + 1, M, _, g, hg_meas, hg_bdd, lam, k, x => by
      cases k using Fin.cases with
      | succ j =>
          have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd lam
          have _ := isRegularMDP_negTermMDP M.tail g hg_meas hg_bdd lam
          rw [lexMaxTerminalValue_negTermMDP_succ M g hg_meas hg_bdd lam j x]
          exact tendsto_negTermVal_rightDeriv M.tail g hg_meas hg_bdd lam j x
      | zero =>
          have ⟨Cg, hCg⟩ := hg_bdd
          have _ := isRegularMDP_negTermMDP M g hg_meas ⟨Cg, hCg⟩ lam
          have _ := isRegularMDP_negTermMDP M.tail g hg_meas ⟨Cg, hCg⟩ lam
          let dq : ℝ → ℝ := fun eps ↦ (negTermVal M g hg_meas ⟨Cg, hCg⟩ (lam + eps) 0 x -
            negTermVal M g hg_meas ⟨Cg, hCg⟩ lam 0 x) / eps
          let R : ℝ := lexMaxTerminalValue (negTermMDP M g hg_meas lam) g hg_meas ⟨Cg, hCg⟩ 0 x
          change Filter.Tendsto dq (𝓝[>] 0) (𝓝 (-R))
          -- Step 1: concavity and Lipschitz bound imply existence of the right-hand limit `L`.
          have h_conc : ConcaveOn ℝ Set.univ (fun μ' ↦ negTermVal M g hg_meas ⟨Cg, hCg⟩ μ' 0 x) :=
            concaveOn_parametricBellmanValue M 0 (fun _ _ ↦ measurable_const)
              (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
              (fun y ↦ -g y) hg_meas.neg ⟨Cg, fun y ↦ by simpa using hCg y⟩ 0 x
          have h_bdd_dq : BddAbove (dq '' Set.Ioi 0) := by
            refine ⟨max Cg 0, fun _ ⟨eps, (heps : 0 < eps), h_eq_dq⟩ ↦ ?_⟩; subst h_eq_dq
            have h_lip := abs_negTermVal_sub_le M g hg_meas hCg (lam + eps) lam 0 x
            rw [add_sub_cancel_left, abs_of_pos heps] at h_lip
            exact (div_le_iff₀ heps).mpr (by simpa [mul_comm] using (abs_le.mp h_lip).2)
          obtain ⟨L, hL⟩ := tendsto_nhdsGT_of_antitoneOn_Ioi
            (fun a b ha hab ↦ concave_slope_anti h_conc lam ha hab) h_bdd_dq
          -- Step 2: match `L` with `-R` via the induction hypothesis on `M.tail`.
          have h_ih : ∀ y, Filter.Tendsto (fun eps : ℝ ↦
              (negTermVal M.tail g hg_meas ⟨Cg, hCg⟩ (lam + eps) 0 y -
               negTermVal M.tail g hg_meas ⟨Cg, hCg⟩ lam 0 y) / eps) (𝓝[>] 0)
              (𝓝 (- lexMaxTerminalValue (negTermMDP M.tail g hg_meas lam)
                g hg_meas ⟨Cg, hCg⟩ 0 y)) :=
            fun y ↦ tendsto_negTermVal_rightDeriv M.tail g hg_meas ⟨Cg, hCg⟩ lam 0 y
          have h_eq : L = -R := le_antisymm
            (rightDeriv_upper M g hg_meas ⟨Cg, hCg⟩ lam x hL h_ih)
            (rightDeriv_lower M g hg_meas ⟨Cg, hCg⟩ lam x hL h_ih)
          rwa [← h_eq]

/-- Right directional derivative of `parametricBellmanValue` with respect to terminal perturbations
$c_N = -g$. -/
theorem tendsto_parametricBellmanValue_rightDeriv {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (lam : ℝ) (k : Fin (N + 1)) (x : X) :
    Filter.Tendsto (fun eps : ℝ ↦
      (parametricBellmanValue M 0 (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
        (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun y ↦ -g y) hg_meas.neg
        (by have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩)
        (lam + eps) k x -
       parametricBellmanValue M 0 (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
        (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun y ↦ -g y) hg_meas.neg
        (by have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩)
        lam k x) / eps)
      (𝓝[>] 0)
      (𝓝 (- @lexMaxTerminalValue X U _ _ _ N
        (parametricMDP M 0 (fun _ _ ↦ measurable_const) (fun y ↦ -g y) hg_meas.neg lam)
        (isRegularMDP_parametricMDP M 0 (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
          (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun y ↦ -g y) hg_meas.neg
          (by have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩) lam)
        g hg_meas hg_bdd k x)) := by
  have hg_neg_bdd : ∃ C : ℝ, ∀ y, |-g y| ≤ C := by
    have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩
  have _ := isRegularMDP_parametricMDP M 0 (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
    (fun y ↦ -g y) hg_meas.neg hg_neg_bdd lam
  have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd lam
  have h_lmt := lexMaxTerminalValue_congr_and_const_terminal
    (parametricMDP M 0 (fun _ _ ↦ measurable_const) (fun y ↦ -g y) hg_meas.neg lam)
    (negTermMDP M g hg_meas lam) 0 rfl
    (funext fun j ↦ funext fun y ↦ funext fun u ↦ by
      change M.stageCost j y u + lam * 0 = M.stageCost j y u + lam * 0; rfl)
    (fun y ↦ by
      change M.terminalCost y + lam * (-g y) = 0 + (M.terminalCost y + lam * (-g y)); ring)
    g hg_meas hg_bdd k x
  rw [h_lmt]
  have h_pv : ∀ μ, parametricBellmanValue M 0 (fun _ _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
      (fun y ↦ -g y) hg_meas.neg hg_neg_bdd μ k x =
      negTermVal M g hg_meas hg_bdd μ k x := fun μ ↦
    parametricBellmanValue_zero_neg_eq M g hg_meas hg_bdd _ _ _ _ _ μ k x
  simp_rw [h_pv]
  exact tendsto_negTermVal_rightDeriv M g hg_meas hg_bdd lam k x

/-- Left directional derivative of `parametricBellmanValue` with respect to terminal perturbations
$c_N = -g$. -/
theorem tendsto_parametricBellmanValue_leftDeriv {N : ℕ}
    (M : KernelMDP X U N) [IsRegularMDP M]
    (g : X → ℝ) (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (lam : ℝ) (k : Fin (N + 1)) (x : X) :
    Filter.Tendsto (fun eps : ℝ ↦
      (parametricBellmanValue M 0 (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
        (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun y ↦ -g y) hg_meas.neg
        (by have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩)
        (lam + eps) k x -
       parametricBellmanValue M 0 (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
        (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun y ↦ -g y) hg_meas.neg
        (by have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩)
        lam k x) / eps)
      (𝓝[<] 0)
      (𝓝 (@lexMaxTerminalValue X U _ _ _ N
        (parametricMDP M 0 (fun _ _ ↦ measurable_const) (fun y ↦ -g y) hg_meas.neg lam)
        (isRegularMDP_parametricMDP M 0 (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
          (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun y ↦ -g y) hg_meas.neg
          (by have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩) lam)
        (fun y ↦ -g y) hg_meas.neg
        (by have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩) k x)) := by
  have hg_neg_bdd : ∃ C : ℝ, ∀ y, |-g y| ≤ C := by
    have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩
  have h_right := (tendsto_negTermVal_rightDeriv M (fun y ↦ -g y) hg_meas.neg
    hg_neg_bdd (-lam) k x).neg
  have h_neg_tendsto : Filter.Tendsto (fun eps : ℝ ↦ -eps) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).trans
        (by rw [neg_zero]))
      (eventually_nhdsWithin_of_forall fun eps (heps : eps < 0) ↦ neg_pos.mpr heps)
  have h_comp := h_right.comp h_neg_tendsto
  have _ := isRegularMDP_parametricMDP M 0 (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
    (fun y ↦ -g y) hg_meas.neg hg_neg_bdd lam
  have _ := isRegularMDP_negTermMDP M (fun y ↦ -g y) hg_meas.neg hg_neg_bdd (-lam)
  have h_lmt := lexMaxTerminalValue_congr_and_const_terminal
    (parametricMDP M 0 (fun _ _ ↦ measurable_const) (fun y ↦ -g y) hg_meas.neg lam)
    (negTermMDP M (fun y ↦ -g y) hg_meas.neg (-lam)) 0 rfl
    (funext fun j ↦ funext fun y ↦ funext fun u ↦ by
      change M.stageCost j y u + lam * 0 = M.stageCost j y u + (-lam) * 0; ring)
    (fun y ↦ by
      change M.terminalCost y + (-lam) * (- -g y) = 0 + (M.terminalCost y + lam * (-g y)); ring)
    (fun y ↦ -g y) hg_meas.neg hg_neg_bdd k x
  rw [h_lmt, ← neg_neg (lexMaxTerminalValue (negTermMDP M (fun y ↦ -g y) hg_meas.neg (-lam))
    (fun y ↦ -g y) hg_meas.neg hg_neg_bdd k x)]
  have h_pv : ∀ μ, parametricBellmanValue M 0 (fun _ _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
      (fun y ↦ -g y) hg_meas.neg hg_neg_bdd μ k x =
      negTermVal M g hg_meas hg_bdd μ k x := fun μ ↦
    parametricBellmanValue_zero_neg_eq M g hg_meas hg_bdd _ _ _ _ _ μ k x
  simp_rw [h_pv]
  refine h_comp.congr fun eps ↦ ?_; dsimp only [Function.comp_def]
  have h_bv : ∀ μ', negTermVal M (fun y ↦ -g y) hg_meas.neg hg_neg_bdd μ' k x =
      negTermVal M g hg_meas hg_bdd (-μ') k x := fun μ' ↦ by
    have _ := isRegularMDP_negTermMDP M (fun y ↦ -g y) hg_meas.neg hg_neg_bdd μ'
    have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd (-μ')
    exact bellmanValue_congr_costs
      (negTermMDP M (fun y ↦ -g y) hg_meas.neg μ')
      (negTermMDP M g hg_meas (-μ')) rfl
      (funext fun j ↦ funext fun y ↦ funext fun u ↦ by
        change M.stageCost j y u + μ' * 0 = M.stageCost j y u + (-μ') * 0; ring)
      (funext fun y ↦ by
        change M.terminalCost y + μ' * (- -g y) = M.terminalCost y + (-μ') * (-g y); ring) k x
  change -((negTermVal M (fun y ↦ -g y) hg_meas.neg hg_neg_bdd (-lam + -eps) k x -
    negTermVal M (fun y ↦ -g y) hg_meas.neg hg_neg_bdd (-lam) k x) / (-eps)) =
    (negTermVal M g hg_meas hg_bdd (lam + eps) k x - negTermVal M g hg_meas hg_bdd lam k x) / eps
  rw [h_bv (-lam + -eps), h_bv (-lam), show -(-lam + -eps) = lam + eps by ring, neg_neg]; ring

section MixingVars

variable {N : ℕ} (M : KernelMDP X U N) [IsRegularMDP M] (α : ℝ) (g : X → ℝ)

private lemma paramBellmanValue_sub_eq (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hcS_m : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u)
    (hcS_c : ∀ k x, Continuous ((0 : Fin N → X → U → ℝ) k x))
    (hcS_b : ∀ k, ∃ C : ℝ, ∀ x u, |(0 : Fin N → X → U → ℝ) k x u| ≤ C)
    (hcT_m : Measurable fun x ↦ α - g x)
    (hcT_b : ∃ C : ℝ, ∀ x, |α - g x| ≤ C) (μ : ℝ) (k : Fin (N + 1)) (x : X) :
    parametricBellmanValue M 0 hcS_m hcS_c hcS_b (fun x ↦ α - g x) hcT_m hcT_b μ k x =
      μ * α + negTermVal M g hg_meas hg_bdd μ k x := by
  have hg_neg_bdd : ∃ C : ℝ, ∀ y, |-g y| ≤ C := by
    have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩
  have h_add_m : Measurable fun y ↦ α + -g y := measurable_const.add hg_meas.neg
  have h_add_b : ∃ C : ℝ, ∀ y, |α + -g y| ≤ C := by
    have ⟨C, hC⟩ := hg_neg_bdd
    exact ⟨|α| + C, fun y ↦ (abs_add_le _ _).trans (add_le_add le_rfl (hC y))⟩
  have h_congr : parametricBellmanValue M 0 hcS_m hcS_c hcS_b (fun x ↦ α - g x) hcT_m hcT_b μ k x =
      parametricBellmanValue M 0 (fun _ _ ↦ measurable_const) (fun _ _ ↦ continuous_const)
        (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun y ↦ α + -g y) h_add_m h_add_b μ k x :=
    parametricBellmanValue_congr M _ _ (fun _ _ _ ↦ rfl) _ _ _ _ _
      (fun y ↦ sub_eq_add_neg α (g y)) _ _ _ _ _ _ _ μ k x
  rw [h_congr]
  change _ = μ * α + parametricBellmanValue M 0 (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
    (fun y ↦ -g y) hg_meas.neg hg_neg_bdd μ k x
  exact parametricBellmanValue_add_const_terminal M 0 (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
    (fun y ↦ -g y) α hg_meas.neg hg_neg_bdd h_add_m h_add_b μ k x

omit [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U] [BorelSpace U]
  [IsRegularMDP M] in
private lemma expectedCost_withCosts_zero_sub
    (hcStage_meas : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u)
    (hcTerm_meas : Measurable fun x ↦ α - g x)
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (μ : Measure ((Fin N → X × U) × X)) [IsProbabilityMeasure μ] :
    (∫ ω : (Fin N → X × U) × X,
      ((M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas).terminalCost ω.2 +
        ∑ k : Fin N, (M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas).stageCost
          k (ω.1 k).1 (ω.1 k).2) ∂μ) = α - ∫ ω : (Fin N → X × U) × X, g ω.2 ∂μ := by
  have ⟨C, hC⟩ := hg_bdd
  have hg_int : Integrable (fun ω : (Fin N → X × U) × X ↦ g ω.2) μ :=
    integrable_of_bounded_measurable μ (hg_meas.comp measurable_snd) ⟨C, fun ω ↦ hC ω.2⟩
  have h_eq : (fun ω : (Fin N → X × U) × X ↦
      (M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas).terminalCost ω.2 +
        ∑ k : Fin N, (M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas).stageCost
          k (ω.1 k).1 (ω.1 k).2) = fun ω : (Fin N → X × U) × X ↦ α - g ω.2 := by
    ext ω
    simp only [KernelMDP.withCosts_terminalCost, KernelMDP.withCosts_stageCost]
    change (α - g ω.2) + ∑ _k : Fin N, (0 : ℝ) = α - g ω.2
    simp
  rw [h_eq, integral_sub (integrable_const α) hg_int, integral_const, probReal_univ, one_smul]

omit [CompactSpace U] [Nonempty U] in
private lemma expectedTrajCost_parametric_sub
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u)
    (hcTerm_meas : Measurable fun x ↦ α - g x)
    (lam : ℝ) (π : DetMarkovPolicy X U N) (x₀ : X) :
    expectedTrajCost (parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lam) π x₀ =
      expectedTrajCost M π x₀ + lam * (α - expectedTrajTerminal M.kernel g π x₀) := by
  have ⟨C, hC⟩ := hg_bdd
  have hcTerm_bdd : ∃ C' : ℝ, ∀ x, |α - g x| ≤ C' :=
    ⟨|α| + C, fun x ↦ (abs_sub α (g x)).trans (add_le_add le_rfl (hC x))⟩
  rw [expectedTrajCost_parametric M 0 hcStage_meas (fun _ _ ↦ continuous_const)
    (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lam π x₀]
  have h_wc : expectedTrajCost
      (M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas) π x₀ =
      ∫ ω : (Fin N → X × U) × X,
        ((M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas).terminalCost ω.2 +
          ∑ k : Fin N, (M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas).stageCost
            k (ω.1 k).1 (ω.1 k).2) ∂trajKernel M.kernel π x₀ := rfl
  rw [h_wc, expectedTrajTerminal_def,
    expectedCost_withCosts_zero_sub M α g hcStage_meas hcTerm_meas hg_meas ⟨C, hC⟩ _]

omit [CompactSpace U] [Nonempty U] in
private lemma expectedMixedCost_parametric_sub
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u)
    (hcTerm_meas : Measurable fun x ↦ α - g x) (lam : ℝ)
    (ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N)) (x₀ : X) :
    expectedMixedCost (parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lam) ν x₀ =
      expectedMixedCost M ν x₀ + lam * (α - expectedMixedTerminal M.kernel g ν x₀) := by
  have ⟨C, hC⟩ := hg_bdd
  have hcTerm_bdd : ∃ C' : ℝ, ∀ x, |α - g x| ≤ C' :=
    ⟨|α| + C, fun x ↦ (abs_sub α (g x)).trans (add_le_add le_rfl (hC x))⟩
  rw [expectedMixedCost_parametric M 0 hcStage_meas (fun _ _ ↦ continuous_const)
    (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lam ν x₀]
  have h_wc : expectedMixedCost
      (M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas) ν x₀ =
      ∫ ω : (Fin N → X × U) × X,
        ((M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas).terminalCost ω.2 +
          ∑ k : Fin N, (M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas).stageCost
            k (ω.1 k).1 (ω.1 k).2) ∂mixedTrajMeasure M.kernel ν x₀ := rfl
  rw [h_wc, expectedMixedTerminal_def,
    expectedCost_withCosts_zero_sub M α g hcStage_meas hcTerm_meas hg_meas ⟨C, hC⟩ _]

omit [CompactSpace U] [Nonempty U] in
private lemma expectedCausalCost_parametric_sub
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u)
    (hcTerm_meas : Measurable fun x ↦ α - g x)
    (lam : ℝ) (κ : CausalPolicy X U N) (x₀ : X) :
    expectedCausalCost (parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lam) κ x₀ =
      expectedCausalCost M κ x₀ + lam * (α - expectedCausalTerminal M.kernel g κ x₀) := by
  have ⟨C, hC⟩ := hg_bdd
  have hcTerm_bdd : ∃ C' : ℝ, ∀ x, |α - g x| ≤ C' :=
    ⟨|α| + C, fun x ↦ (abs_sub α (g x)).trans (add_le_add le_rfl (hC x))⟩
  rw [expectedCausalCost_parametric M 0 hcStage_meas (fun _ _ ↦ continuous_const)
    (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩) (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lam κ x₀]
  have h_wc : expectedCausalCost
      (M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas) κ x₀ =
      ∫ ω : (Fin N → X × U) × X,
        ((M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas).terminalCost ω.2 +
          ∑ k : Fin N, (M.withCosts 0 (fun x ↦ α - g x) hcStage_meas hcTerm_meas).stageCost
            k (ω.1 k).1 (ω.1 k).2) ∂causalTrajKernel M.kernel κ x₀ := rfl
  rw [h_wc, expectedCausalTerminal_def,
    expectedCost_withCosts_zero_sub M α g hcStage_meas hcTerm_meas hg_meas ⟨C, hC⟩ _]

/-- Primal feasibility of the lexicographic terminal-maximizing greedy policy $\pi^v$: at any dual
maximizer $\lambda^\star \ge 0$ of $\lambda \mapsto J_0^\lambda(x_0)$ for terminal perturbation
$\alpha - g$, one has $\alpha \le \mathbb{E}_{x_0}^{\pi^v}[g(X_N)]$. -/
theorem le_expectedTrajTerminal_lexMax_of_isMaxOn
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    {hcStage_meas : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u}
    {hcStage_cont : ∀ k x, Continuous ((0 : Fin N → X → U → ℝ) k x)}
    {hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |(0 : Fin N → X → U → ℝ) k x u| ≤ C}
    {hcTerm_meas : Measurable fun x ↦ α - g x}
    {hcTerm_bdd : ∃ C : ℝ, ∀ x, |α - g x| ≤ C}
    (x₀ : X) {lamStar : ℝ} (h_nonneg : lamStar ∈ Set.Ici 0)
    (h_max : IsMaxOn (fun lam ↦ parametricBellmanValue M 0 hcStage_meas hcStage_cont hcStage_bdd
      (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lam 0 x₀) (Set.Ici 0) lamStar) :
    α ≤ expectedTrajTerminal M.kernel g (@lexMaxTerminalPolicy X U _ _ _ _ _ _ _ N
      (parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lamStar)
      (isRegularMDP_parametricMDP M 0 hcStage_meas hcStage_cont hcStage_bdd
        (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar) g hg_meas hg_bdd) x₀ := by
  have _ := isRegularMDP_parametricMDP M 0 hcStage_meas hcStage_cont hcStage_bdd
    (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar
  let M_star := parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lamStar
  have h_ev := expectedTrajTerminal_lexMaxTerminalPolicy M_star g hg_meas hg_bdd x₀
  change expectedTrajTerminal M.kernel g (lexMaxTerminalPolicy M_star g hg_meas hg_bdd) x₀ =
    lexMaxTerminalValue M_star g hg_meas hg_bdd 0 x₀ at h_ev
  rw [h_ev]; have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd lamStar
  have h_lmt_eq : lexMaxTerminalValue M_star g hg_meas hg_bdd 0 x₀ =
      lexMaxTerminalValue (negTermMDP M g hg_meas lamStar) g hg_meas hg_bdd 0 x₀ :=
    lexMaxTerminalValue_congr_and_const_terminal M_star (negTermMDP M g hg_meas lamStar)
      (-(lamStar * α)) rfl
      (funext fun j ↦ funext fun y ↦ funext fun u ↦ by
        rw [negTermMDP_stageCost, parametricMDP_stageCost]
        have h0 : (0 : Fin N → X → U → ℝ) j y u = 0 := rfl
        rw [h0, mul_zero, add_zero])
      (fun y ↦ by rw [negTermMDP_terminalCost, parametricMDP_terminalCost]; ring)
      g hg_meas hg_bdd 0 x₀
  rw [h_lmt_eq]
  have h_right := tendsto_negTermVal_rightDeriv M g hg_meas hg_bdd lamStar 0 x₀
  have h_dq_le : ∀ eps : ℝ, 0 < eps → (negTermVal M g hg_meas hg_bdd (lamStar + eps) 0 x₀ -
      negTermVal M g hg_meas hg_bdd lamStar 0 x₀) / eps ≤ -α := fun eps heps ↦ by
    have h_le_max := h_max (Set.mem_Ici.mpr (add_nonneg h_nonneg heps.le))
    change parametricBellmanValue M 0 hcStage_meas hcStage_cont hcStage_bdd
        (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd (lamStar + eps) 0 x₀ ≤
      parametricBellmanValue M 0 hcStage_meas hcStage_cont hcStage_bdd
        (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar 0 x₀ at h_le_max
    rw [paramBellmanValue_sub_eq M α g hg_meas hg_bdd hcStage_meas hcStage_cont
        hcStage_bdd hcTerm_meas hcTerm_bdd (lamStar + eps) 0 x₀,
      paramBellmanValue_sub_eq M α g hg_meas hg_bdd hcStage_meas hcStage_cont
        hcStage_bdd hcTerm_meas hcTerm_bdd lamStar 0 x₀] at h_le_max
    rw [div_le_iff₀ heps]; linarith
  have h_lim_le : - lexMaxTerminalValue (negTermMDP M g hg_meas lamStar)
      g hg_meas hg_bdd 0 x₀ ≤ -α :=
    le_of_tendsto h_right
      (eventually_nhdsWithin_of_forall fun eps (heps : 0 < eps) ↦ h_dq_le eps heps)
  linarith

/-- Complementary slackness for the lexicographic primary-cost-minimizing greedy policy $\pi^c$: at
any strictly positive dual maximizer $\lambda^\star > 0$ of $\lambda \mapsto J_0^\lambda(x_0)$ for
terminal perturbation $\alpha - g$, one has $\mathbb{E}_{x_0}^{\pi^c}[g(X_N)] \le \alpha$. -/
theorem expectedTrajTerminal_lexMin_le_of_isMaxOn_of_pos
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    {hcStage_meas : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u}
    {hcStage_cont : ∀ k x, Continuous ((0 : Fin N → X → U → ℝ) k x)}
    {hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |(0 : Fin N → X → U → ℝ) k x u| ≤ C}
    {hcTerm_meas : Measurable fun x ↦ α - g x}
    {hcTerm_bdd : ∃ C : ℝ, ∀ x, |α - g x| ≤ C}
    (x₀ : X) {lamStar : ℝ} (h_pos : 0 < lamStar)
    (h_max : IsMaxOn (fun lam ↦ parametricBellmanValue M 0 hcStage_meas hcStage_cont hcStage_bdd
      (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lam 0 x₀) (Set.Ici 0) lamStar) :
    expectedTrajTerminal M.kernel g (@lexMinPolicy X U _ _ _ _ _ _ _ N
      (parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lamStar) M
      (isRegularMDP_parametricMDP M 0 hcStage_meas hcStage_cont hcStage_bdd
        (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar) _) x₀ ≤ α := by
  have _ := isRegularMDP_parametricMDP M 0 hcStage_meas hcStage_cont hcStage_bdd
    (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar
  let M_star := parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lamStar
  have hg_neg_bdd : ∃ C : ℝ, ∀ y, |-g y| ≤ C := by
    have ⟨C, hC⟩ := hg_bdd; exact ⟨C, fun y ↦ by simpa using hC y⟩
  have _ := isRegularMDP_negTermMDP M g hg_meas hg_bdd lamStar
  have h_left := tendsto_parametricBellmanValue_leftDeriv M g hg_meas hg_bdd lamStar 0 x₀
  have h_pv : ∀ μ, parametricBellmanValue M 0 (fun _ _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
      (fun y ↦ -g y) hg_meas.neg hg_neg_bdd μ 0 x₀ =
      negTermVal M g hg_meas hg_bdd μ 0 x₀ := fun μ ↦
    parametricBellmanValue_zero_neg_eq M g hg_meas hg_bdd _ _ _ _ _ μ 0 x₀
  simp_rw [h_pv] at h_left
  have h_dq_ge : ∀ᶠ eps in 𝓝[<] 0, -α ≤ (negTermVal M g hg_meas hg_bdd (lamStar + eps) 0 x₀ -
      negTermVal M g hg_meas hg_bdd lamStar 0 x₀) / eps :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (neg_lt_zero.mpr h_pos)) fun eps ⟨h_gt, h_lt⟩ ↦ by
      have h_mem : 0 ≤ lamStar + eps := by linarith
      have h_le_max := h_max (Set.mem_Ici.mpr h_mem)
      change parametricBellmanValue M 0 hcStage_meas hcStage_cont hcStage_bdd
          (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd (lamStar + eps) 0 x₀ ≤
        parametricBellmanValue M 0 hcStage_meas hcStage_cont hcStage_bdd
          (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar 0 x₀ at h_le_max
      rw [paramBellmanValue_sub_eq M α g hg_meas hg_bdd hcStage_meas hcStage_cont
          hcStage_bdd hcTerm_meas hcTerm_bdd (lamStar + eps) 0 x₀,
        paramBellmanValue_sub_eq M α g hg_meas hg_bdd hcStage_meas hcStage_cont
          hcStage_bdd hcTerm_meas hcTerm_bdd lamStar 0 x₀] at h_le_max
      rw [le_div_iff_of_neg h_lt]; linarith
  have h_neg_alpha_le : -α ≤ lexMaxTerminalValue M_star (fun y ↦ -g y) hg_meas.neg
      hg_neg_bdd 0 x₀ := by
    have _ := isRegularMDP_parametricMDP M 0 (fun _ _ ↦ measurable_const)
      (fun _ _ ↦ continuous_const) (fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩)
      (fun y ↦ -g y) hg_meas.neg hg_neg_bdd lamStar
    have h1 := ge_of_tendsto h_left h_dq_ge
    have h2 := lexMaxTerminalValue_congr_and_const_terminal
      (parametricMDP M 0 (fun _ _ ↦ measurable_const) (fun y ↦ -g y) hg_meas.neg lamStar)
      M_star (lamStar * α) rfl
      (funext fun j ↦ funext fun y ↦ funext fun u ↦ by
        change M.stageCost j y u + lamStar * 0 = M.stageCost j y u + lamStar * 0; rfl)
      (fun y ↦ by
        change M.terminalCost y + lamStar * (α - g y) =
          lamStar * α + (M.terminalCost y + lamStar * (-g y)); ring)
      (fun y ↦ -g y) hg_meas.neg hg_neg_bdd 0 x₀
    linarith
  let π_min_g := lexMaxTerminalPolicy M_star (fun y ↦ -g y) hg_meas.neg hg_neg_bdd
  have h_min_g_greedy := lexMaxTerminalPolicy_isGreedy M_star (fun y ↦ -g y) hg_meas.neg hg_neg_bdd
  have h_ev_min_g : expectedTrajTerminal M.kernel g π_min_g x₀ ≤ α := by
    have h_ev := expectedTrajTerminal_lexMaxTerminalPolicy M_star (fun y ↦ -g y) hg_meas.neg
      hg_neg_bdd x₀
    change expectedTrajTerminal M.kernel (fun y ↦ -g y) π_min_g x₀ = _ at h_ev
    have h_neg_term : expectedTrajTerminal M.kernel (fun y ↦ -g y) π_min_g x₀ =
        - expectedTrajTerminal M.kernel g π_min_g x₀ := by
      rw [expectedTrajTerminal_def, expectedTrajTerminal_def, integral_neg]
    linarith
  let π_c := lexMinPolicy M_star M; have h_c_greedy := lexMinPolicy_isGreedy M_star M
  have h_cost_le : expectedTrajCost M π_c x₀ ≤ expectedTrajCost M π_min_g x₀ := by
    rw [expectedTrajCost_lexMinPolicy M_star M x₀]
    exact lexMinValue_zero_le_expectedTrajCost_of_isGreedy M_star M h_min_g_greedy x₀
  have h_star_c := expectedTrajCost_eq_bellmanValue_of_isGreedyPolicy M_star h_c_greedy x₀
  have h_star_min_g := expectedTrajCost_eq_bellmanValue_of_isGreedyPolicy M_star h_min_g_greedy x₀
  rw [expectedTrajCost_parametric_sub M α g hg_meas hg_bdd hcStage_meas hcTerm_meas]
    at h_star_c h_star_min_g
  have h_mul_le : lamStar * expectedTrajTerminal M.kernel g π_c x₀ ≤
      lamStar * expectedTrajTerminal M.kernel g π_min_g x₀ := by linarith
  exact (le_of_mul_le_mul_left h_mul_le h_pos).trans h_ev_min_g

private lemma causal_optimality_of_complementary_slackness
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hcStage_meas : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u)
    (hcStage_cont : ∀ k x, Continuous ((0 : Fin N → X → U → ℝ) k x))
    (hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |(0 : Fin N → X → U → ℝ) k x u| ≤ C)
    (hcTerm_meas : Measurable fun x ↦ α - g x)
    (hcTerm_bdd : ∃ C : ℝ, ∀ x, |α - g x| ≤ C)
    (x₀ : X) {lamStar : ℝ} (h_nonneg : 0 ≤ lamStar) {C_obj : ℝ}
    (h_cs : C_obj = parametricBellmanValue M 0 hcStage_meas hcStage_cont hcStage_bdd
      (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar 0 x₀) :
    (∀ π : DetMarkovPolicy X U N, α ≤ expectedTrajTerminal M.kernel g π x₀ →
      C_obj ≤ expectedTrajCost M π x₀) ∧
    (∀ ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N),
      α ≤ expectedMixedTerminal M.kernel g ν x₀ → C_obj ≤ expectedMixedCost M ν x₀) ∧
    (∀ κ : CausalPolicy X U N, α ≤ expectedCausalTerminal M.kernel g κ x₀ →
      C_obj ≤ expectedCausalCost M κ x₀) := by
  have _ := isRegularMDP_parametricMDP M 0 hcStage_meas hcStage_cont hcStage_bdd
    (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar
  let M_star := parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lamStar
  rw [← bellmanValue_parametricMDP_eq M 0 hcStage_meas hcStage_cont hcStage_bdd
    (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar] at h_cs
  change C_obj = bellmanValue M_star 0 x₀ at h_cs
  refine ⟨fun π hπ ↦ ?_, fun ν hν ↦ ?_, fun κ hκ ↦ ?_⟩
  · have h_le := bellmanValue_zero_le_expectedTrajCost M_star π x₀
    rw [expectedTrajCost_parametric_sub M α g hg_meas hg_bdd hcStage_meas hcTerm_meas] at h_le
    have h_np := mul_nonpos_of_nonneg_of_nonpos h_nonneg (sub_nonpos.mpr hπ); linarith
  · have h_le := bellmanValue_zero_le_expectedMixedCost M_star ν x₀
    have h_ev := expectedMixedCost_parametric_sub M α g hg_meas hg_bdd hcStage_meas
      hcTerm_meas lamStar ν x₀
    have h_np := mul_nonpos_of_nonneg_of_nonpos h_nonneg (sub_nonpos.mpr hν)
    change bellmanValue M_star 0 x₀ ≤ expectedMixedCost M_star ν x₀ at h_le; linarith
  · have h_le := bellmanValue_zero_le_expectedCausalCost M_star κ x₀
    rw [expectedCausalCost_parametric_sub M α g hg_meas hg_bdd hcStage_meas hcTerm_meas] at h_le
    have h_np := mul_nonpos_of_nonneg_of_nonpos h_nonneg (sub_nonpos.mpr hκ); linarith

/-- Existence of an optimal deterministic Markov policy when the lexicographic
primary-cost-minimizing policy $\pi^c$ is already feasible
($\alpha \le \mathbb{E}_{x_0}^{\pi^c}[g(X_N)]$): $\pi^c$ attains minimum expected cumulative cost
over all feasible deterministic Markov, mixed Markov, and causal policies. -/
theorem exists_optimal_markovPolicy_of_isMaxOn
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    {hcStage_meas : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u}
    {hcStage_cont : ∀ k x, Continuous ((0 : Fin N → X → U → ℝ) k x)}
    {hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |(0 : Fin N → X → U → ℝ) k x u| ≤ C}
    {hcTerm_meas : Measurable fun x ↦ α - g x}
    {hcTerm_bdd : ∃ C : ℝ, ∀ x, |α - g x| ≤ C}
    (x₀ : X) {lamStar : ℝ} (h_nonneg : lamStar ∈ Set.Ici 0)
    (h_max : IsMaxOn (fun lam ↦ parametricBellmanValue M 0 hcStage_meas hcStage_cont hcStage_bdd
      (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lam 0 x₀) (Set.Ici 0) lamStar)
    (h_feas : α ≤ expectedTrajTerminal M.kernel g (@lexMinPolicy X U _ _ _ _ _ _ _ N
      (parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lamStar) M
      (isRegularMDP_parametricMDP M 0 hcStage_meas hcStage_cont hcStage_bdd
        (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar) _) x₀) :
    ∃ π : DetMarkovPolicy X U N, α ≤ expectedTrajTerminal M.kernel g π x₀ ∧
      (∀ π' : DetMarkovPolicy X U N, α ≤ expectedTrajTerminal M.kernel g π' x₀ →
        expectedTrajCost M π x₀ ≤ expectedTrajCost M π' x₀) ∧
      (∀ ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N),
        α ≤ expectedMixedTerminal M.kernel g ν x₀ →
        expectedTrajCost M π x₀ ≤ expectedMixedCost M ν x₀) ∧
      (∀ κ : CausalPolicy X U N, α ≤ expectedCausalTerminal M.kernel g κ x₀ →
        expectedTrajCost M π x₀ ≤ expectedCausalCost M κ x₀) := by
  have _ := isRegularMDP_parametricMDP M 0 hcStage_meas hcStage_cont hcStage_bdd
    (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar
  let M_star := parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lamStar
  let π_c := lexMinPolicy M_star M; have h_greedy := lexMinPolicy_isGreedy M_star M
  have h_cs_zero : lamStar * (α - expectedTrajTerminal M.kernel g π_c x₀) = 0 := by
    rcases eq_or_lt_of_le (Set.mem_Ici.mp h_nonneg) with rfl | h_pos
    · simp
    · have h_le := expectedTrajTerminal_lexMin_le_of_isMaxOn_of_pos M α g hg_meas hg_bdd
        x₀ h_pos h_max
      have h_eq : expectedTrajTerminal M.kernel g π_c x₀ = α := le_antisymm h_le h_feas
      simp [h_eq]
  have h_obj : expectedTrajCost M π_c x₀ = parametricBellmanValue M 0 hcStage_meas hcStage_cont
      hcStage_bdd (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar 0 x₀ := by
    have h_ev := expectedTrajCost_eq_bellmanValue_of_isGreedyPolicy M_star h_greedy x₀
    rw [expectedTrajCost_parametric_sub M α g hg_meas hg_bdd hcStage_meas hcTerm_meas] at h_ev
    rw [← bellmanValue_parametricMDP_eq M 0 hcStage_meas hcStage_cont hcStage_bdd
      (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar]
    change expectedTrajCost M π_c x₀ = bellmanValue M_star 0 x₀; linarith
  exact ⟨π_c, h_feas, causal_optimality_of_complementary_slackness M α g hg_meas hg_bdd
    hcStage_meas hcStage_cont hcStage_bdd hcTerm_meas hcTerm_bdd x₀ h_nonneg h_obj⟩

/-- Explicit two-policy randomized mixture optimality when
$\mathbb{E}_{x_0}^{\pi^c}[g(X_N)] < \alpha$: calibrating
$p = (\alpha - v_c) / (v_v - v_c) \in (0, 1]$ between $\pi^v$ and $\pi^c$ yields a mixed Markov
policy attaining exact terminal expectation $\alpha$ and minimum expected cumulative cost across
all feasible deterministic Markov, mixed Markov, and causal policies. -/
theorem optimal_mixedPolicy_mix_spec
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    {hcStage_meas : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u}
    {hcStage_cont : ∀ k x, Continuous ((0 : Fin N → X → U → ℝ) k x)}
    {hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |(0 : Fin N → X → U → ℝ) k x u| ≤ C}
    {hcTerm_meas : Measurable fun x ↦ α - g x}
    {hcTerm_bdd : ∃ C : ℝ, ∀ x, |α - g x| ≤ C}
    (x₀ : X) {lamStar : ℝ} (h_nonneg : lamStar ∈ Set.Ici 0)
    (h_max : IsMaxOn (fun lam ↦ parametricBellmanValue M 0 hcStage_meas hcStage_cont hcStage_bdd
      (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lam 0 x₀) (Set.Ici 0) lamStar)
    (h_lt : expectedTrajTerminal M.kernel g (@lexMinPolicy X U _ _ _ _ _ _ _ N
      (parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lamStar) M
      (isRegularMDP_parametricMDP M 0 hcStage_meas hcStage_cont hcStage_bdd
        (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar) _) x₀ < α) :
    let _ := isRegularMDP_parametricMDP M 0 hcStage_meas hcStage_cont hcStage_bdd
      (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar
    let M_star := parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lamStar
    let π_v := lexMaxTerminalPolicy M_star g hg_meas hg_bdd
    let π_c := lexMinPolicy M_star M
    let v_v := expectedTrajTerminal M.kernel g π_v x₀
    let v_c := expectedTrajTerminal M.kernel g π_c x₀
    let p := (α - v_c) / (v_v - v_c)
    have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr h_lt.le) (sub_nonneg.mpr
      (h_lt.le.trans (le_expectedTrajTerminal_lexMax_of_isMaxOn M α g hg_meas hg_bdd
        x₀ h_nonneg h_max)))
    have hp1 : p ≤ 1 := div_le_one_of_le₀ (sub_le_sub_right
      (le_expectedTrajTerminal_lexMax_of_isMaxOn M α g hg_meas hg_bdd x₀ h_nonneg h_max) v_c)
      (sub_nonneg.mpr (h_lt.le.trans (le_expectedTrajTerminal_lexMax_of_isMaxOn M α g hg_meas hg_bdd
        x₀ h_nonneg h_max)))
    let π_mix := @MixedPolicy.mix (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N)
      (@MixedPolicy.pure (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N) π_v)
      (@MixedPolicy.pure (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N) π_c) p hp0 hp1
    expectedMixedTerminal M.kernel g π_mix x₀ = α ∧
    (∀ π : DetMarkovPolicy X U N, α ≤ expectedTrajTerminal M.kernel g π x₀ →
      expectedMixedCost M π_mix x₀ ≤ expectedTrajCost M π x₀) ∧
    (∀ ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N),
      α ≤ expectedMixedTerminal M.kernel g ν x₀ →
      expectedMixedCost M π_mix x₀ ≤ expectedMixedCost M ν x₀) ∧
    (∀ κ : CausalPolicy X U N, α ≤ expectedCausalTerminal M.kernel g κ x₀ →
      expectedMixedCost M π_mix x₀ ≤ expectedCausalCost M κ x₀) := by
  intro _ M_star π_v π_c v_v v_c p hp0 hp1 π_mix; have hM := ‹IsRegularMDP M›
  have h_vv := le_expectedTrajTerminal_lexMax_of_isMaxOn M α g hg_meas hg_bdd x₀ h_nonneg h_max
  have h_denom_pos : 0 < v_v - v_c := sub_pos.mpr (h_lt.trans_le h_vv)
  have h_term : expectedMixedTerminal M.kernel g π_mix x₀ = α := by
    rw [expectedMixedTerminal_mix M.kernel hg_meas hg_bdd _ _ p hp0 hp1 x₀,
      expectedMixedTerminal_pure, expectedMixedTerminal_pure]
    change p * v_v + (1 - p) * v_c = α; dsimp only [p]; field_simp [h_denom_pos.ne']; ring
  have h_ev_v := expectedTrajCost_eq_bellmanValue_of_isGreedyPolicy M_star
    (lexMaxTerminalPolicy_isGreedy M_star g hg_meas hg_bdd) x₀
  have h_ev_c := expectedTrajCost_eq_bellmanValue_of_isGreedyPolicy M_star
    (lexMinPolicy_isGreedy M_star M) x₀
  rw [expectedTrajCost_parametric_sub M α g hg_meas hg_bdd hcStage_meas hcTerm_meas]
    at h_ev_v h_ev_c
  have h_obj : expectedMixedCost M π_mix x₀ = parametricBellmanValue M 0 hcStage_meas hcStage_cont
      hcStage_bdd (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar 0 x₀ := by
    rw [expectedMixedCost_mix M hM.stageCost_continuous hM.stageCost_bounded
      hM.terminalCost_bounded _ _ p hp0 hp1 x₀,
      expectedMixedCost_pure, expectedMixedCost_pure,
      ← bellmanValue_parametricMDP_eq M 0 hcStage_meas hcStage_cont hcStage_bdd
        (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar]
    change p * expectedTrajCost M π_v x₀ + (1 - p) * expectedTrajCost M π_c x₀ =
      bellmanValue M_star 0 x₀
    have h_p_eq : p * v_v + (1 - p) * v_c = α := by
      dsimp only [p]; field_simp [h_denom_pos.ne']; ring
    calc
      p * expectedTrajCost M π_v x₀ + (1 - p) * expectedTrajCost M π_c x₀
          = p * (bellmanValue M_star 0 x₀ - lamStar * (α - v_v)) +
              (1 - p) * (bellmanValue M_star 0 x₀ - lamStar * (α - v_c)) := by
              rw [show expectedTrajCost M π_v x₀ = bellmanValue M_star 0 x₀ - lamStar * (α - v_v)
                  from by linarith,
                show expectedTrajCost M π_c x₀ = bellmanValue M_star 0 x₀ - lamStar * (α - v_c)
                  from by linarith]
      _ = bellmanValue M_star 0 x₀ - lamStar * (α - (p * v_v + (1 - p) * v_c)) := by ring
      _ = bellmanValue M_star 0 x₀ := by rw [h_p_eq, sub_self, mul_zero, sub_zero]
  exact ⟨h_term, causal_optimality_of_complementary_slackness M α g hg_meas hg_bdd
    hcStage_meas hcStage_cont hcStage_bdd hcTerm_meas hcTerm_bdd x₀ h_nonneg h_obj⟩

/-- Zero-duality-gap global optimality of mixed Markov policies for terminal-constrained
finite-horizon MDPs: at any dual maximizer $\lambda^\star \ge 0$, there exists a feasible mixed
Markov policy attaining minimum expected cumulative cost across all feasible deterministic Markov,
mixed Markov, and causal policies. -/
theorem exists_optimal_mixedPolicy_of_isMaxOn
    (hg_meas : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    {hcStage_meas : ∀ k u, Measurable fun x ↦ (0 : Fin N → X → U → ℝ) k x u}
    {hcStage_cont : ∀ k x, Continuous ((0 : Fin N → X → U → ℝ) k x)}
    {hcStage_bdd : ∀ k, ∃ C : ℝ, ∀ x u, |(0 : Fin N → X → U → ℝ) k x u| ≤ C}
    {hcTerm_meas : Measurable fun x ↦ α - g x}
    {hcTerm_bdd : ∃ C : ℝ, ∀ x, |α - g x| ≤ C}
    (x₀ : X) {lamStar : ℝ} (h_nonneg : lamStar ∈ Set.Ici 0)
    (h_max : IsMaxOn (fun lam ↦ parametricBellmanValue M 0 hcStage_meas hcStage_cont hcStage_bdd
      (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lam 0 x₀) (Set.Ici 0) lamStar) :
    ∃ π_mix : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N),
      α ≤ expectedMixedTerminal M.kernel g π_mix x₀ ∧
      (∀ π : DetMarkovPolicy X U N, α ≤ expectedTrajTerminal M.kernel g π x₀ →
        expectedMixedCost M π_mix x₀ ≤ expectedTrajCost M π x₀) ∧
      (∀ ν : @MixedPolicy (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N),
        α ≤ expectedMixedTerminal M.kernel g ν x₀ →
        expectedMixedCost M π_mix x₀ ≤ expectedMixedCost M ν x₀) ∧
      (∀ κ : CausalPolicy X U N, α ≤ expectedCausalTerminal M.kernel g κ x₀ →
        expectedMixedCost M π_mix x₀ ≤ expectedCausalCost M κ x₀) := by
  have _ := isRegularMDP_parametricMDP M 0 hcStage_meas hcStage_cont hcStage_bdd
    (fun x ↦ α - g x) hcTerm_meas hcTerm_bdd lamStar
  let M_star := parametricMDP M 0 hcStage_meas (fun x ↦ α - g x) hcTerm_meas lamStar
  let π_c := lexMinPolicy M_star M
  by_cases h_feas : α ≤ expectedTrajTerminal M.kernel g π_c x₀
  · obtain ⟨π, h_f, h1, h2, h3⟩ := exists_optimal_markovPolicy_of_isMaxOn M α g hg_meas hg_bdd
      x₀ h_nonneg h_max h_feas
    refine ⟨@MixedPolicy.pure (DetMarkovPolicy X U N) (trajMeasurableSpace M.kernel N) π,
      ?_, ?_, ?_, ?_⟩
    · simpa only [expectedMixedTerminal_pure] using h_f
    · simpa only [expectedMixedCost_pure] using h1
    · simpa only [expectedMixedCost_pure] using h2
    · simpa only [expectedMixedCost_pure] using h3
  · push Not at h_feas
    obtain ⟨h_term, h1, h2, h3⟩ := optimal_mixedPolicy_mix_spec M α g hg_meas hg_bdd
      x₀ h_nonneg h_max h_feas
    exact ⟨_, h_term.ge, h1, h2, h3⟩

end MixingVars

end DirectionalDerivatives

end ProbabilityTheory
