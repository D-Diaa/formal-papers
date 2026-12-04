/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Disturbance.Basic

/-!
# Disturbance-Action Comparator Envelope and Exponential Truncation Bounds

Convex comparator balls, uniform closed-loop state and control norm bounds, ideal and finite-window
surrogate trajectories/costs, and exponential horizon-truncation guarantees for strongly stable
linear plants under Disturbance-Action Control (DAC), all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **DAC comparator envelope**: exponentially decaying matrix norm ball
   `{ M | ∀ i : Fin h, ‖M i‖ ≤ 2 * κ ^ 4 * (1 - α) ^ (i.1 + 1) }`, proved convex, closed,
   containing zero, and inducing a uniform Euclidean action bound.
2. **Uniform closed-loop trajectory bounds**: under `(κ, α)`-strong stability (`1 ≤ κ`,
   `0 < α ≤ 1`, `‖plant.B‖ ≤ κ`), zero initial state, bounded disturbances `‖w s‖ ≤ W`, exploration
   noise `‖n s‖ ≤ 1`, and comparator policies `M s ∈ dacComparatorSet h dx du κ α`, controls stay
   within `Umax := 2 * κ ^ 4 * W / α + δ` and states stay within
   `Xmax := κ ^ 2 * (κ * Umax + W) / α`.
3. **Ideal and finite-window surrogates**: exponential state-truncation bounds, `G * D`-Lipschitz
   cost-approximation bounds, and `O(G D^2 / T)` horizon selection via `Real.one_sub_le_exp_neg`.

## Main definitions

- `Optimization.dacComparatorSet`: exponentially decaying matrix norm ball of DAC policies.
- `Optimization.idealState`, `Optimization.stationaryIdealState`: ideal surrogate states induced by
  an `(h + 1)`-step policy window and by a stationary DAC policy.
- `Optimization.dacTraj`: zero-initialized closed-loop state trajectory under a stationary DAC
  policy.
- `Optimization.idealCost`, `Optimization.stationaryIdealCost`: ideal surrogate stage costs.
- `Optimization.windowState`, `Optimization.windowCost`: finite-window truncated state and cost.

## Main results

- **Comparator envelope**: `Optimization.mem_dacComparatorSet_iff`,
  `Optimization.convex_dacComparatorSet`, `Optimization.isClosed_dacComparatorSet`,
  `Optimization.zero_mem_dacComparatorSet`, `Optimization.norm_dacControl_le`.
- **Uniform closed-loop bounds**: `Optimization.norm_ldsTraj_le_of_control_bound`,
  `Optimization.norm_ldsTraj_le`.
- **Surrogate bounds & state truncation**: `Optimization.norm_windowState_le`,
  `Optimization.norm_idealState_le`, `Optimization.norm_ldsTraj_sub_windowState_le`,
  `Optimization.norm_dacTraj_sub_stationaryIdealState_le_of_le`,
  `Optimization.norm_dacTraj_sub_stationaryIdealState_le`.
- **Cost truncation & horizon selection**: `Optimization.abs_cost_sub_windowCost_le`,
  `Optimization.abs_cost_sub_windowCost_le_div`, `Optimization.abs_cost_sub_stationaryIdealCost_le`,
  `Optimization.abs_cost_sub_stationaryIdealCost_le_div`, `Optimization.abs_cost_sub_idealCost_le`,
  `Optimization.abs_cost_sub_idealCost_le_div`.

## References

- N. Agarwal, B. Bullins, E. Hazan, S. M. Kakade, and K. Singh, *Online Control with Adversarial
  Disturbances*, Proc. 36th Int. Conf. Mach. Learn. (ICML 2019), PMLR **97**, 111–119,
  `arXiv:1902.08721`.
- A. Cohen, A. Hassidim, T. Koren, N. Lazic, Y. Mansour, and K. Talwar, *Online Linear Quadratic
  Control*, Proc. 35th Int. Conf. Mach. Learn. (ICML 2018), PMLR **80**, 1029–1038,
  `arXiv:1806.07104`.
- M. Simchowitz, K. Singh, and E. Hazan, *Improper Learning for Non-Stochastic Control*, Proc. 33rd
  Conf. Learn. Theory (COLT 2020), PMLR **125**, 3320–3436, `arXiv:2001.09254`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, ISBN 978-0-521-83378-3.
- T. Kailath, *Linear Systems*, Prentice-Hall, 1980.

## Tags

disturbance-action control, linear dynamical system, strong stability, comparator envelope,
horizon truncation
-/

public section

namespace Optimization

open scoped Matrix.Norms.L2Operator

/-! ### Disturbance-Action comparator envelope and action bounds -/

/-- Exponentially decaying matrix norm ball of Disturbance-Action Control policies with history
length `h`, state dimension `dx`, input dimension `du`, and stability parameters `(κ, α)`. -/
@[expose]
def dacComparatorSet (h dx du : ℕ) (κ α : ℝ) :
    Set (Fin h → Matrix (Fin du) (Fin dx) ℝ) :=
  { M | ∀ i : Fin h, ‖M i‖ ≤ 2 * κ ^ 4 * (1 - α) ^ (i.1 + 1) }

/-- Membership characterization of `Optimization.dacComparatorSet`. -/
@[simp]
theorem mem_dacComparatorSet_iff {h dx du : ℕ} {κ α : ℝ}
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ} :
    M ∈ dacComparatorSet h dx du κ α ↔
      ∀ i : Fin h, ‖M i‖ ≤ 2 * κ ^ 4 * (1 - α) ^ (i.1 + 1) :=
  Iff.rfl

/-- Convexity of `Optimization.dacComparatorSet`. -/
theorem convex_dacComparatorSet (h dx du : ℕ) (κ α : ℝ) :
    Convex ℝ (dacComparatorSet h dx du κ α) := by
  intro x hx y hy a b ha hb hab i
  rw [mem_dacComparatorSet_iff] at hx hy
  calc ‖(a • x + b • y) i‖
      = ‖a • x i + b • y i‖ := rfl
    _ ≤ ‖a • x i‖ + ‖b • y i‖ := norm_add_le _ _
    _ = a * ‖x i‖ + b * ‖y i‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (2 * κ ^ 4 * (1 - α) ^ (i.1 + 1)) + b * (2 * κ ^ 4 * (1 - α) ^ (i.1 + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
          (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = (a + b) * (2 * κ ^ 4 * (1 - α) ^ (i.1 + 1)) := by ring
    _ = 2 * κ ^ 4 * (1 - α) ^ (i.1 + 1) := by rw [hab, one_mul]

/-- Topological closedness of `Optimization.dacComparatorSet`. -/
theorem isClosed_dacComparatorSet (h dx du : ℕ) (κ α : ℝ) :
    IsClosed (dacComparatorSet h dx du κ α) := by
  rw [dacComparatorSet, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const

/-- Zero policy membership in `Optimization.dacComparatorSet` for `0 ≤ κ` and `0 ≤ 1 - α`. -/
theorem zero_mem_dacComparatorSet {h dx du : ℕ} {κ α : ℝ}
    (hκ : 0 ≤ κ) (hα : 0 ≤ 1 - α) :
    (0 : Fin h → Matrix (Fin du) (Fin dx) ℝ) ∈ dacComparatorSet h dx du κ α := by
  intro i
  simp only [Pi.zero_apply, norm_zero]
  exact mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hκ 4)) (pow_nonneg hα (i.1 + 1))

private lemma norm_sum_dac_le {h dx du : ℕ} {κ α W : ℝ}
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ} (hM : M ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ : 0 ≤ κ) (hW : 0 ≤ W) (s : ℤ) :
    ‖∑ i : Fin h, matMulVecEuc (M i) (w (s - (i.1 + 1 : ℕ)))‖ ≤ 2 * κ ^ 4 * W / α := by
  have hsub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hsub_le_one : 1 - α ≤ 1 := sub_le_self 1 hα_pos.le
  calc ‖∑ i : Fin h, matMulVecEuc (M i) (w (s - (i.1 + 1 : ℕ)))‖
      ≤ ∑ i : Fin h, ‖matMulVecEuc (M i) (w (s - (i.1 + 1 : ℕ)))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin h, ‖M i‖ * ‖w (s - (i.1 + 1 : ℕ))‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_matMulVecEuc_le _ _
    _ ≤ ∑ i : Fin h, (2 * κ ^ 4 * (1 - α) ^ (i.1 + 1)) * W :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul (hM i) (hw _) (norm_nonneg _)
            (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hκ 4))
              (pow_nonneg hsub_nonneg (i.1 + 1)))
    _ ≤ ∑ i : Fin h, (2 * κ ^ 4 * (1 - α) ^ i.1) * W := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hpow_le : (1 - α) ^ (i.1 + 1) ≤ (1 - α) ^ i.1 := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hsub_nonneg i.1) hsub_le_one
        gcongr
    _ = 2 * κ ^ 4 * W * ∑ k ∈ Finset.range h, (1 - α) ^ k := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (2 * κ ^ 4 * (1 - α) ^ k) * W) h,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ 2 * κ ^ 4 * W * (1 / α) :=
        mul_le_mul_of_nonneg_left (sum_one_sub_pow_le h hα_pos hα_le) (by positivity)
    _ = 2 * κ ^ 4 * W / α := by ring

/-- Uniform Euclidean norm bound `‖dacControl h M w t‖ ≤ 2 * κ ^ 4 * W / α` on
`Optimization.dacComparatorSet`. -/
theorem norm_dacControl_le {h dx du : ℕ} {κ α W : ℝ}
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ} (hM : M ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ : 0 ≤ κ) (hW : 0 ≤ W) (t : ℕ) :
    ‖dacControl h M w t‖ ≤ 2 * κ ^ 4 * W / α := by
  rw [dacControl_def]
  exact norm_sum_dac_le hM hw hα_pos hα_le hκ hW (t : ℤ)

/-! ### Uniform closed-loop trajectory bounds -/

private lemma norm_ldsTraj_range_le {dx du : ℕ} {plant : LinearPlant dx du}
    {κ α Umax W : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ : 0 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {u : ℕ → EuclideanSpace ℝ (Fin du)} (hu : ∀ s : ℕ, ‖u s‖ ≤ Umax)
    {w : ℕ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℕ, ‖w s‖ ≤ W)
    (hU : 0 ≤ Umax) (hW : 0 ≤ W) (m t : ℕ) :
    ‖∑ j ∈ Finset.range m,
      matMulVecEuc (plant.A ^ j) (matMulVecEuc plant.B (u (t - 1 - j)) + w (t - 1 - j))‖ ≤
      κ ^ 2 * (κ * Umax + W) / α := by
  have hsub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  calc ‖∑ j ∈ Finset.range m,
        matMulVecEuc (plant.A ^ j)
          (matMulVecEuc plant.B (u (t - 1 - j)) + w (t - 1 - j))‖
      ≤ ∑ j ∈ Finset.range m,
          ‖matMulVecEuc (plant.A ^ j)
            (matMulVecEuc plant.B (u (t - 1 - j)) + w (t - 1 - j))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range m,
          ‖plant.A ^ j‖ * ‖matMulVecEuc plant.B (u (t - 1 - j)) + w (t - 1 - j)‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_matMulVecEuc_le _ _
    _ ≤ ∑ j ∈ Finset.range m, (κ ^ 2 * (1 - α) ^ j) * (κ * Umax + W) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hAj : ‖plant.A ^ j‖ ≤ κ ^ 2 * (1 - α) ^ j :=
          hA.norm_pow_le hκ hsub_nonneg j
        have hBuw : ‖matMulVecEuc plant.B (u (t - 1 - j)) + w (t - 1 - j)‖ ≤ κ * Umax + W := by
          calc ‖matMulVecEuc plant.B (u (t - 1 - j)) + w (t - 1 - j)‖
              ≤ ‖matMulVecEuc plant.B (u (t - 1 - j))‖ + ‖w (t - 1 - j)‖ := norm_add_le _ _
            _ ≤ ‖plant.B‖ * ‖u (t - 1 - j)‖ + W :=
                add_le_add (norm_matMulVecEuc_le _ _) (hw _)
            _ ≤ κ * Umax + W :=
                add_le_add (mul_le_mul hB (hu _) (norm_nonneg _) hκ) le_rfl
        exact mul_le_mul hAj hBuw (norm_nonneg _)
          (mul_nonneg (sq_nonneg κ) (pow_nonneg hsub_nonneg j))
    _ = κ ^ 2 * (κ * Umax + W) * ∑ j ∈ Finset.range m, (1 - α) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ κ ^ 2 * (κ * Umax + W) * (1 / α) :=
        mul_le_mul_of_nonneg_left (sum_one_sub_pow_le m hα_pos hα_le) (by positivity)
    _ = κ ^ 2 * (κ * Umax + W) / α := by ring

/-- Uniform state norm bound for a strongly stable plant starting from `0` under uniformly
bounded controls and disturbances. -/
theorem norm_ldsTraj_le_of_control_bound {dx du : ℕ} {plant : LinearPlant dx du}
    {κ α Umax W : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ : 0 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {u : ℕ → EuclideanSpace ℝ (Fin du)} (hu : ∀ s : ℕ, ‖u s‖ ≤ Umax)
    {w : ℕ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℕ, ‖w s‖ ≤ W)
    (hU : 0 ≤ Umax) (hW : 0 ≤ W) (t : ℕ) :
    ‖ldsTraj plant 0 u w t‖ ≤ κ ^ 2 * (κ * Umax + W) / α := by
  rw [ldsTraj_zero_init_eq_sum]
  exact norm_ldsTraj_range_le hA hα_pos hα_le hκ hB hu hw hU hW t t

/-- Uniform control and state norm bounds for a `(κ, α)`-strongly stable linear plant starting
from `0` under comparator DAC policies with additive bounded exploration noise `δ • n`. -/
theorem norm_ldsTraj_le {dx du h : ℕ} {plant : LinearPlant dx du}
    {κ α W δ : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    {n : ℕ → EuclideanSpace ℝ (Fin du)} (hn : ∀ s : ℕ, ‖n s‖ ≤ 1)
    (hδ : 0 ≤ δ)
    {M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : ∀ s : ℕ, M s ∈ dacComparatorSet h dx du κ α)
    {u : ℕ → EuclideanSpace ℝ (Fin du)}
    (hu : ∀ s : ℕ, u s = dacControl h (M s) w s + δ • n s) :
    let Umax := 2 * κ ^ 4 * W / α + δ
    let Xmax := κ ^ 2 * (κ * Umax + W) / α
    (∀ t : ℕ, ‖u t‖ ≤ Umax) ∧
      (∀ t : ℕ, ‖ldsTraj plant 0 u (fun k ↦ w k) t‖ ≤ Xmax) := by
  intro Umax Xmax
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hUmax_nonneg : 0 ≤ Umax := by positivity
  have hu_bound : ∀ t : ℕ, ‖u t‖ ≤ Umax := by
    intro t
    rw [hu t]
    calc ‖dacControl h (M t) w t + δ • n t‖
        ≤ ‖dacControl h (M t) w t‖ + ‖δ • n t‖ := norm_add_le _ _
      _ ≤ 2 * κ ^ 4 * W / α + δ * 1 := by
          refine add_le_add (norm_dacControl_le (hM t) hw hα_pos hα_le hκ hW t) ?_
          rw [norm_smul, Real.norm_of_nonneg hδ]
          exact mul_le_mul_of_nonneg_left (hn t) hδ
      _ = Umax := by ring
  refine ⟨hu_bound, fun t ↦ norm_ldsTraj_le_of_control_bound hA hα_pos hα_le hκ hB
    hu_bound (fun k ↦ hw k) hUmax_nonneg hW t⟩

/-! ### Ideal and finite-window surrogate states and costs -/

/-- Ideal state `y_{t+1}(N)` induced by an `(h + 1)`-step window of DAC policies `N`. -/
@[expose]
noncomputable def idealState {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (N : Fin (h + 1) → Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) : EuclideanSpace ℝ (Fin dx) :=
  ∑ i : Fin (2 * h + 1), matMulVecEuc (transferPsi plant h N i.1) (w ((t : ℤ) - i.1))

/-- Definitional unfolding of `Optimization.idealState`. -/
@[simp]
theorem idealState_def {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (N : Fin (h + 1) → Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    idealState plant h N w t =
      ∑ i : Fin (2 * h + 1), matMulVecEuc (transferPsi plant h N i.1) (w ((t : ℤ) - i.1)) :=
  rfl

/-- Stationary ideal state induced by a time-invariant DAC policy `M`. -/
@[expose]
noncomputable def stationaryIdealState {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) : EuclideanSpace ℝ (Fin dx) :=
  idealState plant h (fun _ ↦ M) w t

/-- Definitional unfolding of `Optimization.stationaryIdealState`. -/
@[simp]
theorem stationaryIdealState_def {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    stationaryIdealState plant h M w t = idealState plant h (fun _ ↦ M) w t :=
  rfl

/-- Closed-loop state trajectory starting from `0` under a stationary DAC policy `M`. -/
@[expose]
noncomputable def dacTraj {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) : ℕ → EuclideanSpace ℝ (Fin dx) :=
  ldsTraj plant 0 (fun s ↦ dacControl h M w s) (fun k ↦ w k)

/-- Definitional unfolding of `Optimization.dacTraj`. -/
@[simp]
theorem dacTraj_def {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) :
    dacTraj plant h M w = ldsTraj plant 0 (fun s ↦ dacControl h M w s) (fun k ↦ w k) :=
  rfl

/-- Ideal cost at step `t + 1` associated with `(h + 1)`-step policy window `N` and next
policy `M_next`. -/
@[expose]
noncomputable def idealCost {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (N : Fin (h + 1) → Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (M_next : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) : ℝ :=
  c (t + 1) (idealState plant h N w t) (dacControl h M_next w (t + 1))

/-- Definitional unfolding of `Optimization.idealCost`. -/
@[simp]
theorem idealCost_def {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (N : Fin (h + 1) → Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (M_next : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    idealCost plant h c N M_next w t =
      c (t + 1) (idealState plant h N w t) (dacControl h M_next w (t + 1)) :=
  rfl

/-- Stationary ideal cost at step `t + 1` associated with a time-invariant DAC policy `M`. -/
@[expose]
noncomputable def stationaryIdealCost {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) : ℝ :=
  idealCost plant h c (fun _ ↦ M) M w t

/-- Definitional unfolding of `Optimization.stationaryIdealCost`. -/
@[simp]
theorem stationaryIdealCost_def {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (M : Fin h → Matrix (Fin du) (Fin dx) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    stationaryIdealCost plant h c M w t = idealCost plant h c (fun _ ↦ M) M w t :=
  rfl

/-- Finite-window truncated state at step `t` retaining at most `h - 1` recent steps from zero
initial state. -/
@[expose]
noncomputable def windowState {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℕ → EuclideanSpace ℝ (Fin dx))
    (t : ℕ) : EuclideanSpace ℝ (Fin dx) :=
  ∑ j ∈ Finset.range (min t (h - 1)),
    matMulVecEuc (plant.A ^ j) (matMulVecEuc plant.B (u (t - 1 - j)) + w (t - 1 - j))

/-- Definitional unfolding of `Optimization.windowState`. -/
@[simp]
theorem windowState_def {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℕ → EuclideanSpace ℝ (Fin dx))
    (t : ℕ) :
    windowState plant h u w t =
      ∑ j ∈ Finset.range (min t (h - 1)),
        matMulVecEuc (plant.A ^ j) (matMulVecEuc plant.B (u (t - 1 - j)) + w (t - 1 - j)) :=
  rfl

/-- Finite-window truncated stage cost at step `t`. -/
@[expose]
noncomputable def windowCost {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℕ → EuclideanSpace ℝ (Fin dx))
    (t : ℕ) : ℝ :=
  c t (windowState plant h u w t) (u t)

/-- Definitional unfolding of `Optimization.windowCost`. -/
@[simp]
theorem windowCost_def {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ)
    (u : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℕ → EuclideanSpace ℝ (Fin dx))
    (t : ℕ) :
    windowCost plant h c u w t = c t (windowState plant h u w t) (u t) :=
  rfl

/-! ### Exponential state and cost truncation bounds -/

/-- Uniform norm bound on `Optimization.windowState`. -/
theorem norm_windowState_le {dx du : ℕ} {plant : LinearPlant dx du} (h : ℕ)
    {κ α Umax W : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ : 0 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {u : ℕ → EuclideanSpace ℝ (Fin du)} (hu : ∀ s : ℕ, ‖u s‖ ≤ Umax)
    {w : ℕ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℕ, ‖w s‖ ≤ W)
    (hU : 0 ≤ Umax) (hW : 0 ≤ W) (t : ℕ) :
    ‖windowState plant h u w t‖ ≤ κ ^ 2 * (κ * Umax + W) / α := by
  rw [windowState_def]
  exact norm_ldsTraj_range_le hA hα_pos hα_le hκ hB hu hw hU hW (min t (h - 1)) t

/-- Uniform norm bound on `Optimization.idealState` over comparator policy windows. -/
theorem norm_idealState_le {dx du h : ℕ} {plant : LinearPlant dx du}
    {κ α W : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ : 0 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {N : Fin (h + 1) → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hN : ∀ j : Fin (h + 1), N j ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hW : 0 ≤ W) (t : ℕ) :
    ‖idealState plant h N w t‖ ≤ κ ^ 2 * (κ * (2 * κ ^ 4 * W / α) + W) / α := by
  rw [idealState_def, sum_transferPsi_mulVec]
  have hsub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  set U0 := 2 * κ ^ 4 * W / α
  have hU0 : 0 ≤ U0 := by positivity
  calc ‖∑ j : Fin (h + 1),
        matMulVecEuc (plant.A ^ j.1)
          (matMulVecEuc plant.B
            (∑ k : Fin h,
              matMulVecEuc (N ⟨h - j.1, by omega⟩ k)
                (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))) +
            w ((t : ℤ) - j.1))‖
      ≤ ∑ j : Fin (h + 1),
          ‖matMulVecEuc (plant.A ^ j.1)
            (matMulVecEuc plant.B
              (∑ k : Fin h,
                matMulVecEuc (N ⟨h - j.1, by omega⟩ k)
                  (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))) +
              w ((t : ℤ) - j.1))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin (h + 1),
          ‖plant.A ^ j.1‖ *
            ‖matMulVecEuc plant.B
              (∑ k : Fin h,
                matMulVecEuc (N ⟨h - j.1, by omega⟩ k)
                  (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))) +
              w ((t : ℤ) - j.1)‖ :=
        Finset.sum_le_sum fun j _ ↦ norm_matMulVecEuc_le _ _
    _ ≤ ∑ j : Fin (h + 1), (κ ^ 2 * (1 - α) ^ j.1) * (κ * U0 + W) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hAj : ‖plant.A ^ j.1‖ ≤ κ ^ 2 * (1 - α) ^ j.1 :=
          hA.norm_pow_le hκ hsub_nonneg j.1
        have hdac_j :
            ‖∑ k : Fin h,
              matMulVecEuc (N ⟨h - j.1, by omega⟩ k)
                (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))‖ ≤ U0 := by
          have hshift :
              (∑ k : Fin h,
                matMulVecEuc (N ⟨h - j.1, by omega⟩ k)
                  (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))) =
              ∑ k : Fin h,
                matMulVecEuc (N ⟨h - j.1, by omega⟩ k)
                  (w (((t : ℤ) - j.1) - (k.1 + 1 : ℕ))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hidx : ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)) =
                ((t : ℤ) - j.1) - (k.1 + 1 : ℕ) := by
              push_cast
              ring
            rw [hidx]
          rw [hshift]
          exact norm_sum_dac_le (hN ⟨h - j.1, by omega⟩) hw hα_pos hα_le hκ hW ((t : ℤ) - j.1)
        have hinner :
            ‖matMulVecEuc plant.B
              (∑ k : Fin h,
                matMulVecEuc (N ⟨h - j.1, by omega⟩ k)
                  (w ((t : ℤ) - (j.1 + k.1 + 1 : ℕ)))) +
              w ((t : ℤ) - j.1)‖ ≤ κ * U0 + W := by
          calc _ ≤ ‖matMulVecEuc plant.B _‖ + ‖w ((t : ℤ) - j.1)‖ := norm_add_le _ _
            _ ≤ ‖plant.B‖ * ‖∑ k : Fin h, _‖ + W :=
                add_le_add (norm_matMulVecEuc_le _ _) (hw _)
            _ ≤ κ * U0 + W :=
                add_le_add (mul_le_mul hB hdac_j (norm_nonneg _) hκ) le_rfl
        exact mul_le_mul hAj hinner (norm_nonneg _)
          (mul_nonneg (sq_nonneg κ) (pow_nonneg hsub_nonneg j.1))
    _ = κ ^ 2 * (κ * U0 + W) * ∑ j ∈ Finset.range (h + 1), (1 - α) ^ j := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ (κ ^ 2 * (1 - α) ^ j) * (κ * U0 + W)) (h + 1),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ κ ^ 2 * (κ * U0 + W) * (1 / α) :=
        mul_le_mul_of_nonneg_left (sum_one_sub_pow_le (h + 1) hα_pos hα_le) (by positivity)
    _ = κ ^ 2 * (κ * (2 * κ ^ 4 * W / α) + W) / α := by ring

private lemma ldsTraj_sub_windowState_eq {dx du : ℕ} (plant : LinearPlant dx du) (h : ℕ)
    (u : ℕ → EuclideanSpace ℝ (Fin du)) (w : ℕ → EuclideanSpace ℝ (Fin dx)) (t : ℕ) :
    ldsTraj plant 0 u w t - windowState plant h u w t =
      if h - 1 ≤ t then
        matMulVecEuc (plant.A ^ (h - 1)) (ldsTraj plant 0 u w (t - (h - 1)))
      else 0 := by
  rw [ldsTraj_zero_init_eq_sum, windowState_def]
  split_ifs with ht
  · have hmin : min t (h - 1) = h - 1 := Nat.min_eq_right ht
    have hsplit : t = (h - 1) + (t - (h - 1)) := by omega
    rw [hmin]
    conv_lhs => arg 1; arg 1; rw [hsplit]
    rw [Finset.sum_range_add, add_sub_cancel_left, ldsTraj_zero_init_eq_sum,
      matMulVecEuc_sum_right]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hidx : t - 1 - ((h - 1) + m) = t - (h - 1) - 1 - m := by omega
    rw [hidx, ← matMulVecEuc_mul, ← pow_add]
  · have ht_lt : t ≤ h - 1 := by omega
    have hmin : min t (h - 1) = t := Nat.min_eq_left ht_lt
    rw [hmin, sub_self]

/-- Exponential state-truncation error bound between `Optimization.ldsTraj` and
`Optimization.windowState`. -/
theorem norm_ldsTraj_sub_windowState_le {dx du h : ℕ} {plant : LinearPlant dx du}
    {κ α W δ : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    {n : ℕ → EuclideanSpace ℝ (Fin du)} (hn : ∀ s : ℕ, ‖n s‖ ≤ 1)
    (hδ : 0 ≤ δ)
    {M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : ∀ s : ℕ, M s ∈ dacComparatorSet h dx du κ α)
    {u : ℕ → EuclideanSpace ℝ (Fin du)}
    (hu : ∀ s : ℕ, u s = dacControl h (M s) w s + δ • n s) (t : ℕ) :
    let Umax := 2 * κ ^ 4 * W / α + δ
    let Xmax := κ ^ 2 * (κ * Umax + W) / α
    ‖ldsTraj plant 0 u (fun k ↦ w k) t - windowState plant h u (fun k ↦ w k) t‖ ≤
      κ ^ 2 * (1 - α) ^ (h - 1) * Xmax := by
  intro Umax Xmax
  have hκ : 0 ≤ κ := by linarith
  have hsub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hXmax_nonneg : 0 ≤ Xmax := by positivity
  have htraj := (norm_ldsTraj_le hA hα_pos hα_le hκ_one hB hw hn hδ hM hu).2
  rw [ldsTraj_sub_windowState_eq]
  split_ifs with ht
  · calc ‖matMulVecEuc (plant.A ^ (h - 1))
          (ldsTraj plant 0 u (fun k ↦ w k) (t - (h - 1)))‖
        ≤ ‖plant.A ^ (h - 1)‖ * ‖ldsTraj plant 0 u (fun k ↦ w k) (t - (h - 1))‖ :=
          norm_matMulVecEuc_le _ _
      _ ≤ (κ ^ 2 * (1 - α) ^ (h - 1)) * Xmax :=
          mul_le_mul (hA.norm_pow_le hκ hsub_nonneg (h - 1)) (htraj _)
            (norm_nonneg _) (mul_nonneg (sq_nonneg κ) (pow_nonneg hsub_nonneg (h - 1)))
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg κ) (pow_nonneg hsub_nonneg (h - 1))) hXmax_nonneg

private lemma norm_ldsTraj_zero_dac_sub_idealState_le_of_le {dx du h : ℕ}
    {plant : LinearPlant dx du} {κ α W : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : ∀ s : ℕ, M s ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    {t : ℕ} (ht : h ≤ t) :
    let Umax := 2 * κ ^ 4 * W / α
    let Xmax := κ ^ 2 * (κ * Umax + W) / α
    ‖ldsTraj plant 0 (fun s ↦ dacControl h (M s) w s) (fun k ↦ w k) (t + 1) -
        idealState plant h (fun j ↦ M (t - (h - j.1))) w t‖ ≤
      κ ^ 2 * (1 - α) ^ (h - 1) * Xmax := by
  intro Umax Xmax
  have hκ : 0 ≤ κ := by linarith
  have hsub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hsub_le_one : 1 - α ≤ 1 := sub_le_self 1 hα_pos.le
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hXmax_nonneg : 0 ≤ Xmax := by positivity
  have htraj := (norm_ldsTraj_le (n := fun _ ↦ 0) (δ := 0) hA hα_pos hα_le hκ_one hB hw
    (fun _ ↦ by simp) le_rfl hM (u := fun s ↦ dacControl h (M s) w s) (fun _ ↦ by simp)).2
  have hunroll := ldsTraj_zero_dac_eq_unroll plant h M w ht
  rw [idealState_def, hunroll, add_sub_cancel_right]
  have hpow_le : (1 - α) ^ (h + 1) ≤ (1 - α) ^ (h - 1) :=
    pow_le_pow_of_le_one hsub_nonneg hsub_le_one (by omega)
  calc ‖matMulVecEuc (plant.A ^ (h + 1)) (ldsTraj plant 0 (fun s ↦ dacControl h (M s) w s)
          (fun k ↦ w k) (t - h))‖
      ≤ ‖plant.A ^ (h + 1)‖ * ‖ldsTraj plant 0 (fun s ↦ dacControl h (M s) w s)
          (fun k ↦ w k) (t - h)‖ := norm_matMulVecEuc_le _ _
    _ ≤ (κ ^ 2 * (1 - α) ^ (h + 1)) * Xmax := by
        refine mul_le_mul (hA.norm_pow_le hκ hsub_nonneg (h + 1)) ?_ (norm_nonneg _)
          (mul_nonneg (sq_nonneg κ) (pow_nonneg hsub_nonneg (h + 1)))
        simpa [Umax, Xmax] using htraj (t - h)
    _ ≤ κ ^ 2 * (1 - α) ^ (h - 1) * Xmax := by
        gcongr

private lemma norm_ldsTraj_zero_dac_sub_idealState_le {dx du h : ℕ}
    {plant : LinearPlant dx du} {κ α W : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : ∀ s : ℕ, M s ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hw0 : ∀ s : ℤ, s < 0 → w s = 0) (t : ℕ) :
    let Umax := 2 * κ ^ 4 * W / α
    let Xmax := κ ^ 2 * (κ * Umax + W) / α
    ‖ldsTraj plant 0 (fun s ↦ dacControl h (M s) w s) (fun k ↦ w k) (t + 1) -
        idealState plant h (fun j ↦ M (t - (h - j.1))) w t‖ ≤
      κ ^ 2 * (1 - α) ^ (h - 1) * Xmax := by
  by_cases ht : h ≤ t
  · exact norm_ldsTraj_zero_dac_sub_idealState_le_of_le hA hα_pos hα_le hκ_one hB hM hw ht
  · intro Umax Xmax
    have hκ : 0 ≤ κ := by linarith
    have hsub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
    have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
    have hXmax_nonneg : 0 ≤ Xmax := by positivity
    have heq := ldsTraj_zero_dac_eq_of_lt plant h M w hw0 (t := t) (by omega)
    rw [idealState_def, heq, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg κ) (pow_nonneg hsub_nonneg (h - 1))) hXmax_nonneg

/-- Exponential state-truncation error bound between `Optimization.dacTraj` and
`Optimization.stationaryIdealState` for `h ≤ t`. -/
theorem norm_dacTraj_sub_stationaryIdealState_le_of_le {dx du h : ℕ}
    {plant : LinearPlant dx du} {κ α W : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : M ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    {t : ℕ} (ht : h ≤ t) :
    let Umax := 2 * κ ^ 4 * W / α
    let Xmax := κ ^ 2 * (κ * Umax + W) / α
    ‖dacTraj plant h M w (t + 1) - stationaryIdealState plant h M w t‖ ≤
      κ ^ 2 * (1 - α) ^ (h - 1) * Xmax :=
  norm_ldsTraj_zero_dac_sub_idealState_le_of_le (M := fun _ ↦ M)
    hA hα_pos hα_le hκ_one hB (fun _ ↦ hM) hw ht

/-- Global exponential state-truncation error bound between `Optimization.dacTraj` and
`Optimization.stationaryIdealState` for all `t : ℕ` on padded disturbance sequences
(`∀ s < 0, w s = 0`). -/
theorem norm_dacTraj_sub_stationaryIdealState_le {dx du h : ℕ}
    {plant : LinearPlant dx du} {κ α W : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : M ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hw0 : ∀ s : ℤ, s < 0 → w s = 0) (t : ℕ) :
    let Umax := 2 * κ ^ 4 * W / α
    let Xmax := κ ^ 2 * (κ * Umax + W) / α
    ‖dacTraj plant h M w (t + 1) - stationaryIdealState plant h M w t‖ ≤
      κ ^ 2 * (1 - α) ^ (h - 1) * Xmax :=
  norm_ldsTraj_zero_dac_sub_idealState_le (M := fun _ ↦ M)
    hA hα_pos hα_le hκ_one hB (fun _ ↦ hM) hw hw0 t

private lemma controlBound_le_stateBound {κ α Umax W : ℝ}
    (hκ_one : 1 ≤ κ) (hα_pos : 0 < α) (hα_le : α ≤ 1) (hU : 0 ≤ Umax) (hW : 0 ≤ W) :
    Umax ≤ κ ^ 2 * (κ * Umax + W) / α := by
  have hκ_sq : 1 ≤ κ ^ 2 := by nlinarith
  have hκU : Umax ≤ κ * Umax := by nlinarith
  calc Umax
      = 1 * (1 * Umax + 0) / 1 := by ring
    _ ≤ κ ^ 2 * (κ * Umax + W) / α := by
        gcongr

private lemma exp_truncation_div_bound {G D Xmax κ α T : ℝ} {h : ℕ}
    (hG : 0 ≤ G) (hD : 0 ≤ D) (hXD : Xmax ≤ D) (hκ_one : 1 ≤ κ)
    (hα_le : α ≤ 1) (hT : 0 < T)
    (hexp : (2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α)) :
    G * D * Xmax * κ ^ 2 * (1 - α) ^ (h - 1) ≤ G * D ^ 2 / T := by
  have hsub_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have h1 : (1 - α) ^ (h - 1) ≤ Real.exp (-((h - 1 : ℕ) * α)) := by
    calc (1 - α) ^ (h - 1)
        ≤ (Real.exp (-α)) ^ (h - 1) :=
          pow_le_pow_left₀ hsub_nonneg (Real.one_sub_le_exp_neg α) (h - 1)
      _ = Real.exp (-((h - 1 : ℕ) * α)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  have h2kT_pos : 0 < 2 * κ ^ 3 * T := by positivity
  have h2 : Real.exp (-((h - 1 : ℕ) * α)) ≤ (2 * κ ^ 3 * T)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ h2kT_pos hexp
  have hpow_le : (1 - α) ^ (h - 1) ≤ (2 * κ ^ 3 * T)⁻¹ := h1.trans h2
  have hXκ : Xmax * κ ^ 2 ≤ 2 * κ ^ 3 * D := by
    calc Xmax * κ ^ 2
        ≤ D * κ ^ 2 := mul_le_mul_of_nonneg_right hXD (sq_nonneg κ)
      _ = D * 1 * κ ^ 2 := by ring
      _ ≤ D * (2 * κ) * κ ^ 2 := by
          gcongr
          linarith
      _ = 2 * κ ^ 3 * D := by ring
  have hκ_ne : κ ≠ 0 := by linarith
  have hT_ne : T ≠ 0 := ne_of_gt hT
  calc G * D * Xmax * κ ^ 2 * (1 - α) ^ (h - 1)
      = G * D * (Xmax * κ ^ 2) * (1 - α) ^ (h - 1) := by ring
    _ ≤ G * D * (2 * κ ^ 3 * D) * (2 * κ ^ 3 * T)⁻¹ := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left hXκ (mul_nonneg hG hD))
          hpow_le (pow_nonneg hsub_nonneg (h - 1)) (by positivity)
    _ = G * D ^ 2 / T := by
        field_simp

/-- Stage cost truncation error bound
`|c_t(x_t, u_t) - windowCost_t| ≤ G * D * Xmax * κ^2 * (1 - α)^(h - 1)` for `G * D`-Lipschitz
costs. -/
theorem abs_cost_sub_windowCost_le {dx du h : ℕ} {plant : LinearPlant dx du}
    {κ α W δ G D : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    {n : ℕ → EuclideanSpace ℝ (Fin du)} (hn : ∀ s : ℕ, ‖n s‖ ≤ 1)
    (hδ : 0 ≤ δ)
    {M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : ∀ s : ℕ, M s ∈ dacComparatorSet h dx du κ α)
    {u : ℕ → EuclideanSpace ℝ (Fin du)}
    (hu : ∀ s : ℕ, u s = dacControl h (M s) w s + δ • n s)
    {c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ}
    (hG : 0 ≤ G)
    (hXD : κ ^ 2 * (κ * (2 * κ ^ 4 * W / α + δ) + W) / α ≤ D)
    (hc : ∀ s x y v, ‖x‖ ≤ D → ‖y‖ ≤ D → ‖v‖ ≤ D → |c s x v - c s y v| ≤ G * D * ‖x - y‖)
    (t : ℕ) :
    let Umax := 2 * κ ^ 4 * W / α + δ
    let Xmax := κ ^ 2 * (κ * Umax + W) / α
    |c t (ldsTraj plant 0 u (fun k ↦ w k) t) (u t) -
        windowCost plant h c u (fun k ↦ w k) t| ≤
      G * D * Xmax * κ ^ 2 * (1 - α) ^ (h - 1) := by
  intro Umax Xmax
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hUmax_nonneg : 0 ≤ Umax := by positivity
  have hXmax_nonneg : 0 ≤ Xmax := by positivity
  have hD : 0 ≤ D := hXmax_nonneg.trans hXD
  have hbounds := norm_ldsTraj_le hA hα_pos hα_le hκ_one hB hw hn hδ hM hu
  have hxD : ‖ldsTraj plant 0 u (fun k ↦ w k) t‖ ≤ D := (hbounds.2 t).trans hXD
  have hyD : ‖windowState plant h u (fun k ↦ w k) t‖ ≤ D :=
    (norm_windowState_le h hA hα_pos hα_le hκ hB hbounds.1 (fun k ↦ hw k)
      hUmax_nonneg hW t).trans hXD
  have hUX : Umax ≤ Xmax :=
    controlBound_le_stateBound hκ_one hα_pos hα_le hUmax_nonneg hW
  have huD : ‖u t‖ ≤ D := (hbounds.1 t).trans (hUX.trans hXD)
  have hstate := norm_ldsTraj_sub_windowState_le hA hα_pos hα_le hκ_one hB hw hn hδ hM hu t
  rw [windowCost_def]
  calc |c t (ldsTraj plant 0 u (fun k ↦ w k) t) (u t) -
        c t (windowState plant h u (fun k ↦ w k) t) (u t)|
      ≤ G * D * ‖ldsTraj plant 0 u (fun k ↦ w k) t -
          windowState plant h u (fun k ↦ w k) t‖ := hc t _ _ _ hxD hyD huD
    _ ≤ G * D * (κ ^ 2 * (1 - α) ^ (h - 1) * Xmax) :=
        mul_le_mul_of_nonneg_left hstate (mul_nonneg hG hD)
    _ = G * D * Xmax * κ ^ 2 * (1 - α) ^ (h - 1) := by ring

/-- `O(G D^2 / T)` window-cost truncation bound when
`(2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α)`. -/
theorem abs_cost_sub_windowCost_le_div {dx du h : ℕ} {plant : LinearPlant dx du}
    {κ α W δ G D T : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    {n : ℕ → EuclideanSpace ℝ (Fin du)} (hn : ∀ s : ℕ, ‖n s‖ ≤ 1)
    (hδ : 0 ≤ δ)
    {M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : ∀ s : ℕ, M s ∈ dacComparatorSet h dx du κ α)
    {u : ℕ → EuclideanSpace ℝ (Fin du)}
    (hu : ∀ s : ℕ, u s = dacControl h (M s) w s + δ • n s)
    {c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ}
    (hG : 0 ≤ G)
    (hXD : κ ^ 2 * (κ * (2 * κ ^ 4 * W / α + δ) + W) / α ≤ D)
    (hc : ∀ s x y v, ‖x‖ ≤ D → ‖y‖ ≤ D → ‖v‖ ≤ D → |c s x v - c s y v| ≤ G * D * ‖x - y‖)
    (hT : 0 < T) (hexp : (2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (t : ℕ) :
    |c t (ldsTraj plant 0 u (fun k ↦ w k) t) (u t) -
        windowCost plant h c u (fun k ↦ w k) t| ≤ G * D ^ 2 / T := by
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hκ : 0 ≤ κ := by linarith
  have hXmax_nonneg : 0 ≤ κ ^ 2 * (κ * (2 * κ ^ 4 * W / α + δ) + W) / α := by positivity
  have hD : 0 ≤ D := hXmax_nonneg.trans hXD
  exact (abs_cost_sub_windowCost_le hA hα_pos hα_le hκ_one hB hw hn hδ hM hu hG hXD hc t).trans
    (exp_truncation_div_bound hG hD hXD hκ_one hα_le hT hexp)

private lemma abs_cost_sub_idealCost_le_aux {dx du h : ℕ} {plant : LinearPlant dx du}
    {κ α W G D : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : ∀ s : ℕ, M s ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hw0 : ∀ s : ℤ, s < 0 → w s = 0)
    {c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ}
    (hG : 0 ≤ G)
    (hXD : κ ^ 2 * (κ * (2 * κ ^ 4 * W / α) + W) / α ≤ D)
    (hc : ∀ s x y v, ‖x‖ ≤ D → ‖y‖ ≤ D → ‖v‖ ≤ D → |c s x v - c s y v| ≤ G * D * ‖x - y‖)
    (t : ℕ) :
    let Umax := 2 * κ ^ 4 * W / α
    let Xmax := κ ^ 2 * (κ * Umax + W) / α
    let u : ℕ → EuclideanSpace ℝ (Fin du) := fun s ↦ dacControl h (M s) w s
    |c (t + 1) (ldsTraj plant 0 u (fun k ↦ w k) (t + 1)) (u (t + 1)) -
        idealCost plant h c (fun j ↦ M (t - (h - j.1))) (M (t + 1)) w t| ≤
      G * D * Xmax * κ ^ 2 * (1 - α) ^ (h - 1) := by
  intro Umax Xmax u
  have hκ : 0 ≤ κ := by linarith
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hUmax_nonneg : 0 ≤ Umax := by positivity
  have hXmax_nonneg : 0 ≤ Xmax := by positivity
  have hD : 0 ≤ D := hXmax_nonneg.trans hXD
  have hbounds := norm_ldsTraj_le (n := fun _ ↦ 0) (δ := 0) hA hα_pos hα_le hκ_one hB hw
    (fun _ ↦ by simp) le_rfl hM (u := u) (fun _ ↦ by simp [u])
  have hx_bound : ‖ldsTraj plant 0 u (fun k ↦ w k) (t + 1)‖ ≤ Xmax := by
    simpa [Umax, Xmax] using hbounds.2 (t + 1)
  have hxD : ‖ldsTraj plant 0 u (fun k ↦ w k) (t + 1)‖ ≤ D := hx_bound.trans hXD
  have hyD : ‖idealState plant h (fun j ↦ M (t - (h - j.1))) w t‖ ≤ D :=
    (norm_idealState_le hA hα_pos hα_le hκ hB (fun j ↦ hM _) hw hW t).trans hXD
  have hUX : Umax ≤ Xmax :=
    controlBound_le_stateBound hκ_one hα_pos hα_le hUmax_nonneg hW
  have hu_bound : ‖u (t + 1)‖ ≤ Umax := by
    simpa [Umax] using hbounds.1 (t + 1)
  have huD : ‖u (t + 1)‖ ≤ D := hu_bound.trans (hUX.trans hXD)
  have hstate :=
    norm_ldsTraj_zero_dac_sub_idealState_le hA hα_pos hα_le hκ_one hB hM hw hw0 t
  rw [idealCost_def]
  calc |c (t + 1) (ldsTraj plant 0 u (fun k ↦ w k) (t + 1)) (u (t + 1)) -
        c (t + 1) (idealState plant h (fun j ↦ M (t - (h - j.1))) w t)
          (dacControl h (M (t + 1)) w (t + 1))|
      ≤ G * D * ‖ldsTraj plant 0 u (fun k ↦ w k) (t + 1) -
          idealState plant h (fun j ↦ M (t - (h - j.1))) w t‖ :=
        hc (t + 1) _ _ _ hxD hyD huD
    _ ≤ G * D * (κ ^ 2 * (1 - α) ^ (h - 1) * Xmax) :=
        mul_le_mul_of_nonneg_left hstate (mul_nonneg hG hD)
    _ = G * D * Xmax * κ ^ 2 * (1 - α) ^ (h - 1) := by ring

/-- Stationary ideal cost truncation error bound
`|c_{t+1}(dacTraj_{t+1}, u_{t+1}) - stationaryIdealCost_t| ≤`
`G * D * Xmax * κ^2 * (1 - α)^(h - 1)`. -/
theorem abs_cost_sub_stationaryIdealCost_le {dx du h : ℕ} {plant : LinearPlant dx du}
    {κ α W G D : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : M ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hw0 : ∀ s : ℤ, s < 0 → w s = 0)
    {c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ}
    (hG : 0 ≤ G)
    (hXD : κ ^ 2 * (κ * (2 * κ ^ 4 * W / α) + W) / α ≤ D)
    (hc : ∀ s x y v, ‖x‖ ≤ D → ‖y‖ ≤ D → ‖v‖ ≤ D → |c s x v - c s y v| ≤ G * D * ‖x - y‖)
    (t : ℕ) :
    let Umax := 2 * κ ^ 4 * W / α
    let Xmax := κ ^ 2 * (κ * Umax + W) / α
    |c (t + 1) (dacTraj plant h M w (t + 1)) (dacControl h M w (t + 1)) -
        stationaryIdealCost plant h c M w t| ≤
      G * D * Xmax * κ ^ 2 * (1 - α) ^ (h - 1) :=
  abs_cost_sub_idealCost_le_aux (M := fun _ ↦ M)
    hA hα_pos hα_le hκ_one hB (fun _ ↦ hM) hw hw0 hG hXD hc t

/-- `O(G D^2 / T)` stationary ideal cost truncation bound when
`(2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α)`. -/
theorem abs_cost_sub_stationaryIdealCost_le_div {dx du h : ℕ} {plant : LinearPlant dx du}
    {κ α W G D T : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {M : Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : M ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hw0 : ∀ s : ℤ, s < 0 → w s = 0)
    {c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ}
    (hG : 0 ≤ G)
    (hXD : κ ^ 2 * (κ * (2 * κ ^ 4 * W / α) + W) / α ≤ D)
    (hc : ∀ s x y v, ‖x‖ ≤ D → ‖y‖ ≤ D → ‖v‖ ≤ D → |c s x v - c s y v| ≤ G * D * ‖x - y‖)
    (hT : 0 < T) (hexp : (2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (t : ℕ) :
    |c (t + 1) (dacTraj plant h M w (t + 1)) (dacControl h M w (t + 1)) -
        stationaryIdealCost plant h c M w t| ≤ G * D ^ 2 / T := by
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hκ : 0 ≤ κ := by linarith
  have hXmax_nonneg : 0 ≤ κ ^ 2 * (κ * (2 * κ ^ 4 * W / α) + W) / α := by positivity
  have hD : 0 ≤ D := hXmax_nonneg.trans hXD
  exact (abs_cost_sub_stationaryIdealCost_le hA hα_pos hα_le hκ_one hB hM hw hw0 hG hXD hc t).trans
    (exp_truncation_div_bound hG hD hXD hκ_one hα_le hT hexp)

/-- Non-stationary ideal cost truncation error bound for time-varying comparator DAC policies. -/
theorem abs_cost_sub_idealCost_le {dx du h : ℕ} {plant : LinearPlant dx du}
    {κ α W G D : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : ∀ s : ℕ, M s ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hw0 : ∀ s : ℤ, s < 0 → w s = 0)
    {c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ}
    (hG : 0 ≤ G)
    (hXD : κ ^ 2 * (κ * (2 * κ ^ 4 * W / α) + W) / α ≤ D)
    (hc : ∀ s x y v, ‖x‖ ≤ D → ‖y‖ ≤ D → ‖v‖ ≤ D → |c s x v - c s y v| ≤ G * D * ‖x - y‖)
    (t : ℕ) :
    let Umax := 2 * κ ^ 4 * W / α
    let Xmax := κ ^ 2 * (κ * Umax + W) / α
    let u : ℕ → EuclideanSpace ℝ (Fin du) := fun s ↦ dacControl h (M s) w s
    |c (t + 1) (ldsTraj plant 0 u (fun k ↦ w k) (t + 1)) (u (t + 1)) -
        idealCost plant h c (fun j ↦ M (t - (h - j.1))) (M (t + 1)) w t| ≤
      G * D * Xmax * κ ^ 2 * (1 - α) ^ (h - 1) :=
  abs_cost_sub_idealCost_le_aux hA hα_pos hα_le hκ_one hB hM hw hw0 hG hXD hc t

/-- `O(G D^2 / T)` non-stationary ideal cost truncation bound when
`(2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α)`. -/
theorem abs_cost_sub_idealCost_le_div {dx du h : ℕ} {plant : LinearPlant dx du}
    {κ α W G D T : ℝ} (hA : IsStronglyStable plant.A κ α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hκ_one : 1 ≤ κ) (hB : ‖plant.B‖ ≤ κ)
    {M : ℕ → Fin h → Matrix (Fin du) (Fin dx) ℝ}
    (hM : ∀ s : ℕ, M s ∈ dacComparatorSet h dx du κ α)
    {w : ℤ → EuclideanSpace ℝ (Fin dx)} (hw : ∀ s : ℤ, ‖w s‖ ≤ W)
    (hw0 : ∀ s : ℤ, s < 0 → w s = 0)
    {c : ℕ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin du) → ℝ}
    (hG : 0 ≤ G)
    (hXD : κ ^ 2 * (κ * (2 * κ ^ 4 * W / α) + W) / α ≤ D)
    (hc : ∀ s x y v, ‖x‖ ≤ D → ‖y‖ ≤ D → ‖v‖ ≤ D → |c s x v - c s y v| ≤ G * D * ‖x - y‖)
    (hT : 0 < T) (hexp : (2 * κ ^ 3 * T : ℝ) ≤ Real.exp ((h - 1 : ℕ) * α))
    (t : ℕ) :
    let u : ℕ → EuclideanSpace ℝ (Fin du) := fun s ↦ dacControl h (M s) w s
    |c (t + 1) (ldsTraj plant 0 u (fun k ↦ w k) (t + 1)) (u (t + 1)) -
        idealCost plant h c (fun j ↦ M (t - (h - j.1))) (M (t + 1)) w t| ≤
      G * D ^ 2 / T := by
  have hW : 0 ≤ W := (norm_nonneg (w 0)).trans (hw 0)
  have hκ : 0 ≤ κ := by linarith
  have hXmax_nonneg : 0 ≤ κ ^ 2 * (κ * (2 * κ ^ 4 * W / α) + W) / α := by positivity
  have hD : 0 ≤ D := hXmax_nonneg.trans hXD
  exact (abs_cost_sub_idealCost_le hA hα_pos hα_le hκ_one hB hM hw hw0 hG hXD hc t).trans
    (exp_truncation_div_bound hG hD hXD hκ_one hα_le hT hexp)

end Optimization
