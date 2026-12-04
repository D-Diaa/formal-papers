/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Causal Online Learners, Composite Discounted OMD, and EMA Variance Bounds

Reusable optimization infrastructure for causal online learning with discounted regret on
quadratically regularized linear losses, composite discounted online mirror descent (OMD), and
exponential-moving-average (EMA) geometric variance bounds on real inner product spaces `E`:

1. **Causal online learners and discounted regret**: `Optimization.OnlineLearner`,
   `Optimization.onlineRollout`, `Optimization.quadRegLinearLoss`, and
   `Optimization.quadRegDiscountedRegret` with definitional and recursive simp/grind APIs.
2. **Composite discounted OMD (`Optimization.discountedOMD`)**: closed-form causal update
   `Optimization.discountedOMDAction`, rollout recurrences
   `Optimization.onlineRollout_discountedOMD_zero` and
   `Optimization.onlineRollout_discountedOMD_succ`, exact Lyapunov inner-product identity
   (`Optimization.discountedOMD_one_step_eq`), pointwise discounted regret bound
   (`Optimization.discountedOMD_discountedRegret_le_of_pos`), and probability-space expected
   discounted regret bounds
   (`Optimization.discountedOMD_expected_discountedRegret_le_of_norm_le` and
   `Optimization.discountedOMD_expected_discountedRegret_le`).
3. **Exponential moving averages and geometric variance bounds**: `Optimization.emaWeight`,
   `Optimization.emaIterate`, weight positivity and normalization (`Optimization.emaWeight_pos`,
   `Optimization.sum_emaWeight_eq_one`, `Optimization.emaIterate_eq_div_sum`), bias-variance
   perturbation decomposition (`Optimization.emaVariance_decomp`), pairwise difference variance
   bounds (`Optimization.emaVariance_pair_bound`, `Optimization.emaVariance_pair_bound_pred`),
   geometric double-sum bound (`Optimization.geomDoubleSum_le`), and time-averaged weighted EMA
   variance bound (`Optimization.weightedEmaVariance_sum_le`).
4. **Non-vacuity and sharpness witnesses**: concrete `EuclideanSpace ℝ (Fin 2)` witness
   `Optimization.exists_discountedOMD_regret_witness_euclidean2` and undiscounted sharpness witness
   `Optimization.exists_discountedRegret_beta_one_gt`.

## Main declarations

- `Optimization.OnlineLearner`, `Optimization.onlineRollout`, `Optimization.onlineRollout_def`,
  `Optimization.onlineRollout_apply`.
- `Optimization.quadRegLinearLoss`, `Optimization.quadRegLinearLoss_def`,
  `Optimization.quadRegLinearLoss_apply`, `Optimization.quadRegDiscountedRegret`,
  `Optimization.quadRegDiscountedRegret_def`, `Optimization.quadRegDiscountedRegret_zero`,
  `Optimization.quadRegDiscountedRegret_succ`.
- `Optimization.discountedOMDAction`, `Optimization.discountedOMD`,
  `Optimization.onlineRollout_discountedOMD_zero`,
  `Optimization.onlineRollout_discountedOMD_succ`, `Optimization.discountedOMD_one_step_eq`,
  `Optimization.discountedOMD_discountedRegret_le_of_pos`,
  `Optimization.discountedOMD_expected_discountedRegret_le_of_norm_le`,
  `Optimization.discountedOMD_expected_discountedRegret_le`.
- `Optimization.emaWeight`, `Optimization.emaIterate`, `Optimization.emaWeight_pos`,
  `Optimization.sum_emaWeight_eq_one`, `Optimization.emaIterate_eq_div_sum`,
  `Optimization.emaVariance_decomp`, `Optimization.emaVariance_pair_bound`,
  `Optimization.emaVariance_pair_bound_pred`, `Optimization.geomDoubleSum_le`,
  `Optimization.weightedEmaVariance_sum_le`.
- `Optimization.exists_discountedOMD_regret_witness_euclidean2`,
  `Optimization.exists_discountedRegret_beta_one_gt`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace Optimization

/-! ### Causal online learners and discounted regret -/
section CausalOnlineLearners

/-- A causal online learner on `E`: at round `t`, selects an action in `E` as a function of
the observed history `Fin t → E` from rounds `0, ..., t - 1`. -/
@[ext]
structure OnlineLearner (E : Type*) where
  /-- Decision map at round `t` given the prefix `Fin t → E` of past vectors. -/
  action : (t : ℕ) → (Fin t → E) → E

/-- Sequential rollout `t ↦ learner.action t (g 0, ..., g (t - 1))` of a causal online learner
against a sequence `g : ℕ → E`. -/
def onlineRollout {E : Type*} (learner : OnlineLearner E) (g : ℕ → E) (t : ℕ) : E :=
  learner.action t (fun i : Fin t ↦ g i.val)

/-- Definitional unfolding of `Optimization.onlineRollout`. -/
theorem onlineRollout_def {E : Type*} (learner : OnlineLearner E) (g : ℕ → E) (t : ℕ) :
    onlineRollout learner g t = learner.action t (fun i : Fin t ↦ g i.val) := rfl

/-- Pointwise evaluation of `Optimization.onlineRollout`. -/
@[simp, grind =]
theorem onlineRollout_apply {E : Type*} (learner : OnlineLearner E) (g : ℕ → E) (t : ℕ) :
    onlineRollout learner g t = learner.action t (fun i : Fin t ↦ g i.val) := rfl

/-- Quadratically regularized linear loss `u ↦ ⟪g, u⟫_ℝ + (μ / 2) * ‖u‖ ^ 2`. -/
noncomputable def quadRegLinearLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E) (μ : ℝ) (u : E) : ℝ :=
  ⟪g, u⟫_ℝ + (μ / 2) * ‖u‖ ^ 2

/-- Definitional unfolding of `Optimization.quadRegLinearLoss`. -/
theorem quadRegLinearLoss_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E) (μ : ℝ) (u : E) :
    quadRegLinearLoss g μ u = ⟪g, u⟫_ℝ + (μ / 2) * ‖u‖ ^ 2 :=
  rfl

/-- Pointwise evaluation of `Optimization.quadRegLinearLoss`. -/
@[simp, grind =]
theorem quadRegLinearLoss_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E) (μ : ℝ) (u : E) :
    quadRegLinearLoss g μ u = ⟪g, u⟫_ℝ + (μ / 2) * ‖u‖ ^ 2 :=
  rfl

/-- Difference of quadratically regularized linear losses at `δ` and `u`. -/
theorem quadRegLinearLoss_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E) (μ : ℝ) (δ u : E) :
    quadRegLinearLoss g μ δ - quadRegLinearLoss g μ u =
      ⟪g, δ - u⟫_ℝ + (μ / 2) * ‖δ‖ ^ 2 - (μ / 2) * ‖u‖ ^ 2 := by
  simp only [quadRegLinearLoss_apply, inner_sub_right]
  ring

/-- Discounted regret `∑_{t < T} β ^ (T - 1 - t) * (loss(g t, μ, δ t) - loss(g t, μ, u))`
of iterate sequence `delta` against comparator `u` with discount factor `β` and quadratic
regularization parameter `μ`. -/
noncomputable def quadRegDiscountedRegret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (T : ℕ) (delta g : ℕ → E) (μ : ℝ) (u : E) : ℝ :=
  ∑ t ∈ Finset.range T,
    β ^ (T - 1 - t) * (quadRegLinearLoss (g t) μ (delta t) - quadRegLinearLoss (g t) μ u)

/-- Definitional unfolding of `Optimization.quadRegDiscountedRegret`. -/
theorem quadRegDiscountedRegret_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (T : ℕ) (delta g : ℕ → E) (μ : ℝ) (u : E) :
    quadRegDiscountedRegret β T delta g μ u =
      ∑ t ∈ Finset.range T,
        β ^ (T - 1 - t) * (quadRegLinearLoss (g t) μ (delta t) - quadRegLinearLoss (g t) μ u) :=
  rfl

/-- Over horizon `0`, quadratically regularized discounted regret vanishes. -/
@[simp, grind =]
theorem quadRegDiscountedRegret_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (delta g : ℕ → E) (μ : ℝ) (u : E) :
    quadRegDiscountedRegret β 0 delta g μ u = 0 := by
  simp [quadRegDiscountedRegret_def]

/-- One-step discount recursion for `Optimization.quadRegDiscountedRegret`:
`quadRegDiscountedRegret β (T + 1) delta g μ u = β * quadRegDiscountedRegret β T delta g μ u +
(quadRegLinearLoss (g T) μ (delta T) - quadRegLinearLoss (g T) μ u)`. -/
@[simp, grind =]
theorem quadRegDiscountedRegret_succ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (T : ℕ) (delta g : ℕ → E) (μ : ℝ) (u : E) :
    quadRegDiscountedRegret β (T + 1) delta g μ u =
      β * quadRegDiscountedRegret β T delta g μ u +
        (quadRegLinearLoss (g T) μ (delta T) - quadRegLinearLoss (g T) μ u) := by
  rw [quadRegDiscountedRegret_def, Finset.sum_range_succ, quadRegDiscountedRegret_def,
    Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  have hexp : T - t = (T - 1 - t) + 1 := by omega
  rw [hexp, pow_succ']
  ring

end CausalOnlineLearners

/-! ### Composite Discounted Online Mirror Descent (OMD) -/

section CompositeDiscountedOMD

/-- Action rule for composite discounted OMD with discount factor `β`, step size `η`, and
quadratic regularization `μ`. -/
noncomputable def discountedOMDAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β η μ : ℝ) : (t : ℕ) → (Fin t → E) → E
  | 0, _ => 0
  | t + 1, hist =>
      (β / (1 + η * μ)) •
        (discountedOMDAction β η μ t (fun i : Fin t ↦ hist i.castSucc) -
          η • hist ⟨t, Nat.lt_succ_self t⟩)

/-- Definitional unfolding of `Optimization.discountedOMDAction` at round `0`. -/
@[simp, grind =]
theorem discountedOMDAction_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β η μ : ℝ) (hist : Fin 0 → E) :
    discountedOMDAction β η μ 0 hist = 0 :=
  rfl

/-- Definitional unfolding of `Optimization.discountedOMDAction` at round `t + 1`. -/
@[simp, grind =]
theorem discountedOMDAction_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β η μ : ℝ) (t : ℕ) (hist : Fin (t + 1) → E) :
    discountedOMDAction β η μ (t + 1) hist =
      (β / (1 + η * μ)) •
        (discountedOMDAction β η μ t (fun i : Fin t ↦ hist i.castSucc) -
          η • hist ⟨t, Nat.lt_succ_self t⟩) :=
  rfl

/-- Composite discounted online mirror descent (`discountedOMD`) causal learner. -/
noncomputable def discountedOMD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β η μ : ℝ) : OnlineLearner E :=
  ⟨discountedOMDAction β η μ⟩

/-- Definitional unfolding of `Optimization.discountedOMD`. -/
theorem discountedOMD_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β η μ : ℝ) :
    discountedOMD (E := E) β η μ = ⟨discountedOMDAction β η μ⟩ :=
  rfl

/-- Action projection of `Optimization.discountedOMD`. -/
@[simp, grind =]
theorem discountedOMD_action (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β η μ : ℝ) :
    (discountedOMD (E := E) β η μ).action = discountedOMDAction β η μ :=
  rfl

/-- Initial iterate of composite discounted OMD is `0`. -/
@[simp, grind =]
theorem onlineRollout_discountedOMD_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β η μ : ℝ) (g : ℕ → E) :
    onlineRollout (discountedOMD β η μ) g 0 = 0 :=
  rfl

/-- One-step update recurrence for composite discounted OMD:
`δ_{t+1} = (β / (1 + η * μ)) • (δ_t - η • g_t)`. -/
@[simp, grind =]
theorem onlineRollout_discountedOMD_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β η μ : ℝ) (g : ℕ → E) (t : ℕ) :
    onlineRollout (discountedOMD β η μ) g (t + 1) =
      (β / (1 + η * μ)) • (onlineRollout (discountedOMD β η μ) g t - η • g t) :=
  rfl

/-- When `η = 0`, the composite discounted OMD rollout vanishes identically at all rounds. -/
theorem onlineRollout_discountedOMD_eta_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β μ : ℝ) (g : ℕ → E) (t : ℕ) :
    onlineRollout (discountedOMD β 0 μ) g t = 0 := by
  induction t with
  | zero => rw [onlineRollout_discountedOMD_zero]
  | succ t ih =>
    rw [onlineRollout_discountedOMD_succ, ih]
    simp only [zero_smul, sub_zero, smul_zero]

private lemma discountedOMD_grad_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β η μ : ℝ} (hβ : β ≠ 0) (hη : η ≠ 0) (h1ημ : 1 + η * μ ≠ 0) (g : ℕ → E) (t : ℕ) :
    let δ := onlineRollout (discountedOMD β η μ) g
    g t = (1 / η) • δ t - ((1 + η * μ) / (β * η)) • δ (t + 1) := by
  intro δ
  have hsucc : δ (t + 1) = (β / (1 + η * μ)) • (δ t - η • g t) :=
    onlineRollout_discountedOMD_succ β η μ g t
  have hmul : ((1 + η * μ) / β) • δ (t + 1) = δ t - η • g t := by
    rw [hsucc, smul_smul]
    have hcoeff : ((1 + η * μ) / β) * (β / (1 + η * μ)) = 1 := by field_simp
    rw [hcoeff, one_smul]
  have hηg : η • g t = δ t - ((1 + η * μ) / β) • δ (t + 1) := by rw [hmul]; abel
  calc
    g t = (1 / η) • (η • g t) := by rw [smul_smul, one_div_mul_cancel hη, one_smul]
    _ = (1 / η) • (δ t - ((1 + η * μ) / β) • δ (t + 1)) := by rw [hηg]
    _ = (1 / η) • δ t - ((1 + η * μ) / (β * η)) • δ (t + 1) := by
      rw [smul_sub, smul_smul]; congr 2; ring

/-- Exact inner-product identity for one step of composite discounted OMD:
expresses `⟪g t, δ t - u⟫_ℝ + (μ / 2) * ‖δ t‖ ^ 2 - (μ / 2) * ‖u‖ ^ 2` in terms of
Lyapunov potential differences and nonpositive residual quadratic terms. -/
theorem discountedOMD_one_step_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β η μ : ℝ} (hβ : β ≠ 0) (hη : η ≠ 0) (h1ημ : 1 + η * μ ≠ 0) (g : ℕ → E) (u : E) (t : ℕ) :
    let δ := onlineRollout (discountedOMD β η μ) g
    ⟪g t, δ t - u⟫_ℝ + (μ / 2) * ‖δ t‖ ^ 2 - (μ / 2) * ‖u‖ ^ 2 =
      (1 / (2 * η)) * ‖δ t - u‖ ^ 2 - (1 / (2 * β * η)) * ‖δ (t + 1) - u‖ ^ 2 +
        (μ / 2) * ‖δ t‖ ^ 2 - (β * μ / 2) * ‖δ (t + 1)‖ ^ 2 + (η / 2) * ‖g t‖ ^ 2 +
        ((1 - β) / (2 * β * η)) * ‖u‖ ^ 2 -
        (μ / 2) * ‖(1 / β) • δ (t + 1) - u‖ ^ 2 -
        (((1 - β) + (1 - β ^ 3) * η * μ + η ^ 2 * μ ^ 2) / (2 * β ^ 2 * η)) *
          ‖δ (t + 1)‖ ^ 2 := by
  intro δ
  set x : E := δ t
  set y : E := δ (t + 1)
  have hg : g t = (1 / η) • x - ((1 + η * μ) / (β * η)) • y :=
    discountedOMD_grad_eq hβ hη h1ημ g t
  rw [hg]
  have hxyu : ⟪(1 / η) • x - ((1 + η * μ) / (β * η)) • y, x - u⟫_ℝ =
      (1 / η) * ‖x‖ ^ 2 - (1 / η) * ⟪x, u⟫_ℝ -
        ((1 + η * μ) / (β * η)) * ⟪x, y⟫_ℝ + ((1 + η * μ) / (β * η)) * ⟪y, u⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm y x]
    ring
  have hng : ‖(1 / η) • x - ((1 + η * μ) / (β * η)) • y‖ ^ 2 =
      (1 / η) ^ 2 * ‖x‖ ^ 2 - 2 * ((1 / η) * ((1 + η * μ) / (β * η))) * ⟪x, y⟫_ℝ +
        ((1 + η * μ) / (β * η)) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hnxu : ‖x - u‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real x u
  have hnyu : ‖y - u‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, u⟫_ℝ + ‖u‖ ^ 2 := norm_sub_sq_real y u
  have hnbyu : ‖(1 / β) • y - u‖ ^ 2 =
      (1 / β) ^ 2 * ‖y‖ ^ 2 - 2 * (1 / β) * ⟪y, u⟫_ℝ + ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    ring
  rw [hxyu, hng, hnxu, hnyu, hnbyu]
  field_simp
  ring

private lemma discountedOMD_one_step_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β η μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hμ : 0 ≤ μ) (hη : 0 < η)
    (g : ℕ → E) (u : E) (t : ℕ) :
    let δ := onlineRollout (discountedOMD β η μ) g
    quadRegLinearLoss (g t) μ (δ t) - quadRegLinearLoss (g t) μ u ≤
      ((1 / (2 * η)) * ‖δ t - u‖ ^ 2 - (1 / (2 * β * η)) * ‖δ (t + 1) - u‖ ^ 2) +
        ((μ / 2) * ‖δ t‖ ^ 2 - (μ / (2 * β)) * ‖δ (t + 1)‖ ^ 2) +
        (η / 2) * ‖g t‖ ^ 2 + ((1 - β) / (2 * β * η)) * ‖u‖ ^ 2 := by
  intro δ
  have h1ημ : 1 + η * μ ≠ 0 := by positivity
  have hid := discountedOMD_one_step_eq hβ0.ne' hη.ne' h1ημ g u t
  dsimp only at hid
  have hterm1 : 0 ≤ (μ / 2) * ‖(1 / β) • δ (t + 1) - u‖ ^ 2 := by positivity
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hterm2 : 0 ≤
      (((1 - β) + (1 - β) * η * μ + η ^ 2 * μ ^ 2) / (2 * β ^ 2 * η)) * ‖δ (t + 1)‖ ^ 2 := by
    positivity
  have hdecomp :
      (β * μ / 2) * ‖δ (t + 1)‖ ^ 2 +
          (((1 - β) + (1 - β ^ 3) * η * μ + η ^ 2 * μ ^ 2) / (2 * β ^ 2 * η)) *
            ‖δ (t + 1)‖ ^ 2 =
        (μ / (2 * β)) * ‖δ (t + 1)‖ ^ 2 +
          (((1 - β) + (1 - β) * η * μ + η ^ 2 * μ ^ 2) / (2 * β ^ 2 * η)) *
            ‖δ (t + 1)‖ ^ 2 := by
    have hβne : β ≠ 0 := hβ0.ne'
    have hηne : η ≠ 0 := hη.ne'
    field_simp
    ring
  rw [quadRegLinearLoss_sub]
  linarith

private lemma sum_discounted_inv_telescope {β : ℝ} (hβ : β ≠ 0) (K : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.range (K + 1), β ^ (K - t) * (f t - (1 / β) * f (t + 1)) =
      β ^ K * f 0 - (1 / β) * f (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hhead :
        ∑ t ∈ Finset.range (K + 1),
            β ^ (K + 1 - t) * (f t - (1 / β) * f (t + 1)) =
          β * ∑ t ∈ Finset.range (K + 1),
            β ^ (K - t) * (f t - (1 / β) * f (t + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htK : t < K + 1 := Finset.mem_range.mp ht
      have hexp : K + 1 - t = (K - t) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hhead, ih, pow_succ']
    field_simp
    ring

private lemma sum_range_pow_reflect_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ (T - 1 - t) ≤ 1 / (1 - β) := by
  have hrefl : ∑ t ∈ Finset.range T, β ^ (T - 1 - t) = ∑ k ∈ Finset.range T, β ^ k := by
    cases T with
    | zero => simp
    | succ K => simpa using Finset.sum_range_reflect (fun k ↦ β ^ k) (K + 1)
  rw [hrefl, geom_sum_eq hβ1.ne]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hβ1' : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1.ne
  have hpow_nn : 0 ≤ β ^ T := pow_nonneg hβ0 T
  have heq : (β ^ T - 1) / (β - 1) = (1 - β ^ T) / (1 - β) := by field_simp; ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) h1β.le

/-- **Pointwise discounted regret bound for composite discounted OMD**:
for `0 < β < 1`, `0 ≤ μ`, `0 < η`, and `1 ≤ T`,
`quadRegDiscountedRegret β T (onlineRollout (discountedOMD β η μ) g) g μ u ≤
(1 / (2 * β * η)) * ‖u‖ ^ 2 + (η / 2) * ∑ t ∈ Finset.range T, β ^ (T - 1 - t) * ‖g t‖ ^ 2`. -/
theorem discountedOMD_discountedRegret_le_of_pos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β η μ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hμ : 0 ≤ μ) (hη : 0 < η)
    {T : ℕ} (hT : 1 ≤ T) (g : ℕ → E) (u : E) :
    quadRegDiscountedRegret β T (onlineRollout (discountedOMD β η μ) g) g μ u ≤
      (1 / (2 * β * η)) * ‖u‖ ^ 2 +
        (η / 2) * ∑ t ∈ Finset.range T, β ^ (T - 1 - t) * ‖g t‖ ^ 2 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  set δ := onlineRollout (discountedOMD β η μ) g
  rw [quadRegDiscountedRegret_def]
  have hstep : ∀ t ∈ Finset.range (K + 1),
      β ^ (K + 1 - 1 - t) * (quadRegLinearLoss (g t) μ (δ t) - quadRegLinearLoss (g t) μ u) ≤
        β ^ (K - t) * (‖δ t - u‖ ^ 2 - (1 / β) * ‖δ (t + 1) - u‖ ^ 2) / (2 * η) +
          β ^ (K - t) * (‖δ t‖ ^ 2 - (1 / β) * ‖δ (t + 1)‖ ^ 2) * (μ / 2) +
          (η / 2) * (β ^ (K + 1 - 1 - t) * ‖g t‖ ^ 2) +
          ((1 - β) / (2 * β * η)) * ‖u‖ ^ 2 * β ^ (K - t) := by
    intro t _
    have hone := discountedOMD_one_step_le hβ0 hβ1 hμ hη g u t
    dsimp only at hone
    have hpow_nn : 0 ≤ β ^ (K - t) := pow_nonneg hβ0.le _
    have hmul := mul_le_mul_of_nonneg_left hone hpow_nn
    simp only [Nat.add_sub_cancel]
    calc
      β ^ (K - t) * (quadRegLinearLoss (g t) μ (δ t) - quadRegLinearLoss (g t) μ u)
          ≤ β ^ (K - t) *
              (((1 / (2 * η)) * ‖δ t - u‖ ^ 2 - (1 / (2 * β * η)) * ‖δ (t + 1) - u‖ ^ 2) +
                ((μ / 2) * ‖δ t‖ ^ 2 - (μ / (2 * β)) * ‖δ (t + 1)‖ ^ 2) +
                (η / 2) * ‖g t‖ ^ 2 + ((1 - β) / (2 * β * η)) * ‖u‖ ^ 2) := hmul
      _ = β ^ (K - t) * (‖δ t - u‖ ^ 2 - (1 / β) * ‖δ (t + 1) - u‖ ^ 2) / (2 * η) +
            β ^ (K - t) * (‖δ t‖ ^ 2 - (1 / β) * ‖δ (t + 1)‖ ^ 2) * (μ / 2) +
            (η / 2) * (β ^ (K - t) * ‖g t‖ ^ 2) +
            ((1 - β) / (2 * β * η)) * ‖u‖ ^ 2 * β ^ (K - t) := by
        ring
  have hsum_le := Finset.sum_le_sum hstep
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum]
    at hsum_le
  rw [sum_discounted_inv_telescope hβ0.ne' K (fun t ↦ ‖δ t - u‖ ^ 2),
    sum_discounted_inv_telescope hβ0.ne' K (fun t ↦ ‖δ t‖ ^ 2)] at hsum_le
  have hδ0 : δ 0 = 0 := onlineRollout_discountedOMD_zero β η μ g
  simp only [hδ0, norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_sub] at hsum_le
  have hgeom : ∑ t ∈ Finset.range (K + 1), β ^ (K - t) = (1 - β ^ (K + 1)) / (1 - β) := by
    have hrefl : ∑ t ∈ Finset.range (K + 1), β ^ (K - t) = ∑ k ∈ Finset.range (K + 1), β ^ k := by
      simpa using Finset.sum_range_reflect (fun k ↦ β ^ k) (K + 1)
    rw [hrefl, geom_sum_eq hβ1.ne]
    have hβ1' : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1.ne
    field_simp
    ring
  rw [hgeom] at hsum_le
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hcomb :
      (β ^ K * ‖u‖ ^ 2 - (1 / β) * ‖δ (K + 1) - u‖ ^ 2) / (2 * η) +
        ((1 - β) / (2 * β * η)) * ‖u‖ ^ 2 * ((1 - β ^ (K + 1)) / (1 - β)) =
        (1 / (2 * β * η)) * ‖u‖ ^ 2 - (1 / (2 * β * η)) * ‖δ (K + 1) - u‖ ^ 2 := by
    field_simp
    ring
  have hdrop1 : 0 ≤ (1 / (2 * β * η)) * ‖δ (K + 1) - u‖ ^ 2 := by positivity
  have hdrop2 : 0 ≤ (1 / β) * ‖δ (K + 1)‖ ^ 2 * (μ / 2) := by positivity
  linarith

private lemma integrable_finset_range_mul {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (T : ℕ) (c : ℕ → ℝ) (f : ℕ → Ω → ℝ) (hf : ∀ t < T, Integrable (f t) μP) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, c t * f t ω) μP := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)).add
      ((hf T (Nat.lt_succ_self T)).const_mul (c T))

private lemma integral_finset_range_mul {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    (T : ℕ) (c : ℕ → ℝ) (f : ℕ → Ω → ℝ) (hf : ∀ t < T, Integrable (f t) μP) :
    (∫ ω, ∑ t ∈ Finset.range T, c t * f t ω ∂μP) =
      ∑ t ∈ Finset.range T, c t * ∫ ω, f t ω ∂μP := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h1 := integrable_finset_range_mul T c f fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)
    have h2 := (hf T (Nat.lt_succ_self T)).const_mul (c T)
    simp only [Finset.sum_range_succ]
    rw [integral_add h1 h2, ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht), integral_const_mul]

/-- **Expected discounted regret bound with bounded random comparator**:
for a probability measure `μP`, `0 < β < 1`, `0 ≤ μ`, `0 ≤ G`, `0 ≤ σ`, `0 < G + σ`, `0 < D`,
`1 ≤ T`, step size `η = (2 / (G + σ)) * D * Real.sqrt (1 - β)`, square-integrable gradients
with `∫ ω, ‖g t ω‖ ^ 2 ∂μP ≤ G ^ 2 + σ ^ 2`, and comparator `‖u ω‖ ≤ D`, the expected discounted
regret of `discountedOMD β η μ` is at most
`2 * D * (G + σ) / (β * Real.sqrt (1 - β)) + (μ / 2) * D ^ 2`. -/
theorem discountedOMD_expected_discountedRegret_le_of_norm_le
    {Ω E : Type*} [MeasurableSpace Ω] {μP : Measure Ω} [IsProbabilityMeasure μP]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β η μ G σ D : ℝ} {T : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hμ : 0 ≤ μ) (hG : 0 ≤ G) (hσ : 0 ≤ σ)
    (hGσ : 0 < G + σ) (hD : 0 < D) (hT : 1 ≤ T)
    (hη : η = (2 / (G + σ)) * D * Real.sqrt (1 - β))
    (g : ℕ → Ω → E)
    (hg_int : ∀ t < T, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μP)
    (hg_bd : ∀ t < T, ∫ ω, ‖g t ω‖ ^ 2 ∂μP ≤ G ^ 2 + σ ^ 2)
    (u : Ω → E)
    (hu_bd : ∀ ω, ‖u ω‖ ≤ D)
    (hreg_int : Integrable (fun ω ↦
      quadRegDiscountedRegret β T
        (fun t ↦ onlineRollout (discountedOMD β η μ) (fun s ↦ g s ω) t)
        (fun t ↦ g t ω) μ (u ω)) μP) :
    ∫ ω, quadRegDiscountedRegret β T
        (fun t ↦ onlineRollout (discountedOMD β η μ) (fun s ↦ g s ω) t)
        (fun t ↦ g t ω) μ (u ω) ∂μP ≤
      2 * D * (G + σ) / (β * Real.sqrt (1 - β)) + (μ / 2) * D ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsqrt : 0 < Real.sqrt (1 - β) := Real.sqrt_pos.mpr h1β
  have hη_pos : 0 < η := by rw [hη]; positivity
  set rhs : Ω → ℝ := fun ω ↦
    (1 / (2 * β * η)) * D ^ 2 +
      (η / 2) * ∑ t ∈ Finset.range T, β ^ (T - 1 - t) * ‖g t ω‖ ^ 2
  have hptw : ∀ ω,
      quadRegDiscountedRegret β T
        (fun t ↦ onlineRollout (discountedOMD β η μ) (fun s ↦ g s ω) t)
        (fun t ↦ g t ω) μ (u ω) ≤ rhs ω := by
    intro ω
    have hreg := discountedOMD_discountedRegret_le_of_pos
      hβ0 hβ1 hμ hη_pos hT (fun t ↦ g t ω) (u ω)
    have hu2 : ‖u ω‖ ^ 2 ≤ D ^ 2 := by
      have hnn : 0 ≤ ‖u ω‖ := norm_nonneg _
      nlinarith [hu_bd ω]
    have hcoeff : 0 ≤ 1 / (2 * β * η) := by positivity
    have hu_term : (1 / (2 * β * η)) * ‖u ω‖ ^ 2 ≤ (1 / (2 * β * η)) * D ^ 2 :=
      mul_le_mul_of_nonneg_left hu2 hcoeff
    dsimp only [rhs]
    linarith
  have hsum_int : Integrable
      (fun ω ↦ ∑ t ∈ Finset.range T, β ^ (T - 1 - t) * ‖g t ω‖ ^ 2) μP :=
    integrable_finset_range_mul T (fun t ↦ β ^ (T - 1 - t)) (fun t ω ↦ ‖g t ω‖ ^ 2) hg_int
  have hrhs_int : Integrable rhs μP := (integrable_const _).add (hsum_int.const_mul _)
  have hint_le : ∫ ω,
      quadRegDiscountedRegret β T
        (fun t ↦ onlineRollout (discountedOMD β η μ) (fun s ↦ g s ω) t)
        (fun t ↦ g t ω) μ (u ω) ∂μP ≤ ∫ ω, rhs ω ∂μP :=
    integral_mono hreg_int hrhs_int hptw
  have hrhs_eq : ∫ ω, rhs ω ∂μP =
      (1 / (2 * β * η)) * D ^ 2 +
        (η / 2) * ∑ t ∈ Finset.range T, β ^ (T - 1 - t) * ∫ ω, ‖g t ω‖ ^ 2 ∂μP := by
    dsimp only [rhs]
    rw [integral_add (integrable_const _) (hsum_int.const_mul _),
      integral_const, smul_eq_mul, integral_const_mul,
      integral_finset_range_mul T (fun t ↦ β ^ (T - 1 - t)) (fun t ω ↦ ‖g t ω‖ ^ 2) hg_int]
    simp [Measure.real, measure_univ]
  have hsum_bd :
      ∑ t ∈ Finset.range T, β ^ (T - 1 - t) * ∫ ω, ‖g t ω‖ ^ 2 ∂μP ≤
        (G ^ 2 + σ ^ 2) / (1 - β) := by
    have h1 :
        ∑ t ∈ Finset.range T, β ^ (T - 1 - t) * ∫ ω, ‖g t ω‖ ^ 2 ∂μP ≤
          (∑ t ∈ Finset.range T, β ^ (T - 1 - t)) * (G ^ 2 + σ ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t ht ↦
        mul_le_mul_of_nonneg_left (hg_bd t (Finset.mem_range.mp ht)) (pow_nonneg hβ0.le _)
    have h2 := mul_le_mul_of_nonneg_right (sum_range_pow_reflect_le hβ0.le hβ1 T)
      (by positivity : 0 ≤ G ^ 2 + σ ^ 2)
    linarith [show (1 / (1 - β)) * (G ^ 2 + σ ^ 2) = (G ^ 2 + σ ^ 2) / (1 - β) by ring]
  have hdiv_sq : (G ^ 2 + σ ^ 2) / (1 - β) ≤ (G + σ) ^ 2 / (1 - β) :=
    div_le_div_of_nonneg_right (by nlinarith) h1β.le
  have hη_half : 0 ≤ η / 2 := by positivity
  have halg :
      (1 / (2 * β * η)) * D ^ 2 + (η / 2) * ((G + σ) ^ 2 / (1 - β)) =
        ((1 / 4 + β) / (β * Real.sqrt (1 - β))) * (D * (G + σ)) := by
    rw [hη]
    have hsq : Real.sqrt (1 - β) ^ 2 = 1 - β := Real.sq_sqrt h1β.le
    field_simp; rw [hsq]; ring
  have hprod_le :
      ((1 / 4 + β) / (β * Real.sqrt (1 - β))) * (D * (G + σ)) ≤
        2 * D * (G + σ) / (β * Real.sqrt (1 - β)) := by
    have hcoeff_le : (1 / 4 + β) / (β * Real.sqrt (1 - β)) ≤ 2 / (β * Real.sqrt (1 - β)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_right hcoeff_le (by positivity)).trans_eq (by ring)
  have hμ_nn : 0 ≤ (μ / 2) * D ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left (hsum_bd.trans hdiv_sq) hη_half]

private lemma ae_forall_lt_eq_zero {Ω E : Type*} [MeasurableSpace Ω] {μP : Measure Ω}
    [NormedAddCommGroup E] (T : ℕ) (g : ℕ → Ω → E)
    (hg_int : ∀ t < T, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μP)
    (hg_zero : ∀ t < T, ∫ ω, ‖g t ω‖ ^ 2 ∂μP = 0) :
    ∀ᵐ ω ∂μP, ∀ t < T, g t ω = 0 := by
  induction T with
  | zero =>
    filter_upwards with ω t ht
    exact absurd ht (Nat.not_lt_zero t)
  | succ T ih =>
    have h1 := ih (fun t ht ↦ hg_int t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hg_zero t (Nat.lt_succ_of_lt ht))
    have hae_sq : (fun ω ↦ ‖g T ω‖ ^ 2) =ᵐ[μP] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg _)
        (hg_int T (Nat.lt_succ_self T))).mp (hg_zero T (Nat.lt_succ_self T))
    filter_upwards [h1, hae_sq] with ω hω1 hω2 t ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · exact hω1 t hlt
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω2)

/-- **Expected discounted regret bound with deterministic comparator**:
for deterministic `u : E`, `0 < β < 1`, `0 ≤ μ`, `0 ≤ G`, `0 ≤ σ`, `1 ≤ T`, and
`η := (2 / (G + σ)) * ‖u‖ * Real.sqrt (1 - β)` (handling `u = 0` and `G + σ = 0` seamlessly),
`∫ ω, quadRegDiscountedRegret β T (fun t ↦ onlineRollout (discountedOMD β η μ) (fun s ↦ g s ω) t)
(fun t ↦ g t ω) μ u ∂μP ≤ 2 * ‖u‖ * (G + σ) / (β * Real.sqrt (1 - β)) + (μ / 2) * ‖u‖ ^ 2`. -/
theorem discountedOMD_expected_discountedRegret_le
    {Ω E : Type*} [MeasurableSpace Ω] {μP : Measure Ω} [IsProbabilityMeasure μP]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β μ G σ : ℝ} {T : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hμ : 0 ≤ μ) (hG : 0 ≤ G) (hσ : 0 ≤ σ) (hT : 1 ≤ T)
    (g : ℕ → Ω → E)
    (hg_int : ∀ t < T, Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μP)
    (hg_bd : ∀ t < T, ∫ ω, ‖g t ω‖ ^ 2 ∂μP ≤ G ^ 2 + σ ^ 2)
    (u : E) :
    let η := (2 / (G + σ)) * ‖u‖ * Real.sqrt (1 - β)
    ∫ ω, quadRegDiscountedRegret β T
        (fun t ↦ onlineRollout (discountedOMD β η μ) (fun s ↦ g s ω) t)
        (fun t ↦ g t ω) μ u ∂μP ≤
      2 * ‖u‖ * (G + σ) / (β * Real.sqrt (1 - β)) + (μ / 2) * ‖u‖ ^ 2 := by
  intro η
  set reg : Ω → ℝ := fun ω ↦
    quadRegDiscountedRegret β T
      (fun t ↦ onlineRollout (discountedOMD β η μ) (fun s ↦ g s ω) t)
      (fun t ↦ g t ω) μ u
  have hrhs_nn :
      0 ≤ 2 * ‖u‖ * (G + σ) / (β * Real.sqrt (1 - β)) + (μ / 2) * ‖u‖ ^ 2 := by
    have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
    positivity
  by_cases hreg : Integrable reg μP
  · by_cases hu0 : u = 0
    · have hzero : ∀ ω, reg ω = 0 := by
        intro ω
        have hη0 : η = 0 := by simp [η, hu0]
        change quadRegDiscountedRegret β T
          (fun t ↦ onlineRollout (discountedOMD β η μ) (fun s ↦ g s ω) t)
          (fun t ↦ g t ω) μ u = 0
        rw [hη0, quadRegDiscountedRegret_def]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        rw [onlineRollout_discountedOMD_eta_zero, hu0, sub_self, mul_zero]
      have hint0 : ∫ ω, reg ω ∂μP = 0 := integral_eq_zero_of_ae (ae_of_all _ hzero)
      rw [hint0]
      exact hrhs_nn
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      by_cases hGσ0 : G + σ = 0
      · have hG0 : G = 0 := by linarith
        have hσ0 : σ = 0 := by linarith
        have hη0 : η = 0 := by simp [η, hGσ0]
        have hg_zero : ∀ t < T, ∫ ω, ‖g t ω‖ ^ 2 ∂μP = 0 := by
          intro t htT
          have hle0 := hg_bd t htT
          rw [hG0, hσ0] at hle0
          have hge0 : 0 ≤ ∫ ω, ‖g t ω‖ ^ 2 ∂μP := integral_nonneg fun ω ↦ sq_nonneg _
          linarith
        have hae := ae_forall_lt_eq_zero T g hg_int hg_zero
        have hle_ae : reg ≤ᵐ[μP] 0 := by
          filter_upwards [hae] with ω hω
          change quadRegDiscountedRegret β T
            (fun t ↦ onlineRollout (discountedOMD β η μ) (fun s ↦ g s ω) t)
            (fun t ↦ g t ω) μ u ≤ 0
          rw [hη0, quadRegDiscountedRegret_def]
          refine Finset.sum_nonpos fun t ht ↦ ?_
          rw [onlineRollout_discountedOMD_eta_zero, hω t (Finset.mem_range.mp ht),
            quadRegLinearLoss_sub]
          simp only [inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero]
          have hpow : 0 ≤ β ^ (T - 1 - t) := pow_nonneg hβ0.le _
          have hμu : 0 ≤ (μ / 2) * ‖u‖ ^ 2 := by positivity
          linarith [mul_nonneg hpow hμu]
        have hint_le : ∫ ω, reg ω ∂μP ≤ 0 := by
          simpa using integral_mono_ae hreg (integrable_zero _ _ _) hle_ae
        exact hint_le.trans hrhs_nn
      · have hGσ_pos : 0 < G + σ := lt_of_le_of_ne (add_nonneg hG hσ) (Ne.symm hGσ0)
        exact discountedOMD_expected_discountedRegret_le_of_norm_le
          hβ0 hβ1 hμ hG hσ hGσ_pos hu_pos hT rfl g hg_int hg_bd (fun _ ↦ u) (fun _ ↦ le_rfl) hreg
  · rw [integral_undef hreg]
    exact hrhs_nn

end CompositeDiscountedOMD

/-! ### Exponential Moving Average (EMA) and Geometric Variance Bounds -/

section ExponentialMovingAverage

/-- Normalized exponential-moving-average weight
`w_n(s) = ((1 - β) / (1 - β ^ (n + 1))) * β ^ (n - s)` at horizon `n` and index `s`. -/
noncomputable def emaWeight (β : ℝ) (n s : ℕ) : ℝ :=
  ((1 - β) / (1 - β ^ (n + 1))) * β ^ (n - s)

/-- Definitional unfolding of `Optimization.emaWeight`. -/
theorem emaWeight_def (β : ℝ) (n s : ℕ) :
    emaWeight β n s = ((1 - β) / (1 - β ^ (n + 1))) * β ^ (n - s) :=
  rfl

/-- Pointwise evaluation of `Optimization.emaWeight`. -/
@[simp, grind =]
theorem emaWeight_apply (β : ℝ) (n s : ℕ) :
    emaWeight β n s = ((1 - β) / (1 - β ^ (n + 1))) * β ^ (n - s) :=
  rfl

/-- Strict positivity of `Optimization.emaWeight` for `0 < β < 1`. -/
theorem emaWeight_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n s : ℕ) :
    0 < emaWeight β n s := by
  rw [emaWeight_def]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1βn : 0 < 1 - β ^ (n + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero n))
  positivity

/-- Nonnegativity of `Optimization.emaWeight` for `0 ≤ β < 1`. -/
theorem emaWeight_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n s : ℕ) :
    0 ≤ emaWeight β n s := by
  rw [emaWeight_def]
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
  have h1βn : 0 ≤ 1 - β ^ (n + 1) := sub_nonneg.mpr (pow_le_one₀ hβ0 hβ1.le)
  positivity

/-- Normalization of `Optimization.emaWeight`:
`∑ s < n + 1, emaWeight β n s = 1` for `0 < β < 1`. -/
theorem sum_emaWeight_eq_one {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    ∑ s ∈ Finset.range (n + 1), emaWeight β n s = 1 := by
  simp only [emaWeight_apply, ← Finset.mul_sum]
  have hrefl : ∑ s ∈ Finset.range (n + 1), β ^ (n - s) = ∑ k ∈ Finset.range (n + 1), β ^ k := by
    simpa using Finset.sum_range_reflect (fun k ↦ β ^ k) (n + 1)
  rw [hrefl, geom_sum_eq hβ1.ne]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hβ1' : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1.ne
  have h1βn : 1 - β ^ (n + 1) ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero n)).ne'
  field_simp
  ring

/-- Exponential moving average iterate
`emaIterate y β n = ∑ s ∈ Finset.range (n + 1), emaWeight β n s • y s`. -/
noncomputable def emaIterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℕ → E) (β : ℝ) (n : ℕ) : E :=
  ∑ s ∈ Finset.range (n + 1), emaWeight β n s • y s

/-- Definitional unfolding of `Optimization.emaIterate`. -/
theorem emaIterate_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℕ → E) (β : ℝ) (n : ℕ) :
    emaIterate y β n = ∑ s ∈ Finset.range (n + 1), emaWeight β n s • y s :=
  rfl

/-- Pointwise evaluation of `Optimization.emaIterate`. -/
@[simp, grind =]
theorem emaIterate_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℕ → E) (β : ℝ) (n : ℕ) :
    emaIterate y β n = ∑ s ∈ Finset.range (n + 1), emaWeight β n s • y s :=
  rfl

/-- Normalized-sum representation of `Optimization.emaIterate`:
`emaIterate y β n =
((1 - β) / (1 - β ^ (n + 1))) • ∑ s ∈ Finset.range (n + 1), β ^ (n - s) • y s`. -/
theorem emaIterate_eq_div_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : ℕ → E) (β : ℝ) (n : ℕ) :
    emaIterate y β n =
      ((1 - β) / (1 - β ^ (n + 1))) • ∑ s ∈ Finset.range (n + 1), β ^ (n - s) • y s := by
  rw [emaIterate_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [emaWeight_apply, mul_smul]

private lemma sum_emaWeight_inner_sub_emaIterate_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (y : ℕ → E) (z : E) :
    ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ⟪y s - emaIterate y β n, z⟫_ℝ = 0 := by
  have h1 :
      ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ⟪y s - emaIterate y β n, z⟫_ℝ =
        ⟪∑ s ∈ Finset.range (n + 1), emaWeight β n s • (y s - emaIterate y β n), z⟫_ℝ := by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun s _ ↦ (real_inner_smul_left _ _ _).symm
  rw [h1]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sum_emaWeight_eq_one hβ0 hβ1 n, one_smul, ← emaIterate_def, sub_self, inner_zero_left]

private lemma sum_emaWeight_norm_sub_sq_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (y : ℕ → E) (z : E) :
    ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖y s - z‖ ^ 2 =
      ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖y s - emaIterate y β n‖ ^ 2 +
        ‖emaIterate y β n - z‖ ^ 2 := by
  have hdecomp : ∀ s, ‖y s - z‖ ^ 2 =
      ‖y s - emaIterate y β n‖ ^ 2 +
        2 * ⟪y s - emaIterate y β n, emaIterate y β n - z⟫_ℝ +
        ‖emaIterate y β n - z‖ ^ 2 := fun s ↦ by
    have hvec : y s - z = (y s - emaIterate y β n) + (emaIterate y β n - z) := by abel
    rw [hvec, norm_add_sq_real]
  simp_rw [hdecomp, mul_add, Finset.sum_add_distrib]
  have hcross :
      ∑ s ∈ Finset.range (n + 1),
          emaWeight β n s * (2 * ⟪y s - emaIterate y β n, emaIterate y β n - z⟫_ℝ) = 0 := by
    have hmul :
        ∑ s ∈ Finset.range (n + 1),
            emaWeight β n s * (2 * ⟪y s - emaIterate y β n, emaIterate y β n - z⟫_ℝ) =
          2 * ∑ s ∈ Finset.range (n + 1),
            emaWeight β n s * ⟪y s - emaIterate y β n, emaIterate y β n - z⟫_ℝ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hmul, sum_emaWeight_inner_sub_emaIterate_eq_zero hβ0 hβ1 n y, mul_zero]
  have hconst :
      ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖emaIterate y β n - z‖ ^ 2 =
        ‖emaIterate y β n - z‖ ^ 2 := by
    rw [← Finset.sum_mul, sum_emaWeight_eq_one hβ0 hβ1 n, one_mul]
  rw [hcross, add_zero, hconst]

/-- **EMA variance perturbation decomposition**:
for `0 < β < 1` and sequences `x y : ℕ → E`,
`∑ s < n + 1, emaWeight β n s * ‖y s - emaIterate y β n‖ ^ 2 ≤
2 * ∑ s < n + 1, emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 +
2 * ∑ s < n + 1, emaWeight β n s * ‖y s - x s‖ ^ 2`. -/
theorem emaVariance_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (x y : ℕ → E) :
    ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖y s - emaIterate y β n‖ ^ 2 ≤
      2 * ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 +
        2 * ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖y s - x s‖ ^ 2 := by
  have hbias :
      ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖y s - emaIterate y β n‖ ^ 2 ≤
        ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖y s - emaIterate x β n‖ ^ 2 := by
    have hid := sum_emaWeight_norm_sub_sq_eq hβ0 hβ1 n y (emaIterate x β n)
    linarith [sq_nonneg ‖emaIterate y β n - emaIterate x β n‖]
  have htri :
      ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖y s - emaIterate x β n‖ ^ 2 ≤
        2 * ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 +
          2 * ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖y s - x s‖ ^ 2 := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hw : 0 ≤ emaWeight β n s := (emaWeight_pos hβ0 hβ1 n s).le
    have hvec : y s - emaIterate x β n = (x s - emaIterate x β n) + (y s - x s) := by abel
    have hnorm : ‖y s - emaIterate x β n‖ ≤ ‖x s - emaIterate x β n‖ + ‖y s - x s‖ := by
      rw [hvec]; exact norm_add_le _ _
    have hsq : ‖y s - emaIterate x β n‖ ^ 2 ≤
        2 * ‖x s - emaIterate x β n‖ ^ 2 + 2 * ‖y s - x s‖ ^ 2 := by
      have h1 : ‖y s - emaIterate x β n‖ ^ 2 ≤
          (‖x s - emaIterate x β n‖ + ‖y s - x s‖) ^ 2 := by
        nlinarith [norm_nonneg (y s - emaIterate x β n),
          norm_nonneg (x s - emaIterate x β n), norm_nonneg (y s - x s)]
      linarith [two_mul_le_add_sq ‖x s - emaIterate x β n‖ ‖y s - x s‖]
    linarith [mul_le_mul_of_nonneg_left hsq hw]
  exact hbias.trans htri

private lemma double_sum_range_eq_two_mul_lower (m : ℕ) (g : ℕ → ℕ → ℝ)
    (hsym : ∀ i j, g i j = g j i) (hdiag : ∀ i, g i i = 0) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, g i j =
      2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, g i j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (m + 1), g i j =
          (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, g i j) +
            ∑ i ∈ Finset.range m, g m i := by
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib, hsym _ m]
    have hlast : ∑ j ∈ Finset.range (m + 1), g m j = ∑ j ∈ Finset.range m, g m j := by
      rw [Finset.sum_range_succ, hdiag m, add_zero]
    rw [hsplit, hlast, ih, Finset.sum_range_succ]
    ring

private lemma emaVariance_eq_double_sum_lower
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (x : ℕ → E) :
    ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i,
        emaWeight β n i * emaWeight β n j * ‖x i - x j‖ ^ 2 := by
  set w := emaWeight β n
  set xbar := emaIterate x β n
  have hdouble :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          w i * w j * ‖x i - x j‖ ^ 2 =
        2 * ∑ s ∈ Finset.range (n + 1), w s * ‖x s - xbar‖ ^ 2 := by
    have h1 : ∀ i,
        ∑ j ∈ Finset.range (n + 1), w i * w j * ‖x i - x j‖ ^ 2 =
          w i * ‖x i - xbar‖ ^ 2 + w i * ∑ j ∈ Finset.range (n + 1), w j * ‖x j - xbar‖ ^ 2 := by
      intro i
      have hterm : ∀ j, w i * w j * ‖x i - x j‖ ^ 2 =
          (w i * ‖x i - xbar‖ ^ 2) * w j + w i * (w j * ‖x j - xbar‖ ^ 2) -
            2 * w i * (w j * ⟪x i - xbar, x j - xbar⟫_ℝ) := fun j ↦ by
        have hvec : x i - x j = (x i - xbar) - (x j - xbar) := by abel
        rw [hvec, norm_sub_sq_real]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_emaWeight_eq_one hβ0 hβ1 n, mul_one]
      have hcross : ∑ j ∈ Finset.range (n + 1), w j * ⟪x i - xbar, x j - xbar⟫_ℝ = 0 := by
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
          (sum_emaWeight_inner_sub_emaIterate_eq_zero hβ0 hβ1 n x (x i - xbar))
        rw [real_inner_comm]
      rw [hcross, mul_zero, sub_zero]
    simp_rw [h1, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, sum_emaWeight_eq_one hβ0 hβ1 n, one_mul]
    ring
  have hsym :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          w i * w j * ‖x i - x j‖ ^ 2 =
        2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i,
          w i * w j * ‖x i - x j‖ ^ 2 := by
    refine double_sum_range_eq_two_mul_lower (n + 1)
      (fun i j ↦ w i * w j * ‖x i - x j‖ ^ 2) ?_ ?_
    · intro i j; rw [norm_sub_rev]; ring
    · intro i; rw [sub_self, norm_zero]; norm_num
  linarith

private lemma sum_Ico_sub_eq_sub {E : Type*} [AddCommGroup E] (x : ℕ → E) {j i : ℕ}
    (hji : j ≤ i) :
    ∑ t ∈ Finset.Ico j i, (x (t + 1) - x t) = x i - x j := by
  induction i, hji using Nat.le_induction with
  | base => simp
  | succ i hji ih => rw [Finset.sum_Ico_succ_top hji, ih]; abel

private lemma norm_sub_sq_le_card_mul_sum_Ico {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) {j i : ℕ} (hji : j ≤ i) :
    ‖x i - x j‖ ^ 2 ≤
      ((i : ℝ) - j) * ∑ t ∈ Finset.Ico j i, ‖x (t + 1) - x t‖ ^ 2 := by
  rw [← sum_Ico_sub_eq_sub x hji]
  have htri : ‖∑ t ∈ Finset.Ico j i, (x (t + 1) - x t)‖ ≤
      ∑ t ∈ Finset.Ico j i, ‖x (t + 1) - x t‖ :=
    norm_sum_le _ _
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Ico j i, ‖x (t + 1) - x t‖ :=
    Finset.sum_nonneg fun t _ ↦ norm_nonneg _
  have hsq_le : ‖∑ t ∈ Finset.Ico j i, (x (t + 1) - x t)‖ ^ 2 ≤
      (∑ t ∈ Finset.Ico j i, ‖x (t + 1) - x t‖) ^ 2 :=
    by nlinarith [norm_nonneg (∑ t ∈ Finset.Ico j i, (x (t + 1) - x t))]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico j i) (f := fun t ↦ ‖x (t + 1) - x t‖)
  have hcard : ((Finset.Ico j i).card : ℝ) = (i : ℝ) - j := by
    rw [Nat.card_Ico, Nat.cast_sub hji]
  rw [hcard] at hcs
  exact hsq_le.trans hcs

private lemma double_sum_range_Ico_eq (m : ℕ) (G : ℕ → ℕ → ℝ) :
    ∑ j ∈ Finset.range m, ∑ t ∈ Finset.Ico j m, G j t =
      ∑ t ∈ Finset.range m, ∑ j ∈ Finset.range (t + 1), G j t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.Ico_succ_singleton, Finset.sum_singleton]
    have hL :
        ∑ j ∈ Finset.range m, ∑ t ∈ Finset.Ico j (m + 1), G j t =
          (∑ j ∈ Finset.range m, ∑ t ∈ Finset.Ico j m, G j t) +
            ∑ j ∈ Finset.range m, G j m := by
      have hterm : ∀ j ∈ Finset.range m,
          ∑ t ∈ Finset.Ico j (m + 1), G j t = (∑ t ∈ Finset.Ico j m, G j t) + G j m :=
        fun j hj ↦ Finset.sum_Ico_succ_top (Finset.mem_range.mp hj).le (G j)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [hL, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma triple_sum_swap_Ico (n : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i, ∑ t ∈ Finset.Ico j i, F i j t =
      ∑ t ∈ Finset.range (n + 1),
        ∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1), F i j t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hR :
        ∑ t ∈ Finset.range (n + 2),
            ∑ i ∈ Finset.Ico (t + 1) (n + 2), ∑ j ∈ Finset.range (t + 1), F i j t =
          (∑ t ∈ Finset.range (n + 1),
              ∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1), F i j t) +
            ∑ t ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (t + 1), F (n + 1) j t := by
      rw [Finset.sum_range_succ (fun t ↦
        ∑ i ∈ Finset.Ico (t + 1) (n + 2), ∑ j ∈ Finset.range (t + 1), F i j t) (n + 1),
        Finset.Ico_self, Finset.sum_empty, add_zero]
      have hterm : ∀ t ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.Ico (t + 1) (n + 2), ∑ j ∈ Finset.range (t + 1), F i j t =
            (∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1), F i j t) +
              ∑ j ∈ Finset.range (t + 1), F (n + 1) j t :=
        fun t ht ↦ Finset.sum_Ico_succ_top (Finset.mem_range.mp ht)
          (fun i ↦ ∑ j ∈ Finset.range (t + 1), F i j t)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [hR, double_sum_range_Ico_eq (n + 1) (fun j t ↦ F (n + 1) j t)]

/-- **Pairwise difference variance bound for exponential moving averages**:
for `0 < β < 1`, `n : ℕ`, and `x : ℕ → E`,
`∑ s < n + 1, emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 ≤
2 * ∑ t < n + 1, (∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1),
emaWeight β n i * emaWeight β n j * (i - j)) * ‖x (t + 1) - x t‖ ^ 2`. -/
theorem emaVariance_pair_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (x : ℕ → E) :
    ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 ≤
      2 * ∑ t ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1),
          emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) *
          ‖x (t + 1) - x t‖ ^ 2 := by
  rw [emaVariance_eq_double_sum_lower hβ0 hβ1 n x]
  have hle :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i,
          emaWeight β n i * emaWeight β n j * ‖x i - x j‖ ^ 2 ≤
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i,
          ∑ t ∈ Finset.Ico j i,
            (emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) *
              ‖x (t + 1) - x t‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hji : j ≤ i := (Finset.mem_range.mp hj).le
    have hmul := mul_le_mul_of_nonneg_left (norm_sub_sq_le_card_mul_sum_Ico x hji)
      (mul_nonneg (emaWeight_pos hβ0 hβ1 n i).le (emaWeight_pos hβ0 hβ1 n j).le)
    rw [← mul_assoc, Finset.mul_sum] at hmul
    exact hmul.trans_eq (Finset.sum_congr rfl fun t _ ↦ by ring)
  rw [triple_sum_swap_Ico] at hle
  have hsum_eq :
      ∑ t ∈ Finset.range (n + 1),
          ∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1),
            (emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) *
              ‖x (t + 1) - x t‖ ^ 2 =
        ∑ t ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1),
            emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) *
            ‖x (t + 1) - x t‖ ^ 2 :=
    Finset.sum_congr rfl fun t _ ↦ by simp_rw [← Finset.sum_mul]
  rw [hsum_eq] at hle
  have hnn :
      0 ≤ ∑ t ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1),
          emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) *
          ‖x (t + 1) - x t‖ ^ 2 := by
    refine Finset.sum_nonneg fun t _ ↦ mul_nonneg ?_ (sq_nonneg _)
    refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hij : (j : ℝ) ≤ i :=
      Nat.cast_le.mpr (by have := (Finset.mem_Ico.mp hi).1; have := Finset.mem_range.mp hj; omega)
    exact mul_nonneg (mul_nonneg (emaWeight_pos hβ0 hβ1 n i).le
      (emaWeight_pos hβ0 hβ1 n j).le) (sub_nonneg.mpr hij)
  linarith

/-- Backward-difference indexing variant of `Optimization.emaVariance_pair_bound`:
`∑ s < n + 1, emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 ≤
2 * ∑ t < n + 1, (∑ i ∈ Finset.Ico t (n + 1), ∑ j ∈ Finset.range t,
emaWeight β n i * emaWeight β n j * (i - j)) * ‖x t - x (t - 1)‖ ^ 2`. -/
theorem emaVariance_pair_bound_pred {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (x : ℕ → E) :
    ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 ≤
      2 * ∑ t ∈ Finset.range (n + 1),
        (∑ i ∈ Finset.Ico t (n + 1), ∑ j ∈ Finset.range t,
          emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) *
          ‖x t - x (t - 1)‖ ^ 2 := by
  have hbase := emaVariance_pair_bound hβ0 hβ1 n x
  have hshift :
      ∑ t ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1),
            emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) *
            ‖x (t + 1) - x t‖ ^ 2 =
        ∑ t ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.Ico t (n + 1), ∑ j ∈ Finset.range t,
            emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) *
            ‖x t - x (t - 1)‖ ^ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp
  rwa [hshift] at hbase

private lemma one_sub_mul_sum_succ_mul_pow (β : ℝ) (t : ℕ) :
    (1 - β) * ∑ m ∈ Finset.range t, ((m : ℝ) + 1) * β ^ m =
      ∑ m ∈ Finset.range t, β ^ m - (t : ℝ) * β ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
      pow_succ']
    generalize ∑ m ∈ Finset.range t, β ^ m = S
    ring

private lemma one_sub_mul_sum_Ico_pow_sub (β : ℝ) {t n : ℕ} (htn : t ≤ n) :
    (1 - β) * ∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i) * ((i : ℝ) - t) =
      ((n - t : ℕ) : ℝ) - β * ∑ k ∈ Finset.range (n - t), β ^ k := by
  have hbij :
      ∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i) * ((i : ℝ) - t) =
        ∑ k ∈ Finset.range (n - t), (((n - t : ℕ) : ℝ) - k) * β ^ k := by
    have hdrop :
        ∑ k ∈ Finset.range (n - t + 1), (((n - t : ℕ) : ℝ) - k) * β ^ k =
          ∑ k ∈ Finset.range (n - t), (((n - t : ℕ) : ℝ) - k) * β ^ k := by
      rw [Finset.sum_range_succ]; simp
    rw [← hdrop]
    refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_Ico.mp hi₁).2; have h2 := (Finset.mem_Ico.mp hi₂).2; omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨n - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hi' := Finset.mem_Ico.mp hi
      have h1 : ((i : ℝ) - t) = ((n - t : ℕ) : ℝ) - ((n - i : ℕ) : ℝ) := by
        rw [Nat.cast_sub htn, Nat.cast_sub (by omega)]; ring
      rw [h1]; ring
  rw [hbij]
  have hgeom_id : ∀ m : ℕ, (1 - β) * ∑ k ∈ Finset.range m, β ^ k = 1 - β ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
  induction (n - t) with
  | zero => simp
  | succ m ih =>
    have hstep :
        ∑ k ∈ Finset.range (m + 1), (((m + 1 : ℕ) : ℝ) - k) * β ^ k =
          (∑ k ∈ Finset.range m, ((m : ℝ) - k) * β ^ k) + ∑ k ∈ Finset.range (m + 1), β ^ k := by
      have h0 :
          ∑ k ∈ Finset.range (m + 1), ((m : ℝ) - k) * β ^ k =
            ∑ k ∈ Finset.range m, ((m : ℝ) - k) * β ^ k := by
        rw [Finset.sum_range_succ]; simp
      rw [← h0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.cast_add, Nat.cast_one]; ring
    rw [hstep, mul_add, ih, hgeom_id (m + 1), Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
      pow_succ']
    generalize ∑ k ∈ Finset.range m, β ^ k = S
    ring

/-- **Geometric double-sum bound for EMA weights**:
for `0 < β < 1` and `t ≤ n`,
`∑ i ∈ Finset.Ico t (n + 1), ∑ j ∈ Finset.range t, emaWeight β n i * emaWeight β n j * (i - j) ≤
((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) / (1 - β ^ (n + 1))`. -/
theorem geomDoubleSum_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {t n : ℕ} (htn : t ≤ n) :
    ∑ i ∈ Finset.Ico t (n + 1), ∑ j ∈ Finset.range t,
        emaWeight β n i * emaWeight β n j * ((i : ℝ) - j) ≤
      ((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) / (1 - β ^ (n + 1)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have h1βn : 0 < 1 - β ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero n))
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero, Nat.sub_zero]
    exact div_nonneg (by positivity) h1βn.le
  obtain ⟨S_t, hSt_eq⟩ : ∃ x : ℝ, x = ∑ m ∈ Finset.range t, β ^ m := ⟨_, rfl⟩
  obtain ⟨S_nt, hSnt_eq⟩ : ∃ x : ℝ, x = ∑ k ∈ Finset.range (n - t), β ^ k := ⟨_, rfl⟩
  have hSt_id : (1 - β) * S_t = 1 - β ^ t := by
    have hβ1' : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1.ne; have h1β' : 1 - β ≠ 0 := h1β.ne'
    rw [hSt_eq, geom_sum_eq hβ1.ne]; field_simp; ring
  have hSnt_id : (1 - β) * (S_nt + β ^ (n - t)) = 1 - β ^ (n - t + 1) := by
    have hβ1' : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1.ne; have h1β' : 1 - β ≠ 0 := h1β.ne'
    rw [hSnt_eq, geom_sum_eq hβ1.ne, pow_succ']; field_simp; ring
  have hIco_sum : ∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i) = S_nt + β ^ (n - t) := by
    have hbij :
        ∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i) = ∑ k ∈ Finset.range (n - t + 1), β ^ k := by
      refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (Finset.mem_Ico.mp hi₁).2; have h2 := (Finset.mem_Ico.mp hi₂).2; omega
      · intro k hk; exact ⟨n - k, Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hk; omega,
          by have := Finset.mem_range.mp hk; omega⟩, by have := Finset.mem_range.mp hk; omega⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_range_succ, ← hSnt_eq]
  have hIco_mul :
      (1 - β) * ∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i) * ((i : ℝ) - t) =
        ((n - t : ℕ) : ℝ) - β * S_nt := by
    rw [one_sub_mul_sum_Ico_pow_sub β htn, ← hSnt_eq]
  have hrange_sum : ∑ j ∈ Finset.range t, β ^ (n - j) = β ^ (n - t + 1) * S_t := by
    rw [hSt_eq, ← Finset.sum_range_reflect (fun m ↦ β ^ m) t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjt : j < t := Finset.mem_range.mp hj
    have hexp : n - j = (n - t + 1) + (t - 1 - j) := by omega
    rw [hexp, pow_add]
  have hrange_mul :
      (1 - β) * ∑ j ∈ Finset.range t, β ^ (n - j) * ((t : ℝ) - j) =
        β ^ (n - t + 1) * (S_t - (t : ℝ) * β ^ t) := by
    have hbij :
        ∑ j ∈ Finset.range t, β ^ (n - j) * ((t : ℝ) - j) =
          β ^ (n - t + 1) * ∑ m ∈ Finset.range t, ((m : ℝ) + 1) * β ^ m := by
      rw [← Finset.sum_range_reflect (fun m ↦ ((m : ℝ) + 1) * β ^ m) t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j < t := Finset.mem_range.mp hj
      have hexp : n - j = (n - t + 1) + (t - 1 - j) := by omega
      have hcast : ((t - 1 - j : ℕ) : ℝ) + 1 = (t : ℝ) - j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub ht_pos, Nat.cast_one]; ring
      rw [hexp, pow_add, hcast]; ring
    rw [hbij]
    have hmul :
        (1 - β) * (β ^ (n - t + 1) * ∑ m ∈ Finset.range t, ((m : ℝ) + 1) * β ^ m) =
          β ^ (n - t + 1) * ((1 - β) * ∑ m ∈ Finset.range t, ((m : ℝ) + 1) * β ^ m) := by
      ring
    rw [hmul, one_sub_mul_sum_succ_mul_pow, ← hSt_eq]
  have hdouble :
      (1 - β ^ (n + 1)) ^ 2 *
          (∑ i ∈ Finset.Ico t (n + 1), ∑ j ∈ Finset.range t,
            emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) =
        β ^ (n - t + 1) *
          (((n - t + 1 : ℕ) : ℝ) * (1 - β ^ t) - (1 - β ^ (n - t + 1)) * (t : ℝ) * β ^ t) := by
    have hfactor :
        ∑ i ∈ Finset.Ico t (n + 1), ∑ j ∈ Finset.range t,
            emaWeight β n i * emaWeight β n j * ((i : ℝ) - j) =
          ((1 - β) ^ 2 / (1 - β ^ (n + 1)) ^ 2) *
            ((∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i) * ((i : ℝ) - t)) *
                (∑ j ∈ Finset.range t, β ^ (n - j)) +
              (∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i)) *
                (∑ j ∈ Finset.range t, β ^ (n - j) * ((t : ℝ) - j))) := by
      simp_rw [mul_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [emaWeight_apply, emaWeight_apply]
      have h1βn' : 1 - β ^ (n + 1) ≠ 0 := h1βn.ne'
      field_simp; ring
    rw [hfactor]
    have h1βn' : 1 - β ^ (n + 1) ≠ 0 := h1βn.ne'
    have hcancel :
        (1 - β ^ (n + 1)) ^ 2 *
            (((1 - β) ^ 2 / (1 - β ^ (n + 1)) ^ 2) *
              ((∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i) * ((i : ℝ) - t)) *
                  (∑ j ∈ Finset.range t, β ^ (n - j)) +
                (∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i)) *
                  (∑ j ∈ Finset.range t, β ^ (n - j) * ((t : ℝ) - j)))) =
          ((1 - β) * ∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i) * ((i : ℝ) - t)) *
              ((1 - β) * ∑ j ∈ Finset.range t, β ^ (n - j)) +
            ((1 - β) * ∑ i ∈ Finset.Ico t (n + 1), β ^ (n - i)) *
              ((1 - β) * ∑ j ∈ Finset.range t, β ^ (n - j) * ((t : ℝ) - j)) := by
      field_simp
    rw [hcancel, hIco_mul, hrange_sum, hIco_sum, hrange_mul, hSnt_id]
    have hring1 :
        (((n - t : ℕ) : ℝ) - β * S_nt) * ((1 - β) * (β ^ (n - t + 1) * S_t)) +
            (1 - β ^ (n - t + 1)) * (β ^ (n - t + 1) * (S_t - (t : ℝ) * β ^ t)) =
          β ^ (n - t + 1) * ((((n - t : ℕ) : ℝ) - β * S_nt) * ((1 - β) * S_t) +
            (1 - β ^ (n - t + 1)) * S_t - (1 - β ^ (n - t + 1)) * (t : ℝ) * β ^ t) := by ring
    have hring2 :
        (((n - t : ℕ) : ℝ) - β * S_nt) * ((1 - β) * S_t) +
            (1 - β) * (S_nt + β ^ (n - t)) * S_t =
          (((n - t : ℕ) : ℝ) + ((1 - β) * S_nt + β ^ (n - t))) * ((1 - β) * S_t) := by ring
    have hSnt_1 : (1 - β) * S_nt + β ^ (n - t) = 1 := by
      have hβ1' : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1.ne; have h1β' : 1 - β ≠ 0 := h1β.ne'
      rw [hSnt_eq, geom_sum_eq hβ1.ne]; field_simp; ring
    have hcast : ((n - t : ℕ) : ℝ) + 1 = ((n - t + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
    rw [hring1, ← hSnt_id, hring2, hSnt_id, hSnt_1, hSt_id, hcast]
  have hle_num :
      β ^ (n - t + 1) *
          (((n - t + 1 : ℕ) : ℝ) * (1 - β ^ t) - (1 - β ^ (n - t + 1)) * (t : ℝ) * β ^ t) ≤
        ((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) * (1 - β ^ (n + 1)) := by
    have hpow_nt2 : β ^ (n - t + 1) ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
    have hpow_t_le : β ^ (n + 1) ≤ β ^ t := pow_le_pow_of_le_one hβ0.le hβ1.le (by omega)
    have h1βt_le : 1 - β ^ t ≤ 1 - β ^ (n + 1) := by linarith
    have hsub_nn : 0 ≤ (1 - β ^ (n - t + 1)) * (t : ℝ) * β ^ t := by positivity
    have h1 : ((n - t + 1 : ℕ) : ℝ) * (1 - β ^ t) ≤ ((n - t + 1 : ℕ) : ℝ) * (1 - β ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left h1βt_le (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left (by linarith :
      ((n - t + 1 : ℕ) : ℝ) * (1 - β ^ t) - (1 - β ^ (n - t + 1)) * (t : ℝ) * β ^ t ≤
        ((n - t + 1 : ℕ) : ℝ) * (1 - β ^ (n + 1))) (pow_nonneg hβ0.le _)).trans_eq (by ring)
  rw [le_div_iff₀ h1βn]
  have hmul_le :
      (1 - β ^ (n + 1)) * ((∑ i ∈ Finset.Ico t (n + 1), ∑ j ∈ Finset.range t,
          emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) * (1 - β ^ (n + 1))) ≤
        (1 - β ^ (n + 1)) * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1)) := by
    have h1 :
        (1 - β ^ (n + 1)) * ((∑ i ∈ Finset.Ico t (n + 1), ∑ j ∈ Finset.range t,
            emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) * (1 - β ^ (n + 1))) =
          (1 - β ^ (n + 1)) ^ 2 * ∑ i ∈ Finset.Ico t (n + 1), ∑ j ∈ Finset.range t,
            emaWeight β n i * emaWeight β n j * ((i : ℝ) - j) := by ring
    rw [h1, hdouble]; exact hle_num.trans_eq (by ring)
  exact le_of_mul_le_mul_left hmul_le h1βn

private lemma one_sub_pow_mul_emaVariance_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) (x : ℕ → E) :
    (1 - β ^ (n + 1)) *
        ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 ≤
      2 * ∑ t ∈ Finset.range n,
        ((n - t : ℕ) : ℝ) * β ^ (n - t) * ‖x (t + 1) - x t‖ ^ 2 := by
  have hpair := emaVariance_pair_bound hβ0 hβ1 n x
  have h1βn : 0 < 1 - β ^ (n + 1) := sub_pos.mpr (pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero n))
  have hlast :
      ∑ t ∈ Finset.range (n + 1),
          (∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1),
            emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) * ‖x (t + 1) - x t‖ ^ 2 =
        ∑ t ∈ Finset.range n,
          (∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1),
            emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) * ‖x (t + 1) - x t‖ ^ 2 := by
    rw [Finset.sum_range_succ]; simp
  rw [hlast] at hpair
  have hgeom :
      ∑ t ∈ Finset.range n,
          (∑ i ∈ Finset.Ico (t + 1) (n + 1), ∑ j ∈ Finset.range (t + 1),
            emaWeight β n i * emaWeight β n j * ((i : ℝ) - j)) * ‖x (t + 1) - x t‖ ^ 2 ≤
        ∑ t ∈ Finset.range n,
          (((n - t : ℕ) : ℝ) * β ^ (n - t) / (1 - β ^ (n + 1))) * ‖x (t + 1) - x t‖ ^ 2 := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have htn : t + 1 ≤ n := Finset.mem_range.mp ht
    have hgd := geomDoubleSum_le hβ0 hβ1 htn
    rw [show n - (t + 1) + 1 = n - t by omega] at hgd
    exact mul_le_mul_of_nonneg_right hgd (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left (hpair.trans (mul_le_mul_of_nonneg_left hgeom zero_le_two))
    h1βn.le
  refine hmul.trans_eq ?_
  rw [mul_left_comm (1 - β ^ (n + 1)) 2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1βn' : 1 - β ^ (n + 1) ≠ 0 := h1βn.ne'
  field_simp

private lemma sum_range_mul_pow_add_div_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℝ) * β ^ k) + (m : ℝ) * β ^ m / (1 - β) ≤
      β / (1 - β) ^ 2 := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'; have hβ1' : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1.ne
  have hid : ∀ r : ℕ, (∑ k ∈ Finset.range r, (k : ℝ) * β ^ k) + (r : ℝ) * β ^ r / (1 - β) =
      ∑ j ∈ Finset.range r, β ^ (j + 1) / (1 - β) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, Nat.cast_add, Nat.cast_one,
        pow_succ']
      field_simp; ring
  rw [hid m, ← Finset.sum_div]
  have hgeom : ∑ j ∈ Finset.range m, β ^ (j + 1) = β * ((1 - β ^ m) / (1 - β)) := by
    have hmul : ∑ j ∈ Finset.range m, β ^ (j + 1) = β * ∑ j ∈ Finset.range m, β ^ j := by
      rw [Finset.mul_sum (Finset.range m) _ β]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', mul_comm]
    rw [hmul, geom_sum_eq hβ1.ne]; field_simp; ring
  rw [hgeom]
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hpow_nn : 0 ≤ β ^ m := pow_nonneg hβ0.le m
  have hle1 : (1 - β ^ m) / (1 - β) ≤ 1 / (1 - β) :=
    div_le_div_of_nonneg_right (by linarith) h1β_pos.le
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 hβ0.le) h1β_pos.le).trans_eq ?_
  field_simp

private lemma double_sum_range_Ico_swap (M : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.range M, ∑ t ∈ Finset.range n, F n t =
      ∑ t ∈ Finset.range M, ∑ n ∈ Finset.Ico (t + 1) M, F n t := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hsplit :
        ∑ t ∈ Finset.range M, ∑ n ∈ Finset.Ico (t + 1) (M + 1), F n t =
          (∑ t ∈ Finset.range M, ∑ n ∈ Finset.Ico (t + 1) M, F n t) +
            ∑ t ∈ Finset.range M, F M t := by
      have hterm : ∀ t ∈ Finset.range M, ∑ n ∈ Finset.Ico (t + 1) (M + 1), F n t =
          (∑ n ∈ Finset.Ico (t + 1) M, F n t) + F M t :=
        fun t ht ↦ Finset.sum_Ico_succ_top (Finset.mem_range.mp ht) (fun n ↦ F n t)
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [hsplit]; simp

/-- **Time-averaged weighted EMA variance bound**: for `0 < β < 1`, `1 ≤ T`, and `x : ℕ → E`,
`(∑ n < T - 1, ((1 - β ^ (n + 1)) / T) *`
`  ∑ s < n + 1, emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2) +`
`((1 - β ^ T) / ((1 - β) * T)) *`
`  ∑ s < T, emaWeight β (T - 1) s * ‖x s - emaIterate x β (T - 1)‖ ^ 2 ≤`
`(2 * β / ((1 - β) ^ 2 * T)) * ∑ t < T, ‖x (t + 1) - x t‖ ^ 2`. -/
theorem weightedEmaVariance_sum_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {T : ℕ} (hT : 1 ≤ T) (x : ℕ → E) :
    (∑ n ∈ Finset.range (T - 1), ((1 - β ^ (n + 1)) / T) *
        ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2) +
      ((1 - β ^ T) / ((1 - β) * T)) *
        ∑ s ∈ Finset.range T, emaWeight β (T - 1) s * ‖x s - emaIterate x β (T - 1)‖ ^ 2 ≤
      (2 * β / ((1 - β) ^ 2 * T)) * ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_eq : (T - 1) + 1 = T := Nat.sub_add_cancel hT
  have hpart1 :
      ∑ n ∈ Finset.range (T - 1), ((1 - β ^ (n + 1)) / T) *
          ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 ≤
        (2 / T) * ∑ t ∈ Finset.range (T - 1),
          (∑ n ∈ Finset.Ico (t + 1) (T - 1), ((n - t : ℕ) : ℝ) * β ^ (n - t)) *
            ‖x (t + 1) - x t‖ ^ 2 := by
    have hstep :
        ∑ n ∈ Finset.range (T - 1), ((1 - β ^ (n + 1)) / T) *
            ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2 ≤
          ∑ n ∈ Finset.range (T - 1), (2 / T) * ∑ t ∈ Finset.range n,
              ((n - t : ℕ) : ℝ) * β ^ (n - t) * ‖x (t + 1) - x t‖ ^ 2 := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hdiv := div_le_div_of_nonneg_right (one_sub_pow_mul_emaVariance_le hβ0 hβ1 n x) hT_pos.le
      refine hdiv.trans_eq' (by ring) |>.trans (le_of_eq (by ring))
    rw [← Finset.mul_sum (Finset.range (T - 1))
      (fun n ↦ ∑ t ∈ Finset.range n, ((n - t : ℕ) : ℝ) * β ^ (n - t) * ‖x (t + 1) - x t‖ ^ 2)
      (2 / T), double_sum_range_Ico_swap (T - 1)
      (fun n t ↦ ((n - t : ℕ) : ℝ) * β ^ (n - t) * ‖x (t + 1) - x t‖ ^ 2)] at hstep
    exact hstep.trans_eq (congr_arg _ (Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul _ _ _).symm))
  have hpart2 :
      ((1 - β ^ T) / ((1 - β) * T)) *
          ∑ s ∈ Finset.range T,
            emaWeight β (T - 1) s * ‖x s - emaIterate x β (T - 1)‖ ^ 2 ≤
        (2 / T) * ∑ t ∈ Finset.range (T - 1),
          (((T - 1 - t : ℕ) : ℝ) * β ^ (T - 1 - t) / (1 - β)) * ‖x (t + 1) - x t‖ ^ 2 := by
    have hvar := one_sub_pow_mul_emaVariance_le hβ0 hβ1 (T - 1) x
    rw [hT_eq] at hvar
    have hden : 0 < (1 - β) * T := mul_pos h1β hT_pos
    calc
      ((1 - β ^ T) / ((1 - β) * T)) *
          ∑ s ∈ Finset.range T, emaWeight β (T - 1) s * ‖x s - emaIterate x β (T - 1)‖ ^ 2
          = ((1 - β ^ T) * ∑ s ∈ Finset.range T,
              emaWeight β (T - 1) s * ‖x s - emaIterate x β (T - 1)‖ ^ 2) / ((1 - β) * T) := by
            ring
      _ ≤ (2 * ∑ t ∈ Finset.range (T - 1),
              ((T - 1 - t : ℕ) : ℝ) * β ^ (T - 1 - t) * ‖x (t + 1) - x t‖ ^ 2) /
              ((1 - β) * T) := div_le_div_of_nonneg_right hvar hden.le
      _ = (2 / T) * ∑ t ∈ Finset.range (T - 1),
              (((T - 1 - t : ℕ) : ℝ) * β ^ (T - 1 - t) / (1 - β)) * ‖x (t + 1) - x t‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have h1β' : 1 - β ≠ 0 := h1β.ne'; have hT' : (T : ℝ) ≠ 0 := hT_pos.ne'
            field_simp
  have hcomb :
      (∑ n ∈ Finset.range (T - 1), ((1 - β ^ (n + 1)) / T) *
          ∑ s ∈ Finset.range (n + 1), emaWeight β n s * ‖x s - emaIterate x β n‖ ^ 2) +
        ((1 - β ^ T) / ((1 - β) * T)) *
          ∑ s ∈ Finset.range T,
            emaWeight β (T - 1) s * ‖x s - emaIterate x β (T - 1)‖ ^ 2 ≤
        (2 / T) * ∑ t ∈ Finset.range (T - 1),
          (β / (1 - β) ^ 2) * ‖x (t + 1) - x t‖ ^ 2 := by
    have hadd := add_le_add hpart1 hpart2
    rw [← mul_add, ← Finset.sum_add_distrib] at hadd
    refine hadd.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) (by positivity))
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have ht' : t < T - 1 := Finset.mem_range.mp ht
    have hreindex :
        ∑ n ∈ Finset.Ico (t + 1) (T - 1), ((n - t : ℕ) : ℝ) * β ^ (n - t) =
          ∑ k ∈ Finset.range (T - 1 - t), (k : ℝ) * β ^ k := by
      have hzero : ∑ k ∈ Finset.range (T - 1 - t), (k : ℝ) * β ^ k =
          ∑ k ∈ Finset.Ico 1 (T - 1 - t), (k : ℝ) * β ^ k := by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega)]; simp
      rw [hzero]
      refine Finset.sum_bij (fun n _ ↦ n - t) ?_ ?_ ?_ ?_
      · intro n hn; exact Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hn; omega,
          by have := Finset.mem_Ico.mp hn; omega⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 := (Finset.mem_Ico.mp hn₁).1; have h2 := (Finset.mem_Ico.mp hn₂).1; omega
      · intro k hk; exact ⟨t + k, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hk; omega,
          by have := Finset.mem_Ico.mp hk; omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hreindex]
    exact sum_range_mul_pow_add_div_le hβ0 hβ1 (T - 1 - t)
  rw [← Finset.mul_sum] at hcomb
  have hnorm_sum : ∑ t ∈ Finset.range (T - 1), ‖x (t + 1) - x t‖ ^ 2 ≤
      ∑ t ∈ Finset.range T, ‖x (t + 1) - x t‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le T 1))
      fun _ _ _ ↦ sq_nonneg _
  have hfinal := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_sum
    (by positivity : 0 ≤ β / (1 - β) ^ 2)) (by positivity : 0 ≤ 2 / (T : ℝ))
  refine (hcomb.trans hfinal).trans_eq ?_
  field_simp

end ExponentialMovingAverage

/-! ### Positive and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: composite discounted OMD with `β = 1 / 2`,
`η = 1`, `μ = 2`, horizon `T = 2`, non-stationary orthogonal gradients `e₀, e₁`, and nonzero
comparator `(1 / 2) e₀ + (1 / 2) e₁` satisfies `discountedOMD_discountedRegret_le_of_pos`. -/
theorem exists_discountedOMD_regret_witness_euclidean2 :
    let β : ℝ := 1 / 2; let η : ℝ := 1; let μ : ℝ := 2; let T : ℕ := 2
    let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t = 0 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1
    let u : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (1 / 2) + EuclideanSpace.single 1 (1 / 2)
    0 < β ∧ β < 1 ∧ 0 ≤ μ ∧ 0 < η ∧ 1 ≤ T ∧ u ≠ 0 ∧ g 0 ≠ g 1 ∧
      quadRegDiscountedRegret β T (onlineRollout (discountedOMD β η μ) g) g μ u ≤
        (1 / (2 * β * η)) * ‖u‖ ^ 2 +
          (η / 2) * ∑ t ∈ Finset.range T, β ^ (T - 1 - t) * ‖g t‖ ^ 2 := by
  dsimp only
  have hu0 : EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 / 2 : ℝ) ≠ 0 := by
    intro h; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
  have hg01 :
      (if (0 : ℕ) = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        else EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠
      (if (1 : ℕ) = 0 then EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
        else EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    intro h; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hu0, hg01,
    discountedOMD_discountedRegret_le_of_pos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _⟩

/-- Sharpness witness on `EuclideanSpace ℝ (Fin 2)`: without discounting (`β = 1`), the
undiscounted regret of `discountedOMD 1 1 0` on alternating unit vectors `((-1) ^ t) • e₀`
against unit comparator `e₁` grows linearly with `T` (reaching `3 > 2` at `T = 6`), exceeding the
uniform-in-`T` discounted bound `(1 / (2 * β * η)) * ‖u‖ ^ 2 + (η / 2) / (1 - β) = 2` at
`β = 1 / 2, η = 1`. -/
theorem exists_discountedRegret_beta_one_gt :
    ∃ (T : ℕ) (g : ℕ → EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)),
      1 ≤ T ∧ (∀ t, ‖g t‖ = 1) ∧ ‖u‖ = 1 ∧
        (2 : ℝ) < quadRegDiscountedRegret 1 T (onlineRollout (discountedOMD 1 1 0) g) g 0 u := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let g : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ((-1 : ℝ) ^ t) • e₀
  have hneg1 : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 := fun k ↦ by rw [pow_mul]; norm_num
  have hneg2 : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + 1) = -1 := fun k ↦ by rw [pow_add, hneg1]; norm_num
  refine ⟨6, g, e₁, by norm_num, fun t ↦ by simp [g, e₀, norm_smul], by simp [e₁], ?_⟩
  have hδ : ∀ m : ℕ,
      onlineRollout (discountedOMD (1 : ℝ) 1 0) g (2 * m) = 0 ∧
      onlineRollout (discountedOMD (1 : ℝ) 1 0) g (2 * m + 1) = -e₀ := by
    intro m
    induction m with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [onlineRollout_discountedOMD_succ, onlineRollout_discountedOMD_zero]; simp [g]
    | succ m ih =>
      have heven : onlineRollout (discountedOMD (1 : ℝ) 1 0) g (2 * (m + 1)) = 0 := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, onlineRollout_discountedOMD_succ, ih.2]
        simp [g, hneg2]
      exact ⟨heven, by rw [onlineRollout_discountedOMD_succ, heven]; simp [g, hneg1]⟩
  have hloss_even : ∀ m : ℕ, quadRegLinearLoss (g (2 * m)) 0
      (onlineRollout (discountedOMD (1 : ℝ) 1 0) g (2 * m)) -
      quadRegLinearLoss (g (2 * m)) 0 e₁ = 0 := fun m ↦ by
    rw [(hδ m).1]; simp [g, e₀, e₁, PiLp.inner_apply]
  have hloss_odd : ∀ m : ℕ, quadRegLinearLoss (g (2 * m + 1)) 0
      (onlineRollout (discountedOMD (1 : ℝ) 1 0) g (2 * m + 1)) -
      quadRegLinearLoss (g (2 * m + 1)) 0 e₁ = 1 := fun m ↦ by
    rw [(hδ m).2]; simp [g, e₀, e₁, hneg2, PiLp.inner_apply]
  have hreg :
      quadRegDiscountedRegret 1 6 (onlineRollout (discountedOMD (1 : ℝ) 1 0) g) g 0 e₁ = 3 := by
    rw [quadRegDiscountedRegret_succ, quadRegDiscountedRegret_succ, quadRegDiscountedRegret_succ,
      quadRegDiscountedRegret_succ, quadRegDiscountedRegret_succ, quadRegDiscountedRegret_succ,
      quadRegDiscountedRegret_zero, hloss_even 0, hloss_odd 0, hloss_even 1, hloss_odd 1,
      hloss_even 2, hloss_odd 2]
    norm_num
  linarith

end Witnesses

end Optimization
