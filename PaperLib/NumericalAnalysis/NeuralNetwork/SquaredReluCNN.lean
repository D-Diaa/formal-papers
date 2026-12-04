module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared-ReLU Patch-Based Signed CNNs, Exact Riesz Gradients, and Cyclic SGD

This module develops paper-independent foundations for two-layer patch-based convolutional neural
networks with squared rectified linear unit (`reluSq`) activation over a real inner product space,
together with their exact Fréchet/Riesz gradients under squared loss, cyclic stochastic gradient
descent updates, and proportional-scaling trajectory invariance:

1. **Squared ReLU activation and derivative**: `NeuralNetwork.reluSq` (`z ↦ max(z, 0)^2`) and
   `NeuralNetwork.reluSqDeriv` (`z ↦ 2 max(z, 0)`), with positivity, monotonicity, positive
   homogeneity of degree `2` (resp. `1`), global differentiability (`hasDerivAt_reluSq`),
   continuity, Borel measurability, convexity (`reluSq_ge_add_deriv_mul`), and `2`-smoothness
   (`reluSq_add_le`).
2. **Binary sign indicator**: `NeuralNetwork.signReal` mapping `Bool` to `{1, -1} ⊂ ℝ`, together
   with algebraic identities for sums indexed by `Bool`.
3. **Two-layer patch-based signed CNN, squared loss, exact gradient, and cyclic SGD**:
   `NeuralNetwork.twoLayerCNNBranch`, `NeuralNetwork.twoLayerCNN`, `NeuralNetwork.squaredLoss`,
   `NeuralNetwork.empiricalSquaredLoss`, `NeuralNetwork.twoLayerCNNSampleGrad`, the exact Riesz
   gradient theorem `NeuralNetwork.hasGradientAt_squaredLoss_twoLayerCNN`, and cyclic SGD
   iterates `NeuralNetwork.cyclicSGDStep` and `NeuralNetwork.cyclicSGD` with exact inner-product
   update identities.
4. **Proportional-scaling trajectory invariance**: `NeuralNetwork.proportional_traj_eq`,
   `NeuralNetwork.proportional_argmax_preserved`, `NeuralNetwork.proportional_sum_reluSq_eq`,
   and `NeuralNetwork.proportional_max_reluSq_ratio_eq` for discrete neuron trajectories scaling
   by a common positive factor across active neurons.
5. **Non-vacuity witness**: `NeuralNetwork.exists_twoLayerCNN_gradient_witness` instantiating
   the model and gradient on `EuclideanSpace ℝ (Fin 2)`.

All results are proved under standard Lean axioms.

## Main declarations

- Squared ReLU: `NeuralNetwork.reluSq`, `NeuralNetwork.reluSqDeriv`, `NeuralNetwork.reluSq_def`,
  `NeuralNetwork.reluSqDeriv_def`, `NeuralNetwork.reluSq_zero`, `NeuralNetwork.reluSqDeriv_zero`,
  `NeuralNetwork.reluSq_nonneg`, `NeuralNetwork.reluSqDeriv_nonneg`,
  `NeuralNetwork.reluSq_of_nonneg`, `NeuralNetwork.reluSq_of_nonpos`,
  `NeuralNetwork.reluSqDeriv_of_nonneg`, `NeuralNetwork.reluSqDeriv_of_nonpos`,
  `NeuralNetwork.reluSq_eq_zero_iff`, `NeuralNetwork.reluSq_pos_iff`,
  `NeuralNetwork.reluSqDeriv_eq_zero_iff`, `NeuralNetwork.reluSqDeriv_pos_iff`,
  `NeuralNetwork.reluSq_mono`, `NeuralNetwork.reluSqDeriv_mono`,
  `NeuralNetwork.reluSq_mul_of_nonneg`, `NeuralNetwork.reluSqDeriv_mul_of_nonneg`,
  `NeuralNetwork.reluSq_le_sq`, `NeuralNetwork.reluSqDeriv_le_two_mul_abs`,
  `NeuralNetwork.reluSq_eq_half_mul_deriv`, `NeuralNetwork.hasDerivAt_reluSq`,
  `NeuralNetwork.deriv_reluSq`, `NeuralNetwork.differentiable_reluSq`,
  `NeuralNetwork.continuous_reluSq`, `NeuralNetwork.continuous_reluSqDeriv`,
  `NeuralNetwork.measurable_reluSq`, `NeuralNetwork.measurable_reluSqDeriv`,
  `NeuralNetwork.reluSq_ge_add_deriv_mul`, `NeuralNetwork.reluSq_add_le`.
- Binary signs: `NeuralNetwork.signReal`, `NeuralNetwork.signReal_def`,
  `NeuralNetwork.signReal_true`, `NeuralNetwork.signReal_false`, `NeuralNetwork.signReal_not`,
  `NeuralNetwork.signReal_mul_self`, `NeuralNetwork.signReal_sq`, `NeuralNetwork.abs_signReal`,
  `NeuralNetwork.signReal_ne_zero`, `NeuralNetwork.signReal_mul_signReal`,
  `NeuralNetwork.sum_bool_signReal_mul`, `NeuralNetwork.signReal_mul_sum_bool_signReal_mul`.
- Signed CNN, squared loss, gradient, and cyclic SGD: `NeuralNetwork.twoLayerCNNBranch`,
  `NeuralNetwork.twoLayerCNN`, `NeuralNetwork.squaredLoss`, `NeuralNetwork.empiricalSquaredLoss`,
  `NeuralNetwork.twoLayerCNNSampleGrad`, `NeuralNetwork.hasGradientAt_squaredLoss_twoLayerCNN`,
  `NeuralNetwork.cyclicSGDStep`, `NeuralNetwork.cyclicSGD`, `NeuralNetwork.inner_cyclicSGDStep`,
  `NeuralNetwork.inner_cyclicSGDStep_of_orth`, `NeuralNetwork.inner_cyclicSGDStep_eq_of_nonpos`.
- Proportional-scaling invariance & witness: `NeuralNetwork.proportional_traj_eq`,
  `NeuralNetwork.proportional_argmax_preserved`, `NeuralNetwork.proportional_sum_reluSq_eq`,
  `NeuralNetwork.proportional_max_reluSq_ratio_eq`,
  `NeuralNetwork.exists_twoLayerCNN_gradient_witness`.
-/

public section

noncomputable section

namespace NeuralNetwork

/-! ### Squared ReLU Activation and Derivative -/

section SquaredReLU

/-- Squared ReLU activation `reluSq z = (max z 0)^2`. -/
def reluSq (z : ℝ) : ℝ := (relu z) ^ 2

/-- Derivative of squared ReLU, `reluSqDeriv z = 2 * max z 0`. -/
def reluSqDeriv (z : ℝ) : ℝ := 2 * relu z

theorem reluSq_def (z : ℝ) : reluSq z = (relu z) ^ 2 := by rfl

theorem reluSqDeriv_def (z : ℝ) : reluSqDeriv z = 2 * relu z := by rfl

@[simp] theorem reluSq_zero : reluSq 0 = 0 := by
  rw [reluSq_def, relu_zero, sq, mul_zero]

@[simp] theorem reluSqDeriv_zero : reluSqDeriv 0 = 0 := by
  rw [reluSqDeriv_def, relu_zero, mul_zero]

/-- Squared ReLU is everywhere nonnegative. -/
theorem reluSq_nonneg (z : ℝ) : 0 ≤ reluSq z := by
  rw [reluSq_def]
  exact sq_nonneg _

/-- The derivative of squared ReLU is everywhere nonnegative. -/
theorem reluSqDeriv_nonneg (z : ℝ) : 0 ≤ reluSqDeriv z := by
  rw [reluSqDeriv_def]
  exact mul_nonneg (by norm_num) (relu_nonneg z)

/-- On nonnegative inputs, `reluSq z = z ^ 2`. -/
theorem reluSq_of_nonneg {z : ℝ} (hz : 0 ≤ z) : reluSq z = z ^ 2 := by
  rw [reluSq_def, relu_eq_self_of_nonneg hz]

/-- On nonpositive inputs, `reluSq z = 0`. -/
theorem reluSq_of_nonpos {z : ℝ} (hz : z ≤ 0) : reluSq z = 0 := by
  rw [reluSq_def, relu_eq_zero_of_nonpos hz, sq, mul_zero]

/-- On nonnegative inputs, `reluSqDeriv z = 2 * z`. -/
theorem reluSqDeriv_of_nonneg {z : ℝ} (hz : 0 ≤ z) : reluSqDeriv z = 2 * z := by
  rw [reluSqDeriv_def, relu_eq_self_of_nonneg hz]

/-- On nonpositive inputs, `reluSqDeriv z = 0`. -/
theorem reluSqDeriv_of_nonpos {z : ℝ} (hz : z ≤ 0) : reluSqDeriv z = 0 := by
  rw [reluSqDeriv_def, relu_eq_zero_of_nonpos hz, mul_zero]

/-- `reluSq z = 0` if and only if `z ≤ 0`. -/
theorem reluSq_eq_zero_iff (z : ℝ) : reluSq z = 0 ↔ z ≤ 0 := by
  rw [reluSq_def, sq_eq_zero_iff, relu_def, max_eq_right_iff]

/-- `0 < reluSq z` if and only if `0 < z`. -/
theorem reluSq_pos_iff (z : ℝ) : 0 < reluSq z ↔ 0 < z := by
  constructor
  · intro h
    by_contra hz
    push Not at hz
    linarith [reluSq_of_nonpos hz]
  · intro h
    rw [reluSq_of_nonneg h.le]
    exact sq_pos_of_pos h

/-- `reluSqDeriv z = 0` if and only if `z ≤ 0`. -/
theorem reluSqDeriv_eq_zero_iff (z : ℝ) : reluSqDeriv z = 0 ↔ z ≤ 0 := by
  rw [reluSqDeriv_def, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0), relu_def,
    max_eq_right_iff]

/-- `0 < reluSqDeriv z` if and only if `0 < z`. -/
theorem reluSqDeriv_pos_iff (z : ℝ) : 0 < reluSqDeriv z ↔ 0 < z := by
  constructor
  · intro h
    by_contra hz
    push Not at hz
    linarith [reluSqDeriv_of_nonpos hz]
  · intro h
    rw [reluSqDeriv_of_nonneg h.le]
    linarith

/-- Squared ReLU is monotone nondecreasing on `ℝ`. -/
theorem reluSq_mono : Monotone reluSq := by
  intro a b hab
  rw [reluSq_def, reluSq_def]
  have hrelu : relu a ≤ relu b := by
    rw [relu_def, relu_def]
    exact max_le_max_right 0 hab
  exact pow_le_pow_left₀ (relu_nonneg a) hrelu 2

/-- The derivative of squared ReLU is monotone nondecreasing on `ℝ`. -/
theorem reluSqDeriv_mono : Monotone reluSqDeriv := by
  intro a b hab
  rw [reluSqDeriv_def, reluSqDeriv_def]
  have hrelu : relu a ≤ relu b := by
    rw [relu_def, relu_def]
    exact max_le_max_right 0 hab
  linarith

/-- Positive homogeneity of degree `2` for `reluSq`. -/
theorem reluSq_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (z : ℝ) :
    reluSq (c * z) = c ^ 2 * reluSq z := by
  rw [reluSq_def, reluSq_def, relu_mul_of_nonneg hc, mul_pow]

/-- Positive homogeneity of degree `1` for `reluSqDeriv`. -/
theorem reluSqDeriv_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (z : ℝ) :
    reluSqDeriv (c * z) = c * reluSqDeriv z := by
  rw [reluSqDeriv_def, reluSqDeriv_def, relu_mul_of_nonneg hc]
  ring

/-- Upper bound `reluSq z ≤ z ^ 2` for every real `z`. -/
theorem reluSq_le_sq (z : ℝ) : reluSq z ≤ z ^ 2 := by
  rcases le_total 0 z with hz | hz
  · rw [reluSq_of_nonneg hz]
  · rw [reluSq_of_nonpos hz]
    exact sq_nonneg z

/-- Upper bound `reluSqDeriv z ≤ 2 * |z|` for every real `z`. -/
theorem reluSqDeriv_le_two_mul_abs (z : ℝ) : reluSqDeriv z ≤ 2 * |z| := by
  rcases le_total 0 z with hz | hz
  · rw [reluSqDeriv_of_nonneg hz, abs_of_nonneg hz]
  · rw [reluSqDeriv_of_nonpos hz]
    positivity

/-- Euler homogeneity identity `reluSq z = (1 / 2) * z * reluSqDeriv z`. -/
theorem reluSq_eq_half_mul_deriv (z : ℝ) : reluSq z = (1 / 2) * z * reluSqDeriv z := by
  rcases le_total 0 z with hz | hz
  · rw [reluSq_of_nonneg hz, reluSqDeriv_of_nonneg hz]
    ring
  · rw [reluSq_of_nonpos hz, reluSqDeriv_of_nonpos hz]
    ring

/-- Global differentiability of `reluSq` with exact derivative `reluSqDeriv`. -/
theorem hasDerivAt_reluSq (z : ℝ) : HasDerivAt reluSq (reluSqDeriv z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hEq : reluSq =ᶠ[nhds z] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hz] with t ht
      exact reluSq_of_nonpos (le_of_lt ht)
    rw [reluSqDeriv_of_nonpos hz.le]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hEq
  · rw [reluSqDeriv_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, reluSq_zero, smul_zero, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (reluSq_nonneg h)]
    calc reluSq h ≤ h ^ 2 := reluSq_le_sq h
      _ = |h| * |h| := by rw [sq, ← abs_mul_abs_self]
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hEq : reluSq =ᶠ[nhds z] fun t : ℝ ↦ t ^ 2 := by
      filter_upwards [Ioi_mem_nhds hz] with t ht
      exact reluSq_of_nonneg (le_of_lt ht)
    rw [reluSqDeriv_of_nonneg hz.le]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
      simpa [Nat.cast_ofNat, pow_one] using hasDerivAt_pow 2 z
    exact hpow.congr_of_eventuallyEq hEq

/-- Exact derivative formula `deriv reluSq z = reluSqDeriv z`. -/
theorem deriv_reluSq (z : ℝ) : deriv reluSq z = reluSqDeriv z :=
  (hasDerivAt_reluSq z).deriv

/-- `reluSq` is globally differentiable on `ℝ`. -/
theorem differentiable_reluSq : Differentiable ℝ reluSq :=
  fun z ↦ (hasDerivAt_reluSq z).differentiableAt

/-- `reluSq` is continuous on `ℝ`. -/
theorem continuous_reluSq : Continuous reluSq :=
  differentiable_reluSq.continuous

/-- `reluSqDeriv` is continuous on `ℝ`. -/
theorem continuous_reluSqDeriv : Continuous reluSqDeriv := by
  have hEq : reluSqDeriv = fun z ↦ 2 * relu z := funext reluSqDeriv_def
  rw [hEq]
  exact continuous_const.mul continuous_relu

/-- `reluSq` is Borel measurable on `ℝ`. -/
theorem measurable_reluSq : Measurable reluSq :=
  continuous_reluSq.measurable

/-- `reluSqDeriv` is Borel measurable on `ℝ`. -/
theorem measurable_reluSqDeriv : Measurable reluSqDeriv :=
  continuous_reluSqDeriv.measurable

/-- First-order convexity lower bound for `reluSq`:
`reluSq z + reluSqDeriv z * Δ ≤ reluSq (z + Δ)`. -/
theorem reluSq_ge_add_deriv_mul (z Δ : ℝ) :
    reluSq z + reluSqDeriv z * Δ ≤ reluSq (z + Δ) := by
  rcases le_total 0 z with hz | hz
  · rw [reluSq_of_nonneg hz, reluSqDeriv_of_nonneg hz]
    rcases le_total 0 (z + Δ) with hzd | hzd
    · rw [reluSq_of_nonneg hzd]
      nlinarith [sq_nonneg Δ]
    · rw [reluSq_of_nonpos hzd]
      nlinarith [sq_nonneg z]
  · rw [reluSq_of_nonpos hz, reluSqDeriv_of_nonpos hz, zero_mul, add_zero]
    exact reluSq_nonneg (z + Δ)

/-- Quadratic smoothness upper bound (`2`-smoothness) for `reluSq`:
`reluSq (z + Δ) ≤ reluSq z + reluSqDeriv z * Δ + Δ ^ 2`. -/
theorem reluSq_add_le (z Δ : ℝ) :
    reluSq (z + Δ) ≤ reluSq z + reluSqDeriv z * Δ + Δ ^ 2 := by
  rcases le_total 0 (z + Δ) with hzd | hzd
  · rw [reluSq_of_nonneg hzd]
    rcases le_total 0 z with hz | hz
    · rw [reluSq_of_nonneg hz, reluSqDeriv_of_nonneg hz]
      nlinarith
    · rw [reluSq_of_nonpos hz, reluSqDeriv_of_nonpos hz]
      nlinarith
  · rw [reluSq_of_nonpos hzd]
    rcases le_total 0 z with hz | hz
    · rw [reluSq_of_nonneg hz, reluSqDeriv_of_nonneg hz]
      nlinarith [sq_nonneg (z + Δ)]
    · rw [reluSq_of_nonpos hz, reluSqDeriv_of_nonpos hz]
      nlinarith [sq_nonneg Δ]

end SquaredReLU

/-! ### Binary Sign Indicator -/

section SignReal

/-- Binary sign indicator mapping `true ↦ 1` and `false ↦ -1` in `ℝ`. -/
def signReal (j : Bool) : ℝ := if j then 1 else -1

theorem signReal_def (j : Bool) : signReal j = if j then 1 else -1 := by rfl

@[simp] theorem signReal_true : signReal true = 1 := by rfl

@[simp] theorem signReal_false : signReal false = -1 := by rfl

@[simp] theorem signReal_not (j : Bool) : signReal (!j) = -signReal j := by
  cases j <;> simp

@[simp] theorem signReal_mul_self (j : Bool) : signReal j * signReal j = 1 := by
  cases j <;> norm_num

@[simp] theorem signReal_sq (j : Bool) : signReal j ^ 2 = 1 := by
  cases j <;> norm_num

@[simp] theorem abs_signReal (j : Bool) : |signReal j| = 1 := by
  cases j <;> norm_num

/-- `signReal j` is never zero. -/
theorem signReal_ne_zero (j : Bool) : signReal j ≠ 0 := by
  cases j <;> norm_num

/-- Product of two binary signs equals `1` on matching Booleans and `-1` otherwise. -/
theorem signReal_mul_signReal (j y : Bool) :
    signReal j * signReal y = if j = y then 1 else -1 := by
  cases j <;> cases y <;> norm_num

/-- Signed sum over `Bool` equals `f true - f false`. -/
theorem sum_bool_signReal_mul (f : Bool → ℝ) :
    ∑ j : Bool, signReal j * f j = f true - f false := by
  rw [Fintype.sum_bool]
  simp [sub_eq_add_neg]

/-- Multiplying a signed `Bool` sum by `signReal y` yields `f y - f (!y)`. -/
theorem signReal_mul_sum_bool_signReal_mul (y : Bool) (f : Bool → ℝ) :
    signReal y * ∑ j : Bool, signReal j * f j = f y - f (!y) := by
  rw [sum_bool_signReal_mul]
  cases y <;> simp

end SignReal

/-! ### Two-Layer Patch-Based Signed CNN, Squared Loss, Exact Gradient, and Cyclic SGD -/

section SquaredLoss

/-- Half squared error loss `(pred - target)^2 / 2`. -/
def squaredLoss (pred target : ℝ) : ℝ := (pred - target) ^ 2 / 2

theorem squaredLoss_def (pred target : ℝ) :
    squaredLoss pred target = (pred - target) ^ 2 / 2 := by rfl

/-- Squared loss is everywhere nonnegative. -/
theorem squaredLoss_nonneg (pred target : ℝ) : 0 ≤ squaredLoss pred target := by
  rw [squaredLoss_def]
  positivity

private theorem hasDerivAt_squaredLoss (pred target : ℝ) :
    HasDerivAt (fun u : ℝ ↦ squaredLoss u target) (pred - target) pred := by
  have hEq : (fun u : ℝ ↦ squaredLoss u target) = fun u : ℝ ↦ (u - target) ^ 2 / 2 :=
    funext fun u ↦ squaredLoss_def u target
  rw [hEq]
  have h1 : HasDerivAt (fun u : ℝ ↦ u - target) 1 pred := (hasDerivAt_id pred).sub_const target
  have h2 : HasDerivAt (fun u : ℝ ↦ (u - target) ^ 2) (2 * (pred - target)) pred := by
    simpa [Function.comp_def, Nat.cast_ofNat, pow_one, mul_one] using
      (hasDerivAt_pow 2 (pred - target)).comp pred h1
  simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h2.div_const 2

end SquaredLoss

section TwoLayerCNN

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

/-- Positive or negative branch output of a two-layer patch-based squared-ReLU CNN:
`(card ι)⁻¹ * ∑ r, ∑ p, reluSq ⟪W r, x p⟫`. -/
def twoLayerCNNBranch (W : ι → E) (x : κ → E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ r : ι, ∑ p : κ, reluSq (inner ℝ (W r) (x p))

/-- Two-layer patch-based signed squared-ReLU CNN:
`∑ j : Bool, signReal j * twoLayerCNNBranch (W j) x`. -/
def twoLayerCNN (W : Bool → ι → E) (x : κ → E) : ℝ :=
  ∑ j : Bool, signReal j * twoLayerCNNBranch (W j) x

/-- Per-sample gradient of `squaredLoss (twoLayerCNN W x) (signReal y)` with respect to the
`(j, r)`-th convolutional filter `W j r`. -/
def twoLayerCNNSampleGrad (W : Bool → ι → E) (x : κ → E) (y : Bool) (j : Bool) (r : ι) : E :=
  ((signReal j / (Fintype.card ι : ℝ)) * (twoLayerCNN W x - signReal y)) •
    ∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) • x p

theorem twoLayerCNNBranch_def (W : ι → E) (x : κ → E) :
    twoLayerCNNBranch W x =
      (Fintype.card ι : ℝ)⁻¹ * ∑ r : ι, ∑ p : κ, reluSq (inner ℝ (W r) (x p)) := by rfl

theorem twoLayerCNN_def (W : Bool → ι → E) (x : κ → E) :
    twoLayerCNN W x = ∑ j : Bool, signReal j * twoLayerCNNBranch (W j) x := by rfl

theorem twoLayerCNNSampleGrad_def (W : Bool → ι → E) (x : κ → E) (y : Bool) (j : Bool) (r : ι) :
    twoLayerCNNSampleGrad W x y j r =
      ((signReal j / (Fintype.card ι : ℝ)) * (twoLayerCNN W x - signReal y)) •
        ∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) • x p := by rfl

/-- Each branch output `twoLayerCNNBranch W x` is nonnegative. -/
theorem twoLayerCNNBranch_nonneg (W : ι → E) (x : κ → E) : 0 ≤ twoLayerCNNBranch W x := by
  rw [twoLayerCNNBranch_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun p _ ↦ reluSq_nonneg _

/-- Signed CNN output equals the difference of the `true` and `false` branch outputs. -/
theorem twoLayerCNN_eq_sub (W : Bool → ι → E) (x : κ → E) :
    twoLayerCNN W x = twoLayerCNNBranch (W true) x - twoLayerCNNBranch (W false) x := by
  rw [twoLayerCNN_def]
  exact sum_bool_signReal_mul (fun j ↦ twoLayerCNNBranch (W j) x)

/-- Margin identity `signReal y * twoLayerCNN W x = F_y(W, x) - F_{!y}(W, x)`. -/
theorem signReal_mul_twoLayerCNN (W : Bool → ι → E) (x : κ → E) (y : Bool) :
    signReal y * twoLayerCNN W x =
      twoLayerCNNBranch (W y) x - twoLayerCNNBranch (W (!y)) x := by
  rw [twoLayerCNN_def]
  exact signReal_mul_sum_bool_signReal_mul y (fun j ↦ twoLayerCNNBranch (W j) x)

/-- Empirical average squared loss over a finite sample set indexed by `τ`. -/
def empiricalSquaredLoss {τ : Type*} [Fintype τ]
    (W : Bool → ι → E) (x : τ → κ → E) (y : τ → Bool) : ℝ :=
  (Fintype.card τ : ℝ)⁻¹ * ∑ i : τ, squaredLoss (twoLayerCNN W (x i)) (signReal (y i))

theorem empiricalSquaredLoss_def {τ : Type*} [Fintype τ]
    (W : Bool → ι → E) (x : τ → κ → E) (y : τ → Bool) :
    empiricalSquaredLoss W x y =
      (Fintype.card τ : ℝ)⁻¹ * ∑ i : τ, squaredLoss (twoLayerCNN W (x i)) (signReal (y i)) := by
  rfl

/-- Empirical squared loss is everywhere nonnegative. -/
theorem empiricalSquaredLoss_nonneg {τ : Type*} [Fintype τ]
    (W : Bool → ι → E) (x : τ → κ → E) (y : τ → Bool) :
    0 ≤ empiricalSquaredLoss W x y := by
  rw [empiricalSquaredLoss_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  exact Finset.sum_nonneg fun i _ ↦ squaredLoss_nonneg _ _

private theorem twoLayerCNN_update_eq [DecidableEq ι]
    (W : Bool → ι → E) (x : κ → E) (j : Bool) (r : ι) (w : E) :
    twoLayerCNN (Function.update W j (Function.update (W j) r w)) x =
      (signReal j / (Fintype.card ι : ℝ)) * ∑ p : κ, reluSq (inner ℝ w (x p)) +
        ((signReal j / (Fintype.card ι : ℝ)) *
          ∑ r' ∈ Finset.univ.erase r, ∑ p : κ, reluSq (inner ℝ (W j r') (x p)) +
          signReal (!j) * twoLayerCNNBranch (W (!j)) x) := by
  rw [twoLayerCNN_def]
  have hbool : ∑ b : Bool,
      signReal b * twoLayerCNNBranch (Function.update W j (Function.update (W j) r w) b) x =
      signReal j * twoLayerCNNBranch (Function.update (W j) r w) x +
        signReal (!j) * twoLayerCNNBranch (W (!j)) x := by
    cases j
    · rw [Fintype.sum_bool, add_comm]
      simp
    · rw [Fintype.sum_bool]
      simp
  rw [hbool, twoLayerCNNBranch_def]
  have hsplit : ∑ r' : ι, ∑ p : κ, reluSq (inner ℝ (Function.update (W j) r w r') (x p)) =
      (∑ p : κ, reluSq (inner ℝ w (x p))) +
        ∑ r' ∈ Finset.univ.erase r, ∑ p : κ, reluSq (inner ℝ (W j r') (x p)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun r' hr' ↦ ?_
      have hne : r' ≠ r := Finset.ne_of_mem_erase hr'
      simp [hne]
  rw [hsplit]
  ring

/-- Exact Riesz gradient of the per-sample squared loss with respect to filter `W j r`. -/
theorem hasGradientAt_squaredLoss_twoLayerCNN [CompleteSpace E] [DecidableEq ι]
    (W : Bool → ι → E) (x : κ → E) (y : Bool) (j : Bool) (r : ι) :
    HasGradientAt
      (fun w : E ↦
        squaredLoss
          (twoLayerCNN (Function.update W j (Function.update (W j) r w)) x)
          (signReal y))
      (twoLayerCNNSampleGrad W x y j r) (W j r) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let c : ℝ := signReal j / (Fintype.card ι : ℝ)
  let K : ℝ := c * ∑ r' ∈ Finset.univ.erase r, ∑ p : κ, reluSq (inner ℝ (W j r') (x p)) +
    signReal (!j) * twoLayerCNNBranch (W (!j)) x
  let f : E → ℝ := fun w ↦ twoLayerCNN (Function.update W j (Function.update (W j) r w)) x
  have hf_eq : f = fun w ↦ c * (∑ p : κ, reluSq (inner ℝ w (x p))) + K :=
    funext fun w ↦ twoLayerCNN_update_eq W x j r w
  have hf_self : f (W j r) = twoLayerCNN W x := by
    simp [f]
  have hterm : ∀ p : κ, HasFDerivAt (fun w : E ↦ reluSq (inner ℝ w (x p)))
      (reluSqDeriv (inner ℝ (W j r) (x p)) • InnerProductSpace.toDual ℝ E (x p)) (W j r) := by
    intro p
    have hlin : HasFDerivAt (fun w : E ↦ inner ℝ w (x p))
        (InnerProductSpace.toDual ℝ E (x p)) (W j r) := by
      have hdual : (fun w : E ↦ inner ℝ w (x p)) = ⇑(InnerProductSpace.toDual ℝ E (x p)) := by
        ext w
        simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
      rw [hdual]
      exact (InnerProductSpace.toDual ℝ E (x p)).hasFDerivAt
    exact (hasDerivAt_reluSq (inner ℝ (W j r) (x p))).comp_hasFDerivAt (W j r) hlin
  have hsum : HasFDerivAt (fun w : E ↦ ∑ p : κ, reluSq (inner ℝ w (x p)))
      (∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) • InnerProductSpace.toDual ℝ E (x p))
      (W j r) :=
    HasFDerivAt.fun_sum fun p _ ↦ hterm p
  have hf : HasFDerivAt f
      (c • ∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) • InnerProductSpace.toDual ℝ E (x p))
      (W j r) := by
    rw [hf_eq]
    simpa using (hsum.const_mul c).add_const K
  have hcomp : HasFDerivAt (fun w : E ↦ squaredLoss (f w) (signReal y))
      ((f (W j r) - signReal y) •
        (c • ∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) • InnerProductSpace.toDual ℝ E (x p)))
      (W j r) :=
    (hasDerivAt_squaredLoss (f (W j r)) (signReal y)).comp_hasFDerivAt (W j r) hf
  convert hcomp using 1
  rw [twoLayerCNNSampleGrad_def, hf_self, map_smul, map_sum, smul_smul, mul_comm c]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul]

/-- One stochastic gradient descent step on a single sample `(x, y)` with step size `η`. -/
def cyclicSGDStep (η : ℝ) (x : κ → E) (y : Bool) (W : Bool → ι → E) : Bool → ι → E :=
  fun j r ↦ W j r - η • twoLayerCNNSampleGrad W x y j r

theorem cyclicSGDStep_def (η : ℝ) (x : κ → E) (y : Bool) (W : Bool → ι → E) :
    cyclicSGDStep η x y W = fun j r ↦ W j r - η • twoLayerCNNSampleGrad W x y j r := by rfl

@[simp] theorem cyclicSGDStep_apply (η : ℝ) (x : κ → E) (y : Bool) (W : Bool → ι → E)
    (j : Bool) (r : ι) :
    cyclicSGDStep η x y W j r = W j r - η • twoLayerCNNSampleGrad W x y j r := by rfl

/-- Cyclic stochastic gradient descent iterates visiting samples `0, 1, ..., n - 1` periodically. -/
def cyclicSGD {n : ℕ} [NeZero n] (η : ℝ) (x : Fin n → κ → E) (y : Fin n → Bool)
    (W₀ : Bool → ι → E) : ℕ → Bool → ι → E
  | 0 => W₀
  | t + 1 =>
    cyclicSGDStep η (x ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩)
      (y ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩) (cyclicSGD η x y W₀ t)

@[simp] theorem cyclicSGD_zero {n : ℕ} [NeZero n] (η : ℝ) (x : Fin n → κ → E) (y : Fin n → Bool)
    (W₀ : Bool → ι → E) :
    cyclicSGD η x y W₀ 0 = W₀ := by rfl

theorem cyclicSGD_succ {n : ℕ} [NeZero n] (η : ℝ) (x : Fin n → κ → E) (y : Fin n → Bool)
    (W₀ : Bool → ι → E) (t : ℕ) :
    cyclicSGD η x y W₀ (t + 1) =
      cyclicSGDStep η (x ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩)
        (y ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩) (cyclicSGD η x y W₀ t) := by rfl

/-- Exact inner-product update identity for one step of `cyclicSGDStep`. -/
theorem inner_cyclicSGDStep (η : ℝ) (x : κ → E) (y : Bool) (W : Bool → ι → E)
    (j : Bool) (r : ι) (a : E) :
    inner ℝ (cyclicSGDStep η x y W j r) a =
      inner ℝ (W j r) a +
        (η * signReal j * signReal y / (Fintype.card ι : ℝ)) *
          (1 - signReal y * twoLayerCNN W x) *
          ∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) * inner ℝ (x p) a := by
  rw [cyclicSGDStep_apply, inner_sub_left, real_inner_smul_left, twoLayerCNNSampleGrad_def,
    real_inner_smul_left, sum_inner]
  have hsum : ∑ p : κ, inner ℝ (reluSqDeriv (inner ℝ (W j r) (x p)) • x p) a =
      ∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) * inner ℝ (x p) a := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [real_inner_smul_left]
  rw [hsum]
  have hy : signReal y * (1 - signReal y * twoLayerCNN W x) = signReal y - twoLayerCNN W x := by
    have hmul : signReal y * (signReal y * twoLayerCNN W x) = twoLayerCNN W x := by
      rw [← mul_assoc, signReal_mul_self, one_mul]
    rw [mul_sub, mul_one, hmul]
  calc inner ℝ (W j r) a -
        η * ((signReal j / (Fintype.card ι : ℝ) * (twoLayerCNN W x - signReal y)) *
          ∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) * inner ℝ (x p) a)
      = inner ℝ (W j r) a +
          (η * signReal j / (Fintype.card ι : ℝ)) * (signReal y - twoLayerCNN W x) *
            ∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) * inner ℝ (x p) a := by ring
    _ = inner ℝ (W j r) a +
          (η * signReal j * signReal y / (Fintype.card ι : ℝ)) *
            (1 - signReal y * twoLayerCNN W x) *
            ∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) * inner ℝ (x p) a := by
          rw [← hy]; ring

/-- Inner-product update identity when vector `a` is orthogonal to every patch except `p₀`. -/
theorem inner_cyclicSGDStep_of_orth (η : ℝ) (x : κ → E) (y : Bool) (W : Bool → ι → E)
    (j : Bool) (r : ι) (a : E) {p₀ : κ} (horth : ∀ p ≠ p₀, inner ℝ (x p) a = 0) :
    inner ℝ (cyclicSGDStep η x y W j r) a =
      inner ℝ (W j r) a +
        (η * signReal j * signReal y / (Fintype.card ι : ℝ)) *
          (1 - signReal y * twoLayerCNN W x) *
          reluSqDeriv (inner ℝ (W j r) (x p₀)) * inner ℝ (x p₀) a := by
  rw [inner_cyclicSGDStep]
  have hsingle : ∑ p : κ, reluSqDeriv (inner ℝ (W j r) (x p)) * inner ℝ (x p) a =
      reluSqDeriv (inner ℝ (W j r) (x p₀)) * inner ℝ (x p₀) a := by
    refine Finset.sum_eq_single p₀ (fun p _ hp ↦ ?_) (fun h ↦ absurd (Finset.mem_univ p₀) h)
    rw [horth p hp, mul_zero]
  rw [hsingle]
  ring

/-- Stationarity of `⟪W j r, a⟫` under one `cyclicSGDStep` when `a` is orthogonal to all patches
except `p₀` and `⟪W j r, x p₀⟫ ≤ 0`. -/
theorem inner_cyclicSGDStep_eq_of_nonpos (η : ℝ) (x : κ → E) (y : Bool) (W : Bool → ι → E)
    (j : Bool) (r : ι) (a : E) {p₀ : κ} (horth : ∀ p ≠ p₀, inner ℝ (x p) a = 0)
    (hnonpos : inner ℝ (W j r) (x p₀) ≤ 0) :
    inner ℝ (cyclicSGDStep η x y W j r) a = inner ℝ (W j r) a := by
  rw [inner_cyclicSGDStep_of_orth η x y W j r a horth, reluSqDeriv_of_nonpos hnonpos]
  ring

end TwoLayerCNN

/-! ### Proportional-Scaling Trajectory Invariance for Squared ReLU -/

section ProportionalInvariance

/-- Closed-form product formula for a scalar trajectory scaling by `γ t` at each step on
`[t₁, t₂)`. -/
theorem proportional_traj_eq {ι : Type*} {z : ℕ → ι → ℝ} {γ : ℕ → ℝ} {t₁ t₂ : ℕ} {r : ι}
    (hstep : ∀ t, t₁ ≤ t → t < t₂ → z (t + 1) r = γ t * z t r)
    {t : ℕ} (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂) :
    z t r = (∏ s ∈ Finset.Ico t₁ t, γ s) * z t₁ r := by
  induction t, ht₁ using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk₂ : k < t₂ := Nat.lt_of_succ_le ht₂
    rw [hstep k hk hk₂, ih hk₂.le, ← mul_assoc, Finset.prod_Ico_succ_top hk, mul_comm (γ k)]

/-- Positive proportional scaling on `[t₁, t₂)` preserves pairwise ordering (and hence argmax)
across indices. -/
theorem proportional_argmax_preserved {ι : Type*} {z : ℕ → ι → ℝ} {γ : ℕ → ℝ} {t₁ t₂ : ℕ}
    (hγ : ∀ s ∈ Finset.Ico t₁ t₂, 0 < γ s)
    (hstep : ∀ r : ι, ∀ t, t₁ ≤ t → t < t₂ → z (t + 1) r = γ t * z t r)
    {r r₀ : ι} (hmax : z t₁ r ≤ z t₁ r₀) {t : ℕ} (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂) :
    z t r ≤ z t r₀ := by
  rw [proportional_traj_eq (hstep r) ht₁ ht₂, proportional_traj_eq (hstep r₀) ht₁ ht₂]
  have hprod : 0 ≤ ∏ s ∈ Finset.Ico t₁ t, γ s := by
    refine Finset.prod_nonneg fun s hs ↦ (hγ s ?_).le
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 ht₂⟩
  exact mul_le_mul_of_nonneg_left hmax hprod

/-- Sum of squared ReLU activations scales by `(∏_{s=t₁}^{t-1} γ s)^2` whenever every neuron
either remains nonpositive on `[t₁, t₂]` or scales proportionally by `γ`. -/
theorem proportional_sum_reluSq_eq {ι : Type*} [Fintype ι] {z : ℕ → ι → ℝ} {γ : ℕ → ℝ}
    {t₁ t₂ : ℕ} (hγ : ∀ s ∈ Finset.Ico t₁ t₂, 0 < γ s)
    (hcases : ∀ r : ι,
      (∀ t ∈ Finset.Icc t₁ t₂, z t r ≤ 0) ∨
      (∀ t ∈ Finset.Ico t₁ t₂, z (t + 1) r = γ t * z t r))
    {t : ℕ} (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂) :
    ∑ r : ι, reluSq (z t r) =
      (∏ s ∈ Finset.Ico t₁ t, γ s) ^ 2 * ∑ r : ι, reluSq (z t₁ r) := by
  have hprod : 0 ≤ ∏ s ∈ Finset.Ico t₁ t, γ s := by
    refine Finset.prod_nonneg fun s hs ↦ (hγ s ?_).le
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 ht₂⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rcases hcases r with hnonpos | hscale
  · have ht_mem : t ∈ Finset.Icc t₁ t₂ := Finset.mem_Icc.mpr ⟨ht₁, ht₂⟩
    have ht₁_mem : t₁ ∈ Finset.Icc t₁ t₂ := Finset.mem_Icc.mpr ⟨le_rfl, ht₁.trans ht₂⟩
    rw [reluSq_of_nonpos (hnonpos t ht_mem), reluSq_of_nonpos (hnonpos t₁ ht₁_mem), mul_zero]
  · have hstep : ∀ s, t₁ ≤ s → s < t₂ → z (s + 1) r = γ s * z s r :=
      fun s hs₁ hs₂ ↦ hscale s (Finset.mem_Ico.mpr ⟨hs₁, hs₂⟩)
    rw [proportional_traj_eq hstep ht₁ ht₂, reluSq_mul_of_nonneg hprod]

/-- Under positive proportional scaling on active neurons, a strictly positive maximizer `r₀` at
time `t₁` retains a constant strictly positive share `β` of the total squared-ReLU energy and
remains a maximizer throughout `[t₁, t₂]`. -/
theorem proportional_max_reluSq_ratio_eq {ι : Type*} [Fintype ι] {z : ℕ → ι → ℝ} {γ : ℕ → ℝ}
    {t₁ t₂ : ℕ} (hγ : ∀ s ∈ Finset.Ico t₁ t₂, 0 < γ s)
    (hcases : ∀ r : ι,
      (∀ t ∈ Finset.Icc t₁ t₂, z t r ≤ 0) ∨
      (∀ t ∈ Finset.Ico t₁ t₂, z (t + 1) r = γ t * z t r))
    {r₀ : ι} (hmax : ∀ r : ι, z t₁ r ≤ z t₁ r₀) (hpos : 0 < z t₁ r₀)
    {t : ℕ} (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂) :
    let β := reluSq (z t₁ r₀) / ∑ r : ι, reluSq (z t₁ r)
    0 < β ∧ reluSq (z t r₀) = β * ∑ r : ι, reluSq (z t r) ∧
      ∀ r : ι, reluSq (z t r) ≤ reluSq (z t r₀) := by
  intro β
  have hprod : 0 ≤ ∏ s ∈ Finset.Ico t₁ t, γ s := by
    refine Finset.prod_nonneg fun s hs ↦ (hγ s ?_).le
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, lt_of_lt_of_le (Finset.mem_Ico.mp hs).2 ht₂⟩
  have hnum_pos : 0 < reluSq (z t₁ r₀) := (reluSq_pos_iff (z t₁ r₀)).mpr hpos
  have hden_pos : 0 < ∑ r : ι, reluSq (z t₁ r) :=
    lt_of_lt_of_le hnum_pos
      (Finset.single_le_sum (fun r _ ↦ reluSq_nonneg (z t₁ r)) (Finset.mem_univ r₀))
  have hscale_r₀ : ∀ s ∈ Finset.Ico t₁ t₂, z (s + 1) r₀ = γ s * z s r₀ := by
    rcases hcases r₀ with hnonpos | hscale
    · exfalso
      have ht₁_mem : t₁ ∈ Finset.Icc t₁ t₂ := Finset.mem_Icc.mpr ⟨le_rfl, ht₁.trans ht₂⟩
      linarith [hnonpos t₁ ht₁_mem]
    · exact hscale
  have htraj_r₀ : z t r₀ = (∏ s ∈ Finset.Ico t₁ t, γ s) * z t₁ r₀ :=
    proportional_traj_eq (fun s hs₁ hs₂ ↦ hscale_r₀ s (Finset.mem_Ico.mpr ⟨hs₁, hs₂⟩)) ht₁ ht₂
  have hrelu_r₀ : reluSq (z t r₀) = (∏ s ∈ Finset.Ico t₁ t, γ s) ^ 2 * reluSq (z t₁ r₀) := by
    rw [htraj_r₀, reluSq_mul_of_nonneg hprod]
  have hsum := proportional_sum_reluSq_eq hγ hcases ht₁ ht₂
  refine ⟨div_pos hnum_pos hden_pos, ?_, ?_⟩
  · rw [hrelu_r₀, hsum]
    dsimp only [β]
    have hden_ne : (∑ r : ι, reluSq (z t₁ r)) ≠ 0 := hden_pos.ne'
    field_simp [hden_ne]
  · intro r
    rcases hcases r with hnonpos | hscale
    · have ht_mem : t ∈ Finset.Icc t₁ t₂ := Finset.mem_Icc.mpr ⟨ht₁, ht₂⟩
      rw [reluSq_of_nonpos (hnonpos t ht_mem)]
      exact reluSq_nonneg _
    · have htraj_r : z t r = (∏ s ∈ Finset.Ico t₁ t, γ s) * z t₁ r :=
        proportional_traj_eq (fun s hs₁ hs₂ ↦ hscale s (Finset.mem_Ico.mpr ⟨hs₁, hs₂⟩)) ht₁ ht₂
      rw [htraj_r, htraj_r₀]
      exact reluSq_mono (mul_le_mul_of_nonneg_left (hmax r) hprod)

end ProportionalInvariance

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with two filters per sign branch
and two orthonormal patches, exhibiting nonzero CNN output, exact `HasGradientAt`, and a
nontrivial `cyclicSGDStep` update. -/
theorem exists_twoLayerCNN_gradient_witness :
    ∃ (W : Bool → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Bool) (η : ℝ),
      twoLayerCNN W x ≠ 0 ∧
      HasGradientAt
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          squaredLoss
            (twoLayerCNN (Function.update W true (Function.update (W true) 0 w)) x)
            (signReal y))
        (twoLayerCNNSampleGrad W x y true 0) (W true 0) ∧
      cyclicSGDStep η x y W true 0 ≠ W true 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun p ↦ if p = 0 then e₀ else e₁
  let W : Bool → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun j r ↦ if j = true ∧ r = 0 then e₀ else 0
  have he₀₀ : inner ℝ e₀ e₀ = 1 := by
    simp [e₀]
  have hnorm : ‖e₀‖ = 1 := by
    simp [e₀]
  have he₀₁ : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hcnn : twoLayerCNN W x = 1 / 2 := by
    rw [twoLayerCNN_eq_sub, twoLayerCNNBranch_def, twoLayerCNNBranch_def]
    simp [W, x, Fin.sum_univ_two, he₀₁, hnorm, reluSq_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  have hstep_ne : cyclicSGDStep 1 x true W true 0 ≠ W true 0 := by
    intro heq
    have hinner := congrArg (fun v ↦ inner ℝ v e₀) heq
    rw [inner_cyclicSGDStep] at hinner
    have hW0 : W true 0 = e₀ := by simp [W]
    rw [hcnn, hW0] at hinner
    simp only [signReal_true, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      x, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, he₀₀, he₀₁,
      reluSqDeriv_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), reluSqDeriv_zero] at hinner
    norm_num at hinner
  refine ⟨W, x, true, 1, ?_, hasGradientAt_squaredLoss_twoLayerCNN W x true true 0, hstep_ne⟩
  rw [hcnn]
  norm_num

end Witness

end NeuralNetwork
