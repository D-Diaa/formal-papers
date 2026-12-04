/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Tweedie
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Second-Order Multivariate Tweedie Identity and OU Log-Hessian

This module extends `PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Tweedie` with the
second-order differential calculus of Ornstein--Uhlenbeck (OU) smoothed densities and the
second-order multivariate Tweedie covariance identities:

- `PaperLib.ProbabilityTheory.ouScore` and `PaperLib.ProbabilityTheory.ouLogHessian`: the OU score
  vector field $s_P(u, \sigma) = \nabla_u \log q_P(u, \sigma)$ and its Fr\'echet derivative
  (log-Hessian) $\nabla_u^2 \log q_P(u, \sigma)$.
- `PaperLib.ProbabilityTheory.ouResidual`: the centered reverse residual
  $(u - \sqrt{1 - \sigma^2}\,x) + \sigma^2 s_P(u, \sigma)$, which has conditional mean zero under
  `ouReverseKernel P σ u` for $0 < \sigma \le 1$.
- `PaperLib.ProbabilityTheory.hasFDerivAt_gradient_ouSmoothedPDF`,
`PaperLib.ProbabilityTheory.hasFDerivAt_ouScore`,
`PaperLib.ProbabilityTheory.isSymmetric_ouLogHessian`,
`PaperLib.ProbabilityTheory.continuous_ouScore`,
`PaperLib.ProbabilityTheory.continuous_ouLogHessian`: second-order differentiation under the
integral sign for any finite Borel measure $P$ and $\sigma > 0$, requiring no moment assumptions on
$P$.
- `PaperLib.ProbabilityTheory.secondOrderTweedie_uncentered_quadratic`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_quadratic`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_norm_sq`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_uncentered_norm_sq`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_clm`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_inner_sq_le`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_norm_sq_le`: the second-order multivariate Tweedie
identities and conditional covariance bounds under `ouReverseKernel P σ u`.

## Main declarations

- `PaperLib.ProbabilityTheory.ouScore`, `PaperLib.ProbabilityTheory.ouLogHessian`,
  `PaperLib.ProbabilityTheory.ouResidual`.
- `PaperLib.ProbabilityTheory.hasFDerivAt_gradient_ouSmoothedPDF`,
`PaperLib.ProbabilityTheory.hasFDerivAt_ouScore`,
`PaperLib.ProbabilityTheory.isSymmetric_ouLogHessian`.
- `PaperLib.ProbabilityTheory.integral_ouResidual_eq_zero`,
  `PaperLib.ProbabilityTheory.secondOrderTweedie_uncentered_quadratic`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_quadratic`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_norm_sq`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_clm`,
`PaperLib.ProbabilityTheory.secondOrderTweedie_norm_sq_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal Gradient RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

section ScoreAndLogHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Score vector field `∇ (fun y ↦ Real.log (ouSmoothedPDF P σ y)) u` of the OU-smoothed
density of `P` at noise scale `σ`. -/
def ouScore (P : Measure E) (σ : ℝ) (u : E) : E :=
  ∇ (fun y ↦ Real.log (ouSmoothedPDF P σ y)) u

/-- Defining formula for `PaperLib.ProbabilityTheory.ouScore`. -/
theorem ouScore_def (P : Measure E) (σ : ℝ) (u : E) :
    ouScore P σ u = ∇ (fun y ↦ Real.log (ouSmoothedPDF P σ y)) u := by rfl

/-- Vanishing of `PaperLib.ProbabilityTheory.ouScore` when `σ ≤ 0`. -/
@[simp]
theorem ouScore_of_nonpos (P : Measure E) {σ : ℝ} (hσ : σ ≤ 0) (u : E) :
    ouScore P σ u = 0 := by
  have hfun : (fun y : E ↦ Real.log (ouSmoothedPDF P σ y)) = fun _ ↦ 0 := by
    ext y
    simp [ouSmoothedPDF_of_nonpos P hσ y]
  simp [ouScore_def, hfun]

/-- Log-Hessian operator `fderiv ℝ (ouScore P σ) u` of the OU-smoothed density. -/
def ouLogHessian (P : Measure E) (σ : ℝ) (u : E) : E →L[ℝ] E :=
  fderiv ℝ (ouScore P σ) u

/-- Defining formula for `PaperLib.ProbabilityTheory.ouLogHessian`. -/
theorem ouLogHessian_def (P : Measure E) (σ : ℝ) (u : E) :
    ouLogHessian P σ u = fderiv ℝ (ouScore P σ) u := by rfl

/-- Vanishing of `PaperLib.ProbabilityTheory.ouLogHessian` when `σ ≤ 0`. -/
@[simp]
theorem ouLogHessian_of_nonpos (P : Measure E) {σ : ℝ} (hσ : σ ≤ 0) (u : E) :
    ouLogHessian P σ u = 0 := by
  have hfun : ouScore P σ = fun _ ↦ (0 : E) := funext (ouScore_of_nonpos P hσ)
  simp [ouLogHessian_def, hfun]

/-- Centered reverse residual `(u - √(1 - σ ^ 2) • x) + σ ^ 2 • ouScore P σ u`, having
conditional mean `0` under `ouReverseKernel P σ u` for `0 < σ ≤ 1`. -/
def ouResidual (P : Measure E) (σ : ℝ) (u x : E) : E :=
  (u - √(1 - σ ^ 2) • x) + σ ^ 2 • ouScore P σ u

/-- Defining formula for `PaperLib.ProbabilityTheory.ouResidual`. -/
theorem ouResidual_def (P : Measure E) (σ : ℝ) (u x : E) :
    ouResidual P σ u x = (u - √(1 - σ ^ 2) • x) + σ ^ 2 • ouScore P σ u := by rfl

section BorelScore

variable [BorelSpace E]

/-- At `σ = 1`, `PaperLib.ProbabilityTheory.ouScore P 1 u = -u` for every finite nonzero measure
`P`. -/
@[simp]
theorem ouScore_sigma_one (P : Measure E) [IsFiniteMeasure P] [NeZero P] (u : E) :
    ouScore P 1 u = -u :=
  gradient_log_ouSmoothedPDF_sigma_one P u

/-- Score of `stdGaussian E` equals `-u` for all `0 < σ ≤ 1`. -/
theorem ouScore_stdGaussian {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ouScore (stdGaussian E) σ u = -u :=
  gradient_log_ouSmoothedPDF_stdGaussian hσ₀ hσ₁ u

/-- Ratio representation `ouScore P σ u = (ouSmoothedPDF P σ u)⁻¹ • ∇ (ouSmoothedPDF P σ) u`
for `σ > 0` and any finite nonzero Borel measure `P`. -/
theorem ouScore_eq_inv_smul_gradient (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ : ℝ} (hσ : 0 < σ) (u : E) :
    ouScore P σ u = (ouSmoothedPDF P σ u)⁻¹ • ∇ (ouSmoothedPDF P σ) u := by
  rw [ouScore_def, (hasGradientAt_log_ouSmoothedPDF P hσ u).gradient,
    (hasGradientAt_ouSmoothedPDF P hσ u).gradient]

/-- Tweedie posterior-mean formula in terms of `ouScore` and `ouReverseKernel` (`0 < σ ≤ 1`). -/
theorem ouScore_eq_ouReverseKernel (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ouScore P σ u =
      -(σ ^ 2)⁻¹ • u + (√(1 - σ ^ 2) / σ ^ 2) • ∫ x, x ∂(ouReverseKernel P σ u) :=
  gradient_log_ouSmoothedPDF_eq_ouReverseKernel P hσ₀ hσ₁ u

/-- At `σ = 1`, `PaperLib.ProbabilityTheory.ouLogHessian P 1 u = -ContinuousLinearMap.id ℝ E` for
every finite nonzero Borel measure `P`. -/
@[simp]
theorem ouLogHessian_sigma_one (P : Measure E) [IsFiniteMeasure P] [NeZero P] (u : E) :
    ouLogHessian P 1 u = -ContinuousLinearMap.id ℝ E := by
  have hfun : ouScore P 1 = fun y : E ↦ -y := funext (ouScore_sigma_one P)
  have hder : HasFDerivAt (fun y : E ↦ -y) (-ContinuousLinearMap.id ℝ E) u :=
    (hasFDerivAt_id u).neg
  rw [ouLogHessian_def, hfun, hder.fderiv]

/-- Log-Hessian of `stdGaussian E` equals `-ContinuousLinearMap.id ℝ E` for all `0 < σ ≤ 1`. -/
theorem ouLogHessian_stdGaussian {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ouLogHessian (stdGaussian E) σ u = -ContinuousLinearMap.id ℝ E := by
  have hfun : ouScore (stdGaussian E) σ = fun y : E ↦ -y :=
    funext (ouScore_stdGaussian hσ₀ hσ₁)
  have hder : HasFDerivAt (fun y : E ↦ -y) (-ContinuousLinearMap.id ℝ E) u :=
    (hasFDerivAt_id u).neg
  rw [ouLogHessian_def, hfun, hder.fderiv]

/-- At `σ = 1`, `PaperLib.ProbabilityTheory.ouResidual P 1 u x` vanishes identically for any finite
nonzero Borel measure `P`. -/
@[simp]
theorem ouResidual_sigma_one (P : Measure E) [IsFiniteMeasure P] [NeZero P] (u x : E) :
    ouResidual P 1 u x = 0 := by
  simp [ouResidual_def]

end BorelScore

end ScoreAndLogHessian

section SecondOrderDifferentiation

section KernelSecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_rankOne_ouKernel_right (σ : ℝ) (u : E) :
    Continuous (fun x : E ↦
      InnerProductSpace.rankOne ℝ (u - √(1 - σ ^ 2) • x) (u - √(1 - σ ^ 2) • x)) := by
  have hz : Continuous (fun x : E ↦ u - √(1 - σ ^ 2) • x) := by fun_prop
  exact (InnerProductSpace.rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).continuous₂.comp₂ hz hz

private lemma continuous_rankOne_ouKernel_left (σ : ℝ) (x : E) :
    Continuous (fun u : E ↦
      InnerProductSpace.rankOne ℝ (u - √(1 - σ ^ 2) • x) (u - √(1 - σ ^ 2) • x)) := by
  have hz : Continuous (fun u : E ↦ u - √(1 - σ ^ 2) • x) := by fun_prop
  exact (InnerProductSpace.rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).continuous₂.comp₂ hz hz

/-- Pointwise spatial Fr\'echet derivative of the kernel gradient vector field
`y ↦ ouKernelPDF σ y x • (-(σ ^ 2)⁻¹ • (y - √(1 - σ ^ 2) • x))` for `σ > 0`. -/
theorem hasFDerivAt_ouKernelPDF_gradient_left [CompleteSpace E] {σ : ℝ} (hσ : 0 < σ) (u x : E) :
    HasFDerivAt
      (fun y ↦ ouKernelPDF σ y x • (-(σ ^ 2)⁻¹ • (y - √(1 - σ ^ 2) • x)))
      (ouKernelPDF σ u x •
        ((σ ^ 4)⁻¹ •
            InnerProductSpace.rankOne ℝ (u - √(1 - σ ^ 2) • x) (u - √(1 - σ ^ 2) • x) -
          (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E))
      u := by
  let z : E := u - √(1 - σ ^ 2) • x
  let f : E → ℝ := fun y ↦ ouKernelPDF σ y x
  let g : E → E := fun y ↦ -(σ ^ 2)⁻¹ • (y - √(1 - σ ^ 2) • x)
  have hf : HasFDerivAt f ((toDual ℝ E) (f u • g u)) u :=
    (hasGradientAt_ouKernelPDF_left hσ u x).hasFDerivAt
  have hg : HasFDerivAt g (-(σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E) u :=
    ((hasFDerivAt_id u).sub_const (√(1 - σ ^ 2) • x)).const_smul (-(σ ^ 2)⁻¹)
  refine (hf.smul hg).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, toDual_apply_apply, InnerProductSpace.rankOne_apply]
  dsimp only [f, g, z]
  generalize ouKernelPDF σ u x = c
  generalize u - √(1 - σ ^ 2) • x = w
  rw [real_inner_smul_left, real_inner_smul_left, smul_smul, smul_smul, smul_sub,
    smul_smul, smul_smul, add_comm]
  have h1 : c * (-(σ ^ 2)⁻¹ * ⟪w, v⟫) * -(σ ^ 2)⁻¹ = c * (σ ^ 4)⁻¹ * ⟪w, v⟫ := by ring
  have h2 : (c * -(σ ^ 2)⁻¹) • v = -(c • (σ ^ 2)⁻¹ • v) := by
    rw [smul_smul, ← neg_smul (R := ℝ)]; congr 1; ring
  rw [h1, h2, ← sub_eq_add_neg]

/-- Uniform global operator-norm bound on the spatial Fr\'echet derivative of the kernel gradient
vector field for `σ > 0`. -/
theorem norm_ouKernelPDF_hessian_le {σ : ℝ} (hσ : 0 < σ) (y x : E) :
    ‖ouKernelPDF σ y x •
        ((σ ^ 4)⁻¹ •
            InnerProductSpace.rankOne ℝ (y - √(1 - σ ^ 2) • x) (y - √(1 - σ ^ 2) • x) -
          (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤
      2 * (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (σ ^ 2)⁻¹ := by
  let z : E := y - √(1 - σ ^ 2) • x
  let r : ℝ := ‖z‖ / σ
  have hexp_bound : (r ^ 2 + 1) * exp (-r ^ 2 / 2) ≤ 2 := by
    have hpoly : r ^ 2 + 1 ≤ 2 * exp (r ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (r ^ 2 / 2)]
    calc (r ^ 2 + 1) * exp (-r ^ 2 / 2)
        ≤ (2 * exp (r ^ 2 / 2)) * exp (-r ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right hpoly (exp_pos _).le
      _ = 2 := by
          rw [mul_assoc, ← exp_add, show r ^ 2 / 2 + -r ^ 2 / 2 = 0 by ring, exp_zero, mul_one]
  have hinner :
      ‖(σ ^ 4)⁻¹ • InnerProductSpace.rankOne ℝ z z -
          (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤
        (σ ^ 4)⁻¹ * ‖z‖ ^ 2 + (σ ^ 2)⁻¹ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hσ.le 4)),
        InnerProductSpace.norm_rankOne, ← sq]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg σ))]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg σ)) ContinuousLinearMap.norm_id_le
  have hnorm_kern :
      ‖ouKernelPDF σ y x •
          ((σ ^ 4)⁻¹ • InnerProductSpace.rankOne ℝ z z -
            (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤
        ouKernelPDF σ y x * ((σ ^ 4)⁻¹ * ‖z‖ ^ 2 + (σ ^ 2)⁻¹) := by
    rw [norm_smul, Real.norm_of_nonneg (ouKernelPDF_nonneg σ y x)]
    exact mul_le_mul_of_nonneg_left hinner (ouKernelPDF_nonneg σ y x)
  have hfac :
      ouKernelPDF σ y x * ((σ ^ 4)⁻¹ * ‖z‖ ^ 2 + (σ ^ 2)⁻¹) =
        (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (σ ^ 2)⁻¹ *
          ((r ^ 2 + 1) * exp (-r ^ 2 / 2)) := by
    rw [ouKernelPDF_of_pos hσ]
    have hexp : -‖z‖ ^ 2 / (2 * σ ^ 2) = -r ^ 2 / 2 := by
      simp only [r, div_pow]; field_simp [hσ.ne']
    have hz : ‖z‖ ^ 2 = r ^ 2 * σ ^ 2 := by
      simp only [r, div_pow]; field_simp [hσ.ne']
    change (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖z‖ ^ 2 / (2 * σ ^ 2)) *
        ((σ ^ 4)⁻¹ * ‖z‖ ^ 2 + (σ ^ 2)⁻¹) = _
    rw [hexp, hz]
    field_simp [hσ.ne']
  calc ‖ouKernelPDF σ y x •
          ((σ ^ 4)⁻¹ • InnerProductSpace.rankOne ℝ z z -
            (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E)‖
      ≤ (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (σ ^ 2)⁻¹ *
          ((r ^ 2 + 1) * exp (-r ^ 2 / 2)) := hnorm_kern.trans_eq hfac
    _ ≤ (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (σ ^ 2)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = 2 * (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (σ ^ 2)⁻¹ := by ring

end KernelSecondOrder

section SmoothedHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Second derivative under the integral sign for `∇ (ouSmoothedPDF P σ)` (`σ > 0`), valid for
any finite Borel measure `P` with no moment hypotheses. -/
theorem hasFDerivAt_gradient_ouSmoothedPDF (P : Measure E) [IsFiniteMeasure P] {σ : ℝ}
    (hσ : 0 < σ) (u : E) :
    HasFDerivAt (∇ (ouSmoothedPDF P σ))
      (∫ x, ouKernelPDF σ u x •
        ((σ ^ 4)⁻¹ •
            InnerProductSpace.rankOne ℝ (u - √(1 - σ ^ 2) • x) (u - √(1 - σ ^ 2) • x) -
          (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E) ∂P)
      u := by
  let v : E → E → E := fun y x ↦ ouKernelPDF σ y x • (-(σ ^ 2)⁻¹ • (y - √(1 - σ ^ 2) • x))
  let H : E → E → (E →L[ℝ] E) := fun y x ↦
    ouKernelPDF σ y x •
      ((σ ^ 4)⁻¹ • InnerProductSpace.rankOne ℝ (y - √(1 - σ ^ 2) • x) (y - √(1 - σ ^ 2) • x) -
        (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E)
  let C : ℝ := (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * σ⁻¹
  let B : ℝ := 2 * (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (σ ^ 2)⁻¹
  have hv_cont : ∀ y, Continuous (fun x ↦ v y x) := fun y ↦ by
    unfold v; fun_prop
  have hH_cont : ∀ y, Continuous (fun x ↦ H y x) := fun y ↦ by
    have hro := continuous_rankOne_ouKernel_right σ y
    unfold H; fun_prop
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦ (hv_cont y).aestronglyMeasurable)
    ((integrable_const C).mono' (hv_cont u).aestronglyMeasurable
      (ae_of_all P fun x ↦ norm_ouKernelPDF_gradient_le hσ u x))
    (hH_cont u).aestronglyMeasurable
    (ae_of_all P fun x y _ ↦ norm_ouKernelPDF_hessian_le hσ y x)
    (integrable_const B)
    (ae_of_all P fun x y _ ↦ hasFDerivAt_ouKernelPDF_gradient_left hσ y x)
  have hgrad_eq : ∇ (ouSmoothedPDF P σ) = fun y ↦ ∫ x, v y x ∂P :=
    funext fun y ↦ (hasGradientAt_ouSmoothedPDF P hσ y).gradient
  rw [hgrad_eq]
  exact hfderiv

/-- Exact Fr\'echet derivative of `ouScore P σ` at `u` for `σ > 0` and any finite nonzero
Borel measure `P`. -/
theorem hasFDerivAt_ouScore (P : Measure E) [IsFiniteMeasure P] [NeZero P] {σ : ℝ} (hσ : 0 < σ)
    (u : E) :
    HasFDerivAt (ouScore P σ)
      ((ouSmoothedPDF P σ u)⁻¹ •
          (∫ x, ouKernelPDF σ u x •
            ((σ ^ 4)⁻¹ •
                InnerProductSpace.rankOne ℝ (u - √(1 - σ ^ 2) • x) (u - √(1 - σ ^ 2) • x) -
              (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E) ∂P) -
        InnerProductSpace.rankOne ℝ (ouScore P σ u) (ouScore P σ u))
      u := by
  let q : E → ℝ := ouSmoothedPDF P σ
  let g : E → E := ∇ (ouSmoothedPDF P σ)
  have hq_pos : 0 < q u := ouSmoothedPDF_pos P hσ u
  have hq : HasFDerivAt q ((toDual ℝ E) (g u)) u := by
    simpa only [q, g, (hasGradientAt_ouSmoothedPDF P hσ u).gradient] using
      (hasGradientAt_ouSmoothedPDF P hσ u).hasFDerivAt
  have hq_inv : HasFDerivAt (fun y ↦ (q y)⁻¹) (-(q u ^ 2)⁻¹ • (toDual ℝ E) (g u)) u := by
    refine ((hasDerivAt_inv hq_pos.ne').comp_hasFDerivAt u hq).congr_fderiv ?_
    ext v
    simp only [smul_apply, toDual_apply_apply, smul_eq_mul]
  have hg := hasFDerivAt_gradient_ouSmoothedPDF P hσ u
  have hscore_eq : ouScore P σ = fun y ↦ (q y)⁻¹ • g y :=
    funext (ouScore_eq_inv_smul_gradient P hσ)
  rw [hscore_eq]
  refine (hq_inv.smul hg).congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    toDual_apply_apply, InnerProductSpace.rankOne_apply, smul_eq_mul]
  dsimp only [q, g]
  rw [real_inner_smul_left, smul_smul, sub_eq_add_neg ((ouSmoothedPDF P σ u)⁻¹ • _),
    ← neg_smul (R := ℝ)]
  have hc : -(ouSmoothedPDF P σ u ^ 2)⁻¹ * ⟪∇ (ouSmoothedPDF P σ) u, v⟫ =
      -((ouSmoothedPDF P σ u)⁻¹ * ⟪∇ (ouSmoothedPDF P σ) u, v⟫ * (ouSmoothedPDF P σ u)⁻¹) := by
    field_simp [hq_pos.ne']
  rw [hc]

/-- Differentiability of `ouScore P σ` at every `u : E` for `σ > 0` and any finite nonzero
Borel measure `P`. -/
theorem differentiableAt_ouScore (P : Measure E) [IsFiniteMeasure P] [NeZero P] {σ : ℝ}
    (hσ : 0 < σ) (u : E) : DifferentiableAt ℝ (ouScore P σ) u :=
  (hasFDerivAt_ouScore P hσ u).differentiableAt

/-- Global differentiability of `ouScore P σ` for every finite nonzero Borel measure `P` and
every `σ : ℝ`. -/
theorem differentiable_ouScore (P : Measure E) [IsFiniteMeasure P] [NeZero P] (σ : ℝ) :
    Differentiable ℝ (ouScore P σ) := by
  by_cases hσ : 0 < σ
  · exact differentiableAt_ouScore P hσ
  · have hzero : ouScore P σ = fun _ ↦ (0 : E) := funext (ouScore_of_nonpos P (le_of_not_gt hσ))
    rw [hzero]
    exact differentiable_const 0

/-- Explicit integral formula for `ouLogHessian P σ u` for `σ > 0` and any finite nonzero Borel
measure `P`. -/
theorem ouLogHessian_eq (P : Measure E) [IsFiniteMeasure P] [NeZero P] {σ : ℝ} (hσ : 0 < σ)
    (u : E) :
    ouLogHessian P σ u =
      (ouSmoothedPDF P σ u)⁻¹ •
          (∫ x, ouKernelPDF σ u x •
            ((σ ^ 4)⁻¹ •
                InnerProductSpace.rankOne ℝ (u - √(1 - σ ^ 2) • x) (u - √(1 - σ ^ 2) • x) -
              (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E) ∂P) -
        InnerProductSpace.rankOne ℝ (ouScore P σ u) (ouScore P σ u) :=
  (hasFDerivAt_ouScore P hσ u).fderiv

/-- Symmetry of the log-Hessian operator `ouLogHessian P σ u` for every finite nonzero Borel
measure `P`, `σ : ℝ`, and `u : E`. -/
theorem isSymmetric_ouLogHessian (P : Measure E) [IsFiniteMeasure P] [NeZero P] (σ : ℝ)
    (u : E) : (ouLogHessian P σ u : E →ₗ[ℝ] E).IsSymmetric := by
  by_cases hσ : 0 < σ
  · refine TauCeti.isSymmetric_of_hasFDerivAt_gradient
      (f := fun y ↦ Real.log (ouSmoothedPDF P σ y)) (x := u) ?_ ?_
    · exact Filter.Eventually.of_forall fun y ↦
        (hasGradientAt_log_ouSmoothedPDF P hσ y).differentiableAt
    · exact (hasFDerivAt_ouScore P hσ u).congr_fderiv (ouLogHessian_eq P hσ u).symm
  · rw [ouLogHessian_of_nonpos P (le_of_not_gt hσ) u]
    intro x y; simp

/-- Continuity of `ouScore P σ` for every finite nonzero Borel measure `P` and `σ : ℝ`. -/
@[fun_prop]
theorem continuous_ouScore (P : Measure E) [IsFiniteMeasure P] [NeZero P] (σ : ℝ) :
    Continuous (ouScore P σ) :=
  (differentiable_ouScore P σ).continuous

/-- Continuity of `ouLogHessian P σ` for every finite nonzero Borel measure `P` and `σ : ℝ`. -/
@[fun_prop]
theorem continuous_ouLogHessian (P : Measure E) [IsFiniteMeasure P] [NeZero P] (σ : ℝ) :
    Continuous (ouLogHessian P σ) := by
  by_cases hσ : 0 < σ
  · have h_eq : ouLogHessian P σ = fun u ↦
        (ouSmoothedPDF P σ u)⁻¹ •
            (∫ x, ouKernelPDF σ u x •
              ((σ ^ 4)⁻¹ •
                  InnerProductSpace.rankOne ℝ (u - √(1 - σ ^ 2) • x) (u - √(1 - σ ^ 2) • x) -
                (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E) ∂P) -
          InnerProductSpace.rankOne ℝ (ouScore P σ u) (ouScore P σ u) :=
      funext (ouLogHessian_eq P hσ)
    rw [h_eq]
    let H : E → E → (E →L[ℝ] E) := fun u x ↦
      ouKernelPDF σ u x •
        ((σ ^ 4)⁻¹ • InnerProductSpace.rankOne ℝ (u - √(1 - σ ^ 2) • x) (u - √(1 - σ ^ 2) • x) -
          (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E)
    let B : ℝ := 2 * (2 * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (σ ^ 2)⁻¹
    have hint_cont : Continuous (fun u ↦ ∫ x, H u x ∂P) :=
      continuous_of_dominated
        (fun u ↦ by
          have hro := continuous_rankOne_ouKernel_right σ u
          exact (by unfold H; fun_prop : Continuous (fun x ↦ H u x)).aestronglyMeasurable)
        (fun u ↦ ae_of_all P fun x ↦ norm_ouKernelPDF_hessian_le hσ u x)
        (integrable_const B)
        (ae_of_all P fun x ↦ by
          have hro := continuous_rankOne_ouKernel_left σ x
          unfold H; fun_prop)
    have hinv_cont : Continuous (fun u ↦ (ouSmoothedPDF P σ u)⁻¹) :=
      (continuous_ouSmoothedPDF P σ).inv₀ fun u ↦ (ouSmoothedPDF_pos P hσ u).ne'
    have hro_cont : Continuous (fun u ↦ InnerProductSpace.rankOne ℝ (ouScore P σ u)
        (ouScore P σ u)) :=
      (InnerProductSpace.rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).continuous₂.comp₂
        (continuous_ouScore P σ) (continuous_ouScore P σ)
    exact (hinv_cont.smul hint_cont).sub hro_cont
  · have hzero : ouLogHessian P σ = fun _ ↦ 0 := funext (ouLogHessian_of_nonpos P (le_of_not_gt hσ))
    rw [hzero]; exact continuous_const

/-- Borel measurability of `ouScore P σ` for any Borel measure `P` and `σ : ℝ`. -/
@[fun_prop]
theorem measurable_ouScore (P : Measure E) (σ : ℝ) : Measurable (ouScore P σ) :=
  TauCeti.measurable_gradient _

/-- Borel measurability of `ouLogHessian P σ` for any Borel measure `P` and `σ : ℝ`. -/
@[fun_prop]
theorem measurable_ouLogHessian (P : Measure E) (σ : ℝ) : Measurable (ouLogHessian P σ) :=
  measurable_fderiv ℝ _

end SmoothedHessian

end SecondOrderDifferentiation

section SecondOrderTweedie

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `ouReverseKernel P σ u` is a probability measure for `0 < σ ≤ 1` whenever `P` is a finite
nonzero Borel measure. -/
theorem isProbabilityMeasure_ouReverseKernel_of_finite (P : Measure E) [IsFiniteMeasure P]
    [NeZero P] {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    IsProbabilityMeasure (ouReverseKernel P σ u) := by
  rw [ouReverseKernel_apply_of_mem_Ioc P hσ₀ hσ₁ u]
  rcases hσ₁.eq_or_lt with rfl | hlt
  · simp only [sq, one_mul, sub_self, sqrt_zero, zero_smul, div_one]
    exact isProbabilityMeasure_expQuadLinearTilt_of_integrable P (by simp)
  · exact isProbabilityMeasure_expQuadLinearTilt P _ (div_pos (by nlinarith) (sq_pos_of_pos hσ₀))

private lemma isFiniteMeasure_ouReverseKernel_of_finite (P : Measure E) [IsFiniteMeasure P]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    IsFiniteMeasure (ouReverseKernel P σ u) := by
  by_cases hP : NeZero P
  · have := isProbabilityMeasure_ouReverseKernel_of_finite P hσ₀ hσ₁ u; infer_instance
  · have hzero : P = 0 := not_neZero.mp hP
    subst hzero
    rw [ouReverseKernel_apply_of_mem_Ioc 0 hσ₀ hσ₁ u, expQuadLinearTilt_zero_measure]
    infer_instance

/-- Integrability of `x ↦ ouResidual P σ u x` under `ouReverseKernel P σ u` for `0 < σ ≤ 1`. -/
theorem integrable_ouResidual (P : Measure E) [IsFiniteMeasure P] {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    Integrable (ouResidual P σ u) (ouReverseKernel P σ u) := by
  have : IsFiniteMeasure (ouReverseKernel P σ u) :=
    isFiniteMeasure_ouReverseKernel_of_finite P hσ₀ hσ₁ u
  rcases hσ₁.eq_or_lt with rfl | hlt
  · have hconst : ouResidual P 1 u = fun _ ↦ u + ouScore P 1 u := by ext x; simp [ouResidual_def]
    rw [hconst]; exact integrable_const _
  · exact ((integrable_const u).sub ((integrable_id_ouReverseKernel P hσ₀ hlt u).smul _)).add
      (integrable_const _)

/-- Integrability of `x ↦ ‖ouResidual P σ u x‖ ^ 2` under `ouReverseKernel P σ u` for
`0 < σ ≤ 1`. -/
theorem integrable_norm_sq_ouResidual (P : Measure E) [IsFiniteMeasure P] {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    Integrable (fun x ↦ ‖ouResidual P σ u x‖ ^ 2) (ouReverseKernel P σ u) := by
  have : IsFiniteMeasure (ouReverseKernel P σ u) :=
    isFiniteMeasure_ouReverseKernel_of_finite P hσ₀ hσ₁ u
  rcases hσ₁.eq_or_lt with rfl | hlt
  · have hconst : (fun x ↦ ‖ouResidual P 1 u x‖ ^ 2) = fun _ ↦ ‖u + ouScore P 1 u‖ ^ 2 := by
      ext x; simp [ouResidual_def]
    rw [hconst]; exact integrable_const _
  · have hs : 0 < (1 - σ ^ 2) / σ ^ 2 := div_pos (by nlinarith) (sq_pos_of_pos hσ₀)
    have hnorm2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) (ouReverseKernel P σ u) := by
      rw [ouReverseKernel_apply_of_mem_Ioc P hσ₀ hlt.le u]
      exact integrable_norm_pow_expQuadLinearTilt P _ hs 2
    let c : E := u + σ ^ 2 • ouScore P σ u
    have hcont : Continuous (fun x ↦ ‖ouResidual P σ u x‖ ^ 2) := by unfold ouResidual; fun_prop
    refine ((integrable_const (2 * ‖c‖ ^ 2)).add
      (hnorm2.const_mul (2 * (1 - σ ^ 2)))).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri : ‖ouResidual P σ u x‖ ≤ ‖c‖ + √(1 - σ ^ 2) * ‖x‖ := by
      have hsub : ouResidual P σ u x = c - √(1 - σ ^ 2) • x := by simp [ouResidual_def, c]; abel
      rw [hsub]
      calc ‖c - √(1 - σ ^ 2) • x‖ ≤ ‖c‖ + ‖√(1 - σ ^ 2) • x‖ := norm_sub_le _ _
        _ = ‖c‖ + √(1 - σ ^ 2) * ‖x‖ := by
            rw [norm_smul, Real.norm_of_nonneg (sqrt_nonneg _)]
    have h1s : 0 ≤ 1 - σ ^ 2 := by nlinarith
    calc ‖ouResidual P σ u x‖ ^ 2 ≤ (‖c‖ + √(1 - σ ^ 2) * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖c‖ ^ 2 + 2 * (√(1 - σ ^ 2) * ‖x‖) ^ 2 := by
          nlinarith [sq_nonneg (‖c‖ - √(1 - σ ^ 2) * ‖x‖)]
      _ = 2 * ‖c‖ ^ 2 + 2 * (1 - σ ^ 2) * ‖x‖ ^ 2 := by rw [mul_pow, sq_sqrt h1s]; ring

/-- Reverse conditional mean of `u - √(1 - σ ^ 2) • x` under `ouReverseKernel P σ u` equals
`-(σ ^ 2) • ouScore P σ u` for `0 < σ ≤ 1`. -/
theorem integral_sub_sqrt_ouReverseKernel (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ∫ x, (u - √(1 - σ ^ 2) • x) ∂(ouReverseKernel P σ u) = -(σ ^ 2) • ouScore P σ u := by
  have := isProbabilityMeasure_ouReverseKernel_of_finite P hσ₀ hσ₁ u
  have hs_eq : ouScore P σ u =
      -(σ ^ 2)⁻¹ • ∫ x, (u - √(1 - σ ^ 2) • x) ∂(ouReverseKernel P σ u) := by
    rw [ouScore_def, (hasGradientAt_log_ouSmoothedPDF P hσ₀ u).gradient,
      ← integral_ouReverseKernel_eq_div P hσ₀ hσ₁ u, integral_smul]
  rw [hs_eq, smul_smul]
  have hmul : -(σ ^ 2) * -(σ ^ 2)⁻¹ = (1 : ℝ) := by
    rw [neg_mul_neg, mul_inv_cancel₀ (sq_pos_of_pos hσ₀).ne']
  rw [hmul, one_smul]

/-- Conditional centeredness of the OU residual under `ouReverseKernel P σ u`:
`∫ x, ouResidual P σ u x ∂(ouReverseKernel P σ u) = 0` for `0 < σ ≤ 1`. -/
theorem integral_ouResidual_eq_zero (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    ∫ x, ouResidual P σ u x ∂(ouReverseKernel P σ u) = 0 := by
  have := isProbabilityMeasure_ouReverseKernel_of_finite P hσ₀ hσ₁ u
  have h1 : Integrable (fun x ↦ u - √(1 - σ ^ 2) • x) (ouReverseKernel P σ u) := by
    refine ((integrable_ouResidual P hσ₀ hσ₁ u).sub
      (integrable_const (σ ^ 2 • ouScore P σ u))).congr (ae_of_all _ fun x ↦ ?_)
    simp [ouResidual_def]
  change ∫ x, ((u - √(1 - σ ^ 2) • x) + σ ^ 2 • ouScore P σ u) ∂(ouReverseKernel P σ u) = 0
  rw [integral_add h1 (integrable_const _), integral_sub_sqrt_ouReverseKernel P hσ₀ hσ₁ u,
    integral_const, probReal_univ, one_smul, neg_smul, neg_add_cancel]

private lemma integrable_inner_ouResidual (P : Measure E) [IsFiniteMeasure P] {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u w : E) :
    Integrable (fun x ↦ ⟪w, ouResidual P σ u x⟫) (ouReverseKernel P σ u) :=
  (innerSL ℝ w).integrable_comp (integrable_ouResidual P hσ₀ hσ₁ u)

/-- Integrability of products `⟪w, ouResidual P σ u x⟫ * ⟪v, ouResidual P σ u x⟫` under
`ouReverseKernel P σ u` for `0 < σ ≤ 1`. -/
theorem integrable_inner_mul_inner_ouResidual (P : Measure E) [IsFiniteMeasure P] {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u v w : E) :
    Integrable (fun x ↦ ⟪w, ouResidual P σ u x⟫ * ⟪v, ouResidual P σ u x⟫)
      (ouReverseKernel P σ u) := by
  have hsq := (integrable_norm_sq_ouResidual P hσ₀ hσ₁ u).const_mul (‖w‖ * ‖v‖)
  have hcont : Continuous (fun x ↦ ⟪w, ouResidual P σ u x⟫ * ⟪v, ouResidual P σ u x⟫) := by
    unfold ouResidual; fun_prop
  refine hsq.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |⟪w, ouResidual P σ u x⟫| * |⟪v, ouResidual P σ u x⟫|
      ≤ (‖w‖ * ‖ouResidual P σ u x‖) * (‖v‖ * ‖ouResidual P σ u x‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
    _ = ‖w‖ * ‖v‖ * ‖ouResidual P σ u x‖ ^ 2 := by ring

private lemma integrable_inner_mul_inner_sub_sqrt (P : Measure E) [IsFiniteMeasure P] {σ : ℝ}
    (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u v w : E) :
    Integrable (fun x ↦ ⟪w, u - √(1 - σ ^ 2) • x⟫ * ⟪v, u - √(1 - σ ^ 2) • x⟫)
      (ouReverseKernel P σ u) := by
  have h1 := integrable_inner_mul_inner_ouResidual P hσ₀ hσ₁ u v w
  have h2 := (integrable_inner_ouResidual P hσ₀ hσ₁ u w).mul_const (σ ^ 2 * ⟪v, ouScore P σ u⟫)
  have h3 := (integrable_inner_ouResidual P hσ₀ hσ₁ u v).const_mul (σ ^ 2 * ⟪w, ouScore P σ u⟫)
  have : IsFiniteMeasure (ouReverseKernel P σ u) :=
    isFiniteMeasure_ouReverseKernel_of_finite P hσ₀ hσ₁ u
  have h4 := integrable_const (μ := ouReverseKernel P σ u)
    (σ ^ 4 * (⟪w, ouScore P σ u⟫ * ⟪v, ouScore P σ u⟫))
  refine (((h1.sub h2).sub h3).add h4).congr (ae_of_all _ fun x ↦ ?_)
  have hsub : u - √(1 - σ ^ 2) • x = ouResidual P σ u x - σ ^ 2 • ouScore P σ u := by
    simp [ouResidual_def]
  simp only [Pi.add_apply, Pi.sub_apply, hsub, inner_sub_right, real_inner_smul_right]
  ring

/-- **Uncentered second-order multivariate Tweedie quadratic identity** (`0 < σ ≤ 1`):
`∫ x, ⟪w, u - √(1 - σ ^ 2) • x⟫ * ⟪v, u - √(1 - σ ^ 2) • x⟫ ∂(ouReverseKernel P σ u) =
  σ ^ 4 * ⟪w, ouLogHessian P σ u v⟫ + σ ^ 4 * ⟪w, ouScore P σ u⟫ * ⟪v, ouScore P σ u⟫ +
  σ ^ 2 * ⟪w, v⟫`. -/
theorem secondOrderTweedie_uncentered_quadratic (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u v w : E) :
    ∫ x, ⟪w, u - √(1 - σ ^ 2) • x⟫ * ⟪v, u - √(1 - σ ^ 2) • x⟫ ∂(ouReverseKernel P σ u) =
      σ ^ 4 * ⟪w, ouLogHessian P σ u v⟫ +
        σ ^ 4 * ⟪w, ouScore P σ u⟫ * ⟪v, ouScore P σ u⟫ + σ ^ 2 * ⟪w, v⟫ := by
  have := isProbabilityMeasure_ouReverseKernel_of_finite P hσ₀ hσ₁ u
  let H : E → E →L[ℝ] E := fun x ↦
    (σ ^ 4)⁻¹ •
        InnerProductSpace.rankOne ℝ (u - √(1 - σ ^ 2) • x) (u - √(1 - σ ^ 2) • x) -
      (σ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ E
  have hcontH : Continuous H := by
    have hro := continuous_rankOne_ouKernel_right σ u
    unfold H; fun_prop
  have hH_int_R : Integrable H (ouReverseKernel P σ u) := by
    have h2 := integrable_norm_sq_ouResidual P hσ₀ hσ₁ u
    have h3 : Integrable (fun x ↦ ‖u - √(1 - σ ^ 2) • x‖ ^ 2) (ouReverseKernel P σ u) := by
      let c : E := σ ^ 2 • ouScore P σ u
      refine ((h2.const_mul 2).add (integrable_const (2 * ‖c‖ ^ 2))).mono'
        (by fun_prop : Continuous fun x ↦ ‖u - √(1 - σ ^ 2) • x‖ ^ 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsub : u - √(1 - σ ^ 2) • x = ouResidual P σ u x - c := by simp [ouResidual_def, c]
      rw [hsub]
      calc ‖ouResidual P σ u x - c‖ ^ 2 ≤ (‖ouResidual P σ u x‖ + ‖c‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        _ ≤ 2 * ‖ouResidual P σ u x‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
            nlinarith [sq_nonneg (‖ouResidual P σ u x‖ - ‖c‖)]
    have hnorm : Integrable (fun x : E ↦ ‖H x‖) (ouReverseKernel P σ u) := by
      refine ((h3.const_mul (σ ^ 4)⁻¹).add (integrable_const (σ ^ 2)⁻¹)).mono'
        hcontH.norm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hσ₀.le 4)),
          InnerProductSpace.norm_rankOne, ← sq]
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg σ))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg σ)) ContinuousLinearMap.norm_id_le
    exact (integrable_norm_iff hcontH.aestronglyMeasurable).mp hnorm
  have happ : ⟪w, ouLogHessian P σ u v⟫ =
      ⟪w, (∫ x, H x ∂(ouReverseKernel P σ u)) v⟫ - ⟪w, ouScore P σ u⟫ * ⟪v, ouScore P σ u⟫ := by
    rw [ouLogHessian_eq P hσ₀ u, sub_apply, inner_sub_right,
      ← integral_ouReverseKernel_eq_div P hσ₀ hσ₁ u H]
    congr 1
    simp only [InnerProductSpace.inner_right_rankOne_apply]
    rw [real_inner_comm (ouScore P σ u) v]
  have hpulled : ⟪w, (∫ x, H x ∂(ouReverseKernel P σ u)) v⟫ =
      ∫ x, ⟪w, H x v⟫ ∂(ouReverseKernel P σ u) := by
    have heval : (∫ x, H x ∂(ouReverseKernel P σ u)) v =
        ∫ x, H x v ∂(ouReverseKernel P σ u) :=
      ((ContinuousLinearMap.apply ℝ E v).integral_comp_comm hH_int_R).symm
    rw [heval]
    exact ((innerSL ℝ w).integral_comp_comm
      ((ContinuousLinearMap.apply ℝ E v).integrable_comp hH_int_R)).symm
  have hH_scalar :
      ∫ x, ⟪w, H x v⟫ ∂(ouReverseKernel P σ u) =
        (σ ^ 4)⁻¹ *
            ∫ x, ⟪w, u - √(1 - σ ^ 2) • x⟫ * ⟪v, u - √(1 - σ ^ 2) • x⟫ ∂(ouReverseKernel P σ u) -
          (σ ^ 2)⁻¹ * ⟪w, v⟫ := by
    have hcongr : (fun x ↦ ⟪w, H x v⟫) = fun x ↦
        (σ ^ 4)⁻¹ * (⟪w, u - √(1 - σ ^ 2) • x⟫ * ⟪v, u - √(1 - σ ^ 2) • x⟫) -
          (σ ^ 2)⁻¹ * ⟪w, v⟫ := by
      ext x
      simp only [H, sub_apply, smul_apply, InnerProductSpace.inner_right_rankOne_apply,
        ContinuousLinearMap.id_apply, inner_sub_right, real_inner_smul_right]
      rw [real_inner_comm v (u - √(1 - σ ^ 2) • x), inner_sub_right, real_inner_smul_right]
    rw [hcongr, integral_sub ((integrable_inner_mul_inner_sub_sqrt P hσ₀ hσ₁ u v w).const_mul _)
        (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  rw [happ, hpulled, hH_scalar]
  field_simp [hσ₀.ne']
  ring

/-- **Second-order multivariate Tweedie quadratic form** (`0 < σ ≤ 1`):
for every `u v w : E`,
`σ ^ 4 * ⟪w, ouLogHessian P σ u v⟫ + σ ^ 2 * ⟪w, v⟫ =
  ∫ x, ⟪w, ouResidual P σ u x⟫ * ⟪v, ouResidual P σ u x⟫ ∂(ouReverseKernel P σ u)`. -/
theorem secondOrderTweedie_quadratic (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u v w : E) :
    σ ^ 4 * ⟪w, ouLogHessian P σ u v⟫ + σ ^ 2 * ⟪w, v⟫ =
      ∫ x, ⟪w, ouResidual P σ u x⟫ * ⟪v, ouResidual P σ u x⟫ ∂(ouReverseKernel P σ u) := by
  have := isProbabilityMeasure_ouReverseKernel_of_finite P hσ₀ hσ₁ u
  have h1 : Integrable (fun x ↦ u - √(1 - σ ^ 2) • x) (ouReverseKernel P σ u) := by
    refine ((integrable_ouResidual P hσ₀ hσ₁ u).sub
      (integrable_const (σ ^ 2 • ouScore P σ u))).congr (ae_of_all _ fun x ↦ ?_)
    simp [ouResidual_def]
  have hw_mean :
      ∫ x, ⟪w, u - √(1 - σ ^ 2) • x⟫ ∂(ouReverseKernel P σ u) = -(σ ^ 2) * ⟪w, ouScore P σ u⟫ := by
    change ∫ x, (innerSL ℝ w) (u - √(1 - σ ^ 2) • x) ∂(ouReverseKernel P σ u) = _
    rw [(innerSL ℝ w).integral_comp_comm h1, integral_sub_sqrt_ouReverseKernel P hσ₀ hσ₁ u]
    simp only [innerSL_apply_apply, real_inner_smul_right]
  have hv_mean :
      ∫ x, ⟪v, u - √(1 - σ ^ 2) • x⟫ ∂(ouReverseKernel P σ u) = -(σ ^ 2) * ⟪v, ouScore P σ u⟫ := by
    change ∫ x, (innerSL ℝ v) (u - √(1 - σ ^ 2) • x) ∂(ouReverseKernel P σ u) = _
    rw [(innerSL ℝ v).integral_comp_comm h1, integral_sub_sqrt_ouReverseKernel P hσ₀ hσ₁ u]
    simp only [innerSL_apply_apply, real_inner_smul_right]
  have hw_int : Integrable (fun x ↦ ⟪w, u - √(1 - σ ^ 2) • x⟫) (ouReverseKernel P σ u) :=
    (innerSL ℝ w).integrable_comp h1
  have hv_int : Integrable (fun x ↦ ⟪v, u - √(1 - σ ^ 2) • x⟫) (ouReverseKernel P σ u) :=
    (innerSL ℝ v).integrable_comp h1
  let c₁ : ℝ := σ ^ 2 * ⟪v, ouScore P σ u⟫
  let c₂ : ℝ := σ ^ 2 * ⟪w, ouScore P σ u⟫
  let c₀ : ℝ := σ ^ 4 * ⟪w, ouScore P σ u⟫ * ⟪v, ouScore P σ u⟫
  have hexp :
      (fun x ↦ ⟪w, ouResidual P σ u x⟫ * ⟪v, ouResidual P σ u x⟫) = fun x ↦
        ⟪w, u - √(1 - σ ^ 2) • x⟫ * ⟪v, u - √(1 - σ ^ 2) • x⟫ +
          (c₁ * ⟪w, u - √(1 - σ ^ 2) • x⟫ + c₂ * ⟪v, u - √(1 - σ ^ 2) • x⟫ + c₀) := by
    ext x
    simp only [ouResidual_def, inner_add_right, real_inner_smul_right, c₁, c₂, c₀]
    ring
  have hc_int12 :
      Integrable (fun x ↦ c₁ * ⟪w, u - √(1 - σ ^ 2) • x⟫ + c₂ * ⟪v, u - √(1 - σ ^ 2) • x⟫)
        (ouReverseKernel P σ u) :=
    (hw_int.const_mul c₁).add (hv_int.const_mul c₂)
  have hc_int : Integrable (fun x ↦
      c₁ * ⟪w, u - √(1 - σ ^ 2) • x⟫ + c₂ * ⟪v, u - √(1 - σ ^ 2) • x⟫ + c₀)
      (ouReverseKernel P σ u) :=
    hc_int12.add (integrable_const c₀)
  rw [hexp, integral_add (integrable_inner_mul_inner_sub_sqrt P hσ₀ hσ₁ u v w) hc_int,
    integral_add hc_int12 (integrable_const c₀),
    integral_add (hw_int.const_mul c₁) (hv_int.const_mul c₂),
    integral_const_mul, integral_const_mul, hw_mean, hv_mean,
    integral_const, probReal_univ, one_smul,
    secondOrderTweedie_uncentered_quadratic P hσ₀ hσ₁ u v w]
  simp only [c₁, c₂, c₀]
  ring

/-- **Second-order multivariate Tweedie variance form** (`0 < σ ≤ 1`):
for every `u v : E`,
`∫ x, ⟪v, ouResidual P σ u x⟫ ^ 2 ∂(ouReverseKernel P σ u) =
  σ ^ 4 * ⟪v, ouLogHessian P σ u v⟫ + σ ^ 2 * ‖v‖ ^ 2`. -/
theorem secondOrderTweedie_norm_sq (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u v : E) :
    ∫ x, ⟪v, ouResidual P σ u x⟫ ^ 2 ∂(ouReverseKernel P σ u) =
      σ ^ 4 * ⟪v, ouLogHessian P σ u v⟫ + σ ^ 2 * ‖v‖ ^ 2 := by
  have h := secondOrderTweedie_quadratic P hσ₀ hσ₁ u v v
  rw [← real_inner_self_eq_norm_sq]
  simpa only [sq] using h.symm

/-- **Uncentered second-order Tweedie directional second moment** (`0 < σ ≤ 1`):
`∫ x, ⟪v, u - √(1 - σ ^ 2) • x⟫ ^ 2 ∂(ouReverseKernel P σ u) =
  σ ^ 4 * ⟪v, ouLogHessian P σ u v⟫ + σ ^ 4 * ⟪v, ouScore P σ u⟫ ^ 2 + σ ^ 2 * ‖v‖ ^ 2`. -/
theorem secondOrderTweedie_uncentered_norm_sq (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u v : E) :
    ∫ x, ⟪v, u - √(1 - σ ^ 2) • x⟫ ^ 2 ∂(ouReverseKernel P σ u) =
      σ ^ 4 * ⟪v, ouLogHessian P σ u v⟫ + σ ^ 4 * ⟪v, ouScore P σ u⟫ ^ 2 + σ ^ 2 * ‖v‖ ^ 2 := by
  have h := secondOrderTweedie_uncentered_quadratic P hσ₀ hσ₁ u v v
  rw [← real_inner_self_eq_norm_sq]
  simpa only [sq, mul_assoc] using h

/-- **Second-order multivariate Tweedie covariance operator identity** (`0 < σ ≤ 1`):
`σ ^ 4 • ouLogHessian P σ u + σ ^ 2 • ContinuousLinearMap.id ℝ E =
  ∫ x, InnerProductSpace.rankOne ℝ (ouResidual P σ u x) (ouResidual P σ u x)
    ∂(ouReverseKernel P σ u)`. -/
theorem secondOrderTweedie_clm (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) (u : E) :
    σ ^ 4 • ouLogHessian P σ u + σ ^ 2 • ContinuousLinearMap.id ℝ E =
      ∫ x, InnerProductSpace.rankOne ℝ (ouResidual P σ u x) (ouResidual P σ u x)
        ∂(ouReverseKernel P σ u) := by
  have h_int : Integrable
      (fun x ↦ InnerProductSpace.rankOne ℝ (ouResidual P σ u x) (ouResidual P σ u x))
      (ouReverseKernel P σ u) := by
    have hr : Continuous (ouResidual P σ u) := by unfold ouResidual; fun_prop
    have hcont : Continuous
        (fun x ↦ InnerProductSpace.rankOne ℝ (ouResidual P σ u x) (ouResidual P σ u x)) :=
      (InnerProductSpace.rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).continuous₂.comp₂ hr hr
    refine (integrable_norm_sq_ouResidual P hσ₀ hσ₁ u).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [InnerProductSpace.norm_rankOne, ← sq]
  ext v
  refine ext_inner_left ℝ fun w ↦ ?_
  have heval :
      (∫ x, InnerProductSpace.rankOne ℝ (ouResidual P σ u x) (ouResidual P σ u x)
          ∂(ouReverseKernel P σ u)) v =
        ∫ x, (InnerProductSpace.rankOne ℝ (ouResidual P σ u x) (ouResidual P σ u x)) v
          ∂(ouReverseKernel P σ u) :=
    ((ContinuousLinearMap.apply ℝ E v).integral_comp_comm h_int).symm
  have h_int_v : Integrable
      (fun x ↦ (InnerProductSpace.rankOne ℝ (ouResidual P σ u x) (ouResidual P σ u x)) v)
      (ouReverseKernel P σ u) :=
    (ContinuousLinearMap.apply ℝ E v).integrable_comp h_int
  have hinner := ((innerSL ℝ w).integral_comp_comm h_int_v).symm
  simp only [innerSL_apply_apply] at hinner
  rw [heval, hinner]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
    real_inner_smul_right, InnerProductSpace.inner_right_rankOne_apply]
  refine (secondOrderTweedie_quadratic P hσ₀ hσ₁ u v w).trans
    (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
  dsimp only
  rw [real_inner_comm (ouResidual P σ u x) v]

/-- Directional variance bound under a pointwise log-Hessian operator-norm bound
`‖ouLogHessian P σ u‖ ≤ L`:
`∫ x, ⟪v, ouResidual P σ u x⟫ ^ 2 ∂(ouReverseKernel P σ u) ≤ (σ ^ 4 * L + σ ^ 2) * ‖v‖ ^ 2`. -/
theorem secondOrderTweedie_inner_sq_le (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ L : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) {u : E} (hL : ‖ouLogHessian P σ u‖ ≤ L) (v : E) :
    ∫ x, ⟪v, ouResidual P σ u x⟫ ^ 2 ∂(ouReverseKernel P σ u) ≤
      (σ ^ 4 * L + σ ^ 2) * ‖v‖ ^ 2 := by
  rw [secondOrderTweedie_norm_sq P hσ₀ hσ₁ u v]
  have hinner : ⟪v, ouLogHessian P σ u v⟫ ≤ L * ‖v‖ ^ 2 := by
    calc ⟪v, ouLogHessian P σ u v⟫ ≤ |⟪v, ouLogHessian P σ u v⟫| := le_abs_self _
      _ ≤ ‖v‖ * ‖ouLogHessian P σ u v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖ouLogHessian P σ u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((ouLogHessian P σ u).le_opNorm v) (norm_nonneg v)
      _ ≤ ‖v‖ * (L * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (norm_nonneg v)) (norm_nonneg v)
      _ = L * ‖v‖ ^ 2 := by ring
  calc σ ^ 4 * ⟪v, ouLogHessian P σ u v⟫ + σ ^ 2 * ‖v‖ ^ 2
      ≤ σ ^ 4 * (L * ‖v‖ ^ 2) + σ ^ 2 * ‖v‖ ^ 2 := by gcongr
    _ = (σ ^ 4 * L + σ ^ 2) * ‖v‖ ^ 2 := by ring

/-- Total trace-variance bound under `‖ouLogHessian P σ u‖ ≤ L`:
`∫ x, ‖ouResidual P σ u x‖ ^ 2 ∂(ouReverseKernel P σ u) ≤
  (Module.finrank ℝ E : ℝ) * (σ ^ 4 * L + σ ^ 2)`. -/
theorem secondOrderTweedie_norm_sq_le (P : Measure E) [IsFiniteMeasure P] [NeZero P]
    {σ L : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ ≤ 1) {u : E} (hL : ‖ouLogHessian P σ u‖ ≤ L) :
    ∫ x, ‖ouResidual P σ u x‖ ^ 2 ∂(ouReverseKernel P σ u) ≤
      (Module.finrank ℝ E : ℝ) * (σ ^ 4 * L + σ ^ 2) := by
  let b := stdOrthonormalBasis ℝ E
  have hsum_fn : (fun x ↦ ‖ouResidual P σ u x‖ ^ 2) =
      fun x ↦ ∑ i, ⟪b i, ouResidual P σ u x⟫ ^ 2 := by
    ext x; exact (b.sum_sq_inner_right (ouResidual P σ u x)).symm
  have hint_i : ∀ i, Integrable (fun x ↦ ⟪b i, ouResidual P σ u x⟫ ^ 2)
      (ouReverseKernel P σ u) :=
    fun i ↦ by simpa only [sq] using integrable_inner_mul_inner_ouResidual P hσ₀ hσ₁ u (b i) (b i)
  rw [hsum_fn, integral_finsetSum _ fun i _ ↦ hint_i i]
  calc ∑ i : Fin (Module.finrank ℝ E), ∫ x, ⟪b i, ouResidual P σ u x⟫ ^ 2 ∂(ouReverseKernel P σ u)
      ≤ ∑ i : Fin (Module.finrank ℝ E), (σ ^ 4 * L + σ ^ 2) * ‖b i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ secondOrderTweedie_inner_sq_le P hσ₀ hσ₁ hL (b i)
    _ = (Module.finrank ℝ E : ℝ) * (σ ^ 4 * L + σ ^ 2) := by
        simp [b.orthonormal.norm_eq_one]
        ring

end SecondOrderTweedie

end PaperLib.ProbabilityTheory
