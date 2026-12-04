module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Curvature Moments, Normal-Velocity Flows, and Scalar ODE Estimates

This module develops (under standard Lean axioms) measure-theoretic curvature moments,
normal-velocity curvature flow
predicates, and scalar ODE comparison, doubling-time, Grönwall, and integrating-factor estimates
using canonical `Mathlib` and `TauCeti` carriers (`MeasureTheory.Measure`, Bochner integrals,
`HasDerivAt`, `TauCeti.Analysis.ODE.Gronwall`, and `TauCeti.Analysis.ODE.ScalarComparison`).

## Main declarations

- **Measure-theoretic curvature moments and variance identities**:
  - `TauCeti.meanCurvatureAvg`, `TauCeti.meanCurvatureAvg_def`,
    `TauCeti.meanCurvatureAvg_const`, `TauCeti.meanCurvatureAvg_sub_const`,
    `TauCeti.meanCurvatureAvg_nonneg`, `TauCeti.meanCurvatureAvg_pos`,
    `TauCeti.meanCurvatureAvg_mul_measure_real`,
    `TauCeti.meanCurvatureAvg_le_of_le`, `TauCeti.le_meanCurvatureAvg_of_le`.
  - `TauCeti.areaPreservingCurvatureAvg`, `TauCeti.areaPreservingCurvatureAvg_def`,
    `TauCeti.areaPreservingCurvatureAvg_const`, `TauCeti.areaPreservingCurvatureAvg_nonneg`,
    `TauCeti.areaPreservingCurvatureAvg_pos`,
    `TauCeti.areaPreservingCurvatureAvg_mul_integral`,
    `TauCeti.integral_mul_areaPreservingCurvatureAvg_eq`,
    `TauCeti.meanCurvatureAvg_mul_sub_areaPreservingCurvatureAvg_eq`,
    `TauCeti.areaPreservingCurvatureAvg_le_of_le`,
    `TauCeti.le_areaPreservingCurvatureAvg_of_le`.
  - `TauCeti.mccoyCurvatureAvg`, `TauCeti.mccoyCurvatureAvg_def`,
    `TauCeti.mccoyCurvatureAvg_const`, `TauCeti.mccoyCurvatureAvg_const_one`,
    `TauCeti.mccoyCurvatureAvg_self`, `TauCeti.mccoyCurvatureAvg_mul_integral`,
    `TauCeti.mccoyCurvatureAvg_le_of_le`, `TauCeti.le_mccoyCurvatureAvg_of_le`.
  - `TauCeti.integral_sub_meanCurvatureAvg_eq_zero`,
    `TauCeti.integral_mul_sub_areaPreservingCurvatureAvg_eq_zero`,
    `TauCeti.integral_areaPreservingCurvatureAvg_sub_eq`,
    `TauCeti.integral_areaPreservingCurvatureAvg_sub_eq_div_mul_sub`,
    `TauCeti.integral_areaPreservingCurvatureAvg_sub_nonneg`,
    `TauCeti.integral_sq_sub_meanCurvatureAvg`,
    `TauCeti.integral_sq_sub_areaPreservingCurvatureAvg`,
    `TauCeti.meanCurvatureAvg_le_areaPreservingCurvatureAvg`,
    `TauCeti.meanCurvatureAvg_eq_areaPreservingCurvatureAvg_iff_integral_sq_eq_zero`,
    `TauCeti.meanCurvatureAvg_eq_areaPreservingCurvatureAvg_iff_ae_eq`.
- **Normal-velocity curvature flow predicates and non-vacuity witnesses**:
  - `TauCeti.IsNormalVelocityFlow`, `TauCeti.isNormalVelocityFlow_iff`,
    `TauCeti.IsNormalVelocityFlow.mono`, `TauCeti.IsNormalVelocityFlow.congr_speed`.
  - `TauCeti.IsVolumePreservingMCF`, `TauCeti.isVolumePreservingMCF_def`,
    `TauCeti.isVolumePreservingMCF_iff`.
  - `TauCeti.IsAreaPreservingMCF`, `TauCeti.isAreaPreservingMCF_def`,
    `TauCeti.isAreaPreservingMCF_iff`.
  - `TauCeti.IsMcCoyMixedVolumeFlow`, `TauCeti.isMcCoyMixedVolumeFlow_def`,
    `TauCeti.isMcCoyMixedVolumeFlow_iff`,
    `TauCeti.isMcCoyMixedVolumeFlow_const_one_iff`,
    `TauCeti.isMcCoyMixedVolumeFlow_self_iff`.
  - `TauCeti.exists_isNormalVelocityFlow`, `TauCeti.exists_not_isNormalVelocityFlow`,
    `TauCeti.exists_isVolumePreservingMCF`, `TauCeti.exists_not_isVolumePreservingMCF`,
    `TauCeti.exists_isAreaPreservingMCF`, `TauCeti.exists_not_isAreaPreservingMCF`,
    `TauCeti.exists_isMcCoyMixedVolumeFlow`, `TauCeti.exists_not_isMcCoyMixedVolumeFlow`.
- **Scalar ODE comparison, doubling-time, Grönwall, and integrating-factor estimates**:
  - `TauCeti.monoOn_of_hasDerivAt_nonneg`, `TauCeti.antitoneOn_of_hasDerivAt_nonpos`,
    `TauCeti.eq_initial_of_hasDerivAt_zero`.
  - `TauCeti.le_add_mul_of_hasDerivAt_le_const`,
    `TauCeti.ge_sub_mul_of_hasDerivAt_ge_neg_const`,
    `TauCeti.le_mul_exp_of_hasDerivAt_le_mul`.
  - `TauCeti.le_div_of_hasDerivAt_le_mul_sq`,
    `TauCeti.doubling_time_of_hasDerivAt_le_mul_sq`.
  - `TauCeti.le_initial_add_exp_integral`,
    `TauCeti.ge_exp_integrating_factor_lower`,
    `TauCeti.le_exp_integrating_factor_upper`.
  - `TauCeti.exists_lt_of_integral_le`,
    `TauCeti.quadratic_ode_trapping_exp_decay_of_step`,
    `TauCeti.quadratic_ode_trapping_exp_decay`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

/-! ### Measure-Theoretic Curvature Moments and Variance Identities -/

section CurvatureMoments

variable {M : Type*} [MeasurableSpace M]

/-- The volume-preserving mean curvature average
$\bar{H} = (\int_M H \, d\mu) / \mu(M)$ of a real-valued function $H$ with respect to $\mu$. -/
def meanCurvatureAvg (μ : Measure M) (H : M → ℝ) : ℝ :=
  (∫ x, H x ∂μ) / μ.real Set.univ

/-- Definitional expansion of `meanCurvatureAvg`. -/
theorem meanCurvatureAvg_def (μ : Measure M) (H : M → ℝ) :
    meanCurvatureAvg μ H = (∫ x, H x ∂μ) / μ.real Set.univ := by rfl

/-- The area-preserving mean curvature average
$\tilde{H} = (\int_M H^2 \, d\mu) / (\int_M H \, d\mu)$ of a real-valued function $H$ with respect
to $\mu$. -/
def areaPreservingCurvatureAvg (μ : Measure M) (H : M → ℝ) : ℝ :=
  (∫ x, H x ^ 2 ∂μ) / (∫ x, H x ∂μ)

/-- Definitional expansion of `areaPreservingCurvatureAvg`. -/
theorem areaPreservingCurvatureAvg_def (μ : Measure M) (H : M → ℝ) :
    areaPreservingCurvatureAvg μ H = (∫ x, H x ^ 2 ∂μ) / (∫ x, H x ∂μ) := by rfl

/-- The weighted (McCoy mixed-volume) curvature average
$h_E = (\int_M H E \, d\mu) / (\int_M E \, d\mu)$ of $H$ with weight $E$ under $\mu$. -/
def mccoyCurvatureAvg (μ : Measure M) (H E : M → ℝ) : ℝ :=
  (∫ x, H x * E x ∂μ) / (∫ x, E x ∂μ)

/-- Definitional expansion of `mccoyCurvatureAvg`. -/
theorem mccoyCurvatureAvg_def (μ : Measure M) (H E : M → ℝ) :
    mccoyCurvatureAvg μ H E = (∫ x, H x * E x ∂μ) / (∫ x, E x ∂μ) := by rfl

@[simp, grind =]
theorem mccoyCurvatureAvg_const_one (μ : Measure M) (H : M → ℝ) :
    mccoyCurvatureAvg μ H (fun _ ↦ 1) = meanCurvatureAvg μ H := by
  simp only [mccoyCurvatureAvg_def, meanCurvatureAvg_def, mul_one, integral_const, smul_eq_mul]

@[simp, grind =]
theorem mccoyCurvatureAvg_self (μ : Measure M) (H : M → ℝ) :
    mccoyCurvatureAvg μ H H = areaPreservingCurvatureAvg μ H := by
  simp only [mccoyCurvatureAvg_def, areaPreservingCurvatureAvg_def, sq]

private lemma measure_real_univ_pos_of_integral_ne_zero {μ : Measure M} [IsFiniteMeasure μ]
    {H : M → ℝ} (hHint : ∫ x, H x ∂μ ≠ 0) : 0 < μ.real Set.univ := by
  refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hHint ?_
  have hzero : μ Set.univ = 0 :=
    (ENNReal.toReal_eq_zero_iff (μ Set.univ)).mp h0.symm |>.resolve_right (measure_ne_top μ _)
  have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp hzero
  simp only [hμ0, integral_zero_measure]

/-- Recovering the total curvature integral from the mean curvature average on a finite measure
space: $\bar{H}\,\mu(M) = \int_M H \, d\mu$. -/
theorem meanCurvatureAvg_mul_measure_real {μ : Measure M} [IsFiniteMeasure μ] (H : M → ℝ) :
    meanCurvatureAvg μ H * μ.real Set.univ = ∫ x, H x ∂μ := by
  by_cases hμ : μ.real Set.univ = 0
  · have hzero : μ Set.univ = 0 :=
      (ENNReal.toReal_eq_zero_iff (μ Set.univ)).mp hμ |>.resolve_right (measure_ne_top μ _)
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp hzero
    simp only [hμ0, measureReal_zero_apply, mul_zero, integral_zero_measure]
  · rw [meanCurvatureAvg_def, div_mul_cancel₀ _ hμ]

/-- The mean curvature average of a constant function $c$ on a positive-measure space equals $c$. -/
theorem meanCurvatureAvg_const {μ : Measure M} (hμ : μ.real Set.univ ≠ 0) (c : ℝ) :
    meanCurvatureAvg μ (fun _ ↦ c) = c := by
  rw [meanCurvatureAvg_def, integral_const, smul_eq_mul, mul_div_cancel_left₀ _ hμ]

/-- Subtracting a constant $c$ from the mean curvature average expresses $\bar{H} - c$ as the
average of $H - c$ on a finite measure space with $\mu(M) \neq 0$. -/
theorem meanCurvatureAvg_sub_const {μ : Measure M} [IsFiniteMeasure μ] {H : M → ℝ}
    (hH : Integrable H μ) (hμ : μ.real Set.univ ≠ 0) (c : ℝ) :
    meanCurvatureAvg μ H - c = (∫ x, (H x - c) ∂μ) / μ.real Set.univ := by
  rw [integral_sub hH (integrable_const c), integral_const, smul_eq_mul,
    meanCurvatureAvg_def, sub_div, mul_div_cancel_left₀ _ hμ]

/-- Nonnegativity of the mean curvature average of a pointwise nonnegative function. -/
theorem meanCurvatureAvg_nonneg {μ : Measure M} {H : M → ℝ} (hH : ∀ x, 0 ≤ H x) :
    0 ≤ meanCurvatureAvg μ H :=
  div_nonneg (integral_nonneg hH) measureReal_nonneg

/-- Strict positivity of the mean curvature average when $\mu(M) > 0$ and $\int_M H \, d\mu > 0$. -/
theorem meanCurvatureAvg_pos {μ : Measure M} {H : M → ℝ}
    (hμ : 0 < μ.real Set.univ) (hHint : 0 < ∫ x, H x ∂μ) :
    0 < meanCurvatureAvg μ H :=
  div_pos hHint hμ

/-- Pointwise upper bound $H \le B$ implies $\bar{H} \le B$ on a finite positive-measure space. -/
theorem meanCurvatureAvg_le_of_le {μ : Measure M} [IsFiniteMeasure μ] {H : M → ℝ} {B : ℝ}
    (hH : Integrable H μ) (hHB : ∀ x, H x ≤ B) (hμ : 0 < μ.real Set.univ) :
    meanCurvatureAvg μ H ≤ B := by
  rw [meanCurvatureAvg_def, div_le_iff₀ hμ]
  have hle : ∫ x, H x ∂μ ≤ ∫ _ : M, B ∂μ :=
    integral_mono hH (integrable_const B) hHB
  simpa only [integral_const, smul_eq_mul, mul_comm] using hle

/-- Pointwise lower bound $b \le H$ implies $b \le \bar{H}$ on a finite positive-measure space. -/
theorem le_meanCurvatureAvg_of_le {μ : Measure M} [IsFiniteMeasure μ] {H : M → ℝ} {b : ℝ}
    (hH : Integrable H μ) (hbH : ∀ x, b ≤ H x) (hμ : 0 < μ.real Set.univ) :
    b ≤ meanCurvatureAvg μ H := by
  rw [meanCurvatureAvg_def, le_div_iff₀ hμ]
  have hle : ∫ _ : M, b ∂μ ≤ ∫ x, H x ∂μ :=
    integral_mono (integrable_const b) hH hbH
  simpa only [integral_const, smul_eq_mul, mul_comm] using hle

/-- The area-preserving curvature average of a nonzero constant function $c$ on a space with
$\mu(M) \neq 0$ equals $c$. -/
theorem areaPreservingCurvatureAvg_const {μ : Measure M} {c : ℝ}
    (hμ : μ.real Set.univ ≠ 0) (hc : c ≠ 0) :
    areaPreservingCurvatureAvg μ (fun _ ↦ c) = c := by
  rw [areaPreservingCurvatureAvg_def, integral_const, integral_const, smul_eq_mul, smul_eq_mul]
  field_simp [hμ, hc]

/-- Nonnegativity of the area-preserving curvature average whenever $\int_M H \, d\mu \ge 0$. -/
theorem areaPreservingCurvatureAvg_nonneg {μ : Measure M} {H : M → ℝ}
    (hHint : 0 ≤ ∫ x, H x ∂μ) :
    0 ≤ areaPreservingCurvatureAvg μ H :=
  div_nonneg (integral_nonneg fun x ↦ sq_nonneg (H x)) hHint

/-- Recovering the second moment from the area-preserving curvature average whenever
$\int_M H \, d\mu \neq 0$: $\tilde{H} \int_M H \, d\mu = \int_M H^2 \, d\mu$. -/
theorem areaPreservingCurvatureAvg_mul_integral {μ : Measure M} {H : M → ℝ}
    (hHint : ∫ x, H x ∂μ ≠ 0) :
    areaPreservingCurvatureAvg μ H * ∫ x, H x ∂μ = ∫ x, H x ^ 2 ∂μ := by
  rw [areaPreservingCurvatureAvg_def, div_mul_cancel₀ _ hHint]

/-- Product identity $\bar{H} \tilde{H} \mu(M) = \int_M H^2 \, d\mu$ on a finite measure space with
$\int_M H \, d\mu \neq 0$. -/
theorem integral_mul_areaPreservingCurvatureAvg_eq {μ : Measure M} [IsFiniteMeasure μ]
    {H : M → ℝ} (hHint : ∫ x, H x ∂μ ≠ 0) :
    meanCurvatureAvg μ H * areaPreservingCurvatureAvg μ H * μ.real Set.univ =
      ∫ x, H x ^ 2 ∂μ := by
  calc
    meanCurvatureAvg μ H * areaPreservingCurvatureAvg μ H * μ.real Set.univ
      = areaPreservingCurvatureAvg μ H * (meanCurvatureAvg μ H * μ.real Set.univ) := by ring
    _ = areaPreservingCurvatureAvg μ H * ∫ x, H x ∂μ := by rw [meanCurvatureAvg_mul_measure_real]
    _ = ∫ x, H x ^ 2 ∂μ := areaPreservingCurvatureAvg_mul_integral hHint

/-- Algebraic product identity $\bar{H}(H(y_0) - \tilde{H}) = \bar{H} H(y_0) -
\bigl(\int_M H^2 \, d\mu\bigr) / \mu(M)$ whenever $\mu(M) \neq 0$ and $\int_M H \, d\mu \neq 0$. -/
theorem meanCurvatureAvg_mul_sub_areaPreservingCurvatureAvg_eq {μ : Measure M} {H : M → ℝ}
    (y₀ : M) (hμ : μ.real Set.univ ≠ 0) (hHint : ∫ y, H y ∂μ ≠ 0) :
    meanCurvatureAvg μ H * (H y₀ - areaPreservingCurvatureAvg μ H) =
      meanCurvatureAvg μ H * H y₀ - (∫ y, H y ^ 2 ∂μ) / μ.real Set.univ := by
  rw [meanCurvatureAvg_def, areaPreservingCurvatureAvg_def]
  field_simp [hμ, hHint]

/-- The weighted McCoy curvature average of a constant function $c$ with respect to any weight $E$
having $\int_M E \, d\mu \neq 0$ equals $c$. -/
theorem mccoyCurvatureAvg_const {μ : Measure M} {c : ℝ} {E : M → ℝ}
    (hE : ∫ x, E x ∂μ ≠ 0) :
    mccoyCurvatureAvg μ (fun _ ↦ c) E = c := by
  rw [mccoyCurvatureAvg_def, integral_const_mul, mul_div_cancel_right₀ c hE]

/-- Recovering the weighted integral $\int_M H E \, d\mu$ from the McCoy curvature average whenever
$\int_M E \, d\mu \neq 0$. -/
theorem mccoyCurvatureAvg_mul_integral {μ : Measure M} {H E : M → ℝ}
    (hEint : ∫ x, E x ∂μ ≠ 0) :
    mccoyCurvatureAvg μ H E * ∫ x, E x ∂μ = ∫ x, H x * E x ∂μ := by
  rw [mccoyCurvatureAvg_def, div_mul_cancel₀ _ hEint]

/-- Pointwise upper bound on the weighted McCoy curvature average under a nonnegative weight. -/
theorem mccoyCurvatureAvg_le_of_le {μ : Measure M} {H E : M → ℝ} {B : ℝ}
    (hE0 : ∀ x, 0 ≤ E x) (hHB : ∀ x, H x ≤ B)
    (hE : Integrable E μ) (hHE : Integrable (fun x ↦ H x * E x) μ)
    (hEint : 0 < ∫ x, E x ∂μ) :
    mccoyCurvatureAvg μ H E ≤ B := by
  rw [mccoyCurvatureAvg_def, div_le_iff₀ hEint]
  calc
    ∫ x, H x * E x ∂μ ≤ ∫ x, B * E x ∂μ :=
      integral_mono hHE (hE.const_mul B) fun x ↦
        mul_le_mul_of_nonneg_right (hHB x) (hE0 x)
    _ = B * ∫ x, E x ∂μ := integral_const_mul B E

/-- Pointwise lower bound on the weighted McCoy curvature average under a nonnegative weight. -/
theorem le_mccoyCurvatureAvg_of_le {μ : Measure M} {H E : M → ℝ} {b : ℝ}
    (hE0 : ∀ x, 0 ≤ E x) (hbH : ∀ x, b ≤ H x)
    (hE : Integrable E μ) (hHE : Integrable (fun x ↦ H x * E x) μ)
    (hEint : 0 < ∫ x, E x ∂μ) :
    b ≤ mccoyCurvatureAvg μ H E := by
  rw [mccoyCurvatureAvg_def, le_div_iff₀ hEint]
  calc
    b * ∫ x, E x ∂μ = ∫ x, b * E x ∂μ := (integral_const_mul b E).symm
    _ ≤ ∫ x, H x * E x ∂μ :=
      integral_mono (hE.const_mul b) hHE fun x ↦
        mul_le_mul_of_nonneg_right (hbH x) (hE0 x)

/-- Pointwise upper bound on the area-preserving curvature average of a nonnegative function. -/
theorem areaPreservingCurvatureAvg_le_of_le {μ : Measure M} {H : M → ℝ} {B : ℝ}
    (hH0 : ∀ x, 0 ≤ H x) (hHB : ∀ x, H x ≤ B)
    (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ)
    (hHint : 0 < ∫ x, H x ∂μ) :
    areaPreservingCurvatureAvg μ H ≤ B := by
  rw [← mccoyCurvatureAvg_self]
  exact mccoyCurvatureAvg_le_of_le hH0 hHB hH (by simpa only [sq] using hH2) hHint

/-- Pointwise lower bound on the area-preserving curvature average of a nonnegative function. -/
theorem le_areaPreservingCurvatureAvg_of_le {μ : Measure M} {H : M → ℝ} {b : ℝ}
    (hH0 : ∀ x, 0 ≤ H x) (hbH : ∀ x, b ≤ H x)
    (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ)
    (hHint : 0 < ∫ x, H x ∂μ) :
    b ≤ areaPreservingCurvatureAvg μ H := by
  rw [← mccoyCurvatureAvg_self]
  exact le_mccoyCurvatureAvg_of_le hH0 hbH hH (by simpa only [sq] using hH2) hHint

/-- The integral of $H - \bar{H}$ vanishes on any finite measure space. -/
theorem integral_sub_meanCurvatureAvg_eq_zero {μ : Measure M} [IsFiniteMeasure μ] {H : M → ℝ}
    (hH : Integrable H μ) :
    ∫ x, (H x - meanCurvatureAvg μ H) ∂μ = 0 := by
  rw [integral_sub hH (integrable_const _), integral_const, smul_eq_mul, mul_comm,
    meanCurvatureAvg_mul_measure_real, sub_self]

/-- The $H$-weighted integral of $\tilde{H} - H$ vanishes whenever $\int_M H \, d\mu \neq 0$. -/
theorem integral_mul_sub_areaPreservingCurvatureAvg_eq_zero {μ : Measure M} {H : M → ℝ}
    (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ)
    (hHint : ∫ x, H x ∂μ ≠ 0) :
    ∫ x, H x * (areaPreservingCurvatureAvg μ H - H x) ∂μ = 0 := by
  have hfun : (fun x ↦ H x * (areaPreservingCurvatureAvg μ H - H x)) =
      fun x ↦ areaPreservingCurvatureAvg μ H * H x - H x ^ 2 := by
    ext x
    ring
  rw [hfun, integral_sub (hH.const_mul _) hH2, integral_const_mul,
    areaPreservingCurvatureAvg_mul_integral hHint, sub_self]

/-- Expresses $\int_M (\tilde{H} - H) \, d\mu$ as $(\tilde{H} - \bar{H}) \mu(M)$. -/
theorem integral_areaPreservingCurvatureAvg_sub_eq {μ : Measure M} [IsFiniteMeasure μ] {H : M → ℝ}
    (hH : Integrable H μ) :
    ∫ x, (areaPreservingCurvatureAvg μ H - H x) ∂μ =
      (areaPreservingCurvatureAvg μ H - meanCurvatureAvg μ H) * μ.real Set.univ := by
  rw [integral_sub (integrable_const _) hH, integral_const, smul_eq_mul,
    ← meanCurvatureAvg_mul_measure_real H]
  ring

/-- Expands $\int_M (\tilde{H} - H) \, d\mu$ directly in terms of curvature moments:
$\frac{\int_M H^2 \, d\mu}{\int_M H \, d\mu} \mu(M) - \int_M H \, d\mu$. -/
theorem integral_areaPreservingCurvatureAvg_sub_eq_div_mul_sub {μ : Measure M} [IsFiniteMeasure μ]
    {H : M → ℝ} (hH : Integrable H μ) :
    ∫ x, (areaPreservingCurvatureAvg μ H - H x) ∂μ =
      ((∫ x, H x ^ 2 ∂μ) / (∫ x, H x ∂μ)) * μ.real Set.univ - ∫ x, H x ∂μ := by
  rw [integral_areaPreservingCurvatureAvg_sub_eq hH, sub_mul, areaPreservingCurvatureAvg_def,
    meanCurvatureAvg_mul_measure_real]

private lemma integral_sq_sub_const {μ : Measure M} [IsFiniteMeasure μ] {H : M → ℝ}
    (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ) (c : ℝ) :
    ∫ x, (H x - c) ^ 2 ∂μ =
      (∫ x, H x ^ 2 ∂μ) - 2 * c * (∫ x, H x ∂μ) + c ^ 2 * μ.real Set.univ := by
  have hsub : Integrable (fun x ↦ H x ^ 2 - (2 * c) * H x) μ :=
    hH2.sub (hH.const_mul (2 * c))
  have hfun : (fun x ↦ (H x - c) ^ 2) = fun x ↦ (H x ^ 2 - (2 * c) * H x) + c ^ 2 := by
    ext x
    ring
  rw [hfun, integral_add hsub (integrable_const _),
    integral_sub hH2 (hH.const_mul (2 * c)), integral_const_mul, integral_const, smul_eq_mul]
  ring

/-- Variance identity centered at the volume-preserving average $\bar{H}$:
$\int_M (H - \bar{H})^2 \, d\mu = \bar{H}(\tilde{H} - \bar{H})\mu(M)$. -/
theorem integral_sq_sub_meanCurvatureAvg {μ : Measure M} [IsFiniteMeasure μ] {H : M → ℝ}
    (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ)
    (hHint : ∫ x, H x ∂μ ≠ 0) :
    ∫ x, (H x - meanCurvatureAvg μ H) ^ 2 ∂μ =
      meanCurvatureAvg μ H * (areaPreservingCurvatureAvg μ H - meanCurvatureAvg μ H) *
        μ.real Set.univ := by
  rw [integral_sq_sub_const hH hH2, ← areaPreservingCurvatureAvg_mul_integral hHint,
    ← meanCurvatureAvg_mul_measure_real H]
  ring

/-- Variance identity centered at the area-preserving average $\tilde{H}$:
$\int_M (H - \tilde{H})^2 \, d\mu = \tilde{H}(\tilde{H} - \bar{H})\mu(M)$. -/
theorem integral_sq_sub_areaPreservingCurvatureAvg {μ : Measure M} [IsFiniteMeasure μ] {H : M → ℝ}
    (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ)
    (hHint : ∫ x, H x ∂μ ≠ 0) :
    ∫ x, (H x - areaPreservingCurvatureAvg μ H) ^ 2 ∂μ =
      areaPreservingCurvatureAvg μ H * (areaPreservingCurvatureAvg μ H - meanCurvatureAvg μ H) *
        μ.real Set.univ := by
  rw [integral_sq_sub_const hH hH2, ← areaPreservingCurvatureAvg_mul_integral hHint,
    ← meanCurvatureAvg_mul_measure_real H]
  ring

/-- Cauchy–Schwarz ordering $\bar{H} \le \tilde{H}$ on a finite measure space with positive total
curvature integral $\int_M H \, d\mu > 0$. -/
theorem meanCurvatureAvg_le_areaPreservingCurvatureAvg {μ : Measure M} [IsFiniteMeasure μ]
    {H : M → ℝ} (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ)
    (hHint : 0 < ∫ x, H x ∂μ) :
    meanCurvatureAvg μ H ≤ areaPreservingCurvatureAvg μ H := by
  have hμ : 0 < μ.real Set.univ := measure_real_univ_pos_of_integral_ne_zero hHint.ne'
  have hbar : 0 < meanCurvatureAvg μ H := meanCurvatureAvg_pos hμ hHint
  have hnonneg : 0 ≤ meanCurvatureAvg μ H *
      (areaPreservingCurvatureAvg μ H - meanCurvatureAvg μ H) * μ.real Set.univ := by
    rw [← integral_sq_sub_meanCurvatureAvg hH hH2 hHint.ne']
    exact integral_nonneg fun x ↦ sq_nonneg _
  have hprod : 0 ≤ (areaPreservingCurvatureAvg μ H - meanCurvatureAvg μ H) *
      (meanCurvatureAvg μ H * μ.real Set.univ) := by
    linarith
  have hdiff : 0 ≤ areaPreservingCurvatureAvg μ H - meanCurvatureAvg μ H :=
    nonneg_of_mul_nonneg_left hprod (mul_pos hbar hμ)
  linarith

/-- Strict positivity of the area-preserving curvature average when $\int_M H \, d\mu > 0$ on a
finite measure space. -/
theorem areaPreservingCurvatureAvg_pos {μ : Measure M} [IsFiniteMeasure μ]
    {H : M → ℝ} (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ)
    (hHint : 0 < ∫ x, H x ∂μ) :
    0 < areaPreservingCurvatureAvg μ H := by
  have hμ : 0 < μ.real Set.univ := measure_real_univ_pos_of_integral_ne_zero hHint.ne'
  exact (meanCurvatureAvg_pos hμ hHint).trans_le
    (meanCurvatureAvg_le_areaPreservingCurvatureAvg hH hH2 hHint)

/-- Nonnegativity of $\int_M (\tilde{H} - H) \, d\mu$ on a finite measure space with
$\int_M H \, d\mu > 0$. -/
theorem integral_areaPreservingCurvatureAvg_sub_nonneg {μ : Measure M} [IsFiniteMeasure μ]
    {H : M → ℝ} (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ)
    (hHint : 0 < ∫ x, H x ∂μ) :
    0 ≤ ∫ x, (areaPreservingCurvatureAvg μ H - H x) ∂μ := by
  rw [integral_areaPreservingCurvatureAvg_sub_eq hH]
  exact mul_nonneg (sub_nonneg.mpr (meanCurvatureAvg_le_areaPreservingCurvatureAvg hH hH2 hHint))
    measureReal_nonneg

/-- Equality $\bar{H} = \tilde{H}$ holds if and only if the $L^2$-variance
$\int_M (H - \bar{H})^2 \, d\mu$ vanishes. -/
theorem meanCurvatureAvg_eq_areaPreservingCurvatureAvg_iff_integral_sq_eq_zero
    {μ : Measure M} [IsFiniteMeasure μ] {H : M → ℝ}
    (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ)
    (hHint : ∫ x, H x ∂μ ≠ 0) :
    meanCurvatureAvg μ H = areaPreservingCurvatureAvg μ H ↔
      ∫ x, (H x - meanCurvatureAvg μ H) ^ 2 ∂μ = 0 := by
  have hμ : 0 < μ.real Set.univ := measure_real_univ_pos_of_integral_ne_zero hHint
  have hbar : meanCurvatureAvg μ H ≠ 0 := div_ne_zero hHint hμ.ne'
  rw [integral_sq_sub_meanCurvatureAvg hH hH2 hHint]
  constructor
  · intro heq
    rw [heq, sub_self, mul_zero, zero_mul]
  · intro hzero
    rcases mul_eq_zero.mp hzero with hleft | hμ0
    · rcases mul_eq_zero.mp hleft with hbar0 | hdiff
      · exact absurd hbar0 hbar
      · exact (sub_eq_zero.mp hdiff).symm
    · exact absurd hμ0 hμ.ne'

/-- Equality $\bar{H} = \tilde{H}$ holds if and only if $H$ is $\mu$-almost everywhere equal to
its mean $\bar{H}$. -/
theorem meanCurvatureAvg_eq_areaPreservingCurvatureAvg_iff_ae_eq
    {μ : Measure M} [IsFiniteMeasure μ] {H : M → ℝ}
    (hH : Integrable H μ) (hH2 : Integrable (fun x ↦ H x ^ 2) μ)
    (hHint : ∫ x, H x ∂μ ≠ 0) :
    meanCurvatureAvg μ H = areaPreservingCurvatureAvg μ H ↔
      H =ᵐ[μ] fun _ ↦ meanCurvatureAvg μ H := by
  rw [meanCurvatureAvg_eq_areaPreservingCurvatureAvg_iff_integral_sq_eq_zero hH hH2 hHint]
  have hint : Integrable (fun x ↦ (H x - meanCurvatureAvg μ H) ^ 2) μ := by
    have hfun : (fun x ↦ (H x - meanCurvatureAvg μ H) ^ 2) =
        fun x ↦ H x ^ 2 - (2 * meanCurvatureAvg μ H) * H x + meanCurvatureAvg μ H ^ 2 := by
      ext x
      ring
    rw [hfun]
    exact (hH2.sub (hH.const_mul _)).add (integrable_const _)
  rw [integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hint]
  refine ⟨fun h ↦ h.mono fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx),
    fun h ↦ h.mono fun x hx ↦ ?_⟩
  simp only [Pi.zero_apply, hx, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

end CurvatureMoments

/-! ### Normal-Velocity Curvature Flow Predicates and Witnesses -/

section NormalVelocityFlows

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A time-dependent family $F : \mathbb{R} \to M \to V$ evolves as a normal-velocity curvature
flow with global forcing $f$, curvature function $H$, and normal field $\nu$ on a time set $s$
when $\partial_t F(t, x) = (f(t) - H(t, x)) \, \nu(t, x)$ for all $t \in s$ and $x \in M$. -/
def IsNormalVelocityFlow (F ν : ℝ → M → V) (f : ℝ → ℝ) (H : ℝ → M → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ x : M, HasDerivAt (fun τ ↦ F τ x) ((f t - H t x) • ν t x) t

@[simp, grind =]
theorem isNormalVelocityFlow_iff (F ν : ℝ → M → V) (f : ℝ → ℝ) (H : ℝ → M → ℝ) (s : Set ℝ) :
    IsNormalVelocityFlow F ν f H s ↔
      ∀ t ∈ s, ∀ x : M, HasDerivAt (fun τ ↦ F τ x) ((f t - H t x) • ν t x) t :=
  Iff.rfl

/-- Restriction of a normal-velocity flow to a smaller time subset $s' \subseteq s$. -/
theorem IsNormalVelocityFlow.mono {F ν : ℝ → M → V} {f : ℝ → ℝ} {H : ℝ → M → ℝ}
    {s s' : Set ℝ} (h : IsNormalVelocityFlow F ν f H s) (hsub : s' ⊆ s) :
    IsNormalVelocityFlow F ν f H s' :=
  fun t ht x ↦ h t (hsub ht) x

/-- Congruence of `IsNormalVelocityFlow` under pointwise agreement of global forcing speeds on
$s$. -/
theorem IsNormalVelocityFlow.congr_speed {F ν : ℝ → M → V} {f₁ f₂ : ℝ → ℝ} {H : ℝ → M → ℝ}
    {s : Set ℝ} (hfg : ∀ t ∈ s, f₁ t = f₂ t) :
    IsNormalVelocityFlow F ν f₁ H s ↔ IsNormalVelocityFlow F ν f₂ H s := by
  simp only [isNormalVelocityFlow_iff]
  exact ⟨fun h t ht x ↦ by simpa only [hfg t ht] using h t ht x,
    fun h t ht x ↦ by simpa only [← hfg t ht] using h t ht x⟩

section MeasureFlows

variable [MeasurableSpace M]

/-- Volume-preserving mean curvature flow (VPMCF): normal-velocity flow with global forcing equal
to the volume-preserving mean curvature average $\bar{H}(t)$. -/
def IsVolumePreservingMCF (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H : ℝ → M → ℝ)
    (s : Set ℝ) : Prop :=
  IsNormalVelocityFlow F ν (fun t ↦ meanCurvatureAvg (μ t) (H t)) H s

/-- Definitional expansion of `IsVolumePreservingMCF`. -/
theorem isVolumePreservingMCF_def (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H : ℝ → M → ℝ)
    (s : Set ℝ) :
    IsVolumePreservingMCF F ν μ H s =
      IsNormalVelocityFlow F ν (fun t ↦ meanCurvatureAvg (μ t) (H t)) H s := by rfl

@[simp, grind =]
theorem isVolumePreservingMCF_iff (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H : ℝ → M → ℝ)
    (s : Set ℝ) :
    IsVolumePreservingMCF F ν μ H s ↔
      ∀ t ∈ s, ∀ x : M,
        HasDerivAt (fun τ ↦ F τ x) ((meanCurvatureAvg (μ t) (H t) - H t x) • ν t x) t := by
  rfl

/-- Area-preserving mean curvature flow (APMCF): normal-velocity flow with global forcing equal
to the area-preserving curvature average $\tilde{H}(t)$. -/
def IsAreaPreservingMCF (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H : ℝ → M → ℝ)
    (s : Set ℝ) : Prop :=
  IsNormalVelocityFlow F ν (fun t ↦ areaPreservingCurvatureAvg (μ t) (H t)) H s

/-- Definitional expansion of `IsAreaPreservingMCF`. -/
theorem isAreaPreservingMCF_def (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H : ℝ → M → ℝ)
    (s : Set ℝ) :
    IsAreaPreservingMCF F ν μ H s =
      IsNormalVelocityFlow F ν (fun t ↦ areaPreservingCurvatureAvg (μ t) (H t)) H s := by rfl

@[simp, grind =]
theorem isAreaPreservingMCF_iff (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H : ℝ → M → ℝ)
    (s : Set ℝ) :
    IsAreaPreservingMCF F ν μ H s ↔
      ∀ t ∈ s, ∀ x : M, HasDerivAt (fun τ ↦ F τ x)
        ((areaPreservingCurvatureAvg (μ t) (H t) - H t x) • ν t x) t := by
  rfl

/-- McCoy mixed-volume curvature flow: normal-velocity flow with global forcing equal to the
weighted curvature average $h_E(t) = (\int_M H E \, d\mu_t) / (\int_M E \, d\mu_t)$. -/
def IsMcCoyMixedVolumeFlow (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H E : ℝ → M → ℝ)
    (s : Set ℝ) : Prop :=
  IsNormalVelocityFlow F ν (fun t ↦ mccoyCurvatureAvg (μ t) (H t) (E t)) H s

/-- Definitional expansion of `IsMcCoyMixedVolumeFlow`. -/
theorem isMcCoyMixedVolumeFlow_def (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H E : ℝ → M → ℝ)
    (s : Set ℝ) :
    IsMcCoyMixedVolumeFlow F ν μ H E s =
      IsNormalVelocityFlow F ν (fun t ↦ mccoyCurvatureAvg (μ t) (H t) (E t)) H s := by rfl

@[simp, grind =]
theorem isMcCoyMixedVolumeFlow_iff (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H E : ℝ → M → ℝ)
    (s : Set ℝ) :
    IsMcCoyMixedVolumeFlow F ν μ H E s ↔
      ∀ t ∈ s, ∀ x : M,
        HasDerivAt (fun τ ↦ F τ x) ((mccoyCurvatureAvg (μ t) (H t) (E t) - H t x) • ν t x) t := by
  rfl

/-- Taking the constant weight $E \equiv 1$ specializes McCoy mixed-volume flow to VPMCF. -/
theorem isMcCoyMixedVolumeFlow_const_one_iff (F ν : ℝ → M → V) (μ : ℝ → Measure M)
    (H : ℝ → M → ℝ) (s : Set ℝ) :
    IsMcCoyMixedVolumeFlow F ν μ H (fun _ _ ↦ 1) s ↔ IsVolumePreservingMCF F ν μ H s := by
  simp only [isMcCoyMixedVolumeFlow_iff, isVolumePreservingMCF_iff, mccoyCurvatureAvg_const_one]

/-- Taking the weight $E = H$ specializes McCoy mixed-volume flow to APMCF. -/
theorem isMcCoyMixedVolumeFlow_self_iff (F ν : ℝ → M → V) (μ : ℝ → Measure M)
    (H : ℝ → M → ℝ) (s : Set ℝ) :
    IsMcCoyMixedVolumeFlow F ν μ H H s ↔ IsAreaPreservingMCF F ν μ H s := by
  simp only [isMcCoyMixedVolumeFlow_iff, isAreaPreservingMCF_iff, mccoyCurvatureAvg_self]

end MeasureFlows

end NormalVelocityFlows

section NormalVelocityFlowWitnesses

private lemma not_isNormalVelocityFlow_linear_of_speed_eq_one
    {M V : Type*} [Nonempty M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} (hv : v ≠ 0) {f : ℝ → ℝ} {s : Set ℝ} (hs : s.Nonempty)
    (hf : ∀ t ∈ s, f t = 1) :
    ¬ IsNormalVelocityFlow (fun (τ : ℝ) (_ : M) ↦ τ • v)
        (fun _ _ ↦ v) f (fun _ _ ↦ 1) s := by
  intro hflow
  obtain ⟨t₀, ht₀⟩ := hs
  let x₀ : M := Classical.arbitrary M
  have hd1 : HasDerivAt (fun τ : ℝ ↦ τ • v) ((1 : ℝ) • v) t₀ := by
    simpa only [id_eq] using (hasDerivAt_id t₀).smul_const v
  have hd2 : HasDerivAt (fun τ : ℝ ↦ τ • v) 0 t₀ := by
    simpa only [hf t₀ ht₀, sub_self, zero_smul] using hflow t₀ ht₀ x₀
  exact hv (by simpa only [one_smul] using hd1.unique hd2)

private lemma dirac_real_univ {M : Type*} [MeasurableSpace M] (x₀ : M) :
    (Measure.dirac x₀).real Set.univ = 1 := by
  simp only [Measure.real, Measure.dirac_apply' x₀ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, ENNReal.toReal_one]

private lemma meanCurvatureAvg_dirac_one {M : Type*} [MeasurableSpace M] (x₀ : M) :
    meanCurvatureAvg (Measure.dirac x₀) (fun _ ↦ 1) = 1 := by
  rw [meanCurvatureAvg_const (by rw [dirac_real_univ]; exact one_ne_zero)]

private lemma areaPreservingCurvatureAvg_dirac_one {M : Type*} [MeasurableSpace M] (x₀ : M) :
    areaPreservingCurvatureAvg (Measure.dirac x₀) (fun _ ↦ 1) = 1 :=
  areaPreservingCurvatureAvg_const (by rw [dirac_real_univ]; exact one_ne_zero) one_ne_zero

/-- Non-vacuity witness for `IsNormalVelocityFlow` on any domain and nontrivial normed space,
realized by a non-stationary linear translation. -/
theorem exists_isNormalVelocityFlow (M V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] (s : Set ℝ) :
    ∃ (F ν : ℝ → M → V) (f : ℝ → ℝ) (H : ℝ → M → ℝ),
      IsNormalVelocityFlow F ν f H s := by
  obtain ⟨v, _⟩ := exists_ne (0 : V)
  refine ⟨fun τ _ ↦ τ • v, fun _ _ ↦ v, fun _ ↦ 2, fun _ _ ↦ 1, fun t _ _ ↦ ?_⟩
  have htwo : (2 : ℝ) - 1 = 1 := by norm_num
  simpa only [htwo, id_eq] using (hasDerivAt_id t).smul_const v

/-- Non-tautology witness for `IsNormalVelocityFlow` on any nontrivial domain, nontrivial normed
space, and nonempty time set. -/
theorem exists_not_isNormalVelocityFlow (M V : Type*) [Nontrivial M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] {s : Set ℝ} (hs : s.Nonempty) :
    ∃ (F ν : ℝ → M → V) (f : ℝ → ℝ) (H : ℝ → M → ℝ),
      ¬ IsNormalVelocityFlow F ν f H s := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact ⟨fun τ _ ↦ τ • v, fun _ _ ↦ v, fun _ ↦ 1, fun _ _ ↦ 1,
    not_isNormalVelocityFlow_linear_of_speed_eq_one hv hs fun _ _ ↦ rfl⟩

/-- Non-vacuity witness for `IsVolumePreservingMCF` on any nontrivial measurable space and
nontrivial normed space, realized by a stationary unit-curvature configuration. -/
theorem exists_isVolumePreservingMCF (M V : Type*) [MeasurableSpace M] [Nontrivial M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] (s : Set ℝ) :
    ∃ (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H : ℝ → M → ℝ),
      IsVolumePreservingMCF F ν μ H s := by
  obtain ⟨v, _⟩ := exists_ne (0 : V)
  let x₀ : M := Classical.arbitrary M
  refine ⟨fun _ _ ↦ v, fun _ _ ↦ v, fun _ ↦ Measure.dirac x₀, fun _ _ ↦ 1, ?_⟩
  intro t _ _
  simpa only [meanCurvatureAvg_dirac_one, sub_self, zero_smul] using hasDerivAt_const t v

/-- Non-tautology witness for `IsVolumePreservingMCF` on any nontrivial measurable space, nontrivial
normed space, and nonempty time set. -/
theorem exists_not_isVolumePreservingMCF (M V : Type*) [MeasurableSpace M] [Nontrivial M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] {s : Set ℝ} (hs : s.Nonempty) :
    ∃ (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H : ℝ → M → ℝ),
      ¬ IsVolumePreservingMCF F ν μ H s := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let x₀ : M := Classical.arbitrary M
  refine ⟨fun τ _ ↦ τ • v, fun _ _ ↦ v, fun _ ↦ Measure.dirac x₀, fun _ _ ↦ 1, ?_⟩
  rw [isVolumePreservingMCF_def]
  exact not_isNormalVelocityFlow_linear_of_speed_eq_one hv hs
    fun _ _ ↦ meanCurvatureAvg_dirac_one x₀

/-- Non-vacuity witness for `IsAreaPreservingMCF` on any nontrivial measurable space and nontrivial
normed space. -/
theorem exists_isAreaPreservingMCF (M V : Type*) [MeasurableSpace M] [Nontrivial M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] (s : Set ℝ) :
    ∃ (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H : ℝ → M → ℝ),
      IsAreaPreservingMCF F ν μ H s := by
  obtain ⟨v, _⟩ := exists_ne (0 : V)
  let x₀ : M := Classical.arbitrary M
  refine ⟨fun _ _ ↦ v, fun _ _ ↦ v, fun _ ↦ Measure.dirac x₀, fun _ _ ↦ 1, ?_⟩
  intro t _ _
  simpa only [areaPreservingCurvatureAvg_dirac_one, sub_self, zero_smul] using hasDerivAt_const t v

/-- Non-tautology witness for `IsAreaPreservingMCF` on any nontrivial measurable space, nontrivial
normed space, and nonempty time set. -/
theorem exists_not_isAreaPreservingMCF (M V : Type*) [MeasurableSpace M] [Nontrivial M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] {s : Set ℝ} (hs : s.Nonempty) :
    ∃ (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H : ℝ → M → ℝ),
      ¬ IsAreaPreservingMCF F ν μ H s := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let x₀ : M := Classical.arbitrary M
  refine ⟨fun τ _ ↦ τ • v, fun _ _ ↦ v, fun _ ↦ Measure.dirac x₀, fun _ _ ↦ 1, ?_⟩
  rw [isAreaPreservingMCF_def]
  exact not_isNormalVelocityFlow_linear_of_speed_eq_one hv hs
    fun _ _ ↦ areaPreservingCurvatureAvg_dirac_one x₀

/-- Non-vacuity witness for `IsMcCoyMixedVolumeFlow` on any nontrivial measurable space and
nontrivial normed space. -/
theorem exists_isMcCoyMixedVolumeFlow (M V : Type*) [MeasurableSpace M] [Nontrivial M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] (s : Set ℝ) :
    ∃ (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H E : ℝ → M → ℝ),
      IsMcCoyMixedVolumeFlow F ν μ H E s := by
  obtain ⟨F, ν, μ, H, h⟩ := exists_isVolumePreservingMCF M V s
  exact ⟨F, ν, μ, H, fun _ _ ↦ 1, (isMcCoyMixedVolumeFlow_const_one_iff F ν μ H s).mpr h⟩

/-- Non-tautology witness for `IsMcCoyMixedVolumeFlow` on any nontrivial measurable space,
nontrivial normed space, and nonempty time set. -/
theorem exists_not_isMcCoyMixedVolumeFlow (M V : Type*) [MeasurableSpace M] [Nontrivial M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] {s : Set ℝ} (hs : s.Nonempty) :
    ∃ (F ν : ℝ → M → V) (μ : ℝ → Measure M) (H E : ℝ → M → ℝ),
      ¬ IsMcCoyMixedVolumeFlow F ν μ H E s := by
  obtain ⟨F, ν, μ, H, h⟩ := exists_not_isVolumePreservingMCF M V hs
  exact ⟨F, ν, μ, H, fun _ _ ↦ 1,
    mt (isMcCoyMixedVolumeFlow_const_one_iff F ν μ H s).mp h⟩

end NormalVelocityFlowWitnesses

/-! ### Scalar ODE Comparison, Doubling-Time, Grönwall, and Integrating-Factor Estimates -/

section ScalarODE

/-- A real function with nonnegative derivative throughout $[a, b]$ is monotone on $[a, b]$. -/
theorem monoOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Icc a b, 0 ≤ f' s) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hf' s (interior_subset hs))

/-- A real function with nonpositive derivative throughout $[a, b]$ is antitone on $[a, b]$. -/
theorem antitoneOn_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Icc a b, f' s ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hf' s (interior_subset hs))

/-- A real function with zero derivative throughout $[a, t]$ ($a \le t$) is equal to its initial
value $Q(a)$. -/
theorem eq_initial_of_hasDerivAt_zero {Q : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (hQ : ∀ s ∈ Icc a t, HasDerivAt Q 0 s) :
    Q t = Q a := by
  have hmono : MonotoneOn Q (Icc a t) :=
    monoOn_of_hasDerivAt_nonneg hQ (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn Q (Icc a t) :=
    antitoneOn_of_hasDerivAt_nonpos hQ (fun _ _ ↦ le_rfl)
  exact le_antisymm
    (hanti ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ hat)
    (hmono ⟨le_rfl, hat⟩ ⟨hat, le_rfl⟩ hat)

/-- Linear upper comparison from an upper derivative bound $f' \le C$ on $[a, b]$. -/
theorem le_add_mul_of_hasDerivAt_le_const {f f' : ℝ → ℝ} {a b C : ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Icc a b, f' s ≤ C) :
    ∀ t ∈ Icc a b, f t ≤ f a + C * (t - a) := by
  intro t ht
  have hanti : AntitoneOn (fun s ↦ f s - C * (s - a)) (Icc a b) := by
    refine antitoneOn_of_hasDerivAt_nonpos (f' := fun s ↦ f' s - C) (fun s hs ↦ ?_)
      (fun s hs ↦ sub_nonpos.mpr (hle s hs))
    have hlin : HasDerivAt (fun s : ℝ ↦ C * (s - a)) C s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).sub_const a).const_mul C
    exact (hf s hs).sub hlin
  have hle' := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  linarith

/-- Linear lower comparison from a lower derivative bound $-C \le f'$ on $[a, b]$. -/
theorem ge_sub_mul_of_hasDerivAt_ge_neg_const {f f' : ℝ → ℝ} {a b C : ℝ}
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hge : ∀ s ∈ Icc a b, -C ≤ f' s) :
    ∀ t ∈ Icc a b, f a - C * (t - a) ≤ f t := by
  intro t ht
  have h := le_add_mul_of_hasDerivAt_le_const (f := fun s ↦ -f s) (f' := fun s ↦ -f' s)
    (fun s hs ↦ (hf s hs).neg) (fun s hs ↦ by linarith [hge s hs]) t ht
  linarith

/-- Differential Grönwall upper bound for an arbitrary real rate $K \in \mathbb{R}$:
if $u' \le K u$ on $[a, b]$, then $u(t) \le u(a) e^{K (t - a)}$ for all $t \in [a, b]$. -/
theorem le_mul_exp_of_hasDerivAt_le_mul {u u' : ℝ → ℝ} {a b K : ℝ}
    (hu : ∀ s ∈ Icc a b, HasDerivAt u (u' s) s)
    (hle : ∀ s ∈ Icc a b, u' s ≤ K * u s) :
    ∀ t ∈ Icc a b, u t ≤ u a * Real.exp (K * (t - a)) := by
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hle' := le_mul_exp_integral_of_deriv_le_mul ht.1
    (fun s hs ↦ (hu s (hsub hs)).continuousAt.continuousWithinAt)
    continuousOn_const intervalIntegrable_const
    (fun s hs ↦ hu s (hsub (Ioo_subset_Icc_self hs)))
    (fun s hs ↦ hle s (hsub (Ioo_subset_Icc_self hs)))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a) K] using hle'

/-- Quadratic ODE blow-up comparison: if $u > 0$ and $u' \le C u^2$ on $[a, b]$ with
$1 - C u(a)(t - a) > 0$ on $[a, b]$, then $u(t) \le u(a) / (1 - C u(a)(t - a))$ for all
$t \in [a, b]$. -/
theorem le_div_of_hasDerivAt_le_mul_sq {u u' : ℝ → ℝ} {a b C : ℝ}
    (hu_pos : ∀ s ∈ Icc a b, 0 < u s)
    (hu : ∀ s ∈ Icc a b, HasDerivAt u (u' s) s)
    (hle : ∀ s ∈ Icc a b, u' s ≤ C * u s ^ 2)
    (hdenom : ∀ t ∈ Icc a b, 0 < 1 - C * u a * (t - a)) :
    ∀ t ∈ Icc a b, u t ≤ u a / (1 - C * u a * (t - a)) := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hua : 0 < u a := hu_pos a ha
  have hut : 0 < u t := hu_pos t ht
  have hlin := le_add_mul_of_hasDerivAt_le_const
    (f := fun s ↦ -(u s)⁻¹) (f' := fun s ↦ u' s / u s ^ 2) (a := a) (b := b) (C := C)
    (fun s hs ↦ by
      convert ((hu s hs).inv (hu_pos s hs).ne').neg using 1
      ring)
    (fun s hs ↦ (div_le_iff₀ (sq_pos_of_pos (hu_pos s hs))).mpr (hle s hs)) t ht
  have hdpos : 0 < 1 - C * u a * (t - a) := hdenom t ht
  have hinv : (1 - C * u a * (t - a)) / u a ≤ (u t)⁻¹ := by
    have heq : (1 - C * u a * (t - a)) / u a = (u a)⁻¹ - C * (t - a) := by
      field_simp [hua.ne']
    linarith
  rw [le_div_iff₀ hdpos]
  have hmul : (1 - C * u a * (t - a)) / u a * u t ≤ 1 := by
    calc
      (1 - C * u a * (t - a)) / u a * u t ≤ (u t)⁻¹ * u t :=
        mul_le_mul_of_nonneg_right hinv hut.le
      _ = 1 := inv_mul_cancel₀ hut.ne'
  have hmul' : (1 - C * u a * (t - a)) * u t ≤ u a := by
    have := mul_le_mul_of_nonneg_right hmul hua.le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hua.ne', one_mul] at this
  linarith

/-- Curvature-flow doubling-time bound: if $u > 0$ and $u' \le C u^2$ on $[a, b]$ with $C \ge 0$
and $C u(a)(b - a) \le 1/2$, then $u(t) \le 2 u(a)$ throughout $[a, b]$. -/
theorem doubling_time_of_hasDerivAt_le_mul_sq {u u' : ℝ → ℝ} {a b C : ℝ}
    (hC : 0 ≤ C)
    (hu_pos : ∀ s ∈ Icc a b, 0 < u s)
    (hu : ∀ s ∈ Icc a b, HasDerivAt u (u' s) s)
    (hle : ∀ s ∈ Icc a b, u' s ≤ C * u s ^ 2)
    (hstep : C * u a * (b - a) ≤ 1 / 2) :
    ∀ t ∈ Icc a b, u t ≤ 2 * u a := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hua : 0 < u a := hu_pos a ha
  have hhalf : ∀ s ∈ Icc a b, 1 / 2 ≤ 1 - C * u a * (s - a) := by
    intro s hs
    have hprod : C * u a * (s - a) ≤ C * u a * (b - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 a) (mul_nonneg hC hua.le)
    linarith
  have hbound := le_div_of_hasDerivAt_le_mul_sq hu_pos hu hle
    (fun s hs ↦ lt_of_lt_of_le (by norm_num) (hhalf s hs)) t ht
  calc
    u t ≤ u a / (1 - C * u a * (t - a)) := hbound
    _ ≤ u a / (1 / 2) := div_le_div_of_nonneg_left hua.le (by norm_num) (hhalf t ht)
    _ = 2 * u a := by ring

private lemma hasDerivAt_exp_neg_mul_div {β A : ℝ} (hβ : β ≠ 0) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (A / β) * Real.exp (-β * τ)) (-(A * Real.exp (-β * s))) s := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ -β * τ) (-β) s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-β)
  convert hlin.exp.const_mul (A / β) using 1
  field_simp [hβ]

/-- Uniform upper bound from an exponentially decaying derivative bound
$h'(s) \le A e^{-\beta s}$ on $[0, T]$: $h(t) \le h(0) + A / \beta$. -/
theorem le_initial_add_exp_integral {h h' : ℝ → ℝ} {β A T : ℝ}
    (hβ : 0 < β) (hA : 0 ≤ A)
    (hh : ∀ s ∈ Icc 0 T, HasDerivAt h (h' s) s)
    (hle : ∀ s ∈ Icc 0 T, h' s ≤ A * Real.exp (-β * s)) :
    ∀ t ∈ Icc 0 T, h t ≤ h 0 + A / β := by
  intro t ht
  have hanti : AntitoneOn (fun s ↦ h s + (A / β) * Real.exp (-β * s)) (Icc 0 T) :=
    antitoneOn_of_hasDerivAt_nonpos (f' := fun s ↦ h' s - A * Real.exp (-β * s))
      (fun s hs ↦ by
        convert (hh s hs).add (hasDerivAt_exp_neg_mul_div (A := A) hβ.ne' s) using 1)
      (fun s hs ↦ sub_nonpos.mpr (hle s hs))
  have hcmp := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hterm : 0 ≤ (A / β) * Real.exp (-β * t) := by positivity
  simp only [mul_zero, Real.exp_zero, mul_one] at hcmp
  linarith

/-- Integrating-factor lower bound for a scalar function satisfying
$h'(s) \ge -A e^{-\beta_1 s} - B e^{-\beta_2 s} h(s)$ on $[0, T]$ with $h(0) \ge 0$. -/
theorem ge_exp_integrating_factor_lower {h h' : ℝ → ℝ} {β₁ β₂ A B T : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hA : 0 ≤ A) (hB : 0 ≤ B) (hh0 : 0 ≤ h 0)
    (hh : ∀ s ∈ Icc 0 T, HasDerivAt h (h' s) s)
    (hge : ∀ s ∈ Icc 0 T, -A * Real.exp (-β₁ * s) - B * Real.exp (-β₂ * s) * h s ≤ h' s) :
    ∀ t ∈ Icc 0 T, h 0 * Real.exp (-B / β₂) - (A / β₁) * Real.exp (B / β₂) ≤ h t := by
  intro t ht
  let φ : ℝ → ℝ := fun s ↦ -(B / β₂) * Real.exp (-β₂ * s)
  have hφ_deriv (s : ℝ) : HasDerivAt φ (B * Real.exp (-β₂ * s)) s := by
    convert hasDerivAt_exp_neg_mul_div (A := -B) hβ₂.ne' s using 1
    · ext τ; dsimp only [φ]; ring
    · ring
  have hφ_nonpos (s : ℝ) : φ s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hB hβ₂.le)) (Real.exp_pos _).le
  have hmono : MonotoneOn
      (fun s ↦ Real.exp (φ s) * h s - (A / β₁) * Real.exp (-β₁ * s)) (Icc 0 T) := by
    refine monoOn_of_hasDerivAt_nonneg
      (f' := fun s ↦ Real.exp (φ s) * (h' s + B * Real.exp (-β₂ * s) * h s) +
        A * Real.exp (-β₁ * s)) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hprod : HasDerivAt (fun τ ↦ Real.exp (φ τ) * h τ)
          (Real.exp (φ s) * (h' s + B * Real.exp (-β₂ * s) * h s)) s := by
        convert (hφ_deriv s).exp.mul (hh s hs) using 1; ring
      convert hprod.sub (hasDerivAt_exp_neg_mul_div (A := A) hβ₁.ne' s) using 1; ring
    · have h1 : -A * Real.exp (-β₁ * s) ≤ h' s + B * Real.exp (-β₂ * s) * h s := by
        linarith [hge s hs]
      have h2 : Real.exp (φ s) ≤ 1 := Real.exp_le_one_iff.mpr (hφ_nonpos s)
      have hAe : 0 ≤ A * Real.exp (-β₁ * s) := by positivity
      have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (φ s)).le
      nlinarith
  have hcmp := hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hφ0 : φ 0 = -B / β₂ := by simp only [φ, mul_zero, Real.exp_zero, mul_one, neg_div]
  have hAe_t : 0 ≤ (A / β₁) * Real.exp (-β₁ * t) := by positivity
  have hbound : Real.exp (-B / β₂) * h 0 - A / β₁ ≤ Real.exp (φ t) * h t := by
    simp only [hφ0, mul_zero, Real.exp_zero, mul_one] at hcmp; linarith
  have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-φ t)).le
  have hcancel : Real.exp (-φ t) * (Real.exp (φ t) * h t) = h t := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  have hneg_φ_le : -φ t ≤ B / β₂ := by
    have hexp_le : Real.exp (-β₂ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ₂.le) ht.1)
    dsimp only [φ]; rw [neg_mul, neg_neg]
    exact (mul_le_mul_of_nonneg_left hexp_le (div_nonneg hB hβ₂.le)).trans_eq (mul_one _)
  have h1le : 1 ≤ Real.exp (-φ t) := Real.one_le_exp (neg_nonneg.mpr (hφ_nonpos t))
  have hnn : 0 ≤ Real.exp (-B / β₂) * h 0 := mul_nonneg (Real.exp_pos _).le hh0
  have hterm2 : Real.exp (-φ t) * (A / β₁) ≤ (A / β₁) * Real.exp (B / β₂) := by
    rw [mul_comm (A / β₁)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hneg_φ_le) (div_nonneg hA hβ₁.le)
  nlinarith

/-- Integrating-factor upper bound for a scalar function satisfying
$h_0'(s) \le A e^{-\beta_0 s} + (B_1 e^{-\beta_1 s} + B_2 e^{-\beta_2 s}) h_0(s)$ on $[0, T]$
with $h_0(0) + A / \beta_0 \ge 0$. -/
theorem le_exp_integrating_factor_upper {h₀ h₀' : ℝ → ℝ} {β₀ β₁ β₂ A B₁ B₂ T : ℝ}
    (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hh0 : 0 ≤ h₀ 0 + A / β₀)
    (hh₀ : ∀ s ∈ Icc 0 T, HasDerivAt h₀ (h₀' s) s)
    (hle : ∀ s ∈ Icc 0 T,
      h₀' s ≤ A * Real.exp (-β₀ * s) +
        (B₁ * Real.exp (-β₁ * s) + B₂ * Real.exp (-β₂ * s)) * h₀ s) :
    ∀ t ∈ Icc 0 T, h₀ t ≤ Real.exp (B₁ / β₁ + B₂ / β₂) * (h₀ 0 + A / β₀) := by
  intro t ht
  let ψ : ℝ → ℝ := fun s ↦ (B₁ / β₁) * Real.exp (-β₁ * s) + (B₂ / β₂) * Real.exp (-β₂ * s)
  let M : ℝ := B₁ / β₁ + B₂ / β₂
  have hψ_deriv (s : ℝ) :
      HasDerivAt ψ (-(B₁ * Real.exp (-β₁ * s) + B₂ * Real.exp (-β₂ * s))) s := by
    convert (hasDerivAt_exp_neg_mul_div (A := B₁) hβ₁.ne' s).add
      (hasDerivAt_exp_neg_mul_div (A := B₂) hβ₂.ne' s) using 1
    ring
  have hψ_le_M : ∀ s ∈ Icc 0 T, ψ s ≤ M := fun s hs ↦ by
    have he1 : Real.exp (-β₁ * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ₁.le) hs.1)
    have he2 : Real.exp (-β₂ * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ₂.le) hs.1)
    exact add_le_add
      ((mul_le_mul_of_nonneg_left he1 (div_nonneg hB₁ hβ₁.le)).trans_eq (mul_one _))
      ((mul_le_mul_of_nonneg_left he2 (div_nonneg hB₂ hβ₂.le)).trans_eq (mul_one _))
  have hΦ_bound := le_initial_add_exp_integral
    (h := fun s ↦ Real.exp (ψ s) * h₀ s)
    (h' := fun s ↦ Real.exp (ψ s) *
      (h₀' s - (B₁ * Real.exp (-β₁ * s) + B₂ * Real.exp (-β₂ * s)) * h₀ s))
    (β := β₀) (A := Real.exp M * A) (T := T)
    hβ₀ (mul_nonneg (Real.exp_pos M).le hA)
    (fun s hs ↦ by convert (hψ_deriv s).exp.mul (hh₀ s hs) using 1; ring)
    (fun s hs ↦ by
      have hdiff : h₀' s - (B₁ * Real.exp (-β₁ * s) + B₂ * Real.exp (-β₂ * s)) * h₀ s ≤
          A * Real.exp (-β₀ * s) := by linarith [hle s hs]
      calc
        Real.exp (ψ s) *
            (h₀' s - (B₁ * Real.exp (-β₁ * s) + B₂ * Real.exp (-β₂ * s)) * h₀ s)
          ≤ Real.exp (ψ s) * (A * Real.exp (-β₀ * s)) :=
            mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
        _ ≤ Real.exp M * (A * Real.exp (-β₀ * s)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hψ_le_M s hs)) (by positivity)
        _ = Real.exp M * A * Real.exp (-β₀ * s) := (mul_assoc _ _ _).symm)
    t ht
  have hψ0 : ψ 0 = M := by simp only [ψ, M, mul_zero, Real.exp_zero, mul_one]
  have hΦt : Real.exp (ψ t) * h₀ t ≤ Real.exp M * (h₀ 0 + A / β₀) := by
    rw [hψ0] at hΦ_bound; linarith [show Real.exp M * (h₀ 0 + A / β₀) =
      Real.exp M * h₀ 0 + Real.exp M * A / β₀ by ring]
  have h1le : 1 ≤ Real.exp (ψ t) := Real.one_le_exp (by dsimp only [ψ]; positivity)
  have hdiv : h₀ t ≤ Real.exp M * (h₀ 0 + A / β₀) / Real.exp (ψ t) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hΦt)
  exact hdiv.trans (div_le_self (mul_nonneg (Real.exp_pos M).le hh0) h1le)

/-- A continuous function on $[0, \infty)$ whose integrals $\int_0^T g(s) \, ds$ are uniformly
bounded above by $V$ attains values strictly below any prescribed threshold $\delta > 0$. -/
theorem exists_lt_of_integral_le {g : ℝ → ℝ} {V δ : ℝ}
    (hg : ContinuousOn g (Ici 0))
    (hint : ∀ T ≥ 0, ∫ s in (0 : ℝ)..T, g s ≤ V)
    (hδ : 0 < δ) :
    ∃ t₀ ≥ 0, g t₀ < δ := by
  by_contra hno
  push Not at hno
  let T : ℝ := (|V| + 1) / δ
  have hT_nonneg : 0 ≤ T := (div_pos (by positivity) hδ).le
  have hg_int : IntervalIntegrable g volume 0 T :=
    (hg.mono (fun s hs ↦ by rw [uIcc_of_le hT_nonneg] at hs; exact hs.1)).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hT_nonneg intervalIntegrable_const hg_int
    (fun s hs ↦ hno s hs.1)
  have hconst : ∫ _ in (0 : ℝ)..T, δ = δ * T := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hle : δ * T ≤ V := (hconst ▸ hmono).trans (hint T hT_nonneg)
  have hδT : δ * T = |V| + 1 := mul_div_cancel₀ _ hδ.ne'
  linarith [le_abs_self V]

/-- General self-trapping exponential decay: if $u : [t_0, \infty) \to [0, \infty)$ is
differentiable with $u(t_0) < \delta$ and satisfies the conditional decay step
$u(s) \le \delta \implies u'(s) \le -\alpha u(s)$ for all $s \ge t_0$ with $\alpha \ge 0$, then
$u(t) \le u(t_0) e^{-\alpha (t - t_0)}$ for all $t \ge t_0$. -/
theorem quadratic_ode_trapping_exp_decay_of_step {u u' : ℝ → ℝ} {t₀ α δ : ℝ}
    (hα : 0 ≤ α) (hu0 : u t₀ < δ)
    (hu_nonneg : ∀ t ≥ t₀, 0 ≤ u t)
    (hu_deriv : ∀ t ≥ t₀, HasDerivAt u (u' t) t)
    (hstep : ∀ s ≥ t₀, u s ≤ δ → u' s ≤ -α * u s) :
    ∀ t ≥ t₀, u t ≤ u t₀ * Real.exp (-α * (t - t₀)) := by
  have htrap : ∀ t ≥ t₀, u t < δ := by
    intro t₁ ht₁
    by_contra hge
    push Not at hge
    let S : Set ℝ := {s ∈ Icc t₀ t₁ | δ ≤ u s}
    have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hge⟩
    have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
    have hS_closed : IsClosed S :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun s (hs : s ∈ Icc t₀ t₁) ↦ (hu_deriv s hs.1).continuousAt.continuousWithinAt)
        isClosed_Icc isClosed_Ici
    let t_star : ℝ := sInf S
    have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht0_lt : t₀ < t_star := lt_of_le_of_ne ht_star_mem.1.1 fun heq ↦ by
      have : δ ≤ u t₀ := heq ▸ ht_star_mem.2; linarith
    have hu_le_on : ∀ s ∈ Icc t₀ t_star, u s ≤ δ := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have hIco : ∀ r ∈ Ico t₀ t_star, u r ≤ δ := fun r hr ↦ by
          by_contra hrgt; push Not at hrgt
          exact not_le_of_gt hr.2
            (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans ht_star_mem.1.2⟩, hrgt.le⟩)
        have hcl : t_star ∈ closure (Ico t₀ t_star) := by
          rw [closure_Ico ht0_lt.ne]; exact right_mem_Icc.mpr ht0_lt.le
        exact (hu_deriv t_star ht_star_mem.1.1).continuousAt.continuousWithinAt.closure_le hcl
          continuousWithinAt_const hIco
      · by_contra hsgt; push Not at hsgt
        exact not_le_of_gt hlt (csInf_le hS_bdd ⟨⟨hs.1, hs.2.trans ht_star_mem.1.2⟩, hsgt.le⟩)
    have hgr := le_mul_exp_of_hasDerivAt_le_mul (u := u) (u' := u') (a := t₀) (b := t_star)
      (K := -α) (fun s hs ↦ hu_deriv s hs.1)
      (fun s hs ↦ hstep s hs.1 (hu_le_on s hs)) t_star ⟨ht0_lt.le, le_rfl⟩
    have hexp_le : Real.exp (-α * (t_star - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht0_lt.le])
    have hu_star_le : u t_star ≤ u t₀ :=
      hgr.trans ((mul_le_mul_of_nonneg_left hexp_le (hu_nonneg t₀ le_rfl)).trans_eq (mul_one _))
    linarith [ht_star_mem.2]
  intro t ht
  simpa only [neg_mul] using le_mul_exp_of_hasDerivAt_le_neg_mul
    (g := u) (g' := u') (T := t₀) (lam := α)
    (fun s hs ↦ hu_deriv s hs) (fun s hs ↦ hstep s hs (htrap s hs).le) ht

/-- Self-trapping exponential decay for a nonnegative solution of a quadratic differential
inequality $u' \le -\kappa u + C u^2$ starting strictly below the barrier $\delta$ with
$C \delta \le \kappa / 2$. -/
theorem quadratic_ode_trapping_exp_decay {u u' : ℝ → ℝ} {t₀ κ C δ : ℝ}
    (hκ : 0 ≤ κ) (hCδ : C * δ ≤ κ / 2) (hu0 : u t₀ < δ)
    (hu_nonneg : ∀ t ≥ t₀, 0 ≤ u t)
    (hu_deriv : ∀ t ≥ t₀, HasDerivAt u (u' t) t)
    (hu_ineq : ∀ t ≥ t₀, u' t ≤ -κ * u t + C * u t ^ 2) :
    ∀ t ≥ t₀, u t ≤ u t₀ * Real.exp (-(κ / 2) * (t - t₀)) := by
  refine quadratic_ode_trapping_exp_decay_of_step (by linarith) hu0 hu_nonneg hu_deriv
    fun s hs hus ↦ ?_
  have hunn : 0 ≤ u s := hu_nonneg s hs
  by_cases hC : 0 ≤ C
  · have hCus : C * u s ≤ κ / 2 := (mul_le_mul_of_nonneg_left hus hC).trans hCδ
    have hsq : C * u s ^ 2 ≤ (κ / 2) * u s := by
      simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right hCus hunn
    linarith [hu_ineq s hs]
  · have hsq : C * u s ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) (sq_nonneg _)
    nlinarith [hu_ineq s hs]

end ScalarODE

end TauCeti
