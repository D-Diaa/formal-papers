/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Whole-Line Heat-Kernel Bounds, Volterra–Gamma Iteration, and Caloric Flow

Analytical heat-kernel, Volterra–Gamma, caloric-flow continuity, and test-function Duhamel
estimates supporting whole-line 1D multiplicative SHE well-posedness in
`ProbabilityTheory.SheCore`.

## Main declarations

* Squared heat-kernel & sub-exponential integral bounds:
  `lineHeatKernel_sq_eq`, `lineHeatPropagator_exp_mul`, `integrable_lineHeatKernel_mul_exp_abs`,
  `integral_lineHeatKernel_mul_exp_abs_le`, `integrable_lineHeatKernel_sq_mul_exp_abs`,
  `integral_lineHeatKernel_sq_mul_exp_abs_le`.
* Narrow-wedge squared convolution & Beta–Gamma Volterra iteration:
  `integrable_lineHeatKernel_sq_mul_sq`, `integral_lineHeatKernel_sq_conv`,
  `integrableOn_beta_volterra`, `beta_volterra_integral`, `integral_Ioc_rpow_half_sub`,
  `volterra_iter_subexp_bound`, `volterra_iter_narrowWedge_bound`,
  `summable_pow_div_gamma_half`, `summable_pow_div_sqrt_gamma_half`,
  `summable_pow_div_gamma_one_add_half`, `summable_pow_div_sqrt_gamma_one_add_half`,
  `tendsto_pow_div_gamma_half_zero`, `tendsto_pow_div_gamma_one_add_half_zero`.
* Joint continuity of caloric flow for continuous sub-exponential initial data:
  `caloricFlow`, `caloricFlow_def`, `caloricFlow_of_nonpos`, `caloricFlow_of_pos`,
  `caloricFlow_zero`, `abs_caloricFlow_le`, `continuousOn_caloricFlow`, `caloricFlowPath`,
  `caloricFlowPath_def`, `caloricFlowPath_apply`.
* Test-function Duhamel identity, narrow-wedge trace limit, & witness under standard Lean axioms:
  `lineHeatPropagator_sub_eq_integral_deriv_deriv`, `lineHeatKernel_duhamel_shift`,
  `tendsto_lineSpatialPairing_lineHeatKernel`, `caloricFlow_exp`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution

namespace ProbabilityTheory.SheCore

/-! ### Squared Heat-Kernel & Sub-Exponential Integral Bounds -/

section SquaredHeatKernelAndSubexpBounds

/-- Squaring identity $G_\alpha(u, z)^2 = (4\pi\alpha u)^{-1/2} G_\alpha(u/2, z)$ for
$\alpha > 0$ and $u > 0$. -/
theorem lineHeatKernel_sq_eq {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (z : ℝ) :
    lineHeatKernel α u z ^ 2 =
      (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) * lineHeatKernel α (u / 2) z := by
  have hu2 : 0 < u / 2 := half_pos hu
  rw [lineHeatKernel_of_pos hα hu, lineHeatKernel_of_pos hα hu2, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
  have hpow : (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) *
      (2 * Real.pi * α * (u / 2)) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi * α * u) ^ (-(1 / 2 : ℝ) * ↑(2 : ℕ)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hmul : (4 * Real.pi * α * u) * (2 * Real.pi * α * (u / 2)) =
        (2 * Real.pi * α * u) ^ (2 : ℕ) := by ring
    rw [hmul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  have hexp : Real.exp (↑(2 : ℕ) * (-(z ^ 2) / (2 * α * u))) =
      Real.exp (-(z ^ 2) / (2 * α * (u / 2))) := by
    congr 1; push_cast; ring
  rw [← mul_assoc, hpow, hexp]

private lemma lineHeatKernel_mul_exp_mul_eq {α v : ℝ} (hα : 0 < α) (hv : 0 < v) (A x y : ℝ) :
    lineHeatKernel α v (x - y) * Real.exp (A * y) =
      Real.exp (A * x + α * A ^ 2 * v / 2) * lineHeatKernel α v (y - (x + α * A * v)) := by
  rw [lineHeatKernel_of_pos hα hv, lineHeatKernel_of_pos hα hv]
  have hsq : -(x - y) ^ 2 / (2 * α * v) + A * y =
      (A * x + α * A ^ 2 * v / 2) + -(y - (x + α * A * v)) ^ 2 / (2 * α * v) := by
    have : 2 * α * v ≠ 0 := by positivity
    field_simp; ring
  rw [mul_assoc, ← Real.exp_add, hsq, Real.exp_add]; ring

private lemma integrable_lineHeatKernel_mul_exp_mul {α v : ℝ} (hα : 0 < α) (hv : 0 < v)
    (A x : ℝ) : Integrable (fun y : ℝ ↦ lineHeatKernel α v (x - y) * Real.exp (A * y)) := by
  rw [show (fun y : ℝ ↦ lineHeatKernel α v (x - y) * Real.exp (A * y)) =
      fun y ↦ Real.exp (A * x + α * A ^ 2 * v / 2) *
        lineHeatKernel α v (y - (x + α * A * v)) from
      funext (lineHeatKernel_mul_exp_mul_eq hα hv A x)]
  exact ((integrable_lineHeatKernel hα hv).comp_sub_right (x + α * A * v)).const_mul _

/-- Propagator action on exponential weights:
$(P_v^\alpha e^{A(\cdot)})(x) = \exp(A x + \alpha A^2 v / 2)$ for $\alpha > 0$ and $v > 0$. -/
theorem lineHeatPropagator_exp_mul {α v : ℝ} (hα : 0 < α) (hv : 0 < v) (A x : ℝ) :
    lineHeatPropagator α v (fun y ↦ Real.exp (A * y)) x =
      Real.exp (A * x + α * A ^ 2 * v / 2) := by
  rw [lineHeatPropagator_def, show (fun y : ℝ ↦ lineHeatKernel α v (x - y) * Real.exp (A * y)) =
      fun y ↦ Real.exp (A * x + α * A ^ 2 * v / 2) *
        lineHeatKernel α v (y - (x + α * A * v)) from
      funext (lineHeatKernel_mul_exp_mul_eq hα hv A x),
    MeasureTheory.integral_const_mul,
    integral_sub_right_eq_self (lineHeatKernel α v) (x + α * A * v),
    integral_lineHeatKernel hα hv, mul_one]

private lemma continuous_lineHeatKernel {α v : ℝ} (hα : 0 < α) (hv : 0 < v) :
    Continuous (lineHeatKernel α v) := by
  rw [show lineHeatKernel α v = TauCeti.heatKernel (α * v / 2) from
    funext (lineHeatKernel_eq_tauCeti_heatKernel hα hv)]
  exact (TauCeti.contDiff_heatKernel _ (k := 0)).continuous

private lemma continuous_lineHeatKernel_sub {α v : ℝ} (hα : 0 < α) (hv : 0 < v) (x : ℝ) :
    Continuous (fun y : ℝ ↦ lineHeatKernel α v (x - y)) :=
  (continuous_lineHeatKernel hα hv).comp (continuous_const.sub continuous_id)

private lemma exp_abs_mul_le_add (A y : ℝ) :
    Real.exp (A * |y|) ≤ Real.exp (A * y) + Real.exp ((-A) * y) := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

/-- Integrability of $y \mapsto G_\alpha(v, x - y) e^{A |y|}$ for $\alpha > 0$, $v > 0$, and
$A \in \mathbb{R}$. -/
theorem integrable_lineHeatKernel_mul_exp_abs {α v : ℝ} (hα : 0 < α) (hv : 0 < v) (A x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α v (x - y) * Real.exp (A * |y|)) := by
  refine ((integrable_lineHeatKernel_mul_exp_mul hα hv A x).add
    (integrable_lineHeatKernel_mul_exp_mul hα hv (-A) x)).mono'
    ((continuous_lineHeatKernel_sub hα hv x).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le),
    Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (exp_abs_mul_le_add A y) (lineHeatKernel_nonneg _ _ _)

/-- Sub-exponential propagator bound
$\int_{\mathbb{R}} G_\alpha(v, x - y) e^{A |y|}\,\mathrm{d}y \le 2 e^{A |x| + \alpha A^2 v / 2}$
for $\alpha > 0$, $v > 0$, and $A \ge 0$. -/
theorem integral_lineHeatKernel_mul_exp_abs_le {α v : ℝ} (hα : 0 < α) (hv : 0 < v) {A : ℝ}
    (hA : 0 ≤ A) (x : ℝ) :
    ∫ y : ℝ, lineHeatKernel α v (x - y) * Real.exp (A * |y|) ≤
      2 * Real.exp (A * |x| + α * A ^ 2 * v / 2) := by
  have hint_pos := integrable_lineHeatKernel_mul_exp_mul hα hv A x
  have hint_neg := integrable_lineHeatKernel_mul_exp_mul hα hv (-A) x
  have hle : (∫ y : ℝ, lineHeatKernel α v (x - y) * Real.exp (A * |y|)) ≤
      ∫ y : ℝ, (lineHeatKernel α v (x - y) * Real.exp (A * y) +
        lineHeatKernel α v (x - y) * Real.exp ((-A) * y)) :=
    integral_mono (integrable_lineHeatKernel_mul_exp_abs hα hv A x)
      (hint_pos.add hint_neg) fun y ↦ by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (exp_abs_mul_le_add A y) (lineHeatKernel_nonneg _ _ _)
  rw [integral_add hint_pos hint_neg] at hle
  change _ ≤ lineHeatPropagator α v (fun y ↦ Real.exp (A * y)) x +
    lineHeatPropagator α v (fun y ↦ Real.exp ((-A) * y)) x at hle
  rw [lineHeatPropagator_exp_mul hα hv A x, lineHeatPropagator_exp_mul hα hv (-A) x,
    neg_sq] at hle
  have h1 : Real.exp (A * x + α * A ^ 2 * v / 2) ≤ Real.exp (A * |x| + α * A ^ 2 * v / 2) :=
    Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self x) hA) le_rfl)
  have h2 : Real.exp ((-A) * x + α * A ^ 2 * v / 2) ≤ Real.exp (A * |x| + α * A ^ 2 * v / 2) := by
    refine Real.exp_le_exp.mpr (add_le_add ?_ le_rfl)
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs x) hA
  linarith

/-- Integrability of $y \mapsto G_\alpha(u, x - y)^2 e^{A |y|}$ for $\alpha > 0$, $u > 0$, and
$A \in \mathbb{R}$. -/
theorem integrable_lineHeatKernel_sq_mul_exp_abs {α u : ℝ} (hα : 0 < α) (hu : 0 < u) (A x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α u (x - y) ^ 2 * Real.exp (A * |y|)) := by
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α u (x - y) ^ 2 * Real.exp (A * |y|)) =
      fun y ↦ (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) *
        (lineHeatKernel α (u / 2) (x - y) * Real.exp (A * |y|)) := by
    ext y; rw [lineHeatKernel_sq_eq hα hu (x - y), mul_assoc]
  rw [hcongr]
  exact (integrable_lineHeatKernel_mul_exp_abs hα (half_pos hu) A x).const_mul _

/-- Sub-exponential squared heat-kernel bound
$\int_{\mathbb{R}} G_\alpha(u, x - y)^2 e^{A |y|}\,\mathrm{d}y \le
2 (4\pi\alpha u)^{-1/2} e^{A |x| + \alpha A^2 u / 4}$ for $\alpha > 0$, $u > 0$, and $A \ge 0$. -/
theorem integral_lineHeatKernel_sq_mul_exp_abs_le {α u : ℝ} (hα : 0 < α) (hu : 0 < u) {A : ℝ}
    (hA : 0 ≤ A) (x : ℝ) :
    ∫ y : ℝ, lineHeatKernel α u (x - y) ^ 2 * Real.exp (A * |y|) ≤
      2 * (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) *
        Real.exp (A * |x| + α * A ^ 2 * u / 4) := by
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α u (x - y) ^ 2 * Real.exp (A * |y|)) =
      fun y ↦ (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) *
        (lineHeatKernel α (u / 2) (x - y) * Real.exp (A * |y|)) := by
    ext y; rw [lineHeatKernel_sq_eq hα hu (x - y), mul_assoc]
  rw [hcongr, MeasureTheory.integral_const_mul]
  have hbound := integral_lineHeatKernel_mul_exp_abs_le hα (half_pos hu) hA x
  rw [show α * A ^ 2 * (u / 2) / 2 = α * A ^ 2 * u / 4 by ring] at hbound
  calc (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) *
        ∫ y : ℝ, lineHeatKernel α (u / 2) (x - y) * Real.exp (A * |y|)
      ≤ (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) *
          (2 * Real.exp (A * |x| + α * A ^ 2 * u / 4)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 2 * (4 * Real.pi * α * u) ^ (-(1 / 2 : ℝ)) * Real.exp (A * |x| + α * A ^ 2 * u / 4) := by
        ring

end SquaredHeatKernelAndSubexpBounds

/-! ### Narrow-Wedge Squared Convolution & Beta–Gamma Volterra Iteration -/

section NarrowWedgeAndVolterraIteration

/-- Integrability of the squared heat-kernel product
$y \mapsto G_\alpha(t - s, x - y)^2 G_\alpha(s, y)^2$ for $0 < s < t$ and $\alpha > 0$. -/
theorem integrable_lineHeatKernel_sq_mul_sq {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (hst : s < t)
    (x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) =
      fun y ↦ ((4 * Real.pi * α * (t - s)) ^ (-(1 / 2 : ℝ)) *
        (4 * Real.pi * α * s) ^ (-(1 / 2 : ℝ))) *
        (lineHeatKernel α ((t - s) / 2) (x - y) * lineHeatKernel α (s / 2) y) := by
    ext y; rw [lineHeatKernel_sq_eq hα hts, lineHeatKernel_sq_eq hα hs]; ring
  rw [hcongr]
  refine Integrable.const_mul ?_ _
  have hbound : ∀ y : ℝ, ‖lineHeatKernel α ((t - s) / 2) (x - y) * lineHeatKernel α (s / 2) y‖ ≤
      (2 * Real.pi * α * (s / 2)) ^ (-(1 / 2 : ℝ)) * lineHeatKernel α ((t - s) / 2) (x - y) := by
    intro y
    have hK1 : 0 ≤ lineHeatKernel α ((t - s) / 2) (x - y) := lineHeatKernel_nonneg _ _ _
    have hK2 : 0 ≤ lineHeatKernel α (s / 2) y := lineHeatKernel_nonneg _ _ _
    have hK2_le : lineHeatKernel α (s / 2) y ≤ (2 * Real.pi * α * (s / 2)) ^ (-(1 / 2 : ℝ)) := by
      rw [lineHeatKernel_of_pos hα (half_pos hs)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity)))
    rw [Real.norm_of_nonneg (mul_nonneg hK1 hK2), mul_comm]
    exact mul_le_mul_of_nonneg_right hK2_le hK1
  have hint : Integrable (fun y : ℝ ↦
      (2 * Real.pi * α * (s / 2)) ^ (-(1 / 2 : ℝ)) * lineHeatKernel α ((t - s) / 2) (x - y)) :=
    ((integrable_lineHeatKernel hα (half_pos hts)).comp_sub_left x).const_mul _
  exact hint.mono' ((continuous_lineHeatKernel_sub hα (half_pos hts) x).mul
    (continuous_lineHeatKernel hα (half_pos hs))).aestronglyMeasurable (ae_of_all _ hbound)

/-- Exact narrow-wedge squared convolution identity:
$\int_{\mathbb{R}} G_\alpha(t - s, x - y)^2 G_\alpha(s, y)^2\,\mathrm{d}y =
(4\pi\alpha)^{-1/2} \sqrt{t / ((t - s) s)}\, G_\alpha(t, x)^2$. -/
theorem integral_lineHeatKernel_sq_conv {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (hst : s < t)
    (x : ℝ) :
    ∫ y : ℝ, lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2 =
      (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.sqrt (t / ((t - s) * s)) *
        lineHeatKernel α t x ^ 2 := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have ht : 0 < t := hs.trans hst
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α (t - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) =
      fun y ↦ ((4 * Real.pi * α * (t - s)) ^ (-(1 / 2 : ℝ)) *
        (4 * Real.pi * α * s) ^ (-(1 / 2 : ℝ))) *
        (lineHeatKernel α ((t - s) / 2) (x - y) * lineHeatKernel α (s / 2) y) := by
    ext y; rw [lineHeatKernel_sq_eq hα hts, lineHeatKernel_sq_eq hα hs]; ring
  rw [hcongr, MeasureTheory.integral_const_mul,
    lineHeatKernel_convolution hα (half_pos hts) (half_pos hs) x,
    show (t - s) / 2 + s / 2 = t / 2 by ring]
  have hKt : lineHeatKernel α (t / 2) x =
      (4 * Real.pi * α * t) ^ (1 / 2 : ℝ) * lineHeatKernel α t x ^ 2 := by
    rw [lineHeatKernel_sq_eq hα ht x, ← mul_assoc, ← Real.rpow_add (by positivity),
      add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hKt, ← mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hts.le,
    Real.mul_rpow (by positivity) hs.le, Real.mul_rpow (by positivity) ht.le,
    Real.div_rpow ht.le (mul_nonneg hts.le hs.le), Real.mul_rpow hts.le hs.le]
  have h4pi : (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
      (4 * Real.pi * α) ^ (1 / 2 : ℝ) = (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) := by
    rw [mul_assoc, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero, mul_one]
  have hdiv : (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) =
      t ^ (1 / 2 : ℝ) / ((t - s) ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hts.le, Real.rpow_neg hs.le]; ring
  calc ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ)) *
        ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))) *
        ((4 * Real.pi * α) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))
      = ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
          (4 * Real.pi * α) ^ (1 / 2 : ℝ)) *
          ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by ring
    _ = (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
          (t ^ (1 / 2 : ℝ) / ((t - s) ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ))) := by rw [h4pi, hdiv]

private lemma integrableOn_rpow_half_sub {t γ : ℝ} (ht : 0 < t) (hγ : -1 < γ) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * s ^ γ) (Ioc 0 t) := by
  rw [← Ioc_union_Ioc_eq_Ioc (half_pos ht).le (half_le_self ht.le)]
  refine IntegrableOn.union ?_ ?_
  · have hleft : IntervalIntegrable (fun s : ℝ ↦ s ^ γ * (t - s) ^ (-(1 / 2 : ℝ))) volume 0
        (t / 2) := (intervalIntegral.intervalIntegrable_rpow' hγ).mul_continuousOn
      (continuousOn_of_forall_continuousAt fun s hs ↦ ContinuousAt.rpow (by fun_prop)
        continuousAt_const (Or.inl (by rw [uIcc_of_le (half_pos ht).le] at hs; linarith [hs.2])))
    simpa [mul_comm] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos ht).le).mp hleft
  · have hright : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * s ^ γ) volume
        (t / 2) t := IntervalIntegrable.mul_continuousOn
      (by simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : -1 < -(1 / 2 : ℝ)) (a := t - t) (b := t - t / 2)).comp_sub_left t).symm)
      (continuousOn_of_forall_continuousAt fun s hs ↦ ContinuousAt.rpow continuousAt_id
        continuousAt_const (Or.inl (by rw [uIcc_of_le (by linarith)] at hs; linarith [hs.1])))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hright

/-- Integrability of the Beta–Volterra kernel $s \mapsto (t - s)^{-1/2} s^{\beta - 1/2}$ on
$(0, t]$ for $t > 0$ and $\beta > -1/2$. -/
theorem integrableOn_beta_volterra {t β : ℝ} (ht : 0 < t) (hβ : -(1 / 2 : ℝ) < β) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (β - 1 / 2)) (Ioc 0 t) :=
  integrableOn_rpow_half_sub ht (by linarith)

/-- Exact Beta–Gamma integral on $(0, t]$:
$\int_0^t (t - s)^{-1/2} s^\gamma\,\mathrm{d}s =
t^{\gamma + 1/2} \frac{\Gamma(1/2)\Gamma(\gamma + 1)}{\Gamma(\gamma + 3/2)}$
for $t > 0$ and $\gamma > -1$. -/
theorem integral_Ioc_rpow_half_sub {t γ : ℝ} (ht : 0 < t) (hγ : -1 < γ) :
    ∫ s in Ioc (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * s ^ γ =
      t ^ (γ + 1 / 2) * (Real.Gamma (1 / 2) * Real.Gamma (γ + 1) / Real.Gamma (γ + 3 / 2)) := by
  have hscaled := Complex.betaIntegral_scaled (γ + 1 : ℂ) (1 / 2 : ℂ) ht
  have hgam : Complex.Gamma (γ + 1 : ℂ) * Complex.Gamma (1 / 2 : ℂ) =
      Complex.Gamma ((γ + 1 : ℂ) + (1 / 2 : ℂ)) * Complex.betaIntegral (γ + 1 : ℂ) (1 / 2 : ℂ) :=
    Complex.Gamma_mul_Gamma_eq_betaIntegral (by norm_cast; linarith) (by norm_num)
  have hIoo_ae : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
      (((t - s) ^ (-(1 / 2 : ℝ)) * s ^ γ : ℝ) : ℂ) =
        (s : ℂ) ^ ((γ + 1 : ℂ) - 1) * ((t : ℂ) - s) ^ ((1 / 2 : ℂ) - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with s hs _
    rw [Complex.ofReal_mul, mul_comm, show ((γ + 1 : ℂ) - 1) = ((γ : ℝ) : ℂ) by ring,
      show ((1 / 2 : ℂ) - 1) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
      Complex.ofReal_cpow hs.1.le, Complex.ofReal_cpow (sub_nonneg.mpr hs.2), Complex.ofReal_sub]
  have hcast : ((∫ s in Ioc (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * s ^ γ : ℝ) : ℂ) =
      (t : ℂ) ^ ((γ + 1 : ℂ) + (1 / 2 : ℂ) - 1) * Complex.betaIntegral (γ + 1 : ℂ) (1 / 2 : ℂ) := by
    rw [← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_ofReal,
      ← hscaled, intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le]
    exact MeasureTheory.integral_congr_ae hIoo_ae
  have hcpos : Complex.Gamma ((γ + 1 : ℂ) + (1 / 2 : ℂ)) ≠ 0 := by
    rw [show (γ + 1 : ℂ) + (1 / 2 : ℂ) = ((γ + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hbeta : Complex.betaIntegral (γ + 1 : ℂ) (1 / 2 : ℂ) =
      Complex.Gamma (1 / 2 : ℂ) * Complex.Gamma (γ + 1 : ℂ) /
        Complex.Gamma ((γ + 1 : ℂ) + (1 / 2 : ℂ)) := by
    rw [eq_div_iff hcpos, mul_comm (Complex.Gamma (1 / 2 : ℂ)), mul_comm _ (Complex.Gamma _)]
    exact hgam.symm
  refine Complex.ofReal_inj.mp ?_
  rw [hcast, hbeta, show (γ + 1 : ℂ) + (1 / 2 : ℂ) - 1 = ((γ + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow ht.le, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (γ + 1 : ℂ) = ((γ + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((γ + 1 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = ((γ + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast; ring

/-- Scaled Beta–Gamma Volterra identity:
$\sqrt{t} \int_0^t (t - s)^{-1/2} s^{\beta - 1/2}\,\mathrm{d}s =
t^{\beta + 1/2} \frac{\Gamma(1/2)\Gamma(\beta + 1/2)}{\Gamma(\beta + 1)}$
for $t > 0$ and $\beta > -1/2$. -/
theorem beta_volterra_integral {t β : ℝ} (ht : 0 < t) (hβ : -(1 / 2 : ℝ) < β) :
    Real.sqrt t * ∫ s in Ioc (0 : ℝ) t, (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (β - 1 / 2) =
      t ^ (β + 1 / 2) * (Real.Gamma (1 / 2) * Real.Gamma (β + 1 / 2) / Real.Gamma (β + 1)) := by
  rw [integral_Ioc_rpow_half_sub ht (by linarith), Real.sqrt_eq_rpow,
    show β - 1 / 2 + 1 / 2 = β by ring, show β - 1 / 2 + 1 = β + 1 / 2 by ring,
    show β - 1 / 2 + 3 / 2 = β + 1 by ring, ← mul_assoc,
    ← Real.rpow_add ht, add_comm (1 / 2 : ℝ) β]

/-- Volterra iteration bound for continuous-data second moments with kernel $(t - s)^{-1/2}$:
$f(t) \le M (C_0 \sqrt{\pi})^k t^{k/2} / \Gamma(1 + k/2)$ for every $k \in \mathbb{N}$ and
$t \in (0, T]$. -/
theorem volterra_iter_subexp_bound {T C₀ M : ℝ} (hC₀ : 0 ≤ C₀) {f : ℝ → ℝ}
    (hf_le : ∀ t ∈ Ioc 0 T, f t ≤ M)
    (hf_int : ∀ t ∈ Ioc 0 T, IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * f s) (Ioc 0 t))
    (hvol : ∀ t ∈ Ioc 0 T, f t ≤ C₀ * ∫ s in Ioc 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * f s) :
    ∀ (k : ℕ), ∀ t ∈ Ioc 0 T,
      f t ≤ M * (C₀ * Real.sqrt Real.pi) ^ k * t ^ ((k : ℝ) / 2) /
        Real.Gamma (1 + (k : ℝ) / 2) := by
  intro k
  induction k with
  | zero =>
    intro t ht
    simpa [Real.Gamma_one] using hf_le t ht
  | succ k ih =>
    intro t ht
    have hγ : -1 < (k : ℝ) / 2 := by linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]
    have hGne : Real.Gamma (1 + (k : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (k : ℝ) / 2)).ne'
    set A : ℝ := M * (C₀ * Real.sqrt Real.pi) ^ k / Real.Gamma (1 + (k : ℝ) / 2)
    have hmono : ∫ s in Ioc 0 t, (t - s) ^ (-(1 / 2 : ℝ)) * f s ≤
        ∫ s in Ioc 0 t, A * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2)) := by
      refine setIntegral_mono_on (hf_int t ht) ((integrableOn_rpow_half_sub ht.1 hγ).const_mul A)
        measurableSet_Ioc fun s hs ↦ ?_
      have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hfs : f s ≤ A * s ^ ((k : ℝ) / 2) := by
        simpa [A, mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using ih s hsT
      have hts_nn : 0 ≤ (t - s) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
      nlinarith
    rw [integral_const_mul, integral_Ioc_rpow_half_sub ht.1 hγ, Real.Gamma_one_half_eq] at hmono
    have hcalc : C₀ * (A * (t ^ ((k : ℝ) / 2 + 1 / 2) *
          (Real.sqrt Real.pi * Real.Gamma ((k : ℝ) / 2 + 1) /
            Real.Gamma ((k : ℝ) / 2 + 3 / 2)))) =
        M * (C₀ * Real.sqrt Real.pi) ^ (k + 1) * t ^ (((k + 1 : ℕ) : ℝ) / 2) /
          Real.Gamma (1 + ((k + 1 : ℕ) : ℝ) / 2) := by
      rw [show (k : ℝ) / 2 + 1 = 1 + (k : ℝ) / 2 by ring,
        show (k : ℝ) / 2 + 3 / 2 = 1 + ((k + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
        show (k : ℝ) / 2 + 1 / 2 = ((k + 1 : ℕ) : ℝ) / 2 by push_cast; ring]
      simp only [A, pow_succ]; field_simp [hGne]
    exact (hvol t ht).trans ((mul_le_mul_of_nonneg_left hmono hC₀).trans_eq hcalc)

private lemma sqrt_div_sub_mul_eq {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hst : s ≤ t) :
    Real.sqrt (t / ((t - s) * s)) =
      Real.sqrt t * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp [sub_self]
  · have hts : 0 < t - s := sub_pos.mpr hlt
    rw [Real.sqrt_div ht.le, Real.sqrt_mul hts.le, Real.rpow_neg hts.le, Real.rpow_neg hs.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv]

/-- Volterra iteration bound for narrow-wedge second moments with kernel
$\sqrt{t / ((t - s) s)}$:
$g(t) \le M \sqrt{\pi} (C_0 \sqrt{\pi})^k t^{k/2} / \Gamma((k + 1)/2)$ for all $k \ge 1$ and
$t \in (0, T]$. -/
theorem volterra_iter_narrowWedge_bound {T C₀ M : ℝ} (hC₀ : 0 ≤ C₀) {g : ℝ → ℝ}
    (hg_le : ∀ t ∈ Ioc 0 T, g t ≤ M)
    (hg_int : ∀ t ∈ Ioc 0 T, IntegrableOn (fun s ↦ Real.sqrt (t / ((t - s) * s)) * g s)
      (Ioc 0 t))
    (hvol : ∀ t ∈ Ioc 0 T, g t ≤ C₀ * ∫ s in Ioc 0 t, Real.sqrt (t / ((t - s) * s)) * g s) :
    ∀ (k : ℕ), 1 ≤ k → ∀ t ∈ Ioc 0 T,
      g t ≤ M * Real.sqrt Real.pi * (C₀ * Real.sqrt Real.pi) ^ k * t ^ ((k : ℝ) / 2) /
        Real.Gamma (((k : ℝ) + 1) / 2) := by
  have hall : ∀ (k : ℕ), ∀ t ∈ Ioc 0 T,
      g t ≤ M * Real.sqrt Real.pi * (C₀ * Real.sqrt Real.pi) ^ k * t ^ ((k : ℝ) / 2) /
        Real.Gamma (((k : ℝ) + 1) / 2) := by
    intro k; induction k with
    | zero =>
      intro t ht
      rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
      simpa [(Real.sqrt_pos.mpr Real.pi_pos).ne'] using hg_le t ht
    | succ k ih =>
      intro t ht
      have hβ : -(1 / 2 : ℝ) < (k : ℝ) / 2 := by linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]
      have hGne : Real.Gamma (((k : ℝ) + 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity : 0 < ((k : ℝ) + 1) / 2)).ne'
      set A : ℝ := M * Real.sqrt Real.pi * (C₀ * Real.sqrt Real.pi) ^ k /
        Real.Gamma (((k : ℝ) + 1) / 2)
      have hmono : ∫ s in Ioc 0 t, Real.sqrt (t / ((t - s) * s)) * g s ≤
          ∫ s in Ioc 0 t, (A * Real.sqrt t) *
            ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2 - 1 / 2)) := by
        refine setIntegral_mono_on (hg_int t ht)
          ((integrableOn_beta_volterra ht.1 hβ).const_mul _) measurableSet_Ioc fun s hs ↦ ?_
        have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hgs : g s ≤ A * s ^ ((k : ℝ) / 2) := by
          simpa [A, mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using ih s hsT
        rw [sqrt_div_sub_mul_eq ht.1 hs.1 hs.2]
        have hpow : s ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2) = s ^ ((k : ℝ) / 2 - 1 / 2) := by
          rw [← Real.rpow_add hs.1, add_comm, ← sub_eq_add_neg]
        have hnn : 0 ≤ Real.sqrt t * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) :=
          mul_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (Real.rpow_nonneg hs.1.le _))
        calc Real.sqrt t * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) * g s
            ≤ Real.sqrt t * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) *
                (A * s ^ ((k : ℝ) / 2)) := mul_le_mul_of_nonneg_left hgs hnn
          _ = (A * Real.sqrt t) * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2 - 1 / 2)) := by
              rw [← hpow]; ring
      rw [integral_const_mul, mul_assoc A (Real.sqrt t),
        beta_volterra_integral ht.1 hβ, Real.Gamma_one_half_eq] at hmono
      have hcalc : C₀ * (A * (t ^ ((k : ℝ) / 2 + 1 / 2) *
            (Real.sqrt Real.pi * Real.Gamma ((k : ℝ) / 2 + 1 / 2) /
              Real.Gamma ((k : ℝ) / 2 + 1)))) =
          M * Real.sqrt Real.pi * (C₀ * Real.sqrt Real.pi) ^ (k + 1) *
            t ^ (((k + 1 : ℕ) : ℝ) / 2) / Real.Gamma ((((k + 1 : ℕ) : ℝ) + 1) / 2) := by
        rw [show (k : ℝ) / 2 + 1 / 2 = ((k : ℝ) + 1) / 2 by ring,
          show (k : ℝ) / 2 + 1 = (((k + 1 : ℕ) : ℝ) + 1) / 2 by push_cast; ring]
        nth_rw 1 [show ((k : ℝ) + 1) / 2 = ((k + 1 : ℕ) : ℝ) / 2 by push_cast; ring]
        simp only [A, pow_succ]; field_simp [hGne]
      exact (hvol t ht).trans ((mul_le_mul_of_nonneg_left hmono hC₀).trans_eq hcalc)
  intro k _ t ht
  exact hall k t ht

private lemma summable_of_step_two_le {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k) (K : ℕ)
    (hstep : ∀ k, K ≤ k → g (k + 2) ≤ (1 / 2 : ℝ) * g k) : Summable g := by
  have hshift : ∀ {a : ℕ}, K ≤ a → ∀ m : ℕ, g (a + 2 * m) ≤ (1 / 2 : ℝ) ^ m * g a := by
    intro a ha m; induction m with
    | zero => simp
    | succ m ih =>
      have hk := hstep (a + 2 * m) (by omega)
      rw [show a + 2 * m + 2 = a + 2 * (m + 1) by omega] at hk
      calc g (a + 2 * (m + 1)) ≤ (1 / 2 : ℝ) * g (a + 2 * m) := hk
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m * g a) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (m + 1) * g a := by rw [pow_succ]; ring
  have hgeom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable (fun k : ℕ ↦ g (k + K)) := by
    refine summable_of_sum_range_le (fun k ↦ hg_nn (k + K))
      (c := (∑' m : ℕ, (1 / 2 : ℝ) ^ m * g K) + ∑' m : ℕ, (1 / 2 : ℝ) ^ m * g (K + 1)) fun N ↦ ?_
    have h2N : ∑ k ∈ Finset.range (2 * N), g (k + K) =
        ∑ m ∈ Finset.range N, g (K + 2 * m) + ∑ m ∈ Finset.range N, g (K + 1 + 2 * m) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, Finset.sum_range_succ]
        rw [show 2 * N + K = K + 2 * N by omega,
          show 2 * N + 1 + K = K + 1 + 2 * N by omega]
        ring
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ ↦ hg_nn _).trans (h2N.le.trans (add_le_add ?_ ?_))
    · exact (Finset.sum_le_sum fun m _ ↦ hshift le_rfl m).trans
        ((hgeom.mul_right (g K)).sum_le_tsum (Finset.range N) fun m _ ↦
          mul_nonneg (by positivity) (hg_nn K))
    · exact (Finset.sum_le_sum fun m _ ↦ hshift (Nat.le_succ K) m).trans
        ((hgeom.mul_right (g (K + 1))).sum_le_tsum (Finset.range N) fun m _ ↦
          mul_nonneg (by positivity) (hg_nn (K + 1)))
  exact (summable_nat_add_iff K).mp hsum

private lemma summable_pow_div_gamma_shift {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    Summable (fun k : ℕ ↦ A ^ k / Real.Gamma (c + (k : ℝ) / 2)) := by
  refine summable_of_step_two_le
    (fun k ↦ div_nonneg (pow_nonneg hA k) (Real.Gamma_pos_of_pos (by positivity)).le)
    (Nat.ceil (4 * A ^ 2)) fun k hk ↦ ?_
  have hk_real : 4 * A ^ 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hc_pos : 0 < c + (k : ℝ) / 2 := by positivity
  have hG_pos : 0 < Real.Gamma (c + (k : ℝ) / 2) := Real.Gamma_pos_of_pos hc_pos
  have hrec : Real.Gamma (c + ((k + 2 : ℕ) : ℝ) / 2) =
      (c + (k : ℝ) / 2) * Real.Gamma (c + (k : ℝ) / 2) := by
    rw [show c + ((k + 2 : ℕ) : ℝ) / 2 = (c + (k : ℝ) / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one hc_pos.ne']
  rw [hrec, show A ^ (k + 2) = A ^ 2 * A ^ k by ring, ← div_mul_div_comm]
  have hdiv : A ^ 2 / (c + (k : ℝ) / 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hc_pos (by norm_num)]; linarith
  exact mul_le_mul_of_nonneg_right hdiv (div_nonneg (pow_nonneg hA k) hG_pos.le)

private lemma summable_pow_div_sqrt_gamma_shift {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) :
    Summable (fun k : ℕ ↦ A ^ k / Real.sqrt (Real.Gamma (c + (k : ℝ) / 2))) := by
  refine summable_of_step_two_le
    (fun k ↦ div_nonneg (pow_nonneg hA k) (Real.sqrt_nonneg _))
    (Nat.ceil (8 * A ^ 4)) fun k hk ↦ ?_
  have hk_real : 8 * A ^ 4 ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hc_pos : 0 < c + (k : ℝ) / 2 := by positivity
  have hrec : Real.Gamma (c + ((k + 2 : ℕ) : ℝ) / 2) =
      (c + (k : ℝ) / 2) * Real.Gamma (c + (k : ℝ) / 2) := by
    rw [show c + ((k + 2 : ℕ) : ℝ) / 2 = (c + (k : ℝ) / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one hc_pos.ne']
  rw [hrec, Real.sqrt_mul hc_pos.le, show A ^ (k + 2) = A ^ 2 * A ^ k by ring]
  have hdiv : A ^ 2 / Real.sqrt (c + (k : ℝ) / 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hc_pos) (by norm_num)]
    have hsq : (2 * A ^ 2) ^ 2 ≤ Real.sqrt (c + (k : ℝ) / 2) ^ 2 := by
      rw [Real.sq_sqrt hc_pos.le]; nlinarith [sq_nonneg A]
    nlinarith [Real.sqrt_nonneg (c + (k : ℝ) / 2), pow_nonneg hA 2]
  calc A ^ 2 * A ^ k / (Real.sqrt (c + (k : ℝ) / 2) * Real.sqrt (Real.Gamma (c + (k : ℝ) / 2)))
      = (A ^ 2 / Real.sqrt (c + (k : ℝ) / 2)) *
          (A ^ k / Real.sqrt (Real.Gamma (c + (k : ℝ) / 2))) := by ring
    _ ≤ (1 / 2 : ℝ) * (A ^ k / Real.sqrt (Real.Gamma (c + (k : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_right hdiv (div_nonneg (pow_nonneg hA k) (Real.sqrt_nonneg _))

/-- Summability of $\sum_{k=0}^\infty A^k / \Gamma((k + 1) / 2)$ for every $A \ge 0$. -/
theorem summable_pow_div_gamma_half (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun k : ℕ ↦ A ^ k / Real.Gamma (((k : ℝ) + 1) / 2)) := by
  simpa [add_comm, add_div] using summable_pow_div_gamma_shift (c := 1 / 2) (by norm_num) hA

/-- Summability of $\sum_{k=0}^\infty A^k / \sqrt{\Gamma((k + 1) / 2)}$ for every $A \ge 0$. -/
theorem summable_pow_div_sqrt_gamma_half (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun k : ℕ ↦ A ^ k / Real.sqrt (Real.Gamma (((k : ℝ) + 1) / 2))) := by
  simpa [add_comm, add_div] using summable_pow_div_sqrt_gamma_shift (c := 1 / 2) (by norm_num) hA

/-- Summability of $\sum_{k=0}^\infty A^k / \Gamma(1 + k / 2)$ for every $A \ge 0$. -/
theorem summable_pow_div_gamma_one_add_half (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun k : ℕ ↦ A ^ k / Real.Gamma (1 + (k : ℝ) / 2)) :=
  summable_pow_div_gamma_shift zero_lt_one hA

/-- Summability of $\sum_{k=0}^\infty A^k / \sqrt{\Gamma(1 + k / 2)}$ for every $A \ge 0$. -/
theorem summable_pow_div_sqrt_gamma_one_add_half (A : ℝ) (hA : 0 ≤ A) :
    Summable (fun k : ℕ ↦ A ^ k / Real.sqrt (Real.Gamma (1 + (k : ℝ) / 2))) :=
  summable_pow_div_sqrt_gamma_shift zero_lt_one hA

/-- Super-exponential decay $A^k / \Gamma((k + 1) / 2) \to 0$ as $k \to \infty$ for $A \ge 0$. -/
theorem tendsto_pow_div_gamma_half_zero (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun k : ℕ ↦ A ^ k / Real.Gamma (((k : ℝ) + 1) / 2)) atTop (𝓝 0) :=
  (summable_pow_div_gamma_half A hA).tendsto_atTop_zero

/-- Super-exponential decay $A^k / \Gamma(1 + k / 2) \to 0$ as $k \to \infty$ for $A \ge 0$. -/
theorem tendsto_pow_div_gamma_one_add_half_zero (A : ℝ) (hA : 0 ≤ A) :
    Tendsto (fun k : ℕ ↦ A ^ k / Real.Gamma (1 + (k : ℝ) / 2)) atTop (𝓝 0) :=
  (summable_pow_div_gamma_one_add_half A hA).tendsto_atTop_zero

end NarrowWedgeAndVolterraIteration

/-! ### Joint Continuity of Caloric Flow for Sub-Exponential Data -/

section CaloricFlowContinuity

/-- Caloric flow $(t, x) \mapsto (P_t^\alpha z_0)(x)$ for $t > 0$, extended by $z_0(x)$ for
$t \le 0$. -/
noncomputable def caloricFlow (α : ℝ) (z₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if t ≤ 0 then z₀ x else lineHeatPropagator α t z₀ x

/-- Definitional formula for `caloricFlow`. -/
lemma caloricFlow_def (α : ℝ) (z₀ : ℝ → ℝ) (t x : ℝ) :
    caloricFlow α z₀ t x = if t ≤ 0 then z₀ x else lineHeatPropagator α t z₀ x := rfl

/-- Evaluation of `caloricFlow` for nonpositive time $t \le 0$. -/
@[simp, grind =] lemma caloricFlow_of_nonpos {t : ℝ} (ht : t ≤ 0) (α : ℝ) (z₀ : ℝ → ℝ)
    (x : ℝ) : caloricFlow α z₀ t x = z₀ x := by simp [caloricFlow, ht]

/-- Evaluation of `caloricFlow` for positive time $t > 0$. -/
@[simp, grind =] lemma caloricFlow_of_pos {t : ℝ} (ht : 0 < t) (α : ℝ) (z₀ : ℝ → ℝ) (x : ℝ) :
    caloricFlow α z₀ t x = lineHeatPropagator α t z₀ x := by simp [caloricFlow, not_le.mpr ht]

/-- Initial-time evaluation of `caloricFlow` at $t = 0$. -/
lemma caloricFlow_zero (α : ℝ) (z₀ : ℝ → ℝ) (x : ℝ) : caloricFlow α z₀ 0 x = z₀ x :=
  caloricFlow_of_nonpos le_rfl α z₀ x

/-- Pointwise sub-exponential envelope for `caloricFlow` on $[0, \infty) \times \mathbb{R}$. -/
theorem abs_caloricFlow_le {α : ℝ} (hα : 0 < α) {z₀ : ℝ → ℝ} {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hz₀ : ∀ y, |z₀ y| ≤ C * Real.exp (κ * |y|)) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |caloricFlow α z₀ t x| ≤ 2 * C * Real.exp (κ * |x| + α * κ ^ 2 * t / 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [caloricFlow_zero]
    have hexp : C * Real.exp (κ * |x|) ≤ 2 * C * Real.exp (κ * |x| + α * κ ^ 2 * 0 / 2) := by
      have hpos : 0 ≤ C * Real.exp (κ * |x|) := mul_nonneg hC (Real.exp_pos _).le
      simpa [mul_assoc] using le_mul_of_one_le_left hpos (by norm_num : (1 : ℝ) ≤ 2)
    exact (hz₀ x).trans hexp
  · rw [caloricFlow_of_pos ht_pos, lineHeatPropagator_def]
    have hnorm : |∫ y : ℝ, lineHeatKernel α t (x - y) * z₀ y| ≤
        C * ∫ y : ℝ, lineHeatKernel α t (x - y) * Real.exp (κ * |y|) := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _)
        ((integrable_lineHeatKernel_mul_exp_abs hα ht_pos κ x).const_mul C)
        (ae_of_all _ fun y ↦ ?_))
      dsimp only
      rw [abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hz₀ y) (lineHeatKernel_nonneg _ _ _)
    exact (hnorm.trans (mul_le_mul_of_nonneg_left
      (integral_lineHeatKernel_mul_exp_abs_le hα ht_pos hκ x) hC)).trans_eq (by ring)

private lemma lineHeatPropagator_eq_tauCeti_convolution {α v : ℝ} (hα : 0 < α) (hv : 0 < v)
    (f : ℝ → ℝ) (x : ℝ) :
    lineHeatPropagator α v f x = (TauCeti.heatKernel (α * v / 2) ⋆ f) x := by
  rw [lineHeatPropagator_def, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel (α * v / 2) y * f (x - y)) volume x]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [sub_sub_cancel, lineHeatKernel_eq_tauCeti_heatKernel hα hv (x - y)])

private lemma integrable_lineHeatKernel_mul_indicator {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {z₀ : C(ℝ, ℝ)} {C κ : ℝ} (hC : 0 ≤ C)
    (hz₀ : ∀ y, |z₀ y| ≤ C * Real.exp (κ * |y|)) {S : Set ℝ} (hS : MeasurableSet S) (x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α t (x - y) * S.indicator z₀ y) := by
  refine ((integrable_lineHeatKernel_mul_exp_abs hα ht κ x).const_mul C).mono'
    ((continuous_lineHeatKernel_sub hα ht x).aestronglyMeasurable.mul
      (z₀.continuous.aestronglyMeasurable.indicator hS)) (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _), Real.norm_eq_abs,
    mul_comm C, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (lineHeatKernel_nonneg _ _ _)
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]; exact (hz₀ y).trans_eq (mul_comm _ _)
  · rw [indicator_of_notMem hy, abs_zero]; exact mul_nonneg (Real.exp_pos _).le hC

private lemma continuousAt_lineHeatPropagator_of_pos {α : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)}
    {C κ : ℝ} (hz₀ : ∀ y, |z₀ y| ≤ C * Real.exp (κ * |y|))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (x₀ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ ↦ lineHeatPropagator α p.1 z₀ p.2) (t₀, x₀) := by
  let r : ℝ := min (t₀ / 2) 1
  have hr : 0 < r := lt_min (half_pos ht₀) zero_lt_one
  let M₀ : ℝ := |x₀| + 1
  let B : ℝ := (2 * Real.pi * α * (t₀ / 2)) ^ (-(1 / 2 : ℝ)) *
    Real.exp (M₀ ^ 2 / (α * t₀)) * (2 * Real.pi * α * (4 * t₀)) ^ (1 / 2 : ℝ) * C
  have hp1_of : ∀ {p : ℝ × ℝ}, p ∈ Metric.ball (t₀, x₀) r →
      t₀ / 2 < p.1 ∧ p.1 < 2 * t₀ ∧ |p.2| ≤ M₀ := fun {p} hp ↦ by
    have hd := Metric.mem_ball.mp hp
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
    have h1 := abs_lt.mp (hd.1.trans_le (min_le_left _ _))
    have h2 := abs_sub_le p.2 x₀ 0
    simp only [sub_zero] at h2
    exact ⟨by linarith [h1.1], by linarith [h1.2], by
      dsimp [M₀]; linarith [hd.2.trans_le (min_le_right _ _)]⟩
  refine continuousAt_of_dominated
    (bound := fun y : ℝ ↦ B * (lineHeatKernel α (4 * t₀) (0 - y) * Real.exp (κ * |y|)))
    (eventually_of_mem (Metric.ball_mem_nhds (t₀, x₀) hr) fun p hp ↦
      ((continuous_lineHeatKernel_sub hα ((half_pos ht₀).trans (hp1_of hp).1) p.2).mul
        z₀.continuous).aestronglyMeasurable)
    (eventually_of_mem (Metric.ball_mem_nhds (t₀, x₀) hr) fun p hp ↦ ae_of_all _ fun y ↦ ?_)
    ((integrable_lineHeatKernel_mul_exp_abs hα (by positivity) κ 0).const_mul B)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  · obtain ⟨hp1_lo, hp1_hi, hx_le⟩ := hp1_of hp
    have hp1_pos : 0 < p.1 := (half_pos ht₀).trans hp1_lo
    have hK_pre : (2 * Real.pi * α * p.1) ^ (-(1 / 2 : ℝ)) ≤
        (2 * Real.pi * α * (t₀ / 2)) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_left hp1_lo.le (by positivity)) (by norm_num)
    have hsq_ineq : y ^ 2 / 2 - M₀ ^ 2 ≤ (p.2 - y) ^ 2 := by
      have : p.2 ^ 2 ≤ M₀ ^ 2 := sq_abs p.2 ▸ pow_le_pow_left₀ (abs_nonneg _) hx_le 2
      nlinarith [sq_nonneg (2 * p.2 - y)]
    have hexp_ineq : -(p.2 - y) ^ 2 / (2 * α * p.1) ≤
        M₀ ^ 2 / (α * t₀) + -(0 - y) ^ 2 / (2 * α * (4 * t₀)) := by
      have h1 : -(p.2 - y) ^ 2 / (2 * α * p.1) ≤
          (M₀ ^ 2 - y ^ 2 / 2) / (2 * α * p.1) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 : M₀ ^ 2 / (2 * α * p.1) ≤ M₀ ^ 2 / (α * t₀) :=
        div_le_div_of_nonneg_left (sq_nonneg M₀) (by positivity) (by nlinarith)
      have h3 : y ^ 2 / (8 * α * t₀) ≤ y ^ 2 / (4 * α * p.1) :=
        div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by nlinarith)
      linarith [show (M₀ ^ 2 - y ^ 2 / 2) / (2 * α * p.1) =
        M₀ ^ 2 / (2 * α * p.1) - y ^ 2 / (4 * α * p.1) by ring,
        show -(0 - y) ^ 2 / (2 * α * (4 * t₀)) = -(y ^ 2 / (8 * α * t₀)) by ring]
    have hK_4t : Real.exp (-(0 - y) ^ 2 / (2 * α * (4 * t₀))) =
        (2 * Real.pi * α * (4 * t₀)) ^ (1 / 2 : ℝ) * lineHeatKernel α (4 * t₀) (0 - y) := by
      rw [lineHeatKernel_of_pos hα (by positivity),
        ← mul_assoc ((2 * Real.pi * α * (4 * t₀)) ^ (1 / 2 : ℝ)),
        ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [norm_mul, Real.norm_of_nonneg (lineHeatKernel_nonneg _ _ _), Real.norm_eq_abs,
      lineHeatKernel_of_pos hα hp1_pos]
    calc (2 * Real.pi * α * p.1) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((p.2 - y) ^ 2) / (2 * α * p.1)) * |z₀ y|
        ≤ (2 * Real.pi * α * (t₀ / 2)) ^ (-(1 / 2 : ℝ)) *
            Real.exp (M₀ ^ 2 / (α * t₀) + -(0 - y) ^ 2 / (2 * α * (4 * t₀))) *
            (C * Real.exp (κ * |y|)) :=
          mul_le_mul (mul_le_mul hK_pre (Real.exp_le_exp.mpr hexp_ineq)
            (Real.exp_pos _).le (by positivity)) (hz₀ y) (abs_nonneg _) (by positivity)
      _ = B * (lineHeatKernel α (4 * t₀) (0 - y) * Real.exp (κ * |y|)) := by
          rw [Real.exp_add, hK_4t]; dsimp only [B]; ring
  · have hev : (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 (p.2 - y) * z₀ y) =ᶠ[𝓝 (t₀, x₀)]
        fun p ↦ ((2 * Real.pi * α * p.1) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-((p.2 - y) ^ 2) / (2 * α * p.1))) * z₀ y :=
      eventually_of_mem (Metric.ball_mem_nhds (t₀, x₀) hr) fun p hp ↦ by
        dsimp only; rw [lineHeatKernel_of_pos hα ((half_pos ht₀).trans (hp1_of hp).1)]
    refine ContinuousAt.congr ?_ hev.symm
    exact ((ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by positivity))).mul
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).rexp).mul
      continuousAt_const

private lemma tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun _ ht ↦ mul_pos hc ht⟩
  have h : Tendsto (fun t : ℝ ↦ c * t) (𝓝 0) (𝓝 (c * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

private lemma tendsto_lineHeatPropagator_zero {α : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)}
    {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hz₀ : ∀ y, |z₀ y| ≤ C * Real.exp (κ * |y|))
    (x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦ lineHeatPropagator α p.1 z₀ p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (z₀ x₀)) := by
  let K : Set ℝ := Icc (x₀ - 1) (x₀ + 1)
  let g₁ : ℝ → ℝ := K.indicator z₀
  let g₂ : ℝ → ℝ := Kᶜ.indicator z₀
  have hsplit : ∀ {t : ℝ}, 0 < t → ∀ x : ℝ,
      lineHeatPropagator α t z₀ x =
        lineHeatPropagator α t g₁ x + lineHeatPropagator α t g₂ x := fun ht x ↦ by
    rw [lineHeatPropagator_def, lineHeatPropagator_def, lineHeatPropagator_def,
      ← integral_add (integrable_lineHeatKernel_mul_indicator hα ht hC hz₀ measurableSet_Icc x)
        (integrable_lineHeatKernel_mul_indicator hα ht hC hz₀ measurableSet_Icc.compl x)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← mul_add]
    by_cases hy : y ∈ Icc (x₀ - 1) (x₀ + 1)
    · rw [indicator_of_mem hy, indicator_of_notMem (notMem_compl_iff.mpr hy), add_zero]
    · rw [indicator_of_notMem hy, indicator_of_mem (mem_compl hy), zero_add]
  have hg₁_lim :
      Tendsto (fun p : ℝ × ℝ ↦ lineHeatPropagator α p.1 g₁ p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 (z₀ x₀)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (z₀.continuous.continuousOn : ContinuousOn z₀ K)
    have hg₁_bound : ∀ y : ℝ, ‖g₁ y‖ ≤ max M 0 := fun y ↦ by
      by_cases hy : y ∈ K
      · simp only [g₁, indicator_of_mem hy]; exact (hM y hy).trans (le_max_left M 0)
      · simp only [g₁, indicator_of_notMem hy, norm_zero]; exact le_max_right M 0
    have hg₁_cont : ContinuousAt g₁ x₀ := z₀.continuous.continuousAt.congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds (sub_one_lt x₀) (lt_add_one x₀)) fun y hy ↦
        indicator_of_mem (⟨hy.1.le, hy.2.le⟩ : y ∈ K) z₀)
    have hmap : Tendsto (fun p : ℝ × ℝ ↦ (α * p.1 / 2, p.2))
        (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝[>] 0 ×ˢ 𝓝 x₀) :=
      Tendsto.prodMk (((tendsto_const_mul_nhdsGT_zero (half_pos hα)).congr
        (show ∀ t, (α / 2) * t = α * t / 2 from fun t ↦ by ring)).comp tendsto_fst) tendsto_snd
    have hconv := (TauCeti.tendsto_heatKernel_convolution
      (z₀.continuous.aestronglyMeasurable.indicator measurableSet_Icc)
      (ae_of_all _ hg₁_bound) hg₁_cont).comp hmap
    have hx₀K : x₀ ∈ Icc (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
    rw [indicator_of_mem hx₀K (⇑z₀)] at hconv
    refine hconv.congr' ?_
    filter_upwards [tendsto_fst (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)]
      with p hp
    exact (lineHeatPropagator_eq_tauCeti_convolution hα hp g₁ p.2).symm
  have hg₂_lim :
      Tendsto (fun p : ℝ × ℝ ↦ lineHeatPropagator α p.1 g₂ p.2) (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 0) := by
    let B : ℝ := 2 * Real.sqrt 2 * C * Real.exp (κ * (|x₀| + 1 / 2) + α * κ ^ 2)
    have htail_exp : Tendsto (fun p : ℝ × ℝ ↦ B * Real.exp (-1 / (16 * α * p.1)))
        (𝓝[>] 0 ×ˢ 𝓝 x₀) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ (16 * α * t)⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.comp (tendsto_const_mul_nhdsGT_zero (by positivity))
      have h2 : Tendsto (fun t : ℝ ↦ -1 / (16 * α * t)) (𝓝[>] 0) atBot :=
        (tendsto_neg_atTop_atBot.comp h1).congr (fun t ↦ by simp [neg_div, one_div])
      have h3 : Tendsto (fun t : ℝ ↦ B * Real.exp (-1 / (16 * α * t))) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (Real.tendsto_exp_atBot.comp h2).const_mul B
      exact h3.comp tendsto_fst
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds htail_exp (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [tendsto_fst (eventually_mem_nhdsWithin.and
        (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))),
      tendsto_snd (Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 2))]
      with p ⟨ht_pos, ht_le⟩ hx_dist
    rw [mem_Ioi] at ht_pos
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at hx_dist
    have hx_le : |p.2| ≤ |x₀| + 1 / 2 := by
      have := abs_sub_le p.2 x₀ 0; simp only [sub_zero] at this; linarith
    rw [Real.norm_eq_abs, lineHeatPropagator_def]
    have hdom : |∫ y : ℝ, lineHeatKernel α p.1 (p.2 - y) * g₂ y| ≤
        ∫ y : ℝ, Real.sqrt 2 * Real.exp (-1 / (16 * α * p.1)) * C *
          (lineHeatKernel α (2 * p.1) (p.2 - y) * Real.exp (κ * |y|)) := by
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _)
        ((integrable_lineHeatKernel_mul_exp_abs hα (by positivity) κ p.2).const_mul _)
        (ae_of_all _ fun y ↦ ?_))
      dsimp only
      rw [abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
      by_cases hy : y ∈ K
      · simp only [g₂, indicator_of_notMem (notMem_compl_iff.mpr hy), abs_zero, mul_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (lineHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
      · have hy_far : 1 < |y - x₀| := by
          simp only [K, mem_Icc, not_and_or, not_le] at hy
          rcases hy with hy | hy
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hxy : 1 / 2 < |p.2 - y| := by
          have := abs_sub_le y p.2 x₀; rw [abs_sub_comm y p.2] at this; linarith
        have hsq : 1 / 4 ≤ (p.2 - y) ^ 2 := by rw [← sq_abs (p.2 - y)]; nlinarith
        have hK_split : lineHeatKernel α p.1 (p.2 - y) =
            Real.sqrt 2 * lineHeatKernel α (2 * p.1) (p.2 - y) *
              Real.exp (-((p.2 - y) ^ 2) / (4 * α * p.1)) := by
          rw [lineHeatKernel_of_pos hα ht_pos, lineHeatKernel_of_pos hα (by positivity)]
          have hpre : (2 * Real.pi * α * p.1) ^ (-(1 / 2 : ℝ)) =
              Real.sqrt 2 * (2 * Real.pi * α * (2 * p.1)) ^ (-(1 / 2 : ℝ)) := by
            rw [show 2 * Real.pi * α * (2 * p.1) = 2 * (2 * Real.pi * α * p.1) by ring,
              Real.mul_rpow zero_le_two (by positivity), Real.sqrt_eq_rpow, ← mul_assoc,
              ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
          have hexp : Real.exp (-((p.2 - y) ^ 2) / (2 * α * p.1)) =
              Real.exp (-((p.2 - y) ^ 2) / (2 * α * (2 * p.1))) *
                Real.exp (-((p.2 - y) ^ 2) / (4 * α * p.1)) := by
            rw [← Real.exp_add]; congr 1; field_simp; ring
          rw [hpre, hexp]; ring
        have hexp_tail : Real.exp (-((p.2 - y) ^ 2) / (4 * α * p.1)) ≤
            Real.exp (-1 / (16 * α * p.1)) := by
          rw [show -1 / (16 * α * p.1) = -(1 / 4) / (4 * α * p.1) by ring]
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
        have hg₂_le : |g₂ y| ≤ C * Real.exp (κ * |y|) := by
          simpa [g₂, indicator_of_mem (mem_compl hy)] using hz₀ y
        rw [hK_split]
        have hK2_nn : 0 ≤ Real.sqrt 2 * lineHeatKernel α (2 * p.1) (p.2 - y) :=
          mul_nonneg (Real.sqrt_nonneg _) (lineHeatKernel_nonneg _ _ _)
        refine (mul_le_mul (mul_le_mul_of_nonneg_left hexp_tail hK2_nn) hg₂_le
          (abs_nonneg _) (mul_nonneg hK2_nn (Real.exp_pos _).le)).trans_eq (by ring)
    rw [MeasureTheory.integral_const_mul] at hdom
    have h_int := integral_lineHeatKernel_mul_exp_abs_le hα (by positivity : 0 < 2 * p.1) hκ p.2
    have hexp_bound : Real.exp (κ * |p.2| + α * κ ^ 2 * (2 * p.1) / 2) ≤
        Real.exp (κ * (|x₀| + 1 / 2) + α * κ ^ 2) := by
      rw [show α * κ ^ 2 * (2 * p.1) / 2 = (α * κ ^ 2) * p.1 by ring]
      exact Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left hx_le hκ)
        (mul_le_of_le_one_right (mul_nonneg hα.le (sq_nonneg κ)) ht_le))
    have hmul : 2 * Real.exp (κ * |p.2| + α * κ ^ 2 * (2 * p.1) / 2) ≤
        2 * Real.exp (κ * (|x₀| + 1 / 2) + α * κ ^ 2) :=
      mul_le_mul_of_nonneg_left hexp_bound zero_le_two
    refine (hdom.trans (mul_le_mul_of_nonneg_left (h_int.trans hmul) (by positivity))).trans_eq ?_
    dsimp only [B]; ring
  have hsum := hg₁_lim.add hg₂_lim
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [tendsto_fst (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)]
    with p hp
  exact (hsplit hp p.2).symm

/-- Joint space-time continuity of `caloricFlow` on $[0, \infty) \times \mathbb{R}$ for any
continuous sub-exponential initial datum $z_0 \in C(\mathbb{R})$. -/
theorem continuousOn_caloricFlow {α : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)}
    (hz₀ : HasSubexpGrowth z₀) :
    ContinuousOn (fun p : ℝ × ℝ ↦ caloricFlow α z₀ p.1 p.2) (Ici (0 : ℝ) ×ˢ univ) := by
  obtain ⟨C, hC, κ, hκ, hz₀_bound⟩ := (hasSubexpGrowth_iff z₀).mp hz₀
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  rcases eq_or_lt_of_le (ht₀ : 0 ≤ t₀) with rfl | ht₀_pos
  · rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ, ← insert_Ioi,
      nhdsWithin_insert, Filter.sup_prod]
    refine Filter.Tendsto.sup ?_ ?_
    · rw [caloricFlow_zero, Filter.pure_prod, Filter.tendsto_map'_iff]
      simpa only [Function.comp_def, caloricFlow_zero] using z₀.continuous.continuousAt.tendsto
    · rw [caloricFlow_zero]
      refine (tendsto_lineHeatPropagator_zero hα hC hκ hz₀_bound x₀).congr' ?_
      filter_upwards [tendsto_fst (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)]
        with p hp
      exact (caloricFlow_of_pos hp α z₀ p.2).symm
  · refine ((continuousAt_lineHeatPropagator_of_pos hα hz₀_bound ht₀_pos
      x₀).congr ?_).continuousWithinAt
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds ht₀_pos] with p hp
    exact (caloricFlow_of_pos hp α z₀ p.2).symm

/-- Continuous trajectory $t \mapsto (P_t^\alpha z_0)$ in $C([0, T], C(\mathbb{R}))$ for any
continuous sub-exponential initial datum $z_0 \in C(\mathbb{R})$. -/
noncomputable def caloricFlowPath {α T : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)}
    (hz₀ : HasSubexpGrowth z₀) : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
  ContinuousMap.curry ⟨fun p : Icc (0 : ℝ) T × ℝ ↦ caloricFlow α z₀ p.1.1 p.2,
    (continuousOn_caloricFlow hα hz₀).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2.1, mem_univ _⟩⟩

/-- Definitional formula for `caloricFlowPath`. -/
lemma caloricFlowPath_def {α T : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) :
    caloricFlowPath (T := T) hα hz₀ = ContinuousMap.curry
      ⟨fun p : Icc (0 : ℝ) T × ℝ ↦ caloricFlow α z₀ p.1.1 p.2,
        (continuousOn_caloricFlow hα hz₀).comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
          fun p ↦ ⟨p.1.2.1, mem_univ _⟩⟩ := rfl

/-- Pointwise evaluation of `caloricFlowPath`. -/
@[simp, grind =] lemma caloricFlowPath_apply {α T : ℝ} (hα : 0 < α) {z₀ : C(ℝ, ℝ)}
    (hz₀ : HasSubexpGrowth z₀) (t : Icc (0 : ℝ) T) (x : ℝ) :
    caloricFlowPath hα hz₀ t x = caloricFlow α z₀ t.1 x := rfl

end CaloricFlowContinuity

/-! ### Test-Function Duhamel Identity, Narrow-Wedge Trace Limit, & standard Lean axioms
Witness -/

section TestFunctionDuhamelAndTrace

/-- Test-function Duhamel identity on $\mathbb{R}$:
$(P_t^\alpha \varphi)(x) - \varphi(x) = \frac{\alpha}{2} \int_0^t (P_s^\alpha \varphi'')(x)\,
\mathrm{d}s$ for $\alpha > 0$, $t > 0$, and $\varphi \in C_c^\infty(\mathbb{R})$. -/
theorem lineHeatPropagator_sub_eq_integral_deriv_deriv {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (x : ℝ) :
    lineHeatPropagator α t φ x - φ x =
      (α / 2) * ∫ s in (0 : ℝ)..t, lineHeatPropagator α s (deriv (deriv φ)) x := by
  have hduhamel := TauCeti.heatKernel_convolution_sub_eq_integral (E := ℝ) (F := ℝ)
    (hφ.of_le (by simp)) hsupp (by positivity : 0 < α * t / 2) x
  have hΔ : Laplacian.laplacian φ = deriv (deriv φ) := by
    ext y
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
  rw [← lineHeatPropagator_eq_tauCeti_convolution hα ht φ x, hΔ] at hduhamel
  rw [hduhamel]
  have hcomp :
      ∫ u in (0 : ℝ)..(α * t / 2), (TauCeti.heatKernel u ⋆ deriv (deriv φ)) x =
      (α / 2) * ∫ s in (0 : ℝ)..t, (TauCeti.heatKernel ((α / 2) * s) ⋆ deriv (deriv φ)) x := by
    have h := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ (TauCeti.heatKernel u ⋆ deriv (deriv φ)) x)
      (a := 0) (b := t) (c := α / 2) (by positivity)
    rw [mul_zero, show α / 2 * t = α * t / 2 by ring, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [hcomp]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with s _ hs_mem
  rw [uIoc_of_le ht.le] at hs_mem
  rw [show (α / 2) * s = α * s / 2 by ring,
    ← lineHeatPropagator_eq_tauCeti_convolution hα hs_mem.1 (deriv (deriv φ)) x]

/-- Time-shifted test-function Duhamel identity on $[r, t]$:
$(P_{t - r}^\alpha \varphi)(y) - \frac{\alpha}{2} \int_r^t (P_{s - r}^\alpha \varphi'')(y)\,
\mathrm{d}s = \varphi(y)$ for $\alpha > 0$, $r < t$, and $\varphi \in C_c^\infty(\mathbb{R})$. -/
theorem lineHeatKernel_duhamel_shift {α r t : ℝ} (hα : 0 < α) (hrt : r < t) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) (y : ℝ) :
    lineHeatPropagator α (t - r) φ y -
      (α / 2) * ∫ s in r..t, lineHeatPropagator α (s - r) (deriv (deriv φ)) y = φ y := by
  have h := lineHeatPropagator_sub_eq_integral_deriv_deriv hα (sub_pos.mpr hrt) hφ hsupp y
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ lineHeatPropagator α u (deriv (deriv φ)) y) (a := r) (b := t) r
  rw [sub_self] at hshift; rw [hshift, ← h]; ring

/-- Narrow-wedge initial trace limit $\langle G_\alpha(t, \cdot), \varphi \rangle \to \varphi(0)$
as $t \downarrow 0^+$ for every $\alpha > 0$ and $\varphi \in C_c(\mathbb{R})$. -/
theorem tendsto_lineSpatialPairing_lineHeatKernel {α : ℝ} (hα : 0 < α) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun t : ℝ ↦ lineSpatialPairing (lineHeatKernel α t) φ) (𝓝[>] 0) (𝓝 (φ 0)) := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hsupp
  have hmap : Tendsto (fun t : ℝ ↦ (α * t / 2, (0 : ℝ))) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 (0 : ℝ)) :=
    Tendsto.prodMk ((tendsto_const_mul_nhdsGT_zero (half_pos hα)).congr
      (show ∀ t, (α / 2) * t = α * t / 2 from fun t ↦ by ring)) tendsto_const_nhds
  refine ((TauCeti.tendsto_heatKernel_convolution hφ.aestronglyMeasurable (ae_of_all _ hC)
    hφ.continuousAt).comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [Function.comp_apply]
  rw [← lineHeatPropagator_eq_tauCeti_convolution hα ht φ 0, lineHeatPropagator_def,
    lineSpatialPairing_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [zero_sub, lineHeatKernel_neg])

/-- Under standard Lean axioms, witness: `caloricFlow α Real.exp t x = Real.exp (x + α * t / 2)`
for $\alpha > 0$
and $t \ge 0$. -/
theorem caloricFlow_exp {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    caloricFlow α Real.exp t x = Real.exp (x + α * t / 2) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [caloricFlow_of_pos ht_pos, lineHeatPropagator_exp hα ht_pos x]

end TestFunctionDuhamelAndTrace

end ProbabilityTheory.SheCore
