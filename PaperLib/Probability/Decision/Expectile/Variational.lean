/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Decision.Expectile.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Variational $L^2$ Characterization of Univariate Expectiles

This module develops the asymmetric quadratic loss minimization theory of univariate expectiles
for square-integrable random variables `X : Ω → ℝ` (`MemLp X 2 P`) on a probability space
`(Ω, P)`:

1. Pointwise asymmetric quadratic loss `PaperLib.ProbabilityTheory.expectilePointwiseLoss` and its
   global continuous differentiability with derivative
   `2 * ((1 - α) * (y - x)⁻ - α * (y - x)⁺)`.
2. Integrated expectile loss `PaperLib.ProbabilityTheory.expectileLoss`, $L^2$ integrability of
   truncated squares, differentiation under the integral sign giving
   `HasDerivAt (expectileLoss P α X) (-2 * expectileScore P α X x) x`, and strict convexity on
   `Set.univ` for `α ∈ Set.Ioo 0 1`.
3. Variational equivalence showing that `IsMinOn (expectileLoss P α X) Set.univ x`,
   `IsExpectile P α X x`, and `x = expectile P α X` coincide, yielding existence and uniqueness of
   the global minimizer.
4. Continuous standard-Gaussian witness on `(ℝ, gaussianReal 0 1)` and boundary-level (`α = 0`)
   non-uniqueness sharpness witness on `Fin 2`.

## Main declarations

* `PaperLib.ProbabilityTheory.expectilePointwiseLoss`,
  `PaperLib.ProbabilityTheory.expectileLoss`: pointwise and integrated asymmetric quadratic loss
  functionals.
* `PaperLib.ProbabilityTheory.hasDerivAt_expectilePointwiseLoss`,
  `PaperLib.ProbabilityTheory.hasDerivAt_expectileLoss`: exact global derivatives of the pointwise
  and expected asymmetric quadratic loss.
* `PaperLib.ProbabilityTheory.strictConvexOn_expectileLoss`,
  `PaperLib.ProbabilityTheory.convexOn_expectileLoss`: strict convexity and convexity of
  `expectileLoss P α X` on `ℝ` for `α ∈ Set.Ioo 0 1`.
* `PaperLib.ProbabilityTheory.isMinOn_expectileLoss_iff_isExpectile`,
  `PaperLib.ProbabilityTheory.isMinOn_expectileLoss_iff_eq_expectile`,
  `PaperLib.ProbabilityTheory.isMinOn_expectileLoss_expectile`,
  `PaperLib.ProbabilityTheory.existsUnique_isMinOn_expectileLoss`,
  `PaperLib.ProbabilityTheory.expectileLoss_expectile_lt`: variational characterization and strict
  global optimality of `expectile P α X`.
* `PaperLib.ProbabilityTheory.existsUnique_isMinOn_expectileLoss_gaussianReal`,
  `PaperLib.ProbabilityTheory.expectile_gaussianReal_zero_one_half`,
  `PaperLib.ProbabilityTheory.pos_expectile_gaussianReal_zero_one_three_quarters`,
  `PaperLib.ProbabilityTheory.isMinOn_expectileLoss_zero_fin2_nonpos`: Gaussian and
  boundary-sharpness witnesses.

## References

* W. K. Newey and J. L. Powell, *Asymmetric Least Squares Estimation and Testing*, Econometrica
  **55** (1987), no. 4, 819–847, doi:10.2307/1911031.
* F. Bellini, B. Klar, and A. Müller, *Expectiles, Omega Ratios and Stochastic Ordering*,
  Methodology and Computing in Applied Probability **20** (2018), 855–873,
  doi:10.1007/s11009-016-9527-2.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer,
  1996, doi:10.1007/978-1-4757-2545-2.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Pointwise and expected asymmetric quadratic loss -/

section LossDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pointwise asymmetric quadratic loss `(1 - α) * (y - x)⁻ ^ 2 + α * (y - x)⁺ ^ 2` at
asymmetry level `α`, observation `y`, and candidate location `x`. -/
def expectilePointwiseLoss (α y x : ℝ) : ℝ :=
  (1 - α) * (y - x)⁻ ^ 2 + α * (y - x)⁺ ^ 2

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.expectilePointwiseLoss`. -/
theorem expectilePointwiseLoss_def (α y : ℝ) :
    expectilePointwiseLoss α y = fun x ↦ (1 - α) * (y - x)⁻ ^ 2 + α * (y - x)⁺ ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.expectilePointwiseLoss`. -/
@[simp, grind =]
theorem expectilePointwiseLoss_apply (α y x : ℝ) :
    expectilePointwiseLoss α y x = (1 - α) * (y - x)⁻ ^ 2 + α * (y - x)⁺ ^ 2 := by
  rfl

/-- For `α ∈ Set.Icc 0 1`, `expectilePointwiseLoss α y x` is nonnegative. -/
theorem expectilePointwiseLoss_nonneg {α : ℝ} (hα : α ∈ Set.Icc 0 1) (y x : ℝ) :
    0 ≤ expectilePointwiseLoss α y x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (sq_nonneg _))
    (mul_nonneg hα.1 (sq_nonneg _))

/-- At `x = y`, the pointwise asymmetric quadratic loss vanishes. -/
theorem expectilePointwiseLoss_self (α y : ℝ) : expectilePointwiseLoss α y y = 0 := by
  simp

/-- Expected asymmetric quadratic loss
`(1 - α) * ∫ ω, (X ω - x)⁻ ^ 2 ∂P + α * ∫ ω, (X ω - x)⁺ ^ 2 ∂P`
of `X` under `P` at level `α` and candidate location `x`. -/
noncomputable def expectileLoss (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  (1 - α) * ∫ ω, (X ω - x)⁻ ^ 2 ∂P + α * ∫ ω, (X ω - x)⁺ ^ 2 ∂P

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.expectileLoss`. -/
theorem expectileLoss_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    expectileLoss P α X =
      fun x ↦ (1 - α) * ∫ ω, (X ω - x)⁻ ^ 2 ∂P + α * ∫ ω, (X ω - x)⁺ ^ 2 ∂P := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.expectileLoss`. -/
@[simp, grind =]
theorem expectileLoss_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) (x : ℝ) :
    expectileLoss P α X x =
      (1 - α) * ∫ ω, (X ω - x)⁻ ^ 2 ∂P + α * ∫ ω, (X ω - x)⁺ ^ 2 ∂P := by
  rfl

end LossDefs

/-! ### 2. Differentiability, strict convexity, and $L^2$ variational characterization -/

section Variational

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma expectilePointwiseLoss_eq_of_lt {α y x : ℝ} (hxy : x < y) :
    expectilePointwiseLoss α y x = α * (y - x) ^ 2 := by
  rw [expectilePointwiseLoss_apply, negPart_eq_zero.mpr (sub_pos.mpr hxy).le,
    posPart_eq_self.mpr (sub_pos.mpr hxy).le]
  ring

private lemma expectilePointwiseLoss_eq_of_gt {α y x : ℝ} (hyx : y < x) :
    expectilePointwiseLoss α y x = (1 - α) * (x - y) ^ 2 := by
  rw [expectilePointwiseLoss_apply, posPart_eq_zero.mpr (sub_neg.mpr hyx).le,
    negPart_eq_neg.mpr (sub_neg.mpr hyx).le]
  ring

/-- Global derivative of the pointwise asymmetric quadratic loss `x ↦ expectilePointwiseLoss α y x`:
at every `x : ℝ`, its derivative is `2 * ((1 - α) * (y - x)⁻ - α * (y - x)⁺)`. -/
theorem hasDerivAt_expectilePointwiseLoss (α y x : ℝ) :
    HasDerivAt (expectilePointwiseLoss α y)
      (2 * ((1 - α) * (y - x)⁻ - α * (y - x)⁺)) x := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hev : expectilePointwiseLoss α y =ᶠ[𝓝 x] fun t ↦ α * (y - t) ^ 2 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ expectilePointwiseLoss_eq_of_lt ht
    have hd_sub : HasDerivAt (fun t : ℝ ↦ y - t) (-1) x := (hasDerivAt_id' x).const_sub y
    have hd : HasDerivAt (fun t : ℝ ↦ α * (y - t) ^ 2)
        (α * (2 * (y - x) ^ 1 * (-1))) x :=
      (hd_sub.pow 2).const_mul α
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [negPart_eq_zero.mpr (sub_pos.mpr hlt).le, posPart_eq_self.mpr (sub_pos.mpr hlt).le]
    ring
  · rw [hasDerivAt_iff_tendsto_slope]
    simp only [sub_self, negPart_zero, posPart_zero, mul_zero]
    have hnorm : ∀ t : ℝ, t ≠ x →
        ‖slope (expectilePointwiseLoss α x) x t‖ ≤ max |1 - α| |α| * ‖t - x‖ := by
      intro t hne
      rw [slope_def_field, expectilePointwiseLoss_self, sub_zero, Real.norm_eq_abs, abs_div]
      rcases lt_or_gt_of_ne hne with htx | hxt
      · rw [expectilePointwiseLoss_eq_of_lt htx, abs_mul, abs_pow, sq, Real.norm_eq_abs]
        have hpos : 0 < |t - x| := abs_pos.mpr (sub_ne_zero.mpr htx.ne)
        rw [abs_sub_comm x t, mul_div_assoc, mul_div_assoc, div_self hpos.ne', mul_one]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
      · rw [expectilePointwiseLoss_eq_of_gt hxt, abs_mul, abs_pow, sq, Real.norm_eq_abs]
        have hpos : 0 < |t - x| := abs_pos.mpr (sub_ne_zero.mpr hxt.ne')
        rw [mul_div_assoc, mul_div_assoc, div_self hpos.ne', mul_one]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
    have hlim : Tendsto (fun t : ℝ ↦ max |1 - α| |α| * ‖t - x‖) (𝓝[≠] x) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ max |1 - α| |α| * ‖t - x‖) := by fun_prop
      simpa using (hc.continuousAt (x := x)).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_nhdsWithin_of_forall fun t ht ↦ hnorm t ht) hlim)
  · have hev : expectilePointwiseLoss α y =ᶠ[𝓝 x] fun t ↦ (1 - α) * (t - y) ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ expectilePointwiseLoss_eq_of_gt ht
    have hd_sub : HasDerivAt (fun t : ℝ ↦ t - y) 1 x := (hasDerivAt_id' x).sub_const y
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - α) * (t - y) ^ 2)
        ((1 - α) * (2 * (x - y) ^ 1 * 1)) x :=
      (hd_sub.pow 2).const_mul (1 - α)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [posPart_eq_zero.mpr (sub_neg.mpr hgt).le, negPart_eq_neg.mpr (sub_neg.mpr hgt).le]
    ring

/-- Under `MemLp X 2 P` on a finite measure space, `ω ↦ (X ω - x)⁺ ^ 2` is `P`-integrable. -/
theorem integrable_posPart_sub_sq {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (x : ℝ) : Integrable (fun ω ↦ (X ω - x)⁺ ^ 2) P := by
  have hsub : MemLp (fun ω ↦ X ω - x) 2 P := by
    simpa only [Pi.sub_def] using hX.sub (memLp_const x)
  have hsq : Integrable (fun ω ↦ (X ω - x) ^ 2) P := hsub.integrable_sq
  have hmeas : AEStronglyMeasurable (fun ω ↦ (X ω - x)⁺ ^ 2) P :=
    ((continuous_posPart.pow 2).comp_aestronglyMeasurable hsub.aestronglyMeasurable)
  refine hsq.mono hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), sq_le_sq]
  rcases le_total (X ω - x) 0 with hu | hu
  · rw [posPart_eq_zero.mpr hu, abs_zero]; exact abs_nonneg _
  · rw [posPart_eq_self.mpr hu]

/-- Under `MemLp X 2 P` on a finite measure space, `ω ↦ (X ω - x)⁻ ^ 2` is `P`-integrable. -/
theorem integrable_negPart_sub_sq {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (x : ℝ) : Integrable (fun ω ↦ (X ω - x)⁻ ^ 2) P := by
  have hsub : MemLp (fun ω ↦ X ω - x) 2 P := by
    simpa only [Pi.sub_def] using hX.sub (memLp_const x)
  have hsq : Integrable (fun ω ↦ (X ω - x) ^ 2) P := hsub.integrable_sq
  have hmeas : AEStronglyMeasurable (fun ω ↦ (X ω - x)⁻ ^ 2) P :=
    (((continuous_posPart.comp continuous_neg).pow 2).comp_aestronglyMeasurable
      hsub.aestronglyMeasurable)
  refine hsq.mono hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), sq_le_sq]
  rcases le_total (X ω - x) 0 with hu | hu
  · rw [negPart_eq_neg.mpr hu, abs_neg]
  · rw [negPart_eq_zero.mpr hu, abs_zero]; exact abs_nonneg _

/-- Under `MemLp X 2 P` on a finite measure space, `ω ↦ expectilePointwiseLoss α (X ω) x` is
`P`-integrable. -/
theorem integrable_expectilePointwiseLoss {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (α x : ℝ) :
    Integrable (fun ω ↦ expectilePointwiseLoss α (X ω) x) P :=
  ((integrable_negPart_sub_sq hX x).const_mul (1 - α)).add
    ((integrable_posPart_sub_sq hX x).const_mul α)

/-- Integral presentation of `expectileLoss` as `∫ ω, expectilePointwiseLoss α (X ω) x ∂P`. -/
theorem expectileLoss_eq_integral_pointwise {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (α x : ℝ) :
    expectileLoss P α X x = ∫ ω, expectilePointwiseLoss α (X ω) x ∂P := by
  rw [expectileLoss_apply, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_negPart_sub_sq hX x).const_mul (1 - α))
      ((integrable_posPart_sub_sq hX x).const_mul α)]
  rfl

/-- Under `MemLp X 2 P` on a finite measure space and `α ∈ Set.Icc 0 1`, `expectileLoss P α X x`
is nonnegative. -/
theorem expectileLoss_nonneg {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) {α : ℝ} (hα : α ∈ Set.Icc 0 1) (x : ℝ) :
    0 ≤ expectileLoss P α X x := by
  rw [expectileLoss_eq_integral_pointwise hX α x]
  exact integral_nonneg fun ω ↦ expectilePointwiseLoss_nonneg hα (X ω) x

/-- Exact global derivative of `expectileLoss P α X`: under `MemLp X 2 P`,
`HasDerivAt (expectileLoss P α X) (-2 * expectileScore P α X x) x`. -/
theorem hasDerivAt_expectileLoss {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (α x : ℝ) :
    HasDerivAt (expectileLoss P α X) (-2 * expectileScore P α X x) x := by
  have hX1 : Integrable X P := hX.integrable one_le_two
  let F : ℝ → Ω → ℝ := fun t ω ↦ expectilePointwiseLoss α (X ω) t
  let F' : ℝ → Ω → ℝ := fun t ω ↦ 2 * ((1 - α) * (X ω - t)⁻ - α * (X ω - t)⁺)
  let bound : Ω → ℝ := fun ω ↦ 2 * (|1 - α| + |α|) * (|X ω| + |x| + 1)
  have h_eq : expectileLoss P α X = fun t ↦ ∫ ω, F t ω ∂P :=
    funext fun t ↦ expectileLoss_eq_integral_pointwise hX α t
  have hF_meas : ∀ᶠ t in 𝓝 x, AEStronglyMeasurable (F t) P :=
    Eventually.of_forall fun t ↦ (integrable_expectilePointwiseLoss hX α t).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x) P := by
    have hpos : Integrable (fun ω ↦ (X ω - x)⁺) P := by
      simpa only [posPart_def, Pi.sub_def] using (hX1.sub (integrable_const x)).pos_part
    have hneg : Integrable (fun ω ↦ (X ω - x)⁻) P := by
      simpa only [negPart_def, Pi.sub_def] using (hX1.sub (integrable_const x)).neg_part
    exact (((hneg.const_mul (1 - α)).sub (hpos.const_mul α)).const_mul 2).aestronglyMeasurable
  have hbound_int : Integrable bound P :=
    ((hX1.abs.add (integrable_const (|x|))).add (integrable_const 1)).const_mul _
  have hbound : ∀ᵐ ω ∂P, ∀ t ∈ ball x 1, ‖F' t ω‖ ≤ bound ω :=
    Eventually.of_forall fun ω t ht ↦ by
      have htx : |t| ≤ |x| + 1 := by
        have hdist : |t - x| < 1 := by simpa [Real.dist_eq] using ht
        linarith [abs_sub_abs_le_abs_sub t x]
      have hsub_le : |X ω - t| ≤ |X ω| + |x| + 1 :=
        (abs_sub _ _).trans (by linarith)
      have hpos_le : |(X ω - t)⁺| ≤ |X ω| + |x| + 1 := by
        rw [abs_of_nonneg (posPart_nonneg _), posPart_def]
        exact (sup_le (le_abs_self _) (abs_nonneg _)).trans hsub_le
      have hneg_le : |(X ω - t)⁻| ≤ |X ω| + |x| + 1 := by
        rw [abs_of_nonneg (negPart_nonneg _), negPart_def]
        exact (sup_le (neg_le_abs (X ω - t)) (abs_nonneg _)).trans hsub_le
      calc ‖F' t ω‖ = 2 * |(1 - α) * (X ω - t)⁻ - α * (X ω - t)⁺| := by
            simp only [F', Real.norm_eq_abs, abs_mul, abs_two]
        _ ≤ 2 * (|(1 - α) * (X ω - t)⁻| + |α * (X ω - t)⁺|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_two
        _ = 2 * (|1 - α| * |(X ω - t)⁻| + |α| * |(X ω - t)⁺|) := by
            rw [abs_mul, abs_mul]
        _ ≤ 2 * (|1 - α| * (|X ω| + |x| + 1) + |α| * (|X ω| + |x| + 1)) := by
            gcongr
        _ = bound ω := by ring
  have hdiff : ∀ᵐ ω ∂P, ∀ t ∈ ball x 1, HasDerivAt (F · ω) (F' t ω) t :=
    Eventually.of_forall fun ω t _ ↦ hasDerivAt_expectilePointwiseLoss α (X ω) t
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds x one_pos)
    hF_meas (integrable_expectilePointwiseLoss hX α x) hF'_meas hbound hbound_int hdiff
  rw [h_eq]
  refine hderiv.congr_deriv ?_
  have hpos_int : Integrable (fun ω ↦ (X ω - x)⁺) P := by
    simpa only [posPart_def, Pi.sub_def] using (hX1.sub (integrable_const x)).pos_part
  have hneg_int : Integrable (fun ω ↦ (X ω - x)⁻) P := by
    simpa only [negPart_def, Pi.sub_def] using (hX1.sub (integrable_const x)).neg_part
  calc ∫ ω, F' x ω ∂P
      = 2 * ∫ ω, ((1 - α) * (X ω - x)⁻ - α * (X ω - x)⁺) ∂P := integral_const_mul _ _
    _ = 2 * ((1 - α) * ∫ ω, (X ω - x)⁻ ∂P - α * ∫ ω, (X ω - x)⁺ ∂P) := by
        rw [integral_sub (hneg_int.const_mul _) (hpos_int.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = -2 * expectileScore P α X x := by rw [expectileScore_apply]; ring

/-- Under `MemLp X 2 P` on a finite measure space, `expectileLoss P α X` is everywhere
differentiable on `ℝ`. -/
theorem differentiable_expectileLoss {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (α : ℝ) : Differentiable ℝ (expectileLoss P α X) := fun x ↦
  (hasDerivAt_expectileLoss hX α x).differentiableAt

/-- Under `MemLp X 2 P` on a finite measure space, `expectileLoss P α X` is continuous on `ℝ`. -/
theorem continuous_expectileLoss {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) (α : ℝ) : Continuous (expectileLoss P α X) :=
  (differentiable_expectileLoss hX α).continuous

/-- For `MemLp X 2 P` on a probability space and `α ∈ Set.Ioo 0 1`, `expectileLoss P α X` is
strictly convex on `Set.univ`. -/
theorem strictConvexOn_expectileLoss {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictConvexOn ℝ Set.univ (expectileLoss P α X) := by
  refine StrictMono.strictConvexOn_univ_of_deriv (continuous_expectileLoss hX α) ?_
  intro x y hxy
  rw [(hasDerivAt_expectileLoss hX α x).deriv, (hasDerivAt_expectileLoss hX α y).deriv]
  linarith [strictAnti_expectileScore (hX.integrable one_le_two) hα hxy]

/-- For `MemLp X 2 P` on a probability space and `α ∈ Set.Ioo 0 1`, `expectileLoss P α X` is
convex on `Set.univ`. -/
theorem convexOn_expectileLoss {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ConvexOn ℝ Set.univ (expectileLoss P α X) :=
  (strictConvexOn_expectileLoss hX hα).convexOn

/-- Variational characterization: under `MemLp X 2 P` and `α ∈ Set.Ioo 0 1`, `x` minimizes the
asymmetric quadratic loss `expectileLoss P α X` over `ℝ` if and only if `IsExpectile P α X x`. -/
theorem isMinOn_expectileLoss_iff_isExpectile {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x : ℝ) :
    IsMinOn (expectileLoss P α X) Set.univ x ↔ IsExpectile P α X x := by
  constructor
  · intro hmin
    have h0 : -2 * expectileScore P α X x = 0 :=
      (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero (hasDerivAt_expectileLoss hX α x)
    have hs : expectileScore P α X x = 0 := by linarith
    exact isExpectile_iff_expectileScore_eq_zero.mpr hs
  · intro hexp
    have hd : HasDerivAt (expectileLoss P α X) 0 x := by
      have h0 : -2 * expectileScore P α X x = 0 := by
        rw [isExpectile_iff_expectileScore_eq_zero.mp hexp, mul_zero]
      exact h0 ▸ hasDerivAt_expectileLoss hX α x
    refine (convexOn_expectileLoss hX hα).isMinOn_of_rightDeriv_eq_zero (by simp) ?_
    exact (hd.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi x)

/-- Variational equivalence: `x` globally minimizes `expectileLoss P α X` iff
`x = expectile P α X`. -/
theorem isMinOn_expectileLoss_iff_eq_expectile {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x : ℝ) :
    IsMinOn (expectileLoss P α X) Set.univ x ↔ x = expectile P α X :=
  (isMinOn_expectileLoss_iff_isExpectile hX hα x).trans
    (isExpectile_iff_eq_expectile (hX.integrable one_le_two) hα x)

/-- The canonical expectile `expectile P α X` globally minimizes `expectileLoss P α X` over `ℝ`. -/
theorem isMinOn_expectileLoss_expectile {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsMinOn (expectileLoss P α X) Set.univ (expectile P α X) :=
  (isMinOn_expectileLoss_iff_eq_expectile hX hα _).mpr rfl

/-- Existence and uniqueness of the global minimizer of `expectileLoss P α X`. -/
theorem existsUnique_isMinOn_expectileLoss {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃! x : ℝ, IsMinOn (expectileLoss P α X) Set.univ x :=
  ⟨expectile P α X, isMinOn_expectileLoss_expectile hX hα,
    fun _ hx ↦ (isMinOn_expectileLoss_iff_eq_expectile hX hα _).mp hx⟩

/-- Strict global optimality: every `x ≠ expectile P α X` incurs strictly larger asymmetric
quadratic loss than `expectile P α X`. -/
theorem expectileLoss_expectile_lt {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : MemLp X 2 P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {x : ℝ} (hne : x ≠ expectile P α X) :
    expectileLoss P α X (expectile P α X) < expectileLoss P α X x := by
  have hle : expectileLoss P α X (expectile P α X) ≤ expectileLoss P α X x :=
    isMinOn_expectileLoss_expectile hX hα (mem_univ x)
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hmin_x : IsMinOn (expectileLoss P α X) Set.univ x := fun y hy ↦
    heq.symm.trans_le (isMinOn_expectileLoss_expectile hX hα hy)
  exact (isMinOn_expectileLoss_iff_eq_expectile hX hα x).mp hmin_x

end Variational

/-! ### 3. Continuous Gaussian witness and boundary sharpness -/

section Witnesses

/-- On `(ℝ, gaussianReal 0 1)`, the asymmetric quadratic loss admits a unique global minimizer
for every `α ∈ Set.Ioo 0 1`, attained at `expectile (gaussianReal 0 1) α id`. -/
theorem existsUnique_isMinOn_expectileLoss_gaussianReal {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃! x : ℝ, IsMinOn (expectileLoss (gaussianReal 0 1) α id) Set.univ x :=
  existsUnique_isMinOn_expectileLoss (memLp_id_gaussianReal 2) hα

/-- By symmetry of the standard Gaussian law, `expectile (gaussianReal 0 1) (1 / 2) id = 0`. -/
theorem expectile_gaussianReal_zero_one_half :
    expectile (gaussianReal 0 1) (1 / 2) id = 0 := by
  rw [expectile_half ((memLp_id_gaussianReal 2).integrable one_le_two)]
  exact integral_id_gaussianReal

/-- For `α = 3 / 4`, the standard Gaussian expectile is strictly positive. -/
theorem pos_expectile_gaussianReal_zero_one_three_quarters :
    0 < expectile (gaussianReal 0 1) (3 / 4) id := by
  have h34 : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hX1 : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  rw [lt_expectile_iff_pos_expectileScore hX1 h34 0]
  have hpos_int : 0 < ∫ x : ℝ, (x - 0)⁺ ∂gaussianReal 0 1 := by
    have hI : Integrable (fun x : ℝ ↦ (x - 0)⁺) (gaussianReal 0 1) := by
      simpa only [posPart_def, Pi.sub_def, id_eq] using (hX1.sub (integrable_const 0)).pos_part
    have hIci : 0 < ∫ x in Ioi (1 : ℝ), (x - 0)⁺ ∂gaussianReal 0 1 := by
      have hge : ∫ x in Ioi (1 : ℝ), (1 : ℝ) ∂gaussianReal 0 1 ≤
          ∫ x in Ioi (1 : ℝ), (x - 0)⁺ ∂gaussianReal 0 1 :=
        setIntegral_mono_on (integrableOn_const (by simp)) hI.integrableOn measurableSet_Ioi
          fun x hx ↦ by
            have hx1 : (1 : ℝ) ≤ x := le_of_lt hx
            rw [sub_zero, posPart_eq_self.mpr (by linarith)]
            exact hx1
      have hm : 0 < (gaussianReal 0 1).real (Ioi 1) := by
        rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 1]
        exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
      have hconst : ∫ x in Ioi (1 : ℝ), (1 : ℝ) ∂gaussianReal 0 1 =
          (gaussianReal 0 1).real (Ioi 1) := by
        simp [smul_eq_mul]
      linarith
    exact hIci.trans_le (setIntegral_le_integral hI (Eventually.of_forall fun _ ↦ posPart_nonneg _))
  have hs0 : expectileScore (gaussianReal 0 1) (1 / 2) id 0 = 0 := by
    have h := isExpectile_iff_expectileScore_eq_zero.mp (isExpectile_expectile hX1 h12)
    rwa [expectile_gaussianReal_zero_one_half] at h
  have hdiff : expectileScore (gaussianReal 0 1) (3 / 4) id 0 -
      expectileScore (gaussianReal 0 1) (1 / 2) id 0 =
      (1 / 4) * ((∫ x : ℝ, (x - 0)⁺ ∂gaussianReal 0 1) +
        ∫ x : ℝ, (x - 0)⁻ ∂gaussianReal 0 1) := by
    simp only [expectileScore_apply, id_eq]
    ring
  have hneg_nn : 0 ≤ ∫ x : ℝ, (x - 0)⁻ ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ negPart_nonneg _
  linarith

/-- Boundary sharpness at `α = 0`: on `Fin 2` under `uniformOn Set.univ` with `X = ![0, 1]`,
every `x ≤ 0` globally minimizes `expectileLoss P 0 X`, so uniqueness fails outside
`α ∈ Set.Ioo 0 1`. -/
theorem isMinOn_expectileLoss_zero_fin2_nonpos {x : ℝ} (hx : x ≤ 0) :
    IsMinOn (expectileLoss (uniformOn (Set.univ : Set (Fin 2))) 0 ![0, 1]) Set.univ x := by
  let _ : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 2))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hX2 : MemLp (![0, 1] : Fin 2 → ℝ) 2 (uniformOn (Set.univ : Set (Fin 2))) :=
    MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite _)) 1
      (Eventually.of_forall fun ω ↦ by fin_cases ω <;> simp)
  intro y _
  have hval : expectileLoss (uniformOn (Set.univ : Set (Fin 2))) 0 ![0, 1] x = 0 := by
    rw [expectileLoss_apply, zero_mul, add_zero, sub_zero, one_mul]
    have hpt : (fun ω : Fin 2 ↦ (![0, 1] ω - x)⁻ ^ 2) = fun _ ↦ 0 := by
      ext ω
      have hneg : (![0, 1] ω - x)⁻ = 0 := negPart_eq_zero.mpr (by
        fin_cases ω <;> simp <;> linarith)
      rw [hneg, zero_pow two_ne_zero]
    rw [hpt, integral_zero]
  rw [hval]
  exact expectileLoss_nonneg hX2 (by constructor <;> norm_num) y

end Witnesses

end PaperLib.ProbabilityTheory
