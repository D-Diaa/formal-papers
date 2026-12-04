module

public import PaperLib.Probability.BrownianMotion.MovingBoundary.KilledDensity
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Probability.BrownianMotion.MovingBoundary.Uniqueness
import TauCeti.Probability.Distributions.InverseGaussian.Moments

/-!
# Killed Half-Line Brownian Resolvent and Green-Integral ODE Bootstrap

This module develops the method-of-images half-line killed Brownian transition density, its
exponentially stopped Green/resolvent kernel, the pathwise Fubini bridge to `gluedWienerProcess`
under `(expMeasure lam).prod stdWienerInfinitePi`, and the Fundamental Theorem of Calculus
regularity bootstrap turning Green-kernel fixed points into classical `C²` solutions of the
stationary KPP boundary-value equation on `[0, ∞)`:

1. **Method-of-images half-line density and Green kernel**: `killedHalfLineDensity` and
   `killedHalfLineGreen`, with symmetry, boundary vanishing at `0`, nonnegativity on `[0, ∞)²`,
   strict positivity on `(0, ∞)²`, and `L¹` integrability on `(0, ∞)` with mass
   `1 - exp(-√(2 lam) x)`.
2. **Probabilistic identification for `gluedWienerProcess`**: applying
   `eq_movingBoundaryKilledDensity_of_heat_eq` to `G(t, z) - G(t, 2 x - z)` identifies
   `movingBoundaryKilledDensity` for a constant barrier `x > 0` on `stdWienerInfinitePi`, yielding
   `integral_wiener_avoid_runningMax_eq`.
3. **Laplace transform of `brownianHeatKernel` and Fubini resolvent bridge**:
   `laplace_brownianHeatKernel` evaluates `∫_{t > 0} lam exp(-lam t) G(t, z)` to
   `(√(2 lam) / 2) exp(-√(2 lam) |z|)`, and `integral_exp_prod_wiener_avoid_runningMax` integrates
   running-maximum avoidance against `(expMeasure lam).prod stdWienerInfinitePi`.
4. **Two-step Fundamental Theorem of Calculus bootstrap**:
   `contDiffOn_and_stationary_ode_of_green_integral` upgrades any measurable `[0, 1]`-valued
   solution of `p x = ∫_{y > 0} G_lam(x, y) G(p y)` (`p 0 = 0`) to `ContDiffOn ℝ 2 p (Ici 0)`
   solving `0 = (1 / 2) p''(x) + lam (G(p(x)) - p(x))` on `Ici 0`.

## Main declarations

* `PaperLib.ProbabilityTheory.killedHalfLineDensity` (`_def`, `_comm`, `_zero_left`,
  `_zero_right`, `_of_nonpos`, `_nonneg`, `_le_brownianHeatKernel`).
* `PaperLib.ProbabilityTheory.killedHalfLineGreen` (`_def`, `_comm`, `_of_nonpos`, `_zero_left`,
  `_zero_right`, `_zero_zero`, `_nonneg`, `_pos`),
  `PaperLib.ProbabilityTheory.integrableOn_killedHalfLineGreen`,
  `PaperLib.ProbabilityTheory.setIntegral_killedHalfLineGreen_Ioi`.
* `PaperLib.ProbabilityTheory.movingBoundaryKilledDensity_const_gluedWienerProcess`,
  `PaperLib.ProbabilityTheory.integral_wiener_avoid_runningMax_eq`,
  `PaperLib.ProbabilityTheory.integrableOn_exp_mul_brownianHeatKernel`,
  `PaperLib.ProbabilityTheory.laplace_brownianHeatKernel`,
  `PaperLib.ProbabilityTheory.integral_exp_prod_wiener_avoid_runningMax`,
  `PaperLib.ProbabilityTheory.contDiffOn_and_stationary_ode_of_green_integral`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Method-of-Images Half-Line Density and Resolvent Green Kernel -/

section Kernels

/-- **Method-of-images killed Brownian transition density** on `(0, ∞)` with absorbing boundary at
`0`: `p_+(t, x, y) = G(t, x - y) - G(t, x + y)`. -/
def killedHalfLineDensity (t x y : ℝ) : ℝ :=
  brownianHeatKernel t (x - y) - brownianHeatKernel t (x + y)

/-- Definitional expansion of `killedHalfLineDensity`. -/
theorem killedHalfLineDensity_def (t x y : ℝ) :
    killedHalfLineDensity t x y = brownianHeatKernel t (x - y) - brownianHeatKernel t (x + y) := by
  rfl

/-- Spatial symmetry `killedHalfLineDensity t x y = killedHalfLineDensity t y x`. -/
theorem killedHalfLineDensity_comm (t x y : ℝ) :
    killedHalfLineDensity t x y = killedHalfLineDensity t y x := by
  rw [killedHalfLineDensity_def, killedHalfLineDensity_def, show x - y = -(y - x) by ring,
    brownianHeatKernel_neg, add_comm]

/-- Left boundary vanishing `killedHalfLineDensity t 0 y = 0`. -/
@[simp, grind =]
theorem killedHalfLineDensity_zero_left (t y : ℝ) : killedHalfLineDensity t 0 y = 0 := by
  rw [killedHalfLineDensity_def, zero_sub, zero_add, brownianHeatKernel_neg, sub_self]

/-- Right boundary vanishing `killedHalfLineDensity t x 0 = 0`. -/
@[simp, grind =]
theorem killedHalfLineDensity_zero_right (t x : ℝ) : killedHalfLineDensity t x 0 = 0 := by
  rw [killedHalfLineDensity_def, sub_zero, add_zero, sub_self]

/-- Nonpositive-time vanishing `killedHalfLineDensity t x y = 0` for `t ≤ 0`. -/
theorem killedHalfLineDensity_of_nonpos {t : ℝ} (ht : t ≤ 0) (x y : ℝ) :
    killedHalfLineDensity t x y = 0 := by
  rw [killedHalfLineDensity_def, brownianHeatKernel_of_nonpos ht,
    brownianHeatKernel_of_nonpos ht, sub_self]

/-- Nonnegativity of `killedHalfLineDensity t x y` on `0 ≤ x`, `0 ≤ y`. -/
theorem killedHalfLineDensity_nonneg (t : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ killedHalfLineDensity t x y := by
  by_cases ht : 0 < t
  · rw [killedHalfLineDensity_def, brownianHeatKernel_eq_of_pos ht,
      brownianHeatKernel_eq_of_pos ht, ← mul_sub]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by nlinarith) (by positivity))))
  · rw [killedHalfLineDensity_of_nonpos (not_lt.mp ht)]

/-- Pointwise upper bound `killedHalfLineDensity t x y ≤ brownianHeatKernel t (x - y)`. -/
theorem killedHalfLineDensity_le_brownianHeatKernel (t x y : ℝ) :
    killedHalfLineDensity t x y ≤ brownianHeatKernel t (x - y) :=
  sub_le_self _ (brownianHeatKernel_nonneg t (x + y))

/-- **Exponentially killed half-line Brownian resolvent (Green) kernel** on `(0, ∞)` at rate `lam`:
`G_lam(x, y) = (√(2 lam) / 2) * (exp(-√(2 lam) |x - y|) - exp(-√(2 lam) (x + y)))`. -/
def killedHalfLineGreen (lam x y : ℝ) : ℝ :=
  (Real.sqrt (2 * lam) / 2) *
    (Real.exp (-Real.sqrt (2 * lam) * |x - y|) - Real.exp (-Real.sqrt (2 * lam) * (x + y)))

/-- Definitional expansion of `killedHalfLineGreen`. -/
theorem killedHalfLineGreen_def (lam x y : ℝ) :
    killedHalfLineGreen lam x y = (Real.sqrt (2 * lam) / 2) *
      (Real.exp (-Real.sqrt (2 * lam) * |x - y|) - Real.exp (-Real.sqrt (2 * lam) * (x + y))) := by
  rfl

/-- Spatial symmetry `killedHalfLineGreen lam x y = killedHalfLineGreen lam y x`. -/
theorem killedHalfLineGreen_comm (lam x y : ℝ) :
    killedHalfLineGreen lam x y = killedHalfLineGreen lam y x := by
  rw [killedHalfLineGreen_def, killedHalfLineGreen_def, abs_sub_comm, add_comm]

/-- For `lam ≤ 0`, the totalized `killedHalfLineGreen lam x y` vanishes. -/
theorem killedHalfLineGreen_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (x y : ℝ) :
    killedHalfLineGreen lam x y = 0 := by
  simp [killedHalfLineGreen_def, Real.sqrt_eq_zero_of_nonpos (by linarith : 2 * lam ≤ 0)]

/-- Left boundary vanishing `killedHalfLineGreen lam 0 y = 0` for `0 ≤ y`. -/
theorem killedHalfLineGreen_zero_left (lam : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    killedHalfLineGreen lam 0 y = 0 := by
  rw [killedHalfLineGreen_def, zero_sub, abs_neg, abs_of_nonneg hy, zero_add, sub_self, mul_zero]

/-- Right boundary vanishing `killedHalfLineGreen lam x 0 = 0` for `0 ≤ x`. -/
theorem killedHalfLineGreen_zero_right (lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    killedHalfLineGreen lam x 0 = 0 := by
  rw [killedHalfLineGreen_comm, killedHalfLineGreen_zero_left lam hx]

/-- Vanishing at the origin `killedHalfLineGreen lam 0 0 = 0`. -/
@[simp, grind =]
theorem killedHalfLineGreen_zero_zero (lam : ℝ) : killedHalfLineGreen lam 0 0 = 0 :=
  killedHalfLineGreen_zero_left lam le_rfl

/-- Nonnegativity of `killedHalfLineGreen lam x y` for `0 ≤ x` and `0 ≤ y`. -/
theorem killedHalfLineGreen_nonneg {lam x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ killedHalfLineGreen lam x y := by
  rw [killedHalfLineGreen_def]
  exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) zero_le_two)
    (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (abs_le.mpr ⟨by linarith, by linarith⟩) (neg_nonpos.mpr (Real.sqrt_nonneg _)))))

/-- Strict positivity of `killedHalfLineGreen lam x y` for `0 < lam`, `0 < x`, and `0 < y`. -/
theorem killedHalfLineGreen_pos {lam x y : ℝ} (hlam : 0 < lam) (hx : 0 < x) (hy : 0 < y) :
    0 < killedHalfLineGreen lam x y := by
  have hα : 0 < Real.sqrt (2 * lam) := Real.sqrt_pos.mpr (mul_pos two_pos hlam)
  rw [killedHalfLineGreen_def]
  exact mul_pos (half_pos hα) (sub_pos.mpr (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left (abs_lt.mpr ⟨by linarith, by linarith⟩) (neg_neg_of_pos hα))))

private lemma killedHalfLineGreen_of_le {lam x y : ℝ} (hyx : y ≤ x) :
    killedHalfLineGreen lam x y = (Real.sqrt (2 * lam) / 2) * Real.exp (-Real.sqrt (2 * lam) * x) *
      (Real.exp (Real.sqrt (2 * lam) * y) - Real.exp (-Real.sqrt (2 * lam) * y)) := by
  let α := Real.sqrt (2 * lam)
  rw [killedHalfLineGreen_def, show Real.sqrt (2 * lam) = α from rfl,
    abs_of_nonneg (sub_nonneg.mpr hyx), show -α * (x - y) = -α * x + α * y by ring,
    show -α * (x + y) = -α * x + (-α * y) by ring, Real.exp_add, Real.exp_add]; ring

private lemma killedHalfLineGreen_of_lt {lam x y : ℝ} (hxy : x < y) :
    killedHalfLineGreen lam x y = (Real.sqrt (2 * lam) / 2) *
      (Real.exp (Real.sqrt (2 * lam) * x) - Real.exp (-Real.sqrt (2 * lam) * x)) *
      Real.exp (-Real.sqrt (2 * lam) * y) := by
  let α := Real.sqrt (2 * lam)
  rw [killedHalfLineGreen_def, show Real.sqrt (2 * lam) = α from rfl,
    show |x - y| = y - x by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hxy)],
    show -α * (y - x) = α * x + (-α * y) by ring,
    show -α * (x + y) = -α * x + (-α * y) by ring, Real.exp_add, Real.exp_add]; ring

/-- `L¹` integrability of `y ↦ killedHalfLineGreen lam x y` on `Ioi 0` for `0 < lam` and `0 ≤ x`. -/
theorem integrableOn_killedHalfLineGreen {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    IntegrableOn (killedHalfLineGreen lam x) (Ioi 0) := by
  let α : ℝ := Real.sqrt (2 * lam)
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos two_pos hlam)
  rw [← Ioc_union_Ioi_eq_Ioi hx]
  refine IntegrableOn.union ?_ (IntegrableOn.congr_fun
    (((exp_neg_integrableOn_Ioi 0 hα).mono_set (Ioi_subset_Ioi hx)).const_mul
      ((α / 2) * (Real.exp (α * x) - Real.exp (-α * x))))
    (fun _ (hy : x < _) ↦ (killedHalfLineGreen_of_lt hy).symm) measurableSet_Ioi)
  have hcont : Continuous (killedHalfLineGreen lam x) := by unfold killedHalfLineGreen; fun_prop
  exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma setIntegral_killedHalfLineGreen_mul_split {lam x M : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x)
    {f : ℝ → ℝ} (hfm : Measurable f) (hfb : ∀ y, |f y| ≤ M) :
    let α := Real.sqrt (2 * lam)
    ∫ y in Ioi 0, killedHalfLineGreen lam x y * f y =
      (α / 2) * Real.exp (-α * x) *
          (∫ y in 0..x, (Real.exp (α * y) - Real.exp (-α * y)) * f y) +
        (α / 2) * (Real.exp (α * x) - Real.exp (-α * x)) *
          ((∫ y in Ioi 0, Real.exp (-α * y) * f y) - ∫ y in 0..x, Real.exp (-α * y) * f y) := by
  intro α
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos two_pos hlam)
  rcases eq_or_lt_of_le hx with rfl | _
  · have h0 : EqOn (fun y ↦ killedHalfLineGreen lam 0 y * f y) (fun _ ↦ 0) (Ioi 0) :=
      fun y (hy : 0 < y) ↦ by dsimp only; rw [killedHalfLineGreen_zero_left lam hy.le, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi h0]; simp
  · have hexp_f : IntegrableOn (fun y : ℝ ↦ Real.exp (-α * y) * f y) (Ioi 0) := by
      refine ((exp_neg_integrableOn_Ioi 0 hα).mul_const M).mono'
        (((measurable_id.const_mul (-α)).exp.mul hfm).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hfb y) (Real.exp_nonneg _)
    have hKf_int : IntegrableOn (fun y ↦ killedHalfLineGreen lam x y * f y) (Ioi 0) := by
      refine ((integrableOn_killedHalfLineGreen hlam hx).mul_const M).mono' ?_ ?_
      · have hk : Continuous (killedHalfLineGreen lam x) := by
          unfold killedHalfLineGreen; fun_prop
        exact (hk.measurable.mul hfm).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (killedHalfLineGreen_nonneg hx hy.le)]
        exact mul_le_mul_of_nonneg_left (hfb y) (killedHalfLineGreen_nonneg hx hy.le)
    conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hx]
    rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hKf_int.mono_set Ioc_subset_Ioi_self) (hKf_int.mono_set (Ioi_subset_Ioi hx))]
    have hc1 : EqOn (fun y ↦ killedHalfLineGreen lam x y * f y)
        (fun y ↦ (α / 2) * Real.exp (-α * x) *
          ((Real.exp (α * y) - Real.exp (-α * y)) * f y)) (Ioc 0 x) :=
      fun y hy ↦ by dsimp only [α]; rw [killedHalfLineGreen_of_le hy.2]; ring
    have hc2 : EqOn (fun y ↦ killedHalfLineGreen lam x y * f y)
        (fun y ↦ (α / 2) * (Real.exp (α * x) - Real.exp (-α * x)) *
          (Real.exp (-α * y) * f y)) (Ioi x) :=
      fun y (hy : x < y) ↦ by dsimp only [α]; rw [killedHalfLineGreen_of_lt hy]; ring
    have hu : ∫ y in Ioi 0, Real.exp (-α * y) * f y =
        (∫ y in 0..x, Real.exp (-α * y) * f y) + (∫ y in Ioi x, Real.exp (-α * y) * f y) := by
      conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi hx]
      rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hexp_f.mono_set Ioc_subset_Ioi_self) (hexp_f.mono_set (Ioi_subset_Ioi hx)),
        intervalIntegral.integral_of_le hx]
    rw [setIntegral_congr_fun measurableSet_Ioc hc1, integral_const_mul,
      ← intervalIntegral.integral_of_le hx,
      setIntegral_congr_fun measurableSet_Ioi hc2, integral_const_mul, eq_sub_of_add_eq' hu.symm]

private lemma intervalIntegral_exp_mul {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    ∫ y in 0..x, Real.exp (c * y) = c⁻¹ * (Real.exp (c * x) - 1) := by
  have hd : ∀ y ∈ uIcc 0 x, HasDerivAt (fun z ↦ c⁻¹ * Real.exp (c * z)) (Real.exp (c * y)) y :=
    fun y _ ↦ by
      have d : HasDerivAt (fun z ↦ Real.exp (c * z)) (c * Real.exp (c * y)) y := by
        simpa [mul_comm] using ((hasDerivAt_id y).const_mul c).exp
      exact (d.const_mul c⁻¹).congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 x), mul_zero, Real.exp_zero, mul_sub, mul_one]

/-- Closed-form mass `∫ y in Ioi 0, killedHalfLineGreen lam x y = 1 - exp(-√(2 lam) x)` for
`0 < lam` and `0 ≤ x`. -/
theorem setIntegral_killedHalfLineGreen_Ioi {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    ∫ y in Ioi 0, killedHalfLineGreen lam x y =
      1 - Real.exp (-Real.sqrt (2 * lam) * x) := by
  let α : ℝ := Real.sqrt (2 * lam)
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos two_pos hlam)
  have hsplit := setIntegral_killedHalfLineGreen_mul_split (M := 1) hlam hx
    (f := fun _ ↦ 1) measurable_const (fun _ ↦ by norm_num)
  simp only [mul_one] at hsplit
  have h1 : ∫ y in 0..x, (Real.exp (α * y) - Real.exp (-α * y)) =
      α⁻¹ * (Real.exp (α * x) + Real.exp (-α * x) - 2) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 x)
      (Continuous.intervalIntegrable (by fun_prop) 0 x),
      intervalIntegral_exp_mul hα.ne' x, intervalIntegral_exp_mul (neg_ne_zero.mpr hα.ne') x,
      inv_neg]; ring
  have h2 : ∫ y in 0..x, Real.exp (-α * y) = α⁻¹ * (1 - Real.exp (-α * x)) := by
    rw [intervalIntegral_exp_mul (neg_ne_zero.mpr hα.ne') x, inv_neg]; ring
  have h3 : ∫ y in Ioi 0, Real.exp (-α * y) = α⁻¹ := by
    let F₂ : ℝ → ℝ := fun y ↦ -α⁻¹ * Real.exp (-α * y)
    have hd₂ : ∀ y ∈ Ici (0 : ℝ), HasDerivAt F₂ (Real.exp (-α * y)) y := fun y _ ↦ by
      have dn : HasDerivAt (fun z ↦ Real.exp (-α * z)) (-α * Real.exp (-α * y)) y := by
        simpa [mul_comm] using ((hasDerivAt_id y).const_mul (-α)).exp
      exact (dn.const_mul (-α⁻¹)).congr_deriv (by field_simp [hα.ne'])
    have ht : Tendsto (fun y : ℝ ↦ -α * y) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα)).congr fun y ↦ by dsimp; ring
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd₂ (exp_neg_integrableOn_Ioi 0 hα)
      (by simpa [F₂] using (Real.tendsto_exp_atBot.comp ht).const_mul (-α⁻¹))]
    simp [F₂]
  rw [hsplit]
  change (α / 2) * Real.exp (-α * x) * (∫ y in 0..x, (Real.exp (α * y) - Real.exp (-α * y))) +
      (α / 2) * (Real.exp (α * x) - Real.exp (-α * x)) *
        ((∫ y in Ioi 0, Real.exp (-α * y)) - ∫ y in 0..x, Real.exp (-α * y)) = 1 - Real.exp (-α * x)
  rw [h1, h2, h3]
  have hp1 : Real.exp (α * x) * Real.exp (-(α * x)) = 1 := by
    rw [← Real.exp_add, show α * x + -(α * x) = 0 by ring, Real.exp_zero]
  field_simp [hα.ne']; linear_combination 2 * hp1

end Kernels

/-! ### 2. Method-of-Images Identification for `gluedWienerProcess` -/

section WienerIdentification

private lemma differentiableAt_brownianHeatKernel_pair {t x : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2) (t, x) := by
  have h_eq : (fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2) =ᶠ[𝓝 (t, x)]
      fun p ↦ (Real.sqrt (2 * Real.pi * p.1))⁻¹ * Real.exp (-p.2 ^ 2 / (2 * p.1)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds ht]
      with p hp using brownianHeatKernel_eq_of_pos hp p.2
  refine DifferentiableAt.congr_of_eventuallyEq ?_ h_eq
  have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (Real.sqrt (2 * Real.pi * p.1))⁻¹) (t, x) :=
    ((differentiableAt_const _ |>.mul differentiableAt_fst).sqrt
      (mul_pos (mul_pos two_pos Real.pi_pos) ht).ne').inv
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ht)).ne'
  have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -p.2 ^ 2 / (2 * p.1)) (t, x) :=
    (((differentiableAt_snd.pow 2).neg).mul
      ((differentiableAt_fst.const_mul 2).inv (mul_pos two_pos ht).ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ by
        simp only [Pi.mul_apply, Pi.inv_apply, Pi.neg_apply, Pi.pow_apply]; ring)
  exact h1.mul (Real.differentiableAt_exp.comp (t, x) h2)

private lemma dipole_far_and_init_bounds {x T : ℝ} (hx : 0 < x) (hT : 0 < T) :
    let u : ℝ → ℝ → ℝ := fun s y ↦ brownianHeatKernel s y - brownianHeatKernel s (2 * x - y)
    (∀ t₀ ∈ Ioo (0 : ℝ) T, ∀ ε > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ s ∈ Icc t₀ T, |u s (x - R)| ≤ ε) ∧
      (∀ ε > 0, ∃ t₁ ∈ Ioo (0 : ℝ) T, ∀ s ∈ Ioc (0 : ℝ) t₁, ∀ y ≤ x,
        |u s y - brownianHeatKernel s (y - 0)| ≤ ε) := by
  intro u
  refine ⟨fun t₀ ht₀ ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨R₁, hR₁⟩ := tendsto_movingBoundaryKilledDensity_far_left 0
      (F := fun _ ↦ x) continuousOn_const gluedWienerProcess stdWienerInfinitePi hT (ε / 2)
      (half_pos hε)
    obtain ⟨R₂, hR₂⟩ := tendsto_movingBoundaryKilledDensity_far_left (2 * x)
      (F := fun _ ↦ x) continuousOn_const gluedWienerProcess stdWienerInfinitePi hT (ε / 2)
      (half_pos hε)
    refine ⟨max R₁ R₂, fun R hR s hs ↦ ?_⟩
    have hb1 := (hR₁ R ((le_max_left R₁ R₂).trans hR) s ⟨ht₀.1.trans_le hs.1, hs.2⟩).2
    have hb2 := (hR₂ R ((le_max_right R₁ R₂).trans hR) s ⟨ht₀.1.trans_le hs.1, hs.2⟩).2
    rw [sub_zero] at hb1
    rw [show x - R - 2 * x = -(2 * x - (x - R)) by ring, brownianHeatKernel_neg] at hb2
    have htri := abs_sub (brownianHeatKernel s (x - R)) (brownianHeatKernel s (2 * x - (x - R)))
    rw [abs_of_nonneg (brownianHeatKernel_nonneg _ _),
      abs_of_nonneg (brownianHeatKernel_nonneg _ _)] at htri; linarith
  · let C : ℝ := 2 / (Real.sqrt (2 * Real.pi) * x ^ 2)
    have hC_pos : 0 < C := by positivity
    refine ⟨min (T / 2) ((ε / C) ^ 2), ⟨lt_min (half_pos hT) (pow_pos (div_pos hε hC_pos) 2),
      (min_le_left _ _).trans_lt (half_lt_self hT)⟩, fun s hs y hy ↦ ?_⟩
    have hs_pos : 0 < s := hs.1
    have hexp_le : Real.exp (-(2 * x - y) ^ 2 / (2 * s)) ≤ 2 * s / x ^ 2 := by
      let q : ℝ := (2 * x - y) ^ 2 / (2 * s)
      have h1 : x ^ 2 / (2 * s) ≤ Real.exp q :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.le (by linarith : x ≤ 2 * x - y) 2)
          (by positivity)).trans (by linarith [Real.add_one_le_exp q])
      rw [show -(2 * x - y) ^ 2 / (2 * s) = -q by dsimp [q]; ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos q) (by positivity)]
      simpa [inv_div] using h1
    have hG_bd : brownianHeatKernel s (2 * x - y) ≤ C * Real.sqrt s := by
      rw [brownianHeatKernel_eq_of_pos hs_pos (2 * x - y),
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) s]
      refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq ?_
      dsimp [C]
      have hrs : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hx.ne', hrs, hpi]; rw [Real.sq_sqrt hs_pos.le]
    have hsqrt_le : Real.sqrt s ≤ ε / C := (Real.sqrt_le_sqrt
      (hs.2.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq (div_pos hε hC_pos).le)
    dsimp only [u]; rw [sub_zero, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
    exact hG_bd.trans ((mul_le_mul_of_nonneg_left hsqrt_le hC_pos.le).trans_eq
      (mul_div_cancel₀ ε hC_pos.ne'))

/-- **Method-of-images killed density for `gluedWienerProcess`**: for a constant upper barrier
`x > 0`, positive time `t > 0`, and state `z < x`, `movingBoundaryKilledDensity` under
`stdWienerInfinitePi` equals the dipole kernel
`brownianHeatKernel t z - brownianHeatKernel t (2 * x - z)`. -/
theorem movingBoundaryKilledDensity_const_gluedWienerProcess {x t z : ℝ}
    (hx : 0 < x) (ht : 0 < t) (hz : z < x) :
    movingBoundaryKilledDensity 0 (fun _ ↦ x) gluedWienerProcess stdWienerInfinitePi t z =
      brownianHeatKernel t z - brownianHeatKernel t (2 * x - z) := by
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun s ↦ (measurable_gluedWienerProcess s).stronglyMeasurable
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  let F : ℝ → ℝ := fun _ ↦ x
  let u : ℝ → ℝ → ℝ := fun s y ↦ brownianHeatKernel s y - brownianHeatKernel s (2 * x - y)
  have hu_cont : ContinuousOn (Function.uncurry u)
      {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) T ∧ p.2 ≤ F p.1} := by
    have h1 := continuousOn_brownianHeatKernel
    exact (h1.sub (h1.comp (continuousOn_fst.prodMk
      (continuousOn_const.sub continuousOn_snd)) fun _ hp ↦ hp)).mono fun _ hp ↦ hp.1.1
  have hu_diff : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y < F s,
      DifferentiableAt ℝ (Function.uncurry u) (s, y) := fun s hs y _ ↦ by
    have hmap : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (p.1, 2 * x - p.2)) (s, y) :=
      differentiableAt_fst.prodMk ((differentiableAt_const (2 * x)).sub differentiableAt_snd)
    have h2 : DifferentiableAt ℝ
        ((fun p : ℝ × ℝ ↦ brownianHeatKernel p.1 p.2) ∘ fun p : ℝ × ℝ ↦ (p.1, 2 * x - p.2))
        (s, y) :=
      (differentiableAt_brownianHeatKernel_pair (t := s) (x := 2 * x - y) hs.1).comp (s, y) hmap
    exact (differentiableAt_brownianHeatKernel_pair (t := s) (x := y) hs.1).sub h2
  have hu_space : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y < F s, ContDiffAt ℝ 2 (u s) y := fun s _ _ _ ↦
    ((contDiff_brownianHeatKernel (k := 2) s).contDiffAt).sub
      (((contDiff_brownianHeatKernel (k := 2) s).comp (contDiff_const.sub contDiff_id)).contDiffAt)
  have hu_heat : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y < F s,
      deriv (fun r ↦ u r y) s = (1 / 2 : ℝ) * deriv (deriv (u s)) y := fun s hs y _ ↦ by
    have hdt := deriv_fun_sub (hasDerivAt_brownianHeatKernel_time hs.1 y).differentiableAt
      (hasDerivAt_brownianHeatKernel_time hs.1 (2 * x - y)).differentiableAt
    let g := brownianHeatKernel s
    have hg_cd : ContDiff ℝ 2 g := contDiff_brownianHeatKernel (k := 2) s
    have hg_d1 : Differentiable ℝ g := hg_cd.differentiable (by norm_num)
    have hg_d2 := ((contDiff_succ_iff_deriv.mp hg_cd).2.2).differentiable one_ne_zero
    have hd1 : deriv (u s) = fun w ↦ deriv g w + deriv g (2 * x - w) := funext fun w ↦
      (((hg_d1 w).hasDerivAt.sub (((hg_d1 (2 * x - w)).hasDerivAt.comp w
        ((hasDerivAt_id w).const_sub (2 * x))).congr_deriv (by ring))).deriv).trans
        (sub_neg_eq_add _ _)
    have hd2 : deriv (deriv (u s)) y = deriv (deriv g) y - deriv (deriv g) (2 * x - y) := by
      rw [hd1]; exact (((hg_d2 y).hasDerivAt.add (((hg_d2 (2 * x - y)).hasDerivAt.comp y
        ((hasDerivAt_id y).const_sub (2 * x))).congr_deriv (by ring))).deriv).trans
        (sub_eq_add_neg _ _).symm
    rw [hdt, hd2, brownianHeatKernel_heat_eq hs.1 y, brownianHeatKernel_heat_eq hs.1 (2 * x - y)]
    dsimp only [g]; ring
  obtain ⟨hneg_inf, hinit⟩ := dipole_far_and_init_bounds hx hT
  exact (eq_movingBoundaryKilledDensity_of_heat_eq hW continuous_gluedWienerProcess
    gluedWienerProcess_zero continuous_const hx hT (LipschitzWith.const' (K := 0) x).lipschitzOnWith
    (fun _ _ ↦ differentiableAt_const x) hu_cont hu_diff hu_space hu_heat
    (fun s _ ↦ by dsimp only [u, F]; rw [show 2 * x - x = x by ring, sub_self]) hneg_inf hinit
    t ⟨ht, by dsimp [T]; linarith⟩ z hz).symm

/-- **Expectation of a bounded test function of the gap to an avoided upper barrier**: for `0 < x`,
`0 < t`, and any measurable `h : ℝ → ℝ` bounded on `Ioi 0`, integrating `h (x - W t)` on
`{processRunningMax W t < x}` under `stdWienerInfinitePi` yields the half-line integral against
`killedHalfLineDensity t x`. -/
theorem integral_wiener_avoid_runningMax_eq {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : 0 < t)
    {h : ℝ → ℝ} (hm : Measurable h) (hbdd : ∃ C : ℝ, ∀ y > 0, |h y| ≤ C) :
    (∫ ω, (if x ≤ processRunningMax gluedWienerProcess t ω then 0
           else h (x - gluedWienerProcess t ω)) ∂stdWienerInfinitePi) =
      ∫ y in Ioi 0, killedHalfLineDensity (t : ℝ) x y * h y := by
  obtain ⟨C, hC⟩ := hbdd
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  let F : ℝ → ℝ := fun _ ↦ x
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    fun s ↦ (measurable_gluedWienerProcess s).stronglyMeasurable
  have hτ_eq : movingBoundaryPassageTime 0 F W = levelPassageTime W x := by
    ext ω; simp only [movingBoundaryPassageTime_def, levelPassageTime_def, hittingAfter_def,
      F, zero_add, mem_Ici, sub_nonneg]; congr 2; ext s; simp
  let S : Set (ℕ → C(unitInterval, ℝ)) :=
    {ω | (t : WithTop ℝ≥0) < movingBoundaryPassageTime 0 F W ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_movingBoundaryPassageTime measurable_gluedWienerProcess
      continuous_gluedWienerProcess continuous_const)
  let g : ℝ → ℝ := (Iio x).indicator (fun z ↦ h (x - z))
  have hg_meas : Measurable g :=
    (hm.comp (measurable_const.sub measurable_id)).indicator measurableSet_Iio
  have hg_bdd : ∀ z : ℝ, ‖g z‖ ≤ max C 0 := fun z ↦ by
    dsimp only [g]; rw [Real.norm_eq_abs]
    by_cases hz : z ∈ Iio x
    · rw [indicator_of_mem hz]; exact (hC _ (sub_pos.mpr hz)).trans (le_max_left C 0)
    · rw [indicator_of_notMem hz, abs_zero]; exact le_max_right C 0
  have hind_eq : (fun ω ↦ if x ≤ processRunningMax W t ω then 0 else h (x - W t ω)) =
      S.indicator (fun ω ↦ g (0 + W t ω)) := funext fun ω ↦ by
    have hiff : x ≤ processRunningMax W t ω ↔
        movingBoundaryPassageTime 0 F W ω ≤ (t : WithTop ℝ≥0) :=
      hτ_eq ▸ (levelPassageTime_le_iff_le_processRunningMax
        (continuous_gluedWienerProcess ω) t x).symm
    by_cases hle : x ≤ processRunningMax W t ω
    · rw [ite_eq_left hle, indicator_of_notMem (not_lt.mpr (hiff.mp hle))]
    · have hlt_x : W t ω < x := lt_of_le_of_lt (le_processRunningMax_of_mem_Icc
        (continuous_gluedWienerProcess ω) ⟨bot_le, le_rfl⟩) (not_le.mp hle)
      rw [ite_eq_right hle, indicator_of_mem (not_le.mp (hiff.not.mp hle)), zero_add]
      exact (indicator_of_mem (mem_Iio.mpr hlt_x) (fun z ↦ h (x - z))).symm
  have hX_meas : Measurable (fun ω ↦ 0 + W t ω) := (measurable_gluedWienerProcess t).const_add 0
  have hgW_int : Integrable (fun ω ↦ g (0 + W t ω)) P :=
    Integrable.of_bound (hg_meas.comp hX_meas).aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun _ ↦ hg_bdd _)
  have hsplit_S : ∫ ω, S.indicator (fun ω ↦ g (0 + W t ω)) ω ∂P =
      ∫ ω in S, g (0 + W t ω) ∂P := by
    rw [← integral_add_compl hS_meas (hgW_int.indicator hS_meas),
      setIntegral_congr_fun hS_meas (fun _ hω ↦ indicator_of_mem hω _),
      setIntegral_congr_fun hS_meas.compl (fun _ hω ↦ indicator_of_notMem hω _),
      integral_zero, add_zero]
  let pk : ℝ → ℝ := movingBoundaryKilledDensity 0 F W P (t : ℝ)
  have hpk_int :=
    (integrable_movingBoundaryKilledDensity hW (x₀ := 0) (F := F) continuous_const ht).1
  have hpk_nn := movingBoundaryKilledDensity_nonneg hW continuous_gluedWienerProcess
    gluedWienerProcess_zero (x₀ := 0) (F := F) continuous_const hx ht
  rw [hind_eq, hsplit_S, ← integral_map hX_meas.aemeasurable hg_meas.aestronglyMeasurable,
    map_eval_restrict_movingBoundaryPassageTime_gt hW continuous_gluedWienerProcess
      gluedWienerProcess_zero (x₀ := 0) (F := F) continuous_const hx ht,
    integral_withDensity_ofReal hpk_int.aestronglyMeasurable.aemeasurable
      (Eventually.of_forall hpk_nn)]
  simp only [smul_eq_mul]
  let φ : ℝ → ℝ := (Ioi 0).indicator (fun y ↦ killedHalfLineDensity (t : ℝ) x y * h y)
  have hcongr : (fun z : ℝ ↦ pk z * g z) = fun z ↦ φ (x - z) := funext fun z ↦ by
    by_cases hz : z < x
    · dsimp only [g, φ, pk, F, W, P]
      rw [indicator_of_mem (mem_Iio.mpr hz), indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr hz)),
        movingBoundaryKilledDensity_const_gluedWienerProcess hx (NNReal.coe_pos.mpr ht) hz,
        killedHalfLineDensity_def, show x - (x - z) = z by ring,
        show x + (x - z) = 2 * x - z by ring]
    · dsimp only [g, φ]; rw [indicator_of_notMem hz, mul_zero,
        indicator_of_notMem (fun hpos ↦ hz (sub_pos.mp hpos))]
  rw [hcongr, integral_sub_left_eq_self φ volume x, integral_indicator measurableSet_Ioi]

end WienerIdentification

/-! ### 3. Laplace Transform of `brownianHeatKernel` and Fubini Resolvent Bridge -/

section LaplaceAndFubini

private lemma exp_mul_inv_sqrt_two_pi_eq {lam t : ℝ} (ht : 0 < t) :
    lam * Real.exp (-(lam * t)) * (Real.sqrt (2 * Real.pi * t))⁻¹ =
      (lam / Real.sqrt (2 * Real.pi)) * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(lam * t))) := by
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) t, mul_inv,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  ring

/-- `L¹` integrability of `t ↦ lam * exp(-(lam * t)) * brownianHeatKernel t z` on `Ioi 0` for
`0 < lam` and all `z : ℝ`. -/
theorem integrableOn_exp_mul_brownianHeatKernel {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    IntegrableOn (fun t ↦ lam * Real.exp (-(lam * t)) * brownianHeatKernel t z) (Ioi 0) := by
  have hrpow_int : IntegrableOn
      (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(lam * t))) (Ioi 0) := by
    by_contra hni
    have h0 := integral_undef hni
    rw [integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hlam] at h0
    exact (mul_pos (rpow_pos_of_pos (div_pos one_pos hlam) _)
      (Real.Gamma_pos_of_pos (by norm_num))).ne' h0
  refine (hrpow_int.const_mul (lam / Real.sqrt (2 * Real.pi))).mono'
    ((((measurable_const.mul (measurable_id.const_mul lam).neg.exp).mul
      (measurable_uncurry_brownianHeatKernel.comp
        (measurable_id.prodMk measurable_const)))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _))
    (brownianHeatKernel_nonneg _ _)), ← exp_mul_inv_sqrt_two_pi_eq ht]
  exact mul_le_mul_of_nonneg_left (brownianHeatKernel_le_of_pos ht z) (by positivity)

/-- **Exponential Laplace transform of the 1D Brownian heat kernel**: for `0 < lam` and all
`z : ℝ`, `∫ t in Ioi 0, lam * exp(-(lam * t)) * brownianHeatKernel t z` equals
`(√(2 lam) / 2) * exp(-√(2 lam) |z|)`. -/
theorem laplace_brownianHeatKernel {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    (∫ t in Ioi 0, lam * Real.exp (-(lam * t)) * brownianHeatKernel t z) =
      (Real.sqrt (2 * lam) / 2) * Real.exp (-Real.sqrt (2 * lam) * |z|) := by
  let α : ℝ := Real.sqrt (2 * lam)
  have hα : 0 < α := Real.sqrt_pos.mpr (mul_pos two_pos hlam)
  have hα_sq : α ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  rcases eq_or_ne z 0 with rfl | hz
  · have hcongr : EqOn (fun t : ℝ ↦ lam * Real.exp (-(lam * t)) * brownianHeatKernel t 0)
        (fun t : ℝ ↦ (lam / Real.sqrt (2 * Real.pi)) *
          (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(lam * t)))) (Ioi 0) := fun t (ht : 0 < t) ↦ by
      dsimp only
      rw [brownianHeatKernel_eq_of_pos ht 0, sq, mul_zero, neg_zero, zero_div, Real.exp_zero,
        mul_one, exp_mul_inv_sqrt_two_pi_eq ht]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hlam,
      Real.Gamma_one_half_eq, abs_zero, mul_zero, Real.exp_zero, mul_one,
      div_rpow zero_le_one hlam.le, one_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul two_pos.le Real.pi, Real.sqrt_mul two_pos.le lam]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hrl : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    field_simp [hpi, h2, hrl]
    rw [Real.sq_sqrt hlam.le, Real.sq_sqrt two_pos.le]; ring
  · let a : ℝ := |z|
    have ha : 0 < a := abs_pos.mpr hz
    let μ : ℝ := a / α
    have hμ : 0 < μ := div_pos ha hα
    have hs : 0 < a ^ 2 := pow_pos ha 2
    have hmean_Ioi : ∫ t in Ioi 0, t * inverseGaussianPDFReal μ (a ^ 2) t = μ := by
      have h1 := integral_id_inverseGaussianMeasure hμ hs
      rw [inverseGaussianMeasure_eq_withDensity, funext (inverseGaussianPDF_eq_ofReal μ (a ^ 2)),
        integral_withDensity_ofReal (measurable_inverseGaussianPDFReal μ (a ^ 2)).aemeasurable
          (Eventually.of_forall (inverseGaussianPDFReal_nonneg μ (a ^ 2)))] at h1
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
        rw [inverseGaussianPDFReal_of_nonpos (not_lt.mp ht), mul_zero]).trans
        (by simpa only [id_eq, smul_eq_mul, mul_comm] using h1)
    have hident : EqOn (fun t : ℝ ↦ lam * Real.exp (-(lam * t)) * brownianHeatKernel t z)
        (fun t : ℝ ↦ (lam / a * Real.exp (-α * a)) * (t * inverseGaussianPDFReal μ (a ^ 2) t))
        (Ioi 0) := fun t (ht : 0 < t) ↦ by
      dsimp only; rw [brownianHeatKernel_eq_of_pos ht z, inverseGaussianPDFReal_of_pos hμ hs ht]
      have hrad : Real.sqrt (a ^ 2 / (2 * Real.pi * t ^ 3)) =
          a / (Real.sqrt (2 * Real.pi * t) * t) := by
        rw [show a ^ 2 / (2 * Real.pi * t ^ 3) =
          a ^ 2 / (Real.sqrt (2 * Real.pi * t) * t) ^ 2 by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
          Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le, Real.sqrt_sq (by positivity)]
      have hexp_eq : -(a ^ 2 * (t - μ) ^ 2) / (2 * μ ^ 2 * t) =
          α * a + (-(lam * t) + (-z ^ 2 / (2 * t))) := by
        have hμ_sq : μ ^ 2 = a ^ 2 / (2 * lam) := by dsimp [μ]; rw [div_pow, hα_sq]
        have hμ_lin : a ^ 2 * μ = a ^ 3 / α := by dsimp [μ]; ring
        rw [show -(a ^ 2 * (t - μ) ^ 2) / (2 * μ ^ 2 * t) =
          -(a ^ 2 * t ^ 2 - 2 * (a ^ 3 / α) * t + a ^ 2 * (a ^ 2 / (2 * lam))) /
            (2 * (a ^ 2 / (2 * lam)) * t) by rw [← hμ_lin, ← hμ_sq]; ring, ← sq_abs z, ← hα_sq]
        field_simp [ha.ne', hlam.ne', ht.ne', hα.ne']; linear_combination -t ^ 2 * hα_sq
      rw [hrad, hexp_eq, Real.exp_add, Real.exp_add]
      have hexp_c : Real.exp (-α * a) * Real.exp (α * a) = 1 := by
        rw [← Real.exp_add, show -α * a + α * a = 0 by ring, Real.exp_zero]
      have hrt_ne : Real.sqrt (2 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hfrac : lam * (Real.sqrt (2 * Real.pi * t))⁻¹ =
          (lam / a) * (Real.exp (-α * a) * Real.exp (α * a)) *
            (t * (a / (Real.sqrt (2 * Real.pi * t) * t))) := by
        rw [hexp_c, mul_one]; field_simp [ha.ne', ht.ne', hrt_ne]
      linear_combination Real.exp (-(lam * t)) * Real.exp (-z ^ 2 / (2 * t)) * hfrac
    rw [setIntegral_congr_fun measurableSet_Ioi hident, integral_const_mul, hmean_Ioi]
    dsimp only [μ, a, α]
    have hcoef : lam / |z| * (|z| / Real.sqrt (2 * lam)) = Real.sqrt (2 * lam) / 2 := by
      have hsq : Real.sqrt (2 * lam) ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
      field_simp [ha.ne', hα.ne']; rw [show lam * 2 = 2 * lam by ring]; linear_combination -hsq
    linear_combination Real.exp (-Real.sqrt (2 * lam) * |z|) * hcoef

private lemma setIntegral_exp_killedHalfLineDensity_eq_green {lam x B : ℝ}
    (hlam : 0 < lam) (hx : 0 < x) (hB : 0 ≤ B) {h : ℝ → ℝ} (hm : Measurable h)
    (hC : ∀ y > 0, |h y| ≤ B) :
    (∫ t in Ioi 0, lam * Real.exp (-(lam * t)) *
        ∫ y in Ioi 0, killedHalfLineDensity t x y * h y) =
      ∫ y in Ioi 0, killedHalfLineGreen lam x y * h y := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let Ψ : ℝ × ℝ → ℝ := fun q ↦
    lam * Real.exp (-(lam * q.1)) * killedHalfLineDensity q.1 x q.2 * h q.2
  have hΨ_meas : Measurable Ψ := (((measurable_const.mul (measurable_fst.const_mul lam).neg.exp).mul
    ((measurable_uncurry_brownianHeatKernel.comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd))).sub
      (measurable_uncurry_brownianHeatKernel.comp
        (measurable_fst.prodMk (measurable_const.add measurable_snd))))).mul
    (hm.comp measurable_snd))
  have hpt_bound {t y : ℝ} (hy : 0 < y) :
      ‖Ψ (t, y)‖ ≤ (lam * Real.exp (-(lam * t)) * B) * brownianHeatKernel t (x - y) := by
    dsimp only [Ψ]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _)),
      abs_of_nonneg (killedHalfLineDensity_nonneg t hx.le hy.le)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (killedHalfLineDensity_le_brownianHeatKernel t x y)
      (mul_nonneg hlam.le (Real.exp_nonneg _))) (hC y hy) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _))
        (brownianHeatKernel_nonneg _ _))).trans_eq (by ring)
  have hslice_int {t : ℝ} (ht : 0 < t) : Integrable (fun y ↦ Ψ (t, y)) ν :=
    (((integrable_brownianHeatKernel ht).comp_sub_left x).integrableOn.const_mul
      (lam * Real.exp (-(lam * t)) * B)).mono'
      (hΨ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy ↦ hpt_bound hy)
  have hΨ_int : Integrable Ψ (ν.prod ν) := by
    refine (integrable_prod_iff hΨ_meas.aestronglyMeasurable).mpr
      ⟨(ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ hslice_int ht, ?_⟩
    have hexp_int : Integrable (fun t : ℝ ↦ lam * B * Real.exp (-(lam * t))) ν := by
      simpa only [neg_mul] using (exp_neg_integrableOn_Ioi 0 hlam).const_mul (lam * B)
    refine hexp_int.mono'
      (hΨ_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (integral_mono_ae (hslice_int ht).norm
      (((integrable_brownianHeatKernel ht).comp_sub_left x).integrableOn.const_mul _)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy ↦ hpt_bound hy)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (setIntegral_le_integral
      ((integrable_brownianHeatKernel ht).comp_sub_left x)
      (Eventually.of_forall fun _ ↦ brownianHeatKernel_nonneg _ _))
      (mul_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _)) hB)).trans_eq
      (by rw [integral_sub_left_eq_self _ volume x, integral_brownianHeatKernel ht, mul_one]; ring)
  have hlhs_swap : (∫ t in Ioi 0, lam * Real.exp (-(lam * t)) *
        ∫ y in Ioi 0, killedHalfLineDensity t x y * h y) = ∫ y, (∫ t, Ψ (t, y) ∂ν) ∂ν :=
    (integral_congr_ae (Eventually.of_forall fun t ↦ (integral_const_mul _ _).symm.trans
      (integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp [Ψ]; ring)))).trans
      (integral_integral_swap hΨ_int)
  rw [hlhs_swap]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have heq_t : (fun t : ℝ ↦ Ψ (t, y)) = fun t ↦
      (lam * Real.exp (-(lam * t)) * brownianHeatKernel t (x - y) -
        lam * Real.exp (-(lam * t)) * brownianHeatKernel t (x + y)) * h y :=
    funext fun t ↦ by dsimp [Ψ, killedHalfLineDensity]; ring
  rw [heq_t, integral_mul_const, integral_sub
    (integrableOn_exp_mul_brownianHeatKernel hlam (x - y))
    (integrableOn_exp_mul_brownianHeatKernel hlam (x + y)),
    laplace_brownianHeatKernel hlam (x - y), laplace_brownianHeatKernel hlam (x + y),
    abs_of_pos (add_pos hx hy), killedHalfLineGreen_def]; ring

/-- **Key Bridge Theorem 1 (Exponentially stopped Fubini resolvent identity)**: for `0 < lam`,
`0 < x`, and any measurable `h : ℝ → ℝ` bounded on `Ioi 0`, integrating `h (x - W_T)` on the
running-maximum avoidance event `{0 < T ∧ processRunningMax W T < x}` under the product measure
`(expMeasure lam).prod stdWienerInfinitePi` equals
`∫ y in Ioi 0, killedHalfLineGreen lam x y * h y`. -/
theorem integral_exp_prod_wiener_avoid_runningMax {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x)
    {h : ℝ → ℝ} (hm : Measurable h) (hbdd : ∃ C : ℝ, ∀ y > 0, |h y| ≤ C) :
    (∫ p : ℝ × (ℕ → C(unitInterval, ℝ)),
        (if p.1 ≤ 0 ∨ x ≤ processRunningMax gluedWienerProcess (Real.toNNReal p.1) p.2 then 0
         else h (x - gluedWienerProcess (Real.toNNReal p.1) p.2))
        ∂((expMeasure lam).prod stdWienerInfinitePi)) =
      ∫ y in Ioi 0, killedHalfLineGreen lam x y * h y := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  obtain ⟨C, hC⟩ := hbdd
  let B : ℝ := max C 0
  have hB_nn : 0 ≤ B := le_max_right C 0
  let W := gluedWienerProcess
  let P := stdWienerInfinitePi
  let Φ : ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ := fun p ↦
    if p.1 ≤ 0 ∨ x ≤ processRunningMax W (Real.toNNReal p.1) p.2 then 0
    else h (x - W (Real.toNNReal p.1) p.2)
  have hW_joint := (measurable_uncurry_of_continuous_of_measurable continuous_gluedWienerProcess
    measurable_gluedWienerProcess).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let E : Set (ℝ × (ℕ → C(unitInterval, ℝ))) :=
    {p | 0 < p.1 ∧ (Real.toNNReal p.1 : WithTop ℝ≥0) < levelPassageTime W x p.2}
  have hcoe_meas : Measurable (fun r : ℝ≥0 ↦ (r : WithTop ℝ≥0)) :=
    measurable_of_Iic fun a ↦ by
      cases a with
      | top => rw [Iic_top]; exact MeasurableSet.univ
      | coe b =>
        rw [show (fun r : ℝ≥0 ↦ (r : WithTop ℝ≥0)) ⁻¹' Iic (b : WithTop ℝ≥0) = Iic b from
          Set.ext fun _ ↦ WithTop.coe_le_coe]
        exact measurableSet_Iic
  have hE_meas : MeasurableSet E := (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (hcoe_meas.comp (measurable_real_toNNReal.comp measurable_fst))
      ((measurable_levelPassageTime measurable_gluedWienerProcess
        continuous_gluedWienerProcess x).comp measurable_snd))
  have hΦ_eq_ind : Φ = E.indicator (fun p ↦ h (x - W (Real.toNNReal p.1) p.2)) := funext fun p ↦ by
    have hiff := (levelPassageTime_le_iff_le_processRunningMax
      (continuous_gluedWienerProcess p.2) (Real.toNNReal p.1) x).symm
    by_cases hcond : p.1 ≤ 0 ∨ x ≤ processRunningMax W (Real.toNNReal p.1) p.2
    · have hnotE : p ∉ E := fun ⟨hp1, hp2⟩ ↦
        hcond.elim hp1.not_ge fun h2 ↦ hp2.not_ge (hiff.mp h2)
      dsimp only [Φ]; rw [ite_eq_left hcond, indicator_of_notMem hnotE]
    · have hcond' := hcond; push Not at hcond'
      have hmE : p ∈ E := ⟨hcond'.1, not_le.mp (hiff.not.mp hcond'.2.not_ge)⟩
      dsimp only [Φ]; rw [ite_eq_right hcond, indicator_of_mem hmE]
  have hΦ_meas : Measurable Φ :=
    hΦ_eq_ind ▸ (hm.comp (measurable_const.sub hW_joint)).indicator hE_meas
  have hΦ_int : Integrable Φ ((expMeasure lam).prod P) :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable B (Eventually.of_forall fun p ↦ by
      dsimp only [Φ]; split_ifs with hcond
      · simpa using hB_nn
      · push Not at hcond; rw [Real.norm_eq_abs]
        exact (hC _ (sub_pos.mpr (lt_of_le_of_lt (le_processRunningMax_of_mem_Icc
          (continuous_gluedWienerProcess p.2) ⟨bot_le, le_rfl⟩) hcond.2))).trans
          (le_max_left C 0))
  change ∫ p, Φ p ∂((expMeasure lam).prod P) = _
  rw [integral_prod _ hΦ_int, show expMeasure lam = volume.withDensity
      (fun t ↦ ENNReal.ofReal (exponentialPDFReal lam t)) from rfl,
    integral_withDensity_ofReal (measurable_exponentialPDFReal lam).aemeasurable
      (Eventually.of_forall (exponentialPDFReal_nonneg hlam))]
  have hslice_eq : (fun t : ℝ ↦ exponentialPDFReal lam t • ∫ ω, Φ (t, ω) ∂P) =
      (Ioi (0 : ℝ)).indicator (fun t ↦ lam * Real.exp (-(lam * t)) *
        ∫ y in Ioi 0, killedHalfLineDensity t x y * h y) := funext fun t ↦ by
    simp only [smul_eq_mul]
    rcases le_or_gt t 0 with ht | ht
    · rw [show ∫ ω, Φ (t, ω) ∂P = 0 by dsimp [Φ]; simp [ht], mul_zero,
        indicator_of_notMem (not_lt.mpr ht)]
    · have hpdf_pos : exponentialPDFReal lam t = lam * Real.exp (-(lam * t)) := by
        have h1 := congrArg ENNReal.toReal (exponentialPDF_of_nonneg (r := lam) ht.le)
        rwa [exponentialPDF, ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hlam t),
          ENNReal.toReal_ofReal (by positivity)] at h1
      have hcongr : (fun ω ↦ Φ (t, ω)) =
          fun ω ↦ if x ≤ processRunningMax W (Real.toNNReal t) ω then 0
            else h (x - W (Real.toNNReal t) ω) := funext fun _ ↦ by dsimp [Φ]; simp [ht.not_ge]
      rw [hpdf_pos, hcongr,
        integral_wiener_avoid_runningMax_eq hx (Real.toNNReal_pos.mpr ht) hm ⟨C, hC⟩,
        Real.coe_toNNReal t ht.le, indicator_of_mem ht]
  rw [hslice_eq, integral_indicator measurableSet_Ioi]
  exact setIntegral_exp_killedHalfLineDensity_eq_green hlam hx hB_nn hm
    fun y hy ↦ (hC y hy).trans (le_max_left C 0)

end LaplaceAndFubini

/-! ### 4. Two-Step Fundamental Theorem of Calculus Green Bootstrap -/

section GreenBootstrap

private def greenGlobalExt (α C₀ : ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (α / 2) * Real.exp (-α * x) * (∫ y in 0..x, (Real.exp (α * y) - Real.exp (-α * y)) * q y) +
    (α / 2) * (Real.exp (α * x) - Real.exp (-α * x)) * (C₀ - ∫ y in 0..x, Real.exp (-α * y) * q y)

private lemma contDiff_and_deriv_greenGlobalExt {lam C₀ : ℝ} (hlam : 0 < lam)
    {q : ℝ → ℝ} (hq_cont : Continuous q) :
    let α := Real.sqrt (2 * lam)
    let R := greenGlobalExt α C₀ q
    ContDiff ℝ 2 R ∧ ∀ x : ℝ, iteratedDeriv 2 R x = 2 * lam * (R x - q x) := by
  intro α R
  have hα_sq : α ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  let J₁ : ℝ → ℝ := fun x ↦ ∫ y in 0..x, (Real.exp (α * y) - Real.exp (-α * y)) * q y
  let J₂ : ℝ → ℝ := fun x ↦ ∫ y in 0..x, Real.exp (-α * y) * q y
  let R₁ : ℝ → ℝ := fun x ↦
    -(α ^ 2 / 2) * Real.exp (-α * x) * J₁ x +
      (α ^ 2 / 2) * (Real.exp (α * x) + Real.exp (-α * x)) * (C₀ - J₂ x)
  have hexp_d : ∀ c x : ℝ, HasDerivAt (fun z ↦ Real.exp (c * z)) (c * Real.exp (c * x)) x :=
    fun c x ↦ by simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp
  have hJ_d : ∀ {w : ℝ → ℝ}, Continuous w →
      ∀ x : ℝ, HasDerivAt (fun x ↦ ∫ y in 0..x, w y * q y) (w x * q x) x := fun hw x ↦ by
    have hc := hw.mul hq_cont
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hJ₁_d : ∀ x : ℝ, HasDerivAt J₁ ((Real.exp (α * x) - Real.exp (-α * x)) * q x) x :=
    hJ_d (by fun_prop : Continuous fun y ↦ Real.exp (α * y) - Real.exp (-α * y))
  have hJ₂_d : ∀ x : ℝ, HasDerivAt J₂ (Real.exp (-α * x) * q x) x :=
    hJ_d (by fun_prop : Continuous fun y ↦ Real.exp (-α * y))
  have hR_deriv : ∀ x : ℝ, HasDerivAt R (R₁ x) x := fun x ↦ by
    refine ((((hexp_d (-α) x).const_mul (α / 2)).mul (hJ₁_d x)).add
      ((((hexp_d α x).sub (hexp_d (-α) x)).const_mul (α / 2)).mul
        ((hJ₂_d x).const_sub C₀))).congr_deriv ?_
    simp only [Pi.sub_apply, R₁, neg_mul]; ring
  have hR₁_deriv : ∀ x : ℝ, HasDerivAt R₁ (2 * lam * (R x - q x)) x := fun x ↦ by
    refine ((((hexp_d (-α) x).const_mul (-(α ^ 2 / 2))).mul (hJ₁_d x)).add
      ((((hexp_d α x).add (hexp_d (-α) x)).const_mul (α ^ 2 / 2)).mul
        ((hJ₂_d x).const_sub C₀))).congr_deriv ?_
    have hexp_prod : Real.exp (-(α * x)) * Real.exp (α * x) = 1 := by
      rw [← Real.exp_add, show -(α * x) + α * x = 0 by ring, Real.exp_zero]
    have hR_eq : R x = (α / 2) * Real.exp (-α * x) * J₁ x +
        (α / 2) * (Real.exp (α * x) - Real.exp (-α * x)) * (C₀ - J₂ x) := rfl
    rw [← hα_sq, hR_eq]; simp only [Pi.add_apply, neg_mul]
    linear_combination -α ^ 2 * q x * hexp_prod
  have hR_diff : Differentiable ℝ R := fun x ↦ (hR_deriv x).differentiableAt
  have hderiv_R : deriv R = R₁ := funext fun x ↦ (hR_deriv x).deriv
  have hR₁_diff : Differentiable ℝ R₁ := fun x ↦ (hR₁_deriv x).differentiableAt
  have hderiv_R₁ : deriv R₁ = fun x ↦ 2 * lam * (R x - q x) := funext fun x ↦ (hR₁_deriv x).deriv
  have hR₁_cd : ContDiff ℝ 1 R₁ := contDiff_one_iff_deriv.mpr
    ⟨hR₁_diff, hderiv_R₁ ▸ (continuous_const.mul (hR_diff.continuous.sub hq_cont))⟩
  have hR_cd : ContDiff ℝ 2 R := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hR_diff, by simp, hderiv_R ▸ hR₁_cd⟩
  exact ⟨hR_cd, fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_R, hderiv_R₁]⟩

/-- **Key Bridge Theorem 2 (Green-integral regularity bootstrap and stationary ODE)**: if `0 < lam`,
`p : ℝ → ℝ` is measurable with `p 0 = 0` and `p y ∈ [0, 1]` for `y > 0`, `G` is continuous on
`[0, 1]`, and `p x = ∫ y in Ioi 0, killedHalfLineGreen lam x y * G (p y)` for all `x > 0`, then
`p` is `C²` on `[0, ∞)` and satisfies
`0 = (1 / 2) * iteratedDerivWithin 2 p (Ici 0) x + lam * (G (p x) - p x)` for all `x ∈ Ici 0`. -/
theorem contDiffOn_and_stationary_ode_of_green_integral {lam : ℝ} (hlam : 0 < lam)
    {p G : ℝ → ℝ} (hp0 : p 0 = 0) (hpm : Measurable p)
    (hp_mem : ∀ y > 0, p y ∈ Icc 0 1) (hG : ContinuousOn G (Icc 0 1))
    (heq : ∀ x > 0, p x = ∫ y in Ioi 0, killedHalfLineGreen lam x y * G (p y)) :
    ContDiffOn ℝ 2 p (Ici 0) ∧
      ∀ x ∈ Ici 0,
        0 = (1 / 2 : ℝ) * iteratedDerivWithin 2 p (Ici 0) x + lam * (G (p x) - p x) := by
  let α : ℝ := Real.sqrt (2 * lam)
  let G_ext : ℝ → ℝ := fun u ↦ G (Set.projIcc 0 1 zero_le_one u)
  have hG_ext_cont : Continuous G_ext :=
    hG.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun u ↦ (Set.projIcc 0 1 zero_le_one u).2
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  let M : ℝ := max M₀ 0
  let f : ℝ → ℝ := fun y ↦ G_ext (p y)
  have hf_meas : Measurable f := hG_ext_cont.measurable.comp hpm
  have hf_bdd : ∀ y : ℝ, |f y| ≤ M := fun y ↦
    (hM₀ (Set.projIcc 0 1 zero_le_one (p y)) (Set.projIcc 0 1 zero_le_one (p y)).2).trans
      (le_max_left M₀ 0)
  have hf_eq : ∀ y ∈ Ici (0 : ℝ), f y = G (p y) := fun y hy ↦ by
    have hmem : p y ∈ Icc (0 : ℝ) 1 := by
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy_pos
      · rw [hp0]; exact ⟨le_rfl, zero_le_one⟩
      · exact hp_mem y hy_pos
    dsimp only [f, G_ext]; rw [Set.projIcc_of_mem zero_le_one hmem]
  let C₀ : ℝ := ∫ y in Ioi 0, Real.exp (-α * y) * f y
  have hp_split : EqOn p (greenGlobalExt α C₀ f) (Ici 0) := fun x hx ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
    · simp [hp0, greenGlobalExt]
    · rw [heq x hx_pos, setIntegral_congr_fun measurableSet_Ioi
        (g := fun y ↦ killedHalfLineGreen lam x y * f y)
        (fun y (hy : 0 < y) ↦ by dsimp only; rw [hf_eq y hy.le])]
      exact setIntegral_killedHalfLineGreen_mul_split hlam hx_pos.le hf_meas hf_bdd
  have hivl_mul : ∀ {w : ℝ → ℝ}, Continuous w → ∀ a b : ℝ,
      IntervalIntegrable (fun y ↦ w y * f y) volume a b := fun {w} hw a b ↦ by
    rw [intervalIntegrable_iff]
    obtain ⟨Cw, hCw⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
      hw.continuousOn
    refine (integrableOn_const (C := max Cw 0 * M)
      (hs := (measure_Ioc_lt_top (μ := volume) (a := min a b) (b := max a b)).ne)).mono'
      ((hw.measurable.mul hf_meas).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hCw y (Ioc_subset_Icc_self hy)).trans (le_max_left Cw 0)) (hf_bdd y)
      (abs_nonneg _) (le_max_right Cw 0)
  have hp_cont : ContinuousOn p (Ici 0) := by
    have hp1 := intervalIntegral.continuous_primitive
      (hivl_mul (by fun_prop : Continuous fun y ↦ Real.exp (α * y) - Real.exp (-α * y))) 0
    have hp2 := intervalIntegral.continuous_primitive
      (hivl_mul (by fun_prop : Continuous fun y ↦ Real.exp (-α * y))) 0
    have hglob : Continuous (greenGlobalExt α C₀ f) := by unfold greenGlobalExt; fun_prop
    exact hglob.continuousOn.congr hp_split
  let q : ℝ → ℝ := fun y ↦ G_ext (p (max 0 y))
  have hq_cont : Continuous q := hG_ext_cont.comp
    (hp_cont.comp_continuous (continuous_const.max continuous_id) fun y ↦ le_max_left 0 y)
  have hq_eq_f : ∀ y ∈ Ici (0 : ℝ), q y = f y := fun y hy ↦ by
    dsimp only [q, f]; rw [max_eq_right (mem_Ici.mp hy)]
  let R := greenGlobalExt α C₀ q
  have hpR : EqOn p R (Ici 0) := fun x hx ↦ by
    rw [hp_split hx]; dsimp only [R, greenGlobalExt]
    have hsub : uIoc 0 x ⊆ Ici 0 := by
      rw [uIoc_of_le (mem_Ici.mp hx)]; exact fun _ hy ↦ hy.1.le
    have hj1 : (∫ y in 0..x, (Real.exp (α * y) - Real.exp (-α * y)) * f y) =
        ∫ y in 0..x, (Real.exp (α * y) - Real.exp (-α * y)) * q y :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy ↦ by
        rw [hq_eq_f y (hsub hy)])
    have hj2 : (∫ y in 0..x, Real.exp (-α * y) * f y) = ∫ y in 0..x, Real.exp (-α * y) * q y :=
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun y hy ↦ by
        rw [hq_eq_f y (hsub hy)])
    rw [hj1, hj2]
  obtain ⟨hR_cd, hR_ode⟩ := contDiff_and_deriv_greenGlobalExt (C₀ := C₀) hlam hq_cont
  refine ⟨hR_cd.contDiffOn.congr hpR, fun x hx ↦ ?_⟩
  have hRx : greenGlobalExt (Real.sqrt (2 * lam)) C₀ q x = p x := (hpR hx).symm
  rw [iteratedDerivWithin_congr hpR hx,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hR_cd.contDiffAt hx,
    hR_ode x, hRx, hq_eq_f x hx, hf_eq x hx]
  ring

end GreenBootstrap

/-! ### 5. Domain-Authentic Non-Vacuity Benchmark Witness -/

section Witness

/-- **Non-vacuity benchmark witness for the killed half-line resolvent and Green ODE bootstrap**:
on the nontrivial Wiener space `ℕ → C(unitInterval, ℝ)` at rate `lam = 1`, the constant source
`G ≡ 1` produces `u(x) = 1 - exp(-√2 * x)` (`x ≥ 0`), matching both the exponentially stopped
Wiener survival probability on `(expMeasure 1).prod stdWienerInfinitePi` and the classical `C²`
stationary equation `0 = (1 / 2) u''(x) + (1 - u(x))` on `Ici 0`. -/
private theorem exists_killedHalfLineGreen_constant_source_witness :
    let u : ℝ → ℝ := fun x ↦ 1 - Real.exp (-Real.sqrt 2 * max 0 x)
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      (∀ x ≥ 0, ∫ y in Ioi 0, killedHalfLineGreen 1 x y = u x) ∧
      (∀ x > 0, (∫ p : ℝ × (ℕ → C(unitInterval, ℝ)),
          (if p.1 ≤ 0 ∨ x ≤ processRunningMax gluedWienerProcess (Real.toNNReal p.1) p.2 then 0
           else (1 : ℝ)) ∂((expMeasure 1).prod stdWienerInfinitePi)) = u x) ∧
      ContDiffOn ℝ 2 u (Ici 0) ∧
      (∀ x ∈ Ici 0, 0 = (1 / 2 : ℝ) * iteratedDerivWithin 2 u (Ici 0) x + (1 - u x)) := by
  intro u
  have hu_nn : ∀ x ≥ 0, u x = 1 - Real.exp (-Real.sqrt 2 * x) := fun x hx ↦ by
    dsimp only [u]; rw [max_eq_right hx]
  have hu_int : ∀ x ≥ 0, ∫ y in Ioi 0, killedHalfLineGreen 1 x y = u x := fun x hx ↦ by
    simpa [hu_nn x hx] using setIntegral_killedHalfLineGreen_Ioi one_pos hx
  have hu_mem : ∀ y > 0, u y ∈ Icc 0 1 := fun y hy ↦ by
    rw [hu_nn y hy.le]
    have hexp_le : Real.exp (-Real.sqrt 2 * y) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hy.le)
    exact ⟨by linarith, by linarith [Real.exp_pos (-Real.sqrt 2 * y)]⟩
  have hu_boot := contDiffOn_and_stationary_ode_of_green_integral (lam := 1) one_pos
    (p := u) (G := fun _ ↦ 1) (by simp [u]) (by dsimp [u]; fun_prop) hu_mem continuousOn_const
    (fun x hx ↦ by simpa [mul_one] using (hu_int x hx.le).symm)
  refine ⟨inferInstance, hu_int, fun x hx ↦ ?_, hu_boot.1, fun x hx ↦ by simpa using hu_boot.2 x hx⟩
  rw [integral_exp_prod_wiener_avoid_runningMax one_pos hx measurable_const
    ⟨1, fun _ _ ↦ by norm_num⟩]; simpa [mul_one] using hu_int x hx.le

end Witness

end PaperLib.ProbabilityTheory

end
