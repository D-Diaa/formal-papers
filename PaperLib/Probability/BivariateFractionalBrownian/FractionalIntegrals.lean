module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.CosinePower
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fractional Harmonic and Laplace-Gamma Integrals

Improper half-line Laplace–Gamma, fractional trigonometric, Frullani, and triple-difference sine
integrals needed for harmonizable and moving-average covariance representations of fractional and
bivariate fractional Brownian motions.

## Main declarations

- `ProbabilityTheory.integral_rpow_mul_cexp_neg_Ioi`: complex Laplace transform of `u ^ β` on
  `(0, ∞)` for `β > -1` and `Re z > 0`.
- `ProbabilityTheory.integral_one_sub_cos_mul_rpow_Ioi`: power-weighted cosine difference integral
  `∫ y in Ioi 0, (1 - cos y) * y ^ (-(p + 1))` for `0 < p < 2`.
- `ProbabilityTheory.integral_sin_mul_rpow_Ioi`: power-weighted sine integral
  `∫ y in Ioi 0, sin y * y ^ (-(p + 1))` for `0 < p < 1`.
- `ProbabilityTheory.integral_sin_sub_mul_rpow_Ioi`: compensated power-weighted sine integral
  `∫ y in Ioi 0, (sin y - y) * y ^ (-(p + 1))` for `1 < p < 2`.
- `ProbabilityTheory.integral_sin_sub_frullani_Ioi`: Frullani sine integral
  `∫ y in Ioi 0, (sin (a * y) - a * sin y) / y ^ 2 = -a * log a` for `a > 0`.
- `ProbabilityTheory.integrableOn_one_sub_cos_mul_rpow_Ioi` and
  `ProbabilityTheory.integral_one_sub_cos_mul_rpow_scaling`: integrability and positive-frequency
  scaling of the power-weighted cosine difference kernel for `0 < p < 2`.
- `ProbabilityTheory.integrableOn_sin_triple_mul_rpow_Ioi`,
  `ProbabilityTheory.integral_sin_triple_mul_rpow_Ioi`, and
  `ProbabilityTheory.integral_sin_triple_div_sq_Ioi`: integrability and closed-form evaluation of
  the triple-difference sine integral across `0 < p < 2`, including the logarithmic case `p = 1`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Complex Laplace–Gamma Integral -/

private lemma continuousAt_ofReal_cpow_const {u : ℝ} (hu : 0 < u) (β : ℂ) :
    ContinuousAt (fun v : ℝ ↦ (v : ℂ) ^ β) u :=
  ((differentiableAt_id (x := (u : ℂ))).cpow_const
    (Complex.ofReal_mem_slitPlane.2 hu)).continuousAt.comp
    (Complex.continuous_ofReal.continuousAt (x := u))

private lemma aestronglyMeasurable_cpow_mul_cexp_neg_Ioi (β : ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ (β : ℂ) * Complex.exp (-z * u))
      (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
  have hexp : ContinuousAt (fun v : ℝ ↦ Complex.exp (-z * v)) u :=
    Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
  exact ((continuousAt_ofReal_cpow_const hu (β : ℂ)).mul hexp).continuousWithinAt

private lemma integrableOn_cpow_mul_cexp_neg_Ioi {β : ℝ} (hβ : -1 < β) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (β : ℂ) * Complex.exp (-z * u)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ u ^ β * Real.exp (-(z.re * u))) (Set.Ioi 0) := by
    simpa only [add_sub_cancel_right] using
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := β + 1) (r := z.re) (by linarith) hz
  refine hdom.mono' (aestronglyMeasurable_cpow_mul_cexp_neg_Ioi β z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hre : (-z * (u : ℂ)).re = -(z.re * u) := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [norm_mul, ← Complex.ofReal_cpow hu.le β, Complex.norm_real, Complex.norm_exp, hre,
    Real.norm_of_nonneg (Real.rpow_nonneg hu.le β)]

private lemma integral_rpow_mul_cexp_neg_Ioi_ofReal {β : ℝ} (hβ : -1 < β) {x : ℝ} (hx : 0 < x) :
    (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (β : ℂ) * Complex.exp (-(x : ℂ) * u)) =
      Complex.Gamma (β + 1) * (x : ℂ) ^ (-(β + 1 : ℂ)) := by
  have ha : 0 < ((β : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hx
  have hcongr :
      (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (β : ℂ) * Complex.exp (-(x : ℂ) * u)) =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((β : ℂ) + 1 - 1) * Complex.exp (-((x : ℂ) * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [add_sub_cancel_right, neg_mul]
  rw [hcongr, h, mul_comm]
  congr 1
  have h0 : ((β + 1 : ℝ) : ℂ) = (β : ℂ) + 1 := by push_cast; ring
  have h1 : (1 / (x : ℂ)) = ((x⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have h2 : (x⁻¹ : ℝ) ^ (β + 1) = x ^ (-(β + 1)) := by
    rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  have h3 : ((-(β + 1) : ℝ) : ℂ) = -(β + 1 : ℂ) := by push_cast; ring
  rw [h1, ← h0, ← Complex.ofReal_cpow (inv_pos.mpr hx).le (β + 1), h2,
    Complex.ofReal_cpow hx.le (-(β + 1)), h3, ← h0]

/-- **Complex Laplace–Gamma integral on `(0, ∞)`.** For `β > -1` and `Re z > 0`,
`∫ u in Ioi 0, (u : ℂ) ^ (β : ℂ) * exp (-z * u) = Γ(β + 1) * z ^ (-(β + 1))`. -/
theorem integral_rpow_mul_cexp_neg_Ioi {β : ℝ} (hβ : -1 < β) {z : ℂ} (hz : 0 < z.re) :
    (∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (β : ℂ) * Complex.exp (-z * u)) =
      Complex.Gamma (β + 1) * z ^ (-(β + 1 : ℂ)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let f : ℂ → ℂ := fun w ↦ ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (β : ℂ) * Complex.exp (-w * u)
  let g : ℂ → ℂ := fun w ↦ Complex.Gamma (β + 1) * w ^ (-(β + 1 : ℂ))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf_diff : DifferentiableOn ℂ f U := by
    intro w₀ (hw₀ : 0 < w₀.re)
    let r : ℝ := w₀.re / 2
    have hr : 0 < r := half_pos hw₀
    have hr_eq : r = w₀.re / 2 := rfl
    let F : ℂ → ℝ → ℂ := fun w u ↦ (u : ℂ) ^ (β : ℂ) * Complex.exp (-w * u)
    let F' : ℂ → ℝ → ℂ := fun w u ↦ (u : ℂ) ^ (β : ℂ) * (Complex.exp (-w * u) * (-1 * u))
    let bound : ℝ → ℝ := fun u ↦ u ^ (β + 1) * Real.exp (-r * u)
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      have hexp : ContinuousAt (fun v : ℝ ↦ Complex.exp (-w₀ * v) * (-1 * v)) u :=
        (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).mul
          (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
      exact ((continuousAt_ofReal_cpow_const hu (β : ℂ)).mul hexp).continuousWithinAt
    have h_bound : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
        ∀ w ∈ Metric.ball w₀ r, ‖F' w u‖ ≤ bound u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) w hw
      have hre_w : r < w.re := by
        have h1 : w₀.re - w.re ≤ ‖w₀ - w‖ := by
          simpa only [Complex.sub_re] using Complex.re_le_norm (w₀ - w)
        have h2 : ‖w₀ - w‖ < r := by simpa only [dist_eq_norm] using Metric.mem_ball'.mp hw
        linarith [hr_eq]
      have hre_mul : (-w * (u : ℂ)).re = -(w.re * u) := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, mul_zero, sub_zero]
        ring
      have hnorm_u : ‖(-1 : ℂ) * (u : ℂ)‖ = u := by
        rw [norm_mul, norm_neg, norm_one, one_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
      have hpow_u : u ^ β * u = u ^ (β + 1) := by
        rw [← Real.rpow_add_one hu.ne']
      rw [norm_mul, norm_mul, ← Complex.ofReal_cpow hu.le β, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hu.le β), Complex.norm_exp, hre_mul, hnorm_u,
        ← mul_assoc, mul_right_comm (u ^ β), hpow_u]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hu])) (Real.rpow_nonneg hu.le (β + 1))
    have hbound_int : Integrable bound (volume.restrict (Set.Ioi 0)) := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := β + 2) (r := r) (by linarith)
        hr).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only [bound]
      rw [show β + 2 - 1 = β + 1 by ring, neg_mul]
    have h_diff : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)),
        ∀ w ∈ Metric.ball w₀ r, HasDerivAt (F · u) (F' w u) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ w _
      exact ((hasDerivAt_id w).neg.mul_const (u : ℂ)).cexp.const_mul ((u : ℂ) ^ (β : ℂ))
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr)
      (.of_forall fun w ↦ aestronglyMeasurable_cpow_mul_cexp_neg_Ioi β w)
      (integrableOn_cpow_mul_cexp_neg_Ioi hβ hw₀) hF'_meas h_bound hbound_int h_diff
    exact hd.2.differentiableAt.differentiableWithinAt
  have hf_ana : AnalyticOnNhd ℂ f U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hf_diff
  have hg_diff : DifferentiableOn ℂ g U := fun w (hw : 0 < w.re) ↦
    ((differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).const_mul
      _).differentiableWithinAt
  have hg_ana : AnalyticOnNhd ℂ g U :=
    (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hg_diff
  have h1 : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), f w = g w := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) one_half_pos
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    refine ⟨((1 + δ : ℝ) : ℂ), ?_, ?_, ?_⟩
    · have hsub : ((1 + δ : ℝ) : ℂ) - 1 = (δ : ℂ) := by push_cast; ring
      rw [Metric.mem_ball, dist_eq_norm, hsub, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
      linarith
    · exact integral_rpow_mul_cexp_neg_Ioi_ofReal hβ (by linarith)
    · intro h
      have h' : (1 + δ : ℝ) = 1 := Complex.ofReal_injective (by simpa using h)
      linarith
  exact hf_ana.eqOn_of_preconnected_of_frequently_eq hg_ana hU_pre h1 hfreq hz

/-! ### 2. Power-Weighted Cosine Difference Integrals -/

/-- For `0 < p < 2` and any real frequency `x`, the power-weighted cosine difference
`y ↦ (1 - cos (x * y)) * y ^ (-(p + 1))` is integrable on `(0, ∞)`. -/
theorem integrableOn_one_sub_cos_mul_rpow_Ioi {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (1 - Real.cos (x * y)) * y ^ (-(p + 1))) (Set.Ioi 0) := by
  simpa only [mul_comm] using TauCeti.integrableOn_rpow_neg_mul_one_sub_cos (t := x) hp0 hp2

/-- **Power-weighted cosine difference integral on `(0, ∞)`.** For `0 < p < 2`,
`∫ y in Ioi 0, (1 - cos y) * y ^ (-(p + 1)) = π / (2 * Γ(p + 1) * sin (π * p / 2))`. -/
theorem integral_one_sub_cos_mul_rpow_Ioi {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) :
    (∫ y in Set.Ioi (0 : ℝ), (1 - Real.cos y) * y ^ (-(p + 1))) =
      Real.pi / (2 * Real.Gamma (p + 1) * Real.sin (Real.pi * p / 2)) := by
  have h := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hp0 hp2 1
  simp only [one_mul, abs_one, Real.one_rpow] at h
  simpa only [mul_comm] using h

/-- **Frequency scaling of the power-weighted cosine difference integral.** For `0 < p < 2` and
`x ≥ 0`, `∫ y in Ioi 0, (1 - cos (x * y)) * y ^ (-(p + 1))` equals
`x ^ p * (π / (2 * Γ(p + 1) * sin (π * p / 2)))`. -/
theorem integral_one_sub_cos_mul_rpow_scaling {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in Set.Ioi (0 : ℝ), (1 - Real.cos (x * y)) * y ^ (-(p + 1))) =
      x ^ p * (Real.pi / (2 * Real.Gamma (p + 1) * Real.sin (Real.pi * p / 2))) := by
  have h := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_cos hp0 hp2 x
  rw [abs_of_nonneg hx] at h
  simpa only [mul_comm] using h

/-! ### 3. Sine-Compensated Master Integral, Frullani, and Sine Integrals -/

private lemma abs_sin_mul_sub_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (a : ℝ) :
    |Real.sin (a * y) - a * y| ≤ |a| ^ 3 * y ^ 2 := by
  calc |Real.sin (a * y) - a * y|
      = |a * y - Real.sin (a * y)| := abs_sub_comm _ _
    _ ≤ |a * y| ^ 3 / 6 := Real.abs_sub_sin_le (a * y)
    _ = (|a| ^ 3 / 6) * y ^ 3 := by rw [abs_mul, abs_of_nonneg hy0]; ring
    _ ≤ |a| ^ 3 * y ^ 2 :=
      mul_le_mul (div_le_self (by positivity) (by norm_num))
        (pow_le_pow_of_le_one hy0 hy1 (by norm_num)) (by positivity) (by positivity)

private lemma integrableOn_sin_sub_mul_sin_mul_rpow {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (t : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (Real.sin (t * y) - t * Real.sin y) * y ^ (-(p + 1)))
      (Set.Ioi 0) := by
  have hmeas : Measurable (fun y : ℝ ↦ (Real.sin (t * y) - t * Real.sin y) * y ^ (-(p + 1))) := by
    fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Set.Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
    have hpow : IntegrableOn (fun y : ℝ ↦ y ^ (1 - p)) (Set.Ioo (0 : ℝ) 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
    refine (hpow.const_mul (|t| ^ 3 + |t|)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    have h1 := abs_sin_mul_sub_le hy0.le hy.2.le t
    have h2 : |Real.sin y - y| ≤ y ^ 2 := by
      simpa only [one_mul, abs_one, one_pow] using abs_sin_mul_sub_le hy0.le hy.2.le 1
    have hsplit : Real.sin (t * y) - t * Real.sin y =
        (Real.sin (t * y) - t * y) - t * (Real.sin y - y) := by ring
    have habs : |Real.sin (t * y) - t * Real.sin y| ≤ (|t| ^ 3 + |t|) * y ^ 2 := by
      calc |Real.sin (t * y) - t * Real.sin y|
          = |(Real.sin (t * y) - t * y) - t * (Real.sin y - y)| := by rw [hsplit]
        _ ≤ |Real.sin (t * y) - t * y| + |t * (Real.sin y - y)| := abs_sub _ _
        _ = |Real.sin (t * y) - t * y| + |t| * |Real.sin y - y| := by rw [abs_mul]
        _ ≤ |t| ^ 3 * y ^ 2 + |t| * y ^ 2 :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg t))
        _ = (|t| ^ 3 + |t|) * y ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    calc |Real.sin (t * y) - t * Real.sin y| * y ^ (-(p + 1))
        ≤ (|t| ^ 3 + |t|) * y ^ 2 * y ^ (-(p + 1)) :=
          mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hy0.le _)
      _ = (|t| ^ 3 + |t|) * (y ^ (2 : ℝ) * y ^ (-(p + 1))) := by rw [Real.rpow_two]; ring
      _ = (|t| ^ 3 + |t|) * y ^ (1 - p) := by
          rw [← Real.rpow_add hy0]
          congr 2
          ring
  · have hpow : IntegrableOn (fun y : ℝ ↦ y ^ (-(p + 1))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine (hpow.const_mul (1 + |t|)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have habs : |Real.sin (t * y) - t * Real.sin y| ≤ 1 + |t| := by
      calc |Real.sin (t * y) - t * Real.sin y|
          ≤ |Real.sin (t * y)| + |t * Real.sin y| := abs_sub _ _
        _ = |Real.sin (t * y)| + |t| * |Real.sin y| := by rw [abs_mul]
        _ ≤ 1 + |t| * 1 :=
          add_le_add (Real.abs_sin_le_one _)
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg t))
        _ = 1 + |t| := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    calc |Real.sin (t * y) - t * Real.sin y| * y ^ (-(p + 1))
        ≤ (1 + |t|) * y ^ (-(p + 1)) :=
          mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hy0.le _)

private lemma integral_Ioi_exp_neg_mul_sin_sub {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y * s)) * (Real.sin (t * y) - t * Real.sin y)) =
      t / (s ^ 2 + t ^ 2) - t / (1 + s ^ 2) := by
  let F : ℝ → ℂ := fun y ↦ Real.exp (-(y * s)) •
    (Complex.exp ((t * y : ℝ) * Complex.I) - 1 - (t * Real.sin y : ℝ) * Complex.I)
  have hexp : IntegrableOn (fun y : ℝ ↦ Real.exp (-(y * s))) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).congr_fun
      (fun y _ ↦ by ring_nf) measurableSet_Ioi
  have hF : IntegrableOn F (Set.Ioi 0) := by
    refine (hexp.const_mul (2 + |t|)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with y
    have hnorm :
        ‖Complex.exp ((t * y : ℝ) * Complex.I) - 1 - (t * Real.sin y : ℝ) * Complex.I‖ ≤
          2 + |t| := by
      calc ‖Complex.exp ((t * y : ℝ) * Complex.I) - 1 - (t * Real.sin y : ℝ) * Complex.I‖
          ≤ ‖Complex.exp ((t * y : ℝ) * Complex.I) - 1‖ + ‖(t * Real.sin y : ℝ) * Complex.I‖ :=
            norm_sub_le _ _
        _ ≤ (‖Complex.exp ((t * y : ℝ) * Complex.I)‖ + ‖(1 : ℂ)‖) +
              ‖(t * Real.sin y : ℝ) * Complex.I‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ = (1 + 1) + |t| * |Real.sin y| := by
            rw [Complex.norm_exp_ofReal_mul_I, norm_one, norm_mul, Complex.norm_real,
              Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul]
        _ ≤ 2 + |t| := by
            nlinarith [Real.abs_sin_le_one y, abs_nonneg t]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le
  have hL := congrArg Complex.im (TauCeti.integral_Ioi_exp_neg_mul_smul_cexp_sub_one_sub_sin hs t)
  rw [← RCLike.im_to_complex, ← integral_im hF] at hL
  have him :
      (∫ y in Set.Ioi (0 : ℝ), RCLike.im (F y)) =
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y * s)) * (Real.sin (t * y) - t * Real.sin y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [F, RCLike.im_to_complex, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, sub_zero, zero_mul]
  rw [him] at hL
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] using hL

private lemma integral_sin_sub_mul_sin_mul_rpow_ne_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1)
    (hp2 : p < 2) (t : ℝ) :
    (∫ y in Set.Ioi (0 : ℝ), (Real.sin (t * y) - t * Real.sin y) * y ^ (-(p + 1))) =
      (Real.sign t * |t| ^ p - t) *
        (Real.pi / (2 * Real.Gamma (p + 1) * Real.cos (Real.pi * p / 2))) := by
  have hint := integrableOn_sin_sub_mul_sin_mul_rpow hp0 hp2 t
  have hint_smul :
      IntegrableOn (fun y : ℝ ↦ y ^ (-(p + 1)) • (Real.sin (t * y) - t * Real.sin y))
        (Set.Ioi 0) :=
    hint.congr_fun (fun y _ ↦ by rw [smul_eq_mul, mul_comm]) measurableSet_Ioi
  have hm := TauCeti.integral_Ioi_rpow_neg_smul (E := ℝ) (α := p)
    (g := fun y : ℝ ↦ Real.sin (t * y) - t * Real.sin y) (by linarith) hint_smul
  simp only [smul_eq_mul] at hm
  have hswap :
      (∫ y in Set.Ioi (0 : ℝ), (Real.sin (t * y) - t * Real.sin y) * y ^ (-(p + 1))) =
        ∫ y in Set.Ioi (0 : ℝ), y ^ (-(p + 1)) * (Real.sin (t * y) - t * Real.sin y) :=
    setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ mul_comm _ _
  have hinner :
      (∫ s in Set.Ioi (0 : ℝ), s ^ p *
          ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y * s)) * (Real.sin (t * y) - t * Real.sin y)) =
        ∫ s in Set.Ioi (0 : ℝ), s ^ p * (t / (s ^ 2 + t ^ 2) - t / (1 + s ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [integral_Ioi_exp_neg_mul_sin_sub hs t]
  rw [hswap, hm, hinner,
    TauCeti.integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq (by linarith) (by linarith) hp1 t]
  have hpow : t * |t| ^ (p - 1) = Real.sign t * |t| ^ p := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hpos : 0 < -t := neg_pos.mpr ht
      rw [Real.sign_of_neg ht, abs_of_neg ht, neg_one_mul]
      calc t * (-t) ^ (p - 1)
          = -((-t) ^ (p - 1) * -t) := by ring
        _ = -(-t) ^ p := by
            rw [← Real.rpow_add_one hpos.ne' (p - 1), sub_add_cancel]
    · simp
    · rw [Real.sign_of_pos ht, abs_of_pos ht, one_mul, mul_comm t,
        ← Real.rpow_add_one ht.ne' (p - 1), sub_add_cancel]
  rw [hpow]
  ring

private lemma integral_sin_sub_mul_sin_div_sq (t : ℝ) :
    (∫ y in Set.Ioi (0 : ℝ), (Real.sin (t * y) - t * Real.sin y) / y ^ 2) =
      -t * Real.log |t| := by
  have hint := integrableOn_sin_sub_mul_sin_mul_rpow zero_lt_one one_lt_two t
  have hint_smul :
      IntegrableOn (fun y : ℝ ↦ y ^ (-(1 + 1 : ℝ)) • (Real.sin (t * y) - t * Real.sin y))
        (Set.Ioi 0) :=
    hint.congr_fun (fun y _ ↦ by rw [smul_eq_mul, mul_comm]) measurableSet_Ioi
  have hm := TauCeti.integral_Ioi_rpow_neg_smul (E := ℝ) (α := 1)
    (g := fun y : ℝ ↦ Real.sin (t * y) - t * Real.sin y) (by norm_num) hint_smul
  simp only [smul_eq_mul] at hm
  have hswap :
      (∫ y in Set.Ioi (0 : ℝ), (Real.sin (t * y) - t * Real.sin y) / y ^ 2) =
        ∫ y in Set.Ioi (0 : ℝ), y ^ (-(1 + 1 : ℝ)) * (Real.sin (t * y) - t * Real.sin y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    rw [show -(1 + 1 : ℝ) = -2 by norm_num, Real.rpow_neg hy.le, Real.rpow_two, div_eq_mul_inv,
      mul_comm]
  have hinner :
      (∫ s in Set.Ioi (0 : ℝ), s ^ (1 : ℝ) *
          ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(y * s)) * (Real.sin (t * y) - t * Real.sin y)) =
        ∫ s in Set.Ioi (0 : ℝ), s * (t / (s ^ 2 + t ^ 2) - t / (1 + s ^ 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [Real.rpow_one, integral_Ioi_exp_neg_mul_sin_sub hs t]
  have hGamma : Real.Gamma (1 + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hswap, hm, hinner, TauCeti.integral_mul_div_sq_add_sq_sub_div_one_add_sq t, hGamma]
  ring

/-- **Frullani sine integral on `(0, ∞)`.** For every `a > 0`,
`∫ y in Ioi 0, (sin (a * y) - a * sin y) / y ^ 2 = -a * log a`. -/
theorem integral_sin_sub_frullani_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ y in Set.Ioi (0 : ℝ), (Real.sin (a * y) - a * Real.sin y) / y ^ 2) = -a * Real.log a := by
  simpa only [abs_of_pos ha] using integral_sin_sub_mul_sin_div_sq a

private lemma integrableOn_sin_mul_rpow_Ioi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.sin (a * y) * y ^ (-(p + 1))) (Set.Ioi 0) := by
  have hmeas : Measurable (fun y : ℝ ↦ Real.sin (a * y) * y ^ (-(p + 1))) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Set.Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
    have hpow : IntegrableOn (fun y : ℝ ↦ y ^ (-p)) (Set.Ioo (0 : ℝ) 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
    refine (hpow.const_mul |a|).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    have hsin : |Real.sin (a * y)| ≤ |a| * y := by
      calc |Real.sin (a * y)|
          ≤ |a * y| := Real.abs_sin_le_abs
        _ = |a| * y := by rw [abs_mul, abs_of_pos hy0]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    calc |Real.sin (a * y)| * y ^ (-(p + 1))
        ≤ (|a| * y) * y ^ (-(p + 1)) :=
          mul_le_mul_of_nonneg_right hsin (Real.rpow_nonneg hy0.le _)
      _ = |a| * (y ^ (1 : ℝ) * y ^ (-(p + 1))) := by rw [Real.rpow_one]; ring
      _ = |a| * y ^ (-p) := by
          rw [← Real.rpow_add hy0]
          congr 2
          ring
  · have hpow : IntegrableOn (fun y : ℝ ↦ y ^ (-(p + 1))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hpow.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (a * y)) (Real.rpow_nonneg hy0.le _)

/-- **Power-weighted sine integral on `(0, ∞)` for `0 < p < 1`.**
`∫ y in Ioi 0, sin y * y ^ (-(p + 1)) = π / (2 * Γ(p + 1) * cos (π * p / 2))`. -/
theorem integral_sin_mul_rpow_Ioi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∫ y in Set.Ioi (0 : ℝ), Real.sin y * y ^ (-(p + 1))) =
      Real.pi / (2 * Real.Gamma (p + 1) * Real.cos (Real.pi * p / 2)) := by
  let J : ℝ := ∫ y in Set.Ioi (0 : ℝ), Real.sin y * y ^ (-(p + 1))
  have hscale :
      (∫ y in Set.Ioi (0 : ℝ), Real.sin (2 * y) * y ^ (-(p + 1))) = (2 : ℝ) ^ p * J := by
    have hcongr :
        (∫ y in Set.Ioi (0 : ℝ), Real.sin (2 * y) * y ^ (-(p + 1))) =
          ∫ y in Set.Ioi (0 : ℝ), (2 : ℝ) ^ (p + 1) * (Real.sin (2 * y) * (2 * y) ^ (-(p + 1))) :=
      setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ by
        calc Real.sin (2 * y) * y ^ (-(p + 1))
            = Real.sin (2 * y) * (((2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (-(p + 1))) * y ^ (-(p + 1))) := by
              rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
          _ = (2 : ℝ) ^ (p + 1) * (Real.sin (2 * y) * (2 * y) ^ (-(p + 1))) := by
              rw [Real.mul_rpow zero_le_two hy.le]
              ring
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.sin u * u ^ (-(p + 1))) 0 two_pos
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [hcongr, integral_const_mul, hcomp, ← mul_assoc, Real.rpow_add_one two_ne_zero,
      mul_inv_cancel_right₀ two_ne_zero]
  have h1 := integrableOn_sin_mul_rpow_Ioi hp0 hp1 2
  have h2 := (integrableOn_sin_mul_rpow_Ioi hp0 hp1 1).const_mul 2
  have hdiff :
      (∫ y in Set.Ioi (0 : ℝ), (Real.sin (2 * y) - 2 * Real.sin y) * y ^ (-(p + 1))) =
        ((2 : ℝ) ^ p - 2) * J := by
    have hcongr :
        (∫ y in Set.Ioi (0 : ℝ), (Real.sin (2 * y) - 2 * Real.sin y) * y ^ (-(p + 1))) =
          ∫ y in Set.Ioi (0 : ℝ),
            (Real.sin (2 * y) * y ^ (-(p + 1)) - 2 * (Real.sin (1 * y) * y ^ (-(p + 1)))) :=
      setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [one_mul]; ring
    rw [hcongr, integral_sub h1 h2, integral_const_mul, hscale]
    simp only [one_mul, J]
    ring
  have hmaster := integral_sin_sub_mul_sin_mul_rpow_ne_one hp0 hp1.ne (by linarith) 2
  rw [Real.sign_of_pos two_pos, abs_of_pos two_pos, one_mul] at hmaster
  have hlt : (2 : ℝ) ^ p < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp1
  exact mul_left_cancel₀ (sub_ne_zero.mpr hlt.ne) (hdiff.symm.trans hmaster)

private lemma integrableOn_sin_sub_linear_mul_rpow_Ioi {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (Real.sin (a * y) - a * y) * y ^ (-(p + 1))) (Set.Ioi 0) := by
  have hmeas : Measurable (fun y : ℝ ↦ (Real.sin (a * y) - a * y) * y ^ (-(p + 1))) := by fun_prop
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine IntegrableOn.congr_set_ae (t := Set.Ioo 0 1) ?_ Ioo_ae_eq_Ioc.symm
    have hpow : IntegrableOn (fun y : ℝ ↦ y ^ (1 - p)) (Set.Ioo (0 : ℝ) 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
    refine (hpow.const_mul (|a| ^ 3)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 : 0 < y := hy.1
    have habs := abs_sin_mul_sub_le hy0.le hy.2.le a
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    calc |Real.sin (a * y) - a * y| * y ^ (-(p + 1))
        ≤ (|a| ^ 3 * y ^ 2) * y ^ (-(p + 1)) :=
          mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hy0.le _)
      _ = |a| ^ 3 * (y ^ (2 : ℝ) * y ^ (-(p + 1))) := by rw [Real.rpow_two]; ring
      _ = |a| ^ 3 * y ^ (1 - p) := by
          rw [← Real.rpow_add hy0]
          congr 2
          ring
  · have hpow : IntegrableOn (fun y : ℝ ↦ y ^ (-p)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine (hpow.const_mul (1 + |a|)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy1 : 1 < y := hy
    have hy0 : 0 < y := zero_lt_one.trans hy1
    have habs : |Real.sin (a * y) - a * y| ≤ (1 + |a|) * y := by
      calc |Real.sin (a * y) - a * y|
          ≤ |Real.sin (a * y)| + |a * y| := abs_sub _ _
        _ = |Real.sin (a * y)| + |a| * y := by rw [abs_mul, abs_of_pos hy0]
        _ ≤ 1 + |a| * y := add_le_add (Real.abs_sin_le_one _) le_rfl
        _ ≤ y + |a| * y := add_le_add hy1.le le_rfl
        _ = (1 + |a|) * y := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy0 _)]
    calc |Real.sin (a * y) - a * y| * y ^ (-(p + 1))
        ≤ ((1 + |a|) * y) * y ^ (-(p + 1)) :=
          mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hy0.le _)
      _ = (1 + |a|) * (y ^ (1 : ℝ) * y ^ (-(p + 1))) := by rw [Real.rpow_one]; ring
      _ = (1 + |a|) * y ^ (-p) := by
          rw [← Real.rpow_add hy0]
          congr 2
          ring

/-- **Compensated power-weighted sine integral on `(0, ∞)` for `1 < p < 2`.**
`∫ y in Ioi 0, (sin y - y) * y ^ (-(p + 1)) = π / (2 * Γ(p + 1) * cos (π * p / 2))`. -/
theorem integral_sin_sub_mul_rpow_Ioi {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    (∫ y in Set.Ioi (0 : ℝ), (Real.sin y - y) * y ^ (-(p + 1))) =
      Real.pi / (2 * Real.Gamma (p + 1) * Real.cos (Real.pi * p / 2)) := by
  let K : ℝ := ∫ y in Set.Ioi (0 : ℝ), (Real.sin y - y) * y ^ (-(p + 1))
  have hscale :
      (∫ y in Set.Ioi (0 : ℝ), (Real.sin (2 * y) - 2 * y) * y ^ (-(p + 1))) = (2 : ℝ) ^ p * K := by
    have hcongr :
        (∫ y in Set.Ioi (0 : ℝ), (Real.sin (2 * y) - 2 * y) * y ^ (-(p + 1))) =
          ∫ y in Set.Ioi (0 : ℝ),
            (2 : ℝ) ^ (p + 1) * ((Real.sin (2 * y) - 2 * y) * (2 * y) ^ (-(p + 1))) :=
      setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ by
        calc (Real.sin (2 * y) - 2 * y) * y ^ (-(p + 1))
            = (Real.sin (2 * y) - 2 * y) *
                (((2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (-(p + 1))) * y ^ (-(p + 1))) := by
              rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
          _ = (2 : ℝ) ^ (p + 1) * ((Real.sin (2 * y) - 2 * y) * (2 * y) ^ (-(p + 1))) := by
              rw [Real.mul_rpow zero_le_two hy.le]
              ring
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (Real.sin u - u) * u ^ (-(p + 1))) 0 two_pos
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [hcongr, integral_const_mul, hcomp, ← mul_assoc, Real.rpow_add_one two_ne_zero,
      mul_inv_cancel_right₀ two_ne_zero]
  have h1 := integrableOn_sin_sub_linear_mul_rpow_Ioi hp1 hp2 2
  have h2 := (integrableOn_sin_sub_linear_mul_rpow_Ioi hp1 hp2 1).const_mul 2
  have hdiff :
      (∫ y in Set.Ioi (0 : ℝ), (Real.sin (2 * y) - 2 * Real.sin y) * y ^ (-(p + 1))) =
        ((2 : ℝ) ^ p - 2) * K := by
    have hcongr :
        (∫ y in Set.Ioi (0 : ℝ), (Real.sin (2 * y) - 2 * Real.sin y) * y ^ (-(p + 1))) =
          ∫ y in Set.Ioi (0 : ℝ),
            ((Real.sin (2 * y) - 2 * y) * y ^ (-(p + 1)) -
              2 * ((Real.sin (1 * y) - 1 * y) * y ^ (-(p + 1)))) :=
      setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [one_mul]; ring
    rw [hcongr, integral_sub h1 h2, integral_const_mul, hscale]
    simp only [one_mul, K]
    ring
  have hmaster := integral_sin_sub_mul_sin_mul_rpow_ne_one (by linarith) hp1.ne' hp2 2
  rw [Real.sign_of_pos two_pos, abs_of_pos two_pos, one_mul] at hmaster
  have hgt : 2 < (2 : ℝ) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp1
  exact mul_left_cancel₀ (sub_ne_zero.mpr hgt.ne') (hdiff.symm.trans hmaster)

/-! ### 4. Triple-Difference Sine Corollaries -/

/-- For `0 < p < 2` and any `s, t : ℝ`, the triple-difference sine kernel
`y ↦ (sin ((t - s) * y) - sin (t * y) + sin (s * y)) * y ^ (-(p + 1))` is integrable on
`(0, ∞)`. -/
theorem integrableOn_sin_triple_mul_rpow_Ioi {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (s t : ℝ) :
    IntegrableOn
      (fun y : ℝ ↦
        (Real.sin ((t - s) * y) - Real.sin (t * y) + Real.sin (s * y)) * y ^ (-(p + 1)))
      (Set.Ioi 0) := by
  have h1 := integrableOn_sin_sub_mul_sin_mul_rpow hp0 hp2 (t - s)
  have h2 := integrableOn_sin_sub_mul_sin_mul_rpow hp0 hp2 t
  have h3 := integrableOn_sin_sub_mul_sin_mul_rpow hp0 hp2 s
  refine ((h1.sub h2).add h3).congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- **Triple-difference power-weighted sine integral on `(0, ∞)` away from `p = 1`.** For
`0 < p < 2` with `p ≠ 1` and any `s, t : ℝ`,
`∫ y in Ioi 0, (sin ((t - s) * y) - sin (t * y) + sin (s * y)) * y ^ (-(p + 1))` equals
`(sign (t - s) * |t - s| ^ p - sign t * |t| ^ p + sign s * |s| ^ p)` multiplied by
`π / (2 * Γ(p + 1) * cos (π * p / 2))`. -/
theorem integral_sin_triple_mul_rpow_Ioi {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) (hp2 : p < 2)
    (s t : ℝ) :
    (∫ y in Set.Ioi (0 : ℝ),
        (Real.sin ((t - s) * y) - Real.sin (t * y) + Real.sin (s * y)) * y ^ (-(p + 1))) =
      (Real.sign (t - s) * |t - s| ^ p - Real.sign t * |t| ^ p + Real.sign s * |s| ^ p) *
        (Real.pi / (2 * Real.Gamma (p + 1) * Real.cos (Real.pi * p / 2))) := by
  let f₁ : ℝ → ℝ := fun y ↦ (Real.sin ((t - s) * y) - (t - s) * Real.sin y) * y ^ (-(p + 1))
  let f₂ : ℝ → ℝ := fun y ↦ (Real.sin (t * y) - t * Real.sin y) * y ^ (-(p + 1))
  let f₃ : ℝ → ℝ := fun y ↦ (Real.sin (s * y) - s * Real.sin y) * y ^ (-(p + 1))
  have h1 : IntegrableOn f₁ (Set.Ioi 0) := integrableOn_sin_sub_mul_sin_mul_rpow hp0 hp2 (t - s)
  have h2 : IntegrableOn f₂ (Set.Ioi 0) := integrableOn_sin_sub_mul_sin_mul_rpow hp0 hp2 t
  have h3 : IntegrableOn f₃ (Set.Ioi 0) := integrableOn_sin_sub_mul_sin_mul_rpow hp0 hp2 s
  calc (∫ y in Set.Ioi (0 : ℝ),
        (Real.sin ((t - s) * y) - Real.sin (t * y) + Real.sin (s * y)) * y ^ (-(p + 1)))
      = ∫ y in Set.Ioi (0 : ℝ), ((f₁ - f₂) y + f₃ y) :=
          setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
            simp only [f₁, f₂, f₃, Pi.sub_apply]
            ring
    _ = (∫ y in Set.Ioi (0 : ℝ), (f₁ y - f₂ y)) + ∫ y in Set.Ioi (0 : ℝ), f₃ y :=
          integral_add (h1.sub h2) h3
    _ = ((∫ y in Set.Ioi (0 : ℝ), f₁ y) - ∫ y in Set.Ioi (0 : ℝ), f₂ y) +
            ∫ y in Set.Ioi (0 : ℝ), f₃ y := by
          rw [integral_sub h1 h2]
    _ = _ := by
          rw [integral_sin_sub_mul_sin_mul_rpow_ne_one hp0 hp1 hp2 (t - s),
            integral_sin_sub_mul_sin_mul_rpow_ne_one hp0 hp1 hp2 t,
            integral_sin_sub_mul_sin_mul_rpow_ne_one hp0 hp1 hp2 s]
          ring

/-- **Triple-difference logarithmic sine integral at `p = 1`.** For all `s, t : ℝ`,
`∫ y in Ioi 0, (sin ((t - s) * y) - sin (t * y) + sin (s * y)) / y ^ 2` equals
`-(t - s) * log |t - s| + t * log |t| - s * log |s|`. -/
theorem integral_sin_triple_div_sq_Ioi (s t : ℝ) :
    (∫ y in Set.Ioi (0 : ℝ),
        (Real.sin ((t - s) * y) - Real.sin (t * y) + Real.sin (s * y)) / y ^ 2) =
      -(t - s) * Real.log |t - s| + t * Real.log |t| - s * Real.log |s| := by
  have h_int (u : ℝ) :
      IntegrableOn (fun y : ℝ ↦ (Real.sin (u * y) - u * Real.sin y) / y ^ 2) (Set.Ioi 0) := by
    refine (integrableOn_sin_sub_mul_sin_mul_rpow zero_lt_one one_lt_two u).congr_fun
      (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show -(1 + 1 : ℝ) = -2 by norm_num, Real.rpow_neg hy.le, Real.rpow_two, div_eq_mul_inv]
  let g₁ : ℝ → ℝ := fun y ↦ (Real.sin ((t - s) * y) - (t - s) * Real.sin y) / y ^ 2
  let g₂ : ℝ → ℝ := fun y ↦ (Real.sin (t * y) - t * Real.sin y) / y ^ 2
  let g₃ : ℝ → ℝ := fun y ↦ (Real.sin (s * y) - s * Real.sin y) / y ^ 2
  have h1 : IntegrableOn g₁ (Set.Ioi 0) := h_int (t - s)
  have h2 : IntegrableOn g₂ (Set.Ioi 0) := h_int t
  have h3 : IntegrableOn g₃ (Set.Ioi 0) := h_int s
  calc (∫ y in Set.Ioi (0 : ℝ),
        (Real.sin ((t - s) * y) - Real.sin (t * y) + Real.sin (s * y)) / y ^ 2)
      = ∫ y in Set.Ioi (0 : ℝ), ((g₁ - g₂) y + g₃ y) :=
          setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
            simp only [g₁, g₂, g₃, Pi.sub_apply]
            ring
    _ = (∫ y in Set.Ioi (0 : ℝ), (g₁ y - g₂ y)) + ∫ y in Set.Ioi (0 : ℝ), g₃ y :=
          integral_add (h1.sub h2) h3
    _ = ((∫ y in Set.Ioi (0 : ℝ), g₁ y) - ∫ y in Set.Ioi (0 : ℝ), g₂ y) +
            ∫ y in Set.Ioi (0 : ℝ), g₃ y := by
          rw [integral_sub h1 h2]
    _ = _ := by
          rw [integral_sin_sub_mul_sin_div_sq (t - s), integral_sin_sub_mul_sin_div_sq t,
            integral_sin_sub_mul_sin_div_sq s]
          ring

end ProbabilityTheory
