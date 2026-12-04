module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Truncated Bromwich Inversion for Positive-Half-Line Profiles and CDFs

This module develops quantitative symmetrically truncated Bromwich Laplace inversion for
positive-support probability measures and bounded $C^1$ profiles on $[0, \infty)$. It expresses
the unilateral Laplace transform of the cumulative distribution function of a probability measure
supported on $(0, \infty)$ via its Laplace--Stieltjes transform, and establishes an $O(U^{-1})$
pointwise convergence rate for the symmetrically truncated Bromwich inversion integral of a
monotone $C^1$ function on $[0, \infty)$ that is twice differentiable at the evaluation point.

## Main declarations

- `LaplaceTransform.laplaceTransform_cdf_eq_div`: Laplace transform of the cumulative distribution
  function of a probability measure supported on $(0, \infty)$.
- `LaplaceTransform.truncatedBromwich`, `LaplaceTransform.truncatedBromwich_def`,
  `LaplaceTransform.truncatedBromwich_zero`: symmetric truncated Bromwich integral and basic API.
- `LaplaceTransform.abs_truncatedBromwich_sub_le`: $O(U^{-1})$ pointwise error bound for the
  truncated Bromwich integral of a bounded monotone $C^1$ profile twice differentiable at $w > 0$.
-/

public section

namespace LaplaceTransform

open MeasureTheory Set Filter Metric
open scoped Topology Interval ComplexConjugate

/-!
## Laplace Transform of a Positive-Half-Line Distribution Function
-/

/-- For a probability measure `ν` on `ℝ` assigning measure `0` to `(-∞, 0]` and any complex number
`z` with `0 < z.re`, the unilateral Laplace transform of `ProbabilityTheory.cdf ν` equals
`(∫ t, exp (-z * t) ∂ν) / z`. -/
theorem laplaceTransform_cdf_eq_div {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iic 0) = 0) {z : ℂ} (hz : 0 < z.re) :
    laplaceTransform (ProbabilityTheory.cdf ν) z =
      (∫ t : ℝ, Complex.exp (-z * (t : ℂ)) ∂ν) / z := by
  let K : ℝ × ℝ → ℂ := fun p ↦ if p.2 ≤ p.1 then Complex.exp (-z * (p.1 : ℂ)) else 0
  have hK_eq : K = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p ↦ Complex.exp (-z * (p.1 : ℂ))) := by
    ext ⟨t, y⟩; simp [K, Set.indicator_apply]
  have hK_meas : StronglyMeasurable K := hK_eq ▸
    (Continuous.stronglyMeasurable (by fun_prop)).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have h_row : ∀ t : ℝ, Complex.exp (-z * (t : ℂ)) * (ProbabilityTheory.cdf ν t : ℂ) =
      ∫ y : ℝ, K (t, y) ∂ν := fun t ↦ by
    rw [mul_comm, ProbabilityTheory.cdf_eq_real, ← Complex.real_smul,
      ← setIntegral_const (μ := ν) (s := Iic t) (Complex.exp (-z * (t : ℂ))),
      ← integral_indicator measurableSet_Iic]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [K, Set.indicator_apply])
  have hK_int : Integrable K ((volume.restrict (Ioi 0)).prod ν) := by
    refine (integrable_prod_iff hK_meas.aestronglyMeasurable).2 ⟨Eventually.of_forall fun t ↦
      (show (fun y : ℝ ↦ K (t, y)) = (Iic t).indicator (fun _ ↦ Complex.exp (-z * (t : ℂ)))
        from funext fun y ↦ by simp [K, Set.indicator_apply]) ▸
        (integrable_const _).indicator measurableSet_Iic, ?_⟩
    refine (integrableOn_exp_mul_Ioi (a := -z.re) (by linarith) 0).mono'
      hK_meas.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc
      ∫ y : ℝ, ‖K (t, y)‖ ∂ν ≤ ∫ _ : ℝ, Real.exp (-z.re * t) ∂ν := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun y ↦ ?_)
        dsimp [K]; split_ifs
        · rw [Complex.norm_exp]; simp [Complex.mul_re]
        · simp [(Real.exp_pos _).le]
      _ = Real.exp (-z.re * t) := by rw [integral_const, probReal_univ, one_smul]
  have hν_pos : ∀ᵐ y ∂ν, 0 < y := by rw [ae_iff]; convert hν0 using 2; ext y; simp
  have h_inner : ∀ᵐ y ∂ν, (∫ t in Ioi (0 : ℝ), K (t, y)) = Complex.exp (-z * (y : ℂ)) / z := by
    filter_upwards [hν_pos] with y hy
    have h_eq : ∫ t in Ioi (0 : ℝ), K (t, y) =
        ∫ t in Ioi (0 : ℝ), (Ici y).indicator (fun t ↦ Complex.exp (-z * (t : ℂ))) t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [K, Set.indicator_apply]
    rw [h_eq, setIntegral_indicator measurableSet_Ici,
      inter_eq_right.mpr (Ici_subset_Ioi.mpr hy), integral_Ici_eq_integral_Ioi,
      integral_exp_mul_complex_Ioi (by simpa using hz) y, neg_div_neg_eq]
  rw [laplaceTransform_def]
  calc
    ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (ProbabilityTheory.cdf ν t : ℂ)
        = ∫ t in Ioi (0 : ℝ), (∫ y : ℝ, K (t, y) ∂ν) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ h_row t
    _ = ∫ y : ℝ, (∫ t in Ioi (0 : ℝ), K (t, y)) ∂ν :=
      integral_integral_swap (f := fun t y ↦ K (t, y)) hK_int
    _ = ∫ y : ℝ, Complex.exp (-z * (y : ℂ)) / z ∂ν := integral_congr_ae h_inner
    _ = (∫ y : ℝ, Complex.exp (-z * (y : ℂ)) ∂ν) / z := by
      simp_rw [div_eq_mul_inv]; exact integral_mul_const z⁻¹ _

/-!
## Truncated Bromwich Inversion and Quantified Error Bound
-/

/-- Symmetrically truncated Bromwich inversion integral of `f : ℝ → ℝ` along the vertical
line `Re(s) = c` with cutoff `U` evaluated at `w`. -/
noncomputable def truncatedBromwich (f : ℝ → ℝ) (c U w : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ y in (-U)..U,
      (Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
        laplaceTransform f ((c : ℂ) + (y : ℂ) * Complex.I)).re

/-- Unfolding lemma for `LaplaceTransform.truncatedBromwich`. -/
lemma truncatedBromwich_def (f : ℝ → ℝ) (c U w : ℝ) :
    truncatedBromwich f c U w =
      (1 / (2 * Real.pi)) *
        ∫ y in (-U)..U,
          (Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
            laplaceTransform f ((c : ℂ) + (y : ℂ) * Complex.I)).re := by
  unfold truncatedBromwich; rfl

/-- The truncated Bromwich integral of the zero function vanishes identically. -/
@[simp, grind =] lemma truncatedBromwich_zero (c U w : ℝ) :
    truncatedBromwich 0 c U w = 0 := by simp [truncatedBromwich_def]

private lemma abs_sub_sub_le {a b c A B C : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) : |a - b - c| ≤ A + B + C := by
  have h1 := abs_sub (a - b) c; have h2 := abs_sub a b; linarith

private lemma hasDerivAt_of_contDiffOn_Ici {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0)) {t : ℝ} (ht : 0 < t) : HasDerivAt F (deriv F t) t :=
  ((hF.differentiableOn (by simp)).differentiableAt (Ici_mem_nhds ht)).hasDerivAt

private lemma continuousOn_deriv_Icc_of_pos {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Ici 0)) {a b : ℝ} (ha : 0 < a) : ContinuousOn (deriv F) (Icc a b) :=
  ((hF.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
    fun t (ht : t ∈ Icc a b) ↦ show (0 : ℝ) ≤ t by linarith [ht.1]).congr
    fun t ht ↦ (derivWithin_of_mem_nhds (Ici_mem_nhds (ha.trans_le ht.1))).symm

private lemma abs_exp_mul_le {F : ℝ → ℝ} {c w t : ℝ} (ht : 0 ≤ t)
    (hF_nonneg : ∀ s ≥ 0, 0 ≤ F s) (hF_le_one : ∀ s ≥ 0, F s ≤ 1) :
    |Real.exp (c * (w - t)) * F t| ≤ Real.exp (c * w) * Real.exp (-c * t) := by
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hF_nonneg t ht))]
  exact (mul_le_mul_of_nonneg_left (hF_le_one t ht) (Real.exp_pos _).le).trans_eq
    (by rw [mul_one, ← Real.exp_add]; ring_nf)

private lemma integrableOn_exp_mul_sinc {F : ℝ → ℝ} {a c U w : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hU : 0 < U) (hF_nonneg : ∀ t ≥ 0, 0 ≤ F t) (hF_le_one : ∀ t ≥ 0, F t ≤ 1)
    (hF_cont : ContinuousOn F (Ici 0)) :
    IntegrableOn
      (fun t : ℝ ↦ (Real.exp (c * (w - t)) * F t) * (U * Real.sinc (U * (w - t)))) (Ioi a) := by
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (Real.exp (c * (w - t)) * F t) * (U * Real.sinc (U * (w - t)))) (Ioi a) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hF_cont.mono fun _ ht ↦ ha.trans (mem_Ioi.mp ht).le)).mul
      (Continuous.continuousOn (by fun_prop))
  refine ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) a).const_mul
    (U * Real.exp (c * w))).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul U, abs_of_pos hU]
  have hb := abs_exp_mul_le (w := w) (c := c) (ha.trans (mem_Ioi.mp ht).le) hF_nonneg hF_le_one
  have hs := mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one (U * (w - t))) hU.le
  exact (mul_le_mul hb hs (by positivity) (by positivity)).trans_eq (by ring)

private lemma integral_neg_self_cos_mul (U a : ℝ) :
    ∫ y in (-U)..U, Real.cos (y * a) = 2 * (U * Real.sinc (U * a)) := by
  by_cases ha : a = 0
  · subst ha; simp [two_mul, sub_neg_eq_add]
  · have hderiv : ∀ y : ℝ, HasDerivAt (fun x : ℝ ↦ Real.sin (x * a) / a) (Real.cos (y * a)) y :=
      fun y ↦ ((by simpa using (hasDerivAt_id y).mul_const a :
        HasDerivAt (fun x : ℝ ↦ x * a) a y).sin.div_const a).congr_deriv
        (by simp [mul_div_cancel_right₀ _ ha])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)]
    by_cases hU : U = 0
    · subst hU; simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hU ha), neg_mul, Real.sin_neg]; field_simp; ring

private lemma truncatedBromwich_eq_integral_sinc {F : ℝ → ℝ} {c U w : ℝ}
    (hc : 0 < c) (hU : 0 < U) (hF_nonneg : ∀ t ≥ 0, 0 ≤ F t) (hF_le_one : ∀ t ≥ 0, F t ≤ 1)
    (hF_cont : ContinuousOn F (Ici 0)) :
    truncatedBromwich F c U w =
      (1 / Real.pi) *
        ∫ t in Ioi (0 : ℝ), (Real.exp (c * (w - t)) * F t) * (U * Real.sinc (U * (w - t))) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (c * (w - t)) * F t
  have hg_cont : ContinuousOn g (Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).mul (hF_cont.mono Ioi_subset_Ici_self)
  have h_re_eq : ∀ y : ℝ,
      (Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
        laplaceTransform F ((c : ℂ) + (y : ℂ) * Complex.I)).re =
        ∫ t in Ioi (0 : ℝ), g t * Real.cos (y * (w - t)) := fun y ↦ by
    let z : ℂ := (c : ℂ) + (y : ℂ) * Complex.I
    have hint : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (z * ((w - t : ℝ) : ℂ)) * (F t : ℂ)) (Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul
        (Real.exp (c * w))).mono'
        (((Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_ofReal.comp_continuousOn
          (hF_cont.mono Ioi_subset_Ici_self))).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (hF_nonneg t ht.le),
        (show (z * ((w - t : ℝ) : ℂ)).re = c * (w - t) by simp [z, Complex.mul_re])]
      simpa [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hF_nonneg t ht.le))] using
        abs_exp_mul_le (w := w) (c := c) ht.le hF_nonneg hF_le_one
    have h_mul : ∫ t in Ioi (0 : ℝ), Complex.exp (z * (w : ℂ)) *
        (Complex.exp (-z * (t : ℂ)) * (F t : ℂ)) =
        ∫ t in Ioi (0 : ℝ), Complex.exp (z * ((w - t : ℝ) : ℂ)) * (F t : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [laplaceTransform_def, ← integral_const_mul, h_mul, ← RCLike.re_eq_complex_re,
      ← integral_re hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [RCLike.re_eq_complex_re, (show z * ((w - t : ℝ) : ℂ) =
        ((c * (w - t) : ℝ) : ℂ) + ((y * (w - t) : ℝ) : ℂ) * Complex.I by
      dsimp [z]; push_cast; ring), Complex.exp_add, ← Complex.ofReal_exp,
      Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, g]
    ring
  let H : ℝ × ℝ → ℝ := fun p ↦ g p.2 * Real.cos (p.1 * (w - p.2))
  have hH_bd : ∀ y t : ℝ, 0 < t → ‖H (y, t)‖ ≤ Real.exp (c * w) * Real.exp (-c * t) :=
    fun y t ht ↦ by
      rw [Real.norm_eq_abs]; dsimp [H]; rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans
        (by simpa [g] using abs_exp_mul_le (w := w) (c := c) ht.le hF_nonneg hF_le_one)
  have hH_int : Integrable H ((volume.restrict (uIoc (-U) U)).prod (volume.restrict (Ioi 0))) := by
    have h_meas : AEStronglyMeasurable H
        ((volume.restrict (uIoc (-U) U)).prod (volume.restrict (Ioi 0))) := by
      rw [Measure.prod_restrict]
      exact ((hg_cont.comp continuousOn_snd
        (fun _ (hp : _ ∈ uIoc (-U) U ×ˢ Ioi 0) ↦ hp.2)).mul
        (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable
        (measurableSet_uIoc.prod measurableSet_Ioi)
    refine (integrable_prod_iff h_meas).2 ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · refine ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul
        (Real.exp (c * w))).mono'
        ((hg_cont.mul (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable
          measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hH_bd y t ht
    · have : IsFiniteMeasure (volume.restrict (uIoc (-U) U)) :=
        ⟨by rw [Measure.restrict_apply_univ, Set.uIoc_of_le (by linarith)]
            exact measure_Ioc_lt_top⟩
      refine (integrable_const (μ := volume.restrict (uIoc (-U) U))
        (Real.exp (c * w) * ∫ t in Ioi (0 : ℝ), Real.exp (-c * t))).mono'
        h_meas.norm.integral_prod_right' ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hH_bd y t ht
  rw [truncatedBromwich_def]
  calc
    (1 / (2 * Real.pi)) * ∫ y in (-U)..U,
        (Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (w : ℂ)) *
          laplaceTransform F ((c : ℂ) + (y : ℂ) * Complex.I)).re
        = (1 / (2 * Real.pi)) * ∫ y in (-U)..U, ∫ t in Ioi (0 : ℝ), H (y, t) := by
      congr 1; exact intervalIntegral.integral_congr fun y _ ↦ h_re_eq y
    _ = (1 / (2 * Real.pi)) * ∫ t in Ioi (0 : ℝ), ∫ y in (-U)..U, H (y, t) := by
      rw [intervalIntegral_integral_swap (f := fun y t ↦ H (y, t)) hH_int]
    _ = (1 / (2 * Real.pi)) * ∫ t in Ioi (0 : ℝ), 2 * (g t * (U * Real.sinc (U * (w - t)))) := by
      congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp [H]; rw [intervalIntegral.integral_const_mul, integral_neg_self_cos_mul U (w - t)]; ring
    _ = (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), g t * (U * Real.sinc (U * (w - t))) := by
      rw [integral_const_mul]; ring

private lemma abs_pi_div_two_sub_integral_sinc_le {A : ℝ} (hA : 0 < A) :
    |Real.pi / 2 - ∫ u in (0 : ℝ)..A, Real.sinc u| ≤ 2 / A := by
  refine le_of_tendsto (TauCeti.Contour.tendsto_integral_sinc_atTop.sub_const _).abs ?_
  filter_upwards [eventually_ge_atTop A] with R hR
  have hcongr : ∫ u in A..R, Real.sinc u = ∫ u in A..R, u⁻¹ * Real.sin u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hR] at hu
      rw [Real.sinc_of_ne_zero (hA.trans_le hu.1).ne', div_eq_inv_mul, mul_comm]
  rw [intervalIntegral.integral_interval_sub_left (Real.continuous_sinc.intervalIntegrable _ _)
    (Real.continuous_sinc.intervalIntegrable _ _), hcongr]
  have h_inv_sq_cont : ContinuousOn (fun u : ℝ ↦ (u ^ 2)⁻¹) [[A, R]] :=
    (continuousOn_id.pow 2).inv₀ fun u hu ↦ by
      rw [Set.uIcc_of_le hR] at hu; exact pow_ne_zero 2 (hA.trans_le hu.1).ne'
  have hu'_int : IntervalIntegrable (fun u : ℝ ↦ -(u ^ 2)⁻¹) volume A R :=
    h_inv_sq_cont.neg.intervalIntegrable
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u hu ↦ by rw [Set.uIcc_of_le hR] at hu; exact hasDerivAt_inv (hA.trans_le hu.1).ne')
    (fun u _ ↦ ((hasDerivAt_id' u).cos.neg).congr_deriv (by simp))
    hu'_int (Real.continuous_sin.intervalIntegrable _ _)]
  simp only [Pi.neg_apply]
  have h_inv_sq_int : ∫ u in A..R, (u ^ 2)⁻¹ = A⁻¹ - R⁻¹ := by
    simp_rw [fun u : ℝ ↦ (show (u ^ 2)⁻¹ = u ^ (-2 : ℤ) by simp [zpow_neg])]
    rw [_root_.integral_zpow (Or.inr ⟨by norm_num, fun h0 ↦ by
      rw [Set.uIcc_of_le hR] at h0; linarith [h0.1]⟩)]
    norm_num; rw [inv_eq_one_div, inv_eq_one_div]; ring
  have h_int_bound : |∫ u in A..R, -(u ^ 2)⁻¹ * (-Real.cos u)| ≤ A⁻¹ - R⁻¹ := by
    refine (intervalIntegral.abs_integral_le_integral_abs hR).trans ?_
    refine (intervalIntegral.integral_mono_on hR
      (hu'_int.mul_continuousOn (by fun_prop)).abs h_inv_sq_cont.intervalIntegrable
      fun u _ ↦ ?_).trans_eq h_inv_sq_int
    rw [abs_mul, abs_neg, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg u))]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg u)) (Real.abs_cos_le_one u)
  have hbd : ∀ x > 0, |x⁻¹ * (-Real.cos x)| ≤ x⁻¹ := fun x hx ↦ by
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hx)]
    exact mul_le_of_le_one_right (inv_pos.mpr hx).le (Real.abs_cos_le_one x)
  have hsub := abs_sub_sub_le (hbd R (hA.trans_le hR)) (hbd A hA) h_int_bound
  linarith [show 2 / A = 2 * A⁻¹ by ring]

private lemma exists_taylor_remainder_bound {g : ℝ → ℝ} {w : ℝ} (hw : 0 < w)
    (hg_c1 : ContDiffOn ℝ 1 g (Ici 0)) (hg_twice : DifferentiableAt ℝ (deriv g) w) :
    ∀ ε > 0, ∃ δ > 0, δ < w ∧ ∀ t : ℝ, |t - w| < δ →
      |derivWithin g (Ici 0) t - derivWithin g (Ici 0) w -
        deriv (derivWithin g (Ici 0)) w * (t - w)| ≤ ε * |t - w| ∧
      |g t - g w - derivWithin g (Ici 0) w * (t - w) -
        (1 / 2 : ℝ) * deriv (derivWithin g (Ici 0)) w * (t - w) ^ 2| ≤ ε * |t - w| ^ 2 := by
  let g' : ℝ → ℝ := derivWithin g (Ici 0)
  intro ε hε
  have hg'_eq : ∀ t ∈ Ioi (0 : ℝ), g' t = deriv g t :=
    fun t ht ↦ derivWithin_of_mem_nhds (Ici_mem_nhds ht)
  have hg'_nhds : g' =ᶠ[𝓝 w] deriv g := by
    filter_upwards [Ioi_mem_nhds hw] with t ht; exact hg'_eq t ht
  have h_slope := hasDerivAt_iff_tendsto_slope.mp
    (hg'_nhds.differentiableAt_iff.mpr hg_twice).hasDerivAt
  rw [Metric.tendsto_nhdsWithin_nhds] at h_slope
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h_slope ε hε
  refine ⟨min δ₁ (w / 2), lt_min hδ₁_pos (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), fun t ht ↦ ?_⟩
  have h_lin : ∀ s : ℝ, |s - w| < min δ₁ (w / 2) →
      |g' s - g' w - deriv g' w * (s - w)| ≤ ε * |s - w| := fun s hs ↦ by
    by_cases hsw : s = w
    · subst hsw; simp
    · have h_est := hδ₁ hsw (by simpa [Real.dist_eq] using lt_of_lt_of_le hs (min_le_left _ _))
      rw [Real.dist_eq, slope_def_field] at h_est
      rw [(show g' s - g' w - deriv g' w * (s - w) =
          ((g' s - g' w) / (s - w) - deriv g' w) * (s - w) by
        field_simp [sub_ne_zero.mpr hsw]), abs_mul]
      exact mul_le_mul_of_nonneg_right h_est.le (abs_nonneg _)
  refine ⟨h_lin t ht, ?_⟩
  by_cases htw : t = w
  · subst htw; simp
  · let g'' : ℝ := deriv g' w
    let ψ : ℝ → ℝ := fun s ↦ g s - g w - g' w * (s - w) - (1 / 2 : ℝ) * g'' * (s - w) ^ 2
    have hψ_w : ψ w = 0 := by simp [ψ]
    have hψ_deriv : ∀ s : ℝ, |s - w| < min δ₁ (w / 2) →
        HasDerivAt ψ (g' s - g' w - g'' * (s - w)) s := fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [abs_lt.mp (lt_of_lt_of_le hs (min_le_right _ _))]
      have hg_hd : HasDerivAt g (g' s) s :=
        (hg'_eq s hs_pos).symm ▸ hasDerivAt_of_contDiffOn_Ici hg_c1 hs_pos
      exact (((hg_hd.sub_const (g w)).sub (((hasDerivAt_id' s).sub_const w).const_mul (g' w))).sub
        ((((hasDerivAt_id' s).sub_const w).pow 2).const_mul ((1 / 2 : ℝ) * g''))).congr_deriv
        (by norm_num; ring)
    have h_mvt : ∀ a b : ℝ, a < b → (∀ s ∈ Icc a b, |s - w| < min δ₁ (w / 2)) →
        (∀ s ∈ Icc a b, |s - w| ≤ |t - w|) → |ψ b - ψ a| ≤ ε * |t - w| * (b - a) := by
      intro a b hab hsub hsub_le
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ψ
        (fun s ↦ g' s - g' w - g'' * (s - w)) hab
        (fun s hs ↦ (hψ_deriv s (hsub s hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hψ_deriv s (hsub s (Ioo_subset_Icc_self hs)))
      rw [(show ψ b - ψ a = (g' ξ - g' w - g'' * (ξ - w)) * (b - a) by
        rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]), abs_mul,
        abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right ((h_lin ξ (hsub ξ (Ioo_subset_Icc_self hξ_mem))).trans
        (mul_le_mul_of_nonneg_left (hsub_le ξ (Ioo_subset_Icc_self hξ_mem)) hε.le))
        (sub_pos.mpr hab).le
    rcases lt_or_gt_of_ne htw with hlt | hgt
    · have hsub_le : ∀ s ∈ Icc t w, |s - w| ≤ |t - w| := fun s hs ↦ by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2),
          abs_sub_comm t w, abs_of_nonneg (sub_nonneg.mpr hlt.le)]; linarith [hs.1]
      have hb := h_mvt t w hlt (fun s hs ↦ (hsub_le s hs).trans_lt ht) hsub_le
      rw [hψ_w, zero_sub, abs_neg] at hb
      exact hb.trans_eq (by rw [abs_sub_comm t w, abs_of_pos (sub_pos.mpr hlt), sq]; ring)
    · have hsub_le : ∀ s ∈ Icc w t, |s - w| ≤ |t - w| := fun s hs ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr hgt.le)]
        linarith [hs.2]
      have hb := h_mvt w t hgt (fun s hs ↦ (hsub_le s hs).trans_lt ht) hsub_le
      rw [hψ_w, sub_zero] at hb
      exact hb.trans_eq (by rw [abs_of_pos (sub_pos.mpr hgt), sq]; ring)

private lemma abs_integral_zero_two_mul_sinc_sub_le {g : ℝ → ℝ} {w : ℝ} (hw : 0 < w)
    (hg_c1 : ContDiffOn ℝ 1 g (Ici 0)) (hg_twice : DifferentiableAt ℝ (deriv g) w) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ U : ℝ, 0 < U →
      |∫ t in (0 : ℝ)..(2 * w), (g t - g w) * (U * Real.sinc (U * (w - t)))| ≤ C₁ / U := by
  let g' : ℝ → ℝ := derivWithin g (Ici 0)
  let g'' : ℝ := deriv g' w
  let φ : ℝ → ℝ := fun t ↦ if t = w then -(g' w) else (g t - g w) / (w - t)
  let φ' : ℝ → ℝ :=
    fun t ↦ if t = w then -(1 / 2 : ℝ) * g'' else (g' t * (w - t) + (g t - g w)) / (w - t) ^ 2
  have hg_cont : ContinuousOn g (Ici 0) := hg_c1.continuousOn
  have hg'_cont : ContinuousOn g' (Ici 0) :=
    hg_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hg'_eq : ∀ t ∈ Ioi (0 : ℝ), g' t = deriv g t :=
    fun t ht ↦ derivWithin_of_mem_nhds (Ici_mem_nhds ht)
  have h_taylor := exists_taylor_remainder_bound hw hg_c1 hg_twice
  have hφw : φ w = -(g' w) := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hφ'w : φ' w = -(1 / 2 : ℝ) * g'' := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hφ_deriv_w : HasDerivAt φ (φ' w) w := by
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, _, hδ⟩ := h_taylor (ε / 2) (by positivity)
    refine ⟨δ, hδ_pos, fun {t} htw htd ↦ ?_⟩
    rw [Real.dist_eq] at htd ⊢
    obtain ⟨_, h_rem⟩ := hδ t htd
    change |g t - g w - g' w * (t - w) - (1 / 2 : ℝ) * g'' * (t - w) ^ 2| ≤
      ε / 2 * |t - w| ^ 2 at h_rem
    have htw_ne : t - w ≠ 0 := sub_ne_zero.mpr htw
    have hφt : φ t = (g t - g w) / (w - t) := by
      dsimp only [φ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h htw
    rw [(show slope φ w t - φ' w =
        -(g t - g w - g' w * (t - w) - (1 / 2 : ℝ) * g'' * (t - w) ^ 2) / (t - w) ^ 2 by
      rw [slope_def_field, hφt, hφw, hφ'w]
      field_simp [htw_ne, sub_ne_zero.mpr (Ne.symm htw)]; ring), abs_div, abs_neg, abs_pow]
    refine (div_lt_iff₀ (sq_pos_of_ne_zero (abs_ne_zero.mpr htw_ne))).mpr ?_
    nlinarith [sq_pos_of_ne_zero (abs_ne_zero.mpr htw_ne)]
  have hφ'_cont_w : ContinuousAt φ' w := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, _, hδ⟩ := h_taylor (ε / 4) (by positivity)
    refine ⟨δ, hδ_pos, fun {t} htd ↦ ?_⟩
    rw [Real.dist_eq] at htd ⊢
    by_cases htw : t = w
    · subst htw; simpa using hε
    · obtain ⟨h_lin, h_rem⟩ := hδ t htd
      change |g' t - g' w - g'' * (t - w)| ≤ ε / 4 * |t - w| at h_lin
      change |g t - g w - g' w * (t - w) - (1 / 2 : ℝ) * g'' * (t - w) ^ 2| ≤
        ε / 4 * |t - w| ^ 2 at h_rem
      have htw_ne : t - w ≠ 0 := sub_ne_zero.mpr htw
      have hφ't : φ' t = (g' t * (w - t) + (g t - g w)) / (w - t) ^ 2 := by
        dsimp only [φ']; exact ite_eq_right_iff.mpr fun h ↦ absurd h htw
      rw [(show φ' t - φ' w = (-(g' t - g' w - g'' * (t - w)) * (t - w) +
          (g t - g w - g' w * (t - w) - (1 / 2 : ℝ) * g'' * (t - w) ^ 2)) / (t - w) ^ 2 by
        rw [hφ't, hφ'w]; field_simp [htw_ne, sub_ne_zero.mpr (Ne.symm htw)]; ring),
        abs_div, abs_pow]
      refine (div_lt_iff₀ (sq_pos_of_ne_zero (abs_ne_zero.mpr htw_ne))).mpr ?_
      have h_tri := abs_add_le (-(g' t - g' w - g'' * (t - w)) * (t - w))
        (g t - g w - g' w * (t - w) - (1 / 2 : ℝ) * g'' * (t - w) ^ 2)
      rw [abs_mul, abs_neg] at h_tri
      have h1 : |g' t - g' w - g'' * (t - w)| * |t - w| ≤ (ε / 4) * |t - w| ^ 2 := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h_lin (abs_nonneg _)
      nlinarith [sq_pos_of_ne_zero (abs_ne_zero.mpr htw_ne)]
  have hφ_deriv_Ioo : ∀ t ∈ Ioo (0 : ℝ) (2 * w), HasDerivAt φ (φ' t) t := fun t ht ↦ by
    by_cases htw : t = w
    · subst htw; exact hφ_deriv_w
    · have hg_hd : HasDerivAt g (g' t) t :=
        (hg'_eq t ht.1).symm ▸ hasDerivAt_of_contDiffOn_Ici hg_c1 ht.1
      have h_den : HasDerivAt (fun s : ℝ ↦ w - s) (-1) t :=
        ((hasDerivAt_const t w).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have h_eq : φ =ᶠ[𝓝 t] fun s ↦ (g s - g w) / (w - s) := by
        filter_upwards [isOpen_ne.mem_nhds htw] with s hs
        dsimp only [φ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs
      refine (((hg_hd.sub_const (g w)).div h_den
        (sub_ne_zero.mpr (Ne.symm htw))).congr_of_eventuallyEq h_eq).congr_deriv ?_
      dsimp only [φ']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h htw]; ring
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) (2 * w)) := fun t ht ↦ by
    by_cases htw : t = w
    · subst htw; exact hφ_deriv_w.continuousAt.continuousWithinAt
    · refine (((hg_cont.mono Icc_subset_Ici_self t ht).fun_sub continuousWithinAt_const).div
        (continuousWithinAt_const.fun_sub continuousWithinAt_id)
        (sub_ne_zero.mpr (Ne.symm htw))).congr_of_eventuallyEq ?_
        (by dsimp only [φ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h htw)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds htw)] with s hs
      dsimp only [φ]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs
  have hφ'_cont : ContinuousOn φ' (Icc (0 : ℝ) (2 * w)) := fun t ht ↦ by
    by_cases htw : t = w
    · subst htw; exact hφ'_cont_w.continuousWithinAt
    · have h_num : ContinuousWithinAt (fun s ↦ g' s * (w - s) + (g s - g w)) (Icc 0 (2 * w)) t :=
        ((hg'_cont.mono Icc_subset_Ici_self t ht).fun_mul
          (continuousWithinAt_const.fun_sub continuousWithinAt_id)).fun_add
          ((hg_cont.mono Icc_subset_Ici_self t ht).fun_sub continuousWithinAt_const)
      refine (h_num.div ((continuousWithinAt_const.fun_sub continuousWithinAt_id).fun_pow 2)
        (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm htw)))).congr_of_eventuallyEq
        ?_ (by dsimp only [φ']; exact ite_eq_right_iff.mpr fun h ↦ absurd h htw)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds htw)] with s hs
      dsimp only [φ']; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs
  have hφ'_int : IntervalIntegrable φ' volume 0 (2 * w) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2 hφ'_cont.integrableOn_Icc
  have hφ'_abs_nn : 0 ≤ ∫ t in (0 : ℝ)..(2 * w), |φ' t| :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
  refine ⟨|φ (2 * w)| + |φ 0| + ∫ t in (0 : ℝ)..(2 * w), |φ' t|, by positivity, fun U hU ↦ ?_⟩
  have h_congr : ∫ t in (0 : ℝ)..(2 * w), (g t - g w) * (U * Real.sinc (U * (w - t))) =
      ∫ t in (0 : ℝ)..(2 * w), φ t * Real.sin (U * (w - t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    by_cases htw : t = w
    · subst htw; simp [φ]
    · dsimp only [φ]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h htw,
        Real.sinc_of_ne_zero (mul_ne_zero hU.ne' (sub_ne_zero.mpr (Ne.symm htw)))]
      field_simp [hU.ne', sub_ne_zero.mpr (Ne.symm htw)]
  let v : ℝ → ℝ := fun t ↦ Real.cos (U * (w - t)) / U
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (Real.sin (U * (w - t))) t := fun t ↦
    ((by simpa using ((hasDerivAt_const t w).sub (hasDerivAt_id' t)).const_mul U :
      HasDerivAt (fun x : ℝ ↦ U * (w - x)) (-U) t).cos.div_const U).congr_deriv
      (by field_simp [hU.ne'])
  have hv_cont : Continuous v := by fun_prop
  rw [h_congr, intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * w)] using hφ_cont)
    hv_cont.continuousOn
    (by simpa [min_eq_left (by linarith : (0 : ℝ) ≤ 2 * w),
      max_eq_right (by linarith : (0 : ℝ) ≤ 2 * w)] using hφ_deriv_Ioo)
    (fun t _ ↦ hv_deriv t) hφ'_int (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hv_bd : ∀ t : ℝ, |v t| ≤ 1 / U := fun t ↦ by
    dsimp [v]; rw [abs_div, abs_of_pos hU]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hU.le
  have h_bd : ∀ t : ℝ, |φ t * v t| ≤ |φ t| * (1 / U) := fun t ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_bd t) (abs_nonneg _)
  have h_int_bd : |∫ t in (0 : ℝ)..(2 * w), φ' t * v t| ≤
      (∫ t in (0 : ℝ)..(2 * w), |φ' t|) / U := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    refine (intervalIntegral.integral_mono_on (by linarith)
      (hφ'_int.mul_continuousOn hv_cont.continuousOn).abs (hφ'_int.abs.mul_const _)
      fun t _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_bd t) (abs_nonneg _)).trans_eq
      (by rw [intervalIntegral.integral_mul_const, mul_one_div])
  have hsub := abs_sub_sub_le (h_bd (2 * w)) (h_bd 0) h_int_bd
  linarith [show (|φ (2 * w)| + |φ 0| + ∫ t in (0 : ℝ)..(2 * w), |φ' t|) / U =
    |φ (2 * w)| * (1 / U) + |φ 0| * (1 / U) + (∫ t in (0 : ℝ)..(2 * w), |φ' t|) / U by ring]

private lemma abs_integral_Ioi_two_mul_sinc_le {F : ℝ → ℝ} {c w : ℝ}
    (hc : 0 < c) (hw : 0 < w) (hF_nonneg : ∀ t ≥ 0, 0 ≤ F t) (hF_le_one : ∀ t ≥ 0, F t ≤ 1)
    (hF_mono : MonotoneOn F (Ici 0)) (hF_contDiff : ContDiffOn ℝ 1 F (Ici 0)) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ U : ℝ, 0 < U →
      |∫ t in Ioi (2 * w),
        (Real.exp (c * (w - t)) * F t) * (U * Real.sinc (U * (w - t)))| ≤ C₃ / U := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (c * (w - t)) * F t
  let C₃ : ℝ := 2 * Real.exp (-c * w) / w +
    (c / w + 1 / w ^ 2) * (Real.exp (-c * w) / c) + Real.exp (-c * w) / w
  refine ⟨C₃, by positivity, fun U hU ↦ ?_⟩
  have h_int := integrableOn_exp_mul_sinc (a := 2 * w) (w := w) (by linarith) hc hU
    hF_nonneg hF_le_one hF_contDiff.continuousOn
  have htend := intervalIntegral_tendsto_integral_Ioi (2 * w) h_int tendsto_id
  dsimp only [id_eq] at htend
  refine le_of_tendsto htend.abs ?_
  filter_upwards [eventually_ge_atTop (2 * w)] with R hR
  have hcongr : ∫ t in (2 * w)..R, g t * (U * Real.sinc (U * (w - t))) =
      ∫ t in (2 * w)..R, (g t / (t - w)) * Real.sin (U * (t - w)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hR] at ht
      rw [Real.sinc_of_ne_zero (mul_ne_zero hU.ne' (by linarith [ht.1])),
        (show U * (w - t) = -(U * (t - w)) by ring), Real.sin_neg]
      field_simp [hU.ne', (by linarith [ht.1] : t - w ≠ 0)]
  rw [hcongr]
  let h : ℝ → ℝ := fun t ↦ g t / (t - w)
  let h' : ℝ → ℝ := fun t ↦
    ((-c * g t + Real.exp (c * (w - t)) * deriv F t) * (t - w) - g t) / (t - w) ^ 2
  let v : ℝ → ℝ := fun t ↦ -Real.cos (U * (t - w)) / U
  have hv_cont : Continuous v := by fun_prop
  have hd_cont : ContinuousOn (deriv F) (Icc (2 * w) R) :=
    continuousOn_deriv_Icc_of_pos hF_contDiff (by linarith)
  have hd_int : IntervalIntegrable (deriv F) volume (2 * w) R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR).2 hd_cont.integrableOn_Icc
  have hh_deriv : ∀ t ∈ [[2 * w, R]], HasDerivAt h (h' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hR] at ht
    have h1 : HasDerivAt (fun x ↦ c * (w - x)) (-c) t := by
      simpa using ((hasDerivAt_const t w).sub (hasDerivAt_id' t)).const_mul c
    have hg_d : HasDerivAt g (-c * g t + Real.exp (c * (w - t)) * deriv F t) t :=
      (h1.exp.mul (hasDerivAt_of_contDiffOn_Ici hF_contDiff (by linarith [ht.1]))).congr_deriv
        (by dsimp [g]; ring)
    exact (hg_d.div (by simpa using (hasDerivAt_id' t).sub_const w :
      HasDerivAt (fun x ↦ x - w) 1 t) (by linarith [ht.1])).congr_deriv (by dsimp [h']; ring)
  have hv_deriv : ∀ t ∈ [[2 * w, R]], HasDerivAt v (Real.sin (U * (t - w))) t := fun t _ ↦
    ((by simpa using ((hasDerivAt_id' t).sub_const w).const_mul U :
      HasDerivAt (fun x ↦ U * (x - w)) U t).cos.neg.div_const U).congr_deriv
      (by field_simp [hU.ne'])
  have hh'_cont : ContinuousOn h' (Icc (2 * w) R) := by
    have hg_cont : ContinuousOn g (Icc (2 * w) R) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (hF_contDiff.continuousOn.mono fun t ht ↦ mem_Ici.mpr (by linarith [ht.1]))
    refine ((((hg_cont.const_mul (-c)).add
      ((Continuous.continuousOn (by fun_prop)).mul hd_cont)).mul
      (continuousOn_id.sub continuousOn_const)).sub hg_cont).div
      ((continuousOn_id.sub continuousOn_const).pow 2) fun t ht ↦ pow_ne_zero 2 (by linarith [ht.1])
  have hh'_int : IntervalIntegrable h' volume (2 * w) R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR).2 hh'_cont.integrableOn_Icc
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hh_deriv hv_deriv hh'_int
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h_g_bd : ∀ t ≥ 2 * w, 0 ≤ g t ∧ g t ≤ Real.exp (c * (w - t)) ∧
      Real.exp (c * (w - t)) ≤ Real.exp (-c * w) := fun t ht ↦
    ⟨mul_nonneg (Real.exp_pos _).le (hF_nonneg t (by linarith)),
      mul_le_of_le_one_right (Real.exp_pos _).le (hF_le_one t (by linarith)),
      Real.exp_le_exp.mpr (by nlinarith)⟩
  have hv_bd : ∀ t : ℝ, |v t| ≤ 1 / U := fun t ↦ by
    dsimp [v]; rw [abs_div, abs_neg, abs_of_pos hU]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hU.le
  have hh_bd : ∀ t ≥ 2 * w, |h t| ≤ Real.exp (-c * w) / w := fun t ht ↦ by
    obtain ⟨hgn, hgle, hexp⟩ := h_g_bd t ht
    dsimp [h]; rw [abs_div, abs_of_nonneg hgn, abs_of_pos (by linarith)]
    exact div_le_div₀ (Real.exp_pos _).le (hgle.trans hexp) hw (by linarith)
  have hh'_bd : ∀ t ∈ Icc (2 * w) R,
      |h' t| ≤ (c / w + 1 / w ^ 2) * Real.exp (c * (w - t)) +
        (Real.exp (-c * w) / w) * deriv F t := fun t ht ↦ by
    obtain ⟨hgn, hgle, hexp⟩ := h_g_bd t ht.1
    have htw : w ≤ t - w := by linarith [ht.1]
    have htw_pos : 0 < t - w := lt_of_lt_of_le hw htw
    have hd_nn : 0 ≤ deriv F t := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (a := 0) (by linarith [ht.1, hw]))]
      exact hF_mono.derivWithin_nonneg
    have h1 : |-c * g t / (t - w)| ≤ (c / w) * Real.exp (c * (w - t)) := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hc, abs_of_nonneg hgn, abs_of_pos htw_pos]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hgle hc.le) hw htw).trans_eq
        (by ring)
    have h2 : |Real.exp (c * (w - t)) * deriv F t / (t - w)| ≤
        (Real.exp (-c * w) / w) * deriv F t := by
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le hd_nn) htw_pos.le)]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hexp hd_nn) hw htw).trans_eq
        (by ring)
    have h3 : |g t / (t - w) ^ 2| ≤ (1 / w ^ 2) * Real.exp (c * (w - t)) := by
      rw [abs_of_nonneg (div_nonneg hgn (sq_nonneg _))]
      exact (div_le_div₀ (Real.exp_pos _).le hgle (sq_pos_of_pos hw)
        (pow_le_pow_left₀ hw.le htw 2)).trans_eq (by ring)
    rw [(show h' t = -c * g t / (t - w) + Real.exp (c * (w - t)) * deriv F t / (t - w) -
        g t / (t - w) ^ 2 by dsimp [h']; field_simp [htw_pos.ne'])]
    calc |(-c * g t / (t - w) + Real.exp (c * (w - t)) * deriv F t / (t - w)) -
            g t / (t - w) ^ 2|
        ≤ |-c * g t / (t - w) + Real.exp (c * (w - t)) * deriv F t / (t - w)| +
            |g t / (t - w) ^ 2| := abs_sub _ _
      _ ≤ |-c * g t / (t - w)| + |Real.exp (c * (w - t)) * deriv F t / (t - w)| +
            |g t / (t - w) ^ 2| := by gcongr; exact abs_add_le _ _
      _ ≤ (c / w + 1 / w ^ 2) * Real.exp (c * (w - t)) +
            (Real.exp (-c * w) / w) * deriv F t := by linarith
  have h_exp_int : ∫ t in (2 * w)..R, Real.exp (c * (w - t)) ≤ Real.exp (-c * w) / c := by
    have hd : ∀ t : ℝ, HasDerivAt (fun x ↦ -Real.exp (c * (w - x)) / c)
        (Real.exp (c * (w - t))) t := fun t ↦
      ((by simpa using ((hasDerivAt_const t w).sub (hasDerivAt_id' t)).const_mul c :
        HasDerivAt (fun x ↦ c * (w - x)) (-c) t).exp.neg.div_const c).congr_deriv
        (by field_simp [hc.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hle : 0 ≤ Real.exp (c * (w - R)) / c := div_nonneg (Real.exp_pos _).le hc.le
    linarith [show -Real.exp (c * (w - R)) / c - -Real.exp (c * (w - 2 * w)) / c =
      Real.exp (-c * w) / c - Real.exp (c * (w - R)) / c by ring_nf]
  have h_derivF_int : ∫ t in (2 * w)..R, deriv F t ≤ 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
      rw [Set.uIcc_of_le hR] at ht
      exact hasDerivAt_of_contDiffOn_Ici hF_contDiff (by linarith [ht.1])) hd_int]
    linarith [hF_le_one R (by linarith), hF_nonneg (2 * w) (by linarith)]
  have h_tail_int_bd : |∫ t in (2 * w)..R, h' t * v t| ≤
      ((c / w + 1 / w ^ 2) * (Real.exp (-c * w) / c) + Real.exp (-c * w) / w) / U := by
    have h_rhs_int : IntervalIntegrable
        (fun t ↦ ((c / w + 1 / w ^ 2) * Real.exp (c * (w - t)) +
          (Real.exp (-c * w) / w) * deriv F t) * (1 / U)) volume (2 * w) R :=
      (((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _).add
        (hd_int.const_mul _)).mul_const _
    calc |∫ t in (2 * w)..R, h' t * v t|
        ≤ ∫ t in (2 * w)..R, |h' t * v t| := intervalIntegral.abs_integral_le_integral_abs hR
      _ ≤ ∫ t in (2 * w)..R, ((c / w + 1 / w ^ 2) * Real.exp (c * (w - t)) +
            (Real.exp (-c * w) / w) * deriv F t) * (1 / U) :=
        intervalIntegral.integral_mono_on hR (hh'_int.mul_continuousOn hv_cont.continuousOn).abs
          h_rhs_int fun t ht ↦ by
            rw [abs_mul]
            exact mul_le_mul (hh'_bd t ht) (hv_bd t) (abs_nonneg _)
              ((abs_nonneg _).trans (hh'_bd t ht))
      _ = ((c / w + 1 / w ^ 2) * (∫ t in (2 * w)..R, Real.exp (c * (w - t))) +
            (Real.exp (-c * w) / w) * (∫ t in (2 * w)..R, deriv F t)) / U := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
          ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _) (hd_int.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_one_div]
      _ ≤ ((c / w + 1 / w ^ 2) * (Real.exp (-c * w) / c) + Real.exp (-c * w) / w) / U :=
        div_le_div_of_nonneg_right (by
          simpa only [mul_one] using add_le_add
            (mul_le_mul_of_nonneg_left h_exp_int (by positivity))
            (mul_le_mul_of_nonneg_left h_derivF_int (by positivity))) hU.le
  have h_end_bd : ∀ t ≥ 2 * w, |h t * v t| ≤ (Real.exp (-c * w) / w) * (1 / U) := fun t ht ↦ by
    rw [abs_mul]; exact mul_le_mul (hh_bd t ht) (hv_bd t) (abs_nonneg _) (by positivity)
  have hsub := abs_sub_sub_le (h_end_bd R hR) (h_end_bd (2 * w) le_rfl) h_tail_int_bd
  linarith [show C₃ / U = (Real.exp (-c * w) / w) * (1 / U) + (Real.exp (-c * w) / w) * (1 / U) +
    ((c / w + 1 / w ^ 2) * (Real.exp (-c * w) / c) + Real.exp (-c * w) / w) / U by
      simp only [C₃]; ring]

/-- Quantitative $O(U^{-1})$ convergence rate for the symmetrically truncated Bromwich inversion
integral `truncatedBromwich F c U w` of a bounded monotone $C^1$ profile `F` on `[0, ∞)` that is
twice differentiable at `w > 0`. -/
theorem abs_truncatedBromwich_sub_le {F : ℝ → ℝ} {c w : ℝ}
    (hc : 0 < c) (hw : 0 < w)
    (hF_nonneg : ∀ t ≥ 0, 0 ≤ F t) (hF_le_one : ∀ t ≥ 0, F t ≤ 1)
    (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_contDiff : ContDiffOn ℝ 1 F (Set.Ici 0))
    (hF_twice : DifferentiableAt ℝ (deriv F) w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : ℝ, 0 < U →
      |truncatedBromwich F c U w - F w| ≤ C / U := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (c * (w - t)) * F t
  have hg_c1 : ContDiffOn ℝ 1 g (Ici 0) := (ContDiff.contDiffOn (by fun_prop)).mul hF_contDiff
  have hg_twice : DifferentiableAt ℝ (deriv g) w := by
    have h_eq : deriv g =ᶠ[𝓝 w]
        fun t ↦ -c * Real.exp (c * (w - t)) * F t + Real.exp (c * (w - t)) * deriv F t := by
      filter_upwards [Ioi_mem_nhds hw] with t ht
      have h1 : HasDerivAt (fun x ↦ c * (w - x)) (-c) t := by
        simpa using ((hasDerivAt_const t w).sub (hasDerivAt_id' t)).const_mul c
      exact ((h1.exp.mul (hasDerivAt_of_contDiffOn_Ici hF_contDiff ht)).congr_deriv
        (by ring)).deriv
    refine h_eq.differentiableAt_iff.mpr ?_
    have hF_d := (hasDerivAt_of_contDiffOn_Ici hF_contDiff hw).differentiableAt
    have hexp_d : DifferentiableAt ℝ (fun t ↦ Real.exp (c * (w - t))) w := by fun_prop
    exact ((hexp_d.const_mul (-c)).mul hF_d).add (hexp_d.mul hF_twice)
  obtain ⟨C₁, hC₁, h_piece1⟩ := abs_integral_zero_two_mul_sinc_sub_le hw hg_c1 hg_twice
  obtain ⟨C₃, hC₃, h_piece3⟩ :=
    abs_integral_Ioi_two_mul_sinc_le hc hw hF_nonneg hF_le_one hF_mono hF_contDiff
  let C₂ : ℝ := 4 / (Real.pi * w)
  refine ⟨C₁ / Real.pi + C₂ + C₃ / Real.pi, by positivity, fun U hU ↦ ?_⟩
  rw [truncatedBromwich_eq_integral_sinc hc hU hF_nonneg hF_le_one hF_contDiff.continuousOn]
  have h_int_full := integrableOn_exp_mul_sinc (a := 0) (w := w) le_rfl hc hU
    hF_nonneg hF_le_one hF_contDiff.continuousOn
  have h_split : ∫ t in Ioi (0 : ℝ), g t * (U * Real.sinc (U * (w - t))) =
      (∫ t in (0 : ℝ)..(2 * w), g t * (U * Real.sinc (U * (w - t)))) +
        ∫ t in Ioi (2 * w), g t * (U * Real.sinc (U * (w - t))) := by
    have hu := setIntegral_union (Ioc_disjoint_Ioi (le_refl (2 * w))) measurableSet_Ioi
      (h_int_full.mono_set Ioc_subset_Ioi_self) (h_int_full.mono_set (Ioi_subset_Ioi (by linarith)))
    rw [Ioc_union_Ioi_eq_Ioi (by linarith)] at hu
    rw [hu, intervalIntegral.integral_of_le (by linarith)]
  have h_sub_split : ∫ t in (0 : ℝ)..(2 * w), g t * (U * Real.sinc (U * (w - t))) =
      (∫ t in (0 : ℝ)..(2 * w), (g t - g w) * (U * Real.sinc (U * (w - t)))) +
        g w * ∫ t in (0 : ℝ)..(2 * w), U * Real.sinc (U * (w - t)) := by
    have hK_cont : Continuous (fun t : ℝ ↦ U * Real.sinc (U * (w - t))) := by fun_prop
    have hg_cont : ContinuousOn g (Icc 0 (2 * w)) :=
      (Continuous.continuousOn (by fun_prop)).mul
        (hF_contDiff.continuousOn.mono Icc_subset_Ici_self)
    have h1_int : IntervalIntegrable
        (fun t : ℝ ↦ (g t - g w) * (U * Real.sinc (U * (w - t)))) volume 0 (2 * w) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
        ((hg_cont.sub continuousOn_const).mul hK_cont.continuousOn).integrableOn_Icc
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1_int
      ((hK_cont.intervalIntegrable _ _).const_mul (g w))]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have h_sinc_eval : ∫ t in (0 : ℝ)..(2 * w), U * Real.sinc (U * (w - t)) =
      2 * ∫ u in (0 : ℝ)..(U * w), Real.sinc u := by
    have hcongr : ∫ t in (0 : ℝ)..(2 * w), U * Real.sinc (U * (w - t)) =
        U * ∫ t in (0 : ℝ)..(2 * w), Real.sinc (U * w - U * t) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring_nf
    rw [hcongr, intervalIntegral.mul_integral_comp_sub_mul (f := Real.sinc) (a := 0) (b := 2 * w)
      U (U * w), show U * w - U * (2 * w) = -(U * w) by ring, show U * w - U * 0 = U * w by ring]
    have h_split_u := intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (μ := volume) (-(U * w)) 0)
      (Real.continuous_sinc.intervalIntegrable (μ := volume) 0 (U * w))
    have h_neg : ∫ u in (-(U * w))..0, Real.sinc u = ∫ u in (0 : ℝ)..(U * w), Real.sinc u := by
      simpa [Real.sinc_neg] using
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := U * w) Real.sinc).symm
    rw [← h_split_u, h_neg, two_mul]
  have h_g_eq : (fun t : ℝ ↦ Real.exp (c * (w - t)) * F t * (U * Real.sinc (U * (w - t)))) =
      fun t ↦ g t * (U * Real.sinc (U * (w - t))) := rfl
  have h_err_eq : (1 / Real.pi) * (∫ t in Ioi (0 : ℝ), g t * (U * Real.sinc (U * (w - t)))) - F w =
      (1 / Real.pi) * (∫ t in (0 : ℝ)..(2 * w), (g t - g w) * (U * Real.sinc (U * (w - t)))) +
      (-(2 * F w / Real.pi) * (Real.pi / 2 - ∫ u in (0 : ℝ)..(U * w), Real.sinc u)) +
      (1 / Real.pi) * ∫ t in Ioi (2 * w), g t * (U * Real.sinc (U * (w - t))) := by
    rw [h_split, h_sub_split, h_sinc_eval, (show g w = F w by dsimp [g]; simp)]
    set I₁ := ∫ t in (0 : ℝ)..(2 * w), (g t - F w) * (U * Real.sinc (U * (w - t)))
    set I₂ := ∫ u in (0 : ℝ)..(U * w), Real.sinc u
    set I₃ := ∫ t in Ioi (2 * w), g t * (U * Real.sinc (U * (w - t)))
    field_simp [Real.pi_ne_zero]; ring
  rw [h_g_eq, h_err_eq]
  have h_p1 : |(1 / Real.pi) *
      ∫ t in (0 : ℝ)..(2 * w), (g t - g w) * (U * Real.sinc (U * (w - t)))| ≤
      (C₁ / Real.pi) / U := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    exact (mul_le_mul_of_nonneg_left (h_piece1 U hU)
      (one_div_pos.mpr Real.pi_pos).le).trans_eq (by ring)
  have h_p2 : |-(2 * F w / Real.pi) * (Real.pi / 2 - ∫ u in (0 : ℝ)..(U * w), Real.sinc u)| ≤
      C₂ / U := by
    have hFw_bd : |F w| ≤ 1 := by
      rw [abs_of_nonneg (hF_nonneg w hw.le)]; exact hF_le_one w hw.le
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    exact (mul_le_mul (div_le_div_of_nonneg_right (show 2 * |F w| ≤ 2 * 1 by linarith)
      Real.pi_pos.le) (abs_pi_div_two_sub_integral_sinc_le (mul_pos hU hw)) (abs_nonneg _)
      (by positivity)).trans_eq (by simp only [C₂]; ring)
  have h_p3 : |(1 / Real.pi) *
      ∫ t in Ioi (2 * w), g t * (U * Real.sinc (U * (w - t)))| ≤ (C₃ / Real.pi) / U := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    exact (mul_le_mul_of_nonneg_left (h_piece3 U hU)
      (one_div_pos.mpr Real.pi_pos).le).trans_eq (by ring)
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h_p1 h_p2))
    h_p3)).trans_eq (by ring)

end LaplaceTransform
