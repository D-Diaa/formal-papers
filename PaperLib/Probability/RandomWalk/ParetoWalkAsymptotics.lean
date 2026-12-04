/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ExtremeValue.LocalSubexponential

import PaperLib.Probability.RandomWalk.LocalSubexponentialWalk
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Group.Convolution.Translation
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Pareto Witnesses and Mean-Zero Necessity for Heavy-Tailed Random Walks

Instantiates `ProbabilityTheory.tendsto_convolutionPower_div_of_centered_rpow_moment`
(`PaperLib.Probability.RandomWalk.LocalSubexponentialWalk`) on a centered $\mathrm{Pareto}(3)$
random walk and proves a separation theorem showing that the centering hypothesis
$\int_{\mathbb{R}} y\,\mu(\mathrm{d}y) = 0$ cannot be omitted, proved unconditionally under
standard Lean axioms via `ProbabilityTheory.paretoMeasure`,
`TauCeti.Probability.Distributions.Pareto.Basic`, and
`TauCeti.MeasureTheory.Group.Convolution.Translation`.

## Main results

- `PaperLib.ProbabilityTheory.tendsto_convolutionPower_div_of_centered_rpow_moment_pareto_three`:
  positive centered $\mathrm{Pareto}(3)$ witness satisfying uniform linear-region local
  large-deviation asymptotics for $x \ge n$.
- `PaperLib.ProbabilityTheory.exists_not_tendsto_convolutionPower_div_of_nonzero_mean`:
  negative separation witness showing that an uncentered $\mathrm{Pareto}(3)$ probability measure
  satisfies all remaining moment, local long-tail, almost-decreasing, $O$-regular variation, and
  scale-$x^{2/3}$ local shift-insensitivity hypotheses while failing linear-region asymptotics.

## References

* D. Denisov, A. B. Dieker, and V. Shneer, *Large deviations for random walks under
  subexponentiality: the big-jump domain*, Ann. Probab. (2008), Corollary 2.1.
* B. von Bahr and C.-G. Esseen, *Inequalities for the $r$th absolute moment of a sum of random
  variables, $1 \le r \le 2$*, Ann. Math. Statist. (1965).
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Probability
  Theory and Stochastic Modelling 99, Springer Nature Switzerland, Ch. 1 & Ch. 4,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* [V. I. Bogachev, *Measure Theory*, Vol. I–II][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Ch. 3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

random walk, heavy-tailed distribution, Pareto distribution, local subexponential,
large deviations, von Bahr-Esseen
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal Topology Asymptotics MeasureTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pareto Measure Identification, Moments, and Local Tail Equivalence -/

private lemma withDensity_paretoThree_eq_paretoMeasure :
    volume.withDensity
      (fun x : ℝ ↦ if 1 < x then ENNReal.ofReal (2 * x ^ (-3 : ℝ)) else 0) =
      paretoMeasure 1 2 := by
  refine withDensity_congr_ae ?_
  filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le), paretoPDF_of_lt hlt]
  · rw [ite_eq_left hgt, paretoPDF_of_le hgt.le]
    norm_num

private lemma paretoMeasure_one_two_Ioc_eq {x : ℝ} (hx : 1 ≤ x) :
    (paretoMeasure 1 2).real (Ioc x (x + 1)) = x ^ (-2 : ℝ) - (x + 1) ^ (-2 : ℝ) := by
  have : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  rw [Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith : x ≤ x + 1),
    TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_two,
    TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_two,
    ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx1 : 0 < x + 1 := by linarith
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
    Real.rpow_neg hx1.le, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_two, Real.rpow_two, div_pow, div_pow, one_pow, one_div, one_div]
  ring

private lemma paretoMeasure_one_two_Ioc_isEquivalent :
    (fun x : ℝ ↦ (paretoMeasure 1 2).real (Ioc x (x + 1))) ~[atTop]
      (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by positivity)]
  have heq :
      (fun x : ℝ ↦ (paretoMeasure 1 2).real (Ioc x (x + 1)) / (2 * x ^ (-3 : ℝ))) =ᶠ[atTop]
        fun x : ℝ ↦ (1 + (1 / 2 : ℝ) * x⁻¹) / (1 + x⁻¹) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hx1 : 0 < x + 1 := by linarith
    rw [paretoMeasure_one_two_Ioc_eq hx, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx0.le, Real.rpow_neg hx1.le, Real.rpow_natCast, Real.rpow_natCast,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast]
    field_simp [hx0.ne', hx1.ne']
    ring
  refine Tendsto.congr' heq.symm ?_
  have h0 : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hdiv : Tendsto (fun x : ℝ ↦ (1 + (1 / 2 : ℝ) * x⁻¹) / (1 + x⁻¹) ^ 2) atTop
      (𝓝 ((1 + (1 / 2 : ℝ) * 0) / (1 + 0) ^ 2)) :=
    (tendsto_const_nhds.add (h0.const_mul (1 / 2 : ℝ))).div
      ((tendsto_const_nhds.add h0).pow 2) (by norm_num)
  simpa using hdiv

private lemma paretoMeasure_one_two_integrable_abs_rpow :
    Integrable (fun y : ℝ ↦ |y| ^ (3 / 2 : ℝ)) (paretoMeasure 1 2) := by
  have hint := (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one zero_lt_two
    (3 / 2 : ℝ)).mpr (by norm_num)
  refine hint.congr ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 2).mono fun y hy ↦ ?_)
  dsimp only
  rw [abs_of_nonneg (zero_le_one.trans hy)]

private lemma paretoMeasure_sub_two_integrable_abs_rpow :
    Integrable (fun y : ℝ ↦ |y| ^ (3 / 2 : ℝ)) ((paretoMeasure 1 2).map (fun x : ℝ ↦ x - 2)) := by
  have : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  have hsub_meas : Measurable (fun x : ℝ ↦ x - 2) := measurable_id.sub_const 2
  have hcont : Continuous (fun y : ℝ ↦ |y| ^ (3 / 2 : ℝ)) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)
  rw [integrable_map_measure hcont.aestronglyMeasurable hsub_meas.aemeasurable]
  refine (paretoMeasure_one_two_integrable_abs_rpow.const_mul ((3 : ℝ) ^ (3 / 2 : ℝ))).mono'
    (hcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable ?_
  filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 2] with x hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  dsimp only [Function.comp_def, Pi.mul_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg x), abs_of_nonneg hx0]
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)

private lemma paretoMeasure_sub_two_integral_id :
    ∫ y, y ∂((paretoMeasure 1 2).map (fun x : ℝ ↦ x - 2)) = 0 := by
  have : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  have hsub_meas : Measurable (fun x : ℝ ↦ x - 2) := measurable_id.sub_const 2
  have hint_id : Integrable (fun x : ℝ ↦ x) (paretoMeasure 1 2) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one zero_lt_two).mpr one_lt_two
  have hmean_pareto : ∫ x : ℝ, x ∂paretoMeasure 1 2 = 2 := by
    rw [TauCeti.Probability.integral_id_paretoMeasure zero_lt_one one_lt_two]
    norm_num
  change ∫ y, id y ∂((paretoMeasure 1 2).map (fun x : ℝ ↦ x - 2)) = 0
  rw [integral_map hsub_meas.aemeasurable measurable_id.aestronglyMeasurable]
  dsimp only [id_eq]
  rw [integral_sub hint_id (integrable_const (2 : ℝ)), integral_const,
    probReal_univ, smul_eq_mul, one_mul, hmean_pareto, sub_self]

private lemma isLocalLongTailed_of_isEquivalent_paretoThree {μ : Measure ℝ}
    (heq : (fun x : ℝ ↦ μ.real (Ioc x (x + 1))) ~[atTop] (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ))) :
    IsLocalLongTailed μ 1 := by
  rw [isLocalLongTailed_iff]
  have hpos : ∀ᶠ x in atTop, 0 < μ.real (Ioc x (x + 1)) := by
    have htend : Tendsto (fun x : ℝ ↦ μ.real (Ioc x (x + 1)) / (2 * x ^ (-3 : ℝ))) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by positivity)).mp heq
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      htend.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x _ hdiv_pos
    exact (div_pos_iff_of_pos_right (by positivity)).mp hdiv_pos
  refine ⟨zero_lt_one, hpos, fun y ↦ ?_⟩
  have hbase :
      Tendsto (fun x : ℝ ↦ (2 * (x + y) ^ (-3 : ℝ)) / (2 * x ^ (-3 : ℝ))) atTop (𝓝 1) := by
    have heq' : (fun x : ℝ ↦ (2 * (x + y) ^ (-3 : ℝ)) / (2 * x ^ (-3 : ℝ))) =ᶠ[atTop]
        fun x : ℝ ↦ ((1 + y * x⁻¹) ^ 3)⁻¹ := by
      filter_upwards [eventually_gt_atTop (max 0 (-y))] with x hx
      have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hxy : 0 < x + y := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
        Real.rpow_neg hxy.le, Real.rpow_natCast, Real.rpow_natCast]
      have hrw : 1 + y * x⁻¹ = (x + y) / x := by field_simp [hx0.ne']
      rw [hrw]
      field_simp [hx0.ne', hxy.ne']
    refine Tendsto.congr' heq'.symm ?_
    have h1 : Tendsto (fun x : ℝ ↦ ((1 + y * x⁻¹) ^ 3)⁻¹) atTop (𝓝 (((1 + y * 0) ^ 3)⁻¹)) :=
      ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul y)).pow 3).inv₀ (by norm_num)
    simpa using h1
  have hratio : (fun x : ℝ ↦ μ.real (Ioc (x + y) (x + y + 1)) / μ.real (Ioc x (x + 1))) ~[atTop]
      (fun x : ℝ ↦ (2 * (x + y) ^ (-3 : ℝ)) / (2 * x ^ (-3 : ℝ))) :=
    (heq.comp_tendsto (tendsto_id.atTop_add tendsto_const_nhds)).div heq
  have hratio_tend : Tendsto
      (fun x : ℝ ↦ (μ.real (Ioc (x + y) (x + y + 1)) / μ.real (Ioc x (x + 1))) /
        ((2 * (x + y) ^ (-3 : ℝ)) / (2 * x ^ (-3 : ℝ)))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (max 0 (-y))] with x hx
      have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
      have hxy : 0 < x + y := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
      positivity)).mp hratio
  have hmul : Tendsto (fun x : ℝ ↦ μ.real (Ioc (x + y) (x + y + 1)) / μ.real (Ioc x (x + 1)))
      atTop (𝓝 (1 * 1)) := by
    refine (hratio_tend.mul hbase).congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-y))] with x hx
    have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxy : 0 < x + y := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
    have hne : (2 * (x + y) ^ (-3 : ℝ)) / (2 * x ^ (-3 : ℝ)) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hne
  simpa only [mul_one] using hmul

private lemma tendsto_iSup_shift_of_isEquivalent_paretoThree {μ : Measure ℝ}
    (heq : (fun x : ℝ ↦ μ.real (Ioc x (x + 1))) ~[atTop] (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ))) :
    Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-(x ^ (1 / (3 / 2 : ℝ)))) (x ^ (1 / (3 / 2 : ℝ))),
      ‖μ.real (Ioc (x - y) (x - y + 1)) / μ.real (Ioc x (x + 1)) - 1‖ₑ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε_top
  · exact Eventually.of_forall fun _ ↦ le_top
  let ε' : ℝ := ε.toReal
  have hε' : 0 < ε' := ENNReal.toReal_pos hε.ne' hε_top
  let h : ℝ → ℝ := fun x ↦ μ.real (Ioc x (x + 1)) / (2 * x ^ (-3 : ℝ))
  have hh_lim : Tendsto h atTop (𝓝 1) := (isEquivalent_iff_tendsto_one
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by positivity)).mp heq
  let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ (p.1 / p.2.1) * p.2.2 ^ (-3 : ℝ)
  have hF_cont : ContinuousAt F (1, 1, 1) := by dsimp only [F]; fun_prop (disch := norm_num)
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hF_cont ε' hε'
  let η' := min η (1 / 2)
  have hη' : 0 < η' := lt_min hη (by norm_num)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hh_lim.eventually (Metric.ball_mem_nhds 1 hη'))
  have hdiv_lim : Tendsto (fun x : ℝ ↦ x ^ (1 / (3 / 2 : ℝ)) / x) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)
    refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only
    rw [← Real.rpow_sub_one hx.ne']
    congr 1
    norm_num
  obtain ⟨X₂, hX₂⟩ := eventually_atTop.mp (hdiv_lim.eventually (Iio_mem_nhds hη'))
  filter_upwards [eventually_ge_atTop (max 1 (max (2 * max X₁ 0) X₂))] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hX₁_half : X₁ ≤ x / 2 := (le_max_left X₁ 0).trans (by
    linarith [(le_max_left _ _).trans ((le_max_right _ _).trans hx)])
  have hx_div : x ^ (1 / (3 / 2 : ℝ)) / x < η' :=
    hX₂ x ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hh_x : dist (h x) 1 < η :=
    (hX₁ x (hX₁_half.trans (by linarith))).trans_le (min_le_left _ _)
  have hh_x_pos : 0 < h x := by
    have h1 := (hX₁ x (hX₁_half.trans (by linarith))).trans_le (min_le_right _ _)
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  refine iSup₂_le fun y hy ↦ ?_
  have hy_abs : |y| ≤ x ^ (1 / (3 / 2 : ℝ)) := abs_le.mpr hy
  have hy_half : y ≤ x / 2 := by
    have h1 := hx_div.trans_le (min_le_right _ _)
    linarith [(div_lt_iff₀ hx0).mp h1, (abs_le.mp hy_abs).2]
  have hxy0 : 0 < x - y := by linarith
  have hh_xy : dist (h (x - y)) 1 < η :=
    (hX₁ (x - y) (hX₁_half.trans (by linarith))).trans_le (min_le_left _ _)
  have hr_dist : dist ((x - y) / x) 1 < η := by
    rw [Real.dist_eq, show (x - y) / x - 1 = -(y / x) by field_simp [hx0.ne']; ring,
      abs_neg, abs_div, abs_of_pos hx0]
    exact ((div_le_div_of_nonneg_right hy_abs hx0.le).trans_lt hx_div).trans_le (min_le_left _ _)
  have hF_dist : dist (F (h (x - y), h x, (x - y) / x)) (F (1, 1, 1)) < ε' :=
    hη_ball (by rw [Prod.dist_eq, Prod.dist_eq]; exact max_lt hh_xy (max_lt hh_x hr_dist))
  have hF_eq : F (h (x - y), h x, (x - y) / x) =
      μ.real (Ioc (x - y) (x - y + 1)) / μ.real (Ioc x (x + 1)) := by
    dsimp only [F, h]
    have hgx_ne : μ.real (Ioc x (x + 1)) ≠ 0 := fun h0 ↦ by
      have h1 : h x = 0 := by dsimp only [h]; rw [h0, zero_div]
      linarith
    rw [Real.div_rpow hxy0.le hx0.le (-3)]
    have hne1 : (x ^ (-3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hx0 (-3)).ne'
    have hne2 : ((x - y) ^ (-3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hxy0 (-3)).ne'
    field_simp [hne1, hne2, hgx_ne]
  rw [show F (1, 1, 1) = 1 by simp [F], hF_eq, Real.dist_eq] at hF_dist
  rw [Real.eNorm_eq_ofReal_abs,
    show ε = ENNReal.ofReal ε' from (ENNReal.ofReal_toReal hε_top).symm]
  exact ENNReal.ofReal_le_ofReal hF_dist.le

private lemma local_conditions_of_equiv_paretoThree {μ : Measure ℝ}
    (heq : (fun x : ℝ ↦ μ.real (Ioc x (x + 1))) ~[atTop] (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ))) :
    IsLocalLongTailed μ 1 ∧
      Asymptotics.IsAlmostDecreasing (fun x ↦ μ.real (Ioc x (x + 1))) ∧
      Asymptotics.IsORegularlyVarying (fun x ↦ x ^ (3 / 2 : ℝ) * μ.real (Ioc x (x + 1))) ∧
      Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-(x ^ (1 / (3 / 2 : ℝ)))) (x ^ (1 / (3 / 2 : ℝ))),
        ‖μ.real (Ioc (x - y) (x - y + 1)) / μ.real (Ioc x (x + 1)) - 1‖ₑ) atTop (𝓝 0) := by
  have had : Asymptotics.IsAlmostDecreasing (fun x ↦ μ.real (Ioc x (x + 1))) := by
    have hmax : (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ)) ~[atTop] (fun x : ℝ ↦ 2 * (max x 1) ^ (-3 : ℝ)) :=
      EventuallyEq.isEquivalent <|
        (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ by dsimp only; rw [max_eq_left hx]
    exact ((Asymptotics.isAlmostDecreasing_max_rpow_neg (by norm_num : (0 : ℝ) < 3)).const_mul
      (by norm_num : (0 : ℝ) < 2)).of_isEquivalent (fun _ _ ↦ measureReal_nonneg)
      (heq.trans hmax)
  have hor : Asymptotics.IsORegularlyVarying
      (fun x : ℝ ↦ x ^ (3 / 2 : ℝ) * μ.real (Ioc x (x + 1))) := by
    have heq' : (fun x : ℝ ↦ x ^ (3 / 2 : ℝ) * μ.real (Ioc x (x + 1))) ~[atTop]
        (fun x : ℝ ↦ 2 * x ^ (-3 / 2 : ℝ)) := by
      refine (Asymptotics.IsEquivalent.refl.mul heq).trans (EventuallyEq.isEquivalent ?_)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp only [Pi.mul_apply]
      rw [mul_left_comm, ← Real.rpow_add hx]
      norm_num
    have hbase := (Asymptotics.isORegularlyVarying_rpow (-3 / 2)).mul
      (Asymptotics.isSlowlyVarying_const (by norm_num : (0 : ℝ) < 2)).isORegularlyVarying
    exact (hbase.congr (Eventually.of_forall fun _ ↦ by ring)).of_isEquivalent heq'
  exact ⟨isLocalLongTailed_of_isEquivalent_paretoThree heq, had, hor,
    tendsto_iSup_shift_of_isEquivalent_paretoThree heq⟩

/-! ### 2. Positive Centered $\mathrm{Pareto}(3)$ Random Walk Witness -/

/-- **Positive centered $\mathrm{Pareto}(3)$ witness** for
`ProbabilityTheory.tendsto_convolutionPower_div_of_centered_rpow_moment`: the centered
$\mathrm{Pareto}(3)$ probability measure $\mu = \nu_3 \circ (\cdot - 2)^{-1}$ satisfies uniform
local large-deviation asymptotics in the linear region $x \ge n$. -/
theorem tendsto_convolutionPower_div_of_centered_rpow_moment_pareto_three :
    let ν := volume.withDensity
      (fun x : ℝ ↦ if 1 < x then ENNReal.ofReal (2 * x ^ (-3 : ℝ)) else 0)
    let μ := ν.map (fun x : ℝ ↦ x - 2)
    Tendsto (fun n : ℕ ↦ ⨆ x ∈ Ici ((1 : ℝ) * (n : ℝ)),
      ‖(μ.convolutionPower n).real (Ioc x (x + 1)) /
        ((n : ℝ) * μ.real (Ioc x (x + 1))) - 1‖ₑ) atTop (𝓝 0) := by
  dsimp only
  rw [withDensity_paretoThree_eq_paretoMeasure]
  let μ := (paretoMeasure 1 2).map (fun x : ℝ ↦ x - 2)
  have : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  have hsub_meas : Measurable (fun x : ℝ ↦ x - 2) := measurable_id.sub_const 2
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hsub_meas.aemeasurable).mpr inferInstance
  have hα : (3 / 2 : ℝ) ∈ Ioc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hloc_eq : ∀ x : ℝ, μ.real (Ioc x (x + 1)) =
      (paretoMeasure 1 2).real (Ioc (x + 2) (x + 3)) := fun x ↦ by
    dsimp only [μ]
    rw [Measure.real, Measure.real, Measure.map_apply hsub_meas measurableSet_Ioc]
    congr 2
    ext y
    simp only [mem_preimage, mem_Ioc]
    exact ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have heq : (fun x : ℝ ↦ μ.real (Ioc x (x + 1))) ~[atTop] (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ)) := by
    have hcomp : (fun x : ℝ ↦ (paretoMeasure 1 2).real (Ioc (x + 2) (x + 3))) ~[atTop]
        (fun x : ℝ ↦ 2 * (x + 2) ^ (-3 : ℝ)) :=
      (paretoMeasure_one_two_Ioc_isEquivalent.comp_tendsto
        (tendsto_id.atTop_add tendsto_const_nhds)).congr_left
        (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_def, id_eq]; ring_nf)
    have hpow : (fun x : ℝ ↦ 2 * (x + 2) ^ (-3 : ℝ)) ~[atTop] (fun x : ℝ ↦ 2 * x ^ (-3 : ℝ)) := by
      rw [Asymptotics.isEquivalent_iff_tendsto_one
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by positivity)]
      have heq' : (fun x : ℝ ↦ (2 * (x + 2) ^ (-3 : ℝ)) / (2 * x ^ (-3 : ℝ))) =ᶠ[atTop]
          fun x : ℝ ↦ ((1 + 2 * x⁻¹) ^ 3)⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hx2 : 0 < x + 2 := by linarith
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
          Real.rpow_neg hx2.le, Real.rpow_natCast, Real.rpow_natCast]
        have hrw : 1 + 2 * x⁻¹ = (x + 2) / x := by field_simp [hx.ne']
        rw [hrw]
        field_simp [hx.ne', hx2.ne']
      refine Tendsto.congr' heq'.symm ?_
      have h1 : Tendsto (fun x : ℝ ↦ ((1 + 2 * x⁻¹) ^ 3)⁻¹) atTop (𝓝 (((1 + 2 * 0) ^ 3)⁻¹)) :=
        ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul 2)).pow 3).inv₀ (by norm_num)
      simpa using h1
    exact ((EventuallyEq.of_eq (funext hloc_eq)).isEquivalent.trans hcomp).trans hpow
  obtain ⟨hllt, had, hor, hins⟩ := local_conditions_of_equiv_paretoThree heq
  exact tendsto_convolutionPower_div_of_centered_rpow_moment hα zero_lt_one
    paretoMeasure_sub_two_integrable_abs_rpow paretoMeasure_sub_two_integral_id hllt had
    (Or.inr hor) hins

/-! ### 3. Negative Separation Witness: Necessity of the Mean-Zero Hypothesis -/

private lemma measureReal_Ioc_add_nat (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a : ℝ) (m : ℕ) :
    ρ.real (Ioc a (a + (m : ℝ))) = ∑ k ∈ Finset.range m, ρ.real (Ioc (a + k) (a + k + 1)) := by
  induction m with
  | zero => simp [measureReal_empty]
  | succ m ih =>
    have hunion : Ioc a (a + (m : ℝ)) ∪ Ioc (a + (m : ℝ)) (a + (m : ℝ) + 1) =
        Ioc a (a + ((m + 1 : ℕ) : ℝ)) := by
      rw [Ioc_union_Ioc_eq_Ioc (le_add_of_nonneg_right (Nat.cast_nonneg m)) (by linarith)]
      push_cast
      ring_nf
    rw [← hunion, measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (measure_ne_top ρ _) (measure_ne_top ρ _), ih, Finset.sum_range_succ]

private lemma convolutionPower_abs_rpow_tail_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2) (hmom : Integrable (fun y : ℝ ↦ |y| ^ α) μ)
    (hmean : ∫ y, y ∂μ = 0) {n : ℕ} (hn : 1 ≤ n) :
    (μ.convolutionPower n).real {z : ℝ | (n : ℝ) ≤ |z|} ≤
      (2 : ℝ) ^ (2 - α) * (n : ℝ) * (∫ y, |y| ^ α ∂μ) / (n : ℝ) ^ α := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ μ
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmeas_rpow : Measurable (fun z : ℝ ↦ |z| ^ α) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith [hα.1])).measurable
  have hX_int : ∀ i : Fin n, Integrable (fun ω ↦ |X i ω| ^ α) P := fun i ↦
    ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).integrable_comp
      hmeas_rpow.aestronglyMeasurable).mpr hmom
  -- Step 1: Apply von Bahr-Esseen to the product coordinates on `Fin n → ℝ`.
  have hvbe :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ μ) fun _ ↦ aemeasurable_id).integral_abs_sum_rpow_le
    (s := Finset.univ) hα.1 hα.2 (fun i _ ↦ (measurable_pi_apply i).aemeasurable)
    (fun i _ ↦ hX_int i) (fun i _ ↦ by
      have hev := measurePreserving_eval (fun _ : Fin n ↦ μ) i
      change ∫ ω, id (ω i) ∂P = 0
      rw [← integral_map hev.aemeasurable measurable_id.aestronglyMeasurable, hev.map_eq]
      exact hmean)
  simp only [id_eq] at hvbe
  have hsum_terms : ∑ i : Fin n, ∫ ω, |X i ω| ^ α ∂P = (n : ℝ) * ∫ y, |y| ^ α ∂μ := by
    have hterm : ∀ i : Fin n, ∫ ω, |X i ω| ^ α ∂P = ∫ y, |y| ^ α ∂μ := fun i ↦ by
      have hev := measurePreserving_eval (fun _ : Fin n ↦ μ) i
      change ∫ ω, (fun z : ℝ ↦ |z| ^ α) (ω i) ∂P = ∫ y, |y| ^ α ∂μ
      rw [← integral_map hev.aemeasurable hmeas_rpow.aestronglyMeasurable, hev.map_eq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_terms] at hvbe
  -- Step 2: Identify `μ.convolutionPower n` with the sum pushforward and verify integrability.
  have hmap : μ.convolutionPower n = P.map (fun ω : Fin n → ℝ ↦ ∑ i, ω i) := by
    simpa only [Fintype.card_fin] using
      (Measure.map_sum_pi_eq_convolutionPower (ι := Fin n) μ).symm
  have hsum_meas : Measurable (fun ω : Fin n → ℝ ↦ ∑ i, ω i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hint_sum_X : Integrable (fun ω ↦ ∑ i : Fin n, |X i ω| ^ α) P :=
    have hsub : ∀ s : Finset (Fin n), Integrable (fun ω ↦ ∑ i ∈ s, |X i ω| ^ α) P := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
      | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hX_int a).add ih
    hsub Finset.univ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hint_sum : Integrable (fun ω : Fin n → ℝ ↦ |∑ i, ω i| ^ α) P := by
    refine (hint_sum_X.const_mul ((n : ℝ) ^ α)).mono'
      (hmeas_rpow.comp hsum_meas).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)]
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ |ω i|) Finset.univ_nonempty
    have hsum_le : |∑ i : Fin n, ω i| ≤ (n : ℝ) * |ω i₀| :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        hi₀ i (Finset.mem_univ i)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    calc |∑ i : Fin n, ω i| ^ α ≤ ((n : ℝ) * |ω i₀|) ^ α :=
          Real.rpow_le_rpow (abs_nonneg _) hsum_le (by linarith [hα.1])
      _ = (n : ℝ) ^ α * |ω i₀| ^ α := Real.mul_rpow (Nat.cast_nonneg n) (abs_nonneg _)
      _ ≤ (n : ℝ) ^ α * ∑ i : Fin n, |X i ω| ^ α := by
          gcongr; exact Finset.single_le_sum
            (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (X i ω)) α) (Finset.mem_univ i₀)
  -- Step 3: Conclude by Markov's inequality at level `n ^ α`.
  have hint_conv : Integrable (fun z : ℝ ↦ |z| ^ α) (μ.convolutionPower n) :=
    hmap ▸ (integrable_map_measure hmeas_rpow.aestronglyMeasurable
      hsum_meas.aemeasurable).mpr hint_sum
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ.convolutionPower n)
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) α) hint_conv ((n : ℝ) ^ α)
  have hsub : {z : ℝ | (n : ℝ) ≤ |z|} ⊆ {z : ℝ | (n : ℝ) ^ α ≤ |z| ^ α} := fun _ hz ↦
    Real.rpow_le_rpow hn_pos.le hz (by linarith [hα.1])
  refine (le_div_iff₀' (Real.rpow_pos_of_pos hn_pos α)).mpr ?_
  calc (n : ℝ) ^ α * (μ.convolutionPower n).real {z : ℝ | (n : ℝ) ≤ |z|}
      ≤ (n : ℝ) ^ α * (μ.convolutionPower n).real {z : ℝ | (n : ℝ) ^ α ≤ |z| ^ α} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) (by positivity)
    _ ≤ ∫ z, |z| ^ α ∂(μ.convolutionPower n) := hmarkov
    _ = ∫ ω, |∑ i, ω i| ^ α ∂P := by
        rw [hmap, integral_map hsum_meas.aemeasurable hmeas_rpow.aestronglyMeasurable]
    _ ≤ (2 : ℝ) ^ (2 - α) * (n : ℝ) * ∫ y, |y| ^ α ∂μ := by simpa only [X, mul_assoc] using hvbe

/-- **Negative separation witness**: the mean-zero hypothesis
$\int_{\mathbb{R}} y\,\mu(\mathrm{d}y) = 0$ cannot be removed from
`ProbabilityTheory.tendsto_convolutionPower_div_of_centered_rpow_moment`. The uncentered
$\mathrm{Pareto}(3)$ probability measure satisfies all remaining hypotheses with $\alpha = 3/2$,
$\delta = 1$, and $\theta = 1$, yet has mean $2 \ne 0$ and fails uniform linear-region local
large-deviation asymptotics. -/
theorem exists_not_tendsto_convolutionPower_div_of_nonzero_mean :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (α δ θ : ℝ),
      α ∈ Ioc (1 : ℝ) 2 ∧ 0 < θ ∧
        Integrable (fun y : ℝ ↦ |y| ^ α) μ ∧
        ∫ y, y ∂μ ≠ 0 ∧
        IsLocalLongTailed μ δ ∧
        Asymptotics.IsAlmostDecreasing (fun x ↦ μ.real (Ioc x (x + δ))) ∧
        (Asymptotics.IsSubexponentialDensity (fun x ↦ x ^ α * μ.real (Ioc x (x + δ))) ∨
          Asymptotics.IsORegularlyVarying (fun x ↦ x ^ α * μ.real (Ioc x (x + δ)))) ∧
        Tendsto (fun x : ℝ ↦ ⨆ y ∈ Icc (-(x ^ (1 / α))) (x ^ (1 / α)),
          ‖μ.real (Ioc (x - y) (x - y + δ)) / μ.real (Ioc x (x + δ)) - 1‖ₑ) atTop (𝓝 0) ∧
        ¬ Tendsto (fun n : ℕ ↦ ⨆ x ∈ Ici (θ * (n : ℝ)),
          ‖(μ.convolutionPower n).real (Ioc x (x + δ)) /
            ((n : ℝ) * μ.real (Ioc x (x + δ))) - 1‖ₑ) atTop (𝓝 0) := by
  let ν : Measure ℝ := paretoMeasure 1 2
  have hPν : IsProbabilityMeasure ν := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  have hα : (3 / 2 : ℝ) ∈ Ioc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hmean_ne : ∫ y, y ∂ν ≠ 0 := by
    rw [TauCeti.Probability.integral_id_paretoMeasure zero_lt_one one_lt_two]
    norm_num
  obtain ⟨hllt, had, hor, hins⟩ :=
    local_conditions_of_equiv_paretoThree paretoMeasure_one_two_Ioc_isEquivalent
  refine ⟨ν, hPν, 3 / 2, 1, 1, hα, zero_lt_one, paretoMeasure_one_two_integrable_abs_rpow,
    hmean_ne, hllt, had, Or.inr hor, hins, ?_⟩
  -- Step 1: Center `ν` by subtracting its mean `2` and choose large `n ≥ 24`.
  let μc : Measure ℝ := ν.map (fun x : ℝ ↦ x - 2)
  have : IsProbabilityMeasure μc :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.sub_const 2).aemeasurable).mpr hPν
  let M : ℝ := ∫ w, |w| ^ (3 / 2 : ℝ) ∂μc
  have htail_lim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (1 / 2 : ℝ) * M * (n : ℝ) ^ (-1 / 2 : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ (1 / 2 : ℝ) * M) |>.congr
        fun n ↦ by simp [neg_div]
  intro htend
  have hev_small := htend.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hev_tail := htail_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨n, hsmall, htail, hn24⟩ := (hev_small.and (hev_tail.and (eventually_ge_atTop 24))).exists
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  -- Step 2: Apply von Bahr-Esseen to `μc` via `Measure.convolutionPower_map_add`.
  have hconv_tail : (ν.convolutionPower n).real {z : ℝ | (n : ℝ) ≤ |z - (n : ℝ) * 2|} ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * M * (n : ℝ) ^ (-1 / 2 : ℝ) := by
    have hmap_add : (ν.map ((-2 : ℝ) + ·)).convolutionPower n =
        (ν.convolutionPower n).map (n • (-2 : ℝ) + ·) :=
      Measure.convolutionPower_map_add ν (-2 : ℝ) n
    have hsub_fn : (fun x : ℝ ↦ x - 2) = ((-2 : ℝ) + ·) := funext fun x ↦ sub_eq_neg_add x 2
    have hnsmul_fn : (fun s : ℝ ↦ n • (-2 : ℝ) + s) = fun s : ℝ ↦ s - (n : ℝ) * 2 :=
      funext fun s ↦ by rw [nsmul_eq_mul]; ring
    have hmap : (ν.convolutionPower n).map (fun s : ℝ ↦ s - (n : ℝ) * 2) =
        μc.convolutionPower n := by
      dsimp only [μc]
      rw [hsub_fn, hmap_add, hnsmul_fn]
    have hm_n : Measurable (fun s : ℝ ↦ s - (n : ℝ) * 2) := measurable_id.sub_const _
    have hm_set : MeasurableSet {w : ℝ | (n : ℝ) ≤ |w|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hpre : (fun s : ℝ ↦ s - (n : ℝ) * 2) ⁻¹' {w : ℝ | (n : ℝ) ≤ |w|} =
        {z : ℝ | (n : ℝ) ≤ |z - (n : ℝ) * 2|} := rfl
    have heq_m : (ν.convolutionPower n).real {z : ℝ | (n : ℝ) ≤ |z - (n : ℝ) * 2|} =
        (μc.convolutionPower n).real {w : ℝ | (n : ℝ) ≤ |w|} := by
      rw [← hmap, Measure.real, Measure.real, Measure.map_apply hm_n hm_set, hpre]
    have hvbe := convolutionPower_abs_rpow_tail_le hα
      paretoMeasure_sub_two_integrable_abs_rpow paretoMeasure_sub_two_integral_id hn1
    have hpow_eq : (n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      calc (n : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    rw [heq_m]
    refine hvbe.trans_eq ?_
    calc (2 : ℝ) ^ (2 - 3 / 2 : ℝ) * (n : ℝ) * M / (n : ℝ) ^ (3 / 2 : ℝ)
        = (2 : ℝ) ^ (1 / 2 : ℝ) * M * ((n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) := by norm_num; ring
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) * M * (n : ℝ) ^ (-1 / 2 : ℝ) := by rw [hpow_eq]
  -- Step 3: Pigeonhole on unit intervals `(n + k, n + k + 1]` covering `(n, 3n]`.
  have hIoc_ge : 1 / 2 ≤ (ν.convolutionPower n).real (Ioc (n : ℝ) (3 * (n : ℝ))) := by
    have hcomp_sub : {z : ℝ | (n : ℝ) ≤ |z - (n : ℝ) * 2|}ᶜ ⊆ Ioc (n : ℝ) (3 * (n : ℝ)) := by
      intro z hz
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hz
      exact ⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩
    have hm_set : MeasurableSet {z : ℝ | (n : ℝ) ≤ |z - (n : ℝ) * 2|} :=
      measurableSet_le measurable_const
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
    have hcomp_sum : (ν.convolutionPower n).real {z : ℝ | (n : ℝ) ≤ |z - (n : ℝ) * 2|} +
        (ν.convolutionPower n).real {z : ℝ | (n : ℝ) ≤ |z - (n : ℝ) * 2|}ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hm_set, probReal_univ]
    have hle1 : (ν.convolutionPower n).real {z : ℝ | (n : ℝ) ≤ |z - (n : ℝ) * 2|}ᶜ ≤
        (ν.convolutionPower n).real (Ioc (n : ℝ) (3 * (n : ℝ))) :=
      measureReal_mono hcomp_sub (measure_ne_top _ _)
    linarith
  have hsum_ge : 1 / 2 ≤ ∑ k ∈ Finset.range (2 * n),
      (ν.convolutionPower n).real (Ioc ((n : ℝ) + k) ((n : ℝ) + k + 1)) := by
    have h1 := measureReal_Ioc_add_nat (ν.convolutionPower n) (n : ℝ) (2 * n)
    rw [show (n : ℝ) + ((2 * n : ℕ) : ℝ) = 3 * (n : ℝ) by push_cast; ring] at h1
    linarith
  have hex_k : ∃ k ∈ Finset.range (2 * n),
      1 / (4 * (n : ℝ)) ≤ (ν.convolutionPower n).real (Ioc ((n : ℝ) + k) ((n : ℝ) + k + 1)) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ k ∈ Finset.range (2 * n),
        (ν.convolutionPower n).real (Ioc ((n : ℝ) + k) ((n : ℝ) + k + 1)) < 1 / 2 := by
      have hs := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hnone
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hs
      have heq : (2 * (n : ℝ)) * (1 / (4 * (n : ℝ))) = 1 / 2 := by
        field_simp [hn_pos.ne']
        norm_num
      linarith
    linarith
  -- Step 4: Compare the pigeonholed cell mass against the upper tail bound `n * ν((x, x + 1])`.
  obtain ⟨k, _, hk_ge⟩ := hex_k
  let x : ℝ := (n : ℝ) + k
  have hx_ge_n : (1 : ℝ) * (n : ℝ) ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hν_pos : 0 < ν.real (Ioc x (x + 1)) := by
    rw [paretoMeasure_one_two_Ioc_eq hx1]
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg hx_pos (by linarith) (by norm_num))
  have hν_ub : ν.real (Ioc x (x + 1)) ≤ 3 / (n : ℝ) ^ 3 := by
    rw [paretoMeasure_one_two_Ioc_eq hx1, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx_pos.le, Real.rpow_neg (by linarith : 0 ≤ x + 1),
      Real.rpow_natCast, Real.rpow_natCast]
    have hnum_le : 2 * x + 1 ≤ 3 * x := by linarith
    have hden_ge : x ^ 4 ≤ x ^ 2 * (x + 1) ^ 2 := by nlinarith [sq_nonneg x]
    have hfrac1 : (x ^ 2)⁻¹ - ((x + 1) ^ 2)⁻¹ ≤ 3 / x ^ 3 := by
      calc (x ^ 2)⁻¹ - ((x + 1) ^ 2)⁻¹ = (2 * x + 1) / (x ^ 2 * (x + 1) ^ 2) := by
            field_simp [hx_pos.ne', (by linarith : x + 1 ≠ 0)]; ring
        _ ≤ (3 * x) / x ^ 4 := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = 3 / x ^ 3 := by field_simp [hx_pos.ne']
    have hx3 : (n : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hn_pos.le (by linarith [hx_ge_n]) 3
    exact hfrac1.trans (div_le_div_of_nonneg_left zero_le_three (by positivity) hx3)
  have hnν_ub : (n : ℝ) * ν.real (Ioc x (x + 1)) ≤ 3 / (n : ℝ) ^ 2 := by
    calc (n : ℝ) * ν.real (Ioc x (x + 1)) ≤ (n : ℝ) * (3 / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hν_ub hn_pos.le
      _ = 3 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have hrat_ge : (n : ℝ) / 12 ≤
      (ν.convolutionPower n).real (Ioc x (x + 1)) / ((n : ℝ) * ν.real (Ioc x (x + 1))) := by
    have hden_pos : 0 < (n : ℝ) * ν.real (Ioc x (x + 1)) := mul_pos hn_pos hν_pos
    calc (n : ℝ) / 12 = (1 / (4 * (n : ℝ))) / (3 / (n : ℝ) ^ 2) := by
          field_simp [hn_pos.ne']; ring
      _ ≤ (ν.convolutionPower n).real (Ioc x (x + 1)) / ((n : ℝ) * ν.real (Ioc x (x + 1))) :=
          div_le_div₀ (by positivity) hk_ge hden_pos hnν_ub
  have h24r : (2 : ℝ) ≤ (n : ℝ) / 12 := by
    have : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn24
    linarith
  have hnorm_ge : (1 : ℝ) ≤ |(ν.convolutionPower n).real (Ioc x (x + 1)) /
      ((n : ℝ) * ν.real (Ioc x (x + 1))) - 1| :=
    le_trans (by linarith) (le_abs_self _)
  have hpt_ge : (1 : ℝ≥0∞) ≤
      ‖(ν.convolutionPower n).real (Ioc x (x + 1)) /
        ((n : ℝ) * ν.real (Ioc x (x + 1))) - 1‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hnorm_ge
  have hsup_ge : (1 : ℝ≥0∞) ≤ ⨆ x ∈ Ici ((1 : ℝ) * (n : ℝ)),
      ‖(ν.convolutionPower n).real (Ioc x (x + 1)) /
        ((n : ℝ) * ν.real (Ioc x (x + 1))) - 1‖ₑ :=
    le_trans hpt_ge (le_biSup (fun x : ℝ ↦
      ‖(ν.convolutionPower n).real (Ioc x (x + 1)) /
        ((n : ℝ) * ν.real (Ioc x (x + 1))) - 1‖ₑ) (mem_Ici.mpr hx_ge_n))
  exact (hsup_ge.trans_lt hsmall).false

end PaperLib.ProbabilityTheory
