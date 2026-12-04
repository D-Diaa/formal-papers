module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Craig's Integral Representation for the Gaussian Tail Function

This module establishes Craig's trigonometric integral formula for the standard Gaussian upper
tail function `ProbabilityTheory.gaussianQ`,
$$Q(x) = \frac{1}{\pi} \int_0^{\pi/2} \exp\!\left(-\frac{x^2}{2\sin^2\theta}\right) d\theta
\qquad (x \ge 0),$$
together with regularity and integrability of the trigonometric integrand, negative-axis
sharpness witnesses showing failure of the identity for $x < 0$, and Craig's moment-generating
function expectation identity for $Q(\sqrt{c\,\Omega})$ on general finite measure spaces.

## Main declarations

- `ProbabilityTheory.exp_neg_sq_div_two_mul_sin_sq_nonneg`,
  `ProbabilityTheory.exp_neg_sq_div_two_mul_sin_sq_le_one`,
  `ProbabilityTheory.continuousOn_exp_neg_sq_div_two_mul_sin_sq`,
  `ProbabilityTheory.integrableOn_exp_neg_sq_div_two_mul_sin_sq`,
  `ProbabilityTheory.intervalIntegrable_exp_neg_sq_div_two_mul_sin_sq`,
  `ProbabilityTheory.intervalIntegral_exp_neg_sq_div_two_mul_sin_sq_eq_setIntegral`: pointwise
  bounds, continuity on $(0, \pi / 2)$, and Lebesgue/interval integrability of Craig's integrand.
- `ProbabilityTheory.gaussianQ_eq_craig_setIntegral`,
  `ProbabilityTheory.gaussianQ_eq_craig_integral`: Craig's set-integral and interval-integral
  representations of `ProbabilityTheory.gaussianQ` for $x \ge 0$.
- `ProbabilityTheory.craig_integral_zero`, `ProbabilityTheory.craig_integral_le_half`,
  `ProbabilityTheory.craig_integral_lt_gaussianQ_of_neg`,
  `ProbabilityTheory.not_gaussianQ_eq_craig_integral_of_neg`: exact evaluation at $x = 0$, the
  global upper bound $1 / 2$ on the Craig integral, and strict reversal for all $x < 0$.
- `ProbabilityTheory.intervalIntegrable_mgf_neg_div_two_mul_sin_sq`,
  `ProbabilityTheory.integral_gaussianQ_sqrt_mul_eq_craig_mgf`: interval integrability of the
  composed moment-generating function and Craig's expectation identity
  $\mathbb{E}[Q(\sqrt{c\,\Omega})] =
    \pi^{-1} \int_0^{\pi/2} M_\Omega(-c / (2\sin^2\theta))\,d\theta$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Integrand bounds, continuity, and integrability -/

/-- Pointwise nonnegativity of Craig's trigonometric integrand on $\mathbb{R}$. -/
theorem exp_neg_sq_div_two_mul_sin_sq_nonneg (x θ : ℝ) :
    0 ≤ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) :=
  (Real.exp_pos _).le

/-- Pointwise upper bound $\exp(-x^2 / (2\sin^2\theta)) \le 1$ on $\mathbb{R}$ (including at
multiples of $\pi$ under real division by zero). -/
theorem exp_neg_sq_div_two_mul_sin_sq_le_one (x θ : ℝ) :
    Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) (by positivity)

/-- Continuity of Craig's integrand $\theta \mapsto \exp(-x^2 / (2\sin^2\theta))$ on the open
first-quadrant interval $(0, \pi / 2)$. -/
theorem continuousOn_exp_neg_sq_div_two_mul_sin_sq (x : ℝ) :
    ContinuousOn (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      (Set.Ioo 0 (Real.pi / 2)) := by
  refine ContinuousOn.rexp (continuousOn_const.div ?_ fun θ hθ ↦ ?_)
  · exact (continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn
  · have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (half_lt_self Real.pi_pos))
    positivity

/-- Lebesgue integrability of Craig's integrand on $(0, \pi / 2)$. -/
theorem integrableOn_exp_neg_sq_div_two_mul_sin_sq (x : ℝ) :
    IntegrableOn (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      (Set.Ioo 0 (Real.pi / 2)) := by
  have : Fact (volume (Set.Ioo (0 : ℝ) (Real.pi / 2)) < ⊤) := ⟨measure_Ioo_lt_top⟩
  refine MeasureTheory.Integrable.of_bound
    ((continuousOn_exp_neg_sq_div_two_mul_sin_sq x).aestronglyMeasurable measurableSet_Ioo) 1 ?_
  filter_upwards with θ
  rw [Real.norm_of_nonneg (exp_neg_sq_div_two_mul_sin_sq_nonneg x θ)]
  exact exp_neg_sq_div_two_mul_sin_sq_le_one x θ

/-- Interval integrability of Craig's integrand on $[0, \pi / 2]$. -/
theorem intervalIntegrable_exp_neg_sq_div_two_mul_sin_sq (x : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)))
      volume 0 (Real.pi / 2) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_div_two_pos.le).mpr
    (integrableOn_exp_neg_sq_div_two_mul_sin_sq x)

/-- Equality between the interval integral over $0..\pi/2$ and the set integral over
$(0, \pi / 2)$ for Craig's integrand. -/
theorem intervalIntegral_exp_neg_sq_div_two_mul_sin_sq_eq_setIntegral (x : ℝ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) =
      ∫ θ in Set.Ioo 0 (Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le, integral_Ioc_eq_integral_Ioo]

/-! ### Craig's integral formula via polar coordinates -/

private def craigRectKernel (x : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ x < p.2 then Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) else 0

private lemma craigRectKernel_eq_mul (x : ℝ) (p : ℝ × ℝ) :
    craigRectKernel x p =
      (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) p.1 *
        (Set.Ioi x).indicator (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) p.2 := by
  by_cases h1 : 0 < p.1 <;> by_cases h2 : x < p.2
  · simp only [craigRectKernel, h1, h2, and_self, ↓reduceIte, Set.indicator_of_mem, Set.mem_Ioi]
    rw [← Real.exp_add]
    congr 1
    ring
  · simp [craigRectKernel, h1, h2]
  · simp [craigRectKernel, h1, h2]
  · simp [craigRectKernel, h1, h2]

private lemma integrable_craigRectKernel (x : ℝ) : Integrable (craigRectKernel x) := by
  have hg : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) := by
    simpa [div_eq_mul_inv, mul_comm] using
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have h1 : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2))) :=
    hg.indicator measurableSet_Ioi
  have h2 : Integrable ((Set.Ioi x).indicator (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2))) :=
    hg.indicator measurableSet_Ioi
  rw [Measure.volume_eq_prod, funext (craigRectKernel_eq_mul x)]
  exact h1.mul_prod h2

private lemma integral_craigRectKernel (x : ℝ) :
    (∫ p : ℝ × ℝ, craigRectKernel x p) = Real.pi * gaussianQ x := by
  have hprod : (∫ p : ℝ × ℝ, craigRectKernel x p) =
      (∫ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) u) *
        ∫ v : ℝ, (Set.Ioi x).indicator (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) v := by
    simp_rw [craigRectKernel_eq_mul]
    rw [Measure.volume_eq_prod]
    exact integral_prod_mul _ _
  have hI0 : (∫ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) u) =
      Real.sqrt (2 * Real.pi) * (1 / 2) := by
    rw [integral_indicator measurableSet_Ioi]
    have hq0 := gaussianQ_def 0
    rw [gaussianQ_zero] at hq0
    have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    symm
    calc
      Real.sqrt (2 * Real.pi) * (1 / 2)
          = Real.sqrt (2 * Real.pi) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2)) := by
        rw [← hq0]
      _ = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 / 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hsp, one_mul]
  have hIx : (∫ v : ℝ, (Set.Ioi x).indicator (fun v : ℝ ↦ Real.exp (-v ^ 2 / 2)) v) =
      Real.sqrt (2 * Real.pi) * gaussianQ x := by
    rw [integral_indicator measurableSet_Ioi, gaussianQ_def]
    have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hsp, one_mul]
  rw [hprod, hI0, hIx]
  have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  linear_combination (1 / 2) * gaussianQ x * hsq

private lemma integral_Ioi_mul_exp_neg_sq_div_two (a : ℝ) :
    (∫ r : ℝ in Set.Ioi a, r * Real.exp (-r ^ 2 / 2)) = Real.exp (-a ^ 2 / 2) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2)) (Set.Ioi a) := by
    have h0 : Integrable (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2)) := by
      simpa [div_eq_mul_inv, mul_comm] using
        integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    exact h0.integrableOn
  have hderiv : ∀ r ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) (r * Real.exp (-r ^ 2 / 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-r) r := by
      convert ((hasDerivAt_pow 2 r).neg.div_const (2 : ℝ)) using 1
      ring
    convert (h1.exp.neg) using 1
    ring
  have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have hquad : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot := by
      have hpow : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have hneg : Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) * t ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num) hpow
      exact hneg.congr fun t ↦ by ring
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp hquad).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa only [zero_sub, neg_neg] using hftc

private lemma polar_quadrant_iff {x r θ : ℝ} (hx : 0 ≤ x) (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (0 < r * Real.cos θ ∧ x < r * Real.sin θ) ↔
      (θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ r ∈ Set.Ioi (x / Real.sin θ)) := by
  constructor
  · rintro ⟨hrc, hrs⟩
    have hcos : 0 < Real.cos θ := pos_of_mul_pos_right hrc hr.le
    have hsin : 0 < Real.sin θ := pos_of_mul_pos_right (hx.trans_lt hrs) hr.le
    have hθ_pos : 0 < θ := by
      by_contra! hle
      exact hsin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle hθ.1.le)
    have hθ_lt : θ < Real.pi / 2 := by
      by_contra! hge
      exact hcos.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le hge
        (hθ.2.le.trans (by linarith [Real.pi_pos])))
    refine ⟨⟨hθ_pos, hθ_lt⟩, ?_⟩
    rw [Set.mem_Ioi, div_lt_iff₀ hsin]
    exact hrs
  · rintro ⟨hθ0, hr_gt⟩
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans hθ0.1, hθ0.2⟩
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ0.1 (hθ0.2.trans (half_lt_self Real.pi_pos))
    refine ⟨mul_pos hr hcos, ?_⟩
    rw [Set.mem_Ioi, div_lt_iff₀ hsin] at hr_gt
    exact hr_gt

private lemma polar_craigRectKernel_eq {x : ℝ} (hx : 0 ≤ x) {p : ℝ × ℝ}
    (hp : p ∈ polarCoord.target) :
    p.1 • craigRectKernel x (polarCoord.symm p) =
      (Set.Ioo 0 (Real.pi / 2)).indicator
        (fun θ : ℝ ↦ (Set.Ioi (x / Real.sin θ)).indicator
          (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2)) p.1) p.2 := by
  rw [polarCoord_target, Set.mem_prod] at hp
  by_cases hcart : 0 < p.1 * Real.cos p.2 ∧ x < p.1 * Real.sin p.2
  · have hmem := (polar_quadrant_iff hx hp.1 hp.2).mp hcart
    simp only [craigRectKernel, polarCoord_symm_apply, hcart, and_self, ↓reduceIte, smul_eq_mul,
      Set.indicator_of_mem hmem.1, Set.indicator_of_mem hmem.2]
    congr 2
    have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      calc
        (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = p.1 ^ 2 := mul_one _
    rw [htrig]
  · simp only [craigRectKernel, polarCoord_symm_apply, hcart, ↓reduceIte, smul_eq_mul, mul_zero]
    by_cases hθ : p.2 ∈ Set.Ioo 0 (Real.pi / 2)
    · have hrad : p.1 ∉ Set.Ioi (x / Real.sin p.2) :=
        fun hr ↦ hcart ((polar_quadrant_iff hx hp.1 hp.2).mpr ⟨hθ, hr⟩)
      simp [Set.indicator_of_mem hθ, Set.indicator_of_notMem hrad]
    · simp [Set.indicator_of_notMem hθ]

private lemma integrableOn_polar_craigRectKernel (x : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • craigRectKernel x (polarCoord.symm p))
      polarCoord.target := by
  have hmeas_f : Measurable (craigRectKernel x) := by
    unfold craigRectKernel
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hmeas_g : Measurable (fun p : ℝ × ℝ ↦ p.1 • craigRectKernel x (polarCoord.symm p)) :=
    measurable_fst.smul (hmeas_f.comp continuous_polarCoord_symm.measurable)
  refine ⟨hmeas_g.aestronglyMeasurable, ?_⟩
  simp_rw [HasFiniteIntegral, eNorm_eq_nnNorm]
  have hconv : ∀ p ∈ polarCoord.target,
      (‖p.1 • craigRectKernel x (polarCoord.symm p)‖₊ : ℝ≥0∞) =
        ENNReal.ofReal p.1 • (‖craigRectKernel x (polarCoord.symm p)‖₊ : ℝ≥0∞) := by
    intro p hp
    rw [polarCoord_target, Set.mem_prod, Set.mem_Ioi] at hp
    simp only [smul_eq_mul, nnNorm_mul, Real.nnNorm_of_nonneg hp.1.le, ENNReal.coe_mul,
      ENNReal.ofReal_eq_coe_nnreal hp.1.le]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hconv,
    lintegral_comp_polarCoord_symm (fun q ↦ (‖craigRectKernel x q‖₊ : ℝ≥0∞))]
  have hfin := (integrable_craigRectKernel x).2
  simp only [HasFiniteIntegral, eNorm_eq_nnNorm] at hfin
  exact hfin

/-- **Craig's set-integral representation** of the standard Gaussian tail function: for every
$x \ge 0$,
$$Q(x) = \frac{1}{\pi} \int_{(0, \pi / 2)}
  \exp\!\left(-\frac{x^2}{2\sin^2\theta}\right) d\theta.$$ -/
theorem gaussianQ_eq_craig_setIntegral {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x =
      Real.pi⁻¹ * ∫ θ in Set.Ioo 0 (Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    (Set.Ioo 0 (Real.pi / 2)).indicator
      (fun θ : ℝ ↦ (Set.Ioi (x / Real.sin θ)).indicator
        (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2)) p.1) p.2
  have hcart : Real.pi * gaussianQ x =
      ∫ p in polarCoord.target, p.1 • craigRectKernel x (polarCoord.symm p) := by
    rw [integral_comp_polarCoord_symm, integral_craigRectKernel]
  have hrew : (∫ p in polarCoord.target, p.1 • craigRectKernel x (polarCoord.symm p)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, F p := by
    rw [← polarCoord_target]
    exact setIntegral_congr_fun polarCoord.open_target.measurableSet
      fun p hp ↦ polar_craigRectKernel_eq hx hp
  have hint_prod : IntegrableOn F (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← polarCoord_target]
    exact (integrableOn_polar_craigRectKernel x).congr_fun
      (fun p hp ↦ polar_craigRectKernel_eq hx hp) polarCoord.open_target.measurableSet
  have hswap_int : (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, F p) =
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, ∫ r in Set.Ioi (0 : ℝ), F (r, θ) := by
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap]
    exact setIntegral_prod (fun z ↦ F z.swap) hint_prod.swap
  rw [hrew, hswap_int] at hcart
  have hinner : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      (∫ r in Set.Ioi (0 : ℝ), F (r, θ)) =
        (Set.Ioo 0 (Real.pi / 2)).indicator
          (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) θ := by
    intro θ _
    by_cases hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)
    · simp only [F, Set.indicator_of_mem hθ]
      have hsin : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans (half_lt_self Real.pi_pos))
      have ha_nn : 0 ≤ x / Real.sin θ := div_nonneg hx hsin.le
      have hsub : Set.Ioi (x / Real.sin θ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi ha_nn
      rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub,
        integral_Ioi_mul_exp_neg_sq_div_two]
      congr 1
      rw [div_pow]
      field_simp [hsin.ne']
    · simp [F, Set.indicator_of_notMem hθ]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner] at hcart
  have hsub_outer : Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioo (-Real.pi) Real.pi := by
    intro θ hθ
    exact ⟨(neg_lt_zero.mpr Real.pi_pos).trans hθ.1, hθ.2.trans (half_lt_self Real.pi_pos)⟩
  have houter : (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (Set.Ioo 0 (Real.pi / 2)).indicator
        (fun θ : ℝ ↦ Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) θ) =
      ∫ θ in Set.Ioo 0 (Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub_outer]
  rw [houter] at hcart
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    gaussianQ x = Real.pi⁻¹ * (Real.pi * gaussianQ x) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    _ = Real.pi⁻¹ * ∫ θ in Set.Ioo 0 (Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
      rw [hcart]

/-- **Craig's integral formula** for the standard Gaussian tail function: for every $x \ge 0$,
$$Q(x) = \frac{1}{\pi} \int_0^{\pi/2} \exp\!\left(-\frac{x^2}{2\sin^2\theta}\right) d\theta.$$ -/
theorem gaussianQ_eq_craig_integral {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) := by
  rw [gaussianQ_eq_craig_setIntegral hx,
    intervalIntegral_exp_neg_sq_div_two_mul_sin_sq_eq_setIntegral]

/-! ### Evaluation at zero, global upper bound, and negative-axis sharpness -/

/-- Evaluation of Craig's trigonometric integral at $x = 0$, matching $Q(0) = 1 / 2$. -/
theorem craig_integral_zero :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-(0 : ℝ) ^ 2 / (2 * Real.sin θ ^ 2)) = 1 / 2 := by
  rw [← gaussianQ_eq_craig_integral le_rfl, gaussianQ_zero]

/-- For every real $x \in \mathbb{R}$ (positive, zero, or negative), Craig's trigonometric
integral is bounded above by $1 / 2$. -/
theorem craig_integral_le_half (x : ℝ) :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) ≤ 1 / 2 := by
  have hmono : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2))) ≤
      ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) :=
    intervalIntegral.integral_mono_on Real.pi_div_two_pos.le
      (intervalIntegrable_exp_neg_sq_div_two_mul_sin_sq x) intervalIntegrable_const
      fun θ _ ↦ exp_neg_sq_div_two_mul_sin_sq_le_one x θ
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr Real.pi_pos.le)
  have hpi : Real.pi⁻¹ * (Real.pi / 2) = 1 / 2 := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- Strict reversal of Craig's formula on $(-\infty, 0)$: for every $x < 0$,
$\pi^{-1} \int_0^{\pi/2} \exp(-x^2 / (2\sin^2\theta))\,d\theta < Q(x)$. -/
theorem craig_integral_lt_gaussianQ_of_neg {x : ℝ} (hx : x < 0) :
    Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) < gaussianQ x :=
  (craig_integral_le_half x).trans_lt (half_lt_gaussianQ_of_neg hx)

/-- Domain sharpness of Craig's formula: for every negative $x < 0$, $Q(x)$ does not equal
Craig's trigonometric integral. -/
theorem not_gaussianQ_eq_craig_integral_of_neg {x : ℝ} (hx : x < 0) :
    ¬ gaussianQ x = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-x ^ 2 / (2 * Real.sin θ ^ 2)) :=
  (craig_integral_lt_gaussianQ_of_neg hx).ne'

/-! ### Craig's moment-generating function expectation identity -/

private lemma integrable_craigMGFKernel {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {Ω : α → ℝ} (hΩm : AEMeasurable Ω P) (hΩ : ∀ᵐ ω ∂P, 0 ≤ Ω ω)
    {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun p : α × ℝ ↦ Real.exp (-(c / (2 * Real.sin p.2 ^ 2)) * Ω p.1))
      (P.prod (volume.restrict (Set.Ioo 0 (Real.pi / 2)))) := by
  let μθ : Measure ℝ := volume.restrict (Set.Ioo 0 (Real.pi / 2))
  have : Fact (volume (Set.Ioo (0 : ℝ) (Real.pi / 2)) < ⊤) := ⟨measure_Ioo_lt_top⟩
  have hmeas_Ω : AEMeasurable (fun p : α × ℝ ↦ Ω p.1) (P.prod μθ) :=
    hΩm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hmeas_t : Measurable (fun p : α × ℝ ↦ -(c / (2 * Real.sin p.2 ^ 2))) :=
    (measurable_const.div
      (measurable_const.mul ((Real.measurable_sin.comp measurable_snd).pow_const 2))).neg
  have haesm : AEStronglyMeasurable
      (fun p : α × ℝ ↦ Real.exp (-(c / (2 * Real.sin p.2 ^ 2)) * Ω p.1)) (P.prod μθ) :=
    (hmeas_t.aemeasurable.mul hmeas_Ω).exp.aestronglyMeasurable
  have hae_nn : ∀ᵐ p : α × ℝ ∂P.prod μθ, 0 ≤ Ω p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hΩ
  refine MeasureTheory.Integrable.of_bound haesm 1 ?_
  filter_upwards [hae_nn] with p hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have hcoef : 0 ≤ c / (2 * Real.sin p.2 ^ 2) := by positivity
  nlinarith

/-- Interval integrability of $\theta \mapsto M_\Omega(-c / (2\sin^2\theta))$ over $[0, \pi / 2]$
for any nonnegative measurable function $\Omega$ on a finite measure space and any $c \ge 0$. -/
theorem intervalIntegrable_mgf_neg_div_two_mul_sin_sq {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {Ω : α → ℝ} (hΩm : AEMeasurable Ω P)
    (hΩ : ∀ᵐ ω ∂P, 0 ≤ Ω ω) {c : ℝ} (hc : 0 ≤ c) :
    IntervalIntegrable (fun θ : ℝ ↦ mgf Ω P (-(c / (2 * Real.sin θ ^ 2))))
      volume 0 (Real.pi / 2) := by
  have hint_prod := integrable_craigMGFKernel hΩm hΩ hc
  have hint_on : IntegrableOn (fun θ : ℝ ↦ mgf Ω P (-(c / (2 * Real.sin θ ^ 2))))
      (Set.Ioo 0 (Real.pi / 2)) := by
    rw [IntegrableOn]
    simpa only [mgf] using hint_prod.integral_prod_right
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_div_two_pos.le).mpr hint_on

/-- **Craig's MGF expectation identity**: for any almost surely nonnegative measurable function
$\Omega$ on a finite measure space $(\Omega_0, \mathcal{F}, P)$ and any $c \ge 0$,
$$\int Q(\sqrt{c\,\Omega})\,dP
  = \frac{1}{\pi} \int_0^{\pi/2} M_\Omega\!\left(-\frac{c}{2\sin^2\theta}\right) d\theta,$$
where $M_\Omega(t) = \int e^{t\Omega}\,dP$ is `ProbabilityTheory.mgf`. -/
theorem integral_gaussianQ_sqrt_mul_eq_craig_mgf {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsFiniteMeasure P] {Ω : α → ℝ} (hΩm : AEMeasurable Ω P)
    (hΩ : ∀ᵐ ω ∂P, 0 ≤ Ω ω) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, gaussianQ (Real.sqrt (c * Ω ω)) ∂P =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 2), mgf Ω P (-(c / (2 * Real.sin θ ^ 2))) := by
  have hae_q : (fun ω ↦ gaussianQ (Real.sqrt (c * Ω ω))) =ᵐ[P]
      fun ω ↦ Real.pi⁻¹ * ∫ θ in Set.Ioo 0 (Real.pi / 2),
        Real.exp (-(c / (2 * Real.sin θ ^ 2)) * Ω ω) := by
    filter_upwards [hΩ] with ω hω
    have hcω : 0 ≤ c * Ω ω := mul_nonneg hc hω
    rw [gaussianQ_eq_craig_setIntegral (Real.sqrt_nonneg _)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    congr 1
    rw [Real.sq_sqrt hcω]
    ring
  have hswap := integral_integral_swap (f := fun ω θ ↦ Real.exp (-(c / (2 * Real.sin θ ^ 2)) * Ω ω))
    (integrable_craigMGFKernel hΩm hΩ hc)
  have hint_eq : (∫ θ in (0 : ℝ)..(Real.pi / 2), mgf Ω P (-(c / (2 * Real.sin θ ^ 2)))) =
      ∫ θ in Set.Ioo 0 (Real.pi / 2), mgf Ω P (-(c / (2 * Real.sin θ ^ 2))) := by
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le, integral_Ioc_eq_integral_Ioo]
  rw [integral_congr_ae hae_q, integral_const_mul, hswap, hint_eq]
  simp only [mgf]

end ProbabilityTheory

end
