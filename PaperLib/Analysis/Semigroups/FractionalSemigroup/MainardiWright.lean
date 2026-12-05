module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower

/-!
# The Mainardi–Wright Density, Moments, Laplace Transforms, and Nonlinear Fractional Grönwall Bounds

Develops the real-variable theory of the Mainardi–Wright ($M$-Wright) probability density
$\phi_\alpha$ for $\alpha \in (0, 1)$ from `ProbabilityTheory.stableSubDensity`, together with the
left-sided Riemann–Liouville fractional integral identity for the stable subordinator kernel and a
nonlinear running-supremum Mittag-Leffler Bihari–Grönwall bootstrap.

## Main definitions

* `PaperLib.ProbabilityTheory.mainardiWrightDensity`: Mainardi–Wright ($M$-Wright) probability
  density $\phi_\alpha$ on $\mathbb{R}$, supported on $(0, \infty)$.

## Main results

* `PaperLib.ProbabilityTheory.mainardiWrightDensity_eq_stableSubDensity_inv_rpow`,
  `PaperLib.ProbabilityTheory.stableSubDensity_eq_mainardiWrightDensity`,
  `PaperLib.ProbabilityTheory.rpow_mul_stableSubDensity_eq_mainardiWrightDensity`,
  `PaperLib.ProbabilityTheory.integral_mainardiWrightDensity`: Mainardi–Wright scaling relations
  and probability normalization.
* `PaperLib.ProbabilityTheory.integral_rpow_mul_mainardiWrightDensity`,
  `PaperLib.ProbabilityTheory.not_integrableOn_inv_mul_mainardiWrightDensity`: fractional moments
  for $\beta > -1$ and critical divergence at $\beta = -1$.
* `PaperLib.ProbabilityTheory.integral_exp_neg_mul_mainardiWrightDensity`,
  `PaperLib.ProbabilityTheory.alpha_mul_integral_id_mul_exp_neg_mul_mainardiWrightDensity`:
  Mittag-Leffler Laplace transforms on $[0, \infty)$.
* `PaperLib.ProbabilityTheory.riemannLiouvilleIntegrable_stableSubDensity`,
  `PaperLib.ProbabilityTheory.riemannLiouvilleIntegral_stableSubDensity`,
  `PaperLib.ProbabilityTheory.riemannLiouvilleIntegral_mainardiWrightDensity`: Riemann–Liouville
  fractional integral identity for the stable subordinator kernel.
* `PaperLib.MeasureTheory.nonlinear_fractional_gronwall_running_sup`,
  `PaperLib.MeasureTheory.nonlinear_fractional_gronwall_threshold`,
  `PaperLib.MeasureTheory.nonlinear_fractional_gronwall_blowup_sharpness`: nonlinear
  running-supremum Mittag-Leffler Bihari–Grönwall bootstrap and blowup sharpness.

## References

* F. Mainardi and R. Gorenflo, *On Mittag-Leffler-type functions in fractional evolution
  processes*, J. Comput. Appl. Math. 118 (2000), 283–299, `doi:10.1016/s0377-0427(00)00294-6`.
* H. Pollard, *The completely monotonic character of the Mittag-Leffler function $E_\alpha(-x)$*,
  Bull. Amer. Math. Soc. 54 (1948), 1115–1116, `doi:10.1090/s0002-9904-1948-09132-7`.
* Y. Zhou and F. Jiao, *Nonlocal Cauchy problem for fractional evolution equations*,
  Nonlinear Anal. Real World Appl. 11 (2010), 4465–4475, `doi:10.1016/j.nonrwa.2010.05.029`.
* K. Diethelm, *The Analysis of Fractional Differential Equations*, Springer, 2010,
  `doi:10.1007/978-3-642-14574-2`.
* R. L. Schilling, R. Song, and Z. Vondraček, *Bernstein Functions*, De Gruyter, 2012,
  `doi:10.1515/9783110269338`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Definition and Pointwise Evaluation of the Mainardi–Wright Density -/

/-- Mainardi–Wright density $\phi_\alpha(\theta) = (\alpha \theta)^{-1} \eta_{2\alpha}(\theta, 1)$
for $\theta > 0$, extended by $0$ on $(-\infty, 0]$. -/
noncomputable def mainardiWrightDensity (α θ : ℝ) : ℝ :=
  if 0 < θ then (α * θ)⁻¹ * stableSubDensity (2 * α) θ 1 else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mainardiWrightDensity`. -/
lemma mainardiWrightDensity_def (α θ : ℝ) : mainardiWrightDensity α θ =
    if 0 < θ then (α * θ)⁻¹ * stableSubDensity (2 * α) θ 1 else 0 := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.mainardiWrightDensity` at $\theta = 0$. -/
@[simp, grind =] theorem mainardiWrightDensity_zero (α : ℝ) : mainardiWrightDensity α 0 = 0 := by
  simp [mainardiWrightDensity_def]

/-- `PaperLib.ProbabilityTheory.mainardiWrightDensity` vanishes on $(-\infty, 0]$. -/
theorem mainardiWrightDensity_of_nonpos (α : ℝ) {θ : ℝ} (hθ : θ ≤ 0) :
    mainardiWrightDensity α θ = 0 := by rw [mainardiWrightDensity_def, ite_eq_right (not_lt.mpr hθ)]

/-- On $(0, \infty)$, `mainardiWrightDensity α θ = (α * θ)⁻¹ * stableSubDensity (2 * α) θ 1`. -/
theorem mainardiWrightDensity_of_pos (α : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    mainardiWrightDensity α θ = (α * θ)⁻¹ * stableSubDensity (2 * α) θ 1 := by
  rw [mainardiWrightDensity_def, ite_eq_left hθ]

/-! ### 2. Scaling Relations, Positivity, Continuity, and Probability Normalization -/

/-- Pointwise nonnegativity of `mainardiWrightDensity` for all $\alpha, \theta \in \mathbb{R}$. -/
theorem mainardiWrightDensity_nonneg (α θ : ℝ) : 0 ≤ mainardiWrightDensity α θ := by
  by_cases hθ : 0 < θ
  · rw [mainardiWrightDensity_of_pos α hθ]; rcases le_or_gt 0 α with hα | hα
    · exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hα hθ.le)) (stableSubDensity_nonneg (2 * α) θ 1)
    · rw [stableSubDensity_def, ite_eq_left hθ,
        TauCeti.Probability.stablePDFReal_of_invalid (Or.inl (by linarith)), mul_zero]
  · rw [mainardiWrightDensity_of_nonpos α (not_lt.mp hθ)]

/-- For $\alpha \in (0, 1)$, `mainardiWrightDensity α θ > 0` holds if and only if $\theta > 0$. -/
theorem mainardiWrightDensity_pos_iff {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < mainardiWrightDensity α θ ↔ 0 < θ := by
  refine ⟨fun h ↦ ?_, fun hθ ↦ ?_⟩
  · by_contra hle; exact lt_irrefl 0 ((mainardiWrightDensity_of_nonpos α (not_lt.mp hle)) ▸ h)
  · rw [mainardiWrightDensity_of_pos α hθ]; exact mul_pos (inv_pos.mpr (mul_pos hα0 hθ))
      ((stableSubDensity_pos_iff (by linarith) (by linarith) hθ).mpr zero_lt_one)

/-- Borel measurability of `PaperLib.ProbabilityTheory.mainardiWrightDensity` for
$\alpha \in (0, 1)$. -/
theorem measurable_mainardiWrightDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (mainardiWrightDensity α) := by
  have heq : mainardiWrightDensity α =
      (Ioi (0 : ℝ)).indicator (fun θ ↦ (α * θ)⁻¹ * stableSubDensity (2 * α) θ 1) := by
    ext θ; by_cases hθ : 0 < θ
    · rw [indicator_of_mem hθ, mainardiWrightDensity_of_pos α hθ]
    · rw [indicator_of_notMem hθ, mainardiWrightDensity_of_nonpos α (not_lt.mp hθ)]
  rw [heq]; exact (((measurable_const.mul measurable_id).inv).mul
    ((measurable_uncurry_stableSubDensity (by linarith) (by linarith)).comp
      (measurable_id.prodMk measurable_const))).indicator measurableSet_Ioi

/-- Strong measurability of `PaperLib.ProbabilityTheory.mainardiWrightDensity` for
$\alpha \in (0, 1)$. -/
theorem stronglyMeasurable_mainardiWrightDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    StronglyMeasurable (mainardiWrightDensity α) :=
  (measurable_mainardiWrightDensity hα0 hα1).stronglyMeasurable

private lemma lintegral_comp_mul_left_set {f : ℝ → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ s in (fun s : ℝ ↦ c * s) ⁻¹' S, f (c * s)) = ENNReal.ofReal c⁻¹ * ∫⁻ y in S, f y := by
  have hm : Measurable (fun s : ℝ ↦ c * s) := by fun_prop
  have hvol : Measure.map (fun s : ℝ ↦ c * s) volume = ENNReal.ofReal c⁻¹ • volume := by
    have h := Real.map_volume_mul_left hc.ne'; rwa [abs_of_pos (inv_pos.mpr hc)] at h
  have h1 := lintegral_map (μ := volume) (hf.indicator hS) hm
  rw [hvol, lintegral_smul_measure, smul_eq_mul, lintegral_indicator hS] at h1
  rw [h1, ← lintegral_indicator (hm hS)]; rfl

private lemma stableSubDensity_scale_two_mul {α u t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u)
    (ht : 0 < t) : stableSubDensity (2 * α) u t = t⁻¹ * stableSubDensity (2 * α) (u / t ^ α) 1 := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  set u' : ℝ := u / t ^ α; have hu' : 0 < u' := div_pos hu (Real.rpow_pos_of_pos ht _)
  have hcomp : (fun s : ℝ ↦ t * s) ∘ (fun s : ℝ ↦ u' ^ (2 / (2 * α)) * s) =
      fun s : ℝ ↦ u ^ (2 / (2 * α)) * s := by
    ext s; dsimp only [Function.comp_apply, u']
    rw [Real.div_rpow hu.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
      show α * (2 / (2 * α)) = 1 by field_simp [hα0.ne'], Real.rpow_one]; field_simp [ht.ne']
  have hm_t : Measurable (fun s : ℝ ↦ t * s) := by fun_prop
  have hmap : (stableSubMeasure (2 * α) u').map (fun s : ℝ ↦ t * s) =
      stableSubMeasure (2 * α) u := by
    rw [← stableSubMeasure_map_scale h2α0 h2α2 hu', Measure.map_map hm_t (by fun_prop), hcomp,
      stableSubMeasure_map_scale h2α0 h2α2 hu]
  have hm_div : Measurable (fun y : ℝ ↦ ENNReal.ofReal (stableSubDensity (2 * α) u' (y / t))) :=
    ((measurable_stableSubDensity (2 * α) u').comp (measurable_id.div_const t)).ennreal_ofReal
  have heq_meas : volume.withDensity
        (fun y ↦ ENNReal.ofReal (t⁻¹ * stableSubDensity (2 * α) u' (y / t))) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (stableSubDensity (2 * α) u y)) := by
    rw [← stableSubMeasure_eq_withDensity h2α0 h2α2 hu, ← hmap,
      stableSubMeasure_eq_withDensity h2α0 h2α2 hu']; refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hm_t hS, withDensity_apply _ (hm_t hS), withDensity_apply _ hS]
    have hchg := lintegral_comp_mul_left_set hm_div ht hS
    simp only [mul_div_cancel_left₀ _ ht.ne'] at hchg
    rw [hchg, ← lintegral_const_mul (ENNReal.ofReal t⁻¹) hm_div]
    exact setLIntegral_congr_fun hS fun _ _ ↦ ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)
  have _ : IsProbabilityMeasure (stableSubMeasure (2 * α) u) :=
    isProbabilityMeasure_stableSubMeasure h2α0 h2α2 u
  have _ : SigmaFinite (volume.withDensity
      (fun y ↦ ENNReal.ofReal (stableSubDensity (2 * α) u y))) := by
    rw [← stableSubMeasure_eq_withDensity h2α0 h2α2 hu]; infer_instance
  have _ : SigmaFinite (volume.withDensity
      (fun y ↦ ENNReal.ofReal (t⁻¹ * stableSubDensity (2 * α) u' (y / t)))) := by
    rw [heq_meas]; infer_instance
  have hm_scaled : Measurable
      (fun y : ℝ ↦ ENNReal.ofReal (t⁻¹ * stableSubDensity (2 * α) u' (y / t))) :=
    (measurable_const.mul ((measurable_stableSubDensity (2 * α) u').comp
      (measurable_id.div_const t))).ennreal_ofReal
  have hrn1 := Measure.rnDeriv_withDensity volume hm_scaled
  have hrn2 := Measure.rnDeriv_withDensity volume
    (measurable_stableSubDensity (2 * α) u).ennreal_ofReal
  rw [heq_meas] at hrn1
  have hae : (fun y : ℝ ↦ t⁻¹ * stableSubDensity (2 * α) u' (y / t)) =ᵐ[volume]
      fun y : ℝ ↦ stableSubDensity (2 * α) u y := by
    filter_upwards [hrn1.symm.trans hrn2] with y hy; have hto := congrArg ENNReal.toReal hy
    rwa [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr ht.le) (stableSubDensity_nonneg _ _ _)),
      ENNReal.toReal_ofReal (stableSubDensity_nonneg _ _ _)] at hto
  have hpt := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) isOpen_Ioi
    (continuous_const.mul ((continuous_stableSubDensity (2 * α) u').comp
      (continuous_id.div_const t))).continuousOn
    (continuous_stableSubDensity (2 * α) u).continuousOn ht
  simpa [div_self ht.ne'] using hpt.symm

/-- Unit-time stable-subordinator representation: for $\alpha \in (0, 1)$ and $\theta > 0$,
$\phi_\alpha(\theta) = \alpha^{-1} \theta^{-1 - 1/\alpha} \eta_{2\alpha}(1, \theta^{-1/\alpha})$. -/
theorem mainardiWrightDensity_eq_stableSubDensity_inv_rpow {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) : mainardiWrightDensity α θ =
      α⁻¹ * θ ^ (-1 - α⁻¹) * stableSubDensity (2 * α) 1 (θ ^ (-α⁻¹)) := by
  have hsc := stableSubDensity_scale_two_mul hα0 hα1 zero_lt_one (Real.rpow_pos_of_pos hθ (-α⁻¹))
  have hs_pow : (θ ^ (-α⁻¹)) ^ α = θ⁻¹ := by
    rw [← Real.rpow_mul hθ.le, neg_mul, inv_mul_cancel₀ hα0.ne', Real.rpow_neg_one]
  rw [hs_pow, one_div, inv_inv, ← Real.rpow_neg hθ.le, neg_neg] at hsc
  have hmul : stableSubDensity (2 * α) θ 1 =
      θ ^ (-α⁻¹) * stableSubDensity (2 * α) 1 (θ ^ (-α⁻¹)) := by
    rw [hsc, ← mul_assoc, ← Real.rpow_add hθ, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [mainardiWrightDensity_of_pos α hθ, hmul, mul_inv, ← mul_assoc, mul_assoc α⁻¹,
    ← Real.rpow_neg_one θ, ← Real.rpow_add hθ, sub_eq_add_neg]

/-- Self-similar scaling bridge: for $\alpha \in (0, 1)$, $u > 0$, and $t > 0$,
$\eta_{2\alpha}(u, t) = t^{-1 - \alpha} \alpha u\,\phi_\alpha(t^{-\alpha} u)$. -/
theorem stableSubDensity_eq_mainardiWrightDensity {α u t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) (ht : 0 < t) : stableSubDensity (2 * α) u t =
      t ^ (-1 - α) * α * u * mainardiWrightDensity α (t ^ (-α) * u) := by
  have hθ : 0 < t ^ (-α) * u := mul_pos (Real.rpow_pos_of_pos ht _) hu
  have hdiv : u / t ^ α = t ^ (-α) * u := by rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, mul_comm]
  rw [stableSubDensity_scale_two_mul hα0 hα1 hu ht, hdiv, mainardiWrightDensity_of_pos α hθ]
  have ht_pow : t ^ (-1 - α) * (t ^ (-α))⁻¹ = t⁻¹ := by
    rw [← Real.rpow_neg ht.le, neg_neg, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_neg_one]
  have ht_ne : t ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hcancel : t ^ (-1 - α) * α * u * (α * (t ^ (-α) * u))⁻¹ = t⁻¹ := by
    calc t ^ (-1 - α) * α * u * (α * (t ^ (-α) * u))⁻¹
        = (t ^ (-1 - α) * (t ^ (-α))⁻¹) * ((α * u) * (α * u)⁻¹) := by
          field_simp [hα0.ne', hu.ne', ht_ne]
      _ = t⁻¹ := by rw [ht_pow, mul_inv_cancel₀ (mul_pos hα0 hu).ne', mul_one]
  rw [← mul_assoc, hcancel]

/-- Rescaled subordination identity $t^\alpha \eta_{2\alpha}(t^\alpha \theta, t) =
t^{\alpha - 1} \alpha \theta\,\phi_\alpha(\theta)$ for $\alpha \in (0, 1)$ and $\theta, t > 0$. -/
theorem rpow_mul_stableSubDensity_eq_mainardiWrightDensity {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (ht : 0 < t) : t ^ α * stableSubDensity (2 * α) (t ^ α * θ) t =
      t ^ (α - 1) * α * θ * mainardiWrightDensity α θ := by
  rw [stableSubDensity_eq_mainardiWrightDensity hα0 hα1 (mul_pos (Real.rpow_pos_of_pos ht α) hθ) ht]
  have hθ_eq : t ^ (-α) * (t ^ α * θ) = θ := by
    rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]
  have hpow : t ^ α * (t ^ (-1 - α) * t ^ α) = t ^ (α - 1) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  rw [hθ_eq]; linear_combination α * θ * mainardiWrightDensity α θ * hpow

/-- Continuity of `mainardiWrightDensity α` on $(0, \infty)$ for $\alpha \in (0, 1)$. -/
theorem continuousOn_mainardiWrightDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ContinuousOn (mainardiWrightDensity α) (Ioi 0) := by
  refine ContinuousOn.congr ?_ (fun θ hθ ↦
    mainardiWrightDensity_eq_stableSubDensity_inv_rpow hα0 hα1 (mem_Ioi.mp hθ))
  exact (continuousOn_const.mul
    (ContinuousOn.rpow_const continuousOn_id fun θ hθ ↦ Or.inl (mem_Ioi.mp hθ).ne')).mul
    ((continuous_stableSubDensity (2 * α) 1).comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun θ hθ ↦ Or.inl (mem_Ioi.mp hθ).ne'))

private lemma rpow_mul_mainardiWrightDensity_eq_comp {α β θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) : (|(-α⁻¹)| * θ ^ (-α⁻¹ - 1)) •
      ((θ ^ (-α⁻¹)) ^ (-α * β) * stableSubDensity (2 * α) 1 (θ ^ (-α⁻¹))) =
      θ ^ β * mainardiWrightDensity α θ := by
  rw [abs_neg, abs_of_pos (inv_pos.mpr hα0), smul_eq_mul, ← Real.rpow_mul hθ.le,
    show -α⁻¹ * (-α * β) = β by field_simp [hα0.ne'],
    mainardiWrightDensity_eq_stableSubDensity_inv_rpow hα0 hα1 hθ,
    show -α⁻¹ - 1 = -1 - α⁻¹ by ring]; ring

/-- Integrability of `mainardiWrightDensity α` on $(0, \infty)$ for $\alpha \in (0, 1)$. -/
theorem integrableOn_mainardiWrightDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (mainardiWrightDensity α) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_Ioi_comp_rpow_iff (stableSubDensity (2 * α) 1)
    (neg_ne_zero.mpr (inv_ne_zero hα0.ne'))).mpr (integrableOn_stableSubDensity (2 * α) 1))
    (fun _ hθ ↦ by simpa using rpow_mul_mainardiWrightDensity_eq_comp (β := 0) hα0 hα1 hθ)
    measurableSet_Ioi

private lemma indicator_Ioi_mainardiWrightDensity (α : ℝ) :
    (Ioi (0 : ℝ)).indicator (mainardiWrightDensity α) = mainardiWrightDensity α := by
  ext θ; by_cases hθ : 0 < θ
  · exact indicator_of_mem hθ _
  · rw [indicator_of_notMem hθ, mainardiWrightDensity_of_nonpos α (not_lt.mp hθ)]

/-- Global Lebesgue integrability of `mainardiWrightDensity α` on $\mathbb{R}$ for
$\alpha \in (0, 1)$. -/
theorem integrable_mainardiWrightDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Integrable (mainardiWrightDensity α) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_mainardiWrightDensity hα0 hα1)
    |> (indicator_Ioi_mainardiWrightDensity α ▸ ·)

/-- Probability normalization $\int_0^\infty \phi_\alpha(\theta)\,\mathrm{d}\theta = 1$ for
$\alpha \in (0, 1)$. -/
theorem integral_mainardiWrightDensity_Ioi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ θ in Ioi (0 : ℝ), mainardiWrightDensity α θ = 1 := by
  have hcongr : (∫ θ in Ioi (0 : ℝ), mainardiWrightDensity α θ) = ∫ θ in Ioi (0 : ℝ),
      (|(-α⁻¹)| * θ ^ (-α⁻¹ - 1)) • stableSubDensity (2 * α) 1 (θ ^ (-α⁻¹)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hθ ↦ by
      simpa using (rpow_mul_mainardiWrightDensity_eq_comp (β := 0) hα0 hα1 hθ).symm
  rw [hcongr, integral_comp_rpow_Ioi (stableSubDensity (2 * α) 1)
      (neg_ne_zero.mpr (inv_ne_zero hα0.ne')),
    setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) zero_lt_one]

/-- Global probability normalization $\int_{\mathbb{R}} \phi_\alpha(\theta)\,\mathrm{d}\theta = 1$
for $\alpha \in (0, 1)$. -/
theorem integral_mainardiWrightDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ θ : ℝ, mainardiWrightDensity α θ = 1 := by
  rw [← integral_mainardiWrightDensity_Ioi hα0 hα1, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_mainardiWrightDensity]

/-! ### 3. Fractional Moment Formula and Critical $\beta = -1$ Divergence -/

private lemma integrableOn_exp_neg_mul_stableSubDensity {α u z : ℝ} (hz : 0 ≤ z) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(z * s)) * stableSubDensity α u s) (Ioi 0) := by
  refine (integrableOn_stableSubDensity α u).mono'
    (((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
      (measurable_stableSubDensity α u)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _))]
  exact mul_le_of_le_one_left (stableSubDensity_nonneg _ _ _)
    (Real.exp_le_one_iff.mpr (by nlinarith [hz, (mem_Ioi.mp hs).le]))

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a q : ℝ} (ha : 0 < a) (hq : -1 < q) :
    IntegrableOn (fun z : ℝ ↦ z ^ q * Real.exp (-(a * z))) (Ioi 0) := by
  have h0 : IntegrableOn (fun w : ℝ ↦ w ^ q * Real.exp (-w)) (Ioi 0) := by
    simpa [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := q) hq zero_lt_one
  have h1 := (integrableOn_Ioi_comp_mul_left_iff
    (fun w : ℝ ↦ w ^ q * Real.exp (-w)) 0 ha).mpr (by simpa using h0)
  refine IntegrableOn.congr_fun (h1.const_mul (a ^ q)⁻¹) (fun z hz ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow ha.le (mem_Ioi.mp hz).le]; field_simp [(Real.rpow_pos_of_pos ha q).ne']

private lemma integrableOn_and_integral_of_lintegral {f : ℝ → ℝ} {I : ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f) (hI : 0 ≤ I)
    (hlint : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (f s)) = ENNReal.ofReal I) :
    IntegrableOn f (Ioi 0) ∧ (∫ s in Ioi (0 : ℝ), f s) = I := by
  have hint : IntegrableOn f (Ioi 0) := ⟨hm, by
    rw [hasFiniteIntegral_iff_eNorm,
      lintegral_congr_ae (hnn.mono fun _ h ↦ Real.eNorm_eq_ofReal h), hlint]
    exact ENNReal.ofReal_lt_top⟩
  exact ⟨hint, by rw [← ENNReal.toReal_ofReal hI, ← hlint,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]⟩

private lemma lintegral_mul_stableSubDensity_eq {α c : ℝ} {g k : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hc : 0 ≤ c) (hk : Measurable k) (hk_nn : ∀ z > 0, 0 ≤ k z)
    (hφ : Measurable (Function.uncurry φ)) (hφ_nn : ∀ s > 0, ∀ z > 0, 0 ≤ φ z s)
    (hrep : ∀ s > 0, IntegrableOn (fun z ↦ k z * φ z s) (Ioi 0) ∧
      g s = c * ∫ z in Ioi (0 : ℝ), k z * φ z s)
    (hlap : ∀ z > 0, IntegrableOn (fun s ↦ φ z s * stableSubDensity (2 * α) 1 s) (Ioi 0)) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s * stableSubDensity (2 * α) 1 s)) = ENNReal.ofReal c *
      ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal
        (k z * ∫ s in Ioi (0 : ℝ), φ z s * stableSubDensity (2 * α) 1 s) := by
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (k p.2 * φ p.2 p.1 * stableSubDensity (2 * α) 1 p.1)) :=
    (((hk.comp measurable_snd).mul (hφ.comp measurable_swap)).mul
      ((measurable_stableSubDensity (2 * α) 1).comp measurable_fst)).ennreal_ofReal
  have h1 : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (g s * stableSubDensity (2 * α) 1 s)) =
      ENNReal.ofReal c * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z in Ioi (0 : ℝ),
        ENNReal.ofReal (k z * φ z s * stableSubDensity (2 * α) 1 s) := by
    rw [← lintegral_const_mul _ (hmeas2.lintegral_prod_right' (ν := volume.restrict (Ioi 0)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    obtain ⟨hint_z, hgs⟩ := hrep s (mem_Ioi.mp hs)
    rw [hgs, mul_assoc, ← integral_mul_const, ENNReal.ofReal_mul hc,
      ofReal_integral_eq_lintegral_ofReal (hint_z.mul_const _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
          mul_nonneg (mul_nonneg (hk_nn z hz) (hφ_nn s hs z hz)) (stableSubDensity_nonneg _ _ _))]
  rw [h1, lintegral_lintegral_swap (f := fun s z ↦
    ENNReal.ofReal (k z * φ z s * stableSubDensity (2 * α) 1 s)) hmeas2.aemeasurable]
  congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
  have hm_s : Measurable (fun s : ℝ ↦ φ z s * stableSubDensity (2 * α) 1 s) :=
    (hφ.comp (measurable_const.prodMk measurable_id)).mul (measurable_stableSubDensity (2 * α) 1)
  have hmul : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (k z * φ z s * stableSubDensity (2 * α) 1 s)) =
      ENNReal.ofReal (k z) * ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (φ z s * stableSubDensity (2 * α) 1 s) := by
    rw [← lintegral_const_mul _ hm_s.ennreal_ofReal]
    exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [mul_assoc, ENNReal.ofReal_mul (hk_nn z hz)]
  rw [hmul, ← ofReal_integral_eq_lintegral_ofReal (hlap z hz)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        mul_nonneg (hφ_nn s hs z hz) (stableSubDensity_nonneg _ _ _)),
    ← ENNReal.ofReal_mul (hk_nn z hz)]

private lemma lintegral_rpow_neg_mul_stableSubDensity {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-α * β) * stableSubDensity (2 * α) 1 s)) =
      ENNReal.ofReal (Real.Gamma (1 + β) / Real.Gamma (1 + α * β)) := by
  set r : ℝ := α * β; have hr : 0 < r := mul_pos hα0 hβ
  have hΓr : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  have hton := lintegral_mul_stableSubDensity_eq (α := α) (c := (Real.Gamma r)⁻¹)
    (g := fun s ↦ s ^ (-r)) (k := fun z ↦ z ^ (r - 1)) (φ := fun z s ↦ Real.exp (-(z * s)))
    (inv_nonneg.mpr hΓr.le) (measurable_id.pow_const _) (fun _ hz ↦ Real.rpow_nonneg hz.le _)
    (Real.measurable_exp.comp (measurable_fst.mul measurable_snd).neg)
    (fun _ _ _ _ ↦ (Real.exp_pos _).le)
    (fun s hs ↦ ⟨IntegrableOn.congr_fun
        (integrableOn_rpow_mul_exp_neg_mul_Ioi (q := r - 1) hs (by linarith))
        (fun z _ ↦ by rw [mul_comm s z]) measurableSet_Ioi, by
      have hval := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith : -1 < r - 1) hs
      simp only [Real.rpow_one, sub_add_cancel, div_one, mul_one] at hval
      have hc : (∫ z in Ioi (0 : ℝ), z ^ (r - 1) * Real.exp (-(z * s))) =
          ∫ z in Ioi (0 : ℝ), z ^ (r - 1) * Real.exp (-s * z) :=
        setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by congr 2; ring
      rw [hc, hval]; field_simp [hΓr.ne']⟩)
    (fun _ hz ↦ integrableOn_exp_neg_mul_stableSubDensity hz.le)
  have hinner : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ (r - 1) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-(z * s)) * stableSubDensity (2 * α) 1 s)) =
      ENNReal.ofReal ((1 / α) * Real.Gamma ((r - 1 + 1) / α)) := by
    have hcongr : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ (r - 1) *
          ∫ s in Ioi (0 : ℝ), Real.exp (-(z * s)) * stableSubDensity (2 * α) 1 s)) =
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ (r - 1) * Real.exp (-z ^ α)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
        rw [laplace_stableSubDensity (by linarith) (by linarith) zero_lt_one (mem_Ioi.mp hz).le,
          show 2 * α / 2 = α by ring, one_mul]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_rpow_mul_exp_neg_rpow (by linarith) hα0)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hz).le _) (Real.exp_pos _).le),
      integral_rpow_mul_exp_neg_rpow hα0 (q := r - 1) (by linarith)]
  rw [show -α * β = -r by dsimp [r]; ring, hton, hinner,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓr.le)]; congr 1
  have hrα : (r - 1 + 1) / α = β := by rw [sub_add_cancel]; dsimp [r]; field_simp [hα0.ne']
  rw [hrα, show 1 + β = β + 1 by ring, show 1 + α * β = r + 1 by dsimp [r]; ring,
    Real.Gamma_add_one hβ.ne', Real.Gamma_add_one hr.ne']; dsimp [r]
  field_simp [hα0.ne', hβ.ne', hΓr.ne']

private lemma lintegral_rpow_pos_mul_stableSubDensity {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : β < 0) (hβ1 : -1 < β) :
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (-α * β) * stableSubDensity (2 * α) 1 s)) =
      ENNReal.ofReal (Real.Gamma (1 + β) / Real.Gamma (1 + α * β)) := by
  set γ : ℝ := -α * β; have hγ0 : 0 < γ := by dsimp [γ]; nlinarith
  have hγα : γ < α := by dsimp [γ]; nlinarith
  have hγ1 : γ < 1 := hγα.trans hα1
  have hΓ1γ : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (sub_pos.mpr hγ1)
  have hton := lintegral_mul_stableSubDensity_eq (α := α) (c := γ / Real.Gamma (1 - γ))
    (g := fun s ↦ s ^ γ) (k := fun z ↦ z ^ (-(γ + 1))) (φ := fun z s ↦ 1 - Real.exp (-(s * z)))
    (div_nonneg hγ0.le hΓ1γ.le) (measurable_id.pow_const _) (fun _ hz ↦ Real.rpow_nonneg hz.le _)
    (by fun_prop : Measurable (Function.uncurry fun z s : ℝ ↦ 1 - Real.exp (-(s * z))))
    (fun _ hs _ hz ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hs.le, hz.le])))
    (fun s hs ↦ ⟨by
      have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (-(γ + 1)) * (1 - Real.exp (-u))) (Ioi 0) := by
        simpa [Real.rpow_one] using TauCeti.integrableOn_rpow_neg_mul_one_sub_exp_neg_rpow hγ0 hγ1
      have h1 := (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ u ^ (-(γ + 1)) * (1 - Real.exp (-u))) 0 hs).mpr (by simpa using h0)
      refine IntegrableOn.congr_fun (h1.const_mul (s ^ (γ + 1))) (fun z hz ↦ ?_) measurableSet_Ioi
      have hpow : z ^ (-(γ + 1)) = s ^ (γ + 1) * (s * z) ^ (-(γ + 1)) := by
        rw [Real.mul_rpow hs.le (mem_Ioi.mp hz).le, ← mul_assoc, ← Real.rpow_add hs,
          add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hpow]; ring, by
      have hval := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow hs hγ0 hγ1
      simp only [Real.rpow_one, div_one] at hval; rw [hval]; field_simp [hγ0.ne', hΓ1γ.ne']⟩)
    (fun z hz ↦ IntegrableOn.congr_fun ((integrableOn_stableSubDensity (2 * α) 1).sub
      (integrableOn_exp_neg_mul_stableSubDensity hz.le))
      (fun s _ ↦ by simp only [Pi.sub_apply]; rw [mul_comm s z]; ring) measurableSet_Ioi)
  have hinner : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ (-(γ + 1)) *
        ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-(s * z))) * stableSubDensity (2 * α) 1 s)) =
      ENNReal.ofReal (Real.Gamma (1 - γ / α) / γ) := by
    have hcongr : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ (-(γ + 1)) *
          ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-(s * z))) * stableSubDensity (2 * α) 1 s)) =
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (z ^ (-(γ + 1)) * (1 - Real.exp (-z ^ α))) :=
      setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ by
        have hc : (∫ s in Ioi (0 : ℝ), (1 - Real.exp (-(s * z))) * stableSubDensity (2 * α) 1 s) =
            ∫ s in Ioi (0 : ℝ), (stableSubDensity (2 * α) 1 s -
              Real.exp (-(z * s)) * stableSubDensity (2 * α) 1 s) :=
          setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [mul_comm s z]; ring
        rw [hc, integral_sub (integrableOn_stableSubDensity (2 * α) 1)
          (integrableOn_exp_neg_mul_stableSubDensity (mem_Ioi.mp hz).le),
          setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) zero_lt_one,
          laplace_stableSubDensity (by linarith) (by linarith) zero_lt_one (mem_Ioi.mp hz).le,
          show 2 * α / 2 = α by ring, one_mul]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrableOn_rpow_neg_mul_one_sub_exp_neg_rpow hγ0 hγα)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦
        mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hz).le _)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (Real.rpow_nonneg (mem_Ioi.mp hz).le _))))),
      TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_rpow hγ0 hγα]
  rw [hton, hinner, ← ENNReal.ofReal_mul (div_nonneg hγ0.le hΓ1γ.le)]; congr 1
  rw [show 1 - γ / α = 1 + β by dsimp [γ]; field_simp [hα0.ne']; ring,
    show 1 - γ = 1 + α * β by dsimp [γ]; ring]
  field_simp [hγ0.ne', (Real.Gamma_pos_of_pos (by linarith : 0 < 1 + α * β)).ne']

private lemma integrableOn_and_integral_rpow_stableSubDensity {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : -1 < β) : IntegrableOn (fun s : ℝ ↦ s ^ (-α * β) * stableSubDensity (2 * α) 1 s) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), s ^ (-α * β) * stableSubDensity (2 * α) 1 s) =
        Real.Gamma (1 + β) / Real.Gamma (1 + α * β) := by
  refine integrableOn_and_integral_of_lintegral
    (((measurable_id.pow_const (-α * β)).mul
      (measurable_stableSubDensity (2 * α) 1)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hs).le _) (stableSubDensity_nonneg _ _ _))
    (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by nlinarith))).le ?_
  rcases lt_trichotomy β 0 with hlt | rfl | hgt
  · exact lintegral_rpow_pos_mul_stableSubDensity hα0 hα1 hlt hβ
  · simp only [mul_zero, Real.rpow_zero, one_mul, add_zero,
      div_self (Real.Gamma_pos_of_pos zero_lt_one).ne']
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_stableSubDensity (2 * α) 1)
        (ae_of_all _ fun _ ↦ stableSubDensity_nonneg _ _ _),
      setIntegral_stableSubDensity_Ioi (by linarith) (by linarith) zero_lt_one]
  · exact lintegral_rpow_neg_mul_stableSubDensity hα0 hα1 hgt

/-- Fractional moment integrability of `mainardiWrightDensity α` for $\alpha \in (0, 1)$,
$\beta > -1$. -/
theorem integrableOn_rpow_mul_mainardiWrightDensity {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : -1 < β) : IntegrableOn (fun θ : ℝ ↦ θ ^ β * mainardiWrightDensity α θ) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_Ioi_comp_rpow_iff (fun s : ℝ ↦ s ^ (-α * β) * stableSubDensity (2 * α) 1 s)
      (neg_ne_zero.mpr (inv_ne_zero hα0.ne'))).mpr
      (integrableOn_and_integral_rpow_stableSubDensity hα0 hα1 hβ).1)
    (fun _ hθ ↦ rpow_mul_mainardiWrightDensity_eq_comp hα0 hα1 hθ) measurableSet_Ioi

/-- Exact fractional moment formula $\int_0^\infty \theta^\beta \phi_\alpha(\theta)\,
\mathrm{d}\theta = \Gamma(1 + \beta) / \Gamma(1 + \alpha \beta)$ for $\alpha \in (0, 1)$ and
$\beta > -1$. -/
theorem integral_rpow_mul_mainardiWrightDensity {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : -1 < β) : ∫ θ in Ioi (0 : ℝ), θ ^ β * mainardiWrightDensity α θ =
      Real.Gamma (1 + β) / Real.Gamma (1 + α * β) := by
  have hcongr : (∫ θ in Ioi (0 : ℝ), θ ^ β * mainardiWrightDensity α θ) =
      ∫ θ in Ioi (0 : ℝ), (|(-α⁻¹)| * θ ^ (-α⁻¹ - 1)) •
        ((θ ^ (-α⁻¹)) ^ (-α * β) * stableSubDensity (2 * α) 1 (θ ^ (-α⁻¹))) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hθ ↦
      (rpow_mul_mainardiWrightDensity_eq_comp hα0 hα1 hθ).symm
  rw [hcongr, integral_comp_rpow_Ioi (fun s : ℝ ↦ s ^ (-α * β) * stableSubDensity (2 * α) 1 s)
      (neg_ne_zero.mpr (inv_ne_zero hα0.ne')),
    (integrableOn_and_integral_rpow_stableSubDensity hα0 hα1 hβ).2]

/-- First-moment integrability $\theta \mapsto \theta \phi_\alpha(\theta) \in L^1(0, \infty)$ for
$\alpha \in (0, 1)$. -/
theorem integrableOn_id_mul_mainardiWrightDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun θ : ℝ ↦ θ * mainardiWrightDensity α θ) (Ioi 0) :=
  IntegrableOn.congr_fun
    (integrableOn_rpow_mul_mainardiWrightDensity (β := 1) hα0 hα1 (by norm_num))
    (fun _ _ ↦ by rw [Real.rpow_one]) measurableSet_Ioi

/-- First-moment evaluation $\int_0^\infty \theta \phi_\alpha(\theta)\,\mathrm{d}\theta =
\Gamma(1 + \alpha)^{-1}$ for $\alpha \in (0, 1)$. -/
theorem integral_id_mul_mainardiWrightDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ θ in Ioi (0 : ℝ), θ * mainardiWrightDensity α θ = (Real.Gamma (1 + α))⁻¹ := by
  have hcongr : (∫ θ in Ioi (0 : ℝ), θ * mainardiWrightDensity α θ) =
      ∫ θ in Ioi (0 : ℝ), θ ^ (1 : ℝ) * mainardiWrightDensity α θ :=
    setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ by rw [Real.rpow_one]
  rw [hcongr, integral_rpow_mul_mainardiWrightDensity (β := 1) hα0 hα1 (by norm_num),
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, mul_one, one_div]

/-- Normalized first-moment evaluation
$\alpha \int_0^\infty \theta \phi_\alpha(\theta)\,\mathrm{d}\theta = \Gamma(\alpha)^{-1}$ for
$\alpha \in (0, 1)$. -/
theorem alpha_mul_integral_id_mul_mainardiWrightDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    α * ∫ θ in Ioi (0 : ℝ), θ * mainardiWrightDensity α θ = (Real.Gamma α)⁻¹ := by
  rw [integral_id_mul_mainardiWrightDensity hα0 hα1, add_comm 1 α, Real.Gamma_add_one hα0.ne',
    mul_inv, ← mul_assoc, mul_inv_cancel₀ hα0.ne', one_mul]

/-- Critical $\beta = -1$ sharpness: for $\alpha \in (0, 1)$, $\theta \mapsto \theta^{-1}
\phi_\alpha(\theta)$ is not integrable on $(0, \infty)$. -/
theorem not_integrableOn_inv_mul_mainardiWrightDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ IntegrableOn (fun θ : ℝ ↦ θ⁻¹ * mainardiWrightDensity α θ) (Ioi 0) := by
  intro hinv; have hdom := hinv.add (integrableOn_mainardiWrightDensity hα0 hα1)
  set C : ℝ := ∫ θ in Ioi (0 : ℝ), (θ⁻¹ * mainardiWrightDensity α θ + mainardiWrightDensity α θ)
  have hbound : ∀ ε ∈ Ioo (0 : ℝ) 1,
      Real.Gamma (ε + 1) / Real.Gamma (1 + α * (ε - 1)) ≤ ε * C := fun ε hε ↦ by
    have hle : Real.Gamma ε / Real.Gamma (1 + α * (ε - 1)) ≤ C := by
      have hmom := integral_rpow_mul_mainardiWrightDensity (β := ε - 1) hα0 hα1 (by linarith [hε.1])
      rw [show 1 + (ε - 1) = ε by ring] at hmom; rw [← hmom]
      refine setIntegral_mono_on
        (integrableOn_rpow_mul_mainardiWrightDensity (β := ε - 1) hα0 hα1 (by linarith [hε.1]))
        hdom measurableSet_Ioi fun θ hθ ↦ ?_
      have hθ_pos : 0 < θ := mem_Ioi.mp hθ
      have hrpow_le : θ ^ (ε - 1) ≤ θ⁻¹ + 1 := by
        rcases le_or_gt θ 1 with hθ1 | hθ1
        · exact (Real.rpow_le_rpow_of_exponent_ge hθ_pos hθ1 (by linarith [hε.1])).trans
            ((Real.rpow_neg_one θ).trans_le (le_add_of_nonneg_right zero_le_one))
        · exact (Real.rpow_le_one_of_one_le_of_nonpos hθ1.le (by linarith [hε.2])).trans
            (le_add_of_nonneg_left (inv_nonneg.mpr hθ_pos.le))
      calc θ ^ (ε - 1) * mainardiWrightDensity α θ
          ≤ (θ⁻¹ + 1) * mainardiWrightDensity α θ :=
            mul_le_mul_of_nonneg_right hrpow_le (mainardiWrightDensity_nonneg α θ)
        _ = θ⁻¹ * mainardiWrightDensity α θ + mainardiWrightDensity α θ := by ring
    have hmul := mul_le_mul_of_nonneg_left hle hε.1.le
    rwa [mul_div_assoc', ← Real.Gamma_add_one hε.1.ne'] at hmul
  have hcont_num : ContinuousAt (fun ε : ℝ ↦ Real.Gamma (ε + 1)) 0 :=
    (Real.differentiableAt_Gamma fun m ↦ by
      linarith [neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m)]).continuousAt.comp
      (continuousAt_id.add continuousAt_const)
  have hcont_den : ContinuousAt (fun ε : ℝ ↦ Real.Gamma (1 + α * (ε - 1))) 0 :=
    (Real.differentiableAt_Gamma fun m ↦ by
      linarith [neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m)]).continuousAt.comp
      (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)))
  have hden_pos : 0 < Real.Gamma (1 + α * ((0 : ℝ) - 1)) := Real.Gamma_pos_of_pos (by linarith)
  have htend_lhs : Tendsto (fun ε : ℝ ↦ Real.Gamma (ε + 1) / Real.Gamma (1 + α * (ε - 1)))
      (𝓝[>] 0) (𝓝 (Real.Gamma ((0 : ℝ) + 1) / Real.Gamma (1 + α * ((0 : ℝ) - 1)))) :=
    (hcont_num.div hcont_den hden_pos.ne').tendsto.mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto (fun ε : ℝ ↦ ε * C) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using ht0.mul_const C
  have hle_zero := le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hbound)
  rw [zero_add, Real.Gamma_one] at hle_zero; linarith [div_pos zero_lt_one hden_pos]

/-! ### 4. Mittag-Leffler Laplace Transforms of the Mainardi–Wright Density -/

private lemma norm_exp_neg_mul_mw_le {α ξ θ : ℝ} (hξ : 0 ≤ ξ) (hθ : 0 ≤ θ) :
    ‖Real.exp (-ξ * θ) * mainardiWrightDensity α θ‖ ≤ mainardiWrightDensity α θ := by
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mainardiWrightDensity_nonneg α θ))]
  exact mul_le_of_le_one_left (mainardiWrightDensity_nonneg α θ)
    (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma norm_id_mul_exp_neg_mul_mw_le {α ξ θ : ℝ} (hξ : 0 ≤ ξ) (hθ : 0 ≤ θ) :
    ‖θ * Real.exp (-ξ * θ) * mainardiWrightDensity α θ‖ ≤ θ * mainardiWrightDensity α θ := by
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hθ (Real.exp_pos _).le)
    (mainardiWrightDensity_nonneg α θ)), mul_right_comm]
  exact mul_le_of_le_one_right (mul_nonneg hθ (mainardiWrightDensity_nonneg α θ))
    (Real.exp_le_one_iff.mpr (by nlinarith))

/-- Integrability of $\theta \mapsto \mathrm{e}^{-\xi \theta} \phi_\alpha(\theta)$ on $(0, \infty)$
for $\alpha \in (0, 1)$ and $\xi \ge 0$. -/
theorem integrableOn_exp_neg_mul_mainardiWrightDensity {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hξ : 0 ≤ ξ) : IntegrableOn (fun θ : ℝ ↦ Real.exp (-ξ * θ) * mainardiWrightDensity α θ)
      (Ioi 0) :=
  (integrableOn_mainardiWrightDensity hα0 hα1).mono'
    (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (measurable_mainardiWrightDensity hα0 hα1)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hθ ↦
      norm_exp_neg_mul_mw_le hξ (mem_Ioi.mp hθ).le)

/-- Integrability of $\theta \mapsto \theta \mathrm{e}^{-\xi \theta} \phi_\alpha(\theta)$ on
$(0, \infty)$ for $\alpha \in (0, 1)$ and $\xi \ge 0$. -/
theorem integrableOn_id_mul_exp_neg_mul_mainardiWrightDensity {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hξ : 0 ≤ ξ) : IntegrableOn (fun θ : ℝ ↦ θ * Real.exp (-ξ * θ) * mainardiWrightDensity α θ)
      (Ioi 0) :=
  (integrableOn_id_mul_mainardiWrightDensity hα0 hα1).mono'
    (((measurable_id.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
      (measurable_mainardiWrightDensity hα0 hα1)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hθ ↦
      norm_id_mul_exp_neg_mul_mw_le hξ (mem_Ioi.mp hθ).le)

/-- First-moment Mittag-Leffler Laplace transform
$\alpha \int_0^\infty \theta \mathrm{e}^{-\xi \theta} \phi_\alpha(\theta)\,\mathrm{d}\theta
= E_{\alpha, \alpha}(-\xi)$ for $\alpha \in (0, 1)$ and $\xi \ge 0$. -/
theorem alpha_mul_integral_id_mul_exp_neg_mul_mainardiWrightDensity {α ξ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hξ : 0 ≤ ξ) :
    α * ∫ θ in Ioi (0 : ℝ), θ * Real.exp (-ξ * θ) * mainardiWrightDensity α θ =
      Real.mittagLeffler α α (-ξ) := by
  rcases hξ.eq_or_lt with rfl | hξ_pos
  · simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, Real.mittagLeffler_zero]
    exact alpha_mul_integral_id_mul_mainardiWrightDensity hα0 hα1
  · rw [← integral_const_mul,
      Real.mittagLeffler_self_neg_eq_integral_stableSubDensity hα0 hα1 hξ_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
    have hθ_pos : 0 < θ := mem_Ioi.mp hθ
    rw [mainardiWrightDensity_of_pos α hθ_pos]; field_simp [hα0.ne', hθ_pos.ne']

/-- Mittag-Leffler Laplace transform $\int_0^\infty \mathrm{e}^{-\xi \theta} \phi_\alpha(\theta)\,
\mathrm{d}\theta = E_{\alpha, 1}(-\xi)$ for $\alpha \in (0, 1)$ and $\xi \ge 0$. -/
theorem integral_exp_neg_mul_mainardiWrightDensity {α ξ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hξ : 0 ≤ ξ) : ∫ θ in Ioi (0 : ℝ), Real.exp (-ξ * θ) * mainardiWrightDensity α θ =
      Real.mittagLeffler α 1 (-ξ) := by
  rcases hξ.eq_or_lt with rfl | hξ_pos
  · simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.mittagLeffler_zero,
      Real.Gamma_one, inv_one]; exact integral_mainardiWrightDensity_Ioi hα0 hα1
  · let F : ℝ → ℝ := fun u ↦ ∫ θ in Ioi (0 : ℝ), Real.exp (-u * θ) * mainardiWrightDensity α θ
    let G : ℝ → ℝ := fun u ↦ Real.mittagLeffler α 1 (-u)
    have hF_cont : ContinuousOn F (Icc 0 ξ) := continuousOn_of_dominated
      (fun u _ ↦ (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
        (measurable_mainardiWrightDensity hα0 hα1)).aestronglyMeasurable))
      (fun _ hu ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun _ hθ ↦
        norm_exp_neg_mul_mw_le hu.1 (mem_Ioi.mp hθ).le)
      (integrableOn_mainardiWrightDensity hα0 hα1)
      (ae_of_all _ fun _ ↦ ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
        continuous_const).continuousOn)
    have hG_cont : ContinuousOn G (Icc 0 ξ) :=
      ((Real.contDiff_mittagLeffler hα0 1).continuous.comp continuous_neg).continuousOn
    have hFG_deriv : ∀ u ∈ Ioo (0 : ℝ) ξ, HasDerivAt (F - G) 0 u := fun u hu ↦ by
      have hF_d : HasDerivAt F (-α⁻¹ * Real.mittagLeffler α α (-u)) u := by
        have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hu.1)
          (Eventually.of_forall fun _ ↦
            (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
              (measurable_mainardiWrightDensity hα0 hα1)).aestronglyMeasurable))
          (integrableOn_exp_neg_mul_mainardiWrightDensity hα0 hα1 hu.1.le)
          (F' := fun x θ ↦ -(θ * Real.exp (-x * θ) * mainardiWrightDensity α θ))
          (((measurable_id.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
            (measurable_mainardiWrightDensity hα0 hα1)).neg.aestronglyMeasurable)
          (bound := fun θ ↦ θ * mainardiWrightDensity α θ)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hθ _ hx ↦ by
            rw [norm_neg]; exact norm_id_mul_exp_neg_mul_mw_le (mem_Ioi.mp hx).le
              (mem_Ioi.mp hθ).le)
          (integrableOn_id_mul_mainardiWrightDensity hα0 hα1)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun θ _ x _ ↦
            ((((hasDerivAt_id x).neg.mul_const θ).exp).mul_const
              (mainardiWrightDensity α θ)).congr_deriv
              (by simp only [Pi.neg_apply, id_eq]; ring))).2
        exact hd.congr_deriv (by
          rw [integral_neg, ← alpha_mul_integral_id_mul_exp_neg_mul_mainardiWrightDensity
            hα0 hα1 hu.1.le, neg_mul, inv_mul_cancel_left₀ hα0.ne'])
      have hG_d : HasDerivAt G (-α⁻¹ * Real.mittagLeffler α α (-u)) u := by
        have h1 := Real.sub_one_mul_prabhakar_add hα0 1 1 (-u)
        simp only [sub_self, zero_mul, zero_add, mul_one, one_add_one_eq_two,
          Real.prabhakar_one_gamma, add_comm α 1] at h1
        have h2 := Real.mul_mittagLeffler_add_left hα0 0 (-u)
        simp only [add_zero, Real.Gamma_zero, inv_zero, sub_zero] at h2
        have hprab : Real.prabhakar α (1 + α) 2 (-u) = α⁻¹ * Real.mittagLeffler α α (-u) := by
          have hmul := h1.trans h2.symm
          have hcancel := mul_left_cancel₀ (neg_ne_zero.mpr hu.1.ne') (by linear_combination hmul :
            (-u) * (α * Real.prabhakar α (1 + α) 2 (-u)) = (-u) * Real.mittagLeffler α α (-u))
          rw [← hcancel, inv_mul_cancel_left₀ hα0.ne']
        exact ((Real.hasDerivAt_mittagLeffler hα0 1 (-u)).comp u (hasDerivAt_id u).neg).congr_deriv
          (by rw [add_comm α 1, hprab]; ring)
      simpa using hF_d.sub hG_d
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ_pos.le
      (hF_cont.sub hG_cont) hFG_deriv intervalIntegrable_const
    simp only [Pi.sub_apply, intervalIntegral.integral_const, smul_zero] at hftc
    have hF0 : F 0 = 1 := by
      dsimp only [F]; simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
      exact integral_mainardiWrightDensity_Ioi hα0 hα1
    have hG0 : G 0 = 1 := by
      dsimp only [G]; rw [neg_zero, Real.mittagLeffler_zero, Real.Gamma_one, inv_one]
    rw [hF0, hG0, sub_self, sub_zero] at hftc; exact sub_eq_zero.mp hftc.symm

/-! ### 5. Riemann–Liouville Fractional Integral of the Stable Subordinator Density -/

/-- Left-sided Riemann–Liouville integrability of order $1 - \alpha$ for $s \mapsto
\eta_{2\alpha}(u, s)$ anchored at $0$ when $\alpha < 1$. -/
theorem riemannLiouvilleIntegrable_stableSubDensity {α u t : ℝ} (hα1 : α < 1) :
    MeasureTheory.RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ stableSubDensity (2 * α) u s) t :=
  MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα1)
    (continuous_stableSubDensity (2 * α) u).continuousOn

private lemma continuousOn_rl_stableSubDensity {α : ℝ} (hα1 : α < 1) (u : ℝ) :
    ContinuousOn (MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (fun τ ↦ stableSubDensity (2 * α) u τ)) (Ioi 0) := fun t₀ ht₀ ↦
  ((MeasureTheory.continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα1)
    (by linarith [mem_Ioi.mp ht₀] : (0 : ℝ) ≤ t₀ + 1)
    (continuous_stableSubDensity (2 * α) u).continuousOn).continuousAt
    (Icc_mem_nhds (mem_Ioi.mp ht₀) (by linarith))).continuousWithinAt

private lemma integrableOn_and_laplace_rl_stableSubDensity {α u s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
        (fun τ ↦ stableSubDensity (2 * α) u τ) t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
          (fun τ ↦ stableSubDensity (2 * α) u τ) t) = s ^ (α - 1) * Real.exp (-(u * s ^ α)) := by
  let L : ℝ → ℝ := MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
    (fun τ ↦ stableSubDensity (2 * α) u τ)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ × ℝ → ℝ≥0∞ := S.indicator fun p ↦ ENNReal.ofReal (Real.exp (-(s * p.1)) *
    (((p.1 - p.2) ^ (1 - α - 1) / Real.Gamma (1 - α)) * stableSubDensity (2 * α) u p.2))
  have hK_meas : Measurable K :=
    (((Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
      ((((measurable_fst.sub measurable_snd).pow_const _).div_const _).mul
        ((measurable_stableSubDensity (2 * α) u).comp measurable_snd))).ennreal_ofReal).indicator hS
  have hlhs : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * t)) * L t)) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ τ in Ioi (0 : ℝ), K (t, τ) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hcongr : (∫⁻ τ in Ioi (0 : ℝ), K (t, τ)) = ∫⁻ τ in Ioi (0 : ℝ),
        (Ioo 0 t).indicator (fun τ ↦ ENNReal.ofReal (Real.exp (-(s * t))) *
          ENNReal.ofReal (((t - τ) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
            stableSubDensity (2 * α) u τ)) τ :=
      setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
        by_cases hτt : τ < t
        · simp [K, S, hτt, indicator_of_mem (show τ ∈ Ioo 0 t from ⟨mem_Ioi.mp hτ, hτt⟩),
            ENNReal.ofReal_mul (Real.exp_pos _).le]
        · simp [K, S, hτt, show τ ∉ Ioo 0 t from fun h ↦ hτt h.2]
    have hrl_int : IntegrableOn (fun τ : ℝ ↦ ((t - τ) ^ (1 - α - 1) / Real.Gamma (1 - α)) *
        stableSubDensity (2 * α) u τ) (Ioo 0 t) := by
      simpa only [MeasureTheory.riemannLiouvilleIntegrable_iff, smul_eq_mul] using
        (riemannLiouvilleIntegrable_stableSubDensity (u := u) (t := t) hα1)
    dsimp only [L]; rw [hcongr, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (Real.exp_pos _).le,
      MeasureTheory.riemannLiouvilleIntegral_def]; congr 1
    simpa only [smul_eq_mul] using ofReal_integral_eq_lintegral_ofReal hrl_int
      (ae_restrict_of_forall_mem measurableSet_Ioo fun τ hτ ↦
        mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) _) hΓ.le)
          (stableSubDensity_nonneg _ _ _))
  have hrhs : (∫⁻ τ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K (t, τ)) =
      ENNReal.ofReal (s ^ (α - 1) * Real.exp (-(u * s ^ α))) := by
    have hinner : (∫⁻ τ in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), K (t, τ)) = ∫⁻ τ in Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (α - 1) * (Real.exp (-(s * τ)) * stableSubDensity (2 * α) u τ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      have hc_nn : 0 ≤ Real.exp (-(s * τ)) * stableSubDensity (2 * α) u τ / Real.Gamma (1 - α) :=
        div_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _)) hΓ.le
      have hcongr : (∫⁻ t in Ioi (0 : ℝ), K (t, τ)) = ∫⁻ t in Ioi (0 : ℝ),
          (Ioi τ).indicator (fun t ↦ ENNReal.ofReal
            (Real.exp (-(s * τ)) * stableSubDensity (2 * α) u τ / Real.Gamma (1 - α)) *
              ENNReal.ofReal ((t - τ) ^ (-α) * Real.exp (-s * (t - τ)))) t :=
        setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          by_cases hτt : τ < t
          · rw [show K (t, τ) = _ from indicator_of_mem hτt _, indicator_of_mem hτt,
              ← ENNReal.ofReal_mul hc_nn]; dsimp only; congr 1
            rw [show 1 - α - 1 = -α by ring,
              show -(s * t) = -(s * τ) + (-s * (t - τ)) by ring, Real.exp_add]; ring
          · simp [K, S, hτt]
      have hshift_lint :
          (∫⁻ t in Ioi τ, ENNReal.ofReal ((t - τ) ^ (-α) * Real.exp (-s * (t - τ)))) =
            ENNReal.ofReal (s ^ (α - 1) * Real.Gamma (1 - α)) := by
        have hind : (∫⁻ t in Ioi τ, ENNReal.ofReal ((t - τ) ^ (-α) * Real.exp (-s * (t - τ)))) =
            ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (v ^ (-α) * Real.exp (-s * v)) := by
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
            ← lintegral_sub_right_eq_self (fun v ↦ (Ioi (0 : ℝ)).indicator
              (fun w ↦ ENNReal.ofReal (w ^ (-α) * Real.exp (-s * w))) v) τ]
          congr 1; ext t; by_cases hτt : τ < t <;> simp [hτt, sub_pos]
        have hint : IntegrableOn (fun v : ℝ ↦ v ^ (-α) * Real.exp (-s * v)) (Ioi 0) :=
          IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_neg_mul_Ioi (q := -α) hs (by linarith))
            (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi
        have hg := integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith : -1 < -α) hs
        simp only [Real.rpow_one, div_one, mul_one] at hg
        rw [hind, ← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦
            mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hv).le _) (Real.exp_pos _).le),
          hg, show -(-α + 1) = α - 1 by ring, show -α + 1 = 1 - α by ring]
      rw [hcongr, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (mem_Ioi.mp hτ).le),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift_lint, ← ENNReal.ofReal_mul hc_nn]
      congr 1; field_simp [hΓ.ne']
    have hint_τ := integrableOn_exp_neg_mul_stableSubDensity (α := 2 * α) (u := u) hs.le
    rw [hinner, ← ofReal_integral_eq_lintegral_ofReal (hint_τ.const_mul (s ^ (α - 1)))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ mul_nonneg (Real.rpow_nonneg hs.le _)
          (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _))),
      integral_const_mul, laplace_stableSubDensity (by linarith) (by linarith) hu hs.le,
      show 2 * α / 2 = α by ring]
  refine integrableOn_and_integral_of_lintegral
    (((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_rl_stableSubDensity hα1 u)).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (MeasureTheory.riemannLiouvilleIntegral_nonneg h1α
        fun _ _ ↦ stableSubDensity_nonneg _ _ _))
    (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le) ?_
  rw [hlhs, lintegral_lintegral_swap (f := fun t τ ↦ K (t, τ)) hK_meas.aemeasurable, hrhs]

private lemma integrableOn_and_laplace_mul_stableSubDensity {α u s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) (hs : 0 < s) : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) *
        (t / (α * u) * stableSubDensity (2 * α) u t)) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * (t / (α * u) * stableSubDensity (2 * α) u t)) =
        s ^ (α - 1) * Real.exp (-(u * s ^ α)) := by
  have hs2 : 0 < s / 2 := half_pos hs
  let F : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-(x * t)) * stableSubDensity (2 * α) u t
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -t * Real.exp (-(x * t)) * stableSubDensity (2 * α) u t
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 0)) :=
    (((measurable_id.neg.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
      ).mul (measurable_stableSubDensity (2 * α) u)).aestronglyMeasurable)
  obtain ⟨hF'_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (Ioi_mem_nhds (half_lt_self hs))
    (Eventually.of_forall fun _ ↦ (((Real.measurable_exp.comp
      (measurable_const.mul measurable_id).neg).mul
      (measurable_stableSubDensity (2 * α) u)).aestronglyMeasurable))
    (integrableOn_exp_neg_mul_stableSubDensity (α := 2 * α) (u := u) hs.le) hF'_meas
    (bound := fun t ↦ (s / 2)⁻¹ * stableSubDensity (2 * α) u t)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hlin : s / 2 * t ≤ Real.exp (s / 2 * t) := by linarith [Real.add_one_le_exp (s / 2 * t)]
      have hexp_le : t * Real.exp (-(x * t)) ≤ (s / 2)⁻¹ := by
        calc t * Real.exp (-(x * t))
            ≤ t * Real.exp (-(s / 2 * t)) := mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hx])) ht_pos.le
          _ = (s / 2)⁻¹ * ((s / 2 * t) * Real.exp (-(s / 2 * t))) := by field_simp [hs2.ne']
          _ ≤ (s / 2)⁻¹ * (Real.exp (s / 2 * t) * Real.exp (-(s / 2 * t))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le) (inv_nonneg.mpr hs2.le)
          _ = (s / 2)⁻¹ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      dsimp only [F']; rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg ht_pos.le,
        Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (stableSubDensity_nonneg _ _ _)]
      exact mul_le_mul_of_nonneg_right hexp_le (stableSubDensity_nonneg _ _ _))
    ((integrableOn_stableSubDensity (2 * α) u).const_mul (s / 2)⁻¹)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ x _ ↦
      ((((hasDerivAt_id x).mul_const t).neg.exp).mul_const
        (stableSubDensity (2 * α) u t)).congr_deriv
        (by dsimp only [F']; simp only [Pi.neg_apply, id_eq]; ring))
  have hev : (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), F x t) =ᶠ[𝓝 s] fun x ↦ Real.exp (-(u * x ^ α)) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    have hlap := laplace_stableSubDensity (α := 2 * α) (by linarith) (by linarith) hu
      (mem_Ioi.mp hx).le
    simpa [F, show 2 * α / 2 = α by ring] using hlap
  have hderiv_rhs : HasDerivAt (fun x : ℝ ↦ Real.exp (-(u * x ^ α)))
      (-(α * u * s ^ (α - 1) * Real.exp (-(u * s ^ α)))) s :=
    ((((Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')).const_mul u).neg).exp).congr_deriv
      (by simp only [Pi.neg_apply]; rw [show α - 1 = -1 + α by ring]; ring)
  have hint_eq : (∫ t in Ioi (0 : ℝ), F' s t) = -(α * u * s ^ (α - 1) * Real.exp (-(u * s ^ α))) :=
    (hderiv_int.congr_of_eventuallyEq hev.symm).unique hderiv_rhs
  refine ⟨IntegrableOn.congr_fun (hF'_int.const_mul (-(α * u)⁻¹))
    (fun t _ ↦ by dsimp only [F']; field_simp [hα0.ne', hu.ne']) measurableSet_Ioi, ?_⟩
  have hR_eq : (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) *
        (t / (α * u) * stableSubDensity (2 * α) u t)) =
      -(α * u)⁻¹ * ∫ t in Ioi (0 : ℝ), F' s t := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [F']; field_simp [hα0.ne', hu.ne']
  rw [hR_eq, hint_eq]; field_simp [hα0.ne', hu.ne']

/-- Riemann–Liouville fractional integral identity $(I_{0^+}^{1 - \alpha} \eta_{2\alpha}(u, \cdot))
(t) = \frac{t}{\alpha u}\,\eta_{2\alpha}(u, t)$ for $\alpha \in (0, 1)$, $u > 0$, and $t > 0$. -/
theorem riemannLiouvilleIntegral_stableSubDensity {α u t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hu : 0 < u) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ stableSubDensity (2 * α) u s) t =
      t / (α * u) * stableSubDensity (2 * α) u t := by
  have hR_cont : ContinuousOn (fun s : ℝ ↦ s / (α * u) * stableSubDensity (2 * α) u s) (Ioi 0) :=
    ((continuous_id.div_const (α * u)).mul (continuous_stableSubDensity (2 * α) u)).continuousOn
  exact eq_of_laplace_eq_of_continuousOn (continuousOn_rl_stableSubDensity hα1 u) hR_cont
    (integrableOn_and_laplace_rl_stableSubDensity hα0 hα1 hu zero_lt_one).1
    (integrableOn_and_laplace_mul_stableSubDensity hα0 hα1 hu zero_lt_one).1
    (fun s hs ↦ by
      have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
      rw [(integrableOn_and_laplace_rl_stableSubDensity hα0 hα1 hu hs_pos).2,
        (integrableOn_and_laplace_mul_stableSubDensity hα0 hα1 hu hs_pos).2]) ht

/-- Equivalent Mainardi–Wright form of `riemannLiouvilleIntegral_stableSubDensity` for
$\alpha \in (0, 1)$, $\theta > 0$, and $t > 0$. -/
theorem riemannLiouvilleIntegral_mainardiWrightDensity {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (ht : 0 < t) :
    (Real.Gamma (1 - α))⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (-α) * s ^ (α - 1) * α *
        ((s ^ (-α) * t ^ α * θ) * mainardiWrightDensity α (s ^ (-α) * t ^ α * θ)) *
        (t ^ α / s ^ α) = mainardiWrightDensity α θ := by
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  have hu : 0 < t ^ α * θ := mul_pos htα hθ
  have hrl := congrArg (t ^ α * ·) (riemannLiouvilleIntegral_stableSubDensity hα0 hα1 hu ht)
  rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
  have hlhs : t ^ α * (∫ s in Ioo 0 t, ((t - s) ^ (1 - α - 1) / Real.Gamma (1 - α)) •
        stableSubDensity (2 * α) (t ^ α * θ) s) =
      (Real.Gamma (1 - α))⁻¹ * ∫ s in Ioo 0 t, (t - s) ^ (-α) * s ^ (α - 1) * α *
        ((s ^ (-α) * t ^ α * θ) * mainardiWrightDensity α (s ^ (-α) * t ^ α * θ)) *
        (t ^ α / s ^ α) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [smul_eq_mul, show 1 - α - 1 = -α by ring,
      stableSubDensity_eq_mainardiWrightDensity hα0 hα1 hu hs.1,
      show s ^ (-α) * (t ^ α * θ) = s ^ (-α) * t ^ α * θ by ring]
    have hs1 : s ^ (-1 - α) = s ^ (α - 1) * s ^ (-α) * (s ^ α)⁻¹ := by
      rw [← Real.rpow_neg hs.1.le, ← Real.rpow_add hs.1, ← Real.rpow_add hs.1]; congr 1; ring
    rw [hs1, div_eq_mul_inv]; ring
  have hrhs : t ^ α * (t / (α * (t ^ α * θ)) * stableSubDensity (2 * α) (t ^ α * θ) t) =
      mainardiWrightDensity α θ := by
    have hsc := rpow_mul_stableSubDensity_eq_mainardiWrightDensity hα0 hα1 hθ ht
    have ht_pow : t * t ^ (α - 1) = t ^ α := by
      calc t * t ^ (α - 1) = t ^ (1 : ℝ) * t ^ (α - 1) := by rw [Real.rpow_one]
        _ = t ^ α := by rw [← Real.rpow_add ht]; congr 1; ring
    calc t ^ α * (t / (α * (t ^ α * θ)) * stableSubDensity (2 * α) (t ^ α * θ) t)
        = t / (α * (t ^ α * θ)) * (t ^ α * stableSubDensity (2 * α) (t ^ α * θ) t) := by ring
      _ = ((t * t ^ (α - 1)) / t ^ α) * ((α * θ) / (α * θ)) * mainardiWrightDensity α θ := by
          rw [hsc]; field_simp [hα0.ne', htα.ne', hθ.ne']
      _ = mainardiWrightDensity α θ := by
          rw [ht_pow, div_self htα.ne', div_self (mul_pos hα0 hθ).ne']; ring
  rwa [hlhs, hrhs] at hrl

end PaperLib.ProbabilityTheory

/-! ### 6. Nonlinear Running-Supremum Mittag-Leffler Bihari–Grönwall Bootstrap -/

namespace PaperLib.MeasureTheory

/-- Running-supremum nonlinear Mittag-Leffler Bihari–Grönwall inequality on $[0, T]$. -/
theorem nonlinear_fractional_gronwall_running_sup {β T c : ℝ} {u Φ : ℝ → ℝ} (hβ : 0 < β)
    (hT : 0 ≤ T) (hc : 0 ≤ c) (hu_cont : ContinuousOn u (Icc 0 T)) (hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_nn : ∀ z ≥ 0, 0 ≤ Φ z)
    (hstep : ∀ t ∈ Icc 0 T, u t ≤ c + ∫ s in Ioc 0 t, (t - s) ^ (β - 1) * Φ (u s) * u s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t ≤ c * Real.mittagLeffler β 1 (Φ (sSup (u '' Icc 0 t)) * Real.Gamma β * t ^ β) := by
  have hzero_case : u 0 ≤ c * Real.mittagLeffler β 1
      (Φ (sSup (u '' Icc 0 (0 : ℝ))) * Real.Gamma β * (0 : ℝ) ^ β) := by
    have h0 := hstep 0 ⟨le_rfl, hT⟩; rw [Ioc_self, setIntegral_empty, add_zero] at h0
    simpa [Real.zero_rpow hβ.ne', Real.mittagLeffler_zero] using h0
  rcases hT.eq_or_lt with rfl | hT_pos
  · obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact hzero_case
  · rcases ht.1.eq_or_lt with rfl | ht_pos
    · exact hzero_case
    · let U : ℝ → ℝ := fun r ↦ sSup (u '' Icc 0 r)
      let g : ℝ → ℝ := fun r ↦ Φ (U r)
      have hU_bdd : ∀ r ∈ Icc 0 T, BddAbove (u '' Icc 0 r) := fun r hr ↦
        (isCompact_Icc.image_of_continuousOn (hu_cont.mono (Icc_subset_Icc_right hr.2))).bddAbove
      have hU_le : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 r, u s ≤ U r := fun r hr s hs ↦
        le_csSup (hU_bdd r hr) (mem_image_of_mem u hs)
      have hU_nn : ∀ r ∈ Icc 0 T, 0 ≤ U r := fun r hr ↦
        (hu_nn 0 ⟨le_rfl, hT_pos.le⟩).trans (hU_le r hr 0 ⟨le_rfl, hr.1⟩)
      have hU_mono : MonotoneOn U (Icc 0 T) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦
        csSup_le_csSup (hU_bdd r₂ hr₂) (nonempty_Icc.mpr hr₁.1 |>.image u)
          (image_mono (Icc_subset_Icc_right hr₁₂))
      have hg_nn : ∀ r ∈ Icc 0 T, 0 ≤ g r := fun r hr ↦ hΦ_nn (U r) (hU_nn r hr)
      have hg_mono : MonotoneOn g (Icc 0 T) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦
        hΦ_mono (mem_Ici.mpr (hU_nn r₁ hr₁)) (mem_Ici.mpr (hU_nn r₂ hr₂)) (hU_mono hr₁ hr₂ hr₁₂)
      let Φ₀ : ℝ → ℝ := fun z ↦ if 0 ≤ z then Φ z else Φ 0
      have hΦ₀_mono : Monotone Φ₀ := fun x y hxy ↦ by
        dsimp only [Φ₀]; split_ifs with hx hy hy
        · exact hΦ_mono (mem_Ici.mpr hx) (mem_Ici.mpr hy) hxy
        · exact False.elim (hy (hx.trans hxy))
        · exact hΦ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
        · exact le_rfl
      have hlin_step : ∀ r ∈ Ioc 0 T,
          u r ≤ c * r ^ ((1 : ℝ) - 1) + g r * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s := by
        intro r hr; have hr_cc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2⟩
        have hdom_int : IntervalIntegrable (fun s : ℝ ↦ (r - s) ^ (β - 1) * u s) volume 0 r := by
          have hrpow_int : IntervalIntegrable (fun s : ℝ ↦ (r - s) ^ (β - 1)) volume 0 r := by
            simpa [sub_zero, sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0)
              (b := r) (by linarith : -1 < β - 1)).comp_sub_left r).symm
          exact (hrpow_int.continuousOn_mul
            (hu_cont.mono (by rw [uIcc_of_le hr.1.le]; exact Icc_subset_Icc_right hr.2))).congr
            fun _ _ ↦ mul_comm _ _
        have hdom_on : IntegrableOn (fun s : ℝ ↦ (r - s) ^ (β - 1) * u s) (Ioc 0 r) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mp hdom_int
        have hu_r : AEStronglyMeasurable u (volume.restrict (Ioc 0 r)) :=
          (hu_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hr.2))
            ).aestronglyMeasurable measurableSet_Ioc
        have hmeas_nl : AEStronglyMeasurable (fun s : ℝ ↦ (r - s) ^ (β - 1) * Φ (u s) * u s)
            (volume.restrict (Ioc 0 r)) :=
          (((by fun_prop : Measurable fun s : ℝ ↦ (r - s) ^ (β - 1)).aestronglyMeasurable.mul
            (hΦ₀_mono.measurable.comp_aemeasurable hu_r.aemeasurable).aestronglyMeasurable
            ).mul hu_r).congr (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              simp [Φ₀, hu_nn s ⟨hs.1.le, hs.2.trans hr.2⟩])
        have hpt_le : ∀ s ∈ Ioc 0 r,
            (r - s) ^ (β - 1) * Φ (u s) * u s ≤ g r * ((r - s) ^ (β - 1) * u s) := fun s hs ↦ by
          have hus : 0 ≤ u s := hu_nn s ⟨hs.1.le, hs.2.trans hr.2⟩
          have hΦ_le := hΦ_mono (mem_Ici.mpr hus) (mem_Ici.mpr (hU_nn r hr_cc))
            (hU_le r hr_cc s ⟨hs.1.le, hs.2⟩)
          calc (r - s) ^ (β - 1) * Φ (u s) * u s
              ≤ (r - s) ^ (β - 1) * g r * u s := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hΦ_le (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)) hus
            _ = g r * ((r - s) ^ (β - 1) * u s) := by ring
        have hnl_on : IntegrableOn (fun s : ℝ ↦ (r - s) ^ (β - 1) * Φ (u s) * u s) (Ioc 0 r) := by
          refine (hdom_on.const_mul (g r)).mono' hmeas_nl ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hus : 0 ≤ u s := hu_nn s ⟨hs.1.le, hs.2.trans hr.2⟩
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (hΦ_nn (u s) hus)) hus)]
          exact hpt_le s hs
        have hint_le : (∫ s in Ioc 0 r, (r - s) ^ (β - 1) * Φ (u s) * u s) ≤
            g r * ∫ s in (0 : ℝ)..r, (r - s) ^ (β - 1) * u s := by
          rw [intervalIntegral.integral_of_le hr.1.le, ← integral_const_mul]
          exact setIntegral_mono_on hnl_on (hdom_on.const_mul (g r)) measurableSet_Ioc hpt_le
        rw [sub_self, Real.rpow_zero, mul_one]
        exact (hstep r hr_cc).trans (add_le_add_right hint_le c)
      simpa only [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero, g, U] using
        fractional_gronwall_rpow_mittagLeffler hβ zero_lt_one hc
          (fun s hs ↦ hu_nn s ⟨hs.1.le, hs.2⟩) (hu_cont.intervalIntegrable_of_Icc hT_pos.le)
          hg_nn hg_mono hlin_step ⟨ht_pos, ht.2⟩ le_rfl

/-- Threshold bootstrap for the nonlinear Mittag-Leffler Bihari–Grönwall inequality on $[0, T]$. -/
theorem nonlinear_fractional_gronwall_threshold {β T c R : ℝ} {u Φ : ℝ → ℝ} (hβ : 0 < β)
    (hT : 0 ≤ T) (hc : 0 ≤ c) (hu_cont : ContinuousOn u (Icc 0 T)) (hu_nn : ∀ t ∈ Icc 0 T, 0 ≤ u t)
    (hΦ_mono : MonotoneOn Φ (Ici 0)) (hΦ_nn : ∀ z ≥ 0, 0 ≤ Φ z)
    (hstep : ∀ t ∈ Icc 0 T, u t ≤ c + ∫ s in Ioc 0 t, (t - s) ^ (β - 1) * Φ (u s) * u s)
    (hR_pos : 0 < R) (hR_lt : c * Real.mittagLeffler β 1 (Φ R * Real.Gamma β * T ^ β) < R)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    u t ≤ c * Real.mittagLeffler β 1 (Φ R * Real.Gamma β * t ^ β) ∧ u t < R := by
  have hGβ : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hΦR_nn : 0 ≤ Φ R := hΦ_nn R hR_pos.le
  have hbound_of_le : ∀ r ∈ Icc 0 T, (∀ s ∈ Icc 0 r, u s ≤ R) →
      u r ≤ c * Real.mittagLeffler β 1 (Φ R * Real.Gamma β * r ^ β) := fun r hr hle_R ↦ by
    have hsup_le : sSup (u '' Icc 0 r) ≤ R := by
      refine csSup_le (nonempty_Icc.mpr hr.1 |>.image u) ?_; rintro _ ⟨s, hs, rfl⟩; exact hle_R s hs
    have hsup_nn : 0 ≤ sSup (u '' Icc 0 r) :=
      (hu_nn 0 ⟨le_rfl, hT⟩).trans (le_csSup (isCompact_Icc.image_of_continuousOn
        (hu_cont.mono (Icc_subset_Icc_right hr.2))).bddAbove (mem_image_of_mem u ⟨le_rfl, hr.1⟩))
    have hml_le := mittagLeffler_mono_of_nonneg hβ zero_lt_one
      (mul_nonneg (mul_nonneg (hΦ_nn _ hsup_nn) hGβ.le) (Real.rpow_nonneg hr.1 β))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hΦ_mono (mem_Ici.mpr hsup_nn) (mem_Ici.mpr hR_pos.le) hsup_le) hGβ.le)
        (Real.rpow_nonneg hr.1 β))
    exact (nonlinear_fractional_gronwall_running_sup hβ hT hc hu_cont hu_nn hΦ_mono hΦ_nn hstep
      hr).trans (mul_le_mul_of_nonneg_left hml_le hc)
  have hall_lt : ∀ s ∈ Icc 0 T, u s < R := by
    by_contra hnot; push Not at hnot
    let S : Set ℝ := Icc 0 T ∩ u ⁻¹' Ici R
    have hS_ne : S.Nonempty := let ⟨s, hs, hRs⟩ := hnot; ⟨s, hs, hRs⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
    set t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S :=
      (hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem hS_ne hS_bdd
    have hu0_lt : u 0 < R := by
      have h0 := nonlinear_fractional_gronwall_running_sup hβ hT hc hu_cont hu_nn hΦ_mono hΦ_nn
        hstep ⟨le_rfl, hT⟩
      rw [Real.zero_rpow hβ.ne', mul_zero, Real.mittagLeffler_zero, Real.Gamma_one, inv_one,
        mul_one] at h0
      have hml_ge : 1 ≤ Real.mittagLeffler β 1 (Φ R * Real.Gamma β * T ^ β) := by
        simpa only [Real.mittagLeffler_zero, Real.Gamma_one, inv_one] using
          mittagLeffler_mono_of_nonneg hβ zero_lt_one le_rfl
            (mul_nonneg (mul_nonneg hΦR_nn hGβ.le) (Real.rpow_nonneg hT β))
      exact (h0.trans (le_mul_of_one_le_right hc hml_ge)).trans_lt hR_lt
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun heq ↦ by
      rw [← heq] at ht₀_mem; exact hu0_lt.not_ge ht₀_mem.2
    have hut₀_eq : u t₀ = R := by
      refine le_antisymm ?_ ht₀_mem.2; by_contra hgt; push Not at hgt
      have hev := (hu_cont t₀ ht₀_mem.1).eventually (Ioi_mem_nhds hgt)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
      set s₁ : ℝ := max (t₀ / 2) (t₀ - δ / 2)
      have hs₁_lt : s₁ < t₀ := max_lt (half_lt_self ht₀_pos) (by linarith)
      have hs₁_cc : s₁ ∈ Icc 0 T :=
        ⟨(half_pos ht₀_pos).le.trans (le_max_left _ _), hs₁_lt.le.trans ht₀_mem.1.2⟩
      have hs₁_dist : dist s₁ t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
        linarith [le_max_right (t₀ / 2) (t₀ - δ / 2)]
      exact hs₁_lt.not_ge (csInf_le hS_bdd ⟨hs₁_cc, (hδ hs₁_dist hs₁_cc).le⟩)
    have ht₀_le := hbound_of_le t₀ ht₀_mem.1 fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hslt
      · exact hut₀_eq.le
      · by_contra hge; push Not at hge
        exact hslt.not_ge (csInf_le hS_bdd ⟨⟨hs.1, hslt.le.trans ht₀_mem.1.2⟩, hge.le⟩)
    have hml_T := mittagLeffler_mono_of_nonneg hβ zero_lt_one
      (mul_nonneg (mul_nonneg hΦR_nn hGβ.le) (Real.rpow_nonneg ht₀_pos.le β))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₀_pos.le ht₀_mem.1.2 hβ.le)
        (mul_nonneg hΦR_nn hGβ.le))
    exact lt_irrefl R ((hut₀_eq.symm.trans_le (ht₀_le.trans (mul_le_mul_of_nonneg_left hml_T hc)))
      |>.trans_lt hR_lt)
  exact ⟨hbound_of_le t ht fun s hs ↦ (hall_lt s ⟨hs.1, hs.2.trans ht.2⟩).le, hall_lt t ht⟩

/-- Finite-time blowup sharpness without the Mittag-Leffler threshold condition at $\beta = 1$,
$c = 1$, and $\Phi(z) = \max(z, 0)$. -/
theorem nonlinear_fractional_gronwall_blowup_sharpness :
    (∀ r ∈ Ioo (0 : ℝ) 1,
      let u : ℝ → ℝ := fun t ↦ (1 - min t r)⁻¹
      ContinuousOn u (Icc 0 r) ∧ (∀ t ∈ Icc 0 r, 0 ≤ u t) ∧
      (∀ t ∈ Icc 0 r, u t = 1 + ∫ s in Ioc 0 t, (t - s) ^ ((1 : ℝ) - 1) * max (u s) 0 * u s) ∧
      u r = (1 - r)⁻¹) ∧ Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] (1 : ℝ)) atTop := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · dsimp only
    have hu_cont : ContinuousOn (fun t : ℝ ↦ (1 - min t r)⁻¹) (Icc 0 r) :=
      ((continuous_const.sub (continuous_id.min continuous_const)).continuousOn).inv₀ fun t _ ↦ by
        simp only [Pi.sub_apply, id_eq]; linarith [min_le_right t r, hr.2]
    have hu_nn : ∀ t ∈ Icc 0 r, 0 ≤ (1 - min t r)⁻¹ := fun t _ ↦
      inv_nonneg.mpr (by linarith [min_le_right t r, hr.2])
    refine ⟨hu_cont, hu_nn, fun t ht ↦ ?_, by rw [min_self]⟩
    have hcongr : (∫ s in Ioc 0 t,
          (t - s) ^ ((1 : ℝ) - 1) * max ((1 - min s r)⁻¹) 0 * (1 - min s r)⁻¹) =
        ∫ s in Ioc 0 t, ((1 - s) ^ 2)⁻¹ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [sub_self, Real.rpow_zero, one_mul, min_eq_left (hs.2.trans ht.2),
        max_eq_left (inv_nonneg.mpr (by linarith [hs.2, ht.2, hr.2])), sq, mul_inv]
    have hF_cont : ContinuousOn (fun s : ℝ ↦ (1 - s)⁻¹) (Icc 0 t) :=
      (continuous_const.sub continuous_id).continuousOn.inv₀ fun s hs ↦ by
        simp only [Pi.sub_apply, id_eq]; linarith [hs.2, ht.2, hr.2]
    have hF_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun x : ℝ ↦ (1 - x)⁻¹) (((1 - s) ^ 2)⁻¹) s := by
      intro s hs; have h1s : 1 - s ≠ 0 := by linarith [hs.2, ht.2, hr.2]
      exact (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).inv h1s).congr_deriv
        (by simp [div_eq_mul_inv])
    have hf_int : IntervalIntegrable (fun s : ℝ ↦ ((1 - s) ^ 2)⁻¹) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le ht.1]
      exact ((continuous_const.sub continuous_id).pow 2).continuousOn.inv₀ fun s hs ↦ by
        simp only [Pi.pow_apply, Pi.sub_apply, id_eq]
        exact pow_ne_zero 2 (by linarith [hs.2, ht.2, hr.2])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hF_cont hF_deriv hf_int
    rw [intervalIntegral.integral_of_le ht.1, sub_zero, inv_one] at hftc
    rw [hcongr, hftc, min_eq_left ht.2]; ring
  · rw [tendsto_atTop]; intro M; set δ : ℝ := (max M 1)⁻¹
    have hδ : 0 < δ := inv_pos.mpr (lt_max_of_lt_right zero_lt_one)
    filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - δ < 1)] with r hr
    calc M ≤ max M 1 := le_max_left M 1
      _ = δ⁻¹ := (inv_inv (max M 1)).symm
      _ ≤ (1 - r)⁻¹ := inv_anti₀ (sub_pos.mpr hr.2) (by linarith [hr.1])

end PaperLib.MeasureTheory
