module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.ComplexMGF
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Bochner.CharFun.Inversion

/-!
# Laplace-Type Tail Inversion via Exponential Tilting and Voigt Saddlepoint Integrals

This module develops complex moment-generating-function tail inversion formulas on $\mathbb{R}$ via
exponential tilting and Bochner-Fourier characteristic-function inversion, together with the
Laplace-tilted uniform-logarithm identity for threshold exceedances $V - \log U \ge 0$ and the
exact Gaussian-Cauchy (Voigt) integral evaluation and saddlepoint upper bounds.

## Main results

- `PaperLib.ProbabilityTheory.integrable_exp_mul_neg_log_uniform`,
  `PaperLib.ProbabilityTheory.complexMGF_neg_log_uniform`: exponential integrability and explicit
  complex moment-generating function $(1 - (t + i\tau))^{-1}$ of $-\log U$ under the standard
  uniform law on $(0, 1]$ for $t < 1$.
- `PaperLib.ProbabilityTheory.charFun_tilted_eq_complexMGF`: characteristic function of the
  exponentially tilted probability measure $\mu_t$ expressed as
  $M_\mu(t + i\tau) / \int e^{tx}\, d\mu(x)$.
- `PaperLib.ProbabilityTheory.measureReal_Ici_zero_eq_re_integral_complexMGF`,
  `PaperLib.ProbabilityTheory.prob_sub_log_uniform_nonneg_eq`: Fourier-Laplace inversion formulas
  for $\mu([0, \infty))$ and for the smoothed exceedance probability
  $(P \otimes \mathrm{Unif}(0,1))(V - \log U \ge 0)$ along $\mathrm{Re}(z) = t \in (0, 1)$.
- `PaperLib.ProbabilityTheory.integral_exp_neg_half_mul_odd_cauchy_eq_zero`,
  `PaperLib.ProbabilityTheory.voigtIntegral_eq_gaussianQ`,
  `PaperLib.ProbabilityTheory.voigtTerm_lt_inv_sqrt`,
  `PaperLib.ProbabilityTheory.voigtTerm_le_inv_sqrt`,
  `PaperLib.ProbabilityTheory.voigtIntegral_lt_inv_sqrt`,
  `PaperLib.ProbabilityTheory.voigtIntegral_le_inv_sqrt`: oddness cancellation, exact evaluation of
  the Gaussian-Cauchy (Voigt) integral as $2\pi e^{c^2\beta/2} Q(c\sqrt{\beta})$, and Mills-ratio
  upper bounds by $\sqrt{2\pi} / (c\sqrt{\beta})$.
- `PaperLib.ProbabilityTheory.re_integral_gaussian_cauchy_saddlepoint_le`: saddlepoint upper bound
  for perturbed Gaussian-Cauchy inversion integrals on vertical lines
  $\mathrm{Re}(z) = t_0 \in (0, 1)$.

## References

- H. E. Daniels, *Saddlepoint Approximations in Statistics*,
  The Annals of Mathematical Statistics (1954), DOI `10.1214/aoms/1177728652`.
- Nikolai G. Ushakov, *Selected Topics in Characteristic Functions*,
  De Gruyter (1999), DOI `10.1515/9783110935981`.
- Olav Kallenberg, *Foundations of Modern Probability*,
  Springer (2021), DOI `10.1007/978-3-030-61871-1`.
- Amir Dembo and Ofer Zeitouni, *Large Deviations Techniques and Applications*,
  Springer (1998), DOI `10.1007/978-1-4612-5320-4`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Exponential moments and complex MGF of `-Real.log` under `uniformMeasure 0 1` -/

/-- For every `t < 1`, the exponential function `u ↦ exp (t * (-Real.log u))` is integrable with
respect to the standard uniform measure on `(0, 1]`. -/
theorem integrable_exp_mul_neg_log_uniform {t : ℝ} (ht1 : t < 1) :
    Integrable (fun u : ℝ ↦ Real.exp (t * (-Real.log u)))
      (TauCeti.Probability.uniformMeasure 0 1) := by
  refine TauCeti.Probability.integrable_uniformMeasure ?_
  have h_rpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (-t)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h_rpow
  refine h_rpow.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [Real.rpow_def_of_pos hu.1, show Real.log u * -t = t * (-Real.log u) by ring]

/-- Explicit complex moment-generating function of `u ↦ -Real.log u` under the standard uniform
measure on `(0, 1]` on the vertical strip `t < 1`:
`complexMGF (fun u ↦ -Real.log u) (uniformMeasure 0 1) (t + τ * I) = (1 - (t + τ * I))⁻¹`. -/
theorem complexMGF_neg_log_uniform {t : ℝ} (ht1 : t < 1) (τ : ℝ) :
    complexMGF (fun u : ℝ ↦ -Real.log u) (TauCeti.Probability.uniformMeasure 0 1)
        ((t : ℂ) + (τ : ℂ) * Complex.I) =
      (1 - ((t : ℂ) + (τ : ℂ) * Complex.I))⁻¹ := by
  set z : ℂ := (t : ℂ) + (τ : ℂ) * Complex.I
  have hz_re : -1 < (-z).re := by
    simp only [z, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero]
    linarith
  have h1z_ne : -z + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re, Complex.zero_re] at hre
    have : z.re = t := by
      simp [z]
    linarith
  rw [complexMGF, TauCeti.Probability.integral_uniformMeasure zero_le_one]
  simp only [sub_zero, inv_one, one_smul]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hcongr : Set.EqOn (fun u : ℝ ↦ Complex.exp (z * ((-Real.log u : ℝ) : ℂ)))
      (fun u : ℝ ↦ (u : ℂ) ^ (-z)) (Set.Ioc 0 1) := by
    intro u hu
    dsimp only
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.1.ne'),
      ← Complex.ofReal_log hu.1.le]
    push_cast
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl hz_re)]
  simp only [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_zero,
    Complex.zero_cpow h1z_ne, sub_zero]
  rw [show -z + 1 = 1 - z by ring, one_div]

/-! ### Exponential tilting and Laplace-Fourier tail inversion -/

/-- Characteristic function of the exponentially tilted probability measure `μ.tilted (t * ·)`
expressed in terms of the complex moment-generating function of `μ`. -/
theorem charFun_tilted_eq_complexMGF {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℝ}
    (hExp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ) (τ : ℝ) :
    charFun (μ.tilted (fun x ↦ t * x)) τ =
      complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) /
        ((∫ x : ℝ, Real.exp (t * x) ∂μ : ℝ) : ℂ) := by
  set Z : ℝ := ∫ x : ℝ, Real.exp (t * x) ∂μ
  have hZ_pos : 0 < Z := integral_exp_pos hExp
  have : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_pos.ne'
  rw [charFun_apply_real, integral_tilted, complexMGF]
  have hfun : (fun x : ℝ ↦ (Real.exp (t * x) / Z) •
      Complex.exp ((τ : ℂ) * (x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ (Z : ℂ)⁻¹ * Complex.exp (((t : ℂ) + (τ : ℂ) * Complex.I) * (x : ℂ)) := by
    ext x
    rw [Complex.real_smul]
    push_cast
    calc
      Complex.exp ((t : ℂ) * (x : ℂ)) / (Z : ℂ) * Complex.exp ((τ : ℂ) * (x : ℂ) * Complex.I)
          = (Z : ℂ)⁻¹ *
              (Complex.exp ((t : ℂ) * (x : ℂ)) * Complex.exp ((τ : ℂ) * (x : ℂ) * Complex.I)) := by
            ring
      _ = (Z : ℂ)⁻¹ * Complex.exp (((t : ℂ) + (τ : ℂ) * Complex.I) * (x : ℂ)) := by
            rw [← Complex.exp_add]
            congr 2
            ring
  rw [hfun, integral_const_mul, inv_mul_eq_div]
  rfl

/-- Laplace-Fourier tail inversion for a probability measure `μ` on `ℝ`: for any `t > 0` at which
`exp (t * ·)` is `μ`-integrable and `τ ↦ complexMGF id μ (t + τ * I)` is integrable on `ℝ`,
`μ.real (Set.Ici 0)` equals `(2π)⁻¹` times the real part of the vertical-line integral of
`complexMGF id μ (t + τ * I) / (t + τ * I)`. -/
theorem measureReal_Ici_zero_eq_re_integral_complexMGF {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (hExp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ)
    (hInt : Integrable (fun τ : ℝ ↦ complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I))) :
    μ.real (Set.Ici 0) =
      (2 * Real.pi)⁻¹ *
        (∫ τ : ℝ, complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) /
          ((t : ℂ) + (τ : ℂ) * Complex.I)).re := by
  set Z : ℝ := ∫ x : ℝ, Real.exp (t * x) ∂μ
  have hZ_pos : 0 < Z := integral_exp_pos hExp
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hZc_ne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ_ne
  set μt : Measure ℝ := μ.tilted (fun x ↦ t * x)
  have : IsProbabilityMeasure μt := isProbabilityMeasure_tilted hExp
  have hcf_eq : charFun μt = fun τ : ℝ ↦
      complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) / (Z : ℂ) := by
    ext τ
    exact charFun_tilted_eq_complexMGF hExp τ
  have hcf_int : Integrable (charFun μt) := by
    rw [hcf_eq]
    exact hInt.div_const (Z : ℂ)
  have hμ_eq : μ.real (Set.Ici 0) =
      ∫ x in Set.Ici (0 : ℝ), (Z * Real.exp (-t * x)) ∂μt := by
    rw [setIntegral_tilted' (fun x ↦ t * x) (fun x ↦ Z * Real.exp (-t * x)) measurableSet_Ici]
    have h1 : (fun x : ℝ ↦ (Real.exp (t * x) / Z) • (Z * Real.exp (-t * x))) =
        fun _ : ℝ ↦ (1 : ℝ) := by
      ext x
      rw [smul_eq_mul]
      have hexp : Real.exp (t * x) * Real.exp (-t * x) = 1 := by
        rw [← Real.exp_add, show t * x + -t * x = 0 by ring, Real.exp_zero]
      calc
        Real.exp (t * x) / Z * (Z * Real.exp (-t * x)) =
            (Real.exp (t * x) * Real.exp (-t * x)) * (Z / Z) := by ring
        _ = 1 * 1 := by rw [hexp, div_self hZ_ne]
        _ = 1 := one_mul 1
    rw [h1, setIntegral_const, smul_eq_mul, mul_one]
  have hdens : μt = volume.withDensity fun x ↦ ENNReal.ofReal (μt.charFunDensity x) :=
    Measure.eq_withDensity_charFunDensity hcf_int
  have hμ_vol : μ.real (Set.Ici 0) =
      ∫ x in Set.Ici (0 : ℝ), μt.charFunDensity x * (Z * Real.exp (-t * x)) := by
    rw [hμ_eq]
    conv_lhs => rw [hdens]
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
      (μt.continuous_charFunDensity.measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)
      (fun x ↦ Z * Real.exp (-t * x)) measurableSet_Ici]
    refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
    rw [ENNReal.toReal_ofReal (μt.charFunDensity_nonneg x), smul_eq_mul]
  let F : ℝ → ℝ → ℂ := fun x τ ↦
    Complex.exp (-((t : ℂ) + (τ : ℂ) * Complex.I) * (x : ℂ)) *
      complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I)
  have hpoint : ∀ x : ℝ,
      μt.charFunDensity x * (Z * Real.exp (-t * x)) =
        (2 * Real.pi)⁻¹ * (∫ τ : ℝ, F x τ).re := by
    intro x
    rw [μt.charFunDensity_def, hcf_eq]
    have hre_mul :
        (∫ τ : ℝ, Complex.exp (-((τ : ℂ) * (x : ℂ) * Complex.I)) *
            (complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) / (Z : ℂ))).re *
          (Z * Real.exp (-t * x)) =
        (∫ τ : ℝ, F x τ).re := by
      have hsc :
          ((Z * Real.exp (-t * x) : ℝ) : ℂ) *
              ∫ τ : ℝ, Complex.exp (-((τ : ℂ) * (x : ℂ) * Complex.I)) *
                (complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) / (Z : ℂ)) =
            ∫ τ : ℝ, F x τ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
        dsimp only [F]
        push_cast
        have hzz : (Z : ℂ) * (complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) / (Z : ℂ)) =
            complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) :=
          mul_div_cancel₀ _ hZc_ne
        calc
          (Z : ℂ) * Complex.exp (-↑t * ↑x) *
              (Complex.exp (-((τ : ℂ) * (x : ℂ) * Complex.I)) *
                (complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) / (Z : ℂ)))
              = Complex.exp (-↑t * ↑x) *
                  Complex.exp (-((τ : ℂ) * (x : ℂ) * Complex.I)) *
                  ((Z : ℂ) * (complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) / (Z : ℂ))) := by
                ring
          _ = Complex.exp (-((t : ℂ) + (τ : ℂ) * Complex.I) * (x : ℂ)) *
                complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) := by
              rw [hzz, ← Complex.exp_add]
              congr 2
              ring
      calc
        (∫ τ : ℝ, Complex.exp (-((τ : ℂ) * (x : ℂ) * Complex.I)) *
              (complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) / (Z : ℂ))).re *
            (Z * Real.exp (-t * x))
            = (((Z * Real.exp (-t * x) : ℝ) : ℂ) *
                ∫ τ : ℝ, Complex.exp (-((τ : ℂ) * (x : ℂ) * Complex.I)) *
                  (complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) / (Z : ℂ))).re := by
              rw [Complex.re_ofReal_mul, mul_comm]
        _ = (∫ τ : ℝ, F x τ).re := by rw [hsc]
    linear_combination (2 * Real.pi)⁻¹ * hre_mul
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Ici 0)).prod volume) := by
    have h1 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ Complex.exp (-((t : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 : ℂ)))
        ((volume.restrict (Set.Ici 0)).prod volume) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Complex.exp (-((t : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 : ℂ))).aestronglyMeasurable
    have h2 : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ complexMGF id μ ((t : ℂ) + (p.2 : ℂ) * Complex.I))
        ((volume.restrict (Set.Ici 0)).prod volume) :=
      hInt.aestronglyMeasurable.comp_snd
    exact h1.mul h2
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ici 0)).prod volume) := by
    have hx_int : Integrable (fun x : ℝ ↦ Real.exp (-t * x)) (volume.restrict (Set.Ici 0)) := by
      rw [← IntegrableOn, integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0
    have hbound : Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-t * p.1) * ‖complexMGF id μ ((t : ℂ) + (p.2 : ℂ) * Complex.I)‖)
        ((volume.restrict (Set.Ici 0)).prod volume) :=
      hx_int.mul_prod hInt.norm
    refine hbound.mono' hF_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-((t : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 : ℂ)).re = -t * p.1 := by
      simp [Complex.mul_re, Complex.add_re, Complex.neg_re]
    rw [hre]
  have hre_int : ∫ x in Set.Ici (0 : ℝ), (∫ τ : ℝ, F x τ).re =
      (∫ x in Set.Ici (0 : ℝ), ∫ τ : ℝ, F x τ).re :=
    integral_re hF_int.integral_prod_left
  have hswap : ∫ x in Set.Ici (0 : ℝ), ∫ τ : ℝ, F x τ =
      ∫ τ : ℝ, ∫ x in Set.Ici (0 : ℝ), F x τ :=
    integral_integral_swap hF_int
  have hinner : ∀ τ : ℝ, (∫ x in Set.Ici (0 : ℝ), F x τ) =
      complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) /
        ((t : ℂ) + (τ : ℂ) * Complex.I) := by
    intro τ
    dsimp only [F]
    rw [integral_mul_const, integral_Ici_eq_integral_Ioi]
    have hre_neg : (-((t : ℂ) + (τ : ℂ) * Complex.I)).re < 0 := by
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero]
      linarith
    rw [integral_exp_mul_complex_Ioi hre_neg 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, div_neg, neg_neg,
      one_div, inv_mul_eq_div]
  calc
    μ.real (Set.Ici 0)
        = ∫ x in Set.Ici (0 : ℝ), (2 * Real.pi)⁻¹ * (∫ τ : ℝ, F x τ).re := by
          rw [hμ_vol]
          refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ hpoint x
    _ = (2 * Real.pi)⁻¹ * ∫ x in Set.Ici (0 : ℝ), (∫ τ : ℝ, F x τ).re :=
          integral_const_mul _ _
    _ = (2 * Real.pi)⁻¹ * (∫ x in Set.Ici (0 : ℝ), ∫ τ : ℝ, F x τ).re := by
          rw [hre_int]
    _ = (2 * Real.pi)⁻¹ * (∫ τ : ℝ, ∫ x in Set.Ici (0 : ℝ), F x τ).re := by
          rw [hswap]
    _ = (2 * Real.pi)⁻¹ *
          (∫ τ : ℝ, complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) /
            ((t : ℂ) + (τ : ℂ) * Complex.I)).re := by
          congr 2
          exact integral_congr_ae (Filter.Eventually.of_forall hinner)

/-- Laplace-Fourier inversion formula for the smoothed exceedance event `0 ≤ V ω - Real.log u`
under the product of a probability measure `P` with the standard uniform law on `(0, 1]`, evaluated
along any vertical line `Re(z) = t ∈ (0, 1)`. -/
theorem prob_sub_log_uniform_nonneg_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : Measurable V) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hExp : Integrable (fun ω ↦ Real.exp (t * V ω)) P)
    (hInt : Integrable (fun τ : ℝ ↦
      complexMGF V P ((t : ℂ) + (τ : ℂ) * Complex.I) *
        (1 - ((t : ℂ) + (τ : ℂ) * Complex.I))⁻¹)) :
    (P.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {p : Ω × ℝ | 0 ≤ V p.1 - Real.log p.2} =
      (2 * Real.pi)⁻¹ *
        (∫ τ : ℝ, complexMGF V P ((t : ℂ) + (τ : ℂ) * Complex.I) /
          (((t : ℂ) + (τ : ℂ) * Complex.I) *
            (1 - ((t : ℂ) + (τ : ℂ) * Complex.I)))).re := by
  set U : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  set S : Ω × ℝ → ℝ := fun p ↦ V p.1 - Real.log p.2
  have hS : Measurable S :=
    (hV.comp measurable_fst).sub (Real.measurable_log.comp measurable_snd)
  set μ : Measure ℝ := (P.prod U).map S
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hprob_eq : (P.prod U).real {p : Ω × ℝ | 0 ≤ V p.1 - Real.log p.2} =
      μ.real (Set.Ici 0) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hS measurableSet_Ici]
    rfl
  have hExp_U : Integrable (fun u : ℝ ↦ Real.exp (t * (-Real.log u))) U :=
    integrable_exp_mul_neg_log_uniform ht.2
  have hExp_μ : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := by
    rw [integrable_map_measure (by fun_prop) hS.aemeasurable]
    have hprod : ((fun x : ℝ ↦ Real.exp (t * x)) ∘ S) =
        fun p : Ω × ℝ ↦ Real.exp (t * V p.1) * Real.exp (t * (-Real.log p.2)) := by
      ext p
      dsimp only [Function.comp_def, S]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hprod]
    exact hExp.mul_prod hExp_U
  have hmgf_eq : ∀ τ : ℝ,
      complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I) =
        complexMGF V P ((t : ℂ) + (τ : ℂ) * Complex.I) *
          (1 - ((t : ℂ) + (τ : ℂ) * Complex.I))⁻¹ := by
    intro τ
    set z : ℂ := (t : ℂ) + (τ : ℂ) * Complex.I
    rw [complexMGF_id_map hS.aemeasurable, complexMGF]
    have hprod : (fun p : Ω × ℝ ↦ Complex.exp (z * (S p : ℂ))) =
        fun p : Ω × ℝ ↦
          Complex.exp (z * (V p.1 : ℂ)) * Complex.exp (z * ((-Real.log p.2 : ℝ) : ℂ)) := by
      ext p
      dsimp only [S]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hprod, integral_prod_mul (fun ω ↦ Complex.exp (z * (V ω : ℂ)))
        (fun u ↦ Complex.exp (z * ((-Real.log u : ℝ) : ℂ))),
      ← complexMGF, ← complexMGF, complexMGF_neg_log_uniform ht.2 τ]
  have hInt_μ : Integrable (fun τ : ℝ ↦ complexMGF id μ ((t : ℂ) + (τ : ℂ) * Complex.I)) :=
    hInt.congr (Filter.Eventually.of_forall fun τ ↦ (hmgf_eq τ).symm)
  rw [hprob_eq, measureReal_Ici_zero_eq_re_integral_complexMGF ht.1 hExp_μ hInt_μ]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [hmgf_eq τ, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_assoc]

/-! ### Odd Cauchy-Gaussian cancellation, Voigt integrals, and saddlepoint bounds -/

/-- By odd symmetry in `ρ`, the Gaussian-weighted odd Cauchy integral vanishes identically for all
real parameters `β` and `c`. -/
theorem integral_exp_neg_half_mul_odd_cauchy_eq_zero (β c : ℝ) :
    (∫ ρ : ℝ, Real.exp (-β * ρ ^ 2 / 2) * (ρ / (c ^ 2 + ρ ^ 2))) = 0 := by
  let f : ℝ → ℝ := fun ρ ↦ Real.exp (-β * ρ ^ 2 / 2) * (ρ / (c ^ 2 + ρ ^ 2))
  have hodd : ∀ ρ : ℝ, f (-ρ) = -f ρ := by
    intro ρ
    dsimp only [f]
    rw [neg_sq, neg_div, mul_neg]
  have hcomp := Measure.integral_comp_mul_left f (-1)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hcomp
  have heq : (∫ ρ : ℝ, f (-ρ)) = -∫ ρ : ℝ, f ρ := by
    simp_rw [hodd, integral_neg]
  linarith

private lemma integrable_voigtIntegrand {b a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    Integrable (fun y : ℝ ↦ Real.exp (-b * (a ^ 2 + y ^ 2) / 2) * (a / (a ^ 2 + y ^ 2))) := by
  have hdom : Integrable (fun y : ℝ ↦ a⁻¹ * Real.exp (-(b / 2) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hb)).const_mul a⁻¹
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  have hden : a ^ 2 ≤ a ^ 2 + y ^ 2 := le_add_of_nonneg_right (sq_nonneg y)
  have hexp_le : Real.exp (-b * (a ^ 2 + y ^ 2) / 2) ≤ Real.exp (-(b / 2) * y ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg a]
  have hfrac_le : a / (a ^ 2 + y ^ 2) ≤ a⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    calc
      a = a⁻¹ * a ^ 2 := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
      _ ≤ a⁻¹ * (a ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_left hden (inv_nonneg.mpr ha.le)
  have hpos : 0 ≤ Real.exp (-b * (a ^ 2 + y ^ 2) / 2) * (a / (a ^ 2 + y ^ 2)) := by positivity
  rw [Real.norm_of_nonneg hpos]
  calc
    Real.exp (-b * (a ^ 2 + y ^ 2) / 2) * (a / (a ^ 2 + y ^ 2))
        ≤ Real.exp (-(b / 2) * y ^ 2) * a⁻¹ :=
          mul_le_mul hexp_le hfrac_le (by positivity) (Real.exp_pos _).le
    _ = a⁻¹ * Real.exp (-(b / 2) * y ^ 2) := mul_comm _ _

private lemma hasDerivAt_voigtParam {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y : ℝ, Real.exp (-t * (a ^ 2 + y ^ 2) / 2) * (a / (a ^ 2 + y ^ 2)))
      (-(a / 2) * Real.exp (-b * a ^ 2 / 2) * Real.sqrt (2 * Real.pi / b)) b := by
  let F : ℝ → ℝ → ℝ := fun t y ↦
    Real.exp (-t * (a ^ 2 + y ^ 2) / 2) * (a / (a ^ 2 + y ^ 2))
  let F' : ℝ → ℝ → ℝ := fun t y ↦ -(a / 2) * Real.exp (-t * (a ^ 2 + y ^ 2) / 2)
  let bound : ℝ → ℝ := fun y ↦ (a / 2) * Real.exp (-(b / 4) * y ^ 2)
  have hF'_int : ∫ y : ℝ, F' b y =
      -(a / 2) * Real.exp (-b * a ^ 2 / 2) * Real.sqrt (2 * Real.pi / b) := by
    have hrewrite : (fun y : ℝ ↦ F' b y) = fun y : ℝ ↦
        (-(a / 2) * Real.exp (-b * a ^ 2 / 2)) * Real.exp (-(b / 2) * y ^ 2) := by
      ext y
      dsimp only [F']
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hrewrite, integral_const_mul, integral_gaussian,
      show Real.pi / (b / 2) = 2 * Real.pi / b by ring]
  rw [← hF'_int]
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) volume := fun t ↦ by
    dsimp only [F]
    exact (Continuous.mul (by fun_prop)
      (continuous_const.div (by fun_prop) fun y ↦ by positivity)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' b) volume := by
    dsimp only [F']
    exact (by fun_prop : Continuous fun y : ℝ ↦
      -(a / 2) * Real.exp (-b * (a ^ 2 + y ^ 2) / 2)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Metric.ball b (b / 2)) (Metric.ball_mem_nhds b (half_pos hb))
    (Filter.Eventually.of_forall hF_meas)
    (integrable_voigtIntegrand hb ha)
    hF'_meas
    (Filter.Eventually.of_forall fun y t ht ↦ ?_)
    ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 4)).const_mul (a / 2))
    (Filter.Eventually.of_forall fun y t _ ↦ ?_)).2
  · dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (half_pos ha),
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (half_pos ha).le
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have ht_lb : b / 2 < t := by linarith
    nlinarith [sq_nonneg a, sq_nonneg y, ht_lb]
  · have hlin : HasDerivAt (fun s : ℝ ↦ -s * (a ^ 2 + y ^ 2) / 2)
        (-(a ^ 2 + y ^ 2) / 2) t := by
      have heq : (fun s : ℝ ↦ -s * (a ^ 2 + y ^ 2) / 2) =
          fun s : ℝ ↦ id s * (-(a ^ 2 + y ^ 2) / 2) := by
        ext s; simp only [id_eq]; ring
      rw [heq]
      simpa only [one_mul] using (hasDerivAt_id t).mul_const (-(a ^ 2 + y ^ 2) / 2)
    refine (hlin.exp.mul_const (a / (a ^ 2 + y ^ 2))).congr_deriv ?_
    have hden : a ^ 2 + y ^ 2 ≠ 0 := by positivity
    dsimp only [F']
    field_simp

private lemma hasDerivAt_gaussianQ_scaled {a b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * gaussianQ (a * Real.sqrt t))
      (-(a / 2) * Real.exp (-b * a ^ 2 / 2) * Real.sqrt (2 * Real.pi / b)) b := by
  have hsqrt := (Real.hasDerivAt_sqrt hb.ne').const_mul a
  have hcomp := (hasDerivAt_gaussianQ (a * Real.sqrt b)).comp b hsqrt
  refine (hcomp.const_mul (2 * Real.pi)).congr_deriv ?_
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_sq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
  have hb_sq : (a * Real.sqrt b) ^ 2 = b * a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hb.le, mul_comm]
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, hb_sq,
    show -(b * a ^ 2 / 2) = -b * a ^ 2 / 2 by ring, Real.sqrt_div h2pi_pos.le]
  calc
    2 * Real.pi * (-((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * a ^ 2 / 2)) *
        (a * (1 / (2 * Real.sqrt b))))
        = -(a / 2) * Real.exp (-b * a ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
              (Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt b) := by
          rw [Real.mul_self_sqrt h2pi_pos.le]
          ring
    _ = -(a / 2) * Real.exp (-b * a ^ 2 / 2) * (Real.sqrt (2 * Real.pi) / Real.sqrt b) := by
          rw [mul_assoc (Real.sqrt (2 * Real.pi)) (Real.sqrt (2 * Real.pi)) _,
            mul_inv_cancel₀ h2pi_sq, mul_one]

private lemma voigtIntegral_one_eq_gaussianQ {a : ℝ} (ha : 0 < a) :
    (∫ y : ℝ, Real.exp (-y ^ 2 / 2) * (a / (a ^ 2 + y ^ 2))) =
      2 * Real.pi * Real.exp (a ^ 2 / 2) * gaussianQ a := by
  let K : ℝ → ℝ := fun t ↦
    ∫ y : ℝ, Real.exp (-t * (a ^ 2 + y ^ 2) / 2) * (a / (a ^ 2 + y ^ 2))
  let R : ℝ → ℝ := fun t ↦ 2 * Real.pi * gaussianQ (a * Real.sqrt t)
  have hdiff_zero : Set.EqOn (deriv (fun t : ℝ ↦ K t - R t)) 0 (Set.Ioi 0) := by
    intro b hb
    have hKb : HasDerivAt K
        (-(a / 2) * Real.exp (-b * a ^ 2 / 2) * Real.sqrt (2 * Real.pi / b)) b :=
      hasDerivAt_voigtParam ha hb
    have hRb : HasDerivAt R
        (-(a / 2) * Real.exp (-b * a ^ 2 / 2) * Real.sqrt (2 * Real.pi / b)) b :=
      hasDerivAt_gaussianQ_scaled hb
    simpa [sub_self] using (hKb.fun_sub hRb).deriv
  have hdiff_diff : DifferentiableOn ℝ (fun t : ℝ ↦ K t - R t) (Set.Ioi 0) :=
    fun b hb ↦ ((hasDerivAt_voigtParam ha hb).fun_sub
      (hasDerivAt_gaussianQ_scaled hb)).differentiableAt.differentiableWithinAt
  have hconst : ∀ b ∈ Set.Ioi (0 : ℝ), K b - R b = K 1 - R 1 :=
    fun b hb ↦ isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      hdiff_diff hdiff_zero hb (by simp : (1 : ℝ) ∈ Set.Ioi 0)
  have hR_tend : Tendsto R atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ a * Real.sqrt t) atTop atTop :=
      Tendsto.const_mul_atTop ha (tendsto_rpow_atTop (by positivity) |>.congr
        fun x ↦ (Real.sqrt_eq_rpow x).symm)
    change Tendsto (fun t : ℝ ↦ 2 * Real.pi * gaussianQ (a * Real.sqrt t)) atTop (𝓝 0)
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_gaussianQ_atTop.comp harg).const_mul (2 * Real.pi)
  have hK_tend : Tendsto K atTop (𝓝 0) := by
    have hmaj : Tendsto (fun t : ℝ ↦
        a⁻¹ * Real.exp (-t * a ^ 2 / 2) * Real.sqrt (2 * Real.pi)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t * a ^ 2 / 2)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hlin : (fun t : ℝ ↦ -t * a ^ 2 / 2) = fun t : ℝ ↦ -(a ^ 2 / 2) * t := by
          ext t; ring
        rw [hlin]
        exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (by positivity))
      simpa only [mul_zero, zero_mul] using (hexp.const_mul a⁻¹).mul_const (Real.sqrt (2 * Real.pi))
    refine squeeze_zero' (Filter.Eventually.of_forall fun t ↦ ?_) ?_ hmaj
    · exact integral_nonneg fun y ↦ by positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hdom : Integrable (fun y : ℝ ↦ a⁻¹ * Real.exp (-t * a ^ 2 / 2) *
          Real.exp (-(1 / 2) * y ^ 2)) :=
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          (a⁻¹ * Real.exp (-t * a ^ 2 / 2))
      calc
        K t ≤ ∫ y : ℝ, a⁻¹ * Real.exp (-t * a ^ 2 / 2) * Real.exp (-(1 / 2) * y ^ 2) := by
          refine integral_mono (integrable_voigtIntegrand (by linarith) ha) hdom fun y ↦ ?_
          have hfrac : a / (a ^ 2 + y ^ 2) ≤ a⁻¹ := by
            rw [div_le_iff₀ (by positivity)]
            calc
              a = a⁻¹ * a ^ 2 := by rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
              _ ≤ a⁻¹ * (a ^ 2 + y ^ 2) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg y))
                  (inv_nonneg.mpr ha.le)
          have hexp_le : Real.exp (-t * (a ^ 2 + y ^ 2) / 2) ≤
              Real.exp (-t * a ^ 2 / 2) * Real.exp (-(1 / 2) * y ^ 2) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            nlinarith [sq_nonneg y]
          calc
            Real.exp (-t * (a ^ 2 + y ^ 2) / 2) * (a / (a ^ 2 + y ^ 2))
                ≤ (Real.exp (-t * a ^ 2 / 2) * Real.exp (-(1 / 2) * y ^ 2)) * a⁻¹ :=
                  mul_le_mul hexp_le hfrac (by positivity) (by positivity)
            _ = a⁻¹ * Real.exp (-t * a ^ 2 / 2) * Real.exp (-(1 / 2) * y ^ 2) := by ring
        _ = a⁻¹ * Real.exp (-t * a ^ 2 / 2) * Real.sqrt (2 * Real.pi) := by
          rw [integral_const_mul, integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  have hKR_tend : Tendsto (fun t : ℝ ↦ K t - R t) atTop (𝓝 0) := by
    simpa only [sub_zero] using hK_tend.sub hR_tend
  have hKR_ev : (fun t : ℝ ↦ K t - R t) =ᶠ[atTop] fun _ ↦ K 1 - R 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact hconst t ht
  have h1 : K 1 - R 1 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hKR_ev.symm) hKR_tend
  have hK1_eq : K 1 = R 1 := sub_eq_zero.mp h1
  have hK1_fac : K 1 = Real.exp (-a ^ 2 / 2) *
      ∫ y : ℝ, Real.exp (-y ^ 2 / 2) * (a / (a ^ 2 + y ^ 2)) := by
    dsimp only [K]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hK1_fac] at hK1_eq
  have hR1_eq : R 1 = 2 * Real.pi * gaussianQ a := by
    simp [R]
  rw [hR1_eq] at hK1_eq
  have hexp_inv : Real.exp (a ^ 2 / 2) * Real.exp (-a ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show a ^ 2 / 2 + -a ^ 2 / 2 = 0 by ring, Real.exp_zero]
  calc
    ∫ y : ℝ, Real.exp (-y ^ 2 / 2) * (a / (a ^ 2 + y ^ 2))
        = Real.exp (a ^ 2 / 2) *
            (Real.exp (-a ^ 2 / 2) * ∫ y : ℝ, Real.exp (-y ^ 2 / 2) * (a / (a ^ 2 + y ^ 2))) := by
          rw [← mul_assoc, hexp_inv, one_mul]
    _ = Real.exp (a ^ 2 / 2) * (2 * Real.pi * gaussianQ a) := by rw [hK1_eq]
    _ = 2 * Real.pi * Real.exp (a ^ 2 / 2) * gaussianQ a := by ring

/-- Exact evaluation of the Gaussian-Cauchy (Voigt) integral in terms of the standard Gaussian tail
function `ProbabilityTheory.gaussianQ`:
`∫ ρ, exp (-β * ρ^2 / 2) * (c / (c^2 + ρ^2)) = 2 * π * exp (c^2 * β / 2) * gaussianQ (c * √β)`. -/
theorem voigtIntegral_eq_gaussianQ {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    (∫ ρ : ℝ, Real.exp (-β * ρ ^ 2 / 2) * (c / (c ^ 2 + ρ ^ 2))) =
      2 * Real.pi * Real.exp (c ^ 2 * β / 2) * gaussianQ (c * Real.sqrt β) := by
  let a : ℝ := c * Real.sqrt β
  have ha : 0 < a := mul_pos hc (Real.sqrt_pos.mpr hβ)
  let g : ℝ → ℝ := fun y ↦ Real.exp (-y ^ 2 / 2) * (a / (a ^ 2 + y ^ 2))
  have hcomp := Measure.integral_comp_mul_left g (Real.sqrt β)
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hs_ne : (Real.sqrt β)⁻¹ ≠ 0 := (inv_pos.mpr hs_pos).ne'
  rw [abs_of_pos (inv_pos.mpr hs_pos), smul_eq_mul] at hcomp
  have hleft : (fun ρ : ℝ ↦ g (Real.sqrt β * ρ)) =
      fun ρ : ℝ ↦ (Real.sqrt β)⁻¹ * (Real.exp (-β * ρ ^ 2 / 2) * (c / (c ^ 2 + ρ ^ 2))) := by
    ext ρ
    dsimp only [g, a]
    rw [mul_pow, Real.sq_sqrt hβ.le, mul_pow, Real.sq_sqrt hβ.le]
    have hden : c ^ 2 + ρ ^ 2 ≠ 0 := by positivity
    have hmul : (c * Real.sqrt β) / (c ^ 2 * β + β * ρ ^ 2) =
        (Real.sqrt β)⁻¹ * (c / (c ^ 2 + ρ ^ 2)) := by
      calc
        (c * Real.sqrt β) / (c ^ 2 * β + β * ρ ^ 2)
            = (c * Real.sqrt β) / ((c ^ 2 + ρ ^ 2) * (Real.sqrt β * Real.sqrt β)) := by
              rw [Real.mul_self_sqrt hβ.le]; ring
        _ = (Real.sqrt β)⁻¹ * (c / (c ^ 2 + ρ ^ 2)) := by
              field_simp [hs_pos.ne', hden]
    rw [show -(β * ρ ^ 2) / 2 = -β * ρ ^ 2 / 2 by ring, hmul]
    ring
  rw [hleft, integral_const_mul] at hcomp
  have hcancel : (∫ ρ : ℝ, Real.exp (-β * ρ ^ 2 / 2) * (c / (c ^ 2 + ρ ^ 2))) = ∫ y : ℝ, g y :=
    mul_left_cancel₀ hs_ne hcomp
  rw [hcancel]
  have hmain := voigtIntegral_one_eq_gaussianQ ha
  change (∫ y : ℝ, g y) = 2 * Real.pi * Real.exp (a ^ 2 / 2) * gaussianQ a at hmain
  rw [hmain]
  dsimp only [a]
  rw [mul_pow, Real.sq_sqrt hβ.le]

/-- Strict Mills-ratio upper bound for the scaled Voigt Gaussian-tail expression:
`2 * π * exp (c^2 * β / 2) * gaussianQ (c * √β) < √(2 * π) / (c * √β)`. -/
theorem voigtTerm_lt_inv_sqrt {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    2 * Real.pi * Real.exp (c ^ 2 * β / 2) * gaussianQ (c * Real.sqrt β) <
      Real.sqrt (2 * Real.pi) / (c * Real.sqrt β) := by
  have hx_pos : 0 < c * Real.sqrt β := mul_pos hc (Real.sqrt_pos.mpr hβ)
  have hm := mul_gaussianQ_lt_gaussianPDFReal (c * Real.sqrt β)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_pow, Real.sq_sqrt hβ.le] at hm
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have : 0 < Real.exp (c ^ 2 * β / 2) := Real.exp_pos _
  have hinv_exp : Real.exp (c ^ 2 * β / 2) * Real.exp (-(c ^ 2 * β / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsqrt_inv : 2 * Real.pi * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 * Real.pi) := by
    conv_lhs => enter [1]; rw [← Real.mul_self_sqrt h2pi_pos.le]
    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr h2pi_pos).ne', mul_one]
  refine (lt_div_iff₀ hx_pos).mpr ?_
  calc
    2 * Real.pi * Real.exp (c ^ 2 * β / 2) * gaussianQ (c * Real.sqrt β) * (c * Real.sqrt β)
        = (2 * Real.pi * Real.exp (c ^ 2 * β / 2)) *
            ((c * Real.sqrt β) * gaussianQ (c * Real.sqrt β)) := by ring
    _ < (2 * Real.pi * Real.exp (c ^ 2 * β / 2)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(c ^ 2 * β / 2))) :=
          mul_lt_mul_of_pos_left hm (by positivity)
    _ = (2 * Real.pi * (Real.sqrt (2 * Real.pi))⁻¹) *
          (Real.exp (c ^ 2 * β / 2) * Real.exp (-(c ^ 2 * β / 2))) := by ring
    _ = Real.sqrt (2 * Real.pi) := by rw [hsqrt_inv, hinv_exp, mul_one]

/-- Non-strict Mills-ratio upper bound for the scaled Voigt Gaussian-tail expression:
`2 * π * exp (c^2 * β / 2) * gaussianQ (c * √β) ≤ √(2 * π) / (c * √β)`. -/
theorem voigtTerm_le_inv_sqrt {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    2 * Real.pi * Real.exp (c ^ 2 * β / 2) * gaussianQ (c * Real.sqrt β) ≤
      Real.sqrt (2 * Real.pi) / (c * Real.sqrt β) :=
  (voigtTerm_lt_inv_sqrt hβ hc).le

/-- Strict upper bound for the Voigt integral via its exact `gaussianQ` evaluation and Gordon's
Mills-ratio inequality. -/
theorem voigtIntegral_lt_inv_sqrt {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    (∫ ρ : ℝ, Real.exp (-β * ρ ^ 2 / 2) * (c / (c ^ 2 + ρ ^ 2))) <
      Real.sqrt (2 * Real.pi) / (c * Real.sqrt β) := by
  rw [voigtIntegral_eq_gaussianQ hβ hc]
  exact voigtTerm_lt_inv_sqrt hβ hc

/-- Upper bound for the Voigt integral via its exact `gaussianQ` evaluation and Gordon's
Mills-ratio inequality:
`∫ ρ, exp (-β * ρ^2 / 2) * (c / (c^2 + ρ^2)) ≤ √(2 * π) / (c * √β)`. -/
theorem voigtIntegral_le_inv_sqrt {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    (∫ ρ : ℝ, Real.exp (-β * ρ ^ 2 / 2) * (c / (c ^ 2 + ρ ^ 2))) ≤
      Real.sqrt (2 * Real.pi) / (c * Real.sqrt β) :=
  (voigtIntegral_lt_inv_sqrt hβ hc).le

/-! ### Saddlepoint bound for perturbed Gaussian-Cauchy inversion integrals -/

private lemma integrable_voigt_real {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) :
    Integrable (fun τ : ℝ ↦ Real.exp (-β * τ ^ 2 / 2) * (c / (c ^ 2 + τ ^ 2))) := by
  have h := integrable_voigtIntegrand hβ hc
  have heq : (fun τ : ℝ ↦ Real.exp (-β * τ ^ 2 / 2) * (c / (c ^ 2 + τ ^ 2))) =
      fun τ : ℝ ↦ Real.exp (β * c ^ 2 / 2) *
        (Real.exp (-β * (c ^ 2 + τ ^ 2) / 2) * (c / (c ^ 2 + τ ^ 2))) := by
    ext τ
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq]
  exact h.const_mul _

/-- Saddlepoint upper bound for a perturbed Gaussian-Cauchy Laplace inversion integral along the
vertical line `Re(z) = t₀ ∈ (0, 1)`. -/
theorem re_integral_gaussian_cauchy_saddlepoint_le {t₀ β g₁ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hβ : 0 < β) (hg₁ : 0 ≤ g₁) {R : ℝ → ℂ}
    (hR : Integrable (fun τ : ℝ ↦
      Complex.exp (-(β / 2 : ℂ) * (τ : ℂ) ^ 2) *
        (((t₀ : ℂ) + (τ : ℂ) * Complex.I) *
          (1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)))⁻¹ * R τ)) :
    (2 * Real.pi)⁻¹ *
        (∫ τ : ℝ, (g₁ : ℂ) * Complex.exp (-(β / 2 : ℂ) * (τ : ℂ) ^ 2) *
          (((t₀ : ℂ) + (τ : ℂ) * Complex.I) *
            (1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)))⁻¹ * (1 + R τ)).re ≤
      g₁ * (t₀ * (1 - t₀) * Real.sqrt β)⁻¹ / Real.sqrt (2 * Real.pi) +
        g₁ * ((2 * Real.pi)⁻¹ *
          (∫ τ : ℝ, Complex.exp (-(β / 2 : ℂ) * (τ : ℂ) ^ 2) *
            (((t₀ : ℂ) + (τ : ℂ) * Complex.I) *
              (1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)))⁻¹ * R τ).re) := by
  let K : ℝ → ℂ := fun τ ↦
    Complex.exp (-(β / 2 : ℂ) * (τ : ℂ) ^ 2) *
      (((t₀ : ℂ) + (τ : ℂ) * Complex.I) * (1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)))⁻¹
  have ht₀_pos : 0 < t₀ := ht₀.1
  have h1t₀_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
  have hK_re : ∀ τ : ℝ, (K τ).re =
      Real.exp (-β * τ ^ 2 / 2) * (t₀ / (t₀ ^ 2 + τ ^ 2)) +
        Real.exp (-β * τ ^ 2 / 2) * ((1 - t₀) / ((1 - t₀) ^ 2 + τ ^ 2)) := by
    intro τ
    dsimp only [K]
    set z : ℂ := (t₀ : ℂ) + (τ : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp [z] at hre
      linarith
    have h1z_ne : 1 - z ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp [z] at hre
      linarith
    have hpf : (z * (1 - z))⁻¹ = z⁻¹ + (1 - z)⁻¹ := by
      field_simp [hz_ne, h1z_ne]
      ring
    have hexp_real : Complex.exp (-(β / 2 : ℂ) * (τ : ℂ) ^ 2) =
        (Real.exp (-β * τ ^ 2 / 2) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    rw [hexp_real, hpf, mul_add, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    congr 1
    · congr 1
      rw [Complex.inv_re, Complex.normSq_apply]
      simp [z, pow_two]
    · congr 1
      rw [Complex.inv_re, Complex.normSq_apply]
      simp [z, pow_two]
  have hK_meas : AEStronglyMeasurable K volume := by
    dsimp only [K]
    have hden_ne : ∀ τ : ℝ,
        ((t₀ : ℂ) + (τ : ℂ) * Complex.I) * (1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)) ≠ 0 := by
      intro τ h
      rcases mul_eq_zero.mp h with h1 | h2
      · have hre := congrArg Complex.re h1
        simp at hre
        linarith
      · have hre := congrArg Complex.re h2
        simp at hre
        linarith
    exact (Continuous.mul (by fun_prop)
      (Continuous.inv₀ (by fun_prop) hden_ne)).aestronglyMeasurable
  have hK_int : Integrable K := by
    have hbound : Integrable (fun τ : ℝ ↦ (t₀ * (1 - t₀))⁻¹ * Real.exp (-(β / 2) * τ ^ 2)) :=
      (integrable_exp_neg_mul_sq (half_pos hβ)).const_mul _
    refine hbound.mono' hK_meas (Filter.Eventually.of_forall fun τ ↦ ?_)
    dsimp only [K]
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_exp]
    have hre_exp : (-(β / 2 : ℂ) * (τ : ℂ) ^ 2).re = -(β / 2) * τ ^ 2 := by
      have : -(β / 2 : ℂ) * (τ : ℂ) ^ 2 = ((-(β / 2) * τ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    have h1 : t₀ ≤ ‖(t₀ : ℂ) + (τ : ℂ) * Complex.I‖ := by
      have hre : ((t₀ : ℂ) + (τ : ℂ) * Complex.I).re = t₀ := by simp
      calc
        t₀ = |((t₀ : ℂ) + (τ : ℂ) * Complex.I).re| := by rw [hre, abs_of_pos ht₀_pos]
        _ ≤ ‖(t₀ : ℂ) + (τ : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    have h2 : 1 - t₀ ≤ ‖1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)‖ := by
      have hre : (1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)).re = 1 - t₀ := by simp
      calc
        1 - t₀ = |(1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)).re| := by rw [hre, abs_of_pos h1t₀_pos]
        _ ≤ ‖1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)‖ := Complex.abs_re_le_norm _
    have hprod_le : t₀ * (1 - t₀) ≤
        ‖(t₀ : ℂ) + (τ : ℂ) * Complex.I‖ * ‖1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)‖ :=
      mul_le_mul h1 h2 h1t₀_pos.le (norm_nonneg _)
    have hinv_le : (‖(t₀ : ℂ) + (τ : ℂ) * Complex.I‖ *
        ‖1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)‖)⁻¹ ≤ (t₀ * (1 - t₀))⁻¹ :=
      inv_anti₀ (mul_pos ht₀_pos h1t₀_pos) hprod_le
    rw [hre_exp]
    calc
      Real.exp (-(β / 2) * τ ^ 2) * (‖(t₀ : ℂ) + (τ : ℂ) * Complex.I‖ *
          ‖1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)‖)⁻¹
          ≤ Real.exp (-(β / 2) * τ ^ 2) * (t₀ * (1 - t₀))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
      _ = (t₀ * (1 - t₀))⁻¹ * Real.exp (-(β / 2) * τ ^ 2) := mul_comm _ _
  have hsplit : (∫ τ : ℝ, (g₁ : ℂ) * Complex.exp (-(β / 2 : ℂ) * (τ : ℂ) ^ 2) *
        (((t₀ : ℂ) + (τ : ℂ) * Complex.I) *
          (1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)))⁻¹ * (1 + R τ)).re =
      g₁ * ((∫ τ : ℝ, K τ).re + (∫ τ : ℝ, K τ * R τ).re) := by
    have hfun : (fun τ : ℝ ↦ (g₁ : ℂ) * Complex.exp (-(β / 2 : ℂ) * (τ : ℂ) ^ 2) *
          (((t₀ : ℂ) + (τ : ℂ) * Complex.I) *
            (1 - ((t₀ : ℂ) + (τ : ℂ) * Complex.I)))⁻¹ * (1 + R τ)) =
        fun τ : ℝ ↦ (g₁ : ℂ) * (K τ + K τ * R τ) := by
      ext τ
      dsimp only [K]
      ring
    rw [hfun, integral_const_mul, integral_add hK_int hR, Complex.re_ofReal_mul, Complex.add_re]
  have hmain_int : (∫ τ : ℝ, K τ).re =
      (∫ τ : ℝ, Real.exp (-β * τ ^ 2 / 2) * (t₀ / (t₀ ^ 2 + τ ^ 2))) +
        (∫ τ : ℝ, Real.exp (-β * τ ^ 2 / 2) * ((1 - t₀) / ((1 - t₀) ^ 2 + τ ^ 2))) := by
    have hre_c := integral_re hK_int
    simp only [RCLike.re_to_complex] at hre_c
    rw [← hre_c]
    simp_rw [hK_re]
    exact integral_add (integrable_voigt_real hβ ht₀_pos) (integrable_voigt_real hβ h1t₀_pos)
  have hvoigt_sum :
      (2 * Real.pi)⁻¹ * (∫ τ : ℝ, K τ).re ≤
        (t₀ * (1 - t₀) * Real.sqrt β)⁻¹ / Real.sqrt (2 * Real.pi) := by
    have hv1 := voigtIntegral_le_inv_sqrt hβ ht₀_pos
    have hv2 := voigtIntegral_le_inv_sqrt hβ h1t₀_pos
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hs2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr h2pi_pos
    have hsum_eq : Real.sqrt (2 * Real.pi) / (t₀ * Real.sqrt β) +
          Real.sqrt (2 * Real.pi) / ((1 - t₀) * Real.sqrt β) =
        Real.sqrt (2 * Real.pi) * (t₀ * (1 - t₀) * Real.sqrt β)⁻¹ := by
      field_simp [ht₀_pos.ne', h1t₀_pos.ne', hsβ_pos.ne']
      ring
    have hpi_eq : (2 * Real.pi)⁻¹ *
          (Real.sqrt (2 * Real.pi) * (t₀ * (1 - t₀) * Real.sqrt β)⁻¹) =
        (t₀ * (1 - t₀) * Real.sqrt β)⁻¹ / Real.sqrt (2 * Real.pi) := by
      have h2pi_sq : 2 * Real.pi = Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) :=
        (Real.mul_self_sqrt h2pi_pos.le).symm
      rw [div_eq_mul_inv, mul_comm ((t₀ * (1 - t₀) * Real.sqrt β)⁻¹)]
      conv_lhs => enter [1, 1]; rw [h2pi_sq]
      field_simp [hs2pi_pos.ne']
    calc
      (2 * Real.pi)⁻¹ * (∫ τ : ℝ, K τ).re
          ≤ (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi) / (t₀ * Real.sqrt β) +
              Real.sqrt (2 * Real.pi) / ((1 - t₀) * Real.sqrt β)) := by
            rw [hmain_int]
            exact mul_le_mul_of_nonneg_left (add_le_add hv1 hv2) (by positivity)
      _ = (2 * Real.pi)⁻¹ *
            (Real.sqrt (2 * Real.pi) * (t₀ * (1 - t₀) * Real.sqrt β)⁻¹) := by
          rw [hsum_eq]
      _ = (t₀ * (1 - t₀) * Real.sqrt β)⁻¹ / Real.sqrt (2 * Real.pi) := hpi_eq
  rw [hsplit]
  calc
    (2 * Real.pi)⁻¹ * (g₁ * ((∫ τ : ℝ, K τ).re + (∫ τ : ℝ, K τ * R τ).re))
        = g₁ * ((2 * Real.pi)⁻¹ * (∫ τ : ℝ, K τ).re) +
            g₁ * ((2 * Real.pi)⁻¹ * (∫ τ : ℝ, K τ * R τ).re) := by ring
    _ ≤ g₁ * ((t₀ * (1 - t₀) * Real.sqrt β)⁻¹ / Real.sqrt (2 * Real.pi)) +
          g₁ * ((2 * Real.pi)⁻¹ * (∫ τ : ℝ, K τ * R τ).re) := by gcongr
    _ = g₁ * (t₀ * (1 - t₀) * Real.sqrt β)⁻¹ / Real.sqrt (2 * Real.pi) +
          g₁ * ((2 * Real.pi)⁻¹ * (∫ τ : ℝ, K τ * R τ).re) := by ring

end PaperLib.ProbabilityTheory

end
