module

public import PaperLib.Analysis.Bochner.LevyInversion
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Gil-Pelaez Fourier Inversion and Kolmogorov-Distance Transfer Inequality

For two atomless Borel probability measures `μ` and `ν` on `ℝ` whose characteristic-function
difference satisfies the one-sided logarithmic integrability condition
`IntegrableOn (fun t ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)`, Paul Lévy's interval
inversion formula combines with the Riemann–Lebesgue lemma as the lower endpoint tends to `-∞` to
yield an exact Gil-Pelaez identity for `cdf μ x - cdf ν x` and a uniform Kolmogorov-distance
transfer bound.

This module develops:

1. **Two-sided integrability and norm symmetry**: using Hermitian symmetry
   `charFun μ (-t) = starRingEnd ℂ (charFun μ t)`, lifting one-sided integrability of
   `t ↦ ‖charFun μ t - charFun ν t‖ / t` on `(0, ∞)` to global Bochner integrability of
   `t ↦ (charFun μ t - charFun ν t) / (I * t)` on `ℝ` with exact norm integral
   `2 * ∫ t in Set.Ioi 0, ‖charFun μ t - charFun ν t‖ / t`.
2. **Exact interval-difference Fourier inversion**: for atomless finite Borel measures `μ, ν` on
   `ℝ` and `a < x`, passing from the truncated Lévy inversion difference to the global Bochner
   integral `((2 * π)⁻¹ * ∫ t, levyFreqMultiplier a x t * (charFun μ t - charFun ν t)).re`.
3. **Gil-Pelaez CDF-difference identity**: sending `a → -∞` via
   `Real.tendsto_integral_exp_smul_cocompact` to recover `cdf μ x - cdf ν x` as
   `-((2 * π)⁻¹ * ∫ t, exp (-(t * x * I)) * ((charFun μ t - charFun ν t) / (I * t))).re`.
4. **Kolmogorov-distance Fourier transfer inequalities**: pointwise and uniform supremum bounds
   bounded by `π⁻¹ * ∫ t in Set.Ioi 0, ‖charFun μ t - charFun ν t‖ / t`, together with the
   frequency-cutoff split inequality at any `R > 0`.
5. **Atomlessness under convolution**: `NullSingletonClass` is preserved under left and right
   additive convolution of s-finite measures on measurable groups.
6. **Nontrivial and sharpness witnesses**: exponential laws `expMeasure 1` vs `expMeasure 2`
   (atomless, satisfying the integrability hypothesis with nonzero Kolmogorov distance) and Dirac
   point masses `Measure.dirac 0` vs `Measure.dirac 1` (failing both `NullSingletonClass` and
   one-sided integrability).

## Main declarations

* `MeasureTheory.integrable_charFun_sub_div_I_mul`,
  `MeasureTheory.integral_norm_charFun_sub_div_eq_two_mul_Ioi`.
* `MeasureTheory.integrable_levyFreqMultiplier_mul_charFun_sub`,
  `MeasureTheory.measureReal_Ioc_sub_eq_integral_levyFreqMultiplier`,
  `MeasureTheory.measureReal_Ioc_sub_eq_re_integral_levyFreqMultiplier`.
* `MeasureTheory.cdf_sub_cdf_eq_neg_re_integral`.
* `MeasureTheory.abs_cdf_sub_cdf_le_inv_pi_mul_integral`,
  `MeasureTheory.bddAbove_range_abs_cdf_sub_cdf`,
  `MeasureTheory.iSup_abs_cdf_sub_cdf_le_inv_pi_mul_integral`,
  `MeasureTheory.iSup_abs_cdf_sub_cdf_le_split`.
* `MeasureTheory.nullSingletonClass_conv_right`,
  `MeasureTheory.nullSingletonClass_conv_left`.
* `MeasureTheory.integrableOn_norm_charFun_expMeasure_sub_div_Ioi`,
  `MeasureTheory.exists_probabilityMeasure_pair_kolmogorov_inversion_witness`,
  `MeasureTheory.not_integrableOn_norm_charFun_dirac_zero_sub_one_div_Ioi`,
  `MeasureTheory.exists_probabilityMeasure_pair_kolmogorov_inversion_counterexample`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform MeasureTheory Topology

namespace MeasureTheory

/-! ### Two-sided integrability and Hermitian norm symmetry -/

private lemma norm_charFun_sub_div_I_mul (μ ν : Measure ℝ) (t : ℝ) :
    ‖(charFun μ t - charFun ν t) / (Complex.I * (t : ℂ))‖ =
      ‖charFun μ t - charFun ν t‖ / |t| := by
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_charFun_sub_neg (μ ν : Measure ℝ) (t : ℝ) :
    ‖charFun μ (-t) - charFun ν (-t)‖ = ‖charFun μ t - charFun ν t‖ := by
  rw [charFun_neg, charFun_neg, ← map_sub, RCLike.norm_conj]

private lemma norm_charFun_sub_div_I_mul_neg (μ ν : Measure ℝ) (t : ℝ) :
    ‖(charFun μ (-t) - charFun ν (-t)) / (Complex.I * ((-t : ℝ) : ℂ))‖ =
      ‖(charFun μ t - charFun ν t) / (Complex.I * (t : ℂ))‖ := by
  rw [norm_charFun_sub_div_I_mul, norm_charFun_sub_div_I_mul, norm_charFun_sub_neg, abs_neg]

private lemma norm_charFun_sub_div_I_mul_of_pos (μ ν : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    ‖(charFun μ t - charFun ν t) / (Complex.I * (t : ℂ))‖ =
      ‖charFun μ t - charFun ν t‖ / t := by
  rw [norm_charFun_sub_div_I_mul, abs_of_pos ht]

private lemma aestronglyMeasurable_charFun_sub_div_I_mul (μ ν : Measure ℝ)
    [SFinite μ] [SFinite ν] :
    AEStronglyMeasurable (fun t : ℝ ↦ (charFun μ t - charFun ν t) / (Complex.I * (t : ℂ)))
      volume := by
  have h1 : StronglyMeasurable (fun t : ℝ ↦ charFun μ t - charFun ν t) :=
    stronglyMeasurable_charFun.sub stronglyMeasurable_charFun
  have h2 : StronglyMeasurable (fun t : ℝ ↦ Complex.I * (t : ℂ)) :=
    (continuous_const.mul Complex.continuous_ofReal).stronglyMeasurable
  exact (h1.div h2).aestronglyMeasurable

/-- If `t ↦ ‖charFun μ t - charFun ν t‖ / t` is integrable on `(0, ∞)`, then the two-sided
quotient `t ↦ (charFun μ t - charFun ν t) / (I * t)` is Bochner integrable on `ℝ`. -/
theorem integrable_charFun_sub_div_I_mul (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hInt : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)) :
    Integrable (fun t : ℝ ↦ (charFun μ t - charFun ν t) / (Complex.I * (t : ℂ))) := by
  let g : ℝ → ℂ := fun t ↦ (charFun μ t - charFun ν t) / (Complex.I * (t : ℂ))
  have hg_meas : AEStronglyMeasurable g volume := aestronglyMeasurable_charFun_sub_div_I_mul μ ν
  have hIoi : IntegrableOn g (Set.Ioi 0) := by
    refine hInt.mono' hg_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact le_of_eq (norm_charFun_sub_div_I_mul_of_pos μ ν ht)
  have hIio : IntegrableOn g (Set.Iio 0) := by
    have hnorm_Ioi : IntegrableOn (fun t : ℝ ↦ ‖g t‖) (Set.Ioi 0) := hIoi.norm
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext t
      simp
    have hmp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
      Measure.measurePreserving_neg volume
    have hnorm_Iio : IntegrableOn (fun t : ℝ ↦ ‖g (-t)‖) (Set.Iio 0) := by
      rw [IntegrableOn, ← hpre]
      exact hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
        |>.mpr hnorm_Ioi
    refine hnorm_Iio.mono' hg_meas.restrict ?_
    filter_upwards with t
    exact le_of_eq (norm_charFun_sub_div_I_mul_neg μ ν t).symm
  have hunion : IntegrableOn g (Set.Iio 0 ∪ Set.Ioi 0) := hIio.union hIoi
  have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact lt_or_lt_iff_ne
  rw [IntegrableOn, hcompl, restrict_compl_singleton] at hunion
  exact hunion

/-- Under one-sided integrability on `(0, ∞)`, the full-line `L¹` norm of
`t ↦ (charFun μ t - charFun ν t) / (I * t)` equals twice the half-line integral
`∫ t in Set.Ioi 0, ‖charFun μ t - charFun ν t‖ / t`. -/
theorem integral_norm_charFun_sub_div_eq_two_mul_Ioi (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hInt : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)) :
    ∫ t : ℝ, ‖(charFun μ t - charFun ν t) / (Complex.I * (t : ℂ))‖ =
      2 * ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t - charFun ν t‖ / t := by
  let f : ℝ → ℝ := fun t ↦ ‖(charFun μ t - charFun ν t) / (Complex.I * (t : ℂ))‖
  have hf_int : Integrable f := (integrable_charFun_sub_div_I_mul μ ν hInt).norm
  have hcompl : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) = ({0} : Set ℝ)ᶜ := by
    ext t
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact lt_or_lt_iff_ne
  have hsplit : ∫ t : ℝ, f t = (∫ t in Set.Iio (0 : ℝ), f t) + ∫ t in Set.Ioi (0 : ℝ), f t := by
    have h1 : ∫ t : ℝ, f t = ∫ t in Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ), f t := by
      rw [hcompl, restrict_compl_singleton]
    rw [h1, setIntegral_union (disjoint_left.mpr fun t ht1 ht2 ↦ lt_asymm ht1 ht2)
      measurableSet_Ioi hf_int.integrableOn hf_int.integrableOn]
  have hIio_eq : ∫ t in Set.Iio (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), f t := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext t
      simp
    have hmp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
      Measure.measurePreserving_neg volume
    calc ∫ t in Set.Iio (0 : ℝ), f t
      _ = ∫ t in Set.Iio (0 : ℝ), f (-t) :=
          setIntegral_congr_fun measurableSet_Iio fun t _ ↦
            (norm_charFun_sub_div_I_mul_neg μ ν t).symm
      _ = ∫ t in (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi (0 : ℝ), f (-t) := by rw [hpre]
      _ = ∫ t in Set.Ioi (0 : ℝ), f t :=
          hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (Set.Ioi 0)
  have hIoi_eq : ∫ t in Set.Ioi (0 : ℝ), f t =
      ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t - charFun ν t‖ / t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ norm_charFun_sub_div_I_mul_of_pos μ ν ht
  rw [hsplit, hIio_eq, hIoi_eq, two_mul]

/-! ### Exact interval-difference Fourier inversion formula -/

private lemma norm_exp_neg_mul_I (a t : ℝ) :
    ‖Complex.exp (-((t : ℂ) * (a : ℂ) * Complex.I))‖ = 1 := by
  have heq : -((t : ℂ) * (a : ℂ) * Complex.I) = (((-(t * a) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_exp_neg_mul_charFun_sub_div (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hInt : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)) (a : ℝ) :
    Integrable (fun t : ℝ ↦ Complex.exp (-((t : ℂ) * (a : ℂ) * Complex.I)) *
      ((charFun μ t - charFun ν t) / (Complex.I * (t : ℂ)))) := by
  have hg := integrable_charFun_sub_div_I_mul μ ν hInt
  refine hg.norm.mono' ?_ (ae_of_all _ fun t ↦ ?_)
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-((t : ℂ) * (a : ℂ) * Complex.I))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable
  · rw [norm_mul, norm_exp_neg_mul_I, one_mul]

/-- Under one-sided integrability of `‖charFun μ t - charFun ν t‖ / t` on `(0, ∞)`, the Lévy
interval-difference integrand `t ↦ levyFreqMultiplier a x t * (charFun μ t - charFun ν t)` is
Bochner integrable on `ℝ` for every `a, x : ℝ`. -/
theorem integrable_levyFreqMultiplier_mul_charFun_sub (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hInt : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)) (a x : ℝ) :
    Integrable (fun t : ℝ ↦ levyFreqMultiplier a x t * (charFun μ t - charFun ν t)) := by
  have hsub := (integrable_exp_neg_mul_charFun_sub_div μ ν hInt a).sub
    (integrable_exp_neg_mul_charFun_sub_div μ ν hInt x)
  refine hsub.congr ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
  dsimp only [Pi.sub_apply]
  rw [levyFreqMultiplier_of_ne_zero a x ht]
  ring

/-- Complex-valued exact interval-difference Fourier inversion formula for atomless finite Borel
measures `μ` and `ν` on `ℝ` with `a < x`. -/
theorem measureReal_Ioc_sub_eq_integral_levyFreqMultiplier (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (hInt : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0))
    {a x : ℝ} (hax : a < x) :
    ((μ.real (Set.Ioc a x) - ν.real (Set.Ioc a x) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, levyFreqMultiplier a x t * (charFun μ t - charFun ν t) := by
  have hμ := tendsto_levyInversionIntegral_of_nullSingletonClass μ hax
  have hν := tendsto_levyInversionIntegral_of_nullSingletonClass ν hax
  have hdiff_lim : Tendsto (fun T : ℝ ↦ levyInversionIntegral μ a x T -
      levyInversionIntegral ν a x T) atTop
      (𝓝 ((μ.real (Set.Ioc a x) - ν.real (Set.Ioc a x) : ℝ) : ℂ)) := by
    simpa [Complex.ofReal_sub] using hμ.sub hν
  have hint := integrable_levyFreqMultiplier_mul_charFun_sub μ ν hInt a x
  have hfull : Tendsto
      (fun T : ℝ ↦ ∫ t in -T..T, levyFreqMultiplier a x t * (charFun μ t - charFun ν t))
      atTop (𝓝 (∫ t : ℝ, levyFreqMultiplier a x t * (charFun μ t - charFun ν t))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hrhs_lim : Tendsto (fun T : ℝ ↦ levyInversionIntegral μ a x T -
      levyInversionIntegral ν a x T) atTop
      (𝓝 ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, levyFreqMultiplier a x t * (charFun μ t - charFun ν t))) := by
    have hm := hfull.const_mul (2 * (Real.pi : ℂ))⁻¹
    refine hm.congr fun T ↦ ?_
    have hintμ : IntervalIntegrable (fun t : ℝ ↦ levyFreqMultiplier a x t * charFun μ t)
        volume (-T) T := by
      refine IntervalIntegrable.mono_fun' (g := fun _ ↦ |x - a| * μ.real Set.univ) (by simp)
        ((continuous_levyFreqMultiplier a x).aestronglyMeasurable.mul
          stronglyMeasurable_charFun.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [norm_mul]
      exact mul_le_mul (norm_levyFreqMultiplier_le a x t) (norm_charFun_le t)
        (norm_nonneg _) (abs_nonneg _)
    have hintν : IntervalIntegrable (fun t : ℝ ↦ levyFreqMultiplier a x t * charFun ν t)
        volume (-T) T := by
      refine IntervalIntegrable.mono_fun' (g := fun _ ↦ |x - a| * ν.real Set.univ) (by simp)
        ((continuous_levyFreqMultiplier a x).aestronglyMeasurable.mul
          stronglyMeasurable_charFun.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [norm_mul]
      exact mul_le_mul (norm_levyFreqMultiplier_le a x t) (norm_charFun_le t)
        (norm_nonneg _) (abs_nonneg _)
    rw [levyInversionIntegral_def, levyInversionIntegral_def]
    push_cast
    rw [← mul_sub, ← intervalIntegral.integral_sub hintμ hintν]
    congr 2
    ext t
    ring
  exact tendsto_nhds_unique hdiff_lim hrhs_lim

/-- **Exact interval-difference Fourier inversion formula**: for atomless finite Borel measures
`μ` and `ν` on `ℝ` with `IntegrableOn (fun t ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)` and
`a < x`, the difference `μ.real (Set.Ioc a x) - ν.real (Set.Ioc a x)` equals the real part of
`(2 * π)⁻¹ * ∫ t, levyFreqMultiplier a x t * (charFun μ t - charFun ν t)`. -/
theorem measureReal_Ioc_sub_eq_re_integral_levyFreqMultiplier (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [NullSingletonClass ν]
    (hInt : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0))
    {a x : ℝ} (hax : a < x) :
    μ.real (Set.Ioc a x) - ν.real (Set.Ioc a x) =
      ((2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, levyFreqMultiplier a x t * (charFun μ t - charFun ν t)).re := by
  have hc := congrArg Complex.re
    (measureReal_Ioc_sub_eq_integral_levyFreqMultiplier μ ν hInt hax)
  rwa [Complex.ofReal_re] at hc

/-! ### Gil-Pelaez CDF-difference formula -/

private lemma tendsto_measureReal_Ioc_atBot (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Tendsto (fun a : ℝ ↦ μ.real (Set.Ioc a x)) atBot (𝓝 (μ.real (Set.Iic x))) := by
  have h := tendsto_measure_Ioc_atBot μ x
  have hfin : μ (Set.Iic x) ≠ ⊤ := measure_ne_top μ (Set.Iic x)
  exact (ENNReal.continuousAt_toReal hfin).tendsto.comp h

private lemma tendsto_integral_exp_neg_mul_atBot (g : ℝ → ℂ) :
    Tendsto (fun a : ℝ ↦ ∫ t : ℝ, Complex.exp (-((t : ℂ) * (a : ℂ) * Complex.I)) * g t)
      atBot (𝓝 0) := by
  have hfreq : Tendsto (fun a : ℝ ↦ a / (2 * Real.pi)) atBot (cocompact ℝ) :=
    (tendsto_id.atBot_div_const (by positivity : 0 < 2 * Real.pi)).mono_right atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp hfreq).congr fun a ↦ ?_
  dsimp only [Function.comp_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- **Gil-Pelaez CDF-difference Fourier inversion formula**: for atomless Borel probability
measures `μ` and `ν` on `ℝ` satisfying
`IntegrableOn (fun t ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)`, for every `x : ℝ`,
`cdf μ x - cdf ν x` equals
`-((2 * π)⁻¹ * ∫ t, exp (-(t * x * I)) * ((charFun μ t - charFun ν t) / (I * t))).re`. -/
theorem cdf_sub_cdf_eq_neg_re_integral (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hInt : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0))
    (x : ℝ) :
    ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x =
      -((2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) *
          ((charFun μ t - charFun ν t) / (Complex.I * (t : ℂ)))).re := by
  let g : ℝ → ℂ := fun t ↦ (charFun μ t - charFun ν t) / (Complex.I * (t : ℂ))
  let Ix : ℂ := ∫ t : ℝ, Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) * g t
  have hlhs : Tendsto (fun a : ℝ ↦ μ.real (Set.Ioc a x) - ν.real (Set.Ioc a x)) atBot
      (𝓝 (ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x)) := by
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
    exact (tendsto_measureReal_Ioc_atBot μ x).sub (tendsto_measureReal_Ioc_atBot ν x)
  have hrl : Tendsto (fun a : ℝ ↦ ∫ t : ℝ, Complex.exp (-((t : ℂ) * (a : ℂ) * Complex.I)) * g t)
      atBot (𝓝 0) := tendsto_integral_exp_neg_mul_atBot g
  have hsub_lim : Tendsto (fun a : ℝ ↦ ((2 * (Real.pi : ℂ))⁻¹ *
      ((∫ t : ℝ, Complex.exp (-((t : ℂ) * (a : ℂ) * Complex.I)) * g t) - Ix)).re) atBot
      (𝓝 (-((2 * (Real.pi : ℂ))⁻¹ * Ix).re)) := by
    have h1 : Tendsto (fun a : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
        ((∫ t : ℝ, Complex.exp (-((t : ℂ) * (a : ℂ) * Complex.I)) * g t) - Ix)) atBot
        (𝓝 ((2 * (Real.pi : ℂ))⁻¹ * (0 - Ix))) :=
      (hrl.sub_const Ix).const_mul (2 * (Real.pi : ℂ))⁻¹
    have h2 : Tendsto (fun a : ℝ ↦ ((2 * (Real.pi : ℂ))⁻¹ *
        ((∫ t : ℝ, Complex.exp (-((t : ℂ) * (a : ℂ) * Complex.I)) * g t) - Ix)).re) atBot
        (𝓝 (((2 * (Real.pi : ℂ))⁻¹ * (0 - Ix)).re)) :=
      (Complex.continuous_re.tendsto _).comp h1
    simpa only [zero_sub, mul_neg, Complex.neg_re] using h2
  have heq : ∀ᶠ a in atBot,
      μ.real (Set.Ioc a x) - ν.real (Set.Ioc a x) =
        ((2 * (Real.pi : ℂ))⁻¹ *
          ((∫ t : ℝ, Complex.exp (-((t : ℂ) * (a : ℂ) * Complex.I)) * g t) - Ix)).re := by
    filter_upwards [eventually_lt_atBot x] with a hax
    rw [measureReal_Ioc_sub_eq_re_integral_levyFreqMultiplier μ ν hInt hax]
    have hcongr : ∫ t : ℝ, levyFreqMultiplier a x t * (charFun μ t - charFun ν t) =
        ∫ t : ℝ, (Complex.exp (-((t : ℂ) * (a : ℂ) * Complex.I)) * g t -
          Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) * g t) := by
      refine integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
      rw [levyFreqMultiplier_of_ne_zero a x ht]
      dsimp only [g]
      ring
    rw [hcongr, integral_sub (integrable_exp_neg_mul_charFun_sub_div μ ν hInt a)
      (integrable_exp_neg_mul_charFun_sub_div μ ν hInt x)]
  exact tendsto_nhds_unique hlhs (hsub_lim.congr' (heq.mono fun _ h ↦ h.symm))

/-! ### Kolmogorov-distance Fourier inversion inequalities -/

/-- Pointwise CDF-difference Fourier inversion bound: for atomless Borel probability measures
`μ` and `ν` on `ℝ` with `IntegrableOn (fun t ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)` and
any `x : ℝ`, `|cdf μ x - cdf ν x| ≤ π⁻¹ * ∫ t in Set.Ioi 0, ‖charFun μ t - charFun ν t‖ / t`. -/
theorem abs_cdf_sub_cdf_le_inv_pi_mul_integral (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hInt : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0))
    (x : ℝ) :
    |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x| ≤
      Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t - charFun ν t‖ / t := by
  let g : ℝ → ℂ := fun t ↦ (charFun μ t - charFun ν t) / (Complex.I * (t : ℂ))
  rw [cdf_sub_cdf_eq_neg_re_integral μ ν hInt x, abs_neg]
  have hcoeff : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  calc |((2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) * g t).re|
    _ ≤ ‖(2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) * g t‖ :=
        Complex.abs_re_le_norm _
    _ = (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) * g t‖ := by
        rw [norm_mul, hcoeff]
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖Complex.exp (-((t : ℂ) * (x : ℂ) * Complex.I)) * g t‖ := by
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
          (inv_nonneg.mpr (by positivity))
    _ = (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖g t‖ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [norm_mul, norm_exp_neg_mul_I, one_mul]
    _ = (2 * Real.pi)⁻¹ * (2 * ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t - charFun ν t‖ / t) := by
        rw [integral_norm_charFun_sub_div_eq_two_mul_Ioi μ ν hInt]
    _ = Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t - charFun ν t‖ / t := by
        field_simp [Real.pi_ne_zero]

/-- The range of `x ↦ |cdf μ x - cdf ν x|` is bounded above (by `1`) for any two Borel measures
`μ` and `ν` on `ℝ`. -/
theorem bddAbove_range_abs_cdf_sub_cdf (μ ν : Measure ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hμ0 : 0 ≤ ProbabilityTheory.cdf μ x := ProbabilityTheory.cdf_nonneg μ x
  have hμ1 : ProbabilityTheory.cdf μ x ≤ 1 := ProbabilityTheory.cdf_le_one μ x
  have hν0 : 0 ≤ ProbabilityTheory.cdf ν x := ProbabilityTheory.cdf_nonneg ν x
  have hν1 : ProbabilityTheory.cdf ν x ≤ 1 := ProbabilityTheory.cdf_le_one ν x
  rw [abs_le]
  constructor <;> linarith

/-- **Kolmogorov-distance Fourier inversion inequality**: for atomless Borel probability measures
`μ` and `ν` on `ℝ` with `IntegrableOn (fun t ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)`,
`⨆ x, |cdf μ x - cdf ν x| ≤ π⁻¹ * ∫ t in Set.Ioi 0, ‖charFun μ t - charFun ν t‖ / t`. -/
theorem iSup_abs_cdf_sub_cdf_le_inv_pi_mul_integral (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    (hInt : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)) :
    ⨆ x : ℝ, |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x| ≤
      Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t - charFun ν t‖ / t :=
  ciSup_le fun x ↦ abs_cdf_sub_cdf_le_inv_pi_mul_integral μ ν hInt x

/-- **Frequency-cutoff Kolmogorov-distance inequality**: for atomless Borel probability measures
`μ` and `ν` on `ℝ` and any cutoff `0 < R`, if `‖charFun μ t - charFun ν t‖ / t` is integrable on
`(0, R]` and `(‖charFun μ t‖ + ‖charFun ν t‖) / t` is integrable on `(R, ∞)`, then the Kolmogorov
distance is bounded by the sum of the low-frequency difference integral and the high-frequency
tail integral, each scaled by `π⁻¹`. -/
theorem iSup_abs_cdf_sub_cdf_le_split (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν]
    {R : ℝ} (hR : 0 < R)
    (h1 : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioc 0 R))
    (h2 : IntegrableOn (fun t : ℝ ↦ (‖charFun μ t‖ + ‖charFun ν t‖) / t) (Set.Ioi R)) :
    ⨆ x : ℝ, |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x| ≤
      Real.pi⁻¹ * (∫ t in Set.Ioc (0 : ℝ) R, ‖charFun μ t - charFun ν t‖ / t) +
        Real.pi⁻¹ * (∫ t in Set.Ioi R, (‖charFun μ t‖ + ‖charFun ν t‖) / t) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) volume :=
    ((stronglyMeasurable_charFun.sub stronglyMeasurable_charFun).norm.div
      stronglyMeasurable_id).aestronglyMeasurable
  have htail_int : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi R) := by
    refine h2.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := hR.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht0.le)]
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) ht0.le
  have hIoi : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le]
    exact h1.union htail_int
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t - charFun ν t‖ / t =
      (∫ t in Set.Ioc (0 : ℝ) R, ‖charFun μ t - charFun ν t‖ / t) +
        ∫ t in Set.Ioi R, ‖charFun μ t - charFun ν t‖ / t := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hR.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 htail_int]
  have htail_le : ∫ t in Set.Ioi R, ‖charFun μ t - charFun ν t‖ / t ≤
      ∫ t in Set.Ioi R, (‖charFun μ t‖ + ‖charFun ν t‖) / t := by
    refine setIntegral_mono_on htail_int h2 measurableSet_Ioi fun t ht ↦ ?_
    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (hR.trans ht).le
  calc ⨆ x : ℝ, |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x|
    _ ≤ Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t - charFun ν t‖ / t :=
        iSup_abs_cdf_sub_cdf_le_inv_pi_mul_integral μ ν hIoi
    _ = Real.pi⁻¹ * ((∫ t in Set.Ioc (0 : ℝ) R, ‖charFun μ t - charFun ν t‖ / t) +
        ∫ t in Set.Ioi R, ‖charFun μ t - charFun ν t‖ / t) := by rw [hsplit]
    _ ≤ Real.pi⁻¹ * ((∫ t in Set.Ioc (0 : ℝ) R, ‖charFun μ t - charFun ν t‖ / t) +
        ∫ t in Set.Ioi R, (‖charFun μ t‖ + ‖charFun ν t‖) / t) :=
        mul_le_mul_of_nonneg_left (add_le_add_right htail_le _) (inv_nonneg.mpr Real.pi_pos.le)
    _ = Real.pi⁻¹ * (∫ t in Set.Ioc (0 : ℝ) R, ‖charFun μ t - charFun ν t‖ / t) +
        Real.pi⁻¹ * (∫ t in Set.Ioi R, (‖charFun μ t‖ + ‖charFun ν t‖) / t) := by ring

/-! ### Preservation of `NullSingletonClass` under additive convolution -/

/-- Additive convolution on the right with an atomless s-finite measure produces an atomless
measure on any measurable additive group with measurable singletons. -/
theorem nullSingletonClass_conv_right {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] (μ ν : Measure G)
    [SFinite ν] [NullSingletonClass ν] :
    NullSingletonClass (μ ∗ ν) := by
  refine ⟨fun x ↦ ?_⟩
  rw [← lintegral_indicator_one (measurableSet_singleton x),
    Measure.lintegral_conv (measurable_one.indicator (measurableSet_singleton x))]
  have hinner : ∀ a : G, ∫⁻ b : G, ({x} : Set G).indicator (1 : G → ℝ≥0∞) (a + b) ∂ν = 0 := by
    intro a
    have hind : (fun b : G ↦ ({x} : Set G).indicator (1 : G → ℝ≥0∞) (a + b)) =
        ({-a + x} : Set G).indicator (1 : G → ℝ≥0∞) := by
      ext b
      by_cases h : b = -a + x
      · subst h
        simp
      · have hne : a + b ≠ x := fun hab ↦ h (by rw [← hab, neg_add_cancel_left])
        simp [h, hne]
    rw [hind, lintegral_indicator_one (measurableSet_singleton (-a + x)), measure_singleton]
  simp [hinner]

/-- Additive convolution on the left with an atomless s-finite measure produces an atomless
measure on any measurable additive group with measurable singletons. -/
theorem nullSingletonClass_conv_left {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] (μ ν : Measure G)
    [SFinite μ] [SFinite ν] [NullSingletonClass μ] :
    NullSingletonClass (μ ∗ ν) := by
  refine ⟨fun x ↦ ?_⟩
  have hm : AEMeasurable (fun p : G × G ↦ ({x} : Set G).indicator (1 : G → ℝ≥0∞) (p.1 + p.2))
      (μ.prod ν) :=
    ((measurable_one.indicator (measurableSet_singleton x)).comp measurable_add).aemeasurable
  rw [← lintegral_indicator_one (measurableSet_singleton x), Measure.conv,
    lintegral_map (measurable_one.indicator (measurableSet_singleton x)) measurable_add,
    lintegral_prod_symm _ hm]
  have hinner : ∀ b : G, ∫⁻ a : G, ({x} : Set G).indicator (1 : G → ℝ≥0∞) (a + b) ∂μ = 0 := by
    intro b
    have hind : (fun a : G ↦ ({x} : Set G).indicator (1 : G → ℝ≥0∞) (a + b)) =
        ({x - b} : Set G).indicator (1 : G → ℝ≥0∞) := by
      ext a
      by_cases h : a = x - b
      · subst h
        simp
      · have hne : a + b ≠ x := fun hab ↦ h (by rw [← hab, add_sub_cancel_right])
        simp [h, hne]
    rw [hind, lintegral_indicator_one (measurableSet_singleton (x - b)), measure_singleton]
  simp [hinner]

/-! ### Nontrivial and sharpness witnesses -/

/-- Positive witness integrability: for `expMeasure 1` and `expMeasure 2`, the characteristic
function difference divided by `t` is integrable on `(0, ∞)` (dominated by `(1 + t ^ 2)⁻¹`). -/
theorem integrableOn_norm_charFun_expMeasure_sub_div_Ioi :
    IntegrableOn
      (fun t : ℝ ↦ ‖charFun (expMeasure 1) t - charFun (expMeasure 2) t‖ / t) (Set.Ioi 0) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure two_pos
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖charFun (expMeasure 1) t - charFun (expMeasure 2) t‖ / t) volume :=
    ((stronglyMeasurable_charFun.sub stronglyMeasurable_charFun).norm.div
      stronglyMeasurable_id).aestronglyMeasurable
  refine integrable_inv_one_add_sq.integrableOn.mono' hmeas.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h1 : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have h2 : (2 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hdiff : charFun (expMeasure 1) t - charFun (expMeasure 2) t =
      (Complex.I * (t : ℂ)) / (((1 : ℂ) - Complex.I * (t : ℂ)) *
        ((2 : ℂ) - Complex.I * (t : ℂ))) := by
    rw [TauCeti.Probability.charFun_expMeasure one_pos t,
      TauCeti.Probability.charFun_expMeasure two_pos t]
    push_cast
    field_simp [h1, h2]
    ring
  have hnorm1 : ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ = Real.sqrt (1 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  have hnorm2 : ‖(2 : ℂ) - Complex.I * (t : ℂ)‖ = Real.sqrt (4 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.re_ofNat, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero,
      Complex.sub_im, Complex.im_ofNat, Complex.mul_im, one_mul]
    congr 1
    ring
  have hle_sqrt : Real.sqrt (1 + t ^ 2) ≤ Real.sqrt (4 + t ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hprod : 1 + t ^ 2 ≤ Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) := by
    calc 1 + t ^ 2
      _ = Real.sqrt (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ Real.sqrt (1 + t ^ 2) * Real.sqrt (4 + t ^ 2) :=
          mul_le_mul_of_nonneg_left hle_sqrt (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.le), hdiff, norm_div,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
    norm_mul, hnorm1, hnorm2, div_div, mul_comm _ t, ← div_div, div_self ht.ne', one_div]
  exact inv_anti₀ (by positivity) hprod

/-- Positive non-vacuity witness for the Kolmogorov-distance Fourier inversion theorem:
`expMeasure 1` and `expMeasure 2` are distinct atomless Borel probability measures on `ℝ`
satisfying the one-sided integrability hypothesis, with strictly positive Kolmogorov distance
bounded above by the Fourier inversion integral. -/
theorem exists_probabilityMeasure_pair_kolmogorov_inversion_witness :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      NullSingletonClass μ ∧ NullSingletonClass ν ∧
      IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0) ∧
      0 < ⨆ x : ℝ, |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x| ∧
      ⨆ x : ℝ, |ProbabilityTheory.cdf μ x - ProbabilityTheory.cdf ν x| ≤
        Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t - charFun ν t‖ / t := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure two_pos
  refine ⟨expMeasure 1, expMeasure 2, inferInstance, inferInstance, inferInstance, inferInstance,
    integrableOn_norm_charFun_expMeasure_sub_div_Ioi, ?_,
    iSup_abs_cdf_sub_cdf_le_inv_pi_mul_integral (expMeasure 1) (expMeasure 2)
      integrableOn_norm_charFun_expMeasure_sub_div_Ioi⟩
  have h1 : 0 < |ProbabilityTheory.cdf (expMeasure 1) 1 -
      ProbabilityTheory.cdf (expMeasure 2) 1| := by
    rw [cdf_expMeasure_eq one_pos 1, cdf_expMeasure_eq two_pos 1]
    simp only [zero_le_one, ↓reduceIte, mul_one]
    have hlt : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    exact abs_pos.mpr (by linarith)
  exact h1.trans_le (le_ciSup (bddAbove_range_abs_cdf_sub_cdf (expMeasure 1) (expMeasure 2)) 1)

/-- Sharpness witness non-integrability: for the Dirac point masses `Measure.dirac 0` and
`Measure.dirac 1`, `t ↦ ‖charFun (Measure.dirac 0) t - charFun (Measure.dirac 1) t‖ / t` is not
integrable on `(0, ∞)`. -/
theorem not_integrableOn_norm_charFun_dirac_zero_sub_one_div_Ioi :
    ¬ IntegrableOn
      (fun t : ℝ ↦ ‖charFun (Measure.dirac (0 : ℝ)) t - charFun (Measure.dirac (1 : ℝ)) t‖ / t)
      (Set.Ioi 0) := by
  intro hInt
  let f : ℝ → ℝ := fun t ↦
    ‖charFun (Measure.dirac (0 : ℝ)) t - charFun (Measure.dirac (1 : ℝ)) t‖ / t
  let I : ℕ → Set ℝ := fun n ↦
    Set.Ioc (2 * Real.pi * (n : ℝ) + Real.pi / 2) (2 * Real.pi * (n : ℝ) + Real.pi)
  have hI_meas : ∀ n : ℕ, MeasurableSet (I n) := fun _ ↦ measurableSet_Ioc
  have hI_sub : ∀ n : ℕ, I n ⊆ Set.Ioi (0 : ℝ) := fun n t ht ↦ by
    have hpi := Real.pi_pos
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [I] at ht
    exact Set.mem_Ioi.mpr (by nlinarith [ht.1])
  have hI_disj : Pairwise fun m n ↦ Disjoint (I m) (I n) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    refine Set.disjoint_left.mpr fun t htm htn ↦ ?_
    have hmn_cast : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hpi := Real.pi_pos
    dsimp only [I] at htm htn
    nlinarith [htm.2, htn.1]
  have hf_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ f t := fun t ht ↦
    div_nonneg (norm_nonneg _) ht.le
  have hblock : ∀ n : ℕ, (4 * ((n : ℝ) + 1))⁻¹ ≤ ∫ t in I n, f t := by
    intro n
    have hpi := Real.pi_pos
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlb : ∀ t ∈ I n, (2 * Real.pi * ((n : ℝ) + 1))⁻¹ ≤ f t := by
      intro t ht
      have ht_pos : 0 < t := hI_sub n ht
      have hre : (charFun (Measure.dirac (0 : ℝ)) t - charFun (Measure.dirac (1 : ℝ)) t).re =
          1 - Real.cos t := by
        simp [charFun_dirac, Complex.exp_mul_I, Complex.cos_ofReal_re]
      have hcos : Real.cos t ≤ 0 := by
        have hper : Real.cos t = Real.cos (t - 2 * Real.pi * (n : ℝ)) := by
          have harg : t = (t - 2 * Real.pi * (n : ℝ)) + (n : ℕ) * (2 * Real.pi) := by ring
          conv_lhs => rw [harg]
          rw [Real.cos_add_nat_mul_two_pi]
        rw [hper]
        dsimp only [I] at ht
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])
      have hnum : (1 : ℝ) ≤
          ‖charFun (Measure.dirac (0 : ℝ)) t - charFun (Measure.dirac (1 : ℝ)) t‖ := by
        calc (1 : ℝ)
          _ ≤ 1 - Real.cos t := by linarith
          _ = (charFun (Measure.dirac (0 : ℝ)) t - charFun (Measure.dirac (1 : ℝ)) t).re := hre.symm
          _ ≤ ‖charFun (Measure.dirac (0 : ℝ)) t - charFun (Measure.dirac (1 : ℝ)) t‖ :=
              Complex.re_le_norm _
      have ht_le : t ≤ 2 * Real.pi * ((n : ℝ) + 1) := by
        dsimp only [I] at ht
        linarith [ht.2]
      calc (2 * Real.pi * ((n : ℝ) + 1))⁻¹
        _ = 1 / (2 * Real.pi * ((n : ℝ) + 1)) := (one_div _).symm
        _ ≤ 1 / t := one_div_le_one_div_of_le ht_pos ht_le
        _ ≤ f t := div_le_div_of_nonneg_right hnum ht_pos.le
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2 * Real.pi * ((n : ℝ) + 1))⁻¹) (I n) :=
      integrableOn_const (by
        dsimp only [I]
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top.ne)
    have hmono := setIntegral_mono_on hconst_int (hInt.mono_set (hI_sub n)) (hI_meas n) hlb
    have hvol : (volume (I n)).toReal = Real.pi / 2 := by
      dsimp only [I]
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have heval : ∫ _ in I n, (2 * Real.pi * ((n : ℝ) + 1))⁻¹ = (4 * ((n : ℝ) + 1))⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]
      have hden : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hden]
      ring
    rwa [heval] at hmono
  have hsum_bd : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, (4 * ((n : ℝ) + 1))⁻¹ ≤ ∫ t in Set.Ioi (0 : ℝ), f t := by
    intro N
    have hdisj_fin : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) I :=
      fun m _ n _ hmn ↦ hI_disj hmn
    have hunion_sub : (⋃ n ∈ Finset.range N, I n) ⊆ Set.Ioi (0 : ℝ) :=
      Set.iUnion₂_subset fun n _ ↦ hI_sub n
    calc ∑ n ∈ Finset.range N, (4 * ((n : ℝ) + 1))⁻¹
      _ ≤ ∑ n ∈ Finset.range N, ∫ t in I n, f t :=
          Finset.sum_le_sum fun n _ ↦ hblock n
      _ = ∫ t in ⋃ n ∈ Finset.range N, I n, f t :=
          (integral_biUnion_finset (Finset.range N) (fun n _ ↦ hI_meas n) hdisj_fin
            fun n _ ↦ hInt.mono_set (hI_sub n)).symm
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), f t :=
          setIntegral_mono_set hInt
            (ae_restrict_of_forall_mem measurableSet_Ioi hf_nonneg)
            (Eventually.of_forall hunion_sub)
  have hsumm : Summable fun n : ℕ ↦ (4 * ((n : ℝ) + 1))⁻¹ :=
    summable_of_sum_range_le (fun n ↦ inv_nonneg.mpr (by positivity)) hsum_bd
  have hharm : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
    have h4 := hsumm.mul_left 4
    refine h4.congr fun n ↦ ?_
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
  have hharm0 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) := by
    refine (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp ?_
    simpa [Nat.cast_add, Nat.cast_one] using hharm
  exact Real.not_summable_one_div_natCast hharm0

/-- Negative sharpness witness: `Measure.dirac 0` and `Measure.dirac 1` are Borel probability
measures on `ℝ` failing both `NullSingletonClass` and the one-sided integrability condition
`IntegrableOn (fun t ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0)`. -/
theorem exists_probabilityMeasure_pair_kolmogorov_inversion_counterexample :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ NullSingletonClass μ ∧ ¬ NullSingletonClass ν ∧
      ¬ IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun ν t‖ / t) (Set.Ioi 0) := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance, ?_, ?_,
    not_integrableOn_norm_charFun_dirac_zero_sub_one_div_Ioi⟩
  · intro h
    have h0 : Measure.dirac (0 : ℝ) {0} = 0 := h.measure_singleton (0 : ℝ)
    rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0)] at h0
    simp at h0
  · intro h
    have h1 : Measure.dirac (1 : ℝ) {1} = 0 := h.measure_singleton (1 : ℝ)
    rw [Measure.dirac_apply' (1 : ℝ) (measurableSet_singleton 1)] at h1
    simp at h1

end MeasureTheory
