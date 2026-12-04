module

public import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# Fejér Smoothing Kernel and Fourier CDF Bounds

This module develops the Fejér smoothing kernel `fejerDensity` and associated cumulative
distribution function bounds used in Fourier smoothing inequalities. It establishes uniform
and Gaussian Lipschitz CDF bounds, verifies that the Fejér kernel is a nonnegative probability
density with an explicit `O((T * a)⁻¹)` tail bound and triangular Fourier representation, and
derives Fourier representations and upper bounds for Fejér-smoothed CDF differences against the
standard normal distribution.
-/

public section

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaAssembly

open MeasureTheory ProbabilityTheory Real
open PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment

/-- Elementary uniform bound on the difference of two cumulative distribution functions. -/
lemma abs_cdf_sub_cdf_le_one (μ ν : Measure ℝ) (x : ℝ) :
    |cdf μ x - cdf ν x| ≤ 1 := by
  have hμ0 : 0 ≤ cdf μ x := cdf_nonneg μ x
  have hμ1 : cdf μ x ≤ 1 := cdf_le_one μ x
  have hν0 : 0 ≤ cdf ν x := cdf_nonneg ν x
  have hν1 : cdf ν x ≤ 1 := cdf_le_one ν x
  rw [abs_le]
  constructor <;> linarith

/-- Lipschitz continuity of the standard normal cumulative distribution function with
constant `1 / √(2π)`. -/
lemma abs_cdf_gaussianReal_sub_le (x y : ℝ) :
    |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) y| ≤
      (1 / Real.sqrt (2 * Real.pi)) * |x - y| := by
  have hle : ∀ a b : ℝ, a ≤ b →
      cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a ≤
        (1 / Real.sqrt (2 * Real.pi)) * (b - a) := by
    intro a b hab
    have hsub : cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a =
        (gaussianReal 0 1).real (Set.Ioc a b) := by
      rw [cdf_eq_real, cdf_eq_real]
      have hunion : (gaussianReal 0 1).real (Set.Iic b) =
          (gaussianReal 0 1).real (Set.Iic a) + (gaussianReal 0 1).real (Set.Ioc a b) := by
        rw [← Set.Iic_union_Ioc_eq_Iic hab,
          measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
      linarith
    rw [hsub, Measure.real_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc]
    have hpdf : ∀ t : ℝ, gaussianPDF 0 1 t ≤ ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) := by
      intro t
      rw [gaussianPDF_def]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, one_div]
      have hexp : Real.exp (-t ^ 2 / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [sq_nonneg t]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := by gcongr
        _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
    calc ∫⁻ t in Set.Ioc a b, gaussianPDF 0 1 t
        ≤ ∫⁻ _t in Set.Ioc a b, ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) :=
          lintegral_mono hpdf
      _ = ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * volume (Set.Ioc a b) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (1 / Real.sqrt (2 * Real.pi)) * ENNReal.ofReal (b - a) := by
          rw [Real.volume_Ioc]
      _ = ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) * (b - a)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((cdf (gaussianReal 0 1)).mono hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr ((cdf (gaussianReal 0 1)).mono hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hyx

/-- Fejér smoothing density with bandwidth `T > 0`:
`fejerDensity T y = (1 - cos (T * y)) / (π * T * y^2)` for `y ≠ 0`, and `T / (2 * π)` at `0`. -/
@[expose] noncomputable def fejerDensity (T y : ℝ) : ℝ :=
  if y = 0 then T / (2 * Real.pi) else (1 - Real.cos (T * y)) / (Real.pi * T * y ^ 2)

/-- Nonnegativity of the Fejér smoothing density for `T > 0`. -/
lemma fejerDensity_nonneg {T : ℝ} (hT : 0 < T) (y : ℝ) : 0 ≤ fejerDensity T y := by
  unfold fejerDensity
  split_ifs
  · positivity
  · exact div_nonneg (by linarith [Real.cos_le_one (T * y)]) (by positivity)

private lemma lintegral_Ioi_mul_exp_neg_mul {u : ℝ} (hu : 0 < u) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-(t * u))) =
      ENNReal.ofReal (1 / u ^ 2) := by
  let g : ℝ → ℝ := fun t => -((t * u + 1) / u ^ 2) * Real.exp (-(t * u))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t * Real.exp (-(t * u))) t := by
    intro t _
    have h1 : HasDerivAt (fun x => -((x * u + 1) / u ^ 2)) (-(u / u ^ 2)) t := by
      have := (((hasDerivAt_id t).mul_const u).add_const 1).div_const (u ^ 2)
      simpa using this.fun_neg
    have h2 : HasDerivAt (fun x => Real.exp (-(x * u))) (Real.exp (-(t * u)) * (-u)) t := by
      have := (((hasDerivAt_id t).mul_const u).neg).exp
      simpa using this
    convert h1.mul h2 using 1
    field_simp [hu.ne']
    ring
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ t * Real.exp (-(t * u)) := by
    intro t ht
    exact mul_nonneg (le_of_lt ht) (Real.exp_pos _).le
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun t : ℝ => t * u) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_mul_const hu
    have hA : Filter.Tendsto (fun t : ℝ => (t * u) ^ 1 * Real.exp (-(t * u)))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul
    have hB : Filter.Tendsto (fun t : ℝ => Real.exp (-(t * u))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    have hsum : Filter.Tendsto
        (fun t : ℝ => -(1 / u ^ 2) * ((t * u) ^ 1 * Real.exp (-(t * u)) + Real.exp (-(t * u))))
        Filter.atTop (nhds (-(1 / u ^ 2) * (0 + 0))) :=
      (hA.add hB).const_mul _
    rw [add_zero, mul_zero] at hsum
    refine hsum.congr fun t => ?_
    simp only [g, pow_one]
    ring
  have hint : IntegrableOn (fun t => t * Real.exp (-(t * u))) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend
  have hval : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(t * u)) = 1 / u ^ 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]
    simp [g]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hpos t ht

private lemma lintegral_Ioi_mul_exp_neg_mul_one_sub_cos {t : ℝ} (ht : 0 < t) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-(t * u)) * (1 - Real.cos u)) =
      ENNReal.ofReal (1 / (1 + t ^ 2)) := by
  let g : ℝ → ℝ := fun u =>
    Real.exp (-(t * u)) * (-1 + (t ^ 2 * Real.cos u - t * Real.sin u) / (1 + t ^ 2))
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (t * Real.exp (-(t * u)) * (1 - Real.cos u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x => Real.exp (-(t * x))) (Real.exp (-(t * u)) * (-t)) u := by
      have := (((hasDerivAt_id u).const_mul t).neg).exp
      simpa using this
    have h2 : HasDerivAt
        (fun x => -1 + (t ^ 2 * Real.cos x - t * Real.sin x) / (1 + t ^ 2))
        ((t ^ 2 * (-Real.sin u) - t * Real.cos u) / (1 + t ^ 2)) u := by
      have hc := (Real.hasDerivAt_cos u).const_mul (t ^ 2)
      have hs := (Real.hasDerivAt_sin u).const_mul t
      simpa using ((hc.sub hs).div_const (1 + t ^ 2)).const_add (-1)
    convert h1.mul h2 using 1
    field_simp [hden]
    ring
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ t * Real.exp (-(t * u)) * (1 - Real.cos u) := by
    intro u _
    exact mul_nonneg (mul_nonneg ht.le (Real.exp_pos _).le) (sub_nonneg.mpr (Real.cos_le_one u))
  have htend : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun u : ℝ => t * u) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop ht
    have hexp : Filter.Tendsto (fun u : ℝ => Real.exp (-(t * u))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    have hbound : Filter.Tendsto
        (fun u : ℝ => Real.exp (-(t * u)) * (1 + (t ^ 2 + t) / (1 + t ^ 2)))
        Filter.atTop (nhds 0) := by
      simpa using hexp.mul_const (1 + (t ^ 2 + t) / (1 + t ^ 2))
    refine squeeze_zero_norm (fun u => ?_) hbound
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    have h1 : |-1 + (t ^ 2 * Real.cos u - t * Real.sin u) / (1 + t ^ 2)| ≤
        |-1| + |(t ^ 2 * Real.cos u - t * Real.sin u) / (1 + t ^ 2)| := abs_add_le _ _
    have h2 : |t ^ 2 * Real.cos u - t * Real.sin u| ≤ t ^ 2 + t := by
      calc |t ^ 2 * Real.cos u - t * Real.sin u|
          ≤ |t ^ 2 * Real.cos u| + |t * Real.sin u| := abs_sub _ _
        _ = t ^ 2 * |Real.cos u| + t * |Real.sin u| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos ht]
        _ ≤ t ^ 2 * 1 + t * 1 := by
            gcongr
            · exact Real.abs_cos_le_one u
            · exact Real.abs_sin_le_one u
        _ = t ^ 2 + t := by ring
    calc |-1 + (t ^ 2 * Real.cos u - t * Real.sin u) / (1 + t ^ 2)|
        ≤ 1 + |t ^ 2 * Real.cos u - t * Real.sin u| / (1 + t ^ 2) := by
          rw [abs_neg, abs_one, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)] at h1
          exact h1
      _ ≤ 1 + (t ^ 2 + t) / (1 + t ^ 2) := by
          gcongr
  have hint : IntegrableOn
      (fun u => t * Real.exp (-(t * u)) * (1 - Real.cos u)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend
  have hval : ∫ u in Set.Ioi (0 : ℝ), t * Real.exp (-(t * u)) * (1 - Real.cos u) = 1 / (1
      + t ^ 2) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]
    simp only [g, mul_zero, neg_zero, Real.exp_zero, one_mul, Real.cos_zero, mul_one, Real.sin_zero,
      sub_zero]
    field_simp [hden]
    ring
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact hpos u hu

private lemma lintegral_Ioi_inv_one_add_sq :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + t ^ 2)) =
      ENNReal.ofReal (Real.pi / 2) := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t :=
    fun t _ => Real.hasDerivAt_arctan t
  have hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / (1 + t ^ 2) := by
    intro t _; positivity
  have htend : Filter.Tendsto Real.arctan Filter.atTop (nhds (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hint : IntegrableOn (fun t => 1 / (1 + t ^ 2)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend
  have hval : ∫ t in Set.Ioi (0 : ℝ), 1 / (1 + t ^ 2) = Real.pi / 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend, Real.arctan_zero, sub_zero]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hpos t ht

private lemma lintegral_Ioi_one_sub_cos_div_sq :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos u) / u ^ 2) =
      ENNReal.ofReal (Real.pi / 2) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hrewrite :
      (∫⁻ u, ENNReal.ofReal ((1 - Real.cos u) / u ^ 2) ∂μ) =
        ∫⁻ u, ∫⁻ t, ENNReal.ofReal (t * Real.exp (-(t * u)) * (1 - Real.cos u)) ∂μ ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h1mc : 0 ≤ 1 - Real.cos u := sub_nonneg.mpr (Real.cos_le_one u)
    have hstep :
        ENNReal.ofReal ((1 - Real.cos u) / u ^ 2) =
          ENNReal.ofReal (1 - Real.cos u) * ENNReal.ofReal (1 / u ^ 2) := by
      rw [← ENNReal.ofReal_mul h1mc]
      congr 1
      exact div_eq_mul_one_div _ _
    rw [hstep, ← lintegral_Ioi_mul_exp_neg_mul hu, ← lintegral_const_mul]
    · refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← ENNReal.ofReal_mul h1mc]
      congr 1
      ring
    · exact ENNReal.measurable_ofReal.comp
        (measurable_id.mul (Real.measurable_exp.comp (measurable_id.mul_const u).neg))
  have hmeas : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.2 * Real.exp (-(p.2 * p.1)) * (1 - Real.cos p.1))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine (measurable_snd.mul
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg)).mul ?_
    exact measurable_const.sub (Real.measurable_cos.comp measurable_fst)
  have hswap :
      (∫⁻ u, ∫⁻ t, ENNReal.ofReal (t * Real.exp (-(t * u)) * (1 - Real.cos u)) ∂μ ∂μ) =
        ∫⁻ t, ∫⁻ u, ENNReal.ofReal (t * Real.exp (-(t * u)) * (1 - Real.cos u)) ∂μ ∂μ :=
    lintegral_lintegral_swap hmeas.aemeasurable
  have heval :
      (∫⁻ t, ∫⁻ u, ENNReal.ofReal (t * Real.exp (-(t * u)) * (1 - Real.cos u)) ∂μ ∂μ) =
        ∫⁻ t, ENNReal.ofReal (1 / (1 + t ^ 2)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact lintegral_Ioi_mul_exp_neg_mul_one_sub_cos ht
  exact hrewrite.trans (hswap.trans (heval.trans lintegral_Ioi_inv_one_add_sq))

private lemma lintegral_fejerDensity_one :
    ∫⁻ u : ℝ, ENNReal.ofReal (fejerDensity 1 u) = ENNReal.ofReal 1 := by
  have hIoi :
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (fejerDensity 1 u) = ENNReal.ofReal (1 / 2) := by
    have hcongr :
        (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (fejerDensity 1 u)) =
          ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal Real.pi⁻¹ * ENNReal.ofReal ((1 - Real.cos u) / u ^ 2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      rw [fejerDensity, ite_eq_right hu0, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
      congr 1
      ring_nf
    have hmeas_q : Measurable (fun u : ℝ => ENNReal.ofReal ((1 - Real.cos u) / u ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.sub Real.measurable_cos).div (measurable_id.pow_const 2))
    rw [hcongr, lintegral_const_mul _ hmeas_q,
      lintegral_Ioi_one_sub_cos_div_sq, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
    congr 1
    field_simp [Real.pi_pos.ne']
  have hIio :
      ∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (fejerDensity 1 u) = ENNReal.ofReal (1 / 2) := by
    have hmeas_f : Measurable (fun u : ℝ => ENNReal.ofReal (fejerDensity 1 u)) := by
      refine ENNReal.measurable_ofReal.comp ?_
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      exact (measurable_const.sub
        (Real.measurable_cos.comp (measurable_const.mul measurable_id))).div
        (measurable_const.mul (measurable_id.pow_const 2))
    have hmap : Measure.map Neg.neg (volume : Measure ℝ) = volume :=
      Measure.map_neg_eq_self volume
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext x; simp
    have hsymm :
        (∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (fejerDensity 1 u)) =
          ∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (fejerDensity 1 u) := by
      conv_lhs => rw [← hmap]
      rw [setLIntegral_map measurableSet_Ioi hmeas_f measurable_neg, hpre]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
      have hu0 : u ≠ 0 := ne_of_lt hu
      have hnu0 : -u ≠ 0 := neg_ne_zero.mpr hu0
      simp [fejerDensity, hu0, hnu0, Real.cos_neg]
    rw [← hsymm, hIoi]
  have hcompl :
      (∫⁻ u : ℝ, ENNReal.ofReal (fejerDensity 1 u)) =
        ∫⁻ u in ({(0 : ℝ)}ᶜ : Set ℝ), ENNReal.ofReal (fejerDensity 1 u) := by
    rw [restrict_compl_singleton]
  rw [hcompl, ← Set.Iio_union_Ioi, lintegral_union measurableSet_Ioi Set.Iio_disjoint_Ioi_same,
    hIio, hIoi, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The Fejér smoothing density is a probability density on `ℝ` for every `T > 0`. -/
lemma integral_fejerDensity {T : ℝ} (hT : 0 < T) :
    ∫ y : ℝ, fejerDensity T y = 1 := by
  have hscale : ∀ y : ℝ, fejerDensity T y = T * fejerDensity 1 (T * y) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      simp [fejerDensity]
      ring
    · have hTy : T * y ≠ 0 := mul_ne_zero hT.ne' hy
      simp only [fejerDensity, ite_eq_right hy, ite_eq_right hTy, one_mul]
      field_simp [hT.ne', hy, Real.pi_pos.ne']
  have h1 : ∫ u : ℝ, fejerDensity 1 u = 1 := by
    have hmeas : Measurable (fejerDensity 1) := by
      refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
      exact (measurable_const.sub
        (Real.measurable_cos.comp (measurable_const.mul measurable_id))).div
        (measurable_const.mul (measurable_id.pow_const 2))
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fejerDensity_nonneg one_pos))
      hmeas.aestronglyMeasurable, lintegral_fejerDensity_one, ENNReal.toReal_ofReal zero_le_one]
  calc
    ∫ y : ℝ, fejerDensity T y
      = ∫ y : ℝ, T * fejerDensity 1 (T * y) := by simp_rw [hscale]
    _ = T * ∫ y : ℝ, fejerDensity 1 (T * y) := integral_const_mul T _
    _ = T * (|T⁻¹| * ∫ u : ℝ, fejerDensity 1 u) := by
          rw [Measure.integral_comp_mul_left (fejerDensity 1) T]
          rfl
    _ = 1 := by
          rw [h1, mul_one, abs_of_pos (inv_pos.mpr hT), mul_inv_cancel₀ hT.ne']

/-- Tail integral bound for the Fejér smoothing density:
for `T > 0` and `a > 0`, `∫_{|y| ≥ a} fejerDensity T y ≤ 4 / (π * T * a)`. -/
lemma setIntegral_fejerDensity_tail_le {T a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    ∫ y in {y : ℝ | a ≤ |y|}, fejerDensity T y ≤ 4 / (Real.pi * T * a) := by
  let g : ℝ → ℝ := fun y => 2 / (Real.pi * T * y ^ 2)
  have h_rpow_int : IntegrableOn (fun y : ℝ => y ^ (-2 : ℝ)) (Set.Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have h_rpow_val : ∫ y in Set.Ioi a, y ^ (-2 : ℝ) = a⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
    norm_num
    rw [Real.rpow_neg_one]
  have h_eq : Set.EqOn g (fun y : ℝ => (2 / (Real.pi * T)) * y ^ (-2 : ℝ)) (Set.Ioi a) := by
    intro y hy
    have hy0 : 0 < y := lt_trans ha hy
    simp only [g]
    rw [Real.rpow_neg hy0.le, Real.rpow_two]
    ring
  have hg_Ioi : IntegrableOn g (Set.Ioi a) :=
    IntegrableOn.congr_fun (h_rpow_int.const_mul (2 / (Real.pi * T))) h_eq.symm measurableSet_Ioi
  have hg_Ioi_val : ∫ y in Set.Ioi a, g y = 2 / (Real.pi * T * a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul, h_rpow_val]
    ring
  have hg_Ici : IntegrableOn g (Set.Ici a) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hg_Ioi
  have hg_Ici_val : ∫ y in Set.Ici a, g y = 2 / (Real.pi * T * a) := by
    rw [integral_Ici_eq_integral_Ioi, hg_Ioi_val]
  have h_ind : (fun y => (Set.Iic (-a)).indicator g (-y)) = (Set.Ici a).indicator g := by
    ext y
    by_cases hy : a ≤ y
    · have hy' : -y ≤ -a := by linarith
      simp [Set.indicator, hy, hy', g]
    · have hy' : ¬ (-y ≤ -a) := by linarith
      simp [Set.indicator, hy, hy']
  have hg_Iic : IntegrableOn g (Set.Iic (-a)) := by
    rw [← integrable_indicator_iff measurableSet_Iic]
    have h_comp : Integrable (fun y => (Set.Iic (-a)).indicator g (-y)) := by
      rw [h_ind, integrable_indicator_iff measurableSet_Ici]
      exact hg_Ici
    simpa using h_comp.comp_neg
  have hg_Iic_val : ∫ y in Set.Iic (-a), g y = 2 / (Real.pi * T * a) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_neg_eq_self, h_ind,
      integral_indicator measurableSet_Ici, hg_Ici_val]
  have h_set : {y : ℝ | a ≤ |y|} = Set.Iic (-a) ∪ Set.Ici a := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs, le_neg]
    tauto
  have h_meas_set : MeasurableSet {y : ℝ | a ≤ |y|} := by
    rw [h_set]
    exact measurableSet_Iic.union measurableSet_Ici
  have h_disj : Disjoint (Set.Iic (-a)) (Set.Ici a) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    simp only [Set.mem_Iic, Set.mem_Ici] at hy1 hy2
    linarith
  have hg_tail : IntegrableOn g {y : ℝ | a ≤ |y|} := by
    rw [h_set]
    exact hg_Iic.union hg_Ici
  have hg_tail_val : ∫ y in {y : ℝ | a ≤ |y|}, g y = 4 / (Real.pi * T * a) := by
    rw [h_set, setIntegral_union h_disj measurableSet_Ici hg_Iic hg_Ici, hg_Iic_val, hg_Ici_val]
    ring
  have h_meas : Measurable (fejerDensity T) := by
    unfold fejerDensity
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have h_le : ∀ y ∈ {y : ℝ | a ≤ |y|}, fejerDensity T y ≤ g y := by
    intro y hy
    have hy0 : y ≠ 0 := abs_pos.mp (lt_of_lt_of_le ha hy)
    simp only [fejerDensity, hy0, ↓reduceIte, g]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (T * y)]) (by positivity)
  have hf_tail : IntegrableOn (fejerDensity T) {y : ℝ | a ≤ |y|} := by
    refine hg_tail.mono' h_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem h_meas_set] with y hy
    rw [Real.norm_of_nonneg (fejerDensity_nonneg hT y)]
    exact h_le y hy
  calc
    ∫ y in {y : ℝ | a ≤ |y|}, fejerDensity T y ≤ ∫ y in {y : ℝ | a ≤ |y|}, g y :=
      setIntegral_mono_on hf_tail hg_tail h_meas_set h_le
    _ = 4 / (Real.pi * T * a) := hg_tail_val

/-- Fourier representation of the Fejér smoothing density: for `T > 0` and `y : ℝ`,
`fejerDensity T y` equals `(1 / (2π)) ∫_{-T}^T (1 - |t| / T) exp (-i t y) dt`. -/
lemma fejerDensity_eq_fourierIntegral {T : ℝ} (hT : 0 < T) (y : ℝ) :
    (fejerDensity T y : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t in Set.Icc (-T) T,
          ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * (y : ℂ) * Complex.I) := by
  let f : ℝ → ℂ := fun t =>
    ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * (y : ℂ) * Complex.I)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hIcc :
      (∫ t in Set.Icc (-T) T, f t) =
        ∫ t in (0 : ℝ)..T, (((1 - t / T) * (2 * Real.cos (t * y)) : ℝ) : ℂ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-T) 0) (hf.intervalIntegrable 0 T)]
    have hneg : (∫ t in (-T)..0, f t) = ∫ t in (0 : ℝ)..T, f (-t) := by
      simp
    have hf_neg : Continuous (fun t => f (-t)) := hf.comp continuous_neg
    rw [hneg, ← intervalIntegral.integral_add
      (hf_neg.intervalIntegrable 0 T) (hf.intervalIntegrable 0 T)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have ht0 : 0 ≤ t := ht.1
    simp only [f, abs_neg, abs_of_nonneg ht0]
    have hexp :
        Complex.exp (-((-t : ℝ) : ℂ) * (y : ℂ) * Complex.I) +
          Complex.exp (-(t : ℂ) * (y : ℂ) * Complex.I) =
        ((2 * Real.cos (t * y) : ℝ) : ℂ) := by
      have h1 : -((-t : ℝ) : ℂ) * (y : ℂ) * Complex.I = ((t * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : -(t : ℂ) * (y : ℂ) * Complex.I = -((t * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2]
      push_cast
      rw [Complex.cos]
      ring
    rw [← mul_add, hexp]
    push_cast
    ring
  change (fejerDensity T y : ℂ) = (1 / (2 * Real.pi) : ℂ) * ∫ t in Set.Icc (-T) T, f t
  rw [hIcc, intervalIntegral.integral_ofReal]
  have hreal :
      fejerDensity T y =
        (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..T, (1 - t / T) * (2 * Real.cos (t * y)) := by
    by_cases hy : y = 0
    · subst hy
      simp only [fejerDensity, ↓reduceIte, mul_zero, Real.cos_zero, mul_one]
      let F : ℝ → ℝ := fun t => 2 * t - t ^ 2 / T
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F ((1 - t / T) * 2) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul 2
        have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / T) (2 * t / T) t := by
          simpa [pow_one] using (hasDerivAt_pow 2 t).div_const T
        convert h1.sub h2 using 1
        ring
      have hint : IntervalIntegrable (fun t : ℝ => (1 - t / T) * 2) volume 0 T :=
        (by fun_prop : Continuous _).intervalIntegrable 0 T
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [F]
      field_simp [hT.ne', Real.pi_pos.ne']
      ring
    · simp only [fejerDensity, ite_eq_right hy]
      let F : ℝ → ℝ := fun t =>
        2 * ((1 - t / T) * Real.sin (t * y) / y - Real.cos (t * y) / (T * y ^ 2))
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt F ((1 - t / T) * (2 * Real.cos (t * y))) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => 1 - x / T) (-(1 / T)) t := by
          have := ((hasDerivAt_id t).div_const T).const_sub 1
          simpa using this
        have h2 : HasDerivAt (fun x : ℝ => Real.sin (x * y)) (Real.cos (t * y) * y) t := by
          simpa using ((hasDerivAt_id t).mul_const y).sin
        have h3 : HasDerivAt (fun x : ℝ => Real.cos (x * y)) (-Real.sin (t * y) * y) t := by
          simpa using ((hasDerivAt_id t).mul_const y).cos
        have h4 := (((h1.mul h2).div_const y).sub (h3.div_const (T * y ^ 2))).const_mul 2
        convert h4 using 1
        field_simp [hT.ne', hy]
        ring
      have hint :
          IntervalIntegrable (fun t : ℝ => (1 - t / T) * (2 * Real.cos (t * y))) volume 0 T :=
        (by fun_prop : Continuous _).intervalIntegrable 0 T
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [F, zero_div, sub_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero]
      field_simp [hT.ne', hy, Real.pi_pos.ne']
      ring
  rw [hreal]
  push_cast
  rfl

/-- Exact Fourier representation of the increment of the Fejér-smoothed CDF difference
between `a` and `z` (for `a ≤ z`). -/
lemma integral_cdf_sub_gaussianReal_diff_mul_fejerDensity
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T)
    (_hint : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / t) (Set.Ioc 0 T))
    {a z : ℝ} (haz : a ≤ z) :
    (((∫ y : ℝ, (cdf μ (z - y) - cdf (gaussianReal 0 1) (z - y)) * fejerDensity T y) -
      (∫ y : ℝ, (cdf μ (a - y) - cdf (gaussianReal 0 1) (a - y)) * fejerDensity T y) : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t in Set.Icc (-T) T,
          ((1 - |t| / T : ℝ) : ℂ) *
            ((Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) -
              Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)) /
              (-(t : ℂ) * Complex.I)) *
            (charFun μ t - charFun (gaussianReal 0 1) t) := by
  have hfejer_meas : Measurable (fejerDensity T) := by
    unfold fejerDensity
    exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  have hfejer_int : Integrable (fejerDensity T) := by
    by_contra h
    have h1 := integral_fejerDensity hT
    rw [integral_undef h] at h1
    norm_num at h1
  let K : ℝ → ℂ := fun t =>
    ((1 - |t| / T : ℝ) : ℂ) *
      ((Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) -
        Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)) /
        (-(t : ℂ) * Complex.I))
  have hK_meas : Measurable K := by
    unfold K
    fun_prop
  have hexp_int : ∀ (t : ℝ) (u v : ℝ), t ≠ 0 → u ≤ v →
      ∫ y in Set.Ioc u v, Complex.exp (-(t : ℂ) * (y : ℂ) * Complex.I) =
        (Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I) -
          Complex.exp (-(t : ℂ) * (u : ℂ) * Complex.I)) / (-(t : ℂ) * Complex.I) := by
    intro t u v ht huv
    rw [← intervalIntegral.integral_of_le huv]
    have hti : -(t : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht)) Complex.I_ne_zero
    have hderiv : ∀ y ∈ Set.uIcc u v,
        HasDerivAt
          (fun w : ℝ => Complex.exp (-(t : ℂ) * (w : ℂ) * Complex.I) / (-(t : ℂ) * Complex.I))
          (Complex.exp (-(t : ℂ) * (y : ℂ) * Complex.I)) y := by
      intro y _
      have h1 : HasDerivAt (fun w : ℝ => -(t : ℂ) * (w : ℂ) * Complex.I)
          (-(t : ℂ) * Complex.I) y := by
        have hcoe : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (hcoe.const_mul (-(t : ℂ))).mul_const Complex.I
      have h2 := (h1.cexp).div_const (-(t : ℂ) * Complex.I)
      convert h2 using 1
      exact (mul_div_cancel_right₀ _ hti).symm
    have hcont : Continuous (fun w : ℝ => Complex.exp (-(t : ℂ) * (w : ℂ) * Complex.I)) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v),
      sub_div]
  have hnorm_cexp : ∀ (r : ℝ), ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 := by
    intro r
    exact Complex.norm_exp_ofReal_mul_I r
  have hK_bound : ∀ t ∈ Set.Icc (-T) T, ‖K t‖ ≤ z - a := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp [K, sub_nonneg.mpr haz]
    · have h1 : ‖((1 - |t| / T : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        have habs : |t| ≤ T := abs_le.mpr ht
        have hdiv0 : 0 ≤ |t| / T := div_nonneg (abs_nonneg t) hT.le
        have hdiv1 : |t| / T ≤ 1 := (div_le_one hT).mpr habs
        constructor <;> linarith
      have h2 : ‖(Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) -
          Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)) / (-(t : ℂ) * Complex.I)‖ ≤ z - a := by
        rw [← hexp_int t a z ht0 haz, ← intervalIntegral.integral_of_le haz]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := a) (b := z)
          (f := fun y : ℝ => Complex.exp (-(t : ℂ) * (y : ℂ) * Complex.I)) (by
            intro y _
            have harg : -(t : ℂ) * (y : ℂ) * Complex.I = ((-(t * y) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [harg, hnorm_cexp])
        simpa [abs_of_nonneg (sub_nonneg.mpr haz)] using hle
      calc ‖K t‖
          = ‖((1 - |t| / T : ℝ) : ℂ)‖ *
              ‖(Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) -
                Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)) / (-(t : ℂ) * Complex.I)‖ :=
            norm_mul _ _
        _ ≤ 1 * (z - a) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = z - a := one_mul _
  have hinner : ∀ x : ℝ,
      ((∫ y in Set.Ioc (a - x) (z - x), fejerDensity T y : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t in Set.Icc (-T) T, K t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
    intro x
    have hcast : ((∫ y in Set.Ioc (a - x) (z - x), fejerDensity T y : ℝ) : ℂ) =
        ∫ y in Set.Ioc (a - x) (z - x), (fejerDensity T y : ℂ) := by
      simpa [Complex.ofRealLI_apply] using
        (Complex.ofRealLI.integral_comp_comm (μ := volume.restrict (Set.Ioc (a - x) (z - x)))
          (fejerDensity T)).symm
    rw [hcast]
    have hrew : (∫ y in Set.Ioc (a - x) (z - x), (fejerDensity T y : ℂ)) =
        (1 / (2 * Real.pi) : ℂ) *
          ∫ y in Set.Ioc (a - x) (z - x),
            ∫ t in Set.Icc (-T) T,
              ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * (y : ℂ) * Complex.I) := by
      simp_rw [fejerDensity_eq_fourierIntegral hT, integral_const_mul]
    rw [hrew]
    congr 1
    let μ₁ : Measure ℝ := volume.restrict (Set.Ioc (a - x) (z - x))
    let μ₂ : Measure ℝ := volume.restrict (Set.Icc (-T) T)
    have hfin₁ : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, Real.volume_Ioc]⟩
    have hfin₂ : IsFiniteMeasure μ₂ := ⟨by simp [μ₂, Real.volume_Icc]⟩
    have hint_prod : Integrable
        (Function.uncurry fun y t : ℝ =>
          ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * (y : ℂ) * Complex.I))
        (μ₁.prod μ₂) := by
      have hmeas : AEStronglyMeasurable
          (Function.uncurry fun y t : ℝ =>
            ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * (y : ℂ) * Complex.I))
          (μ₁.prod μ₂) := by
        have hcont : Continuous (fun p : ℝ × ℝ =>
            ((1 - |p.2| / T : ℝ) : ℂ) * Complex.exp (-(p.2 : ℂ) * (p.1 : ℂ) * Complex.I)) := by
          fun_prop
        exact hcont.aestronglyMeasurable
      refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas ?_
      have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂), p.2 ∈ Set.Icc (-T) T := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)]
        filter_upwards with _
        exact ae_restrict_mem measurableSet_Icc
      filter_upwards [hmem] with p hp
      simp only [Function.uncurry, norm_mul]
      have h1 : ‖((1 - |p.2| / T : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        have habs : |p.2| ≤ T := abs_le.mpr hp
        have hdiv0 : 0 ≤ |p.2| / T := div_nonneg (abs_nonneg p.2) hT.le
        have hdiv1 : |p.2| / T ≤ 1 := (div_le_one hT).mpr habs
        constructor <;> linarith
      have h2 : ‖Complex.exp (-(p.2 : ℂ) * (p.1 : ℂ) * Complex.I)‖ = 1 := by
        have harg : -(p.2 : ℂ) * (p.1 : ℂ) * Complex.I = ((-(p.2 * p.1) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, hnorm_cexp]
      rw [h2, mul_one]
      exact h1
    rw [integral_integral_swap hint_prod]
    have hae : ∀ᵐ t : ℝ ∂μ₂, t ≠ 0 := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp
    refine integral_congr_ae ?_
    filter_upwards [hae] with t ht
    rw [integral_const_mul, hexp_int t (a - x) (z - x) ht (by linarith)]
    simp only [K]
    have hz : Complex.exp (-(t : ℂ) * ((z - x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have ha : Complex.exp (-(t : ℂ) * ((a - x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hz, ha]
    ring
  have hsingle : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (((∫ y : ℝ, (cdf ρ (z - y) - cdf ρ (a - y)) * fejerDensity T y : ℝ) : ℂ)) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t in Set.Icc (-T) T, K t * charFun ρ t := by
    intro ρ _
    let S : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Ioc a z
    have hS : MeasurableSet S := measurableSet_Ioc.preimage (measurable_fst.add measurable_snd)
    let F : ℝ × ℝ → ℝ := S.indicator (fun p => fejerDensity T p.1)
    have hF_meas : Measurable F := (hfejer_meas.comp measurable_fst).indicator hS
    have hF_int : Integrable F (volume.prod ρ) := by
      have hdom : Integrable (fun p : ℝ × ℝ => fejerDensity T p.1) (volume.prod ρ) := by
        simpa using hfejer_int.mul_prod (integrable_const (1 : ℝ) (μ := ρ))
      refine hdom.mono' hF_meas.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun p => ?_
      simp only [F, Real.norm_eq_abs]
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp, abs_of_nonneg (fejerDensity_nonneg hT p.1)]
      · rw [Set.indicator_of_notMem hp, abs_zero]
        exact fejerDensity_nonneg hT p.1
    have hfub1 :
        (∫ y : ℝ, (cdf ρ (z - y) - cdf ρ (a - y)) * fejerDensity T y) =
          ∫ x : ℝ, (∫ y in Set.Ioc (a - x) (z - x), fejerDensity T y) ∂ρ := by
      have hlhs : ∀ y : ℝ,
          (cdf ρ (z - y) - cdf ρ (a - y)) * fejerDensity T y = ∫ x : ℝ, F (y, x) ∂ρ := by
        intro y
        have hsub : cdf ρ (z - y) - cdf ρ (a - y) = ρ.real (Set.Ioc (a - y) (z - y)) := by
          rw [cdf_eq_real, cdf_eq_real]
          have hunion : ρ.real (Set.Iic (z - y)) =
              ρ.real (Set.Iic (a - y)) + ρ.real (Set.Ioc (a - y) (z - y)) := by
            rw [← Set.Iic_union_Ioc_eq_Iic (sub_le_sub_right haz y),
              measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
          linarith
        rw [hsub, ← integral_indicator_one measurableSet_Ioc, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Set.Ioc (a - y) (z - y)
        · have hmem : (y, x) ∈ S := by
            simp only [S, Set.mem_preimage, Set.mem_Ioc] at hx ⊢
            constructor <;> linarith
          simp [F, hx, hmem]
        · have hmem : (y, x) ∉ S := by
            simp only [S, Set.mem_preimage, Set.mem_Ioc] at hx ⊢
            intro h
            exact hx ⟨by linarith, by linarith⟩
          simp [F, hx, hmem]
      have hrhs : ∀ x : ℝ,
          (∫ y in Set.Ioc (a - x) (z - x), fejerDensity T y) = ∫ y : ℝ, F (y, x) := by
        intro x
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Set.Ioc (a - x) (z - x)
        · have hmem : (y, x) ∈ S := by
            simp only [S, Set.mem_preimage, Set.mem_Ioc] at hy ⊢
            constructor <;> linarith
          simp [F, hy, hmem]
        · have hmem : (y, x) ∉ S := by
            simp only [S, Set.mem_preimage, Set.mem_Ioc] at hy ⊢
            intro h
            exact hy ⟨by linarith, by linarith⟩
          simp [F, hy, hmem]
      simp_rw [hlhs, hrhs]
      exact (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
    rw [hfub1]
    have hcast : ((∫ x : ℝ, (∫ y in Set.Ioc (a - x) (z - x), fejerDensity T y) ∂ρ : ℝ) : ℂ) =
        ∫ x : ℝ, ((∫ y in Set.Ioc (a - x) (z - x), fejerDensity T y : ℝ) : ℂ) ∂ρ := by
      simpa [Complex.ofRealLI_apply] using
        (Complex.ofRealLI.integral_comp_comm (μ := ρ)
          (fun x : ℝ => ∫ y in Set.Ioc (a - x) (z - x), fejerDensity T y)).symm
    rw [hcast]
    simp_rw [hinner, integral_const_mul]
    congr 1
    let μ₂ : Measure ℝ := volume.restrict (Set.Icc (-T) T)
    have hfin₂ : IsFiniteMeasure μ₂ := ⟨by simp [μ₂, Real.volume_Icc]⟩
    have hint_prod2 : Integrable
        (Function.uncurry fun x t : ℝ => K t * Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
        (ρ.prod μ₂) := by
      have hmeas : Measurable
          (fun p : ℝ × ℝ => K p.2 * Complex.exp ((p.2 : ℂ) * (p.1 : ℂ) * Complex.I)) :=
        (hK_meas.comp measurable_snd).mul (by fun_prop)
      refine Integrable.mono' (integrable_const (z - a)) hmeas.aestronglyMeasurable ?_
      have hmem : ∀ᵐ p : ℝ × ℝ ∂(ρ.prod μ₂), p.2 ∈ Set.Icc (-T) T := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)]
        filter_upwards with _
        exact ae_restrict_mem measurableSet_Icc
      filter_upwards [hmem] with p hp
      simp only [Function.uncurry, norm_mul]
      have h2 : ‖Complex.exp ((p.2 : ℂ) * (p.1 : ℂ) * Complex.I)‖ = 1 := by
        have harg : (p.2 : ℂ) * (p.1 : ℂ) * Complex.I = ((p.2 * p.1 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, hnorm_cexp]
      rw [h2, mul_one]
      exact hK_bound p.2 hp
    rw [integral_integral_swap hint_prod2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [integral_const_mul, charFun_apply_real]
  have hint_cdf_fejer : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (c : ℝ),
      Integrable (fun y : ℝ => cdf ρ (c - y) * fejerDensity T y) := by
    intro ρ _ c
    have hmeas : Measurable (fun y : ℝ => cdf ρ (c - y) * fejerDensity T y) :=
      ((cdf ρ).mono.measurable.comp (measurable_const.sub measurable_id)).mul hfejer_meas
    refine hfejer_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cdf_nonneg ρ (c - y)),
      abs_of_nonneg (fejerDensity_nonneg hT y)]
    exact mul_le_of_le_one_left (fejerDensity_nonneg hT y) (cdf_le_one ρ (c - y))
  have hlhs_split :
      (∫ y : ℝ, (cdf μ (z - y) - cdf (gaussianReal 0 1) (z - y)) * fejerDensity T y) -
        (∫ y : ℝ, (cdf μ (a - y) - cdf (gaussianReal 0 1) (a - y)) * fejerDensity T y) =
      (∫ y : ℝ, (cdf μ (z - y) - cdf μ (a - y)) * fejerDensity T y) -
        (∫ y : ℝ, (cdf (gaussianReal 0 1) (z - y) - cdf (gaussianReal 0 1) (a - y)) *
          fejerDensity T y) := by
    simp_rw [sub_mul]
    rw [integral_sub (hint_cdf_fejer μ z) (hint_cdf_fejer (gaussianReal 0 1) z),
      integral_sub (hint_cdf_fejer μ a) (hint_cdf_fejer (gaussianReal 0 1) a),
      integral_sub (hint_cdf_fejer μ z) (hint_cdf_fejer μ a),
      integral_sub (hint_cdf_fejer (gaussianReal 0 1) z) (hint_cdf_fejer (gaussianReal 0 1) a)]
    ring
  rw [hlhs_split, Complex.ofReal_sub, hsingle μ, hsingle (gaussianReal 0 1), ← mul_sub]
  congr 1
  have hint_K_charFun : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      IntegrableOn (fun t : ℝ => K t * charFun ρ t) (Set.Icc (-T) T) := by
    intro ρ _
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (-T) T)) := ⟨by simp [Real.volume_Icc]⟩
    have hmeas : Measurable (fun t : ℝ => K t * charFun ρ t) :=
      hK_meas.mul (stronglyMeasurable_charFun.measurable)
    refine Integrable.mono' (integrable_const (z - a)) hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul]
    calc ‖K t‖ * ‖charFun ρ t‖
        ≤ (z - a) * 1 := mul_le_mul (hK_bound t ht) (norm_charFun_le_one t) (norm_nonneg _)
          (sub_nonneg.mpr haz)
      _ = z - a := mul_one _
  rw [← integral_sub (hint_K_charFun μ) (hint_K_charFun (gaussianReal 0 1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [K]
  ring

/-- Fourier bound on the Fejér-smoothed CDF difference against `gaussianReal 0 1`:
for any `T > 0`, `z : ℝ`, and probability measure `μ` with integrable
`(‖φ_μ(t) - φ_N(t)‖ / t)` on `(0, T]`,
`|∫ y, (cdf μ (z - y) - cdf (gaussianReal 0 1) (z - y)) * fejerDensity T y| ≤
  (1 / π) * ∫ t in (0, T], ‖φ_μ(t) - φ_N(t)‖ / t`. -/
lemma abs_integral_cdf_sub_gaussianReal_mul_fejerDensity_le
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn
      (fun t : ℝ ↦ ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / t) (Set.Ioc 0 T))
    (z : ℝ) :
    |∫ y : ℝ, (cdf μ (z - y) - cdf (gaussianReal 0 1) (z - y)) * fejerDensity T y| ≤
      (1 / Real.pi) *
        ∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / t := by
  let γ : Measure ℝ := gaussianReal 0 1
  let F : ℝ → ℝ := fun x ↦
    ∫ y : ℝ, (cdf μ (x - y) - cdf γ (x - y)) * fejerDensity T y
  let q : ℝ → ℝ := fun t ↦ ‖charFun μ t - charFun γ t‖ / |t|
  let h : ℝ → ℂ := fun t ↦
    ((1 - |t| / T : ℝ) : ℂ) * (charFun μ t - charFun γ t) / (-(t : ℂ) * Complex.I)
  let G : ℝ → ℂ := fun a ↦
    ∫ t in Set.Icc (-T) T, h t * Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)
  have hfejer_int : Integrable (fejerDensity T) := by
    by_contra hnot
    have h1 := integral_fejerDensity hT
    rw [integral_undef hnot] at h1
    norm_num at h1
  have hq_even : ∀ t : ℝ, q (-t) = q t := by
    intro t
    simp only [q, abs_neg, charFun_neg]
    rw [← map_sub (starRingEnd ℂ), Complex.norm_conj]
  have hq_Ioc : IntegrableOn q (Set.Ioc 0 T) :=
    hint.congr_fun (fun t ht ↦ by simp [q, γ, abs_of_pos ht.1]) measurableSet_Ioc
  have hq_Ioc_eq : ∫ t in Set.Ioc 0 T, q t =
      ∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun γ t‖ / t :=
    setIntegral_congr_fun measurableSet_Ioc (fun t ht ↦ by simp [q, γ, abs_of_pos ht.1])
  have hq_ind : (fun t ↦ (Set.Ico (-T) 0).indicator q (-t)) = (Set.Ioc 0 T).indicator q := by
    ext t
    by_cases ht : t ∈ Set.Ioc 0 T
    · have ht' : -t ∈ Set.Ico (-T) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simp [Set.indicator, ht, ht', hq_even]
    · have ht' : -t ∉ Set.Ico (-T) 0 := by
        intro hmem
        exact ht ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      simp [Set.indicator, ht, ht']
  have hq_Ico : IntegrableOn q (Set.Ico (-T) 0) := by
    rw [← integrable_indicator_iff measurableSet_Ico]
    have hcomp : Integrable (fun t ↦ (Set.Ico (-T) 0).indicator q (-t)) := by
      rw [hq_ind, integrable_indicator_iff measurableSet_Ioc]
      exact hq_Ioc
    simpa using hcomp.comp_neg
  have hq_Ico_val : ∫ t in Set.Ico (-T) 0, q t = ∫ t in Set.Ioc 0 T, q t := by
    rw [← integral_indicator measurableSet_Ico, ← integral_neg_eq_self, hq_ind,
      integral_indicator measurableSet_Ioc]
  have hq_Icc0 : IntegrableOn q (Set.Icc 0 T) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hq_Ioc
  have hq_Icc0_val : ∫ t in Set.Icc 0 T, q t = ∫ t in Set.Ioc 0 T, q t := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have h_union : Set.Icc (-T) T = Set.Ico (-T) 0 ∪ Set.Icc 0 T := by
    ext t
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
    constructor
    · intro ⟨h1, h2⟩
      by_cases h0 : t < 0
      · exact Or.inl ⟨h1, h0⟩
      · exact Or.inr ⟨not_lt.mp h0, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, le_trans h2.le hT.le⟩
      · exact ⟨le_trans (neg_nonpos.mpr hT.le) h1, h2⟩
  have h_disj : Disjoint (Set.Ico (-T) 0) (Set.Icc 0 T) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    linarith [ht1.2, ht2.1]
  have hq_Icc : IntegrableOn q (Set.Icc (-T) T) := by
    rw [h_union]
    exact hq_Ico.union hq_Icc0
  have hq_Icc_val : ∫ t in Set.Icc (-T) T, q t =
      2 * ∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun γ t‖ / t := by
    rw [h_union, setIntegral_union h_disj measurableSet_Icc hq_Ico hq_Icc0,
      hq_Ico_val, hq_Icc0_val, hq_Ioc_eq]
    ring
  have hh_meas : Measurable h := by
    refine Measurable.div ?_ ?_
    · refine Measurable.mul ?_ ?_
      · exact Complex.measurable_ofReal.comp
          (measurable_const.sub (continuous_abs.measurable.div_const T))
      · exact stronglyMeasurable_charFun.measurable.sub stronglyMeasurable_charFun.measurable
    · exact (Complex.measurable_ofReal.neg).mul measurable_const
  have hh_norm_le : ∀ t ∈ Set.Icc (-T) T, ‖h t‖ ≤ q t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp [h, q]
    · have habs : |t| ≤ T := abs_le.mpr ht
      have h1 : 0 ≤ 1 - |t| / T := by
        have : |t| / T ≤ 1 := (div_le_one hT).mpr habs
        linarith
      have h2 : 1 - |t| / T ≤ 1 := by
        have : 0 ≤ |t| / T := div_nonneg (abs_nonneg t) hT.le
        linarith
      simp only [h, q, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_neg, Complex.norm_I, mul_one, abs_of_nonneg h1]
      calc (1 - |t| / T) * ‖charFun μ t - charFun γ t‖ / |t|
          ≤ 1 * ‖charFun μ t - charFun γ t‖ / |t| := by gcongr
        _ = ‖charFun μ t - charFun γ t‖ / |t| := by ring
  have hh_int : IntegrableOn h (Set.Icc (-T) T) := by
    refine hq_Icc.mono' hh_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hh_norm_le t ht
  have hnorm_exp : ∀ t a : ℝ, ‖Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)‖ = 1 := by
    intro t a
    have heq : -(t : ℂ) * (a : ℂ) * Complex.I = ((-(t * a) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hh_exp_int : ∀ a : ℝ,
      IntegrableOn (fun t : ℝ ↦ h t * Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I))
        (Set.Icc (-T) T) := by
    intro a
    refine hh_int.norm.mono' ?_ ?_
    · refine hh_meas.aestronglyMeasurable.mul ?_
      exact (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.neg).mul continuous_const).mul
          continuous_const)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t ↦ by rw [norm_mul, hnorm_exp, mul_one]
  have hdiff : ∀ a : ℝ, a ≤ z →
      (F z : ℂ) - (1 / (2 * Real.pi) : ℂ) * G z =
        (F a : ℂ) - (1 / (2 * Real.pi) : ℂ) * G a := by
    intro a haz
    have hkey := integral_cdf_sub_gaussianReal_diff_mul_fejerDensity μ hT hint haz
    have hcongr :
        (∫ t in Set.Icc (-T) T,
          ((1 - |t| / T : ℝ) : ℂ) *
            ((Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I) -
              Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)) /
              (-(t : ℂ) * Complex.I)) *
            (charFun μ t - charFun γ t)) =
        G z - G a := by
      rw [← integral_sub (hh_exp_int z) (hh_exp_int a)]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      simp only [h]
      ring
    rw [hcongr] at hkey
    push_cast at hkey
    linear_combination hkey
  have hG_cont : Continuous G := by
    refine continuous_of_dominated (bound := fun t ↦ ‖h t‖) ?_ ?_ hh_int.norm ?_
    · intro a
      refine hh_meas.aestronglyMeasurable.mul ?_
      exact (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.neg).mul continuous_const).mul
          continuous_const)).aestronglyMeasurable
    · intro a
      exact Filter.Eventually.of_forall fun t ↦ by rw [norm_mul, hnorm_exp, mul_one]
    · exact Filter.Eventually.of_forall fun t ↦
        continuous_const.mul (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hF_tendsto : Filter.Tendsto F Filter.atBot (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _y : ℝ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fejerDensity T) ?_ ?_ hfejer_int ?_
    · refine Filter.Eventually.of_forall fun a ↦ ?_
      have hmeas_fejer : Measurable (fejerDensity T) := by
        unfold fejerDensity
        exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
      have hmeas_sub : Measurable (fun y : ℝ ↦ a - y) := measurable_const.sub measurable_id
      have hmeas_cdf1 : Measurable (fun y : ℝ ↦ cdf μ (a - y)) :=
        (cdf μ).mono.measurable.comp hmeas_sub
      have hmeas_cdf2 : Measurable (fun y : ℝ ↦ cdf γ (a - y)) :=
        (cdf γ).mono.measurable.comp hmeas_sub
      exact ((hmeas_cdf1.sub hmeas_cdf2).mul hmeas_fejer).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun a ↦ Filter.Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerDensity_nonneg hT y)]
      calc |cdf μ (a - y) - cdf γ (a - y)| * fejerDensity T y
          ≤ 1 * fejerDensity T y :=
            mul_le_mul_of_nonneg_right
              (abs_cdf_sub_cdf_le_one μ γ (a - y)) (fejerDensity_nonneg hT y)
        _ = fejerDensity T y := one_mul _
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      have hsub : Filter.Tendsto (fun a : ℝ ↦ a - y) Filter.atBot Filter.atBot :=
        Filter.tendsto_atBot_add_const_right Filter.atBot (-y) Filter.tendsto_id
      have h1 : Filter.Tendsto (fun a : ℝ ↦ cdf μ (a - y)) Filter.atBot (nhds 0) :=
        (tendsto_cdf_atBot μ).comp hsub
      have h2 : Filter.Tendsto (fun a : ℝ ↦ cdf γ (a - y)) Filter.atBot (nhds 0) :=
        (tendsto_cdf_atBot γ).comp hsub
      simpa using (h1.sub h2).mul_const (fejerDensity T y)
  have havg_F :
      Filter.Tendsto (fun R : ℝ ↦ (1 / (R : ℂ)) * ∫ a in (-2 * R)..(-R), (F a : ℂ))
        Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hev : ∀ᶠ a : ℝ in Filter.atBot, |F a| < ε / 2 := by
      have := (Metric.tendsto_nhds.mp hF_tendsto) (ε / 2) hε2
      filter_upwards [this] with a ha
      simpa [Real.dist_eq] using ha
    rcases Filter.eventually_atBot.mp hev with ⟨M, hM⟩
    refine ⟨max 1 (-M), fun R hR ↦ ?_⟩
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hR)
    have hRM : -R ≤ M := by linarith [le_trans (le_max_right 1 (-M)) hR]
    have hbound : ∀ a ∈ Set.uIoc (-2 * R) (-R), ‖(F a : ℂ)‖ ≤ ε / 2 := by
      intro a ha
      rw [Set.uIoc_of_le (by linarith)] at ha
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (hM a (le_trans ha.2 hRM)).le
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [dist_zero_right, norm_mul, norm_div, norm_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hRpos]
    have habsR : |-R - -2 * R| = R := by
      have : -R - -2 * R = R := by ring
      rw [this, abs_of_pos hRpos]
    rw [habsR] at hint_le
    calc (1 / R) * ‖∫ a in (-2 * R)..(-R), (F a : ℂ)‖
        ≤ (1 / R) * (ε / 2 * R) := by gcongr
      _ = ε / 2 := by field_simp [hRpos.ne']
      _ < ε := half_lt_self hε
  have havg_G :
      Filter.Tendsto (fun R : ℝ ↦ (1 / (R : ℂ)) * ∫ a in (-2 * R)..(-R), G a)
        Filter.atTop (nhds 0) := by
    let K : ℝ → ℝ → ℂ := fun R t ↦
      (1 / (R : ℂ)) * ∫ a in (-2 * R)..(-R), Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)
    have hrewrite : ∀ᶠ R : ℝ in Filter.atTop,
        (1 / (R : ℂ)) * ∫ a in (-2 * R)..(-R), G a =
          ∫ t in Set.Icc (-T) T, h t * K R t := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have hprod_meas :
          AEStronglyMeasurable
            (Function.uncurry (fun a t : ℝ ↦ h t * Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)))
            ((volume.restrict (Set.uIoc (-2 * R) (-R))).prod
              (volume.restrict (Set.Icc (-T) T))) := by
        refine (hh_meas.comp measurable_snd).aestronglyMeasurable.mul ?_
        have hcont : Continuous (fun p : ℝ × ℝ ↦
            Complex.exp (-(p.2 : ℂ) * (p.1 : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp continuous_snd).neg.mul
              (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const)
        exact hcont.aestronglyMeasurable
      have hprod_int :
          Integrable
            (Function.uncurry (fun a t : ℝ ↦ h t * Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)))
            ((volume.restrict (Set.uIoc (-2 * R) (-R))).prod
              (volume.restrict (Set.Icc (-T) T))) := by
        rw [integrable_prod_iff hprod_meas]
        refine ⟨Filter.Eventually.of_forall fun a ↦ hh_exp_int a, ?_⟩
        dsimp only [Function.uncurry]
        have hconst : (fun a : ℝ ↦
            ∫ t in Set.Icc (-T) T, ‖h t * Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)‖) =
            fun _ ↦ ∫ t in Set.Icc (-T) T, ‖h t‖ := by
          ext a
          refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
          rw [norm_mul, hnorm_exp, mul_one]
        rw [hconst, Set.uIoc_of_le (by linarith)]
        exact integrable_const _
      have hswap := intervalIntegral_integral_swap hprod_int
      dsimp only [G, K]
      rw [hswap, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      ring
    refine Filter.Tendsto.congr' (hrewrite.mono fun R hR ↦ hR.symm) ?_
    have h0 : (0 : ℂ) = ∫ _t in Set.Icc (-T) T, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖h t‖) ?_ ?_ hh_int.norm ?_
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      refine hh_meas.aestronglyMeasurable.mul ?_
      have hK_eq : K R = fun t : ℝ ↦
          (1 / (R : ℂ)) * ∫ a in Set.Ioc (-2 * R) (-R),
            Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I) := by
        ext t
        dsimp only [K]
        rw [intervalIntegral.integral_of_le (by linarith)]
      have hK_cont : Continuous (K R) := by
        rw [hK_eq]
        refine continuous_const.mul ?_
        refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
        · intro t
          exact (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul
              continuous_const)).aestronglyMeasurable
        · intro t
          exact Filter.Eventually.of_forall fun a ↦ by rw [hnorm_exp]
        · exact Filter.Eventually.of_forall fun a ↦
            Complex.continuous_exp.comp
              (((Complex.continuous_ofReal.neg).mul continuous_const).mul continuous_const)
      exact hK_cont.aestronglyMeasurable
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [norm_mul]
      have hK_le : ‖K R t‖ ≤ 1 := by
        dsimp only [K]
        rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := -2 * R) (b := -R)
          (f := fun a : ℝ ↦ Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I))
          (C := 1) (fun a _ ↦ by rw [hnorm_exp])
        have habsR : |-R - -2 * R| = R := by
          have : -R - -2 * R = R := by ring
          rw [this, abs_of_pos hR]
        rw [habsR, one_mul] at hint_le
        calc (1 / R) * ‖∫ a in (-2 * R)..(-R), Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)‖
            ≤ (1 / R) * R := by gcongr
          _ = 1 := by field_simp [hR.ne']
      calc ‖h t‖ * ‖K R t‖ ≤ ‖h t‖ * 1 := by gcongr
        _ = ‖h t‖ := mul_one _
    · have hae_ne : ∀ᵐ t ∂(volume.restrict (Set.Icc (-T) T)), t ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [hae_ne] with t ht0
      have hc : (-(t : ℂ) * Complex.I) ≠ 0 := by
        exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht0)) Complex.I_ne_zero
      have hbound_lim : Filter.Tendsto
          (fun R : ℝ ↦ ‖h t‖ * (2 / (|t| * R))) Filter.atTop (nhds 0) := by
        have hinv : Filter.Tendsto (fun R : ℝ ↦ (|t| * R)⁻¹) Filter.atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (Filter.tendsto_id.const_mul_atTop (abs_pos.mpr ht0))
        have h2 := hinv.const_mul (‖h t‖ * 2)
        rw [mul_zero] at h2
        refine h2.congr fun R ↦ ?_
        ring
      refine squeeze_zero_norm' ?_ hbound_lim
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      rw [norm_mul]
      have hK_bound : ‖K R t‖ ≤ 2 / (|t| * R) := by
        dsimp only [K]
        have hexp_eq :
            (∫ a in (-2 * R)..(-R), Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)) =
              (Complex.exp ((-(t : ℂ) * Complex.I) * ((-R : ℝ) : ℂ)) -
                Complex.exp ((-(t : ℂ) * Complex.I) * ((-2 * R : ℝ) : ℂ))) /
                (-(t : ℂ) * Complex.I) := by
          have hfn : (fun a : ℝ ↦ Complex.exp (-(t : ℂ) * (a : ℂ) * Complex.I)) =
              fun a : ℝ ↦ Complex.exp ((-(t : ℂ) * Complex.I) * (a : ℂ)) := by
            ext a
            congr 1
            ring
          rw [hfn, integral_exp_mul_complex hc]
        rw [hexp_eq, norm_mul, norm_div, norm_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hR, norm_div, norm_mul, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
        have hnum :
            ‖Complex.exp ((-(t : ℂ) * Complex.I) * ((-R : ℝ) : ℂ)) -
              Complex.exp ((-(t : ℂ) * Complex.I) * ((-2 * R : ℝ) : ℂ))‖ ≤ 2 := by
          have h1 : ‖Complex.exp ((-(t : ℂ) * Complex.I) * ((-R : ℝ) : ℂ))‖ = 1 := by
            have : (-(t : ℂ) * Complex.I) * ((-R : ℝ) : ℂ) = ((t * R : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          have h2 : ‖Complex.exp ((-(t : ℂ) * Complex.I) * ((-2 * R : ℝ) : ℂ))‖ = 1 := by
            have : (-(t : ℂ) * Complex.I) * ((-2 * R : ℝ) : ℂ)
                = ((2 * t * R : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          calc ‖Complex.exp ((-(t : ℂ) * Complex.I) * ((-R : ℝ) : ℂ)) -
                Complex.exp ((-(t : ℂ) * Complex.I) * ((-2 * R : ℝ) : ℂ))‖
              ≤ ‖Complex.exp ((-(t : ℂ) * Complex.I) * ((-R : ℝ) : ℂ))‖ +
                ‖Complex.exp ((-(t : ℂ) * Complex.I) * ((-2 * R : ℝ) : ℂ))‖ := norm_sub_le _ _
            _ = 2 := by rw [h1, h2]; norm_num
        calc (1 / R) * (‖Complex.exp ((-(t : ℂ) * Complex.I) * ((-R : ℝ) : ℂ)) -
                Complex.exp ((-(t : ℂ) * Complex.I) * ((-2 * R : ℝ) : ℂ))‖ / |t|)
            ≤ (1 / R) * (2 / |t|) := by gcongr
          _ = 2 / (|t| * R) := by ring
      exact mul_le_mul_of_nonneg_left hK_bound (norm_nonneg _)
  have hconst_eq : ∀ᶠ R : ℝ in Filter.atTop,
      (F z : ℂ) - (1 / (2 * Real.pi) : ℂ) * G z =
        ((1 / (R : ℂ)) * ∫ a in (-2 * R)..(-R), (F a : ℂ)) -
          (1 / (2 * Real.pi) : ℂ) * ((1 / (R : ℂ)) * ∫ a in (-2 * R)..(-R), G a) := by
    filter_upwards [Filter.eventually_gt_atTop (max 0 (-z))] with R hR
    have hRpos : 0 < R := lt_of_le_of_lt (le_max_left _ _) hR
    have hRz : -R ≤ z := by linarith [lt_of_le_of_lt (le_max_right 0 (-z)) hR]
    have hF_eq : ∀ a ∈ Set.uIcc (-2 * R) (-R),
        (F a : ℂ) = ((F z : ℂ) - (1 / (2 * Real.pi) : ℂ) * G z) +
          (1 / (2 * Real.pi) : ℂ) * G a := by
      intro a ha
      rw [Set.uIcc_of_le (by linarith)] at ha
      have := hdiff a (le_trans ha.2 hRz)
      linear_combination -this
    have hG_int : IntervalIntegrable G volume (-2 * R) (-R) :=
      hG_cont.intervalIntegrable _ _
    have hF_int_eq :
        (∫ a in (-2 * R)..(-R), (F a : ℂ)) =
          (∫ a in (-2 * R)..(-R),
            (((F z : ℂ) - (1 / (2 * Real.pi) : ℂ) * G z) +
              (1 / (2 * Real.pi) : ℂ) * G a)) :=
      intervalIntegral.integral_congr hF_eq
    rw [hF_int_eq, intervalIntegral.integral_add intervalIntegrable_const
      (hG_int.const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    have hsubR : (-R - -2 * R : ℝ) = R := by ring
    rw [hsubR, Complex.real_smul]
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRpos.ne'
    field_simp [hRne]
    ring
  have hlim_zero :
      Filter.Tendsto
        (fun R : ℝ ↦ ((1 / (R : ℂ)) * ∫ a in (-2 * R)..(-R), (F a : ℂ)) -
          (1 / (2 * Real.pi) : ℂ) * ((1 / (R : ℂ)) * ∫ a in (-2 * R)..(-R), G a))
        Filter.atTop (nhds 0) := by
    simpa using havg_F.sub (havg_G.const_mul (1 / (2 * Real.pi) : ℂ))
  have hlim_const :
      Filter.Tendsto
        (fun R : ℝ ↦ ((1 / (R : ℂ)) * ∫ a in (-2 * R)..(-R), (F a : ℂ)) -
          (1 / (2 * Real.pi) : ℂ) * ((1 / (R : ℂ)) * ∫ a in (-2 * R)..(-R), G a))
        Filter.atTop (nhds ((F z : ℂ) - (1 / (2 * Real.pi) : ℂ) * G z)) :=
    tendsto_const_nhds.congr' hconst_eq
  have hFz_eq : (F z : ℂ) = (1 / (2 * Real.pi) : ℂ) * G z :=
    sub_eq_zero.mp (tendsto_nhds_unique hlim_const hlim_zero)
  have hnorm_G : ‖G z‖ ≤ ∫ t in Set.Icc (-T) T, q t := by
    calc ‖G z‖
        ≤ ∫ t in Set.Icc (-T) T, ‖h t * Complex.exp (-(t : ℂ) * (z : ℂ) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ t in Set.Icc (-T) T, ‖h t‖ :=
          setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by rw [norm_mul, hnorm_exp, mul_one]
      _ ≤ ∫ t in Set.Icc (-T) T, q t :=
          setIntegral_mono_on hh_int.norm hq_Icc measurableSet_Icc hh_norm_le
  have hFz_norm : |F z| = ‖(F z : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  change |F z| ≤ (1 / Real.pi) * ∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun γ t‖ / t
  rw [hFz_norm, hFz_eq, norm_mul, norm_div, norm_one]
  have h2pi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2pi_norm]
  calc (1 / (2 * Real.pi)) * ‖G z‖
      ≤ (1 / (2 * Real.pi)) * ∫ t in Set.Icc (-T) T, q t := by gcongr
    _ = (1 / (2 * Real.pi)) * (2 * ∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun γ t‖ / t) := by
        rw [hq_Icc_val]
    _ = (1 / Real.pi) * ∫ t in Set.Ioc 0 T, ‖charFun μ t - charFun γ t‖ / t := by
        field_simp [Real.pi_pos.ne']

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen.ShevtsovaAssembly
