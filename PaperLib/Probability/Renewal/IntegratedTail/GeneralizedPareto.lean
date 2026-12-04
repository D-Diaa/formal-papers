module

public import PaperLib.Probability.Renewal.IntegratedTail.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
public import TauCeti.Probability.Distributions.GeneralizedPareto.Moments

import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.PDF

/-!
# Integrated-Tail Distributions of Generalized Pareto and Lomax Laws

This module develops cumulative distribution function formulas for integrated-tail equilibrium
measures `PaperLib.MeasureTheory.Measure.integratedTailMeasure`, establishes closed-form
invariance of the generalized Pareto family under the integrated-tail transformation, and
introduces the Lomax (Pareto Type II) distribution with its equilibrium shift and moment
sharpness properties:

1. **Cumulative distribution function of the integrated-tail measure**: for a Borel probability
   measure `μ` supported on `[0, ∞)` with finite positive mean, `(integratedTailMeasure μ).real
   (Set.Iic x)` and `ProbabilityTheory.cdf (integratedTailMeasure μ) x` vanish for `x ≤ 0` and
   equal `(∫ y, y ∂μ)⁻¹ * ∫ u in (0 : ℝ)..x, (1 - ProbabilityTheory.cdf μ u)` for `0 ≤ x`.
2. **Generalized Pareto equilibrium invariance**: for `0 < s` and `ξ < 1`,
   `integratedTailMeasure (TauCeti.Probability.generalizedParetoMeasure s ξ)` is again generalized
   Pareto with scale `s / (1 - ξ)` and shape `ξ / (1 - ξ)`, together with its closed-form CDF.
3. **Lomax distribution and equilibrium tail shift**: defines `ProbabilityTheory.lomaxPDFReal`,
   `ProbabilityTheory.lomaxPDF`, and `ProbabilityTheory.lomaxMeasure`, establishes its Lebesgue
   density, probability normalization, `[0, ∞)` support, closed-form CDF, exact first-moment
   threshold `2 < α` with mean `t₀ / (α - 2)`, the shift identity
   `integratedTailMeasure (ProbabilityTheory.lomaxMeasure α t₀)` equals
   `ProbabilityTheory.lomaxMeasure (α - 1) t₀` for `2 < α`, and positive/negative sharpness
   witnesses at `α = 3` and `1 < α ≤ 2`.

## Main declarations

* `MeasureTheory.Measure.integratedTailMeasure_real_Iic`,
  `MeasureTheory.Measure.integratedTailMeasure_real_Iic_of_nonpos`,
  `MeasureTheory.Measure.cdf_integratedTailMeasure_eq_intervalIntegral`: interval-integral CDF
  formulas for integrated-tail equilibrium measures.
* `MeasureTheory.Measure.integratedTailMeasure_generalizedParetoMeasure`,
  `MeasureTheory.Measure.cdf_integratedTailMeasure_generalizedParetoMeasure`: equilibrium closure
  of the generalized Pareto family for `ξ < 1`.
* `ProbabilityTheory.lomaxPDFReal`, `ProbabilityTheory.lomaxPDF`,
  `ProbabilityTheory.lomaxMeasure`, `ProbabilityTheory.lomaxMeasure_eq_withDensity`,
  `ProbabilityTheory.cdf_lomaxMeasure_eq`, `ProbabilityTheory.integrable_id_lomaxMeasure_iff`,
  `ProbabilityTheory.integral_id_lomaxMeasure`: Lomax densities, measure, CDF, and mean.
* `MeasureTheory.Measure.integratedTailMeasure_lomaxMeasure`,
  `MeasureTheory.Measure.cdf_integratedTailMeasure_lomaxMeasure`,
  `MeasureTheory.Measure.not_isProbabilityMeasure_integratedTailMeasure_lomaxMeasure`,
  `MeasureTheory.Measure.integratedTailMeasure_lomaxMeasure_three_one`: Lomax equilibrium tail
  shift and integrability-threshold sharpness witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace MeasureTheory.Measure

open PaperLib.MeasureTheory.Measure

/-! ### Integrated-tail CDF and generalized Pareto closure -/

section IntegratedTailCDFAndGP

/-- On the nonpositive half-line `(-∞, x]` (`x ≤ 0`), the real mass of `integratedTailMeasure μ`
is `0`. -/
theorem integratedTailMeasure_real_Iic_of_nonpos (μ : Measure ℝ) {x : ℝ} (hx : x ≤ 0) :
    (integratedTailMeasure μ).real (Set.Iic x) = 0 := by
  rw [measureReal_def,
    measure_mono_null (Set.Iic_subset_Iic.mpr hx) (integratedTailMeasure_Iic_zero μ),
    ENNReal.toReal_zero]

/-- For a Borel probability measure `μ` on `ℝ` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`) with
finite first moment `Integrable (fun x ↦ |x|) μ` and strictly positive mean `0 < ∫ x, x ∂μ`,
the cumulative mass `(integratedTailMeasure μ).real (Set.Iic x)` for `0 ≤ x` equals
`(∫ y, y ∂μ)⁻¹ * ∫ u in (0 : ℝ)..x, (1 - ProbabilityTheory.cdf μ u)`. -/
theorem integratedTailMeasure_real_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ)
    {x : ℝ} (hx : 0 ≤ x) :
    (integratedTailMeasure μ).real (Set.Iic x) =
      (∫ y, y ∂μ)⁻¹ * ∫ u in (0 : ℝ)..x, (1 - ProbabilityTheory.cdf μ u) := by
  let _ : IsProbabilityMeasure (integratedTailMeasure μ) :=
    isProbabilityMeasure_integratedTailMeasure hneg hint hpos
  have hcompl : (integratedTailMeasure μ).real (Set.Iic x) =
      1 - (integratedTailMeasure μ).real (Set.Ioi x) := by
    rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), μ.real (Set.Ioi u) =
      (∫ u in Set.Ioc (0 : ℝ) x, μ.real (Set.Ioi u)) +
        ∫ u in Set.Ioi x, μ.real (Set.Ioi u) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        ((integrableOn_Ioi_measureReal_Ioi hint 0).mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_Ioi_measureReal_Ioi hint x),
      Set.Ioc_union_Ioi_eq_Ioi hx]
  have h0 := setIntegral_Ioi_zero_measureReal_Ioi hneg hint
  have hx_tail : ∫ u in Set.Ioi x, μ.real (Set.Ioi u) =
      (∫ y, y ∂μ) * (integratedTailMeasure μ).real (Set.Ioi x) := by
    rw [setIntegral_Ioi_measureReal_Ioi hint x,
      integral_max_sub_zero_of_integral_pos hint hpos hx]
  have hdiff : ∫ u in Set.Ioc (0 : ℝ) x, μ.real (Set.Ioi u) =
      (∫ y, y ∂μ) * (integratedTailMeasure μ).real (Set.Iic x) := by
    calc
      ∫ u in Set.Ioc (0 : ℝ) x, μ.real (Set.Ioi u)
          = (∫ u in Set.Ioi (0 : ℝ), μ.real (Set.Ioi u)) -
              ∫ u in Set.Ioi x, μ.real (Set.Ioi u) := by linarith [hsplit]
      _ = (∫ y, y ∂μ) - (∫ y, y ∂μ) * (integratedTailMeasure μ).real (Set.Ioi x) := by
          rw [h0, hx_tail]
      _ = (∫ y, y ∂μ) * (1 - (integratedTailMeasure μ).real (Set.Ioi x)) := by ring
      _ = (∫ y, y ∂μ) * (integratedTailMeasure μ).real (Set.Iic x) := by rw [← hcompl]
  have hcdf : ∫ u in Set.Ioc (0 : ℝ) x, μ.real (Set.Ioi u) =
      ∫ u in (0 : ℝ)..x, (1 - ProbabilityTheory.cdf μ u) := by
    rw [intervalIntegral.integral_of_le hx]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    exact measureReal_Ioi_eq_one_sub_cdf μ u
  rw [← hcdf, hdiff, inv_mul_cancel_left₀ hpos.ne']

/-- For a Borel probability measure `μ` on `ℝ` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`) with
finite first moment `Integrable (fun x ↦ |x|) μ` and strictly positive mean `0 < ∫ x, x ∂μ`,
`ProbabilityTheory.cdf (integratedTailMeasure μ) x` vanishes for `x ≤ 0`. -/
theorem cdf_integratedTailMeasure_of_nonpos {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ)
    {x : ℝ} (hx : x ≤ 0) :
    ProbabilityTheory.cdf (integratedTailMeasure μ) x = 0 := by
  let _ : IsProbabilityMeasure (integratedTailMeasure μ) :=
    isProbabilityMeasure_integratedTailMeasure hneg hint hpos
  rw [ProbabilityTheory.cdf_eq_real, integratedTailMeasure_real_Iic_of_nonpos μ hx]

/-- For a Borel probability measure `μ` on `ℝ` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`) with
finite first moment `Integrable (fun x ↦ |x|) μ` and strictly positive mean `0 < ∫ x, x ∂μ`,
`ProbabilityTheory.cdf (integratedTailMeasure μ) x` for `0 ≤ x` equals
`(∫ y, y ∂μ)⁻¹ * ∫ u in (0 : ℝ)..x, (1 - ProbabilityTheory.cdf μ u)`. -/
theorem cdf_integratedTailMeasure_eq_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hneg : μ (Set.Iio 0) = 0) (hint : Integrable (fun x : ℝ ↦ |x|) μ) (hpos : 0 < ∫ x, x ∂μ)
    {x : ℝ} (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (integratedTailMeasure μ) x =
      (∫ y, y ∂μ)⁻¹ * ∫ u in (0 : ℝ)..x, (1 - ProbabilityTheory.cdf μ u) := by
  let _ : IsProbabilityMeasure (integratedTailMeasure μ) :=
    isProbabilityMeasure_integratedTailMeasure hneg hint hpos
  rw [ProbabilityTheory.cdf_eq_real, integratedTailMeasure_real_Iic hneg hint hpos hx]

/-- Integrated-tail closure of the generalized Pareto family: for scale `0 < s` and shape `ξ < 1`,
the integrated-tail equilibrium law of `TauCeti.Probability.generalizedParetoMeasure s ξ` is again
a generalized Pareto law with scale `s / (1 - ξ)` and shape `ξ / (1 - ξ)`. -/
theorem integratedTailMeasure_generalizedParetoMeasure {s ξ : ℝ} (hs : 0 < s) (hξ : ξ < 1) :
    integratedTailMeasure (TauCeti.Probability.generalizedParetoMeasure s ξ) =
      TauCeti.Probability.generalizedParetoMeasure (s / (1 - ξ)) (ξ / (1 - ξ)) := by
  by_cases hξ0 : ξ = 0
  · subst hξ0
    rw [sub_zero, div_one, zero_div, TauCeti.Probability.generalizedParetoMeasure_zero,
      integratedTailMeasure_expMeasure (inv_pos.mpr hs)]
  set s' : ℝ := s / (1 - ξ)
  set ξ' : ℝ := ξ / (1 - ξ)
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
  have hs' : 0 < s' := div_pos hs h1ξ
  have hξ' : ξ' ≠ 0 := div_ne_zero hξ0 h1ξ.ne'
  let _ : IsProbabilityMeasure (TauCeti.Probability.generalizedParetoMeasure s ξ) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure hs ξ
  have hm : ∫ y, y ∂TauCeti.Probability.generalizedParetoMeasure s ξ = s' :=
    TauCeti.Probability.integral_id_generalizedParetoMeasure hs hξ
  rw [integratedTailMeasure_def]
  conv_rhs => rw [TauCeti.Probability.generalizedParetoMeasure_eq_withDensity]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rcases le_or_gt x 0 with hx | hx
  · rw [integratedTailDensity_of_nonpos _ hx, ENNReal.ofReal_zero,
      TauCeti.Probability.generalizedParetoPDF_of_nonpos hx]
  · have harg : 1 + ξ' * x / s' = 1 + ξ * x / s := by
      dsimp only [s', ξ']
      field_simp
    by_cases hw : 0 < 1 + ξ * x / s
    · have hw' : 0 < 1 + ξ' * x / s' := harg.symm ▸ hw
      rw [TauCeti.Probability.generalizedParetoPDF_of_shape_ne_zero hs' hξ' hx hw',
        integratedTailDensity_of_pos hx (measure_lt_top _ _) (hm ▸ hs'),
        measureReal_Ioi_eq_one_sub_cdf _ x,
        TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs hξ0 hx.le hw, hm]
      have hsub : 1 - (1 - (1 + ξ * x / s) ^ (-1 / ξ)) = (1 + ξ * x / s) ^ (-1 / ξ) := by ring
      rw [hsub]
      congr 1
      rw [harg]
      congr 2
      dsimp only [ξ']
      field_simp
      ring
    · have hw' : ¬ (0 < 1 + ξ' * x / s') := harg ▸ hw
      have hcdf :
          ProbabilityTheory.cdf (TauCeti.Probability.generalizedParetoMeasure s ξ) x = 1 := by
        simp [TauCeti.Probability.cdf_generalizedParetoMeasure_eq hs, hx.not_ge, hξ0, hw]
      rw [integratedTailDensity_of_pos hx (measure_lt_top _ _) (hm ▸ hs'),
        measureReal_Ioi_eq_one_sub_cdf _ x, hcdf, sub_self, zero_div,
        ENNReal.ofReal_zero, TauCeti.Probability.generalizedParetoPDF_eq_ofReal,
        TauCeti.Probability.generalizedParetoPDFReal_of_not_pos (fun h ↦ hw' h.2),
        ENNReal.ofReal_zero]

/-- Closed-form cumulative distribution function of the integrated-tail measure of a generalized
Pareto law with scale `0 < s` and shape `ξ < 1`. -/
theorem cdf_integratedTailMeasure_generalizedParetoMeasure {s ξ : ℝ} (hs : 0 < s) (hξ : ξ < 1)
    (x : ℝ) :
    ProbabilityTheory.cdf
        (integratedTailMeasure (TauCeti.Probability.generalizedParetoMeasure s ξ)) x =
      if x ≤ 0 then 0 else if ξ = 0 then 1 - Real.exp (-x / s)
      else if 0 < 1 + ξ * x / s then 1 - (1 + ξ * x / s) ^ (-(1 - ξ) / ξ) else 1 := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ
  have hs' : 0 < s / (1 - ξ) := div_pos hs h1ξ
  have hzero : (ξ / (1 - ξ) = 0) ↔ (ξ = 0) := div_eq_zero_iff.trans (or_iff_left h1ξ.ne')
  have harg : 1 + ξ / (1 - ξ) * x / (s / (1 - ξ)) = 1 + ξ * x / s := by field_simp
  rw [integratedTailMeasure_generalizedParetoMeasure hs hξ,
    TauCeti.Probability.cdf_generalizedParetoMeasure_eq hs']
  simp only [hzero, harg]
  split_ifs with hx hξ0 hw
  · rfl
  · subst hξ0
    simp
  · congr 2
    field_simp
  · rfl

end IntegratedTailCDFAndGP

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### The Lomax (Pareto Type II) distribution -/

section Lomax

/-- Real-valued probability density function of the Lomax (Pareto Type II) distribution with
tail-exponent parameter `α` and scale parameter `t₀`, equal to
`(α - 1) / t₀ * (1 + x / t₀) ^ (-α)` when `1 < α`, `0 < t₀`, and `0 < x`, and `0` otherwise. -/
def lomaxPDFReal (α t₀ x : ℝ) : ℝ :=
  if 1 < α ∧ 0 < t₀ ∧ 0 < x then (α - 1) / t₀ * (1 + x / t₀) ^ (-α) else 0

/-- Function-level unfolding of `ProbabilityTheory.lomaxPDFReal`. -/
theorem lomaxPDFReal_def (α t₀ : ℝ) :
    lomaxPDFReal α t₀ = fun x ↦
      if 1 < α ∧ 0 < t₀ ∧ 0 < x then (α - 1) / t₀ * (1 + x / t₀) ^ (-α) else 0 := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.lomaxPDFReal`. -/
@[simp, grind =]
theorem lomaxPDFReal_apply (α t₀ x : ℝ) :
    lomaxPDFReal α t₀ x =
      if 1 < α ∧ 0 < t₀ ∧ 0 < x then (α - 1) / t₀ * (1 + x / t₀) ^ (-α) else 0 := (rfl)

/-- On the open positive half-line with `1 < α` and `0 < t₀`, `lomaxPDFReal α t₀ x` equals
`(α - 1) / t₀ * (1 + x / t₀) ^ (-α)`. -/
theorem lomaxPDFReal_of_pos {α t₀ x : ℝ} (hα : 1 < α) (ht₀ : 0 < t₀) (hx : 0 < x) :
    lomaxPDFReal α t₀ x = (α - 1) / t₀ * (1 + x / t₀) ^ (-α) := by
  rw [lomaxPDFReal_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hα, ht₀, hx⟩ h

/-- On the nonpositive half-line `(-∞, 0]`, `lomaxPDFReal α t₀` vanishes identically. -/
theorem lomaxPDFReal_of_nonpos (α t₀ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    lomaxPDFReal α t₀ x = 0 := by
  rw [lomaxPDFReal_apply, ite_eq_right_iff]
  rintro ⟨-, -, hpos⟩
  exact absurd hpos hx.not_gt

/-- `lomaxPDFReal` is nonnegative everywhere. -/
theorem lomaxPDFReal_nonneg (α t₀ x : ℝ) : 0 ≤ lomaxPDFReal α t₀ x := by
  rw [lomaxPDFReal_apply]
  split_ifs with h
  · have h1 : 0 < α - 1 := sub_pos.mpr h.1
    have ht : 0 < t₀ := h.2.1
    have hx : 0 < x := h.2.2
    positivity
  · exact le_rfl

/-- `lomaxPDFReal α t₀` is Borel measurable for every `α` and `t₀`. -/
@[fun_prop]
theorem measurable_lomaxPDFReal (α t₀ : ℝ) : Measurable (lomaxPDFReal α t₀) := by
  rw [lomaxPDFReal_def]
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter measurableSet_Ioi)

/-- Extended nonnegative probability density function of the Lomax distribution with tail-exponent
parameter `α` and scale parameter `t₀`. -/
def lomaxPDF (α t₀ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lomaxPDFReal α t₀ x)

/-- Function-level unfolding of `ProbabilityTheory.lomaxPDF`. -/
theorem lomaxPDF_def (α t₀ : ℝ) :
    lomaxPDF α t₀ = fun x ↦ ENNReal.ofReal (lomaxPDFReal α t₀ x) := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.lomaxPDF`. -/
@[simp, grind =]
theorem lomaxPDF_apply (α t₀ x : ℝ) :
    lomaxPDF α t₀ x = ENNReal.ofReal (lomaxPDFReal α t₀ x) := (rfl)

/-- `lomaxPDF α t₀` is Borel measurable for every `α` and `t₀`. -/
@[fun_prop]
theorem measurable_lomaxPDF (α t₀ : ℝ) : Measurable (lomaxPDF α t₀) :=
  (measurable_lomaxPDFReal α t₀).ennreal_ofReal

/-- The Lomax (Pareto Type II) probability measure on `ℝ` with tail-exponent parameter `α` and
scale parameter `t₀`, defined as the generalized Pareto law with scale `t₀ / (α - 1)` and shape
`(α - 1)⁻¹`. -/
def lomaxMeasure (α t₀ : ℝ) : Measure ℝ :=
  TauCeti.Probability.generalizedParetoMeasure (t₀ / (α - 1)) (α - 1)⁻¹

/-- Structural unfolding of `ProbabilityTheory.lomaxMeasure`. -/
theorem lomaxMeasure_def (α t₀ : ℝ) :
    lomaxMeasure α t₀ =
      TauCeti.Probability.generalizedParetoMeasure (t₀ / (α - 1)) (α - 1)⁻¹ := (rfl)

/-- For `1 < α` and `0 < t₀`, `lomaxMeasure α t₀` is Lebesgue measure weighted by
`lomaxPDF α t₀`. -/
theorem lomaxMeasure_eq_withDensity {α t₀ : ℝ} (hα : 1 < α) (ht₀ : 0 < t₀) :
    lomaxMeasure α t₀ = volume.withDensity (lomaxPDF α t₀) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hs : 0 < t₀ / (α - 1) := div_pos ht₀ hα1
  have hξ : (α - 1)⁻¹ ≠ 0 := inv_ne_zero hα1.ne'
  rw [lomaxMeasure_def, TauCeti.Probability.generalizedParetoMeasure_eq_withDensity]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  rcases le_or_gt x 0 with hx | hx
  · rw [TauCeti.Probability.generalizedParetoPDF_of_nonpos hx, lomaxPDF_apply,
      lomaxPDFReal_of_nonpos α t₀ hx, ENNReal.ofReal_zero]
  · have hw : 0 < 1 + (α - 1)⁻¹ * x / (t₀ / (α - 1)) := by positivity
    rw [TauCeti.Probability.generalizedParetoPDF_of_shape_ne_zero hs hξ hx hw, lomaxPDF_apply,
      lomaxPDFReal_of_pos hα ht₀ hx]
    congr 1
    have h1 : 1 + (α - 1)⁻¹ * x / (t₀ / (α - 1)) = 1 + x / t₀ := by field_simp
    have h2 : -((α - 1)⁻¹)⁻¹ - 1 = -α := by simp
    rw [h1, h2]
    field_simp

/-- For `1 < α` and `0 < t₀`, `lomaxMeasure α t₀` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_lomaxMeasure {α t₀ : ℝ} (hα : 1 < α) (ht₀ : 0 < t₀) :
    IsProbabilityMeasure (lomaxMeasure α t₀) := by
  rw [lomaxMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure
    (div_pos ht₀ (sub_pos.mpr hα)) (α - 1)⁻¹

/-- `lomaxMeasure α t₀` assigns zero mass to the negative half-line `(-∞, 0)`. -/
theorem lomaxMeasure_Iio_zero (α t₀ : ℝ) : lomaxMeasure α t₀ (Set.Iio 0) = 0 := by
  rw [lomaxMeasure_def, measure_eq_zero_iff_ae_notMem]
  filter_upwards [TauCeti.Probability.ae_pos_and_one_add_mul_div_pos_generalizedParetoMeasure
    (t₀ / (α - 1)) (α - 1)⁻¹] with x hx
  exact not_lt.mpr hx.1.le

/-- For `1 < α`, `0 < t₀`, and `x ≤ 0`, `ProbabilityTheory.cdf (lomaxMeasure α t₀) x = 0`. -/
theorem cdf_lomaxMeasure_of_nonpos {α t₀ x : ℝ} (hα : 1 < α) (ht₀ : 0 < t₀) (hx : x ≤ 0) :
    cdf (lomaxMeasure α t₀) x = 0 := by
  rw [lomaxMeasure_def]
  exact TauCeti.Probability.cdf_generalizedParetoMeasure_of_nonpos
    (div_pos ht₀ (sub_pos.mpr hα)) (α - 1)⁻¹ hx

/-- For `1 < α`, `0 < t₀`, and `0 ≤ x`,
`ProbabilityTheory.cdf (lomaxMeasure α t₀) x = 1 - (1 + x / t₀) ^ (-(α - 1))`. -/
theorem cdf_lomaxMeasure_of_nonneg {α t₀ x : ℝ} (hα : 1 < α) (ht₀ : 0 < t₀) (hx : 0 ≤ x) :
    cdf (lomaxMeasure α t₀) x = 1 - (1 + x / t₀) ^ (-(α - 1)) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hs : 0 < t₀ / (α - 1) := div_pos ht₀ hα1
  have hξ : (α - 1)⁻¹ ≠ 0 := inv_ne_zero hα1.ne'
  have hw : 0 < 1 + (α - 1)⁻¹ * x / (t₀ / (α - 1)) := by positivity
  rw [lomaxMeasure_def,
    TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hs hξ hx hw]
  have h1 : 1 + (α - 1)⁻¹ * x / (t₀ / (α - 1)) = 1 + x / t₀ := by field_simp
  have h2 : -1 / (α - 1)⁻¹ = -(α - 1) := by field_simp
  rw [h1, h2]

/-- Closed-form cumulative distribution function of `lomaxMeasure α t₀` for `1 < α` and
`0 < t₀`. -/
theorem cdf_lomaxMeasure_eq {α t₀ : ℝ} (hα : 1 < α) (ht₀ : 0 < t₀) (x : ℝ) :
    cdf (lomaxMeasure α t₀) x =
      if x ≤ 0 then 0 else 1 - (1 + x / t₀) ^ (-(α - 1)) := by
  split_ifs with hx
  · exact cdf_lomaxMeasure_of_nonpos hα ht₀ hx
  · exact cdf_lomaxMeasure_of_nonneg hα ht₀ (not_le.mp hx).le

/-- Exact first-moment integrability characterization for `lomaxMeasure α t₀` (`1 < α`, `0 < t₀`):
`Integrable id (lomaxMeasure α t₀) ↔ 2 < α`. -/
theorem integrable_id_lomaxMeasure_iff {α t₀ : ℝ} (hα : 1 < α) (ht₀ : 0 < t₀) :
    Integrable id (lomaxMeasure α t₀) ↔ 2 < α := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hs : 0 < t₀ / (α - 1) := div_pos ht₀ hα1
  rw [lomaxMeasure_def, TauCeti.Probability.integrable_id_generalizedParetoMeasure_iff hs]
  constructor
  · intro hinv
    have hlt : 1 < α - 1 := (inv_lt_one_iff₀.mp hinv).resolve_left hα1.not_ge
    linarith
  · intro h2
    exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Mean of `lomaxMeasure α t₀` on its finite-mean domain `2 < α`, `0 < t₀`:
`∫ x, x ∂lomaxMeasure α t₀ = t₀ / (α - 2)`. -/
theorem integral_id_lomaxMeasure {α t₀ : ℝ} (hα : 2 < α) (ht₀ : 0 < t₀) :
    ∫ x, x ∂lomaxMeasure α t₀ = t₀ / (α - 2) := by
  have hα1 : 0 < α - 1 := by linarith
  have hs : 0 < t₀ / (α - 1) := div_pos ht₀ hα1
  have hξ : (α - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [lomaxMeasure_def, TauCeti.Probability.integral_id_generalizedParetoMeasure hs hξ, div_div,
    mul_sub, mul_one, mul_inv_cancel₀ hα1.ne', show α - 1 - 1 = α - 2 by ring]

/-- Non-integrability of the identity under `lomaxMeasure α t₀` on the infinite-mean regime
`1 < α ≤ 2`, `0 < t₀`. -/
theorem not_integrable_id_lomaxMeasure {α t₀ : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) (ht₀ : 0 < t₀) :
    ¬ Integrable id (lomaxMeasure α t₀) := by
  rw [integrable_id_lomaxMeasure_iff hα ht₀]
  exact not_lt.mpr hα2

end Lomax

end ProbabilityTheory

namespace MeasureTheory.Measure

open PaperLib.MeasureTheory.Measure

/-! ### Integrated tail of the Lomax law and sharpness witnesses -/

section LomaxIntegratedTail

/-- Tail-index shift for the Lomax family: for `2 < α` and `0 < t₀`, the integrated-tail
equilibrium measure of `ProbabilityTheory.lomaxMeasure α t₀` is
`ProbabilityTheory.lomaxMeasure (α - 1) t₀`. -/
theorem integratedTailMeasure_lomaxMeasure {α t₀ : ℝ} (hα : 2 < α) (ht₀ : 0 < t₀) :
    integratedTailMeasure (ProbabilityTheory.lomaxMeasure α t₀) =
      ProbabilityTheory.lomaxMeasure (α - 1) t₀ := by
  have hα1 : 0 < α - 1 := by linarith
  have hs : 0 < t₀ / (α - 1) := div_pos ht₀ hα1
  have hξ : (α - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [ProbabilityTheory.lomaxMeasure_def,
    integratedTailMeasure_generalizedParetoMeasure hs hξ, ProbabilityTheory.lomaxMeasure_def]
  have h1 : α - 1 ≠ 0 := hα1.ne'
  congr 1
  · rw [div_div, mul_sub, mul_one, mul_inv_cancel₀ h1, show α - 1 - 1 = α - 2 by ring]
  · rw [div_eq_mul_inv, ← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ h1,
      show α - 1 - 1 = α - 2 by ring]

/-- Closed-form CDF of the integrated-tail measure of `ProbabilityTheory.lomaxMeasure α t₀` for
`2 < α`, `0 < t₀`, and `0 ≤ x`. -/
theorem cdf_integratedTailMeasure_lomaxMeasure {α t₀ x : ℝ} (hα : 2 < α) (ht₀ : 0 < t₀)
    (hx : 0 ≤ x) :
    ProbabilityTheory.cdf (integratedTailMeasure (ProbabilityTheory.lomaxMeasure α t₀)) x =
      1 - (1 + x / t₀) ^ (-(α - 2)) := by
  rw [integratedTailMeasure_lomaxMeasure hα ht₀,
    ProbabilityTheory.cdf_lomaxMeasure_of_nonneg (by linarith) ht₀ hx,
    show α - 1 - 1 = α - 2 by ring]

/-- Sharpness counterexample at the integrability boundary: for `1 < α ≤ 2` and `0 < t₀`,
`ProbabilityTheory.lomaxMeasure α t₀` lacks a finite first moment, so its integrated-tail measure
is zero and not a probability measure. -/
theorem not_isProbabilityMeasure_integratedTailMeasure_lomaxMeasure {α t₀ : ℝ}
    (hα : 1 < α) (hα2 : α ≤ 2) (ht₀ : 0 < t₀) :
    ¬ IsProbabilityMeasure (integratedTailMeasure (ProbabilityTheory.lomaxMeasure α t₀)) := by
  have hnot : ¬ Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.lomaxMeasure α t₀) :=
    ProbabilityTheory.not_integrable_id_lomaxMeasure hα hα2 ht₀
  have hm0 : ∫ x, x ∂ProbabilityTheory.lomaxMeasure α t₀ = 0 := integral_undef hnot
  rw [integratedTailMeasure_of_integral_nonpos hm0.le]
  intro hprob
  have huniv := hprob.measure_univ
  simp at huniv

/-- Concrete non-vacuity witness: at `α = 3` and `t₀ = 1`, the integrated-tail measure of
`ProbabilityTheory.lomaxMeasure 3 1` equals `ProbabilityTheory.lomaxMeasure 2 1` and is a
probability measure. -/
theorem integratedTailMeasure_lomaxMeasure_three_one :
    integratedTailMeasure (ProbabilityTheory.lomaxMeasure 3 1) =
      ProbabilityTheory.lomaxMeasure 2 1 ∧
      IsProbabilityMeasure (integratedTailMeasure (ProbabilityTheory.lomaxMeasure 3 1)) := by
  have heq : integratedTailMeasure (ProbabilityTheory.lomaxMeasure 3 1) =
      ProbabilityTheory.lomaxMeasure 2 1 := by
    simpa [show (3 - 1 : ℝ) = 2 by norm_num] using
      integratedTailMeasure_lomaxMeasure (α := 3) (t₀ := 1) (by norm_num) (by norm_num)
  refine ⟨heq, ?_⟩
  rw [heq]
  exact ProbabilityTheory.isProbabilityMeasure_lomaxMeasure (by norm_num) (by norm_num)

end LomaxIntegratedTail

end MeasureTheory.Measure

end
