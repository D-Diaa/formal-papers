module

public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic

import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Moments
import TauCeti.Probability.Distributions.GeneralizedPareto.Threshold

/-!
# Threshold Excess Measures, Tonelli Tail Integrals, and Mean Residual Life Rigidity

Threshold excess measures `μ_u = (x ↦ x - u)_# (μ[|Ioi u])`, cumulative distribution and survival
formulas, iterated threshold composition, Tonelli tail-integral bridges to `meanResidualLife`, and
generalized Pareto threshold stability and affine mean residual life rigidity.

## Main declarations
* `ProbabilityTheory.thresholdExcessMeasure`: shifted conditional excess law above threshold `u`.
* `ProbabilityTheory.isProbabilityMeasure_thresholdExcessMeasure`,
  `ProbabilityTheory.cdf_thresholdExcessMeasure`,
  `ProbabilityTheory.survivalFun_thresholdExcessMeasure`,
  `ProbabilityTheory.thresholdExcessMeasure_thresholdExcessMeasure`: probability, CDF, survival, and
  iterated conditioning properties of threshold excess laws.
* `ProbabilityTheory.integrable_id_thresholdExcessMeasure`,
  `ProbabilityTheory.integrableOn_survivalFun_Ioi_of_max`,
  `ProbabilityTheory.integral_id_thresholdExcessMeasure_eq_meanResidualLife`,
  `ProbabilityTheory.meanResidualLife_pos`: Tonelli tail-integral identity and strict positivity of
  mean residual life under positive-part integrability.
* `ProbabilityTheory.thresholdExcessMeasure_generalizedParetoMeasure`,
  `ProbabilityTheory.meanResidualLife_generalizedParetoMeasure`,
  `ProbabilityTheory.eq_generalizedParetoMeasure_iff_meanResidualLife`,
  `ProbabilityTheory.eq_generalizedParetoMeasure_iff_integral_thresholdExcessMeasure`: generalized
  Pareto threshold stability and converse affine mean residual life characterization.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Threshold Excess Measures, Cumulative Distributions, and Composition -/
/-- The *threshold excess measure* `μ_u` of `μ` above `u : ℝ`, defined as the pushforward of the
conditional measure `cond μ (Ioi u)` along `x ↦ x - u`. -/
noncomputable def thresholdExcessMeasure (μ : Measure ℝ) (u : ℝ) : Measure ℝ :=
  (cond μ (Ioi u)).map (fun x ↦ x - u)

/-- Definitional unfolding of `thresholdExcessMeasure` as `(cond μ (Ioi u)).map (· - u)`. -/
@[grind =] theorem thresholdExcessMeasure_def (μ : Measure ℝ) (u : ℝ) :
    thresholdExcessMeasure μ u = (cond μ (Ioi u)).map (fun x ↦ x - u) := (rfl)

/-- The threshold excess measure of the zero measure vanishes at every threshold `u : ℝ`. -/
@[simp] theorem thresholdExcessMeasure_zero (u : ℝ) :
    thresholdExcessMeasure (0 : Measure ℝ) u = 0 :=
    by rw [thresholdExcessMeasure_def, cond_eq_zero_of_meas_eq_zero (by simp), Measure.map_zero]

/-- When `μ` is a Borel probability measure with `cdf μ u = 1`, `thresholdExcessMeasure μ u = 0`. -/
theorem thresholdExcessMeasure_eq_zero_of_cdf_eq_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {u :
    ℝ} (hu : cdf μ u = 1) : thresholdExcessMeasure μ u = 0 := by
  have h0 : μ (Ioi u) = 0 := (measureReal_eq_zero_iff (h := measure_ne_top μ _)).mp <| by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hu, sub_self]
  rw [thresholdExcessMeasure_def, cond_eq_zero_of_meas_eq_zero h0, Measure.map_zero]

/-- For a Borel probability measure `μ` and threshold `u` with `cdf μ u < 1`,
`thresholdExcessMeasure μ u` is a probability measure. -/
theorem isProbabilityMeasure_thresholdExcessMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ}
    (hu : cdf μ u < 1) : IsProbabilityMeasure (thresholdExcessMeasure μ u) := by
  have hne : μ (Ioi u) ≠ 0 := fun h0 ↦ by
    have hr : μ.real (Ioi u) = 0 := by simp [measureReal_def, h0]
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hr; linarith
  let _ : IsProbabilityMeasure (cond μ (Ioi u)) := cond_isProbabilityMeasure hne
  rw [thresholdExcessMeasure_def]; infer_instance

/-- Every threshold excess measure assigns zero mass to `(-∞, 0]`. -/
theorem thresholdExcessMeasure_Iic_zero (μ : Measure ℝ) (u : ℝ) :
    thresholdExcessMeasure μ u (Iic 0) = 0 := by
  rw [thresholdExcessMeasure_def, Measure.map_apply (by fun_prop) measurableSet_Iic,
    cond_apply measurableSet_Ioi]
  have hemp : Ioi u ∩ ((fun x : ℝ ↦ x - u) ⁻¹' Iic 0) = ∅ := eq_empty_of_forall_notMem fun x hx ↦
    by simp only [mem_inter_iff, mem_Ioi, mem_preimage, mem_Iic] at hx; linarith
  rw [hemp, measure_empty, mul_zero]

/-- Every threshold excess measure assigns zero mass to `(-∞, 0)`. -/
theorem thresholdExcessMeasure_Iio_zero (μ : Measure ℝ) (u : ℝ) :
    thresholdExcessMeasure μ u (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self (thresholdExcessMeasure_Iic_zero μ u)

/-- Cumulative distribution function of `thresholdExcessMeasure μ u` when `cdf μ u < 1`:
`0` for `y < 0` and `(cdf μ (u + y) - cdf μ u) / (1 - cdf μ u)` for `0 ≤ y`. -/
theorem cdf_thresholdExcessMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ} (hu : cdf μ u <
    1) (y : ℝ) : cdf (thresholdExcessMeasure μ u) y = if y < 0 then 0 else (cdf μ (u + y) - cdf μ u)
    / (1 - cdf μ u) := by
  let _ := isProbabilityMeasure_thresholdExcessMeasure (μ := μ) hu
  have hne : μ (Ioi u) ≠ 0 := fun h0 ↦ by
    have hr : μ.real (Ioi u) = 0 := by simp [measureReal_def, h0]
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hr; linarith
  let _ : IsProbabilityMeasure (cond μ (Ioi u)) := cond_isProbabilityMeasure hne
  rw [thresholdExcessMeasure_def, Measure.cdf_map _ _ (by fun_prop)]; split_ifs with hy
  · have hemp : Ioi u ∩ ((fun x : ℝ ↦ x - u) ⁻¹' Iic y) = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      by simp only [mem_inter_iff, mem_Ioi, mem_preimage, mem_Iic] at hx; linarith
    rw [measureReal_def, cond_apply measurableSet_Ioi, hemp, measure_empty, mul_zero,
      ENNReal.toReal_zero]
  · have hpre : Ioi u ∩ ((fun x : ℝ ↦ x - u) ⁻¹' Iic y) = Ioc u (u + y) := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_preimage, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
    rw [measureReal_def, cond_apply measurableSet_Ioi, hpre, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def, Measure.measureReal_Ioi_eq_one_sub_cdf,
      μ.measureReal_Ioc_eq_cdf_sub (le_add_of_nonneg_right (not_lt.mp hy)), div_eq_inv_mul]

/-- Survival function of `thresholdExcessMeasure μ u` on `[0, ∞)` when `cdf μ u < 1`:
`survivalFun (thresholdExcessMeasure μ u) y = survivalFun μ (u + y) / survivalFun μ u`. -/
theorem survivalFun_thresholdExcessMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {u y : ℝ} (hu :
    cdf μ u < 1) (hy : 0 ≤ y) : survivalFun (thresholdExcessMeasure μ u) y = survivalFun μ (u + y) /
    survivalFun μ u := by
  rw [survivalFun_def, survivalFun_def, survivalFun_def, cdf_thresholdExcessMeasure hu,
    ite_eq_right (not_lt.mpr hy)]; field_simp [(sub_pos.mpr hu).ne']; ring

/-- Below `0`, `survivalFun (thresholdExcessMeasure μ u) y = 1` whenever `cdf μ u < 1`. -/
theorem survivalFun_thresholdExcessMeasure_of_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] {u y : ℝ}
    (hu : cdf μ u < 1) (hy : y < 0) : survivalFun (thresholdExcessMeasure μ u) y = 1 := by
  rw [survivalFun_def, cdf_thresholdExcessMeasure hu, ite_eq_left hy, sub_zero]

/-- Iterated threshold conditioning: for nested thresholds `u ≤ v` with `cdf μ v < 1`,
`thresholdExcessMeasure (thresholdExcessMeasure μ u) (v - u) = thresholdExcessMeasure μ v`. -/
theorem thresholdExcessMeasure_thresholdExcessMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] {u v
    : ℝ} (huv : u ≤ v) (hv : cdf μ v < 1) : thresholdExcessMeasure (thresholdExcessMeasure μ u) (v -
    u) = thresholdExcessMeasure μ v := by
  have hu : cdf μ u < 1 := (monotone_cdf μ huv).trans_lt hv
  let _ := isProbabilityMeasure_thresholdExcessMeasure (μ := μ) hu
  have hvu_cdf : cdf (thresholdExcessMeasure μ u) (v - u) < 1 := by
    rw [cdf_thresholdExcessMeasure hu, ite_eq_right (not_lt.mpr (sub_nonneg.mpr huv)),
      add_sub_cancel, div_lt_one (sub_pos.mpr hu)]; linarith
  let _ := isProbabilityMeasure_thresholdExcessMeasure (μ := thresholdExcessMeasure μ u) hvu_cdf
  let _ := isProbabilityMeasure_thresholdExcessMeasure (μ := μ) hv
  refine Measure.eq_of_cdf _ _ ?_; ext y
  rw [cdf_thresholdExcessMeasure hvu_cdf, cdf_thresholdExcessMeasure hv]; split_ifs with hy
  · rfl
  · have h1 : ¬v - u + y < 0 := not_lt.mpr (add_nonneg (sub_nonneg.mpr huv) (not_lt.mp hy))
    have h2 : ¬v - u < 0 := not_lt.mpr (sub_nonneg.mpr huv)
    rw [cdf_thresholdExcessMeasure hu, ite_eq_right h1, cdf_thresholdExcessMeasure hu,
      ite_eq_right h2, show u + (v - u + y) = v + y by ring, add_sub_cancel]
    have hdu := (sub_pos.mpr hu).ne'; have hdv := (sub_pos.mpr hv).ne'
    have hdvu : 1 - (cdf μ v - cdf μ u) / (1 - cdf μ u) ≠ 0 := by
      rw [show 1 - (cdf μ v - cdf μ u) / (1 - cdf μ u) = (1 - cdf μ v) / (1 - cdf μ u) by
        field_simp [hdu]; ring]
      exact div_ne_zero hdv hdu
    field_simp [hdu, hdv, hdvu]; ring

/-! ### 2. Tonelli Tail Integral and Mean Residual Life Bridge -/
private theorem lintegral_ofReal_survivalFun_Ioi_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ)
    : ∫⁻ t in Ioi u, ENNReal.ofReal (survivalFun μ t) = ∫⁻ x, ENNReal.ofReal (max (x - u) 0) ∂μ :=
    by
  have hshift : ∫⁻ t in Ioi u, ENNReal.ofReal (survivalFun μ t) =
      ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (survivalFun μ (u + v)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_left_eq_self (fun v ↦ (Ioi (0 : ℝ)).indicator
        (fun v ↦ ENNReal.ofReal (survivalFun μ (u + v))) v) (-u)]
    refine lintegral_congr fun t ↦ ?_; by_cases ht : t ∈ Ioi u
    · rw [indicator_of_mem ht, indicator_of_mem (by simp only [mem_Ioi] at ht ⊢; linarith),
        add_neg_cancel_left]
    · rw [indicator_of_notMem ht,
        indicator_of_notMem (by simp only [mem_Ioi, not_lt] at ht ⊢; linarith)]
  rw [hshift, lintegral_eq_lintegral_meas_lt μ (f := fun x : ℝ ↦ max (x - u) 0)
    (ae_of_all _ fun _ ↦ le_max_right _ _) (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  congr 1; ext x; simp only [mem_Ioi, mem_ofPred_eq, lt_max_iff, hs.not_gt, or_false]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem integrable_max_sub_of_integrable_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ max x 0) μ) (u : ℝ) :
    Integrable (fun x : ℝ ↦ max (x - u) 0) μ := by
  refine (hint.add (integrable_const (|u|))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _)]; rcases le_or_gt x u with hxu | hux
  · rw [max_eq_right (sub_nonpos.mpr hxu)]; exact add_nonneg (le_max_right x 0) (abs_nonneg u)
  · rw [max_eq_left (sub_nonneg.mpr hux.le)]; change x - u ≤ max x 0 + |u|
    linarith [le_max_left x 0, neg_le_abs u]

/-- Under positive-part integrability `Integrable (fun x ↦ max x 0) μ`, the excess `(x - u)` is
integrable on `Ioi u`. -/
theorem integrableOn_sub_Ioi_of_integrable_max {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint :
    Integrable (fun x : ℝ ↦ max x 0) μ) (u : ℝ) : IntegrableOn (fun x : ℝ ↦ x - u) (Ioi u) μ := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (integrable_max_sub_of_integrable_max hint u).congr (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioi u
  · simp [hx, max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hx).le)]
  · simp [hx, max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]

/-- Under positive-part integrability `Integrable (fun x ↦ max x 0) μ`, the identity is integrable
under `thresholdExcessMeasure μ u` for every `u : ℝ`. -/
theorem integrable_id_thresholdExcessMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint :
    Integrable (fun x : ℝ ↦ max x 0) μ) (u : ℝ) : Integrable id (thresholdExcessMeasure μ u) := by
  rw [thresholdExcessMeasure_def, integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
  by_cases h0 : μ (Ioi u) = 0
  · rw [cond_eq_zero_of_meas_eq_zero h0]; exact integrable_zero_measure
  · rw [cond, integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))
      (ENNReal.inv_ne_top.mpr h0)]; exact integrableOn_sub_Ioi_of_integrable_max hint u

/-- Under `Integrable id μ`, the identity is integrable under `thresholdExcessMeasure μ u`. -/
theorem integrable_id_thresholdExcessMeasure_of_integrable_id {μ : Measure ℝ} [IsProbabilityMeasure
    μ] (hint : Integrable id μ) (u : ℝ) : Integrable id (thresholdExcessMeasure μ u) :=
  integrable_id_thresholdExcessMeasure (hint.sup (integrable_zero _ _ _)) u

/-- Under positive-part integrability `Integrable (fun x ↦ max x 0) μ`, `survivalFun μ` is Lebesgue
integrable on `(u, ∞)` for every `u : ℝ`. -/
theorem integrableOn_survivalFun_Ioi_of_max {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint :
    Integrable (fun x : ℝ ↦ max x 0) μ) (u : ℝ) : IntegrableOn (survivalFun μ) (Ioi u) := by
  have hmax := integrable_max_sub_of_integrable_max hint u
  rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
    (measurable_survivalFun μ).aestronglyMeasurable (ae_of_all _ fun t ↦ survivalFun_nonneg μ t),
    lintegral_ofReal_survivalFun_Ioi_eq μ u]
  exact (lintegral_ofReal_ne_top_iff_integrable hmax.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ le_max_right _ _)).mpr hmax

/-- Tonelli tail-integral identity under positive-part integrability:
`∫ t in Ioi u, survivalFun μ t = ∫ x in Ioi u, (x - u) ∂μ`. -/
theorem integral_survivalFun_Ioi_eq_setIntegral_sub_of_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ max x 0) μ) (u : ℝ) :
    ∫ t in Ioi u, survivalFun μ t = ∫ x in Ioi u, (x - u) ∂μ := by
  have hmax := integrable_max_sub_of_integrable_max hint u
  rw [integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Ioi u))
      (ae_of_all _ fun t ↦ survivalFun_nonneg μ t) (measurable_survivalFun μ).aestronglyMeasurable,
    lintegral_ofReal_survivalFun_Ioi_eq μ u, ← integral_eq_lintegral_of_nonneg_ae (μ := μ)
      (ae_of_all _ fun x : ℝ ↦ le_max_right (x - u) 0) hmax.aestronglyMeasurable,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); by_cases hx : x ∈ Ioi u
  · simp [hx, max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hx).le)]
  · simp [hx, max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]

/-- Exact bridge between the threshold excess expectation and `meanResidualLife`: for any Borel
probability measure `μ` with `Integrable (fun x ↦ max x 0) μ` and any `u : ℝ`,
`∫ y, y ∂thresholdExcessMeasure μ u = meanResidualLife μ u`. -/
theorem integral_id_thresholdExcessMeasure_eq_meanResidualLife {μ : Measure ℝ} [IsProbabilityMeasure
    μ] (hint : Integrable (fun x : ℝ ↦ max x 0) μ) (u : ℝ) :
    (∫ y, y ∂thresholdExcessMeasure μ u) = meanResidualLife μ u := by
  by_cases hu : cdf μ u < 1
  · rw [thresholdExcessMeasure_def, integral_map (f := fun y : ℝ ↦ y) (by fun_prop) (by fun_prop),
      meanResidualLife_def, integral_survivalFun_Ioi_eq_setIntegral_sub_of_max hint u,
      survivalFun_eq_measureReal_Ioi]
    have hpos : 0 < μ.real (Ioi u) := Measure.measureReal_Ioi_eq_one_sub_cdf μ u ▸ sub_pos.mpr hu
    have hsmul := Measure.toNNReal_smul_integral_cond_eq_setIntegral μ (Ioi u)
      (fun x : ℝ ↦ x - u) (measure_ne_top μ _)
    rw [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def] at hsmul
    exact eq_div_of_mul_eq hpos.ne' (by linarith)
  · have hu1 : cdf μ u = 1 := le_antisymm (cdf_le_one μ u) (not_lt.mp hu)
    rw [thresholdExcessMeasure_eq_zero_of_cdf_eq_one hu1, integral_zero_measure,
      meanResidualLife_of_survivalFun_eq_zero (by rw [survivalFun_def, hu1, sub_self])]

/-- Specialization of `integral_id_thresholdExcessMeasure_eq_meanResidualLife` to `Integrable id μ`.
-/
theorem integral_id_thresholdExcessMeasure_eq_meanResidualLife' {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable id μ) (u : ℝ) :
    (∫ y, y ∂thresholdExcessMeasure μ u) = meanResidualLife μ u :=
  integral_id_thresholdExcessMeasure_eq_meanResidualLife (hint.sup (integrable_zero _ _ _)) u

/-- Tonelli tail-integral formula for the threshold excess expectation:
`∫ y, y ∂thresholdExcessMeasure μ u = (1 - cdf μ u)⁻¹ * ∫ t in Ioi u, (1 - cdf μ t)`. -/
theorem integral_id_thresholdExcessMeasure_eq_inv_mul_setIntegral {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint : Integrable (fun x : ℝ ↦ max x 0) μ) (u : ℝ) :
    (∫ y, y ∂thresholdExcessMeasure μ u) = (1 - cdf μ u)⁻¹ * ∫ t in Ioi u, (1 - cdf μ t) := by
  rw [integral_id_thresholdExcessMeasure_eq_meanResidualLife hint u, meanResidualLife_def,
    div_eq_inv_mul]; simp_rw [survivalFun_def]

/-- Strict positivity of `meanResidualLife μ u` for `cdf μ u < 1` and
`Integrable (fun x ↦ max x 0) μ`. -/
theorem meanResidualLife_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ max x 0) μ) {u : ℝ} (hu : cdf μ u < 1) :
    0 < meanResidualLife μ u := by
  have hS : 0 < survivalFun μ u := survivalFun_pos_iff_cdf_lt_one.mpr hu
  rw [meanResidualLife_def]; refine div_pos ?_ hS
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    ((rightContinuous_survivalFun μ u).eventually (Ioi_mem_nhds (half_lt_self hS)))
  have hle : (survivalFun μ u / 2) * (δ / 2) ≤ ∫ t in Ioc u (u + δ / 2), survivalFun μ t := by
    have hc : ∫ _ in Ioc u (u + δ / 2), (survivalFun μ u / 2) = (survivalFun μ u / 2) * (δ / 2) :=
      by rw [setIntegral_const, smul_eq_mul, mul_comm, Real.volume_real_Ioc_of_le (by linarith)]
         ring_nf
    rw [← hc]; refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (integrableOn_survivalFun_Ioc μ u (u + δ / 2)) measurableSet_Ioc fun t ht ↦ (hsub ⟨?_,
      ht.1.le⟩).le
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]
  exact (lt_of_lt_of_le (by positivity) hle).trans_le
    (setIntegral_mono_set (integrableOn_survivalFun_Ioi_of_max hint u)
      (ae_of_all _ fun t ↦ survivalFun_nonneg μ t) (Eventually.of_forall fun _ ht ↦ ht.1))

/-- Strict positivity of `∫ y, y ∂thresholdExcessMeasure μ u` when `cdf μ u < 1` and
`Integrable (fun x ↦ max x 0) μ`. -/
theorem integral_id_thresholdExcessMeasure_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ max x 0) μ) {u : ℝ} (hu : cdf μ u < 1) :
    0 < ∫ y, y ∂thresholdExcessMeasure μ u :=
  integral_id_thresholdExcessMeasure_eq_meanResidualLife hint u ▸ meanResidualLife_pos hint hu

/-! ### 3. Generalized Pareto Threshold Stability and Affine Mean Residual Life Rigidity -/
/-- Threshold stability of `generalizedParetoMeasure`: for `0 < s`, `0 ≤ u`, and `0 < s + ξ * u`,
`thresholdExcessMeasure (generalizedParetoMeasure s ξ) u = generalizedParetoMeasure (s + ξ * u) ξ`.
-/
theorem thresholdExcessMeasure_generalizedParetoMeasure {s ξ u : ℝ} (hs : 0 < s) (hu : 0 ≤ u)
    (hw : 0 < s + ξ * u) : thresholdExcessMeasure (generalizedParetoMeasure s ξ) u =
      generalizedParetoMeasure (s + ξ * u) ξ :=
  map_sub_cond_generalizedParetoMeasure hs hu hw

/-- Mean of the threshold excess law of `generalizedParetoMeasure s ξ` above admissible `u ≥ 0`:
`∫ y, y ∂thresholdExcessMeasure (generalizedParetoMeasure s ξ) u = (s + ξ * u) / (1 - ξ)`. -/
theorem integral_id_thresholdExcessMeasure_generalizedParetoMeasure {s ξ u : ℝ} (hs : 0 < s)
    (hξ : ξ < 1) (hu : 0 ≤ u) (hw : 0 < s + ξ * u) :
    (∫ y, y ∂thresholdExcessMeasure (generalizedParetoMeasure s ξ) u) = (s + ξ * u) / (1 - ξ) := by
  rw [thresholdExcessMeasure_generalizedParetoMeasure hs hu hw,
    integral_id_generalizedParetoMeasure hw hξ]

/-- Affine mean residual life of `generalizedParetoMeasure s ξ` (`0 < s`, `ξ < 1`) at admissible
`u ≥ 0` (`0 < s + ξ * u`):
`meanResidualLife (generalizedParetoMeasure s ξ) u = (s + ξ * u) / (1 - ξ)`. -/
theorem meanResidualLife_generalizedParetoMeasure {s ξ u : ℝ} (hs : 0 < s) (hξ : ξ < 1) (hu : 0 ≤ u)
    (hw : 0 < s + ξ * u) : meanResidualLife (generalizedParetoMeasure s ξ) u = (s + ξ * u) / (1 - ξ)
    := by
  let _ := isProbabilityMeasure_generalizedParetoMeasure hs ξ
  rw [← integral_id_thresholdExcessMeasure_eq_meanResidualLife'
    ((integrable_id_generalizedParetoMeasure_iff hs).mpr hξ) u,
    integral_id_thresholdExcessMeasure_generalizedParetoMeasure hs hξ hu hw]

private theorem survivalFun_eq_of_affine_meanResidualLife {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s ξ : ℝ} (hs : 0 < s) (hξ : ξ < 1) (h0 : μ (Iic 0) = 0) (hint : Integrable id μ)
    (hcont : ContinuousOn (cdf μ) {u : ℝ | 0 ≤ u ∧ 0 < s + ξ * u})
    (hmrl : ∀ u : ℝ, 0 ≤ u → 0 < s + ξ * u →
      cdf μ u < 1 ∧ meanResidualLife μ u = (s + ξ * u) / (1 - ξ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu : 0 < s + ξ * u) :
    survivalFun μ u = if ξ = 0 then exp (-u / s) else (1 + ξ * u / s) ^ (-1 / ξ) := by
  let J : Set ℝ := {v : ℝ | 0 ≤ v ∧ 0 < s + ξ * v}
  have hsubJ : Icc 0 u ⊆ J := fun v hv ↦ ⟨hv.1, by rcases le_or_gt 0 ξ <;> nlinarith [hv.1, hv.2]⟩
  let I : ℝ → ℝ := fun v ↦ ∫ t in Ioi v, survivalFun μ t
  have hI_eq (v : ℝ) (hv : v ∈ J) : I v = survivalFun μ v * ((s + ξ * v) / (1 - ξ)) := by
    obtain ⟨hF, hm⟩ := hmrl v hv.1 hv.2; dsimp only [I]
    rw [← survivalFun_mul_meanResidualLife_eq (survivalFun_pos_iff_cdf_lt_one.mpr hF), hm]
  have hI_pos (v : ℝ) (hv : v ∈ J) : 0 < I v := by
    rw [hI_eq v hv]; exact mul_pos (survivalFun_pos_iff_cdf_lt_one.mpr (hmrl v hv.1 hv.2).1)
      (div_pos hv.2 (sub_pos.mpr hξ))
  have hI0 : I 0 = s / (1 - ξ) := by
    rw [hI_eq 0 ⟨le_rfl, by simpa using hs⟩, survivalFun_eq_one_of_measure_Iic_eq_zero h0, one_mul,
      mul_zero, add_zero]
  have hS_contJ : ContinuousOn (survivalFun μ) J :=
    (continuousOn_const.sub hcont).congr fun w _ ↦ survivalFun_def μ w
  have hI_sub (v : ℝ) (hv : v ∈ Icc 0 u) : I v = I u + ∫ t in v..u, survivalFun μ t := by
    dsimp only [I]; rw [intervalIntegral.integral_of_le hv.2, (Ioc_union_Ioi_eq_Ioi hv.2).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (integrableOn_survivalFun_Ioc μ v u) (integrableOn_survivalFun_Ioi hint u), add_comm]
  have hI_cont : ContinuousOn I (Icc 0 u) :=
    ((hS_contJ.mono hsubJ).mul ((by fun_prop : Continuous fun v ↦
      (s + ξ * v) / (1 - ξ)).continuousOn)).congr fun v hv ↦ hI_eq v (hsubJ hv)
  have hI_deriv (v : ℝ) (hv : v ∈ Ico 0 u) : HasDerivWithinAt I (-survivalFun μ v) (Ici v) v := by
    have hmem_gt : Icc 0 u ∈ 𝓝[>] v := mem_nhdsWithin.mpr
      ⟨Iio u, isOpen_Iio, hv.2, fun w ⟨hwu, hvw⟩ ↦ ⟨hv.1.trans (mem_Ioi.mp hvw).le, hwu.le⟩⟩
    have hd := (intervalIntegral.integral_hasDerivWithinAt_left (s := Ici v) (t := Ioi v)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv.2.le).mpr
        (integrableOn_survivalFun_Ioc μ v u))
      (measurable_survivalFun μ).aestronglyMeasurable.stronglyMeasurableAtFilter
      ((hS_contJ.mono hsubJ v ⟨hv.1, hv.2.le⟩).mono_of_mem_nhdsWithin hmem_gt)).const_add (I u)
    refine hd.congr_of_eventuallyEq ?_ (hI_sub v ⟨hv.1, hv.2.le⟩)
    filter_upwards [Icc_mem_nhdsGE hv.2] with w hw using hI_sub w ⟨hv.1.trans hw.1, hw.2⟩
  let g : ℝ → ℝ := fun v ↦ if ξ = 0 then (s / (1 - ξ)) * exp (-v / s)
    else (s / (1 - ξ)) * (1 + ξ * v / s) ^ (1 - 1 / ξ)
  have hg_pos (v : ℝ) (hv : v ∈ J) : 0 < g v := by
    dsimp only [g]; have hs1 : 0 < s / (1 - ξ) := div_pos hs (sub_pos.mpr hξ)
    have hw : 0 < 1 + ξ * v / s := by have := div_pos hv.2 hs; simpa [add_div, hs.ne'] using this
    split_ifs <;> positivity
  have hg_cont : ContinuousOn g (Icc 0 u) := fun v hv ↦ by
    have hw : 0 < 1 + ξ * v / s := by
      have := div_pos (hsubJ hv).2 hs; simpa [add_div, hs.ne'] using this
    dsimp only [g]; by_cases hξ0 : ξ = 0
    · simp only [hξ0, ↓reduceIte]; exact (Continuous.continuousAt (by fun_prop)).continuousWithinAt
    · simp only [hξ0, ↓reduceIte]
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := left; exact hw.ne'))
  have hlog_deriv (v : ℝ) (hv : v ∈ Ico 0 u) :
      HasDerivWithinAt (fun w ↦ log (I w) - log (g w)) 0 (Ici v) v := by
    have hvJ : v ∈ J := hsubJ ⟨hv.1, hv.2.le⟩
    have hdI : HasDerivWithinAt (fun w ↦ log (I w)) (-(1 - ξ) / (s + ξ * v)) (Ici v) v := by
      refine ((hI_deriv v hv).log (hI_pos v hvJ).ne').congr_deriv ?_
      rw [hI_eq v hvJ]
      have hSv := (survivalFun_pos_iff_cdf_lt_one.mpr (hmrl v hvJ.1 hvJ.2).1).ne'
      field_simp [hSv, hvJ.2.ne', (sub_pos.mpr hξ).ne']
    have hdg : HasDerivWithinAt (fun w ↦ log (g w)) (-(1 - ξ) / (s + ξ * v)) (Ici v) v := by
      dsimp only [g]; by_cases hξ0 : ξ = 0
      · subst hξ0; simp only [↓reduceIte, sub_zero, div_one, zero_mul, add_zero]
        have heq : (fun w ↦ log (s * exp (-w / s))) = fun w ↦ log s - w / s := by
          ext w; rw [log_mul hs.ne' (exp_pos _).ne', log_exp]; ring
        rw [heq]; exact (by simpa [neg_div] using
          ((hasDerivAt_id v).div_const s).const_sub (log s) : HasDerivAt _ _ v).hasDerivWithinAt
      · simp only [hξ0, ↓reduceIte]
        have hw : 0 < 1 + ξ * v / s := by have := div_pos hvJ.2 hs; simpa [add_div, hs.ne']
        have hinner : HasDerivAt (fun w ↦ 1 + ξ * w / s) (ξ / s) v := by
          simpa using (((hasDerivAt_id v).const_mul ξ).div_const s).const_add 1
        have hlog_in := ((hinner.log hw.ne').const_mul (1 - 1 / ξ)).const_add (log (s / (1 - ξ)))
        have heq_fn : (fun w ↦ log (s / (1 - ξ)) + (1 - 1 / ξ) * log (1 + ξ * w / s)) =ᶠ[𝓝 v]
            fun w ↦ log ((s / (1 - ξ)) * (1 + ξ * w / s) ^ (1 - 1 / ξ)) := by
          have hca : ContinuousAt (fun w ↦ 1 + ξ * w / s) v :=
            (by fun_prop : Continuous fun w ↦ 1 + ξ * w / s).continuousAt
          filter_upwards [hca.eventually (Ioi_mem_nhds hw)] with w hww
          rw [log_mul (div_pos hs (sub_pos.mpr hξ)).ne' (rpow_pos_of_pos hww _).ne', log_rpow hww]
        exact ((hlog_in.congr_of_eventuallyEq heq_fn.symm).congr_deriv <| by
          field_simp [hs.ne', hξ0, hw.ne', hvJ.2.ne']; ring).hasDerivWithinAt
    have hsub := hdI.sub hdg; rwa [sub_self] at hsub
  have hlog_cont : ContinuousOn (fun w ↦ log (I w) - log (g w)) (Icc 0 u) :=
    (hI_cont.log fun v hv ↦ (hI_pos v (hsubJ hv)).ne').sub
      (hg_cont.log fun v hv ↦ (hg_pos v (hsubJ hv)).ne')
  have hconst := constant_of_has_deriv_right_zero hlog_cont hlog_deriv u ⟨hu0, le_rfl⟩
  rw [hI0, show g 0 = s / (1 - ξ) by dsimp [g]; split_ifs <;> simp, sub_self, sub_eq_zero] at hconst
  have hIu_eq : I u = g u := by
    have := congrArg exp hconst
    rwa [exp_log (hI_pos u ⟨hu0, hu⟩), exp_log (hg_pos u ⟨hu0, hu⟩)] at this
  rw [hI_eq u ⟨hu0, hu⟩] at hIu_eq; dsimp only [g] at hIu_eq
  by_cases hξ0 : ξ = 0
  · subst hξ0; simp only [↓reduceIte, sub_zero, div_one, zero_mul, add_zero] at hIu_eq ⊢
    exact mul_right_cancel₀ hs.ne' (by linarith : survivalFun μ u * s = exp (-u / s) * s)
  · simp only [hξ0, ↓reduceIte] at hIu_eq ⊢
    have hw : 0 < 1 + ξ * u / s := by have := div_pos hu hs; simpa [add_div, hs.ne'] using this
    have hsplit : (1 + ξ * u / s) ^ (1 - 1 / ξ) = ((s + ξ * u) / s) * (1 + ξ * u / s) ^ (-1 / ξ) :=
      by rw [show (1 : ℝ) - 1 / ξ = 1 + (-1 / ξ) by ring, Real.rpow_add hw, Real.rpow_one]
         congr 1; field_simp
    rw [hsplit, show (s / (1 - ξ)) * (((s + ξ * u) / s) * (1 + ξ * u / s) ^ (-1 / ξ)) =
      (1 + ξ * u / s) ^ (-1 / ξ) * ((s + ξ * u) / (1 - ξ)) by
      field_simp [hs.ne', (sub_pos.mpr hξ).ne']] at hIu_eq
    exact mul_right_cancel₀ (div_pos hu (sub_pos.mpr hξ)).ne' hIu_eq

/-- Affine mean residual life rigidity (`meanResidualLife` form): among integrable Borel probability
measures `μ` on `ℝ` with `μ (Iic 0) = 0` and `cdf μ` continuous on `{u | 0 ≤ u ∧ 0 < s + ξ * u}`
(`0 < s`, `ξ < 1`), `μ = generalizedParetoMeasure s ξ` iff `cdf μ u < 1` and
`meanResidualLife μ u = (s + ξ * u) / (1 - ξ)` for all `u ≥ 0` with `0 < s + ξ * u`. -/
theorem eq_generalizedParetoMeasure_iff_meanResidualLife {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {s ξ : ℝ} (hs : 0 < s) (hξ : ξ < 1) (h0 : μ (Iic 0) = 0) (hint : Integrable id μ)
    (hcont : ContinuousOn (cdf μ) {u : ℝ | 0 ≤ u ∧ 0 < s + ξ * u}) :
    μ = generalizedParetoMeasure s ξ ↔ ∀ u : ℝ, 0 ≤ u → 0 < s + ξ * u →
      cdf μ u < 1 ∧ meanResidualLife μ u = (s + ξ * u) / (1 - ξ) := by
  refine ⟨fun hμ u hu0 hu ↦ ?_, fun hmrl ↦ ?_⟩
  · subst hμ; exact ⟨(cdf_generalizedParetoMeasure_lt_one_iff hs hu0).mpr hu,
      meanResidualLife_generalizedParetoMeasure hs hξ hu0 hu⟩
  · let _ := isProbabilityMeasure_generalizedParetoMeasure hs ξ
    refine Measure.eq_of_cdf _ _ ?_; ext x; by_cases hx0 : x ≤ 0
    · have h0_cdf : cdf μ 0 = 0 := by simp [cdf_eq_real, measureReal_def, h0]
      rw [le_antisymm (h0_cdf ▸ monotone_cdf μ hx0) (cdf_nonneg μ x),
        cdf_generalizedParetoMeasure_of_nonpos hs ξ hx0]
    · have hx_pos : 0 < x := not_le.mp hx0
      by_cases hwx : 0 < s + ξ * x
      · have hS := survivalFun_eq_of_affine_meanResidualLife hs hξ h0 hint hcont hmrl hx_pos.le hwx
        rw [survivalFun_def] at hS
        have hwx' : 0 < 1 + ξ * x / s := by have := div_pos hwx hs; simpa [add_div, hs.ne']
        rw [cdf_generalizedParetoMeasure_eq hs, ite_eq_right hx0]
        by_cases hξ0 : ξ = 0 <;> simp only [*, ↓reduceIte] at hS ⊢ <;> linarith
      · have hξ_neg : ξ < 0 := by by_contra h; nlinarith [not_lt.mp h, hx_pos]
        have hx_ge : -s / ξ ≤ x := (div_le_iff_of_neg hξ_neg).mpr (by linarith [not_lt.mp hwx])
        rw [cdf_generalizedParetoMeasure_eq_one_of_neg_div_le hs hξ_neg hx_ge]
        refine le_antisymm (cdf_le_one μ x) ?_
        have hpow_pos : 0 < -1 / ξ := div_pos_of_neg_of_neg (by norm_num) hξ_neg
        have hc : ContinuousAt (fun u : ℝ ↦ 1 - (1 + ξ * u / s) ^ (-1 / ξ)) (-s / ξ) := by
          fun_prop (disch := right; exact hpow_pos.le)
        have hval : (1 : ℝ) - (1 + ξ * (-s / ξ) / s) ^ (-1 / ξ) = 1 := by
          rw [show 1 + ξ * (-s / ξ) / s = 0 by field_simp [hs.ne', hξ_neg.ne]; ring,
            Real.zero_rpow hpow_pos.ne', sub_zero]
        have hlim : Tendsto (fun u : ℝ ↦ 1 - (1 + ξ * u / s) ^ (-1 / ξ)) (𝓝[<] (-s / ξ)) (𝓝 1) := by
          have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (-s / ξ)))
          rwa [hval] at ht
        have hle_lim : Tendsto (cdf μ) (𝓝[<] (-s / ξ)) (𝓝 1) := hlim.congr' <| by
          filter_upwards [Ioo_mem_nhdsLT (div_pos_of_neg_of_neg (neg_neg_of_pos hs) hξ_neg)]
            with u hu
          have huw : 0 < s + ξ * u := by have := (lt_div_iff_of_neg hξ_neg).mp hu.2; linarith
          have hSu := survivalFun_eq_of_affine_meanResidualLife hs hξ h0 hint hcont hmrl hu.1.le huw
          rw [survivalFun_def, ite_eq_right hξ_neg.ne] at hSu; linarith
        exact le_of_tendsto hle_lim (eventually_mem_nhdsWithin.mono fun u hu ↦
          monotone_cdf μ ((mem_Iio.mp hu).le.trans hx_ge))

/-- Affine mean residual life rigidity (`thresholdExcessMeasure` integral form): among integrable
Borel probability measures `μ` on `ℝ` with `μ (Iic 0) = 0` and `cdf μ` continuous on
`{u | 0 ≤ u ∧ 0 < s + ξ * u}` (`0 < s`, `ξ < 1`), `μ = generalizedParetoMeasure s ξ` iff
`cdf μ u < 1` and `∫ y, y ∂thresholdExcessMeasure μ u = (s + ξ * u) / (1 - ξ)` for all `u ≥ 0`
with `0 < s + ξ * u`. -/
theorem eq_generalizedParetoMeasure_iff_integral_thresholdExcessMeasure {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {s ξ : ℝ} (hs : 0 < s) (hξ : ξ < 1) (h0 : μ (Iic 0) = 0)
    (hint : Integrable id μ) (hcont : ContinuousOn (cdf μ) {u : ℝ | 0 ≤ u ∧ 0 < s + ξ * u}) :
    μ = generalizedParetoMeasure s ξ ↔ ∀ u : ℝ, 0 ≤ u → 0 < s + ξ * u →
      cdf μ u < 1 ∧ (∫ y, y ∂thresholdExcessMeasure μ u) = (s + ξ * u) / (1 - ξ) := by
  rw [eq_generalizedParetoMeasure_iff_meanResidualLife hs hξ h0 hint hcont]
  refine forall_congr' fun u ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [integral_id_thresholdExcessMeasure_eq_meanResidualLife' hint u]


end ProbabilityTheory
