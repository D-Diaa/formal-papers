module

public import PaperLib.Probability.ConvexOrder.UpperWasserstein

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional

/-!
# `L¹` CDF and Survival Representations for Wasserstein Transportation Functionals

This module establishes closed-form `L¹` cumulative distribution and survival function integral
identities for both the lower and upper `1`-Wasserstein transportation functionals via the symmetric
difference layer-cake formula on `(0, 1)`, together with sharpness witnesses showing failure of
the `L¹` CDF integral representation for every exponent `r > 1`.

## Main declarations

* `ProbabilityTheory.lintegral_enorm_quantile_sub_one_sub_eq_lintegral_one_sub_cdf_add`,
  `ProbabilityTheory.upperWassersteinEDist_one_eq_lintegral_one_sub_cdf_add`: unconditional
  extended `ℝ≥0∞` `L¹` CDF representation of `upperWassersteinEDist 1`.
* `ProbabilityTheory.intervalIntegral_abs_quantile_sub_eq_integral_abs_cdf_sub`,
  `ProbabilityTheory.intervalIntegral_abs_quantile_sub_eq_integral_abs_one_sub_cdf`,
  `ProbabilityTheory.intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_abs_cdf_add`,
  `intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_abs_one_sub_cdf_add`,
  `ProbabilityTheory.upperWassersteinDist_one_eq_integral_one_sub_abs_cdf_add`,
  `ProbabilityTheory.upperWassersteinDist_one_eq_integral_one_sub_abs_one_sub_cdf_add`:
  finite first-moment Bochner `L¹` CDF and survival identities.
* `ProbabilityTheory.upperWassersteinDist_one_twoPointMeasure_zero_one`,
  `ProbabilityTheory.exists_upperWassersteinDist_ne_integral_cdf_of_one_lt`: exact `r = 1`
  evaluation on `twoPointMeasure 0 1` and sharpness witness demonstrating failure for all `r > 1`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory symmDiff

namespace ProbabilityTheory

/-! ### 1. `L¹` (`r = 1`) CDF and Survival Representations -/

section LOneRepresentations

/-- **Upper `L¹ (0, 1)` quantile-antithetic integral formula**:
`∫⁻ u in Set.Ioo 0 1, ‖μ.quantile u - ν.quantile (1 - u)‖ₑ =
  ∫⁻ t, ENNReal.ofReal (1 - |cdf μ t + cdf ν t - 1|)`. -/
theorem lintegral_enorm_quantile_sub_one_sub_eq_lintegral_one_sub_cdf_add (μ ν : Measure ℝ) :
    ∫⁻ u in Set.Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile (1 - u)‖ₑ =
      ∫⁻ t, ENNReal.ofReal (1 - |cdf μ t + cdf ν t - 1|) := by
  change (∫⁻ u, ‖μ.quantile u - (ν.quantile ∘ fun x : ℝ ↦ 1 - x) u‖ₑ
      ∂(volume.restrict (Set.Ioo (0 : ℝ) 1))) = _
  rw [TauCeti.lintegral_enorm_sub_eq_lintegral_measure_symmDiff _
    (Measure.measurable_quantile μ).aemeasurable
    ((Measure.measurable_quantile ν).comp (by fun_prop)).aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  let a : ℝ := cdf μ t
  let b : ℝ := 1 - cdf ν t
  have ha0 : 0 ≤ a := cdf_nonneg μ t; have ha1 : a ≤ 1 := cdf_le_one μ t
  have hb0 : 0 ≤ b := sub_nonneg.mpr (cdf_le_one ν t)
  have hb1 : b ≤ 1 := sub_le_self 1 (cdf_nonneg ν t)
  have hS_meas : MeasurableSet
      ({u | μ.quantile u ≤ t} ∆ {u | (ν.quantile ∘ fun x : ℝ ↦ 1 - x) u ≤ t}) :=
    (measurableSet_le (Measure.measurable_quantile μ) measurable_const).symmDiff
      (measurableSet_le ((Measure.measurable_quantile ν).comp (by fun_prop)) measurable_const)
  rw [Measure.restrict_apply hS_meas]
  have hae : (({u | μ.quantile u ≤ t} ∆ {u | (ν.quantile ∘ fun x : ℝ ↦ 1 - x) u ≤ t}) ∩
      Set.Ioo 0 1) =ᵐ[volume] (Set.Ioo 0 (min a b) ∪ Set.Ioo (max a b) 1) := by
    filter_upwards [((Set.countable_singleton b).insert a).ae_notMem volume] with u hu
    simp only [mem_inter_iff, Set.mem_symmDiff, Set.mem_ofPred_eq, Function.comp_apply,
      mem_Ioo, mem_union]
    by_cases hu01 : 0 < u ∧ u < 1
    · have hua : u ≠ a := fun h ↦ hu (by simp [h])
      have hub : u ≠ b := fun h ↦ hu (by simp [h])
      have h1 : μ.quantile u ≤ t ↔ u < a := by
        rw [Measure.quantile_le_iff μ hu01.1 hu01.2]
        exact ⟨fun h ↦ lt_of_le_of_ne h hua, le_of_lt⟩
      have h2 : ν.quantile (1 - u) ≤ t ↔ b < u := by
        rw [Measure.quantile_le_iff ν (sub_pos.mpr hu01.2) (sub_lt_self 1 hu01.1)]
        have hle_iff : 1 - u ≤ cdf ν t ↔ b ≤ u := by dsimp [b]; constructor <;> intro h <;> linarith
        rw [hle_iff]; exact ⟨fun h ↦ lt_of_le_of_ne h hub.symm, le_of_lt⟩
      rw [h1, h2]
      refine ⟨fun ⟨h, _⟩ ↦ h.elim
          (fun ⟨hA, hB⟩ ↦ Or.inl ⟨hu01.1, lt_min hA ((not_lt.mp hB).lt_of_ne hub)⟩)
          (fun ⟨hB, hA⟩ ↦ Or.inr ⟨max_lt ((not_lt.mp hA).lt_of_ne hua.symm) hB, hu01.2⟩),
        fun h ↦ h.elim
          (fun ⟨_, hm⟩ ↦ ⟨Or.inl ⟨(lt_min_iff.mp hm).1, not_lt.mpr (lt_min_iff.mp hm).2.le⟩, hu01⟩)
          (fun ⟨hm, _⟩ ↦ ⟨Or.inr ⟨(max_lt_iff.mp hm).2, not_lt.mpr (max_lt_iff.mp hm).1.le⟩,
            hu01⟩)⟩
    · exact ⟨fun h ↦ absurd h.2 hu01, fun h ↦ h.elim
        (fun h1 ↦ absurd ⟨h1.1, h1.2.trans_le ((min_le_left a b).trans ha1)⟩ hu01)
        (fun h2 ↦ absurd ⟨(le_max_of_le_left ha0).trans_lt h2.1, h2.2⟩ hu01)⟩
  have hdisj : Disjoint (Set.Ioo 0 (min a b)) (Set.Ioo (max a b) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans_le min_le_max).not_gt h2.1
  rw [measure_congr hae, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
    sub_zero, ← ENNReal.ofReal_add (le_min ha0 hb0) (sub_nonneg.mpr (max_le ha1 hb1)),
    show min a b + (1 - max a b) = 1 - (max a b - min a b) by ring,
    max_sub_min_eq_abs,
    show b - a = -(cdf μ t + cdf ν t - 1) by dsimp [a, b]; ring, abs_neg]

/-- **Upper `1`-Wasserstein CDF representation**: for any probability measures `μ` and `ν` on `ℝ`,
`upperWassersteinEDist 1 μ ν = ∫⁻ t, ENNReal.ofReal (1 - |cdf μ t + cdf ν t - 1|)`. -/
theorem upperWassersteinEDist_one_eq_lintegral_one_sub_cdf_add (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    upperWassersteinEDist 1 μ ν = ∫⁻ t, ENNReal.ofReal (1 - |cdf μ t + cdf ν t - 1|) := by
  have hq : AEStronglyMeasurable (fun t ↦ μ.quantile t - ν.quantile (1 - t))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((Measure.measurable_quantile μ).sub ((Measure.measurable_quantile ν).comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
  rw [upperWassersteinEDist_eq_eLpNorm_quantile_sub_one_sub le_rfl ENNReal.one_ne_top,
    eLpNorm_one_eq_lintegral_eNorm hq,
    lintegral_enorm_quantile_sub_one_sub_eq_lintegral_one_sub_cdf_add]

private lemma integral_eq_of_lintegral_ofReal_eq {f g : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 1) (hf_nn : ∀ u, 0 ≤ f u)
    (hg_meas : Measurable g) (hg_nn : ∀ t, 0 ≤ g t)
    (heq : (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f u)) = ∫⁻ t, ENNReal.ofReal (g t)) :
    (∫ u in (0 : ℝ)..1, f u) = ∫ t, g t := by
  have hlhs : (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f u)) =
      ENNReal.ofReal (∫ u in (0 : ℝ)..1, f u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
      ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioo_of_le
        zero_le_one).mp hf_int) (ae_of_all _ hf_nn)]
  have hg_int : Integrable g volume := by
    refine (lintegral_ofReal_ne_top_iff_integrable hg_meas.aestronglyMeasurable
      (ae_of_all volume hg_nn)).mp ?_
    rw [← heq, hlhs]; exact ENNReal.ofReal_ne_top
  have hto := congrArg ENNReal.toReal (hlhs.symm.trans heq)
  rw [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ hf_nn u),
    ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all volume hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_nn)] at hto
  exact hto

/-- **Real-valued `L¹` CDF representation for `W₁`**: for probability measures `μ, ν` on `ℝ` with
finite first moments, `∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| = ∫ t, |cdf μ t - cdf ν t|`.
-/
theorem intervalIntegral_abs_quantile_sub_eq_integral_abs_cdf_sub {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| = ∫ t, |cdf μ t - cdf ν t| := by
  have hq_int : IntervalIntegrable (fun u ↦ |μ.quantile u - ν.quantile u|) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (((Measure.integrableOn_quantile_iff μ).mpr hμ).sub
      ((Measure.integrableOn_quantile_iff ν).mpr hν)).norm
  refine integral_eq_of_lintegral_ofReal_eq hq_int (fun _ ↦ abs_nonneg _)
    (continuous_abs.measurable.comp ((monotone_cdf μ).measurable.sub (monotone_cdf ν).measurable))
    (fun _ ↦ abs_nonneg _) ?_
  simpa only [Real.eNorm_eq_ofReal_abs] using
    TauCeti.lintegral_enorm_quantile_sub_eq_lintegral_enorm_cdf_sub μ ν

/-- Survival-function `1 - cdf` form of the `L¹` representation for `W₁`. -/
theorem intervalIntegral_abs_quantile_sub_eq_integral_abs_one_sub_cdf {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile u| =
      ∫ t, |(1 - cdf μ t) - (1 - cdf ν t)| := by
  rw [intervalIntegral_abs_quantile_sub_eq_integral_abs_cdf_sub hμ hν]
  refine integral_congr_ae (ae_of_all volume fun t ↦ ?_)
  dsimp only; rw [show (1 - cdf μ t) - (1 - cdf ν t) = -(cdf μ t - cdf ν t) by ring, abs_neg]

/-- **Real-valued `L¹` CDF representation for `upperWassersteinDist 1`**: for probability measures
`μ, ν` on `ℝ` with finite first moments,
`∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| =
  ∫ t, (1 - |cdf μ t + cdf ν t - 1|)`. -/
theorem intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_abs_cdf_add
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| =
      ∫ t, (1 - |cdf μ t + cdf ν t - 1|) := by
  have hν_int : Integrable (fun u ↦ ν.quantile (1 - u)) unitUniformMeasure := by
    change Integrable (ν.quantile ∘ (fun u : ℝ ↦ 1 - u)) unitUniformMeasure
    have hq : Integrable ν.quantile unitUniformMeasure := by
      simpa only [IntegrableOn, ← unitUniformMeasure_eq_Ioo] using
        (Measure.integrableOn_quantile_iff ν).mpr hν
    exact (measurePreserving_one_sub_unitUniformMeasure.integrable_comp_of_integrable hq).congr
      (ae_of_all _ fun _ ↦ rfl)
  have hq_int : IntervalIntegrable (fun u ↦ |μ.quantile u - ν.quantile (1 - u)|) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one, IntegrableOn,
      ← unitUniformMeasure_eq_Ioo]
    have hμ_int := (Measure.integrableOn_quantile_iff μ).mpr hμ
    rw [IntegrableOn, ← unitUniformMeasure_eq_Ioo] at hμ_int
    exact (hμ_int.sub hν_int).norm
  have hnonneg (t : ℝ) : 0 ≤ 1 - |cdf μ t + cdf ν t - 1| := by
    have habs : |cdf μ t + cdf ν t - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [cdf_nonneg μ t, cdf_nonneg ν t], by linarith [cdf_le_one μ t, cdf_le_one ν t]⟩
    linarith
  have hmeas : Measurable fun t : ℝ ↦ 1 - |cdf μ t + cdf ν t - 1| :=
    measurable_const.sub (continuous_abs.measurable.comp
      (((monotone_cdf μ).measurable.add (monotone_cdf ν).measurable).sub_const 1))
  refine integral_eq_of_lintegral_ofReal_eq hq_int (fun _ ↦ abs_nonneg _) hmeas hnonneg ?_
  simpa only [Real.eNorm_eq_ofReal_abs] using
    lintegral_enorm_quantile_sub_one_sub_eq_lintegral_one_sub_cdf_add μ ν

/-- Survival-function `1 - cdf` form of the `L¹` representation for `upperWassersteinDist 1`. -/
theorem intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_abs_one_sub_cdf_add
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ u in (0 : ℝ)..1, |μ.quantile u - ν.quantile (1 - u)| =
      ∫ t, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) := by
  rw [intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_abs_cdf_add hμ hν]
  refine integral_congr_ae (ae_of_all volume fun t ↦ ?_)
  dsimp only
  rw [show (1 - cdf μ t) + (1 - cdf ν t) - 1 = -(cdf μ t + cdf ν t - 1) by ring, abs_neg]

/-- Real-valued `upperWassersteinDist 1` CDF formula under `MemLp id 1` hypotheses. -/
theorem upperWassersteinDist_one_eq_integral_one_sub_abs_cdf_add {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    upperWassersteinDist 1 μ ν = ∫ t, (1 - |cdf μ t + cdf ν t - 1|) := by
  have hμ1 : MemLp id (ENNReal.ofReal 1) μ := by simpa using memLp_one_iff_integrable.mpr hμ
  have hν1 : MemLp id (ENNReal.ofReal 1) ν := by simpa using memLp_one_iff_integrable.mpr hν
  have h := upperWassersteinDist_rpow_eq_intervalIntegral_quantile_sub_one_sub le_rfl hμ1 hν1
  simp only [Real.rpow_one] at h
  exact h.trans (intervalIntegral_abs_quantile_sub_one_sub_eq_integral_one_sub_abs_cdf_add hμ hν)

/-- Real-valued `upperWassersteinDist 1` survival formula under `Integrable id` hypotheses. -/
theorem upperWassersteinDist_one_eq_integral_one_sub_abs_one_sub_cdf_add {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    upperWassersteinDist 1 μ ν = ∫ t, (1 - |(1 - cdf μ t) + (1 - cdf ν t) - 1|) := by
  rw [upperWassersteinDist_one_eq_integral_one_sub_abs_cdf_add hμ hν]
  refine integral_congr_ae (ae_of_all volume fun t ↦ ?_)
  dsimp only
  rw [show (1 - cdf μ t) + (1 - cdf ν t) - 1 = -(cdf μ t + cdf ν t - 1) by ring, abs_neg]

end LOneRepresentations

/-! ### 2. `r = 1` Evaluation and `r > 1` Sharpness Witnesses -/

section Witnesses

/-- Exact `L¹` evaluation `upperWassersteinDist 1 μ μ = 1 = ∫ t, (1 - |2 * cdf μ t - 1|)` on
`μ = twoPointMeasure 0 1`. -/
theorem upperWassersteinDist_one_twoPointMeasure_zero_one :
    upperWassersteinDist 1 (twoPointMeasure 0 1) (twoPointMeasure 0 1) = 1 := by
  let μ := twoPointMeasure 0 1
  have hμ_int : Integrable id μ := by
    have hint : ∀ x : ℝ, Integrable id (Measure.dirac x) := fun x ↦ integrable_dirac (by simp)
    dsimp only [μ]; rw [twoPointMeasure_def]
    exact ((hint 0).smul_measure (by simp)).add_measure ((hint 1).smul_measure (by simp))
  rw [upperWassersteinDist_one_eq_integral_one_sub_abs_cdf_add hμ_int hμ_int]
  have hfun : (fun t : ℝ ↦ 1 - |cdf μ t + cdf μ t - 1|) =
      (Set.Ico (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t; dsimp only [μ]
    rw [cdf_twoPointMeasure (by norm_num : (0 : ℝ) < 1)]
    by_cases h0 : t < 0
    · simp [h0, (by linarith : t < 1)]
    · by_cases h1 : t < 1 <;> simp [h0, not_lt.mp h0, h1]
      norm_num
  rw [hfun, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico_of_le zero_le_one, sub_zero, mul_one]

/-- **Sharpness witness for `r > 1`**: for every `r > 1`, the `L¹` CDF integral identity fails
on `μ = twoPointMeasure 0 2` and `ν = Measure.dirac 0` (both in the power form and the root form).
-/
theorem exists_upperWassersteinDist_ne_integral_cdf_of_one_lt {r : ℝ} (hr : 1 < r) :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      upperWassersteinDist r μ ν ^ r ≠ ∫ t, (1 - |cdf μ t + cdf ν t - 1|) ∧
      upperWassersteinDist r μ ν ≠ ∫ t, (1 - |cdf μ t + cdf ν t - 1|) := by
  let μ : Measure ℝ := twoPointMeasure 0 2
  let ν : Measure ℝ := Measure.dirac 0
  refine ⟨μ, ν, inferInstance, inferInstance, ?_⟩
  have hr0 : 0 < r := by linarith
  have hp0 : ENNReal.ofReal r ≠ 0 :=
    (zero_lt_one.trans_le (ENNReal.one_le_ofReal.mpr hr.le)).ne'
  have hval_lint : ∫⁻ x : ℝ, edist x 0 ^ r ∂μ = ENNReal.ofReal (2 ^ (r - 1)) := by
    rw [show μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ) from
        twoPointMeasure_def 0 2,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_edist_left.pow_const r),
      lintegral_dirac' _ (measurable_edist_left.pow_const r)]
    simp only [edist_self, ENNReal.zero_rpow_of_pos hr0, smul_eq_mul, mul_zero, zero_add]
    have h2 : edist (2 : ℝ) 0 ^ r = ENNReal.ofReal ((2 : ℝ) ^ r) := by
      rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg zero_le_two,
        ENNReal.ofReal_rpow_of_nonneg zero_le_two hr0.le]
    have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
      rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [h2, hhalf, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  have hW_dist : upperWassersteinDist r μ ν = 2 ^ (1 - 1 / r) := by
    have hW_edist : upperWassersteinEDist (ENNReal.ofReal r) μ ν =
        ENNReal.ofReal (2 ^ (1 - 1 / r)) := by
      rw [upperWassersteinEDist_dirac_right,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
          measurable_edist_left.aestronglyMeasurable,
        ENNReal.toReal_ofReal hr0.le]
      simp only [eNorm_eq_self]
      rw [hval_lint, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg zero_le_two _) (by positivity),
        ← Real.rpow_mul zero_le_two]
      congr 2; field_simp [hr0.ne']
    rw [upperWassersteinDist_def, hW_edist, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_two _)]
  have hW_pow : upperWassersteinDist r μ ν ^ r = 2 ^ (r - 1) := by
    rw [hW_dist, ← Real.rpow_mul zero_le_two]; congr 1; field_simp [hr0.ne']
  have hcdf_int : ∫ t, (1 - |cdf μ t + cdf ν t - 1|) = 1 := by
    have hcdf_ν (t : ℝ) : cdf ν t = if 0 ≤ t then 1 else 0 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' 0 measurableSet_Iic]
      by_cases h : (0 : ℝ) ≤ t <;> simp [h]
    have hfun : (fun t : ℝ ↦ 1 - |cdf μ t + cdf ν t - 1|) =
        (Set.Ico (0 : ℝ) 2).indicator (fun _ ↦ (1 / 2 : ℝ)) := by
      ext t; rw [cdf_twoPointMeasure (by norm_num : (0 : ℝ) < 2), hcdf_ν]
      by_cases h0 : t < 0
      · simp [h0, not_le.mpr h0, (by linarith : t < 2)]
      · by_cases h2 : t < 2 <;> simp [h0, not_lt.mp h0, h2]; norm_num
    rw [hfun, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ico_of_le zero_le_two, sub_zero]; norm_num
  have hgt1 : 1 < (2 : ℝ) ^ (r - 1) := by
    simpa only [Real.rpow_zero] using
      Real.strictMono_rpow_of_base_gt_one one_lt_two (sub_pos.mpr hr)
  have hgt2 : 1 < (2 : ℝ) ^ (1 - 1 / r) := by
    simpa only [Real.rpow_zero] using
      Real.strictMono_rpow_of_base_gt_one one_lt_two (sub_pos.mpr ((div_lt_one hr0).mpr hr))
  rw [hW_pow, hW_dist, hcdf_int]
  exact ⟨hgt1.ne', hgt2.ne'⟩

end Witnesses

end ProbabilityTheory

end

end
