module

public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Rockafellar–Uryasev Minimizer Interval, CVaR Stability, and Empirical Sampling Estimators

This module develops quantitative stability, exact tail-integral, and finite-sample estimation
results for Value-at-Risk ($\mathrm{VaR}_\beta$) and Conditional Value-at-Risk
($\mathrm{CVaR}_\beta$ / Expected Shortfall):

1. **Rockafellar–Uryasev minimizer interval and continuous-CDF tail integral**:
   identifies `Measure.upperQuantile μ β = sSup {t | cdf μ t ≤ β}`
   (`PaperLib.ProbabilityTheory.upperQuantile_eq_sSup_cdf_le`), characterizes the complete set of
   global minimizers of `rockafellarUryasevObj μ β` as the closed quantile interval
   `[μ.quantile β, μ.upperQuantile β]`
   (`PaperLib.ProbabilityTheory.isMinOn_rockafellarUryasevObj_iff`), proves the continuous-CDF
   tail-expectation formula `(1 - β)⁻¹ * ∫ x in Ici (μ.quantile β), x ∂μ`
   (`PaperLib.ProbabilityTheory.expectedShortfall_eq_tail_integral_of_continuousAt_cdf`), and gives
   a discrete counterexample showing the continuity hypothesis cannot be omitted.
2. **$L^1$ / $L^2$ CVaR Lipschitz stability and $\mathrm{VaR}$ weak convergence**:
   proves `|rvExpectedShortfall P β X - rvExpectedShortfall P β Y| ≤ (1 - β)⁻¹ * ∫ |X - Y| ∂P`
   (`PaperLib.ProbabilityTheory.abs_rvExpectedShortfall_sub_le`) and its `L²` Cauchy–Schwarz
   corollary, deduces CVaR convergence from `L²` convergence
   (`PaperLib.ProbabilityTheory.tendsto_rvExpectedShortfall_of_tendsto_Lp`), and proves `VaR`
   convergence from `TendstoInDistribution` at unique-quantile levels
   (`PaperLib.ProbabilityTheory.tendsto_rvValueAtRisk_of_tendstoInDistribution`).
3. **Order-statistic sampling algorithm, tail-mean vs excess-loss estimators, and downward bias**:
   defines the threshold index `PaperLib.ProbabilityTheory.algThresholdIdx` for sorted samples,
   proves it matches `finVaR`, identifies the exact discrepancy between the two CVaR estimators
   (with strict separation witness), proves the finite-sample downward bias
   `∫ ω, finCVaR (fun _ ↦ (L + 1 : ℝ)⁻¹) β (fun l ↦ X l ω) ∂P ≤ rvExpectedShortfall P β (X 0)`,
   and exhibits strict downward bias for two i.i.d. `Uniform(0, 1)` samples at `β = 1 / 2`.

All declarations are proved using only standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.algThresholdIdx`: order-statistic threshold index `k_β` for a finite
  probability vector at confidence level `β ∈ (0, 1)`.
* `PaperLib.ProbabilityTheory.cvarTailMeanEst`: tail-mean CVaR estimator on a finite weighted space.

## Main results

* `PaperLib.ProbabilityTheory.upperQuantile_eq_sSup_cdf_le`,
  `PaperLib.ProbabilityTheory.isMinOn_rockafellarUryasevObj_iff`,
  `PaperLib.ProbabilityTheory.cdf_quantile_eq_of_continuousAt`,
  `PaperLib.ProbabilityTheory.expectedShortfall_eq_tail_integral_of_continuousAt_cdf`,
  `PaperLib.ProbabilityTheory.rvExpectedShortfall_eq_tail_integral_of_continuousAt_cdf`,
  `PaperLib.ProbabilityTheory.exists_expectedShortfall_ne_tail_integral`.
* `PaperLib.ProbabilityTheory.abs_rvExpectedShortfall_sub_le`,
  `PaperLib.ProbabilityTheory.abs_rvExpectedShortfall_sub_le_norm_Lp`,
  `PaperLib.ProbabilityTheory.tendsto_rvExpectedShortfall_of_tendsto_Lp`,
  `PaperLib.ProbabilityTheory.tendsto_rvValueAtRisk_of_tendstoInDistribution`.
* `PaperLib.ProbabilityTheory.algThresholdIdx_def`,
  `PaperLib.ProbabilityTheory.algThresholdIdx_spec`,
  `PaperLib.ProbabilityTheory.algThresholdIdx_unique`,
  `PaperLib.ProbabilityTheory.algVaR_eq_finVaR`,
  `PaperLib.ProbabilityTheory.cvarTailMeanEst_def`,
  `PaperLib.ProbabilityTheory.cvarTailMeanEst_sub_finCVaR`,
  `PaperLib.ProbabilityTheory.exists_cvarTailMeanEst_ne_finCVaR`,
  `PaperLib.ProbabilityTheory.integral_empiricalCVaR_le_rvExpectedShortfall`,
  `PaperLib.ProbabilityTheory.uniform_fin2_empiricalVaR_empiricalCVaR_lt`.

## References

* R. T. Rockafellar and S. Uryasev, *Optimization of conditional value-at-risk*, Journal of Risk
  2(3) (2000), 21–41, doi:10.21314/JOR.2000.038.
* R. T. Rockafellar and S. Uryasev, *Conditional value-at-risk for general loss distributions*,
  Journal of Banking & Finance 26(7) (2002), 1443–1471, doi:10.1016/S0378-4266(02)00271-6.
* G. C. Pflug, *Some remarks on the value-at-risk and the conditional value-at-risk*, in
  *Probabilistic Constrained Optimization*, Springer (2000), 272–281,
  doi:10.1007/978-1-4757-3150-7_15.
* C. Acerbi and D. Tasche, *On the coherence of expected shortfall*, Journal of Banking & Finance
  26(7) (2002), 1487–1503, doi:10.1016/S0378-4266(02)00283-2.
* A. Shapiro, D. Dentcheva, and A. Ruszczyński, *Lectures on Stochastic Programming: Modeling and
  Theory*, 2nd ed., SIAM (2014), doi:10.1137/1.9781611973433.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section RockafellarUryasevInterval

/-- For any Borel measure `μ` on `ℝ` and `β ∈ (0, 1)`, `μ.upperQuantile β` equals
`sSup {t : ℝ | cdf μ t ≤ β}`. -/
theorem upperQuantile_eq_sSup_cdf_le (μ : Measure ℝ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    μ.upperQuantile β = sSup {t : ℝ | cdf μ t ≤ β} := by
  have hne : {t : ℝ | cdf μ t ≤ β}.Nonempty :=
    ((tendsto_cdf_atBot μ).eventually (eventually_lt_nhds hβ.1)).exists.imp fun _ hx ↦ hx.le
  have hbdd : BddAbove {t : ℝ | cdf μ t ≤ β} := by
    obtain ⟨M, hM⟩ := Measure.nonempty_setOf_lt_cdf μ hβ.2
    refine ⟨M, fun t ht ↦ ?_⟩
    by_contra! hMt
    exact not_lt.mpr (ht.trans' (monotone_cdf μ hMt.le)) hM
  refine le_antisymm ?_ (csSup_le hne fun y hy ↦ ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : μ.upperQuantile β - ε < μ.upperQuantile β := sub_lt_self _ hε
    have hcdf : cdf μ (μ.upperQuantile β - ε) ≤ β := by
      by_contra! hgt
      exact hlt.not_ge (Measure.upperQuantile_le_of_lt_cdf μ hβ.1 hgt)
    linarith [le_csSup hbdd hcdf]
  · rw [Measure.upperQuantile_def]
    refine le_csInf (Measure.nonempty_setOf_lt_cdf μ hβ.2) fun z hz ↦ ?_
    by_contra! hzy
    exact hz.not_ge ((monotone_cdf μ hzy.le).trans hy)

private lemma rockafellarUryasevObj_sub_expectedShortfall_eq (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (t : ℝ) :
    rockafellarUryasevObj μ β t - expectedShortfall μ β =
      (1 - β)⁻¹ * ((∫ u in Set.Ioo 0 β, max (μ.quantile u - t) 0) +
        ∫ u in Set.Ioo β 1, max (t - μ.quantile u) 0) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hq_all : IntegrableOn μ.quantile (Set.Ioo 0 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hμ
  have hq_β : IntegrableOn μ.quantile (Set.Ioo β 1) :=
    hq_all.mono_set (Set.Ioo_subset_Ioo hβ.1.le le_rfl)
  have hcall : Integrable (fun x : ℝ ↦ max (x - t) 0) μ := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hμ t
  have hmax_all : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Set.Ioo 0 1) :=
    (Measure.measurePreserving_quantile μ).integrable_comp_of_integrable hcall
  have hmax_0β : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Set.Ioo 0 β) :=
    hmax_all.mono_set (Set.Ioo_subset_Ioo le_rfl hβ.2.le)
  have hmax_β1 : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Set.Ioo β 1) :=
    hmax_all.mono_set (Set.Ioo_subset_Ioo hβ.1.le le_rfl)
  have hsplit : ∫ u in Set.Ioo 0 1, max (μ.quantile u - t) 0 =
      (∫ u in Set.Ioo 0 β, max (μ.quantile u - t) 0) +
        ∫ u in Set.Ioo β 1, max (μ.quantile u - t) 0 := by
    have hunion : Set.Ioo (0 : ℝ) β ∪ Set.Ico β 1 = Set.Ioo 0 1 := by
      ext u
      simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ico]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.trans hβ.2⟩)
        (fun h2 ↦ ⟨hβ.1.trans_le h2.1, h2.2⟩),
        fun hu ↦ by
          rcases lt_or_ge u β with hlt | hge
          · exact Or.inl ⟨hu.1, hlt⟩
          · exact Or.inr ⟨hge, hu.2⟩⟩
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) β) (Set.Ico β 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico hmax_0β
      (hmax_all.mono_set (Set.Ico_subset_Ioo_left hβ.1)), integral_Ico_eq_integral_Ioo]
  have hsub_int : (∫ u in Set.Ioo β 1, max (μ.quantile u - t) 0) -
      ∫ u in Set.Ioo β 1, (μ.quantile u - t) =
      ∫ u in Set.Ioo β 1, max (t - μ.quantile u) 0 := by
    have hsub_on : IntegrableOn (fun u ↦ μ.quantile u - t) (Set.Ioo β 1) :=
      hq_β.sub (integrableOn_const (by simp))
    rw [← integral_sub hmax_β1 hsub_on]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rcases le_total (μ.quantile u) t with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  have hq_sub : ∫ u in Set.Ioo β 1, (μ.quantile u - t) =
      (∫ u in Set.Ioo β 1, μ.quantile u) - (1 - β) * t := by
    rw [integral_sub hq_β (integrableOn_const (by simp)), setIntegral_const, Measure.real,
      Real.volume_Ioo, ENNReal.toReal_ofReal h1β.le, smul_eq_mul]
  have hmap : ∫ x, max (x - t) 0 ∂μ = ∫ u in Set.Ioo 0 1, max (μ.quantile u - t) 0 := by
    conv_lhs => rw [← Measure.map_quantile_volume_Ioo μ]
    exact integral_map (Measure.measurable_quantile μ).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))
  rw [rockafellarUryasevObj_apply, expectedShortfall_apply, hmap, hsplit,
    show ∫ u in Set.Ioo β 1, μ.quantile u = (∫ u in Set.Ioo β 1, (μ.quantile u - t)) + (1 - β) * t
      from by linarith]
  rw [mul_add (1 - β)⁻¹ (∫ u in Set.Ioo β 1, (μ.quantile u - t)) ((1 - β) * t),
    inv_mul_cancel_left₀ h1β.ne', ← hsub_int]
  ring

/-- **Complete Rockafellar–Uryasev minimizer interval**: for any probability measure `μ` with
finite mean and `β ∈ (0, 1)`, `t` minimizes `rockafellarUryasevObj μ β` over `ℝ` if and only if
`μ.quantile β ≤ t ≤ μ.upperQuantile β`. -/
theorem isMinOn_rockafellarUryasevObj_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    IsMinOn (rockafellarUryasevObj μ β) Set.univ t ↔
      μ.quantile β ≤ t ∧ t ≤ μ.upperQuantile β := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hmin_iff : IsMinOn (rockafellarUryasevObj μ β) Set.univ t ↔
      rockafellarUryasevObj μ β t - expectedShortfall μ β = 0 := by
    constructor
    · intro h
      have hle : rockafellarUryasevObj μ β t ≤ expectedShortfall μ β :=
        (h (Set.mem_univ (valueAtRisk μ β))).trans_eq (rockafellarUryasevObj_valueAtRisk hμ hβ)
      have hge : expectedShortfall μ β ≤ rockafellarUryasevObj μ β t :=
        expectedShortfall_le_rockafellarUryasevObj hμ hβ t
      linarith
    · intro heq s _
      change rockafellarUryasevObj μ β t ≤ rockafellarUryasevObj μ β s
      have hge := expectedShortfall_le_rockafellarUryasevObj hμ hβ s
      linarith
  rw [hmin_iff, rockafellarUryasevObj_sub_expectedShortfall_eq μ hμ hβ t,
    mul_eq_zero, inv_eq_zero, or_iff_right h1β.ne']
  have hcall : Integrable (fun x : ℝ ↦ max (x - t) 0) μ := by
    simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hμ t
  have hmax_all : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Set.Ioo 0 1) :=
    (Measure.measurePreserving_quantile μ).integrable_comp_of_integrable hcall
  have h0β_int : IntegrableOn (fun u ↦ max (μ.quantile u - t) 0) (Set.Ioo 0 β) :=
    hmax_all.mono_set (Set.Ioo_subset_Ioo le_rfl hβ.2.le)
  have hq_all : IntegrableOn μ.quantile (Set.Ioo 0 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hμ
  have hβ1_int : IntegrableOn (fun u ↦ max (t - μ.quantile u) 0) (Set.Ioo β 1) := by
    have hsub : IntegrableOn (fun u ↦ t - μ.quantile u) (Set.Ioo β 1) :=
      (integrableOn_const (by simp)).sub (hq_all.mono_set (Set.Ioo_subset_Ioo hβ.1.le le_rfl))
    have hmax : IntegrableOn (fun u ↦ (t - μ.quantile u) ⊔ 0) (Set.Ioo β 1) :=
      hsub.sup (integrableOn_const (by simp))
    exact hmax
  have h0β_nn : 0 ≤ ∫ u in Set.Ioo 0 β, max (μ.quantile u - t) 0 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
  have hβ1_nn : 0 ≤ ∫ u in Set.Ioo β 1, max (t - μ.quantile u) 0 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ le_max_right _ _
  constructor
  · intro hsum
    have h0β_z : ∫ u in Set.Ioo 0 β, max (μ.quantile u - t) 0 = 0 := by linarith
    have hβ1_z : ∫ u in Set.Ioo β 1, max (t - μ.quantile u) 0 = 0 := by linarith
    have hae1 : ∀ᵐ u ∂volume.restrict (Set.Ioo 0 β), max (μ.quantile u - t) 0 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _) h0β_int).mp h0β_z
    have hae2 : ∀ᵐ u ∂volume.restrict (Set.Ioo β 1), max (t - μ.quantile u) 0 = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _) hβ1_int).mp hβ1_z
    refine ⟨?_, ?_⟩
    · refine le_of_tendsto (Measure.continuousWithinAt_Iio_quantile μ hβ.2).tendsto ?_
      filter_upwards [Ioo_mem_nhdsLT hβ.1] with s hs
      have hpos : 0 < volume.restrict (Set.Ioo 0 β) (Set.Ioo s β) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hs.1.le le_rfl), Real.volume_Ioo,
          ENNReal.ofReal_pos]
        exact sub_pos.mpr hs.2
      have hex : ∃ u ∈ Set.Ioo s β, max (μ.quantile u - t) 0 = 0 := by
        by_contra hnone
        push Not at hnone
        exact hpos.not_ge ((measure_mono fun u hu ↦ hnone u hu).trans_eq (ae_iff.mp hae1))
      obtain ⟨u, hu, hu0⟩ := hex
      have hle : μ.quantile u ≤ t := sub_nonpos.mp (max_eq_right_iff.mp hu0)
      exact (Measure.monotoneOn_quantile μ ⟨hs.1, hs.2.trans hβ.2⟩
        ⟨hs.1.trans hu.1, hu.2.trans hβ.2⟩ hu.1.le).trans hle
    · by_contra! hlt
      have hmem : ∀ᶠ s in 𝓝[>] β, μ.upperQuantile s < t :=
        (Measure.continuousWithinAt_Ioi_upperQuantile μ hβ.1).tendsto.eventually
          (gt_mem_nhds hlt)
      obtain ⟨s, hs⟩ := (hmem.and (Ioo_mem_nhdsGT hβ.2)).exists
      have hpos : 0 < volume.restrict (Set.Ioo β 1) (Set.Ioo β s) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl hs.2.2.le), Real.volume_Ioo,
          ENNReal.ofReal_pos]
        exact sub_pos.mpr hs.2.1
      have hex : ∃ u ∈ Set.Ioo β s, max (t - μ.quantile u) 0 = 0 := by
        by_contra hnone
        push Not at hnone
        exact hpos.not_ge ((measure_mono fun u hu ↦ hnone u hu).trans_eq (ae_iff.mp hae2))
      obtain ⟨u, hu, hu0⟩ := hex
      have htu : t ≤ μ.quantile u := sub_nonpos.mp (max_eq_right_iff.mp hu0)
      have hus : μ.quantile u ≤ μ.quantile s := Measure.monotoneOn_quantile μ
        ⟨hβ.1.trans hu.1, hu.2.trans hs.2.2⟩ ⟨hβ.1.trans hs.2.1, hs.2.2⟩ hu.2.le
      have hsu : μ.quantile s ≤ μ.upperQuantile s :=
        Measure.quantile_le_upperQuantile μ (hβ.1.trans hs.2.1) hs.2.2
      linarith [hs.1]
  · rintro ⟨hq_le, hle_uq⟩
    have h1 : ∫ u in Set.Ioo 0 β, max (μ.quantile u - t) 0 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have hle : μ.quantile u ≤ t :=
        (Measure.monotoneOn_quantile μ ⟨hu.1, hu.2.trans hβ.2⟩ hβ hu.2.le).trans hq_le
      exact max_eq_right (sub_nonpos.mpr hle)
    have h2 : ∫ u in Set.Ioo β 1, max (t - μ.quantile u) 0 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have hle : t ≤ μ.quantile u :=
        hle_uq.trans (Measure.upperQuantile_le_quantile μ hβ.1 hu.1 hu.2)
      exact max_eq_right (sub_nonpos.mpr hle)
    rw [h1, h2, add_zero]

/-- When `cdf μ` is continuous at `μ.quantile β` for `β ∈ (0, 1)`, `cdf μ (μ.quantile β) = β`. -/
theorem cdf_quantile_eq_of_continuousAt (μ : Measure ℝ) [IsProbabilityMeasure μ] {β : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hcont : ContinuousAt (cdf μ) (μ.quantile β)) :
    cdf μ (μ.quantile β) = β := by
  have hsing : μ {μ.quantile β} = 0 := (Measure.continuousAt_cdf_iff μ _).mp hcont
  refine le_antisymm ?_ (Measure.le_cdf_quantile μ hβ.2)
  rw [cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' hsing)]
  exact Measure.measureReal_Iio_quantile_le μ hβ.1

/-- **Continuous-CDF tail-integral formula for Expected Shortfall**: when `cdf μ` is continuous at
`μ.quantile β` (`β ∈ (0, 1)`),
`expectedShortfall μ β = (1 - β)⁻¹ * ∫ x in Set.Ici (μ.quantile β), x ∂μ`. -/
theorem expectedShortfall_eq_tail_integral_of_continuousAt_cdf (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt (cdf μ) (μ.quantile β)) :
    expectedShortfall μ β = (1 - β)⁻¹ * ∫ x in Set.Ici (μ.quantile β), x ∂μ := by
  set q := μ.quantile β
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hsing : μ {q} = 0 := (Measure.continuousAt_cdf_iff μ q).mp hcont
  have hcdf : cdf μ q = β := cdf_quantile_eq_of_continuousAt μ hβ hcont
  have hIoi_mass : μ.real (Set.Ioi q) = 1 - β := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]
  have hint_eq : ∫ x in Set.Ici q, x ∂μ = ∫ x in Set.Ioi q, x ∂μ :=
    setIntegral_congr_set (Ioi_ae_eq_Ici' hsing).symm
  have hIoi_sub : ∫ x in Set.Ioi q, x ∂μ =
      (∫ x in Set.Ioi q, (x - q) ∂μ) + ∫ _ in Set.Ioi q, q ∂μ := by
    have hsub : IntegrableOn (fun x : ℝ ↦ x - q) (Set.Ioi q) μ :=
      hμ.integrableOn.sub (integrableOn_const (by simp))
    have heq : ∫ x in Set.Ioi q, x ∂μ = ∫ x in Set.Ioi q, ((x - q) + q) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    rw [heq, integral_add hsub (integrableOn_const (by simp))]
  have hmax_eq : ∫ x in Set.Ioi q, (x - q) ∂μ = ∫ x, max (x - q) 0 ∂μ := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : q < x
    · simp [hx, max_eq_left (sub_nonneg.mpr hx.le)]
    · simp [hx, max_eq_right (sub_nonpos.mpr (not_lt.mp hx))]
  have hru : q + (1 - β)⁻¹ * ∫ x, max (x - q) 0 ∂μ = expectedShortfall μ β := by
    simpa only [q, valueAtRisk_apply, rockafellarUryasevObj_apply] using
      rockafellarUryasevObj_valueAtRisk hμ hβ
  rw [hint_eq, hIoi_sub, hmax_eq, setIntegral_const, hIoi_mass, smul_eq_mul, ← hru, mul_add]
  field_simp [h1β.ne']
  ring

/-- Random-variable form of `expectedShortfall_eq_tail_integral_of_continuousAt_cdf`. -/
theorem rvExpectedShortfall_eq_tail_integral_of_continuousAt_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {X : Ω → ℝ} (hX : Integrable X P)
    (hcont : ContinuousAt (cdf (P.map X)) (rvValueAtRisk P β X)) :
    rvExpectedShortfall P β X =
      (1 - β)⁻¹ * ∫ ω in {ω | rvValueAtRisk P β X ≤ X ω}, X ω ∂P := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hmap_int : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  rw [rvValueAtRisk_apply, valueAtRisk_apply] at hcont ⊢
  rw [rvExpectedShortfall_apply,
    expectedShortfall_eq_tail_integral_of_continuousAt_cdf (P.map X) hmap_int hβ hcont]
  congr 1
  change ∫ x in Set.Ici ((P.map X).quantile β), id x ∂(P.map X) = _
  rw [setIntegral_map measurableSet_Ici aestronglyMeasurable_id hX.aemeasurable]
  rfl

/-- Sharpness witness showing that the CDF-continuity hypothesis cannot be omitted in
`expectedShortfall_eq_tail_integral_of_continuousAt_cdf`: on the uniform law over `{1, 2}` at
`β = 1 / 4`, `expectedShortfall = 5 / 3 ≠ 2 = (1 - β)⁻¹ * ∫ x in Ici (quantile β), x ∂μ`. -/
theorem exists_expectedShortfall_ne_tail_integral :
    let μ : Measure ℝ := (uniformOn (Set.univ : Set (Fin 2))).map (fun i : Fin 2 ↦ (i.val : ℝ) + 1)
    expectedShortfall μ (1 / 4) ≠
      (1 - (1 / 4 : ℝ))⁻¹ * ∫ x in Set.Ici (μ.quantile (1 / 4)), x ∂μ := by
  intro μ
  let P := uniformOn (Set.univ : Set (Fin 2))
  let X : Fin 2 → ℝ := fun i ↦ (i.val : ℝ) + 1
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hq : IsProbDist q := ⟨fun _ ↦ by norm_num, by simp [q]⟩
  have hP_eq : P = hq.toPMF.toMeasure := by
    ext s _
    rw [PMF.toMeasure_apply_fintype, Fin.sum_univ_two, uniformOn_univ, Fintype.card_fin]
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · have hs : s = Set.univ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hs
      simp only [Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
        Nat.cast_ofNat, ENat.toENNReal_ofNat, Fin.isValue, Set.mem_univ, Set.indicator_of_mem,
        IsProbDist.toPMF_apply, q]
      rw [ENNReal.div_self (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num)
        (by norm_num)]
      norm_num
    · have hs : s = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hs; simp [IsProbDist.toPMF_apply, q]
    · have hs : s = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hs; simp [IsProbDist.toPMF_apply, q]
    · have hs : s = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hs; simp [q]
  have hβ : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hvar : μ.quantile (1 / 4) = 1 := by
    dsimp only [μ]
    rw [← valueAtRisk_apply, ← rvValueAtRisk_apply P (1 / 4) X,
      hP_eq, ← finVaR_eq_rvValueAtRisk hq hβ X]
    have hset : {η : ℝ | (1 / 4 : ℝ) ≤ finCdf q X η} = Set.Ici 1 := by
      ext η
      simp only [finCdf_apply, Fin.sum_univ_two, Fin.isValue, Set.indicator_apply,
        Set.mem_ofPred_eq, Set.mem_Ici, X, q, Fin.val_zero, Fin.val_one, Nat.cast_zero,
        Nat.cast_one, zero_add]
      norm_num
      rcases le_or_gt 1 η with h1 | h1 <;> rcases le_or_gt 2 η with h2 | h2
      · simp [h1, h2]; linarith
      · simp [h1, not_le.mpr h2]; linarith
      · simp [not_le.mpr h1, h2]; linarith
      · simp [not_le.mpr h1, not_le.mpr h2]
    rw [finVaR_def, hset, csInf_Ici]
  have hes : expectedShortfall μ (1 / 4) = 5 / 3 := by
    dsimp only [μ]
    rw [← rvExpectedShortfall_apply P (1 / 4) X, hP_eq,
      ← finCVaR_eq_rvExpectedShortfall hq hβ X, finCVaR_of_mem_Ioo q hβ X,
      show finVaR q (1 / 4) X = 1 from by
        have hv := hvar
        dsimp only [μ] at hv
        rw [← valueAtRisk_apply, ← rvValueAtRisk_apply P (1 / 4) X, hP_eq,
          ← finVaR_eq_rvValueAtRisk hq hβ X] at hv
        exact hv]
    simp [X, q, Fin.sum_univ_two]
    norm_num
  have htail : (1 - (1 / 4 : ℝ))⁻¹ * ∫ x in Set.Ici (μ.quantile (1 / 4)), x ∂μ = 2 := by
    rw [hvar]
    change (1 - (1 / 4 : ℝ))⁻¹ * ∫ x in Set.Ici 1, id x ∂(P.map X) = 2
    rw [setIntegral_map measurableSet_Ici aestronglyMeasurable_id
      (measurable_of_finite X).aemeasurable]
    have hpre : X ⁻¹' Set.Ici (1 : ℝ) = Set.univ := by
      ext i; fin_cases i <;> simp [X]
    rw [hpre, setIntegral_univ, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin,
      Fin.sum_univ_two]
    simp [X]
    norm_num
  rw [hes, htail]
  norm_num

end RockafellarUryasevInterval

section RiskStabilityAndWeakConvergence

/-- **`L¹` Lipschitz stability of Expected Shortfall (CVaR)**: for `β ∈ (0, 1)` and integrable
`X, Y : Ω → ℝ` on a probability space `(Ω, P)`,
`|rvExpectedShortfall P β X - rvExpectedShortfall P β Y| ≤ (1 - β)⁻¹ * ∫ ω, |X ω - Y ω| ∂P`. -/
theorem abs_rvExpectedShortfall_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) :
    |rvExpectedShortfall P β X - rvExpectedShortfall P β Y| ≤
      (1 - β)⁻¹ * ∫ ω, |X ω - Y ω| ∂P := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have honeside : ∀ {A B : Ω → ℝ}, Integrable A P → Integrable B P →
      rvExpectedShortfall P β A - rvExpectedShortfall P β B ≤
        (1 - β)⁻¹ * ∫ ω, |A ω - B ω| ∂P := by
    intro A B hA hB
    let _ : IsProbabilityMeasure (P.map B) :=
      (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr ‹_›
    have hB_id : Integrable id (P.map B) :=
      (integrable_map_measure aestronglyMeasurable_id hB.aemeasurable).mpr hB
    let t := valueAtRisk (P.map B) β
    have hA_le : rvExpectedShortfall P β A ≤ t + (1 - β)⁻¹ * ∫ ω, max (A ω - t) 0 ∂P := by
      let _ : IsProbabilityMeasure (P.map A) :=
        (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr ‹_›
      have hA_id : Integrable id (P.map A) :=
        (integrable_map_measure aestronglyMeasurable_id hA.aemeasurable).mpr hA
      have hru := expectedShortfall_le_rockafellarUryasevObj hA_id hβ t
      rw [rockafellarUryasevObj_apply, integral_map hA.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))] at hru
      rw [rvExpectedShortfall_apply]
      exact hru
    have hB_eq : rvExpectedShortfall P β B = t + (1 - β)⁻¹ * ∫ ω, max (B ω - t) 0 ∂P := by
      have hru := rockafellarUryasevObj_valueAtRisk hB_id hβ
      rw [rockafellarUryasevObj_apply, integral_map hB.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))] at hru
      rw [rvExpectedShortfall_apply]
      exact hru.symm
    have hcall : ∀ {Z : Ω → ℝ}, Integrable Z P → Integrable (fun ω ↦ max (Z ω - t) 0) P :=
      fun {Z} hZ ↦ ((hZ.sub (integrable_const t)).sup (integrable_zero _ _ _))
    have hpt : ∀ ω, max (A ω - t) 0 - max (B ω - t) 0 ≤ |A ω - B ω| := fun ω ↦ by
      have h := abs_max_sub_max_le_abs (A ω - t) (B ω - t) 0
      calc max (A ω - t) 0 - max (B ω - t) 0
          ≤ |max (A ω - t) 0 - max (B ω - t) 0| := le_abs_self _
        _ ≤ |A ω - t - (B ω - t)| := h
        _ = |A ω - B ω| := by rw [sub_sub_sub_cancel_right]
    have hint := integral_mono ((hcall hA).sub (hcall hB)) (hA.sub hB).abs hpt
    change ∫ ω, (max (A ω - t) 0 - max (B ω - t) 0) ∂P ≤ ∫ ω, |A ω - B ω| ∂P at hint
    rw [integral_sub (hcall hA) (hcall hB)] at hint
    have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h1β.le)
    linarith
  refine abs_sub_le_iff.mpr ⟨honeside hX hY, ?_⟩
  have hsym := honeside hY hX
  simpa only [abs_sub_comm] using hsym

/-- **`L²` Lipschitz stability of Expected Shortfall (CVaR)** on a probability space:
`|rvExpectedShortfall P β X - rvExpectedShortfall P β Y| ≤ (1 - β)⁻¹ * ‖hX.toLp X - hY.toLp Y‖`.
-/
theorem abs_rvExpectedShortfall_sub_le_norm_Lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |rvExpectedShortfall P β X - rvExpectedShortfall P β Y| ≤
      (1 - β)⁻¹ * ‖hX.toLp X - hY.toLp Y‖ := by
  have h1β : 0 ≤ (1 - β)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hβ.2).le
  have hL1 := abs_rvExpectedShortfall_sub_le hβ (hX.integrable one_le_two)
    (hY.integrable one_le_two)
  refine hL1.trans (mul_le_mul_of_nonneg_left ?_ h1β)
  have hnorm1 : ∫ ω, |X ω - Y ω| ∂P = (eLpNorm (fun ω ↦ X ω - Y ω) 1 P).toReal := by
    have hsub_m : AEStronglyMeasurable (fun ω ↦ X ω - Y ω) P :=
      hX.aestronglyMeasurable.sub hY.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm hsub_m]
    · simp_rw [Real.norm_eq_abs]
    · exact hsub_m
  have hcomp := eLpNorm_le_eLpNorm_of_exponent_le (f := fun ω ↦ X ω - Y ω)
    (μ := P) (p := 1) (q := 2) (by norm_num)
  have h2 : (eLpNorm (fun ω ↦ X ω - Y ω) 2 P).toReal = ‖hX.toLp X - hY.toLp Y‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae ?_]
    filter_upwards [Lp.coeFn_sub (hX.toLp X) (hY.toLp Y), hX.coeFn_toLp, hY.coeFn_toLp]
      with ω hs hx hy
    rw [hs, Pi.sub_apply, hx, hy]
  rw [hnorm1, ← h2]
  exact ENNReal.toReal_mono ((hX.sub hY).eLpNorm_lt_top.ne) hcomp

/-- Convergence of surrogates in `Lp ℝ 2 P` implies convergence of Expected Shortfall (`CVaR`). -/
theorem tendsto_rvExpectedShortfall_of_tendsto_Lp {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {X : ι → Ω → ℝ} {Z : Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 P) (hZ : MemLp Z 2 P)
    (hLp : Tendsto (fun i ↦ (hX i).toLp (X i)) l (𝓝 (hZ.toLp Z))) :
    Tendsto (fun i ↦ rvExpectedShortfall P β (X i)) l (𝓝 (rvExpectedShortfall P β Z)) := by
  rw [Metric.tendsto_nhds] at hLp ⊢
  intro ε hε
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  filter_upwards [hLp (ε * (1 - β)) (mul_pos hε h1β)] with i hi
  rw [dist_eq_norm] at hi
  rw [Real.dist_eq]
  have hbd := abs_rvExpectedShortfall_sub_le_norm_Lp hβ (hX i) hZ
  have hlt : (1 - β)⁻¹ * ‖(hX i).toLp (X i) - hZ.toLp Z‖ < ε := by
    rw [inv_mul_lt_iff₀ h1β]
    simpa [mul_comm ε (1 - β)] using hi
  exact hbd.trans_lt hlt

/-- **Weak convergence of Value-at-Risk**: if `X` converges in distribution to `Z` along `l` and
`Z` has a unique `β`-quantile (`(P.map Z).upperQuantile β = (P.map Z).quantile β`), then
`rvValueAtRisk P β (X i)` converges to `rvValueAtRisk P β Z`. -/
theorem tendsto_rvValueAtRisk_of_tendstoInDistribution {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {X : ι → Ω → ℝ} {Z : Ω → ℝ}
    (htend : TendstoInDistribution X l Z (fun _ ↦ P) P)
    (huniq : (P.map Z).upperQuantile β = (P.map Z).quantile β) :
    Tendsto (fun i ↦ rvValueAtRisk P β (X i)) l (𝓝 (rvValueAtRisk P β Z)) := by
  let q := rvValueAtRisk P β Z
  have hq_eq : q = (P.map Z).quantile β := by simp [q, rvValueAtRisk_apply, valueAtRisk_apply]
  have hdense : Dense {x : ℝ | ContinuousAt (cdf (P.map Z)) x} := by
    simpa only [Set.compl_ofPred, not_not] using
      ((cdf (P.map Z)).mono.countable_not_continuousAt).dense_compl ℝ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨a, ha_int, ha_cont⟩ := hdense.inter_open_nonempty (Set.Ioo (q - ε) q) isOpen_Ioo
    ⟨q - ε / 2, by linarith, by linarith⟩
  obtain ⟨b, hb_int, hb_cont⟩ := hdense.inter_open_nonempty (Set.Ioo q (q + ε)) isOpen_Ioo
    ⟨q + ε / 2, by linarith, by linarith⟩
  have hca : cdf (P.map Z) a < β :=
    (Measure.lt_quantile_iff (P.map Z) hβ.1 hβ.2).mp (hq_eq ▸ ha_int.2)
  have hcb : β < cdf (P.map Z) b := by
    refine Measure.lt_cdf_of_upperQuantile_lt (P.map Z) hβ.2 ?_
    rw [huniq, ← hq_eq]
    exact hb_int.1
  have hta := (htend.tendsto_cdf_of_continuousAt ha_cont).eventually (gt_mem_nhds hca)
  have htb := (htend.tendsto_cdf_of_continuousAt hb_cont).eventually (lt_mem_nhds hcb)
  filter_upwards [hta, htb] with i hia hib
  have hia' : a < rvValueAtRisk P β (X i) := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply]
    exact (Measure.lt_quantile_iff (P.map (X i)) hβ.1 hβ.2).mpr hia
  have hib' : rvValueAtRisk P β (X i) ≤ b := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply]
    exact (Measure.quantile_le_iff (P.map (X i)) hβ.1 hβ.2).mpr hib.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [ha_int.1], by linarith [hb_int.2]⟩

end RiskStabilityAndWeakConvergence

section SamplingCVaRAndBias

/-- The order-statistic threshold index `k_β : Fin (L + 1)` for a finite probability vector `p`
at confidence level `β ∈ (0, 1)`, satisfying `∑ l < k_β, p l ≤ 1 - β < ∑ l ≤ k_β, p l`. -/
noncomputable def algThresholdIdx {L : ℕ} (p : Fin (L + 1) → ℝ) (hq : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) : Fin (L + 1) :=
  (Finset.univ.filter fun k : Fin (L + 1) ↦
    1 - β < ∑ l ∈ Finset.univ.filter (· ≤ k), p l).min'
      ⟨Fin.last L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hall : Finset.univ.filter (· ≤ Fin.last L) = Finset.univ := by
          ext l; simp [Fin.le_last]
        rw [hall, hq.sum_eq_one]
        linarith [hβ.1]⟩⟩

/-- Definitional formula for `PaperLib.ProbabilityTheory.algThresholdIdx`. -/
theorem algThresholdIdx_def {L : ℕ} (p : Fin (L + 1) → ℝ) (hq : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    algThresholdIdx p hq hβ =
      (Finset.univ.filter fun k : Fin (L + 1) ↦
        1 - β < ∑ l ∈ Finset.univ.filter (· ≤ k), p l).min'
          ⟨Fin.last L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hall : Finset.univ.filter (· ≤ Fin.last L) = Finset.univ := by
              ext l; simp [Fin.le_last]
            rw [hall, hq.sum_eq_one]
            linarith [hβ.1]⟩⟩ := by
  unfold algThresholdIdx
  rfl

/-- Specification of `PaperLib.ProbabilityTheory.algThresholdIdx`: the prefix sum strictly before
`algThresholdIdx p hq hβ` is at most `1 - β`, and including it strictly exceeds `1 - β`. -/
theorem algThresholdIdx_spec {L : ℕ} (p : Fin (L + 1) → ℝ) (hq : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ l ∈ Finset.univ.filter (· < algThresholdIdx p hq hβ), p l) ≤ 1 - β ∧
      1 - β < ∑ l ∈ Finset.univ.filter (· ≤ algThresholdIdx p hq hβ), p l := by
  let S := Finset.univ.filter fun k : Fin (L + 1) ↦
    1 - β < ∑ l ∈ Finset.univ.filter (· ≤ k), p l
  have hmem : algThresholdIdx p hq hβ ∈ S := by
    rw [algThresholdIdx_def]
    exact Finset.min'_mem S _
  have hgt : 1 - β < ∑ l ∈ Finset.univ.filter (· ≤ algThresholdIdx p hq hβ), p l :=
    (Finset.mem_filter.mp hmem).2
  refine ⟨?_, hgt⟩
  by_cases h0 : (algThresholdIdx p hq hβ).1 = 0
  · have he : Finset.univ.filter (· < algThresholdIdx p hq hβ) = ∅ := by
      ext l
      simp [Fin.lt_def, h0]
    rw [he, Finset.sum_empty]
    linarith [hβ.2]
  · let k' : Fin (L + 1) := ⟨(algThresholdIdx p hq hβ).1 - 1, by omega⟩
    have hk'_lt : k' < algThresholdIdx p hq hβ := by
      rw [Fin.lt_def]
      dsimp only [k']
      omega
    have hk'_not : k' ∉ S := fun hmem' ↦ hk'_lt.not_ge (Finset.min'_le S k' hmem')
    have hk'_le : ∑ l ∈ Finset.univ.filter (· ≤ k'), p l ≤ 1 - β := by
      simpa [S] using hk'_not
    have hfilt : Finset.univ.filter (· < algThresholdIdx p hq hβ) =
        Finset.univ.filter (· ≤ k') := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
      dsimp only [k']
      omega
    rwa [hfilt]

/-- Uniqueness of the order-statistic threshold index. -/
theorem algThresholdIdx_unique {L : ℕ} (p : Fin (L + 1) → ℝ) (hq : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (k : Fin (L + 1))
    (hle : (∑ l ∈ Finset.univ.filter (· < k), p l) ≤ 1 - β)
    (hgt : 1 - β < ∑ l ∈ Finset.univ.filter (· ≤ k), p l) :
    k = algThresholdIdx p hq hβ := by
  obtain ⟨hle₀, hgt₀⟩ := algThresholdIdx_spec p hq hβ
  rcases lt_trichotomy k (algThresholdIdx p hq hβ) with hlt | heq | hgt'
  · have hsub : Finset.univ.filter (· ≤ k) ⊆ Finset.univ.filter (· < algThresholdIdx p hq hβ) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hl.trans_lt hlt
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub fun _ _ _ ↦ hq.nonneg _
    linarith
  · exact heq
  · have hsub : Finset.univ.filter (· ≤ algThresholdIdx p hq hβ) ⊆ Finset.univ.filter (· < k) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hl.trans_lt hgt'
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub fun _ _ _ ↦ hq.nonneg _
    linarith

/-- For any descending sample sequence `y : Fin (L + 1) → ℝ` (`Antitone y`), the order-statistic
quantile `y (algThresholdIdx p hq hβ)` equals `finVaR p β y`. -/
theorem algVaR_eq_finVaR {L : ℕ} {p : Fin (L + 1) → ℝ} (hq : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {y : Fin (L + 1) → ℝ} (hy : Antitone y) :
    y (algThresholdIdx p hq hβ) = finVaR p β y := by
  let k := algThresholdIdx p hq hβ
  obtain ⟨hle, hgt⟩ := algThresholdIdx_spec p hq hβ
  have hlt_lt : (∑ l : Fin (L + 1), {l | y l < y k}.indicator p l) < β := by
    have hsub : ∀ l : Fin (L + 1), {l | y l < y k}.indicator p l ≤
        {l | k < l}.indicator p l := by
      intro l
      by_cases hl : y l < y k
      · have hkl : k < l := by
          by_contra! hle_lk
          exact hl.not_ge (hy hle_lk)
        simp [hl, hkl]
      · rw [Set.indicator_of_notMem hl]
        exact Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) _
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hsub l
    have hsplit : (∑ l : Fin (L + 1), {l | k < l}.indicator p l) +
        (∑ l ∈ Finset.univ.filter (· ≤ k), p l) = 1 := by
      rw [← hq.sum_eq_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ k) p, add_comm]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Set.indicator_apply, not_le]
    linarith
  have hle_ge : β ≤ finCdf p y (y k) := by
    rw [finCdf_apply]
    have hsub : ∀ l : Fin (L + 1), {l | k ≤ l}.indicator p l ≤
        {l | y l ≤ y k}.indicator p l := by
      intro l
      by_cases hl : k ≤ l
      · have hyl : y l ≤ y k := hy hl
        simp [hl, hyl]
      · rw [Set.indicator_of_notMem hl]
        exact Set.indicator_nonneg (fun _ _ ↦ hq.nonneg _) _
    have hsum1 := Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hsub l
    have hsplit : (∑ l : Fin (L + 1), {l | k ≤ l}.indicator p l) +
        (∑ l ∈ Finset.univ.filter (· < k), p l) = 1 := by
      rw [← hq.sum_eq_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < k) p, add_comm]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Set.indicator_apply, not_lt]
    linarith
  symm
  rw [finVaR_eq_rvValueAtRisk hq hβ y, rvValueAtRisk_apply, valueAtRisk_apply,
    Measure.quantile_map_finite_eq_iff hq.toPMF.toMeasure y hβ]
  have hmap_lt : hq.toPMF.toMeasure.real (y ⁻¹' Set.Iio (y k)) =
      ∑ l : Fin (L + 1), {l | y l < y k}.indicator p l := by
    rw [measureReal_def, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun l _ ↦ by by_cases h : y l < y k <;> simp [h])]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : y l < y k
    · simp [hl, ENNReal.toReal_ofReal (hq.nonneg l)]
    · simp [hl]
  have hmap_le : hq.toPMF.toMeasure.real (y ⁻¹' Set.Iic (y k)) = finCdf p y (y k) := by
    rw [← Measure.cdf_map _ y (measurable_of_finite y).aemeasurable, ← finCdf_eq_cdf_map hq]
  rw [hmap_lt, hmap_le]
  exact ⟨hlt_lt, hle_ge⟩

/-- Tail-mean CVaR estimator `(1 - β)⁻¹ * ∑ l, p l * y l * 1_{y l ≥ finVaR p β y}`. -/
noncomputable def cvarTailMeanEst {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (β : ℝ)
    (y : Ω → ℝ) : ℝ :=
  (1 - β)⁻¹ * ∑ l : Ω, if finVaR p β y ≤ y l then p l * y l else 0

/-- Definitional formula for `PaperLib.ProbabilityTheory.cvarTailMeanEst`. -/
theorem cvarTailMeanEst_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (β : ℝ) (y : Ω → ℝ) :
    cvarTailMeanEst p β y =
      (1 - β)⁻¹ * ∑ l : Ω, if finVaR p β y ≤ y l then p l * y l else 0 := by
  unfold cvarTailMeanEst
  rfl

/-- Exact algebraic discrepancy between `cvarTailMeanEst p β y` and the excess-loss estimator
`finCVaR p β y` on any finite probability space with `β ∈ (0, 1)`. -/
theorem cvarTailMeanEst_sub_finCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}
    (hq : IsProbDist p) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (y : Ω → ℝ) :
    cvarTailMeanEst p β y - finCVaR p β y =
      (1 - β)⁻¹ * (β - ∑ l : Ω, {l | y l < finVaR p β y}.indicator p l) * finVaR p β y := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  let v := finVaR p β y
  have hsum_max : ∑ l : Ω, p l * max (y l - v) 0 =
      (∑ l : Ω, if v ≤ y l then p l * y l else 0) -
        (∑ l : Ω, if v ≤ y l then p l else 0) * v := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlv : v ≤ y l
    · simp [hlv]; ring
    · simp [hlv, max_eq_right (sub_nonpos.mpr (not_le.mp hlv).le)]
  have hsplit : (∑ l : Ω, if v ≤ y l then p l else 0) +
      (∑ l : Ω, {l | y l < v}.indicator p l) = 1 := by
    rw [← Finset.sum_add_distrib, ← hq.sum_eq_one]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlv : v ≤ y l
    · simp [hlv, not_lt.mpr hlv]
    · simp [hlv, not_le.mp hlv]
  rw [cvarTailMeanEst_def, finCVaR_of_mem_Ioo p hβ y]
  change (1 - β)⁻¹ * (∑ l : Ω, if v ≤ y l then p l * y l else 0) -
      (v + (1 - β)⁻¹ * ∑ l : Ω, p l * max (y l - v) 0) =
    (1 - β)⁻¹ * (β - ∑ l : Ω, {l | y l < v}.indicator p l) * v
  rw [hsum_max, show (∑ l : Ω, if v ≤ y l then p l else 0) =
      1 - ∑ l : Ω, {l | y l < v}.indicator p l from by linarith]
  field_simp [h1β.ne']
  ring

/-- Strict separation witness showing `cvarTailMeanEst p β y ≠ finCVaR p β y` on `Fin 2`. -/
theorem exists_cvarTailMeanEst_ne_finCVaR :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let y : Fin 2 → ℝ := ![1, 2]
    cvarTailMeanEst p (1 / 2) y ≠ finCVaR p (1 / 2) y := by
  intro p y
  have hq : IsProbDist p := ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hβ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv : finVaR p (1 / 2) y = 1 := by
    have hset : {η : ℝ | (1 / 2 : ℝ) ≤ finCdf p y η} = Set.Ici 1 := by
      ext η
      simp only [finCdf_apply, Fin.sum_univ_two, Fin.isValue, Set.indicator_apply,
        Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ici, y, p]
      by_cases h1 : (1 : ℝ) ≤ η <;> by_cases h2 : (2 : ℝ) ≤ η <;> simp [h1, h2]
      linarith
    rw [finVaR_def, hset, csInf_Ici]
  have hdiff := cvarTailMeanEst_sub_finCVaR hq hβ y
  have hlt : ∑ l : Fin 2, {l | y l < finVaR p (1 / 2) y}.indicator p l = 0 := by
    rw [hv, Fin.sum_univ_two]
    simp [y]
  rw [hlt, hv] at hdiff
  norm_num at hdiff
  intro heq
  rw [heq, sub_self] at hdiff
  norm_num at hdiff

private lemma measurable_finVaR_sample {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {q : Fin (L + 1) → ℝ} (hq : IsProbDist q) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {X : Fin (L + 1) → Ω → ℝ} (hX : ∀ l, Measurable (X l)) :
    Measurable fun ω ↦ finVaR q β (fun l ↦ X l ω) := by
  refine measurable_of_Iic fun η ↦ ?_
  have hset : (fun ω ↦ finVaR q β (fun l ↦ X l ω)) ⁻¹' Set.Iic η =
      {ω | β ≤ ∑ l : Fin (L + 1), if X l ω ≤ η then q l else 0} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    have hbr := finVaR_eq_rvValueAtRisk hq hβ (fun l ↦ X l ω)
    rw [hbr, rvValueAtRisk_apply, valueAtRisk_apply,
      Measure.quantile_le_iff _ hβ.1 hβ.2, ← finCdf_eq_cdf_map hq, finCdf_apply]
    refine ⟨fun h ↦ h.trans_eq ?_, fun h ↦ h.trans_eq ?_⟩ <;>
      exact Finset.sum_congr rfl fun l _ ↦ by by_cases hle : X l ω ≤ η <;> simp [hle]
  rw [hset]
  refine measurableSet_le measurable_const ?_
  exact Finset.measurable_sum Finset.univ fun l _ ↦
    measurable_const.ite (measurableSet_le (hX l) measurable_const) measurable_const

/-- **Finite-sample downward bias of empirical CVaR**: for any `L + 1` identically distributed
integrable samples `X 0, ..., X L` on a probability space `(Ω, P)` and `β ∈ (0, 1)`, the
expectation of the empirical CVaR never exceeds `rvExpectedShortfall P β (X 0)`. -/
theorem integral_empiricalCVaR_le_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    {X : Fin (L + 1) → Ω → ℝ} (hX_meas : ∀ l, Measurable (X l)) (hX_int : Integrable (X 0) P)
    (hdist : ∀ l, P.map (X l) = P.map (X 0)) :
    ∫ ω, finCVaR (fun _ : Fin (L + 1) ↦ ((L + 1 : ℕ) : ℝ)⁻¹) β (fun l ↦ X l ω) ∂P ≤
      rvExpectedShortfall P β (X 0) := by
  let q : Fin (L + 1) → ℝ := fun _ ↦ ((L + 1 : ℕ) : ℝ)⁻¹
  have hq : IsProbDist q := ⟨fun _ ↦ by positivity, by
    simp only [q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity : ((L + 1 : ℕ) : ℝ) ≠ 0)⟩
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hXl_int : ∀ l, Integrable (X l) P := fun l ↦ by
    have h0 : Integrable id (P.map (X 0)) :=
      (integrable_map_measure aestronglyMeasurable_id (hX_meas 0).aemeasurable).mpr hX_int
    rw [← hdist l] at h0
    exact (integrable_map_measure aestronglyMeasurable_id (hX_meas l).aemeasurable).mp h0
  let t₀ := rvValueAtRisk P β (X 0)
  have hru_pt : ∀ ω, finCVaR q β (fun l ↦ X l ω) ≤
      t₀ + (1 - β)⁻¹ * ∑ l : Fin (L + 1), q l * max (X l ω - t₀) 0 := by
    intro ω
    rw [finCVaR_eq_sInf_rockafellarUryasev hq hβ]
    refine csInf_le ?_ ⟨t₀, rfl⟩
    use ∑ l : Fin (L + 1), q l * X l ω
    rintro _ ⟨η, rfl⟩
    let ν : Measure ℝ := hq.toPMF.toMeasure.map (fun l ↦ X l ω)
    have _ : IsProbabilityMeasure hq.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure _
    have _ : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance
    have hν_int : Integrable id ν :=
      (integrable_map_measure aestronglyMeasurable_id (measurable_of_finite _).aemeasurable).mpr
        Integrable.of_finite
    have hlow := integral_le_expectedShortfall hν_int ⟨hβ.1.le, hβ.2⟩
    have hle := expectedShortfall_le_rockafellarUryasevObj hν_int hβ η
    have hid1 : ∫ x, x ∂ν = ∑ l : Fin (L + 1), q l * X l ω := by
      change ∫ x, id x ∂(hq.toPMF.toMeasure.map fun l ↦ X l ω) = _
      rw [integral_map (measurable_of_finite _).aemeasurable aestronglyMeasurable_id,
        integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ l (measurableSet_singleton l),
        hq.toReal_toPMF_apply, smul_eq_mul, id_eq]
    have hid2 : rockafellarUryasevObj ν β η =
        η + (1 - β)⁻¹ * ∑ l : Fin (L + 1), q l * max (X l ω - η) 0 := by
      rw [rockafellarUryasevObj_apply, integral_map (measurable_of_finite _).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop)), integral_fintype Integrable.of_finite]
      congr 2
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Measure.real, PMF.toMeasure_apply_singleton _ l (measurableSet_singleton l),
        hq.toReal_toPMF_apply, smul_eq_mul]
    linarith
  have hvar_meas : Measurable (fun ω ↦ finVaR q β (fun l ↦ X l ω)) :=
    measurable_finVaR_sample hq hβ hX_meas
  have hcvar_meas : Measurable (fun ω ↦ finCVaR q β (fun l ↦ X l ω)) := by
    have heq : (fun ω ↦ finCVaR q β (fun l ↦ X l ω)) =
        fun ω ↦ finVaR q β (fun l ↦ X l ω) +
          (1 - β)⁻¹ * ∑ l : Fin (L + 1), q l * max (X l ω - finVaR q β (fun l ↦ X l ω)) 0 := by
      ext ω; exact finCVaR_of_mem_Ioo q hβ _
    rw [heq]
    refine hvar_meas.add (measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ ↦ ?_))
    exact measurable_const.mul (((hX_meas l).sub hvar_meas).max measurable_const)
  have hcvar_int : Integrable (fun ω ↦ finCVaR q β (fun l ↦ X l ω)) P := by
    have hsum_int : Integrable (fun ω ↦ (1 + (1 - β)⁻¹ * 2) * ∑ l : Fin (L + 1), |X l ω|) P :=
      (integrable_finsetSum Finset.univ fun l _ ↦ (hXl_int l).abs).const_mul _
    refine hsum_int.mono' hcvar_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨l₀, _, hl₀⟩ := exists_pos_eq_finVaR hq ⟨hβ.1, hβ.2.le⟩ (fun l ↦ X l ω)
    have hv_bd : |finVaR q β (fun l ↦ X l ω)| ≤ ∑ l : Fin (L + 1), |X l ω| := by
      rw [← hl₀]
      exact Finset.single_le_sum (f := fun l ↦ |X l ω|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ l₀)
    have hmax_bd : ∑ l : Fin (L + 1), q l * max (X l ω - finVaR q β (fun l ↦ X l ω)) 0 ≤
        2 * ∑ l : Fin (L + 1), |X l ω| := by
      calc ∑ l : Fin (L + 1), q l * max (X l ω - finVaR q β (fun l ↦ X l ω)) 0
          ≤ ∑ l : Fin (L + 1), q l * (|X l ω| + |finVaR q β (fun l ↦ X l ω)|) := by
            refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (hq.nonneg l)
            exact max_le ((le_abs_self _).trans (abs_sub _ _)) (by positivity)
        _ = (∑ l : Fin (L + 1), q l * |X l ω|) +
              (∑ l : Fin (L + 1), q l) * |finVaR q β (fun l ↦ X l ω)| := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ (∑ l : Fin (L + 1), 1 * |X l ω|) + 1 * ∑ l : Fin (L + 1), |X l ω| := by
            rw [hq.sum_eq_one]
            refine add_le_add (Finset.sum_le_sum fun l _ ↦
              mul_le_mul_of_nonneg_right (hq.le_one l) (abs_nonneg _)) (by linarith)
        _ = 2 * ∑ l : Fin (L + 1), |X l ω| := by simp; ring
    rw [Real.norm_eq_abs, finCVaR_of_mem_Ioo q hβ]
    calc |finVaR q β (fun l ↦ X l ω) +
          (1 - β)⁻¹ * ∑ l : Fin (L + 1), q l * max (X l ω - finVaR q β (fun l ↦ X l ω)) 0|
        ≤ |finVaR q β (fun l ↦ X l ω)| +
            |(1 - β)⁻¹ * ∑ l : Fin (L + 1), q l * max (X l ω - finVaR q β (fun l ↦ X l ω)) 0| :=
          abs_add_le _ _
      _ ≤ (∑ l : Fin (L + 1), |X l ω|) + (1 - β)⁻¹ * (2 * ∑ l : Fin (L + 1), |X l ω|) := by
          gcongr
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr h1β.le)
            (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hq.nonneg l) (le_max_right _ _)))]
          exact mul_le_mul_of_nonneg_left hmax_bd (inv_nonneg.mpr h1β.le)
      _ = (1 + (1 - β)⁻¹ * 2) * ∑ l : Fin (L + 1), |X l ω| := by ring
  have hrhs_int : ∀ l, Integrable (fun ω ↦ q l * max (X l ω - t₀) 0) P :=
    fun l ↦ (((hXl_int l).sub (integrable_const t₀)).sup (integrable_zero _ _ _)).const_mul _
  have hmono := integral_mono hcvar_int
    ((integrable_const t₀).add
      ((integrable_finsetSum Finset.univ fun l _ ↦ hrhs_int l).const_mul _))
    hru_pt
  have hrhs_add : ∫ ω, ((fun _ : Ω ↦ t₀) +
      fun ω ↦ (1 - β)⁻¹ * ∑ l : Fin (L + 1), q l * max (X l ω - t₀) 0) ω ∂P =
      t₀ + (1 - β)⁻¹ * ∑ l : Fin (L + 1), ∫ ω, q l * max (X l ω - t₀) 0 ∂P := by
    change ∫ ω, (t₀ + (1 - β)⁻¹ * ∑ l : Fin (L + 1), q l * max (X l ω - t₀) 0) ∂P = _
    rw [integral_add (integrable_const t₀)
        ((integrable_finsetSum Finset.univ fun l _ ↦ hrhs_int l).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ fun l _ ↦ hrhs_int l]
  rw [hrhs_add] at hmono
  have hsum_id : ∑ l : Fin (L + 1), ∫ ω, q l * max (X l ω - t₀) 0 ∂P =
      ∫ ω, max (X 0 ω - t₀) 0 ∂P := by
    have hterm : ∀ l : Fin (L + 1), ∫ ω, q l * max (X l ω - t₀) 0 ∂P =
        q l * ∫ ω, max (X 0 ω - t₀) 0 ∂P := fun l ↦ by
      rw [integral_const_mul]
      congr 1
      have hmap_eq : ∫ ω, max (X l ω - t₀) 0 ∂P = ∫ x, max (x - t₀) 0 ∂(P.map (X l)) :=
        (integral_map (hX_meas l).aemeasurable
          (Continuous.aestronglyMeasurable ((continuous_id.sub continuous_const).max
            continuous_const))).symm
      rw [hmap_eq, hdist l, integral_map (f := fun x : ℝ ↦ max (x - t₀) 0)
        (hX_meas 0).aemeasurable
        (Continuous.aestronglyMeasurable ((continuous_id.sub continuous_const).max
          continuous_const))]
    simp_rw [hterm, ← Finset.sum_mul, hq.sum_eq_one, one_mul]
  rw [hsum_id] at hmono
  have _ : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr ‹_›
  have h0_id : Integrable id (P.map (X 0)) :=
    (integrable_map_measure aestronglyMeasurable_id (hX_meas 0).aemeasurable).mpr hX_int
  have hru0 := rockafellarUryasevObj_valueAtRisk h0_id hβ
  rw [rockafellarUryasevObj_apply,
    integral_map (f := fun x : ℝ ↦ max (x - valueAtRisk (P.map (X 0)) β) 0)
      (hX_meas 0).aemeasurable
      (Continuous.aestronglyMeasurable ((continuous_id.sub continuous_const).max
        continuous_const)),
    ← rvValueAtRisk_apply, ← rvExpectedShortfall_apply] at hru0
  exact hmono.trans_eq hru0

private lemma finVaR_fin2_half_eq_min (a b : ℝ) :
    finVaR (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 2) ![a, b] = min a b := by
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hset : {η : ℝ | (1 / 2 : ℝ) ≤ finCdf q ![a, b] η} = Set.Ici (min a b) := by
    ext η
    simp only [finCdf_apply, Fin.sum_univ_two, Fin.isValue, Set.indicator_apply,
      Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ici, q]
    rcases le_or_gt a η with ha | ha <;> rcases le_or_gt b η with hb | hb
    · simp [ha, hb]
    · simp [ha, not_le.mpr hb]
    · simp [not_le.mpr ha, hb]
    · simp [not_le.mpr ha, not_le.mpr hb]
  rw [finVaR_def, hset, csInf_Ici]

private lemma finCVaR_fin2_half_eq_max (a b : ℝ) :
    finCVaR (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 2) ![a, b] = max a b := by
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  rw [finCVaR_of_mem_Ioo q ⟨by norm_num, by norm_num⟩ ![a, b],
    finVaR_fin2_half_eq_min a b, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, q]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, sub_self, max_eq_right (le_refl 0),
      max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left h, sub_self, max_eq_right (le_refl 0),
      max_eq_left (sub_nonneg.mpr h)]
    ring

private lemma integral_min_uniformMeasure_zero_one {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    ∫ y, min x y ∂(TauCeti.Probability.uniformMeasure 0 1) = x - x ^ 2 / 2 := by
  rw [TauCeti.Probability.integral_uniformMeasure zero_le_one, sub_zero, inv_one, one_smul]
  have hc : Continuous (fun y : ℝ ↦ min x y) := continuous_const.min continuous_id
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x 1)]
  have hL : ∫ y in (0 : ℝ)..x, min x y = ∫ y in (0 : ℝ)..x, y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le hx.1.le] at hy
      exact min_eq_right hy.2
  have hR : ∫ y in x..1, min x y = ∫ _ in x..1, x :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le hx.2] at hy
      exact min_eq_left hy.1
  rw [hL, hR]
  simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Strict finite-sample downward bias witness: for two i.i.d. `Uniform(0, 1)` samples at
`β = 1 / 2`, the expected empirical VaR is `1 / 3 < 1 / 2 = VaR` and the expected empirical CVaR
is `2 / 3 < 3 / 4 = CVaR`. -/
theorem uniform_fin2_empiricalVaR_empiricalCVaR_lt :
    let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let P2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ μ₀
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    (∫ x, finVaR q (1 / 2) x ∂P2) = 1 / 3 ∧
      valueAtRisk μ₀ (1 / 2) = 1 / 2 ∧
      (∫ x, finCVaR q (1 / 2) x ∂P2) = 2 / 3 ∧
      expectedShortfall μ₀ (1 / 2) = 3 / 4 := by
  intro μ₀ P2 q
  have _ : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one
  have _ : IsProbabilityMeasure P2 := inferInstance
  have hvar0 : valueAtRisk μ₀ (1 / 2) = 1 / 2 := by
    rw [valueAtRisk_apply, TauCeti.Probability.quantile_uniformMeasure zero_lt_one
      ⟨by norm_num, by norm_num⟩]
    norm_num
  have hes0 : expectedShortfall μ₀ (1 / 2) = 3 / 4 := by
    rw [expectedShortfall_apply]
    have heq : Set.EqOn (μ₀.quantile) id (Set.Ioo (1 / 2 : ℝ) 1) := fun u hu ↦ by
      rw [TauCeti.Probability.quantile_uniformMeasure zero_lt_one
        ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hu.1, hu.2⟩]
      simp
    rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num)]
    simp
    norm_num
  let e : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦ by
        fin_cases i <;> [exact measurable_fst; exact measurable_snd]
      measurable_invFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1) }
  have he_mp : MeasurePreserving e (μ₀.prod μ₀) P2 := by
    refine ⟨e.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    have hpre : e ⁻¹' (Set.univ.pi s) = s 0 ×ˢ s 1 := by
      ext p
      simp only [e, MeasurableEquiv.coe_mk, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_two, Set.mem_prod]
      rfl
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
      Fin.prod_univ_two]
  have hint_prod : ∀ g : ℝ × ℝ → ℝ, Integrable g (μ₀.prod μ₀) →
      (∫ x, g (x 0, x 1) ∂P2) = ∫ x, ∫ y, g (x, y) ∂μ₀ ∂μ₀ := fun g hg ↦ by
    have h_eq : (∫ x, g (x 0, x 1) ∂P2) = ∫ p, g p ∂(μ₀.prod μ₀) :=
      he_mp.symm.integral_comp' g
    rw [h_eq, MeasureTheory.integral_prod g hg]
  have hid_int : Integrable (fun x : ℝ ↦ x) μ₀ :=
    TauCeti.Probability.integrable_uniformMeasure
      (continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hfst_int : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ₀.prod μ₀) := hid_int.comp_fst μ₀
  have hsnd_int : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ₀.prod μ₀) := hid_int.comp_snd μ₀
  have hmin_int : Integrable (fun p : ℝ × ℝ ↦ min p.1 p.2) (μ₀.prod μ₀) :=
    hfst_int.inf hsnd_int
  have hmax_int : Integrable (fun p : ℝ × ℝ ↦ max p.1 p.2) (μ₀.prod μ₀) :=
    hfst_int.sup hsnd_int
  have hfin2_var_fn : (fun x : Fin 2 → ℝ ↦ finVaR q (1 / 2) x) = fun x ↦ min (x 0) (x 1) := by
    ext x
    rw [show x = ![x 0, x 1] from funext fun i ↦ by fin_cases i <;> rfl]
    exact finVaR_fin2_half_eq_min (x 0) (x 1)
  have hvar_exp : (∫ x, finVaR q (1 / 2) x ∂P2) = 1 / 3 := by
    rw [hfin2_var_fn, hint_prod (fun p : ℝ × ℝ ↦ min p.1 p.2) hmin_int]
    have hae : (fun x : ℝ ↦ ∫ y, min x y ∂μ₀) =ᵐ[μ₀] fun x ↦ x - x ^ 2 / 2 := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
      exact integral_min_uniformMeasure_zero_one hx
    rw [integral_congr_ae hae, TauCeti.Probability.integral_uniformMeasure zero_le_one,
      sub_zero, inv_one, one_smul]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 / 2) volume 0 1 :=
      ((continuous_pow 2).div_const 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hi1 hi2, integral_id, intervalIntegral.integral_div,
      integral_pow]
    norm_num
  have hcvar_exp : (∫ x, finCVaR q (1 / 2) x ∂P2) = 2 / 3 := by
    have heq : (fun x : Fin 2 → ℝ ↦ finCVaR q (1 / 2) x) = fun x ↦ max (x 0) (x 1) := by
      ext x
      rw [show x = ![x 0, x 1] from funext fun i ↦ by fin_cases i <;> rfl]
      exact finCVaR_fin2_half_eq_max (x 0) (x 1)
    have hsum_pt : (fun p : ℝ × ℝ ↦ max p.1 p.2) = fun p ↦ (p.1 + p.2) - min p.1 p.2 := by
      ext p; linarith [min_add_max p.1 p.2]
    have hid_exp : ∫ x : ℝ, x ∂μ₀ = 1 / 2 :=
      (TauCeti.Probability.integral_id_uniformMeasure zero_lt_one).trans (by norm_num)
    have hfst_exp : (∫ p : ℝ × ℝ, p.1 ∂(μ₀.prod μ₀)) = 1 / 2 := by
      rw [MeasureTheory.integral_prod _ hfst_int]
      simp only [integral_const, probReal_univ, one_smul]
      exact hid_exp
    have hsnd_exp : (∫ p : ℝ × ℝ, p.2 ∂(μ₀.prod μ₀)) = 1 / 2 := by
      rw [MeasureTheory.integral_prod _ hsnd_int]
      simp only [integral_const, probReal_univ, one_smul]
      exact hid_exp
    have hmin_exp : (∫ p : ℝ × ℝ, min p.1 p.2 ∂(μ₀.prod μ₀)) = 1 / 3 := by
      rw [MeasureTheory.integral_prod _ hmin_int,
        ← hint_prod (fun p : ℝ × ℝ ↦ min p.1 p.2) hmin_int, ← hfin2_var_fn]
      exact hvar_exp
    have hadd_int : Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ₀.prod μ₀) := hfst_int.add hsnd_int
    have hadd_exp : ∫ p : ℝ × ℝ, (p.1 + p.2) ∂(μ₀.prod μ₀) = 1 := by
      rw [integral_add hfst_int hsnd_int, hfst_exp, hsnd_exp]
      norm_num
    rw [heq, hint_prod (fun p : ℝ × ℝ ↦ max p.1 p.2) hmax_int,
      ← MeasureTheory.integral_prod _ hmax_int, hsum_pt,
      integral_sub hadd_int hmin_int, hadd_exp, hmin_exp]
    norm_num
  exact ⟨hvar_exp, hvar0, hcvar_exp, hes0⟩

end SamplingCVaRAndBias

end PaperLib.ProbabilityTheory
