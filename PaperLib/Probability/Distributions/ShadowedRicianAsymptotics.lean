/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.ShadowedRician

/-!
# Small-Argument and High-SNR Asymptotics of the Shadowed-Rician Distribution

This module develops the origin limit of the Shadowed-Rician density, the small-argument
derivative of the cumulative distribution function at $0^+$, the high-SNR scaling limit
$P\,\mathcal{S}_{m, c, \Omega}((-\infty, u / P)) \to \alpha(m, c, \Omega)\,u$ as $P \to +\infty$,
and a uniform linear upper bound $P\,\mathcal{S}_{m, c, \Omega}((-\infty, u / P)) \le C u$ valid
for all $P \ge 1$ and $u \ge 0$ for Lebesgue Dominated Convergence in outage asymptotics.

## Main declarations

* `ProbabilityTheory.tendsto_shadowedRicianPDFReal_nhdsGT_zero`: right-hand limit $f(x) \to \alpha$
  as $x \to 0^+$.
* `ProbabilityTheory.tendsto_inv_mul_measureReal_Iio_nhdsGT_zero`: small-argument CDF scaling
  $u^{-1}\,\mathcal{S}_{m, c, \Omega}((-\infty, u)) \to \alpha$ as $u \to 0^+$.
* `ProbabilityTheory.tendsto_mul_measureReal_Iio_div_shadowedRicianMeasure`,
  `ProbabilityTheory.tendsto_mul_measureReal_Iic_div_shadowedRicianMeasure`: high-SNR limit
  $P\,\mathcal{S}_{m, c, \Omega}((-\infty, u / P)) \to \alpha u$ as $P \to +\infty$ for $u \ge 0$.
* `ProbabilityTheory.exists_linear_bound_measureReal_Iio_shadowedRicianMeasure`,
  `ProbabilityTheory.exists_linear_bound_mul_measureReal_Iio_div_shadowedRicianMeasure`: uniform
  linear upper bounds for Dominated Convergence.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

private lemma continuous_re_kummerM_one_asymp (m a : ℝ) :
    Continuous fun x : ℝ ↦ (Complex.kummerM (m : ℂ) 1 ((a * x : ℝ) : ℂ)).re := by
  have h0 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have han : AnalyticOnNhd ℂ (Complex.kummerM (m : ℂ) 1) Set.univ :=
    Complex.analyticOnNhd_kummerM (m : ℂ) h0
  have hC : Continuous (Complex.kummerM (m : ℂ) 1) :=
    continuous_iff_continuousAt.mpr fun z ↦ (han z trivial).continuousAt
  exact Complex.continuous_re.comp <|
    hC.comp <| Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)

private def shadowedRicianSmoothCore (m c Ω x : ℝ) : ℝ :=
  shadowedRicianAlpha m c Ω * Real.exp (-shadowedRicianBeta c * x) *
    (Complex.kummerM (m : ℂ) 1 ((shadowedRicianDelta m c Ω * x : ℝ) : ℂ)).re

private lemma continuous_shadowedRicianSmoothCore (m c Ω : ℝ) :
    Continuous (shadowedRicianSmoothCore m c Ω) :=
  (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
    (continuous_re_kummerM_one_asymp m (shadowedRicianDelta m c Ω))

private lemma shadowedRicianSmoothCore_zero (m c Ω : ℝ) :
    shadowedRicianSmoothCore m c Ω 0 = shadowedRicianAlpha m c Ω := by
  simp [shadowedRicianSmoothCore]

/-- Right-hand origin limit of the Shadowed-Rician PDF: `f(x) → α` as `x → 0+`. -/
theorem tendsto_shadowedRicianPDFReal_nhdsGT_zero {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    Tendsto (shadowedRicianPDFReal m c Ω) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (shadowedRicianAlpha m c Ω)) := by
  have hev : shadowedRicianPDFReal m c Ω =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      shadowedRicianSmoothCore m c Ω := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact shadowedRicianPDFReal_of_pos hm hc hΩ hx
  have hlim : Tendsto (shadowedRicianSmoothCore m c Ω) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (shadowedRicianAlpha m c Ω)) := by
    rw [← shadowedRicianSmoothCore_zero m c Ω]
    exact ((continuous_shadowedRicianSmoothCore m c Ω).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  exact hlim.congr' hev.symm

private lemma measureReal_Iio_shadowedRicianMeasure_eq_integral {m c Ω u : ℝ} (hu : 0 ≤ u) :
    (shadowedRicianMeasure m c Ω).real (Set.Iio u) =
      ∫ x in (0 : ℝ)..u, shadowedRicianPDFReal m c Ω x := by
  have hint := (integrable_shadowedRicianPDFReal m c Ω).integrableOn (s := Set.Iio u)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Iio u)] shadowedRicianPDFReal m c Ω :=
    ae_of_all _ (shadowedRicianPDFReal_nonneg m c Ω)
  have hpdf : shadowedRicianPDF m c Ω =
      fun x ↦ ENNReal.ofReal (shadowedRicianPDFReal m c Ω x) := rfl
  rw [measureReal_def, shadowedRicianMeasure_def, hpdf, withDensity_apply _ measurableSet_Iio,
    ← integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable]
  have hcompl : ∫ x in Set.Iio (0 : ℝ), shadowedRicianPDFReal m c Ω x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x < 0) ↦
      shadowedRicianPDFReal_of_nonpos hx.le
  have hsplit : Set.Iio (0 : ℝ) ∪ Set.Ico 0 u = Set.Iio u := by
    rw [Set.Iio_union_Ico (min_le_left 0 u), max_eq_right hu]
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ico 0 u) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1
  rw [← hsplit, setIntegral_union hdisj measurableSet_Ico
    (integrable_shadowedRicianPDFReal m c Ω).integrableOn
    (integrable_shadowedRicianPDFReal m c Ω).integrableOn,
    hcompl, zero_add, setIntegral_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hu]

/-- Small-argument CDF derivative limit at zero: `u⁻¹ * μ(Iio u) → α` as `u → 0+`. -/
theorem tendsto_inv_mul_measureReal_Iio_nhdsGT_zero {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    Tendsto (fun u : ℝ ↦ u⁻¹ * (shadowedRicianMeasure m c Ω).real (Set.Iio u))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (shadowedRicianAlpha m c Ω)) := by
  have hg_cont := continuous_shadowedRicianSmoothCore m c Ω
  have hd : HasDerivAt (fun u : ℝ ↦ ∫ x in (0 : ℝ)..u, shadowedRicianSmoothCore m c Ω x)
      (shadowedRicianAlpha m c Ω) 0 := by
    rw [← shadowedRicianSmoothCore_zero m c Ω]
    exact intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hslope : Tendsto
      (fun u : ℝ ↦ u⁻¹ * ∫ x in (0 : ℝ)..u, shadowedRicianSmoothCore m c Ω x)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (shadowedRicianAlpha m c Ω)) := by
    have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ) :=
      nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ne_of_gt hx
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left hsub
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simp [slope_def_field, div_eq_inv_mul]
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  rw [measureReal_Iio_shadowedRicianMeasure_eq_integral hu.le]
  congr 1
  rw [intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_of_le hu.le]
  refine setIntegral_congr_fun measurableSet_Ioc fun x (hx : x ∈ Set.Ioc 0 u) ↦ ?_
  exact (shadowedRicianPDFReal_of_pos hm hc hΩ hx.1).symm

/-- High-SNR scaling limit: for every fixed `u ≥ 0`,
`P * (shadowedRicianMeasure m c Ω).real (Set.Iio (u / P)) → shadowedRicianAlpha m c Ω * u` as
`P → +∞`. -/
theorem tendsto_mul_measureReal_Iio_div_shadowedRicianMeasure {m c Ω u : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) (hu : 0 ≤ u) :
    Tendsto (fun P : ℝ ↦ P * (shadowedRicianMeasure m c Ω).real (Set.Iio (u / P)))
      atTop (𝓝 (shadowedRicianAlpha m c Ω * u)) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hzero : (shadowedRicianMeasure m c Ω).real (Set.Iio 0) = 0 := by
      rw [measureReal_Iio_shadowedRicianMeasure_eq_integral le_rfl, intervalIntegral.integral_same]
    simp only [zero_div, hzero, mul_zero, tendsto_const_nhds]
  · have hratio : Tendsto (fun P : ℝ ↦ u / P) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact tendsto_const_nhds.div_atTop tendsto_id
      · filter_upwards [eventually_gt_atTop 0] with P (hP : 0 < P)
        exact div_pos hu_pos hP
    have hcomp := (tendsto_inv_mul_measureReal_Iio_nhdsGT_zero hm hc hΩ).comp hratio
    have hmul := hcomp.mul_const u
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with P (hP : 0 < P)
    dsimp only [Function.comp_apply]
    have hu0 : u ≠ 0 := hu_pos.ne'
    have hP0 : P ≠ 0 := hP.ne'
    field_simp [hu0, hP0]

/-- Closed-interval counterpart of `tendsto_mul_measureReal_Iio_div_shadowedRicianMeasure` via
atomlessness of `shadowedRicianMeasure`. -/
theorem tendsto_mul_measureReal_Iic_div_shadowedRicianMeasure {m c Ω u : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) (hu : 0 ≤ u) :
    Tendsto (fun P : ℝ ↦ P * (shadowedRicianMeasure m c Ω).real (Set.Iic (u / P)))
      atTop (𝓝 (shadowedRicianAlpha m c Ω * u)) := by
  refine (tendsto_mul_measureReal_Iio_div_shadowedRicianMeasure hm hc hΩ hu).congr fun P ↦ ?_
  rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton (u / P)))]

/-- Uniform linear upper bound for Lebesgue Dominated Convergence: for `0 < m, 0 < c, 0 ≤ Ω`,
there exists `C > 0` such that `P * μ.real (Iio (u / P)) ≤ C * u` for all `P ≥ 1` and `u ≥ 0`. -/
theorem exists_linear_bound_mul_measureReal_Iio_div_shadowedRicianMeasure {m c Ω : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hΩ : 0 ≤ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P → ∀ u : ℝ, 0 ≤ u →
      P * (shadowedRicianMeasure m c Ω).real (Set.Iio (u / P)) ≤ C * u := by
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) (continuous_shadowedRicianSmoothCore m c Ω).continuousOn
  let C : ℝ := max (shadowedRicianSmoothCore m c Ω x₀) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, fun P hP u hu ↦ ?_⟩
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  let v : ℝ := u / P
  have hv_nn : 0 ≤ v := div_nonneg hu hP_pos.le
  by_cases hv1 : v ≤ 1
  · have hm_eq := measureReal_Iio_shadowedRicianMeasure_eq_integral (m := m) (c := c) (Ω := Ω) hv_nn
    have hle_int : ∫ x in (0 : ℝ)..v, shadowedRicianPDFReal m c Ω x ≤ ∫ _ in (0 : ℝ)..v, C := by
      refine intervalIntegral.integral_mono_on hv_nn
        (integrable_shadowedRicianPDFReal m c Ω).intervalIntegrable intervalIntegrable_const
        fun x hx ↦ ?_
      by_cases hx0 : 0 < x
      · rw [shadowedRicianPDFReal_of_pos hm hc hΩ hx0]
        exact (hx₀_max ⟨hx.1, hx.2.trans hv1⟩).trans (le_max_left _ _)
      · rw [not_lt] at hx0
        rw [shadowedRicianPDFReal_of_nonpos hx0]
        exact hC_pos.le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
    calc P * (shadowedRicianMeasure m c Ω).real (Set.Iio v)
        ≤ P * (v * C) := mul_le_mul_of_nonneg_left (hm_eq.symm ▸ hle_int) hP_pos.le
      _ = C * u := by dsimp only [v]; field_simp [hP_pos.ne']
  · rw [not_le] at hv1
    have _ : IsProbabilityMeasure (shadowedRicianMeasure m c Ω) :=
      isProbabilityMeasure_shadowedRicianMeasure hm hc hΩ
    have hprob_le : (shadowedRicianMeasure m c Ω).real (Set.Iio v) ≤ 1 := measureReal_le_one
    have h1 : (1 : ℝ) ≤ C * v := by
      calc (1 : ℝ) ≤ 1 * v := by linarith
        _ ≤ C * v := mul_le_mul_of_nonneg_right (le_max_right _ _) hv_nn
    calc P * (shadowedRicianMeasure m c Ω).real (Set.Iio v)
        ≤ P * 1 := mul_le_mul_of_nonneg_left hprob_le hP_pos.le
      _ ≤ P * (C * v) := mul_le_mul_of_nonneg_left h1 hP_pos.le
      _ = C * u := by dsimp only [v]; field_simp [hP_pos.ne']

end ProbabilityTheory

end
