module

public import PaperLib.Probability.ExtremeValue.GumbelScaling
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Berman's Beta-Product Tail Asymptotics for Gumbel Auxiliary Scaling

Tail asymptotics and Gumbel domain-of-attraction preservation for random products `R * √Z` and
symmetrized products `S * R * √Z`, where `R ~ μ` has an infinite right endpoint with de Haan
auxiliary scale `h`, `Z ~ betaMeasure a b` (`a, b > 0`), and `S ~ rademacherMeasure` is an
independent symmetric `±1` sign (Berman's Beta-product theorem).

## Main declarations

* `ProbabilityTheory.measure_Iic_zero_mul_sqrt_beta`,
  `ProbabilityTheory.survivalFun_mul_sqrt_beta_eq_integral`.
* `ProbabilityTheory.tendsto_survivalFun_mul_sqrt_beta`,
  `ProbabilityTheory.rightEndpoint_mul_sqrt_beta`,
  `ProbabilityTheory.hasDeHaanAuxiliaryTail_mul_sqrt_beta`.
* `ProbabilityTheory.survivalFun_rademacher_mul_of_pos`,
  `ProbabilityTheory.tendsto_survivalFun_rademacher_mul_sqrt_beta`,
  `ProbabilityTheory.rightEndpoint_rademacher_mul_sqrt_beta`,
  `ProbabilityTheory.hasDeHaanAuxiliaryTail_rademacher_mul_sqrt_beta`.
* `ProbabilityTheory.exists_tendsto_survivalFun_mul_sqrt_beta`: active non-vacuity witness on
  `expMeasure 1` with constant auxiliary scale `fun _ ↦ 1`.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Support and Integral Representation of `R * √Z` -/

/-- If `μ` is supported on `(0, ∞)` (`μ (Iic 0) = 0`) and `a, b > 0`, then the pushforward of
`μ.prod (betaMeasure a b)` under `(r, z) ↦ r * √z` is also supported on `(0, ∞)`. -/
theorem measure_Iic_zero_mul_sqrt_beta {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ0 : μ (Iic 0) = 0) :
    ((μ.prod (betaMeasure a b)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)) (Iic 0) = 0 := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.prod_apply_symm (measurableSet_Iic.preimage (by fun_prop))]
  refine (lintegral_eq_zero_iff
    (measurable_measure_prodMk_right (measurableSet_Iic.preimage (by fun_prop)))).mpr ?_
  filter_upwards [ae_mem_Ioo_betaMeasure a b] with z hz
  have hsub : (fun r : ℝ ↦ (r, z)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * √p.2) ⁻¹' Iic 0) ⊆ Iic 0 := by
    intro r hr
    simp only [mem_preimage, mem_Iic] at hr ⊢
    exact nonpos_of_mul_nonpos_left hr (Real.sqrt_pos.mpr hz.1)
  exact measure_mono_null hsub hμ0

/-- Integral representation of the survival function of `R * √Z` (`R ~ μ`, `Z ~ betaMeasure a b`,
independent) for every threshold `u : ℝ`. -/
theorem survivalFun_mul_sqrt_beta_eq_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u : ℝ) :
    survivalFun ((μ.prod (betaMeasure a b)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)) u =
      (1 / beta a b) *
        ∫ z in Ioo (0 : ℝ) 1, z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z) := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  let ρ := (μ.prod (betaMeasure a b)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)
  let _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hmeas_pre : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 * √p.2) ⁻¹' Ioi u) :=
    measurableSet_Ioi.preimage (by fun_prop)
  have hρ_apply : ρ (Ioi u) = ∫⁻ z, ENNReal.ofReal (survivalFun μ (u / √z)) ∂betaMeasure a b := by
    dsimp only [ρ]
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, Measure.prod_apply_symm hmeas_pre]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_betaMeasure a b] with z hz
    have hset : (fun r : ℝ ↦ (r, z)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * √p.2) ⁻¹' Ioi u) =
        Ioi (u / √z) := by
      ext r; simp only [mem_preimage, mem_Ioi, div_lt_iff₀ (Real.sqrt_pos.mpr hz.1)]
    rw [hset, survivalFun_eq_measureReal_Ioi, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hsurv_int : survivalFun ρ u = ∫ z, survivalFun μ (u / √z) ∂betaMeasure a b := by
    rw [survivalFun_eq_measureReal_Ioi, measureReal_def, hρ_apply,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
        ((measurable_survivalFun μ).comp (by fun_prop)).aestronglyMeasurable]
  rw [hsurv_int, integral_betaMeasure_eq_one_div_beta_smul ha hb]
  simp only [smul_eq_mul]

/-! ### 2. Berman's Beta-Product Tail Asymptotics -/

private lemma integrableOn_rpow_mul_one_add_rpow {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    IntegrableOn (fun s : ℝ ↦ s ^ (b - 1) * (1 + ε * s) ^ (-(b + 2))) (Ioi 0) := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (b - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := b - 1)
        (by linarith)).1
    refine h1.mono' (by fun_prop : Measurable fun s : ℝ ↦ s ^ (b - 1) *
        (1 + ε * s) ^ (-(b + 2))).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    have hs_pos : 0 < s := hs.1
    rw [Real.norm_of_nonneg (by positivity)]
    have hpow_le : (1 + ε * s) ^ (-(b + 2)) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by linarith [mul_pos hε hs_pos]) (by linarith)
    exact mul_le_of_le_one_right (rpow_nonneg hs_pos.le _) hpow_le
  · have h2 : IntegrableOn (fun s : ℝ ↦ ε ^ (-(b + 2)) * s ^ (-3 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
    refine h2.mono' (by fun_prop : Measurable fun s : ℝ ↦ s ^ (b - 1) *
        (1 + ε * s) ^ (-(b + 2))).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 1 < s) ↦ ?_
    have hs_pos : 0 < s := zero_lt_one.trans hs
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + ε * s) ^ (-(b + 2)) ≤ (ε * s) ^ (-(b + 2)) :=
      rpow_le_rpow_of_nonpos (mul_pos hε hs_pos) (by linarith) (by linarith)
    calc s ^ (b - 1) * (1 + ε * s) ^ (-(b + 2))
        ≤ s ^ (b - 1) * (ε * s) ^ (-(b + 2)) :=
          mul_le_mul_of_nonneg_left h1 (rpow_nonneg hs_pos.le _)
      _ = s ^ (b - 1) * (ε ^ (-(b + 2)) * s ^ (-(b + 2))) := by
          rw [mul_rpow hε.le hs_pos.le]
      _ = ε ^ (-(b + 2)) * (s ^ (b - 1) * s ^ (-(b + 2))) := by ring
      _ = ε ^ (-(b + 2)) * s ^ (-3 : ℝ) := by
          rw [← rpow_add hs_pos]; congr 2; ring

/-- **Berman's Beta-product tail theorem**: if `μ` has infinite right endpoint and satisfies
`HasDeHaanAuxiliaryTail μ h`, and `a, b > 0`, then
`ρ := (μ.prod (betaMeasure a b)).map (fun p ↦ p.1 * √p.2)` satisfies
`survivalFun ρ u / (2 ^ b * (Gamma (a + b) / Gamma a) * (u / h u) ^ (-b) * survivalFun μ u) → 1`
as `u → +∞`. -/
theorem tendsto_survivalFun_mul_sqrt_beta {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun u ↦ survivalFun ((μ.prod (betaMeasure a b)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)) u /
        (2 ^ b * (Real.Gamma (a + b) / Real.Gamma a) * (u / h u) ^ (-b) * survivalFun μ u))
      atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  obtain ⟨hh_pos, _⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  have hlam_top : Tendsto (fun u ↦ u / h u) atTop atTop := tendsto_id_div_scale_atTop htop hh
  have hGamma_a : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGamma_b : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hGamma_ab : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (add_pos ha hb)
  have hbeta_pos : 0 < beta a b := beta_pos ha hb
  have hker_int : IntegrableOn (fun z : ℝ ↦ z ^ (a - 1) * (1 - z) ^ (b - 1)) (Ioo 0 1) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (betaMeasure a b) := integrable_const 1
    rw [integrable_betaMeasure_iff ha hb] at h1
    have heq : (fun x : ℝ ↦ betaPDFReal a b x • (1 : ℝ)) =
        (Ioo (0 : ℝ) 1).indicator (fun z ↦ (1 / beta a b) * (z ^ (a - 1) * (1 - z) ^ (b - 1))) := by
      ext z; simp only [smul_eq_mul, mul_one, betaPDFReal, indicator, mem_Ioo]
      split_ifs <;> ring
    rw [heq, integrable_indicator_iff measurableSet_Ioo] at h1
    exact (integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (one_div_ne_zero hbeta_pos.ne')) _).mp h1
  have hker_integral : ∫ z in Ioo (0 : ℝ) 1, z ^ (a - 1) * (1 - z) ^ (b - 1) = beta a b := by
    have h1 := integral_betaMeasure_eq_one_div_beta_smul ha hb (fun _ : ℝ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_div] at h1
    have h2 := (eq_inv_mul_iff_mul_eq₀ hbeta_pos.ne').mp h1
    linarith
  let denom : ℝ → ℝ := fun u ↦
    2 ^ b * (Real.Gamma (a + b) / Real.Gamma a) * (u / h u) ^ (-b) * survivalFun μ u
  let lower : ℝ → ℝ := fun u ↦
    ((1 / beta a b) *
      ∫ z in Ioo (0 : ℝ) (1 / 2), z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z)) /
      denom u
  have hlower_zero : Tendsto lower atTop (𝓝 0) := by
    have hres := tendsto_rpow_mul_survivalFun_mul_div_zero htop hh
      (show (1 : ℝ) < √2 by rw [lt_sqrt zero_le_one]; norm_num) b
    have hupper : Tendsto (fun u ↦ (2 ^ b * (Real.Gamma (a + b) / Real.Gamma a))⁻¹ *
        ((u / h u) ^ b * (survivalFun μ (√2 * u) / survivalFun μ u))) atTop (𝓝 0) := by
      simpa using hres.const_mul _
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hh_pos] with u hu hhu
      have hden_pos : 0 < denom u := by
        dsimp only [denom]
        have := survivalFun_pos_of_rightEndpoint_eq_top htop u; positivity
      refine div_nonneg (mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioo fun z hz ↦ ?_)) hden_pos.le
      exact mul_nonneg (mul_nonneg (rpow_nonneg hz.1.le _) (rpow_nonneg (by linarith [hz.2]) _))
        (survivalFun_nonneg μ _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hh_pos] with u hu hhu
      have hSu_pos : 0 < survivalFun μ u := survivalFun_pos_of_rightEndpoint_eq_top htop u
      have hlam_pos : 0 < u / h u := div_pos hu hhu
      have hden_pos : 0 < denom u := by dsimp only [denom]; positivity
      have hint_sub : IntegrableOn
          (fun z : ℝ ↦ z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z))
          (Ioo 0 (1 / 2)) := by
        refine (hker_int.mono_set (Ioo_subset_Ioo_right (by norm_num))).mono'
          (by fun_prop : Measurable fun z : ℝ ↦ z ^ (a - 1) * (1 - z) ^ (b - 1) *
            survivalFun μ (u / √z)).aestronglyMeasurable ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ ?_
        have hkn : 0 ≤ z ^ (a - 1) * (1 - z) ^ (b - 1) :=
          mul_nonneg (rpow_nonneg hz.1.le _) (rpow_nonneg (by linarith [hz.2]) _)
        rw [Real.norm_of_nonneg (mul_nonneg hkn (survivalFun_nonneg μ _))]
        exact mul_le_of_le_one_right hkn (survivalFun_le_one μ _)
      have hlow_le : ∫ z in Ioo (0 : ℝ) (1 / 2),
            z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z) ≤
          beta a b * survivalFun μ (√2 * u) := by
        calc ∫ z in Ioo (0 : ℝ) (1 / 2),
                z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z)
            ≤ ∫ z in Ioo (0 : ℝ) (1 / 2),
                z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (√2 * u) := by
              refine setIntegral_mono_on hint_sub
                ((hker_int.mono_set (Ioo_subset_Ioo_right (by norm_num))).mul_const _)
                measurableSet_Ioo fun z hz ↦ ?_
              refine mul_le_mul_of_nonneg_left (antitone_survivalFun μ ?_)
                (mul_nonneg (rpow_nonneg hz.1.le _) (rpow_nonneg (by linarith [hz.2]) _))
              rw [le_div_iff₀ (Real.sqrt_pos.mpr hz.1), mul_right_comm]
              have hsq : √2 * √z ≤ 1 := by
                rw [← Real.sqrt_mul zero_le_two]
                exact (Real.sqrt_le_sqrt (by linarith [hz.2])).trans_eq Real.sqrt_one
              nlinarith
          _ = (∫ z in Ioo (0 : ℝ) (1 / 2), z ^ (a - 1) * (1 - z) ^ (b - 1)) *
                survivalFun μ (√2 * u) := integral_mul_const _ _
          _ ≤ (∫ z in Ioo (0 : ℝ) 1, z ^ (a - 1) * (1 - z) ^ (b - 1)) *
                survivalFun μ (√2 * u) := by
              refine mul_le_mul_of_nonneg_right ?_ (survivalFun_nonneg μ _)
              exact setIntegral_mono_set hker_int
                (ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦
                  mul_nonneg (rpow_nonneg hz.1.le _) (rpow_nonneg (sub_nonneg.mpr hz.2.le) _))
                (Eventually.of_forall (Ioo_subset_Ioo_right (by norm_num)))
          _ = beta a b * survivalFun μ (√2 * u) := by rw [hker_integral]
      dsimp only [lower]
      have h1 : (1 / beta a b) *
            ∫ z in Ioo (0 : ℝ) (1 / 2), z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z) ≤
          survivalFun μ (√2 * u) := by
        have hm := mul_le_mul_of_nonneg_left hlow_le (one_div_nonneg.mpr hbeta_pos.le)
        rw [one_div]; rwa [one_div, inv_mul_cancel_left₀ hbeta_pos.ne'] at hm
      refine (div_le_div_of_nonneg_right h1 hden_pos.le).trans_eq ?_
      dsimp only [denom]
      rw [rpow_neg hlam_pos.le]
      field_simp [hSu_pos.ne', (rpow_pos_of_pos hlam_pos b).ne',
        (rpow_pos_of_pos two_pos b).ne', hGamma_a.ne', hGamma_ab.ne']
  -- Upper part `Ioo (1 / 2) 1` converges to `1` via `z = 1 - 2 * s / (u / h u)` and DCT.
  set ε : ℝ := (b + 2)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hinv_ε : 1 / ε = b + 2 := by simp [ε]
  obtain ⟨C, hC, T_pot, hpot⟩ := eventually_survivalFun_shift_div_le_rpow htop hh hε_pos
  set Ka : ℝ := max 1 ((1 / 2 : ℝ) ^ (a - 1))
  have hKa_pos : 0 < Ka := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let F : ℝ → ℝ → ℝ := fun u s ↦
    (Ioo (0 : ℝ) (u / h u / 4)).indicator
      (fun s ↦ (1 - 2 * s / (u / h u)) ^ (a - 1) * s ^ (b - 1) *
        (survivalFun μ (u / √(1 - 2 * s / (u / h u))) / survivalFun μ u)) s
  let bound : ℝ → ℝ := fun s ↦ Ka * C * (s ^ (b - 1) * (1 + ε * s) ^ (-(b + 2)))
  have hbound_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_rpow_mul_one_add_rpow hb hε_pos).const_mul (Ka * C)
  have hupper_int_lim : Tendsto (fun u ↦ ∫ s in Ioi (0 : ℝ), F u s) atTop
      (𝓝 (∫ s in Ioi (0 : ℝ), exp (-s) * s ^ (b - 1))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun u ↦
        (Measurable.indicator
          ((((measurable_const.sub ((measurable_const.mul measurable_id).div_const _)).pow_const
            _).mul (measurable_id.pow_const _)).mul
            (((measurable_survivalFun μ).comp
              (measurable_const.div (measurable_const.sub
                ((measurable_const.mul measurable_id).div_const _)).sqrt)).div_const _))
          measurableSet_Ioo).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (max T_pot 1), hh_pos,
        hlam_top.eventually (eventually_gt_atTop (4 : ℝ))] with u hu hhu _
      have huT : T_pot ≤ u := (le_max_left T_pot 1).trans hu
      have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one ((le_max_right T_pot 1).trans hu)
      have hlam_pos : 0 < u / h u := div_pos hu_pos hhu
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      dsimp only [F]
      by_cases hmem : s ∈ Ioo (0 : ℝ) (u / h u / 4)
      · rw [indicator_of_mem hmem]
        set δ : ℝ := 2 * s / (u / h u)
        have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
        have hδ_lt_half : δ < 1 / 2 := by
          dsimp only [δ]; rw [div_lt_iff₀ hlam_pos]; linarith [hmem.2]
        have h1δ_gt_half : 1 / 2 < 1 - δ := by linarith
        have h1δ_pos : 0 < 1 - δ := by linarith
        have h1δ_lt_one : 1 - δ < 1 := by linarith
        have hKa_le : (1 - δ) ^ (a - 1) ≤ Ka := by
          rcases le_or_gt 0 (a - 1) with ha1 | ha1
          · exact (rpow_le_one h1δ_pos.le h1δ_lt_one.le ha1).trans (le_max_left _ _)
          · exact (rpow_le_rpow_of_nonpos one_half_pos h1δ_gt_half.le ha1.le).trans
              (le_max_right _ _)
        have harg_ge : u + s * h u ≤ u / √(1 - δ) := by
          have hsq_pos : 0 < √(1 - δ) := Real.sqrt_pos.mpr h1δ_pos
          have hsq_lt1 : √(1 - δ) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
          have hdenom_lt2 : √(1 - δ) * (1 + √(1 - δ)) < 2 := by nlinarith
          have hrat_eq : 1 / √(1 - δ) - 1 = δ / (√(1 - δ) * (1 + √(1 - δ))) := by
            have hne1 : √(1 - δ) ≠ 0 := hsq_pos.ne'
            have hne2 : 1 + √(1 - δ) ≠ 0 := by linarith
            field_simp [hne1, hne2]
            nlinarith [Real.sq_sqrt h1δ_pos.le]
          have hrat_ge : δ / 2 ≤ 1 / √(1 - δ) - 1 := by
            rw [hrat_eq]
            exact div_le_div_of_nonneg_left hδ_pos.le (by positivity) hdenom_lt2.le
          have hmul := mul_le_mul_of_nonneg_left hrat_ge hu_pos.le
          have hδu : u * (δ / 2) = s * h u := by
            dsimp only [δ]; field_simp [hu_pos.ne', hhu.ne']
          rw [hδu, mul_sub, mul_one, mul_one_div] at hmul
          linarith
        have hS_le : survivalFun μ (u / √(1 - δ)) / survivalFun μ u ≤
            C * (1 + ε * s) ^ (-(b + 2)) := by
          have h1 := div_le_div_of_nonneg_right (antitone_survivalFun μ harg_ge)
            (survivalFun_pos_of_rightEndpoint_eq_top htop u).le
          have h2 := hpot u huT s hs.le; rw [hinv_ε] at h2
          exact h1.trans h2
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg h1δ_pos.le _)
          (rpow_nonneg hs.le _)) (div_nonneg (survivalFun_nonneg μ _) (survivalFun_nonneg μ _)))]
        dsimp only [bound]
        calc (1 - δ) ^ (a - 1) * s ^ (b - 1) *
                (survivalFun μ (u / √(1 - δ)) / survivalFun μ u)
            ≤ Ka * s ^ (b - 1) * (C * (1 + ε * s) ^ (-(b + 2))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hKa_le (rpow_nonneg hs.le _)) hS_le
                (div_nonneg (survivalFun_nonneg μ _) (survivalFun_nonneg μ _)) (by positivity)
          _ = Ka * C * (s ^ (b - 1) * (1 + ε * s) ^ (-(b + 2))) := by ring
      · rw [indicator_of_notMem hmem, norm_zero]
        dsimp only [bound]; positivity
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hδ_zero : Tendsto (fun u ↦ 2 * s / (u / h u)) atTop (𝓝 0) := by
        have h0 := (tendsto_inv_atTop_zero.comp hlam_top).const_mul (2 * s)
        rw [mul_zero] at h0
        exact h0.congr fun u ↦ (div_eq_mul_inv (2 * s) (u / h u)).symm
      have h1δ_one : Tendsto (fun u ↦ 1 - 2 * s / (u / h u)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hδ_zero
      have hpow_one : Tendsto (fun u ↦ (1 - 2 * s / (u / h u)) ^ (a - 1)) atTop (𝓝 1) := by
        simpa using h1δ_one.rpow_const (p := a - 1) (Or.inl one_ne_zero)
      have hsqrt_one : Tendsto (fun u ↦ √(1 - 2 * s / (u / h u))) atTop (𝓝 1) := by
        simpa only [Function.comp_def, sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1δ_one
      let yu : ℝ → ℝ := fun u ↦
        2 * s / (√(1 - 2 * s / (u / h u)) * (1 + √(1 - 2 * s / (u / h u))))
      have hyu_lim : Tendsto yu atTop (𝓝 s) := by
        have hden : Tendsto (fun u ↦ √(1 - 2 * s / (u / h u)) * (1 + √(1 - 2 * s / (u / h u))))
            atTop (𝓝 2) := by
          have := hsqrt_one.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hsqrt_one)
          norm_num at this; exact this
        have hq := (tendsto_const_nhds (x := 2 * s)).div hden two_ne_zero
        rw [mul_div_cancel_left₀ _ two_ne_zero] at hq
        exact hq.congr fun _ ↦ rfl
      have hS_lim : Tendsto
          (fun u ↦ survivalFun μ (u / √(1 - 2 * s / (u / h u))) / survivalFun μ u)
          atTop (𝓝 (exp (-s))) := by
        have hunif := Metric.tendstoUniformlyOn_iff.mp
          (tendstoUniformlyOn_survivalFun_shift_div htop hh (show 0 ≤ s + 1 by linarith))
        refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
        have hexp_cont : ContinuousAt (fun y : ℝ ↦ exp (-y)) s := by fun_prop
        filter_upwards [eventually_gt_atTop (0 : ℝ), hh_pos,
          hlam_top.eventually (eventually_gt_atTop (4 * s + 1)),
          hunif (η / 2) (half_pos hη),
          hyu_lim.eventually (Metric.ball_mem_nhds s one_pos),
          (hexp_cont.tendsto.comp hyu_lim).eventually
            (Metric.ball_mem_nhds (exp (-s)) (half_pos hη))]
          with u hu hhu hlam_big hball hyu_close hexp_close
        set δ : ℝ := 2 * s / (u / h u)
        have hlam_pos : 0 < u / h u := div_pos hu hhu
        have h1δ_pos : 0 < 1 - δ := by
          dsimp only [δ]; rw [sub_pos, div_lt_one hlam_pos]; linarith
        have hsq_pos : 0 < √(1 - δ) := Real.sqrt_pos.mpr h1δ_pos
        have harg_eq : u / √(1 - δ) = u + yu u * h u := by
          have hrat : 1 / √(1 - δ) - 1 = δ / (√(1 - δ) * (1 + √(1 - δ))) := by
            have hne1 : √(1 - δ) ≠ 0 := hsq_pos.ne'
            have hne2 : 1 + √(1 - δ) ≠ 0 := by linarith
            field_simp [hne1, hne2]; nlinarith [Real.sq_sqrt h1δ_pos.le]
          have h1 : u / √(1 - δ) - u = u * (δ / (√(1 - δ) * (1 + √(1 - δ)))) := by
            rw [← hrat]; ring
          have h2 : u * (δ / (√(1 - δ) * (1 + √(1 - δ)))) = yu u * h u := by
            dsimp only [yu, δ]; field_simp [hu.ne', hhu.ne', hsq_pos.ne',
              show 1 + √(1 - 2 * s / (u / h u)) ≠ 0 by positivity]
          linarith
        have hyu_mem : yu u ∈ Icc (-(s + 1)) (s + 1) := by
          rw [Real.dist_eq, abs_lt] at hyu_close
          exact ⟨by linarith, by linarith⟩
        have h1 := hball (yu u) hyu_mem
        rw [← harg_eq, Real.dist_eq, abs_sub_comm] at h1
        rw [Function.comp_apply, Real.dist_eq] at hexp_close
        rw [Real.dist_eq]
        calc |survivalFun μ (u / √(1 - δ)) / survivalFun μ u - exp (-s)|
            = |(survivalFun μ (u / √(1 - δ)) / survivalFun μ u - exp (-yu u)) +
                (exp (-yu u) - exp (-s))| := by ring_nf
          _ ≤ |survivalFun μ (u / √(1 - δ)) / survivalFun μ u - exp (-yu u)| +
                |exp (-yu u) - exp (-s)| := abs_add_le _ _
          _ < η / 2 + η / 2 := add_lt_add h1 hexp_close
          _ = η := add_halves η
      have hprod := (hpow_one.mul (tendsto_const_nhds (x := s ^ (b - 1)))).mul hS_lim
      rw [one_mul, mul_comm (s ^ (b - 1)) (exp (-s))] at hprod
      refine hprod.congr' ?_
      filter_upwards [hlam_top.eventually (eventually_gt_atTop (4 * s))] with u hu
      dsimp only [F]
      rw [indicator_of_mem (show s ∈ Ioo (0 : ℝ) (u / h u / 4) from ⟨hs, by linarith⟩)]
  rw [← Real.Gamma_eq_integral hb] at hupper_int_lim
  let upper : ℝ → ℝ := fun u ↦
    ((1 / beta a b) *
      ∫ z in Ioo (1 / 2 : ℝ) 1, z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z)) /
      denom u
  have hupper_lim : Tendsto upper atTop (𝓝 1) := by
    have hdiv := hupper_int_lim.div_const (Real.Gamma b)
    rw [div_self hGamma_b.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hh_pos,
      hlam_top.eventually (eventually_gt_atTop (4 : ℝ))] with u hu hhu _
    have hlam_pos : 0 < u / h u := div_pos hu hhu
    have hSu_pos : 0 < survivalFun μ u := survivalFun_pos_of_rightEndpoint_eq_top htop u
    set c : ℝ := 2 / (u / h u)
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hsub_int : ∫ z in Ioo (1 / 2 : ℝ) 1,
          z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z) =
        c * ∫ s in Ioo (0 : ℝ) (u / h u / 4),
          (1 - c * s) ^ (a - 1) * (c * s) ^ (b - 1) * survivalFun μ (u / √(1 - c * s)) := by
      have h1 : ∫ z in Ioo (1 / 2 : ℝ) 1,
            z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z) =
          ∫ t in Ioo (0 : ℝ) (1 / 2),
            (1 - t) ^ (a - 1) * t ^ (b - 1) * survivalFun μ (u / √(1 - t)) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun z ↦ z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z)) (1 : ℝ)
          (a := (0 : ℝ)) (b := 1 / 2)
        norm_num at hcomp
        simpa [sub_sub_cancel] using hcomp.symm
      rw [h1, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ u / h u / 4)]
      have h2 := intervalIntegral.integral_comp_mul_left
        (fun t ↦ (1 - t) ^ (a - 1) * t ^ (b - 1) * survivalFun μ (u / √(1 - t))) hc_pos.ne'
        (a := (0 : ℝ)) (b := u / h u / 4)
      have hc_mul : c * (u / h u / 4) = 1 / 2 := by
        dsimp only [c]; field_simp [hlam_pos.ne']; ring
      simp only [mul_zero, hc_mul, smul_eq_mul] at h2
      rw [h2, mul_inv_cancel_left₀ hc_pos.ne']
    have hF_int : ∫ s in Ioi (0 : ℝ), F u s =
        ∫ s in Ioo (0 : ℝ) (u / h u / 4),
          (1 - 2 * s / (u / h u)) ^ (a - 1) * s ^ (b - 1) *
            (survivalFun μ (u / √(1 - 2 * s / (u / h u))) / survivalFun μ u) := by
      dsimp only [F]
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
    rw [hF_int]
    dsimp only [upper, denom]
    rw [hsub_int]
    have hpull : ∫ s in Ioo (0 : ℝ) (u / h u / 4),
          (1 - c * s) ^ (a - 1) * (c * s) ^ (b - 1) * survivalFun μ (u / √(1 - c * s)) =
        (c ^ (b - 1) * survivalFun μ u) *
          ∫ s in Ioo (0 : ℝ) (u / h u / 4),
            (1 - 2 * s / (u / h u)) ^ (a - 1) * s ^ (b - 1) *
              (survivalFun μ (u / √(1 - 2 * s / (u / h u))) / survivalFun μ u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hcs : c * s = 2 * s / (u / h u) := by dsimp only [c]; ring
      rw [mul_rpow hc_pos.le hs.1.le, hcs]
      field_simp [hSu_pos.ne']
    rw [hpull]
    have hc_pow : c * c ^ (b - 1) = 2 ^ b * (u / h u) ^ (-b) := by
      have h1 : c * c ^ (b - 1) = c ^ b := by
        calc c * c ^ (b - 1) = c ^ (1 : ℝ) * c ^ (b - 1) := by rw [rpow_one]
          _ = c ^ (1 + (b - 1)) := (rpow_add hc_pos 1 (b - 1)).symm
          _ = c ^ b := by ring_nf
      rw [h1]; dsimp only [c]
      rw [div_rpow zero_le_two hlam_pos.le, rpow_neg hlam_pos.le, div_eq_mul_inv]
    have hbeta_eq : beta a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := rfl
    have h2b_ne : (2 : ℝ) ^ b ≠ 0 := (rpow_pos_of_pos two_pos b).ne'
    have hlam_b_ne : (u / h u) ^ (-b) ≠ 0 := (rpow_pos_of_pos hlam_pos (-b)).ne'
    set I_val := ∫ s in Ioo (0 : ℝ) (u / h u / 4),
      (1 - 2 * s / (u / h u)) ^ (a - 1) * s ^ (b - 1) *
        (survivalFun μ (u / √(1 - 2 * s / (u / h u))) / survivalFun μ u)
    rw [show c * (c ^ (b - 1) * survivalFun μ u * I_val) =
        (c * c ^ (b - 1)) * survivalFun μ u * I_val by ring, hc_pow, hbeta_eq]
    field_simp [hGamma_a.ne', hGamma_b.ne', hGamma_ab.ne', h2b_ne, hlam_b_ne, hSu_pos.ne']
  have hsum := hlower_zero.add hupper_lim
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u _
  dsimp only [lower, upper, denom]
  rw [← add_div, ← mul_add, survivalFun_mul_sqrt_beta_eq_integral ha hb u]
  congr 2
  have hint_full : IntegrableOn
      (fun z : ℝ ↦ z ^ (a - 1) * (1 - z) ^ (b - 1) * survivalFun μ (u / √z)) (Ioo 0 1) := by
    refine hker_int.mono' (by fun_prop : Measurable fun z : ℝ ↦ z ^ (a - 1) * (1 - z) ^ (b - 1) *
        survivalFun μ (u / √z)).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun z hz ↦ ?_
    have hkn : 0 ≤ z ^ (a - 1) * (1 - z) ^ (b - 1) :=
      mul_nonneg (rpow_nonneg hz.1.le _) (rpow_nonneg (sub_nonneg.mpr hz.2.le) _)
    rw [Real.norm_of_nonneg (mul_nonneg hkn (survivalFun_nonneg μ _))]
    exact mul_le_of_le_one_right hkn (survivalFun_le_one μ _)
  have hsplit_ae : (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 : Set ℝ) =ᵐ[volume] Ioo 0 1 := by
    have hdiff : Ioo (0 : ℝ) 1 \ (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) = {1 / 2} := by
      ext z; simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; push Not at h3
        rcases lt_or_ge (1 / 2 : ℝ) z with hlt | hge
        · exact absurd (h3.2 hlt) (not_le_of_gt h2)
        · linarith [h3.1 h1]
      · rintro rfl; norm_num
    refine (ae_eq_set.mpr ⟨?_, ?_⟩).symm
    · rw [hdiff]; exact measure_singleton _
    · have hemp : (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1) \ Ioo 0 1 = ∅ := by
        ext z; simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩ <;> exact h3 ⟨by linarith, by linarith⟩
      rw [hemp, measure_empty]
  have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo (1 / 2) 1) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  rw [← setIntegral_union hdisj measurableSet_Ioo
    (hint_full.mono_set (Ioo_subset_Ioo_right (by norm_num)))
    (hint_full.mono_set (Ioo_subset_Ioo_left (by norm_num))),
    setIntegral_congr_set hsplit_ae]

private lemma rightEndpoint_and_hasDeHaan_mul_sqrt_beta {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rightEndpoint ((μ.prod (betaMeasure a b)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)) = ⊤ ∧
      HasDeHaanAuxiliaryTail ((μ.prod (betaMeasure a b)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)) h := by
  obtain ⟨hh_pos, _⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  have hGamma_a : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  have hGamma_ab : 0 < Real.Gamma (a + b) := Real.Gamma_pos_of_pos (add_pos ha hb)
  let pref : ℝ → ℝ := fun u ↦ 2 ^ b * (Real.Gamma (a + b) / Real.Gamma a) * (u / h u) ^ (-b)
  refine hasDeHaanAuxiliaryTail_of_tendsto_mul_survivalFun (a := pref) one_pos htop hh ?_ ?_
    (tendsto_survivalFun_mul_sqrt_beta htop hh ha hb)
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hh_pos] with u hu hhu
    dsimp only [pref]; positivity
  · intro y
    have hshift := tendsto_add_mul_scale_atTop htop hh y
    have hu_rat : Tendsto (fun u ↦ (u + y * h u) / u) atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_scale_div_id_zero htop hh).const_mul y)
      rw [mul_zero, add_zero] at h1
      exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by field_simp [hu.ne'])
    have hscale_inv : Tendsto (fun u ↦ h u / h (u + y * h u)) atTop (𝓝 1) := by
      have h1 := (tendsto_scale_shift_div_one htop hh y).inv₀ one_ne_zero; rw [inv_one] at h1
      exact h1.congr fun u ↦ inv_div (h (u + y * h u)) (h u)
    have hlam_rat : Tendsto
        (fun u ↦ ((u + y * h u) / h (u + y * h u)) / (u / h u)) atTop (𝓝 1) := by
      have h1 := hu_rat.mul hscale_inv; rw [one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hh_pos, hshift.eventually hh_pos]
        with u hu hhu hhuy
      field_simp [hu.ne', hhu.ne', hhuy.ne']
    have hrpow : Tendsto (fun u ↦ (((u + y * h u) / h (u + y * h u)) / (u / h u)) ^ (-b))
        atTop (𝓝 1) := by simpa using hlam_rat.rpow_const (p := -b) (Or.inl one_ne_zero)
    refine hrpow.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hshift.eventually (eventually_gt_atTop (0 : ℝ)),
      hh_pos, hshift.eventually hh_pos] with u hu huy hhu hhuy
    dsimp only [pref]
    rw [div_rpow (div_pos huy hhuy).le (div_pos hu hhu).le,
      mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ b * (Real.Gamma (a + b) / Real.Gamma a) ≠ 0)]

/-- The Beta-sqrt product law `R * √Z` inherits an infinite right endpoint when `R ~ μ` has
`rightEndpoint μ = ⊤` and `HasDeHaanAuxiliaryTail μ h`. -/
theorem rightEndpoint_mul_sqrt_beta {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rightEndpoint ((μ.prod (betaMeasure a b)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)) = ⊤ :=
  (rightEndpoint_and_hasDeHaan_mul_sqrt_beta htop hh ha hb).1

/-- The Beta-sqrt product law `R * √Z` inherits `HasDeHaanAuxiliaryTail` with the **exact same**
auxiliary scale function `h`. -/
theorem hasDeHaanAuxiliaryTail_mul_sqrt_beta {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDeHaanAuxiliaryTail ((μ.prod (betaMeasure a b)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)) h :=
  (rightEndpoint_and_hasDeHaan_mul_sqrt_beta htop hh ha hb).2

/-! ### 3. Symmetric-Sign (Rademacher) Beta-Product Corollary -/

/-- Multiplying a nonnegative random variable (`ν (Iio 0) = 0`) by an independent Rademacher sign
halves its survival function at every positive threshold `u > 0`. -/
theorem survivalFun_rademacher_mul_of_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Iio 0) = 0) {u : ℝ} (hu : 0 < u) :
    survivalFun ((rademacherMeasure.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) u =
      (1 / 2) * survivalFun ν u := by
  let σ := (rademacherMeasure.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)
  let _ : IsProbabilityMeasure σ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hmeas_pre : MeasurableSet ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Ioi u) :=
    measurableSet_Ioi.preimage (by fun_prop)
  rw [survivalFun_eq_measureReal_Ioi, survivalFun_eq_measureReal_Ioi, measureReal_def,
    measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ioi,
    Measure.prod_apply hmeas_pre, rademacherMeasure_eq, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_measure_prodMk_left hmeas_pre),
    lintegral_dirac' _ (measurable_measure_prodMk_left hmeas_pre)]
  have hneg : ν (Prod.mk (-1 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Ioi u)) = 0 := by
    refine measure_mono_null (fun r hr ↦ ?_) hν0
    simp only [mem_preimage, mem_Ioi, neg_one_mul] at hr
    exact show r < 0 by linarith
  have hpos : Prod.mk (1 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 * p.2) ⁻¹' Ioi u) = Ioi u := by
    ext r; simp
  rw [hneg, smul_zero, zero_add, hpos, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul]
  norm_num

/-- **Symmetric-sign Beta-product tail asymptotic**: for `R ~ μ` (`μ (Iic 0) = 0`,
`rightEndpoint μ = ⊤`, `HasDeHaanAuxiliaryTail μ h`), `Z ~ betaMeasure a b` (`a, b > 0`), and
independent Rademacher sign `S ~ rademacherMeasure`, the law `σ` of `S * (R * √Z)` satisfies
`survivalFun σ u` is asymptotically equivalent to
`2 ^ (b - 1) * (Gamma (a + b) / Gamma a) * (u / h u) ^ (-b) * survivalFun μ u` as `u → +∞`. -/
theorem tendsto_survivalFun_rademacher_mul_sqrt_beta {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hμ0 : μ (Iic 0) = 0) (htop : rightEndpoint μ = ⊤)
    (hh : HasDeHaanAuxiliaryTail μ h) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun u ↦ survivalFun
        ((rademacherMeasure.prod ((μ.prod (betaMeasure a b)).map
          (fun p : ℝ × ℝ ↦ p.1 * √p.2))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) u /
        (2 ^ (b - 1) * (Real.Gamma (a + b) / Real.Gamma a) * (u / h u) ^ (-b) * survivalFun μ u))
      atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  let ρ := (μ.prod (betaMeasure a b)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)
  let _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hρ0 : ρ (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (measure_Iic_zero_mul_sqrt_beta ha hb hμ0)
  refine (tendsto_survivalFun_mul_sqrt_beta htop hh ha hb).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [survivalFun_rademacher_mul_of_pos hρ0 hu,
    show (2 : ℝ) ^ (b - 1) = (1 / 2) * 2 ^ b by rw [rpow_sub two_pos, rpow_one]; ring]
  ring

private lemma rightEndpoint_and_hasDeHaan_rademacher_mul_sqrt_beta
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hμ0 : μ (Iic 0) = 0) (htop : rightEndpoint μ = ⊤)
    (hh : HasDeHaanAuxiliaryTail μ h) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let σ := (rademacherMeasure.prod ((μ.prod (betaMeasure a b)).map
      (fun p : ℝ × ℝ ↦ p.1 * √p.2))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)
    rightEndpoint σ = ⊤ ∧ HasDeHaanAuxiliaryTail σ h := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  let ρ := (μ.prod (betaMeasure a b)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)
  let _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hρ0 : ρ (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (measure_Iic_zero_mul_sqrt_beta ha hb hμ0)
  have hdiv : Tendsto (fun u ↦
      survivalFun ((rademacherMeasure.prod ρ).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) u /
        survivalFun ρ u) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [survivalFun_rademacher_mul_of_pos hρ0 hu,
      mul_div_cancel_right₀ _ (survivalFun_pos_of_rightEndpoint_eq_top
        (rightEndpoint_mul_sqrt_beta htop hh ha hb) u).ne']
  exact hasDeHaanAuxiliaryTail_of_tendsto_survivalFun_div one_half_pos
    (rightEndpoint_mul_sqrt_beta htop hh ha hb)
    (hasDeHaanAuxiliaryTail_mul_sqrt_beta htop hh ha hb) hdiv

/-- The symmetric-sign Beta-sqrt product law `S * (R * √Z)` has infinite right endpoint. -/
theorem rightEndpoint_rademacher_mul_sqrt_beta {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hμ0 : μ (Iic 0) = 0) (htop : rightEndpoint μ = ⊤)
    (hh : HasDeHaanAuxiliaryTail μ h) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rightEndpoint ((rademacherMeasure.prod ((μ.prod (betaMeasure a b)).map
      (fun p : ℝ × ℝ ↦ p.1 * √p.2))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) = ⊤ :=
  (rightEndpoint_and_hasDeHaan_rademacher_mul_sqrt_beta hμ0 htop hh ha hb).1

/-- The symmetric-sign Beta-sqrt product law `S * (R * √Z)` inherits `HasDeHaanAuxiliaryTail` with
the exact same auxiliary scale function `h`. -/
theorem hasDeHaanAuxiliaryTail_rademacher_mul_sqrt_beta {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hμ0 : μ (Iic 0) = 0) (htop : rightEndpoint μ = ⊤)
    (hh : HasDeHaanAuxiliaryTail μ h) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDeHaanAuxiliaryTail ((rademacherMeasure.prod ((μ.prod (betaMeasure a b)).map
      (fun p : ℝ × ℝ ↦ p.1 * √p.2))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) h :=
  (rightEndpoint_and_hasDeHaan_rademacher_mul_sqrt_beta hμ0 htop hh ha hb).2

/-! ### 4. Active Non-Vacuity Witness -/

/-- Active non-vacuity witness on `expMeasure 1` with constant auxiliary scale `fun _ ↦ 1` and
`betaMeasure 1 1`, demonstrating simultaneously the infinite-endpoint Gumbel scaling hypotheses,
Hashorva's auxiliary measure, and Berman's Beta-product and Rademacher-sign asymptotics. -/
theorem exists_tendsto_survivalFun_mul_sqrt_beta :
    ∃ μ : Measure ℝ, ∃ h : ℝ → ℝ,
      IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧ rightEndpoint μ = ⊤ ∧
        HasDeHaanAuxiliaryTail μ h ∧
        HasDeHaanAuxiliaryTail
          ((μ.prod (betaMeasure 1 1)).map (fun p : ℝ × ℝ ↦ p.1 * √p.2)) h ∧
        HasDeHaanAuxiliaryTail
          ((rademacherMeasure.prod ((μ.prod (betaMeasure 1 1)).map
            (fun p : ℝ × ℝ ↦ p.1 * √p.2))).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) h := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have htop : rightEndpoint (expMeasure 1) = ⊤ :=
    (rightEndpoint_eq_top_iff _).mpr (cdf_expMeasure_lt_one one_pos)
  have hh : HasDeHaanAuxiliaryTail (expMeasure 1) (fun _ ↦ 1) := by
    simpa only [inv_one] using hasDeHaanAuxiliaryTail_expMeasure one_pos
  have hIic : expMeasure 1 (Iic 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((ae_pos_expMeasure 1).mono fun _ hx hle ↦ hx.not_ge hle)
  exact ⟨expMeasure 1, fun _ ↦ 1, inferInstance, hIic, htop, hh,
    hasDeHaanAuxiliaryTail_mul_sqrt_beta htop hh one_pos one_pos,
    hasDeHaanAuxiliaryTail_rademacher_mul_sqrt_beta hIic htop hh one_pos one_pos⟩

end ProbabilityTheory
