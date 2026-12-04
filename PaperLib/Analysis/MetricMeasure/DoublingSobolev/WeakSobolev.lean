module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Truncations, Dyadic Telescoping, and Weak-Type `(1, ν / (ν - 1))` Sobolev Estimates

This module develops smooth dyadic truncations, smooth height cutoffs, smooth positive-part power
substitutions, dyadic telescoping oscillation bounds, and the weak-type `(1, ν / (ν - 1))` Sobolev
estimate on a ball `Metric.ball z R` of a metric measure space `(X, d, μ)` satisfying local volume
doubling, a relative volume lower bound of homogeneous dimension `ν > 2`, and a local weak
`(1, 1)`-Poincaré inequality.

## Main declarations

* `MeasureTheory.exists_smooth_truncation`: smooth dyadic truncation `T : ℝ → ℝ` on `[a, b]` with
  `0 ≤ deriv T t ≤ 4` and `deriv T` supported in `(a, b)`.
* `MeasureTheory.smoothCutoff`, `MeasureTheory.smoothCutoff_contDiff`,
  `MeasureTheory.deriv_smoothCutoff_bounds`, `MeasureTheory.smoothCutoff_le_self`,
  `MeasureTheory.smoothCutoff_le_two_mul`: smooth `C^1` monotone height cutoff `ψ_M` with
  `0 ≤ deriv (smoothCutoff M) t ≤ 1`.
* `MeasureTheory.hasDerivAt_posPart_rpow`, `MeasureTheory.contDiff_posPart_rpow`: `C^1` regularity
  and derivative formula for `t ↦ (max t 0) ^ s` (`2 < s`).
* `MeasureTheory.abs_setAverage_sub_const_le`, `MeasureTheory.integrableOn_of_le_const`,
  `MeasureTheory.integrable_of_integrableOn_ball_supp`: reusable set-average and integrability
  helpers on balls.
* `MeasureTheory.abs_sub_average_le_riesz_sum`: dyadic telescoping oscillation bound by an
  extended-real dyadic Riesz sum under local doubling and `(1, 1)`-Poincaré.
* `MeasureTheory.measure_real_oscillation_gt_le`: large-threshold oscillation measure bound via
  Hedberg scale-splitting and Vitali `5r`-covering.
* `MeasureTheory.weakSobolevOneConst`, `MeasureTheory.weakSobolevOneConst_def`,
  `MeasureTheory.weakSobolevOneConst_pos`, `MeasureTheory.weak_sobolev_one_of_doubling_poincare`:
  weak-type `(1, ν / (ν - 1))` estimate on `Metric.ball z R`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology ContDiff

namespace MeasureTheory

/-! ### 1. Smooth Dyadic Truncations and Smooth Power Substitutions (`prop:ds-smooth-truncation`) -/

section SmoothTruncations

private noncomputable def smoothBumpUnit (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t))

private lemma smoothBumpUnit_contDiff : ContDiff ℝ ∞ smoothBumpUnit :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma smoothBumpUnit_nonneg (t : ℝ) : 0 ≤ smoothBumpUnit t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma smoothBumpUnit_le_one (t : ℝ) : smoothBumpUnit t ≤ 1 := by
  unfold smoothBumpUnit
  nlinarith [Real.smoothTransition.nonneg (4 * t), Real.smoothTransition.le_one (4 * t),
    Real.smoothTransition.nonneg (4 * (1 - t)), Real.smoothTransition.le_one (4 * (1 - t))]

private lemma smoothBumpUnit_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : smoothBumpUnit t = 0 := by
  simp [smoothBumpUnit, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t ≤ 0)]

private lemma smoothBumpUnit_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : smoothBumpUnit t = 0 := by
  simp [smoothBumpUnit, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * (1 - t) ≤ 0)]

private lemma half_le_integral_smoothBumpUnit :
    (1 : ℝ) / 2 ≤ ∫ s in (0 : ℝ)..1, smoothBumpUnit s := by
  have hc : Continuous smoothBumpUnit := smoothBumpUnit_contDiff.continuous
  have h01 : ∫ s in (0 : ℝ)..1, smoothBumpUnit s = (∫ s in (0 : ℝ)..(1 / 4), smoothBumpUnit s) +
      (∫ s in ((1 : ℝ) / 4)..(3 / 4), smoothBumpUnit s) +
      (∫ s in ((3 : ℝ) / 4)..1, smoothBumpUnit s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..(1 / 4), smoothBumpUnit s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ smoothBumpUnit_nonneg s
  have h3 : 0 ≤ ∫ s in ((3 : ℝ) / 4)..1, smoothBumpUnit s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦ smoothBumpUnit_nonneg s
  have h2 : ∫ s in ((1 : ℝ) / 4)..(3 / 4), smoothBumpUnit s = 1 / 2 := by
    have heq : Set.EqOn smoothBumpUnit (fun _ ↦ (1 : ℝ)) (Set.uIcc (1 / 4) (3 / 4)) := fun s hs ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) / 4 ≤ 3 / 4)] at hs
      simp [smoothBumpUnit, Real.smoothTransition.one_of_one_le (by linarith [hs.1] : 1 ≤ 4 * s),
        Real.smoothTransition.one_of_one_le (by linarith [hs.2] : 1 ≤ 4 * (1 - s))]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]; norm_num
  linarith

/-- For any real numbers `a < b`, there exists an infinitely smooth monotone truncation
`T : ℝ → ℝ` vanishing on `(-∞, a]`, equal to `b - a` on `[b, ∞)`, taking values in `[0, b - a]`,
and satisfying `0 ≤ deriv T t ≤ 4` everywhere with `deriv T t = 0` outside `(a, b)`. -/
theorem exists_smooth_truncation {a b : ℝ} (hab : a < b) :
    ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧ (∀ t ≤ a, T t = 0) ∧ (∀ t ≥ b, T t = b - a) ∧
      (∀ t, 0 ≤ T t ∧ T t ≤ b - a) ∧ (∀ t, 0 ≤ deriv T t ∧ deriv T t ≤ 4) ∧
      (∀ t ∉ Set.Ioo a b, deriv T t = 0) := by
  have hc : Continuous smoothBumpUnit := smoothBumpUnit_contDiff.continuous
  let I : ℝ := ∫ s in (0 : ℝ)..1, smoothBumpUnit s
  have hI_ge : (1 : ℝ) / 2 ≤ I := half_le_integral_smoothBumpUnit
  have hI_pos : 0 < I := by linarith
  let F : ℝ → ℝ := fun u ↦ (∫ s in (0 : ℝ)..u, smoothBumpUnit s) / I
  have hF_deriv : ∀ u, HasDerivAt F (smoothBumpUnit u / I) u := fun u ↦
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
      (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt).div_const I
  have hF_cd : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun u ↦ (hF_deriv u).differentiableAt,
      (funext fun u ↦ (hF_deriv u).deriv) ▸ smoothBumpUnit_contDiff.div_const I⟩
  have hF_le0 : ∀ u ≤ 0, F u = 0 := fun u hu ↦ by
    have heq : Set.EqOn smoothBumpUnit (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 u) := fun s hs ↦
      smoothBumpUnit_eq_zero_of_nonpos ((Set.uIcc_of_ge hu ▸ hs).2)
    simp [F, intervalIntegral.integral_congr heq]
  have hF_ge1 : ∀ u ≥ 1, F u = 1 := fun u hu ↦ by
    have heq : Set.EqOn smoothBumpUnit (fun _ ↦ (0 : ℝ)) (Set.uIcc 1 u) := fun s hs ↦
      smoothBumpUnit_eq_zero_of_one_le ((Set.uIcc_of_le hu ▸ hs).1)
    have hsp : ∫ s in (0 : ℝ)..u, smoothBumpUnit s =
        (∫ s in (0 : ℝ)..1, smoothBumpUnit s) + ∫ s in (1 : ℝ)..u, smoothBumpUnit s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
    have htl : ∫ s in (1 : ℝ)..u, smoothBumpUnit s = 0 := by
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
    simp only [F, hsp, htl, add_zero]; exact div_self hI_pos.ne'
  have hF_mono : Monotone F := fun u v huv ↦ by
    have hsub : ∫ s in u..v, smoothBumpUnit s =
        (∫ s in (0 : ℝ)..v, smoothBumpUnit s) - ∫ s in (0 : ℝ)..u, smoothBumpUnit s :=
      eq_sub_iff_add_eq'.mpr (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u v))
    have hnn : 0 ≤ ∫ s in u..v, smoothBumpUnit s :=
      intervalIntegral.integral_nonneg huv fun s _ ↦ smoothBumpUnit_nonneg s
    exact div_le_div_of_nonneg_right (by linarith) hI_pos.le
  have hba : 0 < b - a := sub_pos.mpr hab
  let T : ℝ → ℝ := fun t ↦ (b - a) * F ((t - a) / (b - a))
  have hT_deriv : ∀ t, HasDerivAt T (smoothBumpUnit ((t - a) / (b - a)) / I) t := fun t ↦ by
    have hmul := ((hF_deriv ((t - a) / (b - a))).comp t
      (((hasDerivAt_id t).sub_const a).div_const (b - a))).const_mul (b - a)
    rwa [show (b - a) * (smoothBumpUnit ((t - a) / (b - a)) / I * (1 / (b - a))) =
      smoothBumpUnit ((t - a) / (b - a)) / I by field_simp [hba.ne']] at hmul
  refine ⟨T, contDiff_const.mul (hF_cd.comp ((contDiff_id.sub contDiff_const).div_const _)),
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · simp [T, hF_le0 ((t - a) / (b - a)) (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)]
  · simp [T, hF_ge1 ((t - a) / (b - a)) ((one_le_div hba).mpr (by linarith))]
  · have h0 : 0 ≤ F ((t - a) / (b - a)) := by
      rcases le_total ((t - a) / (b - a)) 0 with h | h
      · simp [hF_le0 _ h]
      · exact hF_le0 0 le_rfl ▸ hF_mono h
    have h1 : F ((t - a) / (b - a)) ≤ 1 := by
      rcases le_total ((t - a) / (b - a)) 1 with h | h
      · exact hF_ge1 1 le_rfl ▸ hF_mono h
      · simp [hF_ge1 _ h]
    exact ⟨mul_nonneg hba.le h0, by nlinarith⟩
  · rw [(hT_deriv t).deriv]; refine ⟨div_nonneg (smoothBumpUnit_nonneg _) hI_pos.le, ?_⟩
    have : smoothBumpUnit ((t - a) / (b - a)) / I ≤ 2 :=
      (div_le_iff₀ hI_pos).mpr (by linarith [smoothBumpUnit_le_one ((t - a) / (b - a))])
    linarith
  · rw [(hT_deriv t).deriv]
    rcases not_and_or.mp (Set.mem_Ioo.not.mp ht) with hta | hbt
    · rw [smoothBumpUnit_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le),
        zero_div]
    · rw [smoothBumpUnit_eq_zero_of_one_le ((one_le_div hba).mpr (by linarith)), zero_div]

/-- Smooth `C^1` monotone height cutoff `ψ_M(t) := ∫ s in 0..t, (1 - σ((s - M) / M))`
satisfying `ψ_M(0) = 0`, `0 ≤ ψ_M' ≤ 1`, `ψ_M(t) = t` on `[0, M]`, and `0 ≤ ψ_M(t) ≤ min t (2 * M)`
for `0 ≤ t`. -/
noncomputable def smoothCutoff (M t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (1 - Real.smoothTransition ((s - M) / M))

/-- Definitional unfolding of `MeasureTheory.smoothCutoff`. -/
theorem smoothCutoff_def (M t : ℝ) :
    smoothCutoff M t = ∫ s in (0 : ℝ)..t, (1 - Real.smoothTransition ((s - M) / M)) := rfl

private lemma smoothCutoff_cont_integrand (M : ℝ) :
    Continuous (fun s : ℝ ↦ 1 - Real.smoothTransition ((s - M) / M)) :=
  continuous_const.sub (Real.smoothTransition.continuous.comp
    ((continuous_id.sub continuous_const).div_const M))

/-- Derivative of `MeasureTheory.smoothCutoff M` at any `t : ℝ`. -/
theorem smoothCutoff_hasDerivAt (M t : ℝ) :
    HasDerivAt (smoothCutoff M) (1 - Real.smoothTransition ((t - M) / M)) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((smoothCutoff_cont_integrand M).intervalIntegrable 0 t)
    ((smoothCutoff_cont_integrand M).stronglyMeasurableAtFilter volume (𝓝 t))
    (smoothCutoff_cont_integrand M).continuousAt

/-- `MeasureTheory.smoothCutoff M` is continuously differentiable (`C^1`) on `ℝ`. -/
theorem smoothCutoff_contDiff (M : ℝ) : ContDiff ℝ 1 (smoothCutoff M) :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (smoothCutoff_hasDerivAt M t).differentiableAt,
    (funext fun s ↦ (smoothCutoff_hasDerivAt M s).deriv) ▸ smoothCutoff_cont_integrand M⟩

/-- `MeasureTheory.smoothCutoff M` vanishes at `0`. -/
@[simp]
theorem smoothCutoff_zero (M : ℝ) : smoothCutoff M 0 = 0 := by simp [smoothCutoff]

/-- The derivative of `MeasureTheory.smoothCutoff M` lies in `[0, 1]` everywhere. -/
theorem deriv_smoothCutoff_bounds (M t : ℝ) :
    0 ≤ deriv (smoothCutoff M) t ∧ deriv (smoothCutoff M) t ≤ 1 := by
  rw [(smoothCutoff_hasDerivAt M t).deriv]
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    by linarith [Real.smoothTransition.nonneg ((t - M) / M)]⟩

/-- `MeasureTheory.smoothCutoff M t` is nonnegative for `0 ≤ t`. -/
theorem smoothCutoff_nonneg {M t : ℝ} (ht : 0 ≤ t) : 0 ≤ smoothCutoff M t :=
  intervalIntegral.integral_nonneg ht fun _ _ ↦ sub_nonneg.mpr (Real.smoothTransition.le_one _)

/-- `MeasureTheory.smoothCutoff M t ≤ t` for `0 ≤ t`. -/
theorem smoothCutoff_le_self {M t : ℝ} (ht : 0 ≤ t) : smoothCutoff M t ≤ t := by
  have h : ∫ s in (0 : ℝ)..t, (1 - Real.smoothTransition ((s - M) / M)) ≤
      ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
    intervalIntegral.integral_mono_on ht ((smoothCutoff_cont_integrand M).intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable 0 t) fun s _ ↦
        by linarith [Real.smoothTransition.nonneg ((s - M) / M)]
  simpa [smoothCutoff] using h

/-- For `0 < M` and `0 ≤ t ≤ M`, `MeasureTheory.smoothCutoff M t = t`. -/
theorem smoothCutoff_eq_self {M t : ℝ} (hM : 0 < M) (ht0 : 0 ≤ t) (htM : t ≤ M) :
    smoothCutoff M t = t := by
  have heq : Set.EqOn (fun s : ℝ ↦ 1 - Real.smoothTransition ((s - M) / M))
      (fun _ ↦ (1 : ℝ)) (Set.uIcc 0 t) := fun s hs ↦ by
    rw [Set.uIcc_of_le ht0] at hs; dsimp only
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hM.le), sub_zero]
  simp [smoothCutoff, intervalIntegral.integral_congr heq]

/-- For `0 < M` and `0 ≤ t`, `MeasureTheory.smoothCutoff M t ≤ 2 * M`. -/
theorem smoothCutoff_le_two_mul {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t) :
    smoothCutoff M t ≤ 2 * M := by
  rcases le_or_gt t (2 * M) with hle | hgt
  · exact (smoothCutoff_le_self ht).trans hle
  · have hsp : smoothCutoff M t = smoothCutoff M (2 * M) +
        ∫ s in (2 * M)..t, (1 - Real.smoothTransition ((s - M) / M)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((smoothCutoff_cont_integrand M).intervalIntegrable _ _)
        ((smoothCutoff_cont_integrand M).intervalIntegrable _ _)).symm
    have heq : Set.EqOn (fun s : ℝ ↦ 1 - Real.smoothTransition ((s - M) / M))
        (fun _ ↦ (0 : ℝ)) (Set.uIcc (2 * M) t) := fun s hs ↦ by
      rw [Set.uIcc_of_le hgt.le] at hs; dsimp only
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hM).mpr (by linarith [hs.1])), sub_self]
    rw [hsp, intervalIntegral.integral_congr heq, intervalIntegral.integral_zero, add_zero]
    exact smoothCutoff_le_self (by linarith)

/-- Monotonicity of `MeasureTheory.smoothCutoff M t` in the cutoff height `M > 0` for `0 ≤ t`. -/
theorem smoothCutoff_mono_param {M₁ M₂ t : ℝ} (hM₁ : 0 < M₁) (hM : M₁ ≤ M₂) (ht : 0 ≤ t) :
    smoothCutoff M₁ t ≤ smoothCutoff M₂ t :=
  intervalIntegral.integral_mono_on ht ((smoothCutoff_cont_integrand M₁).intervalIntegrable 0 t)
    ((smoothCutoff_cont_integrand M₂).intervalIntegrable 0 t) fun s hs ↦
      sub_le_sub_left (Real.smoothTransition.monotone
        ((div_le_div_iff₀ (lt_of_lt_of_le hM₁ hM) hM₁).mpr (by nlinarith [hs.1]))) 1

/-- For `2 < s`, `t ↦ (max t 0) ^ s` has derivative `s * (max t 0) ^ (s - 1)` everywhere on `ℝ`. -/
theorem hasDerivAt_posPart_rpow {s : ℝ} (hs : 2 < s) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ s) (s * (max t 0) ^ (s - 1)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun u : ℝ ↦ (max u 0) ^ s) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      rw [max_eq_right hu.le, Real.zero_rpow (by linarith)]
    rw [max_eq_right ht.le, Real.zero_rpow (by linarith), mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : ContinuousAt (fun u : ℝ ↦ |u| ^ (s - 1)) 0 :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).continuousAt
    have hnorm : Tendsto (fun u : ℝ ↦ |u| ^ (s - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : s - 1 ≠ 0)] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with u _
    simp only [smul_eq_mul, zero_add, max_self, Real.zero_rpow (by linarith : s ≠ 0), sub_zero,
      Real.norm_eq_abs, abs_mul, abs_inv]
    rcases le_or_gt u 0 with hle | hgt
    · rw [max_eq_right hle, Real.zero_rpow (by linarith), abs_zero, mul_zero]
      exact Real.rpow_nonneg (abs_nonneg u) _
    · rw [max_eq_left hgt.le, abs_of_pos hgt, abs_of_nonneg (Real.rpow_nonneg hgt.le s),
        ← Real.rpow_neg_one u, ← Real.rpow_add hgt, neg_add_eq_sub]
  · have hev : (fun u : ℝ ↦ (max u 0) ^ s) =ᶠ[𝓝 t] fun u ↦ u ^ s := by
      filter_upwards [Ioi_mem_nhds ht] with u hu; rw [max_eq_left hu.le]
    rw [max_eq_left ht.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).congr_of_eventuallyEq hev

/-- For `2 < s`, `t ↦ (max t 0) ^ s` is continuously differentiable (`C^1`) on `ℝ`. -/
theorem contDiff_posPart_rpow {s : ℝ} (hs : 2 < s) :
    ContDiff ℝ 1 (fun u : ℝ ↦ (max u 0) ^ s) :=
  contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_posPart_rpow hs t).differentiableAt,
    (funext fun t ↦ (hasDerivAt_posPart_rpow hs t).deriv) ▸
      continuous_const.mul ((continuous_id.max continuous_const).rpow_const
        fun _ ↦ Or.inr (by linarith))⟩

end SmoothTruncations


/-! ### 2. Dyadic Telescoping from Local Doubling and Poincaré (`prop:ds-dyadic-telescoping`) -/

section MeasureHelpers

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ j ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq1.ne, show (q ^ n - 1) / (q - 1) = (1 - q ^ n) / (1 - q) by
    rw [← neg_div_neg_eq]; ring_nf]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 n]) (sub_pos.mpr hq1).le

variable {X : Type*} [MeasurableSpace X]

private lemma measure_ball_ne_zero_and_ne_top {μ : Measure X} {s : Set X} (hs : 0 < μ.real s) :
    μ s ≠ 0 ∧ μ s ≠ ⊤ :=
  ⟨fun h0 ↦ by simp [Measure.real, h0] at hs, fun htop ↦ by simp [Measure.real, htop] at hs⟩

private lemma measure_real_ball_le_of_subset {μ : Measure X} {s t : Set X}
    (hst : s ⊆ t) (ht : μ t ≠ ⊤) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono ht (measure_mono hst)

private lemma setAverage_nonneg_of_nonneg {μ : Measure X} {s : Set X} {h : X → ℝ}
    (hs : MeasurableSet s) (hh : ∀ y, 0 ≤ h y) : 0 ≤ ⨍ y in s, h y ∂μ := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (setIntegral_nonneg hs fun y _ ↦ hh y)

/-- Bound on `|⨍ y in s, u y ∂μ - c|` by `⨍ y in s, |u y - c| ∂μ` for a set `s` with
`0 < μ.real s` and `IntegrableOn u s μ`. -/
theorem abs_setAverage_sub_const_le {μ : Measure X} {s : Set X} (hs : 0 < μ.real s)
    {u : X → ℝ} (hu : IntegrableOn u s μ) (c : ℝ) :
    |⨍ y in s, u y ∂μ - c| ≤ ⨍ y in s, |u y - c| ∂μ := by
  have ⟨hs0, hstop⟩ := measure_ball_ne_zero_and_ne_top hs
  have hdiff : ⨍ y in s, u y ∂μ - c = ⨍ y in s, (u y - c) ∂μ := by
    calc ⨍ y in s, u y ∂μ - c = ⨍ y in s, u y ∂μ - ⨍ _ in s, c ∂μ := by
          rw [setAverage_const hs0 hstop]
      _ = ⨍ y in s, (u y - c) ∂μ := (setAverage_sub hu (integrableOn_const hstop)).symm
  rw [hdiff, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hs.le)]
  gcongr; exact abs_integral_le_integral_abs

/-- A nonnegative `AEStronglyMeasurable` function bounded above by a constant `C` on a finite
measure set `s` is `IntegrableOn s μ`. -/
theorem integrableOn_of_le_const {μ : Measure X} {s : Set X} (hs : μ s ≠ ⊤) {u : X → ℝ}
    (hu_meas : AEStronglyMeasurable u (μ.restrict s)) (hu_nn : ∀ y, 0 ≤ u y) {C : ℝ}
    (hu_le : ∀ y, u y ≤ C) : IntegrableOn u s μ :=
  Integrable.mono' (integrableOn_const hs (C := C)) hu_meas
    (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hu_nn y)]; exact hu_le y)


end MeasureHelpers

section MetricDefs

/-- Local doubling and relative volume lower bound package on balls around `z` at scale `R`
(strictly private helper used internally to keep helper signatures concise). -/
private def LocalVolHyp {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (z : X) (R ν C_D C_L : ℝ) : Prop :=
  0 < μ.real (Metric.ball z R) ∧ μ (Metric.ball z (6 * R)) ≠ ⊤ ∧
  (∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R → 0 < μ.real (Metric.ball x r)) ∧
  (∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R →
    μ.real (Metric.ball x (2 * r)) ≤ C_D * μ.real (Metric.ball x r)) ∧
  (∀ x ∈ Metric.ball z (2 * R), ∀ r, 0 < r → r ≤ 2 * R →
    C_L * (r / R) ^ ν * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x r))

end MetricDefs

section DyadicTelescoping

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma setAverage_sub_le_doubling {μ : Measure X} {z x : X} {R C_D r : ℝ}
    (hx : x ∈ Metric.ball z (4 * R)) (hr_pos : 0 < r) (hr_le : r ≤ 2 * R)
    (hμ_pos : ∀ y ∈ Metric.ball z (4 * R), ∀ ρ, 0 < ρ → ρ ≤ 2 * R → 0 < μ.real (Metric.ball y ρ))
    (h_doub : ∀ y ∈ Metric.ball z (4 * R), ∀ ρ, 0 < ρ → ρ ≤ 2 * R →
      μ.real (Metric.ball y (2 * ρ)) ≤ C_D * μ.real (Metric.ball y ρ))
    {u : X → ℝ} (hu_int : IntegrableOn u (Metric.ball x r) μ) :
    |⨍ y in Metric.ball x (r / 2), u y ∂μ - ⨍ y in Metric.ball x r, u y ∂μ| ≤
      C_D * ⨍ y in Metric.ball x r, |u y - ⨍ w in Metric.ball x r, u w ∂μ| ∂μ := by
  have hr2_pos : 0 < r / 2 := half_pos hr_pos
  have hr2_le : r / 2 ≤ 2 * R := by linarith
  have hsub : Metric.ball x (r / 2) ⊆ Metric.ball x r := Metric.ball_subset_ball (by linarith)
  have hμr_pos := hμ_pos x hx r hr_pos hr_le
  have hμr2_pos := hμ_pos x hx (r / 2) hr2_pos hr2_le
  have ⟨_, hμr_top⟩ := measure_ball_ne_zero_and_ne_top hμr_pos
  set c : ℝ := ⨍ w in Metric.ball x r, u w ∂μ
  refine (abs_setAverage_sub_const_le hμr2_pos (hu_int.mono_set hsub) c).trans ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hint_le := setIntegral_mono_set (hu_int.sub (integrableOn_const (C := c) hμr_top)).abs
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hsub.eventuallySubset
  have hdoub_step : μ.real (Metric.ball x r) ≤ C_D * μ.real (Metric.ball x (r / 2)) := by
    simpa [mul_div_cancel₀ r two_ne_zero] using h_doub x hx (r / 2) hr2_pos hr2_le
  have hinv_le : (μ.real (Metric.ball x (r / 2)))⁻¹ ≤ C_D * (μ.real (Metric.ball x r))⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hμr2_pos]
    calc (1 : ℝ) = (μ.real (Metric.ball x r))⁻¹ * μ.real (Metric.ball x r) :=
          (inv_mul_cancel₀ hμr_pos.ne').symm
      _ ≤ (μ.real (Metric.ball x r))⁻¹ * (C_D * μ.real (Metric.ball x (r / 2))) := by gcongr
      _ = C_D * (μ.real (Metric.ball x r))⁻¹ * μ.real (Metric.ball x (r / 2)) := by ring
  calc (μ.real (Metric.ball x (r / 2)))⁻¹ * ∫ y in Metric.ball x (r / 2), |u y - c| ∂μ
      ≤ (μ.real (Metric.ball x (r / 2)))⁻¹ * ∫ y in Metric.ball x r, |u y - c| ∂μ :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hμr2_pos.le)
    _ ≤ (C_D * (μ.real (Metric.ball x r))⁻¹) * ∫ y in Metric.ball x r, |u y - c| ∂μ :=
        mul_le_mul_of_nonneg_right hinv_le
          (setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _)
    _ = C_D * ((μ.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, |u y - c| ∂μ) := by ring

private lemma tendsto_setAverage_ball_of_continuousAt {μ : Measure X} {z x : X} {R r₀ : ℝ}
    (hx : x ∈ Metric.ball z (4 * R)) (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 2 * R)
    (hμ_pos : ∀ y ∈ Metric.ball z (4 * R), ∀ ρ, 0 < ρ → ρ ≤ 2 * R → 0 < μ.real (Metric.ball y ρ))
    {u : X → ℝ} (hu_cont : ContinuousAt u x) (hu_int : IntegrableOn u (Metric.ball x r₀) μ) :
    Tendsto (fun N : ℕ ↦ ⨍ y in Metric.ball x (r₀ / 2 ^ N), u y ∂μ) atTop (𝓝 (u x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hu_cont (ε / 2) (half_pos hε)
  have hlim : Tendsto (fun N : ℕ ↦ r₀ / (2 : ℝ) ^ N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul r₀
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ_pos
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hrN_pos : 0 < r₀ / 2 ^ N := div_pos hr₀_pos (by positivity)
  have hrN_le_r0 : r₀ / 2 ^ N ≤ r₀ := div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))
  have hrN_lt_δ : r₀ / 2 ^ N < δ := by
    have hdist := hN₀ N hN; rwa [Real.dist_eq, sub_zero, abs_of_pos hrN_pos] at hdist
  have hμN_pos := hμ_pos x hx _ hrN_pos (hrN_le_r0.trans hr₀_le)
  have ⟨hμN_ne0, hμN_top⟩ := measure_ball_ne_zero_and_ne_top hμN_pos
  have hu_intN := hu_int.mono_set (Metric.ball_subset_ball hrN_le_r0)
  rw [Real.dist_eq]
  have habs := abs_setAverage_sub_const_le hμN_pos hu_intN (u x)
  have hbound : ⨍ y in Metric.ball x (r₀ / 2 ^ N), |u y - u x| ∂μ ≤ ε / 2 := by
    rw [← setAverage_const hμN_ne0 hμN_top (ε / 2), setAverage_eq, setAverage_eq,
      smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (hu_intN.sub (integrableOn_const hμN_top)).abs
        (integrableOn_const hμN_top) measurableSet_ball fun y hy ↦
          (Real.dist_eq _ _ ▸ hδ ((Metric.mem_ball.mp hy).trans hrN_lt_δ)).le)
      (inv_nonneg.mpr hμN_pos.le)
  linarith

private lemma abs_setAverage_sub_le_riesz_partial_sum {μ : Measure X} {z x : X} {R C_D C_P r₀ : ℝ}
    (hCD : 1 ≤ C_D) (hx : x ∈ Metric.ball z (4 * R)) (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 2 * R)
    (hμ_pos : ∀ y ∈ Metric.ball z (4 * R), ∀ ρ, 0 < ρ → ρ ≤ 2 * R → 0 < μ.real (Metric.ball y ρ))
    (h_doub : ∀ y ∈ Metric.ball z (4 * R), ∀ ρ, 0 < ρ → ρ ≤ 2 * R →
      μ.real (Metric.ball y (2 * ρ)) ≤ C_D * μ.real (Metric.ball y ρ))
    {u h : X → ℝ} (hu_int : IntegrableOn u (Metric.ball x r₀) μ)
    (h_poinc : ∀ k : ℕ, ⨍ y in Metric.ball x (r₀ / 2 ^ k),
        |u y - ⨍ w in Metric.ball x (r₀ / 2 ^ k), u w ∂μ| ∂μ ≤
      C_P * (r₀ / 2 ^ k) * ⨍ y in Metric.ball x (2 * (r₀ / 2 ^ k)), h y ∂μ) (N : ℕ) :
    |⨍ y in Metric.ball x (r₀ / 2 ^ N), u y ∂μ - ⨍ y in Metric.ball x r₀, u y ∂μ| ≤
      ∑ k ∈ Finset.range N,
        C_D * C_P * (r₀ / 2 ^ k) * ⨍ y in Metric.ball x (2 * (r₀ / 2 ^ k)), h y ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hrN_pos : 0 < r₀ / 2 ^ N := div_pos hr₀_pos (by positivity)
    have hrN_le : r₀ / 2 ^ N ≤ r₀ := div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num))
    have h1 : |⨍ y in Metric.ball x (r₀ / 2 ^ (N + 1)), u y ∂μ -
          ⨍ y in Metric.ball x (r₀ / 2 ^ N), u y ∂μ| ≤
        C_D * ⨍ y in Metric.ball x (r₀ / 2 ^ N),
          |u y - ⨍ w in Metric.ball x (r₀ / 2 ^ N), u w ∂μ| ∂μ := by
      rw [show r₀ / 2 ^ (N + 1) = (r₀ / 2 ^ N) / 2 by rw [pow_succ, div_div]]
      exact setAverage_sub_le_doubling hx hrN_pos (hrN_le.trans hr₀_le) hμ_pos h_doub
        (hu_int.mono_set (Metric.ball_subset_ball hrN_le))
    linarith [mul_le_mul_of_nonneg_left (h_poinc N) (by linarith : 0 ≤ C_D),
      abs_sub_le (⨍ y in Metric.ball x (r₀ / 2 ^ (N + 1)), u y ∂μ)
        (⨍ y in Metric.ball x (r₀ / 2 ^ N), u y ∂μ) (⨍ y in Metric.ball x r₀, u y ∂μ)]

/-- Dyadic telescoping oscillation bound: if `(X, d, μ)` satisfies local ball positivity and
doubling on `Metric.ball z (4 * R)` up to radius `2 * R`, and `(u, h)` satisfies the ball
`(1, 1)`-Poincaré inequality on every dyadic ball `Metric.ball x (r₀ / 2 ^ k)`, then the
extended-real pointwise oscillation at a continuity point `x` is bounded by the dyadic Riesz
potential sum of `h`. -/
theorem abs_sub_average_le_riesz_sum {μ : Measure X} {z x : X}
    {R C_D C_P r₀ : ℝ} (hCD : 1 ≤ C_D) (hCP : 0 < C_P)
    (hx : x ∈ Metric.ball z (4 * R)) (hr₀_pos : 0 < r₀) (hr₀_le : r₀ ≤ 2 * R)
    (hμ_pos : ∀ y ∈ Metric.ball z (4 * R), ∀ ρ, 0 < ρ → ρ ≤ 2 * R →
      0 < μ.real (Metric.ball y ρ))
    (h_doub : ∀ y ∈ Metric.ball z (4 * R), ∀ ρ, 0 < ρ → ρ ≤ 2 * R →
      μ.real (Metric.ball y (2 * ρ)) ≤ C_D * μ.real (Metric.ball y ρ))
    {u h : X → ℝ} (hu_cont : ContinuousAt u x) (hu_int : IntegrableOn u (Metric.ball x r₀) μ)
    (hh_nonneg : ∀ y, 0 ≤ h y)
    (h_poinc : ∀ k : ℕ,
      ⨍ y in Metric.ball x (r₀ / 2 ^ k),
        |u y - ⨍ w in Metric.ball x (r₀ / 2 ^ k), u w ∂μ| ∂μ ≤
      C_P * (r₀ / 2 ^ k) * ⨍ y in Metric.ball x (2 * (r₀ / 2 ^ k)), h y ∂μ) :
    ENNReal.ofReal |u x - ⨍ y in Metric.ball x r₀, u y ∂μ| ≤
      ENNReal.ofReal (C_D * C_P) *
        ∑' k : ℕ,
          ENNReal.ofReal ((r₀ / 2 ^ k) * ⨍ y in Metric.ball x (2 * (r₀ / 2 ^ k)), h y ∂μ) := by
  have h1 := tendsto_setAverage_ball_of_continuousAt hx hr₀_pos hr₀_le hμ_pos hu_cont hu_int
  have htend : Tendsto
      (fun N : ℕ ↦ ENNReal.ofReal |⨍ y in Metric.ball x (r₀ / 2 ^ N), u y ∂μ -
        ⨍ y in Metric.ball x r₀, u y ∂μ|)
      atTop (𝓝 (ENNReal.ofReal |u x - ⨍ y in Metric.ball x r₀, u y ∂μ|)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (continuous_abs.continuousAt.tendsto.comp (h1.sub tendsto_const_nhds))
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
  have hpart := abs_setAverage_sub_le_riesz_partial_sum hCD hx hr₀_pos hr₀_le hμ_pos h_doub
    hu_int h_poinc N
  calc ENNReal.ofReal |⨍ y in Metric.ball x (r₀ / 2 ^ N), u y ∂μ -
        ⨍ y in Metric.ball x r₀, u y ∂μ|
      ≤ ENNReal.ofReal (C_D * C_P * ∑ k ∈ Finset.range N,
          (r₀ / 2 ^ k) * ⨍ y in Metric.ball x (2 * (r₀ / 2 ^ k)), h y ∂μ) := by
        refine (ENNReal.ofReal_le_ofReal hpart).trans_eq ?_
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ENNReal.ofReal (C_D * C_P) * ∑ k ∈ Finset.range N,
          ENNReal.ofReal ((r₀ / 2 ^ k) * ⨍ y in Metric.ball x (2 * (r₀ / 2 ^ k)), h y ∂μ) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by linarith) hCP.le),
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (div_nonneg hr₀_pos.le (by positivity))
            (setAverage_nonneg_of_nonneg measurableSet_ball hh_nonneg)]
    _ ≤ ENNReal.ofReal (C_D * C_P) * ∑' k : ℕ,
          ENNReal.ofReal ((r₀ / 2 ^ k) * ⨍ y in Metric.ball x (2 * (r₀ / 2 ^ k)), h y ∂μ) := by
        gcongr; exact sum_le_tsum _

end DyadicTelescoping

/-! ### 3. Weak-Type `(1, ν / (ν - 1))` Estimate via Hedberg Scale-Splitting and Vitali Covering
(`thm:ds-weak-sobolev`) -/

section WeakSobolev

/-- Explicit constant in the weak-type `(1, ν / (ν - 1))` Sobolev estimate on balls, depending
only on `ν`, `C_D`, `C_L`, and `C_P`. -/
noncomputable def weakSobolevOneConst (ν C_D C_L C_P : ℝ) : ℝ :=
  let cLarge := C_D * C_P / (2 * C_L * (1 - (2 : ℝ) ^ (1 - ν)))
  max 2 (max (4 * C_D * C_P * (3 + 1 / (2 * C_L)))
    (2 * (4 * C_D ^ 4 * C_P) ^ ((ν - 1) / ν) * (4 * cLarge) ^ (1 / ν)))

/-- Definitional unfolding of `MeasureTheory.weakSobolevOneConst`. -/
@[simp]
theorem weakSobolevOneConst_def (ν C_D C_L C_P : ℝ) :
    weakSobolevOneConst ν C_D C_L C_P =
      max 2 (max (4 * C_D * C_P * (3 + 1 / (2 * C_L)))
        (2 * (4 * C_D ^ 4 * C_P) ^ ((ν - 1) / ν) *
          (4 * (C_D * C_P / (2 * C_L * (1 - (2 : ℝ) ^ (1 - ν))))) ^ (1 / ν))) := rfl

/-- The weak-type `(1, ν / (ν - 1))` Sobolev constant is strictly positive. -/
theorem weakSobolevOneConst_pos (ν C_D C_L C_P : ℝ) :
    0 < weakSobolevOneConst ν C_D C_L C_P :=
  lt_of_lt_of_le (by norm_num) (le_max_left 2 _)

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A function integrable on `Metric.ball z R` and vanishing outside `Metric.ball z R` is
globally `Integrable` with respect to `μ`. -/
theorem integrable_of_integrableOn_ball_supp {μ : Measure X} {z : X} {R : ℝ} {h : X → ℝ}
    (hh_int : IntegrableOn h (Metric.ball z R) μ) (hh_supp : ∀ x ∉ Metric.ball z R, h x = 0) :
    Integrable h μ := by
  have heq : h = (Metric.ball z R).indicator h := funext fun x ↦ by
    by_cases hx : x ∈ Metric.ball z R
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hh_supp x hx]
  exact heq ▸ (integrable_indicator_iff measurableSet_ball).mpr hh_int

private lemma setIntegral_le_ball_of_supp {μ : Measure X} {z : X} {R : ℝ} {s : Set X} {h : X → ℝ}
    (hh_nn : ∀ y, 0 ≤ h y) (hh_supp : ∀ y ∉ Metric.ball z R, h y = 0)
    (hh_int : IntegrableOn h (Metric.ball z R) μ) :
    ∫ y in s, h y ∂μ ≤ ∫ y in Metric.ball z R, h y ∂μ :=
  (setIntegral_le_integral (integrable_of_integrableOn_ball_supp hh_int hh_supp)
    (Filter.Eventually.of_forall hh_nn)).trans_eq
    (setIntegral_eq_integral_of_forall_compl_eq_zero hh_supp).symm

private lemma setAverage_ball_le_of_ball_subset {μ : Measure X} {z x : X} {R ρ : ℝ}
    (hsub : Metric.ball z R ⊆ Metric.ball x ρ) (hsub6 : Metric.ball x ρ ⊆ Metric.ball z (6 * R))
    (hμR_pos : 0 < μ.real (Metric.ball z R)) (hμ6R_top : μ (Metric.ball z (6 * R)) ≠ ⊤)
    {u : X → ℝ} (hu_nn : ∀ y, 0 ≤ u y) (hu_supp : ∀ y ∉ Metric.ball z R, u y = 0)
    (hu_int : IntegrableOn u (Metric.ball z R) μ) :
    ⨍ y in Metric.ball x ρ, u y ∂μ ≤ ⨍ y in Metric.ball z R, u y ∂μ := by
  have hμ_le := measure_real_ball_le_of_subset hsub
    (ne_top_of_le_ne_top hμ6R_top (measure_mono hsub6))
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (setIntegral_le_ball_of_supp hu_nn hu_supp hu_int)
    (inv_nonneg.mpr (@measureReal_nonneg _ _ μ _))).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ hμR_pos hμ_le)
      (setIntegral_nonneg measurableSet_ball fun y _ ↦ hu_nn y))

private lemma setAverage_ball_two_mul_le {μ : Measure X} {z x : X} {R : ℝ}
    (hx : x ∈ Metric.ball z R) (hμR_pos : 0 < μ.real (Metric.ball z R))
    (hμ6R_top : μ (Metric.ball z (6 * R)) ≠ ⊤) {u : X → ℝ} (hu_nn : ∀ y, 0 ≤ u y)
    (hu_supp : ∀ y ∉ Metric.ball z R, u y = 0) (hu_int : IntegrableOn u (Metric.ball z R) μ) :
    ⨍ y in Metric.ball x (2 * R), u y ∂μ ≤ ⨍ y in Metric.ball z R, u y ∂μ :=
  setAverage_ball_le_of_ball_subset
    (fun y hy ↦ by rw [Metric.mem_ball] at hy hx ⊢; linarith [dist_triangle y z x, dist_comm z x])
    (fun y hy ↦ by
      have hR := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hx)
      rw [Metric.mem_ball] at hy hx ⊢; linarith [dist_triangle y x z])
    hμR_pos hμ6R_top hu_nn hu_supp hu_int

omit [OpensMeasurableSpace X] in
private lemma measure_real_ball_five_mul_le {μ : Measure X} {z x : X} {R C_D ρ : ℝ}
    (hCD : 1 ≤ C_D) (hx : x ∈ Metric.ball z R) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ R / 2)
    (hμ6R_top : μ (Metric.ball z (6 * R)) ≠ ⊤)
    (h_doub : ∀ y ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R →
      μ.real (Metric.ball y (2 * r)) ≤ C_D * μ.real (Metric.ball y r)) :
    μ.real (Metric.ball x (5 * ρ)) ≤ C_D ^ 3 * μ.real (Metric.ball x ρ) := by
  have hx4 : x ∈ Metric.ball z (4 * R) := Metric.ball_subset_ball (by linarith) hx
  have h58 : μ.real (Metric.ball x (5 * ρ)) ≤ μ.real (Metric.ball x (8 * ρ)) :=
    measure_real_ball_le_of_subset (Metric.ball_subset_ball (by linarith))
      (ne_top_of_le_ne_top hμ6R_top (measure_mono fun y hy ↦ by
        rw [Metric.mem_ball] at hy hx ⊢; linarith [dist_triangle y x z]))
  have hd1 := h_doub x hx4 ρ hρ_pos (by linarith)
  have hd2 : μ.real (Metric.ball x (4 * ρ)) ≤ C_D * μ.real (Metric.ball x (2 * ρ)) := by
    simpa [show (2 : ℝ) * (2 * ρ) = 4 * ρ by ring] using
      h_doub x hx4 (2 * ρ) (by linarith) (by linarith)
  have hd3 : μ.real (Metric.ball x (8 * ρ)) ≤ C_D * μ.real (Metric.ball x (4 * ρ)) := by
    simpa [show (2 : ℝ) * (4 * ρ) = 8 * ρ by ring] using
      h_doub x hx4 (4 * ρ) (by linarith) (by linarith)
  have hCD0 : 0 ≤ C_D := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hd1 hCD0,
    mul_le_mul_of_nonneg_left hd2 (mul_nonneg hCD0 hCD0)]

private lemma riesz_head_le {μ : Measure X} {z x : X} {R ν C_D C_L C_P : ℝ}
    (hR : 0 < R) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P) (hx : x ∈ Metric.ball z R)
    (hV : LocalVolHyp μ z R ν C_D C_L)
    {h : X → ℝ} (hh_nn : ∀ y, 0 ≤ h y) (hh_supp : ∀ y ∉ Metric.ball z R, h y = 0)
    (hh_int : IntegrableOn h (Metric.ball z R) μ) :
    ∑ k ∈ Finset.range 3,
        C_D * C_P * (2 * R / 2 ^ k) * ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ ≤
      C_D * C_P * (3 + 1 / (2 * C_L)) * R * ⨍ y in Metric.ball z R, h y ∂μ := by
  have h0 : ⨍ y in Metric.ball x (4 * R), h y ∂μ ≤ ⨍ y in Metric.ball z R, h y ∂μ :=
    setAverage_ball_le_of_ball_subset
      (fun y hy ↦ by rw [Metric.mem_ball] at hy hx ⊢; linarith [dist_triangle y z x, dist_comm z x])
      (fun y hy ↦ by rw [Metric.mem_ball] at hy hx ⊢; linarith [dist_triangle y x z])
      hV.1 hV.2.1 hh_nn hh_supp hh_int
  have h1 := setAverage_ball_two_mul_le hx hV.1 hV.2.1 hh_nn hh_supp hh_int
  have h2 : ⨍ y in Metric.ball x R, h y ∂μ ≤ C_L⁻¹ * ⨍ y in Metric.ball z R, h y ∂μ := by
    have hvolR : C_L * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x R) := by
      simpa [div_self hR.ne'] using
        hV.2.2.2.2 x (Metric.ball_subset_ball (by linarith) hx) R hR (by linarith)
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (setIntegral_le_ball_of_supp hh_nn hh_supp hh_int)
      (inv_nonneg.mpr (@measureReal_nonneg _ _ μ _))).trans
      ((mul_le_mul_of_nonneg_right (mul_inv C_L (μ.real (Metric.ball z R)) ▸
        inv_anti₀ (mul_pos hCL hV.1) hvolR)
        (setIntegral_nonneg measurableSet_ball fun y _ ↦ hh_nn y)).trans_eq (by ring))
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hCDCP : 0 ≤ C_D * C_P := mul_nonneg (by linarith) hCP.le
  rw [show (2 : ℝ) * (2 * R / 2 ^ 0) = 4 * R by ring,
    show (2 : ℝ) * (2 * R / 2 ^ 1) = 2 * R by ring, show (2 : ℝ) * (2 * R / 2 ^ 2) = R by ring,
    show (2 * R / (2 : ℝ) ^ 0) = 2 * R by norm_num, show (2 * R / (2 : ℝ) ^ 1) = R by ring,
    show (2 * R / (2 : ℝ) ^ 2) = R / 2 by ring]
  have hEq : C_D * C_P * (2 * R) * ⨍ y in Metric.ball z R, h y ∂μ +
      C_D * C_P * R * ⨍ y in Metric.ball z R, h y ∂μ +
      C_D * C_P * (R / 2) * (C_L⁻¹ * ⨍ y in Metric.ball z R, h y ∂μ) =
      C_D * C_P * (3 + 1 / (2 * C_L)) * R * ⨍ y in Metric.ball z R, h y ∂μ := by
    field_simp [hCL.ne']; ring
  linarith [mul_le_mul_of_nonneg_left h0 (show 0 ≤ C_D * C_P * (2 * R) by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_D * C_P * R by positivity),
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_D * C_P * (R / 2) by positivity)]

private lemma exists_good_scale_of_tail_gt {μ : Measure X} {z x : X} {R ν C_D C_L C_P t : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P) (ht : 0 < t)
    (hx : x ∈ Metric.ball z R) (hV : LocalVolHyp μ z R ν C_D C_L)
    {h : X → ℝ} (hh_nn : ∀ y, 0 ≤ h y) (hh_supp : ∀ y ∉ Metric.ball z R, h y = 0)
    (hh_int : IntegrableOn h (Metric.ball z R) μ) (hH_pos : 0 < ⨍ y in Metric.ball z R, h y ∂μ)
    {N : ℕ} (htail : t / 2 < ∑ k ∈ Finset.Ico 3 N,
      C_D * C_P * (2 * R / 2 ^ k) * ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ) :
    let cLarge := C_D * C_P / (2 * C_L * (1 - (2 : ℝ) ^ (1 - ν)))
    let rStar := (4 * cLarge * R ^ ν * (⨍ y in Metric.ball z R, h y ∂μ) / t) ^ (1 / (ν - 1))
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R / 2 ∧
      μ.real (Metric.ball x ρ) <
        (4 * C_D * C_P * rStar / t) * ∫ y in Metric.ball x ρ, h y ∂μ := by
  intro cLarge rStar
  set H : ℝ := ⨍ y in Metric.ball z R, h y ∂μ
  have h2pow_lt : (2 : ℝ) ^ (1 - ν) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2pow_pos : 0 < (2 : ℝ) ^ (1 - ν) := Real.rpow_pos_of_pos (by norm_num) _
  have h1sub_pos : 0 < 1 - (2 : ℝ) ^ (1 - ν) := sub_pos.mpr h2pow_lt
  have hcLarge_pos : 0 < cLarge := div_pos (mul_pos (by linarith) hCP) (by positivity)
  have hrStar_pos : 0 < rStar := Real.rpow_pos_of_pos (div_pos (by positivity) ht) _
  set SL := (Finset.Ico 3 N).filter (fun k ↦ rStar < 4 * R / 2 ^ k)
  set SS := (Finset.Ico 3 N).filter (fun k ↦ 4 * R / 2 ^ k ≤ rStar)
  have hSL : ∑ k ∈ SL, C_D * C_P * (2 * R / 2 ^ k) *
      ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ ≤ t / 4 := by
    by_cases hne : SL.Nonempty
    · let k₁ := SL.max' hne
      have hk₁_gt : rStar < 4 * R / 2 ^ k₁ := (Finset.mem_filter.mp (Finset.max'_mem SL hne)).2
      have hterm : ∀ k ∈ SL, C_D * C_P * (2 * R / 2 ^ k) *
          ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ ≤
          (C_D * C_P / (2 * C_L)) * R ^ ν * H * rStar ^ (1 - ν) *
            ((2 : ℝ) ^ (1 - ν)) ^ (k₁ - k) := by
        intro k hk
        set ρk : ℝ := 4 * R / 2 ^ k
        have hk3 : 3 ≤ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
        have hkk₁ : k ≤ k₁ := Finset.le_max' SL k hk
        have hρk_pos : 0 < ρk := div_pos (by positivity) (by positivity)
        have hρk_le2R : ρk ≤ 2 * R := by
          have hp := (by norm_num : (8 : ℝ) = 2 ^ 3).le.trans (pow_le_pow_right₀ (by norm_num) hk3)
          dsimp [ρk]; rw [div_le_iff₀ (by positivity)]; nlinarith
        have hvol := hV.2.2.2.2 x (Metric.ball_subset_ball (by linarith) hx) ρk hρk_pos hρk_le2R
        have havg_le : ⨍ y in Metric.ball x ρk, h y ∂μ ≤ C_L⁻¹ * (ρk / R) ^ (-ν) * H := by
          rw [setAverage_eq, smul_eq_mul]
          calc (μ.real (Metric.ball x ρk))⁻¹ * ∫ y in Metric.ball x ρk, h y ∂μ
              ≤ (μ.real (Metric.ball x ρk))⁻¹ * ∫ y in Metric.ball z R, h y ∂μ :=
                mul_le_mul_of_nonneg_left (setIntegral_le_ball_of_supp hh_nn hh_supp hh_int)
                  (inv_nonneg.mpr (@measureReal_nonneg _ _ μ _))
            _ ≤ (C_L * (ρk / R) ^ ν * μ.real (Metric.ball z R))⁻¹ *
                  ∫ y in Metric.ball z R, h y ∂μ :=
                mul_le_mul_of_nonneg_right
                  (inv_anti₀ (mul_pos (mul_pos hCL (Real.rpow_pos_of_pos (div_pos hρk_pos hR) _))
                    hV.1) hvol)
                  (setIntegral_nonneg measurableSet_ball fun y _ ↦ hh_nn y)
            _ = C_L⁻¹ * (ρk / R) ^ (-ν) * H := by
                rw [Real.rpow_neg (div_nonneg hρk_pos.le hR.le), mul_inv, mul_inv]
                simp only [H, setAverage_eq, smul_eq_mul]; ring
        have hρ_rpow : ρk ^ (1 - ν) ≤ rStar ^ (1 - ν) * ((2 : ℝ) ^ (1 - ν)) ^ (k₁ - k) := by
          have hrat : ρk = (2 : ℝ) ^ (k₁ - k) * (4 * R / 2 ^ k₁) := by
            dsimp [ρk]; rw [show (2 : ℝ) ^ k₁ = (2 : ℝ) ^ (k₁ - k) * (2 : ℝ) ^ k by
              rw [← pow_add, Nat.sub_add_cancel hkk₁]]; field_simp
          rw [hrat, Real.mul_rpow (by positivity) (by positivity),
            show ((2 : ℝ) ^ (k₁ - k)) ^ (1 - ν) = ((2 : ℝ) ^ (1 - ν)) ^ (k₁ - k) by
              rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num),
                mul_comm ((k₁ - k : ℕ) : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast],
            mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hrStar_pos hk₁_gt.le (by linarith)) (by positivity)
        have hpow_comb : (2 * R / 2 ^ k) * (ρk / R) ^ (-ν) = (1 / 2) * R ^ ν * ρk ^ (1 - ν) := by
          rw [show 2 * R / (2 : ℝ) ^ k = (1 / 2) * ρk by dsimp [ρk]; ring,
            Real.div_rpow hρk_pos.le hR.le, Real.rpow_neg hR.le, div_inv_eq_mul,
            show ρk ^ (1 - ν) = ρk * ρk ^ (-ν) by
              rw [sub_eq_add_neg, Real.rpow_add hρk_pos, Real.rpow_one]]; ring
        rw [show (2 : ℝ) * (2 * R / 2 ^ k) = ρk by dsimp [ρk]; ring]
        calc C_D * C_P * (2 * R / 2 ^ k) * ⨍ y in Metric.ball x ρk, h y ∂μ
            ≤ C_D * C_P * (2 * R / 2 ^ k) * (C_L⁻¹ * (ρk / R) ^ (-ν) * H) :=
              mul_le_mul_of_nonneg_left havg_le (by positivity)
          _ = (C_D * C_P / (2 * C_L)) * R ^ ν * H * ρk ^ (1 - ν) := by
              rw [show C_D * C_P * (2 * R / 2 ^ k) * (C_L⁻¹ * (ρk / R) ^ (-ν) * H) =
                C_D * C_P * C_L⁻¹ * H * ((2 * R / 2 ^ k) * (ρk / R) ^ (-ν)) by ring, hpow_comb]
              field_simp [hCL.ne']
          _ ≤ (C_D * C_P / (2 * C_L)) * R ^ ν * H * rStar ^ (1 - ν) *
                ((2 : ℝ) ^ (1 - ν)) ^ (k₁ - k) := by
              rw [mul_assoc (_ * _ * _)]; exact mul_le_mul_of_nonneg_left hρ_rpow (by positivity)
      have hinj : Set.InjOn (fun k ↦ k₁ - k) (SL : Set ℕ) := fun a ha b hb hab ↦ by
        dsimp only at hab; have := Finset.le_max' SL a ha; have := Finset.le_max' SL b hb; omega
      have hsub : SL.image (fun k ↦ k₁ - k) ⊆ Finset.range (k₁ + 1) := fun j hj ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le k₁ k))
      have hsum_geom : ∑ k ∈ SL, ((2 : ℝ) ^ (1 - ν)) ^ (k₁ - k) ≤ 1 / (1 - (2 : ℝ) ^ (1 - ν)) := by
        rw [← Finset.sum_image hinj]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (geom_sum_le_inv_one_sub h2pow_pos.le h2pow_lt (k₁ + 1))
      have hrStar_eval : cLarge * R ^ ν * H * rStar ^ (1 - ν) = t / 4 := by
        have hbase : 0 < 4 * cLarge * R ^ ν * H / t := div_pos (by positivity) ht
        have hexp : rStar ^ (1 - ν) = (4 * cLarge * R ^ ν * H / t)⁻¹ := by
          dsimp [rStar]; rw [← Real.rpow_mul hbase.le,
            show (1 / (ν - 1)) * (1 - ν) = -1 by field_simp [show ν - 1 ≠ 0 by linarith]; ring,
            Real.rpow_neg_one]
        rw [hexp]; field_simp [hcLarge_pos.ne', hH_pos.ne', ht.ne', (Real.rpow_pos_of_pos hR ν).ne']
      calc ∑ k ∈ SL, C_D * C_P * (2 * R / 2 ^ k) *
              ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ
          ≤ (C_D * C_P / (2 * C_L)) * R ^ ν * H * rStar ^ (1 - ν) *
              ∑ k ∈ SL, ((2 : ℝ) ^ (1 - ν)) ^ (k₁ - k) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (C_D * C_P / (2 * C_L)) * R ^ ν * H * rStar ^ (1 - ν) *
              (1 / (1 - (2 : ℝ) ^ (1 - ν))) := mul_le_mul_of_nonneg_left hsum_geom (by positivity)
        _ = t / 4 := by
            rw [show (C_D * C_P / (2 * C_L)) * R ^ ν * H * rStar ^ (1 - ν) *
                (1 / (1 - (2 : ℝ) ^ (1 - ν))) = cLarge * R ^ ν * H * rStar ^ (1 - ν) by
              dsimp [cLarge]; field_simp [hCL.ne', h1sub_pos.ne'], hrStar_eval]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; linarith
  have hsplit : ∑ k ∈ Finset.Ico 3 N,
      C_D * C_P * (2 * R / 2 ^ k) * ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ =
      (∑ k ∈ SL, C_D * C_P * (2 * R / 2 ^ k) *
        ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ) +
      (∑ k ∈ SS, C_D * C_P * (2 * R / 2 ^ k) *
        ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ) := by
    simpa [SL, SS, not_lt] using (Finset.sum_filter_add_sum_filter_not (Finset.Ico 3 N)
      (fun k ↦ rStar < 4 * R / 2 ^ k) _).symm
  have hSS_gt : t / 4 < ∑ k ∈ SS, C_D * C_P * (2 * R / 2 ^ k) *
      ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ := by linarith
  have hSS_ne : SS.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hSS_gt; linarith
  let k₀ := SS.min' hSS_ne
  have hk₀_le : 4 * R / 2 ^ k₀ ≤ rStar := (Finset.mem_filter.mp (Finset.min'_mem SS hSS_ne)).2
  have hsum_r_le : ∑ k ∈ SS, (2 * R / (2 : ℝ) ^ k) ≤ rStar := by
    have hinj : Set.InjOn (fun k ↦ k - k₀) (SS : Set ℕ) := fun a ha b hb hab ↦ by
      dsimp only at hab; have := Finset.min'_le SS a ha; have := Finset.min'_le SS b hb; omega
    have hsub : SS.image (fun k ↦ k - k₀) ⊆ Finset.range (N + 1) := fun j hj ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le k k₀)
        (Nat.lt_succ_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).2))
    have hsum2 : ∑ k ∈ SS, ((1 : ℝ) / 2) ^ (k - k₀) ≤ 2 := by
      rw [← Finset.sum_image hinj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        ((geom_sum_le_inv_one_sub (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (N + 1)).trans_eq
          (by norm_num))
    calc ∑ k ∈ SS, (2 * R / (2 : ℝ) ^ k)
        = (2 * R / (2 : ℝ) ^ k₀) * ∑ k ∈ SS, ((1 : ℝ) / 2) ^ (k - k₀) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀) by
            rw [← pow_add, Nat.add_sub_of_le (Finset.min'_le SS k hk)], one_div, inv_pow]; ring
      _ ≤ 4 * R / 2 ^ k₀ := (mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq (by ring)
      _ ≤ rStar := hk₀_le
  by_contra hno; push Not at hno
  have hle_all : ∀ k ∈ SS, C_D * C_P * (2 * R / 2 ^ k) *
      ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ ≤
        (t / (4 * rStar)) * (2 * R / 2 ^ k) := fun k hk ↦ by
    set ρk : ℝ := 4 * R / 2 ^ k
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
    have hρk_pos : 0 < ρk := div_pos (by positivity) (by positivity)
    have hρk_half : ρk ≤ R / 2 := by
      have hp := (by norm_num : (8 : ℝ) = 2 ^ 3).le.trans (pow_le_pow_right₀ (by norm_num) hk3)
      dsimp [ρk]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hμk_pos := hV.2.2.1 x (Metric.ball_subset_ball (by linarith) hx) ρk hρk_pos
      (hρk_half.trans (by linarith))
    have havg : C_D * C_P * ⨍ y in Metric.ball x ρk, h y ∂μ ≤ t / (4 * rStar) := by
      rw [setAverage_eq, smul_eq_mul, le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right (hno ρk hρk_pos hρk_half) (inv_nonneg.mpr hμk_pos.le)
      rw [mul_inv_cancel₀ hμk_pos.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 ht.le
      have hlhs : t * ((4 * C_D * C_P * rStar / t) *
            (∫ y in Metric.ball x ρk, h y ∂μ) * (μ.real (Metric.ball x ρk))⁻¹) =
          C_D * C_P * ((μ.real (Metric.ball x ρk))⁻¹ * ∫ y in Metric.ball x ρk, h y ∂μ) *
            (4 * rStar) := by field_simp [ht.ne']
      linarith
    rw [show (2 : ℝ) * (2 * R / 2 ^ k) = ρk by dsimp [ρk]; ring,
      show C_D * C_P * (2 * R / 2 ^ k) * ⨍ y in Metric.ball x ρk, h y ∂μ =
        (C_D * C_P * ⨍ y in Metric.ball x ρk, h y ∂μ) * (2 * R / 2 ^ k) by ring]
    exact mul_le_mul_of_nonneg_right havg (by positivity)
  have hsum_le : ∑ k ∈ SS, C_D * C_P * (2 * R / 2 ^ k) *
      ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ ≤ t / 4 :=
    (Finset.sum_le_sum hle_all).trans (by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum_r_le (by positivity)).trans_eq
        (by field_simp [hrStar_pos.ne']))
  linarith

private lemma countable_of_pairwiseDisjoint_ball_pos {μ : Measure X} {z : X} {R : ℝ}
    {U : Set X} {ρ : X → ℝ} (hdisj : U.PairwiseDisjoint (fun x ↦ Metric.ball x (ρ x)))
    (hsub : ∀ x ∈ U, Metric.ball x (ρ x) ⊆ Metric.ball z (6 * R))
    (hpos : ∀ x ∈ U, 0 < μ.real (Metric.ball x (ρ x))) (hfin : μ (Metric.ball z (6 * R)) ≠ ⊤) :
    U.Countable := by
  have hUeq : U = ⋃ n : ℕ, {x ∈ U | (1 : ℝ) / (n + 1 : ℝ) < μ.real (Metric.ball x (ρ x))} := by
    ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (hpos x hx); ⟨n, hx, hn⟩,
      fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hUeq]; refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
  by_contra hinf
  have hinf' : {x ∈ U | (1 : ℝ) / (n + 1 : ℝ) < μ.real (Metric.ball x (ρ x))}.Infinite := hinf
  obtain ⟨m, hm⟩ := exists_nat_gt ((n + 1 : ℝ) * μ.real (Metric.ball z (6 * R)))
  obtain ⟨F, hFsub, hFcard⟩ := hinf'.exists_subset_card_eq m
  have hsum_meas : ∑ x ∈ F, μ (Metric.ball x (ρ x)) ≤ μ (Metric.ball z (6 * R)) := by
    rw [← measure_biUnion_finset (hdisj.subset fun x hx ↦ (hFsub hx).1)
      (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono (Set.iUnion₂_subset fun x hx ↦ hsub x (hFsub hx).1)
  have hsum_real : ∑ x ∈ F, μ.real (Metric.ball x (ρ x)) ≤ μ.real (Metric.ball z (6 * R)) := by
    rw [show ∑ x ∈ F, μ.real (Metric.ball x (ρ x)) =
        (∑ x ∈ F, μ (Metric.ball x (ρ x))).toReal from
      (ENNReal.toReal_sum fun x hx ↦
        ne_top_of_le_ne_top hfin (measure_mono (hsub x (hFsub hx).1))).symm]
    exact ENNReal.toReal_mono hfin hsum_meas
  have hcard_le : (m : ℝ) * (1 / (n + 1 : ℝ)) ≤ ∑ x ∈ F, μ.real (Metric.ball x (ρ x)) := by
    simpa [Finset.sum_const, nsmul_eq_mul, hFcard] using
      Finset.sum_le_sum fun x hx ↦ (hFsub hx).2.le
  have hlt : μ.real (Metric.ball z (6 * R)) < (m : ℝ) * (1 / (n + 1 : ℝ)) := by
    rw [mul_one_div, lt_div_iff₀ (by positivity)]; linarith
  linarith

private lemma measure_real_le_of_vitali_ball_cover {μ : Measure X} {z : X} {R ν C_D C_L K : ℝ}
    (hR : 0 < R) (hCD : 1 ≤ C_D) (hK : 0 ≤ K) (hV : LocalVolHyp μ z R ν C_D C_L)
    {h : X → ℝ} (hh_nn : ∀ x, 0 ≤ h x) (hh_supp : ∀ x ∉ Metric.ball z R, h x = 0)
    (hh_int : IntegrableOn h (Metric.ball z R) μ) {A : Set X} (hA_sub : A ⊆ Metric.ball z R)
    (hgood : ∀ x ∈ A, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R / 2 ∧
      μ.real (Metric.ball x ρ) < K * ∫ y in Metric.ball x ρ, h y ∂μ) :
    μ.real A ≤ C_D ^ 3 * K * ∫ y in Metric.ball z R, h y ∂μ := by
  classical
  let ρ : X → ℝ := fun x ↦ if hx : x ∈ A then (hgood x hx).choose else R / 2
  have hρ_spec : ∀ x ∈ A, 0 < ρ x ∧ ρ x ≤ R / 2 ∧
      μ.real (Metric.ball x (ρ x)) < K * ∫ y in Metric.ball x (ρ x), h y ∂μ := fun x hx ↦ by
    simp only [ρ, hx, ↓reduceDIte]; exact (hgood x hx).choose_spec
  obtain ⟨U, hUA, hU_disj, hU_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball A id ρ (R / 2)
      (fun x hx ↦ (hρ_spec x hx).2.1) 5 (by norm_num)
  have hU_sub6 : ∀ x ∈ U, Metric.ball x (ρ x) ⊆ Metric.ball z (6 * R) := fun x hxU y hy ↦ by
    have hxR := hA_sub (hUA hxU); have := (hρ_spec x (hUA hxU)).2.1
    rw [Metric.mem_ball] at hy hxR ⊢; linarith [dist_triangle y x z]
  have : Countable U := (countable_of_pairwiseDisjoint_ball_pos hU_disj hU_sub6
    (fun x hxU ↦ hV.2.2.1 x (Metric.ball_subset_ball (by linarith) (hA_sub (hUA hxU)))
      (ρ x) (hρ_spec x (hUA hxU)).1 ((hρ_spec x (hUA hxU)).2.1.trans (by linarith)))
    hV.2.1).to_subtype
  have hA_cov : A ⊆ ⋃ x : U, Metric.ball x.1 (5 * ρ x.1) := fun x hxA ↦
    let ⟨y, hyU, hxy⟩ := hU_cov x hxA
    Set.mem_iUnion.mpr ⟨⟨y, hyU⟩, hxy (Metric.mem_ball_self (hρ_spec x hxA).1)⟩
  have hstep : ∀ x : U, μ (Metric.ball x.1 (5 * ρ x.1)) ≤
      ENNReal.ofReal (C_D ^ 3 * K) * ∫⁻ y in Metric.ball x.1 (ρ x.1), ENNReal.ofReal (h y) ∂μ := by
    intro x
    have ⟨hρp, hρle, hρint⟩ := hρ_spec x.1 (hUA x.2)
    have h5_top : μ (Metric.ball x.1 (5 * ρ x.1)) ≠ ⊤ :=
      ne_top_of_le_ne_top hV.2.1 (measure_mono fun y hy ↦ by
        have hxR := hA_sub (hUA x.2)
        rw [Metric.mem_ball] at hy hxR ⊢; linarith [dist_triangle y x.1 z])
    have hcomb : μ.real (Metric.ball x.1 (5 * ρ x.1)) ≤
        C_D ^ 3 * K * ∫ y in Metric.ball x.1 (ρ x.1), h y ∂μ :=
      (measure_real_ball_five_mul_le hCD (hA_sub (hUA x.2)) hρp hρle hV.2.1
        hV.2.2.2.1).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hρint.le (by positivity))
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_of_integrableOn_ball_supp hh_int hh_supp).integrableOn
      (Filter.Eventually.of_forall hh_nn), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_toReal h5_top]
    exact ENNReal.ofReal_le_ofReal hcomb
  have hdisj_sub : Pairwise (fun a b : U ↦ Disjoint (Metric.ball a.1 (ρ a.1))
      (Metric.ball b.1 (ρ b.1))) := fun a b hab ↦
    hU_disj a.2 b.2 fun heq ↦ hab (Subtype.ext heq)
  have hμA_le : μ A ≤ ENNReal.ofReal (C_D ^ 3 * K * ∫ y in Metric.ball z R, h y ∂μ) := by
    rw [ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hh_int (Filter.Eventually.of_forall hh_nn)]
    calc μ A ≤ ∑' x : U, μ (Metric.ball x.1 (5 * ρ x.1)) :=
          (measure_mono hA_cov).trans (measure_iUnion_le _)
      _ ≤ ∑' x : U, ENNReal.ofReal (C_D ^ 3 * K) *
            ∫⁻ y in Metric.ball x.1 (ρ x.1), ENNReal.ofReal (h y) ∂μ := tsum_le_tsum hstep
      _ = ENNReal.ofReal (C_D ^ 3 * K) *
            ∫⁻ y in ⋃ x : U, Metric.ball x.1 (ρ x.1), ENNReal.ofReal (h y) ∂μ := by
          rw [ENNReal.tsum_mul_left, lintegral_iUnion (fun _ ↦ measurableSet_ball) hdisj_sub]
      _ ≤ ENNReal.ofReal (C_D ^ 3 * K) * ∫⁻ y, ENNReal.ofReal (h y) ∂μ :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
      _ = ENNReal.ofReal (C_D ^ 3 * K) * ∫⁻ y in Metric.ball z R, ENNReal.ofReal (h y) ∂μ := by
          congr 1; symm; refine setLIntegral_eq_of_support_subset fun y hy ↦ ?_
          by_contra hyB; simp [Function.mem_support, hh_supp y hyB] at hy
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun y _ ↦ hh_nn y)) hμA_le

/-- Large-threshold oscillation measure bound on `Metric.ball z R`: for `t` exceeding twice the
dyadic Riesz head contribution, the measure ratio of
`{x ∈ Metric.ball z R | t < |u x - u_{B(x, 2R)}|}` is bounded in weak-`L^(ν / (ν - 1))` form via
Hedberg scale-splitting and Vitali `5r`-covering. -/
theorem measure_real_oscillation_gt_le {μ : Measure X} {z : X} {R ν C_D C_L C_P t : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P) (ht : 0 < t)
    (hμR_pos : 0 < μ.real (Metric.ball z R)) (hμ6R_top : μ (Metric.ball z (6 * R)) ≠ ⊤)
    (hμ_pos : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R → 0 < μ.real (Metric.ball x r))
    (h_doub : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R →
      μ.real (Metric.ball x (2 * r)) ≤ C_D * μ.real (Metric.ball x r))
    (h_vol : ∀ x ∈ Metric.ball z (2 * R), ∀ r, 0 < r → r ≤ 2 * R →
      C_L * (r / R) ^ ν * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x r))
    {u h : X → ℝ} (hu_cont : Continuous u) (hu_int : IntegrableOn u (Metric.ball z R) μ)
    (hu_supp : ∀ x ∉ Metric.ball z R, u x = 0)
    (hh_nn : ∀ x, 0 ≤ h x) (hh_supp : ∀ x ∉ Metric.ball z R, h x = 0)
    (hh_int : IntegrableOn h (Metric.ball z R) μ)
    (h_poinc : ∀ x ∈ Metric.ball z R, ∀ r, 0 < r → r ≤ 2 * R →
      ⨍ y in Metric.ball x r, |u y - ⨍ w in Metric.ball x r, u w ∂μ| ∂μ ≤
        C_P * r * ⨍ y in Metric.ball x (2 * r), h y ∂μ)
    (ht_head : 2 * (C_D * C_P * (3 + 1 / (2 * C_L)) * R * ⨍ y in Metric.ball z R, h y ∂μ) < t) :
    let cLarge := C_D * C_P / (2 * C_L * (1 - (2 : ℝ) ^ (1 - ν)))
    μ.real {x ∈ Metric.ball z R | t < |u x - ⨍ y in Metric.ball x (2 * R), u y ∂μ|} /
        μ.real (Metric.ball z R) ≤
      4 * C_D ^ 4 * C_P * (4 * cLarge) ^ (1 / (ν - 1)) *
        (R * (⨍ y in Metric.ball z R, h y ∂μ) / t) ^ (ν / (ν - 1)) := by
  have hV : LocalVolHyp μ z R ν C_D C_L := ⟨hμR_pos, hμ6R_top, hμ_pos, h_doub, h_vol⟩
  intro cLarge
  set H : ℝ := ⨍ y in Metric.ball z R, h y ∂μ
  set A : Set X := {x ∈ Metric.ball z R | t < |u x - ⨍ y in Metric.ball x (2 * R), u y ∂μ|}
  have hH_nn : 0 ≤ H := setAverage_nonneg_of_nonneg measurableSet_ball hh_nn
  have h2pow_lt : (2 : ℝ) ^ (1 - ν) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcLarge_pos : 0 < cLarge :=
    div_pos (mul_pos (by linarith) hCP) (mul_pos (by positivity) (sub_pos.mpr h2pow_lt))
  have hu_int_all : Integrable u μ := integrable_of_integrableOn_ball_supp hu_int hu_supp
  rcases eq_or_lt_of_le hH_nn with hH0 | hH_pos
  · have hA_empty : A = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false, A, Set.mem_ofPred_eq, not_and, not_lt]
      intro hx
      have hx4 : x ∈ Metric.ball z (4 * R) := Metric.ball_subset_ball (by linarith) hx
      have htend := tendsto_setAverage_ball_of_continuousAt hx4 (by linarith : 0 < 2 * R) le_rfl
        hV.2.2.1 hu_cont.continuousAt hu_int_all.integrableOn
      have hzero_int : ∫ y in Metric.ball z R, h y ∂μ = 0 := by
        have hH0' : (μ.real (Metric.ball z R))⁻¹ * ∫ y in Metric.ball z R, h y ∂μ = 0 := by
          simpa [H, setAverage_eq, smul_eq_mul] using hH0.symm
        exact (mul_eq_zero.mp hH0').resolve_left (inv_ne_zero hV.1.ne')
      have hpart0 : ∀ N : ℕ, |⨍ y in Metric.ball x (2 * R / 2 ^ N), u y ∂μ -
            ⨍ y in Metric.ball x (2 * R), u y ∂μ| ≤ 0 := fun N ↦
        (abs_setAverage_sub_le_riesz_partial_sum hCD hx4 (by linarith : 0 < 2 * R) le_rfl
          hV.2.2.1 hV.2.2.2.1 hu_int_all.integrableOn
          (fun k ↦ h_poinc x hx _ (div_pos (by linarith) (by positivity))
            (div_le_self (by linarith) (one_le_pow₀ (by norm_num)))) N).trans
          (Finset.sum_nonpos fun k _ ↦ by
            have hle := (setIntegral_le_ball_of_supp (s := Metric.ball x (2 * (2 * R / 2 ^ k)))
              hh_nn hh_supp hh_int).trans hzero_int.le
            have heq0 := le_antisymm hle (setIntegral_nonneg measurableSet_ball fun y _ ↦ hh_nn y)
            simp [setAverage_eq, heq0])
      linarith [le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        (htend.sub tendsto_const_nhds)) (Filter.Eventually.of_forall hpart0)]
    rw [hA_empty, measureReal_empty, zero_div]; positivity
  · set rStar : ℝ := (4 * cLarge * R ^ ν * H / t) ^ (1 / (ν - 1))
    have hgood : ∀ x ∈ A, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R / 2 ∧
        μ.real (Metric.ball x ρ) <
          (4 * C_D * C_P * rStar / t) * ∫ y in Metric.ball x ρ, h y ∂μ := fun x hxA ↦ by
      have hx4 : x ∈ Metric.ball z (4 * R) := Metric.ball_subset_ball (by linarith) hxA.1
      have htend : Tendsto
          (fun N : ℕ ↦ |⨍ y in Metric.ball x (2 * R / 2 ^ N), u y ∂μ -
            ⨍ y in Metric.ball x (2 * R), u y ∂μ|)
          atTop (𝓝 |u x - ⨍ y in Metric.ball x (2 * R), u y ∂μ|) :=
        continuous_abs.continuousAt.tendsto.comp
          ((tendsto_setAverage_ball_of_continuousAt hx4 (by linarith : 0 < 2 * R) le_rfl hV.2.2.1
            hu_cont.continuousAt hu_int_all.integrableOn).sub tendsto_const_nhds)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hxA.2))
      let N := max N₀ 3
      have hgt := hN₀ N (le_max_left _ _)
      have hpart := abs_setAverage_sub_le_riesz_partial_sum hCD hx4 (by linarith : 0 < 2 * R) le_rfl
        hV.2.2.1 hV.2.2.2.1 hu_int_all.integrableOn
        (fun k ↦ h_poinc x hxA.1 _ (div_pos (by linarith) (by positivity))
          (div_le_self (by linarith) (one_le_pow₀ (by norm_num)))) N
      have hsplitN := (Finset.sum_range_add_sum_Ico
        (fun k ↦ C_D * C_P * (2 * R / 2 ^ k) * ⨍ y in Metric.ball x (2 * (2 * R / 2 ^ k)), h y ∂μ)
        (le_max_right N₀ 3)).symm
      have hhead := riesz_head_le hR hCD hCL hCP hxA.1 hV hh_nn hh_supp hh_int
      exact exists_good_scale_of_tail_gt hR hν hCD hCL hCP ht hxA.1 hV
        hh_nn hh_supp hh_int hH_pos (N := N) (by linarith)
    have hμA_real := measure_real_le_of_vitali_ball_cover hR hCD (by positivity) hV
      hh_nn hh_supp hh_int (show A ⊆ Metric.ball z R from fun _ hx ↦ hx.1) hgood
    have hdiv : μ.real A / μ.real (Metric.ball z R) ≤ 4 * C_D ^ 4 * C_P * (rStar / t) * H := by
      rw [div_le_iff₀ hV.1]
      have hH_mul : H * μ.real (Metric.ball z R) = ∫ y in Metric.ball z R, h y ∂μ := by
        simp only [H, setAverage_eq, smul_eq_mul]; field_simp [hV.1.ne']
      exact hμA_real.trans_eq (by rw [← hH_mul]; ring)
    refine hdiv.trans_eq ?_
    have hν1 : 0 < ν - 1 := by linarith
    have hexp : (rStar / t) * H = (4 * cLarge) ^ (1 / (ν - 1)) * (R * H / t) ^ (ν / (ν - 1)) := by
      have hsplit_rStar : rStar = (4 * cLarge) ^ (1 / (ν - 1)) *
          (R ^ ν) ^ (1 / (ν - 1)) * (H / t) ^ (1 / (ν - 1)) := by
        dsimp [rStar]
        rw [show 4 * cLarge * R ^ ν * H / t = (4 * cLarge * R ^ ν) * (H / t) by ring,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
      rw [hsplit_rStar, ← Real.rpow_mul hR.le, mul_one_div,
        show (4 * cLarge) ^ (1 / (ν - 1)) * R ^ (ν / (ν - 1)) *
            (H / t) ^ (1 / (ν - 1)) / t * H =
          (4 * cLarge) ^ (1 / (ν - 1)) * R ^ (ν / (ν - 1)) *
            ((H / t) ^ (1 / (ν - 1)) * (H / t) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add (div_pos hH_pos ht),
        show 1 / (ν - 1) + 1 = ν / (ν - 1) by field_simp [hν1.ne']; ring,
        show R * H / t = R * (H / t) by ring, Real.mul_rpow hR.le (by positivity)]; ring
    rw [mul_assoc (4 * C_D ^ 4 * C_P), hexp]; ring

/-- Weak-type `(1, ν / (ν - 1))` Sobolev estimate on `Metric.ball z R`: under local ball
positivity, volume doubling, relative volume lower bound of dimension `ν > 2`, and the local
`(1, 1)`-Poincaré inequality for `(u, h)`, every level `t > 0` satisfies the Lorentz weak-`L^p`
bound with constant `weakSobolevOneConst ν C_D C_L C_P`. -/
theorem weak_sobolev_one_of_doubling_poincare {μ : Measure X} {z : X} {R ν C_D C_L C_P : ℝ}
    (hR : 0 < R) (hν : 2 < ν) (hCD : 1 ≤ C_D) (hCL : 0 < C_L) (hCP : 0 < C_P)
    (hμR_pos : 0 < μ.real (Metric.ball z R)) (hμ6R_top : μ (Metric.ball z (6 * R)) ≠ ⊤)
    (hμ_pos : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R → 0 < μ.real (Metric.ball x r))
    (h_doub : ∀ x ∈ Metric.ball z (4 * R), ∀ r, 0 < r → r ≤ 2 * R →
      μ.real (Metric.ball x (2 * r)) ≤ C_D * μ.real (Metric.ball x r))
    (h_vol : ∀ x ∈ Metric.ball z (2 * R), ∀ r, 0 < r → r ≤ 2 * R →
      C_L * (r / R) ^ ν * μ.real (Metric.ball z R) ≤ μ.real (Metric.ball x r))
    {u h : X → ℝ} (hu_cont : Continuous u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_supp : ∀ x ∉ Metric.ball z R, u x = 0) (hu_int : IntegrableOn u (Metric.ball z R) μ)
    (hh_nonneg : ∀ x, 0 ≤ h x) (hh_supp : ∀ x ∉ Metric.ball z R, h x = 0)
    (hh_int : IntegrableOn h (Metric.ball z R) μ)
    (h_poinc : ∀ x ∈ Metric.ball z R, ∀ r, 0 < r → r ≤ 2 * R →
      ⨍ y in Metric.ball x r, |u y - ⨍ w in Metric.ball x r, u w ∂μ| ∂μ ≤
        C_P * r * ⨍ y in Metric.ball x (2 * r), h y ∂μ)
    {t : ℝ} (ht : 0 < t) :
    t * (μ.real {x ∈ Metric.ball z R | t < u x} / μ.real (Metric.ball z R)) ^ ((ν - 1) / ν) ≤
      weakSobolevOneConst ν C_D C_L C_P *
        (R * ⨍ y in Metric.ball z R, h y ∂μ + ⨍ y in Metric.ball z R, u y ∂μ) := by
  have hV : LocalVolHyp μ z R ν C_D C_L := ⟨hμR_pos, hμ6R_top, hμ_pos, h_doub, h_vol⟩
  set Uavg : ℝ := ⨍ y in Metric.ball z R, u y ∂μ
  set Havg : ℝ := ⨍ y in Metric.ball z R, h y ∂μ
  set Shead : ℝ := C_D * C_P * (3 + 1 / (2 * C_L)) * R * Havg
  have hU_nn : 0 ≤ Uavg := setAverage_nonneg_of_nonneg measurableSet_ball hu_nonneg
  have hH_nn : 0 ≤ Havg := setAverage_nonneg_of_nonneg measurableSet_ball hh_nonneg
  have hμR_top : μ (Metric.ball z R) ≠ ⊤ := (measure_ball_ne_zero_and_ne_top hμR_pos).2
  have hfrac_le1 : μ.real {x ∈ Metric.ball z R | t < u x} / μ.real (Metric.ball z R) ≤ 1 :=
    (div_le_one hμR_pos).mpr (measure_real_ball_le_of_subset (fun _ hx ↦ hx.1) hμR_top)
  have hfrac_nn : 0 ≤ μ.real {x ∈ Metric.ball z R | t < u x} / μ.real (Metric.ball z R) :=
    div_nonneg measureReal_nonneg hμR_pos.le
  have hexp_nn : 0 ≤ (ν - 1) / ν := div_nonneg (by linarith) (by linarith)
  rcases le_or_gt t (2 * Uavg + 4 * Shead) with ht_small | ht_big
  · have h1 : t * (μ.real {x ∈ Metric.ball z R | t < u x} /
        μ.real (Metric.ball z R)) ^ ((ν - 1) / ν) ≤ t := by
      nlinarith [Real.rpow_le_one hfrac_nn hfrac_le1 hexp_nn]
    have hc1 : (2 : ℝ) ≤ weakSobolevOneConst ν C_D C_L C_P := le_max_left _ _
    have hc2 : 4 * C_D * C_P * (3 + 1 / (2 * C_L)) ≤ weakSobolevOneConst ν C_D C_L C_P :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h4S : 4 * Shead ≤ weakSobolevOneConst ν C_D C_L C_P * (R * Havg) := by
      dsimp [Shead]
      rw [show 4 * (C_D * C_P * (3 + 1 / (2 * C_L)) * R * Havg) =
          (4 * C_D * C_P * (3 + 1 / (2 * C_L))) * (R * Havg) by ring]
      exact mul_le_mul_of_nonneg_right hc2 (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hc1 hU_nn]
  · have hShead_nn : 0 ≤ Shead := by dsimp [Shead]; positivity
    have hsub : {x ∈ Metric.ball z R | t < u x} ⊆
        {x ∈ Metric.ball z R | t / 2 < |u x - ⨍ y in Metric.ball x (2 * R), u y ∂μ|} :=
      fun x hx ↦ ⟨hx.1, (show t / 2 < u x - ⨍ y in Metric.ball x (2 * R), u y ∂μ by
        linarith [hx.2, setAverage_ball_two_mul_le hx.1 hμR_pos hμ6R_top
          hu_nonneg hu_supp hu_int]).trans_le (le_abs_self _)⟩
    have hosc := measure_real_oscillation_gt_le hR hν hCD hCL hCP (half_pos ht)
      hμR_pos hμ6R_top hμ_pos h_doub h_vol hu_cont hu_int hu_supp hh_nonneg hh_supp hh_int h_poinc
      (by linarith)
    set cLarge : ℝ := C_D * C_P / (2 * C_L * (1 - (2 : ℝ) ^ (1 - ν)))
    have hcLarge_pos : 0 < cLarge := div_pos (mul_pos (by linarith) hCP)
      (mul_pos (by positivity)
        (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))))
    have hmeas_le := (div_le_div_of_nonneg_right
      (measure_real_ball_le_of_subset hsub (ne_top_of_le_ne_top hμR_top
        (measure_mono fun _ hx ↦ hx.1))) hμR_pos.le).trans hosc
    have hpow := Real.rpow_le_rpow hfrac_nn hmeas_le hexp_nn
    have hν1 : 0 < ν - 1 := by linarith
    have hν0 : 0 < ν := by linarith
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show (1 / (ν - 1)) * ((ν - 1) / ν) = 1 / ν by field_simp [hν1.ne', hν0.ne'],
      show (ν / (ν - 1)) * ((ν - 1) / ν) = 1 by field_simp [hν1.ne', hν0.ne'],
      Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow ht.le
    rw [show t * ((4 * C_D ^ 4 * C_P) ^ ((ν - 1) / ν) * (4 * cLarge) ^ (1 / ν) *
          (R * Havg / (t / 2))) =
        (2 * (4 * C_D ^ 4 * C_P) ^ ((ν - 1) / ν) * (4 * cLarge) ^ (1 / ν)) * (R * Havg) by
      field_simp [ht.ne']] at hmul
    have hc3 : 2 * (4 * C_D ^ 4 * C_P) ^ ((ν - 1) / ν) * (4 * cLarge) ^ (1 / ν) ≤
        weakSobolevOneConst ν C_D C_L C_P := (le_max_right _ _).trans (le_max_right _ _)
    exact hmul.trans ((mul_le_mul_of_nonneg_right hc3 (by positivity)).trans
      (by nlinarith [weakSobolevOneConst_pos ν C_D C_L C_P]))

end WeakSobolev


end MeasureTheory
