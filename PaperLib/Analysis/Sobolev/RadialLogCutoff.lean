/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Logarithmic Radial Capacity Cutoff

Develops the general two-radius piecewise-logarithmic radial cutoff `logCutoff r₀ r₁ r` vanishing
on `r ≤ r₀`, transitioning via `log (r / r₀) / log (r₁ / r₀)` on `(r₀, r₁)`, and equal to `1`
on `r ≥ r₁` (`0 < r₀ < r₁`), together with its global continuity, Lipschitz constant, pointwise
derivative on `(r₀, r₁)`, exact radial Dirichlet energy `(log (r₁ / r₀))⁻¹`, and vanishing-energy
limit as `r₁ / r₀ → ∞`.

## Main declarations

* `PaperLib.Analysis.Sobolev.logCutoff`, `PaperLib.Analysis.Sobolev.logCutoff_def`.
* `PaperLib.Analysis.Sobolev.logCutoff_eq_zero_of_le`,
  `PaperLib.Analysis.Sobolev.logCutoff_eq_one_of_le`,
  `PaperLib.Analysis.Sobolev.logCutoff_nonneg`,
  `PaperLib.Analysis.Sobolev.logCutoff_le_one`,
  `PaperLib.Analysis.Sobolev.continuous_logCutoff`,
  `PaperLib.Analysis.Sobolev.tendsto_logCutoff_one_of_tendsto_zero`,
  `PaperLib.Analysis.Sobolev.tendsto_logCutoff_one_right_one`,
  `PaperLib.Analysis.Sobolev.hasDerivAt_logCutoff`,
  `PaperLib.Analysis.Sobolev.lipschitzWith_logCutoff`,
  `PaperLib.Analysis.Sobolev.integral_logCutoff_deriv_sq_mul_r`,
  `PaperLib.Analysis.Sobolev.tendsto_integral_logCutoff_deriv_sq_mul_r`,
  `PaperLib.Analysis.Sobolev.tendsto_integral_logCutoff_inv_one_deriv_sq_mul_r`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace PaperLib.Analysis.Sobolev

/-- Piecewise-logarithmic radial cutoff vanishing on `r ≤ r₀`, transitioning via
`log (r / r₀) / log (r₁ / r₀)` on `(r₀, r₁)`, and equal to `1` on `r ≥ r₁`. -/
def logCutoff (r₀ r₁ r : ℝ) : ℝ :=
  if r ≤ r₀ then 0
  else if r < r₁ then Real.log (r / r₀) / Real.log (r₁ / r₀)
  else 1

/-- Definitional expansion of `logCutoff`. -/
theorem logCutoff_def (r₀ r₁ r : ℝ) :
    logCutoff r₀ r₁ r =
      if r ≤ r₀ then 0
      else if r < r₁ then Real.log (r / r₀) / Real.log (r₁ / r₀)
      else 1 :=
  (rfl)

private lemma log_div_pos {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) :
    0 < Real.log (r₁ / r₀) :=
  Real.log_pos ((one_lt_div hr₀).mpr hr₀₁)

/-- `logCutoff r₀ r₁ r = 0` for `r ≤ r₀`. -/
theorem logCutoff_eq_zero_of_le (r₀ r₁ : ℝ) {r : ℝ} (hr : r ≤ r₀) :
    logCutoff r₀ r₁ r = 0 := by
  rw [logCutoff_def, ite_eq_left hr]

/-- `logCutoff r₀ r₁ r = 1` for `r₀ < r₁` and `r₁ ≤ r`. -/
theorem logCutoff_eq_one_of_le {r₀ r₁ : ℝ} (hr₀₁ : r₀ < r₁) {r : ℝ} (hr : r₁ ≤ r) :
    logCutoff r₀ r₁ r = 1 := by
  have h1 : ¬ r ≤ r₀ := not_le.mpr (lt_of_lt_of_le hr₀₁ hr)
  rw [logCutoff_def, ite_eq_right h1, ite_eq_right (not_lt.mpr hr)]

/-- `0 ≤ logCutoff r₀ r₁ r` for `0 < r₀ < r₁` and every `r : ℝ`. -/
theorem logCutoff_nonneg {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (r : ℝ) :
    0 ≤ logCutoff r₀ r₁ r := by
  rw [logCutoff_def]
  split_ifs with h1 h2
  · exact le_rfl
  · have hge1 : 1 ≤ r / r₀ := (one_le_div hr₀).mpr (not_le.mp h1).le
    exact div_nonneg (Real.log_nonneg hge1) (log_div_pos hr₀ hr₀₁).le
  · exact zero_le_one

/-- `logCutoff r₀ r₁ r ≤ 1` for `0 < r₀ < r₁` and every `r : ℝ`. -/
theorem logCutoff_le_one {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (r : ℝ) :
    logCutoff r₀ r₁ r ≤ 1 := by
  rw [logCutoff_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · have hrpos : 0 < r := lt_trans hr₀ (not_le.mp h1)
    have hle : r / r₀ ≤ r₁ / r₀ := div_le_div_of_nonneg_right h2.le hr₀.le
    exact (div_le_one (log_div_pos hr₀ hr₀₁)).mpr (Real.log_le_log (div_pos hrpos hr₀) hle)
  · exact le_rfl

private lemma logCutoff_eq_clamp {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) (r : ℝ) :
    logCutoff r₀ r₁ r =
      Real.log (max r₀ (min r₁ r) / r₀) / Real.log (r₁ / r₀) := by
  rw [logCutoff_def]
  split_ifs with h1 h2
  · rw [min_eq_right (le_trans h1 hr₀₁.le), max_eq_left h1,
      div_self hr₀.ne', Real.log_one, zero_div]
  · rw [min_eq_right h2.le, max_eq_right (not_le.mp h1).le]
  · rw [min_eq_left (not_lt.mp h2), max_eq_right hr₀₁.le,
      div_self (log_div_pos hr₀ hr₀₁).ne']

/-- `logCutoff r₀ r₁` is continuous on `ℝ` for `0 < r₀ < r₁`. -/
@[fun_prop]
theorem continuous_logCutoff {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) :
    Continuous (logCutoff r₀ r₁) := by
  rw [funext (logCutoff_eq_clamp hr₀ hr₀₁)]
  refine Continuous.div_const (Continuous.log (((continuous_const.max
    (continuous_const.min continuous_id)).div_const r₀)) fun _ ↦ ?_) _
  exact (div_pos (lt_of_lt_of_le hr₀ (le_max_left _ _)) hr₀).ne'

/-- Pointwise convergence of `logCutoff (r₀ n) (r₁ n) r` to `1` when `r₁ n → 0` and eventually
`r₀ n < r₁ n`. -/
theorem tendsto_logCutoff_one_of_tendsto_zero {r₀ r₁ : ℕ → ℝ}
    (hr₀₁ : ∀ᶠ n in atTop, r₀ n < r₁ n) (hr₁ : Tendsto r₁ atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ logCutoff (r₀ n) (r₁ n) r) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hr₀₁, hr₁.eventually (Iio_mem_nhds hr)] with n h01 hlt
  exact (logCutoff_eq_one_of_le h01 hlt.le).symm

/-- Pointwise convergence of `logCutoff (r₀ n) 1 r` to `1` when `0 < r₀ n → 0` (covering the
standard capacity cutoff `[n⁻¹, 1]`). -/
theorem tendsto_logCutoff_one_right_one {r₀ : ℕ → ℝ} (hr₀_pos : ∀ᶠ n in atTop, 0 < r₀ n)
    (hr₀ : Tendsto r₀ atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ logCutoff (r₀ n) 1 r) atTop (𝓝 1) := by
  by_cases hr1 : 1 ≤ r
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr₀.eventually (Iio_mem_nhds one_pos)] with n hn
    exact (logCutoff_eq_one_of_le hn hr1).symm
  · have hlt1 : r < 1 := not_le.mp hr1
    have hlog_inv : Tendsto (fun n ↦ (Real.log (1 / r₀ n))⁻¹) atTop (𝓝 0) := by
      have hdiv_gt : Tendsto r₀ atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hr₀, hr₀_pos⟩
      have hdiv : Tendsto (fun n ↦ 1 / r₀ n) atTop atTop :=
        (Tendsto.inv_tendsto_nhdsGT_zero hdiv_gt).congr (fun n ↦ (one_div (r₀ n)).symm)
      exact (Real.tendsto_log_atTop.comp hdiv).inv_tendsto_atTop
    have hlim : Tendsto (fun n ↦ (1 : ℝ) + Real.log r / Real.log (1 / r₀ n)) atTop (𝓝 1) := by
      have h := tendsto_const_nhds (x := (1 : ℝ)) |>.add
        ((tendsto_const_nhds (x := Real.log r)).mul hlog_inv)
      simpa [div_eq_mul_inv, add_zero] using h
    refine hlim.congr' ?_
    filter_upwards [hr₀_pos, hr₀.eventually (Iio_mem_nhds (lt_min hr one_pos))] with n hpos hlt
    have hlt_r : r₀ n < r := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt_1 : r₀ n < 1 := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [logCutoff_def, ite_eq_right (not_le.mpr hlt_r), ite_eq_left hlt1,
      Real.log_div hr.ne' hpos.ne', Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub]
    have hlog_ne : Real.log (r₀ n) ≠ 0 := (Real.log_neg hpos hlt_1).ne
    field_simp [hlog_ne]
    ring

private lemma hasDerivAt_log_ratio {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ Real.log (t / r₀) / Real.log (r₁ / r₀))
      (r * Real.log (r₁ / r₀))⁻¹ r := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / r₀) r₀⁻¹ r := by
    simpa using (hasDerivAt_id r).div_const r₀
  have hd : HasDerivAt (fun t : ℝ ↦ Real.log (t / r₀)) r⁻¹ r :=
    (hdiv.log (div_pos hr hr₀).ne').congr_deriv (by field_simp [hr₀.ne', hr.ne'])
  exact (hd.div_const (Real.log (r₁ / r₀))).congr_deriv (by rw [div_eq_mul_inv, mul_inv])

/-- Exact derivative of `logCutoff r₀ r₁` on `(r₀, r₁)` for `0 < r₀ < r₁`. -/
theorem hasDerivAt_logCutoff {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (_hr₀₁ : r₀ < r₁) {r : ℝ}
    (hr : r ∈ Set.Ioo r₀ r₁) :
    HasDerivAt (logCutoff r₀ r₁) (r * Real.log (r₁ / r₀))⁻¹ r := by
  refine (hasDerivAt_log_ratio hr₀ (lt_trans hr₀ hr.1)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
  rw [logCutoff_def, ite_eq_right (not_le.mpr ht.1), ite_eq_left ht.2]

/-- `logCutoff r₀ r₁` is globally Lipschitz on `ℝ` with constant `(r₀ * log (r₁ / r₀))⁻¹` for
`0 < r₀ < r₁`. -/
theorem lipschitzWith_logCutoff {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) :
    LipschitzWith ⟨(r₀ * Real.log (r₁ / r₀))⁻¹,
      inv_nonneg.mpr (mul_nonneg hr₀.le (Real.log_pos ((one_lt_div hr₀).mpr hr₀₁)).le)⟩
      (logCutoff r₀ r₁) := by
  have hlog_pos : 0 < Real.log (r₁ / r₀) := log_div_pos hr₀ hr₀₁
  set K : ℝ≥0 := ⟨(r₀ * Real.log (r₁ / r₀))⁻¹, inv_nonneg.mpr (mul_nonneg hr₀.le hlog_pos.le)⟩
  have hlip_aux : LipschitzOnWith K (fun r : ℝ ↦ Real.log (r / r₀) / Real.log (r₁ / r₀))
      (Set.Icc r₀ r₁) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun r ↦ (r * Real.log (r₁ / r₀))⁻¹)
      (fun r hr ↦ (hasDerivAt_log_ratio hr₀ (lt_of_lt_of_le hr₀ hr.1)).hasDerivWithinAt)
      (fun r hr ↦ ?_)
    have hrpos : 0 < r := lt_of_lt_of_le hr₀ hr.1
    rw [← NNReal.coe_le_coe, coe_nnNorm,
      Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg hrpos.le hlog_pos.le))]
    change (r * Real.log (r₁ / r₀))⁻¹ ≤ (r₀ * Real.log (r₁ / r₀))⁻¹
    exact inv_anti₀ (mul_pos hr₀ hlog_pos) (mul_le_mul_of_nonneg_right hr.1 hlog_pos.le)
  have hclamp_mem : ∀ r : ℝ, max r₀ (min r₁ r) ∈ Set.Icc r₀ r₁ :=
    fun r ↦ ⟨le_max_left _ _, max_le hr₀₁.le (min_le_left _ _)⟩
  have hclamp_lip : LipschitzWith 1 (fun r : ℝ ↦ max r₀ (min r₁ r)) := by
    intro x y
    simp only [ENNReal.coe_one, one_mul, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Real.dist_eq]
    have hmin_eq : ∀ u : ℝ, min r₁ u = -max (-u) (-r₁) := fun u ↦ by
      rw [max_comm, max_neg_neg, neg_neg]
    calc |max r₀ (min r₁ x) - max r₀ (min r₁ y)|
        = |max (min r₁ x) r₀ - max (min r₁ y) r₀| := by rw [max_comm, max_comm r₀]
      _ ≤ |min r₁ x - min r₁ y| := abs_max_sub_max_le_abs _ _ _
      _ = |max (-x) (-r₁) - max (-y) (-r₁)| := by
          rw [hmin_eq x, hmin_eq y, ← abs_neg]; congr 1; ring
      _ ≤ |-x - -y| := abs_max_sub_max_le_abs _ _ _
      _ = |x - y| := by rw [← abs_neg (x - y)]; congr 1; ring
  intro x y
  rw [logCutoff_eq_clamp hr₀ hr₀₁ x, logCutoff_eq_clamp hr₀ hr₀₁ y]
  calc edist _ _
      ≤ (K : ℝ≥0∞) * edist (max r₀ (min r₁ x)) (max r₀ (min r₁ y)) :=
        hlip_aux (hclamp_mem x) (hclamp_mem y)
    _ ≤ (K : ℝ≥0∞) * (1 * edist x y) := by
        gcongr
        simpa using hclamp_lip x y
    _ = (K : ℝ≥0∞) * edist x y := by rw [one_mul]

/-- **Exact radial Dirichlet energy** of `logCutoff r₀ r₁` for `0 < r₀ < r₁`:
`∫ r in Ioo r₀ r₁, (r * log (r₁ / r₀))⁻¹ ^ 2 * r = (log (r₁ / r₀))⁻¹`. -/
theorem integral_logCutoff_deriv_sq_mul_r {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₀₁ : r₀ < r₁) :
    ∫ r in Set.Ioo r₀ r₁, (r * Real.log (r₁ / r₀))⁻¹ ^ 2 * r = (Real.log (r₁ / r₀))⁻¹ := by
  have hlog_pos : 0 < Real.log (r₁ / r₀) := log_div_pos hr₀ hr₀₁
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr₀₁.le]
  have hcongr : ∫ r in r₀..r₁, (r * Real.log (r₁ / r₀))⁻¹ ^ 2 * r =
      ((Real.log (r₁ / r₀)) ^ 2)⁻¹ * ∫ r in r₀..r₁, r⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hr₀₁.le] at hr
    have hrpos : 0 < r := lt_of_lt_of_le hr₀ hr.1
    field_simp [hrpos.ne', hlog_pos.ne']
  rw [hcongr]
  have h0_notMem : (0 : ℝ) ∉ Set.uIcc r₀ r₁ := by
    rw [Set.uIcc_of_le hr₀₁.le]
    intro h0
    linarith [h0.1]
  rw [integral_inv h0_notMem]
  field_simp [hlog_pos.ne']

/-- The radial Dirichlet energy `(log (r₁ n / r₀ n))⁻¹` of `logCutoff (r₀ n) (r₁ n)` tends to `0`
whenever `r₁ n / r₀ n → ∞`. -/
theorem tendsto_integral_logCutoff_deriv_sq_mul_r {r₀ r₁ : ℕ → ℝ}
    (hr₀ : ∀ᶠ n in atTop, 0 < r₀ n) (hr₀₁ : ∀ᶠ n in atTop, r₀ n < r₁ n)
    (hrat : Tendsto (fun n ↦ r₁ n / r₀ n) atTop atTop) :
    Tendsto
      (fun n : ℕ ↦ ∫ r in Set.Ioo (r₀ n) (r₁ n),
        (r * Real.log (r₁ n / r₀ n))⁻¹ ^ 2 * r)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (Real.log (r₁ n / r₀ n))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp hrat).inv_tendsto_atTop
  refine hlim.congr' ?_
  filter_upwards [hr₀, hr₀₁] with n hn0 hn01
  exact (integral_logCutoff_deriv_sq_mul_r hn0 hn01).symm

/-- Specialized Dirichlet energy limit for the annulus `(n⁻¹, 1)` (`r₀ n = n⁻¹`, `r₁ n = 1`). -/
theorem tendsto_integral_logCutoff_inv_one_deriv_sq_mul_r :
    Tendsto
      (fun n : ℕ ↦ ∫ r in Set.Ioo (1 / (n : ℝ)) 1,
        (r * Real.log (1 / (1 / (n : ℝ))))⁻¹ ^ 2 * r)
      atTop (𝓝 0) := by
  refine tendsto_integral_logCutoff_deriv_sq_mul_r
    (by filter_upwards [eventually_ge_atTop 2] with n hn; positivity)
    (by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      exact (div_lt_one (by linarith)).mpr hn1)
    ?_
  refine (tendsto_natCast_atTop_atTop (R := ℝ)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]

end PaperLib.Analysis.Sobolev
