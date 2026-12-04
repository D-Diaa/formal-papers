/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Probability.Distributions.Logistic.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Logistic.Moments
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Distributions.Uniform.Support
import TauCeti.Probability.Quantile.Map

/-!
# The Symmetric Tukey-λ Distribution

This module develops the one-parameter symmetric Tukey-λ quantile family
`ProbabilityTheory.tukeyLambdaQuantile lam` and its associated Borel probability law
`ProbabilityTheory.tukeyLambdaMeasure lam` on `ℝ`, defined as the pushforward of the standard
uniform measure `TauCeti.Probability.uniformMeasure 0 1` under `tukeyLambdaQuantile lam`.

Indexed by a real shape parameter `lam : ℝ`, the family interpolates continuously through the
logit limit `p ↦ log (p / (1 - p))` at `lam = 0` between laws supported on the whole real line
(`lam ≤ 0`) and compactly supported laws on `[-1 / lam, 1 / lam]` (`0 < lam`), recovering the
standard logistic distribution at `lam = 0` and centered uniform distributions at `lam = 1` and
`lam = 2`.

## Main declarations

* `ProbabilityTheory.tukeyLambdaQuantile`: the Tukey-λ quantile function, with unfolding and
  symmetry/special-shape lemmas `tukeyLambdaQuantile_def`, `tukeyLambdaQuantile_zero_shape`,
  `tukeyLambdaQuantile_of_ne_zero`, `tukeyLambdaQuantile_half`, `tukeyLambdaQuantile_one_sub`,
  `tukeyLambdaQuantile_neg_shape`, `tukeyLambdaQuantile_one`, `tukeyLambdaQuantile_two`, and
  `tukeyLambdaQuantile_neg_one`.
* `ProbabilityTheory.hasDerivAt_tukeyLambdaQuantile`,
  `ProbabilityTheory.deriv_tukeyLambdaQuantile`,
  `ProbabilityTheory.deriv_tukeyLambdaQuantile_pos`,
  `ProbabilityTheory.continuousOn_tukeyLambdaQuantile`,
  `ProbabilityTheory.strictMonoOn_tukeyLambdaQuantile`,
  `ProbabilityTheory.measurable_tukeyLambdaQuantile`,
  `ProbabilityTheory.tendsto_tukeyLambdaQuantile_nhds_zero`,
  `ProbabilityTheory.tendsto_tukeyLambdaQuantile_nhdsGT_zero_of_pos`,
  `ProbabilityTheory.tendsto_tukeyLambdaQuantile_nhdsLT_one_of_pos`,
  `ProbabilityTheory.tendsto_tukeyLambdaQuantile_nhdsGT_zero_of_nonpos`,
  `ProbabilityTheory.tendsto_tukeyLambdaQuantile_nhdsLT_one_of_nonpos`,
  `ProbabilityTheory.image_tukeyLambdaQuantile_Ioo_of_pos`, and
  `ProbabilityTheory.image_tukeyLambdaQuantile_Ioo_of_nonpos`: regularity, quantile-density
  positivity, continuity in the shape parameter at `0`, endpoint limits, and image dichotomy on
  `Set.Ioo 0 1`.
* `ProbabilityTheory.tukeyLambdaMeasure`: the Tukey-λ probability law on `ℝ`, with
  `tukeyLambdaMeasure_def`, `isProbabilityMeasure_tukeyLambdaMeasure`,
  `nullSingletonClass_tukeyLambdaMeasure`, `map_neg_tukeyLambdaMeasure`,
  `isNegInvariant_tukeyLambdaMeasure`, `quantile_tukeyLambdaMeasure`,
  `cdf_tukeyLambdaMeasure_tukeyLambdaQuantile`, `continuous_cdf_tukeyLambdaMeasure`, and
  `cdf_tukeyLambdaMeasure_zero`.
* `ProbabilityTheory.support_tukeyLambdaMeasure_of_pos`,
  `ProbabilityTheory.support_tukeyLambdaMeasure_of_nonpos`,
  `ProbabilityTheory.support_tukeyLambdaMeasure`, and
  `ProbabilityTheory.isBounded_support_tukeyLambdaMeasure_iff`: topological support phase
  transition at `lam = 0`.
* `ProbabilityTheory.tukeyLambdaMeasure_zero`, `ProbabilityTheory.tukeyLambdaMeasure_one`,
  `ProbabilityTheory.tukeyLambdaMeasure_two`,
  `ProbabilityTheory.integrable_id_tukeyLambdaMeasure_iff`,
  `ProbabilityTheory.integral_id_tukeyLambdaMeasure`,
  `ProbabilityTheory.tukeyLambdaMeasure_injective`,
  `ProbabilityTheory.tukeyLambdaMeasure_inj`, and
  `ProbabilityTheory.tukeyLambdaMeasure_one_ne_zero`: classical logistic/uniform specializations,
  first-moment threshold `lam > -1` with zero mean, and global shape identifiability.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. The Tukey-λ quantile function and algebraic identities -/

/-- The quantile function of the symmetric Tukey-λ distribution with shape parameter `lam` at
probability level `p`, equal on `(0, 1)` to `(p ^ lam - (1 - p) ^ lam) / lam` when `lam ≠ 0` and
to the standard logit `Real.log (p / (1 - p))` when `lam = 0`. -/
noncomputable def tukeyLambdaQuantile (lam p : ℝ) : ℝ :=
  if lam = 0 then Real.log (p / (1 - p)) else (p ^ lam - (1 - p) ^ lam) / lam

/-- Definitional unfolding of `tukeyLambdaQuantile`. -/
theorem tukeyLambdaQuantile_def (lam p : ℝ) :
    tukeyLambdaQuantile lam p =
      if lam = 0 then Real.log (p / (1 - p)) else (p ^ lam - (1 - p) ^ lam) / lam := by
  rfl

/-- At shape `lam = 0`, `tukeyLambdaQuantile` reduces to the logit `p ↦ log (p / (1 - p))`. -/
@[simp, grind =]
theorem tukeyLambdaQuantile_zero_shape (p : ℝ) :
    tukeyLambdaQuantile 0 p = Real.log (p / (1 - p)) := by
  simp [tukeyLambdaQuantile_def]

/-- For nonzero shape `lam ≠ 0`, `tukeyLambdaQuantile lam p` equals
`(p ^ lam - (1 - p) ^ lam) / lam`. -/
theorem tukeyLambdaQuantile_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (p : ℝ) :
    tukeyLambdaQuantile lam p = (p ^ lam - (1 - p) ^ lam) / lam := by
  simp [tukeyLambdaQuantile_def, hlam]

/-- At the median level `p = 2⁻¹`, the Tukey-λ quantile vanishes for every shape `lam`. -/
@[simp, grind =]
theorem tukeyLambdaQuantile_half (lam : ℝ) :
    tukeyLambdaQuantile lam 2⁻¹ = 0 := by
  rw [tukeyLambdaQuantile_def]
  have hsub : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by ring
  rw [hsub]
  split_ifs
  · norm_num
  · ring

/-- Reflection antisymmetry of `tukeyLambdaQuantile` across `p = 1 / 2`. -/
theorem tukeyLambdaQuantile_one_sub (lam p : ℝ) :
    tukeyLambdaQuantile lam (1 - p) = -tukeyLambdaQuantile lam p := by
  rw [tukeyLambdaQuantile_def, tukeyLambdaQuantile_def, sub_sub_cancel]
  split_ifs
  · rw [← inv_div, Real.log_inv]
  · ring

/-- Sign-reflection identity in the shape parameter on `Set.Ioo 0 1`:
`tukeyLambdaQuantile (-lam) p = (p * (1 - p)) ^ (-lam) * tukeyLambdaQuantile lam p`. -/
theorem tukeyLambdaQuantile_neg_shape (lam : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    tukeyLambdaQuantile (-lam) p = (p * (1 - p)) ^ (-lam) * tukeyLambdaQuantile lam p := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp
  · have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    rw [tukeyLambdaQuantile_of_ne_zero (neg_ne_zero.mpr hlam),
      tukeyLambdaQuantile_of_ne_zero hlam, Real.mul_rpow hp.1.le h1p.le]
    have hp_cancel : p ^ (-lam) * p ^ lam = 1 := by
      rw [← Real.rpow_add hp.1, neg_add_cancel, Real.rpow_zero]
    have h1p_cancel : (1 - p) ^ (-lam) * (1 - p) ^ lam = 1 := by
      rw [← Real.rpow_add h1p, neg_add_cancel, Real.rpow_zero]
    calc
      (p ^ (-lam) - (1 - p) ^ (-lam)) / (-lam)
          = (p ^ (-lam) * ((1 - p) ^ (-lam) * (1 - p) ^ lam) -
              (p ^ (-lam) * p ^ lam) * (1 - p) ^ (-lam)) / (-lam) := by
            rw [hp_cancel, h1p_cancel, mul_one, one_mul]
      _ = p ^ (-lam) * (1 - p) ^ (-lam) * ((p ^ lam - (1 - p) ^ lam) / lam) := by
            field_simp
            ring

/-- At shape `lam = 1`, `tukeyLambdaQuantile 1 p = 2 * p - 1`. -/
@[simp]
theorem tukeyLambdaQuantile_one (p : ℝ) :
    tukeyLambdaQuantile 1 p = 2 * p - 1 := by
  rw [tukeyLambdaQuantile_of_ne_zero one_ne_zero, Real.rpow_one, Real.rpow_one]
  ring

/-- At shape `lam = 2`, `tukeyLambdaQuantile 2 p = p - 1 / 2`. -/
@[simp]
theorem tukeyLambdaQuantile_two (p : ℝ) :
    tukeyLambdaQuantile 2 p = p - 1 / 2 := by
  rw [tukeyLambdaQuantile_of_ne_zero two_ne_zero, Real.rpow_two, Real.rpow_two]
  ring

/-- At shape `lam = -1`, `tukeyLambdaQuantile (-1) p = (1 - p)⁻¹ - p⁻¹`. -/
@[simp]
theorem tukeyLambdaQuantile_neg_one (p : ℝ) :
    tukeyLambdaQuantile (-1) p = (1 - p)⁻¹ - p⁻¹ := by
  rw [tukeyLambdaQuantile_of_ne_zero (neg_ne_zero.mpr one_ne_zero),
    Real.rpow_neg_one, Real.rpow_neg_one]
  ring

/-! ### 2. Regularity, derivative, shape continuity, endpoint limits, and image -/

/-- On `Set.Ioo 0 1`, `tukeyLambdaQuantile lam` has derivative
`p ^ (lam - 1) + (1 - p) ^ (lam - 1)` for every shape `lam : ℝ`. -/
theorem hasDerivAt_tukeyLambdaQuantile (lam : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    HasDerivAt (tukeyLambdaQuantile lam) (p ^ (lam - 1) + (1 - p) ^ (lam - 1)) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have h1sub : HasDerivAt (fun q : ℝ ↦ 1 - q) (0 - 1) p :=
    (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
  rcases eq_or_ne lam 0 with rfl | hlam
  · have heq : tukeyLambdaQuantile 0 =ᶠ[𝓝 p] fun q ↦ Real.log q - Real.log (1 - q) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
      rw [tukeyLambdaQuantile_zero_shape, Real.log_div hq.1.ne' (sub_pos.mpr hq.2).ne']
    have hd1 : HasDerivAt Real.log p⁻¹ p := Real.hasDerivAt_log hp.1.ne'
    have hd2 : HasDerivAt (fun q ↦ Real.log (1 - q)) ((0 - 1) / (1 - p)) p :=
      h1sub.log h1p.ne'
    have hd : HasDerivAt (fun q ↦ Real.log q - Real.log (1 - q))
        (p ^ ((0 : ℝ) - 1) + (1 - p) ^ ((0 : ℝ) - 1)) p := by
      convert hd1.fun_sub hd2 using 1
      rw [zero_sub, Real.rpow_neg_one, Real.rpow_neg_one]
      ring
    exact hd.congr_of_eventuallyEq heq
  · have hfun : tukeyLambdaQuantile lam = fun q ↦ (q ^ lam - (1 - q) ^ lam) / lam :=
      funext (tukeyLambdaQuantile_of_ne_zero hlam)
    rw [hfun]
    have hd1 : HasDerivAt (fun q : ℝ ↦ q ^ lam) (lam * p ^ (lam - 1)) p :=
      Real.hasDerivAt_rpow_const (Or.inl hp.1.ne')
    have hd2 : HasDerivAt (fun q : ℝ ↦ (1 - q) ^ lam)
        ((0 - 1) * lam * (1 - p) ^ (lam - 1)) p :=
      h1sub.rpow_const (p := lam) (Or.inl h1p.ne')
    convert (hd1.fun_sub hd2).div_const lam using 1
    field_simp
    ring

/-- Explicit formula for `deriv (tukeyLambdaQuantile lam) p` at any `p ∈ Set.Ioo 0 1`. -/
theorem deriv_tukeyLambdaQuantile (lam : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    deriv (tukeyLambdaQuantile lam) p = p ^ (lam - 1) + (1 - p) ^ (lam - 1) :=
  (hasDerivAt_tukeyLambdaQuantile lam hp).deriv

/-- The derivative of `tukeyLambdaQuantile lam` is strictly positive on `Set.Ioo 0 1`. -/
theorem deriv_tukeyLambdaQuantile_pos (lam : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    0 < deriv (tukeyLambdaQuantile lam) p := by
  rw [deriv_tukeyLambdaQuantile lam hp]
  exact add_pos (Real.rpow_pos_of_pos hp.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hp.2) _)

/-- `tukeyLambdaQuantile lam` is continuous on the open unit interval `Set.Ioo 0 1`. -/
theorem continuousOn_tukeyLambdaQuantile (lam : ℝ) :
    ContinuousOn (tukeyLambdaQuantile lam) (Ioo 0 1) :=
  fun _ hp ↦ (hasDerivAt_tukeyLambdaQuantile lam hp).continuousAt.continuousWithinAt

/-- `tukeyLambdaQuantile lam` is strictly increasing on the open unit interval `Set.Ioo 0 1`. -/
theorem strictMonoOn_tukeyLambdaQuantile (lam : ℝ) :
    StrictMonoOn (tukeyLambdaQuantile lam) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (continuousOn_tukeyLambdaQuantile lam) ?_
  rw [interior_Ioo]
  exact fun _ hp ↦ deriv_tukeyLambdaQuantile_pos lam hp

/-- `tukeyLambdaQuantile lam` is Borel measurable for every shape parameter `lam`. -/
@[fun_prop]
theorem measurable_tukeyLambdaQuantile (lam : ℝ) :
    Measurable (tukeyLambdaQuantile lam) := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · rw [funext tukeyLambdaQuantile_zero_shape]
    fun_prop
  · rw [funext (tukeyLambdaQuantile_of_ne_zero hlam)]
    fun_prop

/-- Continuity of `tukeyLambdaQuantile` in the shape parameter at `lam = 0` for every interior
probability level `p ∈ Set.Ioo 0 1`. -/
theorem tendsto_tukeyLambdaQuantile_nhds_zero {p : ℝ} (hp : p ∈ Ioo 0 1) :
    Tendsto (fun lam : ℝ ↦ tukeyLambdaQuantile lam p) (𝓝 0) (𝓝 (tukeyLambdaQuantile 0 p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hd1 : HasDerivAt (fun lam : ℝ ↦ p ^ lam) (Real.log p) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_rpow hp.1
  have hd2 : HasDerivAt (fun lam : ℝ ↦ (1 - p) ^ lam) (Real.log (1 - p)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_rpow h1p
  have hderiv : HasDerivAt (fun lam : ℝ ↦ p ^ lam - (1 - p) ^ lam)
      (tukeyLambdaQuantile 0 p) 0 := by
    rw [tukeyLambdaQuantile_zero_shape, Real.log_div hp.1.ne' h1p.ne']
    exact hd1.sub hd2
  have hslope : Tendsto (fun lam : ℝ ↦ (p ^ lam - (1 - p) ^ lam) / lam)
      (𝓝[≠] 0) (𝓝 (tukeyLambdaQuantile 0 p)) := by
    simpa [div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hderiv)
  have hwithin : ContinuousWithinAt (fun lam : ℝ ↦ tukeyLambdaQuantile lam p) {0}ᶜ 0 := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (tukeyLambdaQuantile_of_ne_zero hlam p).symm
  exact continuousWithinAt_compl_self.mp hwithin

private lemma continuous_tukeyLambdaQuantile_of_pos {lam : ℝ} (hlam : 0 < lam) :
    Continuous (tukeyLambdaQuantile lam) := by
  rw [funext (tukeyLambdaQuantile_of_ne_zero hlam.ne')]
  have hr : Continuous fun q : ℝ ↦ q ^ lam := Real.continuous_rpow_const hlam.le
  exact ((hr.sub (hr.comp (continuous_const.sub continuous_id))).div_const lam)

private lemma tukeyLambdaQuantile_zero_right_of_pos {lam : ℝ} (hlam : 0 < lam) :
    tukeyLambdaQuantile lam 0 = -1 / lam := by
  rw [tukeyLambdaQuantile_of_ne_zero hlam.ne', Real.zero_rpow hlam.ne', sub_zero, Real.one_rpow]
  ring

private lemma tukeyLambdaQuantile_one_right_of_pos {lam : ℝ} (hlam : 0 < lam) :
    tukeyLambdaQuantile lam 1 = 1 / lam := by
  rw [tukeyLambdaQuantile_of_ne_zero hlam.ne', sub_self, Real.zero_rpow hlam.ne', Real.one_rpow]
  ring

/-- For `0 < lam`, `tukeyLambdaQuantile lam p` tends to `-1 / lam` as `p → 0⁺`. -/
theorem tendsto_tukeyLambdaQuantile_nhdsGT_zero_of_pos {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (tukeyLambdaQuantile lam) (𝓝[>] 0) (𝓝 (-1 / lam)) := by
  rw [← tukeyLambdaQuantile_zero_right_of_pos hlam]
  exact (continuous_tukeyLambdaQuantile_of_pos hlam).continuousAt.continuousWithinAt

/-- For `0 < lam`, `tukeyLambdaQuantile lam p` tends to `1 / lam` as `p → 1⁻`. -/
theorem tendsto_tukeyLambdaQuantile_nhdsLT_one_of_pos {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (tukeyLambdaQuantile lam) (𝓝[<] 1) (𝓝 (1 / lam)) := by
  rw [← tukeyLambdaQuantile_one_right_of_pos hlam]
  exact (continuous_tukeyLambdaQuantile_of_pos hlam).continuousAt.continuousWithinAt

/-- For `lam ≤ 0`, `tukeyLambdaQuantile lam p` tends to `-∞` (`Filter.atBot`) as `p → 0⁺`. -/
theorem tendsto_tukeyLambdaQuantile_nhdsGT_zero_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    Tendsto (tukeyLambdaQuantile lam) (𝓝[>] 0) atBot := by
  rcases eq_or_lt_of_le hlam with rfl | hlam
  · have h1 : Tendsto (fun p : ℝ ↦ -Real.log (1 - p)) (𝓝[>] 0) (𝓝 (-Real.log (1 - 0))) := by
      refine ContinuousAt.continuousWithinAt ?_
      exact (((continuousAt_const.sub continuousAt_id).log (by norm_num)).neg)
    have hlim : Tendsto (fun p : ℝ ↦ Real.log p + -Real.log (1 - p)) (𝓝[>] 0) atBot :=
      Real.tendsto_log_nhdsGT_zero.atBot_add h1
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    rw [tukeyLambdaQuantile_zero_shape, Real.log_div hp.1.ne' (sub_pos.mpr hp.2).ne']
    ring
  · have hpow : Tendsto (fun p : ℝ ↦ p ^ lam) (𝓝[>] 0) atTop := by
      have hinv : Tendsto (fun p : ℝ ↦ p⁻¹ ^ (-lam)) (𝓝[>] 0) atTop :=
        (tendsto_rpow_atTop (neg_pos.mpr hlam)).comp tendsto_inv_nhdsGT_zero
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      rw [Real.inv_rpow hp.le, ← Real.rpow_neg hp.le, neg_neg]
    have hfirst : Tendsto (fun p : ℝ ↦ lam⁻¹ * p ^ lam) (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atTop_of_neg (inv_lt_zero.mpr hlam) hpow
    have hsecond : Tendsto (fun p : ℝ ↦ -(lam⁻¹ * (1 - p) ^ lam)) (𝓝[>] 0)
        (𝓝 (-(lam⁻¹ * (1 - (0 : ℝ)) ^ lam))) := by
      refine ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_const.mul
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))).neg
    have hlim : Tendsto (fun p : ℝ ↦ lam⁻¹ * p ^ lam + -(lam⁻¹ * (1 - p) ^ lam))
        (𝓝[>] 0) atBot :=
      hfirst.atBot_add hsecond
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p _
    rw [tukeyLambdaQuantile_of_ne_zero hlam.ne]
    ring

/-- For `lam ≤ 0`, `tukeyLambdaQuantile lam p` tends to `+∞` (`Filter.atTop`) as `p → 1⁻`. -/
theorem tendsto_tukeyLambdaQuantile_nhdsLT_one_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    Tendsto (tukeyLambdaQuantile lam) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[<] 1) (𝓝[>] 0) := by
    have hmap := (Filter.map_subLeft_nhdsLT (c := (1 : ℝ)) (a := 1)).le
    rwa [sub_self] at hmap
  have hneg : Tendsto (fun p : ℝ ↦ -tukeyLambdaQuantile lam (1 - p)) (𝓝[<] 1) atTop :=
    Filter.tendsto_neg_atTop_iff.mpr
      ((tendsto_tukeyLambdaQuantile_nhdsGT_zero_of_nonpos hlam).comp hsub)
  refine hneg.congr fun p ↦ ?_
  rw [tukeyLambdaQuantile_one_sub, neg_neg]

/-- For `0 < lam`, `tukeyLambdaQuantile lam` maps `Set.Ioo 0 1` bijectively onto
`Set.Ioo (-1 / lam) (1 / lam)`. -/
theorem image_tukeyLambdaQuantile_Ioo_of_pos {lam : ℝ} (hlam : 0 < lam) :
    tukeyLambdaQuantile lam '' Ioo 0 1 = Ioo (-1 / lam) (1 / lam) := by
  have hcont : ContinuousOn (tukeyLambdaQuantile lam) (Icc 0 1) :=
    (continuous_tukeyLambdaQuantile_of_pos hlam).continuousOn
  have hmono : StrictMonoOn (tukeyLambdaQuantile lam) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont ?_
    rw [interior_Icc]
    exact fun _ hp ↦ deriv_tukeyLambdaQuantile_pos lam hp
  rw [hcont.image_Ioo_of_strictMonoOn zero_le_one hmono,
    tukeyLambdaQuantile_zero_right_of_pos hlam, tukeyLambdaQuantile_one_right_of_pos hlam]

/-- For `lam ≤ 0`, `tukeyLambdaQuantile lam` maps `Set.Ioo 0 1` onto `Set.univ`. -/
theorem image_tukeyLambdaQuantile_Ioo_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    tukeyLambdaQuantile lam '' Ioo 0 1 = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ Ioo (0 : ℝ) 1, tukeyLambdaQuantile lam a ≤ y :=
    (((tendsto_tukeyLambdaQuantile_nhdsGT_zero_of_nonpos hlam).eventually
      (eventually_le_atBot y)).and (Ioo_mem_nhdsGT zero_lt_one)).exists.imp
      fun a ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  obtain ⟨b, hb, hyb⟩ : ∃ b ∈ Ioo (0 : ℝ) 1, y ≤ tukeyLambdaQuantile lam b :=
    (((tendsto_tukeyLambdaQuantile_nhdsLT_one_of_nonpos hlam).eventually
      (eventually_ge_atTop y)).and (Ioo_mem_nhdsLT zero_lt_one)).exists.imp
      fun b ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  exact (continuousOn_tukeyLambdaQuantile lam).surjOn_Icc ha hb ⟨hay, hyb⟩

/-! ### 3. The Tukey-λ probability measure, symmetry, quantile recovery, and support -/

/-- The symmetric Tukey-λ probability measure on `ℝ` with shape parameter `lam`, defined as the
pushforward of `TauCeti.Probability.uniformMeasure 0 1` under `tukeyLambdaQuantile lam`. -/
noncomputable def tukeyLambdaMeasure (lam : ℝ) : Measure ℝ :=
  (TauCeti.Probability.uniformMeasure 0 1).map (tukeyLambdaQuantile lam)

/-- Definitional unfolding of `tukeyLambdaMeasure`. -/
theorem tukeyLambdaMeasure_def (lam : ℝ) :
    tukeyLambdaMeasure lam =
      (TauCeti.Probability.uniformMeasure 0 1).map (tukeyLambdaQuantile lam) := by
  rfl

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ p ∂TauCeti.Probability.uniformMeasure 0 1, p ∈ Ioo (0 : ℝ) 1 := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  exact ae_restrict_mem measurableSet_Ioo

private lemma map_one_sub_uniformMeasure_zero_one :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun p : ℝ ↦ 1 - p) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  have hmeas : Measurable (fun p : ℝ ↦ 1 - p) := by fun_prop
  have hpre : (fun p : ℝ ↦ 1 - p) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext p
    simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [uniformMeasure_zero_one_eq_restrict_Ioo, ← hpre,
    ← Measure.restrict_map hmeas measurableSet_Ioo, Measure.map_sub_left_eq_self volume (1 : ℝ),
    hpre]

/-- For every shape `lam : ℝ`, `tukeyLambdaMeasure lam` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_tukeyLambdaMeasure (lam : ℝ) :
    IsProbabilityMeasure (tukeyLambdaMeasure lam) := by
  rw [tukeyLambdaMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_tukeyLambdaQuantile lam).aemeasurable).mpr inferInstance

/-- For every shape `lam : ℝ`, `tukeyLambdaMeasure lam` has null singletons (is atomless). -/
instance nullSingletonClass_tukeyLambdaMeasure (lam : ℝ) :
    NullSingletonClass (tukeyLambdaMeasure lam) := by
  refine ⟨fun y ↦ ?_⟩
  rw [tukeyLambdaMeasure_def, uniformMeasure_zero_one_eq_restrict_Ioo,
    Measure.map_apply (measurable_tukeyLambdaQuantile lam) (measurableSet_singleton y),
    Measure.restrict_apply' measurableSet_Ioo]
  have hsub : (tukeyLambdaQuantile lam ⁻¹' {y} ∩ Ioo 0 1).Subsingleton := by
    rintro p₁ ⟨hp₁y, hp₁⟩ p₂ ⟨hp₂y, hp₂⟩
    exact (strictMonoOn_tukeyLambdaQuantile lam).injOn hp₁ hp₂ (hp₁y.trans hp₂y.symm)
  exact hsub.measure_zero volume

/-- Reflection symmetry of `tukeyLambdaMeasure` about the origin. -/
theorem map_neg_tukeyLambdaMeasure (lam : ℝ) :
    (tukeyLambdaMeasure lam).map Neg.neg = tukeyLambdaMeasure lam := by
  rw [tukeyLambdaMeasure_def,
    Measure.map_map measurable_neg (measurable_tukeyLambdaQuantile lam)]
  have hcomp : Neg.neg ∘ tukeyLambdaQuantile lam =
      tukeyLambdaQuantile lam ∘ fun p : ℝ ↦ 1 - p := by
    ext p
    simp [tukeyLambdaQuantile_one_sub]
  rw [hcomp, ← Measure.map_map (measurable_tukeyLambdaQuantile lam) (by fun_prop),
    map_one_sub_uniformMeasure_zero_one]

/-- Every Tukey-λ measure is negation-invariant (`Measure.IsNegInvariant`). -/
instance isNegInvariant_tukeyLambdaMeasure (lam : ℝ) :
    (tukeyLambdaMeasure lam).IsNegInvariant :=
  ⟨by rw [Measure.neg_def, map_neg_tukeyLambdaMeasure]⟩

/-- The lower quantile function of `tukeyLambdaMeasure lam` recovers `tukeyLambdaQuantile lam` at
every interior probability level `p ∈ Set.Ioo 0 1`. -/
@[simp]
theorem quantile_tukeyLambdaMeasure (lam : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (tukeyLambdaMeasure lam).quantile p = tukeyLambdaQuantile lam p := by
  rw [tukeyLambdaMeasure_def,
    Measure.quantile_map_of_monotoneOn ordConnected_Ioo ae_mem_Ioo_uniformMeasure_zero_one
      (strictMonoOn_tukeyLambdaQuantile lam).monotoneOn (continuousOn_tukeyLambdaQuantile lam)
      hp.1 hp.2,
    TauCeti.Probability.quantile_uniformMeasure zero_lt_one hp]
  ring_nf

/-- Right-inverse identity between the cumulative distribution function of `tukeyLambdaMeasure lam`
and `tukeyLambdaQuantile lam` on `Set.Ioo 0 1`. -/
theorem cdf_tukeyLambdaMeasure_tukeyLambdaQuantile (lam : ℝ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    cdf (tukeyLambdaMeasure lam) (tukeyLambdaQuantile lam p) = p := by
  simpa only [quantile_tukeyLambdaMeasure lam hp] using
    Measure.cdf_quantile_of_noAtoms (tukeyLambdaMeasure lam) hp.1 hp.2

/-- The cumulative distribution function of `tukeyLambdaMeasure lam` is continuous on `ℝ`. -/
theorem continuous_cdf_tukeyLambdaMeasure (lam : ℝ) :
    Continuous (cdf (tukeyLambdaMeasure lam)) :=
  Measure.continuous_cdf_of_noAtoms (tukeyLambdaMeasure lam)

/-- By symmetry and atomlessness, the cumulative distribution function of `tukeyLambdaMeasure lam`
takes value `1 / 2` at `0`. -/
@[simp]
theorem cdf_tukeyLambdaMeasure_zero (lam : ℝ) :
    cdf (tukeyLambdaMeasure lam) 0 = 1 / 2 := by
  have h := cdf_tukeyLambdaMeasure_tukeyLambdaQuantile lam (p := 2⁻¹) ⟨by norm_num, by norm_num⟩
  rw [tukeyLambdaQuantile_half] at h
  linarith

private lemma image_Ioo_subset_support_tukeyLambdaMeasure (lam : ℝ) :
    tukeyLambdaQuantile lam '' Ioo 0 1 ⊆ (tukeyLambdaMeasure lam).support := by
  rintro _ ⟨p, hp, rfl⟩
  rw [tukeyLambdaMeasure_def]
  have hcontAt : ContinuousAt (tukeyLambdaQuantile lam) p :=
    (continuousOn_tukeyLambdaQuantile lam p hp).continuousAt (isOpen_Ioo.mem_nhds hp)
  have hmem : p ∈ (TauCeti.Probability.uniformMeasure 0 1).support := by
    rw [TauCeti.Probability.support_uniformMeasure zero_lt_one]
    exact ⟨hp.1.le, hp.2.le⟩
  exact Measure.mem_support_map_of_continuousAt
    (measurable_tukeyLambdaQuantile lam).aemeasurable hcontAt hmem

/-- For `0 < lam`, the topological support of `tukeyLambdaMeasure lam` is the compact symmetric
interval `Set.Icc (-1 / lam) (1 / lam)`. -/
theorem support_tukeyLambdaMeasure_of_pos {lam : ℝ} (hlam : 0 < lam) :
    (tukeyLambdaMeasure lam).support = Icc (-1 / lam) (1 / lam) := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_Icc
    rw [tukeyLambdaMeasure_def]
    exact (ae_map_iff (measurable_tukeyLambdaQuantile lam).aemeasurable
      isClosed_Icc.measurableSet).2 <| ae_mem_Ioo_uniformMeasure_zero_one.mono fun p hp ↦ by
      have himg : tukeyLambdaQuantile lam p ∈ Ioo (-1 / lam) (1 / lam) := by
        rw [← image_tukeyLambdaQuantile_Ioo_of_pos hlam]
        exact mem_image_of_mem _ hp
      exact ⟨himg.1.le, himg.2.le⟩
  · have hlt : -1 / lam < 1 / lam := by
      have hpos : 0 < 1 / lam := one_div_pos.mpr hlam
      rw [neg_div]
      linarith
    rw [← closure_Ioo hlt.ne, ← image_tukeyLambdaQuantile_Ioo_of_pos hlam]
    exact closure_minimal (image_Ioo_subset_support_tukeyLambdaMeasure lam)
      Measure.isClosed_support

/-- For `lam ≤ 0`, the topological support of `tukeyLambdaMeasure lam` is the whole real line. -/
theorem support_tukeyLambdaMeasure_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) :
    (tukeyLambdaMeasure lam).support = univ := by
  refine Subset.antisymm (subset_univ _) ?_
  rw [← image_tukeyLambdaQuantile_Ioo_of_nonpos hlam]
  exact image_Ioo_subset_support_tukeyLambdaMeasure lam

/-- Exact piecewise formula for the topological support of `tukeyLambdaMeasure lam`. -/
@[simp]
theorem support_tukeyLambdaMeasure (lam : ℝ) :
    (tukeyLambdaMeasure lam).support =
      if 0 < lam then Icc (-1 / lam) (1 / lam) else univ := by
  split_ifs with hlam
  · exact support_tukeyLambdaMeasure_of_pos hlam
  · exact support_tukeyLambdaMeasure_of_nonpos (le_of_not_gt hlam)

/-- The topological support of `tukeyLambdaMeasure lam` is bounded if and only if `0 < lam`. -/
theorem isBounded_support_tukeyLambdaMeasure_iff (lam : ℝ) :
    Bornology.IsBounded (tukeyLambdaMeasure lam).support ↔ 0 < lam := by
  rw [support_tukeyLambdaMeasure]
  split_ifs with hlam
  · exact iff_of_true (Metric.isBounded_Icc (-1 / lam) (1 / lam)) hlam
  · refine iff_of_false (fun h ↦ ?_) hlam
    obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp h
    have hmem : max C 0 + 1 ∈ Metric.closedBall (0 : ℝ) C := hC (mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right,
      Real.norm_of_nonneg (by positivity)] at hmem
    linarith [le_max_left C 0]

/-! ### 4. Classical special-case bridges, first moment threshold, and shape identifiability -/

/-- At `lam = 0`, `tukeyLambdaMeasure 0` equals the standard logistic measure
`TauCeti.Probability.logisticMeasure 0 1`. -/
@[simp]
theorem tukeyLambdaMeasure_zero :
    tukeyLambdaMeasure 0 = TauCeti.Probability.logisticMeasure 0 1 := by
  rw [tukeyLambdaMeasure_def, TauCeti.Probability.logisticMeasure_of_pos zero_lt_one]
  congr 1
  ext p
  simp

/-- At `lam = 1`, `tukeyLambdaMeasure 1` equals the centered uniform measure
`TauCeti.Probability.uniformMeasure (-1) 1`. -/
@[simp]
theorem tukeyLambdaMeasure_one :
    tukeyLambdaMeasure 1 = TauCeti.Probability.uniformMeasure (-1) 1 := by
  rw [tukeyLambdaMeasure_def,
    ← TauCeti.Probability.map_uniformMeasure_affine (a := -1) (b := 1) (by norm_num)]
  congr 1
  ext p
  rw [tukeyLambdaQuantile_one]
  ring

/-- At `lam = 2`, `tukeyLambdaMeasure 2` equals the centered uniform measure
`TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2)`. -/
@[simp]
theorem tukeyLambdaMeasure_two :
    tukeyLambdaMeasure 2 = TauCeti.Probability.uniformMeasure (-1 / 2) (1 / 2) := by
  rw [tukeyLambdaMeasure_def,
    ← TauCeti.Probability.map_uniformMeasure_affine (a := -1 / 2) (b := 1 / 2) (by norm_num)]
  congr 1
  ext p
  rw [tukeyLambdaQuantile_two]
  ring

/-- `id` is integrable with respect to `tukeyLambdaMeasure lam` if and only if `-1 < lam`. -/
theorem integrable_id_tukeyLambdaMeasure_iff (lam : ℝ) :
    Integrable id (tukeyLambdaMeasure lam) ↔ -1 < lam := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · rw [tukeyLambdaMeasure_zero]
    exact iff_of_true (TauCeti.Probability.integrable_id_logisticMeasure 0 1) (by norm_num)
  · rw [← Measure.integrableOn_quantile_iff (tukeyLambdaMeasure lam),
      integrableOn_congr_fun (fun p hp ↦ quantile_tukeyLambdaMeasure lam hp) measurableSet_Ioo]
    constructor
    · intro hint
      have hint_half : IntegrableOn (tukeyLambdaQuantile lam) (Ioo 0 (1 / 2)) :=
        hint.mono_set (Ioo_subset_Ioo_right (by norm_num))
      have h1p_cont : ContinuousOn (fun p : ℝ ↦ (1 - p) ^ lam) (Icc 0 (1 / 2)) := by
        intro p hp
        exact ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inl (show (1 : ℝ) - p ≠ 0 by linarith [hp.2]))).continuousWithinAt
      have h1p_int : IntegrableOn (fun p : ℝ ↦ (1 - p) ^ lam) (Ioo 0 (1 / 2)) :=
        (h1p_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
      have hpow_int : IntegrableOn (fun p : ℝ ↦ p ^ lam) (Ioo 0 (1 / 2)) := by
        refine IntegrableOn.congr_fun ((hint_half.const_mul lam).add h1p_int)
          (fun p _ ↦ ?_) measurableSet_Ioo
        simp only [Pi.add_apply, tukeyLambdaQuantile_of_ne_zero hlam]
        field_simp
        ring
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp
        hpow_int
    · intro hgt
      have hp_int : IntegrableOn (fun p : ℝ ↦ p ^ lam) (Ioo 0 1) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hgt
      have hmp : MeasurePreserving (fun p : ℝ ↦ 1 - p)
          (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
        refine ⟨by fun_prop, ?_⟩
        simpa only [uniformMeasure_zero_one_eq_restrict_Ioo] using
          map_one_sub_uniformMeasure_zero_one
      have h1p_int : IntegrableOn (fun p : ℝ ↦ (1 - p) ^ lam) (Ioo 0 1) :=
        (hmp.integrable_comp_of_integrable hp_int)
      have hq : tukeyLambdaQuantile lam = fun p ↦ (p ^ lam - (1 - p) ^ lam) / lam :=
        funext (tukeyLambdaQuantile_of_ne_zero hlam)
      rw [hq]
      exact (hp_int.sub h1p_int).div_const lam

/-- The Bochner integral of `id` against `tukeyLambdaMeasure lam` vanishes; combined with
`integrable_id_tukeyLambdaMeasure_iff`, the distribution has finite mean `0` for `-1 < lam` (and
divergent first moment for `lam ≤ -1`). -/
@[simp]
theorem integral_id_tukeyLambdaMeasure (lam : ℝ) :
    ∫ x, x ∂tukeyLambdaMeasure lam = 0 := by
  have hsym : ∫ x, x ∂tukeyLambdaMeasure lam = -(∫ x, x ∂tukeyLambdaMeasure lam) := by
    calc
      ∫ x, x ∂tukeyLambdaMeasure lam
          = ∫ x, x ∂(tukeyLambdaMeasure lam).map Neg.neg := by rw [map_neg_tukeyLambdaMeasure]
      _ = ∫ x, -x ∂tukeyLambdaMeasure lam :=
            integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
      _ = -(∫ x, x ∂tukeyLambdaMeasure lam) := integral_neg _
  linarith

/-- Global identifiability of the shape parameter: `lam ↦ tukeyLambdaMeasure lam` is injective on
all of `ℝ`. -/
theorem tukeyLambdaMeasure_injective : Function.Injective tukeyLambdaMeasure := by
  intro lam₁ lam₂ hμ
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have heq : tukeyLambdaQuantile lam₁ =ᶠ[𝓝 (1 / 2)] tukeyLambdaQuantile lam₂ := by
    filter_upwards [isOpen_Ioo.mem_nhds hhalf] with p hp
    rw [← quantile_tukeyLambdaMeasure lam₁ hp, ← quantile_tukeyLambdaMeasure lam₂ hp, hμ]
  have hd : deriv (tukeyLambdaQuantile lam₁) (1 / 2) =
      deriv (tukeyLambdaQuantile lam₂) (1 / 2) :=
    heq.deriv_eq
  rw [deriv_tukeyLambdaQuantile lam₁ hhalf, deriv_tukeyLambdaQuantile lam₂ hhalf] at hd
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [hsub] at hd
  have hpow : (1 / 2 : ℝ) ^ (lam₁ - 1) = (1 / 2 : ℝ) ^ (lam₂ - 1) := by linarith
  have hlog := congrArg Real.log hpow
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at hlog
  have hlog_ne : Real.log (1 / 2 : ℝ) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  linarith [mul_right_cancel₀ hlog_ne hlog]

/-- Two Tukey-λ probability measures agree if and only if their shape parameters are equal. -/
@[simp]
theorem tukeyLambdaMeasure_inj {lam₁ lam₂ : ℝ} :
    tukeyLambdaMeasure lam₁ = tukeyLambdaMeasure lam₂ ↔ lam₁ = lam₂ :=
  tukeyLambdaMeasure_injective.eq_iff

/-- Concrete separation witness: the uniform specialization `tukeyLambdaMeasure 1` is distinct from
the standard logistic specialization `tukeyLambdaMeasure 0`. -/
theorem tukeyLambdaMeasure_one_ne_zero :
    tukeyLambdaMeasure 1 ≠ tukeyLambdaMeasure 0 :=
  tukeyLambdaMeasure_injective.ne one_ne_zero

end ProbabilityTheory
