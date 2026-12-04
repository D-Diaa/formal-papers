/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.ChiSquaredChernoff
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Small-Ball, Two-Sided Chi-Squared, and Uniform Sphere Anti-Concentration

This module proves Gaussian small-ball bounds on 1D linear projections, two-sided chi-squared
and Euclidean-norm concentration (Vershynin's theorem) for standard Gaussian vectors on arbitrary
finite-dimensional real inner product spaces `E`, and anti-concentration inequalities for inner
products on the unit sphere `Metric.sphere (0 : E) 1` equipped with
`TauCeti.Probability.uniformSphereMeasure E`, all under standard Lean axioms.

## Main results

- **Gaussian small-ball and linear projection**:
  - `PaperLib.ProbabilityTheory.measureReal_abs_le_gaussianReal_le`
  - `PaperLib.ProbabilityTheory.measureReal_abs_le_gaussianReal_zero_one_le`
  - `PaperLib.ProbabilityTheory.stdGaussian_map_inner_eq_gaussianReal`
  - `PaperLib.ProbabilityTheory.measureReal_abs_inner_le_stdGaussian_le`
- **Two-sided chi-squared and Euclidean-norm concentration**:
  - `PaperLib.ProbabilityTheory.chiSquaredRate_three_halves_ge`
  - `PaperLib.ProbabilityTheory.measureReal_norm_sq_ge_stdGaussian_le`
  - `PaperLib.ProbabilityTheory.measureReal_norm_sq_le_stdGaussian_le`
  - `PaperLib.ProbabilityTheory.measureReal_abs_norm_sq_div_sub_one_ge_stdGaussian_le`
  - `PaperLib.ProbabilityTheory.measureReal_abs_norm_sub_sqrt_finrank_ge_stdGaussian_le`
- **Uniform sphere anti-concentration**:
  - `PaperLib.ProbabilityTheory.measureReal_sq_inner_le_uniformSphereMeasure_le`
  - `PaperLib.ProbabilityTheory.HasLaw.measureReal_sq_inner_le_of_indepFun`
  - `PaperLib.ProbabilityTheory.HasLaw.measureReal_sq_inner_le_four_mul_sq_div_finrank`
- **Hypothesis-sharpness counterexamples**:
  - `PaperLib.ProbabilityTheory.sphericalGaussian_subsingleton_sharpness`
  - `PaperLib.ProbabilityTheory.stdGaussian_upperTail_sharpness_fin1`

## References

* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*
  (2018), Cambridge Series in Statistical and Probabilistic Mathematics 47, Cambridge University
  Press, Ch. 3, doi:10.1017/9781108231596.
* M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint* (2019), Cambridge
  Series in Statistical and Probabilistic Mathematics 48, Cambridge University Press, Ch. 2,
  doi:10.1017/9781108627771.

## Tags

Gaussian concentration, small-ball inequality, chi-squared concentration, uniform sphere,
anti-concentration
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped NNReal InnerProductSpace Nat

namespace PaperLib.ProbabilityTheory

/-! ### 1. Gaussian Small-Ball and Linear Projection -/

section SmallBall

/-- **Gaussian small-ball bound (general mean and nonzero variance)**: for every `m : ℝ`,
`v ≠ 0`, and `t ≥ 0`, `(gaussianReal m v).real {x | |x| ≤ t} ≤ 2 * t / √(2 * π * v)`. -/
theorem measureReal_abs_le_gaussianReal_le
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal m v).real {x : ℝ | |x| ≤ t} ≤
      2 * t / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
  have hset : {x : ℝ | |x| ≤ t} = Set.Icc (-t) t := by
    ext x
    simp [abs_le]
  have hmass : (gaussianReal m v).real (Set.Icc (-t) t) =
      cdf (gaussianReal m v) t - cdf (gaussianReal m v) (-t) := by
    rw [measureReal_gaussianReal_eq_cdf_zero_one m hv (by linarith)
        Ioo_subset_Icc_self Subset.rfl,
      ← cdf_gaussianReal_eq_cdf_zero_one m hv t,
      ← cdf_gaussianReal_eq_cdf_zero_one m hv (-t)]
  rw [hset, hmass]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hderiv : ∀ x : ℝ, HasDerivAt (cdf (gaussianReal m v)) (gaussianPDFReal m v x) x :=
    hasDerivAt_cdf_gaussianReal m hv
  have hcont : ContinuousOn (cdf (gaussianReal m v)) (Set.Icc (-t) t) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt).continuousOn
  obtain ⟨y, _, hy⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal m v))
    (gaussianPDFReal m v) (by linarith : -t < t) hcont fun x _ ↦ hderiv x
  have h2t : 0 < t - -t := by linarith
  have hdiff : cdf (gaussianReal m v) t - cdf (gaussianReal m v) (-t) =
      (2 * t) * gaussianPDFReal m v y := by
    rw [hy]
    field_simp [h2t.ne']
    ring
  have hexp : Real.exp (-(y - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hpdf : gaussianPDFReal m v y ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    rw [gaussianPDFReal]
    exact mul_le_of_le_one_right (by positivity) hexp
  calc
    cdf (gaussianReal m v) t - cdf (gaussianReal m v) (-t)
      = (2 * t) * gaussianPDFReal m v y := hdiff
    _ ≤ (2 * t) * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hpdf (by positivity)
    _ = 2 * t / Real.sqrt (2 * Real.pi * (v : ℝ)) := by rw [div_eq_mul_inv]

/-- **Standard Gaussian small-ball bound**: for every `t ≥ 0`,
`(gaussianReal 0 1).real {x | |x| ≤ t} ≤ 2 * t / √(2 * π)`. -/
theorem measureReal_abs_le_gaussianReal_zero_one_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x : ℝ | |x| ≤ t} ≤ 2 * t / Real.sqrt (2 * Real.pi) := by
  simpa using measureReal_abs_le_gaussianReal_le 0 one_ne_zero ht

section InnerProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **One-dimensional projection of a standard Gaussian**: for any unit vector `v : E` with
`‖v‖ = 1`, the pushforward of `stdGaussian E` along `x ↦ ⟪x, v⟫_ℝ` is `gaussianReal 0 1`. -/
theorem stdGaussian_map_inner_eq_gaussianReal {v : E} (hv : ‖v‖ = 1) :
    (stdGaussian E).map (fun x ↦ ⟪x, v⟫_ℝ) = gaussianReal 0 1 := by
  let L : StrongDual ℝ E := InnerProductSpace.toDual ℝ E v
  have hfun : (fun x : E ↦ ⟪x, v⟫_ℝ) = ⇑L := by
    ext x
    rw [real_inner_comm]
    rfl
  rw [hfun, IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian L,
    variance_dual_stdGaussian L]
  have hnorm : ‖L‖ = 1 := by
    simpa [L] using hv
  simp [hnorm]

/-- **Small-ball bound for a 1D projection of `stdGaussian E`**: for every unit vector `v : E`
(`‖v‖ = 1`) and `t ≥ 0`, `(stdGaussian E).real {x | |⟪x, v⟫_ℝ| ≤ t} ≤ 2 * t / √(2 * π)`. -/
theorem measureReal_abs_inner_le_stdGaussian_le {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x : E | |⟪x, v⟫_ℝ| ≤ t} ≤ 2 * t / Real.sqrt (2 * Real.pi) := by
  have hmeas : Measurable (fun x : E ↦ ⟪x, v⟫_ℝ) :=
    (continuous_id.inner continuous_const).measurable
  have hset_meas : MeasurableSet {y : ℝ | |y| ≤ t} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hpre : {x : E | |⟪x, v⟫_ℝ| ≤ t} = (fun x : E ↦ ⟪x, v⟫_ℝ) ⁻¹' {y : ℝ | |y| ≤ t} := rfl
  rw [hpre, ← map_measureReal_apply hmeas hset_meas, stdGaussian_map_inner_eq_gaussianReal hv]
  exact measureReal_abs_le_gaussianReal_zero_one_le ht

end InnerProjection

end SmallBall

/-! ### 2. Two-Sided Chi-Squared and Norm Concentration for `stdGaussian E` -/

section ChiSquaredTwoSided

/-- **Explicit lower bound at `3 / 2`**: `1 / 12 ≤ chiSquaredRate (3 / 2)`. -/
theorem chiSquaredRate_three_halves_ge : (1 / 12 : ℝ) ≤ chiSquaredRate (3 / 2) := by
  have hsum : (3 / 2 : ℝ) ≤ ∑ k ∈ Finset.range 3, (5 / 12 : ℝ) ^ k / (k ! : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hexp : (3 / 2 : ℝ) ≤ Real.exp (5 / 12) :=
    hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 3)
  have hlog : Real.log (3 / 2 : ℝ) ≤ 5 / 12 := by
    calc
      Real.log (3 / 2 : ℝ) ≤ Real.log (Real.exp (5 / 12)) :=
        Real.log_le_log (by norm_num) hexp
      _ = 5 / 12 := Real.log_exp (5 / 12)
  rw [chiSquaredRate_def]
  linarith

private lemma measureReal_norm_sq_le_multivariateGaussian_one_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix ι ι ℝ))).real
        {x : EuclideanSpace ℝ ι | ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * c} ≤
      Real.exp (-(Fintype.card ι : ℝ) / 2 * chiSquaredRate c) := by
  set α : ℝ := -(1 - c) / (2 * c)
  have hα_nonpos : α ≤ 0 := by
    dsimp only [α]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hc1.le)) (by positivity)
  have h1sub : 1 - 2 * α * 1 = c⁻¹ := by
    dsimp only [α]
    field_simp
    ring
  have hα_dom : 2 * α * 1 < 1 := by
    linarith [inv_pos.mpr hc0]
  have hαc : -α * c = (1 - c) / 2 := by
    dsimp only [α]
    field_simp
  calc
    (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix ι ι ℝ))).real
        {x : EuclideanSpace ℝ ι | ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * c}
      ≤ Real.exp (-α * ((Fintype.card ι : ℝ) * c)) *
          mgf (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2)
            (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix ι ι ℝ))) α :=
        measure_le_le_exp_mul_mgf ((Fintype.card ι : ℝ) * c) hα_nonpos
          (integrable_exp_mul_norm_sq_multivariateGaussian_smul_one zero_le_one hα_dom)
    _ = Real.exp (-α * ((Fintype.card ι : ℝ) * c) +
          (-(Fintype.card ι : ℝ) / 2 * Real.log (1 - 2 * α * 1))) := by
        rw [mgf_norm_sq_multivariateGaussian_smul_one_eq_exp zero_le_one hα_dom, ← Real.exp_add]
    _ = Real.exp (-(Fintype.card ι : ℝ) / 2 * chiSquaredRate c) := by
        congr 1
        have hmul : -α * ((Fintype.card ι : ℝ) * c) = (Fintype.card ι : ℝ) * (-α * c) := by ring
        rw [hmul, hαc, h1sub, Real.log_inv, chiSquaredRate_def]
        ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma stdGaussian_map_repr :
    (stdGaussian E).map (stdOrthonormalBasis ℝ E).repr =
      multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin (Module.finrank ℝ E))
        (Fin (Module.finrank ℝ E)) ℝ)) := by
  rw [one_smul, multivariateGaussian_zero_one]
  exact stdGaussian_map (stdOrthonormalBasis ℝ E).repr

private lemma stdGaussian_real_norm_sq_mem {s : Set ℝ} (hs : MeasurableSet s) :
    (stdGaussian E).real {x : E | ‖x‖ ^ 2 ∈ s} =
      (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin (Module.finrank ℝ E))
        (Fin (Module.finrank ℝ E)) ℝ))).real
        {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖y‖ ^ 2 ∈ s} := by
  set e := (stdOrthonormalBasis ℝ E).repr
  have hset_meas : MeasurableSet
      {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖y‖ ^ 2 ∈ s} :=
    hs.preimage (continuous_norm.pow 2).measurable
  have hpre : {x : E | ‖x‖ ^ 2 ∈ s} =
      e ⁻¹' {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖y‖ ^ 2 ∈ s} := by
    ext x
    simp [e.norm_map]
  rw [hpre, ← map_measureReal_apply e.continuous.measurable hset_meas, stdGaussian_map_repr]

/-- **Upper-tail chi-squared Chernoff bound for `stdGaussian E`**: for `c > 1`,
`(stdGaussian E).real {x | finrank ℝ E * c ≤ ‖x‖ ^ 2} ≤
  exp (-finrank ℝ E / 2 * chiSquaredRate c)`. -/
theorem measureReal_norm_sq_ge_stdGaussian_le {c : ℝ} (hc : 1 < c) :
    (stdGaussian E).real {x : E | (Module.finrank ℝ E : ℝ) * c ≤ ‖x‖ ^ 2} ≤
      Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate c) := by
  change (stdGaussian E).real {x : E | ‖x‖ ^ 2 ∈ Set.Ici ((Module.finrank ℝ E : ℝ) * c)} ≤ _
  rw [stdGaussian_real_norm_sq_mem measurableSet_Ici]
  simpa [Fintype.card_fin] using
    measureReal_norm_sq_ge_multivariateGaussian_smul_one_le
      (ι := Fin (Module.finrank ℝ E)) zero_lt_one hc

/-- **Lower-tail chi-squared Chernoff bound for `stdGaussian E`**: for `0 < c < 1`,
`(stdGaussian E).real {x | ‖x‖ ^ 2 ≤ finrank ℝ E * c} ≤
  exp (-finrank ℝ E / 2 * chiSquaredRate c)`. -/
theorem measureReal_norm_sq_le_stdGaussian_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (stdGaussian E).real {x : E | ‖x‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) * c} ≤
      Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate c) := by
  change (stdGaussian E).real {x : E | ‖x‖ ^ 2 ∈ Set.Iic ((Module.finrank ℝ E : ℝ) * c)} ≤ _
  rw [stdGaussian_real_norm_sq_mem measurableSet_Iic]
  simpa [Fintype.card_fin] using
    measureReal_norm_sq_le_multivariateGaussian_one_le
      (ι := Fin (Module.finrank ℝ E)) hc0 hc1

/-- **Two-sided chi-squared concentration for `stdGaussian E`**: for `0 < δ < 1`,
`(stdGaussian E).real {x | finrank ℝ E * δ ≤ |‖x‖ ^ 2 - finrank ℝ E|} ≤
  exp (-finrank ℝ E / 2 * chiSquaredRate (1 + δ)) +
  exp (-finrank ℝ E / 2 * chiSquaredRate (1 - δ))`. -/
theorem measureReal_abs_norm_sq_div_sub_one_ge_stdGaussian_le
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (stdGaussian E).real
        {x : E | (Module.finrank ℝ E : ℝ) * δ ≤ |‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)|} ≤
      Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate (1 + δ)) +
        Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate (1 - δ)) := by
  have hsub : {x : E | (Module.finrank ℝ E : ℝ) * δ ≤ |‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)|} ⊆
      {x : E | (Module.finrank ℝ E : ℝ) * (1 + δ) ≤ ‖x‖ ^ 2} ∪
        {x : E | ‖x‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) * (1 - δ)} := by
    intro x hx
    simp only [mem_union, mem_ofPred_eq] at hx ⊢
    rcases le_abs.mp hx with h | h
    · left; linarith
    · right; linarith
  calc
    (stdGaussian E).real
        {x : E | (Module.finrank ℝ E : ℝ) * δ ≤ |‖x‖ ^ 2 - (Module.finrank ℝ E : ℝ)|}
      ≤ (stdGaussian E).real
          ({x : E | (Module.finrank ℝ E : ℝ) * (1 + δ) ≤ ‖x‖ ^ 2} ∪
            {x : E | ‖x‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) * (1 - δ)}) :=
        measureReal_mono hsub
    _ ≤ (stdGaussian E).real {x : E | (Module.finrank ℝ E : ℝ) * (1 + δ) ≤ ‖x‖ ^ 2} +
          (stdGaussian E).real {x : E | ‖x‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) * (1 - δ)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate (1 + δ)) +
          Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate (1 - δ)) :=
        add_le_add (measureReal_norm_sq_ge_stdGaussian_le (by linarith))
          (measureReal_norm_sq_le_stdGaussian_le (by linarith) (by linarith))

private lemma chiSquaredRate_one_add_sq_ge {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 ≤ chiSquaredRate ((1 + δ) ^ 2) := by
  set s : ℝ := Real.sqrt (1 + δ)
  have h1δ : 0 < 1 + δ := by linarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1δ
  have hs_sq : s ^ 2 = 1 + δ := Real.sq_sqrt h1δ.le
  have hpow : (1 + δ) ^ 2 = s ^ 4 := by
    calc
      (1 + δ) ^ 2 = (s ^ 2) ^ 2 := by rw [hs_sq]
      _ = s ^ 4 := by ring
  have hlog : Real.log ((1 + δ) ^ 2) ≤ 4 * (s - 1) := by
    rw [hpow, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  rw [chiSquaredRate_def]
  have hδ_eq : δ = s ^ 2 - 1 := by linarith
  have hid : (1 + δ) ^ 2 - 4 * (s - 1) - 1 = δ ^ 2 + 2 * (s - 1) ^ 2 := by
    rw [hδ_eq]
    ring
  linarith [hid, sq_nonneg (s - 1)]

private lemma chiSquaredRate_one_sub_sq_ge {δ : ℝ} (hδ1 : δ < 1) :
    δ ^ 2 ≤ chiSquaredRate ((1 - δ) ^ 2) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hlog : Real.log ((1 - δ) ^ 2) ≤ -2 * δ := by
    rw [Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos h1δ]
  rw [chiSquaredRate_def]
  linarith

private lemma measureReal_norm_ge_sqrt_finrank_add_stdGaussian_le
    {t : ℝ} (ht : 0 < t) :
    (stdGaussian E).real {x : E | Real.sqrt (Module.finrank ℝ E) + t ≤ ‖x‖} ≤
      Real.exp (-t ^ 2 / 2) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hempty : {x : E | Real.sqrt (Module.finrank ℝ E) + t ≤ ‖x‖} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have hx0 : x = 0 := Subsingleton.elim x 0
      simpa [hd, hx0] using ht
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hsqrt_pos : 0 < Real.sqrt (Module.finrank ℝ E) := Real.sqrt_pos.mpr hd_pos
  set δ : ℝ := t / Real.sqrt (Module.finrank ℝ E)
  have hδ_pos : 0 < δ := div_pos ht hsqrt_pos
  set c : ℝ := (1 + δ) ^ 2
  have hc_gt : 1 < c := by
    have : 1 < 1 + δ := by linarith
    nlinarith
  have hsub : {x : E | Real.sqrt (Module.finrank ℝ E) + t ≤ ‖x‖} ⊆
      {x : E | (Module.finrank ℝ E : ℝ) * c ≤ ‖x‖ ^ 2} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    have hmul : (Module.finrank ℝ E : ℝ) * c = (Real.sqrt (Module.finrank ℝ E) + t) ^ 2 := by
      have h1 : 1 + δ =
          (Real.sqrt (Module.finrank ℝ E) + t) / Real.sqrt (Module.finrank ℝ E) := by
        dsimp only [δ]
        field_simp
      dsimp only [c]
      rw [h1, div_pow, Real.sq_sqrt hd_pos.le]
      field_simp
    rw [hmul]
    exact pow_le_pow_left₀ (by positivity) hx 2
  have hexp_le : -(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate c ≤ -t ^ 2 / 2 := by
    have hrate : δ ^ 2 ≤ chiSquaredRate c := chiSquaredRate_one_add_sq_ge hδ_pos.le
    have hsq : (Module.finrank ℝ E : ℝ) / 2 * δ ^ 2 = t ^ 2 / 2 := by
      dsimp only [δ]
      rw [div_pow, Real.sq_sqrt hd_pos.le]
      field_simp
    nlinarith
  calc
    (stdGaussian E).real {x : E | Real.sqrt (Module.finrank ℝ E) + t ≤ ‖x‖}
      ≤ (stdGaussian E).real {x : E | (Module.finrank ℝ E : ℝ) * c ≤ ‖x‖ ^ 2} :=
        measureReal_mono hsub
    _ ≤ Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate c) :=
        measureReal_norm_sq_ge_stdGaussian_le hc_gt
    _ ≤ Real.exp (-t ^ 2 / 2) := Real.exp_le_exp.mpr hexp_le

private lemma measureReal_norm_le_sqrt_finrank_sub_stdGaussian_le
    {t : ℝ} (ht : 0 < t) :
    (stdGaussian E).real {x : E | ‖x‖ ≤ Real.sqrt (Module.finrank ℝ E) - t} ≤
      Real.exp (-t ^ 2 / 2) := by
  by_cases hd : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hd
    have hempty : {x : E | ‖x‖ ≤ Real.sqrt (Module.finrank ℝ E) - t} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have hx0 : x = 0 := Subsingleton.elim x 0
      simpa [hd, hx0] using ht
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hsqrt_pos : 0 < Real.sqrt (Module.finrank ℝ E) := Real.sqrt_pos.mpr hd_pos
  rcases lt_trichotomy t (Real.sqrt (Module.finrank ℝ E)) with hlt | rfl | hgt
  · set δ : ℝ := t / Real.sqrt (Module.finrank ℝ E)
    have hδ0 : 0 < δ := div_pos ht hsqrt_pos
    have hδ1 : δ < 1 := (div_lt_one hsqrt_pos).mpr hlt
    set c : ℝ := (1 - δ) ^ 2
    have hc0 : 0 < c := sq_pos_of_pos (sub_pos.mpr hδ1)
    have hc1 : c < 1 := by
      nlinarith [hδ0, sub_pos.mpr hδ1]
    have hsub : {x : E | ‖x‖ ≤ Real.sqrt (Module.finrank ℝ E) - t} ⊆
        {x : E | ‖x‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) * c} := by
      intro x hx
      simp only [mem_ofPred_eq] at hx ⊢
      have hmul : (Module.finrank ℝ E : ℝ) * c = (Real.sqrt (Module.finrank ℝ E) - t) ^ 2 := by
        have h1 : 1 - δ =
            (Real.sqrt (Module.finrank ℝ E) - t) / Real.sqrt (Module.finrank ℝ E) := by
          dsimp only [δ]
          field_simp
        dsimp only [c]
        rw [h1, div_pow, Real.sq_sqrt hd_pos.le]
        field_simp
      rw [hmul]
      exact pow_le_pow_left₀ (norm_nonneg x) hx 2
    have hexp_le : -(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate c ≤ -t ^ 2 / 2 := by
      have hrate : δ ^ 2 ≤ chiSquaredRate c := chiSquaredRate_one_sub_sq_ge hδ1
      have hsq : (Module.finrank ℝ E : ℝ) / 2 * δ ^ 2 = t ^ 2 / 2 := by
        dsimp only [δ]
        rw [div_pow, Real.sq_sqrt hd_pos.le]
        field_simp
      nlinarith
    calc
      (stdGaussian E).real {x : E | ‖x‖ ≤ Real.sqrt (Module.finrank ℝ E) - t}
        ≤ (stdGaussian E).real {x : E | ‖x‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) * c} :=
          measureReal_mono hsub
      _ ≤ Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate c) :=
          measureReal_norm_sq_le_stdGaussian_le hc0 hc1
      _ ≤ Real.exp (-t ^ 2 / 2) := Real.exp_le_exp.mpr hexp_le
  · have hdnz : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    let v : E := stdOrthonormalBasis ℝ E ⟨0, hdnz⟩
    have hv : ‖v‖ = 1 := (stdOrthonormalBasis ℝ E).orthonormal.1 ⟨0, hdnz⟩
    have hsub : {x : E | ‖x‖ ≤ Real.sqrt (Module.finrank ℝ E) - Real.sqrt (Module.finrank ℝ E)} ⊆
        {x : E | |⟪x, v⟫_ℝ| ≤ 0} := by
      intro x hx
      simp only [sub_self, mem_ofPred_eq, norm_le_zero_iff] at hx
      simp [hx]
    calc
      (stdGaussian E).real
          {x : E | ‖x‖ ≤ Real.sqrt (Module.finrank ℝ E) - Real.sqrt (Module.finrank ℝ E)}
        ≤ (stdGaussian E).real {x : E | |⟪x, v⟫_ℝ| ≤ 0} := measureReal_mono hsub
      _ ≤ 2 * 0 / Real.sqrt (2 * Real.pi) := measureReal_abs_inner_le_stdGaussian_le hv le_rfl
      _ = 0 := by simp
      _ ≤ Real.exp (-(Real.sqrt (Module.finrank ℝ E)) ^ 2 / 2) := (Real.exp_pos _).le
  · have hempty : {x : E | ‖x‖ ≤ Real.sqrt (Module.finrank ℝ E) - t} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      linarith [norm_nonneg x]
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le

/-- **Vershynin's Euclidean norm concentration for `stdGaussian E`**: for every `t ≥ 0`,
`(stdGaussian E).real {x | t ≤ |‖x‖ - √(finrank ℝ E)|} ≤ 2 * exp (-t ^ 2 / 2)`. -/
theorem measureReal_abs_norm_sub_sqrt_finrank_ge_stdGaussian_le {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x : E | t ≤ |‖x‖ - Real.sqrt (Module.finrank ℝ E)|} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · calc
      (stdGaussian E).real {x : E | 0 ≤ |‖x‖ - Real.sqrt (Module.finrank ℝ E)|}
        ≤ 1 := measureReal_le_one
      _ ≤ 2 * Real.exp (-(0 : ℝ) ^ 2 / 2) := by norm_num
  have hsub : {x : E | t ≤ |‖x‖ - Real.sqrt (Module.finrank ℝ E)|} ⊆
      {x : E | Real.sqrt (Module.finrank ℝ E) + t ≤ ‖x‖} ∪
        {x : E | ‖x‖ ≤ Real.sqrt (Module.finrank ℝ E) - t} := by
    intro x hx
    simp only [mem_union, mem_ofPred_eq] at hx ⊢
    rcases le_abs.mp hx with h | h
    · left; linarith
    · right; linarith
  calc
    (stdGaussian E).real {x : E | t ≤ |‖x‖ - Real.sqrt (Module.finrank ℝ E)|}
      ≤ (stdGaussian E).real
          ({x : E | Real.sqrt (Module.finrank ℝ E) + t ≤ ‖x‖} ∪
            {x : E | ‖x‖ ≤ Real.sqrt (Module.finrank ℝ E) - t}) :=
        measureReal_mono hsub
    _ ≤ (stdGaussian E).real {x : E | Real.sqrt (Module.finrank ℝ E) + t ≤ ‖x‖} +
          (stdGaussian E).real {x : E | ‖x‖ ≤ Real.sqrt (Module.finrank ℝ E) - t} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / 2) + Real.exp (-t ^ 2 / 2) :=
        add_le_add (measureReal_norm_ge_sqrt_finrank_add_stdGaussian_le ht_pos)
          (measureReal_norm_le_sqrt_finrank_sub_stdGaussian_le ht_pos)
    _ = 2 * Real.exp (-t ^ 2 / 2) := by ring

end ChiSquaredTwoSided

/-! ### 3. Uniform Sphere Anti-Concentration -/

section UniformSphereAntiConcentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Uniform sphere inner-product anti-concentration**: for any fixed unit vector
`v : Metric.sphere (0 : E) 1`, `c > 1`, and `t ≥ 0`,
`(uniformSphereMeasure E).real {u | ⟪u, v⟫² ≤ t² / (c * finrank ℝ E)} ≤
  2 * t / √(2 * π) + exp (-finrank ℝ E / 2 * chiSquaredRate c)`. -/
theorem measureReal_sq_inner_le_uniformSphereMeasure_le
    (v : Metric.sphere (0 : E) 1) {c t : ℝ} (hc : 1 < c) (ht : 0 ≤ t) :
    (TauCeti.Probability.uniformSphereMeasure E).real
        {u : Metric.sphere (0 : E) 1 |
          ⟪(u : E), (v : E)⟫_ℝ ^ 2 ≤ t ^ 2 / (c * Module.finrank ℝ E)} ≤
      2 * t / Real.sqrt (2 * Real.pi) +
        Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate c) := by
  have : Nontrivial E := ⟨⟨(v : E), 0, ne_zero_of_mem_sphere one_ne_zero v⟩⟩
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hc_pos : 0 < c := zero_lt_one.trans hc
  set A : Set (Metric.sphere (0 : E) 1) :=
    {u | ⟪(u : E), (v : E)⟫_ℝ ^ 2 ≤ t ^ 2 / (c * Module.finrank ℝ E)}
  have hA_meas : MeasurableSet A := by
    have hcont : Continuous fun u : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), (v : E)⟫_ℝ ^ 2 :=
      ((continuous_subtype_val.inner continuous_const).pow 2)
    exact (isClosed_le hcont continuous_const).measurableSet
  have hmap : (TauCeti.Probability.uniformSphereMeasure E).real A =
      (stdGaussian E).real (TauCeti.sphereDirection v ⁻¹' A) := by
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection v,
      map_measureReal_apply (TauCeti.measurable_sphereDirection v) hA_meas]
  have hsub : TauCeti.sphereDirection v ⁻¹' A ⊆
      {x : E | |⟪x, (v : E)⟫_ℝ| ≤ t} ∪
        {x : E | (Module.finrank ℝ E : ℝ) * c ≤ ‖x‖ ^ 2} := by
    intro x hx
    by_cases hnorm : (Module.finrank ℝ E : ℝ) * c ≤ ‖x‖ ^ 2
    · exact Or.inr hnorm
    · left
      simp only [mem_ofPred_eq]
      have hnorm_lt : ‖x‖ ^ 2 < (Module.finrank ℝ E : ℝ) * c := not_le.mp hnorm
      have hdir : x = ‖x‖ • (TauCeti.sphereDirection v x : E) :=
        (TauCeti.norm_smul_sphereDirection v x).symm
      have hinner_sq : ⟪x, (v : E)⟫_ℝ ^ 2 =
          ‖x‖ ^ 2 * ⟪(TauCeti.sphereDirection v x : E), (v : E)⟫_ℝ ^ 2 := by
        conv_lhs => rw [hdir, real_inner_smul_left]
        ring
      have hdir_sq : ⟪(TauCeti.sphereDirection v x : E), (v : E)⟫_ℝ ^ 2 ≤
          t ^ 2 / (c * Module.finrank ℝ E) := hx
      have hsq_le : ⟪x, (v : E)⟫_ℝ ^ 2 ≤ t ^ 2 := by
        calc
          ⟪x, (v : E)⟫_ℝ ^ 2
            = ‖x‖ ^ 2 * ⟪(TauCeti.sphereDirection v x : E), (v : E)⟫_ℝ ^ 2 := hinner_sq
          _ ≤ ((Module.finrank ℝ E : ℝ) * c) * (t ^ 2 / (c * Module.finrank ℝ E)) :=
              mul_le_mul hnorm_lt.le hdir_sq (sq_nonneg _) (by positivity)
          _ = t ^ 2 := by
              field_simp [hc_pos.ne', hd_pos.ne']
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le ht)
  have hv_norm : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  calc
    (TauCeti.Probability.uniformSphereMeasure E).real A
      = (stdGaussian E).real (TauCeti.sphereDirection v ⁻¹' A) := hmap
    _ ≤ (stdGaussian E).real
          ({x : E | |⟪x, (v : E)⟫_ℝ| ≤ t} ∪
            {x : E | (Module.finrank ℝ E : ℝ) * c ≤ ‖x‖ ^ 2}) :=
        measureReal_mono hsub
    _ ≤ (stdGaussian E).real {x : E | |⟪x, (v : E)⟫_ℝ| ≤ t} +
          (stdGaussian E).real {x : E | (Module.finrank ℝ E : ℝ) * c ≤ ‖x‖ ^ 2} :=
        measureReal_union_le _ _
    _ ≤ 2 * t / Real.sqrt (2 * Real.pi) +
          Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate c) :=
        add_le_add (measureReal_abs_inner_le_stdGaussian_le hv_norm ht)
          (measureReal_norm_sq_ge_stdGaussian_le hc)

/-- **Two-vector uniform sphere anti-concentration**: if `U` and `V` are independent
`uniformSphereMeasure E`-distributed random points on `Metric.sphere (0 : E) 1`, then for
`c > 1` and `t ≥ 0`, `P.real {ω | ⟪U ω, V ω⟫² ≤ t² / (c * finrank ℝ E)} ≤
  2 * t / √(2 * π) + exp (-finrank ℝ E / 2 * chiSquaredRate c)`. -/
theorem HasLaw.measureReal_sq_inner_le_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Nontrivial E]
    {U V : Ω → Metric.sphere (0 : E) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure E) P)
    (hV : HasLaw V (TauCeti.Probability.uniformSphereMeasure E) P)
    (hUV : IndepFun U V P) {c t : ℝ} (hc : 1 < c) (ht : 0 ≤ t) :
    P.real {ω | ⟪(U ω : E), (V ω : E)⟫_ℝ ^ 2 ≤ t ^ 2 / (c * Module.finrank ℝ E)} ≤
      2 * t / Real.sqrt (2 * Real.pi) +
        Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate c) := by
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  set μ : Measure (Metric.sphere (0 : E) 1) := TauCeti.Probability.uniformSphereMeasure E
  set S : Set (Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1) :=
    {p | ⟪(p.1 : E), (p.2 : E)⟫_ℝ ^ 2 ≤ t ^ 2 / (c * Module.finrank ℝ E)}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous
        fun p : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 ↦
          ⟪(p.1 : E), (p.2 : E)⟫_ℝ ^ 2 :=
      ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)).pow 2
    exact (isClosed_le hcont continuous_const).measurableSet
  have hUV_law : HasLaw (fun ω ↦ (U ω, V ω)) (μ.prod μ) P := hUV.hasLaw_prod hU hV
  have hP_eq : P.real {ω | ⟪(U ω : E), (V ω : E)⟫_ℝ ^ 2 ≤ t ^ 2 / (c * Module.finrank ℝ E)} =
      (μ.prod μ).real S := by
    simpa [S] using hUV_law.measureReal_eq (p := fun p ↦ p ∈ S) hS_meas
  set B : ℝ := 2 * t / Real.sqrt (2 * Real.pi) +
    Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate c)
  have hB_nonneg : 0 ≤ B := by positivity
  have hfiber : ∀ v : Metric.sphere (0 : E) 1, μ {u | (u, v) ∈ S} ≤ ENNReal.ofReal B := by
    intro v
    have hv := measureReal_sq_inner_le_uniformSphereMeasure_le v hc ht
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {u | (u, v) ∈ S})]
    exact ENNReal.ofReal_le_ofReal hv
  have hprod_le : (μ.prod μ) S ≤ ENNReal.ofReal B := by
    rw [Measure.prod_apply_symm hS_meas]
    calc
      ∫⁻ v, μ {u | (u, v) ∈ S} ∂μ ≤ ∫⁻ _v, ENNReal.ofReal B ∂μ := lintegral_mono hfiber
      _ = ENNReal.ofReal B * μ univ := lintegral_const _
      _ = ENNReal.ofReal B := by simp [measure_univ]
  rw [hP_eq, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hB_nonneg hprod_le

/-- **Dimension-free `4 δ₀² / d` uniform sphere anti-concentration**: specializing `c = 3 / 2` and
`t = √6 * δ₀` (`δ₀ ≥ 0`) for independent `uniformSphereMeasure E` vectors `U` and `V` gives
`P.real {ω | ⟪U ω, V ω⟫² ≤ 4 * δ₀² / finrank ℝ E} ≤ 2 * δ₀ + exp (-finrank ℝ E / 24)`. -/
theorem HasLaw.measureReal_sq_inner_le_four_mul_sq_div_finrank
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Nontrivial E]
    {U V : Ω → Metric.sphere (0 : E) 1}
    (hU : HasLaw U (TauCeti.Probability.uniformSphereMeasure E) P)
    (hV : HasLaw V (TauCeti.Probability.uniformSphereMeasure E) P)
    (hUV : IndepFun U V P) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) :
    P.real {ω | ⟪(U ω : E), (V ω : E)⟫_ℝ ^ 2 ≤ 4 * δ₀ ^ 2 / Module.finrank ℝ E} ≤
      2 * δ₀ + Real.exp (-(Module.finrank ℝ E : ℝ) / 24) := by
  have hbound := HasLaw.measureReal_sq_inner_le_of_indepFun hU hV hUV
    (c := 3 / 2) (t := Real.sqrt 6 * δ₀) (by norm_num) (by positivity)
  have hthresh : (Real.sqrt 6 * δ₀) ^ 2 / ((3 / 2 : ℝ) * Module.finrank ℝ E) =
      4 * δ₀ ^ 2 / Module.finrank ℝ E := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hterm1 : 2 * (Real.sqrt 6 * δ₀) / Real.sqrt (2 * Real.pi) ≤ 2 * δ₀ := by
    have hsqrt_le : Real.sqrt 6 ≤ Real.sqrt (2 * Real.pi) :=
      Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) :=
      Real.sqrt_pos.mpr (by linarith [Real.pi_gt_three])
    have hratio : Real.sqrt 6 / Real.sqrt (2 * Real.pi) ≤ 1 :=
      (div_le_one hsqrt_pos).mpr hsqrt_le
    calc
      2 * (Real.sqrt 6 * δ₀) / Real.sqrt (2 * Real.pi)
        = (2 * δ₀) * (Real.sqrt 6 / Real.sqrt (2 * Real.pi)) := by ring
      _ ≤ (2 * δ₀) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 2 * δ₀ := mul_one _
  have hterm2 : Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate (3 / 2)) ≤
      Real.exp (-(Module.finrank ℝ E : ℝ) / 24) := by
    apply Real.exp_le_exp.mpr
    have hd_nonneg : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 := by positivity
    have hrate := chiSquaredRate_three_halves_ge
    nlinarith
  rw [hthresh] at hbound
  exact hbound.trans (add_le_add hterm1 hterm2)

end UniformSphereAntiConcentration

/-! ### 4. Domain-Authentic Non-Vacuity and Sharpness Counterexamples -/

section Witnesses

private theorem sphericalGaussian_fin2_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let μ := TauCeti.Probability.uniformSphereMeasure E
    let P := μ.prod μ
    HasLaw (Prod.fst : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 →
        Metric.sphere (0 : E) 1) μ P ∧
      HasLaw (Prod.snd : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 →
        Metric.sphere (0 : E) 1) μ P ∧
      IndepFun (Prod.fst : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 →
        Metric.sphere (0 : E) 1) Prod.snd P ∧
      P.real {p | ⟪(p.1 : E), (p.2 : E)⟫_ℝ ^ 2 ≤ 1 / 8} ≤ 1 / 2 + Real.exp (-1 / 12) := by
  intro E μ P
  have hfst : HasLaw (Prod.fst : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 →
      Metric.sphere (0 : E) 1) μ P :=
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hsnd : HasLaw (Prod.snd : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 →
      Metric.sphere (0 : E) 1) μ P :=
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hindep : IndepFun (Prod.fst : Metric.sphere (0 : E) 1 × Metric.sphere (0 : E) 1 →
      Metric.sphere (0 : E) 1) Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hfst hsnd).mpr HasLaw.id
  have hbound := HasLaw.measureReal_sq_inner_le_four_mul_sq_div_finrank hfst hsnd hindep
    (δ₀ := 1 / 4) (by norm_num)
  have hfin : Module.finrank ℝ E = 2 := finrank_euclideanSpace_fin
  rw [hfin] at hbound
  norm_num [neg_div] at hbound
  exact ⟨hfst, hsnd, hindep, by simpa [neg_div] using hbound⟩

/-- **Zero-dimensional sphere degeneracy**: for `E := EuclideanSpace ℝ Empty`, `finrank ℝ E = 0`,
`Metric.sphere (0 : E) 1` is empty, `uniformSphereMeasure E = 0`, and `uniformSphereMeasure E` is
not a probability measure, showing the necessity of `[Nontrivial E]` (i.e., `0 < finrank ℝ E`). -/
theorem sphericalGaussian_subsingleton_sharpness :
    let E := EuclideanSpace ℝ Empty
    Module.finrank ℝ E = 0 ∧
      IsEmpty (Metric.sphere (0 : E) 1) ∧
      TauCeti.Probability.uniformSphereMeasure E = 0 ∧
      ¬ IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure E) := by
  intro E
  have hfin : Module.finrank ℝ E = 0 := by simp [E, finrank_euclideanSpace]
  have hempty : IsEmpty (Metric.sphere (0 : E) 1) := ⟨fun u ↦ by
    have : Subsingleton E := Module.finrank_zero_iff.mp hfin
    have hnorm : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
    have hu0 : (u : E) = 0 := Subsingleton.elim (u : E) 0
    rw [hu0, norm_zero] at hnorm
    exact zero_ne_one hnorm⟩
  have hzero : TauCeti.Probability.uniformSphereMeasure E = 0 := by
    have := hempty
    exact Measure.eq_zero_of_isEmpty _
  have hnot : ¬ IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure E) := by
    intro hprob
    have huniv : TauCeti.Probability.uniformSphereMeasure E univ = 1 := hprob.measure_univ
    simp [hzero] at huniv
  exact ⟨hfin, hempty, hzero, hnot⟩

/-- **Sharpness of `1 < c` in `measureReal_norm_sq_ge_stdGaussian_le` (`Fin 1`, `c = 1 / 16`)**:
when `0 < c < 1`, the upper-tail chi-squared Chernoff bound fails in dimension `1`:
`exp (-finrank / 2 * chiSquaredRate (1 / 16)) <
  (stdGaussian E).real {x | finrank * (1 / 16) ≤ ‖x‖^2}`. -/
theorem stdGaussian_upperTail_sharpness_fin1 :
    let E := EuclideanSpace ℝ (Fin 1)
    Real.exp (-(Module.finrank ℝ E : ℝ) / 2 * chiSquaredRate (1 / 16)) <
      (stdGaussian E).real {x : E | (Module.finrank ℝ E : ℝ) * (1 / 16) ≤ ‖x‖ ^ 2} := by
  intro E
  have hfin : Module.finrank ℝ E = 1 := finrank_euclideanSpace_fin
  rw [hfin, Nat.cast_one]
  have hlhs : Real.exp (-(1 : ℝ) / 2 * chiSquaredRate (1 / 16)) < 1 / 2 := by
    have hlog16 : Real.log (1 / 16 : ℝ) = -(2 * Real.log 4) := by
      have h16 : (1 / 16 : ℝ) = ((4 : ℝ) ^ 2)⁻¹ := by norm_num
      rw [h16, Real.log_inv, Real.log_pow]
      norm_num
    have hexp_eq : Real.exp (-(1 : ℝ) / 2 * chiSquaredRate (1 / 16)) =
        (1 / 4 : ℝ) * Real.exp (15 / 32) := by
      have harg : -(1 : ℝ) / 2 * chiSquaredRate (1 / 16) = Real.log (1 / 4) + 15 / 32 := by
        rw [chiSquaredRate_def, hlog16, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
        ring
      rw [harg, Real.exp_add, Real.exp_log (by norm_num)]
    have hexp15 : Real.exp (15 / 32 : ℝ) < 2 := by
      have h1 : (17 / 32 : ℝ) ≤ Real.exp (-15 / 32) := by
        linarith [Real.add_one_le_exp (-15 / 32 : ℝ)]
      have h2 : (17 / 32 : ℝ) * Real.exp (15 / 32) ≤ 1 := by
        calc
          (17 / 32 : ℝ) * Real.exp (15 / 32)
            ≤ Real.exp (-15 / 32) * Real.exp (15 / 32) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; norm_num
      linarith
    rw [hexp_eq]
    linarith
  have hrhs : (1 / 2 : ℝ) <
      (stdGaussian E).real {x : E | (1 : ℝ) * (1 / 16) ≤ ‖x‖ ^ 2} := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (ι := Fin 1) (μ := (0 : E)) (S := (1 : Matrix (Fin 1) (Fin 1) ℝ))
      Matrix.PosSemidef.one (i := 0)
    have hS00 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0).toNNReal = 1 := by simp
    have hzero0 : (0 : E) 0 = 0 := rfl
    rw [hzero0, hS00, multivariateGaussian_zero_one] at hmp
    have hset : {x : E | (1 : ℝ) * (1 / 16) ≤ ‖x‖ ^ 2} =
        (fun x : E ↦ x 0) ⁻¹' {u : ℝ | 1 / 16 ≤ u ^ 2} := by
      ext x
      dsimp only [E]
      simp [EuclideanSpace.real_norm_sq_eq]
    have hmeas_u : MeasurableSet {u : ℝ | 1 / 16 ≤ u ^ 2} :=
      (isClosed_le continuous_const (continuous_id.pow 2)).measurableSet
    have hprob_eq : (stdGaussian E).real {x : E | (1 : ℝ) * (1 / 16) ≤ ‖x‖ ^ 2} =
        (gaussianReal 0 1).real {u : ℝ | 1 / 16 ≤ u ^ 2} := by
      rw [hset, ← hmp.map_eq, map_measureReal_apply hmp.measurable hmeas_u]
    have hcompl : {u : ℝ | 1 / 16 ≤ u ^ 2}ᶜ ⊆ {u : ℝ | |u| ≤ 1 / 4} := by
      intro u hu
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hu ⊢
      have habs : |u| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
        simpa [sq_abs] using hu.trans_eq (by norm_num)
      exact (abs_lt_of_sq_lt_sq' habs (by norm_num)).2.le
    have hsmall : (gaussianReal 0 1).real ({u : ℝ | 1 / 16 ≤ u ^ 2}ᶜ) ≤ 1 / 4 := by
      have hsb := measureReal_abs_le_gaussianReal_zero_one_le (t := 1 / 4) (by norm_num)
      have hsqrt_gt : (2 : ℝ) < Real.sqrt (2 * Real.pi) :=
        Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
      have hdiv : 2 * (1 / 4 : ℝ) / Real.sqrt (2 * Real.pi) ≤ 1 / 4 := by
        rw [div_le_iff₀ (zero_lt_two.trans hsqrt_gt)]
        linarith
      exact (measureReal_mono hcompl).trans (hsb.trans hdiv)
    have hprob_compl : (gaussianReal 0 1).real {u : ℝ | 1 / 16 ≤ u ^ 2} =
        1 - (gaussianReal 0 1).real ({u : ℝ | 1 / 16 ≤ u ^ 2}ᶜ) := by
      rw [probReal_compl_eq_one_sub hmeas_u, sub_sub_cancel]
    rw [hprob_eq, hprob_compl]
    linarith
  exact hlhs.trans hrhs

end Witnesses

end PaperLib.ProbabilityTheory
