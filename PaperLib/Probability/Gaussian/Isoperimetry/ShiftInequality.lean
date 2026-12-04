module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Gaussian.Isoperimetry.MinkowskiContent
import PaperLib.Probability.GenericChaining.DualSudakov
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The Li–Kuelbs Gaussian Shift Inequality

This module (`PaperLib.Probability.Gaussian.Isoperimetry.ShiftInequality`) proves the
**Li–Kuelbs Gaussian shift inequality** on a finite-dimensional real inner product space `E`
equipped with `stdGaussian E`: for measurable `A : Set E` with `(stdGaussian E).real A = Φ t`
(`Φ := cdf (gaussianReal 0 1)`), unit `ν : E`, and `lam : ℝ`,
`Φ (t - |lam|) ≤ (stdGaussian E).real ((lam • ν) +ᵥ A) ≤ Φ (t + |lam|)`. For `lam ≠ 0`,
equality holds iff `A =ᵐ[stdGaussian E] {x | ⟪x, ν⟫_ℝ < t}` or `{x | -t < ⟪x, ν⟫_ℝ}`. At
`lam = 0`, `A = {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}` on `EuclideanSpace ℝ (Fin 1)` witnesses sharpness.

## Main results

- `PaperLib.ProbabilityTheory.vadd_setOf_inner_lt`,
  `PaperLib.ProbabilityTheory.vadd_setOf_lt_inner`: half-space shift identities along a unit
  vector.
- `PaperLib.ProbabilityTheory.stdGaussian_map_inner`,
  `PaperLib.ProbabilityTheory.stdGaussian_real_setOf_lt_inner`: marginal pushforward and strict
  upper half-space CDF.
- `PaperLib.ProbabilityTheory.stdGaussian_vadd_le_cdf_add_abs`,
  `PaperLib.ProbabilityTheory.cdf_sub_abs_le_stdGaussian_vadd`: two-sided Li–Kuelbs shift
  inequalities.
- `PaperLib.ProbabilityTheory.stdGaussian_vadd_eq_cdf_add_iff_of_pos`,
  `PaperLib.ProbabilityTheory.stdGaussian_vadd_eq_cdf_sub_iff_of_pos`,
  `PaperLib.ProbabilityTheory.stdGaussian_vadd_eq_cdf_add_abs_iff_of_neg`,
  `PaperLib.ProbabilityTheory.stdGaussian_vadd_eq_cdf_sub_abs_iff_of_neg`,
  `PaperLib.ProbabilityTheory.stdGaussian_vadd_eq_cdf_add_abs_iff`,
  `PaperLib.ProbabilityTheory.stdGaussian_vadd_eq_cdf_sub_abs_iff`: equality iff a.e. half-space
  (`lam ≠ 0`).
- `PaperLib.ProbabilityTheory.cdf_sub_le_stdGaussian_vadd_neg`,
  `PaperLib.ProbabilityTheory.stdGaussian_vadd_neg_eq_cdf_sub_iff`: negative-shift (`-d • ν`,
  `0 < d`).
- `PaperLib.ProbabilityTheory.exists_not_ae_eq_halfSpace_of_stdGaussian_zero_shift`: `lam = 0`
  witness.

## References

- Wenbo V. Li and James Kuelbs, *Some Shift Inequalities for Gaussian Measures*, in
  *High Dimensional Probability*, Birkhäuser, 1998, 233–243, doi:10.1007/978-3-0348-8829-5_13.
- Christer Borell, *The Brunn-Minkowski inequality in Gauss space*, Inventiones Mathematicae 30
  (1975), 207–216, doi:10.1007/bf01425510.
- Vladimir Bogachev, *Gaussian Measures*, American Mathematical Society, 1998,
  doi:10.1090/surv/062.
- Pascal Massart, *Concentration Inequalities and Model Selection*, Springer, 2007,
  doi:10.1007/978-3-540-48503-2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Pointwise

namespace PaperLib.ProbabilityTheory

/-! ### 1. Half-Space Translations and Standard Gaussian Marginals -/

section HalfSpaceShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translating `{x | ⟪x, ν⟫_ℝ < t}` along a unit vector `ν` by `lam` shifts `t` to `t + lam`. -/
theorem vadd_setOf_inner_lt {ν : E} (hν : ‖ν‖ = 1) (lam t : ℝ) :
    (lam • ν) +ᵥ {x : E | ⟪x, ν⟫_ℝ < t} = {x : E | ⟪x, ν⟫_ℝ < t + lam} := by
  have h1 : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  ext x; simp only [Set.mem_vadd_set, Set.mem_ofPred_eq, vadd_eq_add]
  refine ⟨?_, fun hx ↦ ⟨x - lam • ν, ?_, by abel⟩⟩
  · rintro ⟨y, hy, rfl⟩; rw [inner_add_left, real_inner_smul_left, h1, mul_one]; linarith
  · rw [inner_sub_left, real_inner_smul_left, h1, mul_one]; linarith

/-- Translating `{x | c < ⟪x, ν⟫_ℝ}` along a unit vector `ν` by `lam` shifts `c` to `c + lam`. -/
theorem vadd_setOf_lt_inner {ν : E} (hν : ‖ν‖ = 1) (lam c : ℝ) :
    (lam • ν) +ᵥ {x : E | c < ⟪x, ν⟫_ℝ} = {x : E | c + lam < ⟪x, ν⟫_ℝ} := by
  have h := vadd_setOf_inner_lt (show ‖-ν‖ = 1 by simpa using hν) (-lam) (-c)
  rw [neg_smul_neg] at h
  simpa [inner_neg_right, neg_lt, lt_neg, add_comm] using h

end HalfSpaceShift

section HalfSpaceMarginal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pushing `stdGaussian E` forward along `x ↦ ⟪x, ν⟫_ℝ` for `‖ν‖ = 1` gives `gaussianReal 0 1`. -/
theorem stdGaussian_map_inner {ν : E} (hν : ‖ν‖ = 1) :
    (stdGaussian E).map (fun x : E ↦ ⟪x, ν⟫_ℝ) = gaussianReal 0 1 := by
  let L : StrongDual ℝ E := innerSL ℝ ν
  have hL : (fun x : E ↦ ⟪x, ν⟫_ℝ) = L := funext fun x ↦ (real_inner_comm x ν).symm
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hν] at hmap
  simpa [hL] using hmap

/-- Marginal CDF of a strict upper half-space `{x | -t < ⟪x, ν⟫_ℝ}` under `stdGaussian E`. -/
theorem stdGaussian_real_setOf_lt_inner {ν : E} (hν : ‖ν‖ = 1) (t : ℝ) :
    (stdGaussian E).real {x : E | -t < ⟪x, ν⟫_ℝ} = cdf (gaussianReal 0 1) t := by
  rw [← show ((stdGaussian E).map (fun x : E ↦ ⟪x, ν⟫_ℝ)).real (Set.Ioi (-t)) =
      (stdGaussian E).real {x : E | -t < ⟪x, ν⟫_ℝ} by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ioi]; rfl,
    stdGaussian_map_inner hν,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (-t)]
  simp

end HalfSpaceMarginal

/-! ### 2. Bathtub Comparison and Cameron–Martin Shift Integral -/

section BathtubMeasure

variable {E : Type*} [MeasurableSpace E]

/-- Neyman–Pearson / bathtub comparison on a finite measure. -/
private lemma setIntegral_le_of_lt_of_measureReal_eq {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : Integrable f μ) {A H : Set E} (hA : MeasurableSet A) (hH : MeasurableSet H)
    (hmeas : μ.real A = μ.real H) {c : ℝ} (hin : ∀ x ∈ H, c < f x) (hout : ∀ x ∉ H, f x ≤ c) :
    ∫ x in A, f x ∂μ ≤ ∫ x in H, f x ∂μ ∧
      (∫ x in A, f x ∂μ = ∫ x in H, f x ∂μ ↔ A =ᵐ[μ] H) := by
  have hdiff : μ.real (H \ A) = μ.real (A \ H) := by
    have h1 := measureReal_sdiff_add_inter (μ := μ) (s := H) hA
    have h2 := measureReal_sdiff_add_inter (μ := μ) (s := A) hH
    rw [Set.inter_comm] at h1; linarith
  have hHA : ∫ x in H \ A, (f x - c) ∂μ =
      (∫ x in H, f x ∂μ) - ∫ x in H ∩ A, f x ∂μ - μ.real (A \ H) * c := by
    rw [integral_sub hf.integrableOn (integrable_const c).integrableOn, setIntegral_const,
      smul_eq_mul, hdiff, show H \ A = H \ (H ∩ A) by ext; simp,
      setIntegral_sdiff (hH.inter hA) hf.integrableOn Set.inter_subset_left]
  have hAH : ∫ x in A \ H, (c - f x) ∂μ =
      μ.real (A \ H) * c - ((∫ x in A, f x ∂μ) - ∫ x in H ∩ A, f x ∂μ) := by
    rw [integral_sub (integrable_const c).integrableOn hf.integrableOn, setIntegral_const,
      smul_eq_mul, show A \ H = A \ (A ∩ H) by ext; simp, Set.inter_comm H A,
      setIntegral_sdiff (hA.inter hH) hf.integrableOn Set.inter_subset_left]
  have hnn1 := setIntegral_nonneg (μ := μ) (hH.diff hA) fun x hx ↦ sub_nonneg.mpr (hin x hx.1).le
  have hnn2 := setIntegral_nonneg (μ := μ) (hA.diff hH) fun x hx ↦ sub_nonneg.mpr (hout x hx.2)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hAE ↦ setIntegral_congr_set hAE⟩⟩
  have hae1 : (fun x ↦ f x - c) =ᵐ[μ.restrict (H \ A)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem (hH.diff hA) fun x hx ↦ sub_nonneg.mpr (hin x hx.1).le)
      (hf.sub (integrable_const c)).integrableOn).mp (by linarith)
  have hHA_null : μ (H \ A) = 0 := by
    rw [show H \ A = {a | ¬a ∉ H \ A} by ext; simp]; refine ae_iff.mp ?_
    filter_upwards [(ae_restrict_iff' (hH.diff hA)).mp hae1] with x hx hmem
    linarith [hin x hmem.1, show f x - c = 0 from hx hmem]
  exact ae_eq_set.mpr ⟨(measureReal_eq_zero_iff (measure_ne_top μ (A \ H))).mp <| by
    rw [← hdiff, measureReal_def, hHA_null, ENNReal.toReal_zero], hHA_null⟩

private lemma setIntegral_ge_of_lt_of_measureReal_eq {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : Integrable f μ) {A H : Set E} (hA : MeasurableSet A) (hH : MeasurableSet H)
    (hmeas : μ.real A = μ.real H) {c : ℝ} (hin : ∀ x ∈ H, f x < c) (hout : ∀ x ∉ H, c ≤ f x) :
    ∫ x in H, f x ∂μ ≤ ∫ x in A, f x ∂μ ∧
      (∫ x in A, f x ∂μ = ∫ x in H, f x ∂μ ↔ A =ᵐ[μ] H) := by
  obtain ⟨hle, heq_iff⟩ := setIntegral_le_of_lt_of_measureReal_eq hf.neg hA hH hmeas
    (c := -c) (fun x hx ↦ neg_lt_neg (hin x hx)) (fun x hx ↦ neg_le_neg (hout x hx))
  simp only [Pi.neg_apply, integral_neg, neg_inj] at hle heq_iff
  exact ⟨by linarith, heq_iff⟩

end BathtubMeasure

section ShiftWeights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_shiftWeight (y : E) :
    Integrable (fun x : E ↦ Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫_ℝ)) (stdGaussian E) := by
  rw [show (fun x : E ↦ Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫_ℝ)) =
      fun x ↦ Real.exp (-‖y‖ ^ 2 / 2) * Real.exp (-1 * ⟪y, x⟫_ℝ) by
    funext x; rw [← Real.exp_add, real_inner_comm x y]; congr 1; ring]
  exact ((hasSubgaussianMGF_inner_stdGaussian y).integrable_exp_mul (-1)).const_mul _

private lemma stdGaussian_real_vadd_eq_setIntegral {K : Set E} (hK : MeasurableSet K) (y : E) :
    (stdGaussian E).real (y +ᵥ K) =
      ∫ x in K, Real.exp (-‖y‖ ^ 2 / 2 - ⟪x, y⟫_ℝ) ∂stdGaussian E := by
  rw [measureReal_def, stdGaussian_vadd_eq_lintegral hK y,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_shiftWeight y).integrableOn
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (setIntegral_nonneg hK fun _ _ ↦ (Real.exp_pos _).le)]

private lemma shift_upper_pos {ν : E} (hν : ‖ν‖ = 1) {A : Set E} (hA : MeasurableSet A)
    {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t) {lam : ℝ}
    (hlam : 0 < lam) :
    (stdGaussian E).real ((lam • ν) +ᵥ A) ≤ cdf (gaussianReal 0 1) (t + lam) ∧
      ((stdGaussian E).real ((lam • ν) +ᵥ A) = cdf (gaussianReal 0 1) (t + lam) ↔
        A =ᵐ[stdGaussian E] {x : E | ⟪x, ν⟫_ℝ < t}) := by
  have hH : MeasurableSet {x : E | ⟪x, ν⟫_ℝ < t} := measurableSet_lt (by fun_prop) measurable_const
  rw [stdGaussian_real_vadd_eq_setIntegral hA (lam • ν),
    ← show (stdGaussian E).real ((lam • ν) +ᵥ {x : E | ⟪x, ν⟫_ℝ < t}) =
        cdf (gaussianReal 0 1) (t + lam) by
      rw [vadd_setOf_inner_lt hν lam t, stdGaussian_real_setOf_inner_lt hν (t + lam)],
    stdGaussian_real_vadd_eq_setIntegral hH (lam • ν)]
  exact setIntegral_le_of_lt_of_measureReal_eq (integrable_shiftWeight (lam • ν)) hA hH
    (by rw [hAt, stdGaussian_real_setOf_inner_lt hν t])
    (c := Real.exp (-‖lam • ν‖ ^ 2 / 2 - lam * t))
    (fun x hx ↦ Real.exp_lt_exp.mpr <| by
      rw [inner_smul_right]; linarith [mul_lt_mul_of_pos_left hx hlam])
    (fun x hx ↦ Real.exp_le_exp.mpr <| by
      rw [inner_smul_right]; linarith [mul_le_mul_of_nonneg_left (not_lt.mp hx) hlam.le])

private lemma shift_lower_pos {ν : E} (hν : ‖ν‖ = 1) {A : Set E} (hA : MeasurableSet A)
    {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t) {lam : ℝ}
    (hlam : 0 < lam) :
    cdf (gaussianReal 0 1) (t - lam) ≤ (stdGaussian E).real ((lam • ν) +ᵥ A) ∧
      ((stdGaussian E).real ((lam • ν) +ᵥ A) = cdf (gaussianReal 0 1) (t - lam) ↔
        A =ᵐ[stdGaussian E] {x : E | -t < ⟪x, ν⟫_ℝ}) := by
  have hH : MeasurableSet {x : E | -t < ⟪x, ν⟫_ℝ} := measurableSet_lt measurable_const (by fun_prop)
  rw [stdGaussian_real_vadd_eq_setIntegral hA (lam • ν),
    ← show (stdGaussian E).real ((lam • ν) +ᵥ {x : E | -t < ⟪x, ν⟫_ℝ}) =
        cdf (gaussianReal 0 1) (t - lam) by
      rw [vadd_setOf_lt_inner hν lam (-t), show -t + lam = -(t - lam) by ring,
        stdGaussian_real_setOf_lt_inner hν (t - lam)],
    stdGaussian_real_vadd_eq_setIntegral hH (lam • ν)]
  exact setIntegral_ge_of_lt_of_measureReal_eq (integrable_shiftWeight (lam • ν)) hA hH
    (by rw [hAt, stdGaussian_real_setOf_lt_inner hν t])
    (c := Real.exp (-‖lam • ν‖ ^ 2 / 2 - lam * (-t)))
    (fun x hx ↦ Real.exp_lt_exp.mpr <| by
      rw [inner_smul_right]; linarith [mul_lt_mul_of_pos_left hx hlam])
    (fun x hx ↦ Real.exp_le_exp.mpr <| by
      rw [inner_smul_right]; linarith [mul_le_mul_of_nonneg_left (not_lt.mp hx) hlam.le])

end ShiftWeights

/-! ### 3. Li–Kuelbs Gaussian Shift Inequalities and Equality Characterizations -/

section ShiftInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Li–Kuelbs Gaussian shift upper bound**: for measurable `A : Set E` with
`(stdGaussian E).real A = cdf (gaussianReal 0 1) t`, unit `ν`, and `lam : ℝ`,
`(stdGaussian E).real ((lam • ν) +ᵥ A) ≤ cdf (gaussianReal 0 1) (t + |lam|)`. -/
theorem stdGaussian_vadd_le_cdf_add_abs {ν : E} (hν : ‖ν‖ = 1) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t)
    (lam : ℝ) :
    (stdGaussian E).real ((lam • ν) +ᵥ A) ≤ cdf (gaussianReal 0 1) (t + |lam|) := by
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hup := (shift_upper_pos (show ‖-ν‖ = 1 by simpa using hν) hA hAt (neg_pos.mpr hneg)).1
    rw [neg_smul_neg] at hup; rwa [abs_of_neg hneg]
  · simp [hAt]
  · simpa [abs_of_pos hpos] using (shift_upper_pos hν hA hAt hpos).1

/-- **Li–Kuelbs Gaussian shift lower bound**: for measurable `A : Set E` with
`(stdGaussian E).real A = cdf (gaussianReal 0 1) t`, unit `ν`, and `lam : ℝ`,
`cdf (gaussianReal 0 1) (t - |lam|) ≤ (stdGaussian E).real ((lam • ν) +ᵥ A)`. -/
theorem cdf_sub_abs_le_stdGaussian_vadd {ν : E} (hν : ‖ν‖ = 1) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t)
    (lam : ℝ) :
    cdf (gaussianReal 0 1) (t - |lam|) ≤ (stdGaussian E).real ((lam • ν) +ᵥ A) := by
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hlo := (shift_lower_pos (show ‖-ν‖ = 1 by simpa using hν) hA hAt (neg_pos.mpr hneg)).1
    rw [neg_smul_neg] at hlo; rwa [abs_of_neg hneg]
  · simp [hAt]
  · simpa [abs_of_pos hpos] using (shift_lower_pos hν hA hAt hpos).1

/-- Equality characterization in the upper shift bound for `0 < lam`. -/
theorem stdGaussian_vadd_eq_cdf_add_iff_of_pos {ν : E} (hν : ‖ν‖ = 1) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t)
    {lam : ℝ} (hlam : 0 < lam) :
    (stdGaussian E).real ((lam • ν) +ᵥ A) = cdf (gaussianReal 0 1) (t + lam) ↔
      A =ᵐ[stdGaussian E] {x : E | ⟪x, ν⟫_ℝ < t} :=
  (shift_upper_pos hν hA hAt hlam).2

/-- Equality characterization in the lower shift bound for `0 < lam`. -/
theorem stdGaussian_vadd_eq_cdf_sub_iff_of_pos {ν : E} (hν : ‖ν‖ = 1) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t)
    {lam : ℝ} (hlam : 0 < lam) :
    (stdGaussian E).real ((lam • ν) +ᵥ A) = cdf (gaussianReal 0 1) (t - lam) ↔
      A =ᵐ[stdGaussian E] {x : E | -t < ⟪x, ν⟫_ℝ} :=
  (shift_lower_pos hν hA hAt hlam).2

/-- Equality characterization in the upper shift bound for `lam < 0`. -/
theorem stdGaussian_vadd_eq_cdf_add_abs_iff_of_neg {ν : E} (hν : ‖ν‖ = 1) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t)
    {lam : ℝ} (hlam : lam < 0) :
    (stdGaussian E).real ((lam • ν) +ᵥ A) = cdf (gaussianReal 0 1) (t + |lam|) ↔
      A =ᵐ[stdGaussian E] {x : E | -t < ⟪x, ν⟫_ℝ} := by
  have heq := (shift_upper_pos (show ‖-ν‖ = 1 by simpa using hν) hA hAt (neg_pos.mpr hlam)).2
  rw [neg_smul_neg] at heq; rw [abs_of_neg hlam]; simpa [inner_neg_right, neg_lt] using heq

/-- Equality characterization in the lower shift bound for `lam < 0`. -/
theorem stdGaussian_vadd_eq_cdf_sub_abs_iff_of_neg {ν : E} (hν : ‖ν‖ = 1) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t)
    {lam : ℝ} (hlam : lam < 0) :
    (stdGaussian E).real ((lam • ν) +ᵥ A) = cdf (gaussianReal 0 1) (t - |lam|) ↔
      A =ᵐ[stdGaussian E] {x : E | ⟪x, ν⟫_ℝ < t} := by
  have heq := (shift_lower_pos (show ‖-ν‖ = 1 by simpa using hν) hA hAt (neg_pos.mpr hlam)).2
  rw [neg_smul_neg] at heq; rw [abs_of_neg hlam]; simpa [inner_neg_right, lt_neg] using heq

/-- Combined equality characterization in the upper Li–Kuelbs shift inequality for `lam ≠ 0`. -/
theorem stdGaussian_vadd_eq_cdf_add_abs_iff {ν : E} (hν : ‖ν‖ = 1) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t)
    {lam : ℝ} (hlam : lam ≠ 0) :
    (stdGaussian E).real ((lam • ν) +ᵥ A) = cdf (gaussianReal 0 1) (t + |lam|) ↔
      if 0 < lam then A =ᵐ[stdGaussian E] {x : E | ⟪x, ν⟫_ℝ < t}
      else A =ᵐ[stdGaussian E] {x : E | -t < ⟪x, ν⟫_ℝ} := by
  rcases hlam.lt_or_gt with hneg | hpos
  · rw [ite_eq_right hneg.not_gt]; exact stdGaussian_vadd_eq_cdf_add_abs_iff_of_neg hν hA hAt hneg
  · rw [ite_eq_left hpos, abs_of_pos hpos]
    exact stdGaussian_vadd_eq_cdf_add_iff_of_pos hν hA hAt hpos

/-- Combined equality characterization in the lower Li–Kuelbs shift inequality for `lam ≠ 0`. -/
theorem stdGaussian_vadd_eq_cdf_sub_abs_iff {ν : E} (hν : ‖ν‖ = 1) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t)
    {lam : ℝ} (hlam : lam ≠ 0) :
    (stdGaussian E).real ((lam • ν) +ᵥ A) = cdf (gaussianReal 0 1) (t - |lam|) ↔
      if 0 < lam then A =ᵐ[stdGaussian E] {x : E | -t < ⟪x, ν⟫_ℝ}
      else A =ᵐ[stdGaussian E] {x : E | ⟪x, ν⟫_ℝ < t} := by
  rcases hlam.lt_or_gt with hneg | hpos
  · rw [ite_eq_right hneg.not_gt]; exact stdGaussian_vadd_eq_cdf_sub_abs_iff_of_neg hν hA hAt hneg
  · rw [ite_eq_left hpos, abs_of_pos hpos]
    exact stdGaussian_vadd_eq_cdf_sub_iff_of_pos hν hA hAt hpos

/-- Negative-shift lower bound: for `0 < d` and `‖ν‖ = 1`,
`cdf (gaussianReal 0 1) (t - d) ≤ (stdGaussian E).real ((-d • ν) +ᵥ A)`. -/
theorem cdf_sub_le_stdGaussian_vadd_neg {ν : E} (hν : ‖ν‖ = 1) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t)
    {d : ℝ} (hd : 0 < d) :
    cdf (gaussianReal 0 1) (t - d) ≤ (stdGaussian E).real ((-d • ν) +ᵥ A) := by
  simpa [abs_of_neg (neg_lt_zero.mpr hd)] using cdf_sub_abs_le_stdGaussian_vadd hν hA hAt (-d)

/-- Negative-shift equality characterization: for `0 < d` and `‖ν‖ = 1`, equality holds in
`PaperLib.ProbabilityTheory.cdf_sub_le_stdGaussian_vadd_neg` iff
`A =ᵐ[stdGaussian E] {x | ⟪x, ν⟫_ℝ < t}`. -/
theorem stdGaussian_vadd_neg_eq_cdf_sub_iff {ν : E} (hν : ‖ν‖ = 1) {A : Set E}
    (hA : MeasurableSet A) {t : ℝ} (hAt : (stdGaussian E).real A = cdf (gaussianReal 0 1) t)
    {d : ℝ} (hd : 0 < d) :
    (stdGaussian E).real ((-d • ν) +ᵥ A) = cdf (gaussianReal 0 1) (t - d) ↔
      A =ᵐ[stdGaussian E] {x : E | ⟪x, ν⟫_ℝ < t} := by
  simpa [abs_of_neg (neg_lt_zero.mpr hd)] using
    stdGaussian_vadd_eq_cdf_sub_abs_iff_of_neg hν hA hAt (neg_lt_zero.mpr hd)

end ShiftInequalities

/-! ### 4. Sharpness Witness at Zero Shift -/

section ZeroShiftWitness

private lemma stdGaussian_fin_one_map_coord :
    (stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) =
      gaussianReal 0 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he₀_sq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [e₀]
  have he₀ : ‖e₀‖ = 1 := by nlinarith [norm_nonneg e₀]
  simpa [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, e₀⟫_ℝ) = fun x ↦ x 0 by
    funext x; simp [PiLp.inner_apply, e₀]] using stdGaussian_map_inner he₀

private lemma stdGaussian_fin_one_real_Icc_mem_Ioo :
    (stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} ∈ Set.Ioo 0 1 := by
  rw [show (stdGaussian (EuclideanSpace ℝ (Fin 1))).real
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} =
      (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) by
      rw [← stdGaussian_fin_one_map_coord, map_measureReal_apply (by fun_prop) measurableSet_Icc]
      rfl,
    show (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) =
      cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1) by
    simpa using TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (l := -1) (r := 1) (by norm_num) Set.Ioo_subset_Icc_self Subset.rfl]
  exact ⟨sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)),
    by linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1,
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-1)]⟩

private lemma not_ae_eq_setOf_inner_lt_Icc (ν : EuclideanSpace ℝ (Fin 1)) (c : ℝ) :
    ¬ ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1 : ℝ) 1} =ᵐ[stdGaussian _]
        {x : EuclideanSpace ℝ (Fin 1) | ⟪x, ν⟫_ℝ < c}) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin 1))
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
  intro hAE
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪x, ν⟫_ℝ = x 0 * ν 0 := fun x ↦ by
    simp [PiLp.inner_apply, mul_comm]
  have hnull_real : γ.real ({x | ⟪x, ν⟫_ℝ < c} \ A) = 0 := by
    simp [measureReal_def, show γ ({x | ⟪x, ν⟫_ℝ < c} \ A) = 0 from (ae_eq_set.mp hAE).2]
  have hmap_real (s : Set ℝ) (hs : MeasurableSet s) :
      γ.real {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ s} = (gaussianReal 0 1).real s := by
    rw [← stdGaussian_fin_one_map_coord, map_measureReal_apply (by fun_prop) hs]; rfl
  rcases lt_trichotomy (ν 0) 0 with hneg | hzero | hpos
  · let M : ℝ := max 1 (c / ν 0) + 1
    have hsub : {x : EuclideanSpace ℝ (Fin 1) | M < x 0} ⊆ {x | ⟪x, ν⟫_ℝ < c} \ A :=
      fun x (hx : M < x 0) ↦ ⟨by
        change ⟪x, ν⟫_ℝ < c; rw [hcoord]
        exact (div_lt_iff_of_neg hneg).mp (by linarith [le_max_right (1 : ℝ) (c / ν 0)]),
        fun hxA ↦ not_le_of_gt (by linarith [le_max_left (1 : ℝ) (c / ν 0)]) hxA.2⟩
    have hle := (measureReal_mono hsub).trans_eq hnull_real
    rw [show {x : EuclideanSpace ℝ (Fin 1) | M < x 0} = {x | x 0 ∈ Set.Ioi M} from rfl,
      hmap_real _ measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero M] at hle
    have := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-M)
    simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one] at hle; linarith
  · obtain ⟨h0_lt, hlt_1⟩ := stdGaussian_fin_one_real_Icc_mem_Ioo
    by_cases hc : 0 < c
    · linarith [show γ.real A = 1 by
        rw [measureReal_congr hAE, show {x : EuclideanSpace ℝ (Fin 1) | ⟪x, ν⟫_ℝ < c} =
          Set.univ by ext x; simp [hcoord, hzero, hc], probReal_univ]]
    · linarith [show γ.real A = 0 by
        rw [measureReal_congr hAE, show {x : EuclideanSpace ℝ (Fin 1) | ⟪x, ν⟫_ℝ < c} =
          ∅ by ext x; simp [hcoord, hzero, hc], measureReal_empty]]
  · let M : ℝ := min (-1) (c / ν 0) - 1
    have hsub : {x : EuclideanSpace ℝ (Fin 1) | x 0 < M} ⊆ {x | ⟪x, ν⟫_ℝ < c} \ A :=
      fun x (hx : x 0 < M) ↦ ⟨by
        change ⟪x, ν⟫_ℝ < c; rw [hcoord]
        exact (lt_div_iff₀ hpos).mp (by linarith [min_le_right (-1 : ℝ) (c / ν 0)]),
        fun hxA ↦ not_le_of_gt (by linarith [min_le_left (-1 : ℝ) (c / ν 0)]) hxA.1⟩
    have hle := (measureReal_mono hsub).trans_eq hnull_real
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    rw [show {x : EuclideanSpace ℝ (Fin 1) | x 0 < M} = {x | x 0 ∈ Set.Iio M} from rfl,
      hmap_real _ measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real] at hle
    linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero M]

/-- **Sharpness witness at `lam = 0`**: on `EuclideanSpace ℝ (Fin 1)`, `A = {x | x 0 ∈ Icc (-1) 1}`
has Gaussian measure `cdf (gaussianReal 0 1) t` for some `t : ℝ` and achieves equality at `lam = 0`,
yet is not `stdGaussian`-a.e. equal to any half-space `{x | ⟪x, ν⟫_ℝ < c}` or
`{x | c < ⟪x, ν⟫_ℝ}`. -/
theorem exists_not_ae_eq_halfSpace_of_stdGaussian_zero_shift :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1))) (t : ℝ),
      MeasurableSet A ∧
      (stdGaussian (EuclideanSpace ℝ (Fin 1))).real A = cdf (gaussianReal 0 1) t ∧
      (∀ ν : EuclideanSpace ℝ (Fin 1), ‖ν‖ = 1 →
        (stdGaussian (EuclideanSpace ℝ (Fin 1))).real (((0 : ℝ) • ν) +ᵥ A) =
          cdf (gaussianReal 0 1) (t + |(0 : ℝ)|) ∧
        (stdGaussian (EuclideanSpace ℝ (Fin 1))).real (((0 : ℝ) • ν) +ᵥ A) =
          cdf (gaussianReal 0 1) (t - |(0 : ℝ)|)) ∧
      (∀ ν : EuclideanSpace ℝ (Fin 1), ∀ c : ℝ,
        ¬ A =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin 1))] {x | ⟪x, ν⟫_ℝ < c} ∧
        ¬ A =ᵐ[stdGaussian (EuclideanSpace ℝ (Fin 1))] {x | c < ⟪x, ν⟫_ℝ}) := by
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
  let p : ℝ := (stdGaussian (EuclideanSpace ℝ (Fin 1))).real A
  obtain ⟨hp_pos, hp_lt_one⟩ := stdGaussian_fin_one_real_Icc_mem_Ioo
  let t : ℝ := Real.sqrt 2 * Real.erfInv (2 * p - 1)
  have ht_eq : p = cdf (gaussianReal 0 1) t := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one,
      show t / Real.sqrt 2 = Real.erfInv (2 * p - 1) by
        dsimp only [t]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne'],
      Real.erf_erfInv ⟨by linarith, by linarith⟩]; ring
  refine ⟨A, t, measurableSet_Icc.preimage (by fun_prop), ht_eq,
    fun ν _ ↦ by simpa using ht_eq, fun ν c ↦ ⟨not_ae_eq_setOf_inner_lt_Icc ν c, ?_⟩⟩
  rw [show {x : EuclideanSpace ℝ (Fin 1) | c < ⟪x, ν⟫_ℝ} =
    {x : EuclideanSpace ℝ (Fin 1) | ⟪x, -ν⟫_ℝ < -c} by ext x; simp [inner_neg_right]]
  exact not_ae_eq_setOf_inner_lt_Icc (-ν) (-c)

end ZeroShiftWitness

end PaperLib.ProbabilityTheory
