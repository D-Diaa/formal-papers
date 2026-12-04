module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Quantitative Ingham Inequality: Tent Kernel, Upper Bound, and Cosine Window

This module develops the constants, exponential sums, tent kernel Fourier transform,
quantitative Ingham upper bound, and Plancherel–Parseval cosine-window estimates in Lean with
standard Lean axioms:

1. **Ingham constants and exponential sums** (`Fourier.inghamLowerConst`,
   `Fourier.inghamUpperConst`, `Fourier.inghamExpSum`).
2. **Tent kernel and upper bound (`Fourier.tentKernel`, `Fourier.fourier_tentKernel_eq`,
   `Fourier.sum_sinc_sq_le_of_separated`, `Fourier.ingham_upper_bound`,
   `Fourier.ingham_upper_bound_neg`, `Fourier.ingham_upper_bound_ge_one`,
   `Fourier.ingham_upper_bound_ge_one_neg`)**.
3. **Cosine window and lower-bound kernel (`Fourier.inghamCosProfile`, `Fourier.inghamSinProfile`,
   `Fourier.inghamCosWindow`, `Fourier.inghamPsi`)** together with the pointwise bound
   `Fourier.inghamPsi_le`, integrability, total mass `(δ^2 - 1) / 8`, and frequency-annihilation
   identity for `|ζ| ≥ 1`.

## Main declarations

* `Fourier.inghamLowerConst`, `Fourier.inghamUpperConst`, `Fourier.inghamExpSum`
* `Fourier.tentKernel`, `Fourier.fourier_tentKernel_eq`, `Fourier.sum_sinc_sq_le_of_separated`
* `Fourier.ingham_upper_bound`, `Fourier.ingham_upper_bound_neg`,
  `Fourier.ingham_upper_bound_ge_one`, `Fourier.ingham_upper_bound_ge_one_neg`
* `Fourier.inghamCosProfile`, `Fourier.inghamSinProfile`, `Fourier.inghamCosWindow`,
  `Fourier.inghamPsi`, `Fourier.inghamPsi_le`, `Fourier.integrable_inghamPsi`,
  `Fourier.integral_inghamPsi`, `Fourier.integral_inghamPsi_mul_cexp_eq_zero`,
  `Fourier.integrable_inghamPsi_mul_cexp`, `Fourier.inghamExpSum_add`,
  `Fourier.continuous_inghamExpSum`, `Fourier.norm_inghamExpSum_sq_eq_sum`
-/

public section
noncomputable section

open Complex MeasureTheory Real Set Filter Finset
open scoped FourierTransform ComplexConjugate ENNReal Topology

namespace Fourier

/-! ### 1. Ingham Constants and Exponential Sums -/

section ConstantsAndExpSum

/-- Explicit lower constant in Ingham's inequality for separation `δ > 1`:
`(π ^ 2 / 8) * ((δ ^ 2 - 1) / δ ^ 3)` for `δ ≤ 2`, and `π ^ 2 / 64` for `δ > 2`. -/
def inghamLowerConst (δ : ℝ) : ℝ :=
  if δ ≤ 2 then (Real.pi ^ 2 / 8) * ((δ ^ 2 - 1) / δ ^ 3) else Real.pi ^ 2 / 64

/-- Definitional unfolding of `Fourier.inghamLowerConst`. -/
theorem inghamLowerConst_def (δ : ℝ) :
    inghamLowerConst δ =
      if δ ≤ 2 then (Real.pi ^ 2 / 8) * ((δ ^ 2 - 1) / δ ^ 3) else Real.pi ^ 2 / 64 := by rfl

/-- Evaluation of `Fourier.inghamLowerConst` on `δ ≤ 2`. -/
theorem inghamLowerConst_le_two {δ : ℝ} (hδ : δ ≤ 2) :
    inghamLowerConst δ = (Real.pi ^ 2 / 8) * ((δ ^ 2 - 1) / δ ^ 3) :=
  ite_eq_left hδ

/-- Evaluation of `Fourier.inghamLowerConst` on `2 < δ`. -/
theorem inghamLowerConst_gt_two {δ : ℝ} (hδ : 2 < δ) :
    inghamLowerConst δ = Real.pi ^ 2 / 64 :=
  ite_eq_right (not_le_of_gt hδ)

/-- For `2 ≤ δ`, `Real.pi ^ 2 / 64 ≤ inghamLowerConst δ`. -/
theorem inghamLowerConst_two_le {δ : ℝ} (hδ : 2 ≤ δ) :
    Real.pi ^ 2 / 64 ≤ inghamLowerConst δ := by
  rcases hδ.eq_or_lt with rfl | hgt
  · rw [inghamLowerConst_le_two le_rfl]
    have hpi : 0 ≤ Real.pi ^ 2 := sq_nonneg _
    nlinarith
  · rw [inghamLowerConst_gt_two hgt]

/-- For `1 < δ`, `0 < inghamLowerConst δ`. -/
theorem inghamLowerConst_pos {δ : ℝ} (hδ : 1 < δ) : 0 < inghamLowerConst δ := by
  by_cases hle : δ ≤ 2
  · rw [inghamLowerConst_le_two hle]
    have h1 : 0 < δ ^ 2 - 1 := by nlinarith
    have h2 : 0 < δ ^ 3 := by positivity
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    positivity
  · rw [inghamLowerConst_gt_two (lt_of_not_ge hle)]
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    positivity

/-- For `0 < δ < 1`, the formula `inghamLowerConst δ` is strictly negative. -/
theorem inghamLowerConst_neg_of_pos_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    inghamLowerConst δ < 0 := by
  rw [inghamLowerConst_le_two (by linarith)]
  have h1 : δ ^ 2 - 1 < 0 := by nlinarith
  have h2 : 0 < δ ^ 3 := by positivity
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos h1 h2)

/-- Explicit upper constant `2 * (1 + 1 / (3 * δ ^ 2))` in Ingham's inequality. -/
def inghamUpperConst (δ : ℝ) : ℝ := 2 * (1 + 1 / (3 * δ ^ 2))

/-- Definitional unfolding of `Fourier.inghamUpperConst`. -/
theorem inghamUpperConst_def (δ : ℝ) :
    inghamUpperConst δ = 2 * (1 + 1 / (3 * δ ^ 2)) := by rfl

/-- `Fourier.inghamUpperConst δ` is strictly positive for every `δ : ℝ`. -/
theorem inghamUpperConst_pos (δ : ℝ) : 0 < inghamUpperConst δ := by
  rw [inghamUpperConst_def]
  have : 0 ≤ 1 / (3 * δ ^ 2) := by positivity
  linarith

/-- Comparison with the Jam–Saba upper constant: for `1 ≤ δ`,
`inghamUpperConst δ ≤ 2 * (δ + 1) / δ`. -/
theorem inghamUpperConst_le_jamSaba {δ : ℝ} (hδ : 1 ≤ δ) :
    inghamUpperConst δ ≤ 2 * (δ + 1) / δ := by
  rw [inghamUpperConst_def]
  have hδ0 : 0 < δ := by linarith
  have hle : 1 / (3 * δ ^ 2) ≤ 1 / δ := by
    rw [div_le_div_iff₀ (by positivity) hδ0]
    nlinarith
  have hsum : 2 * (1 + 1 / δ) = 2 * (δ + 1) / δ := by field_simp [hδ0.ne']
  linarith

/-- Ratio bound between the Jam–Saba upper constant and `inghamLowerConst`: for `1 < δ`,
`(2 * (δ + 1) / δ) / inghamLowerConst δ ≤ (256 / Real.pi ^ 2) / min (δ - 1) 1`. -/
theorem inghamUpperConst_div_inghamLowerConst_le {δ : ℝ} (hδ : 1 < δ) :
    (2 * (δ + 1) / δ) / inghamLowerConst δ ≤ (256 / Real.pi ^ 2) / min (δ - 1) 1 := by
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hδ0 : 0 < δ := by linarith
  by_cases hle : δ ≤ 2
  · have hmin : min (δ - 1) 1 = δ - 1 := min_eq_left (by linarith)
    rw [hmin, inghamLowerConst_le_two hle]
    have hlhs : (2 * (δ + 1) / δ) / ((Real.pi ^ 2 / 8) * ((δ ^ 2 - 1) / δ ^ 3)) =
        (16 * δ ^ 2 / Real.pi ^ 2) / (δ - 1) := by
      have hdm : δ - 1 ≠ 0 := by linarith
      have hdp : δ + 1 ≠ 0 := by linarith
      rw [show δ ^ 2 - 1 = (δ - 1) * (δ + 1) by ring]
      field_simp [hδ0.ne', hpi.ne', hdm, hdp]
      ring
    rw [hlhs]
    refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hpi.le) (by linarith)
    nlinarith
  · have hgt : 2 < δ := lt_of_not_ge hle
    have hmin : min (δ - 1) 1 = 1 := min_eq_right (by linarith)
    rw [hmin, inghamLowerConst_gt_two hgt, div_one]
    have hlhs : (2 * (δ + 1) / δ) / (Real.pi ^ 2 / 64) =
        (128 * (δ + 1) / δ) / Real.pi ^ 2 := by
      field_simp [hδ0.ne', hpi.ne']
      ring
    rw [hlhs]
    refine div_le_div_of_nonneg_right ?_ hpi.le
    rw [div_le_iff₀ hδ0]
    linarith

/-- Finite complex exponential sum `∑ k ∈ S, c k * exp (2π i (ξ k * t))`. -/
def inghamExpSum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))

/-- Definitional unfolding of `Fourier.inghamExpSum`. -/
theorem inghamExpSum_def {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) :
    inghamExpSum S c ξ t =
      ∑ k ∈ S, c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ)) := by rfl

@[simp]
theorem inghamExpSum_empty {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) :
    inghamExpSum ∅ c ξ t = 0 := by
  simp [inghamExpSum_def]

@[simp]
theorem inghamExpSum_zero_right {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) :
    inghamExpSum S c ξ 0 = ∑ k ∈ S, c k := by
  simp [inghamExpSum_def]

/-- Negating the frequencies converts `inghamExpSum` into the negative-sign exponential sum
`∑ k ∈ S, c k * exp (-2π i (ξ k * t))`. -/
theorem inghamExpSum_neg_freq {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) (t : ℝ) :
    inghamExpSum S c (-ξ) t =
      ∑ k ∈ S, c k * Complex.exp (-2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ)) := by
  rw [inghamExpSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2; simp only [Pi.neg_apply, neg_mul, Complex.ofReal_neg]; ring

/-- Translating `t ↦ u + h₀` shifts the phases of `inghamExpSum` into the coefficients. -/
theorem inghamExpSum_add {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    (u h₀ : ℝ) :
    inghamExpSum S c ξ (u + h₀) =
      inghamExpSum S (fun k ↦ c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * h₀ : ℝ) : ℂ)))
        ξ u := by
  simp only [inghamExpSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : 2 * Real.pi * Complex.I * ((ξ k * (u + h₀) : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * ((ξ k * h₀ : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * ((ξ k * u : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.exp_add]; ring

/-- Continuity of `inghamExpSum` in `t`. -/
theorem continuous_inghamExpSum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ) :
    Continuous (inghamExpSum S c ξ) := by
  unfold inghamExpSum; fun_prop

/-- Expansion of `‖inghamExpSum S c ξ t‖ ^ 2` into a double sum over `S × S`. -/
theorem norm_inghamExpSum_sq_eq_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    (t : ℝ) :
    ‖inghamExpSum S c ξ t‖ ^ 2 =
      ∑ j ∈ S, ∑ k ∈ S,
        ((c j * starRingEnd ℂ (c k)) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * t : ℝ) : ℂ))).re := by
  have h1 : (‖inghamExpSum S c ξ t‖ ^ 2 : ℂ) =
      inghamExpSum S c ξ t * starRingEnd ℂ (inghamExpSum S c ξ t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre : ‖inghamExpSum S c ξ t‖ ^ 2 =
      (inghamExpSum S c ξ t * starRingEnd ℂ (inghamExpSum S c ξ t)).re := by
    rw [← Complex.ofReal_re (‖inghamExpSum S c ξ t‖ ^ 2), Complex.ofReal_pow, h1]
  rw [hre, inghamExpSum_def, map_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hstar : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [map_mul, hstar]; congr 1
  calc (c j * Complex.exp (2 * Real.pi * Complex.I * ((ξ j * t : ℝ) : ℂ))) *
        (starRingEnd ℂ (c k) * Complex.exp (-2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ)))
      = (c j * starRingEnd ℂ (c k)) *
          (Complex.exp (2 * Real.pi * Complex.I * ((ξ j * t : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))) := by ring
    _ = (c j * starRingEnd ℂ (c k)) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * t : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

end ConstantsAndExpSum

/-! ### 2. Tent Kernel and Ingham Upper Bound -/

section UpperBound

/-- Tent (Fejér-type) kernel `w(t) = max (1 - |t|) 0`, supported on `[-1, 1]`. -/
def tentKernel (t : ℝ) : ℝ := max (1 - |t|) 0

/-- Definitional unfolding of `Fourier.tentKernel`. -/
theorem tentKernel_def (t : ℝ) : tentKernel t = max (1 - |t|) 0 := by rfl

@[simp]
theorem tentKernel_zero : tentKernel 0 = 1 := by
  simp [tentKernel_def]

/-- `tentKernel` is everywhere nonnegative. -/
theorem tentKernel_nonneg (t : ℝ) : 0 ≤ tentKernel t := le_max_right _ _

/-- `tentKernel` is bounded below by `1 / 2` on `[-1 / 2, 1 / 2]`. -/
theorem half_le_tentKernel {t : ℝ} (ht : |t| ≤ 1 / 2) : 1 / 2 ≤ tentKernel t :=
  le_max_of_le_left (by linarith)

/-- `tentKernel` vanishes for `1 ≤ |t|`. -/
theorem tentKernel_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : tentKernel t = 0 :=
  max_eq_right (by linarith)

/-- `tentKernel` is continuous on `ℝ`. -/
theorem continuous_tentKernel : Continuous tentKernel := by unfold tentKernel; fun_prop

/-- `tentKernel` is integrable on `ℝ`. -/
theorem integrable_tentKernel : Integrable tentKernel := by
  have hcomp : HasCompactSupport tentKernel := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_
    intro t ht
    by_contra hmem
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    have habs : 1 ≤ |t| := by
      rcases hmem with hlt | hgt
      · exact le_trans (by linarith) (neg_le_abs t)
      · exact le_trans hgt.le (le_abs_self t)
    exact ht (tentKernel_eq_zero_of_one_le_abs habs)
  exact continuous_tentKernel.integrable_of_hasCompactSupport hcomp

private lemma intervalIntegral_one_sub_mul_cos_zero_one (η : ℝ) :
    ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (2 * Real.pi * η * t) =
      Real.sinc (Real.pi * η) ^ 2 / 2 := by
  by_cases hη : η = 0
  · subst hη
    simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - t) t := fun t _ ↦ by
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      exact ((hasDerivAt_id t).sub h2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    norm_num
  · set a : ℝ := 2 * Real.pi * η
    have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hη
    let F : ℝ → ℝ := fun t ↦ (1 - t) * Real.sin (a * t) / a - Real.cos (a * t) / a ^ 2
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - t) * Real.cos (a * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_of_eventuallyEq
          (.of_forall fun _ ↦ rfl) |>.congr_deriv (by norm_num)
      have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (a * x)) (Real.cos (a * t) * a) t :=
        (Real.hasDerivAt_sin (a * t)).comp t hlin
      have h3 : HasDerivAt (fun x : ℝ ↦ Real.cos (a * x)) (-Real.sin (a * t) * a) t :=
        (Real.hasDerivAt_cos (a * t)).comp t hlin
      refine ((h1.mul h2).div_const a |>.sub (h3.div_const (a ^ 2))).congr_deriv ?_
      field_simp [ha]; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * Real.cos (a * t)) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [show (fun t : ℝ ↦ (1 - t) * Real.cos (2 * Real.pi * η * t)) =
        fun t ↦ (1 - t) * Real.cos (a * t) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hF1 : F 1 = -Real.cos a / a ^ 2 := by simp [F, neg_div]
    have hF0 : F 0 = -1 / a ^ 2 := by simp [F, neg_div]
    rw [hF1, hF0]
    have hcos_sq : 1 - Real.cos a = 2 * Real.sin (Real.pi * η) ^ 2 := by
      rw [show a = 2 * (Real.pi * η) by simp [a]; ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * η)]
    have hpiη : Real.pi * η ≠ 0 := mul_ne_zero Real.pi_ne_zero hη
    rw [Real.sinc_of_ne_zero hpiη,
      show -Real.cos a / a ^ 2 - -1 / a ^ 2 = (1 - Real.cos a) / a ^ 2 by ring,
      hcos_sq, show a = 2 * (Real.pi * η) by simp [a]; ring]
    field_simp [hpiη]

/-- Explicit interval-integral identity for the tent kernel against a complex exponential:
`∫ t in (-1)..1, (tentKernel t : ℂ) * exp (2π i η t) = Real.sinc (π * η) ^ 2`. -/
theorem integral_tentKernel_mul_cexp (η : ℝ) :
    ∫ t in (-1 : ℝ)..1,
        (tentKernel t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) =
      ((Real.sinc (Real.pi * η) ^ 2 : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun t ↦
    (tentKernel t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))
  have hint1 : IntervalIntegrable f volume (-1) 0 :=
    ((continuous_ofReal.comp continuous_tentKernel).mul (by fun_prop)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable f volume 0 1 :=
    ((continuous_ofReal.comp continuous_tentKernel).mul (by fun_prop)).intervalIntegrable _ _
  change ∫ t in (-1 : ℝ)..1, f t = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hneg : ∫ t in (-1 : ℝ)..0, f t =
      ∫ t in (0 : ℝ)..1,
        ((1 - t : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) := by
    have hsub := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := 1)
    rw [neg_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htent : tentKernel (-t) = 1 - t := by
      rw [tentKernel_def, abs_neg, abs_of_nonneg ht.1]
      exact max_eq_left (by linarith [ht.2])
    simp only [f, htent]; congr 2; push_cast; ring
  have hpos : ∫ t in (0 : ℝ)..1, f t =
      ∫ t in (0 : ℝ)..1,
        ((1 - t : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htent : tentKernel t = 1 - t := by
      rw [tentKernel_def, abs_of_nonneg ht.1]
      exact max_eq_left (by linarith [ht.2])
    simp only [f, htent]
  rw [hneg, hpos, ← intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  have hcos : (fun t : ℝ ↦
      ((1 - t : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) +
      ((1 - t : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ (((2 : ℝ) * ((1 - t) * Real.cos (2 * Real.pi * η * t)) : ℝ) : ℂ) := by
    ext t
    have ha : -2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ) =
        (-((2 * Real.pi * η * t : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    have hb : 2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ) =
        ((2 * Real.pi * η * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, hb, neg_mul, Complex.exp_neg, Complex.exp_mul_I]
    have hinv : (Complex.cos (2 * Real.pi * η * t : ℝ) +
        Complex.sin (2 * Real.pi * η * t : ℝ) * Complex.I)⁻¹ =
        Complex.cos (2 * Real.pi * η * t : ℝ) -
          Complex.sin (2 * Real.pi * η * t : ℝ) * Complex.I := by
      have hid := Complex.cos_sq_add_sin_sq ((2 * Real.pi * η * t : ℝ) : ℂ)
      apply inv_eq_of_mul_eq_one_left
      calc (Complex.cos ↑(2 * Real.pi * η * t) - Complex.sin ↑(2 * Real.pi * η * t) * Complex.I) *
            (Complex.cos ↑(2 * Real.pi * η * t) + Complex.sin ↑(2 * Real.pi * η * t) * Complex.I)
          = Complex.cos ↑(2 * Real.pi * η * t) ^ 2 -
              Complex.sin ↑(2 * Real.pi * η * t) ^ 2 * Complex.I ^ 2 := by ring
        _ = Complex.cos ↑(2 * Real.pi * η * t) ^ 2 +
              Complex.sin ↑(2 * Real.pi * η * t) ^ 2 := by rw [Complex.I_sq]; ring
        _ = 1 := hid
    rw [hinv]
    push_cast; ring
  rw [hcos, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral_one_sub_mul_cos_zero_one]
  congr 1; ring

/-- The Fourier transform of `tentKernel` is `Real.sinc (π * η) ^ 2`. -/
theorem fourier_tentKernel_eq (η : ℝ) :
    𝓕 (fun t : ℝ ↦ (tentKernel t : ℂ)) η = ((Real.sinc (Real.pi * η) ^ 2 : ℝ) : ℂ) := by
  have h1 : 𝓕 (fun t : ℝ ↦ (tentKernel t : ℂ)) η =
      ∫ t : ℝ, (tentKernel t : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((-η) * t : ℝ) : ℂ)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  rw [h1]
  have hsupp : ∫ t : ℝ,
      (tentKernel t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((-η) * t : ℝ) : ℂ)) =
      ∫ t in Set.Ioc (-1 : ℝ) 1,
        (tentKernel t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((-η) * t : ℝ) : ℂ)) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    have habs : 1 ≤ |t| := by
      rcases ht with hle | hgt
      · exact le_trans (by linarith) (neg_le_abs t)
      · exact le_trans hgt.le (le_abs_self t)
    simp [tentKernel_eq_zero_of_one_le_abs habs]
  rw [hsupp, ← intervalIntegral.integral_of_le (by norm_num), integral_tentKernel_mul_cexp (-η),
    mul_neg, Real.sinc_neg]

private lemma sinc_pi_mul_sq_le_inv_sq {η : ℝ} (hη : η ≠ 0) :
    Real.sinc (Real.pi * η) ^ 2 ≤ 1 / (Real.pi ^ 2 * η ^ 2) := by
  have hpiη : Real.pi * η ≠ 0 := mul_ne_zero Real.pi_ne_zero hη
  rw [Real.sinc_of_ne_zero hpiη, div_pow]
  refine div_le_div₀ zero_le_one ?_ (by positivity) (le_of_eq (by ring))
  rw [← sq_abs (Real.sin (Real.pi * η))]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (Real.pi * η)) 2

/-- Summing `Real.sinc (π * (ξ j - ξ k)) ^ 2` over a `δ`-separated finite set `S` yields at most
`1 + 1 / (3 * δ ^ 2)`. -/
theorem sum_sinc_sq_le_of_separated {ι : Type*} (S : Finset ι) (ξ : ι → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) {j : ι} (hj : j ∈ S) :
    ∑ k ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 ≤ 1 + 1 / (3 * δ ^ 2) := by
  have hinj : Set.InjOn ξ S := fun a ha b hb hab ↦ by
    by_contra hne
    have hle := hsep a ha b hb hne
    rw [hab, sub_self, abs_zero] at hle; linarith
  set T : Finset ℝ := S.image ξ
  rw [show ∑ k ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 =
      ∑ y ∈ T, Real.sinc (Real.pi * (ξ j - y)) ^ 2 from
    (Finset.sum_image (f := fun y ↦ Real.sinc (Real.pi * (ξ j - y)) ^ 2) hinj).symm]
  set n : ℕ := T.card
  let e : Fin n ≃o T := T.orderIsoOfFin rfl
  rw [show ∑ y ∈ T, Real.sinc (Real.pi * (ξ j - y)) ^ 2 =
      ∑ b : Fin n, Real.sinc (Real.pi * (ξ j - (e b : ℝ))) ^ 2 by
    rw [← Finset.sum_coe_sort T]
    exact Fintype.sum_equiv e.symm _ _ fun y ↦ by simp]
  have hgap_step : ∀ (m : ℕ) (hm : m + 1 < n),
      δ ≤ (e ⟨m + 1, hm⟩ : ℝ) - (e ⟨m, Nat.lt_of_succ_lt hm⟩ : ℝ) := fun m hm ↦ by
    have h1 : (e ⟨m, Nat.lt_of_succ_lt hm⟩ : ℝ) ∈ T := (e ⟨m, Nat.lt_of_succ_lt hm⟩).2
    have h2 : (e ⟨m + 1, hm⟩ : ℝ) ∈ T := (e ⟨m + 1, hm⟩).2
    rcases Finset.mem_image.mp h1 with ⟨k1, hk1, hk1eq⟩
    rcases Finset.mem_image.mp h2 with ⟨k2, hk2, hk2eq⟩
    have hlt : (e ⟨m, Nat.lt_of_succ_lt hm⟩ : ℝ) < (e ⟨m + 1, hm⟩ : ℝ) :=
      e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    have hne : k1 ≠ k2 := fun h ↦ hlt.ne (by rw [← hk1eq, ← hk2eq, h])
    have hsep' := hsep k2 hk2 k1 hk1 hne.symm
    rw [hk1eq, hk2eq] at hsep'
    rwa [abs_of_pos (sub_pos.mpr hlt)] at hsep'
  have hgap : ∀ a b : Fin n, a.val ≤ b.val →
      ((b.val - a.val : ℕ) : ℝ) * δ ≤ (e b : ℝ) - (e a : ℝ) := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    have hstep_ind : ∀ (k : ℕ) (hk : a.val + k < n),
        (k : ℝ) * δ ≤ (e ⟨a.val + k, hk⟩ : ℝ) - (e a : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have ha_eq : (⟨a.val + 0, hk⟩ : Fin n) = a := Fin.ext (by simp)
        rw [ha_eq, Nat.cast_zero, zero_mul, sub_self]
      | succ k ih =>
        intro hk
        have hk0 : a.val + k < n := Nat.lt_of_succ_lt hk
        have ihm := ih hk0
        have hstep := hgap_step (a.val + k) hk
        have hidx : (⟨a.val + (k + 1), hk⟩ : Fin n) = ⟨a.val + k + 1, hk⟩ := Fin.ext rfl
        rw [hidx, Nat.cast_add, Nat.cast_one]
        linarith
    have hlt_n : a.val + d < n := by rw [← hd]; exact b.isLt
    have hb_eq : (⟨a.val + d, hlt_n⟩ : Fin n) = b := Fin.ext hd.symm
    have hd_sub : b.val - a.val = d := by omega
    rw [hd_sub]
    have hres := hstep_ind d hlt_n
    rwa [hb_eq] at hres
  have hjT : ξ j ∈ T := Finset.mem_image_of_mem ξ hj
  let a : Fin n := e.symm ⟨ξ j, hjT⟩
  have ha_eq : (e a : ℝ) = ξ j := by simp [a]
  have hterm : ∀ b : Fin n, b ≠ a →
      Real.sinc (Real.pi * (ξ j - (e b : ℝ))) ^ 2 ≤
        1 / (Real.pi ^ 2 * δ ^ 2 * ((Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) ^ 2)) := by
    intro b hba
    have hval_ne : b.val ≠ a.val := fun h ↦ hba (Fin.ext h)
    have hdist_pos : (0 : ℝ) < (Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) := by
      have : Int.natAbs ((b : ℤ) - (a : ℤ)) ≠ 0 := by rw [Int.natAbs_ne_zero]; omega
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero this)
    have hab_gap : (Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) * δ ≤ |ξ j - (e b : ℝ)| := by
      rw [← ha_eq]
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have h1 := hgap b a hlt.le
        have hnat : Int.natAbs ((b : ℤ) - (a : ℤ)) = a.val - b.val := by omega
        rw [hnat]; exact le_trans h1 (le_abs_self _)
      · have h1 := hgap a b hgt.le
        have hnat : Int.natAbs ((b : ℤ) - (a : ℤ)) = b.val - a.val := by omega
        rw [hnat, abs_sub_comm]; exact le_trans h1 (le_abs_self _)
    have hne0 : ξ j - (e b : ℝ) ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hab_gap
      linarith [mul_pos hdist_pos hδ]
    calc Real.sinc (Real.pi * (ξ j - (e b : ℝ))) ^ 2
        ≤ 1 / (Real.pi ^ 2 * (ξ j - (e b : ℝ)) ^ 2) := sinc_pi_mul_sq_le_inv_sq hne0
      _ = 1 / (Real.pi ^ 2 * |ξ j - (e b : ℝ)| ^ 2) := by rw [sq_abs]
      _ ≤ 1 / (Real.pi ^ 2 * ((Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) * δ) ^ 2) := by
          refine one_div_le_one_div_of_le (by positivity) ?_; gcongr
      _ = 1 / (Real.pi ^ 2 * δ ^ 2 * (Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) ^ 2) := by ring_nf
  have hsplit : ∑ b : Fin n, Real.sinc (Real.pi * (ξ j - (e b : ℝ))) ^ 2 =
      Real.sinc (Real.pi * (ξ j - (e a : ℝ))) ^ 2 +
        ∑ b ∈ Finset.univ.erase a, Real.sinc (Real.pi * (ξ j - (e b : ℝ))) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  have hdiag : Real.sinc (Real.pi * (ξ j - (e a : ℝ))) ^ 2 = 1 := by
    rw [ha_eq, sub_self, mul_zero, Real.sinc_zero, one_pow]
  have hoff : ∑ b ∈ Finset.univ.erase a, Real.sinc (Real.pi * (ξ j - (e b : ℝ))) ^ 2 ≤
      (1 / (Real.pi ^ 2 * δ ^ 2)) *
        ((∑ r ∈ Finset.range (n + 1), (1 : ℝ) / (r : ℝ) ^ 2) +
          ∑ r ∈ Finset.range (n + 1), (1 : ℝ) / (r : ℝ) ^ 2) := by
    have h1 : ∑ b ∈ Finset.univ.erase a, Real.sinc (Real.pi * (ξ j - (e b : ℝ))) ^ 2 ≤
        ∑ b ∈ Finset.univ.erase a,
          (1 / (Real.pi ^ 2 * δ ^ 2)) * ((1 : ℝ) / (Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      have hne : b ≠ a := (Finset.mem_erase.mp hb).1
      calc Real.sinc (Real.pi * (ξ j - (e b : ℝ))) ^ 2
          ≤ 1 / (Real.pi ^ 2 * δ ^ 2 * (Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) ^ 2) := hterm b hne
        _ = (1 / (Real.pi ^ 2 * δ ^ 2)) * ((1 : ℝ) / (Int.natAbs ((b : ℤ) - (a : ℤ)) : ℝ) ^ 2) := by
            ring
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsplit_lr : (Finset.univ.erase a : Finset (Fin n)) =
        (Finset.univ.filter fun b : Fin n ↦ b.val < a.val) ∪
          (Finset.univ.filter fun b : Fin n ↦ a.val < b.val) := by
      ext b
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      omega
    have hdisj : Disjoint (Finset.univ.filter fun b : Fin n ↦ b.val < a.val)
        (Finset.univ.filter fun b : Fin n ↦ a.val < b.val) := by
      rw [Finset.disjoint_filter]; intro b _ h1 h2; omega
    rw [hsplit_lr, Finset.sum_union hdisj]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_sum_of_subset_of_nonneg
        (s := (Finset.univ.filter fun b : Fin n ↦ b.val < a.val).image (fun b ↦ a.val - b.val))
        ?_ fun r _ _ ↦ by positivity).trans' ?_
      · intro r hr
        rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩
        rw [Finset.mem_range]; omega
      · rw [Finset.sum_image]
        · refine Finset.sum_le_sum fun b hb ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hnat : Int.natAbs ((b : ℤ) - (a : ℤ)) = a.val - b.val := by omega
          rw [hnat]
        · intro b1 hb1 b2 hb2 heq
          have hb1' : b1.val < a.val := by
            simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hb1
          have hb2' : b2.val < a.val := by
            simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hb2
          have heq' : a.val - b1.val = a.val - b2.val := heq
          exact Fin.ext (by omega)
    · refine (Finset.sum_le_sum_of_subset_of_nonneg
        (s := (Finset.univ.filter fun b : Fin n ↦ a.val < b.val).image (fun b ↦ b.val - a.val))
        ?_ fun r _ _ ↦ by positivity).trans' ?_
      · intro r hr
        rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩
        rw [Finset.mem_range]; omega
      · rw [Finset.sum_image]
        · refine Finset.sum_le_sum fun b hb ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hnat : Int.natAbs ((b : ℤ) - (a : ℤ)) = b.val - a.val := by omega
          rw [hnat]
        · intro b1 hb1 b2 hb2 heq
          have hb1' : a.val < b1.val := by
            simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hb1
          have hb2' : a.val < b2.val := by
            simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hb2
          have heq' : b1.val - a.val = b2.val - a.val := heq
          exact Fin.ext (by omega)
  have hzeta : ∑ r ∈ Finset.range (n + 1), (1 : ℝ) / (r : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
    sum_le_hasSum (Finset.range (n + 1)) (fun r _ ↦ by positivity) hasSum_zeta_two
  have hzeta2 : (1 / (Real.pi ^ 2 * δ ^ 2)) *
      ((∑ r ∈ Finset.range (n + 1), (1 : ℝ) / (r : ℝ) ^ 2) +
        ∑ r ∈ Finset.range (n + 1), (1 : ℝ) / (r : ℝ) ^ 2) ≤ 1 / (3 * δ ^ 2) := by
    have hle : (∑ r ∈ Finset.range (n + 1), (1 : ℝ) / (r : ℝ) ^ 2) +
        ∑ r ∈ Finset.range (n + 1), (1 : ℝ) / (r : ℝ) ^ 2 ≤ Real.pi ^ 2 / 3 := by linarith
    calc (1 / (Real.pi ^ 2 * δ ^ 2)) *
          ((∑ r ∈ Finset.range (n + 1), (1 : ℝ) / (r : ℝ) ^ 2) +
            ∑ r ∈ Finset.range (n + 1), (1 : ℝ) / (r : ℝ) ^ 2)
        ≤ (1 / (Real.pi ^ 2 * δ ^ 2)) * (Real.pi ^ 2 / 3) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / (3 * δ ^ 2) := by
          have hpi : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
          field_simp [hpi, hδ.ne']
  rw [hsplit, hdiag]; linarith

private lemma ingham_upper_bound_centered {ι : Type*} (S : Finset ι) (d : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2 ≤
      inghamUpperConst δ * ∑ k ∈ S, ‖d k‖ ^ 2 := by
  have hint_half : IntervalIntegrable (fun u : ℝ ↦ ‖inghamExpSum S d ξ u‖ ^ 2)
      volume (-1 / 2) (1 / 2) :=
    ((continuous_inghamExpSum S d ξ).norm.pow 2).intervalIntegrable _ _
  have hint_tent_half : IntervalIntegrable (fun u : ℝ ↦ tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2)
      volume (-1 / 2) (1 / 2) :=
    (continuous_tentKernel.mul ((continuous_inghamExpSum S d ξ).norm.pow 2)).intervalIntegrable _ _
  have hint_tent_one : IntervalIntegrable (fun u : ℝ ↦ tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2)
      volume (-1) 1 :=
    (continuous_tentKernel.mul ((continuous_inghamExpSum S d ξ).norm.pow 2)).intervalIntegrable _ _
  have h1 : ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2 ≤
      2 * ∫ u in (-1 / 2 : ℝ)..(1 / 2), tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) hint_half (hint_tent_half.const_mul 2)
      fun u hu ↦ ?_
    have habs : |u| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have ht : 1 ≤ 2 * tentKernel u := by linarith [half_le_tentKernel habs]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  have h2 : ∫ u in (-1 / 2 : ℝ)..(1 / 2), tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2 ≤
      ∫ u in (-1 : ℝ)..1, tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_mono_set (Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hint_tent_one.def')
      (.of_forall fun u ↦ mul_nonneg (tentKernel_nonneg u) (sq_nonneg _))
      (.of_forall (Set.Ioc_subset_Ioc (by norm_num) (by norm_num)))
  have hexpand : ∫ u in (-1 : ℝ)..1, tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2 =
      ∑ j ∈ S, ∑ k ∈ S,
        (d j * starRingEnd ℂ (d k)).re * Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 := by
    have hfun : (fun u : ℝ ↦ tentKernel u * ‖inghamExpSum S d ξ u‖ ^ 2) =
        fun u : ℝ ↦ ∑ j ∈ S, ∑ k ∈ S,
          ((d j * starRingEnd ℂ (d k)) *
            ((tentKernel u : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ)))).re := by
      ext u
      rw [norm_inghamExpSum_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : ((tentKernel u : ℝ) : ℂ) *
          ((d j * starRingEnd ℂ (d k)) *
            Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ))) =
          (d j * starRingEnd ℂ (d k)) * ((tentKernel u : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ))) := by ring
      rw [← Complex.re_ofReal_mul, hmul]
    have hint_k : ∀ j k : ι, IntervalIntegrable (fun u : ℝ ↦
        ((d j * starRingEnd ℂ (d k)) * ((tentKernel u : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ)))).re)
        volume (-1) 1 := fun j k ↦ by
      have hc : Continuous fun u : ℝ ↦
          ((d j * starRingEnd ℂ (d k)) * ((tentKernel u : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ)))).re :=
        Complex.continuous_re.comp (continuous_const.mul ((continuous_ofReal.comp
          continuous_tentKernel).mul (by fun_prop)))
      exact hc.intervalIntegrable (-1) 1
    have hint_sum_j : ∀ j : ι, IntervalIntegrable (fun u : ℝ ↦
        ∑ k ∈ S, ((d j * starRingEnd ℂ (d k)) * ((tentKernel u : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ)))).re)
        volume (-1) 1 := fun j ↦ by
      have hsum := IntervalIntegrable.sum S fun k _ ↦ hint_k j k
      convert hsum using 1
      ext u; simp
    rw [hfun, intervalIntegral.integral_finsetSum (fun j _ ↦ hint_sum_j j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ hint_k j k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hre : ∫ u in (-1 : ℝ)..1,
        ((d j * starRingEnd ℂ (d k)) * ((tentKernel u : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ)))).re =
        ((d j * starRingEnd ℂ (d k)) * ∫ u in (-1 : ℝ)..1,
          (tentKernel u : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ))).re := by
      have hint_c : IntervalIntegrable (fun u : ℝ ↦ (tentKernel u : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ j - ξ k) * u : ℝ) : ℂ)))
          volume (-1) 1 :=
        ((continuous_ofReal.comp continuous_tentKernel).mul (by fun_prop)).intervalIntegrable
          (-1) 1
      have hre0 :=
        intervalIntegral.intervalIntegral_re (hint_c.const_mul (d j * starRingEnd ℂ (d k)))
      simpa [intervalIntegral.integral_const_mul] using hre0
    rw [hre, integral_tentKernel_mul_cexp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hbound : ∑ j ∈ S, ∑ k ∈ S,
      (d j * starRingEnd ℂ (d k)).re * Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 ≤
      (1 + 1 / (3 * δ ^ 2)) * ∑ k ∈ S, ‖d k‖ ^ 2 := by
    have h1' : ∑ j ∈ S, ∑ k ∈ S,
        (d j * starRingEnd ℂ (d k)).re * Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 ≤
        ∑ j ∈ S, ∑ k ∈ S,
          ((‖d j‖ ^ 2 + ‖d k‖ ^ 2) / 2) * Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hre_le : (d j * starRingEnd ℂ (d k)).re ≤ ‖d j‖ * ‖d k‖ := by
        calc (d j * starRingEnd ℂ (d k)).re ≤ ‖d j * starRingEnd ℂ (d k)‖ := Complex.re_le_norm _
          _ = ‖d j‖ * ‖d k‖ := by rw [norm_mul, Complex.norm_conj]
      nlinarith [sq_nonneg (‖d j‖ - ‖d k‖)]
    have hsplit_sum : ∑ j ∈ S, ∑ k ∈ S,
        ((‖d j‖ ^ 2 + ‖d k‖ ^ 2) / 2) * Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 =
        (∑ j ∈ S, (‖d j‖ ^ 2 / 2) * ∑ k ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2) +
          (∑ k ∈ S, (‖d k‖ ^ 2 / 2) * ∑ j ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2) := by
      simp_rw [add_div, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
    have hsym : ∀ k ∈ S,
        (∑ j ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2) =
          ∑ j ∈ S, Real.sinc (Real.pi * (ξ k - ξ j)) ^ 2 := fun k _ ↦ by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show ξ j - ξ k = -(ξ k - ξ j) by ring, mul_neg, Real.sinc_neg]
    have hsum1 : ∑ j ∈ S, (‖d j‖ ^ 2 / 2) * ∑ k ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 ≤
        ((1 + 1 / (3 * δ ^ 2)) / 2) * ∑ j ∈ S, ‖d j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      calc (‖d j‖ ^ 2 / 2) * ∑ k ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2
          ≤ (‖d j‖ ^ 2 / 2) * (1 + 1 / (3 * δ ^ 2)) :=
            mul_le_mul_of_nonneg_left (sum_sinc_sq_le_of_separated S ξ hδ hsep hj) (by positivity)
        _ = (1 + 1 / (3 * δ ^ 2)) / 2 * ‖d j‖ ^ 2 := by ring
    have hsum2 : ∑ k ∈ S, (‖d k‖ ^ 2 / 2) * ∑ j ∈ S, Real.sinc (Real.pi * (ξ j - ξ k)) ^ 2 ≤
        ((1 + 1 / (3 * δ ^ 2)) / 2) * ∑ k ∈ S, ‖d k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [hsym k hk]
      calc (‖d k‖ ^ 2 / 2) * ∑ j ∈ S, Real.sinc (Real.pi * (ξ k - ξ j)) ^ 2
          ≤ (‖d k‖ ^ 2 / 2) * (1 + 1 / (3 * δ ^ 2)) :=
            mul_le_mul_of_nonneg_left (sum_sinc_sq_le_of_separated S ξ hδ hsep hk) (by positivity)
        _ = (1 + 1 / (3 * δ ^ 2)) / 2 * ‖d k‖ ^ 2 := by ring
    linarith [h1', hsplit_sum, hsum1, hsum2]
  rw [inghamUpperConst_def]
  linarith [h1, h2, hexpand, hbound]

/-- **Quantitative Ingham upper bound**: for any `δ > 0`, any finite `δ`-separated frequency family
`(ξ k)_{k ∈ S}`, any complex coefficients `c`, and any `h : ℝ`,
`∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2 ≤ inghamUpperConst δ * ∑ k ∈ S, ‖c k‖ ^ 2`. -/
theorem ingham_upper_bound {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) (h : ℝ) :
    ∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2 ≤
      inghamUpperConst δ * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  let h₀ : ℝ := h + 1 / 2
  let d : ι → ℂ := fun k ↦
    c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * h₀ : ℝ) : ℂ))
  have hd_norm : ∀ k : ι, ‖d k‖ = ‖c k‖ := fun k ↦ by
    have hexp : 2 * Real.pi * Complex.I * ((ξ k * h₀ : ℝ) : ℂ) =
        ((2 * Real.pi * (ξ k * h₀) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show d k = c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * h₀ : ℝ) : ℂ)) from rfl,
      norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hshift : ∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2 =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      show h = (-1 / 2 : ℝ) + h₀ by simp [h₀]; ring,
      show (-1 / 2 : ℝ) + h₀ + 1 = (1 / 2 : ℝ) + h₀ by ring,
      ← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [inghamExpSum_add]
  rw [hshift, ← show ∑ k ∈ S, ‖d k‖ ^ 2 = ∑ k ∈ S, ‖c k‖ ^ 2 from
    Finset.sum_congr rfl fun k _ ↦ by rw [hd_norm]]
  exact ingham_upper_bound_centered S d ξ hδ hsep

/-- Negative-sign version of **Ingham's upper bound** for `∑ k ∈ S, c k * exp (-2π i ξ k t)`. -/
theorem ingham_upper_bound_neg {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) (h : ℝ) :
    ∫ t in Set.Icc h (h + 1),
        ‖∑ k ∈ S, c k * Complex.exp (-2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))‖ ^ 2 ≤
      inghamUpperConst δ * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have hsep_neg : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |(-ξ) j - (-ξ) k| := fun j hj k hk hne ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hsep j hj k hk hne
  simpa only [inghamExpSum_neg_freq] using ingham_upper_bound S c (-ξ) hδ hsep_neg h

/-- Jam–Saba upper bound corollary for `1 ≤ δ`:
`∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2 ≤ (2 * (δ + 1) / δ) * ∑ k ∈ S, ‖c k‖ ^ 2`. -/
theorem ingham_upper_bound_ge_one {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 1 ≤ δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) (h : ℝ) :
    ∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2 ≤
      (2 * (δ + 1) / δ) * ∑ k ∈ S, ‖c k‖ ^ 2 :=
  (ingham_upper_bound S c ξ (by linarith) hsep h).trans
    (mul_le_mul_of_nonneg_right (inghamUpperConst_le_jamSaba hδ)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Negative-sign Jam–Saba upper bound corollary for `1 ≤ δ`. -/
theorem ingham_upper_bound_ge_one_neg {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 1 ≤ δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) (h : ℝ) :
    ∫ t in Set.Icc h (h + 1),
        ‖∑ k ∈ S, c k * Complex.exp (-2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))‖ ^ 2 ≤
      (2 * (δ + 1) / δ) * ∑ k ∈ S, ‖c k‖ ^ 2 := by
  have hsep_neg : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |(-ξ) j - (-ξ) k| := fun j hj k hk hne ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hsep j hj k hk hne
  simpa only [inghamExpSum_neg_freq] using ingham_upper_bound_ge_one S c (-ξ) hδ hsep_neg h

end UpperBound

/-! ### 3. Cosine Window and Sign-Changing Lower Kernel -/

section CosineWindow

/-- Compactly supported cosine profile `u(η) = cos (π η) * 1_{[-1/2, 1/2]}(η)`. -/
def inghamCosProfile (η : ℝ) : ℂ :=
  if |η| ≤ 1 / 2 then (Real.cos (Real.pi * η) : ℂ) else 0

/-- Definitional unfolding of `Fourier.inghamCosProfile`. -/
theorem inghamCosProfile_def (η : ℝ) :
    inghamCosProfile η = if |η| ≤ 1 / 2 then (Real.cos (Real.pi * η) : ℂ) else 0 := by rfl

@[simp]
theorem inghamCosProfile_zero : inghamCosProfile 0 = 1 := by
  norm_num [inghamCosProfile_def]

/-- Derivative-paired sine profile `v(η) = (i / 2) * sin (π η) * 1_{[-1/2, 1/2]}(η)`. -/
def inghamSinProfile (η : ℝ) : ℂ :=
  if |η| ≤ 1 / 2 then (Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ) else 0

/-- Definitional unfolding of `Fourier.inghamSinProfile`. -/
theorem inghamSinProfile_def (η : ℝ) :
    inghamSinProfile η =
      if |η| ≤ 1 / 2 then (Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ) else 0 := by rfl

@[simp]
theorem inghamSinProfile_zero : inghamSinProfile 0 = 0 := by
  norm_num [inghamSinProfile_def]

/-- Ingham's Fourier cosine window `w(t) = 𝓕 inghamCosProfile t`. -/
def inghamCosWindow (t : ℝ) : ℂ := 𝓕 inghamCosProfile t

/-- Definitional unfolding of `Fourier.inghamCosWindow`. -/
theorem inghamCosWindow_def (t : ℝ) : inghamCosWindow t = 𝓕 inghamCosProfile t := by rfl

private lemma mem_Icc_half_iff_abs_le (η : ℝ) : η ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ↔ |η| ≤ 1 / 2 := by
  rw [Set.mem_Icc, abs_le]
  constructor <;> intro h <;> constructor <;> linarith

private lemma aestronglyMeasurable_inghamCosProfile :
    AEStronglyMeasurable inghamCosProfile := by
  have heq : inghamCosProfile =
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun η : ℝ ↦ (Real.cos (Real.pi * η) : ℂ)) := by
    ext η
    by_cases h : |η| ≤ 1 / 2
    · rw [inghamCosProfile, ite_eq_left h,
        Set.indicator_of_mem ((mem_Icc_half_iff_abs_le η).mpr h)]
    · rw [inghamCosProfile, ite_eq_right h,
        Set.indicator_of_notMem fun hc ↦ h ((mem_Icc_half_iff_abs_le η).mp hc)]
  rw [heq]
  exact ((by fun_prop : Continuous fun η : ℝ ↦
    (Real.cos (Real.pi * η) : ℂ)).aestronglyMeasurable).indicator measurableSet_Icc

private lemma aestronglyMeasurable_inghamSinProfile :
    AEStronglyMeasurable inghamSinProfile := by
  have heq : inghamSinProfile = (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator
      (fun η : ℝ ↦ (Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ)) := by
    ext η
    by_cases h : |η| ≤ 1 / 2
    · rw [inghamSinProfile, ite_eq_left h,
        Set.indicator_of_mem ((mem_Icc_half_iff_abs_le η).mpr h)]
    · rw [inghamSinProfile, ite_eq_right h,
        Set.indicator_of_notMem fun hc ↦ h ((mem_Icc_half_iff_abs_le η).mp hc)]
  rw [heq]
  have hc : Continuous fun η : ℝ ↦ (Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ) := by fun_prop
  exact hc.aestronglyMeasurable.indicator measurableSet_Icc

private lemma integrable_and_memLp_of_bounded_Icc {g : ℝ → ℂ}
    (hg_meas : AEStronglyMeasurable g) (C : ℝ)
    (hbound : ∀ η, ‖g η‖ ≤ C) (hsupp : ∀ η, 1 / 2 < |η| → g η = 0) :
    Integrable g ∧ MemLp g 2 := by
  have hle_ind : ∀ η : ℝ, ‖g η‖ ≤ (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ max C 0) η := by
    intro η
    by_cases hmem : |η| ≤ 1 / 2
    · rw [Set.indicator_of_mem ((mem_Icc_half_iff_abs_le η).mpr hmem)]
      exact (hbound η).trans (le_max_left C 0)
    · rw [Set.indicator_of_notMem fun h ↦ hmem ((mem_Icc_half_iff_abs_le η).mp h),
        hsupp η (lt_of_not_ge hmem), norm_zero]
  have hint : Integrable g :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).mono' hg_meas (.of_forall hle_ind)
  have hsq_le : ∀ η : ℝ, ‖‖g η‖ ^ 2‖ ≤
      (Set.Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (max C 0) ^ 2) η := by
    intro η
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hmem : |η| ≤ 1 / 2
    · rw [Set.indicator_of_mem ((mem_Icc_half_iff_abs_le η).mpr hmem)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hbound η).trans (le_max_left C 0)) 2
    · rw [Set.indicator_of_notMem fun h ↦ hmem ((mem_Icc_half_iff_abs_le η).mp h),
        hsupp η (lt_of_not_ge hmem), norm_zero, sq, mul_zero]
  have hint_sq : Integrable (fun η : ℝ ↦ ‖g η‖ ^ 2) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc).mono' (hg_meas.norm.pow 2) (.of_forall hsq_le)
  exact ⟨hint, (memLp_two_iff_integrable_sq_norm hg_meas).mpr hint_sq⟩

private lemma integrable_memLp_inghamCosProfile :
    Integrable inghamCosProfile ∧ MemLp inghamCosProfile 2 :=
  integrable_and_memLp_of_bounded_Icc aestronglyMeasurable_inghamCosProfile 1
    (fun η ↦ by
      by_cases h : |η| ≤ 1 / 2
      · rw [inghamCosProfile, ite_eq_left h, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      · rw [inghamCosProfile, ite_eq_right h, norm_zero]; exact zero_le_one)
    (fun η h ↦ by rw [inghamCosProfile, ite_eq_right (not_le_of_gt h)])

private lemma integrable_memLp_inghamSinProfile :
    Integrable inghamSinProfile ∧ MemLp inghamSinProfile 2 :=
  integrable_and_memLp_of_bounded_Icc aestronglyMeasurable_inghamSinProfile 1
    (fun η ↦ by
      by_cases h : |η| ≤ 1 / 2
      · rw [inghamSinProfile, ite_eq_left h, norm_mul, norm_div, norm_I,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        linarith [Real.abs_sin_le_one (Real.pi * η)]
      · rw [inghamSinProfile, ite_eq_right h, norm_zero]; exact zero_le_one)
    (fun η h ↦ by rw [inghamSinProfile, ite_eq_right (not_le_of_gt h)])

private lemma inghamCosWindow_eq_intervalIntegral (t : ℝ) :
    inghamCosWindow t =
      ∫ η in (-1 / 2 : ℝ)..(1 / 2),
        (Real.cos (Real.pi * η) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) := by
  rw [inghamCosWindow, Real.fourier_real_eq_integral_exp_smul]
  have hsupp : ∫ η : ℝ,
      Complex.exp (↑(-2 * Real.pi * η * t) * Complex.I) • inghamCosProfile η =
      ∫ η in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        (Real.cos (Real.pi * η) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))]
    · refine setIntegral_congr_fun measurableSet_Icc fun η hη ↦ ?_
      have hη_abs : |η| ≤ 1 / 2 := (mem_Icc_half_iff_abs_le η).mp hη
      rw [inghamCosProfile, ite_eq_left hη_abs, smul_eq_mul, mul_comm]
      congr 2; push_cast; ring
    · intro η hη
      have habs : ¬ |η| ≤ 1 / 2 := fun h ↦ hη ((mem_Icc_half_iff_abs_le η).mpr h)
      rw [inghamCosProfile, ite_eq_right habs, smul_zero]
  rw [hsupp, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

private lemma fourier_inghamSinProfile_eq_intervalIntegral (t : ℝ) :
    𝓕 inghamSinProfile t =
      ∫ η in (-1 / 2 : ℝ)..(1 / 2),
        ((Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hsupp : ∫ η : ℝ,
      Complex.exp (↑(-2 * Real.pi * η * t) * Complex.I) • inghamSinProfile η =
      ∫ η in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        ((Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))]
    · refine setIntegral_congr_fun measurableSet_Icc fun η hη ↦ ?_
      have hη_abs : |η| ≤ 1 / 2 := (mem_Icc_half_iff_abs_le η).mp hη
      rw [inghamSinProfile, ite_eq_left hη_abs, smul_eq_mul, mul_comm]
      congr 2; push_cast; ring
    · intro η hη
      have habs : ¬ |η| ≤ 1 / 2 := fun h ↦ hη ((mem_Icc_half_iff_abs_le η).mpr h)
      rw [inghamSinProfile, ite_eq_right habs, smul_zero]
  rw [hsupp, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]

private lemma mul_inghamCosWindow_eq_fourier_inghamSinProfile (t : ℝ) :
    (t : ℂ) * inghamCosWindow t = 𝓕 inghamSinProfile t := by
  by_cases ht : t = 0
  · subst ht
    rw [Complex.ofReal_zero, zero_mul, fourier_inghamSinProfile_eq_intervalIntegral 0]
    have hzero : ∫ η in (-1 / 2 : ℝ)..(1 / 2),
        ((Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((η * 0 : ℝ) : ℂ)) =
        ((Complex.I / 2) * ∫ η in (-1 / 2 : ℝ)..(1 / 2), (Real.sin (Real.pi * η) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun η _ ↦ by simp
    rw [hzero]
    have hsin : ∫ η in (-1 / 2 : ℝ)..(1 / 2), (Real.sin (Real.pi * η) : ℂ) = 0 := by
      have hr : ∫ η in (-1 / 2 : ℝ)..(1 / 2), Real.sin (Real.pi * η) = 0 := by
        have hderiv : ∀ η ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
            HasDerivAt (fun x : ℝ ↦ -Real.cos (Real.pi * x) / Real.pi)
              (Real.sin (Real.pi * η)) η := fun η _ ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi η := by
            simpa using (hasDerivAt_id η).const_mul Real.pi
          have hc := ((Real.hasDerivAt_cos (Real.pi * η)).comp η hlin).neg.div_const Real.pi
          refine hc.congr_of_eventuallyEq (.of_forall fun x ↦ by simp [neg_div]) |>.congr_deriv ?_
          field_simp [Real.pi_ne_zero]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
        have h1 : Real.cos (Real.pi * (1 / 2 : ℝ)) = 0 := by
          rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two]
        have h2 : Real.cos (Real.pi * (-1 / 2 : ℝ)) = 0 := by
          rw [show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg,
            Real.cos_pi_div_two]
        simp only [h1, h2]; ring
      rw [intervalIntegral.integral_ofReal, hr, Complex.ofReal_zero]
    rw [hsin, mul_zero]
  · let a : ℂ := -2 * Real.pi * Complex.I * (t : ℂ)
    have ha : a ≠ 0 := by
      simp only [a, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, ht, or_self, not_false_eq_true]
    let u : ℝ → ℂ := fun η ↦ (Real.cos (Real.pi * η) : ℂ)
    let u' : ℝ → ℂ := fun η ↦ -(Real.pi : ℂ) * (Real.sin (Real.pi * η) : ℂ)
    let v : ℝ → ℂ := fun η ↦ Complex.exp (a * (η : ℂ)) / a
    let v' : ℝ → ℂ := fun η ↦ Complex.exp (a * (η : ℂ))
    have hu : ∀ η ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt u (u' η) η := fun η _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi η := by
        simpa using (hasDerivAt_id η).const_mul Real.pi
      have hreal : HasDerivAt (fun x : ℝ ↦ Real.cos (Real.pi * x))
          (-Real.sin (Real.pi * η) * Real.pi) η :=
        (Real.hasDerivAt_cos (Real.pi * η)).comp η hlin
      convert hreal.ofReal_comp using 1
      simp only [u', Complex.ofReal_neg, Complex.ofReal_mul]; ring
    have hv : ∀ η ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt v (v' η) η := fun η _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ a * (x : ℂ)) a η := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := η)).const_mul a
      convert hlin.cexp.div_const a using 1; simp only [v']; field_simp [ha]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((by fun_prop : Continuous u').intervalIntegrable _ _)
      ((by fun_prop : Continuous v').intervalIntegrable _ _)
    have hu1 : u (1 / 2) = 0 := by
      simp only [u, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two,
        Complex.ofReal_zero]
    have hu2 : u (-1 / 2) = 0 := by
      simp only [u, show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.cos_neg,
        Real.cos_pi_div_two, Complex.ofReal_zero]
    rw [hu1, hu2, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hlhs : inghamCosWindow t = ∫ η in (-1 / 2 : ℝ)..(1 / 2), u η * v' η := by
      rw [inghamCosWindow_eq_intervalIntegral]
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      simp only [u, v', a]; congr 2; push_cast; ring
    have hrhs : -∫ η in (-1 / 2 : ℝ)..(1 / 2), u' η * v η =
        (t : ℂ)⁻¹ * 𝓕 inghamSinProfile t := by
      rw [fourier_inghamSinProfile_eq_intervalIntegral, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      simp only [u', v, a]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      rw [show Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (η : ℂ)) by congr 1; push_cast; ring]
      field_simp [hpi, htC, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hlhs, hibp, hrhs, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_mul]

private lemma norm_inghamCosWindow_le (t : ℝ) : ‖inghamCosWindow t‖ ≤ 2 / Real.pi := by
  rw [inghamCosWindow_eq_intervalIntegral]
  have hle : ‖∫ η in (-1 / 2 : ℝ)..(1 / 2),
      (Real.cos (Real.pi * η) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))‖ ≤
      ∫ η in (-1 / 2 : ℝ)..(1 / 2),
        ‖(Real.cos (Real.pi * η) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by norm_num)
  refine hle.trans_eq ?_
  have hnorm : ∫ η in (-1 / 2 : ℝ)..(1 / 2),
      ‖(Real.cos (Real.pi * η) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))‖ =
      ∫ η in (-1 / 2 : ℝ)..(1 / 2), Real.cos (Real.pi * η) := by
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hη
    have hexp : -2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ) =
        ((-2 * Real.pi * (η * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hη.1],
      by nlinarith [Real.pi_pos, hη.2]⟩
  rw [hnorm]
  have hderiv : ∀ η ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x) / Real.pi)
        (Real.cos (Real.pi * η)) η := fun η _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x) Real.pi η := by
      simpa using (hasDerivAt_id η).const_mul Real.pi
    have hc := ((Real.hasDerivAt_sin (Real.pi * η)).comp η hlin).div_const Real.pi
    exact hc.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) |>.congr_deriv
      (by field_simp [Real.pi_ne_zero])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have h1 : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have h2 : Real.sin (Real.pi * (-1 / 2 : ℝ)) = -1 := by
    rw [show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  rw [h1, h2]; ring

private lemma parseval_fourier_sq_mul_cexp {g : ℝ → ℂ} (hg1 : Integrable g) (hg2 : MemLp g 2)
    (ζ : ℝ) :
    Integrable (fun t : ℝ ↦ ‖𝓕 g t‖ ^ 2) ∧
      ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) *
          ((‖𝓕 g t‖ ^ 2 : ℝ) : ℂ) =
        ∫ η : ℝ, starRingEnd ℂ (g η) * g (η + ζ) := by
  have hf_memLp : MemLp (𝓕 g) 2 := hg1.memLp_fourier_two hg2
  refine ⟨(memLp_two_iff_integrable_sq_norm hf_memLp.aestronglyMeasurable).mp hf_memLp, ?_⟩
  let g_shift : ℝ → ℂ := fun η ↦ g (η + ζ)
  have hg_shift1 : Integrable g_shift := hg1.comp_add_right ζ
  have hg_shift2 : MemLp g_shift 2 :=
    hg2.comp_measurePreserving (measurePreserving_add_right volume ζ)
  have hF_shift : ∀ t : ℝ, 𝓕 g_shift t =
      Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) * 𝓕 g t := fun t ↦ by
    simp only [Real.fourier_real_eq, g_shift]
    have hsub := integral_add_right_eq_self
      (fun y : ℝ ↦ 𝐞 (-((y - ζ) * t)) • g y) ζ (μ := volume)
    have hshift_eq : ∫ η : ℝ, 𝐞 (-(η * t)) • g (η + ζ) =
        ∫ y : ℝ, 𝐞 (-((y - ζ) * t)) • g y := by
      rw [← hsub]; exact integral_congr_ae (.of_forall fun η ↦ by simp)
    have hsmul : ∫ y : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) •
        (𝐞 (-(y * t)) • g y) =
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) *
          ∫ y : ℝ, 𝐞 (-(y * t)) • g y := by
      rw [integral_smul, smul_eq_mul]
    rw [hshift_eq, ← hsmul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hchar : (𝐞 (-((y - ζ) * t)) : ℂ) =
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) * (𝐞 (-(y * t)) : ℂ) := by
      simp only [Real.fourierChar_apply, ← Complex.exp_add]; congr 1; push_cast; ring
    change ((𝐞 (-((y - ζ) * t)) : ℂ) * g y) =
      Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) * ((𝐞 (-(y * t)) : ℂ) * g y)
    rw [hchar, mul_assoc]
  have hinner_eq : inner ℂ (𝓕 (hg2.toLp g)) (𝓕 (hg_shift2.toLp g_shift)) =
      inner ℂ (hg2.toLp g) (hg_shift2.toLp g_shift) :=
    MeasureTheory.Lp.inner_fourier_eq (hg2.toLp g) (hg_shift2.toLp g_shift)
  have hlhs : inner ℂ (𝓕 (hg2.toLp g)) (𝓕 (hg_shift2.toLp g_shift)) =
      ∫ t : ℝ, Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) *
        ((‖𝓕 g t‖ ^ 2 : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg1.coeFn_fourier_toLp hg2, hg_shift1.coeFn_fourier_toLp hg_shift2] with t
      ht1 ht2
    rw [ht1, ht2, hF_shift t, RCLike.inner_apply']
    have hconj : starRingEnd ℂ (𝓕 g t) * 𝓕 g t = ((‖𝓕 g t‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc starRingEnd ℂ (𝓕 g t) *
          (Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) * 𝓕 g t)
        = Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) *
            (starRingEnd ℂ (𝓕 g t) * 𝓕 g t) := by ring
      _ = Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) *
            ((‖𝓕 g t‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
  have hrhs : inner ℂ (hg2.toLp g) (hg_shift2.toLp g_shift) =
      ∫ η : ℝ, starRingEnd ℂ (g η) * g (η + ζ) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp, hg_shift2.coeFn_toLp] with η hη1 hη2
    rw [hη1, hη2, RCLike.inner_apply']
  rw [← hlhs, ← hrhs, hinner_eq]

private lemma integral_cos_pi_sq_half :
    ∫ η in (-1 / 2 : ℝ)..(1 / 2), Real.cos (Real.pi * η) ^ 2 = 1 / 2 := by
  have hcos : (fun η : ℝ ↦ Real.cos (Real.pi * η) ^ 2) =
      fun η : ℝ ↦ (1 + Real.cos (2 * Real.pi * η)) / 2 := by
    ext η; rw [show 2 * Real.pi * η = 2 * (Real.pi * η) by ring, Real.cos_two_mul]; ring
  rw [hcos]
  have hderiv : ∀ η ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun x : ℝ ↦ (x + Real.sin (2 * Real.pi * x) / (2 * Real.pi)) / 2)
        ((1 + Real.cos (2 * Real.pi * η)) / 2) η := fun η _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) η := by
      simpa using (hasDerivAt_id η).const_mul (2 * Real.pi)
    have hs := ((Real.hasDerivAt_sin (2 * Real.pi * η)).comp η hlin).div_const (2 * Real.pi)
    exact ((hasDerivAt_id η).add hs).div_const 2 |>.congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl) |>.congr_deriv (by field_simp [Real.pi_ne_zero])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have h1 : Real.sin (2 * Real.pi * (1 / 2 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]
  have h2 : Real.sin (2 * Real.pi * (-1 / 2 : ℝ)) = 0 := by
    rw [show 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [h1, h2]; ring

private lemma integral_sin_pi_sq_half :
    ∫ η in (-1 / 2 : ℝ)..(1 / 2), Real.sin (Real.pi * η) ^ 2 = 1 / 2 := by
  have hsin : (fun η : ℝ ↦ Real.sin (Real.pi * η) ^ 2) =
      fun η : ℝ ↦ 1 - Real.cos (Real.pi * η) ^ 2 := funext fun η ↦ by
    linarith [Real.sin_sq_add_cos_sq (Real.pi * η)]
  rw [hsin, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const,
    integral_cos_pi_sq_half]
  norm_num

private lemma integrable_norm_inghamCosWindow_sq :
    Integrable (fun t : ℝ ↦ ‖inghamCosWindow t‖ ^ 2) :=
  (parseval_fourier_sq_mul_cexp integrable_memLp_inghamCosProfile.1
    integrable_memLp_inghamCosProfile.2 0).1

private lemma integral_norm_inghamCosWindow_sq :
    ∫ t : ℝ, ‖inghamCosWindow t‖ ^ 2 = 1 / 2 := by
  have h := (parseval_fourier_sq_mul_cexp integrable_memLp_inghamCosProfile.1
    integrable_memLp_inghamCosProfile.2 0).2
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, add_zero] at h
  have hre := congrArg Complex.re h
  have hre_lhs : (∫ t : ℝ, ((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ t : ℝ, ‖inghamCosWindow t‖ ^ 2 := by
    have h0 : ∫ t : ℝ, ((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ).re =
        (∫ t : ℝ, ((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ)).re :=
      integral_re (𝕜 := ℂ) integrable_norm_inghamCosWindow_sq.ofReal
    rw [← h0]
    exact integral_congr_ae (.of_forall fun t ↦ Complex.ofReal_re _)
  have hints_c :
      Integrable (fun η : ℝ ↦ starRingEnd ℂ (inghamCosProfile η) * inghamCosProfile η) := by
    have hl2 : Integrable (fun η : ℝ ↦ ((‖inghamCosProfile η‖ ^ 2 : ℝ) : ℂ)) :=
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_inghamCosProfile).mp
        integrable_memLp_inghamCosProfile.2).ofReal
    refine hl2.congr (.of_forall fun η ↦ ?_)
    dsimp only
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre_rhs : (∫ η : ℝ, starRingEnd ℂ (inghamCosProfile η) * inghamCosProfile η).re =
      ∫ η : ℝ, (starRingEnd ℂ (inghamCosProfile η) * inghamCosProfile η).re := by
    have h0 := integral_re (𝕜 := ℂ) hints_c
    exact h0.symm
  change (∫ t : ℝ, ((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ)).re =
      (∫ η : ℝ, starRingEnd ℂ (inghamCosProfile η) * inghamCosProfile η).re at hre
  rw [hre_lhs, hre_rhs] at hre
  have hsupp : ∫ η : ℝ, (starRingEnd ℂ (inghamCosProfile η) * inghamCosProfile η).re =
      ∫ η in (-1 / 2 : ℝ)..(1 / 2), Real.cos (Real.pi * η) ^ 2 := by
    have hset : ∫ η : ℝ, (starRingEnd ℂ (inghamCosProfile η) * inghamCosProfile η).re =
        ∫ η in Set.Icc (-1 / 2 : ℝ) (1 / 2), Real.cos (Real.pi * η) ^ 2 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))]
      · refine setIntegral_congr_fun measurableSet_Icc fun η hη ↦ ?_
        have hη_abs : |η| ≤ 1 / 2 := (mem_Icc_half_iff_abs_le η).mp hη
        rw [inghamCosProfile, ite_eq_left hη_abs, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Complex.ofReal_re, sq]
      · intro η hη
        have habs : ¬ |η| ≤ 1 / 2 := fun h ↦ hη ((mem_Icc_half_iff_abs_le η).mpr h)
        rw [inghamCosProfile, ite_eq_right habs]
        simp
    rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [hre, hsupp, integral_cos_pi_sq_half]

private lemma integrable_sq_mul_norm_inghamCosWindow_sq :
    Integrable (fun t : ℝ ↦ t ^ 2 * ‖inghamCosWindow t‖ ^ 2) := by
  have h1 := (parseval_fourier_sq_mul_cexp integrable_memLp_inghamSinProfile.1
    integrable_memLp_inghamSinProfile.2 0).1
  refine h1.congr (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← mul_inghamCosWindow_eq_fourier_inghamSinProfile, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private lemma integral_sq_mul_norm_inghamCosWindow_sq :
    ∫ t : ℝ, t ^ 2 * ‖inghamCosWindow t‖ ^ 2 = 1 / 8 := by
  have h := (parseval_fourier_sq_mul_cexp integrable_memLp_inghamSinProfile.1
    integrable_memLp_inghamSinProfile.2 0).2
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, add_zero] at h
  have hre := congrArg Complex.re h
  have hints_sin : Integrable (fun t : ℝ ↦ ((‖𝓕 inghamSinProfile t‖ ^ 2 : ℝ) : ℂ)) :=
    (parseval_fourier_sq_mul_cexp integrable_memLp_inghamSinProfile.1
      integrable_memLp_inghamSinProfile.2 0).1.ofReal
  have hre_lhs : (∫ t : ℝ, ((‖𝓕 inghamSinProfile t‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ t : ℝ, t ^ 2 * ‖inghamCosWindow t‖ ^ 2 := by
    have h0 : ∫ t : ℝ, ((‖𝓕 inghamSinProfile t‖ ^ 2 : ℝ) : ℂ).re =
        (∫ t : ℝ, ((‖𝓕 inghamSinProfile t‖ ^ 2 : ℝ) : ℂ)).re :=
      integral_re (𝕜 := ℂ) hints_sin
    rw [← h0]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [Complex.ofReal_re, ← mul_inghamCosWindow_eq_fourier_inghamSinProfile, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hints_c :
      Integrable (fun η : ℝ ↦ starRingEnd ℂ (inghamSinProfile η) * inghamSinProfile η) := by
    have hl2 : Integrable (fun η : ℝ ↦ ((‖inghamSinProfile η‖ ^ 2 : ℝ) : ℂ)) :=
      ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_inghamSinProfile).mp
        integrable_memLp_inghamSinProfile.2).ofReal
    refine hl2.congr (.of_forall fun η ↦ ?_)
    dsimp only
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre_rhs : (∫ η : ℝ, starRingEnd ℂ (inghamSinProfile η) * inghamSinProfile η).re =
      ∫ η : ℝ, (starRingEnd ℂ (inghamSinProfile η) * inghamSinProfile η).re := by
    have h0 := integral_re (𝕜 := ℂ) hints_c
    exact h0.symm
  rw [hre_lhs, hre_rhs] at hre
  have hset : ∫ η : ℝ, (starRingEnd ℂ (inghamSinProfile η) * inghamSinProfile η).re =
      ∫ η in Set.Icc (-1 / 2 : ℝ) (1 / 2), (1 / 4 : ℝ) * Real.sin (Real.pi * η) ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-1 / 2 : ℝ) (1 / 2))]
    · refine setIntegral_congr_fun measurableSet_Icc fun η hη ↦ ?_
      have hη_abs : |η| ≤ 1 / 2 := (mem_Icc_half_iff_abs_le η).mp hη
      rw [inghamSinProfile, ite_eq_left hη_abs]
      have hcalc : starRingEnd ℂ ((Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ)) *
          ((Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ)) =
          (((1 / 4 : ℝ) * Real.sin (Real.pi * η) ^ 2 : ℝ) : ℂ) := by
        simp only [map_mul, map_div₀, Complex.conj_I, map_ofNat, Complex.conj_ofReal]
        calc ((-Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ)) *
              ((Complex.I / 2) * (Real.sin (Real.pi * η) : ℂ))
            = (-(Complex.I * Complex.I) / 4) * (Real.sin (Real.pi * η) : ℂ) ^ 2 := by ring
          _ = (1 / 4 : ℂ) * (Real.sin (Real.pi * η) : ℂ) ^ 2 := by rw [Complex.I_mul_I]; ring
          _ = (((1 / 4 : ℝ) * Real.sin (Real.pi * η) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcalc, Complex.ofReal_re]
    · intro η hη
      have habs : ¬ |η| ≤ 1 / 2 := fun h ↦ hη ((mem_Icc_half_iff_abs_le η).mpr h)
      rw [inghamSinProfile, ite_eq_right habs]
      simp
  rw [hre, hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul, integral_sin_pi_sq_half]
  norm_num

private lemma ae_zero_mul_shift_of_supp {g : ℝ → ℂ} (hsupp : ∀ η : ℝ, 1 / 2 < |η| → g η = 0)
    {ζ : ℝ} (hζ : 1 ≤ |ζ|) :
    (fun η : ℝ ↦ starRingEnd ℂ (g η) * g (η + ζ)) =ᵐ[volume] 0 := by
  have hne_pair : ∀ᵐ η : ℝ ∂volume, η ≠ -1 / 2 ∧ η ≠ 1 / 2 :=
    (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  filter_upwards [hne_pair] with η ⟨hη1, hη2⟩
  change starRingEnd ℂ (g η) * g (η + ζ) = 0
  by_cases h1 : 1 / 2 < |η|
  · rw [hsupp η h1, map_zero, zero_mul]
  · have hη_lt : |η| < 1 / 2 := by
      rcases (le_of_not_gt h1).eq_or_lt with heq | hlt
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp heq with rfl | rfl
        · exact absurd rfl hη2
        · exact absurd (by norm_num) hη1
      · exact hlt
    have h2 : 1 / 2 < |η + ζ| := by
      have htri : |ζ| - |η| ≤ |η + ζ| := by
        simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub ζ (-η)
      linarith
    rw [hsupp (η + ζ) h2, mul_zero]

private lemma integral_norm_inghamCosWindow_sq_mul_cexp_eq_zero {ζ : ℝ} (hζ : 1 ≤ |ζ|) :
    ∫ t : ℝ, ((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) = 0 := by
  have h := (parseval_fourier_sq_mul_cexp integrable_memLp_inghamCosProfile.1
    integrable_memLp_inghamCosProfile.2 ζ).2
  have hae : (fun η : ℝ ↦ starRingEnd ℂ (inghamCosProfile η) * inghamCosProfile (η + ζ)) =ᵐ[volume]
      0 := ae_zero_mul_shift_of_supp
    (fun η hη ↦ by rw [inghamCosProfile, ite_eq_right (not_le_of_gt hη)]) hζ
  rw [integral_congr_ae hae] at h
  simp only [Pi.zero_apply, integral_zero] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [mul_comm]; rfl

private lemma integral_sq_mul_norm_inghamCosWindow_sq_mul_cexp_eq_zero {ζ : ℝ} (hζ : 1 ≤ |ζ|) :
    ∫ t : ℝ, ((t ^ 2 * ‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) = 0 := by
  have h := (parseval_fourier_sq_mul_cexp integrable_memLp_inghamSinProfile.1
    integrable_memLp_inghamSinProfile.2 ζ).2
  have hae : (fun η : ℝ ↦ starRingEnd ℂ (inghamSinProfile η) * inghamSinProfile (η + ζ)) =ᵐ[volume]
      0 := ae_zero_mul_shift_of_supp
    (fun η hη ↦ by rw [inghamSinProfile, ite_eq_right (not_le_of_gt hη)]) hζ
  rw [integral_congr_ae hae] at h
  simp only [Pi.zero_apply, integral_zero] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [mul_comm]
  congr 2
  have heq : ‖𝓕 inghamSinProfile t‖ ^ 2 = t ^ 2 * ‖inghamCosWindow t‖ ^ 2 := by
    rw [← mul_inghamCosWindow_eq_fourier_inghamSinProfile, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [heq]

/-- Ingham's sign-changing lower test function `ψ(δ, t) = ((δ / 2)^2 - t^2) * ‖w(t)‖^2`. -/
def inghamPsi (δ t : ℝ) : ℝ := ((δ / 2) ^ 2 - t ^ 2) * ‖inghamCosWindow t‖ ^ 2

/-- Definitional unfolding of `Fourier.inghamPsi`. -/
theorem inghamPsi_def (δ t : ℝ) :
    inghamPsi δ t = ((δ / 2) ^ 2 - t ^ 2) * ‖inghamCosWindow t‖ ^ 2 := by rfl

@[simp]
theorem inghamPsi_zero_left (t : ℝ) :
    inghamPsi 0 t = -t ^ 2 * ‖inghamCosWindow t‖ ^ 2 := by
  simp [inghamPsi_def]

/-- Upper pointwise domination of `inghamPsi δ` by `(δ ^ 2 / π ^ 2) * 1_{[-δ / 2, δ / 2]}` for
`0 ≤ δ`. -/
theorem inghamPsi_le {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    inghamPsi δ t ≤ (δ ^ 2 / Real.pi ^ 2) *
      (Set.Icc (-δ / 2) (δ / 2)).indicator (fun _ ↦ (1 : ℝ)) t := by
  rw [inghamPsi]
  by_cases ht : t ∈ Set.Icc (-δ / 2) (δ / 2)
  · rw [Set.indicator_of_mem ht, mul_one]
    have hw : ‖inghamCosWindow t‖ ^ 2 ≤ 4 / Real.pi ^ 2 := by
      calc ‖inghamCosWindow t‖ ^ 2 ≤ (2 / Real.pi) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inghamCosWindow_le t) 2
        _ = 4 / Real.pi ^ 2 := by ring
    calc ((δ / 2) ^ 2 - t ^ 2) * ‖inghamCosWindow t‖ ^ 2
        ≤ (δ / 2) ^ 2 * (4 / Real.pi ^ 2) :=
          mul_le_mul (by linarith [sq_nonneg t]) hw (sq_nonneg _) (sq_nonneg _)
      _ = δ ^ 2 / Real.pi ^ 2 := by ring
  · rw [Set.indicator_of_notMem ht, mul_zero]
    have hneg : (δ / 2) ^ 2 - t ^ 2 < 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      have hsq : (δ / 2) ^ 2 < t ^ 2 := by
        rcases ht with hlt | hgt <;> nlinarith
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hneg.le (sq_nonneg _)

/-- Integrability of `inghamPsi δ` on `ℝ`. -/
theorem integrable_inghamPsi (δ : ℝ) : Integrable (inghamPsi δ) := by
  have heq : inghamPsi δ = fun t : ℝ ↦
      (δ / 2) ^ 2 * ‖inghamCosWindow t‖ ^ 2 - t ^ 2 * ‖inghamCosWindow t‖ ^ 2 := by
    ext t; rw [inghamPsi]; ring
  rw [heq]
  exact (integrable_norm_inghamCosWindow_sq.const_mul _).sub
    integrable_sq_mul_norm_inghamCosWindow_sq

/-- Total integral of `inghamPsi δ` on `ℝ`: `(δ ^ 2 - 1) / 8`. -/
theorem integral_inghamPsi (δ : ℝ) :
    ∫ t : ℝ, inghamPsi δ t = (δ ^ 2 - 1) / 8 := by
  have heq : inghamPsi δ = fun t : ℝ ↦
      (δ / 2) ^ 2 * ‖inghamCosWindow t‖ ^ 2 - t ^ 2 * ‖inghamCosWindow t‖ ^ 2 := by
    ext t; rw [inghamPsi]; ring
  rw [heq, integral_sub (integrable_norm_inghamCosWindow_sq.const_mul _)
      integrable_sq_mul_norm_inghamCosWindow_sq,
    integral_const_mul, integral_norm_inghamCosWindow_sq, integral_sq_mul_norm_inghamCosWindow_sq]
  ring

/-- Vanishing of the Fourier transform of `inghamPsi δ` on `|ζ| ≥ 1`. -/
theorem integral_inghamPsi_mul_cexp_eq_zero (δ : ℝ) {ζ : ℝ} (hζ : 1 ≤ |ζ|) :
    ∫ t : ℝ, (inghamPsi δ t : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) = 0 := by
  have heq : (fun t : ℝ ↦ (inghamPsi δ t : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ))) =
      fun t : ℝ ↦ ((δ / 2 : ℝ) : ℂ) ^ 2 * (((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ))) -
      ((t ^ 2 * ‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) := by
    ext t; rw [inghamPsi]; push_cast; ring
  have hmeas_exp : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ))) :=
    (by fun_prop : Continuous _).aestronglyMeasurable
  have hint_w : Integrable (fun t : ℝ ↦ ((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ))) := by
    refine integrable_norm_inghamCosWindow_sq.mono' ?_ ?_
    · exact AEStronglyMeasurable.mul
        (integrable_norm_inghamCosWindow_sq.ofReal.aestronglyMeasurable) hmeas_exp
    · refine .of_forall fun t ↦ ?_
      have hexp : 2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ) =
          ((2 * Real.pi * (ζ * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
  have hint1 : Integrable (fun t : ℝ ↦ ((δ / 2 : ℝ) : ℂ) ^ 2 *
      (((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)))) :=
    hint_w.const_mul _
  have hint2 : Integrable (fun t : ℝ ↦ ((t ^ 2 * ‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ))) := by
    refine integrable_sq_mul_norm_inghamCosWindow_sq.mono' ?_ ?_
    · exact AEStronglyMeasurable.mul
        (integrable_sq_mul_norm_inghamCosWindow_sq.ofReal.aestronglyMeasurable) hmeas_exp
    · refine .of_forall fun t ↦ ?_
      have hexp : 2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ) =
          ((2 * Real.pi * (ζ * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hsub : ∫ t : ℝ, ((δ / 2 : ℝ) : ℂ) ^ 2 * (((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ))) -
      ((t ^ 2 * ‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) =
      (∫ t : ℝ, ((δ / 2 : ℝ) : ℂ) ^ 2 * (((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)))) -
      ∫ t : ℝ, ((t ^ 2 * ‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) :=
    integral_sub hint1 hint2
  have hcm : ∫ t : ℝ, ((δ / 2 : ℝ) : ℂ) ^ 2 * (((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ))) =
      ((δ / 2 : ℝ) : ℂ) ^ 2 * ∫ t : ℝ, ((‖inghamCosWindow t‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ζ * t : ℝ) : ℂ)) :=
    integral_const_mul _ _
  rw [heq, hsub, hcm, integral_norm_inghamCosWindow_sq_mul_cexp_eq_zero hζ,
    integral_sq_mul_norm_inghamCosWindow_sq_mul_cexp_eq_zero hζ, mul_zero, sub_zero]

/-- Integrability of `inghamPsi δ t * exp (2π i η t)` on `ℝ`. -/
theorem integrable_inghamPsi_mul_cexp (δ η : ℝ) :
    Integrable (fun t : ℝ ↦ (inghamPsi δ t : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))) := by
  refine (integrable_inghamPsi δ).abs.mono' ?_ ?_
  · exact AEStronglyMeasurable.mul ((integrable_inghamPsi δ).ofReal.aestronglyMeasurable)
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ))).aestronglyMeasurable
  · refine .of_forall fun t ↦ ?_
    have hexp : 2 * Real.pi * Complex.I * ((η * t : ℝ) : ℂ) =
        ((2 * Real.pi * (η * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]

end CosineWindow

end Fourier
