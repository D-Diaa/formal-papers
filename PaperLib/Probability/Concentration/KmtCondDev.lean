/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.KmtCondQuantile

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stage 2 Conditional Density Gaussian Sandwich

From the Cramér–Petrov local CLT and Chernoff bounds of `KmtLocalClt` and the symmetric cumulant
expansions of `KmtCondQuantile`, this module proves:

1. Elementary scaled Gaussian and fourth-moment integral bounds.
2. Two-sided pointwise Gaussian sandwich and global Chernoff upper bound for
   `stage2JointDensity M n s t`.
3. Normalization asymptotics for `stage2ConvDensity M n s` and the two-sided conditional density
   sandwich with exponential outer tail decay for `stage2CondDensity M n s t`.

## Main declarations

* `ProbabilityTheory.stage2JointDensity_pointwise_and_chernoff`: two-sided pointwise Gaussian
  sandwich on `|t| ≤ c₂ * n` and Chernoff outer tail bound on `c₂ * n ≤ t`.
* `ProbabilityTheory.stage2CondDensity_sandwich`: normalized conditional density sandwich on
  `|t| ≤ c₂ * n` and outer tail decay on `Ioi (c₂ * n)`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib.Probability Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

open PaperLib.Probability (GaussianMixtureTruncation)

variable {ν : Measure ℝ} {t₀ : ℝ}

/-! ### Elementary exponential and Gaussian tail integral bounds -/

section GaussianTailHelpers

private lemma abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [Real.one_le_exp hx])]
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
    have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [h2, h3]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr hx])]
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have h2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith [h1, h2]

/-- The scaled zero-mean Gaussian density formula equals `gaussianPDFReal 0 v.toNNReal`. -/
lemma gaussianPDF_scaled_eq {v : ℝ} (hv : 0 < v) (t : ℝ) :
    (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(t ^ 2 / (2 * v))) =
      gaussianPDFReal 0 v.toNNReal t := by
  rw [gaussianPDFReal_def, Real.coe_toNNReal v hv.le]
  simp only [sub_zero]
  congr 2; ring

/-- Integrability of the scaled zero-mean Gaussian density. -/
lemma integrable_gaussian_scaled {v : ℝ} (hv : 0 < v) :
    Integrable (fun t : ℝ ↦
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(t ^ 2 / (2 * v)))) volume := by
  have h1 : Integrable (gaussianPDFReal 0 v.toNNReal) volume :=
    integrable_gaussianPDFReal 0 v.toNNReal
  exact h1.congr (ae_of_all _ fun t ↦ (gaussianPDF_scaled_eq hv t).symm)

/-- Total integral of the scaled zero-mean Gaussian density is `1`. -/
lemma integral_gaussian_scaled_eq_one {v : ℝ} (hv : 0 < v) :
    ∫ t : ℝ, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(t ^ 2 / (2 * v))) = 1 := by
  have hv_ne : v.toNNReal ≠ 0 := by
    intro h; exact hv.ne' (by simpa [Real.coe_toNNReal v hv.le] using congrArg NNReal.toReal h)
  simp_rw [gaussianPDF_scaled_eq hv]
  exact integral_gaussianPDFReal_eq_one 0 hv_ne

/-- Lower tail integral of the scaled zero-mean Gaussian density equals the Gaussian CDF. -/
lemma integral_gaussian_scaled_Iic {v : ℝ} (hv : 0 < v) (d : ℝ) :
    ∫ t in Iic d, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(t ^ 2 / (2 * v))) =
      cdf (gaussianReal 0 v.toNNReal) d := by
  have hv_ne : v.toNNReal ≠ 0 := by
    intro h; exact hv.ne' (by simpa [Real.coe_toNNReal v hv.le] using congrArg NNReal.toReal h)
  simp_rw [gaussianPDF_scaled_eq hv]
  rw [cdf_eq_real, Measure.real, gaussianReal_of_var_ne_zero 0 hv_ne,
    withDensity_apply _ measurableSet_Iic]
  have hnn : ∀ t : ℝ, 0 ≤ gaussianPDFReal 0 v.toNNReal t :=
    fun t ↦ gaussianPDFReal_nonneg 0 v.toNNReal t
  have hint := (integrable_gaussianPDFReal 0 v.toNNReal).integrableOn (s := Iic d)
  simp_rw [gaussianPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦ hnn t)]

/-- Upper tail integral of the scaled zero-mean Gaussian density equals `gaussianQ (d / √v)`. -/
lemma integral_gaussian_scaled_Ioi {v : ℝ} (hv : 0 < v) (d : ℝ) :
    ∫ t in Ioi d, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(t ^ 2 / (2 * v))) =
      gaussianQ (d / Real.sqrt v) := by
  have hv_ne : v.toNNReal ≠ 0 := by
    intro h; exact hv.ne' (by simpa [Real.coe_toNNReal v hv.le] using congrArg NNReal.toReal h)
  have hint := integrable_gaussian_scaled hv
  have hsplit : (∫ t in Iic d, (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(t ^ 2 / (2 * v)))) +
      (∫ t in Ioi d, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(t ^ 2 / (2 * v)))) = 1 := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
    exact integral_gaussian_scaled_eq_one hv
  have hcdf : cdf (gaussianReal 0 v.toNNReal) d = 1 - gaussianQ (d / Real.sqrt v) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne d,
      Real.coe_toNNReal v hv.le]
    simp only [sub_zero]
    linarith [gaussianQ_eq_one_sub_cdf (d / Real.sqrt v)]
  rw [integral_gaussian_scaled_Iic hv d, hcdf] at hsplit
  linarith

/-- Integrability of `t ^ 4 * (2π v)^{-1/2} * exp (-3 t^2 / (8 v))`. -/
lemma integrable_pow4_exp_neg_sq {v : ℝ} (hv : 0 < v) :
    Integrable (fun t : ℝ ↦ t ^ 4 * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(3 * t ^ 2 / (8 * v))))) volume := by
  have h4v : 0 < 4 * v := by positivity
  have hdom : Integrable (fun t : ℝ ↦
      64 * v ^ 2 * ((Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
        Real.exp (-(t ^ 2 / (2 * (4 * v)))))) volume :=
    (integrable_gaussian_scaled h4v).const_mul (64 * v ^ 2)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hu : 0 ≤ t ^ 2 / (4 * v) := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hu 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  have hpow : (t ^ 2 / (4 * v)) ^ 2 / 2 ≤ Real.exp (t ^ 2 / (4 * v)) := by
    norm_num at hsum; linarith
  have ht4 : t ^ 4 ≤ 32 * v ^ 2 * Real.exp (t ^ 2 / (4 * v)) := by
    have h1 : (t ^ 2 / (4 * v)) ^ 2 / 2 = t ^ 4 / (32 * v ^ 2) := by
      field_simp [hv.ne']; ring
    rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < 32 * v ^ 2)] at hpow
    linarith
  have hsqrt : Real.sqrt (2 * Real.pi * (4 * v)) = 2 * Real.sqrt (2 * Real.pi * v) := by
    rw [show 2 * Real.pi * (4 * v) = 2 ^ 2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hexp_eq : Real.exp (t ^ 2 / (4 * v)) * Real.exp (-(3 * t ^ 2 / (8 * v))) =
      Real.exp (-(t ^ 2 / (2 * (4 * v)))) := by
    rw [← Real.exp_add]; congr 1; field_simp [hv.ne']; ring
  calc t ^ 4 * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * v))))
      ≤ 32 * v ^ 2 * Real.exp (t ^ 2 / (4 * v)) *
          ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * v)))) :=
        mul_le_mul_of_nonneg_right ht4 (by positivity)
    _ = 32 * v ^ 2 * (Real.sqrt (2 * Real.pi * v))⁻¹ *
          (Real.exp (t ^ 2 / (4 * v)) * Real.exp (-(3 * t ^ 2 / (8 * v)))) := by ring
    _ = 64 * v ^ 2 * ((Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
          Real.exp (-(t ^ 2 / (2 * (4 * v))))) := by
        rw [hexp_eq, hsqrt, mul_inv]; ring

/-- Uniform integral bound `∫ (2π v)^{-1/2} exp (-3 t^2 / (8 v)) ≤ 2`. -/
lemma integral_gaussian_three_eighths_le {v : ℝ} (hv : 0 < v) :
    ∫ t : ℝ, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * v))) ≤ 2 := by
  have h4v : 0 < 4 * v := by positivity
  have hsqrt : Real.sqrt (2 * Real.pi * (4 * v)) = 2 * Real.sqrt (2 * Real.pi * v) := by
    rw [show 2 * Real.pi * (4 * v) = 2 ^ 2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hdom : Integrable (fun t : ℝ ↦
      2 * ((Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
        Real.exp (-(t ^ 2 / (2 * (4 * v)))))) volume :=
    (integrable_gaussian_scaled h4v).const_mul 2
  have hpt : ∀ t : ℝ, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * v))) ≤
      2 * ((Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
        Real.exp (-(t ^ 2 / (2 * (4 * v))))) := fun t ↦ by
    have h1 : -(3 * t ^ 2 / (8 * v)) ≤ -(t ^ 2 / (2 * (4 * v))) := by
      have hnn : 0 ≤ t ^ 2 / (4 * v) := by positivity
      have h2 : 3 * t ^ 2 / (8 * v) - t ^ 2 / (2 * (4 * v)) = t ^ 2 / (4 * v) := by
        field_simp [hv.ne']; ring
      linarith
    have hinv : (Real.sqrt (2 * Real.pi * v))⁻¹ =
        2 * (Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ := by
      rw [hsqrt, mul_inv]; ring
    rw [hinv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1)
      (by positivity)) (by norm_num)
  have hint : Integrable (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(3 * t ^ 2 / (8 * v)))) volume :=
    hdom.mono' (by fun_prop) (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt t)
  calc ∫ t : ℝ, (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * v)))
      ≤ ∫ t : ℝ, 2 * ((Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
          Real.exp (-(t ^ 2 / (2 * (4 * v))))) :=
        integral_mono hint hdom hpt
    _ = 2 * ∫ t : ℝ, (Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
          Real.exp (-(t ^ 2 / (2 * (4 * v)))) := integral_const_mul _ _
    _ = 2 := by rw [integral_gaussian_scaled_eq_one h4v, mul_one]

/-- Fourth-moment bound `∫ t^4 * (2π v)^{-1/2} exp (-3 t^2 / (8 v)) ≤ 64 v^2`. -/
lemma integral_pow4_mul_gaussian_three_eighths_le {v : ℝ} (hv : 0 < v) :
    ∫ t : ℝ, t ^ 4 * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(3 * t ^ 2 / (8 * v)))) ≤ 64 * v ^ 2 := by
  have h4v : 0 < 4 * v := by positivity
  have hdom : Integrable (fun t : ℝ ↦
      64 * v ^ 2 * ((Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
        Real.exp (-(t ^ 2 / (2 * (4 * v)))))) volume :=
    (integrable_gaussian_scaled h4v).const_mul (64 * v ^ 2)
  have hpt : ∀ t : ℝ, t ^ 4 * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
      Real.exp (-(3 * t ^ 2 / (8 * v)))) ≤
      64 * v ^ 2 * ((Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
        Real.exp (-(t ^ 2 / (2 * (4 * v))))) := fun t ↦ by
    have hu : 0 ≤ t ^ 2 / (4 * v) := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hpow : (t ^ 2 / (4 * v)) ^ 2 / 2 ≤ Real.exp (t ^ 2 / (4 * v)) := by
      norm_num at hsum; linarith
    have ht4 : t ^ 4 ≤ 32 * v ^ 2 * Real.exp (t ^ 2 / (4 * v)) := by
      have h1 : (t ^ 2 / (4 * v)) ^ 2 / 2 = t ^ 4 / (32 * v ^ 2) := by
        field_simp [hv.ne']; ring
      rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < 32 * v ^ 2)] at hpow; linarith
    have hsqrt : Real.sqrt (2 * Real.pi * (4 * v)) = 2 * Real.sqrt (2 * Real.pi * v) := by
      rw [show 2 * Real.pi * (4 * v) = 2 ^ 2 * (2 * Real.pi * v) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hexp_eq : Real.exp (t ^ 2 / (4 * v)) * Real.exp (-(3 * t ^ 2 / (8 * v))) =
        Real.exp (-(t ^ 2 / (2 * (4 * v)))) := by
      rw [← Real.exp_add]; congr 1; field_simp [hv.ne']; ring
    calc t ^ 4 * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * v))))
        ≤ 32 * v ^ 2 * Real.exp (t ^ 2 / (4 * v)) *
            ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * v)))) :=
          mul_le_mul_of_nonneg_right ht4 (by positivity)
      _ = 32 * v ^ 2 * (Real.sqrt (2 * Real.pi * v))⁻¹ *
            (Real.exp (t ^ 2 / (4 * v)) * Real.exp (-(3 * t ^ 2 / (8 * v)))) := by ring
      _ = 64 * v ^ 2 * ((Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
            Real.exp (-(t ^ 2 / (2 * (4 * v))))) := by
          rw [hexp_eq, hsqrt, mul_inv]; ring
  calc ∫ t : ℝ, t ^ 4 * ((Real.sqrt (2 * Real.pi * v))⁻¹ *
          Real.exp (-(3 * t ^ 2 / (8 * v))))
      ≤ ∫ t : ℝ, 64 * v ^ 2 * ((Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
          Real.exp (-(t ^ 2 / (2 * (4 * v))))) :=
        integral_mono (integrable_pow4_exp_neg_sq hv) hdom hpt
    _ = 64 * v ^ 2 * ∫ t : ℝ, (Real.sqrt (2 * Real.pi * (4 * v)))⁻¹ *
          Real.exp (-(t ^ 2 / (2 * (4 * v)))) := integral_const_mul _ _
    _ = 64 * v ^ 2 := by rw [integral_gaussian_scaled_eq_one h4v, mul_one]

/-- Exponential fourth-moment tail bound `∫_{r > 0} r^4 exp (-a r) ≤ 768 / a^5`. -/
lemma integral_pow4_exp_neg_Ioi_le {a : ℝ} (ha : 0 < a) :
    ∫ r in Ioi (0 : ℝ), r ^ 4 * Real.exp (-a * r) ≤ 768 / a ^ 5 := by
  have ha2 : 0 < a / 2 := by positivity
  have hdom : IntegrableOn (fun r : ℝ ↦ (384 / a ^ 4) * Real.exp (-(a / 2) * r)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul _
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      r ^ 4 * Real.exp (-a * r) ≤ (384 / a ^ 4) * Real.exp (-(a / 2) * r) := fun r hr ↦ by
    have hr0 : 0 ≤ r := le_of_lt hr
    have hu : 0 ≤ a * r / 2 := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hu 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hpow : (a * r / 2) ^ 4 / 24 ≤ Real.exp (a * r / 2) := by
      have h1 : 0 ≤ a * r / 2 := hu
      have h2 : 0 ≤ (a * r / 2) ^ 2 / 2 := by positivity
      have h3 : 0 ≤ (a * r / 2) ^ 3 / 6 := by positivity
      norm_num at hsum; linarith
    have hr4 : r ^ 4 ≤ (384 / a ^ 4) * Real.exp (a * r / 2) := by
      have h1 : (a * r / 2) ^ 4 / 24 = r ^ 4 / (384 / a ^ 4) := by
        field_simp [ha.ne']; ring
      rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < 384 / a ^ 4)] at hpow
      linarith
    have hexp_eq : Real.exp (a * r / 2) * Real.exp (-a * r) = Real.exp (-(a / 2) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc r ^ 4 * Real.exp (-a * r)
        ≤ (384 / a ^ 4) * Real.exp (a * r / 2) * Real.exp (-a * r) :=
          mul_le_mul_of_nonneg_right hr4 (Real.exp_pos _).le
      _ = (384 / a ^ 4) * (Real.exp (a * r / 2) * Real.exp (-a * r)) := by ring
      _ = (384 / a ^ 4) * Real.exp (-(a / 2) * r) := by rw [hexp_eq]
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ 4 * Real.exp (-a * r)) (Ioi 0) :=
    hdom.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt r hr)
  have hbase : ∫ r in Ioi (0 : ℝ), Real.exp (-(a / 2) * r) = 2 / a := by
    have h1 := integral_mul_exp_neg_Ioi ha2
    rw [integral_const_mul] at h1
    field_simp [ha.ne'] at h1 ⊢
    linarith
  calc ∫ r in Ioi (0 : ℝ), r ^ 4 * Real.exp (-a * r)
      ≤ ∫ r in Ioi (0 : ℝ), (384 / a ^ 4) * Real.exp (-(a / 2) * r) :=
        setIntegral_mono_on hint hdom measurableSet_Ioi hpt
    _ = (384 / a ^ 4) * ∫ r in Ioi (0 : ℝ), Real.exp (-(a / 2) * r) := integral_const_mul _ _
    _ = (384 / a ^ 4) * (2 / a) := by rw [hbase]
    _ = 768 / a ^ 5 := by field_simp [ha.ne']; ring

end GaussianTailHelpers

/-! ### Joint density pointwise sandwich and global Chernoff outer tail bound -/

section JointDensityBounds

private lemma abs_cgf_second_deriv_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmean : ∫ x, x ∂μ = 0) (hvar : ∫ x, x ^ 2 ∂μ = 1) (P : KmtTiltParams μ)
    {h₂ M₃ : ℝ} (hh₂_le : h₂ ≤ P.h₁)
    (hM₃ : ∀ h : ℝ, |h| ≤ h₂ → |iteratedDeriv 3 (cgf id μ) h| ≤ M₃)
    {h₀ : ℝ} (hh₀ : |h₀| ≤ h₂) :
    |iteratedDeriv 2 (cgf id μ) h₀ - 1| ≤ M₃ * |h₀| := by
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id μ) :=
    P.mem_interior 0 (by simp [P.h₁_pos.le])
  have hv0 : iteratedDeriv 2 (cgf id μ) 0 = 1 := by
    rw [← variance_tilted_mul (X := id) h0_mem]
    have htz : (μ.tilted fun x ↦ (0 : ℝ) * id x) = μ := by simp
    rw [htz, variance_eq_integral (by fun_prop)]
    simp [hmean, hvar]
  have hdiff : ∀ x ∈ Icc (-h₂) h₂,
      HasDerivAt (iteratedDeriv 2 (cgf id μ)) (iteratedDeriv 3 (cgf id μ) x) x := fun x hx ↦ by
    have han : AnalyticAt ℝ (cgf id μ) x :=
      analyticAt_cgf (P.mem_interior x ((abs_le.mpr hx).trans hh₂_le))
    have hda : DifferentiableAt ℝ (iteratedDeriv 2 (cgf id μ)) x := by
      have h1 : AnalyticAt ℝ (deriv (deriv (cgf id μ))) x := han.deriv.deriv
      have heq : deriv (deriv (cgf id μ)) = iteratedDeriv 2 (cgf id μ) := by
        ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [← heq]; exact h1.differentiableAt
    have h3 : deriv (iteratedDeriv 2 (cgf id μ)) x = iteratedDeriv 3 (cgf id μ) x :=
      (congr_fun (iteratedDeriv_succ (n := 2) (f := cgf id μ)) x).symm
    rw [← h3]; exact hda.hasDerivAt
  have hh₂_nn : 0 ≤ h₂ := (abs_nonneg h₀).trans hh₀
  rw [← hv0]
  rcases lt_trichotomy 0 h₀ with hlt | rfl | hgt
  · obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope (iteratedDeriv 2 (cgf id μ)) hlt
      (fun t ht ↦ (hdiff t ⟨by linarith [ht.1, hh₂_nn],
        ht.2.trans (abs_le.mp hh₀).2⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdiff t ⟨by linarith [ht.1, hh₂_nn],
        ht.2.le.trans (abs_le.mp hh₀).2⟩).differentiableAt.differentiableWithinAt)
    have hc_mem : c ∈ Icc (-h₂) h₂ :=
      ⟨by linarith [hc.1, hh₂_nn], hc.2.le.trans (abs_le.mp hh₀).2⟩
    rw [(hdiff c hc_mem).deriv, sub_zero, eq_div_iff hlt.ne'] at hmc
    rw [← hmc, abs_mul, abs_of_pos hlt]
    exact mul_le_mul_of_nonneg_right (hM₃ c (abs_le.mpr hc_mem)) hlt.le
  · simp
  · obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope (iteratedDeriv 2 (cgf id μ)) hgt
      (fun t ht ↦ (hdiff t ⟨(abs_le.mp hh₀).1.trans ht.1,
        by linarith [ht.2, hh₂_nn]⟩).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdiff t ⟨(abs_le.mp hh₀).1.trans ht.1.le,
        by linarith [ht.2, hh₂_nn]⟩).differentiableAt.differentiableWithinAt)
    have hc_mem : c ∈ Icc (-h₂) h₂ :=
      ⟨(abs_le.mp hh₀).1.trans hc.1.le, by linarith [hc.2, hh₂_nn]⟩
    have hneg : 0 < -h₀ := neg_pos.mpr hgt
    rw [(hdiff c hc_mem).deriv, zero_sub, eq_div_iff hneg.ne'] at hmc
    rw [abs_sub_comm, ← hmc, abs_mul, abs_of_pos hneg, abs_of_neg hgt]
    exact mul_le_mul_of_nonneg_right (hM₃ c (abs_le.mpr hc_mem)) hneg.le

/-- Two-sided pointwise Gaussian sandwich on `|t| ≤ c₂ * n` and global Chernoff upper bound on
`c₂ * n ≤ t` for `stage2JointDensity M n s t`. -/
theorem stage2JointDensity_pointwise_and_chernoff
    (M : GaussianMixtureTruncation ν t₀) (hpS : 1 / 2 < M.pS) (ht₀ : 0 < t₀)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (P : KmtTiltParams M.ν') :
    ∃ (c₀ c₂ η CE Cup M₃ : ℝ) (n₀ : ℕ),
      0 < c₀ ∧ 0 < c₂ ∧ 0 < η ∧ 0 < CE ∧ 0 < Cup ∧ 1 ≤ M₃ ∧ 2 ≤ n₀ ∧
      c₂ = 4 * η ∧ c₂ ≤ 1 ∧ CE * c₂ ^ 2 ≤ 1 / 256 ∧
      ∀ n : ℕ, n₀ ≤ n → ∀ s : ℝ, |s| ≤ c₀ * (n : ℝ) →
        ∃ h₀ : ℝ, |h₀| ≤ P.h₁ ∧ deriv (cgf id M.ν') h₀ = s / (2 * (n : ℝ)) ∧
          |h₀| ≤ |s| / (n : ℝ) ∧
          let a := iteratedDeriv 2 (cgf id M.ν') h₀
          let vs : ℝ := 2 * (n : ℝ) * a
          let As : ℝ := (Real.sqrt (2 * Real.pi * vs))⁻¹ *
            Real.exp (-2 * (n : ℝ) * (h₀ * (s / (2 * (n : ℝ))) - cgf id M.ν' h₀))
          |a - 1| ≤ M₃ * |s| / (n : ℝ) ∧
          (∀ t : ℝ, |t| ≤ c₂ * (n : ℝ) →
            As * ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
                Real.exp (-CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3)) ≤
              stage2JointDensity M n s t ∧
            stage2JointDensity M n s t ≤
              As * ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
                Real.exp (CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3))) ∧
          (∀ t : ℝ, c₂ * (n : ℝ) ≤ t →
            stage2JointDensity M n s t ≤
              (Cup ^ 2 / (2 * (n : ℝ))) *
                Real.exp (-2 * (n : ℝ) * (h₀ * (s / (2 * (n : ℝ))) - cgf id M.ν' h₀)) *
                Real.exp (-(η / 2) * t)) := by
  obtain ⟨h₂, Cclt, Cup, hh₂_pos, hh₂_le1, _hh₂_let, hCclt_pos, hCup_pos,
    hchern, hclt⟩ := stage2Density_cramer_local_clt_and_chernoff M hpS ht₀ hmean P
  obtain ⟨M₃, M₄, hM₃_ge, hM₄_ge, hM₃, hM₄⟩ := cgf_deriv_bounds P hh₂_le1
  have hmean' : ∫ x, x ∂M.ν' = 0 := M.ν'_mean hmean
  have hvar' : ∫ x, x ^ 2 ∂M.ν' = 1 := M.ν'_var hvar
  let CI : ℝ := 80 * M₃ ^ 2 + 80 * M₃ * M₄ + 40 * M₄ ^ 2
  let CV : ℝ := 64 * M₃ ^ 2 + 64 * M₃ * M₄ + 32 * M₄ ^ 2
  have hCI_pos : 0 < CI := by dsimp only [CI]; positivity
  have hCV_pos : 0 < CV := by dsimp only [CV]; positivity
  let CE : ℝ := 4 * Cclt + CV / 4 + CI / 16 + 1
  have hCE_pos : 0 < CE := by dsimp only [CE]; positivity
  let η : ℝ := min (min (h₂ / 8) (1 / 4))
    (min (1 / (4 * Real.sqrt (256 * CE))) (1 / (4 * Real.sqrt (2 * CV))))
  have hη_pos : 0 < η := by
    dsimp only [η]
    exact lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  let c₂ : ℝ := 4 * η
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hc₂_le_h₂ : c₂ ≤ h₂ / 2 := by
    have : η ≤ h₂ / 8 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [c₂]; linarith
  have hc₂_le1 : c₂ ≤ 1 := by
    have : η ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [c₂]; linarith
  have hCE_c2 : CE * c₂ ^ 2 ≤ 1 / 256 := by
    have hη_le : η ≤ 1 / (4 * Real.sqrt (256 * CE)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hc2_le : c₂ ≤ 1 / Real.sqrt (256 * CE) := by
      dsimp only [c₂]
      calc 4 * η ≤ 4 * (1 / (4 * Real.sqrt (256 * CE))) := by linarith
        _ = 1 / Real.sqrt (256 * CE) := by
            field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
    have hsq : c₂ ^ 2 ≤ (1 / Real.sqrt (256 * CE)) ^ 2 :=
      pow_le_pow_left₀ hc₂_pos.le hc2_le 2
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hCE_pos.le
    have heq : CE * (1 / (256 * CE)) = 1 / 256 := by field_simp [hCE_pos.ne']
    linarith
  have hCV_c2 : CV * (c₂ / 2) ^ 2 ≤ 1 / 2 := by
    have hη_le : η ≤ 1 / (4 * Real.sqrt (2 * CV)) := (min_le_right _ _).trans (min_le_right _ _)
    have hc2_le : c₂ / 2 ≤ 1 / (2 * Real.sqrt (2 * CV)) := by
      dsimp only [c₂]
      calc 4 * η / 2 ≤ 4 * (1 / (4 * Real.sqrt (2 * CV))) / 2 := by linarith
        _ = 1 / (2 * Real.sqrt (2 * CV)) := by
            field_simp [(Real.sqrt_pos.mpr (by positivity)).ne']
    have hsq : (c₂ / 2) ^ 2 ≤ (1 / (2 * Real.sqrt (2 * CV))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hc2_le 2
    have hrhs : (1 / (2 * Real.sqrt (2 * CV))) ^ 2 = 1 / (8 * CV) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hrhs] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hCV_pos.le
    have heq : CV * (1 / (8 * CV)) = 1 / 8 := by field_simp [hCV_pos.ne']
    linarith
  let c₀ : ℝ := h₂ / 4
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let n₀ : ℕ := max 2 (Nat.ceil (2 * Cclt))
  have hn₀_ge2 : 2 ≤ n₀ := le_max_left _ _
  refine ⟨c₀, c₂, η, CE, Cup, M₃, n₀, hc₀_pos, hc₂_pos, hη_pos, hCE_pos, hCup_pos,
    hM₃_ge, hn₀_ge2, rfl, hc₂_le1, hCE_c2, fun n hn s hs ↦ ?_⟩
  have hn2 : 2 ≤ n := hn₀_ge2.trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCclt_n : Cclt / (n : ℝ) ≤ 1 / 2 := by
    have h1 : 2 * Cclt ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 2 _).trans hn))
    rw [div_le_iff₀ hn_pos]; linarith
  set u : ℝ := s / (2 * (n : ℝ))
  have hu_le : |u| ≤ h₂ / 8 := by
    dsimp only [u]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ)), div_le_iff₀ (by positivity)]
    have : c₀ * (n : ℝ) = (h₂ / 4) * (n : ℝ) := rfl
    linarith
  obtain ⟨h₀, hh₀_le, hμ₀, hh₀_2u⟩ :=
    invert_deriv_cgf_two_sided hmean' P hh₂_pos hh₂_le1 (u := u) (by linarith)
  have hh₀_half : |h₀| ≤ h₂ / 2 := by linarith
  have hh₀_s : |h₀| ≤ |s| / (n : ℝ) := by
    calc |h₀| ≤ 2 * |u| := hh₀_2u
      _ = 2 * (|s| / (2 * (n : ℝ))) := by
          dsimp only [u]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
      _ = |s| / (n : ℝ) := by field_simp [hn_pos.ne']
  have ha_sub_one : |iteratedDeriv 2 (cgf id M.ν') h₀ - 1| ≤ M₃ * |s| / (n : ℝ) := by
    have h1 := abs_cgf_second_deriv_sub_one_le hmean' hvar' P hh₂_le1 hM₃ hh₀_le
    have h2 := mul_le_mul_of_nonneg_left hh₀_s (by linarith : (0 : ℝ) ≤ M₃)
    linarith [show M₃ * (|s| / (n : ℝ)) = M₃ * |s| / (n : ℝ) by ring]
  refine ⟨h₀, hh₀_le.trans hh₂_le1, hμ₀, hh₀_s, ha_sub_one, ?_, ?_⟩
  · -- Pointwise sandwich on `|t| ≤ c₂ * n`
    intro t ht
    set v : ℝ := t / (2 * (n : ℝ))
    have hv_le : |v| ≤ c₂ / 2 := by
      dsimp only [v]
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ)), div_le_iff₀ (by positivity)]
      linarith
    have hv1 : |v| ≤ 1 := by linarith
    have huvP : |u + v| ≤ h₂ / 2 := by
      calc |u + v| ≤ |u| + |v| := abs_add_le u v
        _ ≤ h₂ / 8 + c₂ / 2 := add_le_add hu_le hv_le
        _ ≤ h₂ / 2 := by linarith
    have huvM : |u - v| ≤ h₂ / 2 := by
      calc |u - v| ≤ |u| + |v| := abs_sub u v
        _ ≤ h₂ / 8 + c₂ / 2 := add_le_add hu_le hv_le
        _ ≤ h₂ / 2 := by linarith
    obtain ⟨hP, hhP_le, hμP, _⟩ := invert_deriv_cgf_two_sided hmean' P hh₂_pos hh₂_le1 huvP
    obtain ⟨hM, hhM_le, hμM, _⟩ := invert_deriv_cgf_two_sided hmean' P hh₂_pos hh₂_le1 huvM
    have hsym := cgf_sym_rate_and_var_approx P hh₂_le1 hM₃_ge hM₄_ge hM₃ hM₄
      hh₀_le hhP_le hhM_le hμ₀ hμP hμM hv1
    dsimp only at hsym
    set a := iteratedDeriv 2 (cgf id M.ν') h₀
    set aP := iteratedDeriv 2 (cgf id M.ν') hP
    set aM := iteratedDeriv 2 (cgf id M.ν') hM
    have ha_pos : 0 < a := by linarith [P.var_ge_half h₀ (hh₀_le.trans hh₂_le1)]
    have haP_pos : 0 < aP := by linarith [P.var_ge_half hP (hhP_le.trans hh₂_le1)]
    have haM_pos : 0 < aM := by linarith [P.var_ge_half hM (hhM_le.trans hh₂_le1)]
    set I0 : ℝ := h₀ * u - cgf id M.ν' h₀
    set IP : ℝ := hP * (u + v) - cgf id M.ν' hP
    set IM : ℝ := hM * (u - v) - cgf id M.ν' hM
    set vs : ℝ := 2 * (n : ℝ) * a
    have hvs_pos : 0 < vs := by positivity
    have hcltP := hclt n hn2 hP hhP_le
    have hcltM := hclt n hn2 hM hhM_le
    dsimp only at hcltP hcltM
    rw [hμP] at hcltP
    rw [hμM] at hcltM
    have hargP : (n : ℝ) * (u + v) = (s + t) / 2 := by
      dsimp only [u, v]; field_simp [hn_pos.ne']
    have hargM : (n : ℝ) * (u - v) = (s - t) / 2 := by
      dsimp only [u, v]; field_simp [hn_pos.ne']
    rw [hargP] at hcltP
    rw [hargM] at hcltM
    set MP : ℝ := (Real.sqrt (2 * Real.pi * (n : ℝ) * aP))⁻¹ * Real.exp (-((n : ℝ) * IP))
    set MM : ℝ := (Real.sqrt (2 * Real.pi * (n : ℝ) * aM))⁻¹ * Real.exp (-((n : ℝ) * IM))
    have hMP_pos : 0 < MP := by dsimp only [MP]; positivity
    have hMM_pos : 0 < MM := by dsimp only [MM]; positivity
    have hP_lo : MP * Real.exp (-2 * (Cclt / (n : ℝ))) ≤
        smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + t) / 2) := by
      have h1 : 1 - Cclt / (n : ℝ) ≤
          smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + t) / 2) / MP := by
        linarith [(abs_le.mp hcltP).1]
      have h2 := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ Cclt / (n : ℝ)) hCclt_n
      have h3 : Real.exp (-2 * (Cclt / (n : ℝ))) ≤
          smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + t) / 2) / MP :=
        h2.trans h1
      rwa [le_div_iff₀ hMP_pos, mul_comm] at h3
    have hP_hi : smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + t) / 2) ≤
        MP * Real.exp (Cclt / (n : ℝ)) := by
      have h1 : smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + t) / 2) / MP ≤
          1 + Cclt / (n : ℝ) := by
        linarith [(abs_le.mp hcltP).2]
      have h2 : 1 + Cclt / (n : ℝ) ≤ Real.exp (Cclt / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (Cclt / (n : ℝ))]
      have h3 := h1.trans h2
      rwa [div_le_iff₀ hMP_pos, mul_comm] at h3
    have hM_lo : MM * Real.exp (-2 * (Cclt / (n : ℝ))) ≤
        smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - t) / 2) := by
      have h1 : 1 - Cclt / (n : ℝ) ≤
          smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - t) / 2) / MM := by
        linarith [(abs_le.mp hcltM).1]
      have h2 := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ Cclt / (n : ℝ)) hCclt_n
      have h3 : Real.exp (-2 * (Cclt / (n : ℝ))) ≤
          smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - t) / 2) / MM :=
        h2.trans h1
      rwa [le_div_iff₀ hMM_pos, mul_comm] at h3
    have hM_hi : smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - t) / 2) ≤
        MM * Real.exp (Cclt / (n : ℝ)) := by
      have h1 : smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - t) / 2) / MM ≤
          1 + Cclt / (n : ℝ) := by
        linarith [(abs_le.mp hcltM).2]
      have h2 : 1 + Cclt / (n : ℝ) ≤ Real.exp (Cclt / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (Cclt / (n : ℝ))]
      have h3 := h1.trans h2
      rwa [div_le_iff₀ hMM_pos, mul_comm] at h3
    have hprod_eq : MP * MM / 2 =
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-2 * (n : ℝ) * I0)) *
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
        (a / Real.sqrt (aP * aM)) *
        Real.exp (-((n : ℝ) * (IP + IM - 2 * I0 - v ^ 2 / a))) := by
      have hsqrt_prod : Real.sqrt (2 * Real.pi * (n : ℝ) * aP) *
          Real.sqrt (2 * Real.pi * (n : ℝ) * aM) =
          (2 * Real.pi * (n : ℝ)) * Real.sqrt (aP * aM) := by
        rw [← Real.sqrt_mul (by positivity),
          show 2 * Real.pi * (n : ℝ) * aP * (2 * Real.pi * (n : ℝ) * aM) =
            (2 * Real.pi * (n : ℝ)) ^ 2 * (aP * aM) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hsq_vs : Real.sqrt (2 * Real.pi * vs) * Real.sqrt (2 * Real.pi * vs) =
          2 * Real.pi * vs := Real.mul_self_sqrt (by positivity)
      have hnv2 : (n : ℝ) * (v ^ 2 / a) = t ^ 2 / (2 * vs) := by
        dsimp only [v, vs]; field_simp [hn_pos.ne', ha_pos.ne']
      have hexp_prod : Real.exp (-((n : ℝ) * IP)) * Real.exp (-((n : ℝ) * IM)) =
          Real.exp (-2 * (n : ℝ) * I0) * Real.exp (-(t ^ 2 / (2 * vs))) *
            Real.exp (-((n : ℝ) * (IP + IM - 2 * I0 - v ^ 2 / a))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← hnv2]
        congr 1; ring
      dsimp only [MP, MM]
      calc (Real.sqrt (2 * Real.pi * (n : ℝ) * aP))⁻¹ * Real.exp (-((n : ℝ) * IP)) *
            ((Real.sqrt (2 * Real.pi * (n : ℝ) * aM))⁻¹ * Real.exp (-((n : ℝ) * IM))) / 2
          = (2 * (Real.sqrt (2 * Real.pi * (n : ℝ) * aP) *
              Real.sqrt (2 * Real.pi * (n : ℝ) * aM)))⁻¹ *
              (Real.exp (-((n : ℝ) * IP)) * Real.exp (-((n : ℝ) * IM))) := by
              rw [mul_inv, mul_inv]; ring
        _ = ((2 * Real.pi * vs)⁻¹ * (a / Real.sqrt (aP * aM))) *
              (Real.exp (-2 * (n : ℝ) * I0) * Real.exp (-(t ^ 2 / (2 * vs))) *
                Real.exp (-((n : ℝ) * (IP + IM - 2 * I0 - v ^ 2 / a)))) := by
              rw [hsqrt_prod, hexp_prod]; congr 1
              dsimp only [vs]
              have hne1 : (2 * Real.pi * (n : ℝ)) ≠ 0 := by positivity
              have hne2 : Real.sqrt (aP * aM) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              field_simp [hne1, hne2, ha_pos.ne']
        _ = ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-2 * (n : ℝ) * I0)) *
              ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
              (a / Real.sqrt (aP * aM)) *
              Real.exp (-((n : ℝ) * (IP + IM - 2 * I0 - v ^ 2 / a))) := by
              have hinv : (2 * Real.pi * vs)⁻¹ =
                  (Real.sqrt (2 * Real.pi * vs))⁻¹ * (Real.sqrt (2 * Real.pi * vs))⁻¹ := by
                rw [← mul_inv, hsq_vs]
              rw [hinv]; ring
    have hv_err_le : CV * v ^ 2 ≤ 1 / 2 := by
      have hv2 : v ^ 2 ≤ (c₂ / 2) ^ 2 := by
        rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) hv_le 2
      have hmul := mul_le_mul_of_nonneg_left hv2 hCV_pos.le
      linarith
    have hvar_lo : Real.exp (-2 * (CV * v ^ 2)) ≤ a / Real.sqrt (aP * aM) :=
      (exp_neg_two_mul_le_one_sub (by positivity) hv_err_le).trans
        (by linarith [(abs_le.mp hsym.2).1])
    have hvar_hi : a / Real.sqrt (aP * aM) ≤ Real.exp (CV * v ^ 2) :=
      (by linarith [(abs_le.mp hsym.2).2] : a / Real.sqrt (aP * aM) ≤ 1 + CV * v ^ 2).trans
        (by linarith [Real.add_one_le_exp (CV * v ^ 2)])
    have hrate_abs : |(n : ℝ) * (IP + IM - 2 * I0 - v ^ 2 / a)| ≤
        (CI / 16) * (t ^ 4 / (n : ℝ) ^ 3) := by
      rw [abs_mul, abs_of_pos hn_pos]
      have hv4 : v ^ 4 = t ^ 4 / (16 * (n : ℝ) ^ 4) := by
        dsimp only [v]; field_simp [hn_pos.ne']; ring
      have h1 : (n : ℝ) * |IP + IM - 2 * I0 - v ^ 2 / a| ≤ (n : ℝ) * (CI * v ^ 4) := by
        have hsym1 : |IP + IM - 2 * I0 - v ^ 2 / a| ≤ CI * v ^ 4 := by
          dsimp only [IP, IM, I0, CI]; rw [← hμP, ← hμM, ← hμ₀]; exact hsym.1
        exact mul_le_mul_of_nonneg_left hsym1 hn_pos.le
      rw [hv4] at h1
      calc (n : ℝ) * |IP + IM - 2 * I0 - v ^ 2 / a|
          ≤ (n : ℝ) * (CI * (t ^ 4 / (16 * (n : ℝ) ^ 4))) := h1
        _ = (CI / 16) * (t ^ 4 / (n : ℝ) ^ 3) := by field_simp [hn_pos.ne']
    have hv2_amgm : v ^ 2 ≤ (1 / 8) * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3) := by
      have hsq : 0 ≤ (1 / Real.sqrt (n : ℝ) - t ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ))) ^ 2 :=
        sq_nonneg _
      have hsn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hv2_eq : v ^ 2 = (1 / 4) * (t ^ 2 / (n : ℝ) ^ 2) := by
        dsimp only [v]; field_simp [hn_pos.ne']; ring
      rw [hv2_eq]
      have h2t : 2 * (t ^ 2 / (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3 := by
        have hcross : (1 / Real.sqrt (n : ℝ) - t ^ 2 / ((n : ℝ) * Real.sqrt (n : ℝ))) ^ 2 =
            1 / (n : ℝ) - 2 * (t ^ 2 / (n : ℝ) ^ 2) + t ^ 4 / (n : ℝ) ^ 3 := by
          have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hn_pos.ne', hsn_ne]
          rw [hsn]; ring
        linarith
      linarith
    have hexp_sum_le : 4 * (Cclt / (n : ℝ)) + 2 * (CV * v ^ 2) +
        (CI / 16) * (t ^ 4 / (n : ℝ) ^ 3) ≤ CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3) := by
      have h1 : 2 * (CV * v ^ 2) ≤ (CV / 4) * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3) := by
        nlinarith only [hv2_amgm, hCV_pos]
      have h2 : 4 * (Cclt / (n : ℝ)) ≤
          (4 * Cclt) * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3) := by
        have hnn4 : 0 ≤ t ^ 4 / (n : ℝ) ^ 3 := by positivity
        have heq4 : 4 * (Cclt / (n : ℝ)) = 4 * Cclt * (1 / (n : ℝ)) := by ring
        nlinarith only [hCclt_pos, heq4, hnn4]
      have h3 : (CI / 16) * (t ^ 4 / (n : ℝ) ^ 3) ≤
          (CI / 16) * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3) := by
        have : 0 ≤ 1 / (n : ℝ) := by positivity
        nlinarith only [hCI_pos, this]
      have hnn : 0 ≤ 1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3 := by positivity
      dsimp only [CE]; nlinarith only [h1, h2, h3, hnn]
    set Base : ℝ := ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-2 * (n : ℝ) * I0)) *
      ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs))))
    have hBase_pos : 0 < Base := by dsimp only [Base]; positivity
    constructor
    · have hmul_lo : (MP * MM / 2) * Real.exp (-4 * (Cclt / (n : ℝ))) ≤
          stage2JointDensity M n s t := by
        rw [stage2JointDensity_def]
        have hprod := mul_le_mul hP_lo hM_lo (by positivity)
          (smoothMixtureSumDensity_nonneg M.hpS_pos.le M.hpB_pos.le M.μS M.vSNN M.νB n _)
        have hdiv := div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 2)
        calc (MP * MM / 2) * Real.exp (-4 * (Cclt / (n : ℝ)))
            = MP * Real.exp (-2 * (Cclt / (n : ℝ))) *
                (MM * Real.exp (-2 * (Cclt / (n : ℝ)))) / 2 := by
                rw [show -4 * (Cclt / (n : ℝ)) =
                  -2 * (Cclt / (n : ℝ)) + -2 * (Cclt / (n : ℝ)) by ring, Real.exp_add]; ring
          _ ≤ smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s + t) / 2) *
                smoothMixtureSumDensity M.pS M.pB M.μS M.vSNN M.νB n ((s - t) / 2) / 2 := hdiv
      refine le_trans ?_ hmul_lo
      rw [hprod_eq]
      have hrate_lo : Real.exp (-(CI / 16 * (t ^ 4 / (n : ℝ) ^ 3))) ≤
          Real.exp (-((n : ℝ) * (IP + IM - 2 * I0 - v ^ 2 / a))) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hrate_abs).2])
      have hcomb : Base * Real.exp (-CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3)) ≤
          Base * Real.exp (-2 * (CV * v ^ 2)) *
            Real.exp (-(CI / 16 * (t ^ 4 / (n : ℝ) ^ 3))) *
            Real.exp (-4 * (Cclt / (n : ℝ))) := by
        rw [mul_assoc Base, mul_assoc Base, ← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hBase_pos.le
      refine hcomb.trans ?_
      have h1 : Base * Real.exp (-2 * (CV * v ^ 2)) ≤ Base * (a / Real.sqrt (aP * aM)) :=
        mul_le_mul_of_nonneg_left hvar_lo hBase_pos.le
      have h2 := mul_le_mul h1 hrate_lo (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    · have hmul_hi : stage2JointDensity M n s t ≤
          (MP * MM / 2) * Real.exp (2 * (Cclt / (n : ℝ))) := by
        rw [stage2JointDensity_def]
        have hprod := mul_le_mul hP_hi hM_hi
          (smoothMixtureSumDensity_nonneg M.hpS_pos.le M.hpB_pos.le M.μS M.vSNN M.νB n _)
          (by positivity)
        have hdiv := div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 2)
        refine hdiv.trans ?_
        rw [show 2 * (Cclt / (n : ℝ)) = Cclt / (n : ℝ) + Cclt / (n : ℝ) by ring, Real.exp_add]
        linarith
      refine hmul_hi.trans ?_
      rw [hprod_eq]
      have hrate_hi : Real.exp (-((n : ℝ) * (IP + IM - 2 * I0 - v ^ 2 / a))) ≤
          Real.exp (CI / 16 * (t ^ 4 / (n : ℝ) ^ 3)) :=
        Real.exp_le_exp.mpr (by linarith [(abs_le.mp hrate_abs).1])
      have h1 : Base * (a / Real.sqrt (aP * aM)) ≤ Base * Real.exp (CV * v ^ 2) :=
        mul_le_mul_of_nonneg_left hvar_hi hBase_pos.le
      have h2 := mul_le_mul h1 hrate_hi (Real.exp_pos _).le (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (2 * (Cclt / (n : ℝ)))).le
      refine h3.trans ?_
      rw [mul_assoc Base, mul_assoc Base, ← Real.exp_add, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hBase_pos.le
      have hCclt_nn : 0 ≤ Cclt / (n : ℝ) := by positivity
      have hCV_nn : 0 ≤ CV * v ^ 2 := by positivity
      linarith
  · -- Global Chernoff outer tail bound on `c₂ * n ≤ t`
    intro t ht
    have hhP_le : |h₀ + η| ≤ h₂ := by
      have hη_le : η ≤ h₂ / 8 := (min_le_left _ _).trans (min_le_left _ _)
      calc |h₀ + η| ≤ |h₀| + |η| := abs_add_le h₀ η
        _ = |h₀| + η := by rw [abs_of_pos hη_pos]
        _ ≤ h₂ / 2 + h₂ / 8 := add_le_add hh₀_half hη_le
        _ ≤ h₂ := by linarith
    have hhM_le : |h₀ - η| ≤ h₂ := by
      have hη_le : η ≤ h₂ / 8 := (min_le_left _ _).trans (min_le_left _ _)
      calc |h₀ - η| ≤ |h₀| + |η| := abs_sub h₀ η
        _ = |h₀| + η := by rw [abs_of_pos hη_pos]
        _ ≤ h₂ / 2 + h₂ / 8 := add_le_add hh₀_half hη_le
        _ ≤ h₂ := by linarith
    have hcP := hchern n hn2 (h₀ + η) hhP_le ((s + t) / 2)
    have hcM := hchern n hn2 (h₀ - η) hhM_le ((s - t) / 2)
    have hprod := mul_le_mul hcP hcM
      (smoothMixtureSumDensity_nonneg M.hpS_pos.le M.hpB_pos.le M.μS M.vSNN M.νB n _)
      (by positivity)
    have hdiv := div_le_div_of_nonneg_right hprod (by norm_num : (0 : ℝ) ≤ 2)
    have hcgf_sym := cgf_sym_quad_upper P hh₂_le1 hη_pos.le hhP_le hhM_le
    rw [stage2JointDensity_def]
    refine hdiv.trans ?_
    have hpref : (Cup / Real.sqrt (n : ℝ)) * (Cup / Real.sqrt (n : ℝ)) / 2 =
        Cup ^ 2 / (2 * (n : ℝ)) := by
      have hsn_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hsn_ne, hn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
    have hexp_le : -((h₀ + η) * ((s + t) / 2) - (n : ℝ) * cgf id M.ν' (h₀ + η)) +
        -((h₀ - η) * ((s - t) / 2) - (n : ℝ) * cgf id M.ν' (h₀ - η)) ≤
        -2 * (n : ℝ) * (h₀ * (s / (2 * (n : ℝ))) - cgf id M.ν' h₀) + -(η / 2) * t := by
      have hs_eq : 2 * (n : ℝ) * (h₀ * (s / (2 * (n : ℝ)))) = h₀ * s := by
        field_simp [hn_pos.ne']
      have hlin : -((h₀ + η) * ((s + t) / 2)) - ((h₀ - η) * ((s - t) / 2)) =
          -h₀ * s - η * t := by ring
      have hc2_t : 4 * η * (n : ℝ) ≤ t := ht
      have hηt : 2 * (n : ℝ) * η ^ 2 - η * t ≤ -(η / 2) * t := by
        nlinarith only [hc2_t, hη_pos]
      have hcgf_n : (n : ℝ) * (cgf id M.ν' (h₀ + η) + cgf id M.ν' (h₀ - η)) ≤
          (n : ℝ) * (2 * cgf id M.ν' h₀ + 2 * η ^ 2) :=
        mul_le_mul_of_nonneg_left hcgf_sym hn_pos.le
      nlinarith only [hs_eq, hlin, hηt, hcgf_n]
    calc (Cup / Real.sqrt (n : ℝ)) *
            Real.exp (-((h₀ + η) * ((s + t) / 2) - (n : ℝ) * cgf id M.ν' (h₀ + η))) *
            ((Cup / Real.sqrt (n : ℝ)) *
              Real.exp (-((h₀ - η) * ((s - t) / 2) - (n : ℝ) * cgf id M.ν' (h₀ - η)))) / 2
        = (Cup ^ 2 / (2 * (n : ℝ))) *
            Real.exp (-((h₀ + η) * ((s + t) / 2) - (n : ℝ) * cgf id M.ν' (h₀ + η)) +
              -((h₀ - η) * ((s - t) / 2) - (n : ℝ) * cgf id M.ν' (h₀ - η))) := by
            rw [← hpref, Real.exp_add]; ring
      _ ≤ (Cup ^ 2 / (2 * (n : ℝ))) *
            Real.exp (-2 * (n : ℝ) * (h₀ * (s / (2 * (n : ℝ))) - cgf id M.ν' h₀) +
              -(η / 2) * t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = (Cup ^ 2 / (2 * (n : ℝ))) *
            Real.exp (-2 * (n : ℝ) * (h₀ * (s / (2 * (n : ℝ))) - cgf id M.ν' h₀)) *
            Real.exp (-(η / 2) * t) := by
          rw [Real.exp_add, ← mul_assoc]

end JointDensityBounds

/-! ### Conditional density normalization and two-sided sandwich -/

section CondDensitySandwich

private lemma integral_even_split_Icc {f : ℝ → ℝ} (hf : Integrable f volume)
    (heven : ∀ t, f (-t) = f t) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t : ℝ, f t = (∫ t in Icc (-R) R, f t) + 2 * ∫ t in Ioi R, f t := by
  have hcompl : (Icc (-R) R)ᶜ = Iio (-R) ∪ Ioi R := by
    ext x; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hdisj : Disjoint (Iio (-R)) (Ioi R) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]
  have hneg : ∫ t in Iio (-R), f t = ∫ t in Ioi R, f t := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (fun t : ℝ ↦ (Iio (-R)).indicator f t)]
    congr 1; ext t
    by_cases ht : R < t
    · have ht1 : t ∈ Ioi R := ht
      have ht2 : -t ∈ Iio (-R) := neg_lt_neg ht
      rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2, heven]
    · have ht1 : t ∉ Ioi R := ht
      have ht2 : -t ∉ Iio (-R) := fun h ↦ ht (neg_lt_neg_iff.mp h)
      rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem ht2]
  have htot := integral_add_compl (s := Icc (-R) R) measurableSet_Icc hf
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn,
    hneg] at htot
  linarith

/-- Pointwise error bound from a two-sided exponential sandwich `A exp(-e) ≤ y ≤ A exp(e)`. -/
lemma abs_sub_le_of_exp_sandwich {A y e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e)
    (hlo : A * Real.exp (-e) ≤ y) (hhi : y ≤ A * Real.exp e) :
    |y - A| ≤ A * (e * Real.exp e) := by
  have hsum : 2 ≤ Real.exp e + Real.exp (-e) := by
    linarith [Real.add_one_le_exp e, Real.add_one_le_exp (-e)]
  have hexp_sub : Real.exp e - 1 ≤ e * Real.exp e := by
    have h1 := abs_exp_sub_one_le e
    rw [abs_of_nonneg he, abs_of_nonneg (by linarith [Real.one_le_exp he])] at h1
    exact h1
  have habs : |y - A| ≤ A * (Real.exp e - 1) := abs_le.mpr ⟨by nlinarith, by linarith⟩
  exact habs.trans (mul_le_mul_of_nonneg_left hexp_sub hA)

/-- Simple Gaussian tail upper bound `gaussianQ x ≤ 2 * exp (-x^2 / 2)` for `x ≥ 0`. -/
lemma gaussianQ_le_two_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    gaussianQ x ≤ 2 * Real.exp (-(x ^ 2 / 2)) := by
  have hpi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := by linarith
  have hm : millsRatio x ≤ 3 :=
    (millsRatio_le_three_div_add_one hx).trans (div_le_of_le_mul₀ (by linarith) (by norm_num)
      (by linarith))
  have hQ : gaussianQ x = Real.exp (-(x ^ 2 / 2)) * (millsRatio x / Real.sqrt (2 * Real.pi)) := by
    have h1 := exp_mul_gaussianQ_eq_millsRatio_div x
    have h2 : Real.exp (-(x ^ 2 / 2)) * (Real.exp (x ^ 2 / 2) * gaussianQ x) = gaussianQ x := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [← h1, h2]
  have hdiv : millsRatio x / Real.sqrt (2 * Real.pi) ≤ 2 := by
    rw [div_le_iff₀ hpi_pos]; linarith
  rw [hQ, mul_comm]
  exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le

/-- Elementary exponential decay bound `exp (-x) ≤ 1 / x` for `x > 0`. -/
lemma exp_neg_le_inv_of_pos {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 1 / x := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hx h1

/-- Inner `L¹` comparison between `stage2JointDensity M n s` and `As * φ` on
`[-c₂ n, c₂ n]`. -/
private lemma stage2JointDensity_inner_diff_le
    (M : GaussianMixtureTruncation ν t₀) {n : ℕ} {s c₂ CE vs As : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hCE : 0 < CE) (hCE_n : CE / (n : ℝ) ≤ 1)
    (hCE_c2 : CE * c₂ ^ 2 ≤ 1 / 256) (hvs_pos : 0 < vs) (hvs_le : vs ≤ 4 * (n : ℝ))
    (hAs_pos : 0 < As)
    (hsand : ∀ t : ℝ, |t| ≤ c₂ * (n : ℝ) →
      As * ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
          Real.exp (-CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3)) ≤
        stage2JointDensity M n s t ∧
      stage2JointDensity M n s t ≤
        As * ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
          Real.exp (CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3))) :
    |(∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), stage2JointDensity M n s t) -
      As * ∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)),
        (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))| ≤
      As * (3078 * CE / (n : ℝ)) := by
  set φ : ℝ → ℝ := fun t ↦
    (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))
  have hφ_int : Integrable φ volume := integrable_gaussian_scaled hvs_pos
  have hf_int : Integrable (stage2JointDensity M n s) volume :=
    integrable_stage2JointDensity M n s
  rw [← integral_const_mul,
    ← integral_sub hf_int.integrableOn (hφ_int.const_mul As).integrableOn]
  have hpt : ∀ t ∈ Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)),
      ‖stage2JointDensity M n s t - As * φ t‖ ≤
        As * (3 * CE / (n : ℝ)) *
          ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) +
        As * (3 * CE / (n : ℝ) ^ 3) *
          (t ^ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
            Real.exp (-(3 * t ^ 2 / (8 * vs))))) := fun t ht ↦ by
    have ht_abs : |t| ≤ c₂ * (n : ℝ) := abs_le.mpr ht
    have hst := hsand t ht_abs
    set e : ℝ := CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3)
    have he_nn : 0 ≤ e := by dsimp only [e]; positivity
    have hlo : (As * φ t) * Real.exp (-e) ≤ stage2JointDensity M n s t := by
      simpa only [φ, e, neg_mul] using hst.1
    have hhi : stage2JointDensity M n s t ≤ (As * φ t) * Real.exp e := hst.2
    have hsub := abs_sub_le_of_exp_sandwich (by dsimp only [φ]; positivity) he_nn hlo hhi
    have he_up : e ≤ 1 + t ^ 2 / (8 * vs) := by
      have ht2 : t ^ 2 ≤ c₂ ^ 2 * (n : ℝ) ^ 2 := by
        rw [← sq_abs t, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
      have hqt : CE * (t ^ 4 / (n : ℝ) ^ 3) ≤ t ^ 2 / (8 * vs) := by
        have h1 : CE * (t ^ 4 / (n : ℝ) ^ 3) =
            (CE * (t ^ 2 / (n : ℝ) ^ 2)) * (t ^ 2 / (n : ℝ)) := by
          field_simp [hn_pos.ne']
        have h2 : CE * (t ^ 2 / (n : ℝ) ^ 2) ≤ 1 / 256 := by
          have ht2' : t ^ 2 / (n : ℝ) ^ 2 ≤ c₂ ^ 2 :=
            (div_le_iff₀ (by positivity)).mpr ht2
          exact (mul_le_mul_of_nonneg_left ht2' hCE.le).trans hCE_c2
        have h3 : (1 / 256 : ℝ) * (t ^ 2 / (n : ℝ)) ≤ t ^ 2 / (8 * vs) := by
          have hlhs : (1 / 256 : ℝ) * (t ^ 2 / (n : ℝ)) = t ^ 2 / (256 * (n : ℝ)) := by ring
          rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : t ^ 2 * (8 * vs) ≤ t ^ 2 * (32 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t)
          have htn_nn : 0 ≤ t ^ 2 * (n : ℝ) := by positivity
          linarith
        rw [h1]
        exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans h3
      have hce1 : CE * (1 / (n : ℝ)) ≤ 1 := by rwa [mul_one_div]
      dsimp only [e]; linarith
    have hexp_φ : φ t * Real.exp e ≤
        3 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hprod : Real.exp (-(t ^ 2 / (2 * vs))) * Real.exp (1 + t ^ 2 / (8 * vs)) =
          Real.exp 1 * Real.exp (-(3 * t ^ 2 / (8 * vs))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hvs_pos.ne']; ring
      dsimp only [φ]
      calc (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs))) * Real.exp e
          ≤ (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs))) *
              Real.exp (1 + t ^ 2 / (8 * vs)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he_up) (by positivity)
        _ = (Real.sqrt (2 * Real.pi * vs))⁻¹ *
              (Real.exp (-(t ^ 2 / (2 * vs))) * Real.exp (1 + t ^ 2 / (8 * vs))) := by ring
        _ = Real.exp 1 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
              Real.exp (-(3 * t ^ 2 / (8 * vs)))) := by rw [hprod]; ring
        _ ≤ 3 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
              Real.exp (-(3 * t ^ 2 / (8 * vs)))) :=
            mul_le_mul_of_nonneg_right he1 (by positivity)
    rw [Real.norm_eq_abs]
    calc |stage2JointDensity M n s t - As * φ t|
        ≤ As * φ t * (e * Real.exp e) := hsub
      _ = As * e * (φ t * Real.exp e) := by ring
      _ ≤ As * e * (3 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
            Real.exp (-(3 * t ^ 2 / (8 * vs))))) :=
          mul_le_mul_of_nonneg_left hexp_φ (by positivity)
      _ = As * (3 * CE / (n : ℝ)) *
            ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) +
          As * (3 * CE / (n : ℝ) ^ 3) *
            (t ^ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
              Real.exp (-(3 * t ^ 2 / (8 * vs))))) := by dsimp only [e]; ring
  have hg1_int : Integrable (fun t : ℝ ↦
      (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) volume := by
    have h4v : 0 < 4 * vs := by positivity
    refine ((integrable_gaussian_scaled h4v).const_mul 2).mono' (by fun_prop)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hsqrt : Real.sqrt (2 * Real.pi * (4 * vs)) = 2 * Real.sqrt (2 * Real.pi * vs) := by
      rw [show 2 * Real.pi * (4 * vs) = 2 ^ 2 * (2 * Real.pi * vs) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hexp : -(3 * t ^ 2 / (8 * vs)) ≤ -(t ^ 2 / (2 * (4 * vs))) := by
      have hnn : 0 ≤ t ^ 2 / (4 * vs) := by positivity
      have h2 : 3 * t ^ 2 / (8 * vs) - t ^ 2 / (2 * (4 * vs)) = t ^ 2 / (4 * vs) := by
        field_simp [hvs_pos.ne']; ring
      linarith
    have hinv : (Real.sqrt (2 * Real.pi * vs))⁻¹ =
        2 * (Real.sqrt (2 * Real.pi * (4 * vs)))⁻¹ := by rw [hsqrt, mul_inv]; ring
    rw [hinv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      (by positivity)) (by norm_num)
  have hdom_all : Integrable (fun t : ℝ ↦
      As * (3 * CE / (n : ℝ)) *
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) +
      As * (3 * CE / (n : ℝ) ^ 3) *
        (t ^ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
          Real.exp (-(3 * t ^ 2 / (8 * vs)))))) volume :=
    (hg1_int.const_mul _).add ((integrable_pow4_exp_neg_sq hvs_pos).const_mul _)
  have hnorm := norm_integral_le_integral_norm
    (f := fun t ↦ stage2JointDensity M n s t - As * φ t)
    (μ := volume.restrict (Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ))))
  rw [Real.norm_eq_abs] at hnorm
  have hmono := setIntegral_mono_on
    (hf_int.sub (hφ_int.const_mul As)).norm.integrableOn hdom_all.integrableOn
    measurableSet_Icc hpt
  have hsub_all := setIntegral_le_integral (s := Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)))
    hdom_all (ae_of_all _ fun t ↦ by positivity)
  have hval : ∫ t : ℝ, (As * (3 * CE / (n : ℝ)) *
        ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(3 * t ^ 2 / (8 * vs)))) +
      As * (3 * CE / (n : ℝ) ^ 3) *
        (t ^ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
          Real.exp (-(3 * t ^ 2 / (8 * vs)))))) ≤ As * (3078 * CE / (n : ℝ)) := by
    rw [integral_add (hg1_int.const_mul _) ((integrable_pow4_exp_neg_sq hvs_pos).const_mul _),
      integral_const_mul (As * (3 * CE / (n : ℝ))),
      integral_const_mul (As * (3 * CE / (n : ℝ) ^ 3))]
    have h1 := integral_gaussian_three_eighths_le hvs_pos
    have h2 := integral_pow4_mul_gaussian_three_eighths_le hvs_pos
    have hvs2 : 64 * vs ^ 2 / (n : ℝ) ^ 3 ≤ 1024 / (n : ℝ) := by
      have hsq : vs ^ 2 ≤ 16 * (n : ℝ) ^ 2 := by nlinarith [hvs_le, hvs_pos]
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    calc As * (3 * CE / (n : ℝ)) *
            (∫ t : ℝ, (Real.sqrt (2 * Real.pi * vs))⁻¹ *
              Real.exp (-(3 * t ^ 2 / (8 * vs)))) +
          As * (3 * CE / (n : ℝ) ^ 3) *
            (∫ t : ℝ, t ^ 4 * ((Real.sqrt (2 * Real.pi * vs))⁻¹ *
              Real.exp (-(3 * t ^ 2 / (8 * vs)))))
        ≤ As * (3 * CE / (n : ℝ)) * 2 + As * (3 * CE / (n : ℝ) ^ 3) * (64 * vs ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = As * (6 * CE / (n : ℝ)) + As * (3 * CE) * (64 * vs ^ 2 / (n : ℝ) ^ 3) := by ring
      _ ≤ As * (6 * CE / (n : ℝ)) + As * (3 * CE) * (1024 / (n : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hvs2 (by positivity))
      _ = As * (3078 * CE / (n : ℝ)) := by ring
  exact hnorm.trans (hmono.trans (hsub_all.trans hval))

/-- Two-sided pointwise Gaussian sandwich and outer Chernoff tail decay for the normalized
conditional density `stage2CondDensity M n s t`. -/
theorem stage2CondDensity_sandwich
    (M : GaussianMixtureTruncation ν t₀) (hpS : 1 / 2 < M.pS) (ht₀ : 0 < t₀)
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (P : KmtTiltParams M.ν') :
    ∃ (c₀ c₂ η CE CF Cout M₃ : ℝ) (n₁ : ℕ),
      0 < c₀ ∧ 0 < c₂ ∧ 0 < η ∧ 0 < CE ∧ 0 < CF ∧ 0 < Cout ∧
      1 ≤ M₃ ∧ 2 ≤ n₁ ∧
      c₂ = 4 * η ∧ c₂ ≤ 1 ∧ CE * c₂ ^ 2 ≤ 1 / 256 ∧
      ∀ n : ℕ, n₁ ≤ n → ∀ s : ℝ, |s| ≤ c₀ * (n : ℝ) →
        ∃ a : ℝ, 1 / 2 ≤ a ∧ a ≤ 2 ∧ |a - 1| ≤ M₃ * |s| / (n : ℝ) ∧
          let vs : ℝ := 2 * (n : ℝ) * a
          (∀ t : ℝ, |t| ≤ c₂ * (n : ℝ) →
            ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
                Real.exp (-(CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3)) ≤
              stage2CondDensity M n s t ∧
            stage2CondDensity M n s t ≤
              ((Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))) *
                Real.exp (CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3)) ∧
          ∫ t in Ioi (c₂ * (n : ℝ)), stage2CondDensity M n s t ≤
            Cout * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
  obtain ⟨c₀, c₂, η, CE, Cup, M₃, n₀, hc₀, hc₂, hη, hCE, hCup, hM₃, hn₀,
    hc2_eq, hc2_le1, hCE_c2, hmain⟩ :=
    stage2JointDensity_pointwise_and_chernoff M hpS ht₀ hmean hvar P
  let Cnorm : ℝ := 3078 * CE + 6 * Cup ^ 2 / η ^ 3 + 2 / η ^ 2
  have hCnorm_pos : 0 < Cnorm := by dsimp only [Cnorm]; positivity
  let CF : ℝ := CE + 2 * Cnorm
  let Cout : ℝ := 12 * Cup ^ 2 / η
  have hCF_pos : 0 < CF := by dsimp only [CF]; positivity
  have hCout_pos : 0 < Cout := by dsimp only [Cout]; positivity
  let n₁ : ℕ := max n₀ (max ⌈CE⌉₊ ⌈2 * Cnorm⌉₊)
  have hn₁_ge2 : 2 ≤ n₁ := hn₀.trans (le_max_left _ _)
  refine ⟨c₀, c₂, η, CE, CF, Cout, M₃, n₁, hc₀, hc₂, hη, hCE,
    hCF_pos, hCout_pos, hM₃, hn₁_ge2, hc2_eq, hc2_le1, hCE_c2, ?_⟩
  intro n hn s hs
  have hn_n₀ : n₀ ≤ n := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ n := hn₀.trans hn_n₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCE_n : CE / (n : ℝ) ≤ 1 := by
    have h1 : CE ≤ (n : ℝ) := (Nat.le_ceil CE).trans
      (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
    exact (div_le_one hn_pos).mpr h1
  have hCnorm_n : Cnorm / (n : ℝ) ≤ 1 / 2 := by
    have h1 : 2 * Cnorm ≤ (n : ℝ) := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    rw [div_le_iff₀ hn_pos]; linarith
  obtain ⟨h₀, hh₀_le, _hμ₀, _hh₀_s, ha_sub, hsand, hcher⟩ := hmain n hn_n₀ s hs
  set a : ℝ := iteratedDeriv 2 (cgf id M.ν') h₀
  have ha_ge : 1 / 2 ≤ a := P.var_ge_half h₀ hh₀_le
  have ha_le : a ≤ 2 := P.var_le_two h₀ hh₀_le
  have ha_pos : 0 < a := by linarith
  set vs : ℝ := 2 * (n : ℝ) * a
  have hvs_ge : (n : ℝ) ≤ vs := by dsimp only [vs]; nlinarith
  have hvs_le : vs ≤ 4 * (n : ℝ) := by dsimp only [vs]; nlinarith
  have hvs_pos : 0 < vs := by positivity
  set As : ℝ := (Real.sqrt (2 * Real.pi * vs))⁻¹ *
    Real.exp (-2 * (n : ℝ) * (h₀ * (s / (2 * (n : ℝ))) - cgf id M.ν' h₀))
  have hAs_pos : 0 < As := by dsimp only [As]; positivity
  set φ : ℝ → ℝ := fun t ↦
    (Real.sqrt (2 * Real.pi * vs))⁻¹ * Real.exp (-(t ^ 2 / (2 * vs)))
  have hφ_int : Integrable φ volume := integrable_gaussian_scaled hvs_pos
  have hφ_even : ∀ t, φ (-t) = φ t := fun t ↦ by dsimp only [φ]; rw [neg_sq]
  have hf_int : Integrable (stage2JointDensity M n s) volume :=
    integrable_stage2JointDensity M n s
  have hR_nn : 0 ≤ c₂ * (n : ℝ) := by positivity
  -- Outer tail bound for `stage2JointDensity M n s` on `Ioi (c₂ * n)`
  have hout_f : ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t ≤
      (6 * Cup ^ 2 / η) * As * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
    have hsqrt_le : Real.sqrt (2 * Real.pi * vs) ≤ 6 * (n : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have h1 : 2 * Real.pi * vs ≤ 32 * (n : ℝ) := by
        have hpi := Real.pi_lt_four
        nlinarith [hvs_le]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    have hpref : (Cup ^ 2 / (2 * (n : ℝ))) *
        Real.exp (-2 * (n : ℝ) * (h₀ * (s / (2 * (n : ℝ))) - cgf id M.ν' h₀)) ≤
        3 * Cup ^ 2 * As := by
      have hexp_eq :
          Real.exp (-2 * (n : ℝ) * (h₀ * (s / (2 * (n : ℝ))) - cgf id M.ν' h₀)) =
          Real.sqrt (2 * Real.pi * vs) * As := by
        dsimp only [As]
        have hne : Real.sqrt (2 * Real.pi * vs) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hne]
      rw [hexp_eq]
      have h1 : Cup ^ 2 / (2 * (n : ℝ)) * Real.sqrt (2 * Real.pi * vs) ≤ 3 * Cup ^ 2 := by
        calc Cup ^ 2 / (2 * (n : ℝ)) * Real.sqrt (2 * Real.pi * vs)
            ≤ Cup ^ 2 / (2 * (n : ℝ)) * (6 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          _ = 3 * Cup ^ 2 := by field_simp [hn_pos.ne']; ring
      calc Cup ^ 2 / (2 * (n : ℝ)) * (Real.sqrt (2 * Real.pi * vs) * As)
          = (Cup ^ 2 / (2 * (n : ℝ)) * Real.sqrt (2 * Real.pi * vs)) * As := by ring
        _ ≤ 3 * Cup ^ 2 * As := mul_le_mul_of_nonneg_right h1 hAs_pos.le
    have hdom_int : IntegrableOn
        (fun t : ℝ ↦ (3 * Cup ^ 2 * As) * Real.exp (-(η / 2) * t)) (Ioi (c₂ * (n : ℝ))) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(η / 2) < 0) _).const_mul _
    have hmono := setIntegral_mono_on hf_int.integrableOn hdom_int measurableSet_Ioi
      fun t ht ↦ (hcher t (le_of_lt ht)).trans
        (mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le)
    have hint_exp : ∫ t in Ioi (c₂ * (n : ℝ)), Real.exp (-(η / 2) * t) =
        (2 / η) * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
      have h1 := integral_mul_exp_neg_Ici (a := c₂ * (n : ℝ)) (by positivity : 0 < η / 2)
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_const_mul] at h1
      have harg : -(η / 2) * (c₂ * (n : ℝ)) = -2 * η ^ 2 * (n : ℝ) := by
        rw [hc2_eq]; ring
      rw [harg] at h1
      have hη_ne : η ≠ 0 := hη.ne'
      calc ∫ t in Ioi (c₂ * (n : ℝ)), Real.exp (-(η / 2) * t)
          = (2 / η) * ((η / 2) * ∫ t in Ioi (c₂ * (n : ℝ)), Real.exp (-(η / 2) * t)) := by
            field_simp [hη_ne]
        _ = (2 / η) * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by rw [h1]
    rw [integral_const_mul, hint_exp] at hmono
    exact hmono.trans (by ring_nf; exact le_rfl)
  -- Outer tail bound for `φ` on `Ioi (c₂ * n)`
  have hout_φ :
      ∫ t in Ioi (c₂ * (n : ℝ)), φ t ≤ 2 * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
    rw [integral_gaussian_scaled_Ioi hvs_pos]
    have hx_nn : 0 ≤ c₂ * (n : ℝ) / Real.sqrt vs := by positivity
    refine (gaussianQ_le_two_mul_exp hx_nn).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hsq : (c₂ * (n : ℝ) / Real.sqrt vs) ^ 2 / 2 =
        c₂ ^ 2 * (n : ℝ) ^ 2 / (2 * vs) := by
      rw [div_pow, Real.sq_sqrt hvs_pos.le]; ring
    rw [hsq]
    have hge : 2 * η ^ 2 * (n : ℝ) ≤ c₂ ^ 2 * (n : ℝ) ^ 2 / (2 * vs) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * vs), hc2_eq]
      have h1 : 2 * η ^ 2 * (n : ℝ) * (2 * vs) ≤
          2 * η ^ 2 * (n : ℝ) * (2 * (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [show 2 * η ^ 2 * (n : ℝ) * (2 * (4 * (n : ℝ))) =
        (4 * η) ^ 2 * (n : ℝ) ^ 2 by ring]
    linarith
  -- Inner integral difference on `Icc (-c₂ * n) (c₂ * n)`
  have hin_diff :
      |(∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), stage2JointDensity M n s t) -
        As * ∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), φ t| ≤
      As * (3078 * CE / (n : ℝ)) :=
    stage2JointDensity_inner_diff_le M hn_pos hCE hCE_n hCE_c2 hvs_pos hvs_le hAs_pos hsand
  -- Assemble `|stage2ConvDensity M n s / As - 1| ≤ Cnorm / n`
  have hconv_err : |stage2ConvDensity M n s / As - 1| ≤ Cnorm / (n : ℝ) := by
    have hconv_split : stage2ConvDensity M n s =
        (∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), stage2JointDensity M n s t) +
        2 * ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t := by
      rw [stage2ConvDensity_def]
      exact integral_even_split_Icc hf_int (stage2JointDensity_neg M n s) hR_nn
    have hAs_split : As =
        As * (∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), φ t) +
        2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t := by
      have h1 := integral_even_split_Icc hφ_int hφ_even hR_nn
      rw [integral_gaussian_scaled_eq_one hvs_pos] at h1
      calc As = As * 1 := by ring
        _ = As * ((∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), φ t) +
              2 * ∫ t in Ioi (c₂ * (n : ℝ)), φ t) := by rw [← h1]
        _ = As * (∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), φ t) +
              2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t := by ring
    have hexp_inv : Real.exp (-2 * η ^ 2 * (n : ℝ)) ≤ 1 / (2 * η ^ 2 * (n : ℝ)) := by
      have h1 := exp_neg_le_inv_of_pos (by positivity : 0 < 2 * η ^ 2 * (n : ℝ))
      simpa only [neg_mul] using h1
    have hout_f_nn : 0 ≤ ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t :=
      setIntegral_nonneg measurableSet_Ioi fun t _ ↦ stage2JointDensity_nonneg M n s t
    have hout_φ_nn : 0 ≤ ∫ t in Ioi (c₂ * (n : ℝ)), φ t :=
      setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by dsimp only [φ]; positivity
    have hdiff_As : |stage2ConvDensity M n s - As| ≤ As * (Cnorm / (n : ℝ)) := by
      have hsub_eq : stage2ConvDensity M n s - As =
          ((∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), stage2JointDensity M n s t) -
            As * ∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), φ t) +
          ((2 * ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t) -
            (2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t)) := by
        conv_lhs => rw [hconv_split, hAs_split]
        ring
      rw [hsub_eq]
      have ht2 : 2 * ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t ≤
          As * ((6 * Cup ^ 2 / η ^ 3) / (n : ℝ)) := by
        calc 2 * ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t
            ≤ 2 * ((6 * Cup ^ 2 / η) * As * Real.exp (-2 * η ^ 2 * (n : ℝ))) := by linarith
          _ ≤ 2 * ((6 * Cup ^ 2 / η) * As * (1 / (2 * η ^ 2 * (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_inv (by positivity))
                (by norm_num)
          _ = As * ((6 * Cup ^ 2 / η ^ 3) / (n : ℝ)) := by
              field_simp [hη.ne', hn_pos.ne']
      have ht3 : 2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t ≤
          As * ((2 / η ^ 2) / (n : ℝ)) := by
        calc 2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t
            ≤ 2 * As * (2 * Real.exp (-2 * η ^ 2 * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hout_φ (by positivity)
          _ ≤ 2 * As * (2 * (1 / (2 * η ^ 2 * (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_inv (by norm_num))
                (by positivity)
          _ = As * ((2 / η ^ 2) / (n : ℝ)) := by
              field_simp [hη.ne', hn_pos.ne']
      have htail_abs : |(2 * ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t) -
          (2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t)| ≤
          As * ((6 * Cup ^ 2 / η ^ 3) / (n : ℝ)) + As * ((2 / η ^ 2) / (n : ℝ)) := by
        have htri : |(2 * ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t) -
            (2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t)| ≤
            |2 * ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t| +
            |2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
            (2 * ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t)
            (-(2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t))
        rw [abs_of_nonneg (mul_nonneg (by norm_num) hout_f_nn),
          abs_of_nonneg (mul_nonneg (by positivity) hout_φ_nn)] at htri
        exact htri.trans (add_le_add ht2 ht3)
      calc |((∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), stage2JointDensity M n s t) -
              As * ∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), φ t) +
            ((2 * ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t) -
              (2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t))|
          ≤ |(∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), stage2JointDensity M n s t) -
              As * ∫ t in Icc (-(c₂ * (n : ℝ))) (c₂ * (n : ℝ)), φ t| +
            |(2 * ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t) -
              (2 * As * ∫ t in Ioi (c₂ * (n : ℝ)), φ t)| := abs_add_le _ _
        _ ≤ As * (3078 * CE / (n : ℝ)) +
            (As * ((6 * Cup ^ 2 / η ^ 3) / (n : ℝ)) + As * ((2 / η ^ 2) / (n : ℝ))) :=
            add_le_add hin_diff htail_abs
        _ = As * (Cnorm / (n : ℝ)) := by dsimp only [Cnorm]; ring
    have hdiv_eq : stage2ConvDensity M n s / As - 1 = (stage2ConvDensity M n s - As) / As := by
      field_simp [hAs_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hAs_pos, div_le_iff₀ hAs_pos, mul_comm]
    exact hdiff_As
  have hconv_pos : 0 < stage2ConvDensity M n s := stage2ConvDensity_pos M (by omega) s
  have hconv_lo_half : (1 / 2) * As ≤ stage2ConvDensity M n s := by
    have h1 : 1 / 2 ≤ stage2ConvDensity M n s / As := by linarith [(abs_le.mp hconv_err).1]
    rwa [le_div_iff₀ hAs_pos] at h1
  have hconv_lo : As * Real.exp (-2 * (Cnorm / (n : ℝ))) ≤ stage2ConvDensity M n s := by
    have h1 : 1 - Cnorm / (n : ℝ) ≤ stage2ConvDensity M n s / As := by
      linarith [(abs_le.mp hconv_err).1]
    have h2 := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ Cnorm / (n : ℝ)) hCnorm_n
    have h3 := h2.trans h1
    rwa [le_div_iff₀ hAs_pos, mul_comm] at h3
  have hconv_hi : stage2ConvDensity M n s ≤ As * Real.exp (Cnorm / (n : ℝ)) := by
    have h1 : stage2ConvDensity M n s / As ≤ 1 + Cnorm / (n : ℝ) := by
      linarith [(abs_le.mp hconv_err).2]
    have h2 : 1 + Cnorm / (n : ℝ) ≤ Real.exp (Cnorm / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (Cnorm / (n : ℝ))]
    have h3 := h1.trans h2
    rwa [div_le_iff₀ hAs_pos, mul_comm] at h3
  refine ⟨a, ha_ge, ha_le, ha_sub, ?_, ?_⟩
  · intro t ht
    have hst := hsand t ht
    rw [stage2CondDensity_def]
    constructor
    · rw [le_div_iff₀ hconv_pos]
      calc φ t * Real.exp (-(CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3)) *
              stage2ConvDensity M n s
          ≤ φ t * Real.exp (-(CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3)) *
              (As * Real.exp (Cnorm / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hconv_hi (by dsimp only [φ]; positivity)
        _ = As * φ t * Real.exp (-(CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3) +
              Cnorm / (n : ℝ)) := by rw [Real.exp_add]; ring
        _ ≤ As * φ t * Real.exp (-CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
              (by dsimp only [φ]; positivity)
            dsimp only [CF]
            have hnn : 0 ≤ Cnorm / (n : ℝ) := by positivity
            have hid : -((CE + 2 * Cnorm) / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3) +
                Cnorm / (n : ℝ) =
                -CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3) - Cnorm / (n : ℝ) := by ring
            linarith
        _ ≤ stage2JointDensity M n s t := hst.1
    · rw [div_le_iff₀ hconv_pos]
      calc stage2JointDensity M n s t
          ≤ As * φ t * Real.exp (CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3)) := hst.2
        _ ≤ As * φ t * Real.exp ((CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3) +
              (-2 * (Cnorm / (n : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
              (by dsimp only [φ]; positivity)
            dsimp only [CF]
            have hid : (CE + 2 * Cnorm) / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3 +
                -2 * (Cnorm / (n : ℝ)) = CE * (1 / (n : ℝ) + t ^ 4 / (n : ℝ) ^ 3) := by ring
            linarith
        _ = φ t * Real.exp (CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3) *
              (As * Real.exp (-2 * (Cnorm / (n : ℝ)))) := by rw [Real.exp_add]; ring
        _ ≤ φ t * Real.exp (CF / (n : ℝ) + CE * t ^ 4 / (n : ℝ) ^ 3) *
              stage2ConvDensity M n s :=
            mul_le_mul_of_nonneg_left hconv_lo (by dsimp only [φ]; positivity)
  · simp_rw [stage2CondDensity_def]
    rw [integral_div, div_le_iff₀ hconv_pos]
    calc ∫ t in Ioi (c₂ * (n : ℝ)), stage2JointDensity M n s t
        ≤ (6 * Cup ^ 2 / η) * As * Real.exp (-2 * η ^ 2 * (n : ℝ)) := hout_f
      _ = Cout * Real.exp (-2 * η ^ 2 * (n : ℝ)) * ((1 / 2) * As) := by dsimp only [Cout]; ring
      _ ≤ Cout * Real.exp (-2 * η ^ 2 * (n : ℝ)) * stage2ConvDensity M n s :=
          mul_le_mul_of_nonneg_left hconv_lo_half (by positivity)

end CondDensitySandwich

end ProbabilityTheory
