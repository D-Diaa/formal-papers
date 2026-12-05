module

public import PaperLib.Data.Finset.MultiIndex
public import PaperLib.Probability.RandomMatrixUniversality.BulkUniversality

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Bulk Sine-Kernel Fourier Analysis, `C_b^5` Mollification, and Gauss--Hermite Wigner Ensembles

Foundations (under standard Lean axioms) for bulk random matrix universality:

1. **Sine-kernel Fourier analysis, `H^{1/2}` Plancherel identity, and linear-statistic variance**:
   `sineKernel x 0` as the Fourier transform of `1_{[-1/2, 1/2]}`, exact tent-weight Fourier
   transform `∫ max 0 (1 - |ξ|) exp (2 π i x ξ) = K_sin(x, 0)^2`, unit `L^2` mass
   `∫ K_sin(x, y)^2 dy = 1`, the `H^{1/2}` pair-repulsion Plancherel identity, and exact finite-`N`
   `dysonBulkLinearStatistic` / `variance` expansion in terms of `empiricalCorrelationSum`.
2. **Bounded-Lipschitz `C_b^5` Euclidean mollification**: `IsUnitBoundedLipschitz` on
   `EuclideanSpace ℝ (Fin k)` (with positive/negative witnesses), multi-index coordinate partial
   derivatives `euclidPartialDeriv`, and quantitative fifth-order mollification
   `exists_mollifier_approx_of_isUnitBoundedLipschitz`.
3. **Discrete Gauss--Hermite four-moment real Wigner ensemble**: `gaussHermiteOffDiagMeasure`,
   `gaussHermiteDiagMeasure`, `gaussHermiteMatrixMeasure`, `gaussHermiteWignerMatrix`, asymptotic
   Wigner and subexponential tail verification, and exact moment matching with `GOE` through
   order `4` off-diagonal and order `2` on the diagonal.

## Main declarations

* `fourier_indicator_Icc_half`, `integral_tent_exp_eq_sineKernel_sq`,
  `fourier_tent_eq_sineKernel_sq`, `integrable_sineKernel_sq`, `integral_sineKernel_sq_eq_one`,
  `pairRepulsion_eq_diff_sq_sub`, `pairRepulsion_eq_plancherel`,
  `pairRepulsion_eq_plancherel_of_hasCompactSupport`, `dysonBulkLinearStatistic`,
  `dysonBulkLinearStatistic_eq_empiricalCorrelationSum_one`, `dysonBulkLinearStatistic_sq_eq`,
  `memLp_dysonBulkLinearStatistic`, `variance_dysonBulkLinearStatistic_eq`.
* `IsUnitBoundedLipschitz`, `isUnitBoundedLipschitz_iff`, `IsUnitBoundedLipschitz.abs_le_one`,
  `IsUnitBoundedLipschitz.abs_sub_le`, `IsUnitBoundedLipschitz.continuous`,
  `isUnitBoundedLipschitz_zero`, `isUnitBoundedLipschitz_half_sin_coord`,
  `not_isUnitBoundedLipschitz_const_two`, `not_isUnitBoundedLipschitz_sin_two_mul_coord`,
  `euclidPartialDeriv`, `euclidPartialDeriv_zero`,
  `exists_mollifier_approx_of_isUnitBoundedLipschitz`.
* `gaussHermiteOffDiagMeasure`, `gaussHermiteDiagMeasure`,
  `integral_pow_gaussHermiteOffDiagMeasure_eq_gaussianReal`,
  `integral_pow_gaussHermiteDiagMeasure_eq_gaussianReal`,
  `hasSubexpTail_gaussHermiteOffDiagMeasure`, `hasSubexpTail_gaussHermiteDiagMeasure`,
  `gaussHermiteMatrixMeasure`, `gaussHermiteWignerMatrix`,
  `integral_norm_sq_gaussHermiteWignerMatrix`,
  `isAsymptoticWignerMatrix_gaussHermiteWignerMatrix`,
  `isRealSymmetricEnsemble_gaussHermiteWignerMatrix`, `hasSubexpTail_gaussHermiteWignerMatrix`,
  `integral_scaled_offDiag_re_pow_gaussHermiteWignerMatrix_eq_goe`,
  `integral_scaled_offDiag_pow_gaussHermiteWignerMatrix_eq_goe`,
  `integral_scaled_diag_re_pow_gaussHermiteWignerMatrix_eq_goe`,
  `integral_scaled_diag_pow_gaussHermiteWignerMatrix_eq_goe`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Convolution ENNReal FourierTransform Matrix NNReal

namespace ProbabilityTheory

/-! ### Sine-kernel Fourier analysis, `H^{1/2}` Plancherel identity, and linear statistics -/

section SineKernelFourier

private lemma integral_norm_sq_fourier_eq {f : ℝ → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h1 : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ‖(𝓕 (hf2.toLp f) : Lp ℂ 2 volume)‖ ^ 2 :=
    (integral_congr_ae ((hf1.coeFn_fourier_toLp hf2).mono fun _ h ↦ by rw [h])).symm.trans
      (Lp.integral_norm_sq_eq_norm_sq _)
  have h2 : ∫ x : ℝ, ‖f x‖ ^ 2 = ‖hf2.toLp f‖ ^ 2 :=
    (integral_congr_ae (hf2.coeFn_toLp.mono fun _ h ↦ by rw [h])).symm.trans
      (Lp.integral_norm_sq_eq_norm_sq _)
  rw [h1, h2, Lp.norm_fourier_eq]

/-- The Fourier transform of the symmetric indicator `1_{[-1/2, 1/2]}` equals `sineKernel x 0`. -/
theorem fourier_indicator_Icc_half (x : ℝ) :
    𝓕 (Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (fun _ ↦ (1 : ℂ))) x =
      (sineKernel x 0 : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h1 : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * x) * Complex.I) •
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun _ ↦ (1 : ℂ)) v) =
      (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
        (fun v ↦ (Real.cos (2 * Real.pi * x * v) : ℂ) -
          (Real.sin (2 * Real.pi * x * v) : ℂ) * Complex.I) := by
    ext v; by_cases hv : v ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv, smul_eq_mul, mul_one,
        show ((-2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I =
          (-(2 * Real.pi * x * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
        ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, smul_zero]
  rw [h1, integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hodd : ∫ v in (-(1 / 2 : ℝ))..(1 / 2),
      (Real.sin (2 * Real.pi * x * v) : ℂ) * Complex.I = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun v : ℝ ↦ (Real.sin (2 * Real.pi * x * v) : ℂ) * Complex.I)
      (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    have hneg (v : ℝ) : (Real.sin (2 * Real.pi * x * -v) : ℂ) * Complex.I =
        -((Real.sin (2 * Real.pi * x * v) : ℂ) * Complex.I) := by
      rw [mul_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul]
    simp_rw [neg_neg, hneg, intervalIntegral.integral_neg] at hcomp
    linear_combination -hcomp / 2
  rw [hodd, sub_zero, intervalIntegral.integral_ofReal, sineKernel_eq_intervalIntegral x 0]
  congr 1; rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, sub_zero]

private lemma sineKernel_sq_zero_fourier_indicator :
    ∃ χ : ℝ → ℂ, χ = Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (fun _ ↦ (1 : ℂ)) ∧
      Integrable χ volume ∧ MemLp χ 2 volume ∧
      (fun u : ℝ ↦ sineKernel u 0 ^ 2) = fun u : ℝ ↦ ‖𝓕 χ u‖ ^ 2 := by
  have hfin : (volume : Measure ℝ) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  refine ⟨Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (fun _ ↦ (1 : ℂ)), rfl,
    (integrableOn_const (hs := hfin.ne)).integrable_indicator measurableSet_Icc,
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ) (Or.inr hfin.ne), ?_⟩
  ext u; rw [fourier_indicator_Icc_half, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sineKernel_eq_sub_zero (x y : ℝ) : sineKernel x y = sineKernel (x - y) 0 := by
  rw [← sineKernel_translate x y (-y), add_neg_cancel, ← sub_eq_add_neg]

/-- For every `x : ℝ`, `y ↦ sineKernel x y ^ 2` is Lebesgue integrable on `ℝ`. -/
theorem integrable_sineKernel_sq (x : ℝ) :
    Integrable (fun y : ℝ ↦ sineKernel x y ^ 2) volume := by
  rcases sineKernel_sq_zero_fourier_indicator with ⟨χ, _, hχ1, hχ2, hnorm_eq⟩
  have h0 : Integrable (fun u : ℝ ↦ sineKernel u 0 ^ 2) volume :=
    hnorm_eq ▸ (hχ1.memLp_fourier_two hχ2).integrable_norm_pow two_ne_zero
  have heq : (fun y : ℝ ↦ sineKernel x y ^ 2) = fun y ↦ sineKernel (y - x) 0 ^ 2 :=
    funext fun y ↦ by rw [sineKernel_symm x y, sineKernel_eq_sub_zero]
  exact heq ▸ h0.comp_sub_right x

/-- For every `x : ℝ`, `∫ y, sineKernel x y ^ 2 = 1`. -/
theorem integral_sineKernel_sq_eq_one (x : ℝ) : ∫ y : ℝ, sineKernel x y ^ 2 = 1 := by
  have h0 : ∫ u : ℝ, sineKernel u 0 ^ 2 = 1 := by
    rcases sineKernel_sq_zero_fourier_indicator with ⟨χ, rfl, hχ1, hχ2, hnorm_eq⟩
    rw [hnorm_eq, integral_norm_sq_fourier_eq hχ1 hχ2]
    have hsq : (fun t : ℝ ↦
        ‖Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (fun _ ↦ (1 : ℂ)) t‖ ^ 2) =
        Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) (fun _ ↦ (1 : ℝ)) := by
      ext t; by_cases ht : t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]; simp
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]; simp
    rw [hsq, integral_indicator measurableSet_Icc]
    simp [Measure.real, Real.volume_Icc]; norm_num
  have heq : (fun y : ℝ ↦ sineKernel x y ^ 2) = fun y ↦ sineKernel (y - x) 0 ^ 2 :=
    funext fun y ↦ by rw [sineKernel_symm x y, sineKernel_eq_sub_zero]
  rw [heq, integral_sub_right_eq_self (fun u : ℝ ↦ sineKernel u 0 ^ 2) x, h0]

private lemma integrable_tent_weight : Integrable (fun ξ : ℝ ↦ max (0 : ℝ) (1 - |ξ|)) volume := by
  have hind : (fun ξ : ℝ ↦ max (0 : ℝ) (1 - |ξ|)) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun ξ ↦ 1 - |ξ|) := by
    ext ξ; by_cases hξ : ξ ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hξ, max_eq_right (sub_nonneg.mpr (abs_le.mpr hξ))]
    · have habs : 1 < |ξ| := not_le.mp fun h ↦ hξ (abs_le.mp h)
      rw [Set.indicator_of_notMem hξ, max_eq_left (by linarith)]
  rw [hind]
  exact ((by fun_prop : Continuous fun ξ : ℝ ↦ 1 - |ξ|).integrableOn_Icc).integrable_indicator
    measurableSet_Icc

private lemma integral_one_sub_mul_cos_Icc_zero_one (u : ℝ) :
    ∫ ξ in (0 : ℝ)..1, (1 - ξ) * Real.cos (2 * Real.pi * u * ξ) = 2⁻¹ * sineKernel u 0 ^ 2 := by
  by_cases hu : u = 0
  · subst hu
    have hlin : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) ((1 - ξ) * Real.cos (2 * Real.pi * 0 * ξ)) ξ :=
      fun ξ _ ↦ ((hasDerivAt_id' ξ).sub (((hasDerivAt_id' ξ).pow 2).div_const 2)).congr_deriv
        (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlin
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp; norm_num
  · let F : ℝ → ℝ := fun ξ ↦
      (1 - ξ) * Real.sin (2 * Real.pi * u * ξ) / (2 * Real.pi * u) -
        Real.cos (2 * Real.pi * u * ξ) / (4 * Real.pi ^ 2 * u ^ 2)
    have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - ξ) * Real.cos (2 * Real.pi * u * ξ)) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * u * t) (2 * Real.pi * u) ξ := by
        simpa using (hasDerivAt_id' ξ).const_mul (2 * Real.pi * u)
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) ξ :=
        (hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id' ξ)
      have hd := ((hsub.mul hlin.sin).div_const (2 * Real.pi * u)).sub
        (hlin.cos.div_const (4 * Real.pi ^ 2 * u ^ 2))
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      exact hd.congr_deriv (by field_simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _), sineKernel_of_ne hu, sub_zero]
    simp only [F, sub_self, zero_mul, zero_div, zero_sub, mul_one, mul_zero, Real.sin_zero,
      Real.cos_zero]
    have hcos : Real.cos (2 * Real.pi * u) = 1 - 2 * Real.sin (Real.pi * u) ^ 2 := by
      have hc2 := Real.cos_two_mul' (Real.pi * u)
      rw [Real.cos_sq'] at hc2
      rw [show 2 * Real.pi * u = 2 * (Real.pi * u) by ring, hc2]; ring
    rw [hcos]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring

private lemma integral_tent_cos_eq_sineKernel_sq (u : ℝ) :
    ∫ ξ : ℝ, max (0 : ℝ) (1 - |ξ|) * Real.cos (2 * Real.pi * u * ξ) = sineKernel u 0 ^ 2 := by
  have hind : (fun ξ : ℝ ↦ max (0 : ℝ) (1 - |ξ|) * Real.cos (2 * Real.pi * u * ξ)) =
      (Set.Icc (-1 : ℝ) 1).indicator (fun ξ ↦ (1 - |ξ|) * Real.cos (2 * Real.pi * u * ξ)) := by
    ext ξ; by_cases hξ : ξ ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hξ, max_eq_right (sub_nonneg.mpr (abs_le.mpr hξ))]
    · have habs : 1 < |ξ| := not_le.mp fun h ↦ hξ (abs_le.mp h)
      rw [Set.indicator_of_notMem hξ, max_eq_left (by linarith), zero_mul]
  rw [hind, integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun ξ : ℝ ↦ (1 - |ξ|) * Real.cos (2 * Real.pi * u * ξ)) (a := (0 : ℝ)) (b := 1)
  have heven (ξ : ℝ) : (1 - |-ξ|) * Real.cos (2 * Real.pi * u * -ξ) =
      (1 - |ξ|) * Real.cos (2 * Real.pi * u * ξ) := by rw [abs_neg, mul_neg, Real.cos_neg]
  simp_rw [neg_zero, heven] at hneg
  have hpos : ∫ ξ in (0 : ℝ)..1, (1 - |ξ|) * Real.cos (2 * Real.pi * u * ξ) =
      ∫ ξ in (0 : ℝ)..1, (1 - ξ) * Real.cos (2 * Real.pi * u * ξ) :=
    intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hξ; rw [abs_of_nonneg hξ.1]
  rw [← hneg, hpos, integral_one_sub_mul_cos_Icc_zero_one]; ring

private lemma integral_ofReal_mul_exp_two_pi_I {g : ℝ → ℝ} (hg : Integrable g volume) (u : ℝ) :
    ∫ ξ : ℝ, (g ξ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * u * ξ) =
      ((∫ ξ : ℝ, Real.cos (2 * Real.pi * u * ξ) * g ξ : ℝ) : ℂ) +
        ((∫ ξ : ℝ, Real.sin (2 * Real.pi * u * ξ) * g ξ : ℝ) : ℂ) * Complex.I := by
  have hc : Integrable (fun ξ : ℝ ↦ Real.cos (2 * Real.pi * u * ξ) * g ξ) volume :=
    hg.bdd_mul ((by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun _ ↦ Real.abs_cos_le_one _)
  have hs : Integrable (fun ξ : ℝ ↦ Real.sin (2 * Real.pi * u * ξ) * g ξ) volume :=
    hg.bdd_mul ((by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun _ ↦ Real.abs_sin_le_one _)
  have heq : (fun ξ : ℝ ↦ (g ξ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * u * ξ)) =
      fun ξ ↦ ((Real.cos (2 * Real.pi * u * ξ) * g ξ : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * u * ξ) * g ξ : ℝ) : ℂ) * Complex.I := by
    ext ξ
    rw [show (2 : ℂ) * Real.pi * Complex.I * u * ξ = ((2 * Real.pi * u * ξ : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.exp_ofReal_mul_I]; push_cast; ring
  have hcC : Integrable (fun ξ : ℝ ↦ ((Real.cos (2 * Real.pi * u * ξ) * g ξ : ℝ) : ℂ)) volume :=
    hc.ofReal
  have hsI : Integrable (fun ξ : ℝ ↦ ((Real.sin (2 * Real.pi * u * ξ) * g ξ : ℝ) : ℂ) * Complex.I)
      volume := hs.ofReal.mul_const Complex.I
  rw [heq, integral_add hcC hsI, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]

/-- Exact exponential integral of the triangular tent weight:
`∫ ξ, max 0 (1 - |ξ|) * exp (2 π i x ξ) = sineKernel x 0 ^ 2`. -/
theorem integral_tent_exp_eq_sineKernel_sq (x : ℝ) :
    ∫ ξ : ℝ, ((max (0 : ℝ) (1 - |ξ|) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * x * ξ) =
      (sineKernel x 0 ^ 2 : ℂ) := by
  rw [integral_ofReal_mul_exp_two_pi_I integrable_tent_weight x]
  have hodd : ∫ ξ : ℝ, Real.sin (2 * Real.pi * x * ξ) * max (0 : ℝ) (1 - |ξ|) = 0 := by
    have hcomp := integral_neg_eq_self
      (fun ξ : ℝ ↦ Real.sin (2 * Real.pi * x * ξ) * max (0 : ℝ) (1 - |ξ|)) volume
    have hneg : (fun ξ : ℝ ↦ Real.sin (2 * Real.pi * x * -ξ) * max (0 : ℝ) (1 - |-ξ|)) =
        fun ξ ↦ -(Real.sin (2 * Real.pi * x * ξ) * max (0 : ℝ) (1 - |ξ|)) :=
      funext fun ξ ↦ by rw [mul_neg, Real.sin_neg, abs_neg, neg_mul]
    rw [hneg, integral_neg] at hcomp; linarith
  have hcos : ∫ ξ : ℝ, Real.cos (2 * Real.pi * x * ξ) * max (0 : ℝ) (1 - |ξ|) =
      ∫ ξ : ℝ, max (0 : ℝ) (1 - |ξ|) * Real.cos (2 * Real.pi * x * ξ) :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [hodd, hcos, integral_tent_cos_eq_sineKernel_sq]; simp

/-- The Fourier transform of the triangular tent weight `ξ ↦ max 0 (1 - |ξ|)` equals
`sineKernel x 0 ^ 2`. -/
theorem fourier_tent_eq_sineKernel_sq (x : ℝ) :
    𝓕 (fun ξ : ℝ ↦ ((max (0 : ℝ) (1 - |ξ|) : ℝ) : ℂ)) x = (sineKernel x 0 ^ 2 : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun ξ : ℝ ↦ Complex.exp (↑(-2 * Real.pi * ξ * x) * Complex.I) •
      ((max (0 : ℝ) (1 - |ξ|) : ℝ) : ℂ)) =
      fun ξ ↦ ((max (0 : ℝ) (1 - |ξ|) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ) * ξ) := by
    ext ξ; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  rw [heq, integral_tent_exp_eq_sineKernel_sq (-x),
    show sineKernel (-x) 0 = sineKernel x 0 by
      rw [sineKernel_symm, ← sineKernel_translate 0 (-x) x]; simp]

private lemma norm_sq_fourier_ofReal_eq_double_integral {φ : ℝ → ℝ} (hφ : Integrable φ volume)
    (ξ : ℝ) :
    ‖𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ‖ ^ 2 =
      ∫ p : ℝ × ℝ, φ p.1 * φ p.2 * Real.cos (2 * Real.pi * (p.1 - p.2) * ξ) := by
  have hc : Integrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * (-ξ) * x) * φ x) volume :=
    hφ.bdd_mul ((by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun _ ↦ Real.abs_cos_le_one _)
  have hs : Integrable (fun x : ℝ ↦ Real.sin (2 * Real.pi * (-ξ) * x) * φ x) volume :=
    hφ.bdd_mul ((by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun _ ↦ Real.abs_sin_le_one _)
  have hf : 𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ =
      ((∫ x : ℝ, Real.cos (2 * Real.pi * (-ξ) * x) * φ x : ℝ) : ℂ) +
        ((∫ x : ℝ, Real.sin (2 * Real.pi * (-ξ) * x) * φ x : ℝ) : ℂ) * Complex.I := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_ofReal_mul_exp_two_pi_I hφ (-ξ)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  have hnorm (a b : ℝ) : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hf, hnorm, sq, sq, ← integral_prod_mul, ← integral_prod_mul,
    ← integral_add (hc.mul_prod hc) (hs.mul_prod hs), ← Measure.volume_eq_prod]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [show 2 * Real.pi * (p.1 - p.2) * ξ =
      -(2 * Real.pi * (-ξ) * p.1 - 2 * Real.pi * (-ξ) * p.2) by ring,
    Real.cos_neg, Real.cos_sub]; ring

private lemma integral_tent_mul_norm_sq_fourier_ofReal {φ : ℝ → ℝ} (hφ : Integrable φ volume) :
    ∫ ξ : ℝ, max (0 : ℝ) (1 - |ξ|) * ‖𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ‖ ^ 2 =
      ∫ p : ℝ × ℝ, φ p.1 * φ p.2 * sineKernel p.1 p.2 ^ 2 := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * φ p.2) volume := by
    rw [Measure.volume_eq_prod]; exact hφ.mul_prod hφ
  have hjoint : Integrable (fun q : ℝ × (ℝ × ℝ) ↦
      max (0 : ℝ) (1 - |q.1|) *
        (φ q.2.1 * φ q.2.2 * Real.cos (2 * Real.pi * (q.2.1 - q.2.2) * q.1)))
      (volume.prod volume) := by
    refine (integrable_tent_weight.mul_prod hprod.norm).mono' ?_ (.of_forall fun q ↦ ?_)
    · have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
          max (0 : ℝ) (1 - |q.1|) * Real.cos (2 * Real.pi * (q.2.1 - q.2.2) * q.1)) := by
        fun_prop
      exact (h2.aestronglyMeasurable.mul hprod.aestronglyMeasurable.comp_snd).congr
        (.of_forall fun q ↦ by dsimp only [Pi.mul_apply]; ring)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_left 0 _)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (le_max_left 0 _)
  simp_rw [norm_sq_fourier_ofReal_eq_double_integral hφ, ← integral_const_mul]
  rw [integral_integral_swap hjoint]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [show (fun ξ : ℝ ↦ max (0 : ℝ) (1 - |ξ|) *
        (φ p.1 * φ p.2 * Real.cos (2 * Real.pi * (p.1 - p.2) * ξ))) =
      fun ξ ↦ (φ p.1 * φ p.2) *
        (max (0 : ℝ) (1 - |ξ|) * Real.cos (2 * Real.pi * (p.1 - p.2) * ξ)) from
      funext fun _ ↦ by ring,
    integral_const_mul, integral_tent_cos_eq_sineKernel_sq, ← sineKernel_eq_sub_zero]

private lemma integrable_bilin_sineKernel_sq {φ : ℝ → ℝ} (hφ : Integrable φ volume) :
    Integrable (fun p : ℝ × ℝ ↦ φ p.1 * φ p.2 * sineKernel p.1 p.2 ^ 2) (volume.prod volume) := by
  have hK : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ sineKernel p.1 p.2 ^ 2) (volume.prod volume) :=
    (continuous_sineKernel.pow 2).aestronglyMeasurable
  refine (hφ.mul_prod hφ).norm.mono' ((hφ.mul_prod hφ).aestronglyMeasurable.fun_mul hK)
    (.of_forall fun p ↦ ?_)
  have hk : sineKernel p.1 p.2 ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one p.1 p.2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (sineKernel p.1 p.2))]
  exact mul_le_of_le_one_right (abs_nonneg _) hk

/-- For every real-valued `φ ∈ L¹(ℝ) ∩ L²(ℝ)`, the iterated Dyson sine-kernel pair-repulsion
integral expands as `∫ φ(x)² dx - ∬ φ(x) φ(y) K_sin(x, y)² dx dy`. -/
theorem pairRepulsion_eq_diff_sq_sub {φ : ℝ → ℝ} (hφ : Integrable φ volume)
    (hφLp : MemLp φ 2 volume) :
    (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (φ x - φ y) ^ 2 * sineKernel x y ^ 2 =
      (∫ x : ℝ, φ x ^ 2) - ∫ x : ℝ, ∫ y : ℝ, φ x * φ y * sineKernel x y ^ 2 := by
  have hφ2 : Integrable (fun x : ℝ ↦ φ x ^ 2) volume := hφLp.integrable_sq
  have hK : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ sineKernel p.1 p.2 ^ 2) (volume.prod volume) :=
    (continuous_sineKernel.pow 2).aestronglyMeasurable
  have hg1 : Integrable (fun p : ℝ × ℝ ↦ φ p.1 ^ 2 * sineKernel p.1 p.2 ^ 2)
      (volume.prod volume) := by
    rw [integrable_prod_iff (hφ2.aestronglyMeasurable.comp_fst.fun_mul hK)]
    refine ⟨.of_forall fun x ↦ (integrable_sineKernel_sq x).const_mul (φ x ^ 2), ?_⟩
    rwa [show (fun x : ℝ ↦ ∫ y : ℝ, ‖φ x ^ 2 * sineKernel x y ^ 2‖) = fun x ↦ φ x ^ 2 from
      funext fun x ↦ by
        simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
          integral_const_mul, integral_sineKernel_sq_eq_one x, mul_one]]
  have hg2 : Integrable (fun p : ℝ × ℝ ↦ φ p.2 ^ 2 * sineKernel p.1 p.2 ^ 2)
      (volume.prod volume) :=
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).integrable_comp_of_integrable hg1).congr
      (.of_forall fun p ↦ by dsimp only [Function.comp_def, Prod.swap]; rw [sineKernel_symm])
  have hg_bilin := integrable_bilin_sineKernel_sq hφ
  have hg12 := hg_bilin.const_mul 2
  have hsplit : (fun p : ℝ × ℝ ↦ (φ p.1 - φ p.2) ^ 2 * sineKernel p.1 p.2 ^ 2) =
      fun p ↦ (φ p.1 ^ 2 * sineKernel p.1 p.2 ^ 2 + φ p.2 ^ 2 * sineKernel p.1 p.2 ^ 2) -
        2 * (φ p.1 * φ p.2 * sineKernel p.1 p.2 ^ 2) := funext fun _ ↦ by ring
  have hdiff : Integrable (fun p : ℝ × ℝ ↦ (φ p.1 - φ p.2) ^ 2 * sineKernel p.1 p.2 ^ 2)
      (volume.prod volume) := hsplit ▸ (hg1.fun_add hg2).sub hg12
  rw [← integral_prod _ hdiff, ← integral_prod _ hg_bilin, hsplit,
    integral_sub (hg1.fun_add hg2) hg12, integral_add hg1 hg2, integral_const_mul]
  have hi1 : ∫ p : ℝ × ℝ, φ p.1 ^ 2 * sineKernel p.1 p.2 ^ 2 ∂(volume.prod volume) =
      ∫ x : ℝ, φ x ^ 2 := by
    rw [integral_prod _ hg1]; simp_rw [integral_const_mul, integral_sineKernel_sq_eq_one, mul_one]
  have hi2 : ∫ p : ℝ × ℝ, φ p.2 ^ 2 * sineKernel p.1 p.2 ^ 2 ∂(volume.prod volume) =
      ∫ x : ℝ, φ x ^ 2 := by
    have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).integral_comp
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding
      (g := fun p : ℝ × ℝ ↦ φ p.1 ^ 2 * sineKernel p.1 p.2 ^ 2)
    rw [integral_congr_ae (.of_forall fun p ↦ by
      dsimp only [Prod.swap]; rw [sineKernel_symm] :
      (fun p : ℝ × ℝ ↦ φ p.2 ^ 2 * sineKernel p.1 p.2 ^ 2) =ᵐ[volume.prod volume]
        fun p ↦ φ (Prod.swap p).1 ^ 2 * sineKernel (Prod.swap p).1 (Prod.swap p).2 ^ 2),
      hswap, hi1]
  rw [hi1, hi2]; ring

/-- **Dyson sine-kernel `H^{1/2}` Plancherel identity.** For every real-valued
`φ ∈ L¹(ℝ) ∩ L²(ℝ)`,
`(1 / 2) * ∫ x, ∫ y, (φ x - φ y)² K_sin(x, y)² = ∫ ξ, min |ξ| 1 * ‖𝓕 φ ξ‖²`. -/
theorem pairRepulsion_eq_plancherel {φ : ℝ → ℝ} (hφ : Integrable φ volume)
    (hφLp : MemLp φ 2 volume) :
    (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (φ x - φ y) ^ 2 * sineKernel x y ^ 2 =
      ∫ ξ : ℝ, min |ξ| 1 * ‖𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ‖ ^ 2 := by
  have hφC1 : Integrable (fun x : ℝ ↦ (φ x : ℂ)) volume := hφ.ofReal
  have hφC2 : MemLp (fun x : ℝ ↦ (φ x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hφLp
  have hF2 : Integrable (fun ξ : ℝ ↦ ‖𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ‖ ^ 2) volume :=
    (hφC1.memLp_fourier_two hφC2).integrable_norm_pow two_ne_zero
  have htentF : Integrable (fun ξ : ℝ ↦
      max (0 : ℝ) (1 - |ξ|) * ‖𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ‖ ^ 2) volume :=
    hF2.bdd_mul (c := 1) ((by fun_prop : Continuous _).aestronglyMeasurable) (.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (sub_le_self 1 (abs_nonneg ξ)))
  have hplanch : ∫ x : ℝ, φ x ^ 2 = ∫ ξ : ℝ, ‖𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ‖ ^ 2 := by
    rw [show (fun x : ℝ ↦ φ x ^ 2) = fun x : ℝ ↦ ‖(φ x : ℂ)‖ ^ 2 from
      funext fun x ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs],
      ← integral_norm_sq_fourier_eq hφC1 hφC2]
  rw [pairRepulsion_eq_diff_sq_sub hφ hφLp, hplanch,
    ← integral_prod _ (integrable_bilin_sineKernel_sq hφ), ← Measure.volume_eq_prod,
    ← integral_tent_mul_norm_sq_fourier_ofReal hφ, ← integral_sub hF2 htentF]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  have hmin : 1 - max (0 : ℝ) (1 - |ξ|) = min |ξ| 1 := by
    rcases le_total |ξ| 1 with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), min_eq_left h]; ring
    · rw [max_eq_left (sub_nonpos.mpr h), min_eq_right h]; ring
  rw [← hmin]; ring

/-- Specialization of `pairRepulsion_eq_plancherel` to continuous compactly supported real-valued
observables `φ ∈ C_c(ℝ)` (in particular `C_c^∞(ℝ)`). -/
theorem pairRepulsion_eq_plancherel_of_hasCompactSupport {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_supp : HasCompactSupport φ) :
    (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, (φ x - φ y) ^ 2 * sineKernel x y ^ 2 =
      ∫ ξ : ℝ, min |ξ| 1 * ‖𝓕 (fun x : ℝ ↦ (φ x : ℂ)) ξ‖ ^ 2 :=
  pairRepulsion_eq_plancherel (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
    (hφ_cont.memLp_of_hasCompactSupport hφ_supp)

/-! ### Finite-`N` Dyson bulk linear statistics and exact variance decomposition -/

/-- Microscopic Dyson bulk linear statistic `∑ i : Fin N, φ (N * ρ * (λ_i(A) - E))`. -/
def dysonBulkLinearStatistic {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (E ρ : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ i : Fin N, φ ((N : ℝ) * ρ * (hA.eigenvalues₀ (i.cast (Fintype.card_fin N).symm) - E))

/-- Definitional expansion of `ProbabilityTheory.dysonBulkLinearStatistic`. -/
theorem dysonBulkLinearStatistic_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (E ρ : ℝ) (φ : ℝ → ℝ) :
    dysonBulkLinearStatistic A hA E ρ φ =
      ∑ i : Fin N, φ ((N : ℝ) * ρ * (hA.eigenvalues₀ (i.cast (Fintype.card_fin N).symm) - E)) :=
  (rfl)

/-- `dysonBulkLinearStatistic` equals the `1`-point `empiricalCorrelationSum` of `x ↦ φ (x 0)`. -/
theorem dysonBulkLinearStatistic_eq_empiricalCorrelationSum_one {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian) (E ρ : ℝ) (φ : ℝ → ℝ) :
    dysonBulkLinearStatistic A hA E ρ φ =
      empiricalCorrelationSum A hA 1 E ρ (fun x ↦ φ (x 0)) := by
  rw [dysonBulkLinearStatistic_def, empiricalCorrelationSum_one]

/-- Exact diagonal / off-diagonal expansion of `dysonBulkLinearStatistic ^ 2` into `1`-point and
`2`-point empirical correlation sums. -/
theorem dysonBulkLinearStatistic_sq_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : A.IsHermitian)
    (E ρ : ℝ) (φ : ℝ → ℝ) :
    dysonBulkLinearStatistic A hA E ρ φ ^ 2 =
      empiricalCorrelationSum A hA 1 E ρ (fun x ↦ φ (x 0) ^ 2) +
        empiricalCorrelationSum A hA 2 E ρ (fun x ↦ φ (x 0) * φ (x 1)) := by
  let a : Fin N → ℝ :=
    fun i ↦ φ ((N : ℝ) * ρ * (hA.eigenvalues₀ (i.cast (Fintype.card_fin N).symm) - E))
  have hsum : (∑ i : Fin N, a i) ^ 2 =
      (∑ i : Fin N, a i ^ 2) + ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, a i * a j := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  rw [dysonBulkLinearStatistic_def, empiricalCorrelationSum_one, empiricalCorrelationSum_two]
  simpa only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hsum

/-- On any finite measure space, `dysonBulkLinearStatistic` of a measurable Hermitian random matrix
with `φ ∈ C_c(ℝ)` belongs to `L^p` for every `p : ℝ≥0∞`. -/
theorem memLp_dysonBulkLinearStatistic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (E ρ : ℝ) {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ dysonBulkLinearStatistic (H ω) (hH ω) E ρ φ) p P := by
  obtain ⟨M, hM⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hsub : Measurable
      (fun ω ↦ (⟨H ω, hH ω⟩ : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
    (Matrix.measurable_iff.mpr hmeas).subtype_mk
  have hcont : Continuous (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
      dysonBulkLinearStatistic A.1 A.2 E ρ φ) := by
    simp_rw [dysonBulkLinearStatistic_def]; fun_prop
  refine MemLp.of_bound (hcont.measurable.comp hsub).aestronglyMeasurable ((N : ℝ) * M)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, dysonBulkLinearStatistic_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ by simpa [Real.norm_eq_abs] using hM _).trans (by simp))

/-- Exact finite-`N` variance formula for `dysonBulkLinearStatistic` in terms of `1`-point and
`2`-point empirical correlation sums. -/
theorem variance_dysonBulkLinearStatistic_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j)
    (E ρ : ℝ) {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    variance (fun ω ↦ dysonBulkLinearStatistic (H ω) (hH ω) E ρ φ) P =
      (∫ ω, empiricalCorrelationSum (H ω) (hH ω) 1 E ρ (fun x ↦ φ (x 0) ^ 2) ∂P) +
      (∫ ω, empiricalCorrelationSum (H ω) (hH ω) 2 E ρ (fun x ↦ φ (x 0) * φ (x 1)) ∂P) -
      (∫ ω, empiricalCorrelationSum (H ω) (hH ω) 1 E ρ (fun x ↦ φ (x 0)) ∂P) ^ 2 := by
  rw [variance_eq_sub (memLp_dysonBulkLinearStatistic hH hmeas E ρ hφ_cont hφ_supp 2)]
  have hO1_supp : HasCompactSupport (fun x : Fin 1 → ℝ ↦ φ (x 0) ^ 2) :=
    (hφ_supp.comp_left (zero_pow two_ne_zero)).comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)
  have hO2_supp : HasCompactSupport (fun x : Fin 2 → ℝ ↦ φ (x 0) * φ (x 1)) :=
    (HasCompactSupport.of_support_subset_isCompact (hφ_supp.isCompact.prod hφ_supp.isCompact)
      fun p hp ↦ ⟨subset_tsupport φ (left_ne_zero_of_mul hp),
        subset_tsupport φ (right_ne_zero_of_mul hp)⟩).comp_homeomorph
      (Homeomorph.finTwoArrow : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ)
  have hint1 := integrable_empiricalCorrelationSum (P := P) hH hmeas 1 E ρ (by fun_prop) hO1_supp
  have hint2 := integrable_empiricalCorrelationSum (P := P) hH hmeas 2 E ρ (by fun_prop) hO2_supp
  simp_rw [Pi.pow_apply, dysonBulkLinearStatistic_sq_eq,
    dysonBulkLinearStatistic_eq_empiricalCorrelationSum_one]
  rw [integral_add hint1 hint2]

end SineKernelFourier

/-! ### Bounded-Lipschitz observables and `C_b^5` Euclidean mollification -/

section BoundedLipschitzMollification

open scoped ContDiff

/-- Unit bounded-Lipschitz observable predicate on `EuclideanSpace ℝ (Fin k)`. -/
def IsUnitBoundedLipschitz {k : ℕ} (h : EuclideanSpace ℝ (Fin k) → ℝ) : Prop :=
  (∀ x, |h x| ≤ 1) ∧ ∃ L : ℝ≥0, LipschitzWith L h ∧ ∀ x, |h x| + (L : ℝ) ≤ 1

/-- Definitional characterization of `ProbabilityTheory.IsUnitBoundedLipschitz`. -/
@[simp, grind =] theorem isUnitBoundedLipschitz_iff {k : ℕ} (h : EuclideanSpace ℝ (Fin k) → ℝ) :
    IsUnitBoundedLipschitz h ↔
      (∀ x, |h x| ≤ 1) ∧ ∃ L : ℝ≥0, LipschitzWith L h ∧ ∀ x, |h x| + (L : ℝ) ≤ 1 := Iff.rfl

/-- Every unit bounded-Lipschitz observable satisfies `|h x| ≤ 1`. -/
theorem IsUnitBoundedLipschitz.abs_le_one {k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    (hh : IsUnitBoundedLipschitz h) (x : EuclideanSpace ℝ (Fin k)) : |h x| ≤ 1 := hh.1 x

/-- Every unit bounded-Lipschitz observable is `1`-Lipschitz: `|h x - h y| ≤ ‖x - y‖`. -/
theorem IsUnitBoundedLipschitz.abs_sub_le {k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    (hh : IsUnitBoundedLipschitz h) (x y : EuclideanSpace ℝ (Fin k)) :
    |h x - h y| ≤ ‖x - y‖ := by
  rcases hh.2 with ⟨L, hL, hbound⟩
  have hL1 : (L : ℝ) ≤ 1 := by linarith [hbound 0, abs_nonneg (h 0)]
  have hd := hL.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm] at hd
  exact hd.trans (mul_le_of_le_one_left (norm_nonneg _) hL1)

/-- Every unit bounded-Lipschitz observable is continuous. -/
theorem IsUnitBoundedLipschitz.continuous {k : ℕ} {h : EuclideanSpace ℝ (Fin k) → ℝ}
    (hh : IsUnitBoundedLipschitz h) : Continuous h := let ⟨_, hL, _⟩ := hh.2; hL.continuous

/-- Positive witness: the zero function satisfies `IsUnitBoundedLipschitz`. -/
theorem isUnitBoundedLipschitz_zero (k : ℕ) :
    IsUnitBoundedLipschitz (fun _ : EuclideanSpace ℝ (Fin k) ↦ (0 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, 0, LipschitzWith.const 0, fun _ ↦ by norm_num⟩

/-- Non-constant positive witness: `x ↦ (1 / 2) * sin (x i₀)` satisfies `IsUnitBoundedLipschitz`. -/
theorem isUnitBoundedLipschitz_half_sin_coord {k : ℕ} (i₀ : Fin k) :
    IsUnitBoundedLipschitz (fun x : EuclideanSpace ℝ (Fin k) ↦ (1 / 2 : ℝ) * Real.sin (x i₀)) := by
  have habs (x : EuclideanSpace ℝ (Fin k)) : |(1 / 2 : ℝ) * Real.sin (x i₀)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans_eq (by norm_num)
  refine ⟨fun x ↦ (habs x).trans (by norm_num), ⟨1 / 2, by positivity⟩,
    LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ by
      change |(1 / 2 : ℝ) * Real.sin (x i₀)| + (1 / 2 : ℝ) ≤ 1; linarith [habs x]⟩
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hsin : |Real.sin (x i₀) - Real.sin (y i₀)| ≤ |x i₀ - y i₀| := by
    simpa [one_mul, Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (x i₀) (y i₀)
  have hcoord : |x i₀ - y i₀| ≤ dist x y := by
    simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) i₀
  exact mul_le_mul_of_nonneg_left (hsin.trans hcoord) (by positivity)

/-- Negative witness: the constant function `2` fails `IsUnitBoundedLipschitz`. -/
theorem not_isUnitBoundedLipschitz_const_two (k : ℕ) :
    ¬ IsUnitBoundedLipschitz (fun _ : EuclideanSpace ℝ (Fin k) ↦ (2 : ℝ)) := fun h ↦ by
  have := h.abs_le_one 0; norm_num at this

/-- Negative witness showing Lipschitz sharpness: `x ↦ sin (2 * x i₀)` is bounded by `1` yet fails
`IsUnitBoundedLipschitz`. -/
theorem not_isUnitBoundedLipschitz_sin_two_mul_coord {k : ℕ} (i₀ : Fin k) :
    ¬ IsUnitBoundedLipschitz (fun x : EuclideanSpace ℝ (Fin k) ↦ Real.sin (2 * x i₀)) := fun h ↦ by
  let x : EuclideanSpace ℝ (Fin k) := (Real.pi / 4) • EuclideanSpace.single i₀ 1
  have hdiff := h.abs_sub_le x 0
  have hx0 : x i₀ = Real.pi / 4 := by simp [x]
  have hnorm : ‖x - 0‖ = Real.pi / 4 := by
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin k)).1 i₀, mul_one]
  rw [hnorm] at hdiff
  simp only [hx0, PiLp.zero_apply, mul_zero, Real.sin_zero, sub_zero,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two, abs_one] at hdiff
  linarith [Real.pi_lt_d2]

private def multiIndexToList {k : ℕ} (α : MultiIndex k) : List (Fin k) :=
  (List.finRange k).flatMap fun i ↦ List.replicate (α i) i

private lemma multiIndexToList_zero (k : ℕ) : multiIndexToList (0 : MultiIndex k) = [] := by
  simp [multiIndexToList]

private lemma length_multiIndexToList {k : ℕ} (α : MultiIndex k) :
    (multiIndexToList α).length = α.degree := by
  rw [multiIndexToList, List.length_flatMap, MultiIndex.degree_def]
  simp only [List.length_replicate]
  exact (List.sum_toFinset α (List.nodup_finRange k)).symm.trans (by congr 1; ext i; simp)

private def euclidCoordDeriv {k : ℕ} (δ : Fin k) (G : EuclideanSpace ℝ (Fin k) → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) : ℝ :=
  fderiv ℝ G x (EuclideanSpace.single δ 1)

private def euclidPartialDerivList {k : ℕ} :
    List (Fin k) → (EuclideanSpace ℝ (Fin k) → ℝ) → EuclideanSpace ℝ (Fin k) → ℝ
  | [] => fun G ↦ G
  | δ :: L => fun G ↦ euclidCoordDeriv δ (euclidPartialDerivList L G)

/-- Higher-order multi-index coordinate partial derivative `∂^α G` on `EuclideanSpace ℝ (Fin k)`,
iterating directional derivatives along standard basis vectors `EuclideanSpace.single i 1`. -/
def euclidPartialDeriv {k : ℕ} (α : MultiIndex k) (G : EuclideanSpace ℝ (Fin k) → ℝ) :
    EuclideanSpace ℝ (Fin k) → ℝ :=
  euclidPartialDerivList (multiIndexToList α) G

/-- The zero multi-index partial derivative is the identity operator. -/
@[simp, grind =] theorem euclidPartialDeriv_zero {k : ℕ} (G : EuclideanSpace ℝ (Fin k) → ℝ) :
    euclidPartialDeriv 0 G = G := by
  simp [euclidPartialDeriv, multiIndexToList_zero, euclidPartialDerivList]

private lemma count_multiIndexToList {k : ℕ} (α : MultiIndex k) (i : Fin k) :
    (multiIndexToList α).count i = α i := by
  rw [multiIndexToList, List.count_flatMap]
  have h1 : List.map (List.count i ∘ fun j ↦ List.replicate (α j) j) (List.finRange k) =
      (List.finRange k).map fun j ↦ if j = i then α j else 0 := by
    refine List.map_congr_left fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [List.count_replicate, hji]
  rw [h1, (List.sum_toFinset _ (List.nodup_finRange k)).symm]
  have hfin : (List.finRange k).toFinset = Finset.univ := by ext j; simp
  rw [hfin]; simp

private lemma perm_cons_multiIndexToList {k : ℕ} (δ : Fin k) (α : MultiIndex k) :
    (δ :: multiIndexToList α).Perm (multiIndexToList (α + Pi.single δ 1)) := by
  rw [List.perm_iff_count]
  intro i
  rw [List.count_cons, count_multiIndexToList, count_multiIndexToList]
  by_cases h : i = δ
  · subst h; simp
  · simp [Ne.symm h]

private lemma contDiff_euclidPartialDerivList_nat {k : ℕ} (L : List (Fin k)) {n : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : ContDiff ℝ n f) (hL : L.length ≤ n) :
    ContDiff ℝ (n - L.length : ℕ) (euclidPartialDerivList L f) := by
  induction L with
  | nil => simpa [euclidPartialDerivList] using hf
  | cons δ L ih =>
    have hL' : L.length ≤ n := by simp at hL; omega
    have hsub : ContDiff ℝ (n - L.length : ℕ) (euclidPartialDerivList L f) := ih hL'
    have hstep : ((n - (δ :: L).length : ℕ) : WithTop ℕ∞) + 1 ≤
        ((n - L.length : ℕ) : WithTop ℕ∞) := by
      have hnat : (n - (δ :: L).length) + 1 ≤ n - L.length := by simp at hL ⊢; omega
      exact_mod_cast hnat
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single δ 1)).contDiff).comp
      (hsub.fderiv_right (m := (n - (δ :: L).length : ℕ)) hstep)

/-- A multi-index partial derivative `∂^α G` of a `C^n` function with `|α| ≤ n` is `C^{n - |α|}`. -/
theorem contDiff_euclidPartialDeriv {k n : ℕ} (α : MultiIndex k)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : ContDiff ℝ n G) (hα : α.degree ≤ n) :
    ContDiff ℝ (n - α.degree : ℕ) (euclidPartialDeriv α G) := by
  rw [← length_multiIndexToList α]
  exact contDiff_euclidPartialDerivList_nat (multiIndexToList α) hG
    (by rwa [length_multiIndexToList])

private lemma euclidCoordDeriv_comm {k : ℕ} (δ₁ δ₂ : Fin k)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : ContDiff ℝ 2 f) :
    euclidCoordDeriv δ₁ (euclidCoordDeriv δ₂ f) =
      euclidCoordDeriv δ₂ (euclidCoordDeriv δ₁ f) := by
  ext x
  have hcomp (a b : Fin k) : euclidCoordDeriv a (euclidCoordDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    let ev : (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x
    have h1 : HasFDerivAt (fun y ↦ ev (fderiv ℝ f y)) (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      ev.hasFDerivAt.comp x hfd.hasFDerivAt
    change fderiv ℝ (fun y ↦ ev (fderiv ℝ f y)) x (EuclideanSpace.single a 1) = _
    rw [h1.fderiv]; rfl
  rw [hcomp, hcomp]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private lemma euclidPartialDerivList_perm {k : ℕ} {L₁ L₂ : List (Fin k)} (hp : L₁.Perm L₂)
    {n : ℕ} {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : ContDiff ℝ n f) (hL : L₁.length ≤ n) :
    euclidPartialDerivList L₁ f = euclidPartialDerivList L₂ f := by
  induction hp with
  | nil => rfl
  | cons δ _ ih =>
    simp only [euclidPartialDerivList]
    rw [ih (by simp at hL; omega)]
  | swap δ₁ δ₂ L =>
    simp only [euclidPartialDerivList]
    have hL2 : 2 ≤ n - L.length := by simp at hL; omega
    have hsub : ContDiff ℝ 2 (euclidPartialDerivList L f) :=
      (contDiff_euclidPartialDerivList_nat L hf (by simp at hL; omega)).of_le
        (by exact_mod_cast hL2)
    exact euclidCoordDeriv_comm δ₂ δ₁ hsub
  | trans hp₁ _ ih₁ ih₂ =>
    exact (ih₁ hL).trans (ih₂ (hp₁.length_eq ▸ hL))

/-- Directional derivative of `euclidPartialDeriv α G` along a standard basis vector increments the
multi-index `α` by `Pi.single δ 1` (by Clairaut symmetry). -/
theorem fderiv_euclidPartialDeriv_single {k n : ℕ} (α : MultiIndex k) (δ : Fin k)
    {G : EuclideanSpace ℝ (Fin k) → ℝ} (hG : ContDiff ℝ n G) (hα : α.degree + 1 ≤ n)
    (x : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (euclidPartialDeriv α G) x (EuclideanSpace.single δ 1) =
      euclidPartialDeriv (α + Pi.single δ 1) G x := by
  have hlen : (δ :: multiIndexToList α).length ≤ n := by
    simpa [length_multiIndexToList] using hα
  exact congrFun (euclidPartialDerivList_perm (perm_cons_multiIndexToList δ α) hG hlen) x

private lemma contDiff_euclidPartialDerivList {k : ℕ} (L : List (Fin k))
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (euclidPartialDerivList L f) := by
  induction L with
  | nil => exact hf
  | cons δ L ih =>
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single δ 1)).contDiff).comp
      (ih.fderiv_right (m := ∞) (by simp))

private lemma hasCompactSupport_euclidPartialDerivList {k : ℕ} (L : List (Fin k))
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hsupp : HasCompactSupport f) :
    HasCompactSupport (euclidPartialDerivList L f) := by
  induction L with
  | nil => exact hsupp
  | cons δ L ih =>
    exact (ih.fderiv ℝ).mono fun _ hx hfx ↦
      hx (by simp [euclidPartialDerivList, euclidCoordDeriv, hfx])

private lemma euclidCoordDeriv_conv_left {k : ℕ} (δ : Fin k)
    {φ g : EuclideanSpace ℝ (Fin k) → ℝ} (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    (hg : LocallyIntegrable g volume) :
    euclidCoordDeriv δ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
      (euclidCoordDeriv δ φ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  ext x₀; dsimp only [euclidCoordDeriv]
  rw [(hcφ.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hφ.of_le (by simp)) hg x₀).fderiv]
  have hint : Integrable (fun y ↦
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin k)))
        (fderiv ℝ φ y) (g (x₀ - y))) volume :=
    (hcφ.fderiv ℝ).convolutionExists_left _ ((hφ.of_le (by simp)).continuous_fderiv one_ne_zero)
      hg x₀
  let ev : (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single δ 1)
  simpa [convolution_def, ev, ContinuousLinearMap.precompL, euclidCoordDeriv] using
    (ev.integral_comp_comm hint).symm

private lemma euclidPartialDerivList_conv_left {k : ℕ} (L : List (Fin k))
    {φ g : EuclideanSpace ℝ (Fin k) → ℝ} (hcφ : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ)
    (hg : LocallyIntegrable g volume) :
    euclidPartialDerivList L (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
      (euclidPartialDerivList L φ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  induction L with
  | nil => rfl
  | cons δ L ih =>
    simp only [euclidPartialDerivList]
    rw [ih, euclidCoordDeriv_conv_left δ (hasCompactSupport_euclidPartialDerivList L hcφ)
      (contDiff_euclidPartialDerivList L hφ) hg]

private lemma euclidPartialDerivList_comp_smul {k : ℕ} (L : List (Fin k)) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : ContDiff ℝ ∞ f) :
    euclidPartialDerivList L (fun x ↦ f (c • x)) =
      fun x ↦ c ^ L.length * euclidPartialDerivList L f (c • x) := by
  induction L with
  | nil => simp [euclidPartialDerivList]
  | cons δ L ih =>
    simp only [euclidPartialDerivList, List.length_cons]; rw [ih]
    have hdiffL : Differentiable ℝ (euclidPartialDerivList L f) :=
      (contDiff_euclidPartialDerivList L hf).differentiable (by simp)
    have hdiff_comp : Differentiable ℝ (fun x ↦ euclidPartialDerivList L f (c • x)) :=
      hdiffL.comp (differentiable_id.const_smul c)
    let A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))
    ext x; dsimp only [euclidCoordDeriv]
    change fderiv ℝ ((c ^ L.length) • fun y ↦ euclidPartialDerivList L f (c • y)) x
      (EuclideanSpace.single δ 1) = _
    rw [fderiv_const_smul hdiff_comp.differentiableAt, smul_apply, smul_eq_mul]
    have hfd : HasFDerivAt (fun y ↦ euclidPartialDerivList L f (A y))
        ((fderiv ℝ (euclidPartialDerivList L f) (A x)).comp A) x :=
      (hdiffL (A x)).hasFDerivAt.comp x A.hasFDerivAt
    have hstep : fderiv ℝ (fun y ↦ euclidPartialDerivList L f (c • y)) x
        (EuclideanSpace.single δ 1) =
        c * fderiv ℝ (euclidPartialDerivList L f) (c • x) (EuclideanSpace.single δ 1) := by
      simpa [A, map_smul, smul_eq_mul] using
        congrArg (fun T ↦ T (EuclideanSpace.single δ 1)) hfd.fderiv
    rw [hstep, pow_succ]; ring

private lemma euclidPartialDerivList_const_mul {k : ℕ} (L : List (Fin k)) (a : ℝ)
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : ContDiff ℝ ∞ f) :
    euclidPartialDerivList L (fun x ↦ a * f x) = fun x ↦ a * euclidPartialDerivList L f x := by
  induction L with
  | nil => rfl
  | cons δ L ih =>
    simp only [euclidPartialDerivList]; rw [ih]
    have hdiffL : Differentiable ℝ (euclidPartialDerivList L f) :=
      (contDiff_euclidPartialDerivList L hf).differentiable (by simp)
    ext x; dsimp only [euclidCoordDeriv]
    change fderiv ℝ (a • euclidPartialDerivList L f) x (EuclideanSpace.single δ 1) = _
    rw [fderiv_const_smul (hdiffL x), smul_apply, smul_eq_mul]

private def euclidUnitBump (k : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin k)) where
  rIn := 2⁻¹
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def euclidNormedMollifier (k : ℕ) : EuclideanSpace ℝ (Fin k) → ℝ :=
  (euclidUnitBump k).normed volume

private def euclidRescaledMollifier (k : ℕ) (δ : ℝ) (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  |δ⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin k))| * euclidNormedMollifier k (δ⁻¹ • u)

private lemma support_euclidRescaledMollifier_subset (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Function.support (euclidRescaledMollifier k δ) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ := fun u hu ↦ by
  have hmem : δ⁻¹ • u ∈ Function.support (euclidNormedMollifier k) := fun h0 ↦
    hu (by simp [euclidRescaledMollifier, h0])
  rw [euclidNormedMollifier, (euclidUnitBump k).support_normed_eq, Metric.mem_ball,
    dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ),
    inv_mul_lt_iff₀ hδ] at hmem
  simpa [euclidUnitBump, Metric.mem_ball, dist_zero_right] using hmem

private lemma integral_euclidRescaledMollifier (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ u, euclidRescaledMollifier k δ u = 1 := by
  dsimp only [euclidRescaledMollifier]
  rw [integral_const_mul, volume.integral_comp_smul (f := euclidNormedMollifier k) δ⁻¹,
    smul_eq_mul, ← mul_assoc, abs_inv]
  have hpos : 0 < |δ⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin k))| :=
    abs_pos.mpr (pow_ne_zero _ (inv_ne_zero hδ.ne'))
  rw [mul_inv_cancel₀ hpos.ne', one_mul, euclidNormedMollifier, (euclidUnitBump k).integral_normed]

private lemma euclidPartialDerivList_rescaled_eq_zero_of_lt_norm (k : ℕ) (L : List (Fin k))
    {δ : ℝ} (hδ : 0 < δ) {y : EuclideanSpace ℝ (Fin k)} (hy : δ < ‖y‖) :
    euclidPartialDerivList L (euclidRescaledMollifier k δ) y = 0 := by
  let U : Set (EuclideanSpace ℝ (Fin k)) := (Metric.closedBall 0 δ)ᶜ
  have hzero : ∀ L' : List (Fin k), ∀ u ∈ U,
      euclidPartialDerivList L' (euclidRescaledMollifier k δ) u = 0 := by
    intro L'; induction L' with
    | nil =>
      intro u hu
      have hnot : u ∉ Function.support (euclidRescaledMollifier k δ) := fun hs ↦
        hu (Metric.ball_subset_closedBall (support_euclidRescaledMollifier_subset k hδ hs))
      simpa [euclidPartialDerivList] using Function.notMem_support.mp hnot
    | cons d L'' ih =>
      intro u hu
      have hev : euclidPartialDerivList L'' (euclidRescaledMollifier k δ) =ᶠ[nhds u] 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, Metric.isClosed_closedBall.isOpen_compl.mem_nhds hu, fun z hz ↦ ih z hz⟩
      simp only [euclidPartialDerivList, euclidCoordDeriv, hev.fderiv_eq]; simp
  exact hzero L y (by simp [U, Metric.mem_closedBall, dist_zero_right, not_le.mpr hy])

private lemma integral_abs_euclidPartialDerivList_rescaled (k : ℕ) (L : List (Fin k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∫ y, |euclidPartialDerivList L (euclidRescaledMollifier k δ) y| =
      (δ⁻¹) ^ L.length * ∫ u, |euclidPartialDerivList L (euclidNormedMollifier k) u| := by
  have hsmooth : ContDiff ℝ ∞ (euclidNormedMollifier k) := (euclidUnitBump k).contDiff_normed
  have hcomp : ContDiff ℝ ∞ (fun u ↦ euclidNormedMollifier k (δ⁻¹ • u)) :=
    hsmooth.comp (contDiff_id.const_smul δ⁻¹)
  have hderiv : euclidPartialDerivList L (euclidRescaledMollifier k δ) =
      fun y ↦ |δ⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin k))| *
        ((δ⁻¹) ^ L.length * euclidPartialDerivList L (euclidNormedMollifier k) (δ⁻¹ • y)) := by
    change euclidPartialDerivList L (fun u ↦
      |δ⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin k))| *
        euclidNormedMollifier k (δ⁻¹ • u)) = _
    rw [euclidPartialDerivList_const_mul L _ hcomp, euclidPartialDerivList_comp_smul L δ⁻¹ hsmooth]
  simp_rw [hderiv, abs_mul, abs_abs, abs_of_pos (pow_pos (inv_pos.mpr hδ) L.length), ← mul_assoc]
  rw [integral_const_mul, volume.integral_comp_smul
    (f := fun u ↦ |euclidPartialDerivList L (euclidNormedMollifier k) u|) δ⁻¹, smul_eq_mul,
    abs_inv]
  have hpos : 0 < |δ⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin k))| :=
    abs_pos.mpr (pow_ne_zero _ (inv_ne_zero hδ.ne'))
  field_simp [hpos.ne']

private lemma abs_euclidPartialDerivList_conv_le (k : ℕ) (L : List (Fin k)) (hL : 1 ≤ L.length)
    {δ : ℝ} (hδ : 0 < δ) {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh : IsUnitBoundedLipschitz h)
    (x : EuclideanSpace ℝ (Fin k)) :
    |euclidPartialDerivList L
        (euclidRescaledMollifier k δ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x| ≤
      δ * (δ⁻¹) ^ L.length * ∫ u, |euclidPartialDerivList L (euclidNormedMollifier k) u| := by
  cases L with
  | nil => simp at hL
  | cons d L' =>
    set ψ := euclidPartialDerivList (d :: L') (euclidRescaledMollifier k δ)
    have hcφ : HasCompactSupport (euclidRescaledMollifier k δ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
        ((support_euclidRescaledMollifier_subset k hδ).trans Metric.ball_subset_closedBall)
    have hφ : ContDiff ℝ ∞ (euclidRescaledMollifier k δ) :=
      contDiff_const.mul (((euclidUnitBump k).contDiff_normed).comp (contDiff_id.const_smul δ⁻¹))
    have hconv := congr_fun (euclidPartialDerivList_conv_left (d :: L') hcφ hφ
      hh.continuous.locallyIntegrable) x
    have hψ_supp : HasCompactSupport ψ := hasCompactSupport_euclidPartialDerivList (d :: L') hcφ
    have hψ_cont : Continuous ψ := (contDiff_euclidPartialDerivList (d :: L') hφ).continuous
    have hψ_zero : ∫ y, ψ y = 0 := by
      have hc1 := congr_fun (euclidCoordDeriv_conv_left d
        (hasCompactSupport_euclidPartialDerivList L' hcφ)
        (contDiff_euclidPartialDerivList L' hφ) (locallyIntegrable_const (1 : ℝ))) 0
      rw [(by ext z; simp [convolution_def] :
        (euclidPartialDerivList L' (euclidRescaledMollifier k δ)
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun _ : EuclideanSpace ℝ (Fin k) ↦ (1 : ℝ)) =
          fun _ ↦ ∫ y, euclidPartialDerivList L' (euclidRescaledMollifier k δ) y)] at hc1
      simpa [convolution_def, ψ, euclidPartialDerivList, euclidCoordDeriv] using hc1.symm
    have hint1 : Integrable (fun y ↦ ψ y * h (x - y)) volume :=
      (hψ_cont.mul (hh.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hψ_supp.mul_right
    have hint2 : Integrable (fun y ↦ ψ y * h x) volume :=
      (hψ_cont.integrable_of_hasCompactSupport hψ_supp).mul_const (h x)
    have hsub_eq : (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x =
        ∫ y, ψ y * (h (x - y) - h x) := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← sub_zero (∫ y, ψ y * h (x - y)),
        ← (by rw [integral_mul_const, hψ_zero, zero_mul] : ∫ y, ψ y * h x = 0),
        ← integral_sub hint1 hint2]
      exact integral_congr_ae (.of_forall fun _ ↦ by ring)
    rw [hconv, hsub_eq]
    calc |∫ y, ψ y * (h (x - y) - h x)|
      _ ≤ ∫ y, |ψ y * (h (x - y) - h x)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, |ψ y| * δ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
            ((hψ_cont.abs.integrable_of_hasCompactSupport hψ_supp.abs).mul_const δ)
            (.of_forall fun y ↦ ?_)
          dsimp only; by_cases hy : δ < ‖y‖
          · rw [show ψ y = 0 from
              euclidPartialDerivList_rescaled_eq_zero_of_lt_norm k (d :: L') hδ hy]; simp
          · have hd := hh.abs_sub_le (x - y) x
            rw [sub_sub_cancel_left, norm_neg] at hd
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd.trans (not_lt.mp hy)) (abs_nonneg _)
      _ = δ * (δ⁻¹) ^ (d :: L').length *
            ∫ u, |euclidPartialDerivList (d :: L') (euclidNormedMollifier k) u| := by
          rw [integral_mul_const δ _,
            integral_abs_euclidPartialDerivList_rescaled k (d :: L') hδ]; ring

/-- **Quantitative `C_b^5` Euclidean mollification** of unit bounded-Lipschitz observables. -/
theorem exists_mollifier_approx_of_isUnitBoundedLipschitz (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {h : EuclideanSpace ℝ (Fin k) → ℝ}, IsUnitBoundedLipschitz h →
      ∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) 1 →
        ∃ G : EuclideanSpace ℝ (Fin k) → ℝ,
          ContDiff ℝ 5 G ∧
          (∀ x, |G x| ≤ 1) ∧
          (∀ x, |G x - h x| ≤ δ) ∧
          (∀ α : MultiIndex k, 1 ≤ α.degree → α.degree ≤ 5 →
            ∀ x, |euclidPartialDeriv α G x| ≤ M * δ ^ (-4 : ℝ)) := by
  let S : ℝ := ∑ m ∈ Finset.Icc 1 5,
    ∑ v : Fin m → Fin k, ∫ u, |euclidPartialDerivList (List.ofFn v) (euclidNormedMollifier k) u|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨S + 1, by linarith, fun {h} hh {δ} hδ ↦ ?_⟩
  have hδ_pos : 0 < δ := hδ.1; have hδ_le : δ ≤ 1 := hδ.2.le
  set φ := euclidRescaledMollifier k δ
  have hcφ : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 δ)
      ((support_euclidRescaledMollifier_subset k hδ_pos).trans Metric.ball_subset_closedBall)
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_const.mul (((euclidUnitBump k).contDiff_normed).comp (contDiff_id.const_smul δ⁻¹))
  have hφ_nn (y : EuclideanSpace ℝ (Fin k)) : 0 ≤ φ y :=
    mul_nonneg (abs_nonneg _) ((euclidUnitBump k).nonneg_normed _)
  have hφ_int : ∫ u, φ u = 1 := integral_euclidRescaledMollifier k hδ_pos
  refine ⟨φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h,
    (hcφ.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hφ
      hh.continuous.locallyIntegrable).of_le (by simp),
    fun x ↦ ?_, fun x ↦ ?_, fun α h1 h5 x ↦ ?_⟩
  · simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ abs_nonneg _) (hφ.continuous.integrable_of_hasCompactSupport hcφ)
      (.of_forall fun y ↦ ?_)).trans_eq hφ_int)
    dsimp only; rw [abs_mul, abs_of_nonneg (hφ_nn y)]
    exact mul_le_of_le_one_right (hφ_nn y) (hh.abs_le_one (x - y))
  · simpa [Real.dist_eq] using dist_convolution_le hδ_pos.le
      (support_euclidRescaledMollifier_subset k hδ_pos) hφ_nn hφ_int
      hh.continuous.aestronglyMeasurable fun y hy ↦ by
        rw [Real.dist_eq]
        exact (hh.abs_sub_le y x).trans (by simpa [Metric.mem_ball, dist_eq_norm] using hy.le)
  · let L := multiIndexToList α
    have hlen1 : 1 ≤ L.length := by rwa [length_multiIndexToList]
    have hlen5 : L.length ≤ 5 := by rwa [length_multiIndexToList]
    let v : Fin L.length → Fin k := fun i ↦ L[i.1]
    have hv : List.ofFn v = L :=
      List.ext_getElem (by rw [List.length_ofFn]) fun _ _ _ ↦ List.getElem_ofFn ..
    have hnn {m : ℕ} (w : Fin m → Fin k) :
        0 ≤ ∫ u, |euclidPartialDerivList (List.ofFn w) (euclidNormedMollifier k) u| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    have hsum : ∫ u, |euclidPartialDerivList L (euclidNormedMollifier k) u| ≤ S + 1 := by
      have hleS : ∫ u, |euclidPartialDerivList L (euclidNormedMollifier k) u| ≤ S := hv ▸
        (Finset.single_le_sum (f := fun w : Fin L.length → Fin k ↦
            ∫ u, |euclidPartialDerivList (List.ofFn w) (euclidNormedMollifier k) u|)
            (fun w _ ↦ hnn w) (Finset.mem_univ v)).trans
          (Finset.single_le_sum (f := fun m ↦ ∑ w : Fin m → Fin k,
            ∫ u, |euclidPartialDerivList (List.ofFn w) (euclidNormedMollifier k) u|)
            (fun m _ ↦ Finset.sum_nonneg fun w _ ↦ hnn w) (Finset.mem_Icc.mpr ⟨hlen1, hlen5⟩))
      linarith
    have hpow : δ * (δ⁻¹) ^ L.length ≤ δ ^ (-4 : ℝ) :=
      (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ((one_le_inv₀ hδ_pos).mpr hδ_le) hlen5) hδ_pos.le).trans_eq
        (by rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg hδ_pos.le, Real.rpow_natCast]
            field_simp [hδ_pos.ne'])
    change |euclidPartialDerivList L (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x| ≤ _
    exact (abs_euclidPartialDerivList_conv_le k L hlen1 hδ_pos hh x).trans
      ((mul_le_mul hpow hsum (integral_nonneg fun _ ↦ abs_nonneg _)
        (Real.rpow_nonneg hδ_pos.le (-4 : ℝ))).trans_eq (mul_comm _ _))

end BoundedLipschitzMollification

/-! ### Discrete Gauss--Hermite four-moment real Wigner ensemble -/

section GaussHermiteEnsemble

/-- Three-point discrete Gauss--Hermite off-diagonal probability law
`(2/3) δ_0 + (1/6) δ_{√3} + (1/6) δ_{-√3}` matching moments `1..4` of `N(0, 1)`. -/
def gaussHermiteOffDiagMeasure : Measure ℝ :=
  (2 / 3 : ENNReal) • Measure.dirac 0 +
    (1 / 6 : ENNReal) • Measure.dirac (Real.sqrt 3) +
    (1 / 6 : ENNReal) • Measure.dirac (-Real.sqrt 3)

/-- Definitional expansion of `ProbabilityTheory.gaussHermiteOffDiagMeasure`. -/
theorem gaussHermiteOffDiagMeasure_def :
    gaussHermiteOffDiagMeasure =
      (2 / 3 : ENNReal) • Measure.dirac 0 +
        (1 / 6 : ENNReal) • Measure.dirac (Real.sqrt 3) +
        (1 / 6 : ENNReal) • Measure.dirac (-Real.sqrt 3) := (rfl)

private lemma ennreal_two_div_three_eq : (2 / 3 : ENNReal) = ENNReal.ofReal (2 / 3) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]; simp

private lemma ennreal_one_div_six_eq : (1 / 6 : ENNReal) = ENNReal.ofReal (1 / 6) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 6)]; simp

private lemma ennreal_one_div_two_eq : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; simp

/-- `gaussHermiteOffDiagMeasure` is a probability measure. -/
instance isProbabilityMeasure_gaussHermiteOffDiagMeasure :
    IsProbabilityMeasure gaussHermiteOffDiagMeasure := by
  refine ⟨?_⟩
  simp only [gaussHermiteOffDiagMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, ennreal_two_div_three_eq, ennreal_one_div_six_eq]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num

/-- Every function on `ℝ` valued in a normed additive group is integrable under
`gaussHermiteOffDiagMeasure`. -/
theorem integrable_gaussHermiteOffDiagMeasure {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) : Integrable f gaussHermiteOffDiagMeasure := by
  have h1 : (2 / 3 : ENNReal) ≠ ⊤ := ennreal_two_div_three_eq ▸ ENNReal.ofReal_ne_top
  have h2 : (1 / 6 : ENNReal) ≠ ⊤ := ennreal_one_div_six_eq ▸ ENNReal.ofReal_ne_top
  rw [gaussHermiteOffDiagMeasure_def]
  exact (((integrable_dirac (by simp)).smul_measure h1).add_measure
    ((integrable_dirac (by simp)).smul_measure h2)).add_measure
    ((integrable_dirac (by simp)).smul_measure h2)

/-- Closed-form Bochner expectation under `gaussHermiteOffDiagMeasure`. -/
@[simp] theorem integral_gaussHermiteOffDiagMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂gaussHermiteOffDiagMeasure =
      (2 / 3 : ℝ) • f 0 + (1 / 6 : ℝ) • f (Real.sqrt 3) + (1 / 6 : ℝ) • f (-Real.sqrt 3) := by
  have h1 : (2 / 3 : ENNReal) ≠ ⊤ := ennreal_two_div_three_eq ▸ ENNReal.ofReal_ne_top
  have h2 : (1 / 6 : ENNReal) ≠ ⊤ := ennreal_one_div_six_eq ▸ ENNReal.ofReal_ne_top
  rw [gaussHermiteOffDiagMeasure_def,
    integral_add_measure
      (((integrable_dirac (by simp)).smul_measure h1).add_measure
        ((integrable_dirac (by simp)).smul_measure h2))
      ((integrable_dirac (by simp)).smul_measure h2),
    integral_add_measure
      ((integrable_dirac (by simp)).smul_measure h1)
      ((integrable_dirac (by simp)).smul_measure h2),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ennreal_two_div_three_eq, ennreal_one_div_six_eq,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

/-- First moment of `gaussHermiteOffDiagMeasure` vanishes. -/
theorem integral_pow_gaussHermiteOffDiagMeasure_one :
    ∫ x : ℝ, x ^ 1 ∂gaussHermiteOffDiagMeasure = 0 := by simp

/-- Second moment of `gaussHermiteOffDiagMeasure` equals `1`. -/
theorem integral_pow_gaussHermiteOffDiagMeasure_two :
    ∫ x : ℝ, x ^ 2 ∂gaussHermiteOffDiagMeasure = 1 := by
  simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

/-- Third moment of `gaussHermiteOffDiagMeasure` vanishes. -/
theorem integral_pow_gaussHermiteOffDiagMeasure_three :
    ∫ x : ℝ, x ^ 3 ∂gaussHermiteOffDiagMeasure = 0 := by simp; ring

/-- Fourth moment of `gaussHermiteOffDiagMeasure` equals `3`. -/
theorem integral_pow_gaussHermiteOffDiagMeasure_four :
    ∫ x : ℝ, x ^ 4 ∂gaussHermiteOffDiagMeasure = 3 := by
  have hs : Real.sqrt 3 ^ 4 = 9 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hm : (-Real.sqrt 3) ^ 4 = Real.sqrt 3 ^ 4 := by ring
  simp [hm, hs]; norm_num

/-- `gaussHermiteOffDiagMeasure` matches `gaussianReal 0 1` in all moments `p ≤ 4`. -/
theorem integral_pow_gaussHermiteOffDiagMeasure_eq_gaussianReal {p : ℕ} (hp : p ≤ 4) :
    ∫ x : ℝ, x ^ p ∂gaussHermiteOffDiagMeasure = ∫ x : ℝ, x ^ p ∂gaussianReal 0 1 := by
  interval_cases p
  · simp
  · rw [integral_pow_gaussHermiteOffDiagMeasure_one]; simp [integral_id_gaussianReal]
  · rw [integral_pow_gaussHermiteOffDiagMeasure_two, integral_sq_gaussianReal]; simp
  · rw [integral_pow_gaussHermiteOffDiagMeasure_three]
    simpa [centralMoment, integral_id_gaussianReal] using
      (centralMoment_id_two_mul_add_one_gaussianReal 0 1 1).symm
  · rw [integral_pow_gaussHermiteOffDiagMeasure_four]
    simpa using (integral_sub_pow_four_gaussianReal 0 1).symm

/-- `gaussHermiteOffDiagMeasure` is a.s. bounded by `√3`, hence satisfies `HasSubexpTail`. -/
theorem hasSubexpTail_gaussHermiteOffDiagMeasure :
    HasSubexpTail (fun x : ℝ ↦ (x : ℂ)) gaussHermiteOffDiagMeasure 1 (Real.exp (Real.sqrt 3)) := by
  have hm : MeasurableSet {x : ℝ | ¬ |x| ≤ Real.sqrt 3} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  simpa only [Real.rpow_one] using
    hasSubexpTail_of_ae_norm_le (P := gaussHermiteOffDiagMeasure) (M := Real.sqrt 3) (by
      rw [ae_iff, gaussHermiteOffDiagMeasure_def]
      simp only [add_apply, smul_apply, Complex.norm_real, Real.norm_eq_abs,
        Measure.dirac_apply' _ hm, Set.indicator_apply, Set.mem_ofPred_eq, abs_zero,
        Real.sqrt_nonneg, not_true_eq_false, ↓reduceIte, abs_of_nonneg (Real.sqrt_nonneg _),
        le_refl, abs_neg, smul_zero, add_zero]) zero_lt_one

/-- Two-point discrete Gauss--Hermite diagonal probability law
`(1/2) δ_{√2} + (1/2) δ_{-√2}` matching moments `1, 2` of `N(0, 2)`. -/
def gaussHermiteDiagMeasure : Measure ℝ :=
  (1 / 2 : ENNReal) • Measure.dirac (Real.sqrt 2) +
    (1 / 2 : ENNReal) • Measure.dirac (-Real.sqrt 2)

/-- Definitional expansion of `ProbabilityTheory.gaussHermiteDiagMeasure`. -/
theorem gaussHermiteDiagMeasure_def :
    gaussHermiteDiagMeasure =
      (1 / 2 : ENNReal) • Measure.dirac (Real.sqrt 2) +
        (1 / 2 : ENNReal) • Measure.dirac (-Real.sqrt 2) := (rfl)

/-- `gaussHermiteDiagMeasure` is a probability measure. -/
instance isProbabilityMeasure_gaussHermiteDiagMeasure :
    IsProbabilityMeasure gaussHermiteDiagMeasure := by
  refine ⟨?_⟩
  simp only [gaussHermiteDiagMeasure_def, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, ennreal_one_div_two_eq]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num

/-- Every function on `ℝ` valued in a normed additive group is integrable under
`gaussHermiteDiagMeasure`. -/
theorem integrable_gaussHermiteDiagMeasure {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) : Integrable f gaussHermiteDiagMeasure := by
  have h1 : (1 / 2 : ENNReal) ≠ ⊤ := ennreal_one_div_two_eq ▸ ENNReal.ofReal_ne_top
  rw [gaussHermiteDiagMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure h1).add_measure
    ((integrable_dirac (by simp)).smul_measure h1)

/-- Closed-form Bochner expectation under `gaussHermiteDiagMeasure`. -/
@[simp] theorem integral_gaussHermiteDiagMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂gaussHermiteDiagMeasure =
      (1 / 2 : ℝ) • f (Real.sqrt 2) + (1 / 2 : ℝ) • f (-Real.sqrt 2) := by
  have h1 : (1 / 2 : ENNReal) ≠ ⊤ := ennreal_one_div_two_eq ▸ ENNReal.ofReal_ne_top
  rw [gaussHermiteDiagMeasure_def,
    integral_add_measure ((integrable_dirac (by simp)).smul_measure h1)
      ((integrable_dirac (by simp)).smul_measure h1),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ennreal_one_div_two_eq, ENNReal.toReal_ofReal (by positivity)]

/-- First moment of `gaussHermiteDiagMeasure` vanishes. -/
theorem integral_pow_gaussHermiteDiagMeasure_one :
    ∫ x : ℝ, x ^ 1 ∂gaussHermiteDiagMeasure = 0 := by simp

/-- Second moment of `gaussHermiteDiagMeasure` equals `2`. -/
theorem integral_pow_gaussHermiteDiagMeasure_two :
    ∫ x : ℝ, x ^ 2 ∂gaussHermiteDiagMeasure = 2 := by
  simp [Real.sq_sqrt zero_le_two]; norm_num

/-- `gaussHermiteDiagMeasure` matches `gaussianReal 0 2` in all moments `p ≤ 2`. -/
theorem integral_pow_gaussHermiteDiagMeasure_eq_gaussianReal {p : ℕ} (hp : p ≤ 2) :
    ∫ x : ℝ, x ^ p ∂gaussHermiteDiagMeasure = ∫ x : ℝ, x ^ p ∂gaussianReal 0 2 := by
  interval_cases p
  · simp
  · rw [integral_pow_gaussHermiteDiagMeasure_one]; simp [integral_id_gaussianReal]
  · rw [integral_pow_gaussHermiteDiagMeasure_two, integral_sq_gaussianReal]; simp

/-- `gaussHermiteDiagMeasure` is a.s. bounded by `√2`, hence satisfies `HasSubexpTail`. -/
theorem hasSubexpTail_gaussHermiteDiagMeasure :
    HasSubexpTail (fun x : ℝ ↦ (x : ℂ)) gaussHermiteDiagMeasure 1 (Real.exp (Real.sqrt 2)) := by
  have hm : MeasurableSet {x : ℝ | ¬ |x| ≤ Real.sqrt 2} :=
    (measurableSet_le continuous_abs.measurable measurable_const).compl
  simpa only [Real.rpow_one] using
    hasSubexpTail_of_ae_norm_le (P := gaussHermiteDiagMeasure) (M := Real.sqrt 2) (by
      rw [ae_iff, gaussHermiteDiagMeasure_def]
      simp only [add_apply, smul_apply, Complex.norm_real, Real.norm_eq_abs,
        Measure.dirac_apply' _ hm, Set.indicator_apply, Set.mem_ofPred_eq,
        abs_of_nonneg (Real.sqrt_nonneg _), le_refl, not_true_eq_false, ↓reduceIte, abs_neg,
        smul_zero, add_zero]) zero_lt_one

/-- Product probability measure on `Fin N × Fin N → ℝ` assigning `gaussHermiteDiagMeasure` to
diagonal entries and `gaussHermiteOffDiagMeasure` to off-diagonal entries. -/
def gaussHermiteMatrixMeasure (N : ℕ) : Measure (Fin N × Fin N → ℝ) :=
  Measure.pi fun p : Fin N × Fin N ↦
    if p.1 = p.2 then gaussHermiteDiagMeasure else gaussHermiteOffDiagMeasure

/-- Definitional expansion of `ProbabilityTheory.gaussHermiteMatrixMeasure`. -/
theorem gaussHermiteMatrixMeasure_def (N : ℕ) :
    gaussHermiteMatrixMeasure N = Measure.pi fun p : Fin N × Fin N ↦
      if p.1 = p.2 then gaussHermiteDiagMeasure else gaussHermiteOffDiagMeasure := (rfl)

private instance isProbabilityMeasure_gaussHermiteCoord (N : ℕ) (p : Fin N × Fin N) :
    IsProbabilityMeasure
      (if p.1 = p.2 then gaussHermiteDiagMeasure else gaussHermiteOffDiagMeasure) := by
  split_ifs <;> infer_instance

/-- `gaussHermiteMatrixMeasure N` is a probability measure. -/
instance isProbabilityMeasure_gaussHermiteMatrixMeasure (N : ℕ) :
    IsProbabilityMeasure (gaussHermiteMatrixMeasure N) := by
  rw [gaussHermiteMatrixMeasure_def]; infer_instance

/-- Marginal law of each coordinate under `gaussHermiteMatrixMeasure N`. -/
theorem hasLaw_eval_gaussHermiteMatrixMeasure (N : ℕ) (p : Fin N × Fin N) :
    HasLaw (fun x : Fin N × Fin N → ℝ ↦ x p)
      (if p.1 = p.2 then gaussHermiteDiagMeasure else gaussHermiteOffDiagMeasure)
      (gaussHermiteMatrixMeasure N) :=
  (measurePreserving_eval
    (fun q : Fin N × Fin N ↦
      if q.1 = q.2 then gaussHermiteDiagMeasure else gaussHermiteOffDiagMeasure) p).hasLaw

/-- Coordinate projections under `gaussHermiteMatrixMeasure N` are mutually independent. -/
theorem iIndepFun_eval_gaussHermiteMatrixMeasure (N : ℕ) :
    iIndepFun (fun p : Fin N × Fin N ↦ fun x : Fin N × Fin N → ℝ ↦ x p)
      (gaussHermiteMatrixMeasure N) :=
  iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

/-- Discrete Gauss--Hermite real symmetric Wigner matrix
`H_{ij}(x) = N^{-1/2} x_{min(i,j), max(i,j)}` viewed in `Matrix (Fin N) (Fin N) ℂ`. -/
def gaussHermiteWignerMatrix (N : ℕ) (x : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    ((Real.sqrt N)⁻¹ : ℂ) * ((if i ≤ j then x (i, j) else x (j, i) : ℝ) : ℂ)

/-- Definitional expansion of `ProbabilityTheory.gaussHermiteWignerMatrix`. -/
theorem gaussHermiteWignerMatrix_def (N : ℕ) (x : Fin N × Fin N → ℝ) :
    gaussHermiteWignerMatrix N x = Matrix.of fun i j ↦
      ((Real.sqrt N)⁻¹ : ℂ) * ((if i ≤ j then x (i, j) else x (j, i) : ℝ) : ℂ) := (rfl)

/-- Entrywise evaluation of `ProbabilityTheory.gaussHermiteWignerMatrix`. -/
@[simp, grind =] theorem gaussHermiteWignerMatrix_apply (N : ℕ) (x : Fin N × Fin N → ℝ)
    (i j : Fin N) : gaussHermiteWignerMatrix N x i j =
      ((Real.sqrt N)⁻¹ : ℂ) * ((if i ≤ j then x (i, j) else x (j, i) : ℝ) : ℂ) := (rfl)

/-- Every realization of `gaussHermiteWignerMatrix N` is Hermitian. -/
theorem isHermitian_gaussHermiteWignerMatrix (N : ℕ) (x : Fin N × Fin N → ℝ) :
    (gaussHermiteWignerMatrix N x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, gaussHermiteWignerMatrix_apply, star_mul',
    Complex.star_def, Complex.conj_ofReal, map_inv₀]
  split_ifs with hji hij
  · rw [le_antisymm hji hij]
  · rfl
  · rfl
  · omega

/-- `gaussHermiteWignerMatrix N` belongs to the real symmetric (`β = 1`) symmetry class. -/
theorem isRealSymmetricEnsemble_gaussHermiteWignerMatrix (N : ℕ) :
    IsRealSymmetricEnsemble (gaussHermiteWignerMatrix N) := by
  rw [isRealSymmetricEnsemble_def]; intro x i j
  rw [gaussHermiteWignerMatrix_apply, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_im]

private lemma gaussHermiteWignerMatrix_coord (N : ℕ) (i j : Fin N) :
    ∃ a b : Fin N, a ≤ b ∧ (i = j ↔ a = b) ∧
      ∀ x : Fin N × Fin N → ℝ,
        gaussHermiteWignerMatrix N x i j = ((Real.sqrt N)⁻¹ : ℂ) * (x (a, b) : ℂ) := by
  by_cases hij : i ≤ j
  · exact ⟨i, j, hij, Iff.rfl, fun x ↦ by simp [hij]⟩
  · exact ⟨j, i, (lt_of_not_ge hij).le, eq_comm, fun x ↦ by simp [hij]⟩

private lemma integral_coord_pow_gaussHermiteMatrixMeasure (N : ℕ) (p : Fin N × Fin N) (m : ℕ) :
    ∫ x : Fin N × Fin N → ℝ, x p ^ m ∂gaussHermiteMatrixMeasure N =
      ∫ t : ℝ, t ^ m ∂(if p.1 = p.2 then gaussHermiteDiagMeasure else gaussHermiteOffDiagMeasure) :=
  (hasLaw_eval_gaussHermiteMatrixMeasure N p).integral_comp (f := fun t : ℝ ↦ t ^ m) (by fun_prop)

/-- Exact entrywise second moments of `gaussHermiteWignerMatrix N`: `2 / N` on the diagonal and
`1 / N` off the diagonal. -/
theorem integral_norm_sq_gaussHermiteWignerMatrix {N : ℕ} (i j : Fin N) :
    ∫ x, ‖gaussHermiteWignerMatrix N x i j‖ ^ 2 ∂gaussHermiteMatrixMeasure N =
      if i = j then 2 / (N : ℝ) else 1 / (N : ℝ) := by
  rcases gaussHermiteWignerMatrix_coord N i j with ⟨a, b, _, heq, hab⟩
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  simp_rw [hab, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hN_nn, sq_abs]
  rw [integral_const_mul, integral_coord_pow_gaussHermiteMatrixMeasure N (a, b) 2]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left (heq.mp hij), integral_pow_gaussHermiteDiagMeasure_two]; ring
  · rw [ite_eq_right hij, ite_eq_right (mt heq.mpr hij),
      integral_pow_gaussHermiteOffDiagMeasure_two]; ring

/-- **Discrete Gauss--Hermite is an asymptotic generalized Wigner matrix** with parameters
`(c₁, c₂, c₃) = (1, 2, 1)`. -/
theorem isAsymptoticWignerMatrix_gaussHermiteWignerMatrix (N : ℕ) (hN : 0 < N) :
    IsAsymptoticWignerMatrix (gaussHermiteWignerMatrix N) (gaussHermiteMatrixMeasure N) 1 2 1 := by
  rw [isAsymptoticWignerMatrix_def]
  have hmeas (i j : Fin N) : Measurable fun x ↦ gaussHermiteWignerMatrix N x i j := by
    rcases gaussHermiteWignerMatrix_coord N i j with ⟨a, b, _, _, hab⟩; simp_rw [hab]; fun_prop
  have hmem (i j : Fin N) :
      MemLp (fun x ↦ gaussHermiteWignerMatrix N x i j) 2 (gaussHermiteMatrixMeasure N) := by
    rcases gaussHermiteWignerMatrix_coord N i j with ⟨a, b, _, _, hab⟩; simp_rw [hab]
    have hcoord : MemLp (id : ℝ → ℝ) 2
        (if a = b then gaussHermiteDiagMeasure else gaussHermiteOffDiagMeasure) := by
      rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
      split_ifs
      · exact integrable_gaussHermiteDiagMeasure _
      · exact integrable_gaussHermiteOffDiagMeasure _
    exact (Complex.ofRealCLM.comp_memLp'
      ((hasLaw_eval_gaussHermiteMatrixMeasure N (a, b)).memLp hcoord)).const_mul _
  have hmean (i j : Fin N) :
      ∫ x, gaussHermiteWignerMatrix N x i j ∂gaussHermiteMatrixMeasure N = 0 := by
    rcases gaussHermiteWignerMatrix_coord N i j with ⟨a, b, _, _, hab⟩; simp_rw [hab]
    rw [integral_const_mul, integral_complex_ofReal,
      show ∫ x, x (a, b) ∂gaussHermiteMatrixMeasure N =
          ∫ x, x (a, b) ^ 1 ∂gaussHermiteMatrixMeasure N by simp,
      integral_coord_pow_gaussHermiteMatrixMeasure N (a, b) 1]
    split_ifs <;> [rw [integral_pow_gaussHermiteDiagMeasure_one];
      rw [integral_pow_gaussHermiteOffDiagMeasure_one]] <;> simp
  have hindep : iIndepFun (fun p : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦
      fun x ↦ gaussHermiteWignerMatrix N x p.1.1 p.1.2) (gaussHermiteMatrixMeasure N) :=
    (((iIndepFun_eval_gaussHermiteMatrixMeasure N).precomp
      (g := Subtype.val (p := fun ij : Fin N × Fin N ↦ ij.1 ≤ ij.2)) Subtype.val_injective).comp
      (fun _ (t : ℝ) ↦ ((Real.sqrt N)⁻¹ : ℂ) * (t : ℂ)) (fun _ ↦ by fun_prop)).congr
      fun p ↦ .of_forall fun x ↦ by simp [p.2]
  have hrow (i : Fin N) :
      |∑ j : Fin N, ∫ x, ‖gaussHermiteWignerMatrix N x i j‖ ^ 2 ∂gaussHermiteMatrixMeasure N - 1| ≤
        1 / (N : ℝ) := by
    simp_rw [integral_norm_sq_gaussHermiteWignerMatrix i _,
      show ∀ j : Fin N, (if i = j then 2 / (N : ℝ) else 1 / (N : ℝ)) =
        1 / (N : ℝ) + (if i = j then 1 / (N : ℝ) else 0) from fun _ ↦ by split_ifs <;> ring]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne'), add_sub_cancel_left,
      abs_of_nonneg (by positivity)]
  refine ⟨zero_lt_one, by norm_num, zero_le_one, isHermitian_gaussHermiteWignerMatrix N,
    hmeas, hindep, hmem, hmean, hrow,
    fun i j hij ↦ by rw [integral_norm_sq_gaussHermiteWignerMatrix i j, ite_eq_right hij],
    fun i j ↦ ?_⟩
  rw [integral_norm_sq_gaussHermiteWignerMatrix i j]
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg N)

/-- Uniform subexponential entry tail bound for `gaussHermiteWignerMatrix N` with
`(ϑ, B) = (1, exp (√3))`. -/
theorem hasSubexpTail_gaussHermiteWignerMatrix (N : ℕ) (hN : 0 < N) (i j : Fin N) :
    HasSubexpTail (fun x ↦ ((Real.sqrt N : ℝ) : ℂ) * gaussHermiteWignerMatrix N x i j)
      (gaussHermiteMatrixMeasure N) 1 (Real.exp (Real.sqrt 3)) := by
  rcases gaussHermiteWignerMatrix_coord N i j with ⟨a, b, _, _, hab⟩
  have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne')
  simp_rw [hab, ← mul_assoc, hsq, one_mul]
  rw [hasSubexpTail_def]
  refine ⟨zero_lt_one, Real.exp_pos _, fun t ht ↦ ?_⟩
  have hlaw := hasLaw_eval_gaussHermiteMatrixMeasure N (a, b)
  have hset : (gaussHermiteMatrixMeasure N).real {x | t ≤ ‖(x (a, b) : ℂ)‖} =
      (if a = b then gaussHermiteDiagMeasure else gaussHermiteOffDiagMeasure).real
        {u : ℝ | t ≤ ‖(u : ℂ)‖} := by
    rw [← hlaw.map_eq, map_measureReal_apply (measurable_pi_apply (a, b))
      (measurableSet_le measurable_const (by fun_prop))]; rfl
  rw [hset]; split_ifs
  · exact ((hasSubexpTail_def _ _ _ _).mp (hasSubexpTail_gaussHermiteDiagMeasure.of_le_const
      (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt (by norm_num))))).2.2 t ht
  · exact ((hasSubexpTail_def _ _ _ _).mp hasSubexpTail_gaussHermiteOffDiagMeasure).2.2 t ht

private lemma goe_scaled_offDiag_hasLaw {N : ℕ} (hN : 0 < N) {i j : Fin N} (hij : i ≠ j) :
    HasLaw (fun g ↦ (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N g i j).re)
      (gaussianReal 0 1) (gaussianMatrixMeasure N) := by
  have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne')
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · convert hasLaw_eval_gaussianMatrixMeasure N (i, j) using 1
    ext g; rw [gaussianEnsemble_apply_of_lt_of_eq_one g rfl hlt, ← mul_assoc, hsq, one_mul,
      Complex.ofReal_re]
  · convert hasLaw_eval_gaussianMatrixMeasure N (j, i) using 1
    ext g; rw [gaussianEnsemble_apply_of_gt_of_eq_one g rfl hgt, ← mul_assoc, hsq, one_mul,
      Complex.ofReal_re]

private lemma goe_scaled_diag_hasLaw {N : ℕ} (hN : 0 < N) (i : Fin N) :
    HasLaw (fun g ↦ (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N g i i).re)
      (gaussianReal 0 2) (gaussianMatrixMeasure N) := by
  have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne')
  have hlaw : HasLaw (fun g : Fin N × Fin N → ℝ ↦ Real.sqrt 2 * g (i, i))
      (gaussianReal 0 2) (gaussianMatrixMeasure N) := by
    convert gaussianReal_const_mul (hasLaw_eval_gaussianMatrixMeasure N (i, i)) (Real.sqrt 2)
      using 2
    · simp
    · rw [mul_one]; exact NNReal.eq (Real.sq_sqrt zero_le_two).symm
  convert hlaw using 1
  ext g; rw [gaussianEnsemble_apply_self_of_eq_one g rfl i, ← mul_assoc, hsq, one_mul,
    Complex.ofReal_re]

private lemma integral_pow_eq_ofReal_integral_re_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hreal : IsRealSymmetricEnsemble H)
    (i j : Fin N) (p : ℕ) :
    ∫ ω, (((Real.sqrt N : ℝ) : ℂ) * H ω i j) ^ p ∂P =
      ((∫ ω, (((Real.sqrt N : ℝ) : ℂ) * H ω i j).re ^ p ∂P : ℝ) : ℂ) := by
  have hpt (ω : Ω) : (((Real.sqrt N : ℝ) : ℂ) * H ω i j) ^ p =
      ((((((Real.sqrt N : ℝ) : ℂ) * H ω i j).re ^ p) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]; congr 1
    apply Complex.ext <;> simp [(isRealSymmetricEnsemble_def _).mp hreal ω i j]
  simp_rw [hpt, integral_complex_ofReal]

/-- Exact matching of real off-diagonal scaled moments through order `4` between
`gaussHermiteWignerMatrix N` and `GOE(N)`. -/
theorem integral_scaled_offDiag_re_pow_gaussHermiteWignerMatrix_eq_goe {N : ℕ} (hN : 0 < N)
    {i j : Fin N} (hij : i ≠ j) {p : ℕ} (hp : p ≤ 4) :
    ∫ x, (((Real.sqrt N : ℝ) : ℂ) * gaussHermiteWignerMatrix N x i j).re ^ p
        ∂gaussHermiteMatrixMeasure N =
      ∫ g, (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N g i j).re ^ p
        ∂gaussianMatrixMeasure N := by
  rcases gaussHermiteWignerMatrix_coord N i j with ⟨a, b, _, heq, hab⟩
  have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne')
  simp_rw [hab, ← mul_assoc, hsq, one_mul, Complex.ofReal_re]
  rw [integral_coord_pow_gaussHermiteMatrixMeasure N (a, b) p, ite_eq_right (mt heq.mpr hij),
    integral_pow_gaussHermiteOffDiagMeasure_eq_gaussianReal hp]
  exact ((goe_scaled_offDiag_hasLaw hN hij).integral_comp (f := fun t : ℝ ↦ t ^ p)
    (by fun_prop)).symm

/-- Exact matching of complex off-diagonal scaled moments through order `4` between
`gaussHermiteWignerMatrix N` and `GOE(N)`. -/
theorem integral_scaled_offDiag_pow_gaussHermiteWignerMatrix_eq_goe {N : ℕ} (hN : 0 < N)
    {i j : Fin N} (hij : i ≠ j) {p : ℕ} (hp : p ≤ 4) :
    ∫ x, (((Real.sqrt N : ℝ) : ℂ) * gaussHermiteWignerMatrix N x i j) ^ p
        ∂gaussHermiteMatrixMeasure N =
      ∫ g, (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N g i j) ^ p
        ∂gaussianMatrixMeasure N := by
  rw [integral_pow_eq_ofReal_integral_re_pow (isRealSymmetricEnsemble_gaussHermiteWignerMatrix N),
    integral_pow_eq_ofReal_integral_re_pow (isRealSymmetricEnsemble_gaussianEnsemble_one N),
    integral_scaled_offDiag_re_pow_gaussHermiteWignerMatrix_eq_goe hN hij hp]

/-- Exact matching of real diagonal scaled moments through order `2` between
`gaussHermiteWignerMatrix N` and `GOE(N)`. -/
theorem integral_scaled_diag_re_pow_gaussHermiteWignerMatrix_eq_goe {N : ℕ} (hN : 0 < N)
    (i : Fin N) {p : ℕ} (hp : p ≤ 2) :
    ∫ x, (((Real.sqrt N : ℝ) : ℂ) * gaussHermiteWignerMatrix N x i i).re ^ p
        ∂gaussHermiteMatrixMeasure N =
      ∫ g, (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N g i i).re ^ p
        ∂gaussianMatrixMeasure N := by
  have hsq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N)⁻¹ : ℂ) = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne')
  simp_rw [gaussHermiteWignerMatrix_apply, le_refl, ite_true, ← mul_assoc, hsq, one_mul,
    Complex.ofReal_re]
  rw [integral_coord_pow_gaussHermiteMatrixMeasure N (i, i) p, ite_eq_left rfl,
    integral_pow_gaussHermiteDiagMeasure_eq_gaussianReal hp]
  exact ((goe_scaled_diag_hasLaw hN i).integral_comp (f := fun t : ℝ ↦ t ^ p) (by fun_prop)).symm

/-- Exact matching of complex diagonal scaled moments through order `2` between
`gaussHermiteWignerMatrix N` and `GOE(N)`. -/
theorem integral_scaled_diag_pow_gaussHermiteWignerMatrix_eq_goe {N : ℕ} (hN : 0 < N)
    (i : Fin N) {p : ℕ} (hp : p ≤ 2) :
    ∫ x, (((Real.sqrt N : ℝ) : ℂ) * gaussHermiteWignerMatrix N x i i) ^ p
        ∂gaussHermiteMatrixMeasure N =
      ∫ g, (((Real.sqrt N : ℝ) : ℂ) * gaussianEnsemble 1 N g i i) ^ p
        ∂gaussianMatrixMeasure N := by
  rw [integral_pow_eq_ofReal_integral_re_pow (isRealSymmetricEnsemble_gaussHermiteWignerMatrix N),
    integral_pow_eq_ofReal_integral_re_pow (isRealSymmetricEnsemble_gaussianEnsemble_one N),
    integral_scaled_diag_re_pow_gaussHermiteWignerMatrix_eq_goe hN i hp]

end GaussHermiteEnsemble

end ProbabilityTheory
