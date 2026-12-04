module

public import PaperLib.Dynamics.NilfactorGowers.AnisoDyadicBox
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Anisotropic Gaussian Kernels and Operators on $\mathbb{R}^d$

This module defines the anisotropic Gaussian Fourier multipliers, spatial kernels, and averaging
operators `anisoGaussMult`, `anisoGaussKernel`, `anisoGaussAvg` (together with their
$\mathbb{Z}$-indexed extensions `anisoGaussMultZ`, `anisoGaussKernelZ`, `anisoGaussAvgZ`) and
anisotropic dilations `anisoDil`, and proves normalization, dilation covariance, $L^p$
contraction, and self-adjointness of both `anisoGaussAvgZ` and `anisoDyadicAvg`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace MeasureTheory.ContinuousPolyVar

/-! ### 1. Core Definitions -/

@[expose] public section

/-- Anisotropic dyadic scale $2^{k(j+1)}$ for any integer level $k \in \mathbb{Z}$. -/
noncomputable def anisoScaleZ {d : ℕ} (j : Fin d) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ (k * ((j.1 + 1 : ℕ) : ℤ))

/-- Anisotropic Gaussian Fourier multiplier at integer scale $k \in \mathbb{Z}$. -/
noncomputable def anisoGaussMultZ (d : ℕ) (k : ℤ) (ξ : Fin d → ℝ) : ℂ :=
  Real.exp (-Real.pi * ∑ j : Fin d, (anisoScaleZ j k * ξ j) ^ 2)

/-- Anisotropic Gaussian spatial kernel at integer scale $k \in \mathbb{Z}$. -/
noncomputable def anisoGaussKernelZ (d : ℕ) (k : ℤ) (y : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d,
    (2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) * Real.exp (-Real.pi * (y j / anisoScaleZ j k) ^ 2)

/-- Anisotropic Gaussian averaging operator at integer scale $k \in \mathbb{Z}$. -/
noncomputable def anisoGaussAvgZ (d : ℕ) (k : ℤ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  ∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f (x + y)

/-- Anisotropic Gaussian Fourier multiplier at dyadic scale $k \in \mathbb{N}$. -/
noncomputable def anisoGaussMult (d k : ℕ) (ξ : Fin d → ℝ) : ℂ :=
  Real.exp (-Real.pi * ∑ j : Fin d, ((2 : ℝ) ^ (k * (j.1 + 1)) * ξ j) ^ 2)

/-- Anisotropic Gaussian spatial kernel at dyadic scale $k \in \mathbb{N}$. -/
noncomputable def anisoGaussKernel (d k : ℕ) (y : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d,
    (2 : ℝ) ^ (-(k * (j.1 + 1) : ℤ)) *
      Real.exp (-Real.pi * (y j / (2 : ℝ) ^ (k * (j.1 + 1))) ^ 2)

/-- Anisotropic Gaussian averaging operator at dyadic scale $k \in \mathbb{N}$. -/
noncomputable def anisoGaussAvg (d k : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ y : Fin d → ℝ, (anisoGaussKernel d k y : ℂ) * f (x + y)

/-- Anisotropic dilation $(D_r x)_j = 2^{r(j+1)} x_j$ on $\mathbb{R}^d$. -/
noncomputable def anisoDil (d : ℕ) (r : ℤ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ anisoScaleZ j r * x j

theorem anisoScaleZ_def {d : ℕ} (j : Fin d) (k : ℤ) :
    anisoScaleZ j k = (2 : ℝ) ^ (k * ((j.1 + 1 : ℕ) : ℤ)) := rfl

theorem anisoGaussKernelZ_def (d : ℕ) (k : ℤ) (y : Fin d → ℝ) :
    anisoGaussKernelZ d k y =
      ∏ j : Fin d,
        (2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) *
          Real.exp (-Real.pi * (y j / anisoScaleZ j k) ^ 2) := rfl

theorem anisoGaussKernel_def (d k : ℕ) (y : Fin d → ℝ) :
    anisoGaussKernel d k y =
      ∏ j : Fin d,
        (2 : ℝ) ^ (-(k * (j.1 + 1) : ℤ)) *
          Real.exp (-Real.pi * (y j / (2 : ℝ) ^ (k * (j.1 + 1))) ^ 2) := rfl

theorem anisoGaussAvgZ_def (d : ℕ) (k : ℤ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    anisoGaussAvgZ d k f x = ∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f (x + y) := rfl

theorem anisoGaussAvg_def (d k : ℕ) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    anisoGaussAvg d k f x = ∫ y : Fin d → ℝ, (anisoGaussKernel d k y : ℂ) * f (x + y) := rfl

@[simp]
theorem anisoScaleZ_natCast {d : ℕ} (j : Fin d) (k : ℕ) :
    anisoScaleZ j (k : ℤ) = anisoScale j k := by
  simp only [anisoScaleZ, anisoScale_def]
  rw [← Nat.cast_mul, zpow_natCast, mul_comm]

@[simp]
theorem anisoScaleZ_zero {d : ℕ} (j : Fin d) : anisoScaleZ j 0 = 1 := by
  simp [anisoScaleZ]

@[simp]
theorem anisoGaussMult_eq_anisoGaussMultZ (d k : ℕ) (ξ : Fin d → ℝ) :
    anisoGaussMult d k ξ = anisoGaussMultZ d (k : ℤ) ξ := by
  simp only [anisoGaussMult, anisoGaussMultZ, anisoScaleZ_natCast, anisoScale_def]
  exact congrArg (fun r : ℝ ↦ (Real.exp (-Real.pi * r) : ℂ))
    (Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm k (j.1 + 1)])

@[simp]
theorem anisoGaussKernel_eq_anisoGaussKernelZ (d k : ℕ) (y : Fin d → ℝ) :
    anisoGaussKernel d k y = anisoGaussKernelZ d (k : ℤ) y := by
  simp only [anisoGaussKernel, anisoGaussKernelZ, anisoScaleZ_natCast, anisoScale_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_comm k (j.1 + 1)]; push_cast; rfl

@[simp]
theorem anisoGaussAvg_eq_anisoGaussAvgZ (d k : ℕ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    anisoGaussAvg d k f x = anisoGaussAvgZ d (k : ℤ) f x := by
  simp only [anisoGaussAvg, anisoGaussAvgZ, anisoGaussKernel_eq_anisoGaussKernelZ]

@[simp]
theorem anisoGaussAvgZ_zero (d : ℕ) (k : ℤ) (x : Fin d → ℝ) :
    anisoGaussAvgZ d k (0 : (Fin d → ℝ) → ℂ) x = 0 := by
  simp [anisoGaussAvgZ]

theorem anisoGaussAvg_zero (d k : ℕ) (x : Fin d → ℝ) :
    anisoGaussAvg d k (0 : (Fin d → ℝ) → ℂ) x = 0 := by
  simp [anisoGaussAvg]

@[simp]
theorem anisoGaussMultZ_zero (d : ℕ) (k : ℤ) :
    anisoGaussMultZ d k (0 : Fin d → ℝ) = 1 := by
  simp [anisoGaussMultZ]

theorem anisoGaussMult_zero (d k : ℕ) :
    anisoGaussMult d k (0 : Fin d → ℝ) = 1 := by
  simp [anisoGaussMult]

@[simp]
theorem anisoDil_zero (d : ℕ) (x : Fin d → ℝ) : anisoDil d 0 x = x := by
  ext j; simp [anisoDil]

end

/-! ### 2. Kernel Normalization, Dilation Covariance, Contraction, and Self-Adjointness -/

section KernelBasics

private lemma prod_zpow_two {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ (f i) = (2 : ℝ) ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num)]

public theorem anisoScaleZ_pos {d : ℕ} (j : Fin d) (k : ℤ) : 0 < anisoScaleZ j k :=
  zpow_pos (by norm_num) _

public theorem anisoScaleZ_add {d : ℕ} (j : Fin d) (k₁ k₂ : ℤ) :
    anisoScaleZ j (k₁ + k₂) = anisoScaleZ j k₁ * anisoScaleZ j k₂ := by
  simp only [anisoScaleZ, add_mul, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

public theorem anisoGaussKernelZ_nonneg (d : ℕ) (k : ℤ) (y : Fin d → ℝ) :
    0 ≤ anisoGaussKernelZ d k y :=
  Finset.prod_nonneg fun _ _ ↦ mul_nonneg (zpow_nonneg (by norm_num) _) (Real.exp_nonneg _)

public theorem anisoGaussKernelZ_neg (d : ℕ) (k : ℤ) (y : Fin d → ℝ) :
    anisoGaussKernelZ d k (-y) = anisoGaussKernelZ d k y := by
  simp only [anisoGaussKernelZ, Pi.neg_apply, neg_div, neg_sq]

public theorem continuous_anisoGaussKernelZ (d : ℕ) (k : ℤ) :
    Continuous (anisoGaussKernelZ d k) := by
  unfold anisoGaussKernelZ
  fun_prop

public theorem integral_gauss1D (s : ℝ) (hs : 0 < s) :
    ∫ t : ℝ, s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2) = 1 := by
  rw [integral_const_mul,
    Measure.integral_comp_div (fun u : ℝ ↦ Real.exp (-Real.pi * u ^ 2)) s,
    abs_of_pos hs, smul_eq_mul, integral_gaussian Real.pi,
    div_self Real.pi_ne_zero, Real.sqrt_one, mul_one, inv_mul_cancel₀ hs.ne']

public theorem integrable_gauss1D (s : ℝ) (hs : 0 < s) :
    Integrable (fun t : ℝ ↦ s⁻¹ * Real.exp (-Real.pi * (t / s) ^ 2)) volume := by
  have h1 : Integrable (fun t : ℝ ↦ Real.exp (-(Real.pi / s ^ 2) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  refine (h1.const_mul s⁻¹).congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  have harg : -(Real.pi / s ^ 2) * t ^ 2 = -Real.pi * (t / s) ^ 2 := by ring
  rw [harg]

public theorem integrable_anisoGaussKernelZ (d : ℕ) (k : ℤ) :
    Integrable (anisoGaussKernelZ d k) volume := by
  have hEq : anisoGaussKernelZ d k = fun y ↦ ∏ j : Fin d,
      (anisoScaleZ j k)⁻¹ * Real.exp (-Real.pi * (y j / anisoScaleZ j k) ^ 2) := by
    ext y; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [anisoScaleZ, zpow_neg]
  rw [hEq]
  exact MeasureTheory.Integrable.fintype_prod
    (f := fun (j : Fin d) (t : ℝ) ↦
      (anisoScaleZ j k)⁻¹ * Real.exp (-Real.pi * (t / anisoScaleZ j k) ^ 2))
    fun j ↦ integrable_gauss1D (anisoScaleZ j k) (anisoScaleZ_pos j k)

public theorem integral_anisoGaussKernelZ (d : ℕ) (k : ℤ) :
    ∫ y : Fin d → ℝ, anisoGaussKernelZ d k y = 1 := by
  have hEq : ∀ y : Fin d → ℝ, anisoGaussKernelZ d k y = ∏ j : Fin d,
      (anisoScaleZ j k)⁻¹ * Real.exp (-Real.pi * (y j / anisoScaleZ j k) ^ 2) := fun y ↦
    Finset.prod_congr rfl fun j _ ↦ by rw [anisoScaleZ, zpow_neg]
  simp_rw [hEq]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun (j : Fin d) (t : ℝ) ↦
      (anisoScaleZ j k)⁻¹ * Real.exp (-Real.pi * (t / anisoScaleZ j k) ^ 2))]
  exact Finset.prod_eq_one fun j _ ↦ integral_gauss1D (anisoScaleZ j k) (anisoScaleZ_pos j k)

public theorem lintegral_enorm_anisoGaussKernelZ (d : ℕ) (k : ℤ) :
    ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ = 1 := by
  have h1 : ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ =
      ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (anisoGaussKernelZ d k y) :=
    lintegral_congr fun y ↦ by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d k y)]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrable_anisoGaussKernelZ d k)
    (ae_of_all _ (anisoGaussKernelZ_nonneg d k)), integral_anisoGaussKernelZ, ENNReal.ofReal_one]

/-- Pushforward of Lebesgue measure under `anisoDil d r`. -/
public theorem map_volume_anisoDil (d : ℕ) (r : ℤ) :
    Measure.map (anisoDil d r) volume =
      ENNReal.ofReal ((2 : ℝ) ^ (-(r * (anisoDim d : ℤ)))) •
        (volume : Measure (Fin d → ℝ)) := by
  have hmeas : Measurable (anisoDil d r) := by unfold anisoDil; fun_prop
  have hpi : Measure.map (anisoDil d r)
        (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(r * (anisoDim d : ℤ)))) •
        Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := by
    have hscaled : ENNReal.ofReal ((2 : ℝ) ^ (r * (anisoDim d : ℤ))) •
        Measure.map (anisoDil d r) (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) =
        Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
      have hpre : anisoDil d r ⁻¹' Set.univ.pi s =
          Set.univ.pi fun j : Fin d ↦ (anisoScaleZ j r * ·) ⁻¹' s j := by
        ext x; simp [anisoDil]
      rw [hpre, Measure.pi_pi]
      have hvol : ∀ j : Fin d,
          volume ((anisoScaleZ j r * ·) ⁻¹' s j) =
            ENNReal.ofReal (anisoScaleZ j r)⁻¹ * volume (s j) := fun j ↦ by
        rw [Real.volume_preimage_mul_left (anisoScaleZ_pos j r).ne',
          abs_of_pos (inv_pos.mpr (anisoScaleZ_pos j r))]
      simp_rw [hvol, Finset.prod_mul_distrib]
      rw [← mul_assoc]
      have hcancel : ENNReal.ofReal ((2 : ℝ) ^ (r * (anisoDim d : ℤ))) *
          ∏ j : Fin d, ENNReal.ofReal (anisoScaleZ j r)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ inv_nonneg.mpr (anisoScaleZ_pos j r).le,
          ← ENNReal.ofReal_mul (zpow_nonneg zero_le_two _)]
        simp only [anisoScaleZ, ← zpow_neg]
        rw [prod_zpow_two, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have hexp : r * (anisoDim d : ℤ) + ∑ j : Fin d, -(r * ((j.1 + 1 : ℕ) : ℤ)) = 0 := by
          rw [anisoDim_def, Nat.cast_sum, Finset.mul_sum, Finset.sum_neg_distrib, add_neg_cancel]
        rw [hexp, zpow_zero, ENNReal.ofReal_one]
      rw [hcancel, one_mul]
    calc Measure.map (anisoDil d r) (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
        = (ENNReal.ofReal ((2 : ℝ) ^ (-(r * (anisoDim d : ℤ)))) *
            ENNReal.ofReal ((2 : ℝ) ^ (r * (anisoDim d : ℤ)))) •
            Measure.map (anisoDil d r) (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
          rw [← ENNReal.ofReal_mul (zpow_nonneg zero_le_two _),
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero,
            ENNReal.ofReal_one, one_smul]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(r * (anisoDim d : ℤ)))) •
            Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) := by
          rw [mul_smul, hscaled]
  simpa only [volume_pi] using hpi

public theorem lintegral_comp_anisoDil (d : ℕ) (r : ℤ) {g : (Fin d → ℝ) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ x : Fin d → ℝ, g (anisoDil d r x) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(r * (anisoDim d : ℤ)))) * ∫⁻ y : Fin d → ℝ, g y := by
  have hmeas : Measurable (anisoDil d r) := by unfold anisoDil; fun_prop
  rw [← lintegral_map hg hmeas, map_volume_anisoDil, lintegral_smul_measure, smul_eq_mul]

public theorem integral_comp_anisoDil (d : ℕ) (r : ℤ) (g : (Fin d → ℝ) → ℂ) :
    ∫ x : Fin d → ℝ, g (anisoDil d r x) =
      ((2 : ℝ) ^ (-(r * (anisoDim d : ℤ))) : ℝ) • ∫ y : Fin d → ℝ, g y := by
  have hmeas : Measurable (anisoDil d r) := by unfold anisoDil; fun_prop
  have hmeas_inv : Measurable (anisoDil d (-r)) := by unfold anisoDil; fun_prop
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    { toFun := anisoDil d r
      invFun := anisoDil d (-r)
      left_inv := fun x ↦ by
        ext j; simp only [anisoDil, ← mul_assoc, ← anisoScaleZ_add, neg_add_cancel,
          anisoScaleZ_zero, one_mul]
      right_inv := fun x ↦ by
        ext j; simp only [anisoDil, ← mul_assoc, ← anisoScaleZ_add, add_neg_cancel,
          anisoScaleZ_zero, one_mul]
      measurable_toFun := hmeas
      measurable_invFun := hmeas_inv }
  change ∫ x : Fin d → ℝ, g (e x) = _
  rw [← e.measurableEmbedding.integral_map, show ⇑e = anisoDil d r from rfl,
    map_volume_anisoDil, integral_smul_measure,
    ENNReal.toReal_ofReal (zpow_nonneg (by norm_num) _)]

public theorem anisoGaussAvgZ_comp_anisoDil (d : ℕ) (k r : ℤ) (f : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) :
    anisoGaussAvgZ d (k + r) f (anisoDil d r x) =
      anisoGaussAvgZ d k (fun u ↦ f (anisoDil d r u)) x := by
  unfold anisoGaussAvgZ
  have hker : ∀ u : Fin d → ℝ,
      (2 : ℝ) ^ (r * (anisoDim d : ℤ)) * anisoGaussKernelZ d (k + r) (anisoDil d r u) =
        anisoGaussKernelZ d k u := fun u ↦ by
    unfold anisoGaussKernelZ anisoDil
    have hpow : (2 : ℝ) ^ (r * (anisoDim d : ℤ)) =
        ∏ j : Fin d, (2 : ℝ) ^ (r * ((j.1 + 1 : ℕ) : ℤ)) := by
      rw [prod_zpow_two, anisoDim_def, Nat.cast_sum, Finset.mul_sum]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hdiv : anisoScaleZ j r * u j / anisoScaleZ j (k + r) = u j / anisoScaleZ j k := by
      rw [anisoScaleZ_add, mul_comm (anisoScaleZ j k),
        mul_div_mul_left _ _ (anisoScaleZ_pos j r).ne']
    rw [hdiv, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 2; ring
  have hadd : ∀ u : Fin d → ℝ, anisoDil d r x + anisoDil d r u = anisoDil d r (x + u) :=
    fun u ↦ by ext j; simp only [anisoDil, Pi.add_apply, mul_add]
  have hchg := integral_comp_anisoDil d r
    (fun y ↦ (anisoGaussKernelZ d (k + r) y : ℂ) * f (anisoDil d r x + y))
  have h1 : ∫ y : Fin d → ℝ, (anisoGaussKernelZ d (k + r) y : ℂ) * f (anisoDil d r x + y) =
      ((2 : ℝ) ^ (r * (anisoDim d : ℤ)) : ℝ) •
        ∫ u : Fin d → ℝ,
          (anisoGaussKernelZ d (k + r) (anisoDil d r u) : ℂ) * f (anisoDil d r (x + u)) := by
    simp_rw [← hadd]
    rw [hchg, smul_smul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero,
      one_smul]
  rw [h1, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hker u]

public theorem measurable_anisoGaussAvgZ (d : ℕ) (k : ℤ) {f : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) : Measurable (anisoGaussAvgZ d k f) := by
  have hprod : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (anisoGaussKernelZ d k p.2 : ℂ) * f (p.1 + p.2) :=
    ((Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d k)).measurable.comp
      measurable_snd).mul (hf.comp (measurable_fst.add measurable_snd))
  exact hprod.stronglyMeasurable.integral_prod_right.measurable

public theorem measurable_anisoGaussAvg (d k : ℕ) {f : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) : Measurable (anisoGaussAvg d k f) := by
  have hEq : anisoGaussAvg d k f = anisoGaussAvgZ d (k : ℤ) f :=
    funext (anisoGaussAvg_eq_anisoGaussAvgZ d k f)
  rw [hEq]
  exact measurable_anisoGaussAvgZ d (k : ℤ) hf

public theorem lintegral_enorm_anisoGaussAvgZ_rpow_le (d : ℕ) (k : ℤ) {p : ℝ} (hp : 1 ≤ p)
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) :
    ∫⁻ x : Fin d → ℝ, ‖anisoGaussAvgZ d k f x‖ₑ ^ p ≤
      ∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ x : Fin d → ℝ,
      ‖anisoGaussAvgZ d k f x‖ₑ ≤
        ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * ‖f (x + y)‖ₑ := fun x ↦ by
    calc ‖anisoGaussAvgZ d k f x‖ₑ
        ≤ ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ) * f (x + y)‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * ‖f (x + y)‖ₑ :=
          lintegral_congr fun y ↦ eNorm_mul _ _
  have hmeas_prod : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ‖(anisoGaussKernelZ d k z.2 : ℂ)‖ₑ * ‖f (z.1 + z.2)‖ₑ :=
    ((Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d k)).measurable.eNorm.comp
      measurable_snd).mul (hf.eNorm.comp (measurable_fst.add measurable_snd))
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure (Fin d → ℝ)))
    (ν := (volume : Measure (Fin d → ℝ)))
    (f := fun x y ↦ ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * ‖f (x + y)‖ₑ)
    hmeas_prod.aemeasurable hp
  have hrhs : ∫⁻ y : Fin d → ℝ, (∫⁻ x : Fin d → ℝ,
      (‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * ‖f (x + y)‖ₑ) ^ p) ^ (1 / p) =
      (∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p) ^ (1 / p) := by
    have hinner : ∀ y : Fin d → ℝ,
        (∫⁻ x : Fin d → ℝ, (‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * ‖f (x + y)‖ₑ) ^ p) ^ (1 / p) =
          ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * (∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p) ^ (1 / p) :=
      fun y ↦ by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_ne_top),
          lintegral_add_right_eq_self (fun x ↦ ‖f x‖ₑ ^ p) y,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    simp_rw [hinner]
    have hKm : Measurable fun y : Fin d → ℝ ↦ ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ :=
      (Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d k)).measurable.eNorm
    rw [lintegral_mul_const _ hKm, lintegral_enorm_anisoGaussKernelZ, one_mul]
  rw [hrhs] at hmink
  have h1 : (∫⁻ x : Fin d → ℝ, ‖anisoGaussAvgZ d k f x‖ₑ ^ p) ^ (1 / p) ≤
      (∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p) ^ (1 / p) :=
    (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hp0.le)
      (one_div_pos.mpr hp0).le).trans hmink
  have h2 := ENNReal.rpow_le_rpow h1 hp0.le
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at h2

public theorem eLpNorm_anisoGaussAvgZ_le (d : ℕ) (k : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hpt : p ≠ ⊤) {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) :
    eLpNorm (anisoGaussAvgZ d k f) p volume ≤ eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
  rw [eLpNorm_eq_eLpNorm' hp0 hpt (measurable_anisoGaussAvgZ d k hf).aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp0 hpt hf.aestronglyMeasurable]
  simp only [eLpNorm', one_div]
  exact ENNReal.rpow_le_rpow (lintegral_enorm_anisoGaussAvgZ_rpow_le d k hpr hf) (by positivity)

public theorem integrable_anisoGaussKernelZ_mul_shift_ae (d : ℕ) (k : ℤ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) {f : (Fin d → ℝ) → ℂ} (hf : Measurable f)
    (hfLp : MemLp f p volume) :
    ∀ᵐ x : Fin d → ℝ ∂volume,
      Integrable (fun y : Fin d → ℝ ↦ (anisoGaussKernelZ d k y : ℂ) * f (x + y)) volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
  have hpr0 : 0 < p.toReal := by linarith
  have hfin : ∫⁻ x : Fin d → ℝ,
      (∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ) * f (x + y)‖ₑ) ^ p.toReal < ⊤ := by
    have hmeas_prod : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ‖(anisoGaussKernelZ d k z.2 : ℂ)‖ₑ * ‖f (z.1 + z.2)‖ₑ :=
      ((Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d k)).measurable.eNorm.comp
        measurable_snd).mul (hf.eNorm.comp (measurable_fst.add measurable_snd))
    have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := (volume : Measure (Fin d → ℝ)))
      (ν := (volume : Measure (Fin d → ℝ)))
      (f := fun x y ↦ ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * ‖f (x + y)‖ₑ)
      hmeas_prod.aemeasurable hpr
    have hrhs : ∫⁻ y : Fin d → ℝ, (∫⁻ x : Fin d → ℝ,
        (‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * ‖f (x + y)‖ₑ) ^ p.toReal) ^ (1 / p.toReal) =
        (∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
      have hinner : ∀ y : Fin d → ℝ,
          (∫⁻ x : Fin d → ℝ,
            (‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * ‖f (x + y)‖ₑ) ^ p.toReal) ^ (1 / p.toReal) =
            ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * (∫⁻ x : Fin d → ℝ, ‖f x‖ₑ ^ p.toReal) ^
              (1 / p.toReal) := fun y ↦ by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpr0.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr0.le eNorm_ne_top),
          lintegral_add_right_eq_self (fun x ↦ ‖f x‖ₑ ^ p.toReal) y,
          ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hpr0).le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]
      simp_rw [hinner]
      have hKm : Measurable fun y : Fin d → ℝ ↦ ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ :=
        (Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d k)).measurable.eNorm
      rw [lintegral_mul_const _ hKm, lintegral_enorm_anisoGaussKernelZ, one_mul]
    rw [hrhs] at hmink
    have hlt := hfLp.eLpNorm_lt_top
    rw [eLpNorm_eq_eLpNorm' hp0 hpt hf.aestronglyMeasurable] at hlt
    simp only [eLpNorm'] at hlt
    have h1 := hmink.trans_lt hlt
    have h2 : (∫⁻ x : Fin d → ℝ,
        (∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ) * f (x + y)‖ₑ) ^ p.toReal) ^
        (1 / p.toReal) < ⊤ := by
      simpa only [eNorm_mul] using h1
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpr0)).mp h2
  filter_upwards [ae_lt_top' ((Measurable.lintegral_prod_right'
    (((Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d k)).measurable.comp
      measurable_snd).mul (hf.comp (measurable_fst.add measurable_snd))).eNorm).pow_const
    p.toReal).aemeasurable hfin.ne] with x hx
  refine ⟨(((Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d k)).measurable).mul
    (hf.comp (measurable_const.add measurable_id))).aestronglyMeasurable, ?_⟩
  exact (ENNReal.rpow_lt_top_iff_of_pos hpr0).mp hx

public theorem anisoGaussAvgZ_add_ae (d : ℕ) (k : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {f₁ f₂ : (Fin d → ℝ) → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h1 : MemLp f₁ p volume) (h2 : MemLp f₂ p volume) :
    ∀ᵐ x : Fin d → ℝ ∂volume,
      anisoGaussAvgZ d k (f₁ + f₂) x = anisoGaussAvgZ d k f₁ x + anisoGaussAvgZ d k f₂ x := by
  filter_upwards [integrable_anisoGaussKernelZ_mul_shift_ae d k hp hpt hf₁ h1,
    integrable_anisoGaussKernelZ_mul_shift_ae d k hp hpt hf₂ h2] with x hx1 hx2
  simp only [anisoGaussAvgZ, Pi.add_apply, mul_add]
  exact integral_add hx1 hx2

public theorem anisoGaussAvgZ_sub_ae (d : ℕ) (k : ℤ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {f₁ f₂ : (Fin d → ℝ) → ℂ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (h1 : MemLp f₁ p volume) (h2 : MemLp f₂ p volume) :
    ∀ᵐ x : Fin d → ℝ ∂volume,
      anisoGaussAvgZ d k (f₁ - f₂) x = anisoGaussAvgZ d k f₁ x - anisoGaussAvgZ d k f₂ x := by
  filter_upwards [integrable_anisoGaussKernelZ_mul_shift_ae d k hp hpt hf₁ h1,
    integrable_anisoGaussKernelZ_mul_shift_ae d k hp hpt hf₂ h2] with x hx1 hx2
  simp only [anisoGaussAvgZ, Pi.sub_apply, mul_sub]
  exact integral_sub hx1 hx2

public theorem anisoGaussAvgZ_add_of_integrable (d : ℕ) (k : ℤ) {f₁ f₂ : (Fin d → ℝ) → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (x : Fin d → ℝ) :
    anisoGaussAvgZ d k (f₁ + f₂) x = anisoGaussAvgZ d k f₁ x + anisoGaussAvgZ d k f₂ x := by
  have hKbd : ∀ y, ‖(anisoGaussKernelZ d k y : ℂ)‖ ≤ ∏ j : Fin d, (anisoScaleZ j k)⁻¹ :=
    fun y ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (anisoGaussKernelZ_nonneg d k y)]
      unfold anisoGaussKernelZ
      rw [Finset.prod_mul_distrib]
      have hscale : ∏ j : Fin d, (2 : ℝ) ^ (-(k * ((j.1 + 1 : ℕ) : ℤ))) =
          ∏ j : Fin d, (anisoScaleZ j k)⁻¹ :=
        Finset.prod_congr rfl fun j _ ↦ by rw [anisoScaleZ, zpow_neg]
      rw [hscale]
      refine mul_le_of_le_one_right
        (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (anisoScaleZ_pos j k).le) ?_
      rw [← Real.exp_sum, Real.exp_le_one_iff]
      exact Finset.sum_nonpos fun _ _ ↦
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)
  have hint : ∀ {f : (Fin d → ℝ) → ℂ}, Integrable f volume →
      Integrable (fun y : Fin d → ℝ ↦ (anisoGaussKernelZ d k y : ℂ) * f (x + y)) volume := by
    intro f hf
    have hsh : Integrable (fun y : Fin d → ℝ ↦ f (x + y)) volume :=
      (measurePreserving_add_left volume x).integrable_comp_emb
        (Homeomorph.addLeft x).measurableEmbedding |>.mpr hf
    refine Integrable.mono' (hsh.norm.const_mul (∏ j : Fin d, (anisoScaleZ j k)⁻¹))
      (((Complex.continuous_ofReal.comp
        (continuous_anisoGaussKernelZ d k)).aestronglyMeasurable).mul hsh.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hKbd y) (norm_nonneg _)
  simp only [anisoGaussAvgZ, Pi.add_apply, mul_add]
  exact integral_add (hint hf₁) (hint hf₂)

/-- Self-adjointness of `anisoGaussAvgZ` under Hölder pairing. -/
public theorem integral_anisoGaussAvgZ_mul (d : ℕ) (k : ℤ) {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {f g : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hfLp : MemLp f p volume)
    (hgLq : MemLp g q volume) :
    ∫ x : Fin d → ℝ, anisoGaussAvgZ d k f x * g x =
      ∫ x : Fin d → ℝ, f x * anisoGaussAvgZ d k g x := by
  have hint_prod : Integrable
      (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (anisoGaussKernelZ d k z.2 : ℂ) * f (z.1 + z.2) * g z.1)
      (volume.prod volume) := by
    have hmeas : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (anisoGaussKernelZ d k z.2 : ℂ) * f (z.1 + z.2) * g z.1 :=
      (((Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d k)).measurable.comp
        measurable_snd).mul (hf.comp (measurable_fst.add measurable_snd))).mul
        (hg.comp measurable_fst)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hmeas.eNorm.aemeasurable]
    have hinner : ∀ y : Fin d → ℝ,
        ∫⁻ x : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ) * f (x + y) * g x‖ₑ ≤
          ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * (eLpNorm f p volume * eLpNorm g q volume) :=
      fun y ↦ by
        have heq : ∀ x : Fin d → ℝ,
            ‖(anisoGaussKernelZ d k y : ℂ) * f (x + y) * g x‖ₑ =
              ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * (‖f (x + y)‖ₑ * ‖g x‖ₑ) := fun x ↦ by
          rw [eNorm_mul, eNorm_mul, mul_assoc]
        simp_rw [heq]
        rw [lintegral_const_mul' _ _ eNorm_ne_top]
        refine mul_le_mul_right ?_ _
        have hsh : eLpNorm (fun x ↦ f (x + y)) p volume = eLpNorm f p volume :=
          eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
            (measurePreserving_add_right volume y)
        have hhold := @eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos (Fin d → ℝ) _ volume p q 1
          (fun x ↦ ‖f (x + y)‖ₑ) (fun x ↦ ‖g x‖ₑ) zero_lt_one hpq
        have hfm : AEStronglyMeasurable (fun x ↦ f (x + y)) volume :=
          (hf.comp (measurable_id.add measurable_const)).aestronglyMeasurable
        have hfg_m : AEStronglyMeasurable ((fun x ↦ ‖f (x + y)‖ₑ) * fun x ↦ ‖g x‖ₑ) volume :=
          ((hf.comp (measurable_id.add measurable_const)).eNorm.mul hg.eNorm).aestronglyMeasurable
        rw [eLpNorm_one_eq_lintegral_eNorm hfg_m, eLpNorm_eNorm _ hfm,
          eLpNorm_eNorm _ hg.aestronglyMeasurable, hsh] at hhold
        simpa [Pi.mul_apply] using hhold
    calc ∫⁻ y : Fin d → ℝ, ∫⁻ x : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ) * f (x + y) * g x‖ₑ
        ≤ ∫⁻ y : Fin d → ℝ,
            ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * (eLpNorm f p volume * eLpNorm g q volume) :=
          lintegral_mono hinner
      _ = (∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ) *
            (eLpNorm f p volume * eLpNorm g q volume) :=
          lintegral_mul_const' _ _ (ENNReal.mul_lt_top hfLp.eLpNorm_lt_top hgLq.eLpNorm_lt_top).ne
      _ < ⊤ := by
          rw [lintegral_enorm_anisoGaussKernelZ, one_mul]
          exact ENNReal.mul_lt_top hfLp.eLpNorm_lt_top hgLq.eLpNorm_lt_top
  calc ∫ x : Fin d → ℝ, anisoGaussAvgZ d k f x * g x
      = ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f (x + y) * g x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [anisoGaussAvgZ]
        rw [← integral_mul_const]
    _ = ∫ y : Fin d → ℝ, ∫ x : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f (x + y) * g x :=
        integral_integral_swap hint_prod
    _ = ∫ y : Fin d → ℝ, ∫ x : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f x * g (x - y) := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [← integral_add_right_eq_self
          (fun x ↦ (anisoGaussKernelZ d k y : ℂ) * f x * g (x - y)) y]
        refine integral_congr_ae (ae_of_all _ fun x ↦ by simp)
    _ = ∫ y : Fin d → ℝ, ∫ x : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f x * g (x + y) := by
        rw [← integral_neg_eq_self
          (fun y ↦ ∫ x : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f x * g (x - y))]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        simp only [anisoGaussKernelZ_neg, sub_neg_eq_add]
    _ = ∫ x : Fin d → ℝ, ∫ y : Fin d → ℝ, (anisoGaussKernelZ d k y : ℂ) * f x * g (x + y) := by
        have hint2 : Integrable
            (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
              (anisoGaussKernelZ d k z.1 : ℂ) * f z.2 * g (z.2 + z.1))
            (volume.prod volume) := by
          have hmeas : Measurable fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
              (anisoGaussKernelZ d k z.1 : ℂ) * f z.2 * g (z.2 + z.1) :=
            (((Complex.continuous_ofReal.comp (continuous_anisoGaussKernelZ d k)).measurable.comp
              measurable_fst).mul (hf.comp measurable_snd)).mul
              (hg.comp (measurable_snd.add measurable_fst))
          refine ⟨hmeas.aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral, lintegral_prod _ hmeas.eNorm.aemeasurable]
          have hinner : ∀ y : Fin d → ℝ,
              ∫⁻ x : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ) * f x * g (x + y)‖ₑ ≤
                ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * (eLpNorm f p volume * eLpNorm g q volume) :=
            fun y ↦ by
              have hmul : ∀ x : Fin d → ℝ,
                  ‖(anisoGaussKernelZ d k y : ℂ) * f x * g (x + y)‖ₑ =
                    ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * (‖f x‖ₑ * ‖g (x + y)‖ₑ) := fun x ↦ by
                rw [eNorm_mul, eNorm_mul, mul_assoc]
              simp_rw [hmul]
              rw [lintegral_const_mul' _ _ eNorm_ne_top]
              refine mul_le_mul_right ?_ _
              have hsh : eLpNorm (fun x ↦ g (x + y)) q volume = eLpNorm g q volume :=
                eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
                  (measurePreserving_add_right volume y)
              have hhold := @eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal_of_pos
                (Fin d → ℝ) _ volume p q 1
                (fun x ↦ ‖f x‖ₑ) (fun x ↦ ‖g (x + y)‖ₑ) zero_lt_one hpq
              have hgm : AEStronglyMeasurable (fun x ↦ g (x + y)) volume :=
                (hg.comp (measurable_id.add measurable_const)).aestronglyMeasurable
              have hfg_m : AEStronglyMeasurable
                  ((fun x ↦ ‖f x‖ₑ) * fun x ↦ ‖g (x + y)‖ₑ) volume :=
                (hf.eNorm.mul
                  (hg.comp (measurable_id.add measurable_const)).eNorm).aestronglyMeasurable
              rw [eLpNorm_one_eq_lintegral_eNorm hfg_m, eLpNorm_eNorm _ hf.aestronglyMeasurable,
                eLpNorm_eNorm _ hgm, hsh] at hhold
              simpa [Pi.mul_apply] using hhold
          calc ∫⁻ y : Fin d → ℝ,
                  ∫⁻ x : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ) * f x * g (x + y)‖ₑ
              ≤ ∫⁻ y : Fin d → ℝ,
                  ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ * (eLpNorm f p volume * eLpNorm g q volume) :=
                lintegral_mono hinner
            _ = (∫⁻ y : Fin d → ℝ, ‖(anisoGaussKernelZ d k y : ℂ)‖ₑ) *
                  (eLpNorm f p volume * eLpNorm g q volume) :=
                lintegral_mul_const' _ _
                  (ENNReal.mul_lt_top hfLp.eLpNorm_lt_top hgLq.eLpNorm_lt_top).ne
            _ < ⊤ := by
                rw [lintegral_enorm_anisoGaussKernelZ, one_mul]
                exact ENNReal.mul_lt_top hfLp.eLpNorm_lt_top hgLq.eLpNorm_lt_top
        exact integral_integral_swap hint2
    _ = ∫ x : Fin d → ℝ, f x * anisoGaussAvgZ d k g x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [anisoGaussAvgZ]
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

/-- $L^p$ contraction of the anisotropic dyadic conditional expectation `anisoDyadicAvg d k`
for every $1 \le p \le \infty$. -/
public theorem eLpNorm_anisoDyadicAvg_le (d k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : (Fin d → ℝ) → ℂ} (hf : Measurable f) :
    eLpNorm (anisoDyadicAvg d k f) p volume ≤ eLpNorm f p volume := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [eLpNorm_exponent_top (measurable_anisoDyadicAvg d k f).aestronglyMeasurable,
      eLpNorm_exponent_top hf.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
    rw [anisoDyadicAvg_def, setAverage_eq, eNorm_smul, Measure.real_def,
      Real.eNorm_eq_ofReal (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos
        (ENNReal.toReal_pos (volume_anisoBox_pos _ _ _).ne' (volume_anisoBox_ne_top _ _ _)),
      ENNReal.ofReal_toReal (volume_anisoBox_ne_top _ _ _)]
    have hbd : ∀ᵐ y ∂(volume.restrict (anisoBox d k (anisoBoxIndex d k x))),
        ‖f y‖ₑ ≤ eLpNormEssSup f volume :=
      ae_restrict_of_ae (ae_le_eLpNormEssSup (f := f) (μ := volume))
    calc (volume (anisoBox d k (anisoBoxIndex d k x)))⁻¹ *
            ‖∫ y in anisoBox d k (anisoBoxIndex d k x), f y‖ₑ
        ≤ (volume (anisoBox d k (anisoBoxIndex d k x)))⁻¹ *
            ∫⁻ y in anisoBox d k (anisoBoxIndex d k x), ‖f y‖ₑ :=
          mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
      _ ≤ (volume (anisoBox d k (anisoBoxIndex d k x)))⁻¹ *
            ∫⁻ _ in anisoBox d k (anisoBoxIndex d k x), eLpNormEssSup f volume :=
          mul_le_mul_right (lintegral_mono_ae hbd) _
      _ = eLpNormEssSup f volume := by
          rw [setLIntegral_const, mul_comm (eLpNormEssSup f volume), ← mul_assoc,
            ENNReal.inv_mul_cancel (volume_anisoBox_pos _ _ _).ne' (volume_anisoBox_ne_top _ _ _),
            one_mul]
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr1 : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpt).mpr hp
    rw [eLpNorm_eq_eLpNorm' hp0 hpt (measurable_anisoDyadicAvg d k f).aestronglyMeasurable,
      eLpNorm_eq_eLpNorm' hp0 hpt hf.aestronglyMeasurable]
    simp only [eLpNorm', one_div]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [← setLIntegral_univ, ← iUnion_anisoBox d k,
      lintegral_iUnion (measurableSet_anisoBox d k) (pairwiseDisjoint_anisoBox d k),
      ← setLIntegral_univ (f := fun x ↦ ‖f x‖ₑ ^ p.toReal), ← iUnion_anisoBox d k,
      lintegral_iUnion (measurableSet_anisoBox d k) (pairwiseDisjoint_anisoBox d k)]
    refine tsum_le_tsum fun m ↦ ?_
    have hconst : ∀ x ∈ anisoBox d k m,
        ‖anisoDyadicAvg d k f x‖ₑ ^ p.toReal =
          ‖⨍ y in anisoBox d k m, f y‖ₑ ^ p.toReal := fun x hx ↦ by
      rw [anisoDyadicAvg_def, mem_anisoBox_iff.mp hx]
    rw [setLIntegral_congr_fun (measurableSet_anisoBox d k m) hconst, setLIntegral_const]
    have havg : ‖⨍ y in anisoBox d k m, f y‖ₑ ≤
        (volume (anisoBox d k m))⁻¹ * ∫⁻ y in anisoBox d k m, ‖f y‖ₑ := by
      rw [setAverage_eq, eNorm_smul, Measure.real_def,
        Real.eNorm_eq_ofReal (inv_nonneg.mpr ENNReal.toReal_nonneg),
        ENNReal.ofReal_inv_of_pos
          (ENNReal.toReal_pos (volume_anisoBox_pos _ _ _).ne' (volume_anisoBox_ne_top _ _ _)),
        ENNReal.ofReal_toReal (volume_anisoBox_ne_top _ _ _)]
      exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _
    have hvol_pos := (volume_anisoBox_pos d k m).ne'
    have hvol_top := volume_anisoBox_ne_top d k m
    rcases eq_or_lt_of_le hpr1 with hp_eq | hp_gt
    · rw [← hp_eq, ENNReal.rpow_one]
      simp only [ENNReal.rpow_one]
      calc ‖⨍ y in anisoBox d k m, f y‖ₑ * volume (anisoBox d k m)
          ≤ (volume (anisoBox d k m))⁻¹ * (∫⁻ y in anisoBox d k m, ‖f y‖ₑ) *
              volume (anisoBox d k m) := mul_le_mul_left havg _
        _ = ∫⁻ y in anisoBox d k m, ‖f y‖ₑ := by
            rw [mul_comm _ (volume (anisoBox d k m)), ← mul_assoc,
              ENNReal.mul_inv_cancel hvol_pos hvol_top, one_mul]
    · have hconj : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) :=
        Real.holderConjugate_iff.mpr ⟨hp_gt, by field_simp; ring⟩
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq
        (volume.restrict (anisoBox d k m)) hconj (f := fun x ↦ ‖f x‖ₑ) (g := fun _ ↦ (1 : ℝ≥0∞))
        hf.eNorm.aemeasurable aemeasurable_const
      simp only [Pi.mul_apply, mul_one, one_mul, ENNReal.one_rpow, lintegral_const,
        Measure.restrict_apply_univ] at hhold
      have hpow := ENNReal.rpow_le_rpow hhold (by linarith : (0 : ℝ) ≤ p.toReal)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel (by linarith), ENNReal.rpow_one] at hpow
      have hexp : 1 / (p.toReal / (p.toReal - 1)) * p.toReal = p.toReal - 1 := by
        field_simp [show p.toReal ≠ 0 by linarith, show p.toReal - 1 ≠ 0 by linarith]
      rw [hexp] at hpow
      calc ‖⨍ y in anisoBox d k m, f y‖ₑ ^ p.toReal * volume (anisoBox d k m)
          ≤ ((volume (anisoBox d k m))⁻¹ * ∫⁻ y in anisoBox d k m, ‖f y‖ₑ) ^ p.toReal *
              volume (anisoBox d k m) :=
            mul_le_mul_left (ENNReal.rpow_le_rpow havg (by linarith)) _
        _ = (volume (anisoBox d k m))⁻¹ ^ p.toReal *
              (∫⁻ y in anisoBox d k m, ‖f y‖ₑ) ^ p.toReal * volume (anisoBox d k m) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
        _ ≤ (volume (anisoBox d k m))⁻¹ ^ p.toReal *
              ((∫⁻ y in anisoBox d k m, ‖f y‖ₑ ^ p.toReal) *
                volume (anisoBox d k m) ^ (p.toReal - 1)) * volume (anisoBox d k m) :=
            mul_le_mul_left (mul_le_mul_right hpow _) _
        _ = (volume (anisoBox d k m))⁻¹ ^ p.toReal *
              (volume (anisoBox d k m) ^ (p.toReal - 1) * volume (anisoBox d k m) ^ (1 : ℝ)) *
              ∫⁻ y in anisoBox d k m, ‖f y‖ₑ ^ p.toReal := by rw [ENNReal.rpow_one]; ring
        _ = ∫⁻ y in anisoBox d k m, ‖f y‖ₑ ^ p.toReal := by
            rw [← ENNReal.rpow_add _ _ hvol_pos hvol_top, sub_add_cancel,
              ENNReal.inv_rpow, ENNReal.inv_mul_cancel
                (ENNReal.rpow_pos (volume_anisoBox_pos d k m) hvol_top).ne'
                (ENNReal.rpow_ne_top_of_nonneg (by linarith) hvol_top),
              one_mul]

/-- Self-adjointness of `anisoDyadicAvg d k` under Hölder pairing. -/
public theorem integral_anisoDyadicAvg_mul (d k : ℕ) {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) {f g : (Fin d → ℝ) → ℂ}
    (hf : Measurable f) (hg : Measurable g) (hfLp : MemLp f p volume)
    (hgLq : MemLp g q volume) :
    ∫ x : Fin d → ℝ, anisoDyadicAvg d k f x * g x =
      ∫ x : Fin d → ℝ, f x * anisoDyadicAvg d k g x := by
  have hp1 : 1 ≤ p := ENNReal.inv_le_one.mp (by rw [← hpq.inv_add_inv_eq_one]; exact le_self_add)
  have hq1 : 1 ≤ q := ENNReal.inv_le_one.mp (by rw [← hpq.inv_add_inv_eq_one]; exact le_add_self)
  have hEf_lp : MemLp (anisoDyadicAvg d k f) p volume :=
    (eLpNorm_anisoDyadicAvg_le d k hp1 hf).trans_lt hfLp
  have hEg_lq : MemLp (anisoDyadicAvg d k g) q volume :=
    (eLpNorm_anisoDyadicAvg_le d k hq1 hg).trans_lt hgLq
  have hintL : Integrable (fun x ↦ anisoDyadicAvg d k f x * g x) volume :=
    memLp_one_iff_integrable.mp (@MemLp.fun_mul _ _ _ _ _ p q 1 _ _ hEf_lp hgLq hpq)
  have hintR : Integrable (fun x ↦ f x * anisoDyadicAvg d k g x) volume :=
    memLp_one_iff_integrable.mp (@MemLp.fun_mul _ _ _ _ _ p q 1 _ _ hfLp hEg_lq hpq)
  rw [← setIntegral_univ, ← iUnion_anisoBox d k,
    integral_iUnion (measurableSet_anisoBox d k) (pairwiseDisjoint_anisoBox d k)
      hintL.integrableOn,
    ← setIntegral_univ (f := fun x ↦ f x * anisoDyadicAvg d k g x), ← iUnion_anisoBox d k,
    integral_iUnion (measurableSet_anisoBox d k) (pairwiseDisjoint_anisoBox d k)
      hintR.integrableOn]
  refine tsum_congr fun m ↦ ?_
  have hL : ∫ x in anisoBox d k m, anisoDyadicAvg d k f x * g x =
      (⨍ y in anisoBox d k m, f y) * ∫ x in anisoBox d k m, g x := by
    rw [setIntegral_congr_fun (measurableSet_anisoBox d k m)
        (fun x hx ↦ by rw [anisoDyadicAvg_def, mem_anisoBox_iff.mp hx]),
      integral_const_mul]
  have hR : ∫ x in anisoBox d k m, f x * anisoDyadicAvg d k g x =
      (∫ x in anisoBox d k m, f x) * (⨍ y in anisoBox d k m, g y) := by
    rw [setIntegral_congr_fun (measurableSet_anisoBox d k m)
        (fun x hx ↦ by rw [anisoDyadicAvg_def, mem_anisoBox_iff.mp hx]),
      integral_mul_const]
  rw [hL, hR, setAverage_eq, setAverage_eq, Complex.real_smul, Complex.real_smul]
  ring

end KernelBasics

end MeasureTheory.ContinuousPolyVar
