/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.SmoothedParticle.Kernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import PaperLib.Analysis.Calculus.CubicTaylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Discrete Smoothed Particle Hydrodynamics Operators and Second-Order Consistency

Reusable theory for discrete Smoothed Particle Hydrodynamics (SPH) differential operators,
two-dimensional radial integral symmetries, second-order $O(h^2)$ Taylor consistency, exact
continuous affine/quadratic reproductions, and `cubicSplineKernel2D` witnesses.

## Main declarations

* `PaperLib.NumericalAnalysis.sphGrad`, `PaperLib.NumericalAnalysis.sphGrad_def`,
  `PaperLib.NumericalAnalysis.sphGrad_apply`, `PaperLib.NumericalAnalysis.sphGrad_const`,
  `PaperLib.NumericalAnalysis.sphGrad_add`, `PaperLib.NumericalAnalysis.sphGrad_const_smul`.
* `PaperLib.NumericalAnalysis.sphLaplacian`, `PaperLib.NumericalAnalysis.sphLaplacian_def`,
  `PaperLib.NumericalAnalysis.sphLaplacian_apply`,
  `PaperLib.NumericalAnalysis.sphLaplacian_eq_radial`,
  `PaperLib.NumericalAnalysis.sphLaplacian_const`, `PaperLib.NumericalAnalysis.sphLaplacian_add`,
  `PaperLib.NumericalAnalysis.sphLaplacian_const_mul`.
* `PaperLib.NumericalAnalysis.sphTaylorLaplacian`,
  `PaperLib.NumericalAnalysis.sphTaylorLaplacian_def`,
  `PaperLib.NumericalAnalysis.sphTaylorLaplacian_apply`,
  `PaperLib.NumericalAnalysis.sphTaylorLaplacian_const`,
  `PaperLib.NumericalAnalysis.sphTaylorLaplacian_affine_eq_zero`,
  `PaperLib.NumericalAnalysis.sphTaylorLaplacian_norm_sq_eq`.
* `PaperLib.NumericalAnalysis.integral_radial_finTwo_cross_eq_zero`,
  `PaperLib.NumericalAnalysis.integral_radial_finTwo_sq_zero_eq_one`,
  `PaperLib.NumericalAnalysis.integral_radial_finTwo_sq_zero_eq_half`,
  `PaperLib.NumericalAnalysis.integral_radial_finTwo_hessian_eq_half_laplacian`,
  `PaperLib.NumericalAnalysis.integral_radial_finTwo_cubic_eq_zero`.
* `PaperLib.NumericalAnalysis.integrable_sphIntegralTaylorLaplacian`,
  `PaperLib.NumericalAnalysis.abs_laplacian_sub_four_integral_taylor_le`,
  `PaperLib.NumericalAnalysis.integral_sphGrad_affine_eq`,
  `PaperLib.NumericalAnalysis.integral_sphLaplacian_quadratic_eq`.
* `PaperLib.NumericalAnalysis.continuous_cubicSplineBaseDeriv`,
  `PaperLib.NumericalAnalysis.continuousOn_cubicSplineKernel2DDeriv_Ici`,
  `PaperLib.NumericalAnalysis.integrable_cubicSplineKernel2DDeriv`,
  `PaperLib.NumericalAnalysis.abs_laplacian_sub_four_integral_taylor_quadratic_eq_zero`,
  `PaperLib.NumericalAnalysis.integral_sphGrad_affine_cubicSplineKernel2D_eq`,
  `PaperLib.NumericalAnalysis.integral_sphLaplacian_quadratic_cubicSplineKernel2D_eq`,
  `PaperLib.NumericalAnalysis.abs_laplacian_sub_four_integral_taylor_quartic_eq`,
  `PaperLib.NumericalAnalysis.not_sphLaplacian_exact_on_quartic`,
  `PaperLib.NumericalAnalysis.sphTaylorLaplacian_norm_sq_cubicSpline_stencil`.

## References

* M. B. Liu and G. R. Liu, *Restoring particle consistency in smoothed particle hydrodynamics*,
  Appl. Numer. Math. **56** (2005), 19–36, `doi:10.1016/j.apnum.2005.02.012`.
* A. Colagrossi and M. Landrini, *Numerical simulation of interfacial flows by smoothed particle
  hydrodynamics*, J. Comput. Phys. **191** (2003), no. 2, 448–475,
  `doi:10.1016/s0021-9991(03)00324-3`.
* V. Springel and L. Hernquist, *Cosmological smoothed particle hydrodynamics simulations: a hybrid
  multiphase model for star formation*, Mon. Not. R. Astron. Soc. **339** (2003), no. 2, 289–311,
  `doi:10.1046/j.1365-8711.2003.06206.x`.
* G. E. Fasshauer, *Meshfree Approximation Methods with MATLAB*, World Scientific, Singapore, 2007,
  `doi:10.1142/6437`.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, Philadelphia, PA, 2007, `doi:10.1137/1.9780898717839`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Gradient

namespace PaperLib.NumericalAnalysis

/-! ### 1. Discrete SPH Differential Operators -/

section DiscreteOperators

/-- Discrete SPH gradient approximation at particle `i` over neighbor set `s`. -/
noncomputable def sphGrad {d : ℕ} {ι : Type*} (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ψ : ι → ℝ) (s : Finset ι) (i : ι) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact ∑ j ∈ s.erase i, (m j / ρ j * (ψ j - ψ i)) • radialKernelGrad w' (x i - x j)

/-- Definitional unfolding of `sphGrad`. -/
theorem sphGrad_def {d : ℕ} {ι : Type*} [DecidableEq ι] (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ψ : ι → ℝ) (s : Finset ι) (i : ι) :
    sphGrad m ρ w' x ψ s i =
      ∑ j ∈ s.erase i, (m j / ρ j * (ψ j - ψ i)) • radialKernelGrad w' (x i - x j) := by
  classical rw [sphGrad, congrArg (fun dec ↦ @Finset.erase ι dec s i) (Subsingleton.elim _ _)]

@[simp, grind =]
theorem sphGrad_apply {d : ℕ} {ι : Type*} [DecidableEq ι] (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ψ : ι → ℝ) (s : Finset ι) (i : ι) :
    sphGrad m ρ w' x ψ s i =
      ∑ j ∈ s.erase i, (m j / ρ j * (ψ j - ψ i)) • radialKernelGrad w' (x i - x j) :=
  sphGrad_def m ρ w' x ψ s i

/-- The discrete SPH gradient annihilates constant fields. -/
theorem sphGrad_const {d : ℕ} {ι : Type*} (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (c : ℝ) (s : Finset ι) (i : ι) :
    sphGrad m ρ w' x (fun _ ↦ c) s i = 0 := by classical simp

/-- Additivity of the discrete SPH gradient in the scalar field. -/
theorem sphGrad_add {d : ℕ} {ι : Type*} (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ψ₁ ψ₂ : ι → ℝ) (s : Finset ι) (i : ι) :
    sphGrad m ρ w' x (fun k ↦ ψ₁ k + ψ₂ k) s i =
      sphGrad m ρ w' x ψ₁ s i + sphGrad m ρ w' x ψ₂ s i := by
  classical
  rw [sphGrad_def, sphGrad_def, sphGrad_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← add_smul]; congr 1; ring

/-- Scalar homogeneity of the discrete SPH gradient in the scalar field. -/
theorem sphGrad_const_smul {d : ℕ} {ι : Type*} (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (c : ℝ) (ψ : ι → ℝ) (s : Finset ι) (i : ι) :
    sphGrad m ρ w' x (fun k ↦ c * ψ k) s i = c • sphGrad m ρ w' x ψ s i := by
  classical
  rw [sphGrad_def, sphGrad_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]; congr 1; ring

/-- Discrete Brookshaw SPH Laplacian approximation at particle `i` over neighbor set `s`. -/
noncomputable def sphLaplacian {d : ℕ} {ι : Type*} (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ψ : ι → ℝ) (s : Finset ι) (i : ι) : ℝ := by
  classical
  exact 2 * ∑ j ∈ s.erase i,
    (m j / ρ j) * ((ψ i - ψ j) / ‖x i - x j‖ ^ 2) *
      ⟪x i - x j, radialKernelGrad w' (x i - x j)⟫_ℝ

/-- Definitional unfolding of `sphLaplacian`. -/
theorem sphLaplacian_def {d : ℕ} {ι : Type*} [DecidableEq ι] (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ψ : ι → ℝ) (s : Finset ι) (i : ι) :
    sphLaplacian m ρ w' x ψ s i =
      2 * ∑ j ∈ s.erase i,
        (m j / ρ j) * ((ψ i - ψ j) / ‖x i - x j‖ ^ 2) *
          ⟪x i - x j, radialKernelGrad w' (x i - x j)⟫_ℝ := by
  classical
  rw [sphLaplacian, congrArg (fun dec ↦ @Finset.erase ι dec s i) (Subsingleton.elim _ _)]

@[simp, grind =]
theorem sphLaplacian_apply {d : ℕ} {ι : Type*} [DecidableEq ι] (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ψ : ι → ℝ) (s : Finset ι) (i : ι) :
    sphLaplacian m ρ w' x ψ s i =
      2 * ∑ j ∈ s.erase i,
        (m j / ρ j) * ((ψ i - ψ j) / ‖x i - x j‖ ^ 2) *
          ⟪x i - x j, radialKernelGrad w' (x i - x j)⟫_ℝ :=
  sphLaplacian_def m ρ w' x ψ s i

/-- Radial simplification of `sphLaplacian` when neighbor positions `x j` differ from `x i`. -/
theorem sphLaplacian_eq_radial {d : ℕ} {ι : Type*} [DecidableEq ι] (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ψ : ι → ℝ) (s : Finset ι) (i : ι)
    (hsep : ∀ j ∈ s.erase i, x j ≠ x i) :
    sphLaplacian m ρ w' x ψ s i =
      2 * ∑ j ∈ s.erase i, (m j / ρ j) * ((ψ i - ψ j) / ‖x i - x j‖) * w' ‖x i - x j‖ := by
  rw [sphLaplacian_def]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hne : ‖x i - x j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hsep j hj).symm)
  rw [inner_self_radialKernelGrad]; field_simp [hne]

/-- The discrete Brookshaw SPH Laplacian annihilates constant fields. -/
theorem sphLaplacian_const {d : ℕ} {ι : Type*} (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (c : ℝ) (s : Finset ι) (i : ι) :
    sphLaplacian m ρ w' x (fun _ ↦ c) s i = 0 := by classical simp

/-- Additivity of the discrete Brookshaw SPH Laplacian in the scalar field. -/
theorem sphLaplacian_add {d : ℕ} {ι : Type*} (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (ψ₁ ψ₂ : ι → ℝ) (s : Finset ι) (i : ι) :
    sphLaplacian m ρ w' x (fun k ↦ ψ₁ k + ψ₂ k) s i =
      sphLaplacian m ρ w' x ψ₁ s i + sphLaplacian m ρ w' x ψ₂ s i := by
  classical
  rw [sphLaplacian_def, sphLaplacian_def, sphLaplacian_def, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Scalar homogeneity of the discrete Brookshaw SPH Laplacian in the scalar field. -/
theorem sphLaplacian_const_mul {d : ℕ} {ι : Type*} (m ρ : ι → ℝ) (w' : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (c : ℝ) (ψ : ι → ℝ) (s : Finset ι) (i : ι) :
    sphLaplacian m ρ w' x (fun k ↦ c * ψ k) s i = c * sphLaplacian m ρ w' x ψ s i := by
  classical
  rw [sphLaplacian_def, sphLaplacian_def, ← mul_assoc, mul_comm c 2, mul_assoc]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Renormalized 2D Taylor-expanded SPH Laplacian estimator at particle `i` using `gradPsi`. -/
noncomputable def sphTaylorLaplacian {ι : Type*} (w : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (ψ : ι → ℝ)
    (gradPsi : EuclideanSpace ℝ (Fin 2)) (s : Finset ι) (i : ι) : ℝ := by
  classical
  exact (4 / ∑ j ∈ s.erase i, w ‖x i - x j‖) *
    ∑ j ∈ s.erase i,
      ((ψ j - ψ i + ⟪x i - x j, gradPsi⟫_ℝ) / ‖x i - x j‖ ^ 2) * w ‖x i - x j‖

/-- Definitional unfolding of `sphTaylorLaplacian`. -/
theorem sphTaylorLaplacian_def {ι : Type*} [DecidableEq ι] (w : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (ψ : ι → ℝ)
    (gradPsi : EuclideanSpace ℝ (Fin 2)) (s : Finset ι) (i : ι) :
    sphTaylorLaplacian w x ψ gradPsi s i =
      (4 / ∑ j ∈ s.erase i, w ‖x i - x j‖) *
        ∑ j ∈ s.erase i,
          ((ψ j - ψ i + ⟪x i - x j, gradPsi⟫_ℝ) / ‖x i - x j‖ ^ 2) * w ‖x i - x j‖ := by
  classical
  rw [sphTaylorLaplacian, congrArg (fun dec ↦ @Finset.erase ι dec s i) (Subsingleton.elim _ _)]

@[simp, grind =]
theorem sphTaylorLaplacian_apply {ι : Type*} [DecidableEq ι] (w : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (ψ : ι → ℝ)
    (gradPsi : EuclideanSpace ℝ (Fin 2)) (s : Finset ι) (i : ι) :
    sphTaylorLaplacian w x ψ gradPsi s i =
      (4 / ∑ j ∈ s.erase i, w ‖x i - x j‖) *
        ∑ j ∈ s.erase i,
          ((ψ j - ψ i + ⟪x i - x j, gradPsi⟫_ℝ) / ‖x i - x j‖ ^ 2) * w ‖x i - x j‖ :=
  sphTaylorLaplacian_def w x ψ gradPsi s i

/-- Constant annihilation of `sphTaylorLaplacian` with zero gradient. -/
theorem sphTaylorLaplacian_const {ι : Type*} (w : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (s : Finset ι) (i : ι) :
    sphTaylorLaplacian w x (fun _ ↦ c) 0 s i = 0 := by classical simp

/-- Exact annihilation of any affine function `y ↦ c + ⟪g, y⟫_ℝ` by `sphTaylorLaplacian` over an
arbitrary particle set `s`. -/
theorem sphTaylorLaplacian_affine_eq_zero {ι : Type*} (w : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (g : EuclideanSpace ℝ (Fin 2))
    (s : Finset ι) (i : ι) :
    sphTaylorLaplacian w x (fun k ↦ c + ⟪g, x k⟫_ℝ) g s i = 0 := by
  classical
  rw [sphTaylorLaplacian_def]
  suffices hzero : ∑ j ∈ s.erase i,
      (((c + ⟪g, x j⟫_ℝ) - (c + ⟪g, x i⟫_ℝ) + ⟪x i - x j, g⟫_ℝ) / ‖x i - x j‖ ^ 2) *
        w ‖x i - x j‖ = 0 by rw [hzero, mul_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnum : (c + ⟪g, x j⟫_ℝ) - (c + ⟪g, x i⟫_ℝ) + ⟪x i - x j, g⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_comm (x i) g, real_inner_comm (x j) g]; ring
  rw [hnum, zero_div, zero_mul]

/-- Exact discrete quadratic reproduction of `sphTaylorLaplacian` on `y ↦ c * ‖y - x₀‖ ^ 2` with
exact gradient `(2 * c) • (x i - x₀)` whenever neighbor weights sum to a nonzero value and all
neighbors `j ∈ s.erase i` satisfy `x j ≠ x i`. -/
theorem sphTaylorLaplacian_norm_sq_eq {ι : Type*} [DecidableEq ι] (w : ℝ → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
    (s : Finset ι) (i : ι) (hsum : ∑ j ∈ s.erase i, w ‖x i - x j‖ ≠ 0)
    (hsep : ∀ j ∈ s.erase i, x j ≠ x i) :
    sphTaylorLaplacian w x (fun k ↦ c * ‖x k - x₀‖ ^ 2) ((2 * c) • (x i - x₀)) s i = 4 * c := by
  rw [sphTaylorLaplacian_def]
  have hterm : ∀ j ∈ s.erase i,
      ((c * ‖x j - x₀‖ ^ 2 - c * ‖x i - x₀‖ ^ 2 +
          ⟪x i - x j, (2 * c) • (x i - x₀)⟫_ℝ) / ‖x i - x j‖ ^ 2) * w ‖x i - x j‖ =
        c * w ‖x i - x j‖ := fun j hj ↦ by
    have hne : ‖x i - x j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hsep j hj).symm)
    have hsq : ‖x j - x₀‖ ^ 2 =
        ‖x i - x₀‖ ^ 2 - 2 * ⟪x i - x₀, x i - x j⟫_ℝ + ‖x i - x j‖ ^ 2 := by
      rw [show x j - x₀ = (x i - x₀) - (x i - x j) by abel, norm_sub_sq_real]
    have hinn : ⟪x i - x j, (2 * c) • (x i - x₀)⟫_ℝ = 2 * c * ⟪x i - x₀, x i - x j⟫_ℝ := by
      rw [real_inner_smul_right, real_inner_comm (x i - x j)]
    have hnum : c * ‖x j - x₀‖ ^ 2 - c * ‖x i - x₀‖ ^ 2 +
        ⟪x i - x j, (2 * c) • (x i - x₀)⟫_ℝ = c * ‖x i - x j‖ ^ 2 := by rw [hsq, hinn]; ring
    rw [hnum, mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; field_simp [hsum]

end DiscreteOperators

/-! ### 2. 2D Radial Integral Symmetry & Odd-Moment Vanishing -/

section RadialSymmetry

private lemma finTwo_norm_eq_of_sq_sum {x y : EuclideanSpace ℝ (Fin 2)}
    (h : x 0 ^ 2 + x 1 ^ 2 = y 0 ^ 2 + y 1 ^ 2) : ‖x‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, h]

private noncomputable def reflectZeroFinTwo :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![-z 0, z 1]
  invFun z := WithLp.toLp 2 ![-z 0, z 1]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := finTwo_norm_eq_of_sq_sum (by simp)

private noncomputable def swapFinTwo :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 ![z 1, z 0]
  invFun z := WithLp.toLp 2 ![z 1, z 0]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := finTwo_norm_eq_of_sq_sum (by simp [add_comm])

private lemma measurePreserving_sub_left_finTwo (x₀ : EuclideanSpace ℝ (Fin 2)) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ x₀ - x) volume volume := by
  let negR : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hsubR : ∀ a : ℝ, MeasurePreserving (fun t : ℝ ↦ a - t) volume volume := fun a ↦ by
    simpa [Function.comp_def, negR, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) a).comp negR.measurePreserving
  have hprod : MeasurePreserving (fun p : ℝ × ℝ ↦ (x₀ 0 - p.1, x₀ 1 - p.2)) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]; exact (hsubR (x₀ 0)).prod (hsubR (x₀ 1))
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x₀ - x) =
      e ∘ (fun p : ℝ × ℝ ↦ (x₀ 0 - p.1, x₀ 1 - p.2)) ∘ e.symm from funext fun x ↦ by
    ext i; fin_cases i <;> simp [e]]
  exact (he.comp hprod).comp he.symm

private lemma integral_sub_center_finTwo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin 2) → F) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), g (x₀ - x)) = ∫ z : EuclideanSpace ℝ (Fin 2), g z :=
  (measurePreserving_sub_left_finTwo x₀).integral_comp (Homeomorph.subLeft x₀).measurableEmbedding g

private lemma integral_odd_finTwo_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 2) → F} (hg : ∀ z, g (-z) = -g z) :
    (∫ z : EuclideanSpace ℝ (Fin 2), g z) = 0 := by
  let negL : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.neg ℝ
  have h1 := negL.measurePreserving.integral_comp negL.toHomeomorph.measurableEmbedding g
  have h2 : (∫ z : EuclideanSpace ℝ (Fin 2), g (-z)) = -∫ z : EuclideanSpace ℝ (Fin 2), g z := by
    simp_rw [hg]; exact integral_neg g
  have h2smul : (2 : ℝ) • (∫ z : EuclideanSpace ℝ (Fin 2), g z) = 0 := by
    rw [two_smul]; nth_rw 2 [h1.symm.trans h2]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2smul).resolve_left two_ne_zero

private lemma integrable_coord_mul_div_norm_sq_mul {w : ℝ → ℝ}
    (hw_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ w ‖z‖)) (j k : Fin 2) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z j * z k / ‖z‖ ^ 2) * w ‖z‖) := by
  have hm : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z j * z k / ‖z‖ ^ 2) * w ‖z‖) volume :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).measurable.div
        (continuous_norm.pow 2).measurable).aestronglyMeasurable).mul hw_int.aestronglyMeasurable
  refine hw_int.mono hm (Eventually.of_forall fun z ↦ ?_)
  have hle : |z j * z k / ‖z‖ ^ 2| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖)]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hz))]
      have hj : |z j| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j
      have hk : |z k| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k
      nlinarith [abs_nonneg (z j), abs_nonneg (z k)]
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (abs_nonneg _) hle

/-- Vanishing of the 2D radial cross moment
`∫ x, ((x₀ 0 - x 0)(x₀ 1 - x 1) / ‖x₀ - x‖^2) w ‖x₀ - x‖` by translation and axis reflection. -/
theorem integral_radial_finTwo_cross_eq_zero (w : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
      ((x₀ 0 - x 0) * (x₀ 1 - x 1) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0 * z 1 / ‖z‖ ^ 2) * w ‖z‖
  have hrefl := reflectZeroFinTwo.measurePreserving.integral_comp
    reflectZeroFinTwo.toHomeomorph.measurableEmbedding f
  have hneg : (fun z ↦ f (reflectZeroFinTwo z)) = fun z ↦ -f z := funext fun z ↦ by
    have h0 : reflectZeroFinTwo z 0 = -z 0 := rfl
    have h1 : reflectZeroFinTwo z 1 = z 1 := rfl
    dsimp [f]; rw [h0, h1, reflectZeroFinTwo.norm_map z]; ring
  rw [hneg, integral_neg] at hrefl
  simpa [f] using (integral_sub_center_finTwo f x₀).trans (by linarith : ∫ z, f z = 0)

/-- Coordinate-swap invariance of the 2D normalized radial second moments. -/
theorem integral_radial_finTwo_sq_zero_eq_one (w : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ((x₀ 0 - x 0) ^ 2 / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) =
      ∫ x : EuclideanSpace ℝ (Fin 2), ((x₀ 1 - x 1) ^ 2 / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖ := by
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0 ^ 2 / ‖z‖ ^ 2) * w ‖z‖
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 1 ^ 2 / ‖z‖ ^ 2) * w ‖z‖
  have hswap := swapFinTwo.measurePreserving.integral_comp
    swapFinTwo.toHomeomorph.measurableEmbedding f₀
  have heq : (fun z ↦ f₀ (swapFinTwo z)) = f₁ := funext fun z ↦ by
    have h0 : swapFinTwo z 0 = z 1 := rfl
    dsimp [f₀, f₁]; rw [h0, swapFinTwo.norm_map z]
  rw [show (∫ x, ((x₀ 0 - x 0) ^ 2 / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) = ∫ z, f₀ z from by
      simpa [f₀] using integral_sub_center_finTwo f₀ x₀,
    show (∫ x, ((x₀ 1 - x 1) ^ 2 / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) = ∫ z, f₁ z from by
      simpa [f₁] using integral_sub_center_finTwo f₁ x₀, ← hswap, heq]

/-- Equipartition of 2D normalized radial second moments:
`∫ x, ((x₀ 0 - x 0)^2 / ‖x₀ - x‖^2) * w ‖x₀ - x‖ = (1 / 2) * ∫ z, w ‖z‖`. -/
theorem integral_radial_finTwo_sq_zero_eq_half {w : ℝ → ℝ}
    (hw_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ w ‖z‖))
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ((x₀ 0 - x 0) ^ 2 / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) =
      (1 / 2 : ℝ) * ∫ z : EuclideanSpace ℝ (Fin 2), w ‖z‖ := by
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0 * z 0 / ‖z‖ ^ 2) * w ‖z‖
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 1 * z 1 / ‖z‖ ^ 2) * w ‖z‖
  have h01 := integral_radial_finTwo_sq_zero_eq_one w x₀
  have hs0 : (∫ x, ((x₀ 0 - x 0) ^ 2 / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) = ∫ z, f₀ z := by
    simpa [f₀, pow_two] using integral_sub_center_finTwo f₀ x₀
  have hs1 : (∫ x, ((x₀ 1 - x 1) ^ 2 / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) = ∫ z, f₁ z := by
    simpa [f₁, pow_two] using integral_sub_center_finTwo f₁ x₀
  have hae : (fun z : EuclideanSpace ℝ (Fin 2) ↦ f₀ z + f₁ z) =ᵐ[volume]
      fun z : EuclideanSpace ℝ (Fin 2) ↦ w ‖z‖ := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 2)))] with
      z hz
    have hnz : ‖z‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (Set.mem_compl_singleton_iff.mp hz))
    have hsum : z 0 * z 0 + z 1 * z 1 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
    calc f₀ z + f₁ z = ((z 0 * z 0 + z 1 * z 1) / ‖z‖ ^ 2) * w ‖z‖ := by dsimp [f₀, f₁]; ring
      _ = w ‖z‖ := by rw [hsum, div_self hnz, one_mul]
  have hadd : (∫ z, f₀ z) + ∫ z, f₁ z = ∫ z : EuclideanSpace ℝ (Fin 2), w ‖z‖ := by
    rw [← integral_add (integrable_coord_mul_div_norm_sq_mul hw_int 0 0)
      (integrable_coord_mul_div_norm_sq_mul hw_int 1 1), integral_congr_ae hae]
  rw [hs0, hs1] at h01; rw [hs0]; linarith

/-- Radial Hessian-to-Laplacian identity in 2D: for `ψ` twice continuously differentiable at `x₀`,
`∫ x, (D²ψ(x₀)(x₀ - x, x₀ - x) / ‖x₀ - x‖^2) * w ‖x₀ - x‖ = (1 / 2) * Δ ψ(x₀) * ∫ z, w ‖z‖`. -/
theorem integral_radial_finTwo_hessian_eq_half_laplacian {w : ℝ → ℝ}
    (hw_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ w ‖z‖))
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hψ : ContDiffAt ℝ 2 ψ x₀) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        (fderiv ℝ (fderiv ℝ ψ) x₀ (x₀ - x) (x₀ - x) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) =
      (1 / 2 : ℝ) * Laplacian.laplacian ψ x₀ * ∫ z : EuclideanSpace ℝ (Fin 2), w ‖z‖ := by
  let H := fderiv ℝ (fderiv ℝ ψ) x₀
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0 * z 0 / ‖z‖ ^ 2) * w ‖z‖
  let fc : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0 * z 1 / ‖z‖ ^ 2) * w ‖z‖
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 1 * z 1 / ‖z‖ ^ 2) * w ‖z‖
  have hdecomp : ∀ z : EuclideanSpace ℝ (Fin 2), z = z 0 • e₀ + z 1 • e₁ := fun z ↦ by
    ext i; fin_cases i <;> simp [e₀, e₁]
  have hH_expand : ∀ z : EuclideanSpace ℝ (Fin 2),
      (H z z / ‖z‖ ^ 2) * w ‖z‖ =
        H e₀ e₀ * f₀ z + (H e₀ e₁ + H e₁ e₀) * fc z + H e₁ e₁ * f₁ z := fun z ↦ by
    conv_lhs => enter [1, 1]; rw [hdecomp z]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, f₀, fc, f₁]; ring
  have hint0 := (integrable_coord_mul_div_norm_sq_mul hw_int 0 0).const_mul (H e₀ e₀)
  have hintc := (integrable_coord_mul_div_norm_sq_mul hw_int 0 1).const_mul (H e₀ e₁ + H e₁ e₀)
  have hint1 := (integrable_coord_mul_div_norm_sq_mul hw_int 1 1).const_mul (H e₁ e₁)
  have hI0 : (∫ z, f₀ z) = (1 / 2 : ℝ) * ∫ z : EuclideanSpace ℝ (Fin 2), w ‖z‖ := by
    simpa [f₀, pow_two] using integral_radial_finTwo_sq_zero_eq_half hw_int 0
  have hIc : (∫ z, fc z) = 0 := by simpa [fc] using integral_radial_finTwo_cross_eq_zero w 0
  have hI1 : (∫ z, f₁ z) = (1 / 2 : ℝ) * ∫ z : EuclideanSpace ℝ (Fin 2), w ‖z‖ := by
    simpa [f₁, pow_two] using (integral_radial_finTwo_sq_zero_eq_one w 0).symm.trans
      (integral_radial_finTwo_sq_zero_eq_half hw_int 0)
  have hD : DifferentiableAt ℝ (fderiv ℝ ψ) x₀ :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlap : Laplacian.laplacian ψ x₀ = H e₀ e₀ + H e₁ e₁ := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hD, Fin.sum_univ_two,
      show b 0 = e₀ by simp [b, e₀], show b 1 = e₁ by simp [b, e₁],
      TauCeti.fderiv_clm_apply_const_apply hD, TauCeti.fderiv_clm_apply_const_apply hD]
  rw [integral_sub_center_finTwo (fun z ↦ (H z z / ‖z‖ ^ 2) * w ‖z‖) x₀,
    integral_congr_ae (Eventually.of_forall hH_expand),
    integral_add (hint0.add hintc : Integrable (fun z ↦ _ + _) _) hint1,
    integral_add hint0 hintc, integral_const_mul, integral_const_mul, integral_const_mul,
    hI0, hIc, hI1, hlap]; ring

/-- Odd third-order moment vanishing in 2D: for any function `ψ : ℝ² → ℝ`,
`∫ x, (D³ψ(x₀)(x₀ - x, x₀ - x, x₀ - x) / ‖x₀ - x‖^2) * w ‖x₀ - x‖ = 0`. -/
theorem integral_radial_finTwo_cubic_eq_zero (w : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∫ x : EuclideanSpace ℝ (Fin 2),
        (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x₀ (x₀ - x) (x₀ - x) (x₀ - x) / ‖x₀ - x‖ ^ 2) *
          w ‖x₀ - x‖) = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x₀ z z z / ‖z‖ ^ 2) * w ‖z‖
  rw [integral_sub_center_finTwo g x₀]
  exact integral_odd_finTwo_eq_zero fun z ↦ by simp only [g, map_neg, neg_apply, norm_neg]; ring

end RadialSymmetry

/-! ### 3. Second-Order $O(h^2)$ Integral SPH Consistency & Exact Reproductions -/

section Consistency

private lemma measurable_norm_sub (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x₀ - x‖) :=
  (continuous_const.sub continuous_id).norm.measurable

private lemma integrable_sub_left_radial {h : ℝ} {w : ℝ → ℝ} (hw : IsSphKernel 2 h w)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ w ‖x₀ - x‖) :=
  ((measurePreserving_sub_left_finTwo x₀).integrable_comp_emb
    (Homeomorph.subLeft x₀).measurableEmbedding).mpr hw.integrable_radial

private lemma integrable_of_bound_on_closedBall {h : ℝ} {w : ℝ → ℝ} (hw : IsSphKernel 2 h w)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hq_meas : AEStronglyMeasurable (fun x ↦ (q x / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) volume)
    {C : ℝ} (hC : 0 ≤ C) (hq_bd : ∀ x ∈ Metric.closedBall x₀ h, |q x / ‖x₀ - x‖ ^ 2| ≤ C) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (q x / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) := by
  refine ((integrable_sub_left_radial hw x₀).const_mul C).mono hq_meas
    (Eventually.of_forall fun x ↦ ?_)
  have hw_nn : 0 ≤ w ‖x₀ - x‖ := hw.nonneg_of_nonneg (norm_nonneg _)
  by_cases hx : x ∈ Metric.closedBall x₀ h
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hC hw_nn)]
    exact mul_le_mul_of_nonneg_right (hq_bd x hx) hw_nn
  · have hgt : h ≤ ‖x₀ - x‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx; exact (lt_of_not_ge hx).le
    rw [hw.eq_zero_of_le hgt, mul_zero, mul_zero]

/-- Integrability of the continuous 2D SPH Taylor Laplacian integrand for any `C²` field `ψ` and
SPH smoothing kernel `w`. -/
theorem integrable_sphIntegralTaylorLaplacian {h : ℝ} {w : ℝ → ℝ} (hw : IsSphKernel 2 h w)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((ψ x - ψ x₀ + ⟪x₀ - x, gradient ψ x₀⟫_ℝ) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) := by
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ ψ)) :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x₀ h).bddAbove_image hcont2.norm.continuousOn
  have hM₂_nn : 0 ≤ M₂ :=
    (norm_nonneg _).trans (hM₂ ⟨x₀, Metric.mem_closedBall_self hw.pos_h.le, rfl⟩)
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((ψ x - ψ x₀ + ⟪x₀ - x, gradient ψ x₀⟫_ℝ) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) volume :=
    (((hψ.continuous.sub continuous_const).add
      ((continuous_const.sub continuous_id).inner continuous_const)).measurable.div
      ((measurable_norm_sub x₀).pow_const 2)).aestronglyMeasurable.mul
      (integrable_sub_left_radial hw x₀).aestronglyMeasurable
  refine integrable_of_bound_on_closedBall hw hm (div_nonneg hM₂_nn zero_le_two) fun x hx ↦ ?_
  have hrem : ψ x - ψ x₀ + ⟪x₀ - x, gradient ψ x₀⟫_ℝ = Convex.taylorRemainder ψ x x₀ := by
    rw [Convex.taylorRemainder_def, ← inner_gradient_left,
      show ⟪gradient ψ x₀, x - x₀⟫_ℝ = -⟪x₀ - x, gradient ψ x₀⟫_ℝ by
        rw [← neg_sub x₀ x, inner_neg_right, real_inner_comm]]; ring
  have hbd := Convex.norm_taylorRemainder_le_of_convex isOpen_univ hψ.contDiffOn
    (convex_closedBall x₀ h) (Set.subset_univ _) (fun z hz ↦ hM₂ ⟨z, hz, rfl⟩)
    hx (Metric.mem_closedBall_self hw.pos_h.le)
  rw [hrem, abs_div, abs_of_nonneg (sq_nonneg ‖x₀ - x‖)]
  rcases eq_or_ne x x₀ with rfl | hne
  · rw [Convex.taylorRemainder_self, sub_self, norm_zero, zero_pow two_ne_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))]
    simpa [Real.norm_eq_abs, norm_sub_rev] using hbd

/-- **Second-order $O(h^2)$ integral SPH Taylor consistency theorem in 2D**:
for any 2D SPH smoothing kernel `w` of smoothing length `h`, any `C⁴` scalar field `ψ`, and any
bound `M₄ ≥ 0` on `‖D⁴ψ‖` over `Metric.closedBall x₀ h`,
`|Δ ψ(x₀) - 4 * ∫ x, ((ψ x - ψ x₀ + ⟪x₀ - x, ∇ψ(x₀)⟫) / ‖x₀ - x‖^2) * w ‖x₀ - x‖|`
is at most `(M₄ / 6) * h^2`. -/
theorem abs_laplacian_sub_four_integral_taylor_le {h : ℝ} {w : ℝ → ℝ}
    (hw : IsSphKernel 2 h w) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ 4 ψ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {M₄ : ℝ} (hM₄ : 0 ≤ M₄)
    (hbd : ∀ x ∈ Metric.closedBall x₀ h,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) x‖ ≤ M₄) :
    |Laplacian.laplacian ψ x₀ -
        4 * ∫ x : EuclideanSpace ℝ (Fin 2),
          ((ψ x - ψ x₀ + ⟪x₀ - x, gradient ψ x₀⟫_ℝ) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖| ≤
      (M₄ / 6) * h ^ 2 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ((ψ x - ψ x₀ + ⟪x₀ - x, gradient ψ x₀⟫_ℝ) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖
  let H := fderiv ℝ (fderiv ℝ ψ) x₀
  let T := fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) x₀
  let A : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (1 / 2 : ℝ) * ((H (x₀ - x) (x₀ - x) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖)
  let B : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (-(1 / 6 : ℝ)) * ((T (x₀ - x) (x₀ - x) (x₀ - x) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖)
  let R : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (ContDiff.taylorRemainder3 ψ x₀ (x - x₀) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖
  have hsplit : ∀ x : EuclideanSpace ℝ (Fin 2), g x = A x + B x + R x := fun x ↦ by
    have hT :=
      ContDiff.eq_add_fderiv_add_half_fderiv_two_add_sixth_fderiv_three_add_taylorRemainder3_real
        ψ x₀ (x - x₀)
    rw [add_sub_cancel] at hT
    have hneg : x - x₀ = -(x₀ - x) := (neg_sub x₀ x).symm
    have hgrad : ⟪x₀ - x, gradient ψ x₀⟫_ℝ = -fderiv ℝ ψ x₀ (x - x₀) := by
      rw [hneg, map_neg, neg_neg, real_inner_comm, inner_gradient_left]
    have h2 : H (x - x₀) (x - x₀) = H (x₀ - x) (x₀ - x) := by
      simp only [hneg, map_neg, neg_apply, neg_neg]
    have h3 : T (x - x₀) (x - x₀) (x - x₀) = -T (x₀ - x) (x₀ - x) (x₀ - x) := by
      simp only [hneg, map_neg, neg_apply, neg_neg]
    dsimp [g, A, B, R]; rw [hT, hgrad, h2, h3]; ring
  have hw_sub := integrable_sub_left_radial hw x₀
  have hA_int : Integrable A := by
    have hm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (H (x₀ - x) (x₀ - x) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖)
        volume :=
      (((H.continuous.comp (continuous_const.sub continuous_id)).clm_apply
        (continuous_const.sub continuous_id)).measurable.div
        ((measurable_norm_sub x₀).pow_const 2)).aestronglyMeasurable.mul
        hw_sub.aestronglyMeasurable
    refine (integrable_of_bound_on_closedBall hw hm (norm_nonneg H) fun x _ ↦ ?_).const_mul _
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖x₀ - x‖)]
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [norm_nonneg H]
    · rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))]
      simpa [Real.norm_eq_abs, pow_two, mul_assoc] using H.le_opNorm₂ (x₀ - x) (x₀ - x)
  have hB_int : Integrable B := by
    have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (T (x₀ - x) (x₀ - x) (x₀ - x) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖) volume :=
      ((((T.continuous.comp (continuous_const.sub continuous_id)).clm_apply
        (continuous_const.sub continuous_id)).clm_apply
        (continuous_const.sub continuous_id)).measurable.div
        ((measurable_norm_sub x₀).pow_const 2)).aestronglyMeasurable.mul
        hw_sub.aestronglyMeasurable
    refine (integrable_of_bound_on_closedBall hw hm
        (mul_nonneg (norm_nonneg T) hw.pos_h.le) fun x hx ↦ ?_).const_mul _
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖x₀ - x‖)]
    rcases eq_or_ne x x₀ with rfl | hne
    · simp [mul_nonneg (norm_nonneg T) hw.pos_h.le]
    · have hle_h : ‖x₀ - x‖ ≤ h := by
        rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
      have hT_le : |T (x₀ - x) (x₀ - x) (x₀ - x)| ≤ ‖T‖ * ‖x₀ - x‖ ^ 3 :=
        calc |T (x₀ - x) (x₀ - x) (x₀ - x)|
            = ‖T (x₀ - x) (x₀ - x) (x₀ - x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖T (x₀ - x) (x₀ - x)‖ * ‖x₀ - x‖ := (T (x₀ - x) (x₀ - x)).le_opNorm _
          _ ≤ (‖T (x₀ - x)‖ * ‖x₀ - x‖) * ‖x₀ - x‖ := by gcongr; exact (T (x₀ - x)).le_opNorm _
          _ ≤ ((‖T‖ * ‖x₀ - x‖) * ‖x₀ - x‖) * ‖x₀ - x‖ := by gcongr; exact T.le_opNorm _
          _ = ‖T‖ * ‖x₀ - x‖ ^ 3 := by ring
      rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))]
      calc |T (x₀ - x) (x₀ - x) (x₀ - x)| ≤ ‖T‖ * ‖x₀ - x‖ ^ 3 := hT_le
        _ = ‖T‖ * ‖x₀ - x‖ * ‖x₀ - x‖ ^ 2 := by ring
        _ ≤ ‖T‖ * h * ‖x₀ - x‖ ^ 2 := by gcongr
  have hR_int : Integrable R := by
    rw [show R = fun x ↦ g x - (A x + B x) from funext fun x ↦ by rw [hsplit x]; ring]
    exact (integrable_sphIntegralTaylorLaplacian hw (hψ.of_le (by norm_num)) x₀).sub
      (hA_int.add hB_int)
  have hIA : (∫ x : EuclideanSpace ℝ (Fin 2), A x) = (1 / 4 : ℝ) * Laplacian.laplacian ψ x₀ := by
    have hhess := integral_radial_finTwo_hessian_eq_half_laplacian hw.integrable_radial
      (x₀ := x₀) (hψ.contDiffAt.of_le (by norm_num))
    rw [hw.integral_radial_eq_one, mul_one] at hhess; rw [integral_const_mul, hhess]; ring
  have hIB : (∫ x : EuclideanSpace ℝ (Fin 2), B x) = 0 := by
    rw [integral_const_mul, integral_radial_finTwo_cubic_eq_zero w ψ x₀, mul_zero]
  have hAB_int : Integrable (fun x ↦ A x + B x) volume := hA_int.add hB_int
  have hIg : (∫ x : EuclideanSpace ℝ (Fin 2), g x) =
      (1 / 4 : ℝ) * Laplacian.laplacian ψ x₀ + ∫ x : EuclideanSpace ℝ (Fin 2), R x := by
    rw [integral_congr_ae (Eventually.of_forall hsplit),
      integral_add hAB_int hR_int, integral_add hA_int hB_int, hIA, hIB, add_zero]
  have hR_le : ∀ x : EuclideanSpace ℝ (Fin 2), ‖R x‖ ≤ ((M₄ / 24) * h ^ 2) * w ‖x₀ - x‖ := by
    intro x
    have hw_nn : 0 ≤ w ‖x₀ - x‖ := hw.nonneg_of_nonneg (norm_nonneg _)
    by_cases hx : x ∈ Metric.closedBall x₀ h
    · have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) (x₀ + s • (x - x₀))‖ ≤ M₄ := fun s hs ↦ by
        refine hbd _ ?_
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs.1]
        have hdist : ‖x - x₀‖ ≤ h := by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
        exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hdist
      have htay := ContDiff.norm_taylorRemainder3_le_twentyFourth_of_norm_fderiv_four_le hψ hseg
      have hq : |ContDiff.taylorRemainder3 ψ x₀ (x - x₀) / ‖x₀ - x‖ ^ 2| ≤ (M₄ / 24) * h ^ 2 := by
        rw [abs_div, abs_of_nonneg (sq_nonneg ‖x₀ - x‖)]
        rcases eq_or_ne x x₀ with rfl | hne
        · simp only [sub_self, ContDiff.taylorRemainder3_zero_right, abs_zero, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]; positivity
        · have hdist : ‖x₀ - x‖ ≤ h := by
            rwa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx
          have hsq : ‖x₀ - x‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
          rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))]
          calc |ContDiff.taylorRemainder3 ψ x₀ (x - x₀)|
              ≤ (M₄ / 24) * ‖x - x₀‖ ^ 4 := by simpa [Real.norm_eq_abs] using htay
            _ = (M₄ / 24) * ‖x₀ - x‖ ^ 2 * ‖x₀ - x‖ ^ 2 := by rw [norm_sub_rev]; ring
            _ ≤ (M₄ / 24) * h ^ 2 * ‖x₀ - x‖ ^ 2 := by gcongr
      rw [Real.norm_eq_abs, show R x = (ContDiff.taylorRemainder3 ψ x₀ (x - x₀) / ‖x₀ - x‖ ^ 2) *
          w ‖x₀ - x‖ from rfl, abs_mul, abs_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_right hq hw_nn
    · have hgt : h ≤ ‖x₀ - x‖ := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hx; exact (lt_of_not_ge hx).le
      simp [R, hw.eq_zero_of_le hgt]
  have hR_int_le : |∫ x : EuclideanSpace ℝ (Fin 2), R x| ≤ (M₄ / 24) * h ^ 2 := by
    have h1 := norm_integral_le_integral_norm (μ := volume) R
    have h2 := integral_mono hR_int.norm (hw_sub.const_mul ((M₄ / 24) * h ^ 2)) hR_le
    rw [integral_const_mul, integral_sub_center_finTwo (fun z ↦ w ‖z‖) x₀,
      hw.integral_radial_eq_one, mul_one] at h2
    exact le_trans (by simpa [Real.norm_eq_abs] using h1) h2
  have hdiff : Laplacian.laplacian ψ x₀ - 4 * ∫ x : EuclideanSpace ℝ (Fin 2), g x =
      -4 * ∫ x : EuclideanSpace ℝ (Fin 2), R x := by rw [hIg]; ring
  rw [show ∫ x : EuclideanSpace ℝ (Fin 2),
      ((ψ x - ψ x₀ + ⟪x₀ - x, gradient ψ x₀⟫_ℝ) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖ =
      ∫ x : EuclideanSpace ℝ (Fin 2), g x from rfl, hdiff, abs_mul, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  linarith

private lemma deriv_eq_zero_of_le_of_isSphKernel {h : ℝ} {w w' : ℝ → ℝ}
    (hw : IsSphKernel 2 h w)
    (hw' : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w (w' r) (Set.Ici 0) r)
    {r : ℝ} (hr : h ≤ r) : w' r = 0 := by
  have hd1 : HasDerivWithinAt w (w' r) (Set.Ici r) r :=
    (hw' r (hw.pos_h.le.trans hr)).mono (Set.Ici_subset_Ici.mpr (hw.pos_h.le.trans hr))
  have hd0 : HasDerivWithinAt w 0 (Set.Ici r) r :=
    (hasDerivWithinAt_const r (Set.Ici r) (0 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem self_mem_nhdsWithin fun _ hs ↦ hw.eq_zero_of_le (hr.trans hs))
      (hw.eq_zero_of_le hr)
  exact (hd1.derivWithin (uniqueDiffWithinAt_Ici r)).symm.trans
    (hd0.derivWithin (uniqueDiffWithinAt_Ici r))

private lemma continuousOn_of_isSphKernel {h : ℝ} {w : ℝ → ℝ} (hw : IsSphKernel 2 h w) :
    ContinuousOn w (Set.Ici 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine (hw.continuous_radial.comp
    (by fun_prop : Continuous fun r : ℝ ↦ r • e₀)).continuousOn.congr fun r hr ↦ ?_
  dsimp only [Function.comp_def]; rw [norm_smul, Real.norm_of_nonneg hr, he₀, mul_one]

private lemma integrable_norm_mul_of_integrable {h : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hf_zero : ∀ r, h ≤ r → f r = 0)
    (hf_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z‖)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ * f ‖z‖) := by
  refine (hf_int.const_mul h).mono
    (continuous_norm.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  by_cases hz : ‖z‖ ≤ h
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  · rw [hf_zero ‖z‖ (lt_of_not_ge hz).le, mul_zero, mul_zero]

private lemma intervalIntegrable_radial_of_integrable_finTwo {h : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hf_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f ‖z‖)) :
    IntervalIntegrable (fun r ↦ r * f r) volume 0 h := by
  let e : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he_mp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hf_prod : Integrable (fun q : ℝ × ℝ ↦ f ‖e q‖) volume :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hf_int
  have hpol := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (μ := (volume : Measure (ℝ × ℝ))) polarCoord.open_target.measurableSet
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    polarCoord.symm.injOn (fun q ↦ f ‖e q‖)).mp
    (by simpa only [OpenPartialHomeomorph.symm_image_target_eq_source] using hf_prod.integrableOn)
  have hpol_eq : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * f p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rw [← polarCoord_target]
    refine hpol.congr_fun (fun ⟨r, θ⟩ ⟨hr, _⟩ ↦ ?_) polarCoord.open_target.measurableSet
    have hnorm_sq : ‖e (polarCoord.symm (r, θ))‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : (e (polarCoord.symm (r, θ))) 0 = r * Real.cos θ := rfl
      have h1 : (e (polarCoord.symm (r, θ))) 1 = r * Real.sin θ := rfl
      rw [h0, h1]
      calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
          = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hnorm : ‖e (polarCoord.symm (r, θ))‖ = r := by
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_sq hr.le]
    dsimp only; rw [det_fderivPolarCoordSymm, abs_of_pos hr, smul_eq_mul, hnorm]
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hpol_eq
  have hne : (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) ≠ 0 := by
    intro h0
    have hmeas : (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at hmeas
    simp [ENNReal.ofReal_eq_zero] at hmeas; linarith [Real.pi_pos]
  have hIoi : IntegrableOn (fun r ↦ r * f r) (Set.Ioi (0 : ℝ)) :=
    hpol_eq.of_comp_fst (f := fun r ↦ r * f r) hne
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mpr
    (hIoi.mono_set Set.Ioc_subset_Ioi_self)

private lemma integral_norm_mul_deriv_radial_finTwo_eq {h : ℝ} {w w' : ℝ → ℝ}
    (hw : IsSphKernel 2 h w)
    (hw' : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w (w' r) (Set.Ici 0) r)
    (hw'_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ w' ‖z‖)) :
    (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ * w' ‖z‖) = -2 := by
  have hw'_zero : ∀ r, h ≤ r → w' r = 0 :=
    fun r hr ↦ deriv_eq_zero_of_le_of_isSphKernel hw hw' hr
  have hpol_w' : (∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ * w' ‖z‖) =
      (2 * Real.pi) * ∫ r in (0 : ℝ)..h, r ^ 2 * w' r := by
    simpa [pow_two, mul_assoc] using integral_radial_finTwo_eq hw.pos_h
      (f := fun r ↦ r * w' r) (fun r hr ↦ by rw [hw'_zero r hr, mul_zero])
  have hpol_w : (2 * Real.pi) * ∫ r in (0 : ℝ)..h, r * w r = 1 := by
    rw [← integral_radial_finTwo_eq hw.pos_h (fun r hr ↦ hw.eq_zero_of_le hr)]
    exact hw.integral_radial_eq_one
  have hi_r2w' : IntervalIntegrable (fun r ↦ r ^ 2 * w' r) volume 0 h :=
    ((intervalIntegrable_radial_of_integrable_finTwo hw.pos_h hw'_int).continuousOn_mul
      continuousOn_id).congr_ae (ae_of_all _ fun r ↦ by dsimp; ring)
  have hi_2rw : IntervalIntegrable (fun r ↦ 2 * r * w r) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hw.pos_h.le]
    exact (((continuousOn_const.mul continuousOn_id).mul
      ((continuousOn_of_isSphKernel hw).mono Set.Icc_subset_Ici_self)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ 2 * w s) (Set.Icc 0 h) :=
    (continuousOn_id.pow 2).mul ((continuousOn_of_isSphKernel hw).mono Set.Icc_subset_Ici_self)
  have hd : ∀ r ∈ Set.Ioo (0 : ℝ) h,
      HasDerivWithinAt (fun s : ℝ ↦ s ^ 2 * w s) (2 * r * w r + r ^ 2 * w' r) (Set.Ioi r) r :=
    fun r hr ↦ by
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ s ^ 2) (2 * r) (Set.Ioi r) r := by
        convert (hasDerivAt_pow 2 r).hasDerivWithinAt using 1; ring
      exact h1.mul ((hw' r hr.1.le).mono (Set.Ioi_subset_Ici hr.1.le))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hw.pos_h.le hcont hd
    (hi_2rw.add hi_r2w')
  rw [hw.eq_zero_of_le le_rfl, mul_zero, zero_pow two_ne_zero, zero_mul, sub_zero,
    intervalIntegral.integral_add hi_2rw hi_r2w'] at hftc
  have h2rw_eq : (∫ r in (0 : ℝ)..h, 2 * r * w r) = 2 * ∫ r in (0 : ℝ)..h, r * w r := by
    simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul 2 (fun r ↦ r * w r)
  have hr2w'_eq : (∫ r in (0 : ℝ)..h, r ^ 2 * w' r) = -2 * ∫ r in (0 : ℝ)..h, r * w r := by
    linarith [hftc, h2rw_eq]
  rw [hpol_w', hr2w'_eq]
  calc (2 * Real.pi) * (-2 * ∫ r in (0 : ℝ)..h, r * w r)
      = -2 * ((2 * Real.pi) * ∫ r in (0 : ℝ)..h, r * w r) := by ring
    _ = -2 := by rw [hpol_w]; ring

private lemma integral_coord_sq_norm_mul_deriv_eq_neg_one {h : ℝ} {w w' : ℝ → ℝ}
    (hw : IsSphKernel 2 h w)
    (hw' : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w (w' r) (Set.Ici 0) r)
    (hw'_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ w' ‖z‖)) (k : Fin 2) :
    (∫ z : EuclideanSpace ℝ (Fin 2), (z k * z k / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖)) = -1 := by
  have hnw'_int := integrable_norm_mul_of_integrable hw.pos_h
    (fun r hr ↦ deriv_eq_zero_of_le_of_isSphKernel hw hw' hr) hw'_int
  have hnw'_val := integral_norm_mul_deriv_radial_finTwo_eq hw hw' hw'_int
  have h0 : (∫ z : EuclideanSpace ℝ (Fin 2), (z 0 * z 0 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖)) = -1 := by
    have h := integral_radial_finTwo_sq_zero_eq_half (w := fun r ↦ r * w' r) hnw'_int 0
    have h' : (∫ z : EuclideanSpace ℝ (Fin 2), (z 0 * z 0 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖)) =
        (1 / 2 : ℝ) * ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ * w' ‖z‖ := by
      simpa [PiLp.zero_apply, pow_two] using h
    rw [h', hnw'_val]; norm_num
  fin_cases k
  · exact h0
  · have hs := integral_radial_finTwo_sq_zero_eq_one (fun r ↦ r * w' r) 0
    have hs' : (∫ z : EuclideanSpace ℝ (Fin 2), (z 0 * z 0 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖)) =
        ∫ z : EuclideanSpace ℝ (Fin 2), (z 1 * z 1 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖) := by
      simpa [PiLp.zero_apply, neg_sq, pow_two] using hs
    exact hs'.symm.trans h0

/-- **Exact continuous affine reproduction of the 2D SPH gradient**: for any 2D SPH smoothing
kernel `w` differentiable on `[0, ∞)` with radial derivative `w'` satisfying
`Integrable (fun z ↦ w' ‖z‖)`, and any affine field `ψ(y) = c + ⟪g, y⟫_ℝ`,
`∫ y, (ψ y - ψ x₀) • radialKernelGrad w' (x₀ - y) = g`. -/
theorem integral_sphGrad_affine_eq {h : ℝ} {w w' : ℝ → ℝ} (hw : IsSphKernel 2 h w)
    (hw' : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w (w' r) (Set.Ici 0) r)
    (hw'_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ w' ‖z‖))
    (c : ℝ) (g x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∫ y : EuclideanSpace ℝ (Fin 2),
      ((c + ⟪g, y⟫_ℝ) - (c + ⟪g, x₀⟫_ℝ)) • radialKernelGrad w' (x₀ - y)) = g := by
  have hnw'_int := integrable_norm_mul_of_integrable hw.pos_h
    (fun r hr ↦ deriv_eq_zero_of_le_of_isSphKernel hw hw' hr) hw'_int
  have hsub : (∫ y : EuclideanSpace ℝ (Fin 2),
      ((c + ⟪g, y⟫_ℝ) - (c + ⟪g, x₀⟫_ℝ)) • radialKernelGrad w' (x₀ - y)) =
      ∫ z : EuclideanSpace ℝ (Fin 2), (-⟪g, z⟫_ℝ) • radialKernelGrad w' z := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ((c + ⟪g, y⟫_ℝ) - (c + ⟪g, x₀⟫_ℝ)) • radialKernelGrad w' (x₀ - y)) =
        fun y ↦ (-⟪g, x₀ - y⟫_ℝ) • radialKernelGrad w' (x₀ - y) from funext fun y ↦ by
      congr 1; rw [inner_sub_right]; ring]
    exact integral_sub_center_finTwo (fun z ↦ (-⟪g, z⟫_ℝ) • radialKernelGrad w' z) x₀
  have hint_vec : Integrable
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (-⟪g, z⟫_ℝ) • radialKernelGrad w' z) := by
    have hm_grad : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ radialKernelGrad w' z) volume := by
      rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ radialKernelGrad w' z) =
          fun z ↦ (w' ‖z‖ / ‖z‖) • z from funext fun z ↦ by
        rcases eq_or_ne z 0 with rfl | hz
        · simp
        · exact radialKernelGrad_of_ne_zero w' hz]
      exact (hw'_int.aemeasurable.div continuous_norm.aemeasurable).aestronglyMeasurable.smul
        continuous_id.aestronglyMeasurable
    refine (hnw'_int.norm.const_mul ‖g‖).mono
      ((continuous_const.inner (𝕜 := ℝ) continuous_id).neg.aestronglyMeasurable.smul hm_grad)
      (Eventually.of_forall fun z ↦ ?_)
    simp_rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg (norm_nonneg g) (abs_nonneg (‖z‖ * w' ‖z‖)))]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [norm_radialKernelGrad w' hz, abs_mul, abs_of_nonneg (norm_nonneg z)]
      have hcs := abs_real_inner_le_norm g z
      calc |⟪g, z⟫_ℝ| * |w' ‖z‖| ≤ (‖g‖ * ‖z‖) * |w' ‖z‖| := by gcongr
        _ = ‖g‖ * (‖z‖ * |w' ‖z‖|) := by ring
  rw [hsub]; ext k
  have hproj := ((EuclideanSpace.proj (𝕜 := ℝ) k :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).integral_comp_comm hint_vec).symm
  change ((EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) _) = g k
  rw [hproj]
  change (∫ z : EuclideanSpace ℝ (Fin 2), ((-⟪g, z⟫_ℝ) • radialKernelGrad w' z) k) = g k
  let t0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ (-g 0) * ((z 0 * z k / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖))
  let t1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ (-g 1) * ((z 1 * z k / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖))
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((-⟪g, z⟫_ℝ) • radialKernelGrad w' z) k) =
      fun z ↦ t0 z + t1 z := funext fun z ↦ by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [t0, t1]
    · rw [PiLp.smul_apply, smul_eq_mul, radialKernelGrad_of_ne_zero w' hz, PiLp.smul_apply,
        smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, t0, t1]
      field_simp [norm_ne_zero_iff.mpr hz]; ring
  have ht0_int : Integrable t0 :=
    (integrable_coord_mul_div_norm_sq_mul (w := fun r ↦ r * w' r) hnw'_int 0 k).const_mul (-g 0)
  have ht1_int : Integrable t1 :=
    (integrable_coord_mul_div_norm_sq_mul (w := fun r ↦ r * w' r) hnw'_int 1 k).const_mul (-g 1)
  have hIc : (∫ z : EuclideanSpace ℝ (Fin 2), (z 0 * z 1 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖)) = 0 := by
    simpa [PiLp.zero_apply] using integral_radial_finTwo_cross_eq_zero (fun r ↦ r * w' r) 0
  rw [heq, integral_add ht0_int ht1_int]; dsimp only [t0, t1]
  rw [integral_const_mul, integral_const_mul]
  fin_cases k
  · change (-g 0 * ∫ z : EuclideanSpace ℝ (Fin 2), (z 0 * z 0 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖)) +
        (-g 1 * ∫ z : EuclideanSpace ℝ (Fin 2), (z 1 * z 0 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖)) = g 0
    rw [integral_coord_sq_norm_mul_deriv_eq_neg_one hw hw' hw'_int 0,
      show (∫ z : EuclideanSpace ℝ (Fin 2), (z 1 * z 0 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖)) = 0 by
        simpa only [mul_comm] using hIc]; ring
  · change (-g 0 * ∫ z : EuclideanSpace ℝ (Fin 2), (z 0 * z 1 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖)) +
        (-g 1 * ∫ z : EuclideanSpace ℝ (Fin 2), (z 1 * z 1 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖)) = g 1
    rw [hIc, integral_coord_sq_norm_mul_deriv_eq_neg_one hw hw' hw'_int 1]; ring

/-- **Exact continuous quadratic reproduction of the 2D Brookshaw SPH Laplacian**: for any 2D SPH
smoothing kernel `w` differentiable on `[0, ∞)` with radial derivative `w'` satisfying
`Integrable (fun z ↦ w' ‖z‖)`, and any quadratic field
`ψ(y) = c + ⟪g, y⟫_ℝ + a y₀² + b y₁²`,
`2 * ∫ y, ((ψ x₀ - ψ y) / ‖x₀ - y‖^2) * ⟪x₀ - y, radialKernelGrad w' (x₀ - y)⟫ = 2 a + 2 b`. -/
theorem integral_sphLaplacian_quadratic_eq {h : ℝ} {w w' : ℝ → ℝ} (hw : IsSphKernel 2 h w)
    (hw' : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w (w' r) (Set.Ici 0) r)
    (hw'_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ w' ‖z‖))
    (c a b : ℝ) (g x₀ : EuclideanSpace ℝ (Fin 2)) :
    2 * ∫ y : EuclideanSpace ℝ (Fin 2),
        (((c + ⟪g, x₀⟫_ℝ + a * x₀ 0 ^ 2 + b * x₀ 1 ^ 2) -
            (c + ⟪g, y⟫_ℝ + a * y 0 ^ 2 + b * y 1 ^ 2)) / ‖x₀ - y‖ ^ 2) *
          ⟪x₀ - y, radialKernelGrad w' (x₀ - y)⟫_ℝ =
      2 * a + 2 * b := by
  have hnw'_int := integrable_norm_mul_of_integrable hw.pos_h
    (fun r hr ↦ deriv_eq_zero_of_le_of_isSphKernel hw hw' hr) hw'_int
  let v : EuclideanSpace ℝ (Fin 2) := g + WithLp.toLp 2 ![2 * a * x₀ 0, 2 * b * x₀ 1]
  let L : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (⟪v, z⟫_ℝ / ‖z‖ ^ 2) * (w' ‖z‖ * ‖z‖)
  let Q₀ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ (-a) * ((z 0 * z 0 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖))
  let Q₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ (-b) * ((z 1 * z 1 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖))
  have hsub : (∫ y : EuclideanSpace ℝ (Fin 2),
      (((c + ⟪g, x₀⟫_ℝ + a * x₀ 0 ^ 2 + b * x₀ 1 ^ 2) -
          (c + ⟪g, y⟫_ℝ + a * y 0 ^ 2 + b * y 1 ^ 2)) / ‖x₀ - y‖ ^ 2) *
        ⟪x₀ - y, radialKernelGrad w' (x₀ - y)⟫_ℝ) =
      ∫ z : EuclideanSpace ℝ (Fin 2), L z + Q₀ z + Q₁ z := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (((c + ⟪g, x₀⟫_ℝ + a * x₀ 0 ^ 2 + b * x₀ 1 ^ 2) -
            (c + ⟪g, y⟫_ℝ + a * y 0 ^ 2 + b * y 1 ^ 2)) / ‖x₀ - y‖ ^ 2) *
          ⟪x₀ - y, radialKernelGrad w' (x₀ - y)⟫_ℝ) =
        fun y ↦ L (x₀ - y) + Q₀ (x₀ - y) + Q₁ (x₀ - y) from funext fun y ↦ by
      rw [inner_self_radialKernelGrad]
      have hv_eq : ⟪v, x₀ - y⟫_ℝ =
          ⟪g, x₀⟫_ℝ - ⟪g, y⟫_ℝ + 2 * a * x₀ 0 * (x₀ 0 - y 0) + 2 * b * x₀ 1 * (x₀ 1 - y 1) := by
        rw [inner_add_left, inner_sub_right]; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
      have hnum : (c + ⟪g, x₀⟫_ℝ + a * x₀ 0 ^ 2 + b * x₀ 1 ^ 2) -
          (c + ⟪g, y⟫_ℝ + a * y 0 ^ 2 + b * y 1 ^ 2) =
          ⟪v, x₀ - y⟫_ℝ - a * (x₀ 0 - y 0) ^ 2 - b * (x₀ 1 - y 1) ^ 2 := by rw [hv_eq]; ring
      rw [hnum]; dsimp [L, Q₀, Q₁]; ring]
    exact integral_sub_center_finTwo (fun z ↦ L z + Q₀ z + Q₁ z) x₀
  have hL_int : Integrable L := by
    have hm : AEStronglyMeasurable L volume := by
      have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (⟪v, z⟫_ℝ / ‖z‖ ^ 2) * ‖z‖) :=
        (((continuous_const.inner (𝕜 := ℝ) continuous_id).measurable.div
          (continuous_norm.measurable.pow_const 2)).mul continuous_norm.measurable)
      rw [show L = fun z ↦ ((⟪v, z⟫_ℝ / ‖z‖ ^ 2) * ‖z‖) * w' ‖z‖ from funext fun z ↦ by
        dsimp [L]; ring]
      exact hm1.aestronglyMeasurable.mul hw'_int.aestronglyMeasurable
    refine (hw'_int.norm.const_mul ‖v‖).mono hm (Eventually.of_forall fun z ↦ ?_)
    simp_rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg v) (abs_nonneg (w' ‖z‖)))]
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [L, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
        inner_zero_right, mul_zero, abs_zero]; positivity
    · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hL_abs : |L z| = (|⟪v, z⟫_ℝ| / ‖z‖) * |w' ‖z‖| := by
        dsimp [L]; rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖z‖),
          abs_of_nonneg hnz.le]; field_simp [hnz.ne']
      rw [hL_abs]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hnz).mpr (abs_real_inner_le_norm v z))
        (abs_nonneg _)
  have hQ₀_int : Integrable Q₀ :=
    (integrable_coord_mul_div_norm_sq_mul (w := fun r ↦ r * w' r) hnw'_int 0 0).const_mul (-a)
  have hQ₁_int : Integrable Q₁ :=
    (integrable_coord_mul_div_norm_sq_mul (w := fun r ↦ r * w' r) hnw'_int 1 1).const_mul (-b)
  have hLQ₀_int : Integrable (fun z ↦ L z + Q₀ z) volume := hL_int.add hQ₀_int
  have hIL : (∫ z : EuclideanSpace ℝ (Fin 2), L z) = 0 :=
    integral_odd_finTwo_eq_zero fun z ↦ by simp only [L, inner_neg_right, norm_neg]; ring
  have hIQ₀ : (∫ z : EuclideanSpace ℝ (Fin 2), Q₀ z) = a := by
    rw [show (∫ z : EuclideanSpace ℝ (Fin 2), Q₀ z) =
        (-a) * ∫ z : EuclideanSpace ℝ (Fin 2), (z 0 * z 0 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖) from
        integral_const_mul (-a) _,
      integral_coord_sq_norm_mul_deriv_eq_neg_one hw hw' hw'_int 0]; ring
  have hIQ₁ : (∫ z : EuclideanSpace ℝ (Fin 2), Q₁ z) = b := by
    rw [show (∫ z : EuclideanSpace ℝ (Fin 2), Q₁ z) =
        (-b) * ∫ z : EuclideanSpace ℝ (Fin 2), (z 1 * z 1 / ‖z‖ ^ 2) * (‖z‖ * w' ‖z‖) from
        integral_const_mul (-b) _,
      integral_coord_sq_norm_mul_deriv_eq_neg_one hw hw' hw'_int 1]; ring
  rw [hsub, integral_add hLQ₀_int hQ₁_int, integral_add hL_int hQ₀_int, hIL, hIQ₀, hIQ₁]; ring

end Consistency

/-! ### 4. Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Continuity of `cubicSplineBaseDeriv` everywhere on `ℝ`. -/
theorem continuous_cubicSplineBaseDeriv : Continuous cubicSplineBaseDeriv := by
  let g₁ : ℝ → ℝ := fun q ↦ if q ≤ 1 then -6 * (1 - q) ^ 2 else 0
  let g₂ : ℝ → ℝ := fun q ↦ if q ≤ 1 / 2 then -12 * q + 18 * q ^ 2 else g₁ q
  let g : ℝ → ℝ := fun q ↦ if q ≤ 0 then 0 else g₂ q
  have hg₁ : Continuous g₁ := Continuous.if_le (by fun_prop) continuous_const
    continuous_id continuous_const fun q hq ↦ by rw [hq]; norm_num
  have hg₂ : Continuous g₂ := Continuous.if_le (by fun_prop) hg₁ continuous_id continuous_const
    fun q hq ↦ by dsimp [g₁]; rw [hq, ite_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1)]; norm_num
  have hg : Continuous g := Continuous.if_le continuous_const hg₂ continuous_id continuous_const
    fun q hq ↦ by dsimp [g₂]; rw [hq, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  refine hg.congr fun q ↦ ?_
  dsimp [g, g₂, g₁]
  rcases lt_trichotomy q 0 with hlt0 | rfl | hgt0
  · rw [ite_eq_left hlt0.le, cubicSplineBaseDeriv_of_lt_zero hlt0]
  · rw [ite_eq_left le_rfl, cubicSplineBaseDeriv_zero]
  · rw [ite_eq_right hgt0.not_ge]
    rcases lt_trichotomy q (1 / 2) with hlt1 | rfl | hgt1
    · rw [ite_eq_left hlt1.le, cubicSplineBaseDeriv_of_mem_Ico_half hgt0.le hlt1]
    · rw [ite_eq_left le_rfl, cubicSplineBaseDeriv_of_mem_Ico_one le_rfl (by norm_num)]; norm_num
    · rw [ite_eq_right hgt1.not_ge]
      rcases lt_trichotomy q 1 with hlt2 | rfl | hgt2
      · rw [ite_eq_left hlt2.le, cubicSplineBaseDeriv_of_mem_Ico_one hgt1.le hlt2]
      · rw [ite_eq_left le_rfl, cubicSplineBaseDeriv_of_one_le le_rfl]; norm_num
      · rw [ite_eq_right hgt2.not_ge, cubicSplineBaseDeriv_of_one_le hgt2.le]

/-- Continuity of `cubicSplineKernel2DDeriv h` on `[0, ∞)` for any `h : ℝ`. -/
theorem continuousOn_cubicSplineKernel2DDeriv_Ici (h : ℝ) :
    ContinuousOn (cubicSplineKernel2DDeriv h) (Set.Ici 0) := by
  rw [show cubicSplineKernel2DDeriv h =
      fun r ↦ (40 / (7 * Real.pi * h ^ 3)) * cubicSplineBaseDeriv (r / h) from
    funext (cubicSplineKernel2DDeriv_def h)]
  exact (continuous_const.mul
    (continuous_cubicSplineBaseDeriv.comp (continuous_id.div_const h))).continuousOn

/-- Integrability of the radial lift `z ↦ cubicSplineKernel2DDeriv h ‖z‖` on
`EuclideanSpace ℝ (Fin 2)` for every `h > 0`. -/
theorem integrable_cubicSplineKernel2DDeriv {h : ℝ} (hh : 0 < h) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ cubicSplineKernel2DDeriv h ‖z‖) := by
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ cubicSplineKernel2DDeriv h ‖z‖) :=
    (continuousOn_cubicSplineKernel2DDeriv_Ici h).comp_continuous continuous_norm norm_nonneg
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) h) fun z hz ↦ ?_)
  rw [Function.mem_support] at hz; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlt
  exact hz (by
    rw [cubicSplineKernel2DDeriv_def, cubicSplineBaseDeriv_of_one_le ((one_le_div hh).mpr hlt.le),
      mul_zero])

/-- **Exact quadratic zero-error witness**: for any 2D SPH kernel `w` and any quadratic polynomial
`ψ(y) = c + ⟪g, y⟫_ℝ + a y₀² + b y₁²`, the 2D SPH Taylor Laplacian integral reproduces `Δ ψ(x₀)`
with zero error. -/
theorem abs_laplacian_sub_four_integral_taylor_quadratic_eq_zero {h : ℝ} {w : ℝ → ℝ}
    (hw : IsSphKernel 2 h w) (c a b : ℝ) (g x₀ : EuclideanSpace ℝ (Fin 2)) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ c + ⟪g, y⟫_ℝ + a * y 0 ^ 2 + b * y 1 ^ 2
    Laplacian.laplacian ψ x₀ =
      4 * ∫ x : EuclideanSpace ℝ (Fin 2),
        ((ψ x - ψ x₀ + ⟪x₀ - x, gradient ψ x₀⟫_ℝ) / ‖x₀ - x‖ ^ 2) * w ‖x₀ - x‖ := by
  intro ψ
  let P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let P₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let G : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) g
  let H₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    P₀.smulRight ((2 * a) • P₀) + P₁.smulRight ((2 * b) • P₁)
  have hψ_eq : ψ = fun y ↦ (c + G y) + a * P₀ y ^ 2 + b * P₁ y ^ 2 := funext fun y ↦ by
    simp [ψ, G, P₀, P₁]
  have hψ : ContDiff ℝ 4 ψ := by
    rw [hψ_eq]
    exact ((contDiff_const.add G.contDiff).add (contDiff_const.mul (P₀.contDiff.pow 2))).add
      (contDiff_const.mul (P₁.contDiff.pow 2))
  have hf_at : ∀ y, HasFDerivAt ψ (G + H₀ y) y := fun y ↦ by
    have hf0 := ((hasDerivAt_pow 2 (P₀ y)).const_mul a).comp_hasFDerivAt y P₀.hasFDerivAt
    have hf1 := ((hasDerivAt_pow 2 (P₁ y)).const_mul b).comp_hasFDerivAt y P₁.hasFDerivAt
    refine (((((G.hasFDerivAt.const_add c).add hf0).add hf1)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · simp [ψ, G, P₀, P₁]
    · ext v; simp [H₀, P₀, P₁]; ring
  have hd1 : fderiv ℝ ψ = fun y ↦ G + H₀ y := funext fun y ↦ (hf_at y).fderiv
  have hd2 : fderiv ℝ (fderiv ℝ ψ) = fun _ ↦ H₀ := funext fun y ↦ by
    rw [hd1]; exact (H₀.hasFDerivAt.const_add G).fderiv
  have hd3 : fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) = fun _ ↦ 0 := funext fun y ↦ by
    rw [hd2]; exact fderiv_const_apply H₀
  have hle := abs_laplacian_sub_four_integral_taylor_le hw hψ (x₀ := x₀) (M₄ := 0) le_rfl
    fun x _ ↦ by rw [hd3, fderiv_const_apply, ContinuousLinearMap.opNorm_zero]
  rw [zero_div, zero_mul] at hle; exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- Concrete non-vacuity witness for `integral_sphGrad_affine_eq` using `cubicSplineKernel2D h`. -/
theorem integral_sphGrad_affine_cubicSplineKernel2D_eq {h : ℝ} (hh : 0 < h)
    (c : ℝ) (g x₀ : EuclideanSpace ℝ (Fin 2)) :
    (∫ y : EuclideanSpace ℝ (Fin 2),
      ((c + ⟪g, y⟫_ℝ) - (c + ⟪g, x₀⟫_ℝ)) •
        radialKernelGrad (cubicSplineKernel2DDeriv h) (x₀ - y)) = g :=
  integral_sphGrad_affine_eq (isSphKernel_cubicSplineKernel2D hh)
    (fun _ hr ↦ hasDerivWithinAt_cubicSplineKernel2D_Ici hh hr)
    (integrable_cubicSplineKernel2DDeriv hh) c g x₀

/-- Concrete non-vacuity witness for `integral_sphLaplacian_quadratic_eq` using
`cubicSplineKernel2D h`. -/
theorem integral_sphLaplacian_quadratic_cubicSplineKernel2D_eq {h : ℝ} (hh : 0 < h)
    (c a b : ℝ) (g x₀ : EuclideanSpace ℝ (Fin 2)) :
    2 * ∫ y : EuclideanSpace ℝ (Fin 2),
        (((c + ⟪g, x₀⟫_ℝ + a * x₀ 0 ^ 2 + b * x₀ 1 ^ 2) -
            (c + ⟪g, y⟫_ℝ + a * y 0 ^ 2 + b * y 1 ^ 2)) / ‖x₀ - y‖ ^ 2) *
          ⟪x₀ - y, radialKernelGrad (cubicSplineKernel2DDeriv h) (x₀ - y)⟫_ℝ =
      2 * a + 2 * b :=
  integral_sphLaplacian_quadratic_eq (isSphKernel_cubicSplineKernel2D hh)
    (fun _ hr ↦ hasDerivWithinAt_cubicSplineKernel2D_Ici hh hr)
    (integrable_cubicSplineKernel2DDeriv hh) c a b g x₀

private lemma integral_pow_three_mul_cubicSplineBase_zero_one :
    (∫ q in (0 : ℝ)..1, q ^ 3 * cubicSplineBase q) = 31 / 2240 := by
  let g : ℝ → ℝ := fun q ↦ q ^ 3 * cubicSplineBase q
  let F₁ : ℝ → ℝ := fun q ↦ q ^ 4 / 4 - q ^ 6 + 6 / 7 * q ^ 7
  let F₂ : ℝ → ℝ := fun q ↦ q ^ 4 / 2 - 6 / 5 * q ^ 5 + q ^ 6 - 2 / 7 * q ^ 7
  have hc1 : ContinuousOn (fun q : ℝ ↦ q ^ 3 * (1 - 6 * q ^ 2 + 6 * q ^ 3))
      (Set.uIcc 0 (1 / 2)) := by fun_prop
  have hc2 : ContinuousOn (fun q : ℝ ↦ q ^ 3 * (2 * (1 - q) ^ 3)) (Set.uIcc (1 / 2) 1) := by
    fun_prop
  have heq1 : Set.EqOn g (fun q : ℝ ↦ q ^ 3 * (1 - 6 * q ^ 2 + 6 * q ^ 3))
      (Set.uIcc 0 (1 / 2)) := fun q hq ↦ by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hq; dsimp only [g]
    rcases eq_or_lt_of_le hq.2 with rfl | hlt
    · rw [cubicSplineBase_of_mem_Ico_one le_rfl (by norm_num)]; norm_num
    · rw [cubicSplineBase_of_mem_Ico_half hq.1 hlt]
  have heq2 : Set.EqOn g (fun q : ℝ ↦ q ^ 3 * (2 * (1 - q) ^ 3)) (Set.uIcc (1 / 2) 1) :=
    fun q hq ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hq; dsimp only [g]
      rcases eq_or_lt_of_le hq.2 with rfl | hlt
      · rw [cubicSplineBase_of_one_le le_rfl]; norm_num
      · rw [cubicSplineBase_of_mem_Ico_one hq.1 hlt]
  have hd1 : ∀ q ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt F₁ (q ^ 3 * (1 - 6 * q ^ 2 + 6 * q ^ 3)) q := fun q _ ↦ by
    convert (((hasDerivAt_pow 4 q).div_const 4).sub (hasDerivAt_pow 6 q)).add
      ((hasDerivAt_pow 7 q).const_mul (6 / 7)) using 1; ring
  have hd2 : ∀ q ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt F₂ (q ^ 3 * (2 * (1 - q) ^ 3)) q := fun q _ ↦ by
    convert ((((hasDerivAt_pow 4 q).div_const 2).sub ((hasDerivAt_pow 5 q).const_mul (6 / 5))).add
      (hasDerivAt_pow 6 q)).sub ((hasDerivAt_pow 7 q).const_mul (2 / 7)) using 1; ring
  have hI1 : (∫ q in (0 : ℝ)..(1 / 2), g q) = F₁ (1 / 2) - F₁ 0 := by
    rw [intervalIntegral.integral_congr heq1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hc1.intervalIntegrable
  have hI2 : (∫ q in (1 / 2 : ℝ)..1, g q) = F₂ 1 - F₂ (1 / 2) := by
    rw [intervalIntegral.integral_congr heq2]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hc2.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc1.congr heq1).intervalIntegrable (hc2.congr heq2).intervalIntegrable, hI1, hI2]
  dsimp [F₁, F₂]; norm_num

/-- **Sharpness of the $O(h^2)$ rate on a quartic field**: with `w = cubicSplineKernel2D h`
(`h > 0`) and `ψ(x) = ‖x‖^4` at `x₀ = 0`, `Δ ψ(0) = 0` while the 2D SPH Taylor Laplacian
integral equals `(31 / 49) * h^2 > 0`. -/
theorem abs_laplacian_sub_four_integral_taylor_quartic_eq {h : ℝ} (hh : 0 < h) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 4
    |Laplacian.laplacian ψ 0 -
        4 * ∫ x : EuclideanSpace ℝ (Fin 2),
          ((ψ x - ψ 0 + ⟪0 - x, gradient ψ 0⟫_ℝ) / ‖0 - x‖ ^ 2) *
            cubicSplineKernel2D h ‖0 - x‖| =
      (31 / 49 : ℝ) * h ^ 2 := by
  intro ψ
  have heq4 : ψ = fun y ↦ (‖y‖ ^ 2) ^ 2 := funext fun y ↦ by dsimp [ψ]; ring
  have hlap : Laplacian.laplacian ψ 0 = 0 := by
    rw [heq4, ContDiff.laplacian_comp_norm_sq (ρ := fun t : ℝ ↦ t ^ 2) (by fun_prop) 0]
    have hd : deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 := by simp [(hasDerivAt_pow 2 (0 : ℝ)).deriv]
    simp [hd]
  have hgrad : gradient ψ 0 = 0 := by
    rw [heq4]
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2) ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      simpa using (hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 2))).hasFDerivAt.pow 2
    exact (by rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact h0 :
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖ ^ 2) ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2)) 0).gradient
  have hint_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((ψ x - ψ 0 + ⟪0 - x, gradient ψ 0⟫_ℝ) / ‖0 - x‖ ^ 2) *
        cubicSplineKernel2D h ‖0 - x‖) =
      fun x ↦ ‖x‖ ^ 2 * cubicSplineKernel2D h ‖x‖ := funext fun x ↦ by
    rw [hgrad, inner_zero_right, add_zero]
    dsimp [ψ]; rw [norm_zero, zero_pow (by norm_num), sub_zero, zero_sub, norm_neg]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp [norm_ne_zero_iff.mpr hx]
  have hpol : (∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * cubicSplineKernel2D h ‖x‖) =
      (2 * Real.pi) * ∫ r in (0 : ℝ)..h, r ^ 3 * cubicSplineKernel2D h r := by
    rw [integral_radial_finTwo_eq hh (f := fun r ↦ r ^ 2 * cubicSplineKernel2D h r)
        (fun r hr ↦ by rw [cubicSplineKernel2D_eq_zero_of_le hh hr, mul_zero]),
      show (fun r : ℝ ↦ r * (r ^ 2 * cubicSplineKernel2D h r)) =
        fun r ↦ r ^ 3 * cubicSplineKernel2D h r from funext fun r ↦ by ring]
  have hscale : (∫ r in (0 : ℝ)..h, r ^ 3 * cubicSplineKernel2D h r) =
      (40 / (7 * Real.pi * h ^ 2)) * (h ^ 4 * ∫ q in (0 : ℝ)..1, q ^ 3 * cubicSplineBase q) := by
    rw [show (fun r : ℝ ↦ r ^ 3 * cubicSplineKernel2D h r) = fun r : ℝ ↦
        (40 / (7 * Real.pi * h ^ 2)) * (h ^ 3 * ((r / h) ^ 3 * cubicSplineBase (r / h))) from
        funext fun r ↦ by rw [cubicSplineKernel2D_def]; field_simp [hh.ne'],
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hdiv := intervalIntegral.integral_comp_div
      (fun q : ℝ ↦ q ^ 3 * cubicSplineBase q) hh.ne' (a := (0 : ℝ)) (b := h)
    rw [zero_div, div_self hh.ne', smul_eq_mul] at hdiv; rw [hdiv]; ring
  rw [hlap, hint_eq, hpol, hscale, integral_pow_three_mul_cubicSplineBase_zero_one]
  have hval : 4 * ((2 * Real.pi) *
      ((40 / (7 * Real.pi * h ^ 2)) * (h ^ 4 * (31 / 2240 : ℝ)))) = (31 / 49 : ℝ) * h ^ 2 := by
    field_simp [Real.pi_ne_zero, hh.ne']; ring
  rw [zero_sub, abs_neg, hval, abs_of_nonneg (by positivity)]

/-- Non-exactness of the 2D SPH Taylor Laplacian integral on the quartic `‖x‖^4` at `0` for any
smoothing length `h > 0`. -/
theorem not_sphLaplacian_exact_on_quartic {h : ℝ} (hh : 0 < h) :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 4
    Laplacian.laplacian ψ 0 ≠
      4 * ∫ x : EuclideanSpace ℝ (Fin 2),
        ((ψ x - ψ 0 + ⟪0 - x, gradient ψ 0⟫_ℝ) / ‖0 - x‖ ^ 2) *
          cubicSplineKernel2D h ‖0 - x‖ := by
  intro ψ heq
  have hdisc := abs_laplacian_sub_four_integral_taylor_quartic_eq hh
  dsimp only at hdisc; rw [heq, sub_self, abs_zero] at hdisc
  have hpos : (0 : ℝ) < (31 / 49 : ℝ) * h ^ 2 := by positivity
  linarith

/-- Discrete non-vacuity stencil witness for `sphTaylorLaplacian_norm_sq_eq`: a centered 5-particle
cross stencil with `cubicSplineKernel2D 2` exactly reproduces `Δ(3 ‖y‖²) = 12`. -/
theorem sphTaylorLaplacian_norm_sq_cubicSpline_stencil :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := ![0, e₀, -e₀, e₁, -e₁]
    sphTaylorLaplacian (cubicSplineKernel2D 2) x (fun k ↦ 3 * ‖x k - 0‖ ^ 2) 0 Finset.univ 0 =
      12 := by
  intro e₀ e₁ x
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hnorm_j : ∀ j ∈ Finset.univ.erase (0 : Fin 5), ‖x 0 - x j‖ = 1 := fun j hj ↦ by
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    fin_cases j
    · exact absurd rfl hj0
    all_goals simp [x, zero_sub, sub_neg_eq_add, norm_neg, he₀, he₁]
  have hsep : ∀ j ∈ Finset.univ.erase (0 : Fin 5), x j ≠ x 0 := fun j hj heq ↦ by
    have h1 := hnorm_j j hj; rw [heq, sub_self, norm_zero] at h1; norm_num at h1
  have hw1 : 0 < cubicSplineKernel2D 2 1 :=
    cubicSplineKernel2D_pos_of_mem_Ioo (by norm_num) zero_lt_one (by norm_num)
  have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin 5), cubicSplineKernel2D 2 ‖x 0 - x j‖ ≠ 0 := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hnorm_j j hj], Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin, nsmul_eq_mul]; positivity
  have hst := sphTaylorLaplacian_norm_sq_eq (cubicSplineKernel2D 2) x 3 0 Finset.univ 0 hsum hsep
  simpa [x, show (4 : ℝ) * 3 = 12 by norm_num] using hst

end Witnesses

end PaperLib.NumericalAnalysis
