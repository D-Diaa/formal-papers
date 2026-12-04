/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Three-Dimensional Outgoing Helmholtz Fundamental Kernel and Surface Integral Operators

This module defines the three-dimensional outgoing Helmholtz fundamental kernel
`helmholtzKernel3D k r r' = exp (I * k * ‖r - r'‖) / (4 * π * ‖r - r'‖)` and establishes its
symmetry, Newtonian `k = 0` specialization, smoothness, exact complex spatial gradient, and
pointwise homogeneous Helmholtz PDE away from the pole `r = r'`. It then defines the tangential
electric and magnetic surface integral operators (`efieVectorPotential`, `efieScalarPotential`,
`efieScalarGradPotential`, `efieOperator`, `mfieKernelIntegrand`, `mfieOffSurfaceOperator`,
`mfiePVOperator`) over an arbitrary three-dimensional `GaussGreenBundle 3`, proves linearity laws,
off-surface dominated differentiation under the boundary integral, and coincidence of the
principal-value MFIE operator with the off-surface MFIE operator, and provides concrete concentric
Euclidean sphere separation and non-vanishing witnesses under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.PDE.crossVec3C_add_left`, `PaperLib.Analysis.PDE.crossVec3C_add_right`,
  `PaperLib.Analysis.PDE.crossVec3C_smul_left`, `PaperLib.Analysis.PDE.crossVec3C_smul_right`:
  complex bilinearity laws for `crossVec3C`.
* `PaperLib.Analysis.PDE.helmholtzKernel3D`, `PaperLib.Analysis.PDE.helmholtzKernel3D_def`,
  `PaperLib.Analysis.PDE.helmholtzKernel3D_self`, `PaperLib.Analysis.PDE.helmholtzKernel3D_comm`,
  `PaperLib.Analysis.PDE.norm_helmholtzKernel3D`,
  `PaperLib.Analysis.PDE.helmholtzKernel3D_ne_zero`,
  `PaperLib.Analysis.PDE.helmholtzKernel3D_zero_eq_newtonianKernel`: outgoing 3D Helmholtz
  fundamental kernel and algebraic/Newtonian identities.
* `PaperLib.Analysis.PDE.hasFDerivAt_helmholtzKernel3D`,
  `PaperLib.Analysis.PDE.classicalGradScalar3C_helmholtzKernel3D`,
  `PaperLib.Analysis.PDE.contDiffAt_helmholtzKernel3D`,
  `PaperLib.Analysis.PDE.helmholtzKernel3D_pde`: smoothness, first derivative, complex gradient,
  and Helmholtz PDE away from `r = r'`.
* `PaperLib.Analysis.PDE.efieVectorPotential`, `PaperLib.Analysis.PDE.efieScalarPotential`,
  `PaperLib.Analysis.PDE.efieScalarGradPotential`, `PaperLib.Analysis.PDE.efieOperator`,
  `PaperLib.Analysis.PDE.mfieKernelIntegrand`, `PaperLib.Analysis.PDE.mfieOffSurfaceOperator`,
  `PaperLib.Analysis.PDE.mfiePVOperator`: tangential EFIE and MFIE surface integral potentials and
  operators together with `_def`, `_zero`, `_smul`, and `_add` API lemmas.
* `PaperLib.Analysis.PDE.integrableOn_helmholtzKernel3D_mul_of_dist_ge`,
  `PaperLib.Analysis.PDE.integrableOn_helmholtzKernel3D_smul_of_dist_ge`,
  `PaperLib.Analysis.PDE.integrableOn_mfieKernelIntegrand_of_dist_ge`,
  `PaperLib.Analysis.PDE.hasFDerivAt_efieScalarPotential_of_dist_ge`,
  `PaperLib.Analysis.PDE.efieScalarGradPotential_eq_integral`,
  `PaperLib.Analysis.PDE.efieScalarGradPotential_eq_cross_integral`,
  `PaperLib.Analysis.PDE.mfiePVOperator_eq_mfieOffSurfaceOperator_of_dist_ge`: off-surface
  integrability, differentiation under the boundary integral, and principal-value MFIE coincidence.
* `PaperLib.Analysis.PDE.ballGaussGreenBundle3_boundarySet_dist_ge`,
  `PaperLib.Analysis.PDE.efieScalarGradPotential_ball3_eq_integral`,
  `PaperLib.Analysis.PDE.mfiePVOperator_ball3_eq_mfieOffSurfaceOperator`,
  `PaperLib.Analysis.PDE.helmholtzKernel3D_ne_zero_of_mem_ballGaussGreenBundle3`,
  `PaperLib.Analysis.PDE.efieScalarPotential_ball3_const_pos_re`,
  `PaperLib.Analysis.PDE.efieScalarPotential_ball3_const_ne_zero`,
  `PaperLib.Analysis.PDE.efieVectorPotential_ball3_const_ne_zero`: concentric-sphere separation
  and non-degeneracy witnesses.

## References

* D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*, Applied
  Mathematical Sciences, Springer, 2012. DOI: `10.1007/978-1-4614-4942-3`.
* J.-C. Nédélec, *Acoustic and Electromagnetic Equations*, Applied Mathematical Sciences,
  Springer, 2001. DOI: `10.1007/978-1-4757-4393-7`.
* R. E. Kleinman and G. F. Roach, *Boundary Integral Equations for the Three-Dimensional Helmholtz
  Equation*, SIAM Review **16** (1974), no. 2, 214–236. DOI: `10.1137/1016029`.
* V. Rokhlin, *Diagonal Forms of Translation Operators for the Helmholtz Equation in Three
  Dimensions*, Appl. Comput. Harmon. Anal. **1** (1993), no. 1, 82–93.
  DOI: `10.1006/acha.1993.1006`.
* M. A. Epton and B. Dembart, *Multipole Translation Theory for the Three-Dimensional Laplace and
  Helmholtz Equations*, SIAM J. Sci. Comput. **16** (1995), no. 4, 865–897.
  DOI: `10.1137/0916051`.
-/

public section

namespace PaperLib.Analysis.PDE

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

section CrossProductBilinearity

/-- Left additivity `(u₁ + u₂) × v = u₁ × v + u₂ × v` of `crossVec3C`. -/
theorem crossVec3C_add_left (u₁ u₂ v : Vec3C) :
    crossVec3C (u₁ + u₂) v = crossVec3C u₁ v + crossVec3C u₂ v := by
  ext j; fin_cases j <;> simp [crossVec3C_apply_zero, crossVec3C_apply_one,
    crossVec3C_apply_two] <;> ring

/-- Right additivity `u × (v₁ + v₂) = u × v₁ + u × v₂` of `crossVec3C`. -/
theorem crossVec3C_add_right (u v₁ v₂ : Vec3C) :
    crossVec3C u (v₁ + v₂) = crossVec3C u v₁ + crossVec3C u v₂ := by
  ext j; fin_cases j <;> simp [crossVec3C_apply_zero, crossVec3C_apply_one,
    crossVec3C_apply_two] <;> ring

/-- Left complex homogeneity `(c • u) × v = c • (u × v)` of `crossVec3C`. -/
@[simp] theorem crossVec3C_smul_left (c : ℂ) (u v : Vec3C) :
    crossVec3C (c • u) v = c • crossVec3C u v := by
  ext j; fin_cases j <;> simp [crossVec3C_apply_zero, crossVec3C_apply_one,
    crossVec3C_apply_two] <;> ring

/-- Right complex homogeneity `u × (c • v) = c • (u × v)` of `crossVec3C`. -/
@[simp] theorem crossVec3C_smul_right (c : ℂ) (u v : Vec3C) :
    crossVec3C u (c • v) = c • crossVec3C u v := by
  ext j; fin_cases j <;> simp [crossVec3C_apply_zero, crossVec3C_apply_one,
    crossVec3C_apply_two] <;> ring

end CrossProductBilinearity

section HelmholtzKernel3D

/-- Three-dimensional outgoing Helmholtz fundamental kernel
$G_k(r, r') = e^{i k \|r - r'\|} / (4\pi \|r - r'\|)$ (totalized to $0$ at $r = r'$). -/
noncomputable def helmholtzKernel3D (k : ℂ) (r r' : Euclid3) : ℂ :=
  Complex.exp (Complex.I * k * (‖r - r'‖ : ℂ)) / (4 * Real.pi * (‖r - r'‖ : ℂ))

/-- Defining formula for `helmholtzKernel3D`. -/
lemma helmholtzKernel3D_def (k : ℂ) (r r' : Euclid3) :
    helmholtzKernel3D k r r' =
      Complex.exp (Complex.I * k * (‖r - r'‖ : ℂ)) / (4 * Real.pi * (‖r - r'‖ : ℂ)) := by rfl

/-- Totalized value of `helmholtzKernel3D` at coincidence $r = r'$ is $0$. -/
@[simp, grind =] theorem helmholtzKernel3D_self (k : ℂ) (r : Euclid3) :
    helmholtzKernel3D k r r = 0 := by
  simp [helmholtzKernel3D_def]

/-- Symmetry $G_k(r, r') = G_k(r', r)$ of the three-dimensional outgoing Helmholtz kernel. -/
theorem helmholtzKernel3D_comm (k : ℂ) (r r' : Euclid3) :
    helmholtzKernel3D k r r' = helmholtzKernel3D k r' r := by
  simp [helmholtzKernel3D_def, norm_sub_rev]

/-- Exact modulus $\|G_k(r, r')\| = e^{-\mathrm{Im}(k)\|r - r'\|} / (4\pi \|r - r'\|)$
(holding for all $r, r'$ under totalized division by zero). -/
theorem norm_helmholtzKernel3D (k : ℂ) (r r' : Euclid3) :
    ‖helmholtzKernel3D k r r'‖ = Real.exp (-k.im * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖) := by
  rw [helmholtzKernel3D_def, norm_div, Complex.norm_exp]
  have hre : (Complex.I * k * (‖r - r'‖ : ℂ)).re = -k.im * ‖r - r'‖ := by
    simp [Complex.mul_re]
  have hden : ‖(4 : ℂ) * (Real.pi : ℂ) * (‖r - r'‖ : ℂ)‖ = 4 * Real.pi * ‖r - r'‖ := by
    simp [Complex.norm_real, abs_of_nonneg Real.pi_pos.le]
  rw [hre, hden]

/-- Nonvanishing $G_k(r, r') \ne 0$ away from the diagonal $r = r'$. -/
theorem helmholtzKernel3D_ne_zero (k : ℂ) {r r' : Euclid3} (h : r ≠ r') :
    helmholtzKernel3D k r r' ≠ 0 := by
  rw [helmholtzKernel3D_def]
  have hnorm : (‖r - r'‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  have hden : (4 : ℂ) * (Real.pi : ℂ) * (‖r - r'‖ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hnorm
  exact div_ne_zero (Complex.exp_ne_zero _) hden

/-- At wavenumber $k = 0$, `helmholtzKernel3D 0 r r'` coincides with the three-dimensional
Newtonian kernel `TauCeti.newtonianKernel 3 (r - r')`. -/
theorem helmholtzKernel3D_zero_eq_newtonianKernel (r r' : Euclid3) :
    helmholtzKernel3D 0 r r' = (TauCeti.newtonianKernel 3 (r - r') : ℂ) := by
  rw [helmholtzKernel3D_def, TauCeti.newtonianKernel_three]
  simp only [mul_zero, zero_mul, Complex.exp_zero, one_div, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma hasDerivAt_helmholtzScalar (k : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.I * k * w) / (4 * Real.pi * w))
      ((Complex.I * k - z⁻¹) * (Complex.exp (Complex.I * k * z) / (4 * Real.pi * z))) z := by
  have hpi : (4 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hden_ne : (4 : ℂ) * (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero hpi hz
  have hnum : HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.I * k * w))
      (Complex.exp (Complex.I * k * z) * (Complex.I * k)) z := by
    simpa using ((hasDerivAt_id z).const_mul (Complex.I * k)).cexp
  have hden : HasDerivAt (fun w : ℂ ↦ (4 : ℂ) * (Real.pi : ℂ) * w)
      ((4 : ℂ) * (Real.pi : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul ((4 : ℂ) * (Real.pi : ℂ))
  refine (hnum.div hden hden_ne).congr_deriv ?_
  field_simp [hpi, hz]

private lemma hasFDerivAt_ofReal_norm_sub {r r' : Euclid3} (h : r ≠ r') :
    HasFDerivAt (fun x : Euclid3 ↦ (‖x - r'‖ : ℂ))
      (‖r - r'‖⁻¹ • Complex.ofRealCLM.comp (innerSL ℝ (r - r'))) r := by
  have hsub : HasFDerivAt (fun x : Euclid3 ↦ x - r') (ContinuousLinearMap.id ℝ Euclid3) r :=
    (hasFDerivAt_id r).sub_const r'
  have hnorm : HasFDerivAt (fun x : Euclid3 ↦ ‖x - r'‖)
      (‖r - r'‖⁻¹ • innerSL ℝ (r - r')) r := by
    convert (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr h)).comp r hsub using 1
    · ext x; rfl
    · rw [ContinuousLinearMap.comp_id]
  have hclm := Complex.ofRealCLM.hasFDerivAt.comp r hnorm
  refine hclm.congr_fderiv ?_
  ext v
  simp [ContinuousLinearMap.comp_apply]

/-- Fréchet differentiability and explicit real Fréchet derivative of `x ↦ helmholtzKernel3D k x r'`
away from the pole $r = r'$. -/
theorem hasFDerivAt_helmholtzKernel3D (k : ℂ) {r r' : Euclid3} (h : r ≠ r') :
    HasFDerivAt (fun x ↦ helmholtzKernel3D k x r')
      ((((Complex.I * k - (‖r - r'‖⁻¹ : ℂ)) / (‖r - r'‖ : ℂ)) * helmholtzKernel3D k r r') •
        Complex.ofRealCLM.comp (innerSL ℝ (r - r'))) r := by
  have hz : (‖r - r'‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  have hcomp := (hasDerivAt_helmholtzScalar k hz).comp_hasFDerivAt r
    (hasFDerivAt_ofReal_norm_sub h)
  have heq : (fun x : Euclid3 ↦ helmholtzKernel3D k x r') =
      (fun w : ℂ ↦ Complex.exp (Complex.I * k * w) / (4 * Real.pi * w)) ∘
        fun x : Euclid3 ↦ (‖x - r'‖ : ℂ) := by
    ext x; simp [helmholtzKernel3D_def]
  rw [heq]
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, Complex.real_smul, helmholtzKernel3D_def, Complex.ofReal_inv]
  ring

/-- Exact complex spatial gradient of `x ↦ helmholtzKernel3D k x r'` at $r \ne r'$. -/
theorem classicalGradScalar3C_helmholtzKernel3D (k : ℂ) {r r' : Euclid3} (h : r ≠ r') :
    classicalGradScalar3C (fun x ↦ helmholtzKernel3D k x r') r =
      (((Complex.I * k - (‖r - r'‖⁻¹ : ℂ)) / (‖r - r'‖ : ℂ)) * helmholtzKernel3D k r r') •
        realToVec3C (r - r') := by
  ext j
  rw [classicalGradScalar3C_apply, partialDerivComplex_apply,
    (hasFDerivAt_helmholtzKernel3D k h).fderiv]
  simp [PiLp.smul_apply, smul_eq_mul, realToVec3C_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right]

/-- Smoothness $C^\infty$ of `x ↦ helmholtzKernel3D k x r'` at every point $r \ne r'$. -/
theorem contDiffAt_helmholtzKernel3D (k : ℂ) {r r' : Euclid3} (h : r ≠ r') :
    ContDiffAt ℝ ∞ (fun x ↦ helmholtzKernel3D k x r') r := by
  have heq : (fun x : Euclid3 ↦ helmholtzKernel3D k x r') =
      fun x ↦ Complex.exp (Complex.I * k * (‖x - r'‖ : ℂ)) *
        ((4 * Real.pi * (‖x - r'‖ : ℂ))⁻¹) := by
    ext x; rw [helmholtzKernel3D_def, div_eq_mul_inv]
  rw [heq]
  have hnorm : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ ‖x - r'‖) r := by
    convert (contDiffAt_norm ℝ (sub_ne_zero.mpr h)).comp r (contDiffAt_id.sub contDiffAt_const)
      using 1
    ext x; rfl
  have hcnorm : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ (‖x - r'‖ : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r hnorm
  have hnum : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ Complex.exp (Complex.I * k * (‖x - r'‖ : ℂ))) r :=
    Complex.contDiff_exp.contDiffAt.comp r (contDiffAt_const.mul hcnorm)
  have hden : ContDiffAt ℝ ∞ (fun x : Euclid3 ↦ (4 : ℂ) * (Real.pi : ℂ) * (‖x - r'‖ : ℂ)) r :=
    contDiffAt_const.mul hcnorm
  have hden_ne : (4 : ℂ) * (Real.pi : ℂ) * (‖r - r'‖ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))
  exact hnum.mul ((contDiffAt_inv ℂ hden_ne).restrict_scalars ℝ |>.comp r hden)

private noncomputable def helmholtzRadialCoeff (k : ℂ) (z : ℂ) : ℂ :=
  ((Complex.I * k - z⁻¹) / z) * (Complex.exp (Complex.I * k * z) / (4 * Real.pi * z))

private lemma hasDerivAt_helmholtzRadialCoeff (k : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (helmholtzRadialCoeff k)
      ((-(k ^ 2) * z⁻¹ - 3 * Complex.I * k * z⁻¹ ^ 2 + 3 * z⁻¹ ^ 3) *
        (Complex.exp (Complex.I * k * z) / (4 * Real.pi * z))) z := by
  have hf : HasDerivAt (fun w : ℂ ↦ (Complex.I * k - w⁻¹) / w)
      (-Complex.I * k * z⁻¹ ^ 2 + 2 * z⁻¹ ^ 3) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ Complex.I * k - w⁻¹) (0 - -(z ^ 2)⁻¹) z :=
      (hasDerivAt_const z (Complex.I * k)).fun_sub (hasDerivAt_inv hz)
    refine (h1.div (hasDerivAt_id' z) hz).congr_deriv ?_
    field_simp [hz]
    ring
  have hg := hasDerivAt_helmholtzScalar k hz
  refine (hf.mul hg).congr_deriv ?_
  field_simp [hz]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Pointwise homogeneous Helmholtz equation
$(\Delta + k^2) G_k(\cdot, r') = 0$ away from the pole $r = r'$. -/
theorem helmholtzKernel3D_pde (k : ℂ) {r r' : Euclid3} (h : r ≠ r') :
    (∑ j : Fin 3, partialDerivComplex j
      (partialDerivComplex j (fun x ↦ helmholtzKernel3D k x r')) r) +
      k ^ 2 * helmholtzKernel3D k r r' = 0 := by
  set t₀ : ℝ := ‖r - r'‖
  have ht₀ : t₀ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hz : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀
  have hrad_fderiv := (hasDerivAt_helmholtzRadialCoeff k hz).comp_hasFDerivAt r
    (hasFDerivAt_ofReal_norm_sub h)
  have hj_deriv : ∀ j : Fin 3,
      partialDerivComplex j (partialDerivComplex j (fun x ↦ helmholtzKernel3D k x r')) r =
        ((-(k ^ 2) * (t₀ : ℂ)⁻¹ - 3 * Complex.I * k * (t₀ : ℂ)⁻¹ ^ 2 + 3 * (t₀ : ℂ)⁻¹ ^ 3) *
          helmholtzKernel3D k r r') * (((r - r') j : ℂ) ^ 2 / (t₀ : ℂ)) +
          helmholtzRadialCoeff k (t₀ : ℂ) := by
    intro j
    have hev : partialDerivComplex j (fun x ↦ helmholtzKernel3D k x r') =ᶠ[𝓝 r]
        fun x ↦ helmholtzRadialCoeff k (‖x - r'‖ : ℂ) * ((x - r') j : ℂ) := by
      filter_upwards [eventually_ne_nhds h] with x hx
      rw [← classicalGradScalar3C_apply, classicalGradScalar3C_helmholtzKernel3D k hx]
      simp [PiLp.smul_apply, smul_eq_mul, realToVec3C_apply, helmholtzRadialCoeff,
        helmholtzKernel3D_def]
    have hproj : HasFDerivAt (fun x : Euclid3 ↦ ((x - r') j : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ)) r :=
      Complex.ofRealCLM.hasFDerivAt.comp r
        ((EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp r
          ((hasFDerivAt_id r).sub_const r'))
    have hprod := hrad_fderiv.mul hproj
    change HasFDerivAt (fun x ↦ helmholtzRadialCoeff k (‖x - r'‖ : ℂ) * ((x - r') j : ℂ))
      _ r at hprod
    have hep : (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ) (EuclideanSpace.single j 1) = 1 := by
      simp
    rw [partialDerivComplex_apply, hev.fderiv_eq, hprod.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, hep, smul_eq_mul,
      Complex.real_smul, Function.comp_apply, Complex.ofReal_one, mul_one, ← Complex.ofReal_inv]
    rw [helmholtzRadialCoeff, helmholtzKernel3D_def]
    simp only [show (‖r - r'‖ : ℂ) = (t₀ : ℂ) from rfl, Complex.ofReal_inv]
    field_simp [hz]
    ring
  simp_rw [hj_deriv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_sq : (∑ j : Fin 3, ((r - r') j : ℂ) ^ 2 / (t₀ : ℂ)) = (t₀ : ℂ) := by
    rw [← Finset.sum_div]
    have hreal : (∑ j : Fin 3, ((r - r') j : ℂ) ^ 2) = (t₀ : ℂ) ^ 2 := by
      have hn := EuclideanSpace.norm_sq_eq (r - r')
      simp only [Real.norm_eq_abs, sq_abs] at hn
      norm_cast
      exact hn.symm
    rw [hreal, pow_two, mul_div_cancel_right₀ _ hz]
  rw [hsum_sq, helmholtzRadialCoeff, ← helmholtzKernel3D_def]
  field_simp [hz]
  ring

end HelmholtzKernel3D

section SurfaceIntegralOperators

variable (Γ : GaussGreenBundle 3) (nHatObs : Euclid3 → Euclid3) (k : ℂ)

/-- Tangential EFIE vector potential
$\mathcal{T}_s(\Gamma, \hat{n}_{\mathrm{obs}}, k, J)(r) = \hat{n}_{\mathrm{obs}}(r)^{\mathbb{C}}
\times \int_{\Gamma_0} G_k(r, r') J(r')\,d\sigma(r')$. -/
noncomputable def efieVectorPotential (J : Euclid3 → Vec3C) (r : Euclid3) : Vec3C :=
  crossVec3C (realToVec3C (nHatObs r))
    (∫ r' in Γ.boundarySet, helmholtzKernel3D k r r' • J r' ∂Γ.boundaryMeasure)

/-- Unfolding formula for `efieVectorPotential`. -/
lemma efieVectorPotential_def (J : Euclid3 → Vec3C) (r : Euclid3) :
    efieVectorPotential Γ nHatObs k J r =
      crossVec3C (realToVec3C (nHatObs r))
        (∫ r' in Γ.boundarySet, helmholtzKernel3D k r r' • J r' ∂Γ.boundaryMeasure) := by rfl

/-- Vanishing of `efieVectorPotential` at zero surface current. -/
@[simp, grind =] theorem efieVectorPotential_zero (r : Euclid3) :
    efieVectorPotential Γ nHatObs k 0 r = 0 := by
  simp [efieVectorPotential_def]

/-- Complex homogeneity of `efieVectorPotential` in the surface current `J`. -/
@[simp, grind =] theorem efieVectorPotential_smul (c : ℂ) (J : Euclid3 → Vec3C) (r : Euclid3) :
    efieVectorPotential Γ nHatObs k (c • J) r = c • efieVectorPotential Γ nHatObs k J r := by
  rw [efieVectorPotential_def, efieVectorPotential_def]
  have hfun : (fun r' ↦ helmholtzKernel3D k r r' • (c • J) r') =
      fun r' ↦ c • (helmholtzKernel3D k r r' • J r') := by
    ext r'; rw [Pi.smul_apply, smul_comm]
  rw [hfun, integral_smul, crossVec3C_smul_right]

/-- Additivity of `efieVectorPotential` under integrability of both kernel-weighted currents. -/
theorem efieVectorPotential_add {J₁ J₂ : Euclid3 → Vec3C} {r : Euclid3}
    (h₁ : IntegrableOn (fun r' ↦ helmholtzKernel3D k r r' • J₁ r') Γ.boundarySet
      Γ.boundaryMeasure)
    (h₂ : IntegrableOn (fun r' ↦ helmholtzKernel3D k r r' • J₂ r') Γ.boundarySet
      Γ.boundaryMeasure) :
    efieVectorPotential Γ nHatObs k (J₁ + J₂) r =
      efieVectorPotential Γ nHatObs k J₁ r + efieVectorPotential Γ nHatObs k J₂ r := by
  rw [efieVectorPotential_def, efieVectorPotential_def, efieVectorPotential_def]
  have hfun : (fun r' ↦ helmholtzKernel3D k r r' • (J₁ + J₂) r') =
      fun r' ↦ helmholtzKernel3D k r r' • J₁ r' + helmholtzKernel3D k r r' • J₂ r' := by
    ext r'; simp [smul_add]
  rw [hfun, integral_add h₁ h₂, crossVec3C_add_right]

/-- EFIE scalar potential $\Phi_{\mathrm{EFIE}}(\Gamma, k, \rho)(r) =
\int_{\Gamma_0} G_k(r, r') \rho(r')\,d\sigma(r')$. -/
noncomputable def efieScalarPotential (rho : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  ∫ r' in Γ.boundarySet, helmholtzKernel3D k r r' * rho r' ∂Γ.boundaryMeasure

/-- Unfolding formula for `efieScalarPotential`. -/
lemma efieScalarPotential_def (rho : Euclid3 → ℂ) (r : Euclid3) :
    efieScalarPotential Γ k rho r =
      ∫ r' in Γ.boundarySet, helmholtzKernel3D k r r' * rho r' ∂Γ.boundaryMeasure := by rfl

/-- Vanishing of `efieScalarPotential` at zero charge density. -/
@[simp, grind =] theorem efieScalarPotential_zero (r : Euclid3) :
    efieScalarPotential Γ k 0 r = 0 := by
  simp [efieScalarPotential_def]

/-- Complex homogeneity of `efieScalarPotential` in the scalar density `rho`. -/
@[simp, grind =] theorem efieScalarPotential_smul (c : ℂ) (rho : Euclid3 → ℂ) (r : Euclid3) :
    efieScalarPotential Γ k (c • rho) r = c • efieScalarPotential Γ k rho r := by
  rw [efieScalarPotential_def, efieScalarPotential_def]
  have hfun : (fun r' ↦ helmholtzKernel3D k r r' * (c • rho) r') =
      fun r' ↦ c • (helmholtzKernel3D k r r' * rho r') := by
    ext r'; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfun, integral_smul]

/-- Additivity of `efieScalarPotential` under integrability of both kernel-weighted densities. -/
theorem efieScalarPotential_add {rho₁ rho₂ : Euclid3 → ℂ} {r : Euclid3}
    (h₁ : IntegrableOn (fun r' ↦ helmholtzKernel3D k r r' * rho₁ r') Γ.boundarySet
      Γ.boundaryMeasure)
    (h₂ : IntegrableOn (fun r' ↦ helmholtzKernel3D k r r' * rho₂ r') Γ.boundarySet
      Γ.boundaryMeasure) :
    efieScalarPotential Γ k (rho₁ + rho₂) r =
      efieScalarPotential Γ k rho₁ r + efieScalarPotential Γ k rho₂ r := by
  rw [efieScalarPotential_def, efieScalarPotential_def, efieScalarPotential_def]
  have hfun : (fun r' ↦ helmholtzKernel3D k r r' * (rho₁ + rho₂) r') =
      fun r' ↦ helmholtzKernel3D k r r' * rho₁ r' + helmholtzKernel3D k r r' * rho₂ r' := by
    ext r'; simp [mul_add]
  rw [hfun, integral_add h₁ h₂]

/-- Tangential EFIE scalar-gradient potential
$\mathcal{T}_h(\Gamma, \hat{n}_{\mathrm{obs}}, k, \rho)(r) = \hat{n}_{\mathrm{obs}}(r)^{\mathbb{C}}
\times \nabla(\Phi_{\mathrm{EFIE}}(\Gamma, k, \rho))(r)$. -/
noncomputable def efieScalarGradPotential (rho : Euclid3 → ℂ) (r : Euclid3) : Vec3C :=
  crossVec3C (realToVec3C (nHatObs r)) (classicalGradScalar3C (efieScalarPotential Γ k rho) r)

/-- Unfolding formula for `efieScalarGradPotential`. -/
lemma efieScalarGradPotential_def (rho : Euclid3 → ℂ) (r : Euclid3) :
    efieScalarGradPotential Γ nHatObs k rho r =
      crossVec3C (realToVec3C (nHatObs r))
        (classicalGradScalar3C (efieScalarPotential Γ k rho) r) := by rfl

private lemma fderiv_complex_const_smul (c : ℂ) (f : Euclid3 → ℂ) (r : Euclid3) :
    fderiv ℝ (fun y ↦ c * f y) r = c • fderiv ℝ f r := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f r
    · have hcL : (fun y : Euclid3 ↦ c * f y) = (ContinuousLinearMap.lsmul ℝ ℂ c) ∘ f := rfl
      rw [hcL, ((ContinuousLinearMap.lsmul ℝ ℂ c).hasFDerivAt.comp r hf.hasFDerivAt).fderiv]
      ext v; simp
    · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * f y) r := by
        intro hd
        have heq : f = fun y ↦ c⁻¹ * (c * f y) := by ext y; simp [hc]
        exact hf (heq ▸ hd.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf,
        smul_zero]

/-- Vanishing of `efieScalarGradPotential` at zero charge density. -/
@[simp, grind =] theorem efieScalarGradPotential_zero (r : Euclid3) :
    efieScalarGradPotential Γ nHatObs k 0 r = 0 := by
  have hfun : efieScalarPotential Γ k 0 = 0 := funext (efieScalarPotential_zero Γ k)
  rw [efieScalarGradPotential_def, hfun]
  have hgrad : classicalGradScalar3C (0 : Euclid3 → ℂ) r = 0 := by
    ext j; simp [classicalGradScalar3C_apply, partialDerivComplex_apply]
  rw [hgrad, crossVec3C_zero_right]

/-- Complex homogeneity of `efieScalarGradPotential` in the scalar density `rho`. -/
@[simp, grind =] theorem efieScalarGradPotential_smul (c : ℂ) (rho : Euclid3 → ℂ) (r : Euclid3) :
    efieScalarGradPotential Γ nHatObs k (c • rho) r =
      c • efieScalarGradPotential Γ nHatObs k rho r := by
  have hfun : efieScalarPotential Γ k (c • rho) = fun y ↦ c * efieScalarPotential Γ k rho y :=
    funext fun y ↦ efieScalarPotential_smul Γ k c rho y
  rw [efieScalarGradPotential_def, efieScalarGradPotential_def, hfun]
  have hgrad : classicalGradScalar3C (fun y ↦ c * efieScalarPotential Γ k rho y) r =
      c • classicalGradScalar3C (efieScalarPotential Γ k rho) r := by
    ext j
    simp only [classicalGradScalar3C_apply, partialDerivComplex_apply, fderiv_complex_const_smul,
      PiLp.smul_apply, smul_apply, smul_eq_mul]
  rw [hgrad, crossVec3C_smul_right]

/-- Additivity of `efieScalarGradPotential` under local integrability and differentiability of both
constituent scalar potentials at `r`. -/
theorem efieScalarGradPotential_add {rho₁ rho₂ : Euclid3 → ℂ} {r : Euclid3}
    (h₁ : ∀ᶠ y in 𝓝 r, IntegrableOn (fun r' ↦ helmholtzKernel3D k y r' * rho₁ r')
      Γ.boundarySet Γ.boundaryMeasure)
    (h₂ : ∀ᶠ y in 𝓝 r, IntegrableOn (fun r' ↦ helmholtzKernel3D k y r' * rho₂ r')
      Γ.boundarySet Γ.boundaryMeasure)
    (hd₁ : DifferentiableAt ℝ (efieScalarPotential Γ k rho₁) r)
    (hd₂ : DifferentiableAt ℝ (efieScalarPotential Γ k rho₂) r) :
    efieScalarGradPotential Γ nHatObs k (rho₁ + rho₂) r =
      efieScalarGradPotential Γ nHatObs k rho₁ r + efieScalarGradPotential Γ nHatObs k rho₂ r := by
  have hev : efieScalarPotential Γ k (rho₁ + rho₂) =ᶠ[𝓝 r]
      efieScalarPotential Γ k rho₁ + efieScalarPotential Γ k rho₂ := by
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    exact efieScalarPotential_add Γ k hy₁ hy₂
  have hfd : fderiv ℝ (efieScalarPotential Γ k (rho₁ + rho₂)) r =
      fderiv ℝ (efieScalarPotential Γ k rho₁) r + fderiv ℝ (efieScalarPotential Γ k rho₂) r := by
    rw [hev.fderiv_eq, fderiv_add hd₁ hd₂]
  have hgrad : classicalGradScalar3C (efieScalarPotential Γ k (rho₁ + rho₂)) r =
      classicalGradScalar3C (efieScalarPotential Γ k rho₁) r +
        classicalGradScalar3C (efieScalarPotential Γ k rho₂) r := by
    ext j
    simp [classicalGradScalar3C_apply, partialDerivComplex_apply, hfd]
  rw [efieScalarGradPotential_def, efieScalarGradPotential_def, efieScalarGradPotential_def,
    hgrad, crossVec3C_add_right]

/-- Full tangential electric field integral operator
$\mathcal{T}(\Gamma, \hat{n}_{\mathrm{obs}}, k, J, \rho)(r) = (ik)\,\mathcal{T}_s(J)(r) -
(ik)^{-1}\,\mathcal{T}_h(\rho)(r)$. -/
noncomputable def efieOperator (J : Euclid3 → Vec3C) (rho : Euclid3 → ℂ) (r : Euclid3) : Vec3C :=
  (Complex.I * k) • efieVectorPotential Γ nHatObs k J r -
    (Complex.I * k)⁻¹ • efieScalarGradPotential Γ nHatObs k rho r

/-- Unfolding formula for `efieOperator`. -/
lemma efieOperator_def (J : Euclid3 → Vec3C) (rho : Euclid3 → ℂ) (r : Euclid3) :
    efieOperator Γ nHatObs k J rho r =
      (Complex.I * k) • efieVectorPotential Γ nHatObs k J r -
        (Complex.I * k)⁻¹ • efieScalarGradPotential Γ nHatObs k rho r := by rfl

/-- Vanishing of `efieOperator` at zero current and zero charge density. -/
@[simp, grind =] theorem efieOperator_zero (r : Euclid3) :
    efieOperator Γ nHatObs k 0 0 r = 0 := by
  simp [efieOperator_def]

/-- Complex homogeneity of `efieOperator` in `(J, rho)`. -/
@[simp] theorem efieOperator_smul (c : ℂ) (J : Euclid3 → Vec3C) (rho : Euclid3 → ℂ)
    (r : Euclid3) :
    efieOperator Γ nHatObs k (c • J) (c • rho) r = c • efieOperator Γ nHatObs k J rho r := by
  rw [efieOperator_def, efieOperator_def, efieVectorPotential_smul, efieScalarGradPotential_smul,
    smul_sub, smul_comm (Complex.I * k) c, smul_comm (Complex.I * k)⁻¹ c]

/-- Additivity of `efieOperator` under integrability of vector currents and local integrability and
differentiability of scalar potentials. -/
theorem efieOperator_add {J₁ J₂ : Euclid3 → Vec3C} {rho₁ rho₂ : Euclid3 → ℂ} {r : Euclid3}
    (hJ₁ : IntegrableOn (fun r' ↦ helmholtzKernel3D k r r' • J₁ r') Γ.boundarySet
      Γ.boundaryMeasure)
    (hJ₂ : IntegrableOn (fun r' ↦ helmholtzKernel3D k r r' • J₂ r') Γ.boundarySet
      Γ.boundaryMeasure)
    (hρ₁ : ∀ᶠ y in 𝓝 r, IntegrableOn (fun r' ↦ helmholtzKernel3D k y r' * rho₁ r')
      Γ.boundarySet Γ.boundaryMeasure)
    (hρ₂ : ∀ᶠ y in 𝓝 r, IntegrableOn (fun r' ↦ helmholtzKernel3D k y r' * rho₂ r')
      Γ.boundarySet Γ.boundaryMeasure)
    (hd₁ : DifferentiableAt ℝ (efieScalarPotential Γ k rho₁) r)
    (hd₂ : DifferentiableAt ℝ (efieScalarPotential Γ k rho₂) r) :
    efieOperator Γ nHatObs k (J₁ + J₂) (rho₁ + rho₂) r =
      efieOperator Γ nHatObs k J₁ rho₁ r + efieOperator Γ nHatObs k J₂ rho₂ r := by
  rw [efieOperator_def, efieOperator_def, efieOperator_def,
    efieVectorPotential_add Γ nHatObs k hJ₁ hJ₂,
    efieScalarGradPotential_add Γ nHatObs k hρ₁ hρ₂ hd₁ hd₂, smul_add, smul_add]
  abel

/-- MFIE kernel integrand $K_{\mathrm{MFIE}}(k, r, r', v) = \nabla_r G_k(r, r') \times v$. -/
noncomputable def mfieKernelIntegrand (k : ℂ) (r r' : Euclid3) (v : Vec3C) : Vec3C :=
  crossVec3C (classicalGradScalar3C (fun x ↦ helmholtzKernel3D k x r') r) v

/-- Unfolding formula for `mfieKernelIntegrand`. -/
lemma mfieKernelIntegrand_def (k : ℂ) (r r' : Euclid3) (v : Vec3C) :
    mfieKernelIntegrand k r r' v =
      crossVec3C (classicalGradScalar3C (fun x ↦ helmholtzKernel3D k x r') r) v := by rfl

/-- Vanishing of `mfieKernelIntegrand` at zero vector input. -/
@[simp, grind =] lemma mfieKernelIntegrand_zero (k : ℂ) (r r' : Euclid3) :
    mfieKernelIntegrand k r r' 0 = 0 := by
  simp [mfieKernelIntegrand_def]

/-- Complex homogeneity of `mfieKernelIntegrand` in `v`. -/
@[simp, grind =] lemma mfieKernelIntegrand_smul (k c : ℂ) (r r' : Euclid3) (v : Vec3C) :
    mfieKernelIntegrand k r r' (c • v) = c • mfieKernelIntegrand k r r' v := by
  simp [mfieKernelIntegrand_def]

/-- Additivity of `mfieKernelIntegrand` in `v`. -/
lemma mfieKernelIntegrand_add (k : ℂ) (r r' : Euclid3) (v₁ v₂ : Vec3C) :
    mfieKernelIntegrand k r r' (v₁ + v₂) =
      mfieKernelIntegrand k r r' v₁ + mfieKernelIntegrand k r r' v₂ := by
  rw [mfieKernelIntegrand_def, mfieKernelIntegrand_def, mfieKernelIntegrand_def,
    crossVec3C_add_right]

/-- Pointwise norm bound on `mfieKernelIntegrand k r r' v` away from $r = r'$. -/
theorem norm_mfieKernelIntegrand_le (k : ℂ) {r r' : Euclid3} (h : r ≠ r') (v : Vec3C) :
    ‖mfieKernelIntegrand k r r' v‖ ≤
      ‖Complex.I * k - (‖r - r'‖⁻¹ : ℂ)‖ * ‖helmholtzKernel3D k r r'‖ * ‖v‖ := by
  have hr : 0 < ‖r - r'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [mfieKernelIntegrand_def]
  refine (norm_crossVec3C_le _ _).trans ?_
  rw [classicalGradScalar3C_helmholtzKernel3D k h, norm_smul, norm_realToVec3C, norm_mul, norm_div]
  have hden : ‖(‖r - r'‖ : ℂ)‖ = ‖r - r'‖ := Complex.norm_of_nonneg hr.le
  rw [hden]
  field_simp [hr.ne']
  rfl

/-- Off-surface tangential MFIE operator
$\mathcal{K}_{\mathrm{off}}(\Gamma, \hat{n}_{\mathrm{obs}}, k, J)(r) =
-\hat{n}_{\mathrm{obs}}(r)^{\mathbb{C}} \times \int_{\Gamma_0}
\nabla_r G_k(r, r') \times J(r')\,d\sigma(r')$. -/
noncomputable def mfieOffSurfaceOperator (J : Euclid3 → Vec3C) (r : Euclid3) : Vec3C :=
  -crossVec3C (realToVec3C (nHatObs r))
    (∫ r' in Γ.boundarySet, mfieKernelIntegrand k r r' (J r') ∂Γ.boundaryMeasure)

/-- Unfolding formula for `mfieOffSurfaceOperator`. -/
lemma mfieOffSurfaceOperator_def (J : Euclid3 → Vec3C) (r : Euclid3) :
    mfieOffSurfaceOperator Γ nHatObs k J r =
      -crossVec3C (realToVec3C (nHatObs r))
        (∫ r' in Γ.boundarySet, mfieKernelIntegrand k r r' (J r') ∂Γ.boundaryMeasure) := by rfl

/-- Vanishing of `mfieOffSurfaceOperator` at zero current. -/
@[simp, grind =] theorem mfieOffSurfaceOperator_zero (r : Euclid3) :
    mfieOffSurfaceOperator Γ nHatObs k 0 r = 0 := by
  simp [mfieOffSurfaceOperator_def]

/-- Complex homogeneity of `mfieOffSurfaceOperator` in `J`. -/
@[simp, grind =] theorem mfieOffSurfaceOperator_smul (c : ℂ) (J : Euclid3 → Vec3C)
    (r : Euclid3) :
    mfieOffSurfaceOperator Γ nHatObs k (c • J) r =
      c • mfieOffSurfaceOperator Γ nHatObs k J r := by
  rw [mfieOffSurfaceOperator_def, mfieOffSurfaceOperator_def]
  have hfun : (fun r' ↦ mfieKernelIntegrand k r r' ((c • J) r')) =
      fun r' ↦ c • mfieKernelIntegrand k r r' (J r') := by
    ext r'; simp only [Pi.smul_apply, mfieKernelIntegrand_smul]
  rw [hfun, integral_smul, crossVec3C_smul_right, smul_neg]

/-- Additivity of `mfieOffSurfaceOperator` under integrability of both kernel integrands. -/
theorem mfieOffSurfaceOperator_add {J₁ J₂ : Euclid3 → Vec3C} {r : Euclid3}
    (h₁ : IntegrableOn (fun r' ↦ mfieKernelIntegrand k r r' (J₁ r')) Γ.boundarySet
      Γ.boundaryMeasure)
    (h₂ : IntegrableOn (fun r' ↦ mfieKernelIntegrand k r r' (J₂ r')) Γ.boundarySet
      Γ.boundaryMeasure) :
    mfieOffSurfaceOperator Γ nHatObs k (J₁ + J₂) r =
      mfieOffSurfaceOperator Γ nHatObs k J₁ r + mfieOffSurfaceOperator Γ nHatObs k J₂ r := by
  rw [mfieOffSurfaceOperator_def, mfieOffSurfaceOperator_def, mfieOffSurfaceOperator_def]
  have hfun : (fun r' ↦ mfieKernelIntegrand k r r' ((J₁ + J₂) r')) =
      fun r' ↦ mfieKernelIntegrand k r r' (J₁ r') + mfieKernelIntegrand k r r' (J₂ r') := by
    ext r'; simp only [Pi.add_apply, mfieKernelIntegrand_add]
  rw [hfun, integral_add h₁ h₂, crossVec3C_add_right, neg_add]

/-- Principal-value tangential MFIE operator
$\mathcal{K}_{\mathrm{p.v.}}(\Gamma, \hat{n}_{\mathrm{obs}}, k, J)(r) = \lim_{\varepsilon \to 0^+}
\bigl(-\hat{n}_{\mathrm{obs}}(r)^{\mathbb{C}} \times \int_{\Gamma_0 \setminus B(r, \varepsilon)}
\nabla_r G_k(r, r') \times J(r')\,d\sigma(r')\bigr)$. -/
noncomputable def mfiePVOperator (J : Euclid3 → Vec3C) (r : Euclid3) : Vec3C :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε ↦
    -crossVec3C (realToVec3C (nHatObs r))
      (∫ r' in Γ.boundarySet \ Metric.ball r ε, mfieKernelIntegrand k r r' (J r')
        ∂Γ.boundaryMeasure)

/-- Unfolding formula for `mfiePVOperator`. -/
lemma mfiePVOperator_def (J : Euclid3 → Vec3C) (r : Euclid3) :
    mfiePVOperator Γ nHatObs k J r =
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε ↦
        -crossVec3C (realToVec3C (nHatObs r))
          (∫ r' in Γ.boundarySet \ Metric.ball r ε, mfieKernelIntegrand k r r' (J r')
            ∂Γ.boundaryMeasure) := by rfl

/-- Vanishing of `mfiePVOperator` at zero current. -/
@[simp, grind =] theorem mfiePVOperator_zero (r : Euclid3) :
    mfiePVOperator Γ nHatObs k 0 r = 0 := by
  simp only [mfiePVOperator_def, mfieKernelIntegrand_zero, Pi.zero_apply, integral_zero,
    crossVec3C_zero_right, neg_zero]
  exact tendsto_const_nhds.limUnder_eq

end SurfaceIntegralOperators

section OffSurfaceDifferentiation

private lemma measurable_helmholtzKernel3D_right (k : ℂ) (y : Euclid3) :
    Measurable fun r' : Euclid3 ↦ helmholtzKernel3D k y r' := by
  have heq : (fun r' : Euclid3 ↦ helmholtzKernel3D k y r') =
      fun r' ↦ Complex.exp (Complex.I * k * (‖y - r'‖ : ℂ)) /
        (4 * Real.pi * (‖y - r'‖ : ℂ)) := by
    ext r'; rw [helmholtzKernel3D_def]
  rw [heq]
  have hn : Continuous fun r' : Euclid3 ↦ (‖y - r'‖ : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).norm
  exact (Complex.continuous_exp.comp (continuous_const.mul hn)).measurable.div
    (continuous_const.mul hn).measurable

private lemma measurable_helmholtzKernel3D_fderiv (k : ℂ) (y : Euclid3) :
    Measurable fun r' : Euclid3 ↦
      ((Complex.I * k - (‖y - r'‖⁻¹ : ℂ)) / (‖y - r'‖ : ℂ) * helmholtzKernel3D k y r') •
        Complex.ofRealCLM.comp (innerSL ℝ (y - r')) := by
  have hn : Measurable fun r' : Euclid3 ↦ (‖y - r'‖ : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).norm).measurable
  have hc : Measurable fun r' : Euclid3 ↦
      (Complex.I * k - (‖y - r'‖⁻¹ : ℂ)) / (‖y - r'‖ : ℂ) * helmholtzKernel3D k y r' :=
    ((measurable_const.sub (hn.inv)).div hn).mul (measurable_helmholtzKernel3D_right k y)
  have hlin : Continuous fun r' : Euclid3 ↦ Complex.ofRealCLM.comp (innerSL ℝ (y - r')) :=
    (ContinuousLinearMap.compL ℝ Euclid3 ℝ ℂ Complex.ofRealCLM).continuous.comp
      ((innerSL ℝ : Euclid3 →L[ℝ] Euclid3 →L[ℝ] ℝ).continuous.comp
        (continuous_const.sub continuous_id))
  exact hc.smul hlin.measurable

private lemma continuous_crossVec3C :
    Continuous fun p : Vec3C × Vec3C ↦ crossVec3C p.1 p.2 := by
  have heq : (fun p : Vec3C × Vec3C ↦ crossVec3C p.1 p.2) = fun p ↦ WithLp.toLp 2 ![
      p.1 1 * p.2 2 - p.1 2 * p.2 1,
      p.1 2 * p.2 0 - p.1 0 * p.2 2,
      p.1 0 * p.2 1 - p.1 1 * p.2 0] := by
    ext p j; fin_cases j <;> rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp (continuous_pi fun j ↦ ?_)
  have hc (i : Fin 3) : Continuous fun p : Vec3C × Vec3C ↦ p.1 i :=
    (EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).continuous.comp continuous_fst
  have hd (i : Fin 3) : Continuous fun p : Vec3C × Vec3C ↦ p.2 i :=
    (EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).continuous.comp continuous_snd
  fin_cases j
  · exact ((hc 1).mul (hd 2)).sub ((hc 2).mul (hd 1))
  · exact ((hc 2).mul (hd 0)).sub ((hc 0).mul (hd 2))
  · exact ((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))

private lemma measurable_offPoleGrad (k : ℂ) (r : Euclid3) :
    Measurable fun r' : Euclid3 ↦
      (((Complex.I * k - (‖r - r'‖⁻¹ : ℂ)) / (‖r - r'‖ : ℂ)) * helmholtzKernel3D k r r') •
        realToVec3C (r - r') := by
  have hn : Measurable fun r' : Euclid3 ↦ (‖r - r'‖ : ℂ) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id).norm).measurable
  have hc : Measurable fun r' : Euclid3 ↦
      ((Complex.I * k - (‖r - r'‖⁻¹ : ℂ)) / (‖r - r'‖ : ℂ)) * helmholtzKernel3D k r r' :=
    ((measurable_const.sub hn.inv).div hn).mul (measurable_helmholtzKernel3D_right k r)
  have hvec : Continuous fun r' : Euclid3 ↦ realToVec3C (r - r') := by
    have heq : (fun r' : Euclid3 ↦ realToVec3C (r - r')) =
        fun r' ↦ WithLp.toLp 2 fun j ↦ ((r - r') j : ℂ) := by
      ext r' j; rw [realToVec3C_apply]
    rw [heq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℂ)).comp (continuous_pi fun j ↦
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp
        (continuous_const.sub continuous_id)))
  exact hc.smul hvec.measurable

private lemma norm_ofReal_innerSL (x : Euclid3) :
    ‖Complex.ofRealCLM.comp (innerSL ℝ x)‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_real_inner_le_norm x v
  · by_cases hx : x = 0
    · simp [hx]
    · have h1 := (Complex.ofRealCLM.comp (innerSL ℝ x)).le_opNorm x
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖x‖)] at h1
      rw [pow_two] at h1
      exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hx)

/-- Off-surface integrability of `r' ↦ helmholtzKernel3D k r r' * rho r'` when `0 ≤ k.im` and
`δ ≤ ‖r - r'‖` on `Γ.boundarySet`. -/
theorem integrableOn_helmholtzKernel3D_mul_of_dist_ge (Γ : GaussGreenBundle 3) {k : ℂ}
    (hk : 0 ≤ k.im) {rho : Euclid3 → ℂ} {r : Euclid3} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ r' ∈ Γ.boundarySet, δ ≤ ‖r - r'‖) (hmeas : MeasurableSet Γ.boundarySet)
    (hrho : IntegrableOn rho Γ.boundarySet Γ.boundaryMeasure) :
    IntegrableOn (fun r' ↦ helmholtzKernel3D k r r' * rho r') Γ.boundarySet Γ.boundaryMeasure := by
  refine (hrho.norm.const_mul (4 * Real.pi * δ)⁻¹).mono'
    ((measurable_helmholtzKernel3D_right k r).aestronglyMeasurable.mul hrho.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hmeas] with r' hr'
  have hdr' : δ ≤ ‖r - r'‖ := hdist r' hr'
  rw [norm_mul, norm_helmholtzKernel3D]
  have hexp : Real.exp (-k.im * ‖r - r'‖) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (norm_nonneg _))
  have hkern : Real.exp (-k.im * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖) ≤ (4 * Real.pi * δ)⁻¹ := by
    rw [← one_div]
    exact div_le_div₀ zero_le_one hexp (by positivity) (by gcongr)
  exact mul_le_mul_of_nonneg_right hkern (norm_nonneg _)

/-- Off-surface integrability of `r' ↦ helmholtzKernel3D k r r' • J r'` when `0 ≤ k.im` and
`δ ≤ ‖r - r'‖` on `Γ.boundarySet`. -/
theorem integrableOn_helmholtzKernel3D_smul_of_dist_ge (Γ : GaussGreenBundle 3) {k : ℂ}
    (hk : 0 ≤ k.im) {J : Euclid3 → Vec3C} {r : Euclid3} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ r' ∈ Γ.boundarySet, δ ≤ ‖r - r'‖) (hmeas : MeasurableSet Γ.boundarySet)
    (hJ : IntegrableOn J Γ.boundarySet Γ.boundaryMeasure) :
    IntegrableOn (fun r' ↦ helmholtzKernel3D k r r' • J r') Γ.boundarySet Γ.boundaryMeasure := by
  refine (hJ.norm.const_mul (4 * Real.pi * δ)⁻¹).mono'
    ((measurable_helmholtzKernel3D_right k r).aestronglyMeasurable.smul hJ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hmeas] with r' hr'
  have hdr' : δ ≤ ‖r - r'‖ := hdist r' hr'
  rw [norm_smul, norm_helmholtzKernel3D]
  have hexp : Real.exp (-k.im * ‖r - r'‖) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (norm_nonneg _))
  have hkern : Real.exp (-k.im * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖) ≤ (4 * Real.pi * δ)⁻¹ := by
    rw [← one_div]
    exact div_le_div₀ zero_le_one hexp (by positivity) (by gcongr)
  exact mul_le_mul_of_nonneg_right hkern (norm_nonneg _)

/-- Off-surface integrability of `r' ↦ mfieKernelIntegrand k r r' (J r')` when `0 ≤ k.im` and
`δ ≤ ‖r - r'‖` on `Γ.boundarySet`. -/
theorem integrableOn_mfieKernelIntegrand_of_dist_ge (Γ : GaussGreenBundle 3) {k : ℂ}
    (hk : 0 ≤ k.im) {J : Euclid3 → Vec3C} {r : Euclid3} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ r' ∈ Γ.boundarySet, δ ≤ ‖r - r'‖) (hmeas : MeasurableSet Γ.boundarySet)
    (hJ : IntegrableOn J Γ.boundarySet Γ.boundaryMeasure) :
    IntegrableOn (fun r' ↦ mfieKernelIntegrand k r r' (J r')) Γ.boundarySet Γ.boundaryMeasure := by
  have hm_g : AEStronglyMeasurable
      (fun r' ↦ classicalGradScalar3C (fun x ↦ helmholtzKernel3D k x r') r)
      (Γ.boundaryMeasure.restrict Γ.boundarySet) := by
    refine (measurable_offPoleGrad k r).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem hmeas] with r' hr'
    have hdr' := hdist r' hr'
    have hne : r ≠ r' := fun heq ↦ by rw [heq, sub_self, norm_zero] at hdr'; linarith
    exact (classicalGradScalar3C_helmholtzKernel3D k hne).symm
  have hae : AEStronglyMeasurable (fun r' ↦ mfieKernelIntegrand k r r' (J r'))
      (Γ.boundaryMeasure.restrict Γ.boundarySet) := by
    have hcomp : (fun r' ↦ mfieKernelIntegrand k r r' (J r')) =
        (fun p : Vec3C × Vec3C ↦ crossVec3C p.1 p.2) ∘
          fun r' ↦ (classicalGradScalar3C (fun x ↦ helmholtzKernel3D k x r') r, J r') :=
      funext fun r' ↦ mfieKernelIntegrand_def k r r' (J r')
    rw [hcomp]
    exact continuous_crossVec3C.comp_aestronglyMeasurable (hm_g.prodMk hJ.aestronglyMeasurable)
  refine (hJ.norm.const_mul ((‖k‖ + δ⁻¹) / (4 * Real.pi * δ))).mono' hae ?_
  filter_upwards [ae_restrict_mem hmeas] with r' hr'
  have hdr' : δ ≤ ‖r - r'‖ := hdist r' hr'
  have hne : r ≠ r' := fun heq ↦ by rw [heq, sub_self, norm_zero] at hdr'; linarith
  have h1 := norm_mfieKernelIntegrand_le k hne (J r')
  have hfac : ‖Complex.I * k - (‖r - r'‖⁻¹ : ℂ)‖ ≤ ‖k‖ + δ⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr
  have hexp : Real.exp (-k.im * ‖r - r'‖) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (norm_nonneg _))
  have hkern : ‖helmholtzKernel3D k r r'‖ ≤ (4 * Real.pi * δ)⁻¹ := by
    rw [norm_helmholtzKernel3D, ← one_div]
    exact div_le_div₀ zero_le_one hexp (by positivity) (by gcongr)
  calc ‖mfieKernelIntegrand k r r' (J r')‖
    _ ≤ ‖Complex.I * k - (‖r - r'‖⁻¹ : ℂ)‖ * ‖helmholtzKernel3D k r r'‖ * ‖J r'‖ := h1
    _ ≤ (‖k‖ + δ⁻¹) * (4 * Real.pi * δ)⁻¹ * ‖J r'‖ := by gcongr
    _ = (‖k‖ + δ⁻¹) / (4 * Real.pi * δ) * ‖J r'‖ := by ring

private lemma norm_sub_ge_half_of_mem_ball {r y r' : Euclid3} {δ : ℝ}
    (hy : y ∈ Metric.ball r (δ / 2)) (hdist : δ ≤ ‖r - r'‖) :
    δ / 2 ≤ ‖y - r'‖ ∧ ‖r - r'‖ / 2 ≤ ‖y - r'‖ ∧ ‖y - r'‖ ≤ 3 / 2 * ‖r - r'‖ := by
  have hyr : ‖y - r‖ < δ / 2 := mem_ball_iff_norm.mp hy
  have htri₁ : ‖r - r'‖ ≤ ‖r - y‖ + ‖y - r'‖ := norm_sub_le_norm_sub_add_norm_sub r y r'
  have htri₂ : ‖y - r'‖ ≤ ‖y - r‖ + ‖r - r'‖ := norm_sub_le_norm_sub_add_norm_sub y r r'
  rw [norm_sub_rev r y] at htri₁
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma exp_neg_im_le_shift (k : ℂ) {a b d : ℝ} (hlo : a - d ≤ b) (hhi : b ≤ a + d) :
    Real.exp (-k.im * b) ≤ Real.exp (|k.im| * d) * Real.exp (-k.im * a) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rcases le_total 0 k.im with him | him
  · rw [abs_of_nonneg him]
    nlinarith
  · rw [abs_of_nonpos him]
    nlinarith

/-- Off-surface Fréchet differentiability of the EFIE scalar potential under a uniform distance
bound `δ ≤ ‖r - r'‖` on `Γ.boundarySet`. -/
theorem hasFDerivAt_efieScalarPotential_of_dist_ge (Γ : GaussGreenBundle 3) (k : ℂ)
    {rho : Euclid3 → ℂ} {r : Euclid3} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ r' ∈ Γ.boundarySet, δ ≤ ‖r - r'‖) (hmeas : MeasurableSet Γ.boundarySet)
    (hrho : IntegrableOn rho Γ.boundarySet Γ.boundaryMeasure) :
    HasFDerivAt (efieScalarPotential Γ k rho)
      (∫ r' in Γ.boundarySet,
        (rho r' * (((Complex.I * k - (‖r - r'‖⁻¹ : ℂ)) / (‖r - r'‖ : ℂ)) *
          helmholtzKernel3D k r r')) • Complex.ofRealCLM.comp (innerSL ℝ (r - r'))
        ∂Γ.boundaryMeasure) r := by
  let μ := Γ.boundaryMeasure.restrict Γ.boundarySet
  let F : Euclid3 → Euclid3 → ℂ := fun y r' ↦ helmholtzKernel3D k y r' * rho r'
  let F' : Euclid3 → Euclid3 → (Euclid3 →L[ℝ] ℂ) := fun y r' ↦
    (rho r' * (((Complex.I * k - (‖y - r'‖⁻¹ : ℂ)) / (‖y - r'‖ : ℂ)) *
      helmholtzKernel3D k y r')) • Complex.ofRealCLM.comp (innerSL ℝ (y - r'))
  have hF_meas : ∀ y : Euclid3, AEStronglyMeasurable (F y) μ := fun y ↦
    (measurable_helmholtzKernel3D_right k y).aestronglyMeasurable.mul hrho.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' r) μ := by
    have hsm := (hrho.aestronglyMeasurable).smul
      (measurable_helmholtzKernel3D_fderiv k r).aestronglyMeasurable
    refine hsm.congr (ae_of_all _ fun r' ↦ ?_)
    change rho r' • (((Complex.I * k - (‖r - r'‖⁻¹ : ℂ)) / (‖r - r'‖ : ℂ) *
      helmholtzKernel3D k r r') • Complex.ofRealCLM.comp (innerSL ℝ (r - r'))) = F' r r'
    rw [smul_smul]
  by_cases hint : Integrable (F r) μ
  · let C : ℝ := (‖k‖ + 2 * δ⁻¹) * (2 * Real.exp (|k.im| * (δ / 2)))
    have hbound_int : Integrable (fun r' ↦ C * ‖F r r'‖) μ := hint.norm.const_mul C
    have h_bound : ∀ᵐ r' ∂μ, ∀ y ∈ Metric.ball r (δ / 2), ‖F' y r'‖ ≤ C * ‖F r r'‖ := by
      filter_upwards [ae_restrict_mem hmeas] with r' hr' y hy
      obtain ⟨hdy_lo, hdy_half, _⟩ := norm_sub_ge_half_of_mem_ball hy (hdist r' hr')
      have hdr' : δ ≤ ‖r - r'‖ := hdist r' hr'
      have hrr'_pos : 0 < ‖r - r'‖ := hδ.trans_le hdr'
      have hyr_pos : 0 < ‖y - r'‖ := by linarith
      have hyr_dist : ‖r - r'‖ - δ / 2 ≤ ‖y - r'‖ ∧ ‖y - r'‖ ≤ ‖r - r'‖ + δ / 2 := by
        have hyr : ‖y - r‖ < δ / 2 := mem_ball_iff_norm.mp hy
        have h1 : ‖r - r'‖ ≤ ‖r - y‖ + ‖y - r'‖ := norm_sub_le_norm_sub_add_norm_sub r y r'
        have h2 : ‖y - r'‖ ≤ ‖y - r‖ + ‖r - r'‖ := norm_sub_le_norm_sub_add_norm_sub y r r'
        rw [norm_sub_rev r y] at h1
        exact ⟨by linarith, by linarith⟩
      have hexp := exp_neg_im_le_shift k hyr_dist.1 hyr_dist.2
      have hkern_le : ‖helmholtzKernel3D k y r'‖ ≤
          2 * Real.exp (|k.im| * (δ / 2)) * ‖helmholtzKernel3D k r r'‖ := by
        rw [norm_helmholtzKernel3D, norm_helmholtzKernel3D]
        calc Real.exp (-k.im * ‖y - r'‖) / (4 * Real.pi * ‖y - r'‖)
          _ ≤ (Real.exp (|k.im| * (δ / 2)) * Real.exp (-k.im * ‖r - r'‖)) /
              (4 * Real.pi * (‖r - r'‖ / 2)) := by
            exact div_le_div₀ (by positivity) hexp (by positivity) (by gcongr)
          _ = 2 * Real.exp (|k.im| * (δ / 2)) *
              (Real.exp (-k.im * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖)) := by ring
      have hc_le : ‖Complex.I * k - (‖y - r'‖⁻¹ : ℂ)‖ ≤ ‖k‖ + 2 * δ⁻¹ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hyr_pos.le)]
        have hinv : ‖y - r'‖⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (by positivity) hdy_lo
        linarith [show (δ / 2)⁻¹ = 2 * δ⁻¹ by ring]
      dsimp only [F', F]
      rw [norm_smul, norm_ofReal_innerSL, norm_mul, norm_mul, norm_div,
        Complex.norm_of_nonneg hyr_pos.le, norm_mul]
      have hcancel : ‖rho r'‖ * (‖Complex.I * k - (‖y - r'‖⁻¹ : ℂ)‖ / ‖y - r'‖ *
          ‖helmholtzKernel3D k y r'‖) * ‖y - r'‖ =
          ‖rho r'‖ * ‖Complex.I * k - (‖y - r'‖⁻¹ : ℂ)‖ * ‖helmholtzKernel3D k y r'‖ := by
        field_simp [hyr_pos.ne']
      rw [hcancel]
      calc ‖rho r'‖ * ‖Complex.I * k - (‖y - r'‖⁻¹ : ℂ)‖ * ‖helmholtzKernel3D k y r'‖
        _ ≤ ‖rho r'‖ * (‖k‖ + 2 * δ⁻¹) *
            (2 * Real.exp (|k.im| * (δ / 2)) * ‖helmholtzKernel3D k r r'‖) := by gcongr
        _ = C * (‖helmholtzKernel3D k r r'‖ * ‖rho r'‖) := by simp only [C]; ring
    have h_diff : ∀ᵐ r' ∂μ, ∀ y ∈ Metric.ball r (δ / 2), HasFDerivAt (F · r') (F' y r') y := by
      filter_upwards [ae_restrict_mem hmeas] with r' hr' y hy
      obtain ⟨hdy_lo, _, _⟩ := norm_sub_ge_half_of_mem_ball hy (hdist r' hr')
      have hyne : y ≠ r' := fun heq ↦ by rw [heq, sub_self, norm_zero] at hdy_lo; linarith
      have hd := (hasFDerivAt_helmholtzKernel3D k hyne).mul_const (rho r')
      refine hd.congr_fderiv ?_
      ext v
      simp only [F', smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds r (half_pos hδ)) (Eventually.of_forall hF_meas) hint hF'_meas
      h_bound hbound_int h_diff
  · have him_neg : k.im < 0 := by
      by_contra hge; push Not at hge
      exact hint (integrableOn_helmholtzKernel3D_mul_of_dist_ge Γ hge hδ hdist hmeas hrho)
    have h_none_y : ∀ y ∈ Metric.ball r (δ / 2), ¬ Integrable (F y) μ := by
      intro y hy hint_y
      apply hint
      refine (hint_y.norm.const_mul (3 / 2 * Real.exp (|k.im| * (δ / 2)))).mono' (hF_meas r) ?_
      filter_upwards [ae_restrict_mem hmeas] with r' hr'
      obtain ⟨hdy_lo, _, hdy_hi⟩ := norm_sub_ge_half_of_mem_ball hy (hdist r' hr')
      have hyr : ‖y - r‖ < δ / 2 := mem_ball_iff_norm.mp hy
      have h1 : ‖r - r'‖ ≤ ‖y - r'‖ + δ / 2 := by
        have := norm_sub_le_norm_sub_add_norm_sub r y r'
        rw [norm_sub_rev r y] at this; linarith
      have h2 : ‖y - r'‖ - δ / 2 ≤ ‖r - r'‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub y r r'
        linarith
      have hexp := exp_neg_im_le_shift k h2 h1
      have hdr' : 0 < ‖r - r'‖ := lt_of_lt_of_le hδ (hdist r' hr')
      have hyr_pos : 0 < ‖y - r'‖ := lt_of_lt_of_le (half_pos hδ) hdy_lo
      have hkern : Real.exp (-k.im * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖) ≤
          3 / 2 * Real.exp (|k.im| * (δ / 2)) *
            (Real.exp (-k.im * ‖y - r'‖) / (4 * Real.pi * ‖y - r'‖)) := by
        calc Real.exp (-k.im * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖)
          _ ≤ (Real.exp (|k.im| * (δ / 2)) * Real.exp (-k.im * ‖y - r'‖)) /
              (4 * Real.pi * (2 / 3 * ‖y - r'‖)) := by
            exact div_le_div₀ (by positivity) hexp (by positivity) (by gcongr; linarith)
          _ = 3 / 2 * Real.exp (|k.im| * (δ / 2)) *
              (Real.exp (-k.im * ‖y - r'‖) / (4 * Real.pi * ‖y - r'‖)) := by ring
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_helmholtzKernel3D, norm_helmholtzKernel3D]
      calc (Real.exp (-k.im * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖)) * ‖rho r'‖
        _ ≤ (3 / 2 * Real.exp (|k.im| * (δ / 2)) *
            (Real.exp (-k.im * ‖y - r'‖) / (4 * Real.pi * ‖y - r'‖))) * ‖rho r'‖ := by gcongr
        _ = 3 / 2 * Real.exp (|k.im| * (δ / 2)) *
            ((Real.exp (-k.im * ‖y - r'‖) / (4 * Real.pi * ‖y - r'‖)) * ‖rho r'‖) := by ring
    have hev_zero : efieScalarPotential Γ k rho =ᶠ[𝓝 r] 0 := by
      filter_upwards [Metric.ball_mem_nhds r (half_pos hδ)] with y hy
      exact integral_undef (h_none_y y hy)
    have hF'_not_int : ¬ Integrable (F' r) μ := by
      intro hint'
      apply hint
      let R : ℝ := 2 / (-k.im)
      have hR : 0 < R := div_pos two_pos (neg_pos.mpr him_neg)
      let S₁ : Set Euclid3 := Metric.ball r R
      have hS₁ : MeasurableSet S₁ := measurableSet_ball
      have hint₁ : IntegrableOn (F r) S₁ μ := by
        refine ((hrho.integrableOn (s := S₁)).norm.const_mul
          (Real.exp 2 / (4 * Real.pi * δ))).mono' ((hF_meas r).restrict) ?_
        filter_upwards [ae_restrict_mem hS₁, ae_restrict_of_ae (ae_restrict_mem hmeas)]
          with r' hr'₁ hr'
        have hdr' : δ ≤ ‖r - r'‖ := hdist r' hr'
        have hlt : ‖r - r'‖ < R := by simpa [S₁, mem_ball, dist_eq_norm, norm_sub_rev] using hr'₁
        have him_lt : -k.im * ‖r - r'‖ ≤ 2 := by
          have := mul_lt_mul_of_pos_left hlt (neg_pos.mpr him_neg)
          simpa [R, mul_div_cancel₀ _ (neg_pos.mpr him_neg).ne'] using this.le
        dsimp only [F]
        rw [norm_mul, norm_helmholtzKernel3D]
        have hexp : Real.exp (-k.im * ‖r - r'‖) ≤ Real.exp 2 := Real.exp_le_exp.mpr him_lt
        have hkern : Real.exp (-k.im * ‖r - r'‖) / (4 * Real.pi * ‖r - r'‖) ≤
            Real.exp 2 / (4 * Real.pi * δ) :=
          div_le_div₀ (by positivity) hexp (by positivity) (by gcongr)
        exact mul_le_mul_of_nonneg_right hkern (norm_nonneg _)
      have hint₂ : IntegrableOn (F r) S₁ᶜ μ := by
        refine ((hint'.integrableOn (s := S₁ᶜ)).norm.const_mul R).mono'
          ((hF_meas r).restrict) ?_
        filter_upwards [ae_restrict_mem hS₁.compl, ae_restrict_of_ae (ae_restrict_mem hmeas)]
          with r' hr'₂ hr'
        have hdr' : δ ≤ ‖r - r'‖ := hdist r' hr'
        have hge : R ≤ ‖r - r'‖ := by
          simpa [S₁, mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev] using hr'₂
        have hre : (-k.im) / 2 ≤ (Complex.I * k - (‖r - r'‖⁻¹ : ℂ)).re := by
          rw [← Complex.ofReal_inv]
          simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
            zero_sub, Complex.ofReal_re]
          have hinv : ‖r - r'‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR hge
          have hRinv : R⁻¹ = (-k.im) / 2 := by simp [R]
          linarith
        have hnorm_ge : (-k.im) / 2 ≤ ‖Complex.I * k - (‖r - r'‖⁻¹ : ℂ)‖ :=
          hre.trans (Complex.re_le_norm _)
        have hF'_norm : ‖F' r r'‖ = ‖Complex.I * k - (‖r - r'‖⁻¹ : ℂ)‖ * ‖F r r'‖ := by
          have hdr'_pos : 0 < ‖r - r'‖ := hδ.trans_le hdr'
          dsimp only [F', F]
          rw [norm_smul, norm_ofReal_innerSL, norm_mul, norm_mul, norm_div,
            Complex.norm_of_nonneg hdr'_pos.le, norm_mul]
          field_simp [hdr'_pos.ne']
        have hmul_eq : R * ((-k.im) / 2) = 1 := by
          simp only [R]; field_simp [him_neg.ne]
        have hmul : 1 ≤ R * ‖Complex.I * k - (‖r - r'‖⁻¹ : ℂ)‖ :=
          hmul_eq.symm.trans_le (mul_le_mul_of_nonneg_left hnorm_ge hR.le)
        calc ‖F r r'‖ ≤ (R * ‖Complex.I * k - (‖r - r'‖⁻¹ : ℂ)‖) * ‖F r r'‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hmul
          _ = R * ‖F' r r'‖ := by rw [hF'_norm, mul_assoc]
      have hu := hint₁.union hint₂
      rw [union_compl_self, integrableOn_univ] at hu
      exact hu
    rw [integral_undef hF'_not_int]
    exact (hasFDerivAt_const (0 : ℂ) r).congr_of_eventuallyEq hev_zero

/-- Off-surface gradient commutation for `efieScalarPotential` under `δ ≤ ‖r - r'‖` on
`Γ.boundarySet`. -/
theorem efieScalarGradPotential_eq_integral (Γ : GaussGreenBundle 3) (k : ℂ)
    {rho : Euclid3 → ℂ} {r : Euclid3} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ r' ∈ Γ.boundarySet, δ ≤ ‖r - r'‖) (hmeas : MeasurableSet Γ.boundarySet)
    (hrho : IntegrableOn rho Γ.boundarySet Γ.boundaryMeasure) :
    classicalGradScalar3C (efieScalarPotential Γ k rho) r =
      ∫ r' in Γ.boundarySet,
        rho r' • classicalGradScalar3C (fun x ↦ helmholtzKernel3D k x r') r ∂Γ.boundaryMeasure := by
  let μ := Γ.boundaryMeasure.restrict Γ.boundarySet
  let F' : Euclid3 → (Euclid3 →L[ℝ] ℂ) := fun r' ↦
    (rho r' * (((Complex.I * k - (‖r - r'‖⁻¹ : ℂ)) / (‖r - r'‖ : ℂ)) *
      helmholtzKernel3D k r r')) • Complex.ofRealCLM.comp (innerSL ℝ (r - r'))
  let G : Euclid3 → Vec3C := fun r' ↦
    rho r' • classicalGradScalar3C (fun x ↦ helmholtzKernel3D k x r') r
  have hfd := (hasFDerivAt_efieScalarPotential_of_dist_ge Γ k hδ hdist hmeas hrho).fderiv
  have hG_meas : AEStronglyMeasurable G μ := by
    refine (hrho.aestronglyMeasurable.smul
      (measurable_offPoleGrad k r).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem hmeas] with r' hr'
    have hdr' := hdist r' hr'
    have hne : r ≠ r' := fun heq ↦ by rw [heq, sub_self, norm_zero] at hdr'; linarith
    change rho r' • _ = G r'
    dsimp only [G]
    rw [classicalGradScalar3C_helmholtzKernel3D k hne]
  have hnorm_eq : ∀ r' ∈ Γ.boundarySet, ‖G r'‖ = ‖F' r'‖ := fun r' hr' ↦ by
    have hdr' : 0 < ‖r - r'‖ := hδ.trans_le (hdist r' hr')
    have hne : r ≠ r' := fun heq ↦ by rw [heq, sub_self, norm_zero] at hdr'; linarith
    dsimp only [G, F']
    rw [classicalGradScalar3C_helmholtzKernel3D k hne, norm_smul, norm_smul, norm_smul,
      norm_realToVec3C, norm_ofReal_innerSL, norm_mul]
    simp only [norm_mul]; ring
  by_cases hint : Integrable F' μ
  · have hG_int : Integrable G μ :=
      hint.norm.mono' hG_meas (ae_restrict_of_forall_mem hmeas fun r' hr' ↦ (hnorm_eq r' hr').le)
    ext j
    have hj_l : classicalGradScalar3C (efieScalarPotential Γ k rho) r j =
        (∫ r' in Γ.boundarySet, F' r' ∂Γ.boundaryMeasure) (EuclideanSpace.single j 1) := by
      rw [classicalGradScalar3C_apply, partialDerivComplex_apply, hfd]
    have hj_r : (∫ r' in Γ.boundarySet, G r' ∂Γ.boundaryMeasure) j =
        ∫ r' in Γ.boundarySet, G r' j ∂Γ.boundaryMeasure := by
      let projj : Vec3C →L[ℝ] ℂ := (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ
      change projj (∫ r', G r' ∂μ) = ∫ r', projj (G r') ∂μ
      exact (projj.integral_comp_comm hG_int).symm
    have hj_eval : (∫ r', F' r' ∂μ) (EuclideanSpace.single j 1) =
        ∫ r', F' r' (EuclideanSpace.single j 1) ∂μ :=
      ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).integral_comp_comm hint).symm
    rw [hj_l, hj_r]
    change (∫ r', F' r' ∂μ) (EuclideanSpace.single j 1) = ∫ r', G r' j ∂μ
    rw [hj_eval]
    refine setIntegral_congr_ae hmeas (ae_of_all _ fun r' hr' ↦ ?_)
    have hne : r ≠ r' := fun heq ↦ by
      have := hdist r' hr'; rw [heq, sub_self, norm_zero] at this; linarith
    dsimp only [F', G]
    rw [classicalGradScalar3C_helmholtzKernel3D k hne]
    simp [PiLp.smul_apply, smul_eq_mul, realToVec3C_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right, mul_assoc]
  · have hG_not_int : ¬ Integrable G μ := by
      intro hG_int
      apply hint
      have hF'_meas : AEStronglyMeasurable F' μ := by
        have heq := (hrho.aestronglyMeasurable).smul
          (measurable_helmholtzKernel3D_fderiv k r).aestronglyMeasurable
        exact heq.congr (ae_of_all _ fun r' ↦ by
          change rho r' • (((Complex.I * k - (‖r - r'‖⁻¹ : ℂ)) / (‖r - r'‖ : ℂ) *
            helmholtzKernel3D k r r') • Complex.ofRealCLM.comp (innerSL ℝ (r - r'))) = F' r'
          rw [smul_smul])
      exact hG_int.norm.mono' hF'_meas
        (ae_restrict_of_forall_mem hmeas fun r' hr' ↦ (hnorm_eq r' hr').symm.le)
    rw [classicalGradScalar3C_def,
      show (fun j ↦ partialDerivComplex j (efieScalarPotential Γ k rho) r) =
        fun _ ↦ 0 from funext fun j ↦ by
      rw [partialDerivComplex_apply, hfd, integral_undef hint, zero_apply],
      integral_undef hG_not_int]
    ext j; simp

/-- Off-surface integral formula for `efieScalarGradPotential` under `δ ≤ ‖r - r'‖` on
`Γ.boundarySet`. -/
theorem efieScalarGradPotential_eq_cross_integral (Γ : GaussGreenBundle 3)
    (nHatObs : Euclid3 → Euclid3) (k : ℂ) {rho : Euclid3 → ℂ} {r : Euclid3} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ r' ∈ Γ.boundarySet, δ ≤ ‖r - r'‖) (hmeas : MeasurableSet Γ.boundarySet)
    (hrho : IntegrableOn rho Γ.boundarySet Γ.boundaryMeasure) :
    efieScalarGradPotential Γ nHatObs k rho r =
      crossVec3C (realToVec3C (nHatObs r))
        (∫ r' in Γ.boundarySet,
          rho r' • classicalGradScalar3C (fun x ↦ helmholtzKernel3D k x r') r
            ∂Γ.boundaryMeasure) := by
  rw [efieScalarGradPotential_def,
    efieScalarGradPotential_eq_integral Γ k hδ hdist hmeas hrho]

/-- Coincidence of `mfiePVOperator` and `mfieOffSurfaceOperator` away from `Γ.boundarySet` under
a uniform distance bound `δ ≤ ‖r - r'‖`. -/
theorem mfiePVOperator_eq_mfieOffSurfaceOperator_of_dist_ge (Γ : GaussGreenBundle 3)
    (nHatObs : Euclid3 → Euclid3) (k : ℂ) (J : Euclid3 → Vec3C) {r : Euclid3} {δ : ℝ}
    (hδ : 0 < δ) (hdist : ∀ r' ∈ Γ.boundarySet, δ ≤ ‖r - r'‖) :
    mfiePVOperator Γ nHatObs k J r = mfieOffSurfaceOperator Γ nHatObs k J r := by
  rw [mfiePVOperator_def, mfieOffSurfaceOperator_def]
  have hev : (fun ε : ℝ ↦ -crossVec3C (realToVec3C (nHatObs r))
      (∫ r' in Γ.boundarySet \ Metric.ball r ε, mfieKernelIntegrand k r r' (J r')
        ∂Γ.boundaryMeasure)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      fun _ ↦ -crossVec3C (realToVec3C (nHatObs r))
        (∫ r' in Γ.boundarySet, mfieKernelIntegrand k r r' (J r') ∂Γ.boundaryMeasure) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hsdiff : Γ.boundarySet \ Metric.ball r ε = Γ.boundarySet := by
      ext r'; simp only [Set.mem_sdiff, mem_ball, dist_eq_norm, and_iff_left_iff_imp]
      intro hr' hlt
      have hdr' := hdist r' hr'
      rw [norm_sub_rev] at hdr'
      linarith [hε.2]
    rw [hsdiff]
  exact (tendsto_const_nhds.congr' hev.symm).limUnder_eq

end OffSurfaceDifferentiation

section ConcentricSphereWitnesses

/-- Uniform radial separation $R_2 - R_1 \le \|r - r'\|$ between concentric spheres
$S(x_0, R_1)$ and $S(x_0, R_2)$ for $0 < R_1 < R_2$. -/
theorem ballGaussGreenBundle3_boundarySet_dist_ge (x₀ : Euclid3) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ < R₂) {r r' : Euclid3}
    (hr : r ∈ (ballGaussGreenBundle3 x₀ R₂).boundarySet)
    (hr' : r' ∈ (ballGaussGreenBundle3 x₀ R₁).boundarySet) :
    R₂ - R₁ ≤ ‖r - r'‖ := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  rw [ballGaussGreenBundle3_boundarySet, frontier_ball x₀ hR₂.ne', mem_sphere_iff_norm] at hr
  rw [ballGaussGreenBundle3_boundarySet, frontier_ball x₀ hR₁.ne', mem_sphere_iff_norm] at hr'
  have htri : ‖r - x₀‖ ≤ ‖r - r'‖ + ‖r' - x₀‖ := norm_sub_le_norm_sub_add_norm_sub r r' x₀
  linarith

/-- Specialization of `efieScalarGradPotential_eq_integral` to concentric spheres. -/
theorem efieScalarGradPotential_ball3_eq_integral (x₀ : Euclid3) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ < R₂) (k : ℂ) {rho : Euclid3 → ℂ}
    (hrho : IntegrableOn rho (ballGaussGreenBundle3 x₀ R₁).boundarySet
      (ballGaussGreenBundle3 x₀ R₁).boundaryMeasure)
    {r : Euclid3} (hr : r ∈ (ballGaussGreenBundle3 x₀ R₂).boundarySet) :
    classicalGradScalar3C (efieScalarPotential (ballGaussGreenBundle3 x₀ R₁) k rho) r =
      ∫ r' in (ballGaussGreenBundle3 x₀ R₁).boundarySet,
        rho r' • classicalGradScalar3C (fun x ↦ helmholtzKernel3D k x r') r
          ∂(ballGaussGreenBundle3 x₀ R₁).boundaryMeasure :=
  efieScalarGradPotential_eq_integral (ballGaussGreenBundle3 x₀ R₁) k (sub_pos.mpr hR₁₂)
    (fun _ hr' ↦ ballGaussGreenBundle3_boundarySet_dist_ge x₀ hR₁ hR₁₂ hr hr')
    (by rw [ballGaussGreenBundle3_boundarySet]; exact isClosed_frontier.measurableSet) hrho

/-- Specialization of `mfiePVOperator_eq_mfieOffSurfaceOperator_of_dist_ge` to concentric
spheres. -/
theorem mfiePVOperator_ball3_eq_mfieOffSurfaceOperator (x₀ : Euclid3) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ < R₂) (nHatObs : Euclid3 → Euclid3) (k : ℂ) (J : Euclid3 → Vec3C)
    {r : Euclid3} (hr : r ∈ (ballGaussGreenBundle3 x₀ R₂).boundarySet) :
    mfiePVOperator (ballGaussGreenBundle3 x₀ R₁) nHatObs k J r =
      mfieOffSurfaceOperator (ballGaussGreenBundle3 x₀ R₁) nHatObs k J r :=
  mfiePVOperator_eq_mfieOffSurfaceOperator_of_dist_ge (ballGaussGreenBundle3 x₀ R₁) nHatObs k J
    (sub_pos.mpr hR₁₂) fun _ hr' ↦ ballGaussGreenBundle3_boundarySet_dist_ge x₀ hR₁ hR₁₂ hr hr'

/-- Nonvanishing of `helmholtzKernel3D k r r'` across disjoint concentric spheres. -/
theorem helmholtzKernel3D_ne_zero_of_mem_ballGaussGreenBundle3 (x₀ : Euclid3) {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (k : ℂ) {r r' : Euclid3}
    (hr : r ∈ (ballGaussGreenBundle3 x₀ R₂).boundarySet)
    (hr' : r' ∈ (ballGaussGreenBundle3 x₀ R₁).boundarySet) :
    helmholtzKernel3D k r r' ≠ 0 := by
  have hdist := ballGaussGreenBundle3_boundarySet_dist_ge x₀ hR₁ hR₁₂ hr hr'
  exact helmholtzKernel3D_ne_zero k (fun heq ↦ by
    rw [heq, sub_self, norm_zero] at hdist; linarith)

/-- Strict positivity of the real part of the `k = 0` EFIE scalar potential for constant unit
density on a sphere of radius `R₁` evaluated on a strictly larger concentric sphere `R₂`. -/
theorem efieScalarPotential_ball3_const_pos_re {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    {r : Euclid3} (hr : r ∈ (ballGaussGreenBundle3 0 R₂).boundarySet) :
    0 < (efieScalarPotential (ballGaussGreenBundle3 0 R₁) 0 (fun _ ↦ 1) r).re := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  have hfr₁ : frontier (ball (0 : Euclid3) R₁) = sphere 0 R₁ := frontier_ball 0 hR₁.ne'
  have hfr₂ : frontier (ball (0 : Euclid3) R₂) = sphere 0 R₂ := frontier_ball 0 hR₂.ne'
  have hr_norm : ‖r‖ = R₂ := by
    rw [ballGaussGreenBundle3_boundarySet, hfr₂, mem_sphere_zero_iff_norm] at hr; exact hr
  have hmeas_pos : 0 < (μHE[2] : Measure Euclid3) (sphere 0 R₁) := by
    have h2 : (2 : ℕ) = Module.finrank ℝ Euclid3 - 1 := by rw [finrank_euclideanSpace_fin]
    rw [h2, TauCeti.euclideanHausdorffMeasure_sphere 0 hR₁, finrank_euclideanSpace_fin]
    have hvol : 0 < volume (ball (0 : Euclid3) 1) :=
      measure_ball_pos volume (0 : Euclid3) zero_lt_one
    exact ENNReal.mul_pos (ENNReal.mul_pos (by norm_num) hvol.ne').ne'
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hR₁).ne')
  have hmeas_lt : (μHE[2] : Measure Euclid3) (sphere 0 R₁) < ⊤ := by
    have h2 : (2 : ℕ) = Module.finrank ℝ Euclid3 - 1 := by rw [finrank_euclideanSpace_fin]
    rw [h2, TauCeti.euclideanHausdorffMeasure_sphere 0 hR₁, finrank_euclideanSpace_fin]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hmeas_ne_top : (μHE[2] : Measure Euclid3) (sphere 0 R₁) ≠ ⊤ := hmeas_lt.ne
  let f : Euclid3 → ℝ := fun r' ↦ (4 * Real.pi * ‖r - r'‖)⁻¹
  have heq : efieScalarPotential (ballGaussGreenBundle3 0 R₁) 0 (fun _ ↦ 1) r =
      ((∫ r' in sphere 0 R₁, f r' ∂μHE[2] : ℝ) : ℂ) := by
    rw [efieScalarPotential_def, ballGaussGreenBundle3_boundarySet,
      ballGaussGreenBundle3_boundaryMeasure, Measure.restrict_restrict_of_subset subset_rfl, hfr₁]
    have hpt : (fun r' ↦ helmholtzKernel3D 0 r r' * (1 : ℂ)) = fun r' ↦ (f r' : ℂ) := by
      ext r'; rw [mul_one, helmholtzKernel3D_zero_eq_newtonianKernel, TauCeti.newtonianKernel_three]
    rw [hpt]
    exact integral_ofReal
  rw [heq, Complex.ofReal_re]
  have hbound : ∀ r' ∈ sphere (0 : Euclid3) R₁,
      (4 * Real.pi * (R₂ + R₁))⁻¹ ≤ f r' ∧ f r' ≤ (4 * Real.pi * (R₂ - R₁))⁻¹ := by
    intro r' hr'
    have hr'_norm : ‖r'‖ = R₁ := mem_sphere_zero_iff_norm.mp hr'
    have hdiff : 0 < R₂ - R₁ := sub_pos.mpr hR₁₂
    have hsub_ge : R₂ - R₁ ≤ ‖r - r'‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub r r' 0
      simpa [hr_norm, hr'_norm] using this
    have hsub_le : ‖r - r'‖ ≤ R₂ + R₁ := by
      have := norm_sub_le r r'
      linarith
    have hpos : 0 < 4 * Real.pi * ‖r - r'‖ := by
      have hnorm_pos : 0 < ‖r - r'‖ := lt_of_lt_of_le hdiff hsub_ge
      positivity
    exact ⟨inv_anti₀ hpos (by gcongr), inv_anti₀ (by positivity) (by gcongr)⟩
  have hf_meas : Measurable f :=
    (continuous_const.mul (continuous_const.sub continuous_id).norm).measurable.inv
  have hf_int : IntegrableOn f (sphere 0 R₁) μHE[2] := by
    refine (integrableOn_const (C := (4 * Real.pi * (R₂ - R₁))⁻¹) hmeas_ne_top).mono'
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with r' hr'
    have hbd := hbound r' hr'
    have hdiff : 0 < R₂ - R₁ := sub_pos.mpr hR₁₂
    have hf_nn : 0 ≤ f r' := le_trans (by positivity) hbd.1
    rw [Real.norm_of_nonneg hf_nn]
    exact hbd.2
  have hc_int : IntegrableOn (fun _ : Euclid3 ↦ (4 * Real.pi * (R₂ + R₁))⁻¹)
      (sphere 0 R₁) μHE[2] := integrableOn_const hmeas_ne_top
  have hmono := setIntegral_mono_on hc_int hf_int isClosed_sphere.measurableSet
    fun r' hr' ↦ (hbound r' hr').1
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
  have hpos_lhs : 0 < ((μHE[2] : Measure Euclid3) (sphere 0 R₁)).toReal *
      (4 * Real.pi * (R₂ + R₁))⁻¹ :=
    mul_pos (ENNReal.toReal_pos hmeas_pos.ne' hmeas_ne_top) (by positivity)
  exact hpos_lhs.trans_le hmono

/-- Nonvanishing of the `k = 0` EFIE scalar potential for constant unit density on concentric
spheres. -/
theorem efieScalarPotential_ball3_const_ne_zero {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    {r : Euclid3} (hr : r ∈ (ballGaussGreenBundle3 0 R₂).boundarySet) :
    efieScalarPotential (ballGaussGreenBundle3 0 R₁) 0 (fun _ ↦ 1) r ≠ 0 := by
  intro h0
  have hpos := efieScalarPotential_ball3_const_pos_re hR₁ hR₁₂ hr
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Nonvanishing witness for `efieVectorPotential` on centered concentric spheres at `k = 0`. -/
theorem efieVectorPotential_ball3_const_ne_zero {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    efieVectorPotential (ballGaussGreenBundle3 0 R₁) (ballGaussGreenBundle3 0 R₂).outwardNormal 0
      (fun _ ↦ EuclideanSpace.single 1 1) (R₂ • EuclideanSpace.single 0 1) ≠ 0 := by
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  let r : Euclid3 := R₂ • EuclideanSpace.single 0 1
  have hr : r ∈ (ballGaussGreenBundle3 0 R₂).boundarySet := by
    rw [ballGaussGreenBundle3_boundarySet, frontier_ball 0 hR₂.ne', mem_sphere_zero_iff_norm,
      norm_smul, Real.norm_of_nonneg hR₂.le, PiLp.norm_single, norm_one, mul_one]
  have hn : (ballGaussGreenBundle3 0 R₂).outwardNormal r = EuclideanSpace.single 0 1 := by
    rw [ballGaussGreenBundle3_outwardNormal]
    simp only [r, sub_zero, norm_smul, Real.norm_of_nonneg hR₂.le, PiLp.norm_single, norm_one,
      mul_one, smul_smul, inv_mul_cancel₀ hR₂.ne', one_smul]
  have hint : (∫ r' in (ballGaussGreenBundle3 0 R₁).boundarySet,
      helmholtzKernel3D 0 r r' • (EuclideanSpace.single 1 (1 : ℂ) : Vec3C)
        ∂(ballGaussGreenBundle3 0 R₁).boundaryMeasure) =
      efieScalarPotential (ballGaussGreenBundle3 0 R₁) 0 (fun _ ↦ 1) r •
        (EuclideanSpace.single 1 (1 : ℂ) : Vec3C) := by
    rw [integral_smul_const, efieScalarPotential_def]
    simp only [mul_one]
  have hne := efieScalarPotential_ball3_const_ne_zero hR₁ hR₁₂ hr
  intro h0
  have h2 := congrArg (fun v : Vec3C ↦ v 2) h0
  rw [efieVectorPotential_def, hn, hint, crossVec3C_smul_right] at h2
  simp only [PiLp.smul_apply, crossVec3C_apply_two, realToVec3C_apply, PiLp.single_apply,
    Fin.reduceEq, ite_false, ite_true, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    sub_zero, smul_eq_mul, PiLp.zero_apply] at h2
  exact hne h2

end ConcentricSphereWitnesses

end PaperLib.Analysis.PDE

end
