/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.Inner
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# 2D Partial Fourier Calculus and Conformal Identities on the Punctured Plane

This module develops the planar Fourier-analytic and conformal differential calculus underlying
two-dimensional affine covariant integral quantization on the punctured complex plane `ℂ \ {0}`:

1. **Partial 2D Fourier transform (`PaperLib.AffineQuantization.partialFourier2D`)**: normalized
   Fourier transform in the momentum variable `p ∈ ℂ`, `@[simp]` linearity and star-involution
   laws, and identification with `Real.fourier` at frequency `(2 * π)⁻¹ • x`.
2. **Affine Hermitian symmetry (`PaperLib.AffineQuantization.IsAffineSymmetricWeight`)**: the
   involution symmetry `ϖ q p = ‖q‖⁻² * star (ϖ q⁻¹ (-star q * p))` on `ℂ \ {0} × ℂ` and its
   Fourier-space transformation law.
3. **Affine moment integrals and origin vanishing**: the quantizer moment functions
   `PaperLib.AffineQuantization.affineOmega`, `PaperLib.AffineQuantization.affineMoment`,
   normalization constant `PaperLib.AffineQuantization.affineQuantConst`, sign-flip invariance
   `PaperLib.AffineQuantization.affineOmega_eq_pos`, and polar-coordinate origin vanishing
   `PaperLib.AffineQuantization.partialFourier2D_zero_eq_zero_of_integrable`.
4. **Conformal chain rule and Laplacian identities on `ℂ \ {0}`**: real partial derivatives
   `PaperLib.AffineQuantization.cPartial1`, `PaperLib.AffineQuantization.cPartial2`, and
   Laplacian `PaperLib.AffineQuantization.cLaplacian` applied to `x' ↦ F (x / x')` for
   `x ≠ 0, x' ≠ 0`, and their specialization at `x' = x`.

## Main declarations

* `PaperLib.AffineQuantization.partialFourier2D`,
  `PaperLib.AffineQuantization.partialFourier2D_eq_fourierIntegral`,
  `PaperLib.AffineQuantization.star_partialFourier2D`,
  `PaperLib.AffineQuantization.IsAffineSymmetricWeight`,
  `PaperLib.AffineQuantization.IsAffineSymmetricWeight.partialFourier2D`.
* `PaperLib.AffineQuantization.affineOmega`, `PaperLib.AffineQuantization.affineOmega_eq_pos`,
  `PaperLib.AffineQuantization.affineMoment`, `PaperLib.AffineQuantization.affineQuantConst`,
  `PaperLib.AffineQuantization.partialFourier2D_zero_eq_zero_of_integrable`.
* `PaperLib.AffineQuantization.cPartial1`, `PaperLib.AffineQuantization.cPartial2`,
  `PaperLib.AffineQuantization.cLaplacian`, `PaperLib.AffineQuantization.cPartial1_div`,
  `PaperLib.AffineQuantization.cPartial2_div`,
  `PaperLib.AffineQuantization.cPartial1_cPartial1_div`,
  `PaperLib.AffineQuantization.cPartial2_cPartial2_div`,
  `PaperLib.AffineQuantization.cLaplacian_div`,
  `PaperLib.AffineQuantization.cPartial1_div_self`,
  `PaperLib.AffineQuantization.cPartial2_div_self`,
  `PaperLib.AffineQuantization.cLaplacian_div_self`.

## References

* S. Twareque Ali, Jean-Pierre Antoine, and Jean-Pierre Gazeau, *Coherent States, Wavelets, and
  Their Generalizations*, Springer, 2013, `doi:10.1007/978-1-4614-8535-3`.
* Jean-Pierre Gazeau, Tomoi Koide, and Romain Murenzi, *2-D covariant affine integral
  quantization(s)*, Advances in Operator Theory (2020), `doi:10.1007/s43036-020-00039-9`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Real SchwartzMap

namespace PaperLib.AffineQuantization

/-! ### 1. Partial 2D Fourier Transform -/

/-- Partial two-dimensional Fourier transform of `F : ℂ → ℂ → ℂ` in its second argument:
`partialFourier2D F q x = (2 * π)⁻¹ * ∫ p : ℂ, exp (-I * ⟪p, x⟫_ℝ) * F q p`. -/
def partialFourier2D (F : ℂ → ℂ → ℂ) (q x : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℂ, Complex.exp (-Complex.I * ⟪p, x⟫_ℝ) * F q p

theorem partialFourier2D_def (F : ℂ → ℂ → ℂ) (q x : ℂ) :
    partialFourier2D F q x =
      (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℂ, Complex.exp (-Complex.I * ⟪p, x⟫_ℝ) * F q p := by
  rfl

@[simp] theorem partialFourier2D_zero (q x : ℂ) : partialFourier2D 0 q x = 0 := by
  simp [partialFourier2D]

@[simp] theorem partialFourier2D_zero_fun (q x : ℂ) :
    partialFourier2D (fun _ _ ↦ 0) q x = 0 := by
  simp [partialFourier2D]

@[simp] theorem partialFourier2D_neg (F : ℂ → ℂ → ℂ) (q x : ℂ) :
    partialFourier2D (-F) q x = -partialFourier2D F q x := by
  simp [partialFourier2D, integral_neg]

@[simp] theorem partialFourier2D_fun_neg (F : ℂ → ℂ → ℂ) (q x : ℂ) :
    partialFourier2D (fun q p ↦ -F q p) q x = -partialFourier2D F q x := by
  simp [partialFourier2D, integral_neg]

@[simp] theorem partialFourier2D_const_mul (c : ℂ) (F : ℂ → ℂ → ℂ) (q x : ℂ) :
    partialFourier2D (fun q p ↦ c * F q p) q x = c * partialFourier2D F q x := by
  simp only [partialFourier2D]
  rw [show (fun p : ℂ ↦ Complex.exp (-Complex.I * ⟪p, x⟫_ℝ) * (c * F q p)) =
      fun p : ℂ ↦ c * (Complex.exp (-Complex.I * ⟪p, x⟫_ℝ) * F q p) by ext p; ring,
    integral_const_mul, mul_left_comm]

@[simp] theorem partialFourier2D_mul_const (F : ℂ → ℂ → ℂ) (c : ℂ) (q x : ℂ) :
    partialFourier2D (fun q p ↦ F q p * c) q x = partialFourier2D F q x * c := by
  simp only [partialFourier2D]
  rw [show (fun p : ℂ ↦ Complex.exp (-Complex.I * ⟪p, x⟫_ℝ) * (F q p * c)) =
      fun p : ℂ ↦ (Complex.exp (-Complex.I * ⟪p, x⟫_ℝ) * F q p) * c by ext p; ring,
    integral_mul_const, mul_assoc]

theorem partialFourier2D_real_smul (c : ℝ) (F : ℂ → ℂ → ℂ) (q x : ℂ) :
    partialFourier2D (fun q p ↦ c • F q p) q x = c • partialFourier2D F q x := by
  simp_rw [Complex.real_smul]
  exact partialFourier2D_const_mul (c : ℂ) F q x

private lemma integrable_fourier_kernel_mul {f : ℂ → ℂ} (hf : Integrable f) (x : ℂ) :
    Integrable (fun p : ℂ ↦ Complex.exp (-Complex.I * ⟪p, x⟫_ℝ) * f p) := by
  refine hf.bdd_mul (c := (1 : ℝ)) (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Complex.norm_exp]; simp

theorem partialFourier2D_add {F G : ℂ → ℂ → ℂ} {q : ℂ}
    (hF : Integrable (F q)) (hG : Integrable (G q)) (x : ℂ) :
    partialFourier2D (F + G) q x = partialFourier2D F q x + partialFourier2D G q x := by
  simp only [partialFourier2D, Pi.add_apply, mul_add]
  rw [integral_add (integrable_fourier_kernel_mul hF x) (integrable_fourier_kernel_mul hG x),
    mul_add]

theorem partialFourier2D_sub {F G : ℂ → ℂ → ℂ} {q : ℂ}
    (hF : Integrable (F q)) (hG : Integrable (G q)) (x : ℂ) :
    partialFourier2D (F - G) q x = partialFourier2D F q x - partialFourier2D G q x := by
  simp only [partialFourier2D, Pi.sub_apply, mul_sub]
  rw [integral_sub (integrable_fourier_kernel_mul hF x) (integrable_fourier_kernel_mul hG x),
    mul_sub]

@[simp] theorem star_partialFourier2D (F : ℂ → ℂ → ℂ) (q x : ℂ) :
    star (partialFourier2D F q x) = partialFourier2D (fun q p ↦ star (F q p)) q (-x) := by
  simp only [partialFourier2D, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_ofNat,
    ← integral_conj]
  refine congrArg (fun f : ℂ → ℂ ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℂ, f p) (funext fun p ↦ ?_)
  rw [← Complex.exp_conj]
  refine mul_eq_mul_right_iff.mpr (Or.inl (congrArg Complex.exp ?_))
  simp [inner_neg_right]; ring

/-- Identification of `partialFourier2D F q x` with `Real.fourier (F q)` evaluated at
`(2 * π)⁻¹ • x`. -/
theorem partialFourier2D_eq_fourierIntegral (F : ℂ → ℂ → ℂ) (q x : ℂ) :
    partialFourier2D F q x =
      (2 * Real.pi : ℂ)⁻¹ * 𝓕 (F q) ((2 * Real.pi)⁻¹ • x) := by
  rw [partialFourier2D_def, Real.fourier_eq]
  congr 2 with p
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  push_cast; congr 2
  rw [inner_smul_right]; push_cast
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [h2, hpi]

/-! ### 2. Affine Hermitian Symmetry -/

/-- A weight `ϖ : ℂ → ℂ → ℂ` satisfies the affine Hermitian symmetry condition if
`ϖ q p = (‖q‖ ^ 2 : ℂ)⁻¹ * star (ϖ q⁻¹ (-star q * p))` for all `q ≠ 0` and `p : ℂ`. -/
def IsAffineSymmetricWeight (ϖ : ℂ → ℂ → ℂ) : Prop :=
  ∀ q : ℂ, q ≠ 0 → ∀ p : ℂ, ϖ q p = (‖q‖ ^ 2 : ℂ)⁻¹ * star (ϖ q⁻¹ (-star q * p))

theorem isAffineSymmetricWeight_def (ϖ : ℂ → ℂ → ℂ) :
    IsAffineSymmetricWeight ϖ =
      (∀ q : ℂ, q ≠ 0 → ∀ p : ℂ, ϖ q p = (‖q‖ ^ 2 : ℂ)⁻¹ * star (ϖ q⁻¹ (-star q * p))) := by
  rfl

theorem isAffineSymmetricWeight_iff (ϖ : ℂ → ℂ → ℂ) :
    IsAffineSymmetricWeight ϖ ↔
      ∀ q : ℂ, q ≠ 0 → ∀ p : ℂ, ϖ q p = (‖q‖ ^ 2 : ℂ)⁻¹ * star (ϖ q⁻¹ (-star q * p)) := by
  rw [isAffineSymmetricWeight_def]

theorem IsAffineSymmetricWeight.apply {ϖ : ℂ → ℂ → ℂ} (h : IsAffineSymmetricWeight ϖ)
    {q : ℂ} (hq : q ≠ 0) (p : ℂ) :
    ϖ q p = (‖q‖ ^ 2 : ℂ)⁻¹ * star (ϖ q⁻¹ (-star q * p)) :=
  h q hq p

theorem IsAffineSymmetricWeight.im_one_zero_eq_zero {ϖ : ℂ → ℂ → ℂ}
    (h : IsAffineSymmetricWeight ϖ) : (ϖ 1 0).im = 0 := by
  have h1 := h 1 one_ne_zero 0
  simp only [norm_one, one_pow, Complex.ofReal_one, inv_one, mul_zero, one_mul] at h1
  have him := congrArg Complex.im h1
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma integral_comp_mul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℂ} (ha : a ≠ 0) (f : ℂ → E) :
    (∫ p : ℂ, f (a * p)) = (‖a‖ ^ 2)⁻¹ • ∫ p : ℂ, f p := by
  let L : ℂ →L[ℝ] ℂ :=
    { toFun := fun p ↦ a * p
      map_add' := mul_add a
      map_smul' := fun r p ↦ by simp [Complex.real_smul]; ring
      cont := by fun_prop }
  let Linv : ℂ →L[ℝ] ℂ :=
    { toFun := fun p ↦ a⁻¹ * p
      map_add' := mul_add a⁻¹
      map_smul' := fun r p ↦ by simp [Complex.real_smul]; ring
      cont := by fun_prop }
  let A : ℂ ≃L[ℝ] ℂ :=
    { L with
      invFun := Linv
      left_inv := fun p ↦ by simp [L, Linv, ha]
      right_inv := fun p ↦ by simp [L, Linv, ha]
      continuous_toFun := L.cont
      continuous_invFun := Linv.cont }
  have hdet : A.toLinearEquiv.toLinearMap.det = ‖a‖ ^ 2 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI]
    have h00 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        A.toLinearEquiv.toLinearMap) 0 0 = a.re := by simp [LinearMap.toMatrix_apply, A, L]
    have h10 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        A.toLinearEquiv.toLinearMap) 1 0 = a.im := by simp [LinearMap.toMatrix_apply, A, L]
    have h01 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        A.toLinearEquiv.toLinearMap) 0 1 = -a.im := by simp [LinearMap.toMatrix_apply, A, L]
    have h11 : (LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        A.toLinearEquiv.toLinearMap) 1 1 = a.re := by simp [LinearMap.toMatrix_apply, A, L]
    rw [Matrix.det_fin_two, h00, h01, h10, h11, Complex.sq_norm, Complex.normSq_apply]; ring
  have hcov : (∫ p : ℂ, f (a * p)) = ∫ y : ℂ, f y ∂Measure.map (⇑A) volume :=
    (integral_map_equiv (μ := volume) A.toHomeomorph.toMeasurableEquiv f).symm
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    A.toLinearEquiv.isUnit_det'.ne_zero
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  rw [hcov, hmap, integral_smul_measure, hdet,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖a‖))]

/-- Fourier-space transformation law for an affine Hermitian symmetric weight:
`partialFourier2D ϖ q x = (‖q‖ ^ 4 : ℂ)⁻¹ * star (partialFourier2D ϖ q⁻¹ (x / q))`. -/
theorem IsAffineSymmetricWeight.partialFourier2D {ϖ : ℂ → ℂ → ℂ}
    (h : IsAffineSymmetricWeight ϖ) {q : ℂ} (hq : q ≠ 0) (x : ℂ) :
    partialFourier2D ϖ q x =
      (‖q‖ ^ 4 : ℂ)⁻¹ * star (partialFourier2D ϖ q⁻¹ (x / q)) := by
  rw [star_partialFourier2D, partialFourier2D_def, partialFourier2D_def]
  have ha : -star q ≠ 0 := neg_ne_zero.mpr (star_ne_zero.mpr hq)
  have hcongr : (fun p : ℂ ↦ Complex.exp (-Complex.I * ⟪p, x⟫_ℝ) * ϖ q p) =
      fun p : ℂ ↦ (‖q‖ ^ 2 : ℂ)⁻¹ *
        (Complex.exp (-Complex.I * ⟪-star q * p, -(x / q)⟫_ℝ) * star (ϖ q⁻¹ (-star q * p))) := by
    ext p
    rw [h q hq p]
    have hinner : ⟪-star q * p, -(x / q)⟫_ℝ = ⟪p, x⟫_ℝ := by
      simp only [Complex.inner, map_neg, map_mul]
      have hmul : -(x / q) * (-(starRingEnd ℂ) (star q) * (starRingEnd ℂ) p) =
          x * (starRingEnd ℂ) p := by
        simp only [Complex.star_def, Complex.conj_conj]
        field_simp [hq]
      rw [hmul]
    rw [hinner]; ring
  rw [hcongr, integral_const_mul,
    integral_comp_mul_complex ha (fun p : ℂ ↦ Complex.exp (-Complex.I * ⟪p, -(x / q)⟫_ℝ) *
      star (ϖ q⁻¹ p))]
  simp only [norm_neg, norm_star, Complex.real_smul]
  push_cast; ring

/-! ### 3. Affine Moment Integrals and Origin Vanishing -/

/-- The affine moment function `Ω(q) = ∫ x, ‖x‖⁻² * partialFourier2D ϖ q (-x)`. -/
def affineOmega (ϖ : ℂ → ℂ → ℂ) (q : ℂ) : ℂ :=
  ∫ x : ℂ, (‖x‖ ^ 2 : ℂ)⁻¹ * partialFourier2D ϖ q (-x)

theorem affineOmega_def (ϖ : ℂ → ℂ → ℂ) (q : ℂ) :
    affineOmega ϖ q = ∫ x : ℂ, (‖x‖ ^ 2 : ℂ)⁻¹ * partialFourier2D ϖ q (-x) := by
  rfl

/-- Sign-flip invariance of `affineOmega`: integrating against `partialFourier2D ϖ q (-x)` equals
integrating against `partialFourier2D ϖ q x`. -/
theorem affineOmega_eq_pos (ϖ : ℂ → ℂ → ℂ) (q : ℂ) :
    affineOmega ϖ q = ∫ x : ℂ, (‖x‖ ^ 2 : ℂ)⁻¹ * partialFourier2D ϖ q x := by
  rw [affineOmega_def]
  simpa only [norm_neg] using
    integral_neg_eq_self (μ := volume) (fun x : ℂ ↦ (‖x‖ ^ 2 : ℂ)⁻¹ * partialFourier2D ϖ q x)

/-- Higher weighted moment integral
`Ω_{β, ν₁, ν₂}(u) = ∫ y, ‖y‖^{-(β + 2)} * partialFourier2D ϖ u (-y) * y.re ^ ν₁ * y.im ^ ν₂`. -/
def affineMoment (ϖ : ℂ → ℂ → ℂ) (β : ℝ) (ν₁ ν₂ : ℕ) (u : ℂ) : ℂ :=
  ∫ y : ℂ, ((‖y‖ ^ (β + 2) : ℝ) : ℂ)⁻¹ * partialFourier2D ϖ u (-y) *
    (y.re : ℂ) ^ ν₁ * (y.im : ℂ) ^ ν₂

theorem affineMoment_def (ϖ : ℂ → ℂ → ℂ) (β : ℝ) (ν₁ ν₂ : ℕ) (u : ℂ) :
    affineMoment ϖ β ν₁ ν₂ u =
      ∫ y : ℂ, ((‖y‖ ^ (β + 2) : ℝ) : ℂ)⁻¹ * partialFourier2D ϖ u (-y) *
        (y.re : ℂ) ^ ν₁ * (y.im : ℂ) ^ ν₂ := by
  rfl

@[simp]
theorem affineMoment_zero_zero_zero_eq (ϖ : ℂ → ℂ → ℂ) (u : ℂ) :
    affineMoment ϖ 0 0 0 u = affineOmega ϖ u := by
  simp [affineMoment, affineOmega]

/-- Normalization constant `c_{M^ϖ} = 2 * π * Ω(1)`. -/
def affineQuantConst (ϖ : ℂ → ℂ → ℂ) : ℂ :=
  2 * Real.pi * affineOmega ϖ 1

theorem affineQuantConst_def (ϖ : ℂ → ℂ → ℂ) :
    affineQuantConst ϖ = 2 * Real.pi * affineOmega ϖ 1 := by
  rfl

/-- Origin vanishing for admissible weights: if `partialFourier2D ϖ q` is continuous at `0` and
`x ↦ ‖x‖⁻² * partialFourier2D ϖ q (-x)` is integrable on a punctured neighborhood `ball 0 δ \ {0}`,
then `partialFourier2D ϖ q 0 = 0`. -/
theorem partialFourier2D_zero_eq_zero_of_integrable {ϖ : ℂ → ℂ → ℂ} {q : ℂ}
    (hcont : ContinuousAt (partialFourier2D ϖ q) 0) {δ : ℝ} (hδ : 0 < δ)
    (hint : IntegrableOn (fun x : ℂ ↦ (‖x‖ ^ 2 : ℂ)⁻¹ * partialFourier2D ϖ q (-x))
      (Metric.ball 0 δ \ {0})) :
    partialFourier2D ϖ q 0 = 0 := by
  by_contra h0
  set c : ℝ := ‖partialFourier2D ϖ q 0‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.mpr h0)
  have hcont_neg : ContinuousAt (fun x : ℂ ↦ partialFourier2D ϖ q (-x)) 0 :=
    hcont.comp_of_eq (continuous_neg.continuousAt : ContinuousAt (fun x : ℂ ↦ -x) 0) neg_zero
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp hcont_neg c hc
  simp only [neg_zero] at hball₁
  set ρ : ℝ := min δ r₁
  have hρ : 0 < ρ := lt_min hδ hr₁
  have hintρ : IntegrableOn (fun x : ℂ ↦ (‖x‖ ^ 2 : ℂ)⁻¹ * partialFourier2D ϖ q (-x))
      (Metric.ball 0 ρ \ {0}) :=
    hint.mono_set (sdiff_subset_sdiff_left (Metric.ball_subset_ball (min_le_left δ r₁)))
  have hlow : ∀ x ∈ Metric.ball (0 : ℂ) ρ \ {0},
      ENNReal.ofReal c * ENNReal.ofReal ((‖x‖ ^ 2)⁻¹) ≤
        ‖(‖x‖ ^ 2 : ℂ)⁻¹ * partialFourier2D ϖ q (-x)‖ₑ := by
    intro x hx
    have hsub_norm := hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp hx.1) (min_le_right δ r₁))
    rw [dist_comm, Complex.dist_eq] at hsub_norm
    have hc_le : c ≤ ‖partialFourier2D ϖ q (-x)‖ := by
      have htri := norm_sub_norm_le (partialFourier2D ϖ q 0) (partialFourier2D ϖ q (-x))
      dsimp [c] at hsub_norm ⊢; linarith
    rw [← ENNReal.ofReal_mul hc.le, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_inv, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg x), mul_comm]
    exact mul_le_mul_of_nonneg_left hc_le (by positivity)
  have hmeas : MeasurableSet (Metric.ball (0 : ℂ) ρ \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  have hlin_le : ENNReal.ofReal c *
      (∫⁻ x in Metric.ball (0 : ℂ) ρ \ {0}, ENNReal.ofReal ((‖x‖ ^ 2)⁻¹)) < ⊤ := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact (setLIntegral_mono' hmeas hlow).trans_lt hintρ.2
  have hinv_fin : (∫⁻ x in Metric.ball (0 : ℂ) ρ \ {0}, ENNReal.ofReal ((‖x‖ ^ 2)⁻¹)) < ⊤ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hlin_le
    exact lt_irrefl ⊤ hlin_le
  rw [← lintegral_indicator hmeas, ← Complex.lintegral_comp_polarCoord_symm] at hinv_fin
  have hind : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) ρ \ {0}).indicator
        (fun x : ℂ ↦ ENNReal.ofReal ((‖x‖ ^ 2)⁻¹)) (Complex.polarCoord.symm p) =
      (Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1⁻¹) p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    have hne0 : Complex.polarCoord.symm (r, θ) ≠ 0 := by
      rw [← norm_ne_zero_iff, hnorm]; exact hr.ne'
    by_cases hrρ : r < ρ
    · have hm1 : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) ρ \ {0} :=
        ⟨by rw [Metric.mem_ball, dist_zero_right, hnorm]; exact hrρ, hne0⟩
      have hm2 : (r, θ) ∈ Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hr, hrρ⟩, hθ⟩
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul hr.le]
      congr 1; field_simp [hr.ne']
    · have hm1 : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) ρ \ {0} := by
        intro h; have h1 := h.1; rw [Metric.mem_ball, dist_zero_right, hnorm] at h1; exact hrρ h1
      have hm2 : (r, θ) ∉ Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hrρ h.1.2
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, smul_zero]
  have hsub_t : Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    prod_subset_prod_left (fun r hr ↦ hr.1)
  have hm_sub : MeasurableSet (Ioo (0 : ℝ) ρ ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hind,
    setLIntegral_indicator hm_sub, Set.inter_eq_left.mpr hsub_t, Measure.volume_eq_prod,
    setLIntegral_prod _ (by fun_prop)] at hinv_fin
  simp_rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hinv_fin
  rw [lintegral_mul_const _ (by fun_prop)] at hinv_fin
  have hvol_theta : volume (Ioo (-Real.pi) Real.pi) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hr_fin : (∫⁻ r in Ioo (0 : ℝ) ρ, ENNReal.ofReal r⁻¹) < ⊤ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.top_mul hvol_theta] at hinv_fin
    exact lt_irrefl ⊤ hinv_fin
  have hint_Ioo : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioo 0 ρ) := by
    refine ⟨by fun_prop, ?_⟩
    rw [HasFiniteIntegral]
    rwa [setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]]
  have hint_iv : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 0 ρ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).mpr
      (hint_Ioo.congr_set_ae Ioo_ae_eq_Ioc.symm)
  rw [intervalIntegrable_inv_iff] at hint_iv
  rcases hint_iv with h0ρ | h0_mem
  exacts [hρ.ne h0ρ, h0_mem Set.left_mem_uIcc]

/-! ### 4. Conformal Chain Rule and Laplacian Identities on `ℂ \ {0}` -/

/-- First real partial derivative of `F : ℂ → ℂ` at `z`: `cPartial1 F z = d/dt|_{t=0} F (z + t)`. -/
def cPartial1 (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ ↦ F (z + t)) 0

theorem cPartial1_def (F : ℂ → ℂ) (z : ℂ) :
    cPartial1 F z = deriv (fun t : ℝ ↦ F (z + t)) 0 := by
  rfl

/-- Second real partial derivative of `F : ℂ → ℂ` at `z`:
`cPartial2 F z = d/dt|_{t=0} F (z + t * I)`. -/
def cPartial2 (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (fun t : ℝ ↦ F (z + t * Complex.I)) 0

theorem cPartial2_def (F : ℂ → ℂ) (z : ℂ) :
    cPartial2 F z = deriv (fun t : ℝ ↦ F (z + t * Complex.I)) 0 := by
  rfl

/-- Real planar Laplacian of `F : ℂ → ℂ` at `z`:
`cLaplacian F z = cPartial1 (cPartial1 F) z + cPartial2 (cPartial2 F) z`. -/
def cLaplacian (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  cPartial1 (cPartial1 F) z + cPartial2 (cPartial2 F) z

theorem cLaplacian_def (F : ℂ → ℂ) (z : ℂ) :
    cLaplacian F z = cPartial1 (cPartial1 F) z + cPartial2 (cPartial2 F) z := by
  rfl

private lemma hasDerivAt_line1 (z : ℂ) : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) 1 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z

private lemma hasDerivAt_line2 (z : ℂ) :
    HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * Complex.I) Complex.I 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add z

private lemma hasDerivAt_along1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ ↦ f (z + t)) (fderiv ℝ f z 1) 0 := by
  have hf0 : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ)) := by simpa using hf.hasFDerivAt
  exact hf0.comp_hasDerivAt 0 (hasDerivAt_line1 z)

private lemma hasDerivAt_along2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ ↦ f (z + t * Complex.I)) (fderiv ℝ f z Complex.I) 0 := by
  have hf0 : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ) * Complex.I) := by
    simpa using hf.hasFDerivAt
  exact hf0.comp_hasDerivAt 0 (hasDerivAt_line2 z)

theorem cPartial1_eq_fderiv {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    cPartial1 F z = fderiv ℝ F z 1 :=
  (hasDerivAt_along1 hF).deriv

theorem cPartial2_eq_fderiv {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) :
    cPartial2 F z = fderiv ℝ F z Complex.I :=
  (hasDerivAt_along2 hF).deriv

private lemma fderiv_apply_eq_cPartial {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F z) (v : ℂ) :
    fderiv ℝ F z v = (v.re : ℂ) * cPartial1 F z + (v.im : ℂ) * cPartial2 F z := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, cPartial1_eq_fderiv hF, cPartial2_eq_fderiv hF]
  simp [Complex.real_smul]

private lemma hasFDerivAt_comp_holo {F g : ℂ → ℂ} {z w : ℂ}
    (hF : DifferentiableAt ℝ F (g z)) (hg : HasDerivAt g w z) :
    HasFDerivAt (fun z' ↦ F (g z'))
      (fderiv ℝ F (g z) ∘L (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w).restrictScalars ℝ) z :=
  hF.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)

private lemma cPartial1_comp_holo {F g : ℂ → ℂ} {z w : ℂ}
    (hF : DifferentiableAt ℝ F (g z)) (hg : HasDerivAt g w z) :
    cPartial1 (fun z' ↦ F (g z')) z =
      (w.re : ℂ) * cPartial1 F (g z) + (w.im : ℂ) * cPartial2 F (g z) := by
  have hcomp := hasFDerivAt_comp_holo hF hg
  rw [cPartial1_eq_fderiv hcomp.differentiableAt, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have h1 : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w).restrictScalars ℝ) 1 = w := by simp
  rw [h1]
  exact fderiv_apply_eq_cPartial hF w

private lemma cPartial2_comp_holo {F g : ℂ → ℂ} {z w : ℂ}
    (hF : DifferentiableAt ℝ F (g z)) (hg : HasDerivAt g w z) :
    cPartial2 (fun z' ↦ F (g z')) z =
      -((w.im : ℝ) : ℂ) * cPartial1 F (g z) + (w.re : ℂ) * cPartial2 F (g z) := by
  have hcomp := hasFDerivAt_comp_holo hF hg
  rw [cPartial2_eq_fderiv hcomp.differentiableAt, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hI : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w).restrictScalars ℝ) Complex.I =
      Complex.I * w := by simp [smul_eq_mul]
  rw [hI, fderiv_apply_eq_cPartial hF (Complex.I * w)]
  simp [Complex.mul_re, Complex.mul_im]

private lemma hasDerivAt_div_const {x x' : ℂ} (hx' : x' ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ x / z) (-x / x' ^ 2) x' := by
  have h := ((hasDerivAt_id x').inv hx').const_mul x
  refine h.congr_deriv ?_
  change x * (-1 / x' ^ 2) = -x / x' ^ 2; ring

/-- General first real partial derivative `∂₁` of `x' ↦ F (x / x')` at `x' ≠ 0`. -/
theorem cPartial1_div {F : ℂ → ℂ} {x x' : ℂ} (hx' : x' ≠ 0)
    (hF : DifferentiableAt ℝ F (x / x')) :
    cPartial1 (fun z ↦ F (x / z)) x' =
      (((-x / x' ^ 2).re : ℝ) : ℂ) * cPartial1 F (x / x') +
        (((-x / x' ^ 2).im : ℝ) : ℂ) * cPartial2 F (x / x') :=
  cPartial1_comp_holo hF (hasDerivAt_div_const hx')

/-- General second real partial derivative `∂₂` of `x' ↦ F (x / x')` at `x' ≠ 0`. -/
theorem cPartial2_div {F : ℂ → ℂ} {x x' : ℂ} (hx' : x' ≠ 0)
    (hF : DifferentiableAt ℝ F (x / x')) :
    cPartial2 (fun z ↦ F (x / z)) x' =
      -(((-x / x' ^ 2).im : ℝ) : ℂ) * cPartial1 F (x / x') +
        (((-x / x' ^ 2).re : ℝ) : ℂ) * cPartial2 F (x / x') :=
  cPartial2_comp_holo hF (hasDerivAt_div_const hx')

/-- First real partial derivative `∂₁` of `x' ↦ F (x / x')` at `x' = x` (`x ≠ 0`). -/
theorem cPartial1_div_self {F : ℂ → ℂ} (hF : ContDiff ℝ 2 F) {x : ℂ} (hx : x ≠ 0) :
    cPartial1 (fun x' ↦ F (x / x')) x =
      -(x.re / ‖x‖ ^ 2 : ℝ) * cPartial1 F 1 + (x.im / ‖x‖ ^ 2 : ℝ) * cPartial2 F 1 := by
  have hd : DifferentiableAt ℝ F (x / x) := (hF.differentiable (by norm_num)).differentiableAt
  rw [cPartial1_div hx hd, div_self hx]
  have h1 : -x / x ^ 2 = -x⁻¹ := by field_simp [hx]
  rw [h1, Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im, Complex.sq_norm]
  push_cast; ring

/-- Second real partial derivative `∂₂` of `x' ↦ F (x / x')` at `x' = x` (`x ≠ 0`). -/
theorem cPartial2_div_self {F : ℂ → ℂ} (hF : ContDiff ℝ 2 F) {x : ℂ} (hx : x ≠ 0) :
    cPartial2 (fun x' ↦ F (x / x')) x =
      -(x.im / ‖x‖ ^ 2 : ℝ) * cPartial1 F 1 - (x.re / ‖x‖ ^ 2 : ℝ) * cPartial2 F 1 := by
  have hd : DifferentiableAt ℝ F (x / x) := (hF.differentiable (by norm_num)).differentiableAt
  rw [cPartial2_div hx hd, div_self hx]
  have h1 : -x / x ^ 2 = -x⁻¹ := by field_simp [hx]
  rw [h1, Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im, Complex.sq_norm]
  push_cast; ring

private lemma cPartial1_congr_nhds {F G : ℂ → ℂ} {z : ℂ} (h : F =ᶠ[𝓝 z] G) :
    cPartial1 F z = cPartial1 G z := by
  have ht : Tendsto (fun t : ℝ ↦ z + (t : ℂ)) (𝓝 0) (𝓝 z) := by
    simpa using (hasDerivAt_line1 z).continuousAt.tendsto
  exact (h.comp_tendsto ht).deriv_eq

private lemma cPartial2_congr_nhds {F G : ℂ → ℂ} {z : ℂ} (h : F =ᶠ[𝓝 z] G) :
    cPartial2 F z = cPartial2 G z := by
  have ht : Tendsto (fun t : ℝ ↦ z + (t : ℂ) * Complex.I) (𝓝 0) (𝓝 z) := by
    simpa using (hasDerivAt_line2 z).continuousAt.tendsto
  exact (h.comp_tendsto ht).deriv_eq

private lemma differentiable_cPartial1 {F : ℂ → ℂ} (hF : ContDiff ℝ 2 F) :
    Differentiable ℝ (cPartial1 F) := by
  have hdF : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  simpa [funext fun z ↦ cPartial1_eq_fderiv (hdF z)] using
    (hf1.clm_apply contDiff_const).differentiable (by norm_num)

private lemma differentiable_cPartial2 {F : ℂ → ℂ} (hF : ContDiff ℝ 2 F) :
    Differentiable ℝ (cPartial2 F) := by
  have hdF : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  simpa [funext fun z ↦ cPartial2_eq_fderiv (hdF z)] using
    (hf1.clm_apply contDiff_const).differentiable (by norm_num)

private lemma cPartial1_lin_comb {u v f g : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    cPartial1 (fun w ↦ u w * f w + v w * g w) z =
      cPartial1 u z * f z + u z * cPartial1 f z + (cPartial1 v z * g z + v z * cPartial1 g z) := by
  have h := ((hasDerivAt_along1 hu).mul (hasDerivAt_along1 hf)).add
    ((hasDerivAt_along1 hv).mul (hasDerivAt_along1 hg))
  have h' : HasDerivAt
      ((fun t : ℝ ↦ u (z + t)) * (fun t : ℝ ↦ f (z + t)) +
        (fun t : ℝ ↦ v (z + t)) * (fun t : ℝ ↦ g (z + t)))
      (cPartial1 u z * f z + u z * cPartial1 f z +
        (cPartial1 v z * g z + v z * cPartial1 g z)) 0 := by
    simpa only [cPartial1_eq_fderiv hu, cPartial1_eq_fderiv hv,
      cPartial1_eq_fderiv hf, cPartial1_eq_fderiv hg, Complex.ofReal_zero, add_zero] using h
  exact h'.deriv

private lemma cPartial2_lin_comb {u v f g : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    cPartial2 (fun w ↦ u w * f w + v w * g w) z =
      cPartial2 u z * f z + u z * cPartial2 f z + (cPartial2 v z * g z + v z * cPartial2 g z) := by
  have h := ((hasDerivAt_along2 hu).mul (hasDerivAt_along2 hf)).add
    ((hasDerivAt_along2 hv).mul (hasDerivAt_along2 hg))
  have h' : HasDerivAt
      ((fun t : ℝ ↦ u (z + t * Complex.I)) * (fun t : ℝ ↦ f (z + t * Complex.I)) +
        (fun t : ℝ ↦ v (z + t * Complex.I)) * (fun t : ℝ ↦ g (z + t * Complex.I)))
      (cPartial2 u z * f z + u z * cPartial2 f z +
        (cPartial2 v z * g z + v z * cPartial2 g z)) 0 := by
    simpa only [cPartial2_eq_fderiv hu, cPartial2_eq_fderiv hv,
      cPartial2_eq_fderiv hf, cPartial2_eq_fderiv hg,
      Complex.ofReal_zero, zero_mul, add_zero] using h
  exact h'.deriv

private lemma hasDerivAt_neg_div_sq {x z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ -x / w ^ 2) (2 * x / z ^ 3) z :=
  (((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz)).const_mul (-x)).congr_deriv
    (by field_simp [hz]; ring)

private lemma hasDerivAt_holo_line1 {w : ℂ → ℂ} {z w' : ℂ} (hw : HasDerivAt w w' z) :
    HasDerivAt (fun t : ℝ ↦ w (z + t)) w' 0 := by
  have hw0 : HasFDerivAt w ((ContinuousLinearMap.toSpanSingleton ℂ w').restrictScalars ℝ)
      (z + ((0 : ℝ) : ℂ)) := by
    simpa using hw.hasFDerivAt.restrictScalars ℝ
  exact (hw0.comp_hasDerivAt 0 (hasDerivAt_line1 z)).congr_deriv (by simp)

private lemma hasDerivAt_holo_line2 {w : ℂ → ℂ} {z w' : ℂ} (hw : HasDerivAt w w' z) :
    HasDerivAt (fun t : ℝ ↦ w (z + t * Complex.I)) (w' * Complex.I) 0 := by
  have hw0 : HasFDerivAt w ((ContinuousLinearMap.toSpanSingleton ℂ w').restrictScalars ℝ)
      (z + ((0 : ℝ) : ℂ) * Complex.I) := by
    simpa using hw.hasFDerivAt.restrictScalars ℝ
  exact (hw0.comp_hasDerivAt 0 (hasDerivAt_line2 z)).congr_deriv (by simp [mul_comm])

private lemma cPartial1_re_of_holo {w : ℂ → ℂ} {z w' : ℂ} (hw : HasDerivAt w w' z) :
    cPartial1 (fun z' ↦ ((w z').re : ℂ)) z = ((w'.re : ℝ) : ℂ) :=
  ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_holo_line1 hw)).deriv

private lemma cPartial2_re_of_holo {w : ℂ → ℂ} {z w' : ℂ} (hw : HasDerivAt w w' z) :
    cPartial2 (fun z' ↦ ((w z').re : ℂ)) z = -((w'.im : ℝ) : ℂ) := by
  have h := ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_holo_line2 hw)).deriv
  change cPartial2 (fun z' ↦ ((w z').re : ℂ)) z = (((w' * Complex.I).re : ℝ) : ℂ) at h
  simpa [Complex.mul_re] using h

private lemma cPartial1_im_of_holo {w : ℂ → ℂ} {z w' : ℂ} (hw : HasDerivAt w w' z) :
    cPartial1 (fun z' ↦ ((w z').im : ℂ)) z = ((w'.im : ℝ) : ℂ) :=
  ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_holo_line1 hw)).deriv

private lemma cPartial2_im_of_holo {w : ℂ → ℂ} {z w' : ℂ} (hw : HasDerivAt w w' z) :
    cPartial2 (fun z' ↦ ((w z').im : ℂ)) z = ((w'.re : ℝ) : ℂ) := by
  have h := ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_holo_line2 hw)).deriv
  change cPartial2 (fun z' ↦ ((w z').im : ℂ)) z = (((w' * Complex.I).im : ℝ) : ℂ) at h
  simpa [Complex.mul_im] using h

/-- General second real partial derivative `∂₁²` of `x' ↦ F (x / x')` at `x' ≠ 0`. -/
theorem cPartial1_cPartial1_div {F : ℂ → ℂ} (hF : ContDiff ℝ 2 F) {x x' : ℂ} (hx' : x' ≠ 0) :
    cPartial1 (cPartial1 (fun z ↦ F (x / z))) x' =
      (((2 * x / x' ^ 3).re : ℝ) : ℂ) * cPartial1 F (x / x') +
        (((2 * x / x' ^ 3).im : ℝ) : ℂ) * cPartial2 F (x / x') +
        ((((-x / x' ^ 2).re : ℝ) : ℂ) ^ 2 * cPartial1 (cPartial1 F) (x / x') +
          (((-x / x' ^ 2).re : ℝ) : ℂ) * (((-x / x' ^ 2).im : ℝ) : ℂ) *
            (cPartial2 (cPartial1 F) (x / x') + cPartial1 (cPartial2 F) (x / x')) +
          (((-x / x' ^ 2).im : ℝ) : ℂ) ^ 2 * cPartial2 (cPartial2 F) (x / x')) := by
  have hdF : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hdF1 := differentiable_cPartial1 hF
  have hdF2 := differentiable_cPartial2 hF
  let w : ℂ → ℂ := fun z ↦ -x / z ^ 2
  let u : ℂ → ℂ := fun z ↦ ((w z).re : ℂ)
  let v : ℂ → ℂ := fun z ↦ ((w z).im : ℂ)
  have hnhds : cPartial1 (fun z ↦ F (x / z)) =ᶠ[𝓝 x']
      fun z ↦ u z * cPartial1 F (x / z) + v z * cPartial2 F (x / z) := by
    filter_upwards [isOpen_ne.mem_nhds hx'] with z hz; exact cPartial1_div hz (hdF (x / z))
  rw [cPartial1_congr_nhds hnhds]
  have hw := hasDerivAt_neg_div_sq (x := x) hx'
  have hu : DifferentiableAt ℝ u x' :=
    (Complex.ofRealCLM.comp Complex.reCLM).differentiableAt.comp x'
      (hw.differentiableAt.restrictScalars ℝ)
  have hv : DifferentiableAt ℝ v x' :=
    (Complex.ofRealCLM.comp Complex.imCLM).differentiableAt.comp x'
      (hw.differentiableAt.restrictScalars ℝ)
  have hg : DifferentiableAt ℝ (fun z ↦ x / z) x' :=
    (hasDerivAt_div_const hx').differentiableAt.restrictScalars ℝ
  have h1 : DifferentiableAt ℝ (fun z ↦ cPartial1 F (x / z)) x' := hdF1.differentiableAt.comp x' hg
  have h2 : DifferentiableAt ℝ (fun z ↦ cPartial2 F (x / z)) x' := hdF2.differentiableAt.comp x' hg
  rw [cPartial1_lin_comb hu hv h1 h2, cPartial1_re_of_holo hw, cPartial1_im_of_holo hw,
    cPartial1_div hx' (hdF1 _), cPartial1_div hx' (hdF2 _)]
  dsimp [u, v, w]; ring

/-- General second real partial derivative `∂₂²` of `x' ↦ F (x / x')` at `x' ≠ 0`. -/
theorem cPartial2_cPartial2_div {F : ℂ → ℂ} (hF : ContDiff ℝ 2 F) {x x' : ℂ} (hx' : x' ≠ 0) :
    cPartial2 (cPartial2 (fun z ↦ F (x / z))) x' =
      -(((2 * x / x' ^ 3).re : ℝ) : ℂ) * cPartial1 F (x / x') -
        (((2 * x / x' ^ 3).im : ℝ) : ℂ) * cPartial2 F (x / x') +
        ((((-x / x' ^ 2).im : ℝ) : ℂ) ^ 2 * cPartial1 (cPartial1 F) (x / x') -
          (((-x / x' ^ 2).re : ℝ) : ℂ) * (((-x / x' ^ 2).im : ℝ) : ℂ) *
            (cPartial2 (cPartial1 F) (x / x') + cPartial1 (cPartial2 F) (x / x')) +
          (((-x / x' ^ 2).re : ℝ) : ℂ) ^ 2 * cPartial2 (cPartial2 F) (x / x')) := by
  have hdF := hF.differentiable (by norm_num)
  have hdF1 := differentiable_cPartial1 hF
  have hdF2 := differentiable_cPartial2 hF
  let w : ℂ → ℂ := fun z ↦ -x / z ^ 2
  let u : ℂ → ℂ := fun z ↦ ((w z).re : ℂ)
  let nv : ℂ → ℂ := fun z ↦ -((w z).im : ℂ)
  have hnhds : cPartial2 (fun z ↦ F (x / z)) =ᶠ[𝓝 x']
      fun z ↦ nv z * cPartial1 F (x / z) + u z * cPartial2 F (x / z) := by
    filter_upwards [isOpen_ne.mem_nhds hx'] with z hz
    simpa [nv, u, w] using cPartial2_div hz (hdF (x / z))
  rw [cPartial2_congr_nhds hnhds]
  have hw := hasDerivAt_neg_div_sq (x := x) hx'
  have hu : DifferentiableAt ℝ u x' :=
    (Complex.ofRealCLM.comp Complex.reCLM).differentiableAt.comp x'
      (hw.differentiableAt.restrictScalars ℝ)
  have him_diff : DifferentiableAt ℝ (fun z' ↦ ((w z').im : ℂ)) x' :=
    (Complex.ofRealCLM.comp Complex.imCLM).differentiableAt.comp x'
      (hw.differentiableAt.restrictScalars ℝ)
  have hnv : DifferentiableAt ℝ nv x' := him_diff.neg
  have hg : DifferentiableAt ℝ (fun z ↦ x / z) x' :=
    (hasDerivAt_div_const hx').differentiableAt.restrictScalars ℝ
  have hnv2 : cPartial2 nv x' = -((2 * x / x' ^ 3).re : ℂ) :=
    (hasDerivAt_along2 him_diff).neg.deriv.trans
      (congrArg Neg.neg ((cPartial2_eq_fderiv him_diff).symm.trans (cPartial2_im_of_holo hw)))
  have h1 : DifferentiableAt ℝ (fun z ↦ cPartial1 F (x / z)) x' := hdF1.differentiableAt.comp x' hg
  have h2 : DifferentiableAt ℝ (fun z ↦ cPartial2 F (x / z)) x' := hdF2.differentiableAt.comp x' hg
  rw [cPartial2_lin_comb hnv hu h1 h2, hnv2, cPartial2_re_of_holo hw,
    cPartial2_div hx' (hdF1 _), cPartial2_div hx' (hdF2 _)]
  dsimp [nv, u, w]; ring

/-- General conformal Laplacian identity for `x' ↦ F (x / x')` at `x' ≠ 0`:
`cLaplacian (fun x' ↦ F (x / x')) x' = ((‖x‖ ^ 2 / ‖x'‖ ^ 4 : ℝ) : ℂ) * cLaplacian F (x / x')`. -/
theorem cLaplacian_div {F : ℂ → ℂ} (hF : ContDiff ℝ 2 F) {x x' : ℂ} (hx' : x' ≠ 0) :
    cLaplacian (fun z ↦ F (x / z)) x' =
      ((‖x‖ ^ 2 / ‖x'‖ ^ 4 : ℝ) : ℂ) * cLaplacian F (x / x') := by
  rw [cLaplacian_def, cPartial1_cPartial1_div hF hx',
    cPartial2_cPartial2_div hF hx', cLaplacian_def]
  set u : ℝ := (-x / x' ^ 2).re
  set v : ℝ := (-x / x' ^ 2).im
  have huv : ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) = ((‖x‖ ^ 2 / ‖x'‖ ^ 4 : ℝ) : ℂ) := by
    have h1 : u ^ 2 + v ^ 2 = ‖x‖ ^ 2 / ‖x'‖ ^ 4 := by
      have hu2 : u ^ 2 = u * u := sq u
      have hv2 : v ^ 2 = v * v := sq v
      rw [hu2, hv2]; dsimp [u, v]
      rw [← Complex.normSq_apply (-x / x' ^ 2), Complex.normSq_div, Complex.normSq_neg,
        map_pow, ← Complex.sq_norm, ← Complex.sq_norm]
      ring
    exact_mod_cast h1
  calc
    _ = ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) * (cPartial1 (cPartial1 F) (x / x') +
          cPartial2 (cPartial2 F) (x / x')) := by ring
    _ = ((‖x‖ ^ 2 / ‖x'‖ ^ 4 : ℝ) : ℂ) *
          (cPartial1 (cPartial1 F) (x / x') + cPartial2 (cPartial2 F) (x / x')) := by rw [huv]

/-- Conformal Laplacian identity at `x' = x` (`x ≠ 0`):
`cLaplacian (fun x' ↦ F (x / x')) x = (‖x‖ ^ 2 : ℂ)⁻¹ * cLaplacian F 1`. -/
theorem cLaplacian_div_self {F : ℂ → ℂ} (hF : ContDiff ℝ 2 F) {x : ℂ} (hx : x ≠ 0) :
    cLaplacian (fun x' ↦ F (x / x')) x = (‖x‖ ^ 2 : ℂ)⁻¹ * cLaplacian F 1 := by
  rw [cLaplacian_div hF hx, div_self hx]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [show (‖x‖ ^ 2 / ‖x‖ ^ 4 : ℝ) = (‖x‖ ^ 2)⁻¹ by field_simp [hnorm]]
  push_cast; rfl


end PaperLib.AffineQuantization
