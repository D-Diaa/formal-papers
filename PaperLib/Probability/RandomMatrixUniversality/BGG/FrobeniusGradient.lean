/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.MatrixOUDensity
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BakryEmeryLSI

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Frobenius Gradient Metric, `O(N)`-Invariance, and Matrix OU Derivatives

This module defines the dual Frobenius gradient inner product `frobGradInner` and squared gradient
norm `frobSqGrad` on `SymCoord N` (symmetric matrix diagonal/strict-upper coordinates),
proves their exact `O(N)`-invariance under orthogonal conjugation `adSymCLM U`, proves the
single-coordinate Fubini resampling theorem on finite product probability measures, and computes
exact spatial and temporal derivatives of `ouMatrixDensity`.

## Main definitions and results
- `frobGradInner`, `frobSqGrad`: dual Frobenius gradient metric
  `∑_i ∂_i f ∂_i g + (1/2) ∑_{i<j} ∂_{ij} f ∂_{ij} g`.
- `frobGradInner_comp_adSymCLM`, `frobSqGrad_comp_adSymCLM`: exact `O(N)`-invariance.
- `sqGradNorm_restrict_diag_le_frobSqGrad`: diagonal restriction bounds eigenvalue squared gradient.
- `measurePreserving_pi_update`, `bgg_int_pi_update_eq`: single-coordinate Fubini resampling.
- `ouMatrixDensityDerivDiag`, `ouMatrixDensityDerivOffDiag`, `ouMatrixDensityDerivT`:
  exact coordinate and time derivatives of `ouMatrixDensity`.
- `contDiff_ouMatrixDensity`, `fderiv_ouMatrixDensity_diag`, `fderiv_ouMatrixDensity_offDiag`,
  `hasDerivAt_ouMatrixDensity_t`.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ## Section 1: Frobenius Gradient Metric and `O(N)`-Invariance -/

/-- Dual Frobenius inner product of gradients on `SymCoord N`:
`∑_i (∂_{ii} f)(∂_{ii} g) + (1/2) ∑_{i < j} (∂_{ij} f)(∂_{ij} g)`. -/
def frobGradInner {N : ℕ}
    (f g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  (∑ i : Fin N,
      fderiv ℝ f c (Pi.single i 1, 0) * fderiv ℝ g c (Pi.single i 1, 0)) +
    (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      fderiv ℝ f c (0, Pi.single p 1) * fderiv ℝ g c (0, Pi.single p 1)

/-- Definitional expansion of `ProbabilityTheory.frobGradInner`. -/
theorem frobGradInner_def {N : ℕ}
    (f g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobGradInner f g c =
      (∑ i : Fin N,
          fderiv ℝ f c (Pi.single i 1, 0) * fderiv ℝ g c (Pi.single i 1, 0)) +
        (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          fderiv ℝ f c (0, Pi.single p 1) * fderiv ℝ g c (0, Pi.single p 1) := (rfl)

/-- Dual Frobenius squared gradient norm on `SymCoord N`. -/
def frobSqGrad {N : ℕ}
    (f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  frobGradInner f f c

/-- Definitional expansion of `ProbabilityTheory.frobSqGrad`. -/
theorem frobSqGrad_def {N : ℕ}
    (f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobSqGrad f c = frobGradInner f f c := (rfl)

theorem frobSqGrad_eq_sum {N : ℕ}
    (f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobSqGrad f c =
      (∑ i : Fin N, (fderiv ℝ f c (Pi.single i 1, 0)) ^ 2) +
        (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          (fderiv ℝ f c (0, Pi.single p 1)) ^ 2 := by
  rw [frobSqGrad_def, frobGradInner_def]
  simp only [sq]

theorem frobSqGrad_nonneg {N : ℕ}
    (f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    0 ≤ frobSqGrad f c := by
  rw [frobSqGrad_eq_sum]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem frobGradInner_comm {N : ℕ}
    (f g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobGradInner f g c = frobGradInner g f c := by
  rw [frobGradInner_def, frobGradInner_def]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp]
theorem frobGradInner_const_left {N : ℕ} (a : ℝ)
    (g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobGradInner (fun _ ↦ a) g c = 0 := by
  simp [frobGradInner_def]

@[simp]
theorem frobGradInner_const_right {N : ℕ}
    (f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ) (a : ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobGradInner f (fun _ ↦ a) c = 0 := by
  rw [frobGradInner_comm]; exact frobGradInner_const_left a f c

@[simp]
theorem frobSqGrad_const {N : ℕ} (a : ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobSqGrad (fun _ ↦ a) c = 0 := by
  rw [frobSqGrad_def]; exact frobGradInner_const_left a _ c

@[simp]
theorem frobGradInner_add_const_left {N : ℕ}
    (f g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (a : ℝ) (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    frobGradInner (fun x ↦ f x + a) g c = frobGradInner f g c := by
  simp [frobGradInner_def, fderiv_add_const]

/-- Chain rule for `log`: `frobGradInner (log ∘ f) f c = frobSqGrad f c / f c`. -/
theorem frobGradInner_log_self {N : ℕ}
    {f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    {c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)}
    (hf : DifferentiableAt ℝ f c) (hpos : f c ≠ 0) :
    frobGradInner (fun x ↦ Real.log (f x)) f c = frobSqGrad f c / f c := by
  have hfd : HasFDerivAt (fun x ↦ Real.log (f x)) ((f c)⁻¹ • fderiv ℝ f c) c :=
    (Real.hasDerivAt_log hpos).comp_hasFDerivAt c hf.hasFDerivAt
  rw [frobGradInner_def, hfd.fderiv, frobSqGrad_eq_sum]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hd : ∀ i : Fin N, (f c)⁻¹ * fderiv ℝ f c (Pi.single i 1, 0) *
      fderiv ℝ f c (Pi.single i 1, 0) = (f c)⁻¹ * (fderiv ℝ f c (Pi.single i 1, 0)) ^ 2 :=
    fun _ ↦ by ring
  have ho : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      (f c)⁻¹ * fderiv ℝ f c (0, Pi.single p 1) * fderiv ℝ f c (0, Pi.single p 1) =
        (f c)⁻¹ * (fderiv ℝ f c (0, Pi.single p 1)) ^ 2 := fun _ ↦ by ring
  simp_rw [hd, ho, ← Finset.mul_sum]
  ring

/-- Cauchy-Schwarz inequality for `frobGradInner`. -/
theorem frobGradInner_sq_le {N : ℕ}
    (f g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    (frobGradInner f g c) ^ 2 ≤ frobSqGrad f c * frobSqGrad g c := by
  let a : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ :=
    Sum.elim (fun i ↦ fderiv ℝ f c (Pi.single i 1, 0))
      (fun p ↦ (Real.sqrt 2)⁻¹ * fderiv ℝ f c (0, Pi.single p 1))
  let b : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} → ℝ :=
    Sum.elim (fun i ↦ fderiv ℝ g c (Pi.single i 1, 0))
      (fun p ↦ (Real.sqrt 2)⁻¹ * fderiv ℝ g c (0, Pi.single p 1))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hsq2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
  have hab : ∑ s, a s * b s = frobGradInner f g c := by
    rw [Fintype.sum_sum_type, frobGradInner_def]
    simp only [a, b, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    calc (Real.sqrt 2)⁻¹ * fderiv ℝ f c (0, Pi.single p 1) *
          ((Real.sqrt 2)⁻¹ * fderiv ℝ g c (0, Pi.single p 1))
        = ((Real.sqrt 2)⁻¹) ^ 2 *
            (fderiv ℝ f c (0, Pi.single p 1) * fderiv ℝ g c (0, Pi.single p 1)) := by ring
      _ = (1 / 2 : ℝ) *
            (fderiv ℝ f c (0, Pi.single p 1) * fderiv ℝ g c (0, Pi.single p 1)) := by rw [hsq2]
  have haa : ∑ s, (a s) ^ 2 = frobSqGrad f c := by
    rw [Fintype.sum_sum_type, frobSqGrad_eq_sum]
    simp only [a, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_pow, hsq2]
  have hbb : ∑ s, (b s) ^ 2 = frobSqGrad g c := by
    rw [Fintype.sum_sum_type, frobSqGrad_eq_sum]
    simp only [b, Sum.elim_inl, Sum.elim_inr]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_pow, hsq2]
  rw [hab, haa, hbb] at hcs
  exact hcs

/-- Restricting a differentiable function on `SymCoord N` to the diagonal subspace `(x, 0)` has
squared Euclidean gradient norm bounded above by `frobSqGrad`. -/
theorem sqGradNorm_restrict_diag_le_frobSqGrad {N : ℕ}
    {f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    {x : Fin N → ℝ} (hf : DifferentiableAt ℝ f (x, 0)) :
    sqGradNorm (fun y : Fin N → ℝ ↦ f (y, 0)) x ≤ frobSqGrad f (x, 0) := by
  let ι_d : (Fin N → ℝ) →L[ℝ]
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
    ContinuousLinearMap.inl ℝ (Fin N → ℝ) ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)
  have hfd : HasFDerivAt (fun y : Fin N → ℝ ↦ f (y, 0)) ((fderiv ℝ f (x, 0)).comp ι_d) x :=
    hf.hasFDerivAt.comp x ι_d.hasFDerivAt
  rw [sqGradNorm_def, hfd.fderiv, frobSqGrad_eq_sum]
  have heq : (∑ i : Fin N, (((fderiv ℝ f (x, 0)).comp ι_d) (Pi.single i 1)) ^ 2) =
      ∑ i : Fin N, (fderiv ℝ f (x, 0) (Pi.single i 1, 0)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ι_d]
  rw [heq]
  exact le_add_of_nonneg_right
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private def frobScaleEquiv (N : ℕ) :
    ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) ≃ₗ[ℝ]
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) where
  toFun := fun c ↦ (c.1, fun p ↦ Real.sqrt 2 * c.2 p)
  invFun := fun c ↦ (c.1, fun p ↦ (Real.sqrt 2)⁻¹ * c.2 p)
  map_add' := fun a b ↦ Prod.ext rfl (funext fun p ↦ mul_add _ _ _)
  map_smul' := fun r a ↦ Prod.ext rfl (funext fun p ↦ by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
  left_inv := fun c ↦ Prod.ext rfl (funext fun p ↦ by
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp [hsq])
  right_inv := fun c ↦ Prod.ext rfl (funext fun p ↦ by
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    simp [hsq])

private theorem frobGradInner_linear_comp_adSymCLM {N : ℕ}
    (U : Matrix.unitaryGroup (Fin N) ℝ)
    (L₁ L₂ :
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →ₗ[ℝ] ℝ) :
    (∑ i : Fin N, L₁ (adSymCLM U (Pi.single i 1, 0)) * L₂ (adSymCLM U (Pi.single i 1, 0))) +
      (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        L₁ (adSymCLM U (0, Pi.single p 1)) * L₂ (adSymCLM U (0, Pi.single p 1)) =
      (∑ i : Fin N, L₁ (Pi.single i 1, 0) * L₂ (Pi.single i 1, 0)) +
        (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          L₁ (0, Pi.single p 1) * L₂ (0, Pi.single p 1) := by
  classical
  have hUtU : U.1ᵀ * U.1 = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.2
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let e := frobScaleEquiv N
  let b := symCoordBasis N
  let T : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →ₗ[ℝ]
      ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :=
    (e : _ →ₗ[ℝ] _) ∘ₗ (adSymCLM U).toLinearMap ∘ₗ (e.symm : _ →ₗ[ℝ] _)
  have hdot_T (a₁ a₂ : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
      (∑ i : Fin N, (T a₁).1 i * (T a₂).1 i) +
        (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (T a₁).2 p * (T a₂).2 p) =
      (∑ i : Fin N, a₁.1 i * a₂.1 i) +
        (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, a₁.2 p * a₂.2 p) := by
    have htr (x y : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
        (∑ i : Fin N, (e x).1 i * (e y).1 i) +
          (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2}, (e x).2 p * (e y).2 p) =
        (realSymOfCoord x * realSymOfCoord y).trace := by
      rw [trace_mul_realSymOfCoord]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (Real.sqrt 2 * x.2 p) * (Real.sqrt 2 * y.2 p) = 2 * (x.2 p * y.2 p)
      calc (Real.sqrt 2 * x.2 p) * (Real.sqrt 2 * y.2 p)
          = (Real.sqrt 2 * Real.sqrt 2) * (x.2 p * y.2 p) := by ring
        _ = 2 * (x.2 p * y.2 p) := by rw [Real.mul_self_sqrt (by positivity)]
    have h1 := htr (adSymCLM U (e.symm a₁)) (adSymCLM U (e.symm a₂))
    have h2 := htr (e.symm a₁) (e.symm a₂)
    simp only [LinearEquiv.apply_symm_apply] at h2
    change (∑ i : Fin N, (e (adSymCLM U (e.symm a₁))).1 i *
          (e (adSymCLM U (e.symm a₂))).1 i) +
        (∑ p, (e (adSymCLM U (e.symm a₁))).2 p * (e (adSymCLM U (e.symm a₂))).2 p) = _
    rw [h1, h2, realSymOfCoord_adSymCLM, realSymOfCoord_adSymCLM]
    calc (U.1 * realSymOfCoord (e.symm a₁) * U.1ᵀ *
            (U.1 * realSymOfCoord (e.symm a₂) * U.1ᵀ)).trace
        = (U.1 * realSymOfCoord (e.symm a₁) * (U.1ᵀ * U.1) *
            realSymOfCoord (e.symm a₂) * U.1ᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (U.1 * realSymOfCoord (e.symm a₁) * realSymOfCoord (e.symm a₂) * U.1ᵀ).trace := by
          rw [hUtU, Matrix.mul_one]
      _ = (U.1ᵀ * U.1 * realSymOfCoord (e.symm a₁) * realSymOfCoord (e.symm a₂)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (realSymOfCoord (e.symm a₁) * realSymOfCoord (e.symm a₂)).trace := by
          rw [hUtU, one_mul]
  let M := LinearMap.toMatrix b b T
  have hMtM : Mᵀ * M = 1 := by
    ext α β
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply, M, LinearMap.toMatrix_apply, b, symCoordBasis_repr_apply]
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hdot_T (symCoordBasis N α) (symCoordBasis N β)]
    cases α with
    | inl i =>
      cases β with
      | inl j => simp [symCoordBasis_def, Pi.single_apply, eq_comm]
      | inr q => simp [symCoordBasis_def]
    | inr p =>
      cases β with
      | inl j => simp [symCoordBasis_def]
      | inr q => simp [symCoordBasis_def, Pi.single_apply, eq_comm]
  have hMMt : M * Mᵀ = 1 := mul_eq_one_comm.mp hMtM
  let v : Fin N ⊕ {ij : Fin N × Fin N // ij.1 < ij.2} →
      (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) := fun α ↦ e.symm (b α)
  have hv_inl : ∀ i : Fin N, v (Sum.inl i) = (Pi.single i 1, 0) := fun i ↦ by
    ext j
    · simp [v, b, symCoordBasis_def, e, frobScaleEquiv]
    · simp [v, b, symCoordBasis_def, e, frobScaleEquiv]
  have hv_inr : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      v (Sum.inr p) = (Real.sqrt 2)⁻¹ • (0, Pi.single p 1) := fun p ↦ by
    ext j
    · simp [v, b, symCoordBasis_def, e, frobScaleEquiv]
    · simp [v, b, symCoordBasis_def, e, frobScaleEquiv]
  have hsum_eq : ∀ (K₁ K₂ : ((Fin N → ℝ) ×
        ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) →ₗ[ℝ] ℝ),
      ∑ α, K₁ (v α) * K₂ (v α) =
        (∑ i : Fin N, K₁ (Pi.single i 1, 0) * K₂ (Pi.single i 1, 0)) +
          (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
            K₁ (0, Pi.single p 1) * K₂ (0, Pi.single p 1) := fun K₁ K₂ ↦ by
    rw [Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hv_inl]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hv_inr, K₁.map_smul, K₂.map_smul, smul_eq_mul, smul_eq_mul]
      have hsq2 : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
      calc (Real.sqrt 2)⁻¹ * K₁ (0, Pi.single p 1) *
            ((Real.sqrt 2)⁻¹ * K₂ (0, Pi.single p 1))
          = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
              (K₁ (0, Pi.single p 1) * K₂ (0, Pi.single p 1)) := by ring
        _ = (1 / 2 : ℝ) * (K₁ (0, Pi.single p 1) * K₂ (0, Pi.single p 1)) := by rw [hsq2]
  have hAv : ∀ α, adSymCLM U (v α) = ∑ β, M β α • v β := fun α ↦ by
    have hT : T (b α) = ∑ β, M β α • b β := by
      have hrepr := (b.sum_repr (T (b α))).symm
      rw [hrepr]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp [M, LinearMap.toMatrix_apply]
    calc adSymCLM U (v α) = e.symm (e (adSymCLM U (e.symm (b α)))) := (e.symm_apply_apply _).symm
      _ = e.symm (T (b α)) := rfl
      _ = e.symm (∑ β, M β α • b β) := by rw [hT]
      _ = ∑ β, M β α • v β := by simp [map_sum, map_smul, v]
  let L₁' := L₁ ∘ₗ (adSymCLM U).toLinearMap
  let L₂' := L₂ ∘ₗ (adSymCLM U).toLinearMap
  have hL : (∑ i : Fin N, L₁ (adSymCLM U (Pi.single i 1, 0)) *
        L₂ (adSymCLM U (Pi.single i 1, 0))) +
      (1 / 2 : ℝ) * ∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        L₁ (adSymCLM U (0, Pi.single p 1)) * L₂ (adSymCLM U (0, Pi.single p 1)) =
      ∑ α, L₁' (v α) * L₂' (v α) := (hsum_eq L₁' L₂').symm
  rw [hL, ← hsum_eq L₁ L₂]
  have hterm : ∀ α, L₁' (v α) * L₂' (v α) =
      ∑ β, ∑ γ, (M β α * M γ α) * (L₁ (v β) * L₂ (v γ)) := fun α ↦ by
    change L₁ (adSymCLM U (v α)) * L₂ (adSymCLM U (v α)) = _
    rw [hAv α, map_sum, map_sum]
    simp_rw [map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_comm]
  have hrow : ∀ γ, (∑ α, (M β α * M γ α) * (L₁ (v β) * L₂ (v γ))) =
      (if β = γ then 1 else 0) * (L₁ (v β) * L₂ (v γ)) := fun γ ↦ by
    rw [← Finset.sum_mul]
    congr 1
    have h := congr_fun (congr_fun hMMt β) γ
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  simp_rw [hrow]
  simp

/-- Exact `O(N)`-invariance of `frobGradInner` under orthogonal conjugation `adSymCLM U`. -/
theorem frobGradInner_comp_adSymCLM {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    {f g : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    {c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)}
    (hf : DifferentiableAt ℝ f (adSymCLM U c))
    (hg : DifferentiableAt ℝ g (adSymCLM U c)) :
    frobGradInner (f ∘ adSymCLM U) (g ∘ adSymCLM U) c =
      frobGradInner f g (adSymCLM U c) := by
  have hf' : HasFDerivAt (f ∘ adSymCLM U)
      ((fderiv ℝ f (adSymCLM U c)).comp (adSymCLM U)) c :=
    hf.hasFDerivAt.comp c (adSymCLM U).hasFDerivAt
  have hg' : HasFDerivAt (g ∘ adSymCLM U)
      ((fderiv ℝ g (adSymCLM U c)).comp (adSymCLM U)) c :=
    hg.hasFDerivAt.comp c (adSymCLM U).hasFDerivAt
  rw [frobGradInner_def, frobGradInner_def, hf'.fderiv, hg'.fderiv]
  exact frobGradInner_linear_comp_adSymCLM U
    (fderiv ℝ f (adSymCLM U c)).toLinearMap (fderiv ℝ g (adSymCLM U c)).toLinearMap

/-- Exact `O(N)`-invariance of `frobSqGrad` under orthogonal conjugation `adSymCLM U`. -/
theorem frobSqGrad_comp_adSymCLM {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℝ)
    {f : ((Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) → ℝ}
    {c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)}
    (hf : DifferentiableAt ℝ f (adSymCLM U c)) :
    frobSqGrad (f ∘ adSymCLM U) c = frobSqGrad f (adSymCLM U c) :=
  frobGradInner_comp_adSymCLM U hf hf

/-! ## Section 2: Single-Coordinate Fubini on Finite Product Probability Measures -/

/-- Resampling a single coordinate `i` via `Function.update y i t` preserves any finite product
probability measure. -/
theorem measurePreserving_pi_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ ↦ Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hm : Measurable (fun p : (ι → ℝ) × ℝ ↦ Function.update p.1 i p.2) := by
    rw [measurable_pi_iff]
    intro j
    by_cases hj : j = i
    · subst hj
      have heq : (fun p : (ι → ℝ) × ℝ ↦ Function.update p.1 j p.2 j) = Prod.snd :=
        funext fun p ↦ Function.update_self j p.2 p.1
      rw [heq]; exact measurable_snd
    · have heq : (fun p : (ι → ℝ) × ℝ ↦ Function.update p.1 i p.2 j) =
          (fun x : ι → ℝ ↦ x j) ∘ Prod.fst :=
        funext fun p ↦ Function.update_of_ne hj p.2 p.1
      rw [heq]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let r : ι → Set ℝ := fun j ↦ if j = i then Set.univ else s j
  have hr_pre : (fun p : (ι → ℝ) × ℝ ↦ Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi r) ×ˢ (s i) := by
    ext ⟨y, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j ↦ ?_, by simpa [Function.update] using h i⟩
      by_cases hj : j = i
      · simp [r, hj]
      · simpa [r, hj, Function.update] using h j
    · rintro ⟨hy, ht⟩ j
      by_cases hj : j = i
      · subst hj; simpa [Function.update] using ht
      · simpa [r, hj, Function.update] using hy j
  rw [hr_pre, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ μ j (r j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ μ j (s j)) (Finset.mem_univ i)]
  have hri : μ i (r i) = 1 := by simp [r]
  have hprod : ∏ j ∈ Finset.univ.erase i, μ j (r j) =
      ∏ j ∈ Finset.univ.erase i, μ j (s j) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [r, Finset.ne_of_mem_erase hj]
  rw [hri, one_mul, hprod, mul_comm]

/-- Single-coordinate Fubini identity on `Measure.pi μ`: resampling coordinate `i`. -/
theorem bgg_int_pi_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (i : ι)
    {F : (ι → ℝ) → ℝ} (hF : Integrable F (Measure.pi μ)) :
    ∫ x, F x ∂(Measure.pi μ) =
      ∫ y, (∫ t, F (Function.update y i t) ∂(μ i)) ∂(Measure.pi μ) := by
  have hmp := measurePreserving_pi_update μ i
  have h1 : ∫ x, F x ∂(Measure.pi μ) =
      ∫ p, F (Function.update p.1 i p.2) ∂((Measure.pi μ).prod (μ i)) := by
    have hmeas : AEStronglyMeasurable F
        (Measure.map (fun p : (ι → ℝ) × ℝ ↦ Function.update p.1 i p.2)
          ((Measure.pi μ).prod (μ i))) := by
      rw [hmp.map_eq]; exact hF.aestronglyMeasurable
    calc ∫ x, F x ∂(Measure.pi μ)
        = ∫ x, F x ∂(Measure.map (fun p : (ι → ℝ) × ℝ ↦ Function.update p.1 i p.2)
            ((Measure.pi μ).prod (μ i))) := by rw [hmp.map_eq]
      _ = ∫ p, F (Function.update p.1 i p.2) ∂((Measure.pi μ).prod (μ i)) :=
          integral_map hmp.measurable.aemeasurable hmeas
  rw [h1]
  exact integral_prod (fun p : (ι → ℝ) × ℝ ↦ F (Function.update p.1 i p.2))
    (hmp.integrable_comp_of_integrable hF)

/-! ## Section 3: Spatial and Temporal Derivatives of `ouMatrixDensity` -/

/-- Partial derivative of `ouMatrixDensity N t μ₀` along diagonal coordinate `i`. -/
def ouMatrixDensityDerivDiag (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (i : Fin N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  (ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
    (∏ j ∈ Finset.univ.erase i,
      ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
    (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p))

/-- Definitional expansion of `ProbabilityTheory.ouMatrixDensityDerivDiag`. -/
theorem ouMatrixDensityDerivDiag_def (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) (i : Fin N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ouMatrixDensityDerivDiag N t μ₀ i c =
      (ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        (∏ j ∈ Finset.univ.erase i,
          ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
        (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) := (rfl)

/-- Partial derivative of `ouMatrixDensity N t μ₀` along strict-upper coordinate `p`. -/
def ouMatrixDensityDerivOffDiag (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (p : {ij : Fin N × Fin N // ij.1 < ij.2})
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
    ((ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) *
      (∏ q ∈ Finset.univ.erase p,
        ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q)))

/-- Definitional expansion of `ProbabilityTheory.ouMatrixDensityDerivOffDiag`. -/
theorem ouMatrixDensityDerivOffDiag_def (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (p : {ij : Fin N × Fin N // ij.1 < ij.2})
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ouMatrixDensityDerivOffDiag N t μ₀ p c =
      (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        ((ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) *
          (∏ q ∈ Finset.univ.erase p,
            ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q))) := (rfl)

/-- Exact time derivative `∂_t (ouMatrixDensity N t μ₀ c) = L_mat p_t(c)`. -/
def ouMatrixDensityDerivT (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) : ℝ :=
  (∑ i : Fin N,
      ((1 / (N : ℝ)) *
          ouDensity1DDerivXX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) -
        (c.1 i / 2) *
          ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
      (∏ j ∈ Finset.univ.erase i,
        ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
      (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p))) +
    (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
      (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
      (((1 / (2 * (N : ℝ))) *
          ouDensity1DDerivXX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) -
        (c.2 p / 2) *
          ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) *
      (∏ q ∈ Finset.univ.erase p,
        ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q))))

/-- Definitional expansion of `ProbabilityTheory.ouMatrixDensityDerivT`. -/
theorem ouMatrixDensityDerivT_def (N : ℕ) (t : ℝ)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    ouMatrixDensityDerivT N t μ₀ c =
      (∑ i : Fin N,
          ((1 / (N : ℝ)) *
              ouDensity1DDerivXX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) -
            (c.1 i / 2) *
              ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
          (∏ j ∈ Finset.univ.erase i,
            ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
          (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
            ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p))) +
        (∑ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
          (((1 / (2 * (N : ℝ))) *
              ouDensity1DDerivXX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) -
            (c.2 p / 2) *
              ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) *
          (∏ q ∈ Finset.univ.erase p,
            ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q)))) := (rfl)

/-- `ouMatrixDensity N t μ₀` is `C¹` in spatial coordinates `c`. -/
theorem contDiff_ouMatrixDensity {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N) :
    ContDiff ℝ 1 (ouMatrixDensity N t μ₀) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hv_d : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  have hv_o : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have heq : ouMatrixDensity N t μ₀ = fun c ↦
      (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) :=
    funext fun c ↦ ouMatrixDensity_def N t μ₀ c
  rw [heq]
  refine ContDiff.mul ?_ ?_
  · refine contDiff_prod fun i _ ↦ ?_
    have hproj : ContDiff ℝ 1
        (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦ c.1 i) :=
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ)
          ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))).contDiff
    exact (contDiff_ouDensity1D hv_d ht (hbd _)).comp hproj
  · refine contDiff_prod fun p _ ↦ ?_
    have hproj : ContDiff ℝ 1
        (fun c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) ↦ c.2 p) :=
      ((ContinuousLinearMap.proj (R := ℝ) p).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ)
          ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))).contDiff
    exact (contDiff_ouDensity1D hv_o ht (hbd _)).comp hproj

/-- Exact directional derivative of `ouMatrixDensity` along a diagonal basis vector. -/
theorem fderiv_ouMatrixDensity_diag {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) (i : Fin N) :
    fderiv ℝ (ouMatrixDensity N t μ₀) c (Pi.single i 1, 0) =
      ouMatrixDensityDerivDiag N t μ₀ i c := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hv_d : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  let v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) := (Pi.single i 1, 0)
  let γ : ℝ → (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
    fun s ↦ (Function.update c.1 i (c.1 i + s), c.2)
  have hγ_eq : γ = fun s ↦ c + s • v := by
    funext s; ext j
    · by_cases hj : j = i
      · subst hj; simp [γ, v, Function.update]
      · simp [γ, v, Function.update, hj]
    · simp [γ, v]
  have hγ : HasDerivAt γ v 0 := by
    rw [hγ_eq]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c).congr_deriv (one_smul ℝ v)
  have hγ0 : γ 0 = c := by rw [hγ_eq]; simp
  have hcomp_lhs : HasDerivAt (fun s ↦ ouMatrixDensity N t μ₀ (γ s))
      (fderiv ℝ (ouMatrixDensity N t μ₀) c v) 0 := by
    have hdiff := (contDiff_ouMatrixDensity hN ht μ₀ hbd).differentiable (by norm_num) c
    have hfd : HasFDerivAt (ouMatrixDensity N t μ₀)
        (fderiv ℝ (ouMatrixDensity N t μ₀) (γ 0)) (γ 0) := by
      rw [hγ0]; exact hdiff.hasFDerivAt
    have h := hfd.comp_hasDerivAt 0 hγ
    rw [hγ0] at h
    exact h
  have hfun_eq : (fun s ↦ ouMatrixDensity N t μ₀ (γ s)) =
      fun s ↦ ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i + s) *
        ((∏ j ∈ Finset.univ.erase i,
          ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
        (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p))) := by
    funext s
    rw [ouMatrixDensity_def]
    dsimp only [γ]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩)
          (Function.update c.1 i (c.1 i + s) j)) =
        ∏ j ∈ Finset.univ.erase i,
          ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, mul_assoc]
  have hcomp_rhs : HasDerivAt (fun s ↦ ouMatrixDensity N t μ₀ (γ s))
      (ouMatrixDensityDerivDiag N t μ₀ i c) 0 := by
    rw [hfun_eq]
    have h1 : HasDerivAt
        (fun s ↦ ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i + s))
        (ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ c.1 i + s) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (c.1 i)
      have hdx : HasDerivAt (ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩))
          (ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i))
          (c.1 i + 0) := by
        rw [add_zero]
        exact hasDerivAt_ouDensity1D_x hv_d ht (hbd ⟨(i, i), le_rfl⟩) (c.1 i)
      exact (hdx.comp 0 hlin).congr_deriv (mul_one _)
    have h2 := h1.mul_const ((∏ j ∈ Finset.univ.erase i,
        ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(j, j), le_rfl⟩) (c.1 j)) *
      (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
        ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)))
    refine h2.congr_deriv ?_
    rw [ouMatrixDensityDerivDiag_def, mul_assoc]
  exact hcomp_lhs.unique hcomp_rhs

/-- Exact directional derivative of `ouMatrixDensity` along a strict-upper basis vector. -/
theorem fderiv_ouMatrixDensity_offDiag {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ))
    (p : {ij : Fin N × Fin N // ij.1 < ij.2}) :
    fderiv ℝ (ouMatrixDensity N t μ₀) c (0, Pi.single p 1) =
      ouMatrixDensityDerivOffDiag N t μ₀ p c := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hv_o : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  let v : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) := (0, Pi.single p 1)
  let γ : ℝ → (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ) :=
    fun s ↦ (c.1, Function.update c.2 p (c.2 p + s))
  have hγ_eq : γ = fun s ↦ c + s • v := by
    funext s; ext q
    · simp [γ, v]
    · by_cases hq : q = p
      · subst hq; simp [γ, v, Function.update]
      · simp [γ, v, Function.update, hq]
  have hγ : HasDerivAt γ v 0 := by
    rw [hγ_eq]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c).congr_deriv (one_smul ℝ v)
  have hγ0 : γ 0 = c := by rw [hγ_eq]; simp
  have hcomp_lhs : HasDerivAt (fun s ↦ ouMatrixDensity N t μ₀ (γ s))
      (fderiv ℝ (ouMatrixDensity N t μ₀) c v) 0 := by
    have hdiff := (contDiff_ouMatrixDensity hN ht μ₀ hbd).differentiable (by norm_num) c
    have hfd : HasFDerivAt (ouMatrixDensity N t μ₀)
        (fderiv ℝ (ouMatrixDensity N t μ₀) (γ 0)) (γ 0) := by
      rw [hγ0]; exact hdiff.hasFDerivAt
    have h := hfd.comp_hasDerivAt 0 hγ
    rw [hγ0] at h
    exact h
  have hfun_eq : (fun s ↦ ouMatrixDensity N t μ₀ (γ s)) =
      fun s ↦ ((∏ i : Fin N,
          ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        (∏ q ∈ Finset.univ.erase p,
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q))) *
        ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p + s) := by
    funext s
    rw [ouMatrixDensity_def]
    dsimp only [γ]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    simp only [Function.update_self]
    have hrest : (∏ q ∈ Finset.univ.erase p,
        ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩)
          (Function.update c.2 p (c.2 p + s) q)) =
        ∏ q ∈ Finset.univ.erase p,
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q) :=
      Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [hrest]; ring
  have hcomp_rhs : HasDerivAt (fun s ↦ ouMatrixDensity N t μ₀ (γ s))
      (ouMatrixDensityDerivOffDiag N t μ₀ p c) 0 := by
    rw [hfun_eq]
    have h1 : HasDerivAt
        (fun s ↦ ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p + s))
        (ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ c.2 p + s) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (c.2 p)
      have hdx : HasDerivAt (ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩))
          (ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p))
          (c.2 p + 0) := by
        rw [add_zero]
        exact hasDerivAt_ouDensity1D_x hv_o ht (hbd ⟨p.1, p.2.le⟩) (c.2 p)
      exact (hdx.comp 0 hlin).congr_deriv (mul_one _)
    have h2 := h1.const_mul
      ((∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        (∏ q ∈ Finset.univ.erase p,
          ouDensity1D (1 / (N : ℝ)) t (μ₀ ⟨q.1, q.2.le⟩) (c.2 q)))
    refine h2.congr_deriv ?_
    rw [ouMatrixDensityDerivOffDiag_def]; ring
  exact hcomp_lhs.unique hcomp_rhs

/-- Product rule for `HasDerivAt` of `ouMatrixDensity` in the time variable `t > 0`. -/
theorem hasDerivAt_ouMatrixDensity_t {N : ℕ} (hN : 1 ≤ N) {t B₀ : ℝ} (ht : 0 < t)
    (μ₀ : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
    [∀ p, IsProbabilityMeasure (μ₀ p)]
    (hbd : ∀ p, ∀ᵐ z ∂(μ₀ p), |z| ≤ B₀ / Real.sqrt N)
    (c : (Fin N → ℝ) × ({ij : Fin N × Fin N // ij.1 < ij.2} → ℝ)) :
    HasDerivAt (fun s ↦ ouMatrixDensity N s μ₀ c) (ouMatrixDensityDerivT N t μ₀ c) t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hv_d : (0 : ℝ) < 2 / (N : ℝ) := by positivity
  have hv_o : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have heq : (fun s ↦ ouMatrixDensity N s μ₀ c) = fun s ↦
      (∏ i : Fin N, ouDensity1D (2 / (N : ℝ)) s (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) *
        (∏ p : {ij : Fin N × Fin N // ij.1 < ij.2},
          ouDensity1D (1 / (N : ℝ)) s (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) :=
    funext fun s ↦ ouMatrixDensity_def N s μ₀ c
  rw [heq]
  have hd_i : ∀ i : Fin N, HasDerivAt
      (fun s ↦ ouDensity1D (2 / (N : ℝ)) s (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i))
      ((1 / (N : ℝ)) * ouDensity1DDerivXX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i) -
        (c.1 i / 2) * ouDensity1DDerivX (2 / (N : ℝ)) t (μ₀ ⟨(i, i), le_rfl⟩) (c.1 i)) t :=
    fun i ↦ by
      have h := hasDerivAt_ouDensity1D_t hv_d ht (hbd ⟨(i, i), le_rfl⟩) (c.1 i)
      refine h.congr_deriv ?_
      ring
  have ho_p : ∀ p : {ij : Fin N × Fin N // ij.1 < ij.2}, HasDerivAt
      (fun s ↦ ouDensity1D (1 / (N : ℝ)) s (μ₀ ⟨p.1, p.2.le⟩) (c.2 p))
      ((1 / (2 * (N : ℝ))) *
          ouDensity1DDerivXX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p) -
        (c.2 p / 2) * ouDensity1DDerivX (1 / (N : ℝ)) t (μ₀ ⟨p.1, p.2.le⟩) (c.2 p)) t :=
    fun p ↦ by
      have h := hasDerivAt_ouDensity1D_t hv_o ht (hbd ⟨p.1, p.2.le⟩) (c.2 p)
      refine h.congr_deriv ?_
      ring
  have hprod_d := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin N)))
    (fun i _ ↦ hd_i i)
  have hprod_o := HasDerivAt.fun_finsetProd
    (u := (Finset.univ : Finset {ij : Fin N × Fin N // ij.1 < ij.2}))
    (fun p _ ↦ ho_p p)
  refine (hprod_d.mul hprod_o).congr_deriv ?_
  simp only [smul_eq_mul]
  rw [ouMatrixDensityDerivT_def, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ by ring
  · refine Finset.sum_congr rfl fun p _ ↦ by ring

end ProbabilityTheory
