/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.ClassicalKernels.PoissonHeat

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Euclidean Heat-Kernel Derivatives, Gaussian Moments, and Cancellation

Derivative formulas, pointwise Gaussian decay bounds, weighted `L¹` scaling bounds, and
zero-integral cancellation identities for the Euclidean heat kernel
`FourierKernels.euclidHeatKernel` on `ℝⁿ`, proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.hasFDerivAt_euclidHeatKernel`,
  `fderiv_euclidHeatKernel`, `iteratedFDeriv_two_euclidHeatKernel_apply`,
  `deriv_euclidHeatKernel_time`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.norm_fderiv_euclidHeatKernel_le`,
  `norm_iteratedFDeriv_two_euclidHeatKernel_le`, `abs_deriv_euclidHeatKernel_time_le`,
  `norm_fderiv_iteratedFDeriv_two_euclidHeatKernel_le`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.integral_norm_fderiv_euclidHeatKernel_le`,
  `integral_norm_iteratedFDeriv_two_euclidHeatKernel_le`,
  `integral_rpow_mul_norm_iteratedFDeriv_two_euclidHeatKernel_le`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.integral_fderiv_euclidHeatKernel_eq_zero`,
  `integral_iteratedFDeriv_two_euclidHeatKernel_eq_zero`

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, AMS, 1996.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 1. Euclidean Heat-Kernel Derivatives, Moments, and Cancellation -/

section HeatKernelBounds

variable {n : ℕ}

private def innerCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun x ↦ innerSL ℝ x
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }
  cont := (innerSL ℝ).continuous

private lemma innerCLM_apply (n : ℕ) (x v : EuclideanSpace ℝ (Fin n)) :
    innerCLM n x v = ⟪x, v⟫_ℝ := rfl

private lemma norm_innerCLM_apply_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖innerCLM n x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun v ↦ by
    simpa [innerCLM_apply, Real.norm_eq_abs] using abs_real_inner_le_norm x v

/-- Fréchet derivative of `FourierKernels.euclidHeatKernel n t` at `x` for `t > 0`. -/
theorem hasFDerivAt_euclidHeatKernel (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (FourierKernels.euclidHeatKernel n t)
      ((-(2 * t)⁻¹ * FourierKernels.euclidHeatKernel n t x) • innerSL ℝ x) x := by
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -‖y‖ ^ 2 / (4 * t))
      ((-(2 * t)⁻¹) • innerSL ℝ x) x :=
    ((((hasFDerivAt_id x).norm_sq).const_mul (-(4 * t)⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; ring)).congr_fderiv
      (by ext v; simp; field_simp [ht.ne']; ring)
  have hker := (by simpa [smul_smul] using harg.exp :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖y‖ ^ 2 / (4 * t)))
      ((Real.exp (-‖x‖ ^ 2 / (4 * t)) * -(2 * t)⁻¹) • innerSL ℝ x) x).const_mul
    ((4 * Real.pi * t) ^ (-(n : ℝ) / 2))
  rwa [show (fun y : EuclideanSpace ℝ (Fin n) ↦
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * t))) =
      FourierKernels.euclidHeatKernel n t by ext y; rw [FourierKernels.euclidHeatKernel_def],
    show (4 * Real.pi * t) ^ (-(n : ℝ) / 2) •
      ((Real.exp (-‖x‖ ^ 2 / (4 * t)) * -(2 * t)⁻¹) • innerSL ℝ x) =
      (-(2 * t)⁻¹ * FourierKernels.euclidHeatKernel n t x) • innerSL ℝ x by
      ext v; simp only [smul_apply, smul_eq_mul, FourierKernels.euclidHeatKernel_def]; ring] at hker

/-- Exact formula for `fderiv ℝ (FourierKernels.euclidHeatKernel n t) x` when `t > 0`. -/
theorem fderiv_euclidHeatKernel (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (FourierKernels.euclidHeatKernel n t) x =
      (-(2 * t)⁻¹ * FourierKernels.euclidHeatKernel n t x) • innerSL ℝ x :=
  (hasFDerivAt_euclidHeatKernel n ht x).fderiv

/-- Directional evaluation of `fderiv ℝ (FourierKernels.euclidHeatKernel n t) x` for `t > 0`. -/
theorem fderiv_euclidHeatKernel_apply (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (FourierKernels.euclidHeatKernel n t) x v =
      -(2 * t)⁻¹ * FourierKernels.euclidHeatKernel n t x * ⟪x, v⟫_ℝ := by
  rw [fderiv_euclidHeatKernel n ht x]; simp [innerSL_apply_apply]

/-- Odd symmetry of `fderiv ℝ (FourierKernels.euclidHeatKernel n t)` for `t > 0`. -/
theorem fderiv_euclidHeatKernel_neg (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (FourierKernels.euclidHeatKernel n t) (-x) =
      -fderiv ℝ (FourierKernels.euclidHeatKernel n t) x := by
  ext v; simp [fderiv_euclidHeatKernel_apply n ht, inner_neg_left]

private lemma hasFDerivAt_fderiv_euclidHeatKernel (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fderiv ℝ (FourierKernels.euclidHeatKernel n t))
      ((-(2 * t)⁻¹ * FourierKernels.euclidHeatKernel n t x) • innerCLM n +
        (-(2 * t)⁻¹ • ((-(2 * t)⁻¹ * FourierKernels.euclidHeatKernel n t x) •
          innerSL ℝ x)).smulRight (innerCLM n x)) x := by
  have hfun : fderiv ℝ (FourierKernels.euclidHeatKernel n t) = fun y ↦
      (-(2 * t)⁻¹ * FourierKernels.euclidHeatKernel n t y) • innerCLM n y :=
    funext fun y ↦ fderiv_euclidHeatKernel n ht y
  exact (((hasFDerivAt_euclidHeatKernel n ht x).const_mul (-(2 * t)⁻¹)).smul
    (innerCLM n).hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp; exact congrFun hfun y)

/-- Exact formula for `iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t) x m` when
`t > 0`. -/
theorem iteratedFDeriv_two_euclidHeatKernel_apply (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) (m : Fin 2 → EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t) x m =
      FourierKernels.euclidHeatKernel n t x *
        (⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ / (4 * t ^ 2) - ⟪m 0, m 1⟫_ℝ / (2 * t)) := by
  rw [iteratedFDeriv_two_apply, (hasFDerivAt_fderiv_euclidHeatKernel n ht x).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, innerSL_apply_apply, innerCLM_apply]
  ring

/-- Explicit time derivative formula for `FourierKernels.euclidHeatKernel n · x` when `t > 0`. -/
theorem deriv_euclidHeatKernel_time (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ FourierKernels.euclidHeatKernel n s x) t =
      (‖x‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) *
        FourierKernels.euclidHeatKernel n t x := by
  rw [(FourierKernels.hasDerivAt_euclidHeatKernel ht x).deriv,
    FourierKernels.laplacian_euclidHeatKernel]

private lemma heatKernel_split_decay (n : ℕ) {t k C : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) {A B : ℝ}
    (hA : A ≤ FourierKernels.euclidHeatKernel n t x * B)
    (hB : B * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ C * t ^ (-k / 2)) :
    A ≤ C * (4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-((n : ℝ) + k) / 2) *
      Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
  have hexp_split : Real.exp (-‖x‖ ^ 2 / (4 * t)) =
      Real.exp (-‖x‖ ^ 2 / (8 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
    rw [← Real.exp_add]; congr 1; ring_nf
  have hpow : (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * (C * t ^ (-k / 2)) =
      C * (4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-((n : ℝ) + k) / 2) := by
    rw [Real.mul_rpow (by positivity) ht.le]
    calc (4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) * (C * t ^ (-k / 2))
        = C * (4 * Real.pi) ^ (-(n : ℝ) / 2) * (t ^ (-(n : ℝ) / 2) * t ^ (-k / 2)) := by ring
      _ = _ := by rw [← Real.rpow_add ht]; congr 2; ring
  calc A ≤ FourierKernels.euclidHeatKernel n t x * B := hA
    _ = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * (B * Real.exp (-‖x‖ ^ 2 / (8 * t))) *
          Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
        rw [FourierKernels.euclidHeatKernel_def, hexp_split]; ring
    _ ≤ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * (C * t ^ (-k / 2)) *
          Real.exp (-‖x‖ ^ 2 / (8 * t)) := by gcongr
    _ = _ := by rw [hpow]

/-- Pointwise Gaussian-damped bound for the first spatial derivative of `euclidHeatKernel`. -/
theorem norm_fderiv_euclidHeatKernel_le (n : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (FourierKernels.euclidHeatKernel n t) x‖ ≤
        C * t ^ (-((n : ℝ) + 1) / 2) * Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
  refine ⟨(4 * Real.pi) ^ (-(n : ℝ) / 2), by positivity, fun {t} ht x ↦ ?_⟩
  have hker_nn := (FourierKernels.euclidHeatKernel_pos ht x).le
  have h1 : ‖fderiv ℝ (FourierKernels.euclidHeatKernel n t) x‖ ≤
      FourierKernels.euclidHeatKernel n t x * ((2 * t)⁻¹ * ‖x‖) := by
    rw [fderiv_euclidHeatKernel n ht x, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_inv,
      abs_of_pos (by positivity : 0 < 2 * t), abs_of_nonneg hker_nn]
    exact (mul_le_mul_of_nonneg_left (norm_innerCLM_apply_le n x)
      (mul_nonneg (by positivity) hker_nn)).trans_eq (by ring)
  have hdecay : ((2 * t)⁻¹ * ‖x‖) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ 1 * t ^ (-(1 : ℝ) / 2) := by
    have hsqrt_pos := Real.sqrt_pos.mpr ht
    have hu : ‖x‖ / (2 * Real.sqrt t) ≤ Real.exp (‖x‖ ^ 2 / (8 * t)) := by
      have hnonneg : 0 ≤ (‖x‖ / Real.sqrt t - 2) ^ 2 := sq_nonneg _
      have hident : (‖x‖ / Real.sqrt t) ^ 2 / 8 = ‖x‖ ^ 2 / (8 * t) := by
        rw [div_pow, Real.sq_sqrt ht.le]; ring
      have hhalf : ‖x‖ / (2 * Real.sqrt t) = (‖x‖ / Real.sqrt t) / 2 := by ring
      linarith [Real.add_one_le_exp (‖x‖ ^ 2 / (8 * t))]
    have heq1 : (2 * t)⁻¹ * ‖x‖ = (Real.sqrt t)⁻¹ * (‖x‖ / (2 * Real.sqrt t)) := by
      conv_lhs => rw [← Real.mul_self_sqrt ht.le]
      field_simp [hsqrt_pos.ne']
    rw [heq1, mul_assoc, one_mul]
    calc (Real.sqrt t)⁻¹ * (‖x‖ / (2 * Real.sqrt t) * Real.exp (-‖x‖ ^ 2 / (8 * t)))
        ≤ (Real.sqrt t)⁻¹ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [show -‖x‖ ^ 2 / (8 * t) =
            -(‖x‖ ^ 2 / (8 * t)) by ring, Real.exp_neg, ← div_eq_mul_inv]
          exact div_le_one_of_le₀ hu (Real.exp_pos _).le
      _ = t ^ (-(1 : ℝ) / 2) := by
          rw [mul_one, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le,
            show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by norm_num]
  simpa only [one_mul] using heatKernel_split_decay n ht x h1 hdecay

/-- Pointwise Gaussian-damped bound for the second Fréchet derivative of `euclidHeatKernel`. -/
theorem norm_iteratedFDeriv_two_euclidHeatKernel_le (n : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t) x‖ ≤
        C * t ^ (-((n : ℝ) + 2) / 2) * Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
  refine ⟨2 * (4 * Real.pi) ^ (-(n : ℝ) / 2), by positivity, fun {t} ht x ↦ ?_⟩
  have hker_nn := (FourierKernels.euclidHeatKernel_pos ht x).le
  have hnorm_le : ‖iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t) x‖ ≤
      FourierKernels.euclidHeatKernel n t x * (‖x‖ ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    rw [iteratedFDeriv_two_euclidHeatKernel_apply n ht x m, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hker_nn, Fin.prod_univ_two]
    have ht1 : |⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ / (4 * t ^ 2)| ≤
        ‖x‖ ^ 2 / (4 * t ^ 2) * (‖m 0‖ * ‖m 1‖) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * t ^ 2), abs_mul]
      exact (div_le_div_of_nonneg_right (mul_le_mul (abs_real_inner_le_norm x (m 0))
        (abs_real_inner_le_norm x (m 1)) (abs_nonneg _) (by positivity))
        (by positivity)).trans_eq (by ring)
    have ht2 : |⟪m 0, m 1⟫_ℝ / (2 * t)| ≤ 1 / (2 * t) * (‖m 0‖ * ‖m 1‖) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * t)]
      exact (div_le_div_of_nonneg_right (abs_real_inner_le_norm (m 0) (m 1))
        (by positivity)).trans_eq (by ring)
    have hs := (abs_sub (⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ / (4 * t ^ 2))
      (⟪m 0, m 1⟫_ℝ / (2 * t))).trans (add_le_add ht1 ht2)
    have habs : |⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ / (4 * t ^ 2) - ⟪m 0, m 1⟫_ℝ / (2 * t)| ≤
        (‖x‖ ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * (‖m 0‖ * ‖m 1‖) := by linarith
    exact (mul_le_mul_of_nonneg_left habs hker_nn).trans_eq (by ring)
  have hdecay : (‖x‖ ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤
      2 * t ^ (-(2 : ℝ) / 2) := by
    have hz := Real.add_one_le_exp (‖x‖ ^ 2 / (8 * t))
    have h1 : ‖x‖ ^ 2 / (4 * t ^ 2) + 1 / (2 * t) =
        t⁻¹ * (2 * (‖x‖ ^ 2 / (8 * t)) + 1 / 2) := by field_simp [ht.ne']; ring
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
      show -‖x‖ ^ 2 / (8 * t) = -(‖x‖ ^ 2 / (8 * t)) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), h1]
    have h2 : 2 * (‖x‖ ^ 2 / (8 * t)) + 1 / 2 ≤ 2 * Real.exp (‖x‖ ^ 2 / (8 * t)) := by linarith
    exact (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht.le)).trans_eq (by ring)
  exact heatKernel_split_decay n ht x hnorm_le hdecay

/-- Pointwise Gaussian-damped bound for the time derivative of `euclidHeatKernel`. -/
theorem abs_deriv_euclidHeatKernel_time_le (n : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
      |deriv (fun s ↦ FourierKernels.euclidHeatKernel n s x) t| ≤
        C * t ^ (-((n : ℝ) + 2) / 2) * Real.exp (-‖x‖ ^ 2 / (8 * t)) := by
  refine ⟨((n : ℝ) + 2) * (4 * Real.pi) ^ (-(n : ℝ) / 2), by positivity, fun {t} ht x ↦ ?_⟩
  have h1 : |deriv (fun s ↦ FourierKernels.euclidHeatKernel n s x) t| ≤
      FourierKernels.euclidHeatKernel n t x * (‖x‖ ^ 2 / (4 * t ^ 2) + (n : ℝ) / (2 * t)) := by
    rw [deriv_euclidHeatKernel_time n ht x, abs_mul,
      abs_of_pos (FourierKernels.euclidHeatKernel_pos ht x), mul_comm]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq ?_)
      (FourierKernels.euclidHeatKernel_pos ht x).le
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hdecay : (‖x‖ ^ 2 / (4 * t ^ 2) + (n : ℝ) / (2 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤
      ((n : ℝ) + 2) * t ^ (-(2 : ℝ) / 2) := by
    have hz := Real.add_one_le_exp (‖x‖ ^ 2 / (8 * t))
    have hquad_nn : 0 ≤ ‖x‖ ^ 2 / (8 * t) := by positivity
    have heq : ‖x‖ ^ 2 / (4 * t ^ 2) + (n : ℝ) / (2 * t) =
        t⁻¹ * (2 * (‖x‖ ^ 2 / (8 * t)) + (n : ℝ) / 2) := by field_simp [ht.ne']; ring
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
      show -‖x‖ ^ 2 / (8 * t) = -(‖x‖ ^ 2 / (8 * t)) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), heq]
    have h2 : 2 * (‖x‖ ^ 2 / (8 * t)) + (n : ℝ) / 2 ≤
        ((n : ℝ) + 2) * Real.exp (‖x‖ ^ 2 / (8 * t)) := by nlinarith
    exact (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht.le)).trans_eq (by ring)
  exact heatKernel_split_decay n ht x h1 hdecay

private lemma norm_poly_cube_decay {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    (r ^ 3 / (8 * t ^ 3) + 3 * r / (4 * t ^ 2)) * Real.exp (-r ^ 2 / (8 * t)) ≤
      16 * t ^ (-(3 : ℝ) / 2) := by
  have hsqrt_pos := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  let u : ℝ := r / Real.sqrt t
  have hu_nn : 0 ≤ u := div_nonneg hr hsqrt_pos.le
  have h1 : r ^ 3 / (8 * t ^ 3) + 3 * r / (4 * t ^ 2) =
      t ^ (-(3 : ℝ) / 2) * (u ^ 3 / 8 + 3 * u / 4) := by
    have hts : t ^ (-(3 : ℝ) / 2) = (Real.sqrt t)⁻¹ ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1; norm_num
    have ht2 : (Real.sqrt t) ^ 3 * Real.sqrt t = t ^ 2 := by
      calc (Real.sqrt t) ^ 3 * Real.sqrt t = ((Real.sqrt t) ^ 2) ^ 2 := by ring
        _ = t ^ 2 := by rw [hsq]
    have hs1 : (Real.sqrt t)⁻¹ ^ 3 * (u ^ 3 / 8) = r ^ 3 / (8 * t ^ 3) := by
      dsimp only [u]; calc (Real.sqrt t)⁻¹ ^ 3 * ((r / Real.sqrt t) ^ 3 / 8)
          = r ^ 3 / (8 * (Real.sqrt t ^ 2) ^ 3) := by ring
        _ = r ^ 3 / (8 * t ^ 3) := by rw [hsq]
    have hs2 : (Real.sqrt t)⁻¹ ^ 3 * (3 * u / 4) = 3 * r / (4 * t ^ 2) := by
      dsimp only [u]; calc (Real.sqrt t)⁻¹ ^ 3 * (3 * (r / Real.sqrt t) / 4)
          = 3 * r / (4 * (Real.sqrt t ^ 3 * Real.sqrt t)) := by ring
        _ = 3 * r / (4 * t ^ 2) := by rw [ht2]
    rw [hts, mul_add, hs1, hs2]
  have h2 : (u ^ 3 / 8 + 3 * u / 4) * Real.exp (-r ^ 2 / (8 * t)) ≤ 16 := by
    have hu_sq : u ^ 2 / 8 = r ^ 2 / (8 * t) := by dsimp only [u]; rw [div_pow, hsq]; ring
    rw [show -r ^ 2 / (8 * t) = -(r ^ 2 / (8 * t)) by ring, ← hu_sq, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h_u3 : u ^ 3 ≤ u ^ 4 / 2 + u ^ 2 / 2 := by
      linarith [show 0 ≤ u ^ 2 * (u - 1) ^ 2 by positivity]
    have h_u1 : 3 * u / 4 ≤ u ^ 2 + 1 := by linarith [sq_nonneg (u - 3 / 8)]
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u ^ 2 / 8 by positivity) 3
    have hsum_eq : ∑ i ∈ Finset.range 3, (u ^ 2 / 8) ^ i / (Nat.factorial i : ℝ) =
        1 + u ^ 2 / 8 + (u ^ 2 / 8) ^ 2 / 2 := by simp [Finset.sum_range_succ, Nat.factorial]
    have h4 : 0 ≤ u ^ 4 := pow_nonneg hu_nn 4
    have h2' : 0 ≤ u ^ 2 := sq_nonneg u
    linarith
  rw [h1, mul_assoc]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (mul_comm _ _)

private lemma norm_fderiv_iteratedFDeriv_two_euclidHeatKernel_aux (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t)) x‖ ≤
      FourierKernels.euclidHeatKernel n t x *
        (‖x‖ ^ 3 / (8 * t ^ 3) + 3 * ‖x‖ / (4 * t ^ 2)) := by
  have hker_nn := (FourierKernels.euclidHeatKernel_pos ht x).le
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t)) x :=
    (FourierKernels.contDiff_euclidHeatKernel n t (k := 3)).differentiable_iteratedFDeriv
      (by norm_num) x
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦
    ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  let eval_m := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ m
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, m 0⟫_ℝ) (innerSL ℝ (m 0)) x :=
    (innerSL ℝ (m 0)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ real_inner_comm (m 0) y)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, m 1⟫_ℝ) (innerSL ℝ (m 1)) x :=
    (innerSL ℝ (m 1)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ real_inner_comm (m 1) y)
  have hq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      ⟪y, m 0⟫_ℝ * ⟪y, m 1⟫_ℝ / (4 * t ^ 2) - ⟪m 0, m 1⟫_ℝ / (2 * t))
      ((4 * t ^ 2)⁻¹ • (⟪x, m 0⟫_ℝ • innerSL ℝ (m 1) + ⟪x, m 1⟫_ℝ • innerSL ℝ (m 0))) x :=
    (((((h0.mul h1).const_mul (4 * t ^ 2)⁻¹).sub_const
      (⟪m 0, m 1⟫_ℝ / (2 * t))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [div_eq_mul_inv]; ring)).congr_fderiv
      (by ext v; simp [smul_eq_mul, innerSL_apply_apply]))
  have hprod : HasFDerivAt (eval_m ∘ iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t))
      (FourierKernels.euclidHeatKernel n t x •
        ((4 * t ^ 2)⁻¹ • (⟪x, m 0⟫_ℝ • innerSL ℝ (m 1) + ⟪x, m 1⟫_ℝ • innerSL ℝ (m 0))) +
        (⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ / (4 * t ^ 2) - ⟪m 0, m 1⟫_ℝ / (2 * t)) •
          ((-(2 * t)⁻¹ * FourierKernels.euclidHeatKernel n t x) • innerSL ℝ x)) x :=
    ((hasFDerivAt_euclidHeatKernel n ht x).mul hq).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        dsimp [eval_m]; exact iteratedFDeriv_two_euclidHeatKernel_apply n ht y m)
  have hderiv_val : (fderiv ℝ (iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t)) x h) m =
      FourierKernels.euclidHeatKernel n t x *
        ((-(2 * t)⁻¹ * ⟪x, h⟫_ℝ) *
            (⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ / (4 * t ^ 2) - ⟪m 0, m 1⟫_ℝ / (2 * t)) +
          (⟪x, m 0⟫_ℝ * ⟪m 1, h⟫_ℝ + ⟪x, m 1⟫_ℝ * ⟪m 0, h⟫_ℝ) / (4 * t ^ 2)) := by
    have hv := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L h)
      ((eval_m.hasFDerivAt.comp x hdiff.hasFDerivAt).unique hprod)
    dsimp only [eval_m, ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.apply_apply] at hv
    rw [hv]; simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
  rw [Fin.prod_univ_two, Real.norm_eq_abs, hderiv_val, abs_mul, abs_of_nonneg hker_nn]
  have hx0 := abs_real_inner_le_norm x (m 0); have hx1 := abs_real_inner_le_norm x (m 1)
  have hxh := abs_real_inner_le_norm x h; have h01 := abs_real_inner_le_norm (m 0) (m 1)
  have h1h := abs_real_inner_le_norm (m 1) h; have h0h := abs_real_inner_le_norm (m 0) h
  have ht1 : |(-(2 * t)⁻¹ * ⟪x, h⟫_ℝ) *
      (⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ / (4 * t ^ 2) - ⟪m 0, m 1⟫_ℝ / (2 * t))| ≤
      (‖x‖ ^ 3 / (8 * t ^ 3) + ‖x‖ / (4 * t ^ 2)) * ‖h‖ * (‖m 0‖ * ‖m 1‖) := by
    rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity : 0 < 2 * t)]
    have hp1 : |⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ / (4 * t ^ 2)| ≤
        ‖x‖ ^ 2 / (4 * t ^ 2) * (‖m 0‖ * ‖m 1‖) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * t ^ 2), abs_mul]
      exact (div_le_div_of_nonneg_right (mul_le_mul hx0 hx1 (abs_nonneg _) (by positivity))
        (by positivity)).trans_eq (by ring)
    have hp2 : |⟪m 0, m 1⟫_ℝ / (2 * t)| ≤ 1 / (2 * t) * (‖m 0‖ * ‖m 1‖) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * t)]
      exact (div_le_div_of_nonneg_right h01 (by positivity)).trans_eq (by ring)
    have hs := (abs_sub (⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ / (4 * t ^ 2))
      (⟪m 0, m 1⟫_ℝ / (2 * t))).trans (add_le_add hp1 hp2)
    have ha : |⟪x, m 0⟫_ℝ * ⟪x, m 1⟫_ℝ / (4 * t ^ 2) - ⟪m 0, m 1⟫_ℝ / (2 * t)| ≤
        (‖x‖ ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) * (‖m 0‖ * ‖m 1‖) := by linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hxh (by positivity)) ha (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have ht2 : |(⟪x, m 0⟫_ℝ * ⟪m 1, h⟫_ℝ + ⟪x, m 1⟫_ℝ * ⟪m 0, h⟫_ℝ) / (4 * t ^ 2)| ≤
      (2 * ‖x‖ / (4 * t ^ 2)) * ‖h‖ * (‖m 0‖ * ‖m 1‖) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * t ^ 2)]
    have p1 : |⟪x, m 0⟫_ℝ * ⟪m 1, h⟫_ℝ| ≤ (‖x‖ * ‖m 0‖) * (‖m 1‖ * ‖h‖) := by
      rw [abs_mul]; exact mul_le_mul hx0 h1h (abs_nonneg _) (by positivity)
    have p2 : |⟪x, m 1⟫_ℝ * ⟪m 0, h⟫_ℝ| ≤ (‖x‖ * ‖m 1‖) * (‖m 0‖ * ‖h‖) := by
      rw [abs_mul]; exact mul_le_mul hx1 h0h (abs_nonneg _) (by positivity)
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add p1 p2))
      (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ht1 ht2))
    hker_nn).trans_eq (by ring)

/-- Third-derivative Gaussian-damped bound for `iteratedFDeriv ℝ 2 (euclidHeatKernel n t)` when
`t > 0`. -/
theorem norm_fderiv_iteratedFDeriv_two_euclidHeatKernel_le (n : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t)) x‖ ≤
        C * t ^ (-((n : ℝ) + 3) / 2) * Real.exp (-‖x‖ ^ 2 / (8 * t)) :=
  ⟨16 * (4 * Real.pi) ^ (-(n : ℝ) / 2), by positivity, fun {t} ht x ↦
    heatKernel_split_decay n ht x
      (norm_fderiv_iteratedFDeriv_two_euclidHeatKernel_aux n ht x)
      (norm_poly_cube_decay (norm_nonneg x) ht)⟩

/-- Integrability of the weighted Gaussian `x ↦ ‖x‖ ^ α * exp(-‖x‖ ^ 2 / (8 * t))` for `α ≥ 0`
and `t > 0`. -/
theorem integrable_rpow_norm_mul_exp_neg_div (n : ℕ) {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ α * Real.exp (-‖x‖ ^ 2 / (8 * t))) volume := by
  let k : ℕ := Nat.ceil (α / 2)
  have hk_ge : α ≤ 2 * (k : ℝ) := by linarith [Nat.le_ceil (α / 2)]
  let C : ℝ := 1 + (16 * t) ^ k * (Nat.factorial k : ℝ)
  have hint4 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (C * (4 * Real.pi * (4 * t)) ^ ((n : ℝ) / 2)) *
        FourierKernels.euclidHeatKernel n (4 * t) x) volume :=
    (FourierKernels.integrable_euclidHeatKernel (d := n) (by positivity : 0 < 4 * t)).const_mul _
  refine hint4.mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr hα).mul
    (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const _))).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have hnorm_le : ‖x‖ ^ α ≤ 1 + (‖x‖ ^ 2) ^ k := by
    by_cases hx1 : ‖x‖ ≤ 1
    · linarith [Real.rpow_le_one (norm_nonneg x) hx1 hα, show (0 : ℝ) ≤ (‖x‖ ^ 2) ^ k by positivity]
    · have h1 := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hk_ge
      rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul] at h1
      linarith
  have hexp_k : (‖x‖ ^ 2) ^ k ≤
      ((16 * t) ^ k * (Nat.factorial k : ℝ)) * Real.exp (‖x‖ ^ 2 / (16 * t)) := by
    have hfac := Real.pow_div_factorial_le_exp (‖x‖ ^ 2 / (16 * t)) (by positivity) k
    have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h16_pos : (0 : ℝ) < (16 * t) ^ k := by positivity
    rw [div_pow, div_le_iff₀ hfact_pos] at hfac
    calc (‖x‖ ^ 2) ^ k = (16 * t) ^ k * ((‖x‖ ^ 2) ^ k / (16 * t) ^ k) := by
            field_simp [h16_pos.ne']
      _ ≤ (16 * t) ^ k * (Real.exp (‖x‖ ^ 2 / (16 * t)) * (Nat.factorial k : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac h16_pos.le
      _ = _ := by ring
  have hexp_comb : Real.exp (‖x‖ ^ 2 / (16 * t)) * Real.exp (-‖x‖ ^ 2 / (8 * t)) =
      Real.exp (-‖x‖ ^ 2 / (4 * (4 * t))) := by rw [← Real.exp_add]; congr 1; ring_nf
  have hexp_le : Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤ Real.exp (-‖x‖ ^ 2 / (4 * (4 * t))) := by
    apply Real.exp_le_exp.mpr
    have h1 : ‖x‖ ^ 2 / (16 * t) ≤ ‖x‖ ^ 2 / (8 * t) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith [show -‖x‖ ^ 2 / (8 * t) = -(‖x‖ ^ 2 / (8 * t)) by ring,
      show -‖x‖ ^ 2 / (4 * (4 * t)) = -(‖x‖ ^ 2 / (16 * t)) by ring]
  have hker_eq : (4 * Real.pi * (4 * t)) ^ ((n : ℝ) / 2) *
      FourierKernels.euclidHeatKernel n (4 * t) x = Real.exp (-‖x‖ ^ 2 / (4 * (4 * t))) := by
    rw [FourierKernels.euclidHeatKernel_def, ← mul_assoc, ← Real.rpow_add (by positivity),
      show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖x‖ ^ α * Real.exp (-‖x‖ ^ 2 / (8 * t))
      ≤ (1 + (‖x‖ ^ 2) ^ k) * Real.exp (-‖x‖ ^ 2 / (8 * t)) :=
        mul_le_mul_of_nonneg_right hnorm_le (Real.exp_pos _).le
    _ ≤ 1 * Real.exp (-‖x‖ ^ 2 / (4 * (4 * t))) +
          ((16 * t) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (4 * t))) := by
        rw [add_mul]
        refine add_le_add (mul_le_mul_of_nonneg_left hexp_le zero_le_one) ?_
        calc (‖x‖ ^ 2) ^ k * Real.exp (-‖x‖ ^ 2 / (8 * t))
            ≤ (((16 * t) ^ k * (Nat.factorial k : ℝ)) * Real.exp (‖x‖ ^ 2 / (16 * t))) *
                Real.exp (-‖x‖ ^ 2 / (8 * t)) :=
                  mul_le_mul_of_nonneg_right hexp_k (Real.exp_pos _).le
          _ = ((16 * t) ^ k * (Nat.factorial k : ℝ)) * Real.exp (-‖x‖ ^ 2 / (4 * (4 * t))) := by
              rw [← hexp_comb]; ring
    _ = (C * (4 * Real.pi * (4 * t)) ^ ((n : ℝ) / 2)) *
          FourierKernels.euclidHeatKernel n (4 * t) x := by rw [← hker_eq]; dsimp only [C]; ring

/-- Parabolic scaling identity for weighted Gaussian `L¹`-moments via `x = √t • y`. -/
theorem integral_rpow_norm_mul_exp_neg_div_eq (n : ℕ) {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ α * Real.exp (-‖x‖ ^ 2 / (8 * t)) =
      t ^ (((n : ℝ) + α) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ α * Real.exp (-‖y‖ ^ 2 / 8) := by
  let r : ℝ := Real.sqrt t
  have hr := Real.sqrt_pos.mpr ht
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ r • y, invFun := fun x ↦ r⁻¹ • x
      left_inv := fun y ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      right_inv := fun x ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      measurable_toFun := (continuous_const_smul r).measurable
      measurable_invFun := (continuous_const_smul r⁻¹).measurable }
  have hmap : Measure.map e (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal ((r ^ n)⁻¹) • volume := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, smul_apply, smul_eq_mul,
      show e ⁻¹' s = (fun y ↦ r • y) ⁻¹' s from rfl,
      Measure.addHaar_preimage_smul volume hr.ne' s, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity : 0 < (r ^ n)⁻¹)]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ α * Real.exp (-‖x‖ ^ 2 / (8 * t))
  have hgx : ∫ x : EuclideanSpace ℝ (Fin n), g x = r ^ n * ∫ y, g (r • y) := by
    have hint_map : ∫ x : EuclideanSpace ℝ (Fin n), g x ∂(Measure.map e volume) =
        (r ^ n)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin n), g x := by
      rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hmeas_g : AEStronglyMeasurable g (Measure.map e volume) := by
      rw [hmap]
      exact (integrable_rpow_norm_mul_exp_neg_div n hα ht).aestronglyMeasurable.smul_measure _
    rw [integral_map e.measurable.aemeasurable hmeas_g] at hint_map
    have h1 := congrArg (fun z ↦ r ^ n * z) hint_map
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h1
    exact h1.symm
  have hrpow_r : r ^ α = t ^ (α / 2) := by
    rw [show r = Real.sqrt t from rfl, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; congr 1; ring_nf
  have hgy : ∀ y : EuclideanSpace ℝ (Fin n),
      g (r • y) = t ^ (α / 2) * (‖y‖ ^ α * Real.exp (-‖y‖ ^ 2 / 8)) := fun y ↦ by
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg y), mul_pow,
      Real.sq_sqrt ht.le, show -(t * ‖y‖ ^ 2) / (8 * t) = -‖y‖ ^ 2 / 8 by field_simp [ht.ne'],
      hrpow_r]
    ring
  have hrn : r ^ n = t ^ ((n : ℝ) / 2) := by
    rw [show r = Real.sqrt t from rfl, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul ht.le]; congr 1; ring_nf
  change ∫ x : EuclideanSpace ℝ (Fin n), g x = _
  rw [hgx]; simp_rw [hgy, integral_const_mul, ← mul_assoc, hrn, ← Real.rpow_add ht]; congr 2; ring

/-- Parabolic `L¹`-scaling bound for weighted Gaussian moments (`α ≥ 0`, `t > 0`). -/
theorem integral_rpow_norm_mul_exp_neg_div_le (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ α * Real.exp (-‖x‖ ^ 2 / (8 * t)) ≤
        C * t ^ (((n : ℝ) + α) / 2) := by
  let I₀ : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ α * Real.exp (-‖y‖ ^ 2 / 8)
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun y ↦ by positivity
  refine ⟨I₀ + 1, by linarith, fun {t} ht ↦ ?_⟩
  rw [integral_rpow_norm_mul_exp_neg_div_eq n hα ht, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma integral_rpow_mul_of_le_rpow_exp (n : ℕ) {F : Type*} [NormedAddCommGroup F]
    (G : ℝ → EuclideanSpace ℝ (Fin n) → F) {C p α : ℝ} (hC : 0 < C) (hα : 0 ≤ α)
    (hm : ∀ {t : ℝ}, 0 < t → AEStronglyMeasurable (G t) volume)
    (hbd : ∀ {t : ℝ}, 0 < t → ∀ x, ‖G t x‖ ≤ C * t ^ p * Real.exp (-‖x‖ ^ 2 / (8 * t))) :
    ∃ C' > 0, ∀ {t : ℝ}, 0 < t →
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ α * ‖G t x‖ ≤ C' * t ^ (p + ((n : ℝ) + α) / 2) := by
  obtain ⟨Cα, hCα, hint⟩ := integral_rpow_norm_mul_exp_neg_div_le n hα
  refine ⟨C * Cα, mul_pos hC hCα, fun {t} ht ↦ ?_⟩
  have hint_g : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (C * t ^ p) * (‖x‖ ^ α * Real.exp (-‖x‖ ^ 2 / (8 * t)))) volume :=
    (integrable_rpow_norm_mul_exp_neg_div n hα ht).const_mul _
  have hint_f : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α * ‖G t x‖) volume := by
    refine hint_g.mono' ((continuous_norm.rpow_const fun _ ↦ Or.inr hα).aestronglyMeasurable.mul
      (hm ht).norm) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hbd ht x) (by positivity)).trans_eq (by ring)
  have hle := integral_mono hint_f hint_g fun x ↦
    (mul_le_mul_of_nonneg_left (hbd ht x) (by positivity)).trans_eq (by ring)
  rw [integral_const_mul] at hle
  calc ∫ x, ‖x‖ ^ α * ‖G t x‖
      ≤ (C * t ^ p) * ∫ x, ‖x‖ ^ α * Real.exp (-‖x‖ ^ 2 / (8 * t)) := hle
    _ ≤ (C * t ^ p) * (Cα * t ^ (((n : ℝ) + α) / 2)) :=
        mul_le_mul_of_nonneg_left (hint ht) (by positivity)
    _ = C * Cα * (t ^ p * t ^ (((n : ℝ) + α) / 2)) := by ring
    _ = C * Cα * t ^ (p + ((n : ℝ) + α) / 2) := by rw [← Real.rpow_add ht]

/-- Integrability of `fderiv ℝ (FourierKernels.euclidHeatKernel n t)` for `t > 0`. -/
theorem integrable_fderiv_euclidHeatKernel (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fderiv ℝ (FourierKernels.euclidHeatKernel n t)) volume := by
  obtain ⟨C, _, hC⟩ := norm_fderiv_euclidHeatKernel_le n
  refine ((integrable_rpow_norm_mul_exp_neg_div n le_rfl ht).const_mul
    (C * t ^ (-((n : ℝ) + 1) / 2))).mono'
    ((FourierKernels.contDiff_euclidHeatKernel n t).continuous_fderiv
      one_ne_zero).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [mul_assoc] using hC ht x)

/-- Integrability of `iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t)` for `t > 0`. -/
theorem integrable_iteratedFDeriv_two_euclidHeatKernel (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t)) volume := by
  obtain ⟨C, _, hC⟩ := norm_iteratedFDeriv_two_euclidHeatKernel_le n
  refine ((integrable_rpow_norm_mul_exp_neg_div n le_rfl ht).const_mul
    (C * t ^ (-((n : ℝ) + 2) / 2))).mono'
    ((FourierKernels.contDiff_euclidHeatKernel n t).continuous_iteratedFDeriv
      le_rfl).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [mul_assoc] using hC ht x)

/-- `L¹` scaling bound `∫ ‖∇ G_t(x)‖ dx ≤ C₁ t^{-1/2}` for `t > 0`. -/
theorem integral_norm_fderiv_euclidHeatKernel_le (n : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (FourierKernels.euclidHeatKernel n t) x‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd⟩ := norm_fderiv_euclidHeatKernel_le n
  obtain ⟨C', hC', hres⟩ := integral_rpow_mul_of_le_rpow_exp n
    (fun t ↦ fderiv ℝ (FourierKernels.euclidHeatKernel n t)) hC₁ le_rfl
    (fun _ht ↦ ((FourierKernels.contDiff_euclidHeatKernel n _).continuous_fderiv
      one_ne_zero).aestronglyMeasurable) hbd
  exact ⟨C', hC', fun {t} ht ↦ by convert hres ht using 2 <;> [simp; ring_nf]⟩

/-- `L¹` scaling bound `∫ ‖D² G_t(x)‖ dx ≤ C₂ t^{-1}` for `t > 0`. -/
theorem integral_norm_iteratedFDeriv_two_euclidHeatKernel_le (n : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      ∫ x : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t) x‖ ≤
        C * t ^ (-1 : ℝ) := by
  obtain ⟨C₂, hC₂, hbd⟩ := norm_iteratedFDeriv_two_euclidHeatKernel_le n
  obtain ⟨C', hC', hres⟩ := integral_rpow_mul_of_le_rpow_exp n
    (fun t ↦ iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t)) hC₂ le_rfl
    (fun _ht ↦ ((FourierKernels.contDiff_euclidHeatKernel n _).continuous_iteratedFDeriv
      le_rfl).aestronglyMeasurable) hbd
  exact ⟨C', hC', fun {t} ht ↦ by convert hres ht using 2 <;> [simp; ring_nf]⟩

/-- Weighted `L¹` scaling bound `∫ ‖x‖^α ‖D² G_t(x)‖ dx ≤ C₃ t^{α/2 - 1}` for `α ≥ 0` and
`t > 0`. -/
theorem integral_rpow_mul_norm_iteratedFDeriv_two_euclidHeatKernel_le (n : ℕ) {α : ℝ}
    (hα : 0 ≤ α) :
    ∃ C > 0, ∀ {t : ℝ}, 0 < t →
      ∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ α * ‖iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t) x‖ ≤
        C * t ^ (α / 2 - 1) := by
  obtain ⟨C₂, hC₂, hbd⟩ := norm_iteratedFDeriv_two_euclidHeatKernel_le n
  obtain ⟨C', hC', hres⟩ := integral_rpow_mul_of_le_rpow_exp n
    (fun t ↦ iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t)) hC₂ hα
    (fun _ht ↦ ((FourierKernels.contDiff_euclidHeatKernel n _).continuous_iteratedFDeriv
      le_rfl).aestronglyMeasurable) hbd
  exact ⟨C', hC', fun {t} ht ↦ by convert hres ht using 2; ring_nf⟩

/-- Zero-integral cancellation for the spatial gradient of `euclidHeatKernel` (`t > 0`). -/
theorem integral_fderiv_euclidHeatKernel_eq_zero (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), fderiv ℝ (FourierKernels.euclidHeatKernel n t) x = 0 := by
  have hneg : ∫ x : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (FourierKernels.euclidHeatKernel n t) (-x) =
      ∫ x : EuclideanSpace ℝ (Fin n), fderiv ℝ (FourierKernels.euclidHeatKernel n t) x :=
    MeasureTheory.integral_neg_eq_self _ volume
  rw [show (fun x ↦ fderiv ℝ (FourierKernels.euclidHeatKernel n t) (-x)) =
      fun x ↦ -fderiv ℝ (FourierKernels.euclidHeatKernel n t) x from
      funext (fderiv_euclidHeatKernel_neg n ht), integral_neg] at hneg
  ext v
  have hv := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ T v) hneg
  simp only [neg_apply] at hv; rw [zero_apply]; linarith

private lemma integral_euclidHeatKernel_coord_mul_eq_zero (n : ℕ) (t : ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    ∫ x : EuclideanSpace ℝ (Fin n),
      FourierKernels.euclidHeatKernel n t x * (x i * x j / (4 * t ^ 2)) = 0 := by
  let S : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ if k = i then -x k else x k
      invFun := fun x ↦ WithLp.toLp 2 fun k ↦ if k = i then -x k else x k
      left_inv := fun x ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      right_inv := fun x ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      map_add' := fun x y ↦ by ext k; by_cases hk : k = i <;> simp [hk]; ring
      map_smul' := fun c x ↦ by ext k; by_cases hk : k = i <;> simp [hk]
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases hk : k = i <;> simp [hk] }
  have hcomp := S.measurePreserving.integral_comp' (f := S.toHomeomorph.toMeasurableEquiv)
    (fun x : EuclideanSpace ℝ (Fin n) ↦
      FourierKernels.euclidHeatKernel n t x * (x i * x j / (4 * t ^ 2)))
  have hodd : (fun x : EuclideanSpace ℝ (Fin n) ↦
      FourierKernels.euclidHeatKernel n t (S x) * ((S x) i * (S x) j / (4 * t ^ 2))) =
      fun x ↦ -(FourierKernels.euclidHeatKernel n t x * (x i * x j / (4 * t ^ 2))) := by
    ext x
    rw [show FourierKernels.euclidHeatKernel n t (S x) = FourierKernels.euclidHeatKernel n t x by
        simp only [FourierKernels.euclidHeatKernel_def, S.norm_map x],
      show (S x) i = -x i by simp [S], show (S x) j = x j by simp [S, hij.symm]]
    ring
  change ∫ x, FourierKernels.euclidHeatKernel n t (S x) * ((S x) i * (S x) j / (4 * t ^ 2)) =
      _ at hcomp
  rw [hodd, integral_neg] at hcomp; linarith

private lemma integral_oneDim_heatKernel_second_deriv_eq_zero {t : ℝ} (ht : 0 < t) :
    ∫ r : ℝ, (r ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * Real.exp (-r ^ 2 / (4 * t)) = 0 := by
  let f : ℝ → ℝ := fun r ↦ -(2 * t)⁻¹ * r * Real.exp (-r ^ 2 / (4 * t))
  let f' : ℝ → ℝ := fun r ↦ (r ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * Real.exp (-r ^ 2 / (4 * t))
  have hderiv : ∀ r : ℝ, HasDerivAt f (f' r) r := fun r ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    have harg : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (4 * t)) (-r / (2 * t)) r :=
      ((hsq.const_mul (-(4 * t)⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by field_simp [ht.ne']; ring)
    refine (((hasDerivAt_id r).const_mul (-(2 * t)⁻¹)).mul harg.exp).congr_deriv ?_
    dsimp only [f', id]; field_simp [ht.ne']; ring
  have hf'_int : Integrable f' volume := by
    have h1 := integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < (4 * t)⁻¹)
      (by norm_num : (-1 : ℝ) < 2)
    have h2 := integrable_exp_neg_mul_sq (by positivity : 0 < (4 * t)⁻¹)
    rw [show f' = fun r ↦ (4 * t ^ 2)⁻¹ * (r ^ (2 : ℝ) * Real.exp (-(4 * t)⁻¹ * r ^ 2)) -
        (2 * t)⁻¹ * Real.exp (-(4 * t)⁻¹ * r ^ 2) by
      ext r; dsimp only [f']
      rw [Real.rpow_two, show -(4 * t)⁻¹ * r ^ 2 = -r ^ 2 / (4 * t) by ring]; ring]
    exact (h1.const_mul _).sub (h2.const_mul _)
  have hlim : Tendsto (fun r : ℝ ↦ ‖f r‖) (cocompact ℝ) (𝓝 0) := by
    have hdom : ∀ᶠ r : ℝ in cocompact ℝ, ‖f r‖ ≤ 2 * ‖r‖⁻¹ := by
      filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with r hr1
      have hr_pos : 0 < ‖r‖ := by linarith
      have hr2 : r ^ 2 = ‖r‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      have hexp : Real.exp (-r ^ 2 / (4 * t)) ≤ (r ^ 2 / (4 * t))⁻¹ := by
        rw [show -r ^ 2 / (4 * t) = -(r ^ 2 / (4 * t)) by ring, Real.exp_neg]
        exact inv_anti₀ (by rw [hr2]; positivity)
          (by linarith [Real.add_one_le_exp (r ^ 2 / (4 * t))])
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_inv,
        abs_of_pos (by positivity : 0 < 2 * t), abs_of_pos (Real.exp_pos _)]
      calc (2 * t)⁻¹ * |r| * Real.exp (-r ^ 2 / (4 * t))
          ≤ (2 * t)⁻¹ * |r| * (r ^ 2 / (4 * t))⁻¹ := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 2 * ‖r‖⁻¹ := by
            rw [(Real.norm_eq_abs r).symm, hr2]; field_simp [ht.ne', hr_pos.ne']; ring
    have hzero : Tendsto (fun r : ℝ ↦ 2 * ‖r‖⁻¹) (cocompact ℝ) (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop).const_mul (2 : ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0 : ℝ)) (f := cocompact ℝ)) hzero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom
  exact (MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hf'_int
    (tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.mono_left atBot_le_cocompact))
    (tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.mono_left atTop_le_cocompact))).trans
    (sub_self 0)

private lemma integral_euclidHeatKernel_diag_second_deriv_eq_zero (n : ℕ) (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    ∫ x : EuclideanSpace ℝ (Fin n),
      FourierKernels.euclidHeatKernel n t x * (x i ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) = 0 := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let σ := Equiv.swap i last
  let P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (σ k)
      invFun := fun x ↦ WithLp.toLp 2 fun k ↦ x (σ k)
      left_inv := fun x ↦ by ext k; simp [σ]
      right_inv := fun x ↦ by ext k; simp [σ]
      map_add' := fun x y ↦ by ext k; simp
      map_smul' := fun c x ↦ by ext k; simp
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv σ _ _ fun k ↦ by simp }
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    FourierKernels.euclidHeatKernel n t x *
      (MeasureTheory.verticalCoord x ^ 2 / (4 * t ^ 2) - 1 / (2 * t))
  have hP_comp : ∫ x : EuclideanSpace ℝ (Fin n), g (P x) = ∫ x, g x :=
    P.measurePreserving.integral_comp' (f := P.toHomeomorph.toMeasurableEquiv) g
  have hP_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ g (P x)) = fun x ↦
      FourierKernels.euclidHeatKernel n t x * (x i ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) := by
    ext x; dsimp only [g]
    rw [show FourierKernels.euclidHeatKernel n t (P x) = FourierKernels.euclidHeatKernel n t x by
        simp only [FourierKernels.euclidHeatKernel_def, P.norm_map x],
      show MeasureTheory.verticalCoord (P x) = x i by
        rw [MeasureTheory.verticalCoord_apply_of_pos hn]; change x (σ last) = x i; simp [σ]]
  rw [← hP_eq, hP_comp]
  let msplit : EuclideanSpace ℝ (Fin n) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin (n - 1)) :=
    (TauCeti.PDE.euclideanSplitEquiv hn).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))).symm
  have hmp_split : MeasurePreserving msplit volume volume :=
    (WithLp.volume_preserving_ofLp ℝ (EuclideanSpace ℝ (Fin (n - 1)))).comp
      (TauCeti.PDE.measurePreserving_euclideanSplitEquiv hn)
  let f₁ : ℝ → ℝ := fun r ↦ (r ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * Real.exp (-r ^ 2 / (4 * t))
  let f₂ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun y' ↦ (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖y'‖ ^ 2 / (4 * t))
  have hg_pull : ∀ x : EuclideanSpace ℝ (Fin n), f₁ (msplit x).1 * f₂ (msplit x).2 = g x := by
    intro x
    have hnorm_sq : ‖x‖ ^ 2 =
        ‖MeasureTheory.tangentialCoord x‖ ^ 2 + MeasureTheory.verticalCoord x ^ 2 := by
      have h := MeasureTheory.norm_sq_euclideanSplitJoin hn (MeasureTheory.tangentialCoord x)
        (MeasureTheory.verticalCoord x)
      rwa [MeasureTheory.euclideanSplitJoin_tangentialCoord_verticalCoord] at h
    have hexp : Real.exp (-‖x‖ ^ 2 / (4 * t)) =
        Real.exp (-‖MeasureTheory.tangentialCoord x‖ ^ 2 / (4 * t)) *
          Real.exp (-MeasureTheory.verticalCoord x ^ 2 / (4 * t)) := by
      rw [hnorm_sq, ← Real.exp_add]; congr 1; ring_nf
    have hm1 : (msplit x).1 = MeasureTheory.verticalCoord x := by simp [msplit]
    have hm2 : (msplit x).2 = MeasureTheory.tangentialCoord x := by simp [msplit]
    change f₁ (msplit x).1 * f₂ (msplit x).2 = _
    rw [hm1, hm2]; dsimp only [f₁, f₂, g]; rw [FourierKernels.euclidHeatKernel_def, hexp]; ring
  rw [show ∫ x, g x = ∫ x, f₁ (msplit x).1 * f₂ (msplit x).2 from
    integral_congr_ae (Eventually.of_forall fun x ↦ (hg_pull x).symm),
    hmp_split.integral_comp' (fun p : ℝ × EuclideanSpace ℝ (Fin (n - 1)) ↦ f₁ p.1 * f₂ p.2),
    MeasureTheory.Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin (n - 1))),
    MeasureTheory.integral_prod_mul f₁ f₂,
    integral_oneDim_heatKernel_second_deriv_eq_zero ht, zero_mul]

private lemma integrable_finset_sum_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x by
        ext x; rw [Finset.sum_insert ha]]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_eq s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Zero-integral cancellation for the second Fréchet derivative of `euclidHeatKernel` (`t > 0`). -/
theorem integral_iteratedFDeriv_two_euclidHeatKernel_eq_zero (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n),
      iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t) x = 0 := by
  ext m
  rw [ContinuousMultilinearMap.integral_apply (integrable_iteratedFDeriv_two_euclidHeatKernel n ht)]
  simp only [zero_apply]
  by_cases hn : n = 0
  · subst hn; simp [iteratedFDeriv_two_euclidHeatKernel_apply 0 ht,
      show m 0 = 0 from Subsingleton.elim _ _]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hsum_ij : ∀ i j : Fin n, ∫ x : EuclideanSpace ℝ (Fin n),
      FourierKernels.euclidHeatKernel n t x *
        (x i * x j / (4 * t ^ 2) - (if i = j then 1 else 0) / (2 * t)) = 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa [sq] using integral_euclidHeatKernel_diag_second_deriv_eq_zero n hn_pos ht i
    · simpa [hij] using integral_euclidHeatKernel_coord_mul_eq_zero n t hij
  have hexpand : ∀ x : EuclideanSpace ℝ (Fin n),
      iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t) x m =
        ∑ i : Fin n, ∑ j : Fin n, (m 0 i * m 1 j) *
          (FourierKernels.euclidHeatKernel n t x *
            (x i * x j / (4 * t ^ 2) - (if i = j then 1 else 0) / (2 * t))) := fun x ↦ by
    rw [iteratedFDeriv_two_euclidHeatKernel_apply n ht x m]
    have h0 : ⟪x, m 0⟫_ℝ = ∑ i : Fin n, m 0 i * x i := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]
    have h1 : ⟪x, m 1⟫_ℝ = ∑ j : Fin n, m 1 j * x j := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]
    have h01 : ⟪m 0, m 1⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, m 0 i * m 1 j *
        (if i = j then (1 : ℝ) else 0) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]
      simp only [↓reduceIte, mul_one, RCLike.inner_apply, conj_trivial]; ring
    rw [h0, h1, h01]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, mul_sub, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij : ∀ i j : Fin n, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (m 0 i * m 1 j) * (FourierKernels.euclidHeatKernel n t x *
        (x i * x j / (4 * t ^ 2) - (if i = j then 1 else 0) / (2 * t)))) volume := fun i j ↦ by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (m 0 i * m 1 j) * (FourierKernels.euclidHeatKernel n t x *
          (x i * x j / (4 * t ^ 2) - (if i = j then 1 else 0) / (2 * t)))) =
        fun x ↦ (m 0 i * m 1 j) * iteratedFDeriv ℝ 2 (FourierKernels.euclidHeatKernel n t) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
      ext x; rw [iteratedFDeriv_two_euclidHeatKernel_apply n ht x]
      simp [PiLp.inner_apply, PiLp.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
    rw [heq]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]).integrable_comp
      (integrable_iteratedFDeriv_two_euclidHeatKernel n ht)).const_mul _
  simp_rw [hexpand]
  rw [integral_finset_sum_eq _ _ fun i _ ↦
    integrable_finset_sum_eq _ _ fun j _ ↦ hint_ij i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finset_sum_eq _ _ fun j _ ↦ hint_ij i j]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hsum_ij i j, mul_zero]

end HeatKernelBounds


end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
