/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness and Adjoint Structure of Linear-Operator Quadratics

Convexity, Hilbert-adjoint quadratic identities, Fréchet differentiability, and global
Lipschitz-gradient smoothness (`TauCeti.HasLipschitzGrad`) for squared-norm quadratic functionals
`x ↦ ‖T x‖ ^ 2` induced by a bounded linear operator `T : E →L[ℝ] F` between real inner product
spaces (and real Hilbert spaces when forming the Hilbert-space adjoint `T.adjoint`). All results
are proved under standard Lean axioms.

## Main declarations

* `Optimization.convexOn_norm_sq_clm`: global convexity of `x ↦ ‖T x‖ ^ 2` on `Set.univ` for any
  continuous linear operator `T : E →L[ℝ] F` between real inner product spaces.
* `Optimization.norm_sq_clm_eq_inner_adjoint`: adjoint quadratic form identity
  `‖T x‖ ^ 2 = ⟪T.adjoint (T x), x⟫_ℝ`.
* `Optimization.inner_adjoint_comp_self_nonneg`: positive semidefiniteness
  `0 ≤ ⟪T.adjoint (T x), x⟫_ℝ` of the normal operator `T.adjoint ∘L T`.
* `Optimization.inner_adjoint_comp_comm`: symmetry
  `⟪T.adjoint (T x), y⟫_ℝ = ⟪x, T.adjoint (T y)⟫_ℝ` of `T.adjoint ∘L T`.
* `Optimization.hasFDerivAt_norm_sq_clm`: global Fréchet differentiability of `x ↦ ‖T x‖ ^ 2`
  with Riesz gradient `(2 : ℝ) • T.adjoint (T x)`.
* `Optimization.hasLipschitzGrad_norm_sq_clm`: coordinate-free `(2 * ‖T‖ ^ 2)`-Lipschitz gradient
  smoothness `TauCeti.HasLipschitzGrad (2 * ‖T‖ ^ 2)` of `x ↦ ‖T x‖ ^ 2`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Optimization

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Global convexity of the squared-norm quadratic `x ↦ ‖T x‖ ^ 2` for a bounded linear operator
`T : E →L[ℝ] F` between real inner product spaces. -/
theorem convexOn_norm_sq_clm (T : E →L[ℝ] F) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖T x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hsub : b = 1 - a := by linarith
  subst hsub
  have hexp : ‖T (a • x + (1 - a) • y)‖ ^ 2 =
      a ^ 2 * ‖T x‖ ^ 2 + 2 * a * (1 - a) * ⟪T x, T y⟫_ℝ + (1 - a) ^ 2 * ‖T y‖ ^ 2 := by
    rw [map_add, map_smul, map_smul, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    ring
  have hdiff : ‖T x - T y‖ ^ 2 = ‖T x‖ ^ 2 - 2 * ⟪T x, T y⟫_ℝ + ‖T y‖ ^ 2 :=
    norm_sub_sq_real (T x) (T y)
  have hid : a * ‖T x‖ ^ 2 + (1 - a) * ‖T y‖ ^ 2 - ‖T (a • x + (1 - a) • y)‖ ^ 2 =
      a * (1 - a) * ‖T x - T y‖ ^ 2 := by
    rw [hexp, hdiff]
    ring
  have hnonneg : 0 ≤ a * (1 - a) * ‖T x - T y‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  simp only [smul_eq_mul]
  linarith

end InnerProduct

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Adjoint quadratic form representation `‖T x‖ ^ 2 = ⟪T.adjoint (T x), x⟫_ℝ` for a bounded
linear operator `T : E →L[ℝ] F` between real Hilbert spaces. -/
theorem norm_sq_clm_eq_inner_adjoint (T : E →L[ℝ] F) (x : E) :
    ‖T x‖ ^ 2 = ⟪T.adjoint (T x), x⟫_ℝ := by
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness `0 ≤ ⟪T.adjoint (T x), x⟫_ℝ` of the normal operator
`T.adjoint ∘L T` on a real Hilbert space. -/
theorem inner_adjoint_comp_self_nonneg (T : E →L[ℝ] F) (x : E) :
    0 ≤ ⟪T.adjoint (T x), x⟫_ℝ := by
  rw [← norm_sq_clm_eq_inner_adjoint]
  exact sq_nonneg _

/-- Symmetry `⟪T.adjoint (T x), y⟫_ℝ = ⟪x, T.adjoint (T y)⟫_ℝ` of the normal operator
`T.adjoint ∘L T` on a real Hilbert space. -/
theorem inner_adjoint_comp_comm (T : E →L[ℝ] F) (x y : E) :
    ⟪T.adjoint (T x), y⟫_ℝ = ⟪x, T.adjoint (T y)⟫_ℝ := by
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Global Fréchet differentiability of `x ↦ ‖T x‖ ^ 2` with Riesz gradient
`(2 : ℝ) • T.adjoint (T x)`. -/
theorem hasFDerivAt_norm_sq_clm (T : E →L[ℝ] F) (x : E) :
    HasFDerivAt (fun y : E ↦ ‖T y‖ ^ 2) (innerSL ℝ ((2 : ℝ) • T.adjoint (T x))) x := by
  have hcomp : HasFDerivAt (fun y : E ↦ ‖T y‖ ^ 2) ((2 • innerSL ℝ (T x)).comp T) x :=
    (hasStrictFDerivAt_norm_sq (T x)).hasFDerivAt.comp x T.hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp [ContinuousLinearMap.adjoint_inner_left, nsmul_eq_mul]

/-- Coordinate-free `(2 * ‖T‖ ^ 2)`-Lipschitz gradient smoothness of `x ↦ ‖T x‖ ^ 2` on a real
Hilbert space. -/
theorem hasLipschitzGrad_norm_sq_clm (T : E →L[ℝ] F) :
    TauCeti.HasLipschitzGrad (2 * ‖T‖ ^ 2) (fun x : E ↦ ‖T x‖ ^ 2)
      (fun x : E ↦ (2 : ℝ) • T.adjoint (T x)) := by
  refine ⟨by positivity, hasFDerivAt_norm_sq_clm T, fun x y ↦ ?_⟩
  have hsub : (2 : ℝ) • T.adjoint (T x) - (2 : ℝ) • T.adjoint (T y) =
      (2 : ℝ) • T.adjoint (T (x - y)) := by
    rw [← smul_sub, ← map_sub, ← map_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖T.adjoint (T (x - y))‖ ≤ ‖T.adjoint ∘L T‖ * ‖x - y‖ :=
    (T.adjoint ∘L T).le_opNorm (x - y)
  rw [ContinuousLinearMap.norm_adjoint_comp_self] at h1
  calc
    2 * ‖T.adjoint (T (x - y))‖ ≤ 2 * (‖T‖ * ‖T‖ * ‖x - y‖) := by gcongr
    _ = 2 * ‖T‖ ^ 2 * ‖x - y‖ := by ring

end Hilbert

end Optimization
