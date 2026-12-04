/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv

/-!
# Euclidean Hessians, Definiteness Predicates, and First/Second-Order Convexity Criteria

Coordinate Euclidean Hessian calculus, definiteness predicates, gradient monotonicity criteria,
compact uniform coercivity, and second-order characterizations on open convex domains in
`EuclideanSpace ℝ (Fin m)`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Convex.hessianMat`: the Euclidean Hessian matrix
  `(D² φ u (e_i, e_j))_{i,j}` in the standard orthonormal basis.
* `PaperLib.Convex.IsPosConvexOn`, `PaperLib.Convex.IsNegConcaveOn`: pointwise positive and
  negative definiteness of `hessianMat φ u` on `D`.
* `PaperLib.Convex.IsPosSemidefHessianOn`, `PaperLib.Convex.IsNegSemidefHessianOn`: pointwise
  positive and negative semidefiniteness of `hessianMat φ u` on `D`.
* `PaperLib.Convex.IsUnifPosConvexOn`, `PaperLib.Convex.IsUnifNegConcaveOn`: symmetric and
  uniformly coercive Hessian matrices on `D`.
* `PaperLib.Convex.quarticCounterexample`: the smooth strictly convex quartic `(u 0) ^ 4` on
  `EuclideanSpace ℝ (Fin 1)` with vanishing Hessian at `0`.

## Main results

* `PaperLib.Convex.hessianMat_isSymm`,
  `PaperLib.Convex.inner_fderiv_gradient_eq_dotProduct_hessianMat`,
  `PaperLib.Convex.continuousOn_hessianMat`: symmetry, gradient derivative representation,
  linearity, and continuity of the Euclidean Hessian.
* `PaperLib.Convex.convexOn_iff_forall_sub_ge_inner_gradient`,
  `PaperLib.Convex.strictConvexOn_iff_forall_sub_gt_inner_gradient`,
  `PaperLib.Convex.strictConvexOn_iff_inner_gradient_sub_pos`: first-order tangent-plane and
  strict gradient-monotonicity characterizations of convexity.
* `PaperLib.Convex.injOn_gradient_of_strictConvexOn`,
  `PaperLib.Convex.bijOn_gradient_image_of_strictConvexOn`: injectivity of `gradient φ` for
  strictly convex functions on open convex domains.
* `PaperLib.Convex.convexOn_of_locally_convexOn`,
  `PaperLib.Convex.strictConvexOn_of_locally_strictConvexOn`: local-to-global convexity criteria.
* `PaperLib.Convex.isUnifPosConvexOn_on_compact`,
  `PaperLib.Convex.exists_inv_hessianMat_coercive_on_compact`: compact uniform coercivity for
  `hessianMat` and its inverse.
* `PaperLib.Convex.convexOn_iff_isPosSemidefHessianOn`,
  `PaperLib.Convex.concaveOn_iff_isNegSemidefHessianOn`,
  `PaperLib.Convex.strictConvexOn_of_isPosConvexOn`,
  `PaperLib.Convex.strictConcaveOn_of_isNegConcaveOn`,
  `PaperLib.Convex.quarticCounterexample_strictConvexOn_not_isPosConvexOn`: second-order Hessian
  criteria and the smooth quartic counterexample.

## References

* S. Boyd and L. Vandenberghe (2004), *Convex Optimization*, Cambridge University Press,
  `doi:10.1017/cbo9780511804441`.
* Yu. Nesterov (2004), *Introductory Lectures on Convex Optimization*, Kluwer Academic
  Publishers, `doi:10.1007/978-1-4419-8853-9`.
* R. T. Rockafellar (1970), *Convex Analysis*, Princeton University Press,
  `doi:10.1515/9781400873173`.
* J. P. Crouzeix (1977), *A relationship between the second derivatives of a convex function and
  of its conjugate*, Mathematical Programming, `doi:10.1007/bf01584350`.
* W. Fenchel (1949), *On Conjugate Convex Functions*, Canadian Journal of Mathematics,
  `doi:10.4153/cjm-1949-007-x`.
* J.-J. Moreau (1965), *Proximité et dualité dans un espace hilbertien*, Bulletin de la
  Société mathématique de France, `doi:10.24033/bsmf.1625`.

## Tags

Euclidean Hessian, convex function, gradient monotonicity, positive definite, coercivity
-/

public section

open Filter Set
open scoped Topology InnerProductSpace Matrix

namespace PaperLib

namespace Convex

section HessianAPI

variable {m : ℕ}

/-- The Euclidean Hessian matrix $\boldsymbol{\phi}_{\mathbf{u}\mathbf{u}}(\mathbf{u})$ of
`φ : EuclideanSpace ℝ (Fin m) → ℝ` at `u`, evaluated in the standard orthonormal basis. -/
noncomputable def hessianMat (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ φ) u (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional unfolding of `hessianMat`. -/
theorem hessianMat_def (φ : EuclideanSpace ℝ (Fin m) → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    hessianMat φ u = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ φ) u (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [hessianMat]

/-- Entrywise formula for `hessianMat`. -/
theorem hessianMat_apply (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (i j : Fin m) : hessianMat φ u i j =
      fderiv ℝ (fderiv ℝ φ) u (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [hessianMat]; rfl

private lemma euclidean_eq_sum_single (v : EuclideanSpace ℝ (Fin m)) :
    v = ∑ i : Fin m, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Symmetry of the Euclidean Hessian matrix at a point where `φ` is $C^2$. -/
theorem hessianMat_isSymm {φ : EuclideanSpace ℝ (Fin m) → ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hφ : ContDiffAt ℝ 2 φ u) : (hessianMat φ u).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, hessianMat_apply]
  exact hφ.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Transpose invariance of `hessianMat φ u` when `φ` is $C^2$ at `u`. -/
theorem hessianMat_transpose {φ : EuclideanSpace ℝ (Fin m) → ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hφ : ContDiffAt ℝ 2 φ u) : (hessianMat φ u)ᵀ = hessianMat φ u := hessianMat_isSymm hφ

/-- Every bilinear evaluation of `fderiv ℝ (fderiv ℝ φ) u` equals the bilinear form of
`hessianMat φ u` in Euclidean coordinates. -/
theorem fderiv_fderiv_eq_dotProduct_hessianMat (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ φ) u v w = v.ofLp ⬝ᵥ (hessianMat φ u *ᵥ w.ofLp) := by
  have hv : ∀ y, fderiv ℝ (fderiv ℝ φ) u v y =
      ∑ i : Fin m, v.ofLp i * fderiv ℝ (fderiv ℝ φ) u (EuclideanSpace.single i 1) y := fun y ↦ by
    conv_lhs => rw [euclidean_eq_sum_single v]
    simp [map_sum, map_smul]
  have hw : ∀ i, fderiv ℝ (fderiv ℝ φ) u (EuclideanSpace.single i 1) w =
      ∑ j : Fin m, hessianMat φ u i j * w.ofLp j := fun i ↦ by
    conv_lhs => rw [euclidean_eq_sum_single w]
    simp [map_sum, map_smul, hessianMat_apply, mul_comm]
  rw [hv w]; simp [hw, dotProduct, Matrix.mulVec]

/-- Inner-product representation of `fderiv ℝ (gradient φ) u` via `hessianMat φ u`. -/
theorem inner_fderiv_gradient_eq_dotProduct_hessianMat (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u v w : EuclideanSpace ℝ (Fin m)) :
    ⟪fderiv ℝ (gradient φ) u v, w⟫_ℝ = v.ofLp ⬝ᵥ (hessianMat φ u *ᵥ w.ofLp) := by
  have hgrad : gradient φ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ∘ fderiv ℝ φ := rfl
  rw [hgrad, LinearIsometryEquiv.comp_fderiv]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm
    (fderiv ℝ (fderiv ℝ φ) u v), w⟫_ℝ = _
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).apply_symm_apply]
  exact fderiv_fderiv_eq_dotProduct_hessianMat φ u v w

/-- Coordinate action of `fderiv ℝ (gradient φ) u` as multiplication by `hessianMat φ u` when `φ`
is $C^2$ at `u`. -/
theorem ofLp_fderiv_gradient_eq_hessianMat_mulVec {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} (hφ : ContDiffAt ℝ 2 φ u) (v : EuclideanSpace ℝ (Fin m)) :
    (fderiv ℝ (gradient φ) u v).ofLp = hessianMat φ u *ᵥ v.ofLp := by
  ext i
  have hsingle : ⟪fderiv ℝ (gradient φ) u v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      (fderiv ℝ (gradient φ) u v).ofLp i := by simp [EuclideanSpace.inner_single_right]
  rw [← hsingle, inner_fderiv_gradient_eq_dotProduct_hessianMat]
  simp only [dotProduct, Matrix.mulVec, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : hessianMat φ u j i = hessianMat φ u i j := (hessianMat_isSymm hφ).apply i j
  rw [hsym, mul_comm]

/-- Euclidean-vector action of `fderiv ℝ (gradient φ) u` via `hessianMat φ u` when `φ` is $C^2$. -/
theorem fderiv_gradient_eq_toLp_hessianMat_mulVec {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} (hφ : ContDiffAt ℝ 2 φ u) (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (gradient φ) u v = WithLp.toLp 2 (hessianMat φ u *ᵥ v.ofLp) := by
  ext i; exact congrFun (ofLp_fderiv_gradient_eq_hessianMat_mulVec hφ v) i

/-- Negation formula for `hessianMat`. -/
@[simp] theorem hessianMat_neg (φ : EuclideanSpace ℝ (Fin m) → ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    hessianMat (-φ) u = -hessianMat φ u := by
  ext i j
  have h1 : fderiv ℝ (-φ) = -fderiv ℝ φ := funext fun _ ↦ fderiv_neg
  simp only [hessianMat_apply, Matrix.neg_apply, h1, fderiv_neg,
    FunLike.coe_neg, Pi.neg_apply]

/-- Additivity of `hessianMat` at a point where both functions are $C^2$. -/
theorem hessianMat_add {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (h₁ : ContDiffAt ℝ 2 φ₁ u) (h₂ : ContDiffAt ℝ 2 φ₂ u) :
    hessianMat (φ₁ + φ₂) u = hessianMat φ₁ u + hessianMat φ₂ u := by
  have hfd : fderiv ℝ (φ₁ + φ₂) =ᶠ[𝓝 u] fderiv ℝ φ₁ + fderiv ℝ φ₂ := by
    filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with z hz₁ hz₂
    exact fderiv_add (hz₁.differentiableAt two_ne_zero) (hz₂.differentiableAt two_ne_zero)
  have hdf₁ := (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdf₂ := (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext i j
  simp only [hessianMat_apply, Matrix.add_apply, hfd.fderiv_eq, fderiv_add hdf₁ hdf₂,
    FunLike.coe_add, Pi.add_apply]

/-- Scalar multiplication formula for `hessianMat`. -/
@[simp] theorem hessianMat_const_smul (c : ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : hessianMat (c • φ) u = c • hessianMat φ u := by
  have h1 : fderiv ℝ (c • φ) = c • fderiv ℝ φ := fderiv_const_smul_field (𝕜 := ℝ) (f := φ) c
  have h2 : fderiv ℝ (c • fderiv ℝ φ) = c • fderiv ℝ (fderiv ℝ φ) :=
    fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ φ) c
  ext i j
  simp only [hessianMat_apply, h1, h2, Pi.smul_apply, FunLike.coe_smul, Matrix.smul_apply,
    smul_eq_mul]

/-- The Euclidean Hessian matrix of a constant function vanishes. -/
@[simp] theorem hessianMat_const (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    hessianMat (fun _ ↦ c) u = 0 := by
  ext i j; have h1 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin m) ↦ c) = 0 := by ext z v; simp
  simp [hessianMat_apply, h1]

/-- Functions agreeing on a neighborhood of `u` have identical Hessian matrices at `u`. -/
theorem hessianMat_congr_nhds {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {u : EuclideanSpace ℝ (Fin m)} (h : φ₁ =ᶠ[𝓝 u] φ₂) : hessianMat φ₁ u = hessianMat φ₂ u := by
  have h1 : fderiv ℝ φ₁ =ᶠ[𝓝 u] fderiv ℝ φ₂ := h.eventuallyEq_nhds.mono fun _ hz ↦ hz.fderiv_eq
  ext i j; simp only [hessianMat_apply, h1.fderiv_eq]

/-- Continuity of `hessianMat φ` on an open set where `φ` is $C^2$. -/
theorem continuousOn_hessianMat {D : Set (EuclideanSpace ℝ (Fin m))}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hD : IsOpen D) (hφ : ContDiffOn ℝ 2 φ D) :
    ContinuousOn (hessianMat φ) D := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j u hu ↦ ?_
  have hcont2 := (((hφ.contDiffAt (hD.mem_nhds hu)).fderiv_right (m := 1)
    (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.continuousAt.comp
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
      (EuclideanSpace.single i 1)).continuous.continuousAt.comp hcont2)).continuousWithinAt

end HessianAPI

section DefinitenessPredicates

variable {m : ℕ} {D D₁ D₂ : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}

/-- `φ` is *positive convex* on `D` if `hessianMat φ u` is positive definite for all `u ∈ D`. -/
def IsPosConvexOn (D : Set (EuclideanSpace ℝ (Fin m))) (φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ u ∈ D, (hessianMat φ u).PosDef

/-- `φ` is *negative concave* on `D` if `-hessianMat φ u` is positive definite for all `u ∈ D`. -/
def IsNegConcaveOn (D : Set (EuclideanSpace ℝ (Fin m))) (φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ∀ u ∈ D, (-hessianMat φ u).PosDef

/-- `φ` has *positive semidefinite Hessian* on `D` if `hessianMat φ u` is PSD on `D`. -/
def IsPosSemidefHessianOn (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop := ∀ u ∈ D, (hessianMat φ u).PosSemidef

/-- `φ` has *negative semidefinite Hessian* on `D` if `-hessianMat φ u` is PSD on `D`. -/
def IsNegSemidefHessianOn (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop := ∀ u ∈ D, (-hessianMat φ u).PosSemidef

/-- `φ` is *uniformly positive convex* on `D` if `hessianMat φ u` is symmetric and uniformly
coercive on `D`. -/
def IsUnifPosConvexOn (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  (∀ u ∈ D, (hessianMat φ u).IsSymm) ∧
    ∃ c > 0, ∀ u ∈ D, ∀ x : EuclideanSpace ℝ (Fin m),
      c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (hessianMat φ u *ᵥ x.ofLp)

/-- `φ` is *uniformly negative concave* on `D` if `-φ` is uniformly positive convex on `D`. -/
def IsUnifNegConcaveOn (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop := IsUnifPosConvexOn D (-φ)

/-- Definitional unfolding of `IsPosConvexOn`. -/
theorem isPosConvexOn_def (D : Set (EuclideanSpace ℝ (Fin m))) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsPosConvexOn D φ = (∀ u ∈ D, (hessianMat φ u).PosDef) := by rw [IsPosConvexOn]

/-- Definitional unfolding of `IsNegConcaveOn`. -/
theorem isNegConcaveOn_def (D : Set (EuclideanSpace ℝ (Fin m))) (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsNegConcaveOn D φ = (∀ u ∈ D, (-hessianMat φ u).PosDef) := by rw [IsNegConcaveOn]

/-- Definitional unfolding of `IsPosSemidefHessianOn`. -/
theorem isPosSemidefHessianOn_def (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsPosSemidefHessianOn D φ = (∀ u ∈ D, (hessianMat φ u).PosSemidef) := by
  rw [IsPosSemidefHessianOn]

/-- Definitional unfolding of `IsNegSemidefHessianOn`. -/
theorem isNegSemidefHessianOn_def (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsNegSemidefHessianOn D φ = (∀ u ∈ D, (-hessianMat φ u).PosSemidef) := by
  rw [IsNegSemidefHessianOn]

/-- Definitional unfolding of `IsUnifPosConvexOn`. -/
theorem isUnifPosConvexOn_def (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsUnifPosConvexOn D φ = ((∀ u ∈ D, (hessianMat φ u).IsSymm) ∧
      ∃ c > 0, ∀ u ∈ D, ∀ x : EuclideanSpace ℝ (Fin m),
        c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (hessianMat φ u *ᵥ x.ofLp)) := by rw [IsUnifPosConvexOn]

/-- Definitional unfolding of `IsUnifNegConcaveOn`. -/
theorem isUnifNegConcaveOn_def (D : Set (EuclideanSpace ℝ (Fin m)))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsUnifNegConcaveOn D φ = IsUnifPosConvexOn D (-φ) := by rw [IsUnifNegConcaveOn]

/-- Pointwise characterization of `IsPosConvexOn`. -/
theorem isPosConvexOn_iff :
    IsPosConvexOn D φ ↔ ∀ u ∈ D, (hessianMat φ u).PosDef := by rw [IsPosConvexOn]

/-- Pointwise characterization of `IsNegConcaveOn`. -/
theorem isNegConcaveOn_iff :
    IsNegConcaveOn D φ ↔ ∀ u ∈ D, (-hessianMat φ u).PosDef := by rw [IsNegConcaveOn]

/-- Pointwise characterization of `IsPosSemidefHessianOn`. -/
theorem isPosSemidefHessianOn_iff :
    IsPosSemidefHessianOn D φ ↔ ∀ u ∈ D, (hessianMat φ u).PosSemidef := by
  rw [IsPosSemidefHessianOn]

/-- Pointwise characterization of `IsNegSemidefHessianOn`. -/
theorem isNegSemidefHessianOn_iff :
    IsNegSemidefHessianOn D φ ↔ ∀ u ∈ D, (-hessianMat φ u).PosSemidef := by
  rw [IsNegSemidefHessianOn]

/-- Pointwise characterization of `IsUnifPosConvexOn`. -/
theorem isUnifPosConvexOn_iff :
    IsUnifPosConvexOn D φ ↔ (∀ u ∈ D, (hessianMat φ u).IsSymm) ∧
      ∃ c > 0, ∀ u ∈ D, ∀ x : EuclideanSpace ℝ (Fin m),
        c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (hessianMat φ u *ᵥ x.ofLp) := by rw [IsUnifPosConvexOn]

/-- Pointwise characterization of `IsUnifNegConcaveOn`. -/
theorem isUnifNegConcaveOn_iff :
    IsUnifNegConcaveOn D φ ↔ (∀ u ∈ D, (-hessianMat φ u).IsSymm) ∧
      ∃ c > 0, ∀ u ∈ D, ∀ x : EuclideanSpace ℝ (Fin m),
        c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (-hessianMat φ u *ᵥ x.ofLp) := by
  rw [IsUnifNegConcaveOn, isUnifPosConvexOn_iff]
  simp only [hessianMat_neg]

/-- `IsNegConcaveOn` for `φ` is equivalent to `IsPosConvexOn` for `-φ`. -/
theorem isNegConcaveOn_iff_isPosConvexOn_neg : IsNegConcaveOn D φ ↔ IsPosConvexOn D (-φ) := by
  simp only [isNegConcaveOn_iff, isPosConvexOn_iff, hessianMat_neg]

/-- `IsPosConvexOn` for `-φ` is equivalent to `IsNegConcaveOn` for `φ`. -/
theorem isPosConvexOn_neg_iff : IsPosConvexOn D (-φ) ↔ IsNegConcaveOn D φ := by
  simp only [isPosConvexOn_iff, isNegConcaveOn_iff, hessianMat_neg]

/-- `IsNegConcaveOn` for `-φ` is equivalent to `IsPosConvexOn` for `φ`. -/
theorem isNegConcaveOn_neg_iff : IsNegConcaveOn D (-φ) ↔ IsPosConvexOn D φ := by
  simp only [isNegConcaveOn_iff, isPosConvexOn_iff, hessianMat_neg, neg_neg]

/-- `IsNegSemidefHessianOn` for `φ` is equivalent to `IsPosSemidefHessianOn` for `-φ`. -/
theorem isNegSemidefHessianOn_iff_isPosSemidefHessianOn_neg :
    IsNegSemidefHessianOn D φ ↔ IsPosSemidefHessianOn D (-φ) := by
  simp only [isNegSemidefHessianOn_iff, isPosSemidefHessianOn_iff, hessianMat_neg]

/-- `IsPosSemidefHessianOn` for `-φ` is equivalent to `IsNegSemidefHessianOn` for `φ`. -/
theorem isPosSemidefHessianOn_neg_iff :
    IsPosSemidefHessianOn D (-φ) ↔ IsNegSemidefHessianOn D φ := by
  simp only [isPosSemidefHessianOn_iff, isNegSemidefHessianOn_iff, hessianMat_neg]

/-- `IsNegSemidefHessianOn` for `-φ` is equivalent to `IsPosSemidefHessianOn` for `φ`. -/
theorem isNegSemidefHessianOn_neg_iff :
    IsNegSemidefHessianOn D (-φ) ↔ IsPosSemidefHessianOn D φ := by
  simp only [isNegSemidefHessianOn_iff, isPosSemidefHessianOn_iff, hessianMat_neg, neg_neg]

/-- `IsUnifNegConcaveOn` for `φ` is equivalent to `IsUnifPosConvexOn` for `-φ`. -/
theorem isUnifNegConcaveOn_iff_isUnifPosConvexOn_neg :
    IsUnifNegConcaveOn D φ ↔ IsUnifPosConvexOn D (-φ) := by rw [IsUnifNegConcaveOn]

/-- `IsUnifPosConvexOn` for `-φ` is equivalent to `IsUnifNegConcaveOn` for `φ`. -/
theorem isUnifPosConvexOn_neg_iff :
    IsUnifPosConvexOn D (-φ) ↔ IsUnifNegConcaveOn D φ := by rw [IsUnifNegConcaveOn]

/-- `IsUnifNegConcaveOn` for `-φ` is equivalent to `IsUnifPosConvexOn` for `φ`. -/
theorem isUnifNegConcaveOn_neg_iff :
    IsUnifNegConcaveOn D (-φ) ↔ IsUnifPosConvexOn D φ := by
  rw [IsUnifNegConcaveOn, neg_neg]

/-- Restriction monotonicity of `IsPosConvexOn`. -/
theorem IsPosConvexOn.mono (h : IsPosConvexOn D₂ φ) (hsub : D₁ ⊆ D₂) : IsPosConvexOn D₁ φ :=
  fun u hu ↦ h u (hsub hu)

/-- Restriction monotonicity of `IsNegConcaveOn`. -/
theorem IsNegConcaveOn.mono (h : IsNegConcaveOn D₂ φ) (hsub : D₁ ⊆ D₂) : IsNegConcaveOn D₁ φ :=
  fun u hu ↦ h u (hsub hu)

/-- Restriction monotonicity of `IsPosSemidefHessianOn`. -/
theorem IsPosSemidefHessianOn.mono (h : IsPosSemidefHessianOn D₂ φ) (hsub : D₁ ⊆ D₂) :
    IsPosSemidefHessianOn D₁ φ := fun u hu ↦ h u (hsub hu)

/-- Restriction monotonicity of `IsNegSemidefHessianOn`. -/
theorem IsNegSemidefHessianOn.mono (h : IsNegSemidefHessianOn D₂ φ) (hsub : D₁ ⊆ D₂) :
    IsNegSemidefHessianOn D₁ φ := fun u hu ↦ h u (hsub hu)

/-- Restriction monotonicity of `IsUnifPosConvexOn`. -/
theorem IsUnifPosConvexOn.mono (h : IsUnifPosConvexOn D₂ φ) (hsub : D₁ ⊆ D₂) :
    IsUnifPosConvexOn D₁ φ :=
  ⟨fun u hu ↦ h.1 u (hsub hu),
    let ⟨c, hc, hbd⟩ := h.2; ⟨c, hc, fun u hu x ↦ hbd u (hsub hu) x⟩⟩

/-- Restriction monotonicity of `IsUnifNegConcaveOn`. -/
theorem IsUnifNegConcaveOn.mono (h : IsUnifNegConcaveOn D₂ φ) (hsub : D₁ ⊆ D₂) :
    IsUnifNegConcaveOn D₁ φ := IsUnifPosConvexOn.mono h hsub

/-- Positive convexity implies positive semidefinite Hessian on `D`. -/
theorem IsPosConvexOn.isPosSemidefHessianOn (h : IsPosConvexOn D φ) : IsPosSemidefHessianOn D φ :=
  fun u hu ↦ (h u hu).posSemidef

/-- Negative concavity implies negative semidefinite Hessian on `D`. -/
theorem IsNegConcaveOn.isNegSemidefHessianOn (h : IsNegConcaveOn D φ) : IsNegSemidefHessianOn D φ :=
  fun u hu ↦ (h u hu).posSemidef

/-- Uniform positive convexity implies pointwise positive convexity on `D`. -/
theorem IsUnifPosConvexOn.isPosConvexOn (h : IsUnifPosConvexOn D φ) : IsPosConvexOn D φ := by
  obtain ⟨hsym, c, hc, hcoerc⟩ := h; intro u hu
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr (hsym u hu))
    fun {x} hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun hv0 ↦ hx (congrArg WithLp.ofLp hv0)
  simpa [v] using (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))).trans_le (hcoerc u hu v)

/-- Uniform negative concavity implies pointwise negative concavity on `D`. -/
theorem IsUnifNegConcaveOn.isNegConcaveOn (h : IsUnifNegConcaveOn D φ) : IsNegConcaveOn D φ :=
  isPosConvexOn_neg_iff.mp (IsUnifPosConvexOn.isPosConvexOn h)

end DefinitenessPredicates

section FirstAndSecondOrder

variable {m : ℕ} {D K : Set (EuclideanSpace ℝ (Fin m))} {φ : EuclideanSpace ℝ (Fin m) → ℝ}

private lemma mem_of_segment_unit (hD_conv : Convex ℝ D) {u v : EuclideanSpace ℝ (Fin m)}
    (hu : u ∈ D) (hv : v ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : v + t • (u - v) ∈ D := by
  rw [show v + t • (u - v) = (1 - t) • v + t • u by module]
  exact hD_conv hv hu (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma hasDerivAt_segment_line (hD_open : IsOpen D) (hφ : DifferentiableOn ℝ φ D)
    {y d : EuclideanSpace ℝ (Fin m)} {t : ℝ} (ht : y + t • d ∈ D) :
    HasDerivAt (fun s : ℝ ↦ φ (y + s • d)) (⟪gradient φ (y + t • d), d⟫_ℝ) t := by
  rw [inner_gradient_left]
  exact ((hφ _ ht).differentiableAt (hD_open.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt t
    (by simpa using ((hasDerivAt_id t).smul_const d).const_add y)

private lemma hasDerivAt_segment_sub_linear (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) {u v : EuclideanSpace ℝ (Fin m)} (hu : u ∈ D) (hv : v ∈ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ φ (v + s • (u - v)) - s * ⟪gradient φ v, u - v⟫_ℝ)
      (⟪gradient φ (v + t • (u - v)) - gradient φ v, u - v⟫_ℝ) t := by
  rw [inner_sub_left]
  exact (hasDerivAt_segment_line hD_open hφ (mem_of_segment_unit hD_conv hu hv ht)).sub
    (by simpa using (hasDerivAt_id t).mul_const ⟪gradient φ v, u - v⟫_ℝ)

private lemma convex_line_preimage (hD_conv : Convex ℝ D) (v u : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ ((fun t : ℝ ↦ v + t • (u - v)) ⁻¹' D) := by
  rw [show (fun t : ℝ ↦ v + t • (u - v)) ⁻¹' D = AffineMap.lineMap v u ⁻¹' D by
    ext t; simp only [mem_preimage, AffineMap.lineMap_apply_module]
    exact iff_of_eq (congrArg (· ∈ D) (by module))]
  exact hD_conv.affine_preimage _

private lemma combo_inner_zero (w u v : EuclideanSpace ℝ (Fin m)) {a b : ℝ} (hab : a + b = 1) :
    a * ⟪w, u - (a • u + b • v)⟫_ℝ + b * ⟪w, v - (a • u + b • v)⟫_ℝ = 0 := by
  rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
    show a • (u - (a • u + b • v)) + b • (v - (a • u + b • v)) = 0 by
      rw [show a = 1 - b by linarith]; module, inner_zero_right]

/-- **First-order tangent-plane characterization of convexity**: a differentiable function on an
open convex domain is convex iff it lies above every supporting tangent hyperplane. -/
theorem convexOn_iff_forall_sub_ge_inner_gradient (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) :
    ConvexOn ℝ D φ ↔ ∀ u ∈ D, ∀ v ∈ D, ⟪gradient φ v, u - v⟫_ℝ ≤ φ u - φ v := by
  refine ⟨fun hconv u hu v hv ↦ ?_, fun hineq ↦ ⟨hD_conv, fun u hu v hv a b ha hb hab ↦ ?_⟩⟩
  · let g : ℝ → ℝ := fun t ↦ φ (v + t • (u - v))
    have hg_conv : ConvexOn ℝ ((fun t : ℝ ↦ v + t • (u - v)) ⁻¹' D) g :=
      ⟨convex_line_preimage hD_conv v u, fun s hs t ht a b ha hb hab ↦ by
        simpa only [g, smul_eq_mul, show v + (a * s + b * t) • (u - v) =
          a • (v + s • (u - v)) + b • (v + t • (u - v)) by
          rw [show a = 1 - b by linarith]; module] using hconv.2 hs ht ha hb hab⟩
    have hd0 : HasDerivAt g (⟪gradient φ v, u - v⟫_ℝ) 0 := by
      simpa [g] using hasDerivAt_segment_line hD_open hφ (y := v) (d := u - v) (t := 0) (by simpa)
    simpa [g, slope_def_field] using
      hg_conv.le_slope_of_hasDerivAt (by simpa) (by simpa) zero_lt_one hd0
  · let z := a • u + b • v
    have hz : z ∈ D := hD_conv hu hv ha hb hab
    have h1 := mul_le_mul_of_nonneg_left (hineq u hu z hz) ha
    have h2 := mul_le_mul_of_nonneg_left (hineq v hv z hz) hb
    have h0 := combo_inner_zero (gradient φ z) u v hab
    have hsum : a * (φ u - φ z) + b * (φ v - φ z) = a * φ u + b * φ v - φ z := by
      calc a * (φ u - φ z) + b * (φ v - φ z) = a * φ u + b * φ v - (a + b) * φ z := by ring
        _ = a * φ u + b * φ v - φ z := by rw [hab, one_mul]
    simp only [smul_eq_mul]; linarith

/-- **First-order tangent-plane characterization of strict convexity**. -/
theorem strictConvexOn_iff_forall_sub_gt_inner_gradient (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) :
    StrictConvexOn ℝ D φ ↔ ∀ u ∈ D, ∀ v ∈ D, u ≠ v → ⟪gradient φ v, u - v⟫_ℝ < φ u - φ v := by
  refine ⟨fun hsc u hu v hv huv ↦ ?_, fun hineq ↦ ⟨hD_conv, fun u hu v hv huv a b ha hb hab ↦ ?_⟩⟩
  · let g : ℝ → ℝ := fun t ↦ φ (v + t • (u - v))
    have hg_sc : StrictConvexOn ℝ ((fun t : ℝ ↦ v + t • (u - v)) ⁻¹' D) g :=
      ⟨convex_line_preimage hD_conv v u, fun s hs t ht hst a b ha hb hab ↦ by
        have hne_vec : v + s • (u - v) ≠ v + t • (u - v) := fun heq ↦
          hst (smul_left_injective ℝ (sub_ne_zero.mpr huv) (add_left_cancel heq))
        simpa only [g, smul_eq_mul, show v + (a * s + b * t) • (u - v) =
          a • (v + s • (u - v)) + b • (v + t • (u - v)) by
          rw [show a = 1 - b by linarith]; module] using hsc.2 hs ht hne_vec ha hb hab⟩
    have hd0 : HasDerivAt g (⟪gradient φ v, u - v⟫_ℝ) 0 := by
      simpa [g] using hasDerivAt_segment_line hD_open hφ (y := v) (d := u - v) (t := 0) (by simpa)
    simpa [g, slope_def_field] using
      hg_sc.lt_slope_of_hasDerivAt (by simpa) (by simpa) zero_lt_one hd0
  · let z := a • u + b • v
    have hz : z ∈ D := hD_conv hu hv ha.le hb.le hab
    have huz : u ≠ z := fun heq ↦ huv (sub_eq_zero.mp ((smul_eq_zero.mp (show b • (u - v) = 0 by
      calc b • (u - v) = u - (a • u + b • v) := by rw [show a = 1 - b by linarith]; module
        _ = 0 := sub_eq_zero.mpr heq)).resolve_left hb.ne'))
    have hvz : v ≠ z := fun heq ↦ huv.symm (sub_eq_zero.mp ((smul_eq_zero.mp
      (show a • (v - u) = 0 by
        calc a • (v - u) = v - (a • u + b • v) := by rw [show b = 1 - a by linarith]; module
          _ = 0 := sub_eq_zero.mpr heq)).resolve_left ha.ne'))
    have h1 := mul_lt_mul_of_pos_left (hineq u hu z hz huz) ha
    have h2 := mul_lt_mul_of_pos_left (hineq v hv z hz hvz) hb
    have h0 := combo_inner_zero (gradient φ z) u v hab
    have hsum : a * (φ u - φ z) + b * (φ v - φ z) = a * φ u + b * φ v - φ z := by
      calc a * (φ u - φ z) + b * (φ v - φ z) = a * φ u + b * φ v - (a + b) * φ z := by ring
        _ = a * φ u + b * φ v - φ z := by rw [hab, one_mul]
    simp only [smul_eq_mul]; linarith

/-- **Strict monotonicity characterization of strict convexity**: a differentiable function on an
open convex domain is strictly convex iff its gradient is strictly monotone. -/
theorem strictConvexOn_iff_inner_gradient_sub_pos (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) :
    StrictConvexOn ℝ D φ ↔
      ∀ u ∈ D, ∀ v ∈ D, u ≠ v → 0 < ⟪gradient φ u - gradient φ v, u - v⟫_ℝ := by
  rw [strictConvexOn_iff_forall_sub_gt_inner_gradient hD_open hD_conv hφ]
  refine ⟨fun hgt u hu v hv huv ↦ ?_, fun hmono u hu v hv huv ↦ ?_⟩
  · have hrel : ⟪gradient φ u - gradient φ v, u - v⟫_ℝ =
        -⟪gradient φ u, v - u⟫_ℝ - ⟪gradient φ v, u - v⟫_ℝ := by
      rw [inner_sub_left, ← inner_neg_right (gradient φ u), neg_sub]
    linarith [hgt u hu v hv huv, hgt v hv u hu huv.symm]
  · let g : ℝ → ℝ := fun t ↦ φ (v + t • (u - v)) - t * ⟪gradient φ v, u - v⟫_ℝ
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (⟪gradient φ (v + t • (u - v)) - gradient φ v, u - v⟫_ℝ) t := fun t ht ↦
      hasDerivAt_segment_sub_linear hD_open hD_conv hφ hu hv ht
    have hg_smono : StrictMonoOn g (Icc (0 : ℝ) 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
        have hzt_ne : v + t • (u - v) ≠ v := fun heq ↦ (sub_ne_zero.mpr huv)
          ((smul_eq_zero.mp (add_left_cancel (heq.trans (add_zero v).symm))).resolve_left ht.1.ne')
        have hpos := hmono _ (mem_of_segment_unit hD_conv hu hv ⟨ht.1.le, ht.2.le⟩) v hv hzt_ne
        rw [add_sub_cancel_left, real_inner_smul_right] at hpos
        exact pos_of_mul_pos_right hpos ht.1.le
    have h01 := hg_smono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    dsimp only [g] at h01
    simp only [zero_smul, add_zero, zero_mul, sub_zero, one_smul, add_sub_cancel, one_mul] at h01
    linarith

/-- Strict convexity of differentiable `φ` on open convex `D` implies `gradient φ` is injective. -/
theorem injOn_gradient_of_strictConvexOn (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ) : Set.InjOn (gradient φ) D := by
  intro u hu v hv heq; by_contra huv
  have hpos := (strictConvexOn_iff_inner_gradient_sub_pos hD_open hD_conv hφ).mp hsc u hu v hv huv
  simp [heq] at hpos

/-- Strict convexity of differentiable `φ` on open convex `D` gives a bijection onto
`gradient φ '' D`. -/
theorem bijOn_gradient_image_of_strictConvexOn (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D) (hsc : StrictConvexOn ℝ D φ) :
    Set.BijOn (gradient φ) D (gradient φ '' D) :=
  (injOn_gradient_of_strictConvexOn hD_open hD_conv hφ hsc).bijOn_image

private lemma le_of_locally_monotone_unit {ψ : ℝ → ℝ}
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ MonotoneOn ψ V) :
    ψ 0 ≤ ψ 1 := by
  choose V hV_open htV hV_mono using fun p : Icc (0 : ℝ) 1 ↦ hloc p.1 p.2
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hV_open
    (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, htV ⟨t, ht⟩⟩)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  have hstep : ∀ k : ℕ, k ≤ N + 1 → ψ 0 ≤ ψ ((k : ℝ) / ((N : ℝ) + 1)) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hkN : k ≤ N := Nat.le_of_succ_le_succ hk
      have h0 : 0 < (N : ℝ) + 1 := by positivity
      obtain ⟨idx, hball⟩ := hleb ((k : ℝ) / ((N : ℝ) + 1))
        ⟨div_nonneg (Nat.cast_nonneg k) h0.le,
          (div_le_one h0).mpr (by exact_mod_cast (Nat.le_succ_of_le hkN))⟩
      have hdist : dist (((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) ((k : ℝ) / ((N : ℝ) + 1)) < δ := by
        rw [Real.dist_eq, show (((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) - (k : ℝ) / ((N : ℝ) + 1) =
          1 / ((N : ℝ) + 1) by push_cast; ring, abs_of_pos (one_div_pos.mpr h0)]; exact hN
      exact (ih (Nat.le_succ_of_le hkN)).trans (hV_mono idx (hball (Metric.mem_ball_self hδ_pos))
        (hball hdist) ((div_le_div_iff_of_pos_right h0).mpr (by exact_mod_cast Nat.le_succ k)))
  have h1 := hstep (N + 1) le_rfl
  rwa [Nat.cast_add, Nat.cast_one, div_self (by positivity)] at h1

private lemma lt_of_locally_strictMono_unit {ψ : ℝ → ℝ}
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ StrictMonoOn ψ V) :
    ψ 0 < ψ 1 := by
  obtain ⟨V₀, hV₀_open, h0V₀, hV₀_smono⟩ := hloc 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV₀_open 0 h0V₀
  let a : ℝ := min (1 / 2) (ε / 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (half_pos hε_pos)
  have ha_lt1 : a < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have haV₀ : a ∈ V₀ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hε_pos))
  have ha1 : ψ a ≤ ψ 1 := by
    have hunit := le_of_locally_monotone_unit (ψ := fun s ↦ ψ (a + s * (1 - a))) fun s hs ↦ by
      have hmem : a + s * (1 - a) ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
      obtain ⟨V, hV_open, htV, hV_sm⟩ := hloc (a + s * (1 - a)) hmem
      exact ⟨(fun r : ℝ ↦ a + r * (1 - a)) ⁻¹' V, hV_open.preimage (by fun_prop), htV,
        fun r₁ hr₁ r₂ hr₂ hr ↦ hV_sm.monotoneOn hr₁ hr₂ (by nlinarith)⟩
    simpa using hunit
  exact (hV₀_smono h0V₀ haV₀ ha_pos).trans_le ha1

/-- **Local-to-global convexity** on an open convex domain `D` for differentiable `φ`. -/
theorem convexOn_of_locally_convexOn (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D)
    (hloc : ∀ u ∈ D, ∃ U, IsOpen U ∧ Convex ℝ U ∧ u ∈ U ∧ U ⊆ D ∧ ConvexOn ℝ U φ) :
    ConvexOn ℝ D φ := by
  -- Step 1: Propagate local gradient monotonicity along every segment in `D`.
  have hmono_grad : ∀ u ∈ D, ∀ v ∈ D, 0 ≤ ⟪gradient φ u - gradient φ v, u - v⟫_ℝ := by
    intro u hu v hv
    let ψ : ℝ → ℝ := fun t ↦ ⟪gradient φ (v + t • (u - v)), u - v⟫_ℝ
    have h01 : ψ 0 ≤ ψ 1 := le_of_locally_monotone_unit fun t ht ↦ by
      obtain ⟨U, hU_open, hU_conv, htU, hUD, hU_phi⟩ :=
        hloc _ (mem_of_segment_unit hD_conv hu hv ht)
      refine ⟨(fun s : ℝ ↦ v + s • (u - v)) ⁻¹' U, hU_open.preimage (by fun_prop), htU,
        fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ ?_⟩
      rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
      · exact le_rfl
      · have hineqU := (convexOn_iff_forall_sub_ge_inner_gradient hU_open hU_conv
          (hφ.mono hUD)).mp hU_phi
        have hadd : 0 ≤ -⟪gradient φ (v + s₂ • (u - v)),
            (v + s₁ • (u - v)) - (v + s₂ • (u - v))⟫_ℝ -
            ⟪gradient φ (v + s₁ • (u - v)),
            (v + s₂ • (u - v)) - (v + s₁ • (u - v))⟫_ℝ := by
          linarith [hineqU _ hs₂ _ hs₁, hineqU _ hs₁ _ hs₂]
        rw [show (v + s₁ • (u - v)) - (v + s₂ • (u - v)) = (-(s₂ - s₁)) • (u - v) by module,
          show (v + s₂ • (u - v)) - (v + s₁ • (u - v)) = (s₂ - s₁) • (u - v) by module,
          real_inner_smul_right, real_inner_smul_right] at hadd
        have hmul : 0 ≤ (s₂ - s₁) * (ψ s₂ - ψ s₁) := by dsimp [ψ]; linarith
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hlt))
    simpa [ψ, inner_sub_left, sub_nonneg] using h01
  -- Step 2: Integrate global gradient monotonicity via the first-order tangent-plane criterion.
  rw [convexOn_iff_forall_sub_ge_inner_gradient hD_open hD_conv hφ]
  intro u hu v hv
  let g : ℝ → ℝ := fun t ↦ φ (v + t • (u - v)) - t * ⟪gradient φ v, u - v⟫_ℝ
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (⟪gradient φ (v + t • (u - v)) - gradient φ v, u - v⟫_ℝ) t := fun t ht ↦
    hasDerivAt_segment_sub_linear hD_open hD_conv hφ hu hv ht
  have hg_mono : MonotoneOn g (Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
        have hnn := hmono_grad _ (mem_of_segment_unit hD_conv hu hv ⟨ht.1.le, ht.2.le⟩) v hv
        rw [add_sub_cancel_left, real_inner_smul_right] at hnn
        exact nonneg_of_mul_nonneg_right hnn ht.1
  have h01 := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [g] at h01
  simp only [zero_smul, add_zero, zero_mul, sub_zero, one_smul, add_sub_cancel, one_mul] at h01
  linarith

/-- **Local-to-global strict convexity** on an open convex domain `D` for differentiable `φ`. -/
theorem strictConvexOn_of_locally_strictConvexOn (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : DifferentiableOn ℝ φ D)
    (hloc : ∀ u ∈ D, ∃ U, IsOpen U ∧ Convex ℝ U ∧ u ∈ U ∧ U ⊆ D ∧ StrictConvexOn ℝ U φ) :
    StrictConvexOn ℝ D φ := by
  rw [strictConvexOn_iff_inner_gradient_sub_pos hD_open hD_conv hφ]
  intro u hu v hv huv
  let ψ : ℝ → ℝ := fun t ↦ ⟪gradient φ (v + t • (u - v)), u - v⟫_ℝ
  have h01 : ψ 0 < ψ 1 := lt_of_locally_strictMono_unit fun t ht ↦ by
    obtain ⟨U, hU_open, hU_conv, htU, hUD, hU_phi⟩ :=
      hloc _ (mem_of_segment_unit hD_conv hu hv ht)
    refine ⟨(fun s : ℝ ↦ v + s • (u - v)) ⁻¹' U, hU_open.preimage (by fun_prop), htU,
      fun s₁ hs₁ s₂ hs₂ hlt ↦ ?_⟩
    have hne : v + s₂ • (u - v) ≠ v + s₁ • (u - v) := fun heq ↦
      hlt.ne' (smul_left_injective ℝ (sub_ne_zero.mpr huv) (add_left_cancel heq))
    have hpos := (strictConvexOn_iff_inner_gradient_sub_pos hU_open hU_conv
      (hφ.mono hUD)).mp hU_phi _ hs₂ _ hs₁ hne
    rw [show (v + s₂ • (u - v)) - (v + s₁ • (u - v)) = (s₂ - s₁) • (u - v) by module,
      real_inner_smul_right, inner_sub_left] at hpos
    exact sub_pos.mp (pos_of_mul_pos_right hpos (sub_pos.mpr hlt).le)
  simpa [ψ, inner_sub_left, sub_pos] using h01

private lemma exists_pos_coercive_matrix_on_compact {A : EuclideanSpace ℝ (Fin m) →
    Matrix (Fin m) (Fin m) ℝ} (hK : IsCompact K) (hA_cont : ContinuousOn A K)
    (hA_pos : ∀ u ∈ K, (A u).PosDef) :
    ∃ c > 0, ∀ u ∈ K, ∀ x : EuclideanSpace ℝ (Fin m),
      c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (A u *ᵥ x.ofLp) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ hu ↦ False.elim hu⟩
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin m)) with _ | _
  · exact ⟨1, one_pos, fun _ _ x ↦ by rw [Subsingleton.elim x 0]; simp⟩
  have hSne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin m))
    exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩
  let Φ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun p ↦ p.2.ofLp ⬝ᵥ (A p.1 *ᵥ p.2.ofLp)
  have hB : Continuous (fun q : Matrix (Fin m) (Fin m) ℝ × EuclideanSpace ℝ (Fin m) ↦
      q.2.ofLp ⬝ᵥ (q.1 *ᵥ q.2.ofLp)) :=
    ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_snd).dotProduct
      (continuous_fst.matrix_mulVec
        ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_snd))
  have hΦ_cont : ContinuousOn Φ (K ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    hB.comp_continuousOn ((hA_cont.comp continuousOn_fst
      (mapsTo_fst_prod (s := K) (t := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1))).prodMk
      continuousOn_snd)
  obtain ⟨⟨u₀, v₀⟩, ⟨hu₀, hv₀⟩, hmin⟩ :=
    (hK.prod (isCompact_sphere 0 1)).exists_isMinOn (hKne.prod hSne) hΦ_cont
  have hv₀_ne : v₀.ofLp ≠ 0 := fun h0 ↦ by
    have hv0_eq : v₀ = 0 := by ext i; exact congrFun h0 i
    simp [hv0_eq] at hv₀
  refine ⟨Φ (u₀, v₀), by simpa [Φ] using (hA_pos u₀ hu₀).dotProduct_mulVec_pos hv₀_ne,
    fun u hu x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h : Φ (u₀, v₀) ≤ Φ (u, ‖x‖⁻¹ • x) :=
      hmin ⟨hu, by simp [norm_smul, inv_mul_cancel₀ hnx.ne']⟩
    rw [show Φ (u, ‖x‖⁻¹ • x) = (‖x‖ ^ 2)⁻¹ * (x.ofLp ⬝ᵥ (A u *ᵥ x.ofLp)) by
      simp only [Φ, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]; ring] at h
    have hnx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
    exact (mul_le_mul_of_nonneg_right h hnx2.le).trans_eq (by field_simp [hnx2.ne'])

/-- Pointwise positive convexity with continuous Hessian matrices on `D` implies uniform positive
convexity on every compact subset `K ⊆ D`. -/
theorem isUnifPosConvexOn_on_compact (hpos : IsPosConvexOn D φ)
    (hcont : ContinuousOn (hessianMat φ) D) (hK : IsCompact K) (hKD : K ⊆ D) :
    IsUnifPosConvexOn K φ :=
  ⟨fun u hu ↦ Matrix.isHermitian_iff_isSymm.mp (hpos u (hKD hu)).isHermitian,
    exists_pos_coercive_matrix_on_compact hK (hcont.mono hKD) (fun u hu ↦ hpos u (hKD hu))⟩

/-- $C^2$ specialization of `isUnifPosConvexOn_on_compact` on an open set `D`. -/
theorem isUnifPosConvexOn_on_compact_of_contDiffOn (hD : IsOpen D) (hφ : ContDiffOn ℝ 2 φ D)
    (hpos : IsPosConvexOn D φ) (hK : IsCompact K) (hKD : K ⊆ D) : IsUnifPosConvexOn K φ :=
  isUnifPosConvexOn_on_compact hpos (continuousOn_hessianMat hD hφ) hK hKD

/-- Pointwise positive convexity with continuous Hessian matrices on `D` implies positive
definiteness and uniform coercivity of `(hessianMat φ u)⁻¹` on every compact subset `K ⊆ D`. -/
theorem exists_inv_hessianMat_coercive_on_compact (hpos : IsPosConvexOn D φ)
    (hcont : ContinuousOn (hessianMat φ) D) (hK : IsCompact K) (hKD : K ⊆ D) :
    (∀ u ∈ K, ((hessianMat φ u)⁻¹).PosDef) ∧
      ∃ c > 0, ∀ u ∈ K, ∀ x : EuclideanSpace ℝ (Fin m),
        c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ ((hessianMat φ u)⁻¹ *ᵥ x.ofLp) := by
  have hinv_pos : ∀ u ∈ K, ((hessianMat φ u)⁻¹).PosDef := fun u hu ↦ (hpos u (hKD hu)).inv
  have hinv_cont : ContinuousOn (fun u ↦ (hessianMat φ u)⁻¹) K := fun u hu ↦ by
    have hcat_inv : ContinuousAt Ring.inverse (hessianMat φ u).det := by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hpos u (hKD hu)).det_pos.ne'
    exact (continuousAt_matrix_inv (hessianMat φ u) hcat_inv).comp_continuousWithinAt
      ((hcont.mono hKD) u hu)
  exact ⟨hinv_pos, exists_pos_coercive_matrix_on_compact hK hinv_cont hinv_pos⟩

/-- $C^2$ specialization of `exists_inv_hessianMat_coercive_on_compact` on an open set `D`. -/
theorem exists_inv_hessianMat_coercive_on_compact_of_contDiffOn (hD : IsOpen D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ) (hK : IsCompact K) (hKD : K ⊆ D) :
    (∀ u ∈ K, ((hessianMat φ u)⁻¹).PosDef) ∧
      ∃ c > 0, ∀ u ∈ K, ∀ x : EuclideanSpace ℝ (Fin m),
        c * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ ((hessianMat φ u)⁻¹ *ᵥ x.ofLp) :=
  exists_inv_hessianMat_coercive_on_compact hpos (continuousOn_hessianMat hD hφ) hK hKD

/-- **Second-order characterization of convexity**: on open convex `D`, $C^2$ `φ` is convex iff
`IsPosSemidefHessianOn D φ`. -/
theorem convexOn_iff_isPosSemidefHessianOn (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) : ConvexOn ℝ D φ ↔ IsPosSemidefHessianOn D φ := by
  refine ⟨fun hconv u hu ↦ ?_, fun hpsd ↦ ?_⟩
  · -- Step 1: Differentiate the first directional derivative along line segments to get PSD.
    have hφ_at : ContDiffAt ℝ 2 φ u := hφ.contDiffAt (hD_open.mem_nhds hu)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (hessianMat_isSymm hφ_at)) fun x ↦ ?_
    let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
    suffices hnn : 0 ≤ fderiv ℝ (fderiv ℝ φ) u v v by
      simpa [v, fderiv_fderiv_eq_dotProduct_hessianMat] using hnn
    obtain ⟨ε, hε_pos, hball⟩ :=
      Metric.isOpen_iff.mp (hD_open.preimage (by fun_prop : Continuous fun t : ℝ ↦ u + t • v))
        0 (by simpa)
    have hIoo : Ioo (-ε) ε ⊆ (fun t : ℝ ↦ u + t • v) ⁻¹' D := fun t ht ↦
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
    let g : ℝ → ℝ := fun t ↦ φ (u + t • v)
    have hg_conv : ConvexOn ℝ (Ioo (-ε) ε) g := ⟨convex_Ioo (-ε) ε,
      fun s hs t ht a b ha hb hab ↦ by
        simpa only [g, smul_eq_mul, show u + (a * s + b * t) • v =
          a • (u + s • v) + b • (u + t • v) by
          rw [show a = 1 - b by linarith]; module] using
          hconv.2 (hIoo hs) (hIoo ht) ha hb hab⟩
    have hg_deriv : ∀ t ∈ Ioo (-ε) ε, HasDerivAt g (fderiv ℝ φ (u + t • v) v) t := fun t ht ↦ by
      rw [← inner_gradient_left]
      exact hasDerivAt_segment_line hD_open (hφ.differentiableOn two_ne_zero) (hIoo ht)
    have hg'_mono := hg_conv.monotoneOn_deriv fun t ht ↦ (hg_deriv t ht).differentiableAt
    have hdf2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) u) (u + (0 : ℝ) • v) := by
      simpa using ((hφ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero).hasFDerivAt
    have hg'' : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (u + t • v) v)
        (fderiv ℝ (fderiv ℝ φ) u v v) 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ u + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
      simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt
        0 (hdf2.comp_hasDerivAt 0 hlin)
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      hg''.hasDerivWithinAt) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_lt_nhds hε_pos] with t ht (ht0 : 0 < t)
    have hle : fderiv ℝ φ (u + (0 : ℝ) • v) v ≤ fderiv ℝ φ (u + t • v) v := by
      rw [← (hg_deriv 0 ⟨by linarith, hε_pos⟩).deriv, ← (hg_deriv t ⟨by linarith, ht⟩).deriv]
      exact hg'_mono ⟨by linarith, hε_pos⟩ ⟨by linarith, ht⟩ ht0.le
    rw [slope_def_field, sub_zero]; exact div_nonneg (sub_nonneg.mpr hle) ht0.le
  · -- Step 2: Apply the integral Taylor remainder bound with c = 0.
    rw [convexOn_iff_forall_sub_ge_inner_gradient hD_open hD_conv (hφ.differentiableOn two_ne_zero)]
    intro u hu v hv
    have hrem := _root_.Convex.quadratic_le_taylorRemainder_of_convex hD_open hφ hD_conv Subset.rfl
      (c := 0) (fun z hz w ↦ by
        rw [zero_mul, fderiv_fderiv_eq_dotProduct_hessianMat]
        simpa using (hpsd z hz).dotProduct_mulVec_nonneg w.ofLp) hu hv
    rw [_root_.Convex.taylorRemainder_def, ← inner_gradient_left] at hrem; linarith

/-- **Second-order characterization of concavity**: on open convex `D`, $C^2$ `φ` is concave iff
`IsNegSemidefHessianOn D φ`. -/
theorem concaveOn_iff_isNegSemidefHessianOn (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) : ConcaveOn ℝ D φ ↔ IsNegSemidefHessianOn D φ := by
  have hφ_neg : ContDiffOn ℝ 2 (-φ) D := hφ.neg
  rw [← neg_convexOn_iff, convexOn_iff_isPosSemidefHessianOn hD_open hD_conv hφ_neg,
    isNegSemidefHessianOn_iff_isPosSemidefHessianOn_neg]

/-- Pointwise positive-definite Hessian (`IsPosConvexOn`) implies strict convexity on open convex
`D` for $C^2$ `φ`. -/
theorem strictConvexOn_of_isPosConvexOn (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hpos : IsPosConvexOn D φ) : StrictConvexOn ℝ D φ := by
  refine _root_.Convex.strictConvexOn_of_hessian_pos hD_open hD_conv hφ fun z hz v hv ↦ ?_
  rw [fderiv_fderiv_eq_dotProduct_hessianMat]
  have hv_lp : v.ofLp ≠ 0 := fun h0 ↦ hv (by ext i; exact congrFun h0 i)
  simpa using (hpos z hz).dotProduct_mulVec_pos hv_lp

/-- Pointwise negative-definite Hessian (`IsNegConcaveOn`) implies strict concavity on open convex
`D` for $C^2$ `φ`. -/
theorem strictConcaveOn_of_isNegConcaveOn (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hφ : ContDiffOn ℝ 2 φ D) (hneg : IsNegConcaveOn D φ) : StrictConcaveOn ℝ D φ := by
  rw [← neg_strictConvexOn_iff]
  exact strictConvexOn_of_isPosConvexOn hD_open hD_conv hφ.neg
    (isNegConcaveOn_iff_isPosConvexOn_neg.mp hneg)

/-- The smooth quartic potential `u ↦ (u 0) ^ 4` on `EuclideanSpace ℝ (Fin 1)`. -/
def quarticCounterexample (u : EuclideanSpace ℝ (Fin 1)) : ℝ := (u.ofLp 0) ^ 4

/-- Coordinate evaluation of `quarticCounterexample`. -/
theorem quarticCounterexample_apply (u : EuclideanSpace ℝ (Fin 1)) :
    quarticCounterexample u = (u.ofLp 0) ^ 4 := by rw [quarticCounterexample]

/-- Definitional function equality for `quarticCounterexample`. -/
theorem quarticCounterexample_def :
    quarticCounterexample = fun u : EuclideanSpace ℝ (Fin 1) ↦ (u.ofLp 0) ^ 4 :=
  funext quarticCounterexample_apply

/-- `quarticCounterexample` is $C^\infty$ and strictly convex on `Set.univ`, yet its Hessian at `0`
vanishes so it is not positive convex on `Set.univ`. -/
theorem quarticCounterexample_strictConvexOn_not_isPosConvexOn :
    ContDiff ℝ ⊤ quarticCounterexample ∧ StrictConvexOn ℝ Set.univ quarticCounterexample ∧
      hessianMat quarticCounterexample 0 = 0 ∧ ¬ IsPosConvexOn Set.univ quarticCounterexample := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hq_eq : quarticCounterexample = (fun s : ℝ ↦ s ^ 4) ∘ p0 := by
    ext u; rw [quarticCounterexample_apply]; rfl
  -- Step 1: Smoothness and strict convexity via the one-dimensional projection `p0`.
  have hsmooth : ContDiff ℝ ⊤ quarticCounterexample := by rw [hq_eq]; exact p0.contDiff.pow 4
  have h1d_sc : StrictConvexOn ℝ Set.univ (fun s : ℝ ↦ s ^ 4) := by
    refine StrictMono.strictConvexOn_univ_of_deriv (continuous_pow 4) ?_
    rw [show deriv (fun s : ℝ ↦ s ^ 4) = fun t : ℝ ↦ 4 * t ^ 3 from
      funext fun t ↦ (by simpa using hasDerivAt_pow 4 t : HasDerivAt _ (4 * t ^ 3) t).deriv]
    exact fun _ _ hst ↦ by linarith [Odd.strictMono_pow (by decide : Odd 3) hst]
  have hsc : StrictConvexOn ℝ Set.univ quarticCounterexample := ⟨convex_univ,
    fun u _ v _ huv a b ha hb hab ↦ by
      have hp_ne : p0 u ≠ p0 v := fun heq ↦ huv (by ext i; fin_cases i; exact heq)
      simpa only [hq_eq, Function.comp_apply, map_add, map_smul, smul_eq_mul] using
        h1d_sc.2 (mem_univ _) (mem_univ _) hp_ne ha hb hab⟩
  -- Step 2: Vanishing of the second derivative and Hessian at `0`.
  have hfderiv1 : ∀ u : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ quarticCounterexample u = ((4 : ℝ) * (p0 u) ^ 3) • p0 := fun u ↦ by
    have hd : HasFDerivAt quarticCounterexample (((4 : ℝ) * (p0 u) ^ 3) • p0) u := by
      rw [hq_eq]
      exact (by simpa using hasDerivAt_pow 4 (p0 u) :
        HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * (p0 u) ^ 3) (p0 u)).comp_hasFDerivAt u p0.hasFDerivAt
    exact hd.fderiv
  have hfderiv2_zero : fderiv ℝ (fderiv ℝ quarticCounterexample) 0 = 0 := by
    rw [funext hfderiv1]
    have hp3 : HasFDerivAt ((fun s : ℝ ↦ s ^ 3) ∘ p0) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
      have h0 : HasDerivAt (fun s : ℝ ↦ s ^ 3) 0 (p0 0) := by
        simpa using hasDerivAt_pow 3 (p0 (0 : EuclideanSpace ℝ (Fin 1)))
      simpa using h0.comp_hasFDerivAt 0 p0.hasFDerivAt
    exact ((hp3.const_mul (4 : ℝ)).smul_const p0).fderiv.trans (by ext v w; simp)
  have hhess0 : hessianMat quarticCounterexample 0 = 0 := by
    ext i j; simp [hessianMat_apply, hfderiv2_zero]
  refine ⟨hsmooth, hsc, hhess0, fun hpos ↦ ?_⟩
  have hdiag := (hpos 0 (mem_univ 0)).diag_pos (i := (0 : Fin 1))
  rw [hhess0] at hdiag; simp at hdiag

end FirstAndSecondOrder

end Convex

end PaperLib
