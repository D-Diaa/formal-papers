/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Kahler.Submanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import PaperLib.Geometry.Complex.KahlerHessian
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Geometry.Manifold.Riemannian.Adjoint
import TauCeti.Geometry.Manifold.VectorBundle.Hom

/-!
# Tangential and Normal Kähler Operators for Smooth Isometric Immersions

Pointwise and bundle-smooth theory of the tangential and normal Kähler operators associated with a
smooth isometric immersion `φ : M → N` into a Riemannian–Hermitian or Kähler manifold `(N, g, J_N)`:

1. **Tangential and normal Kähler decomposition**:
   `P_x = (dφ_x)† ∘ J_N ∘ dφ_x`, `F_x = ⊥_x ∘ J_N ∘ dφ_x`, `t_x = (dφ_x)† ∘ J_N ∘ ⊥_x`, and
   `f_x = ⊥_x ∘ J_N ∘ ⊥_x`, together with their orthogonal decomposition identities,
   skew-adjointness, adjoint relation `⟪F_x X, ξ⟫ = -⟪X, t_x ξ⟫`, and `P_x² + t_x ∘ F_x = -I`.
2. **Spectral, parity, and smoothness properties of `P`**:
   self-adjointness and nonpositivity of `P_x²`, eigenvalue range `[0, 1]` for `-P_x²`,
   Pythagorean relation `‖P_x X‖² + ‖F_x X‖² = ‖X‖²`, `(ker P_x)ᗮ = range P_x`, even dimension
   of every positive eigenspace `ker(P_x² + μ I)` and even rank of `P_x`, and `C^∞` smoothness of
   `P`, `P²`, and `‖P‖²_HS`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.KahlerSubmanifold.tangentialKahlerOp`, `PaperLib.KahlerSubmanifold.normalKahlerOp`,
  `PaperLib.KahlerSubmanifold.normalTangentialKahlerOp`,
  `PaperLib.KahlerSubmanifold.normalEndoKahlerOp`,
  `PaperLib.KahlerSubmanifold.tangentialKahlerSqNorm`: the tangential endomorphism `P_x`, normal
  bundle map `F_x`, normal-to-tangential map `t_x`, normal endomorphism `f_x`, and squared
  Hilbert–Schmidt norm `‖P_x‖²`.
- `PaperLib.KahlerSubmanifold.mfderiv_tangentialKahlerOp_add_normalKahlerOp`,
  `PaperLib.KahlerSubmanifold.J_apply_eq_mfderiv_normalTangential_add_normalEndo`,
  `PaperLib.KahlerSubmanifold.tangentialKahlerOp_sq_add_normalTangential_normalKahler`: orthogonal
  decomposition identities and skew-adjointness relations.
- `PaperLib.KahlerSubmanifold.norm_sq_tangentialKahlerOp_add_normalKahlerOp`,
  `PaperLib.KahlerSubmanifold.eigenvalue_neg_tangentialKahlerOp_sq_mem_Icc`,
  `PaperLib.KahlerSubmanifold.orthogonal_ker_tangentialKahlerOp`,
  `PaperLib.KahlerSubmanifold.even_finrank_eigenspace_tangentialKahlerOp_sq`,
  `PaperLib.KahlerSubmanifold.even_finrank_range_tangentialKahlerOp`,
  `PaperLib.KahlerSubmanifold.contMDiff_tangentialKahlerOp`,
  `PaperLib.KahlerSubmanifold.contMDiff_tangentialKahlerOp_sq`,
  `PaperLib.KahlerSubmanifold.contMDiff_tangentialKahlerSqNorm`: spectral, kernel, parity, and
  smoothness properties of `P`.
-/

public section

open Bundle FiberBundle Function Manifold Module Set TauCeti TauCeti.Manifold
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace PaperLib.KahlerSubmanifold

/-! ### 1. Tangential and normal Kähler operators -/

section TangentialNormalOps

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- The **tangential Kähler endomorphism**
`P_x := (dφ_x)† ∘ J_N(φ x) ∘ dφ_x : T_x M →L[ℝ] T_x M`. -/
def tangentialKahlerOp (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M) :
    TangentSpace I_M x →L[ℝ] TangentSpace I_M x :=
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let _ : CompleteSpace (TangentSpace I_M x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  let _ : CompleteSpace (TangentSpace I_N (φ x)) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_N (φ x))
  ((mfderiv I_M I_N φ x).adjoint).comp
    ((J_N.toEndomorphism (φ x)).comp (mfderiv I_M I_N φ x))

/-- The **normal Kähler operator**
`F_x := (dφ_x(T_x M))ᗮ.starProjection ∘ J_N(φ x) ∘ dφ_x : T_x M →L[ℝ] T_{φ x} N`. -/
def normalKahlerOp (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M) :
    TangentSpace I_M x →L[ℝ] TangentSpace I_N (φ x) :=
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  ((LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection).comp
    ((J_N.toEndomorphism (φ x)).comp (mfderiv I_M I_N φ x))

/-- The **normal-to-tangential Kähler operator**
`t_x := (dφ_x)† ∘ J_N(φ x) ∘ (dφ_x(T_x M))ᗮ.starProjection : T_{φ x} N →L[ℝ] T_x M`. -/
def normalTangentialKahlerOp (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M) :
    TangentSpace I_N (φ x) →L[ℝ] TangentSpace I_M x :=
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let _ : CompleteSpace (TangentSpace I_M x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  let _ : CompleteSpace (TangentSpace I_N (φ x)) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_N (φ x))
  ((mfderiv I_M I_N φ x).adjoint).comp
    ((J_N.toEndomorphism (φ x)).comp
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection)

/-- The **normal Kähler endomorphism**
`f_x := ⊥_x ∘ J_N(φ x) ∘ ⊥_x : T_{φ x} N →L[ℝ] T_{φ x} N`, where
`⊥_x = (dφ_x(T_x M))ᗮ.starProjection`. -/
def normalEndoKahlerOp (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M) :
    TangentSpace I_N (φ x) →L[ℝ] TangentSpace I_N (φ x) :=
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  ((LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection).comp
    ((J_N.toEndomorphism (φ x)).comp
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection)

/-- The **squared Hilbert–Schmidt norm** `‖P_x‖²_HS` of the tangential Kähler operator. -/
def tangentialKahlerSqNorm (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M) : ℝ :=
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let _ : CompleteSpace (TangentSpace I_M x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
  (tangentialKahlerOp I_M J_N φ x).hilbertSchmidtNorm ^ 2

variable {I_M}

/-- Definitional expansion of `tangentialKahlerOp`. -/
theorem tangentialKahlerOp_def (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M)
    [CompleteSpace (TangentSpace I_M x)] [CompleteSpace (TangentSpace I_N (φ x))] :
    tangentialKahlerOp I_M J_N φ x =
      ((mfderiv I_M I_N φ x).adjoint).comp
        ((J_N.toEndomorphism (φ x)).comp (mfderiv I_M I_N φ x)) := by
  rfl

/-- Pointwise evaluation of `tangentialKahlerOp`. -/
theorem tangentialKahlerOp_apply (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M)
    [CompleteSpace (TangentSpace I_M x)] [CompleteSpace (TangentSpace I_N (φ x))]
    (X : TangentSpace I_M x) :
    tangentialKahlerOp I_M J_N φ x X =
      (mfderiv I_M I_N φ x).adjoint (J_N (φ x) (mfderiv I_M I_N φ x X)) := by
  rfl

omit [IsManifold I_M 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] in
/-- Definitional expansion of `normalKahlerOp`. -/
theorem normalKahlerOp_def (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M) :
    normalKahlerOp I_M J_N φ x =
      let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
        VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
      ((LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection).comp
        ((J_N.toEndomorphism (φ x)).comp (mfderiv I_M I_N φ x)) := by
  rfl

omit [IsManifold I_M 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] in
/-- Pointwise evaluation of `normalKahlerOp`. -/
theorem normalKahlerOp_apply (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M)
    (X : TangentSpace I_M x) :
    normalKahlerOp I_M J_N φ x X =
      let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
        VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
        (J_N (φ x) (mfderiv I_M I_N φ x X)) := by
  rfl

/-- Definitional expansion of `normalTangentialKahlerOp`. -/
theorem normalTangentialKahlerOp_def (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N)
    (x : M) [FiniteDimensional ℝ (TangentSpace I_M x)]
    [CompleteSpace (TangentSpace I_M x)] [CompleteSpace (TangentSpace I_N (φ x))] :
    normalTangentialKahlerOp I_M J_N φ x =
      ((mfderiv I_M I_N φ x).adjoint).comp
        ((J_N.toEndomorphism (φ x)).comp
          (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection) := by
  rfl

/-- Pointwise evaluation of `normalTangentialKahlerOp`. -/
theorem normalTangentialKahlerOp_apply (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N)
    (x : M) [FiniteDimensional ℝ (TangentSpace I_M x)]
    [CompleteSpace (TangentSpace I_M x)] [CompleteSpace (TangentSpace I_N (φ x))]
    (ξ : TangentSpace I_N (φ x)) :
    normalTangentialKahlerOp I_M J_N φ x ξ =
      (mfderiv I_M I_N φ x).adjoint
        (J_N (φ x) ((LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection ξ)) := by
  rfl

omit [IsManifold I_M 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] in
/-- Definitional expansion of `normalEndoKahlerOp`. -/
theorem normalEndoKahlerOp_def (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M) :
    normalEndoKahlerOp I_M J_N φ x =
      let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
        VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
      ((LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection).comp
        ((J_N.toEndomorphism (φ x)).comp
          (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection) := by
  rfl

omit [IsManifold I_M 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] in
/-- Pointwise evaluation of `normalEndoKahlerOp`. -/
theorem normalEndoKahlerOp_apply (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M)
    (ξ : TangentSpace I_N (φ x)) :
    normalEndoKahlerOp I_M J_N φ x ξ =
      let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
        VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection
        (J_N (φ x)
          ((LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection ξ)) := by
  rfl

/-- Definitional expansion of `tangentialKahlerSqNorm`. -/
theorem tangentialKahlerSqNorm_def (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M)
    [CompleteSpace (TangentSpace I_M x)] :
    tangentialKahlerSqNorm I_M J_N φ x =
      (tangentialKahlerOp I_M J_N φ x).hilbertSchmidtNorm ^ 2 := by
  rfl

/-- Orthonormal-basis expansion of `tangentialKahlerSqNorm`. -/
theorem tangentialKahlerSqNorm_eq_sum_orthonormalBasis (J_N : SmoothAlmostComplexStructure I_N N)
    (φ : M → N) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I_M x)) :
    tangentialKahlerSqNorm I_M J_N φ x =
      ∑ i, ‖tangentialKahlerOp I_M J_N φ x (b i)‖ ^ 2 := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let _ : CompleteSpace (TangentSpace I_M x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
  rw [tangentialKahlerSqNorm_def]
  exact TauCeti.Manifold.sq_hilbertSchmidtNorm_eq_sum_norm_sq
    (tangentialKahlerOp I_M J_N φ x) b

/-- Nonnegativity of `tangentialKahlerSqNorm`. -/
theorem tangentialKahlerSqNorm_nonneg (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N)
    (x : M) : 0 ≤ tangentialKahlerSqNorm I_M J_N φ x := by
  rw [tangentialKahlerSqNorm_eq_sum_orthonormalBasis J_N φ x
    (stdOrthonormalBasis ℝ (TangentSpace I_M x))]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [IsManifold I_M 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] in
/-- Normal values of `normalKahlerOp`. -/
theorem normalKahlerOp_mem_orthogonal (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N)
    (x : M) (X : TangentSpace I_M x) :
    normalKahlerOp I_M J_N φ x X ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ := by
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  rw [normalKahlerOp_apply]
  exact Submodule.starProjection_apply_mem _ _

omit [IsManifold I_M 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] in
/-- `normalKahlerOp` is orthogonal to `dφ_x(T_x M)`. -/
@[simp]
theorem inner_normalKahlerOp_mfderiv_eq_zero (J_N : SmoothAlmostComplexStructure I_N N)
    (φ : M → N) (x : M) (X Y : TangentSpace I_M x) :
    inner ℝ (normalKahlerOp I_M J_N φ x X) (mfderiv I_M I_N φ x Y) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ Y)
    (normalKahlerOp_mem_orthogonal J_N φ x X)

omit [IsManifold I_M 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] in
/-- Normal values of `normalEndoKahlerOp`. -/
theorem normalEndoKahlerOp_mem_orthogonal (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N)
    (x : M) (ξ : TangentSpace I_N (φ x)) :
    normalEndoKahlerOp I_M J_N φ x ξ ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ := by
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  rw [normalEndoKahlerOp_apply]
  exact Submodule.starProjection_apply_mem _ _

omit [IsManifold I_M 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] in
/-- `normalEndoKahlerOp` is orthogonal to `dφ_x(T_x M)`. -/
@[simp]
theorem inner_normalEndoKahlerOp_mfderiv_eq_zero (J_N : SmoothAlmostComplexStructure I_N N)
    (φ : M → N) (x : M) (ξ : TangentSpace I_N (φ x)) (Y : TangentSpace I_M x) :
    inner ℝ (normalEndoKahlerOp I_M J_N φ x ξ) (mfderiv I_M I_N φ x Y) = 0 := by
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ Y)
    (normalEndoKahlerOp_mem_orthogonal J_N φ x ξ)

/-- Inner-product identity `⟪P_x X, Y⟫ = ⟪J_N(dφ_x X), dφ_x Y⟫`. -/
theorem inner_tangentialKahlerOp_left (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N)
    (x : M) (X Y : TangentSpace I_M x) :
    inner ℝ (tangentialKahlerOp I_M J_N φ x X) Y =
      inner ℝ (J_N (φ x) (mfderiv I_M I_N φ x X)) (mfderiv I_M I_N φ x Y) := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let _ : CompleteSpace (TangentSpace I_M x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
  let _ : FiniteDimensional ℝ (TangentSpace I_N (φ x)) :=
    VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  let _ : CompleteSpace (TangentSpace I_N (φ x)) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_N (φ x))
  rw [tangentialKahlerOp_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Inner-product identity `⟪X, P_x Y⟫ = ⟪dφ_x X, J_N(dφ_x Y)⟫`. -/
theorem inner_tangentialKahlerOp_right (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N)
    (x : M) (X Y : TangentSpace I_M x) :
    inner ℝ X (tangentialKahlerOp I_M J_N φ x Y) =
      inner ℝ (mfderiv I_M I_N φ x X) (J_N (φ x) (mfderiv I_M I_N φ x Y)) := by
  rw [real_inner_comm, inner_tangentialKahlerOp_left, real_inner_comm]

/-- Skew-adjointness of `P_x`: `⟪P_x X, Y⟫ = -⟪X, P_x Y⟫`. -/
theorem inner_tangentialKahlerOp_skew {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) (X Y : TangentSpace I_M x) :
    inner ℝ (tangentialKahlerOp I_M J_N φ x X) Y =
      -inner ℝ X (tangentialKahlerOp I_M J_N φ x Y) := by
  rw [inner_tangentialKahlerOp_left, hJN.inner_apply_left, inner_tangentialKahlerOp_right]

/-- `⟪P_x X, X⟫ = 0` for any Riemannian–Hermitian ambient structure. -/
@[simp]
theorem inner_tangentialKahlerOp_self {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) (X : TangentSpace I_M x) :
    inner ℝ (tangentialKahlerOp I_M J_N φ x X) X = 0 := by
  rw [inner_tangentialKahlerOp_left, hJN.inner_apply_self]

omit [IsManifold I_M 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)] in
/-- Skew-adjointness of `f_x`: `⟪f_x ξ, ζ⟫ = -⟪ξ, f_x ζ⟫`. -/
theorem inner_normalEndoKahlerOp_skew {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M)
    (ξ ζ : TangentSpace I_N (φ x)) :
    inner ℝ (normalEndoKahlerOp I_M J_N φ x ξ) ζ =
      -inner ℝ ξ (normalEndoKahlerOp I_M J_N φ x ζ) := by
  let _ := VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  rw [normalEndoKahlerOp_apply, normalEndoKahlerOp_apply,
    Submodule.inner_starProjection_left_eq_right, hJN.inner_apply_left,
    ← Submodule.inner_starProjection_left_eq_right]

/-- Adjointness between `F_x` and `t_x`: `⟪F_x X, ξ⟫ = -⟪X, t_x ξ⟫`. -/
theorem inner_normalKahlerOp_eq_neg_inner_normalTangential
    {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M)
    (X : TangentSpace I_M x) (ξ : TangentSpace I_N (φ x)) :
    inner ℝ (normalKahlerOp I_M J_N φ x X) ξ =
      -inner ℝ X (normalTangentialKahlerOp I_M J_N φ x ξ) := by
  let _ := VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
  let _ := VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I_N (φ x))
  rw [normalKahlerOp_apply, normalTangentialKahlerOp_apply,
    Submodule.inner_starProjection_left_eq_right, hJN.inner_apply_left,
    ContinuousLinearMap.adjoint_inner_right]

section IsometricOps

private lemma mfderiv_adjoint_eq_starProjection {φ : M → N} {x : M}
    (hiso : ∀ u v : TangentSpace I_M x,
      inner ℝ (mfderiv I_M I_N φ x u) (mfderiv I_M I_N φ x v) = inner ℝ u v)
    (w : TangentSpace I_N (φ x)) :
    let _ := VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
    let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
    let _ := VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
    let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I_N (φ x))
    mfderiv I_M I_N φ x ((mfderiv I_M I_N φ x).adjoint w) =
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap).starProjection w := by
  let _ := VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
  let _ := VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I_N (φ x))
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (LinearMap.mem_range_self _ _) ?_).symm
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨u, rfl⟩
  change inner ℝ (mfderiv I_M I_N φ x u)
    (w - mfderiv I_M I_N φ x ((mfderiv I_M I_N φ x).adjoint w)) = 0
  rw [inner_sub_right, hiso, ContinuousLinearMap.adjoint_inner_right, sub_self]

/-- Along an isometric immersion, `dφ_x(P_x X)` equals the tangential orthogonal projection of
`J_N(φ x)(dφ_x X)`. -/
theorem mfderiv_tangentialKahlerOp (J_N : SmoothAlmostComplexStructure I_N N)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (X : TangentSpace I_M x) :
    mfderiv I_M I_N φ x (tangentialKahlerOp I_M J_N φ x X) =
      let _ := VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap).starProjection
        (J_N (φ x) (mfderiv I_M I_N φ x X)) := by
  rw [tangentialKahlerOp_apply]
  exact mfderiv_adjoint_eq_starProjection (hφ.inner_mfderiv x) _

/-- Orthogonal decomposition of `J_N(dφ_x X)`: `J_N(dφ_x X) = dφ_x(P_x X) + F_x X`. -/
theorem mfderiv_tangentialKahlerOp_add_normalKahlerOp (J_N : SmoothAlmostComplexStructure I_N N)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (X : TangentSpace I_M x) :
    mfderiv I_M I_N φ x (tangentialKahlerOp I_M J_N φ x X) + normalKahlerOp I_M J_N φ x X =
      J_N (φ x) (mfderiv I_M I_N φ x X) := by
  let _ := VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  rw [mfderiv_tangentialKahlerOp J_N hφ x X, normalKahlerOp_apply]
  exact (LinearMap.range
    (mfderiv I_M I_N φ x).toLinearMap).starProjection_add_starProjection_orthogonal _

/-- Orthogonal decomposition of `J_N ξ` for a normal vector `ξ ∈ (dφ_x(T_x M))ᗮ`:
`J_N ξ = dφ_x(t_x ξ) + f_x ξ`. -/
theorem J_apply_eq_mfderiv_normalTangential_add_normalEndo
    (J_N : SmoothAlmostComplexStructure I_N N) {φ : M → N} {r : ℕ∞ω}
    (hφ : IsIsometricImmersion I_M I_N r φ) (x : M) {ξ : TangentSpace I_N (φ x)}
    (hξ : ξ ∈ (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ) :
    J_N (φ x) ξ =
      mfderiv I_M I_N φ x (normalTangentialKahlerOp I_M J_N φ x ξ) +
        normalEndoKahlerOp I_M J_N φ x ξ := by
  let _ := VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  have hproj :
      (LinearMap.range (mfderiv I_M I_N φ x).toLinearMap)ᗮ.starProjection ξ = ξ :=
    Submodule.starProjection_eq_self_iff.mpr hξ
  rw [normalTangentialKahlerOp_apply, normalEndoKahlerOp_apply]
  dsimp only
  rw [hproj, mfderiv_adjoint_eq_starProjection (hφ.inner_mfderiv x)]
  exact ((LinearMap.range
    (mfderiv I_M I_N φ x).toLinearMap).starProjection_add_starProjection_orthogonal
      (J_N (φ x) ξ)).symm

/-- Tangential component identity `P_x² X + t_x(F_x X) = -X`. -/
theorem tangentialKahlerOp_sq_add_normalTangential_normalKahler
    (J_N : SmoothAlmostComplexStructure I_N N) {φ : M → N} {r : ℕ∞ω}
    (hφ : IsIsometricImmersion I_M I_N r φ) (x : M) (X : TangentSpace I_M x) :
    tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X) +
        normalTangentialKahlerOp I_M J_N φ x (normalKahlerOp I_M J_N φ x X) =
      -X := by
  let _ := VectorBundle.finiteDimensional ℝ E_N (TangentSpace I_N) (φ x)
  apply hφ.mfderiv_injective x
  have h1 := mfderiv_tangentialKahlerOp_add_normalKahlerOp J_N hφ x
    (tangentialKahlerOp I_M J_N φ x X)
  have h2 := J_apply_eq_mfderiv_normalTangential_add_normalEndo J_N hφ x
    (normalKahlerOp_mem_orthogonal J_N φ x X)
  have h3 := congrArg (J_N.toEndomorphism (φ x))
    (mfderiv_tangentialKahlerOp_add_normalKahlerOp J_N hφ x X)
  change (J_N.toEndomorphism (φ x)) _ = J_N (φ x) (J_N (φ x) _) at h3
  rw [(J_N.toEndomorphism (φ x)).map_add] at h3
  change J_N (φ x) (mfderiv I_M I_N φ x (tangentialKahlerOp I_M J_N φ x X)) +
      J_N (φ x) (normalKahlerOp I_M J_N φ x X) =
    J_N (φ x) (J_N (φ x) (mfderiv I_M I_N φ x X)) at h3
  rw [← h1, h2, J_N.apply_apply] at h3
  let K := LinearMap.range (mfderiv I_M I_N φ x).toLinearMap
  have htang := congrArg K.starProjection h3
  have ht (u : TangentSpace I_M x) :
      K.starProjection (mfderiv I_M I_N φ x u) = mfderiv I_M I_N φ x u :=
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ _)
  have hn {v : TangentSpace I_N (φ x)} (hv : v ∈ Kᗮ) : K.starProjection v = 0 :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem K) fun w hw ↦ by
      rw [sub_zero]; exact (Submodule.mem_orthogonal' K v).mp hv w hw
  have hneg : K.starProjection (-mfderiv I_M I_N φ x X) = -mfderiv I_M I_N φ x X :=
    Submodule.starProjection_eq_self_iff.mpr (K.neg_mem (LinearMap.mem_range_self _ _))
  rw [map_add, map_add, map_add, ht, ht, hn (normalKahlerOp_mem_orthogonal _ _ _ _),
    hn (normalEndoKahlerOp_mem_orthogonal _ _ _ _), hneg] at htang
  rw [map_add, map_neg]
  simp only [add_zero] at htang
  exact htang

end IsometricOps

end TangentialNormalOps

/-! ### 2. Spectral, kernel, parity, and regularity properties of `P` -/

section SpectralAndSmoothness

private def ComplexStructureLift (W : Type*) : Type _ := W

private lemma even_finrank_of_complexStructure {W : Type*} [AddCommGroup W] [Module ℝ W]
    (J : W →ₗ[ℝ] W) (hJ : ∀ w, J (J w) = -w) :
    Even (Module.finrank ℝ W) := by
  let _ : AddCommGroup (ComplexStructureLift W) := ‹AddCommGroup W›
  let _ : Module ℂ (ComplexStructureLift W) :=
    { smul := fun c (w : W) ↦ ((c.re • w + c.im • J w : W) : ComplexStructureLift W)
      one_smul := fun (w : W) ↦ by change (1 : ℝ) • w + (0 : ℝ) • J w = w; simp
      mul_smul := fun c₁ c₂ (w : W) ↦ by
        change (c₁ * c₂).re • w + (c₁ * c₂).im • J w =
          c₁.re • (c₂.re • w + c₂.im • J w) + c₁.im • J (c₂.re • w + c₂.im • J w)
        simp only [Complex.mul_re, Complex.mul_im, map_add, map_smul, hJ]
        module
      smul_zero := fun c ↦ by change c.re • (0 : W) + c.im • J 0 = 0; simp
      smul_add := fun c (a b : W) ↦ by
        change c.re • (a + b) + c.im • J (a + b) =
          (c.re • a + c.im • J a) + (c.re • b + c.im • J b)
        simp only [map_add]; module
      add_smul := fun c₁ c₂ (w : W) ↦ by
        change (c₁ + c₂).re • w + (c₁ + c₂).im • J w =
          (c₁.re • w + c₁.im • J w) + (c₂.re • w + c₂.im • J w)
        simp only [Complex.add_re, Complex.add_im]; module
      zero_smul := fun (w : W) ↦ by change (0 : ℝ) • w + (0 : ℝ) • J w = 0; simp }
  let e : W ≃ₗ[ℝ] ComplexStructureLift W :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r (w : W) ↦ by
        change r • w = ((r : ℂ).re • w + (r : ℂ).im • J w : W)
        simp }
  rw [e.finrank_eq, finrank_real_of_complex]
  exact even_two_mul _

section PointwiseSpectral

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]

/-- `⟪P_x² X, Y⟫ = -⟪P_x X, P_x Y⟫`. -/
theorem inner_tangentialKahlerOp_sq {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) (X Y : TangentSpace I_M x) :
    inner ℝ (tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X)) Y =
      -inner ℝ (tangentialKahlerOp I_M J_N φ x X) (tangentialKahlerOp I_M J_N φ x Y) :=
  inner_tangentialKahlerOp_skew hJN φ x _ Y

/-- Symmetry (self-adjointness) of `P_x²`: `⟪P_x² X, Y⟫ = ⟪X, P_x² Y⟫`. -/
theorem inner_tangentialKahlerOp_sq_comm {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) (X Y : TangentSpace I_M x) :
    inner ℝ (tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X)) Y =
      inner ℝ X (tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x Y)) := by
  rw [inner_tangentialKahlerOp_skew hJN, inner_tangentialKahlerOp_skew hJN, neg_neg]

/-- `P_x²` is self-adjoint as an endomorphism of `T_x M`. -/
theorem isSelfAdjoint_tangentialKahlerOp_sq {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) :
    let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
      VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
    let _ : CompleteSpace (TangentSpace I_M x) :=
      FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
    IsSelfAdjoint
      ((tangentialKahlerOp I_M J_N φ x).comp (tangentialKahlerOp I_M J_N φ x)) := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let _ : CompleteSpace (TangentSpace I_M x) :=
    FiniteDimensional.completeSpace ℝ (TangentSpace I_M x)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro X Y
  exact inner_tangentialKahlerOp_sq_comm hJN φ x X Y

/-- `⟪P_x² X, X⟫ = -‖P_x X‖²`. -/
theorem inner_tangentialKahlerOp_sq_self {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) (X : TangentSpace I_M x) :
    inner ℝ (tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X)) X =
      -‖tangentialKahlerOp I_M J_N φ x X‖ ^ 2 := by
  rw [inner_tangentialKahlerOp_sq hJN, real_inner_self_eq_norm_sq]

/-- Nonpositivity of `P_x²`: `⟪P_x² X, X⟫ ≤ 0`. -/
theorem inner_tangentialKahlerOp_sq_self_nonpos {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) (X : TangentSpace I_M x) :
    inner ℝ (tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X)) X ≤ 0 := by
  rw [inner_tangentialKahlerOp_sq_self hJN]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- Trace identity `tr(P_x²) = -‖P_x‖²_HS`. -/
theorem trace_tangentialKahlerOp_sq {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) :
    LinearMap.trace ℝ (TangentSpace I_M x)
        ((tangentialKahlerOp I_M J_N φ x).comp (tangentialKahlerOp I_M J_N φ x)).toLinearMap =
      -tangentialKahlerSqNorm I_M J_N φ x := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let b := stdOrthonormalBasis ℝ (TangentSpace I_M x)
  rw [LinearMap.trace_eq_sum_inner _ b, tangentialKahlerSqNorm_eq_sum_orthonormalBasis J_N φ x b,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]
  exact inner_tangentialKahlerOp_sq_self hJN φ x (b i)

/-- Pythagorean identity `‖P_x X‖² + ‖F_x X‖² = ‖X‖²`. -/
theorem norm_sq_tangentialKahlerOp_add_normalKahlerOp
    {J_N : SmoothAlmostComplexStructure I_N N} (hJN : J_N.IsRiemannianHermitian)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (X : TangentSpace I_M x) :
    ‖tangentialKahlerOp I_M J_N φ x X‖ ^ 2 + ‖normalKahlerOp I_M J_N φ x X‖ ^ 2 = ‖X‖ ^ 2 := by
  have horth : inner ℝ (mfderiv I_M I_N φ x (tangentialKahlerOp I_M J_N φ x X))
      (normalKahlerOp I_M J_N φ x X) = 0 := by
    rw [real_inner_comm]
    exact inner_normalKahlerOp_mfderiv_eq_zero J_N φ x X _
  have hnorm_sum :
      ‖mfderiv I_M I_N φ x (tangentialKahlerOp I_M J_N φ x X) + normalKahlerOp I_M J_N φ x X‖ ^ 2 =
        ‖mfderiv I_M I_N φ x (tangentialKahlerOp I_M J_N φ x X)‖ ^ 2 +
          ‖normalKahlerOp I_M J_N φ x X‖ ^ 2 := by
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  rw [mfderiv_tangentialKahlerOp_add_normalKahlerOp J_N hφ x X, hJN.norm_apply,
    hφ.norm_mfderiv, hφ.norm_mfderiv] at hnorm_sum
  exact hnorm_sum.symm

/-- Contraction bound `‖P_x X‖ ≤ ‖X‖`. -/
theorem norm_tangentialKahlerOp_le {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) {φ : M → N} {r : ℕ∞ω}
    (hφ : IsIsometricImmersion I_M I_N r φ) (x : M) (X : TangentSpace I_M x) :
    ‖tangentialKahlerOp I_M J_N φ x X‖ ≤ ‖X‖ := by
  have hsq : ‖tangentialKahlerOp I_M J_N φ x X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    linarith [norm_sq_tangentialKahlerOp_add_normalKahlerOp hJN hφ x X,
      sq_nonneg ‖normalKahlerOp I_M J_N φ x X‖]
  nlinarith [norm_nonneg (tangentialKahlerOp I_M J_N φ x X), norm_nonneg X]

/-- Every eigenvalue `μ` of `-P_x²` satisfies `0 ≤ μ ≤ 1`. -/
theorem eigenvalue_neg_tangentialKahlerOp_sq_mem_Icc
    {J_N : SmoothAlmostComplexStructure I_N N} (hJN : J_N.IsRiemannianHermitian)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    {X : TangentSpace I_M x} (hX : X ≠ 0) {μ : ℝ}
    (heig : -(tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X)) = μ • X) :
    μ ∈ Set.Icc (0 : ℝ) 1 := by
  have hinner : μ * ‖X‖ ^ 2 = ‖tangentialKahlerOp I_M J_N φ x X‖ ^ 2 := by
    calc μ * ‖X‖ ^ 2
        = inner ℝ (μ • X) X := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = inner ℝ (-(tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X))) X := by
          rw [heig]
      _ = ‖tangentialKahlerOp I_M J_N φ x X‖ ^ 2 := by
          rw [inner_neg_left, inner_tangentialKahlerOp_sq_self hJN, neg_neg]
  have hXpos : 0 < ‖X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hX)
  have hle : ‖tangentialKahlerOp I_M J_N φ x X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    linarith [norm_sq_tangentialKahlerOp_add_normalKahlerOp hJN hφ x X,
      sq_nonneg ‖normalKahlerOp I_M J_N φ x X‖]
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg ‖tangentialKahlerOp I_M J_N φ x X‖]
  · nlinarith

/-- `P_x² X = -X ↔ ‖P_x X‖ = ‖X‖`. -/
theorem tangentialKahlerOp_sq_eq_neg_iff_norm_eq
    {J_N : SmoothAlmostComplexStructure I_N N} (hJN : J_N.IsRiemannianHermitian)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (X : TangentSpace I_M x) :
    tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X) = -X ↔
      ‖tangentialKahlerOp I_M J_N φ x X‖ = ‖X‖ := by
  constructor
  · intro h
    have hinner := congrArg (fun v ↦ inner ℝ v X) h
    rw [inner_tangentialKahlerOp_sq_self hJN, inner_neg_left, real_inner_self_eq_norm_sq] at hinner
    have hsq : ‖tangentialKahlerOp I_M J_N φ x X‖ ^ 2 = ‖X‖ ^ 2 := by linarith
    nlinarith [hsq, norm_nonneg (tangentialKahlerOp I_M J_N φ x X), norm_nonneg X]
  · intro hnorm
    have hpyth := norm_sq_tangentialKahlerOp_add_normalKahlerOp hJN hφ x X
    rw [hnorm] at hpyth
    have hF0 : normalKahlerOp I_M J_N φ x X = 0 := norm_eq_zero.mp (by
      have hFsq : ‖normalKahlerOp I_M J_N φ x X‖ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hFsq)
    have hid := tangentialKahlerOp_sq_add_normalTangential_normalKahler J_N hφ x X
    rw [hF0, map_zero, add_zero] at hid
    exact hid

/-- `‖P_x X‖ = ‖X‖ ↔ F_x X = 0`. -/
theorem norm_tangentialKahlerOp_eq_iff_normalKahlerOp_eq_zero
    {J_N : SmoothAlmostComplexStructure I_N N} (hJN : J_N.IsRiemannianHermitian)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (X : TangentSpace I_M x) :
    ‖tangentialKahlerOp I_M J_N φ x X‖ = ‖X‖ ↔ normalKahlerOp I_M J_N φ x X = 0 := by
  have hpyth := norm_sq_tangentialKahlerOp_add_normalKahlerOp hJN hφ x X
  constructor
  · intro hnorm
    rw [hnorm] at hpyth
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · intro hF0
    rw [hF0, norm_zero, zero_pow (by norm_num), add_zero] at hpyth
    nlinarith [norm_nonneg (tangentialKahlerOp I_M J_N φ x X), norm_nonneg X]

/-- `P_x² X = -X ↔ F_x X = 0`. -/
theorem tangentialKahlerOp_sq_eq_neg_iff_normalKahlerOp_eq_zero
    {J_N : SmoothAlmostComplexStructure I_N N} (hJN : J_N.IsRiemannianHermitian)
    {φ : M → N} {r : ℕ∞ω} (hφ : IsIsometricImmersion I_M I_N r φ) (x : M)
    (X : TangentSpace I_M x) :
    tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X) = -X ↔
      normalKahlerOp I_M J_N φ x X = 0 :=
  (tangentialKahlerOp_sq_eq_neg_iff_norm_eq hJN hφ x X).trans
    (norm_tangentialKahlerOp_eq_iff_normalKahlerOp_eq_zero hJN hφ x X)

/-- `P_x² X = 0 ↔ P_x X = 0`. -/
theorem tangentialKahlerOp_sq_eq_zero_iff {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) (X : TangentSpace I_M x) :
    tangentialKahlerOp I_M J_N φ x (tangentialKahlerOp I_M J_N φ x X) = 0 ↔
      tangentialKahlerOp I_M J_N φ x X = 0 := by
  constructor
  · intro h
    have hinner := congrArg (fun v ↦ inner ℝ v X) h
    rw [inner_tangentialKahlerOp_sq_self hJN, inner_zero_left] at hinner
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · intro h
    rw [h, map_zero]

/-- Orthogonal complement characterization `(ker P_x)ᗮ = range P_x`. -/
theorem orthogonal_ker_tangentialKahlerOp {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) :
    (LinearMap.ker (tangentialKahlerOp I_M J_N φ x).toLinearMap)ᗮ =
      LinearMap.range (tangentialKahlerOp I_M J_N φ x).toLinearMap := by
  let _ : FiniteDimensional ℝ (TangentSpace I_M x) :=
    VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  have horth : (LinearMap.range (tangentialKahlerOp I_M J_N φ x).toLinearMap)ᗮ =
      LinearMap.ker (tangentialKahlerOp I_M J_N φ x).toLinearMap := by
    ext Y
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    constructor
    · intro h
      refine ext_inner_right ℝ fun X ↦ ?_
      rw [inner_zero_left, inner_tangentialKahlerOp_skew hJN, neg_eq_zero, real_inner_comm]
      exact h _ ⟨X, rfl⟩
    · rintro hY _ ⟨X, rfl⟩
      rw [inner_tangentialKahlerOp_skew hJN, hY, inner_zero_right, neg_zero]
  rw [← horth, Submodule.orthogonal_orthogonal]

/-- Orthogonal direct-sum decomposition `ker P_x ⊔ range P_x = ⊤`. -/
theorem ker_tangentialKahlerOp_sup_range {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) :
    LinearMap.ker (tangentialKahlerOp I_M J_N φ x).toLinearMap ⊔
        LinearMap.range (tangentialKahlerOp I_M J_N φ x).toLinearMap =
      ⊤ := by
  let _ := VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  rw [← orthogonal_ker_tangentialKahlerOp hJN φ x]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

/-- Orthogonal direct-sum disjointness `ker P_x ⊓ range P_x = ⊥`. -/
theorem ker_tangentialKahlerOp_inf_range {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) :
    LinearMap.ker (tangentialKahlerOp I_M J_N φ x).toLinearMap ⊓
        LinearMap.range (tangentialKahlerOp I_M J_N φ x).toLinearMap =
      ⊥ := by
  rw [← orthogonal_ker_tangentialKahlerOp hJN φ x]
  exact eq_bot_iff.mpr fun v ⟨hv1, hv2⟩ ↦
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ v).mp hv2 v hv1)

/-- Every positive eigenspace `ker(P_x² + μ I)` (`μ > 0`) has even real dimension. -/
theorem even_finrank_eigenspace_tangentialKahlerOp_sq
    (J_N : SmoothAlmostComplexStructure I_N N) (φ : M → N) (x : M) {μ : ℝ} (hμ : 0 < μ) :
    Even (Module.finrank ℝ
      (LinearMap.ker (((tangentialKahlerOp I_M J_N φ x).comp
        (tangentialKahlerOp I_M J_N φ x)).toLinearMap + μ • LinearMap.id))) := by
  let _ := VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let P := tangentialKahlerOp I_M J_N φ x
  let E_μ := LinearMap.ker ((P.comp P).toLinearMap + μ • LinearMap.id)
  let ρ : ℝ := Real.sqrt μ
  have hρ_sq : ρ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hmem (v : TangentSpace I_M x) (hv : v ∈ E_μ) : P v ∈ E_μ := by
    simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, E_μ] at hv ⊢
    rw [← map_smul, ← map_add, hv, map_zero]
  let J_ρ : E_μ →ₗ[ℝ] E_μ :=
    { toFun := fun v ↦ ⟨ρ⁻¹ • P v.1, Submodule.smul_mem E_μ ρ⁻¹ (hmem v.1 v.2)⟩
      map_add' := fun u v ↦ by
        ext; change ρ⁻¹ • P (u.1 + v.1) = ρ⁻¹ • P u.1 + ρ⁻¹ • P v.1; rw [map_add, smul_add]
      map_smul' := fun r v ↦ by
        ext; change ρ⁻¹ • P (r • v.1) = r • (ρ⁻¹ • P v.1); rw [map_smul, smul_comm] }
  refine even_finrank_of_complexStructure J_ρ fun v ↦ ?_
  ext
  have hv : P (P v.1) + μ • v.1 = 0 := by
    simpa only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, E_μ] using v.2
  have hP2 : P (P v.1) = -(μ • v.1) := eq_neg_of_add_eq_zero_left hv
  change ρ⁻¹ • P (ρ⁻¹ • P v.1) = -v.1
  rw [map_smul, smul_smul, hP2, smul_neg, smul_smul]
  have hmul : ρ⁻¹ * ρ⁻¹ * μ = 1 := by
    calc ρ⁻¹ * ρ⁻¹ * μ = (ρ ^ 2)⁻¹ * μ := by ring
      _ = μ⁻¹ * μ := by rw [hρ_sq]
      _ = 1 := inv_mul_cancel₀ hμ.ne'
  rw [hmul, one_smul]

/-- `rank P_x` is always an even integer. -/
theorem even_finrank_range_tangentialKahlerOp {J_N : SmoothAlmostComplexStructure I_N N}
    (hJN : J_N.IsRiemannianHermitian) (φ : M → N) (x : M) :
    Even (Module.finrank ℝ (LinearMap.range (tangentialKahlerOp I_M J_N φ x).toLinearMap)) := by
  classical
  let _ := VectorBundle.finiteDimensional ℝ E_M (TangentSpace I_M) x
  let P := tangentialKahlerOp I_M J_N φ x
  let S : TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x := (-(P.comp P)).toLinearMap
  have hS : S.IsSymmetric := fun u v ↦ by
    change inner ℝ (-(P (P u))) v = inner ℝ u (-(P (P v)))
    rw [inner_neg_left, inner_neg_right, inner_tangentialKahlerOp_sq_comm hJN]
  set n := Module.finrank ℝ (TangentSpace I_M x)
  have hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) +
      Module.finrank ℝ (LinearMap.ker P.toLinearMap) = n :=
    LinearMap.finrank_range_add_finrank_ker P.toLinearMap
  have hker_eq : LinearMap.ker P.toLinearMap = Module.End.eigenspace S 0 := by
    rw [Module.End.eigenspace_zero]
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, neg_apply,
      ContinuousLinearMap.comp_apply, neg_eq_zero, S]
    exact (tangentialKahlerOp_sq_eq_zero_iff hJN φ x v).symm
  have hcard_eq (μ : ℝ) : Finset.card {i : Fin n | hS.eigenvalues rfl i = μ} =
      Module.finrank ℝ (Module.End.eigenspace S μ) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hS.card_filter_eigenvalues_eq rfl μ
  have hzero_card : Finset.card {i : Fin n | hS.eigenvalues rfl i = 0} =
      Module.finrank ℝ (LinearMap.ker P.toLinearMap) := by
    rw [hcard_eq 0, hker_eq]
  have hpart : Finset.card {i : Fin n | hS.eigenvalues rfl i ≠ 0} +
      Finset.card {i : Fin n | hS.eigenvalues rfl i = 0} = n := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin n ↦ hS.eigenvalues rfl i ≠ 0)
    simpa only [not_not, Finset.card_univ, Fintype.card_fin] using h
  have hrank_eq : Module.finrank ℝ (LinearMap.range P.toLinearMap) =
      Finset.card {i : Fin n | hS.eigenvalues rfl i ≠ 0} := by linarith
  let posEvals : Finset ℝ :=
    Finset.image (hS.eigenvalues rfl) {i : Fin n | hS.eigenvalues rfl i ≠ 0}
  have hne_eq : ({i : Fin n | hS.eigenvalues rfl i ≠ 0} : Finset (Fin n)) =
      posEvals.biUnion fun μ ↦ {i : Fin n | hS.eigenvalues rfl i = μ} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, posEvals]
    exact ⟨fun hi ↦ ⟨hS.eigenvalues rfl i, ⟨i, hi, rfl⟩, rfl⟩,
      fun ⟨_, ⟨j, hj, rfl⟩, hij⟩ ↦ hij ▸ hj⟩
  rw [hrank_eq, hne_eq, Finset.card_biUnion (fun μ₁ _ μ₂ _ hne ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hne (hi₁.symm.trans hi₂))]
  refine Finset.even_sum _ fun μ hμ ↦ ?_
  rw [hcard_eq μ]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hμ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have heig_pos : 0 < hS.eigenvalues rfl i := by
    have hev : S (hS.eigenvectorBasis rfl i) =
        hS.eigenvalues rfl i • hS.eigenvectorBasis rfl i :=
      hS.apply_eigenvectorBasis rfl i
    have h1 : inner ℝ (S (hS.eigenvectorBasis rfl i)) (hS.eigenvectorBasis rfl i) =
        hS.eigenvalues rfl i := by
      rw [hev, real_inner_smul_left, real_inner_self_eq_norm_sq,
        (hS.eigenvectorBasis rfl).orthonormal.1 i, one_pow, mul_one]
    have h2 : inner ℝ (S (hS.eigenvectorBasis rfl i)) (hS.eigenvectorBasis rfl i) =
        ‖P (hS.eigenvectorBasis rfl i)‖ ^ 2 := by
      change inner ℝ (-(P (P (hS.eigenvectorBasis rfl i)))) (hS.eigenvectorBasis rfl i) = _
      rw [inner_neg_left, inner_tangentialKahlerOp_sq_self hJN, neg_neg]
    exact lt_of_le_of_ne (h1.symm.trans h2 ▸ sq_nonneg _) (Ne.symm hi)
  have hesp_eq : Module.End.eigenspace S (hS.eigenvalues rfl i) =
      LinearMap.ker ((P.comp P).toLinearMap + hS.eigenvalues rfl i • LinearMap.id) := by
    ext v
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    change -(P (P v)) = hS.eigenvalues rfl i • v ↔ P (P v) + hS.eigenvalues rfl i • v = 0
    exact ⟨fun h ↦ by rw [← h, add_neg_cancel], fun h ↦ (eq_neg_of_add_eq_zero_right h).symm⟩
  rw [hesp_eq]
  exact even_finrank_eigenspace_tangentialKahlerOp_sq J_N φ x heig_pos

end PointwiseSpectral

section SmoothnessP

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [T2Space M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- Smoothness of the tangential Kähler endomorphism field `P ∈ Γ(End(TM))`. -/
theorem contMDiff_tangentialKahlerOp (J_N : SmoothAlmostComplexStructure I_N N)
    {φ : M → N} (hφ : ContMDiff I_M I_N ∞ φ) :
    ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] E_M) x (tangentialKahlerOp I_M J_N φ x)) := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : IsManifold I_N 1 N := inferInstance
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro s hs
  have htan : ContMDiff I_M I_N.tangent ∞
      (fun y ↦ TotalSpace.mk' E_N (φ y) (mfderiv I_M I_N φ y (s y))) := by
    simpa only [Function.comp_def, tangentMap] using
      (hφ.contMDiff_tangentMap le_rfl).comp hs
  have hJtan : ContMDiff I_M (I_N.prod 𝓘(ℝ, E_N)) ∞
      (fun y ↦ TotalSpace.mk' E_N (φ y) (J_N (φ y) (mfderiv I_M I_N φ y (s y)))) :=
    ((J_N.toEndomorphism.contMDiff.comp hφ).clm_bundle_apply htan)
  simpa only [tangentialKahlerOp_apply] using ContMDiff.mfderiv_adjoint_apply
    (by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hφ) hJtan

/-- Smoothness of `P² ∈ Γ(End(TM))`. -/
theorem contMDiff_tangentialKahlerOp_sq (J_N : SmoothAlmostComplexStructure I_N N)
    {φ : M → N} (hφ : ContMDiff I_M I_N ∞ φ) :
    ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] E_M) x
        ((tangentialKahlerOp I_M J_N φ x).comp (tangentialKahlerOp I_M J_N φ x))) :=
  (contMDiff_tangentialKahlerOp J_N hφ).clm_bundle_comp (contMDiff_tangentialKahlerOp J_N hφ)

/-- Smoothness of the scalar invariant `‖P‖² ∈ C^∞(M)`. -/
theorem contMDiff_tangentialKahlerSqNorm (J_N : SmoothAlmostComplexStructure I_N N)
    {φ : M → N} (hφ : ContMDiff I_M I_N ∞ φ) :
    ContMDiff I_M 𝓘(ℝ) ∞ (tangentialKahlerSqNorm I_M J_N φ) := by
  have h := TauCeti.Manifold.contMDiff_sq_hilbertSchmidtNorm (contMDiff_tangentialKahlerOp J_N hφ)
  refine h.congr fun x ↦ ?_
  rw [tangentialKahlerSqNorm_def]

end SmoothnessP

end SpectralAndSmoothness

end PaperLib.KahlerSubmanifold
