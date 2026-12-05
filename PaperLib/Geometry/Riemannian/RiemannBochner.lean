/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.GeometricFlowsMinMax.CovFormLaplacian
public import PaperLib.Geometry.GeometricFlowsMinMax.ShiStarIdentities
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import PaperLib.Geometry.Riemannian.HarmonicCurvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.LocallySymmetric

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.DifferentiatedSymmetries
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import Mathlib.Tactic

/-!
# Quadrilinear Cubic Curvature Invariants and the Differential Riemann Bochner Identity

This module under standard Lean axioms develops the two quadratic-type cubic curvature invariants
`quadCubicI₁` and `quadCubicI₂` of a quadrilinear form on a finite-dimensional real inner product
space and proves the differential Bochner identity for the Levi-Civita Riemann curvature tensor on
smooth Riemannian manifolds with harmonic curvature and on Einstein manifolds away from
dimension 2.

## Main declarations

* `RiemannianGeometry.quadCubicI₁`, `RiemannianGeometry.quadCubicI₁_def`,
  `RiemannianGeometry.quadCubicI₂`, `RiemannianGeometry.quadCubicI₂_def`,
  `RiemannianGeometry.quadCubicI₁_eq_sum`, `RiemannianGeometry.quadCubicI₂_eq_sum`,
  `RiemannianGeometry.algebraicCurvature_bochner_contraction`: cubic quadrilinear invariants,
  basis-unfolding identities, orthonormal-basis independence, and algebraic Bochner contractions.
* `RiemannianGeometry.riemannTensorCLM_eq_riemannCurvatureTensor`,
  `RiemannianGeometry.covFormNormSq_riemannTensorCLM_eq_quadHilbertSchmidtNormSq`,
  `RiemannianGeometry.covFormDeriv_riemannTensorCLM_apply`,
  `RiemannianGeometry.covFormDeriv_riemannTensorCLM_second_bianchi`: symmetries and first
  covariant derivative of `riemannTensorCLM`.
* `RiemannianGeometry.hasHarmonicCurvature_of_isEinstein`: Einstein manifolds in dimension `n ≠ 2`
  have harmonic curvature.
* `RiemannianGeometry.secondDeriv_riemannTensorCLM_antisymm_first`,
  `RiemannianGeometry.secondDeriv_riemannTensorCLM_second_bianchi`,
  `RiemannianGeometry.sum_secondDeriv_riemannTensorCLM_eq_zero_of_hasHarmonicCurvature`,
  `RiemannianGeometry.secondDeriv_riemannTensorCLM_sub_swap`,
  `RiemannianGeometry.covFormInner_covFormLaplacian_riemannTensorCLM_of_hasHarmonicCurvature`,
  `RiemannianGeometry.covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinstein`,
  `RiemannianGeometry.laplaceBeltrami_normSq_riemannTensorCLM_of_isEinstein`: second-derivative
  commutation, second Bianchi divergence, and differential Bochner identities for `Rm`.
* `RiemannianGeometry.covFormLaplacian_riemannTensorCLM_eq_zero_of_hasParallelCurvature`,
  `RiemannianGeometry.riemannBochner_sphere`, `RiemannianGeometry.riemannBochner_euclideanSpace`:
  locally symmetric vanishing, non-degenerate unit-sphere witnesses (`n ≥ 3`), and Euclidean
  flat witnesses.
-/

public section

noncomputable section

namespace RiemannianGeometry

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

/-! ### 1. Quadrilinear Cubic Curvature Invariants and Algebraic Contractions -/

section CubicInvariants

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- First cubic curvature invariant of a quadrilinear form on a finite-dimensional real inner
product space:
`I₁(T) = ∑ a b c d p q, T(e_a, e_b, e_c, e_d) T(e_a, e_b, e_p, e_q) T(e_c, e_d, e_p, e_q)`,
independent of the orthonormal basis (`quadCubicI₁_eq_sum`). -/
def quadCubicI₁ (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q,
    T (stdOrthonormalBasis ℝ W a) (stdOrthonormalBasis ℝ W b)
      (stdOrthonormalBasis ℝ W c) (stdOrthonormalBasis ℝ W d) *
    T (stdOrthonormalBasis ℝ W a) (stdOrthonormalBasis ℝ W b)
      (stdOrthonormalBasis ℝ W p) (stdOrthonormalBasis ℝ W q) *
    T (stdOrthonormalBasis ℝ W c) (stdOrthonormalBasis ℝ W d)
      (stdOrthonormalBasis ℝ W p) (stdOrthonormalBasis ℝ W q)

/-- Unfolding identity for `quadCubicI₁` in the standard orthonormal basis. -/
theorem quadCubicI₁_def (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadCubicI₁ T =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q,
        T (stdOrthonormalBasis ℝ W a) (stdOrthonormalBasis ℝ W b)
          (stdOrthonormalBasis ℝ W c) (stdOrthonormalBasis ℝ W d) *
        T (stdOrthonormalBasis ℝ W a) (stdOrthonormalBasis ℝ W b)
          (stdOrthonormalBasis ℝ W p) (stdOrthonormalBasis ℝ W q) *
        T (stdOrthonormalBasis ℝ W c) (stdOrthonormalBasis ℝ W d)
          (stdOrthonormalBasis ℝ W p) (stdOrthonormalBasis ℝ W q) := by rfl

/-- Second cubic curvature invariant of a quadrilinear form on a finite-dimensional real inner
product space:
`I₂(T) = ∑ a b c d p q, T(e_a, e_b, e_c, e_d) T(e_a, e_p, e_c, e_q) T(e_b, e_p, e_q, e_d)`,
independent of the orthonormal basis (`quadCubicI₂_eq_sum`). -/
def quadCubicI₂ (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q,
    T (stdOrthonormalBasis ℝ W a) (stdOrthonormalBasis ℝ W b)
      (stdOrthonormalBasis ℝ W c) (stdOrthonormalBasis ℝ W d) *
    T (stdOrthonormalBasis ℝ W a) (stdOrthonormalBasis ℝ W p)
      (stdOrthonormalBasis ℝ W c) (stdOrthonormalBasis ℝ W q) *
    T (stdOrthonormalBasis ℝ W b) (stdOrthonormalBasis ℝ W p)
      (stdOrthonormalBasis ℝ W q) (stdOrthonormalBasis ℝ W d)

/-- Unfolding identity for `quadCubicI₂` in the standard orthonormal basis. -/
theorem quadCubicI₂_def (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadCubicI₂ T =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q,
        T (stdOrthonormalBasis ℝ W a) (stdOrthonormalBasis ℝ W b)
          (stdOrthonormalBasis ℝ W c) (stdOrthonormalBasis ℝ W d) *
        T (stdOrthonormalBasis ℝ W a) (stdOrthonormalBasis ℝ W p)
          (stdOrthonormalBasis ℝ W c) (stdOrthonormalBasis ℝ W q) *
        T (stdOrthonormalBasis ℝ W b) (stdOrthonormalBasis ℝ W p)
          (stdOrthonormalBasis ℝ W q) (stdOrthonormalBasis ℝ W d) := by rfl

private theorem sum_lin_mul_lin_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W) (f g : W →ₗ[ℝ] ℝ) :
    ∑ i, f (b₁ i) * g (b₁ i) = ∑ j, f (b₂ j) * g (b₂ j) :=
  let B : LinearMap.BilinForm ℝ W := LinearMap.mk₂ ℝ (fun x y ↦ f x * g y)
    (fun _ _ _ ↦ by rw [map_add, add_mul])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc])
    (fun _ _ _ ↦ by rw [map_add, mul_add])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
  (TauCeti.bilinFormTrace_eq_sum B b₁).symm.trans (TauCeti.bilinFormTrace_eq_sum B b₂)

private theorem sum_mul12 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W) (f g : W →ₗ[ℝ] ℝ) (c : ℝ) :
    ∑ i, f (b₁ i) * g (b₁ i) * c = ∑ j, f (b₂ j) * g (b₂ j) * c := by
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_lin_mul_lin_eq b₁ b₂ f g]

private theorem sum_mul13 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W) (f g : W →ₗ[ℝ] ℝ) (c : ℝ) :
    ∑ i, f (b₁ i) * c * g (b₁ i) = ∑ j, f (b₂ j) * c * g (b₂ j) := by
  simpa only [mul_right_comm _ c] using sum_mul12 b₁ b₂ f g c

private theorem sum_mul23 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W) (f g : W →ₗ[ℝ] ℝ) (c : ℝ) :
    ∑ i, c * f (b₁ i) * g (b₁ i) = ∑ j, c * f (b₂ j) * g (b₂ j) := by
  simpa only [show ∀ u, c * f u * g u = f u * g u * c from fun _ ↦ by ring] using
    sum_mul12 b₁ b₂ f g c

section BilinStep
omit [FiniteDimensional ℝ W]
private theorem bilin_step1 {ι₁ ι₂ κ₁ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W) (F : W → κ₁ → ℝ)
    (h : ∀ k₁, ∑ i, F (b₁ i) k₁ = ∑ j, F (b₂ j) k₁) :
    ∑ i, ∑ k₁, F (b₁ i) k₁ = ∑ j, ∑ k₁, F (b₂ j) k₁ :=
  Finset.sum_comm.trans <| (Finset.sum_congr rfl fun k₁ _ ↦ h k₁).trans Finset.sum_comm

private theorem bilin_step2 {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    [Fintype κ₂] (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W)
    (F : W → κ₁ → κ₂ → ℝ) (h : ∀ k₁ k₂, ∑ i, F (b₁ i) k₁ k₂ = ∑ j, F (b₂ j) k₁ k₂) :
    ∑ i, ∑ k₁, ∑ k₂, F (b₁ i) k₁ k₂ = ∑ j, ∑ k₁, ∑ k₂, F (b₂ j) k₁ k₂ :=
  bilin_step1 b₁ b₂ (fun x k₁ ↦ ∑ k₂, F x k₁ k₂) fun k₁ ↦ bilin_step1 b₁ b₂ (F · k₁) (h k₁)

private theorem bilin_step3 {ι₁ ι₂ κ₁ κ₂ κ₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    [Fintype κ₂] [Fintype κ₃] (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W)
    (F : W → κ₁ → κ₂ → κ₃ → ℝ)
    (h : ∀ k₁ k₂ k₃, ∑ i, F (b₁ i) k₁ k₂ k₃ = ∑ j, F (b₂ j) k₁ k₂ k₃) :
    ∑ i, ∑ k₁, ∑ k₂, ∑ k₃, F (b₁ i) k₁ k₂ k₃ = ∑ j, ∑ k₁, ∑ k₂, ∑ k₃, F (b₂ j) k₁ k₂ k₃ :=
  bilin_step1 b₁ b₂ (fun x k₁ ↦ ∑ k₂, ∑ k₃, F x k₁ k₂ k₃)
    fun k₁ ↦ bilin_step2 b₁ b₂ (F · k₁) (h k₁)

private theorem bilin_step4 {ι₁ ι₂ κ₁ κ₂ κ₃ κ₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    [Fintype κ₂] [Fintype κ₃] [Fintype κ₄] (b₁ : OrthonormalBasis ι₁ ℝ W)
    (b₂ : OrthonormalBasis ι₂ ℝ W) (F : W → κ₁ → κ₂ → κ₃ → κ₄ → ℝ)
    (h : ∀ k₁ k₂ k₃ k₄, ∑ i, F (b₁ i) k₁ k₂ k₃ k₄ = ∑ j, F (b₂ j) k₁ k₂ k₃ k₄) :
    ∑ i, ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, F (b₁ i) k₁ k₂ k₃ k₄ =
      ∑ j, ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, F (b₂ j) k₁ k₂ k₃ k₄ :=
  bilin_step1 b₁ b₂ (fun x k₁ ↦ ∑ k₂, ∑ k₃, ∑ k₄, F x k₁ k₂ k₃ k₄)
    fun k₁ ↦ bilin_step3 b₁ b₂ (F · k₁) (h k₁)

private theorem bilin_step5 {ι₁ ι₂ κ₁ κ₂ κ₃ κ₄ κ₅ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] [Fintype κ₃] [Fintype κ₄] [Fintype κ₅]
    (b₁ : OrthonormalBasis ι₁ ℝ W) (b₂ : OrthonormalBasis ι₂ ℝ W)
    (F : W → κ₁ → κ₂ → κ₃ → κ₄ → κ₅ → ℝ)
    (h : ∀ k₁ k₂ k₃ k₄ k₅, ∑ i, F (b₁ i) k₁ k₂ k₃ k₄ k₅ = ∑ j, F (b₂ j) k₁ k₂ k₃ k₄ k₅) :
    ∑ i, ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, ∑ k₅, F (b₁ i) k₁ k₂ k₃ k₄ k₅ =
      ∑ j, ∑ k₁, ∑ k₂, ∑ k₃, ∑ k₄, ∑ k₅, F (b₂ j) k₁ k₂ k₃ k₄ k₅ :=
  bilin_step1 b₁ b₂ (fun x k₁ ↦ ∑ k₂, ∑ k₃, ∑ k₄, ∑ k₅, F x k₁ k₂ k₃ k₄ k₅)
    fun k₁ ↦ bilin_step4 b₁ b₂ (F · k₁) (h k₁)
end BilinStep

private def quadL1 (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v₂ v₃ v₄ : W) : W →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ T x v₂ v₃ v₄, map_add' := fun _ _ ↦ by simp [map_add],
    map_smul' := fun _ _ ↦ by simp [map_smul] }

private def quadL2 (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v₁ v₃ v₄ : W) : W →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ T v₁ x v₃ v₄, map_add' := fun _ _ ↦ by simp [map_add],
    map_smul' := fun _ _ ↦ by simp [map_smul] }

private def quadL3 (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v₁ v₂ v₄ : W) : W →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ T v₁ v₂ x v₄, map_add' := fun _ _ ↦ by simp [map_add],
    map_smul' := fun _ _ ↦ by simp [map_smul] }

/-- Orthonormal-basis formula for `quadCubicI₁`. -/
theorem quadCubicI₁_eq_sum {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) :
    quadCubicI₁ T =
      ∑ a, ∑ b', ∑ c, ∑ d, ∑ p, ∑ q,
        T (b a) (b b') (b c) (b d) * T (b a) (b b') (b p) (b q) *
          T (b c) (b d) (b p) (b q) := by
  let e := stdOrthonormalBasis ℝ W; rw [quadCubicI₁_def]
  change (∑ a, ∑ b', ∑ c, ∑ d, ∑ p, ∑ q,
      T (e a) (e b') (e c) (e d) * T (e a) (e b') (e p) (e q) * T (e c) (e d) (e p) (e q)) = _
  refine (bilin_step5 e b (fun x b' c d p q ↦ T x (e b') (e c) (e d) *
      T x (e b') (e p) (e q) * T (e c) (e d) (e p) (e q)) fun b' c d p q ↦
    sum_mul12 e b (quadL1 T (e b') (e c) (e d)) (quadL1 T (e b') (e p) (e q)) _).trans ?_
  refine Finset.sum_congr rfl fun a _ ↦ (bilin_step4 e b (fun x c d p q ↦ T (b a) x (e c) (e d) *
      T (b a) x (e p) (e q) * T (e c) (e d) (e p) (e q)) fun c d p q ↦
    sum_mul12 e b (quadL2 T (b a) (e c) (e d)) (quadL2 T (b a) (e p) (e q)) _).trans ?_
  refine Finset.sum_congr rfl fun b' _ ↦ (bilin_step3 e b (fun x d p q ↦
      T (b a) (b b') x (e d) * T (b a) (b b') (e p) (e q) * T x (e d) (e p) (e q)) fun d p q ↦
    sum_mul13 e b (quadL3 T (b a) (b b') (e d)) (quadL1 T (e d) (e p) (e q)) _).trans ?_
  refine Finset.sum_congr rfl fun c _ ↦ (bilin_step2 e b (fun x p q ↦
      T (b a) (b b') (b c) x * T (b a) (b b') (e p) (e q) * T (b c) x (e p) (e q)) fun p q ↦
    sum_mul13 e b (T (b a) (b b') (b c)) (quadL2 T (b c) (e p) (e q)) _).trans ?_
  refine Finset.sum_congr rfl fun d _ ↦ (bilin_step1 e b (fun x q ↦
      T (b a) (b b') (b c) (b d) * T (b a) (b b') x (e q) * T (b c) (b d) x (e q)) fun q ↦
    sum_mul23 e b (quadL3 T (b a) (b b') (e q)) (quadL3 T (b c) (b d) (e q)) _).trans ?_
  exact Finset.sum_congr rfl fun p _ ↦
    sum_mul23 e b (T (b a) (b b') (b p)) (T (b c) (b d) (b p)) _

/-- Orthonormal-basis formula for `quadCubicI₂`. -/
theorem quadCubicI₂_eq_sum {ι : Type*} [Fintype ι]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (b : OrthonormalBasis ι ℝ W) :
    quadCubicI₂ T =
      ∑ a, ∑ b', ∑ c, ∑ d, ∑ p, ∑ q,
        T (b a) (b b') (b c) (b d) * T (b a) (b p) (b c) (b q) *
          T (b b') (b p) (b q) (b d) := by
  let e := stdOrthonormalBasis ℝ W; rw [quadCubicI₂_def]
  change (∑ a, ∑ b', ∑ c, ∑ d, ∑ p, ∑ q,
      T (e a) (e b') (e c) (e d) * T (e a) (e p) (e c) (e q) * T (e b') (e p) (e q) (e d)) = _
  refine (bilin_step5 e b (fun x b' c d p q ↦ T x (e b') (e c) (e d) *
      T x (e p) (e c) (e q) * T (e b') (e p) (e q) (e d)) fun b' c d p q ↦
    sum_mul12 e b (quadL1 T (e b') (e c) (e d)) (quadL1 T (e p) (e c) (e q)) _).trans ?_
  refine Finset.sum_congr rfl fun a _ ↦ (bilin_step4 e b (fun x c d p q ↦ T (b a) x (e c) (e d) *
      T (b a) (e p) (e c) (e q) * T x (e p) (e q) (e d)) fun c d p q ↦
    sum_mul13 e b (quadL2 T (b a) (e c) (e d)) (quadL1 T (e p) (e q) (e d)) _).trans ?_
  refine Finset.sum_congr rfl fun b' _ ↦ (bilin_step3 e b (fun x d p q ↦
      T (b a) (b b') x (e d) * T (b a) (e p) x (e q) * T (b b') (e p) (e q) (e d)) fun d p q ↦
    sum_mul12 e b (quadL3 T (b a) (b b') (e d)) (quadL3 T (b a) (e p) (e q)) _).trans ?_
  refine Finset.sum_congr rfl fun c _ ↦ (bilin_step2 e b (fun x p q ↦
      T (b a) (b b') (b c) x * T (b a) (e p) (b c) (e q) * T (b b') (e p) (e q) x) fun p q ↦
    sum_mul13 e b (T (b a) (b b') (b c)) (T (b b') (e p) (e q)) _).trans ?_
  refine Finset.sum_congr rfl fun d _ ↦ (bilin_step1 e b (fun x q ↦
      T (b a) (b b') (b c) (b d) * T (b a) x (b c) (e q) * T (b b') x (e q) (b d)) fun q ↦
    sum_mul23 e b (quadL2 T (b a) (b c) (e q)) (quadL2 T (b b') (e q) (b d)) _).trans ?_
  exact Finset.sum_congr rfl fun p _ ↦
    sum_mul23 e b (T (b a) (b p) (b c)) (quadL3 T (b b') (b p) (b d)) _

@[simp, grind =] theorem quadCubicI₁_zero :
    quadCubicI₁ (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by simp [quadCubicI₁_def]

@[simp, grind =] theorem quadCubicI₂_zero :
    quadCubicI₂ (0 : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) = 0 := by simp [quadCubicI₂_def]

@[simp, grind =] theorem quadCubicI₁_smul (r : ℝ)
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadCubicI₁ (r • T) = r ^ 3 * quadCubicI₁ T := by
  simp only [quadCubicI₁_def, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  repeat' refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

@[simp, grind =] theorem quadCubicI₂_smul (r : ℝ)
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    quadCubicI₂ (r • T) = r ^ 3 * quadCubicI₂ T := by
  simp only [quadCubicI₂_def, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  repeat' refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

private theorem sum5_pull_last {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := by
  have h1 (a b c : ι) : (∑ d, ∑ e, f a b c d e) = ∑ e, ∑ d, f a b c d e := Finset.sum_comm
  have h2 (a b : ι) : (∑ c, ∑ e, ∑ d, f a b c d e) = ∑ e, ∑ c, ∑ d, f a b c d e := Finset.sum_comm
  have h3 (a : ι) :
      (∑ b, ∑ e, ∑ c, ∑ d, f a b c d e) = ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e := Finset.sum_comm
  simp_rw [h1, h2, h3]; exact Finset.sum_comm

private theorem sum4_pull_third {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  have h1 (a : ι) : (∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_comm
  simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h2 (a : ι) : (∑ b, ∑ d, f a b c d) = ∑ d, ∑ b, f a b c d := Finset.sum_comm
  simp_rw [h2]; exact Finset.sum_comm

private theorem sum6_pull_first {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ m, f i a b c d m) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ m, f i a b c d m := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Algebraic Bochner contraction identities for any 4-index array satisfying the algebraic
symmetries and first Bianchi identity of the Riemann curvature tensor. -/
theorem algebraicCurvature_bochner_contraction {ι : Type*} [Fintype ι]
    (T : ι → ι → ι → ι → ℝ)
    (h₁ : ∀ a b c d, T a b c d = -T b a c d)
    (h₂ : ∀ a b c d, T a b c d = -T a b d c)
    (h₃ : ∀ a b c d, T a b c d = T c d a b)
    (hcyc : ∀ a b c d, T a b c d + T b c a d + T c a b d = 0) :
    (-2 * ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ m, T i a b m * T i m c d * T a b c d =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, T a b c d * T a b p q * T c d p q) ∧
    (-2 * ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ m, T i a c m * T i b m d * T a b c d =
      -2 * ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, T a b c d * T a p c q * T b p q d) ∧
    (-2 * ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ m, T i a d m * T i b c m * T a b c d =
      -2 * ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, T a b c d * T a p c q * T b p q d) := by
  have hp1_pair (i m c d : ι) :
      2 * ∑ a, ∑ b, T i a b m * T a b c d = - ∑ a, ∑ b, T a b i m * T a b c d := by
    have hswap : ∑ a, ∑ b, T i a b m * T a b c d = - ∑ a, ∑ b, T i b a m * T a b c d := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [h₁ a b c d]; ring
    rw [two_mul]; nth_rw 2 [hswap]
    simp_rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← sub_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have := hcyc i a b m; have := h₁ b i a m
    rw [show T i a b m - T i b a m = -T a b i m by linarith]; ring
  have hp1 : -2 * ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ m, T i a b m * T i m c d * T a b c d =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, T a b c d * T a b p q * T c d p q := by
    have hreord1 : ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ m, T i a b m * T i m c d * T a b c d =
        ∑ i, ∑ m, ∑ c, ∑ d, (∑ a, ∑ b, T i a b m * T a b c d) * T i m c d := by
      refine Finset.sum_congr rfl fun i _ ↦ (sum5_pull_last _).trans <|
        Finset.sum_congr rfl fun m _ ↦ (sum4_pull_third _).trans <|
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      simp_rw [Finset.sum_mul]; repeat' refine Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    have hreord2 : ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, T a b c d * T a b p q * T c d p q =
        ∑ p, ∑ q, ∑ c, ∑ d, (∑ a, ∑ b, T a b p q * T a b c d) * T p q c d := by
      simp_rw [show ∀ a b, (∑ c, ∑ d, ∑ p, ∑ q, T a b c d * T a b p q * T c d p q) =
          ∑ p, ∑ q, ∑ c, ∑ d, T a b c d * T a b p q * T c d p q from fun _ _ ↦ sum4_pull_third _]
      rw [sum4_pull_third]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
        (sum4_pull_third _).trans <| Finset.sum_congr rfl fun c _ ↦
          Finset.sum_congr rfl fun d _ ↦ ?_
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [h₃ c d p q]; ring
    rw [hreord1, hreord2]; simp_rw [Finset.mul_sum]
    repeat' refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [show -2 * ((∑ a, ∑ b, T _ a b _ * T a b _ _) * T _ _ _ _) =
        -(2 * ∑ a, ∑ b, T _ a b _ * T a b _ _) * T _ _ _ _ by ring, hp1_pair]; ring
  have hp2_inner : ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ m, T i a c m * T i b m d * T a b c d =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ p, ∑ q, T a b c d * T a p c q * T b p q d := by
    rw [sum6_pull_first (fun i a b c d m ↦ T i a c m * T i b m d * T a b c d)]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [h₁ p a c q, h₁ p b q d]; ring
  have hp3_mid : ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ m, T i a d m * T i b c m * T a b c d =
      ∑ i, ∑ a, ∑ b, ∑ c, ∑ d, ∑ m, T i a c m * T i b m d * T a b c d := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦
      Finset.sum_congr rfl fun m _ ↦ ?_
    rw [h₂ a b c d, h₂ i b m d]; ring
  exact ⟨hp1, congrArg (-2 * ·) hp2_inner, congrArg (-2 * ·) (hp3_mid.trans hp2_inner)⟩

end CubicInvariants

/-! ### 2. Symmetries and Covariant Derivatives of `riemannTensorCLM` -/

section RiemannTensorSymmetries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

/-- Identification of `riemannTensorCLM` with `CovariantDerivative.riemannCurvatureTensor`. -/
theorem riemannTensorCLM_eq_riemannCurvatureTensor (x : M) (u v w z : TangentSpace I x) :
    riemannTensorCLM I M x u v w z =
      (leviCivitaConnection I M).riemannCurvatureTensor x u v w z := by
  rw [riemannTensorCLM_apply, CovariantDerivative.riemannCurvatureTensor_apply]

theorem riemannTensorCLM_antisymm_first (x : M) (u v w z : TangentSpace I x) :
    riemannTensorCLM I M x u v w z = -riemannTensorCLM I M x v u w z := by
  simp only [riemannTensorCLM_eq_riemannCurvatureTensor I M]
  exact (leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first x u v w z

theorem riemannTensorCLM_antisymm_last (x : M) (u v w z : TangentSpace I x) :
    riemannTensorCLM I M x u v w z = -riemannTensorCLM I M x u v z w := by
  simp only [riemannTensorCLM_eq_riemannCurvatureTensor I M]
  exact (isMetricCompatible_leviCivitaConnection I).riemannCurvatureTensor_antisymm_last
    (leviCivitaConnection I M) x u v w z

theorem riemannTensorCLM_swap_pairs (x : M) (u v w z : TangentSpace I x) :
    riemannTensorCLM I M x u v w z = riemannTensorCLM I M x w z u v := by
  simp only [riemannTensorCLM_eq_riemannCurvatureTensor I M]
  exact (isMetricCompatible_leviCivitaConnection I).riemannCurvatureTensor_swap_pairs
    (leviCivitaConnection I M) (torsion_leviCivitaConnection_eq_zero I) x u v w z

theorem riemannTensorCLM_cyclic_eq_zero (x : M) (u v w z : TangentSpace I x) :
    riemannTensorCLM I M x u v w z + riemannTensorCLM I M x v w u z +
      riemannTensorCLM I M x w u v z = 0 := by
  simp only [riemannTensorCLM_eq_riemannCurvatureTensor I M]
  exact (leviCivitaConnection I M).riemannCurvatureTensor_cyclic_eq_zero
    (torsion_leviCivitaConnection_eq_zero I) x u v w z

theorem sum_riemannTensorCLM_eq_ricciTensor {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    ∑ j, riemannTensorCLM I M x (b j) u v (b j) =
      (leviCivitaConnection I M).ricciTensor x u v := by
  simp_rw [riemannTensorCLM_eq_riemannCurvatureTensor I M]
  exact ((leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x b u v).symm

/-- Agreement of the `CovForm` squared Frobenius norm of `riemannTensorCLM` with
`quadHilbertSchmidtNormSq` of `riemannCurvatureTensor`. -/
theorem covFormNormSq_riemannTensorCLM_eq_quadHilbertSchmidtNormSq (x : M) :
    covFormNormSq I M 3 (riemannTensorCLM I M x) =
      LinearMap.BilinForm.quadHilbertSchmidtNormSq
        ((leviCivitaConnection I M).riemannCurvatureTensor x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [covFormNormSq_def, covFormInner_succ_eq_sum I M 2 b,
    LinearMap.BilinForm.quadHilbertSchmidtNormSq_eq_sum _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [covFormInner_succ_eq_sum I M 1 b]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [covFormInner_succ_eq_sum I M 0 b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [covFormInner_zero_eq_sum I M b]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [riemannTensorCLM_eq_riemannCurvatureTensor I M, sq]

private def vec4 {α : Type*} (v₀ v₁ v₂ v₃ : α) : Fin 4 → α
  | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃

private theorem vec4_upd0 {α : Type*} (a' a b c d : α) :
    Function.update (vec4 a b c d) 0 a' = vec4 a' b c d := by ext i; fin_cases i <;> rfl

private theorem vec4_upd1 {α : Type*} (b' a b c d : α) :
    Function.update (vec4 a b c d) 1 b' = vec4 a b' c d := by ext i; fin_cases i <;> rfl

private theorem vec4_upd2 {α : Type*} (c' a b c d : α) :
    Function.update (vec4 a b c d) 2 c' = vec4 a b c' d := by ext i; fin_cases i <;> rfl

private theorem vec4_upd3 {α : Type*} (d' a b c d : α) :
    Function.update (vec4 a b c d) 3 d' = vec4 a b c d' := by ext i; fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] in
private theorem evalCov_three {x : M} (T : CovForm I M 3 x) (v : Fin 4 → TangentSpace I x) :
    evalCov I M 3 T v = T (v 0) (v 1) (v 2) (v 3) := by
  rw [evalCov_succ I M 2, evalCov_succ I M 1, evalCov_succ I M 0, evalCov_zero I M]; rfl

private theorem evalCov_riemannTensorCLM_vec4 {x : M} (a b c d : TangentSpace I x) :
    evalCov I M 3 (riemannTensorCLM I M x) (vec4 a b c d) =
      ⟪(leviCivitaConnection I M).curvatureTensor x a b c, d⟫_ℝ :=
  evalCov_riemannTensorCLM I M (vec4 a b c d)

/-- Pointwise evaluation of the first covariant derivative of `riemannTensorCLM`:
`(∇_d Rm)(u, v, w, z) = ⟪(∇_d R)(u, v) w, z⟫_ℝ`. -/
theorem covFormDeriv_riemannTensorCLM_apply (x : M) (d u v w z : TangentSpace I x) :
    covFormDeriv I M 3 (riemannTensorCLM I M) x d u v w z =
      ⟪(leviCivitaConnection I M).derivCurvatureTensor
        (leviCivitaConnection I M) x d u v w, z⟫_ℝ := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  let vec : Fin 4 → Π y : M, TangentSpace I y := vec4 U V W Z
  have hvec (i : Fin 4) : MDifferentiableAt I I.tangent (T% (vec i)) x := by
    fin_cases i
    exacts [(hU x).mdifferentiableAt (by simp), (hV x).mdifferentiableAt (by simp),
      (hW x).mdifferentiableAt (by simp), (hZ x).mdifferentiableAt (by simp)]
  have h1 := evalCov_covFormConnOfCov I M (leviCivitaConnection I M) 3
    ((contMDiff_riemannTensorCLM I M x).mdifferentiableAt (by simp)) hvec d
  have hfun : (fun y ↦ evalCov I M 3 (riemannTensorCLM I M y) (fun i ↦ vec i y)) =
      fun y ↦ ⟪(leviCivitaConnection I M).curvatureTensor y (U y) (V y) (W y), Z y⟫_ℝ :=
    funext fun y ↦ by
      have hy : (fun i ↦ vec i y) = vec4 (U y) (V y) (W y) (Z y) := by
        ext i; fin_cases i <;> rfl
      rw [hy, evalCov_riemannTensorCLM_vec4 I M]
  have hvx : (fun i ↦ vec i x) = vec4 (U x) (V x) (W x) (Z x) := by ext i; fin_cases i <;> rfl
  rw [← covFormConn_def, ← covFormDeriv_apply, hvx, evalCov_three I M] at h1
  rw [hfun, Fin.sum_univ_four] at h1; dsimp only [vec, vec4] at h1
  rw [vec4_upd0, vec4_upd1, vec4_upd2, vec4_upd3,
    evalCov_riemannTensorCLM_vec4 I M, evalCov_riemannTensorCLM_vec4 I M,
    evalCov_riemannTensorCLM_vec4 I M, evalCov_riemannTensorCLM_vec4 I M] at h1
  have h2 := (isMetricCompatible_leviCivitaConnection I).inner_derivCurvatureTensor
    (leviCivitaConnection I M) x d hU hV hW hZ
  linarith

theorem covFormDeriv_riemannTensorCLM_antisymm_first (x : M) (d u v w z : TangentSpace I x) :
    covFormDeriv I M 3 (riemannTensorCLM I M) x d u v w z =
      -covFormDeriv I M 3 (riemannTensorCLM I M) x d v u w z := by
  simp only [covFormDeriv_riemannTensorCLM_apply I M]
  rw [(leviCivitaConnection I M).derivCurvatureTensor_antisymm (leviCivitaConnection I M) x d u v,
    LinearMap.neg_apply, inner_neg_left]

theorem covFormDeriv_riemannTensorCLM_antisymm_last (x : M) (d u v w z : TangentSpace I x) :
    covFormDeriv I M 3 (riemannTensorCLM I M) x d u v w z =
      -covFormDeriv I M 3 (riemannTensorCLM I M) x d u v z w := by
  simp only [covFormDeriv_riemannTensorCLM_apply I M]
  rw [(isMetricCompatible_leviCivitaConnection I).inner_derivCurvatureTensor_eq_neg
    (leviCivitaConnection I M) x d u v w z, real_inner_comm]

theorem covFormDeriv_riemannTensorCLM_swap_pairs (x : M) (d u v w z : TangentSpace I x) :
    covFormDeriv I M 3 (riemannTensorCLM I M) x d u v w z =
      covFormDeriv I M 3 (riemannTensorCLM I M) x d w z u v := by
  simp only [covFormDeriv_riemannTensorCLM_apply I M]
  exact (isMetricCompatible_leviCivitaConnection I).inner_derivCurvatureTensor_swap_pairs
    (torsion_leviCivitaConnection_eq_zero I) x d u v w z

/-- Differential second Bianchi identity for `covFormDeriv 3 riemannTensorCLM`. -/
theorem covFormDeriv_riemannTensorCLM_second_bianchi (x : M) (d u v w z : TangentSpace I x) :
    covFormDeriv I M 3 (riemannTensorCLM I M) x d u v w z +
      covFormDeriv I M 3 (riemannTensorCLM I M) x u v d w z +
      covFormDeriv I M 3 (riemannTensorCLM I M) x v d u w z = 0 := by
  simp only [covFormDeriv_riemannTensorCLM_apply I M]
  have h := (leviCivitaConnection I M).derivCurvatureTensor_cyclic_eq_zero
    (leviCivitaConnection I M) (torsion_leviCivitaConnection_eq_zero I) x d u v
  have hw := congrArg (fun L : TangentSpace I x →ₗ[ℝ] TangentSpace I x ↦ ⟪L w, z⟫_ℝ) h
  simpa only [LinearMap.add_apply, LinearMap.zero_apply, inner_add_left, inner_zero_left] using hw

end RiemannTensorSymmetries

/-! ### 3. Harmonic Curvature for Einstein Manifolds Away from Dimension 2 -/

section EinsteinHarmonic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

/-- On an Einstein manifold of dimension `n ≠ 2`, the Levi-Civita covariant derivative of the
Ricci tensor vanishes identically at every point (`∇ Ric = 0`), without requiring
connectedness. -/
theorem derivRicciTensor_eq_zero_of_isEinstein (hdim : Module.finrank ℝ E ≠ 2)
    (heinst : (leviCivitaConnection I M).IsEinstein) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x u v w = 0 := by
  let a : M → ℝ := fun y ↦ (leviCivitaConnection I M).scalarCurvature y / (Module.finrank ℝ E : ℝ)
  have ha : ∀ y : M,
      (leviCivitaConnection I M).ricciTensor y = a y • innerₗ (TangentSpace I y) := fun y ↦
    ((leviCivitaConnection I M).isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul y).mp
      (heinst.isEinsteinAt y)
  have hda : mfderiv I 𝓘(ℝ) a x = 0 :=
    (CovariantDerivative.hasMFDerivAt_zero_of_ricciTensor_eq_smul_inner
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)
      hdim (Filter.Eventually.of_forall ha)).mfderiv
  have ha_sm : ContMDiff I 𝓘(ℝ) ∞ a :=
    ((leviCivitaConnection I M).contMDiff_scalarCurvature).div_const (Module.finrank ℝ E : ℝ)
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hBmd : MDifferentiableAt I I.tangent (T% B) x := (hB x).mdifferentiableAt (by simp)
  have hCmd : MDifferentiableAt I I.tangent (T% C) x := (hC x).mdifferentiableAt (by simp)
  have hBC_sm : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪B y, C y⟫_ℝ) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id) hB hC
  have hBC_md := (hBC_sm x).mdifferentiableAt (by simp)
  have hd_inner : mvfderiv I (fun y ↦ ⟪B y, C y⟫_ℝ) x w =
      ⟪leviCivitaConnection I M B x w, C x⟫_ℝ + ⟪B x, leviCivitaConnection I M C x w⟫_ℝ := by
    simpa only [extend_apply_self] using
      (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (extend E w) hBmd hCmd
  have hfun : (fun y ↦ (leviCivitaConnection I M).ricciTensor y (B y) (C y)) =
      a * fun y ↦ ⟪B y, C y⟫_ℝ := funext fun y ↦ by simp [ha y]
  rw [(leviCivitaConnection I M).derivRicciTensor_apply hBmd hCmd w, hfun,
    mvfderiv_mul ((ha_sm x).mdifferentiableAt (by simp)) hBC_md]
  have hmv_a : mvfderiv I a x w = 0 := by rw [mvfderiv_apply_eq_mfderiv_apply, hda]; rfl
  simp only [add_apply, smul_apply, smul_eq_mul, hmv_a, hd_inner, ha x,
    LinearMap.smul_apply, innerₗ_apply_apply]; ring

/-- An Einstein manifold of dimension `n ≠ 2` has harmonic curvature (`δ Rm = 0`), without
requiring connectedness. -/
theorem hasHarmonicCurvature_of_isEinstein (hdim : Module.finrank ℝ E ≠ 2)
    (heinst : (leviCivitaConnection I M).IsEinstein) : HasHarmonicCurvature I M := by
  rw [hasHarmonicCurvature_iff_hasCodazziRicci, hasCodazziRicci_def]; intro x u v w
  rw [derivRicciTensor_eq_zero_of_isEinstein hdim heinst x u v w,
    derivRicciTensor_eq_zero_of_isEinstein hdim heinst x u w v]

end EinsteinHarmonic

/-! ### 4. Second Derivative Commutation, Divergence, and Differential Bochner Identity -/

section DifferentialBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

private theorem evalCov_secondCovFormDeriv_comp_perm (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (V : Fin (p + 2) → Π y : M, TangentSpace I y) (hV : ∀ i, CMDiff ∞ (T% (V i)))
    (x : M) (e : TangentSpace I x) (σ : Equiv.Perm (Fin (p + 2))) :
    evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons e ((fun i ↦ V i x) ∘ σ)) =
      mvfderiv I (fun y ↦ evalCov I M (p + 1) (covFormDeriv I M p T y)
        (fun i ↦ V (σ i) y)) x e -
      ∑ j : Fin (p + 2), evalCov I M (p + 1) (covFormDeriv I M p T x)
        ((Function.update (fun i ↦ V i x) j (leviCivitaConnection I M (V j) x e)) ∘ σ) := by
  let S := covFormDeriv I M p T
  have hS := contMDiff_covFormDeriv I M p hT
  have hL : evalCov I M (p + 1) (covFormDeriv I M (p + 1) S x e) ((fun i ↦ V i x) ∘ σ) =
      evalCov I M (p + 1) (covFormConnOfCov I M (leviCivitaConnection I M) (p + 1) S x e)
        (fun i ↦ V (σ i) x) := by rw [covFormDeriv_apply, covFormConn_def]; rfl
  rw [evalCov_cons I M (p + 1), hL, evalCov_covFormConnOfCov I M (leviCivitaConnection I M)
    (p + 1) ((hS x).mdifferentiableAt (by simp))
    (fun i ↦ (hV (σ i) x).mdifferentiableAt (by simp)) e]
  congr 1; refine Fintype.sum_equiv σ _ _ fun s ↦ ?_
  congr 1; ext i; by_cases hi : i = s
  · subst hi; simp
  · simp [Function.update_of_ne hi, Function.update_of_ne (σ.injective.ne hi)]

private theorem secondCovFormDeriv_perm_eq_neg (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (σ : Equiv.Perm (Fin (p + 2)))
    (hneg : ∀ (y : M) (v : Fin (p + 2) → TangentSpace I y),
      evalCov I M (p + 1) (covFormDeriv I M p T y) (v ∘ σ) =
        -evalCov I M (p + 1) (covFormDeriv I M p T y) v)
    (x : M) (e : TangentSpace I x) (v : Fin (p + 2) → TangentSpace I x) :
    evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons e (v ∘ σ)) =
      -evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons e v) := by
  choose V hV hVx using fun i : Fin (p + 2) ↦ exists_contMDiff_section_eq I E ∞ (v i)
  have hv : v = fun i ↦ V i x := funext fun i ↦ (hVx i).symm
  have h1 := evalCov_secondCovFormDeriv_comp_perm I M p hT V hV x e (Equiv.refl _)
  simp only [Equiv.coe_refl, Function.comp_id, id_eq] at h1
  have hfun : (fun y ↦ evalCov I M (p + 1) (covFormDeriv I M p T y) (fun i ↦ V (σ i) y)) =
      fun y ↦ -evalCov I M (p + 1) (covFormDeriv I M p T y) (fun i ↦ V i y) :=
    funext fun y ↦ hneg y (fun i ↦ V i y)
  have hsum : ∑ j, evalCov I M (p + 1) (covFormDeriv I M p T x)
        ((Function.update (fun i ↦ V i x) j (leviCivitaConnection I M (V j) x e)) ∘ σ) =
      -∑ j, evalCov I M (p + 1) (covFormDeriv I M p T x)
        (Function.update (fun i ↦ V i x) j (leviCivitaConnection I M (V j) x e)) := by
    simp_rw [hneg x _, Finset.sum_neg_distrib]
  rw [hv, evalCov_secondCovFormDeriv_comp_perm I M p hT V hV x e σ,
    hfun, mvfderiv_fun_neg, neg_apply, hsum, h1]; ring

private theorem secondCovFormDeriv_cyclic_eq_zero (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (σ₁ σ₂ σ₃ : Equiv.Perm (Fin (p + 2)))
    (hcyc : ∀ (y : M) (v : Fin (p + 2) → TangentSpace I y),
      evalCov I M (p + 1) (covFormDeriv I M p T y) (v ∘ σ₁) +
        evalCov I M (p + 1) (covFormDeriv I M p T y) (v ∘ σ₂) +
        evalCov I M (p + 1) (covFormDeriv I M p T y) (v ∘ σ₃) = 0)
    (x : M) (e : TangentSpace I x) (v : Fin (p + 2) → TangentSpace I x) :
    evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons e (v ∘ σ₁)) +
      evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons e (v ∘ σ₂)) +
      evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons e (v ∘ σ₃)) = 0 := by
  choose V hV hVx using fun i : Fin (p + 2) ↦ exists_contMDiff_section_eq I E ∞ (v i)
  have hv : v = fun i ↦ V i x := funext fun i ↦ (hVx i).symm
  have hS := contMDiff_covFormDeriv I M p hT
  let f (σ : Equiv.Perm (Fin (p + 2))) (y : M) : ℝ :=
    evalCov I M (p + 1) (covFormDeriv I M p T y) (fun i ↦ V (σ i) y)
  have hf_md (σ : Equiv.Perm (Fin (p + 2))) : MDifferentiableAt I 𝓘(ℝ) (f σ) x :=
    (((contMDiff_covForm_iff I M (p + 1)).1 hS (fun i ↦ V (σ i))
      (fun i ↦ hV (σ i))) x).mdifferentiableAt (by simp)
  have hm_sum : mvfderiv I (f σ₁) x e + mvfderiv I (f σ₂) x e + mvfderiv I (f σ₃) x e = 0 := by
    have hz : mvfderiv I (fun y ↦ f σ₁ y + f σ₂ y + f σ₃ y) x e = 0 := by
      rw [show (fun y ↦ f σ₁ y + f σ₂ y + f σ₃ y) = fun _ ↦ (0 : ℝ) from
        funext fun y ↦ hcyc y (fun i ↦ V i y), mvfderiv_const]; rfl
    have ha1 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L e)
      (mvfderiv_fun_add ((hf_md σ₁).add (hf_md σ₂)) (hf_md σ₃))
    have ha2 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L e)
      (mvfderiv_fun_add (hf_md σ₁) (hf_md σ₂))
    change mvfderiv I (fun y ↦ f σ₁ y + f σ₂ y + f σ₃ y) x e =
      mvfderiv I (fun y ↦ f σ₁ y + f σ₂ y) x e + mvfderiv I (f σ₃) x e at ha1
    change mvfderiv I (fun y ↦ f σ₁ y + f σ₂ y) x e =
      mvfderiv I (f σ₁) x e + mvfderiv I (f σ₂) x e at ha2
    linarith
  have hcorr : ∑ j, (evalCov I M (p + 1) (covFormDeriv I M p T x)
        ((Function.update (fun i ↦ V i x) j (leviCivitaConnection I M (V j) x e)) ∘ σ₁) +
      evalCov I M (p + 1) (covFormDeriv I M p T x)
        ((Function.update (fun i ↦ V i x) j (leviCivitaConnection I M (V j) x e)) ∘ σ₂) +
      evalCov I M (p + 1) (covFormDeriv I M p T x)
        ((Function.update (fun i ↦ V i x) j (leviCivitaConnection I M (V j) x e)) ∘ σ₃)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hcyc x _
  simp_rw [hv, evalCov_secondCovFormDeriv_comp_perm I M p hT V hV x e]
  simp only [Finset.sum_add_distrib] at hcorr
  change mvfderiv I (f σ₁) x e - _ + (mvfderiv I (f σ₂) x e - _) +
    (mvfderiv I (f σ₃) x e - _) = 0
  linarith

omit [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] in
private def evalCovConsBilin {q : ℕ} {x : M} (T : CovForm I M (q + 1) x)
    (w : Fin q → TangentSpace I x) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  have h0 (c u : TangentSpace I x) :
      Function.update (Fin.cons (α := fun _ ↦ TangentSpace I x) 0 (Fin.cons c w)) 0 u =
        Fin.cons u (Fin.cons c w) := by ext s; exact Fin.cases rfl (fun _ ↦ rfl) s
  have h1 (a u : TangentSpace I x) :
      Function.update (Fin.cons (α := fun _ ↦ TangentSpace I x) a (Fin.cons 0 w)) 1 u =
        Fin.cons a (Fin.cons u w) := by
    ext s; exact Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl) s
  LinearMap.mk₂ ℝ (fun a c ↦ evalCov I M (q + 1) T (Fin.cons a (Fin.cons c w)))
    (fun a₁ a₂ c ↦ by
      simpa only [h0] using
        evalCov_update_add I M (q + 1) T 0 (Fin.cons 0 (Fin.cons c w)) a₁ a₂)
    (fun r a c ↦ by
      simpa only [h0, smul_eq_mul] using
        evalCov_update_smul I M (q + 1) T 0 (Fin.cons 0 (Fin.cons c w)) r a)
    (fun a c₁ c₂ ↦ by
      simpa only [h1] using
        evalCov_update_add I M (q + 1) T 1 (Fin.cons a (Fin.cons 0 w)) c₁ c₂)
    (fun r a c ↦ by
      simpa only [h1, smul_eq_mul] using
        evalCov_update_smul I M (q + 1) T 1 (Fin.cons a (Fin.cons 0 w)) r c)

private theorem sum_secondCovFormDeriv_diag_eq_zero {ι : Type*} [Fintype ι] (q : ℕ)
    {T : Π x : M, CovForm I M q x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E q)) ∞ (covFormSection I M q T))
    (hdiv : ∀ (y : M) {κ : Type} [Fintype κ]
      (b' : OrthonormalBasis κ ℝ (TangentSpace I y)) (w : Fin q → TangentSpace I y),
      ∑ j, evalCov I M (q + 1) (covFormDeriv I M q T y)
        (Fin.cons (b' j) (Fin.cons (b' j) w)) = 0)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (e : TangentSpace I x)
    (w : Fin q → TangentSpace I x) :
    ∑ i, evalCov I M (q + 2) (covFormDeriv I M (q + 1) (covFormDeriv I M q T) x)
      (Fin.cons e (Fin.cons (b i) (Fin.cons (b i) w))) = 0 := by
  classical
  simp_rw [evalCov_cons I M (q + 1)]
  let S : Π y : M, CovForm I M (q + 1) y := covFormDeriv I M q T
  have hS := contMDiff_covFormDeriv I M q hT
  obtain ⟨U, hU, hU_orth, hskew⟩ := exists_contMDiff_orthonormal_frame_near I M x
  choose W hW hWx using fun k : Fin q ↦ exists_contMDiff_section_eq I E ∞ (w k)
  let vec (j : Fin (Module.finrank ℝ E)) : Fin (q + 2) → Π y : M, TangentSpace I y :=
    Fin.cons (U j) (Fin.cons (U j) W)
  have hcmd (j : Fin (Module.finrank ℝ E)) : ∀ s : Fin (q + 2), CMDiff ∞ (T% (vec j s)) :=
    Fin.cases (hU j) (Fin.cases (hU j) hW)
  let g (j : Fin (Module.finrank ℝ E)) (y : M) : ℝ :=
    evalCov I M (q + 1) (S y) (fun s ↦ vec j s y)
  have hg_md (j : Fin (Module.finrank ℝ E)) : MDifferentiableAt I 𝓘(ℝ) (g j) x :=
    (((contMDiff_covForm_iff I M (q + 1)).1 hS (vec j) (hcmd j)) x).mdifferentiableAt (by simp)
  have hg_ev : (fun y ↦ ∑ j : Fin (Module.finrank ℝ E), g j y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU_orth] with y hy
    refine Eq.trans ?_ (hdiv y (covFormOrthonormalBasis I M hy) (fun k ↦ W k y))
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g, vec, covFormOrthonormalBasis_apply]
    congr 1; ext s; exact Fin.cases rfl (Fin.cases rfl fun _ ↦ rfl) s
  have hsum_mv : ∑ j : Fin (Module.finrank ℝ E), mvfderiv I (g j) x e = 0 := by
    have h0 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L e) hg_ev.mvfderiv_eq
    rwa [mvfderiv_finset_sum_apply I M Finset.univ (fun j _ ↦ hg_md j) e, mvfderiv_const] at h0
  have hterm (j : Fin (Module.finrank ℝ E)) :
      evalCov I M (q + 1) (covFormDeriv I M (q + 1) S x e)
          (Fin.cons (U j x) (Fin.cons (U j x) w)) =
        mvfderiv I (g j) x e -
          (evalCov I M (q + 1) (S x)
              (Fin.cons (leviCivitaConnection I M (U j) x e) (Fin.cons (U j x) w)) +
            evalCov I M (q + 1) (S x)
              (Fin.cons (U j x) (Fin.cons (leviCivitaConnection I M (U j) x e) w))) -
          ∑ k : Fin q, evalCov I M (q + 1) (S x) (Fin.cons (U j x) (Fin.cons (U j x)
            (Function.update w k (leviCivitaConnection I M (W k) x e)))) := by
    have hL : evalCov I M (q + 1) (covFormDeriv I M (q + 1) S x e)
          (Fin.cons (U j x) (Fin.cons (U j x) w)) =
        evalCov I M (q + 1) (covFormConnOfCov I M (leviCivitaConnection I M) (q + 1) S x e)
          (fun s ↦ vec j s x) := by
      rw [covFormDeriv_apply, covFormConn_def]
      congr 1; ext s; exact Fin.cases rfl (Fin.cases rfl fun k ↦ (hWx k).symm) s
    rw [hL, evalCov_covFormConnOfCov I M (leviCivitaConnection I M) (q + 1)
      ((hS x).mdifferentiableAt (by simp)) (fun s ↦ (hcmd j s x).mdifferentiableAt (by simp)) e,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : Function.update (fun s ↦ vec j s x) 0 (leviCivitaConnection I M (vec j 0) x e) =
        Fin.cons (leviCivitaConnection I M (U j) x e) (Fin.cons (U j x) w) := by
      ext s; exact Fin.cases rfl (Fin.cases rfl fun k ↦ hWx k) s
    have h1 : Function.update (fun s ↦ vec j s x) (Fin.succ 0)
          (leviCivitaConnection I M (vec j (Fin.succ 0)) x e) =
        Fin.cons (U j x) (Fin.cons (leviCivitaConnection I M (U j) x e) w) := by
      ext s; exact Fin.cases rfl (Fin.cases rfl fun k ↦ hWx k) s
    have hrest (k : Fin q) : Function.update (fun s ↦ vec j s x) k.succ.succ
          (leviCivitaConnection I M (vec j k.succ.succ) x e) =
        Fin.cons (U j x) (Fin.cons (U j x)
          (Function.update w k (leviCivitaConnection I M (W k) x e))) := by
      ext s; refine Fin.cases rfl (Fin.cases rfl fun r ↦ ?_) s
      by_cases hr : r = k
      · subst hr; simp [vec]
      · simp [vec, Function.update, hr, Fin.succ_inj, hWx r]
    simp_rw [h0, h1, hrest]; change mvfderiv I (g j) x e - _ = _; ring
  have hcancel_U := sum_bilin_orthonormal_conn_eq_zero I M U hU_orth.self_of_nhds hskew
    (evalCovConsBilin I M (S x) w) e
  simp only [evalCovConsBilin, LinearMap.mk₂_apply] at hcancel_U
  have hdiv_at (k : Fin q) : ∑ j : Fin (Module.finrank ℝ E),
      evalCov I M (q + 1) (S x) (Fin.cons (U j x) (Fin.cons (U j x)
        (Function.update w k (leviCivitaConnection I M (W k) x e)))) = 0 := by
    simpa only [covFormOrthonormalBasis_apply] using hdiv x
      (covFormOrthonormalBasis I M hU_orth.self_of_nhds)
      (Function.update w k (leviCivitaConnection I M (W k) x e))
  have hU_sum : ∑ j : Fin (Module.finrank ℝ E), evalCov I M (q + 1)
      (covFormDeriv I M (q + 1) S x e) (Fin.cons (U j x) (Fin.cons (U j x) w)) = 0 := by
    simp_rw [hterm, Finset.sum_sub_distrib, hsum_mv, hcancel_U]
    rw [Finset.sum_comm]; simp_rw [hdiv_at]; norm_num
  simpa only [evalCovConsBilin, LinearMap.mk₂_apply, covFormOrthonormalBasis_apply, hU_sum] using
    (TauCeti.bilinFormTrace_eq_sum (evalCovConsBilin I M
      (covFormDeriv I M (q + 1) S x e) w) b).symm.trans (TauCeti.bilinFormTrace_eq_sum _
        (covFormOrthonormalBasis I M hU_orth.self_of_nhds))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] in
private theorem evalCov_four {x : M} (T : CovForm I M 4 x) (v : Fin 5 → TangentSpace I x) :
    evalCov I M 4 T v = T (v 0) (v 1) (v 2) (v 3) (v 4) := by
  rw [evalCov_succ I M 3, evalCov_three I M (T (v 0)) (Fin.tail v)]; rfl

private theorem evalCov_covFormDeriv_riemannTensorCLM (x : M) (v : Fin 5 → TangentSpace I x) :
    evalCov I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M) x) v =
      ⟪(leviCivitaConnection I M).derivCurvatureTensor
        (leviCivitaConnection I M) x (v 0) (v 1) (v 2) (v 3), v 4⟫_ℝ := by
  rw [evalCov_four I M]
  exact covFormDeriv_riemannTensorCLM_apply I M x (v 0) (v 1) (v 2) (v 3) (v 4)

private theorem evalCov_covFormDeriv_comm (p : ℕ) {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (x : M) (a c : TangentSpace I x) (v : Fin (p + 1) → TangentSpace I x) :
    evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons a (Fin.cons c v)) -
      evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons c (Fin.cons a v)) =
      - ∑ l : Fin (p + 1), evalCov I M p (T x)
        (Function.update v l ((leviCivitaConnection I M).curvatureTensor x a c (v l))) := by
  rw [evalCov_cons I M (p + 1), evalCov_cons I M p,
    evalCov_cons I M (p + 1), evalCov_cons I M p]
  exact covFormDeriv_comm_apply I M p hT x a c v

private theorem evalCov_covFormLaplacian_eq_sum {ι : Type*} [Fintype ι] (p : ℕ)
    {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : Fin (p + 1) → TangentSpace I x) :
    evalCov I M p (covFormLaplacian I M p T x) v =
      ∑ i, evalCov I M (p + 2) (covFormDeriv I M (p + 1) (covFormDeriv I M p T) x)
        (Fin.cons (b i) (Fin.cons (b i) v)) := by
  rw [covFormLaplacian_eq_sum_covFormDeriv I M p hT x b, evalCov_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [evalCov_cons I M (p + 1), evalCov_cons I M p]

omit [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M] in
private theorem covFormInner_three_eq_sum {ι : Type*} [Fintype ι] {x : M}
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (S T : CovForm I M 3 x) :
    covFormInner I M 3 S T =
      ∑ a, ∑ b', ∑ c, ∑ d, evalCov I M 3 S (vec4 (b a) (b b') (b c) (b d)) *
        evalCov I M 3 T (vec4 (b a) (b b') (b c) (b d)) := by
  rw [covFormInner_succ_eq_sum I M 2 b]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [covFormInner_succ_eq_sum I M 1 b]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [covFormInner_succ_eq_sum I M 0 b]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [covFormInner_zero_eq_sum I M b]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [evalCov_three, vec4]

private theorem cons_cons_vec4 {α : Type*} (a b c d e f : α) :
    Fin.cons a (Fin.cons b (vec4 c d e f)) = ![a, b, c, d, e, f] := by ext s; fin_cases s <;> rfl

private theorem cons_cons_cons3 {α : Type*} (a b c d e f : α) :
    Fin.cons a (Fin.cons b (Fin.cons c ![d, e, f])) = ![a, b, c, d, e, f] := by
  ext s; fin_cases s <;> rfl

/-- Antisymmetry of `∇² Rm` in its first pair of curvature arguments (`u, v`). -/
theorem secondDeriv_riemannTensorCLM_antisymm_first (x : M) (e d u v w z : TangentSpace I x) :
    evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M)) x)
        ![e, d, u, v, w, z] =
      -evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M)) x)
        ![e, d, v, u, w, z] := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap (1 : Fin 5) 2
  have hσ : σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ σ 3 = 3 ∧ σ 4 = 4 := by decide
  have heL : Fin.cons e (![d, v, u, w, z] ∘ σ) = ![e, d, u, v, w, z] := by
    rw [show ![d, v, u, w, z] ∘ σ = ![d, u, v, w, z] from by
      ext i; fin_cases i <;> simp [Function.comp_apply, hσ]]
    ext i; fin_cases i <;> rfl
  have heR : Fin.cons e ![d, v, u, w, z] = ![e, d, v, u, w, z] := by ext i; fin_cases i <;> rfl
  have h := secondCovFormDeriv_perm_eq_neg I M 3 (contMDiff_riemannTensorCLM I M) σ
    (fun y s ↦ by
      rw [evalCov_covFormDeriv_riemannTensorCLM I M, evalCov_covFormDeriv_riemannTensorCLM I M]
      simp only [Function.comp_apply, hσ]
      rw [(leviCivitaConnection I M).derivCurvatureTensor_antisymm (leviCivitaConnection I M)
        y (s 0) (s 2) (s 1), LinearMap.neg_apply, inner_neg_left])
    x e ![d, v, u, w, z]
  rwa [heL, heR] at h

/-- Differentiated second Bianchi identity for `∇² Rm`: cyclic sum over `(d, a, c)` vanishes. -/
theorem secondDeriv_riemannTensorCLM_second_bianchi (x : M)
    (e d a c v w : TangentSpace I x) :
    evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M)) x)
        ![e, d, a, c, v, w] +
      evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M)) x)
        ![e, a, c, d, v, w] +
      evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M)) x)
        ![e, c, d, a, v, w] = 0 := by
  let σ₁ : Equiv.Perm (Fin 5) := Equiv.refl (Fin 5)
  let σ₂ : Equiv.Perm (Fin 5) := (Equiv.swap (1 : Fin 5) 2).trans (Equiv.swap 0 1)
  let σ₃ : Equiv.Perm (Fin 5) := σ₂.symm
  have h2 : σ₂ 0 = 1 ∧ σ₂ 1 = 2 ∧ σ₂ 2 = 0 ∧ σ₂ 3 = 3 ∧ σ₂ 4 = 4 := by decide
  have h3 : σ₃ 0 = 2 ∧ σ₃ 1 = 0 ∧ σ₃ 2 = 1 ∧ σ₃ 3 = 3 ∧ σ₃ 4 = 4 := by decide
  have hc1 : Fin.cons e (![d, a, c, v, w] ∘ σ₁) = ![e, d, a, c, v, w] := by
    ext i; fin_cases i <;> rfl
  have hc2 : Fin.cons e (![d, a, c, v, w] ∘ σ₂) = ![e, a, c, d, v, w] := by
    rw [show ![d, a, c, v, w] ∘ σ₂ = ![a, c, d, v, w] from by
      ext i; fin_cases i <;> simp [Function.comp_apply, h2]]; ext i; fin_cases i <;> rfl
  have hc3 : Fin.cons e (![d, a, c, v, w] ∘ σ₃) = ![e, c, d, a, v, w] := by
    rw [show ![d, a, c, v, w] ∘ σ₃ = ![c, d, a, v, w] from by
      ext i; fin_cases i <;> simp [Function.comp_apply, h3]]; ext i; fin_cases i <;> rfl
  have h := secondCovFormDeriv_cyclic_eq_zero I M 3 (contMDiff_riemannTensorCLM I M) σ₁ σ₂ σ₃
    (fun y s ↦ by
      rw [evalCov_covFormDeriv_riemannTensorCLM I M, evalCov_covFormDeriv_riemannTensorCLM I M,
        evalCov_covFormDeriv_riemannTensorCLM I M]
      simp only [Function.comp_apply, h2, h3, Equiv.refl_apply, σ₁]
      have hbi := (leviCivitaConnection I M).derivCurvatureTensor_cyclic_eq_zero
        (leviCivitaConnection I M) (torsion_leviCivitaConnection_eq_zero I) y (s 0) (s 1) (s 2)
      simpa only [LinearMap.add_apply, LinearMap.zero_apply, inner_add_left, inner_zero_left]
        using congrArg (fun L : TangentSpace I y →ₗ[ℝ] TangentSpace I y ↦ ⟪L (s 3), s 4⟫_ℝ) hbi)
    x e ![d, a, c, v, w]
  rwa [hc1, hc2, hc3] at h

/-- On a Riemannian manifold with harmonic curvature (`δ Rm = 0`), the contraction of `∇² Rm`
with `δ Rm` vanishes: `∑ i, (∇_e ∇_{b_i} Rm)(b_i, u, v, w) = 0` in any orthonormal basis `b`. -/
theorem sum_secondDeriv_riemannTensorCLM_eq_zero_of_hasHarmonicCurvature {ι : Type*} [Fintype ι]
    (hharm : HasHarmonicCurvature I M) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (e u v w : TangentSpace I x) :
    ∑ i, evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M)) x)
      ![e, b i, b i, u, v, w] = 0 := by
  have h := sum_secondCovFormDeriv_diag_eq_zero I M 3 (contMDiff_riemannTensorCLM I M)
    (fun y κ _ b' w' ↦ by
      have hdiv := (hasHarmonicCurvature_iff_forall_basis (I := I) (M := M)).mp hharm y b'
        (w' 0) (w' 1) (w' 2)
      refine Eq.trans ?_ hdiv
      exact Finset.sum_congr rfl fun j _ ↦ by rw [evalCov_covFormDeriv_riemannTensorCLM I M]; rfl)
    x b e ![u, v, w]
  simpa only [cons_cons_cons3] using h

/-- Commutation formula for second covariant derivatives of `riemannTensorCLM` in an
orthonormal basis `b`. -/
theorem secondDeriv_riemannTensorCLM_sub_swap {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (a c v₀ v₁ v₂ v₃ : TangentSpace I x) :
    evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M)) x)
        ![a, c, v₀, v₁, v₂, v₃] -
      evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M)) x)
        ![c, a, v₀, v₁, v₂, v₃] =
      -(∑ m, riemannTensorCLM I M x a c v₀ (b m) * riemannTensorCLM I M x (b m) v₁ v₂ v₃ +
        ∑ m, riemannTensorCLM I M x a c v₁ (b m) * riemannTensorCLM I M x v₀ (b m) v₂ v₃ +
        ∑ m, riemannTensorCLM I M x a c v₂ (b m) * riemannTensorCLM I M x v₀ v₁ (b m) v₃ +
        ∑ m, riemannTensorCLM I M x a c v₃ (b m) * riemannTensorCLM I M x v₀ v₁ v₂ (b m)) := by
  have hcomm := evalCov_covFormDeriv_comm I M 3 (contMDiff_riemannTensorCLM I M) x a c
    (vec4 v₀ v₁ v₂ v₃)
  rw [cons_cons_vec4, cons_cons_vec4, Fin.sum_univ_four] at hcomm
  dsimp only [vec4] at hcomm; rw [hcomm]; congr 1
  have hrepr (w : TangentSpace I x) : (leviCivitaConnection I M).curvatureTensor x a c w =
      ∑ m, riemannTensorCLM I M x a c w (b m) • b m := by
    conv_lhs => rw [← b.sum_repr' ((leviCivitaConnection I M).curvatureTensor x a c w)]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [real_inner_comm, ← riemannTensorCLM_apply]
  have ht0 : evalCov I M 3 (riemannTensorCLM I M x) (Function.update (vec4 v₀ v₁ v₂ v₃) 0
      ((leviCivitaConnection I M).curvatureTensor x a c v₀)) =
      ∑ m, riemannTensorCLM I M x a c v₀ (b m) * riemannTensorCLM I M x (b m) v₁ v₂ v₃ := by
    rw [vec4_upd0, evalCov_three I M]; dsimp only [vec4]
    rw [hrepr v₀, riemannTensorCLM_eq_riemannCurvatureTensor I M, map_sum]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      riemannTensorCLM_eq_riemannCurvatureTensor I M]
  have ht1 : evalCov I M 3 (riemannTensorCLM I M x) (Function.update (vec4 v₀ v₁ v₂ v₃) 1
      ((leviCivitaConnection I M).curvatureTensor x a c v₁)) =
      ∑ m, riemannTensorCLM I M x a c v₁ (b m) * riemannTensorCLM I M x v₀ (b m) v₂ v₃ := by
    rw [vec4_upd1, evalCov_three I M]; dsimp only [vec4]
    rw [hrepr v₁, riemannTensorCLM_eq_riemannCurvatureTensor I M, map_sum]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      riemannTensorCLM_eq_riemannCurvatureTensor I M]
  have ht2 : evalCov I M 3 (riemannTensorCLM I M x) (Function.update (vec4 v₀ v₁ v₂ v₃) 2
      ((leviCivitaConnection I M).curvatureTensor x a c v₂)) =
      ∑ m, riemannTensorCLM I M x a c v₂ (b m) * riemannTensorCLM I M x v₀ v₁ (b m) v₃ := by
    rw [vec4_upd2, evalCov_three I M]; dsimp only [vec4]
    rw [hrepr v₂, riemannTensorCLM_eq_riemannCurvatureTensor I M, map_sum]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      riemannTensorCLM_eq_riemannCurvatureTensor I M]
  have ht3 : evalCov I M 3 (riemannTensorCLM I M x) (Function.update (vec4 v₀ v₁ v₂ v₃) 3
      ((leviCivitaConnection I M).curvatureTensor x a c v₃)) =
      ∑ m, riemannTensorCLM I M x a c v₃ (b m) * riemannTensorCLM I M x v₀ v₁ v₂ (b m) := by
    rw [vec4_upd3, evalCov_three I M]; dsimp only [vec4]
    rw [hrepr v₃, riemannTensorCLM_eq_riemannCurvatureTensor I M, map_sum]
    simp only [map_smul, smul_eq_mul, riemannTensorCLM_eq_riemannCurvatureTensor I M]
  rw [ht0, ht1, ht2, ht3]

private theorem bochner_sum_algebra {ι : Type*} [Fintype ι]
    (T : ι → ι → ι → ι → ℝ) (Ric : ι → ι → ℝ) (K : ι → ι → ι → ι → ℝ)
    (h₁ : ∀ a b c d, T a b c d = -T b a c d) (h₂ : ∀ a b c d, T a b c d = -T a b d c)
    (h₃ : ∀ a b c d, T a b c d = T c d a b)
    (hcyc : ∀ a b c d, T a b c d + T b c a d + T c a b d = 0)
    (hRic : ∀ a m, Ric a m = ∑ i, T i a m i)
    (hK : ∀ a b' c d, K a b' c d =
      -(∑ i, ∑ m, T i a i m * T m b' c d + ∑ i, ∑ m, T i a b' m * T i m c d +
        ∑ i, ∑ m, T i a c m * T i b' m d + ∑ i, ∑ m, T i a d m * T i b' c m)) :
    ∑ a, ∑ b', ∑ c, ∑ d, (K a b' c d - K b' a c d) * T a b' c d =
      2 * (∑ a, ∑ b', ∑ c, ∑ d, ∑ m, Ric a m * T m b' c d * T a b' c d) +
        (∑ a, ∑ b', ∑ c, ∑ d, ∑ p, ∑ q, T a b' c d * T a b' p q * T c d p q) -
        4 * (∑ a, ∑ b', ∑ c, ∑ d, ∑ p, ∑ q, T a b' c d * T a p c q * T b' p q d) := by
  have hsymm : (∑ a, ∑ b', ∑ c, ∑ d, K b' a c d * T a b' c d) =
      -(∑ a, ∑ b', ∑ c, ∑ d, K a b' c d * T a b' c d) := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by rw [h₁ a b' c d]; ring
  have hdouble : ∑ a, ∑ b', ∑ c, ∑ d, (K a b' c d - K b' a c d) * T a b' c d =
      2 * ∑ a, ∑ b', ∑ c, ∑ d, K a b' c d * T a b' c d := by
    simp_rw [sub_mul, Finset.sum_sub_distrib] at *; linarith
  let S0 := ∑ a, ∑ b', ∑ c, ∑ d, (∑ i, ∑ m, T i a i m * T m b' c d) * T a b' c d
  let S1 := ∑ a, ∑ b', ∑ c, ∑ d, (∑ i, ∑ m, T i a b' m * T i m c d) * T a b' c d
  let S2 := ∑ a, ∑ b', ∑ c, ∑ d, (∑ i, ∑ m, T i a c m * T i b' m d) * T a b' c d
  let S3 := ∑ a, ∑ b', ∑ c, ∑ d, (∑ i, ∑ m, T i a d m * T i b' c m) * T a b' c d
  have hsplit : ∑ a, ∑ b', ∑ c, ∑ d, K a b' c d * T a b' c d = -(S0 + S1 + S2 + S3) := by
    simp_rw [hK, neg_mul, Finset.sum_neg_distrib, add_mul, Finset.sum_add_distrib]; rfl
  have hS0 : -2 * S0 = 2 * ∑ a, ∑ b', ∑ c, ∑ d, ∑ m, Ric a m * T m b' c d * T a b' c d := by
    dsimp only [S0]
    rw [show -2 * ∑ a, ∑ b', ∑ c, ∑ d, (∑ i, ∑ m, T i a i m * T m b' c d) * T a b' c d =
      2 * ∑ a, ∑ b', ∑ c, ∑ d, -((∑ i, ∑ m, T i a i m * T m b' c d) * T a b' c d) by
        simp_rw [Finset.sum_neg_distrib]; ring]
    congr 1; repeat' refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp_rw [Finset.sum_mul, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hRic _ m, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h₂ i _ i m]; ring
  have hS_swap (f : ι → ι → ι → ι → ι → ι → ℝ) :
      (∑ a, ∑ b', ∑ c, ∑ d, (∑ i, ∑ m, f i a b' c d m) * T a b' c d) =
        ∑ i, ∑ a, ∑ b', ∑ c, ∑ d, ∑ m, f i a b' c d m * T a b' c d := by
    simp_rw [Finset.sum_mul]; exact (sum6_pull_first _).symm
  obtain ⟨hp1, hp2, hp3⟩ := algebraicCurvature_bochner_contraction T h₁ h₂ h₃ hcyc
  have hS1 : -2 * S1 = _ := (congrArg (-2 * ·) (hS_swap _)).trans hp1
  have hS2 : -2 * S2 = _ := (congrArg (-2 * ·) (hS_swap _)).trans hp2
  have hS3 : -2 * S3 = _ := (congrArg (-2 * ·) (hS_swap _)).trans hp3
  rw [hdouble, hsplit,
    show 2 * -(S0 + S1 + S2 + S3) = (-2 * S0) + (-2 * S1) + (-2 * S2) + (-2 * S3) by ring,
    hS0, hS1, hS2, hS3]; ring

/-- **Differential Riemann Bochner identity under harmonic curvature**:
`⟪Δ Rm, Rm⟫ = 2 ∑_{a,b,c,d,m} Ric(a,m) Rm(m,b,c,d) Rm(a,b,c,d) + I₁(Rm) - 4 I₂(Rm)`
in any orthonormal basis `b` of `T_x M`. -/
theorem covFormInner_covFormLaplacian_riemannTensorCLM_of_hasHarmonicCurvature
    {ι : Type*} [Fintype ι] (hharm : HasHarmonicCurvature I M) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
        (riemannTensorCLM I M x) =
      2 * (∑ a, ∑ b', ∑ c, ∑ d, ∑ m,
        (leviCivitaConnection I M).ricciTensor x (b a) (b m) *
          (leviCivitaConnection I M).riemannCurvatureTensor x (b m) (b b') (b c) (b d) *
          (leviCivitaConnection I M).riemannCurvatureTensor x (b a) (b b') (b c) (b d)) +
        quadCubicI₁ ((leviCivitaConnection I M).riemannCurvatureTensor x) -
        4 * quadCubicI₂ ((leviCivitaConnection I M).riemannCurvatureTensor x) := by
  let Rm := riemannTensorCLM I M
  let D2 (u₀ u₁ u₂ u₃ u₄ u₅ : TangentSpace I x) : ℝ :=
    evalCov I M 5 (covFormDeriv I M 4 (covFormDeriv I M 3 Rm) x) ![u₀, u₁, u₂, u₃, u₄, u₅]
  let R := (leviCivitaConnection I M).riemannCurvatureTensor x
  have h₁ (a b' c d : ι) : R (b a) (b b') (b c) (b d) = -R (b b') (b a) (b c) (b d) :=
    (leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first x (b a) (b b') (b c) (b d)
  have h₂ (a b' c d : ι) : R (b a) (b b') (b c) (b d) = -R (b a) (b b') (b d) (b c) :=
    (isMetricCompatible_leviCivitaConnection I).riemannCurvatureTensor_antisymm_last
      (leviCivitaConnection I M) x (b a) (b b') (b c) (b d)
  have h₃ (a b' c d : ι) : R (b a) (b b') (b c) (b d) = R (b c) (b d) (b a) (b b') :=
    (isMetricCompatible_leviCivitaConnection I).riemannCurvatureTensor_swap_pairs
      (leviCivitaConnection I M) (torsion_leviCivitaConnection_eq_zero I) x
      (b a) (b b') (b c) (b d)
  have hcyc (a b' c d : ι) : R (b a) (b b') (b c) (b d) + R (b b') (b c) (b a) (b d) +
      R (b c) (b a) (b b') (b d) = 0 :=
    (leviCivitaConnection I M).riemannCurvatureTensor_cyclic_eq_zero
      (torsion_leviCivitaConnection_eq_zero I) x (b a) (b b') (b c) (b d)
  have hRic (a m : ι) : (leviCivitaConnection I M).ricciTensor x (b a) (b m) =
      ∑ i, R (b i) (b a) (b m) (b i) :=
    (leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x b _ _
  let K (a b' c d : ι) : ℝ := ∑ i, (D2 (b i) (b a) (b i) (b b') (b c) (b d) -
    D2 (b a) (b i) (b i) (b b') (b c) (b d))
  have hlap_entry (a b' c d : ι) :
      evalCov I M 3 (covFormLaplacian I M 3 Rm x) (vec4 (b a) (b b') (b c) (b d)) =
        K a b' c d - K b' a c d := by
    rw [evalCov_covFormLaplacian_eq_sum I M 3 (contMDiff_riemannTensorCLM I M) x b]
    simp_rw [cons_cons_vec4]
    have h1 := sum_secondDeriv_riemannTensorCLM_eq_zero_of_hasHarmonicCurvature I M hharm x b
      (b a) (b b') (b c) (b d)
    have h2 := sum_secondDeriv_riemannTensorCLM_eq_zero_of_hasHarmonicCurvature I M hharm x b
      (b b') (b a) (b c) (b d)
    have hpt (i : ι) : D2 (b i) (b i) (b a) (b b') (b c) (b d) =
        (D2 (b i) (b a) (b i) (b b') (b c) (b d) - D2 (b a) (b i) (b i) (b b') (b c) (b d)) -
        (D2 (b i) (b b') (b i) (b a) (b c) (b d) - D2 (b b') (b i) (b i) (b a) (b c) (b d)) +
        D2 (b a) (b i) (b i) (b b') (b c) (b d) - D2 (b b') (b i) (b i) (b a) (b c) (b d) := by
      have := secondDeriv_riemannTensorCLM_second_bianchi I M x
        (b i) (b i) (b a) (b b') (b c) (b d)
      have := secondDeriv_riemannTensorCLM_antisymm_first I M x
        (b i) (b a) (b b') (b i) (b c) (b d)
      linarith
    change ∑ i, D2 (b i) (b i) (b a) (b b') (b c) (b d) = _
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    dsimp only [K, D2] at h1 h2 ⊢; simp_rw [Finset.sum_sub_distrib]; rw [h1, h2]; ring
  have hK_exp (a b' c d : ι) : K a b' c d =
      -(∑ i, ∑ m, R (b i) (b a) (b i) (b m) * R (b m) (b b') (b c) (b d) +
        ∑ i, ∑ m, R (b i) (b a) (b b') (b m) * R (b i) (b m) (b c) (b d) +
        ∑ i, ∑ m, R (b i) (b a) (b c) (b m) * R (b i) (b b') (b m) (b d) +
        ∑ i, ∑ m, R (b i) (b a) (b d) (b m) * R (b i) (b b') (b c) (b m)) := by
    have hsub (i : ι) :=
      secondDeriv_riemannTensorCLM_sub_swap I M x b (b i) (b a) (b i) (b b') (b c) (b d)
    simp only [riemannTensorCLM_eq_riemannCurvatureTensor I M] at hsub
    dsimp only [K, D2, Rm, R]; simp_rw [hsub, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have hinner_eq : covFormInner I M 3 (covFormLaplacian I M 3 Rm x) (Rm x) =
      ∑ a, ∑ b', ∑ c, ∑ d, (K a b' c d - K b' a c d) * R (b a) (b b') (b c) (b d) := by
    rw [covFormInner_three_eq_sum I M b]; repeat' refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [hlap_entry, evalCov_riemannTensorCLM_vec4 I M,
      CovariantDerivative.riemannCurvatureTensor_apply]
  have halg := bochner_sum_algebra (fun a b' c d ↦ R (b a) (b b') (b c) (b d))
    (fun a m ↦ (leviCivitaConnection I M).ricciTensor x (b a) (b m)) K h₁ h₂ h₃ hcyc hRic hK_exp
  rw [hinner_eq, halg, ← quadCubicI₁_eq_sum _ b, ← quadCubicI₂_eq_sum _ b]

/-- Pointwise Einstein specialization of the differential Riemann Bochner identity when harmonic
curvature holds. -/
theorem covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinsteinAt
    (hharm : HasHarmonicCurvature I M) {x : M}
    (heinst : (leviCivitaConnection I M).IsEinsteinAt x) :
    covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
        (riemannTensorCLM I M x) =
      2 * ((leviCivitaConnection I M).scalarCurvature x / (Module.finrank ℝ E : ℝ)) *
          covFormNormSq I M 3 (riemannTensorCLM I M x) +
        quadCubicI₁ ((leviCivitaConnection I M).riemannCurvatureTensor x) -
        4 * quadCubicI₂ ((leviCivitaConnection I M).riemannCurvatureTensor x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [covFormInner_covFormLaplacian_riemannTensorCLM_of_hasHarmonicCurvature I M hharm x b]
  have hRic :=
    ((leviCivitaConnection I M).isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul x).mp
      heinst
  rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl] at hRic
  have hRic_sum (a b' c d : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ∑ m, (leviCivitaConnection I M).ricciTensor x (b a) (b m) *
          (leviCivitaConnection I M).riemannCurvatureTensor x (b m) (b b') (b c) (b d) *
          (leviCivitaConnection I M).riemannCurvatureTensor x (b a) (b b') (b c) (b d) =
        ((leviCivitaConnection I M).scalarCurvature x / (Module.finrank ℝ E : ℝ)) *
          ((leviCivitaConnection I M).riemannCurvatureTensor x (b a) (b b') (b c) (b d)) ^ 2 := by
    simp only [hRic, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
      orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  simp_rw [hRic_sum, ← Finset.mul_sum]
  rw [covFormNormSq_riemannTensorCLM_eq_quadHilbertSchmidtNormSq I M x,
    LinearMap.BilinForm.quadHilbertSchmidtNormSq_eq_sum _ b]; ring

/-- **Differential Riemann Bochner identity on an Einstein manifold** away from dimension `2`:
`⟪Δ Rm, Rm⟫ = 2 (Scal / n) |Rm|² + I₁(Rm) - 4 I₂(Rm)`. -/
theorem covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinstein
    (hdim : Module.finrank ℝ E ≠ 2) (heinst : (leviCivitaConnection I M).IsEinstein) (x : M) :
    covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
        (riemannTensorCLM I M x) =
      2 * ((leviCivitaConnection I M).scalarCurvature x / (Module.finrank ℝ E : ℝ)) *
          covFormNormSq I M 3 (riemannTensorCLM I M x) +
        quadCubicI₁ ((leviCivitaConnection I M).riemannCurvatureTensor x) -
        4 * quadCubicI₂ ((leviCivitaConnection I M).riemannCurvatureTensor x) :=
  covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinsteinAt I M
    (hasHarmonicCurvature_of_isEinstein hdim heinst) (heinst.isEinsteinAt x)

/-- Constant-sectional-curvature normalization form of the Einstein Riemann Bochner identity for
`n ≥ 3`: `⟪Δ Rm, Rm⟫ = 2 (n - 1) (Scal / (n (n - 1))) |Rm|² + I₁(Rm) - 4 I₂(Rm)`. -/
theorem covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinstein_of_two_le
    (hn : 2 ≤ Module.finrank ℝ E) (hdim : Module.finrank ℝ E ≠ 2)
    (heinst : (leviCivitaConnection I M).IsEinstein) (x : M) :
    covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
        (riemannTensorCLM I M x) =
      2 * ((Module.finrank ℝ E : ℝ) - 1) *
          ((leviCivitaConnection I M).scalarCurvature x /
            ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) *
          covFormNormSq I M 3 (riemannTensorCLM I M x) +
        quadCubicI₁ ((leviCivitaConnection I M).riemannCurvatureTensor x) -
        4 * quadCubicI₂ ((leviCivitaConnection I M).riemannCurvatureTensor x) := by
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : Module.finrank ℝ E ≠ 1))
  rw [covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinstein I M hdim heinst x,
    show (leviCivitaConnection I M).scalarCurvature x / (Module.finrank ℝ E : ℝ) =
      ((Module.finrank ℝ E : ℝ) - 1) * ((leviCivitaConnection I M).scalarCurvature x /
        ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) by field_simp]; ring

/-- **Differential Bochner identity for `Δ |Rm|²` under harmonic curvature**:
`Δ |Rm|² = 2 |∇ Rm|² + 4 ∑ Ric(a,m) Rm(m,b,c,d) Rm(a,b,c,d) + 2 I₁(Rm) - 8 I₂(Rm)`. -/
theorem laplaceBeltrami_normSq_riemannTensorCLM_of_hasHarmonicCurvature
    {ι : Type*} [Fintype ι] (hharm : HasHarmonicCurvature I M) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I (fun y ↦ covFormNormSq I M 3 (riemannTensorCLM I M y)) x =
      2 * covFormNormSq I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M) x) +
        4 * (∑ a, ∑ b', ∑ c, ∑ d, ∑ m,
          (leviCivitaConnection I M).ricciTensor x (b a) (b m) *
            (leviCivitaConnection I M).riemannCurvatureTensor x (b m) (b b') (b c) (b d) *
            (leviCivitaConnection I M).riemannCurvatureTensor x (b a) (b b') (b c) (b d)) +
        2 * quadCubicI₁ ((leviCivitaConnection I M).riemannCurvatureTensor x) -
        8 * quadCubicI₂ ((leviCivitaConnection I M).riemannCurvatureTensor x) := by
  rw [laplaceBeltrami_covFormNormSq I M 3 (contMDiff_riemannTensorCLM I M) x,
    covFormInner_covFormLaplacian_riemannTensorCLM_of_hasHarmonicCurvature I M hharm x b]; ring

/-- **Differential Bochner identity for `Δ |Rm|²` on an Einstein manifold** (`n ≠ 2`):
`Δ |Rm|² = 2 |∇ Rm|² + 4 (Scal / n) |Rm|² + 2 I₁(Rm) - 8 I₂(Rm)`. -/
theorem laplaceBeltrami_normSq_riemannTensorCLM_of_isEinstein
    (hdim : Module.finrank ℝ E ≠ 2) (heinst : (leviCivitaConnection I M).IsEinstein) (x : M) :
    laplaceBeltrami I (fun y ↦ covFormNormSq I M 3 (riemannTensorCLM I M y)) x =
      2 * covFormNormSq I M 4 (covFormDeriv I M 3 (riemannTensorCLM I M) x) +
        4 * ((leviCivitaConnection I M).scalarCurvature x / (Module.finrank ℝ E : ℝ)) *
          covFormNormSq I M 3 (riemannTensorCLM I M x) +
        2 * quadCubicI₁ ((leviCivitaConnection I M).riemannCurvatureTensor x) -
        8 * quadCubicI₂ ((leviCivitaConnection I M).riemannCurvatureTensor x) := by
  rw [laplaceBeltrami_covFormNormSq I M 3 (contMDiff_riemannTensorCLM I M) x,
    covFormInner_covFormLaplacian_riemannTensorCLM_of_isEinstein I M hdim heinst x]; ring

end DifferentialBochner

/-! ### 5. Locally Symmetric Vanishing and Non-Degenerate Manifold Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [T2Space M]

/-- On any locally symmetric Riemannian manifold (`∇ R = 0`), the covariant derivative
`∇ Rm` of `riemannTensorCLM` vanishes identically. -/
theorem covFormDeriv_riemannTensorCLM_eq_zero_of_hasParallelCurvature
    (hpar : (leviCivitaConnection I M).HasParallelCurvature) (x : M) :
    covFormDeriv I M 3 (riemannTensorCLM I M) x = 0 := by
  rw [hasParallelCurvature_iff] at hpar
  refine covForm_ext I M 4 fun v ↦ ?_
  rw [evalCov_covFormDeriv_riemannTensorCLM I M, hpar x]
  simp

omit [T2Space M] in
private theorem covFormDeriv_zero_section (p : ℕ) (x : M) :
    covFormDeriv I M p (fun _ : M ↦ (0 : CovForm I M p _)) x = 0 := by
  have hz := (covFormConnOfCov I M (leviCivitaConnection I M) p).isCovariantDerivativeOnUniv.zero
    (x := x) (by simp)
  ext u; rw [covFormDeriv_apply, covFormConn_def]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] CovForm I M p x ↦ L u) hz

/-- On any locally symmetric Riemannian manifold (`∇ R = 0`), the connection Laplacian `Δ Rm`
vanishes identically. -/
theorem covFormLaplacian_riemannTensorCLM_eq_zero_of_hasParallelCurvature
    (hpar : (leviCivitaConnection I M).HasParallelCurvature) (x : M) :
    covFormLaplacian I M 3 (riemannTensorCLM I M) x = 0 := by
  have hdrv : covFormDeriv I M 3 (riemannTensorCLM I M) = fun _ ↦ 0 :=
    funext (covFormDeriv_riemannTensorCLM_eq_zero_of_hasParallelCurvature I M hpar)
  refine covForm_ext I M 3 fun v ↦ ?_
  rw [evalCov_covFormLaplacian_eq_sum I M 3 (contMDiff_riemannTensorCLM I M) x
      (stdOrthonormalBasis ℝ (TangentSpace I x)), evalCov_zero_tensor]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hdrv, covFormDeriv_zero_section, evalCov_zero_tensor]

/-- On any locally symmetric Riemannian manifold (`∇ R = 0`), `⟪Δ Rm, Rm⟫ = 0`. -/
theorem covFormInner_covFormLaplacian_riemannTensorCLM_eq_zero_of_hasParallelCurvature
    (hpar : (leviCivitaConnection I M).HasParallelCurvature) (x : M) :
    covFormInner I M 3 (covFormLaplacian I M 3 (riemannTensorCLM I M) x)
      (riemannTensorCLM I M x) = 0 := by
  rw [covFormLaplacian_riemannTensorCLM_eq_zero_of_hasParallelCurvature I M hpar x,
    covFormInner_zero_left]

end Witnesses

section ConcreteWitnesses

private def kdelta {κ : Type*} [DecidableEq κ] (i j : κ) : ℝ := if i = j then 1 else 0

private theorem kdelta_symm {κ : Type*} [DecidableEq κ] (i j : κ) :
    kdelta i j = kdelta j i := by simp only [kdelta, eq_comm]

private theorem kdelta_sq {κ : Type*} [DecidableEq κ] (i j : κ) :
    kdelta i j * kdelta i j = kdelta i j := by simp only [kdelta]; split_ifs <;> norm_num

private theorem sum_kdelta_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) (f : κ → ℝ) :
    ∑ j, kdelta i j * f j = f i := by simp [kdelta]

private theorem sum_kdelta_mul' {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) (f : κ → ℝ) :
    ∑ j, kdelta j i * f j = f i := by simp [kdelta]

private theorem sum_kdelta_one {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) :
    ∑ j, kdelta i j = 1 := by simp [kdelta]

private theorem sphereRiemann_eq_kdelta {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (p : Metric.sphere (0 : E) 1)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace (𝓡 n) p))) ℝ
      (TangentSpace (𝓡 n) p)) (i j k l) :
    (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)).riemannCurvatureTensor p
        (b i) (b j) (b k) (b l) =
      kdelta j k * kdelta i l - kdelta i k * kdelta j l := by
  classical
  simp only [kdelta, CovariantDerivative.riemannCurvatureTensor_apply, curvatureTensor_sphere,
    inner_sub_left, real_inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]

/-- On the round unit `n`-sphere (`n ≥ 3`), the connection Laplacian of `riemannTensorCLM`
vanishes identically (`Δ Rm = 0`). -/
theorem covFormLaplacian_riemannTensorCLM_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (p : Metric.sphere (0 : E) 1) :
    covFormLaplacian (𝓡 n) (Metric.sphere (0 : E) 1) 3
      (riemannTensorCLM (𝓡 n) (Metric.sphere (0 : E) 1)) p = 0 :=
  covFormLaplacian_riemannTensorCLM_eq_zero_of_hasParallelCurvature (𝓡 n)
    (Metric.sphere (0 : E) 1)
    ((TauCeti.hasConstantSectionalCurvature_sphere (E := E) (n := n)).hasParallelCurvature
      (torsion_leviCivitaConnection_eq_zero (𝓡 n))) p

/-- On the round unit `n`-sphere (`n ≥ 3`), `I₁(Rm) = -4 n (n - 1)`. -/
theorem quadCubicI₁_riemannCurvatureTensor_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 3 ≤ n)
    (p : Metric.sphere (0 : E) 1) :
    quadCubicI₁ ((leviCivitaConnection (𝓡 n)
      (Metric.sphere (0 : E) 1)).riemannCurvatureTensor p) = -(4 * (n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  let R := (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)).riemannCurvatureTensor p
  have hR := sphereRiemann_eq_kdelta p b
  have hinner (a b' p' q) :
      ∑ c, ∑ d, R (b a) (b b') (b c) (b d) * R (b c) (b d) (b p') (b q) =
        -2 * R (b a) (b b') (b p') (b q) := by
    have hpt (c d) : R (b a) (b b') (b c) (b d) * R (b c) (b d) (b p') (b q) =
        kdelta b' c * (kdelta a d * R (b c) (b d) (b p') (b q)) -
          kdelta a c * (kdelta b' d * R (b c) (b d) (b p') (b q)) := by rw [hR a b' c d]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_kdelta_mul]
    have hanti := (leviCivitaConnection (𝓡 n)
      (Metric.sphere (0 : E) 1)).riemannCurvatureTensor_antisymm_first p (b b') (b a) (b p') (b q)
    linarith
  rw [quadCubicI₁_eq_sum _ b]
  have hreord :
      (∑ a, ∑ b', ∑ c, ∑ d, ∑ p', ∑ q,
          R (b a) (b b') (b c) (b d) * R (b a) (b b') (b p') (b q) * R (b c) (b d) (b p') (b q)) =
        ∑ a, ∑ b', ∑ p', ∑ q, R (b a) (b b') (b p') (b q) *
          (∑ c, ∑ d, R (b a) (b b') (b c) (b d) * R (b c) (b d) (b p') (b q)) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
    simp_rw [show ∀ c d p' q, R (b a) (b b') (b c) (b d) * R (b a) (b b') (b p') (b q) *
        R (b c) (b d) (b p') (b q) = R (b a) (b b') (b p') (b q) *
        (R (b a) (b b') (b c) (b d) * R (b c) (b d) (b p') (b q)) from fun _ _ _ _ ↦ by ring]
    rw [sum4_pull_third]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp_rw [Finset.mul_sum]
  rw [hreord]; simp_rw [hinner, show ∀ x : ℝ, x * (-2 * x) = -2 * x ^ 2 from fun _ ↦ by ring,
    ← Finset.mul_sum, ← LinearMap.BilinForm.quadHilbertSchmidtNormSq_eq_sum R b]
  rw [(TauCeti.riemannCurvatureTensor_hilbertSchmidtNormSq_sphere (E := E) hn p).1]; ring

/-- On the round unit `n`-sphere, `I₂(Rm) = n (n - 1) (n - 2)`. -/
theorem quadCubicI₂_riemannCurvatureTensor_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (p : Metric.sphere (0 : E) 1) :
    quadCubicI₂ ((leviCivitaConnection (𝓡 n)
      (Metric.sphere (0 : E) 1)).riemannCurvatureTensor p) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  classical
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) p)
  let R := (leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)).riemannCurvatureTensor p
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 n) p) = n := finrank_euclideanSpace_fin
  have hcard : (∑ _i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) p)), (1 : ℝ)) = n := by
    simp [hdim]
  have hR := sphereRiemann_eq_kdelta p b
  have hpq (a b' c d) :
      ∑ p', ∑ q, R (b a) (b p') (b c) (b q) * R (b b') (b p') (b q) (b d) =
        ((2 : ℝ) - n) * (kdelta a c * kdelta b' d) - kdelta a b' * kdelta c d := by
    have hpt (p' q) : R (b a) (b p') (b c) (b q) * R (b b') (b p') (b q) (b d) =
        kdelta p' c * (kdelta a q * (kdelta p' q * kdelta b' d)) -
          kdelta p' c * (kdelta a q * (kdelta b' q * kdelta p' d)) -
          kdelta a c * (kdelta b' d * (kdelta p' q * kdelta p' q)) +
          kdelta a c * (kdelta p' q * (kdelta b' q * kdelta p' d)) := by
      rw [hR a p' c q, hR b' p' q d]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      kdelta_sq, sum_kdelta_one, hcard, sum_kdelta_mul]
    rw [sum_kdelta_mul' c (fun p' ↦ kdelta p' a * kdelta b' d), kdelta_symm c a,
      sum_kdelta_mul' c (fun p' ↦ kdelta b' a * kdelta p' d), kdelta_symm b' a]
    ring
  rw [quadCubicI₂_eq_sum _ b]
  change (∑ a, ∑ b', ∑ c, ∑ d, ∑ p', ∑ q, R (b a) (b b') (b c) (b d) *
      R (b a) (b p') (b c) (b q) * R (b b') (b p') (b q) (b d)) = _
  have hmul (a b' c d) :
      (∑ p', ∑ q, R (b a) (b b') (b c) (b d) * R (b a) (b p') (b c) (b q) *
          R (b b') (b p') (b q) (b d)) =
        R (b a) (b b') (b c) (b d) *
          (∑ p', ∑ q, R (b a) (b p') (b c) (b q) * R (b b') (b p') (b q) (b d)) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring
  simp_rw [hmul, hpq]
  have hcd (a b') : ∑ c, ∑ d, R (b a) (b b') (b c) (b d) *
      (((2 : ℝ) - n) * (kdelta a c * kdelta b' d) - kdelta a b' * kdelta c d) =
      ((2 : ℝ) - n) * (kdelta a b' - 1) := by
    have hpt (c d) : R (b a) (b b') (b c) (b d) *
        (((2 : ℝ) - n) * (kdelta a c * kdelta b' d) - kdelta a b' * kdelta c d) =
        ((2 : ℝ) - n) * (kdelta a c * (kdelta b' d * R (b a) (b b') (b c) (b d))) -
          kdelta a b' * (kdelta c d * R (b a) (b b') (b c) (b d)) := by ring
    have htr (c) : R (b a) (b b') (b c) (b c) = 0 := by rw [hR]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_kdelta_mul, htr,
      Finset.sum_const_zero, mul_zero, sub_zero]
    rw [hR a b' a b', kdelta_symm b' a, kdelta_sq,
      show kdelta a a = 1 from by simp [kdelta], show kdelta b' b' = 1 from by simp [kdelta]]
    ring
  simp only [hcd, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_kdelta_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin, hdim]
  ring

/-- **Non-degenerate sphere witness (`n ≥ 3`)**: the unit round `n`-sphere `S^n` is nontrivial
with strictly positive curvature norm `|Rm|² = 2 n (n - 1)`, has harmonic curvature, and
satisfies the differential Riemann Bochner identity with both sides explicitly equal to zero. -/
theorem riemannBochner_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)] (hn : 3 ≤ n) (p : Metric.sphere (0 : E) 1) :
    Nontrivial (Metric.sphere (0 : E) 1) ∧
    HasHarmonicCurvature (𝓡 n) (Metric.sphere (0 : E) 1) ∧
    0 < covFormNormSq (𝓡 n) (Metric.sphere (0 : E) 1) 3
      (riemannTensorCLM (𝓡 n) (Metric.sphere (0 : E) 1) p) ∧
    covFormInner (𝓡 n) (Metric.sphere (0 : E) 1) 3
      (covFormLaplacian (𝓡 n) (Metric.sphere (0 : E) 1) 3
        (riemannTensorCLM (𝓡 n) (Metric.sphere (0 : E) 1)) p)
      (riemannTensorCLM (𝓡 n) (Metric.sphere (0 : E) 1) p) = 0 ∧
    2 * ((leviCivitaConnection (𝓡 n) (Metric.sphere (0 : E) 1)).scalarCurvature p / (n : ℝ)) *
        covFormNormSq (𝓡 n) (Metric.sphere (0 : E) 1) 3
          (riemannTensorCLM (𝓡 n) (Metric.sphere (0 : E) 1) p) +
      quadCubicI₁ ((leviCivitaConnection (𝓡 n)
        (Metric.sphere (0 : E) 1)).riemannCurvatureTensor p) -
      4 * quadCubicI₂ ((leviCivitaConnection (𝓡 n)
        (Metric.sphere (0 : E) 1)).riemannCurvatureTensor p) = 0 := by
  have hharm : HasHarmonicCurvature (𝓡 n) (Metric.sphere (0 : E) 1) :=
    hasHarmonicCurvature_of_isEinstein (I := 𝓡 n) (M := Metric.sphere (0 : E) 1)
      (by rw [finrank_euclideanSpace_fin]; omega) TauCeti.isEinstein_sphere
  have hnorm := (covFormNormSq_riemannTensorCLM_eq_quadHilbertSchmidtNormSq (𝓡 n)
    (Metric.sphere (0 : E) 1) p).symm ▸ TauCeti.riemannCurvatureTensor_hilbertSchmidtNormSq_sphere
      hn p
  refine ⟨TauCeti.nontrivial_sphere_of_one_le (E := E) (n := n) (by omega),
    hharm, hnorm.2, ?_, ?_⟩
  · rw [covFormLaplacian_riemannTensorCLM_sphere p, covFormInner_zero_left]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [TauCeti.scalarCurvature_sphere, hnorm.1,
      quadCubicI₁_riemannCurvatureTensor_sphere hn p,
      quadCubicI₂_riemannCurvatureTensor_sphere p]
    field_simp; ring

private theorem riemannCurvatureTensor_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).riemannCurvatureTensor x = 0 := by
  ext a b c d
  simp [CovariantDerivative.riemannCurvatureTensor_apply,
    curvatureTensor_leviCivitaConnection_model_space x]

/-- On flat Euclidean space `ℝ^n`, the first cubic curvature invariant `I₁(Rm)` vanishes. -/
theorem quadCubicI₁_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    quadCubicI₁ ((leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).riemannCurvatureTensor x) = 0 := by
  rw [riemannCurvatureTensor_euclideanSpace, quadCubicI₁_zero]

/-- On flat Euclidean space `ℝ^n`, the second cubic curvature invariant `I₂(Rm)` vanishes. -/
theorem quadCubicI₂_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    quadCubicI₂ ((leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).riemannCurvatureTensor x) = 0 := by
  rw [riemannCurvatureTensor_euclideanSpace, quadCubicI₂_zero]

/-- On flat Euclidean space `ℝ^n`, `Δ Rm = 0`. -/
theorem covFormLaplacian_riemannTensorCLM_euclideanSpace (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    covFormLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) 3
      (riemannTensorCLM 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) x = 0 :=
  covFormLaplacian_riemannTensorCLM_eq_zero_of_hasParallelCurvature
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
    (hasParallelCurvature_of_curvatureTensor_eq_zero _ fun y ↦
      curvatureTensor_leviCivitaConnection_model_space y) x

/-- **Flat Euclidean witness**: on `EuclideanSpace ℝ (Fin n)`, `I₁(Rm) = I₂(Rm) = 0`, `Δ Rm = 0`,
and `⟪Δ Rm, Rm⟫ = 0`. -/
theorem riemannBochner_euclideanSpace (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasHarmonicCurvature 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ∧
    covFormInner 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) 3
      (covFormLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) 3
        (riemannTensorCLM 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) x)
      (riemannTensorCLM 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) x) = 0 ∧
    quadCubicI₁ ((leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).riemannCurvatureTensor x) = 0 ∧
    quadCubicI₂ ((leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).riemannCurvatureTensor x) = 0 := by
  refine ⟨hasHarmonicCurvature_euclideanSpace n, ?_, quadCubicI₁_euclideanSpace n x,
    quadCubicI₂_euclideanSpace n x⟩
  rw [covFormLaplacian_riemannTensorCLM_euclideanSpace n x, covFormInner_zero_left]

end ConcreteWitnesses

end RiemannianGeometry
