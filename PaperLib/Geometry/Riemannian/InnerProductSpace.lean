/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Isometry
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The Metric Space of Inner Products on a Finite-Dimensional Real Vector Space

This module under standard Lean axioms develops the canonical space `InnerProductForm V` of
positive-definite
symmetric bilinear forms (inner products) on a real vector space `V`, together with its
basis-independent affine-invariant metric, isometric pullbacks by linear equivalences, and
induced operator norms.

## Main declarations

* `InnerProductForm`: the subtype
  `{B : LinearMap.BilinForm ℝ V // B.IsSymm ∧ ∀ v ≠ 0, 0 < B v v}` of inner products on `V`,
  equipped with `@[ext]` and `@[simp]` evaluation API.
* `InnerProductForm.gramMatrixEquiv`: the bijection
  `InnerProductForm V ≃ Matrix.PosDefMatrix (Fin m)` associated with any basis
  `b : Module.Basis (Fin m) ℝ V`.
* `InnerProductForm.dist_gramMatrixEquiv_eq`: basis independence of the pulled-back distance
  from `Matrix.PosDefMatrix`.
* `InnerProductForm.instMetricSpace`, `InnerProductForm.instProperSpace`,
  `InnerProductForm.instSeparableSpace`: canonical metric, proper, and separable space
  structures on `InnerProductForm V` for `[FiniteDimensional ℝ V]`.
* `InnerProductForm.gramMatrixIsometryEquiv`: isometric equivalence
  `InnerProductForm V ≃ᵢ Matrix.PosDefMatrix (Fin m)` for every basis `b`.
* `InnerProductForm.orthonormalBasis`: a `g`-orthonormal basis of `V` for any
  `g : InnerProductForm V`.
* `InnerProductForm.pullback`, `InnerProductForm.pullbackIsometryEquiv`: pullback of inner
  products along a linear equivalence `L : V ≃ₗ[ℝ] V'` as an `IsometryEquiv`.
* `InnerProductForm.opNorm`, `InnerProductForm.opNorm_comp_le`,
  `InnerProductForm.opNorm_le_of_quad_bounds`, `InnerProductForm.continuous_opNorm_toLin`,
  `InnerProductForm.continuous_opNorm_clm`: operator norm with respect to arbitrary inner products
  `g₁`, `g₂`, its submultiplicativity, quadratic-form comparison, and joint continuity.
* `InnerProductForm.le_dist_pullback_symm`, `InnerProductForm.dist_pullback_symm_le`: exact
  singular-value comparison
  `2 * log (max ‖A‖_{g₁,g₂} ‖A⁻¹‖_{g₂,g₁}) ≤ dist (pullback A.symm g₁) g₂`
  `≤ 2 * √(dim V) * log (max ‖A‖_{g₁,g₂} ‖A⁻¹‖_{g₂,g₁})`.
* Concrete nontrivial witnesses on `Fin 2 → ℝ`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder

/-- The space of inner products (symmetric positive-definite bilinear forms) on a real vector
space `V`. -/
abbrev InnerProductForm (V : Type*) [AddCommGroup V] [Module ℝ V] : Type _ :=
  {B : LinearMap.BilinForm ℝ V // B.IsSymm ∧ ∀ v : V, v ≠ 0 → 0 < B v v}

namespace InnerProductForm

/-! ### 1. Basic evaluation, symmetry, and positivity API -/

section Basic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two inner products on `V` are equal if they agree on all pairs of vectors. -/
@[ext]
theorem ext {g₁ g₂ : InnerProductForm V} (h : ∀ u v : V, g₁.1 u v = g₂.1 u v) : g₁ = g₂ :=
  Subtype.ext (LinearMap.ext₂ h)

theorem isSymm (g : InnerProductForm V) : g.1.IsSymm := g.2.1

theorem symm (g : InnerProductForm V) (u v : V) : g.1 u v = g.1 v u := g.2.1.eq u v

theorem pos (g : InnerProductForm V) {v : V} (hv : v ≠ 0) : 0 < g.1 v v := g.2.2 v hv

theorem nonneg (g : InnerProductForm V) (v : V) : 0 ≤ g.1 v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos hv).le

theorem sqrt_pos (g : InnerProductForm V) {v : V} (hv : v ≠ 0) : 0 < √(g.1 v v) :=
  Real.sqrt_pos.mpr (g.pos hv)

theorem eq_zero_of_apply_self_eq_zero (g : InnerProductForm V) {v : V} (h : g.1 v v = 0) :
    v = 0 := by
  by_contra hv
  exact (g.pos hv).ne' h

end Basic

/-! ### 2. Gram matrix equivalence and basis-independent metric -/

section GramMatrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The Gram matrix equivalence `InnerProductForm V ≃ PosDefMatrix (Fin m)` determined by a finite
basis `b : Module.Basis (Fin m) ℝ V`. -/
def gramMatrixEquiv {m : ℕ} (b : Module.Basis (Fin m) ℝ V) :
    InnerProductForm V ≃ Matrix.PosDefMatrix (Fin m) where
  toFun g := ⟨LinearMap.BilinForm.toMatrix b g.1, by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr ((LinearMap.BilinForm.isSymm_toMatrix_iff_isSymm b).mpr g.isSymm))
      fun x hx ↦ ?_
    rw [star_trivial, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
    exact g.pos fun h0 ↦ hx (b.equivFun.symm.injective (h0.trans (map_zero _).symm))⟩
  invFun Q := ⟨Matrix.toBilin b (Q : Matrix (Fin m) (Fin m) ℝ),
    (Matrix.isSymm_toBilin_iff_isSymm b).mpr (isHermitian_iff_isSymm.mp Q.prop.1), fun v hv ↦ by
      have hrepr : (b.repr v : Fin m → ℝ) ≠ 0 := fun h0 ↦
        hv (b.repr.injective (Finsupp.ext fun i ↦ by simpa using congrFun h0 i))
      have hpos := Q.prop.dotProduct_mulVec_pos hrepr
      rw [star_trivial] at hpos
      have heq : Matrix.toBilin b (Q : Matrix (Fin m) (Fin m) ℝ) v v =
          (b.repr v : Fin m → ℝ) ⬝ᵥ (Q : Matrix (Fin m) (Fin m) ℝ) *ᵥ (b.repr v : Fin m → ℝ) := by
        have h := LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b
          (Matrix.toBilin b (Q : Matrix (Fin m) (Fin m) ℝ)) v v
        rwa [LinearMap.BilinForm.toMatrix_toBilin] at h
      exact heq.symm ▸ hpos⟩
  left_inv g := Subtype.ext (Matrix.toBilin_toMatrix b g.1)
  right_inv Q := PosDefMatrix.ext
    (LinearMap.BilinForm.toMatrix_toBilin b (Q : Matrix (Fin m) (Fin m) ℝ))

@[simp]
theorem coe_gramMatrixEquiv {m : ℕ} (b : Module.Basis (Fin m) ℝ V) (g : InnerProductForm V) :
    (gramMatrixEquiv b g : Matrix (Fin m) (Fin m) ℝ) = LinearMap.BilinForm.toMatrix b g.1 := rfl

@[simp]
theorem gramMatrixEquiv_apply_entry {m : ℕ} (b : Module.Basis (Fin m) ℝ V) (g : InnerProductForm V)
    (i j : Fin m) :
    (gramMatrixEquiv b g : Matrix (Fin m) (Fin m) ℝ) i j = g.1 (b i) (b j) :=
  LinearMap.BilinForm.toMatrix_apply b g.1 i j

@[simp]
theorem gramMatrixEquiv_symm_apply {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    (Q : Matrix.PosDefMatrix (Fin m)) :
    ((gramMatrixEquiv b).symm Q).1 = Matrix.toBilin b (Q : Matrix (Fin m) (Fin m) ℝ) := rfl

private theorem gramMatrixEquiv_change_basis {m : ℕ} (b₁ b₂ : Module.Basis (Fin m) ℝ V)
    (g : InnerProductForm V) :
    gramMatrixEquiv b₂ g =
      PosDefMatrix.congr (b₁.toMatrix b₂)
        (isUnit_iff_exists.mpr ⟨b₂.toMatrix b₁, b₁.toMatrix_mul_toMatrix_flip b₂,
          b₂.toMatrix_mul_toMatrix_flip b₁⟩)
        (gramMatrixEquiv b₁ g) := by
  ext i j
  change (LinearMap.BilinForm.toMatrix b₂ g.1) i j =
    ((b₁.toMatrix b₂)ᵀ * LinearMap.BilinForm.toMatrix b₁ g.1 * b₁.toMatrix b₂) i j
  rw [LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]

/-- The affine-invariant distance pulled back along `gramMatrixEquiv b` is independent of the
choice of basis `b` (even for bases indexed by syntactically distinct `Fin m₁`, `Fin m₂`). -/
theorem dist_gramMatrixEquiv_eq {m₁ m₂ : ℕ} (b₁ : Module.Basis (Fin m₁) ℝ V)
    (b₂ : Module.Basis (Fin m₂) ℝ V) (g₁ g₂ : InnerProductForm V) :
    dist (gramMatrixEquiv b₁ g₁) (gramMatrixEquiv b₁ g₂) =
      dist (gramMatrixEquiv b₂ g₁) (gramMatrixEquiv b₂ g₂) := by
  have hm : m₁ = m₂ := by
    have h1 := Module.finrank_eq_card_basis b₁
    have h2 := Module.finrank_eq_card_basis b₂
    simp only [Fintype.card_fin] at h1 h2
    exact h1.symm.trans h2
  subst hm
  rw [gramMatrixEquiv_change_basis b₁ b₂ g₁, gramMatrixEquiv_change_basis b₁ b₂ g₂,
    PosDefMatrix.dist_congr]

variable [FiniteDimensional ℝ V]

/-- The canonical affine-invariant metric space structure on `InnerProductForm V`, independent of
the choice of basis of `V`. -/
instance instMetricSpace : MetricSpace (InnerProductForm V) :=
  MetricSpace.induced (gramMatrixEquiv (Module.finBasis ℝ V))
    (gramMatrixEquiv (Module.finBasis ℝ V)).injective inferInstance

/-- For every basis `b : Module.Basis (Fin m) ℝ V`, the Gram matrix map `gramMatrixEquiv b` is an
isometric equivalence `InnerProductForm V ≃ᵢ PosDefMatrix (Fin m)`. -/
def gramMatrixIsometryEquiv {m : ℕ} (b : Module.Basis (Fin m) ℝ V) :
    InnerProductForm V ≃ᵢ Matrix.PosDefMatrix (Fin m) where
  toEquiv := gramMatrixEquiv b
  isometry_toFun := Isometry.of_dist_eq fun g₁ g₂ ↦
    dist_gramMatrixEquiv_eq b (Module.finBasis ℝ V) g₁ g₂

@[simp]
theorem gramMatrixIsometryEquiv_apply {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    (g : InnerProductForm V) :
    gramMatrixIsometryEquiv b g = gramMatrixEquiv b g := rfl

/-- The distance between two inner products equals the affine-invariant distance between their
Gram matrices in any basis `b`. -/
theorem dist_eq_dist_gramMatrix {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    (g₁ g₂ : InnerProductForm V) :
    dist g₁ g₂ = dist (gramMatrixEquiv b g₁) (gramMatrixEquiv b g₂) :=
  ((gramMatrixIsometryEquiv b).dist_eq g₁ g₂).symm

/-- `InnerProductForm V` is a proper metric space for finite-dimensional `V`. -/
instance instProperSpace : ProperSpace (InnerProductForm V) where
  isCompact_closedBall g R := by
    let e := gramMatrixIsometryEquiv (Module.finBasis ℝ V)
    have hpre : Metric.closedBall g R = e.symm '' Metric.closedBall (e g) R := by
      ext h
      simp only [Metric.mem_closedBall, Set.mem_image]
      constructor
      · intro hh
        exact ⟨e h, by rwa [e.dist_eq], e.symm_apply_apply h⟩
      · rintro ⟨Q, hQ, rfl⟩
        rw [← e.dist_eq (e.symm Q) g, e.apply_symm_apply]
        exact hQ
    rw [hpre]
    exact (isCompact_closedBall (e g) R).image e.symm.continuous

/-- `InnerProductForm V` is separable for finite-dimensional `V`. -/
instance instSeparableSpace : TopologicalSpace.SeparableSpace (InnerProductForm V) :=
  TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- A `g`-orthonormal basis of `V`, constructed by transforming `Module.finBasis ℝ V` by the
inverse square root of its Gram matrix. -/
def orthonormalBasis (g : InnerProductForm V) :
    Module.Basis (Fin (Module.finrank ℝ V)) ℝ V :=
  let b := Module.finBasis ℝ V
  let S : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ :=
    (gramMatrixEquiv b g).invSqrt
  let hS : IsUnit S := (gramMatrixEquiv b g).invSqrt.prop.isUnit
  let L : V ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap (Matrix.toLin b b S) (Matrix.toLin b b S⁻¹)
    (by
      rw [← Matrix.toLin_mul b b b, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS),
        Matrix.toLin_one])
    (by
      rw [← Matrix.toLin_mul b b b, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS),
        Matrix.toLin_one])
  b.map L

/-- The Gram matrix of `g` with respect to `orthonormalBasis g` is the identity matrix `1`. -/
@[simp]
theorem gramMatrixEquiv_orthonormalBasis (g : InnerProductForm V) :
    gramMatrixEquiv (orthonormalBasis g) g = 1 := by
  let b := Module.finBasis ℝ V
  let Q := gramMatrixEquiv b g
  let S : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ := Q.invSqrt
  have htoMat : b.toMatrix (orthonormalBasis g) = S := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, orthonormalBasis, Module.Basis.map_apply,
      LinearEquiv.coe_ofLinearMap]
    have h := LinearMap.toMatrix_apply b b (Matrix.toLin b b S) i j
    rw [LinearMap.toMatrix_toLin] at h
    exact h.symm
  rw [gramMatrixEquiv_change_basis b (orthonormalBasis g) g]
  ext i j
  simp only [PosDefMatrix.coe_congr, htoMat, PosDefMatrix.coe_one]
  exact congrFun (congrFun (congrArg PosDefMatrix.val (PosDefMatrix.congr_invSqrt_self Q)) i) j

end GramMatrix

/-! ### 3. Pullback by linear equivalences as an isometry -/

section Pullback

variable {V V' V'' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup V''] [Module ℝ V'']

/-- Pullback of an inner product `g` on `V'` along a linear equivalence `L : V ≃ₗ[ℝ] V'`:
`(pullback L g) u v = g (L u) (L v)`. -/
def pullback (L : V ≃ₗ[ℝ] V') (g : InnerProductForm V') : InnerProductForm V :=
  ⟨g.1.comp L.toLinearMap L.toLinearMap,
    ⟨fun u v ↦ g.symm (L u) (L v)⟩,
    fun _ hv ↦ g.pos (fun h0 ↦ hv (L.injective (h0.trans (map_zero L).symm)))⟩

@[simp]
theorem pullback_apply (L : V ≃ₗ[ℝ] V') (g : InnerProductForm V') (u v : V) :
    (pullback L g).1 u v = g.1 (L u) (L v) := rfl

@[simp]
theorem pullback_refl (g : InnerProductForm V) : pullback (LinearEquiv.refl ℝ V) g = g := by
  ext; rfl

@[simp]
theorem pullback_trans (L₁ : V ≃ₗ[ℝ] V') (L₂ : V' ≃ₗ[ℝ] V'') (g : InnerProductForm V'') :
    pullback (L₁.trans L₂) g = pullback L₁ (pullback L₂ g) := by
  ext u v; rfl

@[simp]
theorem pullback_symm_pullback (L : V ≃ₗ[ℝ] V') (g : InnerProductForm V') :
    pullback L.symm (pullback L g) = g := by
  ext u v; simp

@[simp]
theorem pullback_pullback_symm (L : V ≃ₗ[ℝ] V') (g : InnerProductForm V) :
    pullback L (pullback L.symm g) = g := by
  ext u v; simp

/-- The Gram matrix of `pullback L g` in a basis `b` equals the Gram matrix of `g` in the mapped
basis `b.map L`. -/
theorem gramMatrixEquiv_pullback {m : ℕ} (b : Module.Basis (Fin m) ℝ V) (L : V ≃ₗ[ℝ] V')
    (g : InnerProductForm V') :
    gramMatrixEquiv b (pullback L g) = gramMatrixEquiv (b.map L) g := by
  ext i j; simp

/-- Pullback by a linear equivalence `L : V ≃ₗ[ℝ] V'` is an isometric equivalence
`InnerProductForm V' ≃ᵢ InnerProductForm V`. -/
def pullbackIsometryEquiv [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (L : V ≃ₗ[ℝ] V') :
    InnerProductForm V' ≃ᵢ InnerProductForm V where
  toFun := pullback L
  invFun := pullback L.symm
  left_inv := pullback_symm_pullback L
  right_inv := pullback_pullback_symm L
  isometry_toFun := Isometry.of_dist_eq fun g₁ g₂ ↦ by
    let b := Module.finBasis ℝ V
    rw [dist_eq_dist_gramMatrix b, dist_eq_dist_gramMatrix (b.map L),
      gramMatrixEquiv_pullback, gramMatrixEquiv_pullback]

@[simp]
theorem pullbackIsometryEquiv_apply [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (L : V ≃ₗ[ℝ] V') (g : InnerProductForm V') :
    pullbackIsometryEquiv L g = pullback L g := rfl

@[simp]
theorem pullbackIsometryEquiv_symm_apply [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (L : V ≃ₗ[ℝ] V') (g : InnerProductForm V) :
    (pullbackIsometryEquiv L).symm g = pullback L.symm g := rfl

/-- Pullback along any linear equivalence preserves the canonical distance. -/
theorem dist_pullback [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] (L : V ≃ₗ[ℝ] V')
    (g₁ g₂ : InnerProductForm V') :
    dist (pullback L g₁) (pullback L g₂) = dist g₁ g₂ :=
  (pullbackIsometryEquiv L).dist_eq g₁ g₂

end Pullback

/-! ### 4. Operator norm, continuity, quadratic-form comparison, and singular-value bounds -/

section OpNorm

variable {V V' V'' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup V''] [Module ℝ V'']

/-- The operator norm of a linear map `A : V →ₗ[ℝ] V'` with respect to inner products `g₁` on `V`
and `g₂` on `V'`: `sup_{u ≠ 0} √(g₂ (A u) (A u)) / √(g₁ u u)`. -/
def opNorm (g₁ : InnerProductForm V) (g₂ : InnerProductForm V') (A : V →ₗ[ℝ] V') : ℝ :=
  sSup {r : ℝ | ∃ u : V, u ≠ 0 ∧ r = √(g₂.1 (A u) (A u)) / √(g₁.1 u u)}

theorem opNorm_def (g₁ : InnerProductForm V) (g₂ : InnerProductForm V') (A : V →ₗ[ℝ] V') :
    opNorm g₁ g₂ A = sSup {r : ℝ | ∃ u : V, u ≠ 0 ∧ r = √(g₂.1 (A u) (A u)) / √(g₁.1 u u)} := rfl

private lemma sqrt_eval_eq_norm_sqrt_gram {m : ℕ} (b : Module.Basis (Fin m) ℝ V)
    (g : InnerProductForm V) (u : V) :
    √(g.1 u u) =
      ‖((gramMatrixEquiv b g).sqrt : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin
          ((EuclideanSpace.equiv (Fin m) ℝ).symm (b.equivFun u))‖ := by
  let Q := gramMatrixEquiv b g
  let S : Matrix (Fin m) (Fin m) ℝ := Q.sqrt
  let x : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm (b.equivFun u)
  have hS_symm : Sᵀ = S := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact Q.sqrt.prop.1.eq
  have hsq : ‖S.toEuclideanLin x‖ ^ 2 = g.1 u u := by
    have h1 : ‖S.toEuclideanLin x‖ ^ 2 = (S *ᵥ x.ofLp) ⬝ᵥ (S *ᵥ x.ofLp) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, dotProduct, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp]
      simp only [sq]
    calc
      ‖S.toEuclideanLin x‖ ^ 2 = (S *ᵥ x.ofLp) ⬝ᵥ (S *ᵥ x.ofLp) := h1
      _ = (x.ofLp ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ x.ofLp) := by rw [vecMul_transpose]
      _ = (x.ofLp ᵥ* S) ⬝ᵥ (S *ᵥ x.ofLp) := by rw [hS_symm]
      _ = x.ofLp ⬝ᵥ (S *ᵥ (S *ᵥ x.ofLp)) := (dotProduct_mulVec x.ofLp S (S *ᵥ x.ofLp)).symm
      _ = x.ofLp ⬝ᵥ ((S * S) *ᵥ x.ofLp) := by rw [mulVec_mulVec]
      _ = x.ofLp ⬝ᵥ ((Q : Matrix (Fin m) (Fin m) ℝ) *ᵥ x.ofLp) := by
            rw [PosDefMatrix.sqrt_mul_sqrt Q]
      _ = g.1 u u := by
            simpa [x, Q] using
              LinearMap.BilinForm.dotProduct_toMatrix_mulVec b g.1 (b.equivFun u) (b.equivFun u)
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The operator norm of `A` with respect to `(g₁, g₂)` equals the operator norm of the conjugated
matrix `Q₂^(1/2) * M * Q₁^(-1/2)` acting on Euclidean spaces in any finite bases `b₁`, `b₂`. -/
theorem opNorm_eq_clm_norm {m m' : ℕ} (b₁ : Module.Basis (Fin m) ℝ V)
    (b₂ : Module.Basis (Fin m') ℝ V') (g₁ : InnerProductForm V) (g₂ : InnerProductForm V')
    (A : V →ₗ[ℝ] V') :
    opNorm g₁ g₂ A =
      ‖(((gramMatrixEquiv b₂ g₂).sqrt : Matrix (Fin m') (Fin m') ℝ).toEuclideanLin ∘ₗ
          (LinearMap.toMatrix b₁ b₂ A).toEuclideanLin ∘ₗ
          ((gramMatrixEquiv b₁ g₁).invSqrt :
            Matrix (Fin m) (Fin m) ℝ).toEuclideanLin).toContinuousLinearMap‖ := by
  let Q₁ := gramMatrixEquiv b₁ g₁
  let Q₂ := gramMatrixEquiv b₂ g₂
  let M := LinearMap.toMatrix b₁ b₂ A
  let T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m') :=
    ((Q₂.sqrt : Matrix (Fin m') (Fin m') ℝ).toEuclideanLin ∘ₗ M.toEuclideanLin ∘ₗ
      (Q₁.invSqrt : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin).toContinuousLinearMap
  have hT_apply (u : V) :
      T ((Q₁.sqrt : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin
          ((EuclideanSpace.equiv (Fin m) ℝ).symm (b₁.equivFun u))) =
        (Q₂.sqrt : Matrix (Fin m') (Fin m') ℝ).toEuclideanLin
          ((EuclideanSpace.equiv (Fin m') ℝ).symm (b₂.equivFun (A u))) := by
    apply WithLp.ofLp_injective 2
    have hmul : (Q₁.invSqrt : Matrix (Fin m) (Fin m) ℝ) *ᵥ
        ((Q₁.sqrt : Matrix (Fin m) (Fin m) ℝ) *ᵥ b₁.equivFun u) = b₁.equivFun u := by
      rw [mulVec_mulVec, PosDefMatrix.invSqrt_mul_sqrt Q₁, one_mulVec]
    have hM : M *ᵥ b₁.equivFun u = b₂.equivFun (A u) := by
      simpa [M] using LinearMap.toMatrix_mulVec_repr b₁ b₂ A u
    change (Q₂.sqrt : Matrix (Fin m') (Fin m') ℝ) *ᵥ
        (M *ᵥ ((Q₁.invSqrt : Matrix (Fin m) (Fin m) ℝ) *ᵥ
          ((Q₁.sqrt : Matrix (Fin m) (Fin m) ℝ) *ᵥ b₁.equivFun u))) =
      (Q₂.sqrt : Matrix (Fin m') (Fin m') ℝ) *ᵥ b₂.equivFun (A u)
    rw [hmul, hM]
  have hbij : ∀ y : EuclideanSpace ℝ (Fin m), ∃ u : V,
      (Q₁.sqrt : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin
        ((EuclideanSpace.equiv (Fin m) ℝ).symm (b₁.equivFun u)) = y ∧ (u ≠ 0 ↔ y ≠ 0) := by
    intro y
    let x : Fin m → ℝ := (Q₁.invSqrt : Matrix (Fin m) (Fin m) ℝ) *ᵥ y.ofLp
    refine ⟨b₁.equivFun.symm x, ?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      change (Q₁.sqrt : Matrix (Fin m) (Fin m) ℝ) *ᵥ (b₁.equivFun (b₁.equivFun.symm x)) = y.ofLp
      rw [b₁.equivFun.apply_symm_apply, mulVec_mulVec, PosDefMatrix.sqrt_mul_invSqrt Q₁, one_mulVec]
    · constructor
      · intro hu hy
        apply hu
        have hx0 : x = 0 := by simp [x, hy]
        simp [hx0]
      · intro hy hu
        apply hy
        have hx0 : x = 0 := by
          have h := congrArg b₁.equivFun hu
          rwa [b₁.equivFun.apply_symm_apply, map_zero] at h
        apply WithLp.ofLp_injective 2
        have hmul := congrArg ((Q₁.sqrt : Matrix (Fin m) (Fin m) ℝ) *ᵥ ·) hx0
        rw [mulVec_mulVec, PosDefMatrix.sqrt_mul_invSqrt Q₁, one_mulVec, mulVec_zero] at hmul
        exact hmul
  have hset : {r : ℝ | ∃ u : V, u ≠ 0 ∧ r = √(g₂.1 (A u) (A u)) / √(g₁.1 u u)} =
      {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin m), y ≠ 0 ∧ r = ‖T y‖ / ‖y‖} := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      let y := (Q₁.sqrt : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin
        ((EuclideanSpace.equiv (Fin m) ℝ).symm (b₁.equivFun u))
      have hy : y ≠ 0 := fun h0 ↦ by
        have hnorm : √(g₁.1 u u) = 0 := by
          rw [sqrt_eval_eq_norm_sqrt_gram b₁ g₁ u]
          change ‖y‖ = 0
          rw [h0, norm_zero]
        exact (g₁.sqrt_pos hu).ne' hnorm
      refine ⟨y, hy, ?_⟩
      rw [sqrt_eval_eq_norm_sqrt_gram b₂ g₂ (A u), sqrt_eval_eq_norm_sqrt_gram b₁ g₁ u, hT_apply u]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨u, huy, hiff⟩ := hbij y
      refine ⟨u, hiff.mpr hy, ?_⟩
      rw [sqrt_eval_eq_norm_sqrt_gram b₂ g₂ (A u), sqrt_eval_eq_norm_sqrt_gram b₁ g₁ u,
        ← hT_apply u, huy]
  rw [opNorm_def, hset]
  change sSup {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin m), y ≠ 0 ∧ r = ‖T y‖ / ‖y‖} = ‖T‖
  by_cases hm : m = 0
  · subst hm
    have hT0 : T = 0 := by
      ext y i
      have hy : y = 0 := Subsingleton.elim y 0
      simp [hy]
    have hempty : {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin 0), y ≠ 0 ∧ r = ‖T y‖ / ‖y‖} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro y hy; exact False.elim (hy (Subsingleton.elim y 0))
    rw [hempty, Real.sSup_empty, hT0, norm_zero]
  · have hne : ({r : ℝ | ∃ y : EuclideanSpace ℝ (Fin m), y ≠ 0 ∧ r = ‖T y‖ / ‖y‖}).Nonempty := by
      let y₀ : EuclideanSpace ℝ (Fin m) := PiLp.single 2 ⟨0, Nat.pos_of_ne_zero hm⟩ 1
      have hy₀ : y₀ ≠ 0 := by
        intro h0
        have := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp ⟨0, Nat.pos_of_ne_zero hm⟩) h0
        simp [y₀] at this
      exact ⟨‖T y₀‖ / ‖y₀‖, y₀, hy₀, rfl⟩
    have hbdd : BddAbove {r : ℝ | ∃ y : EuclideanSpace ℝ (Fin m), y ≠ 0 ∧ r = ‖T y‖ / ‖y‖} := by
      refine ⟨‖T‖, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mpr (T.le_opNorm y)
    refine le_antisymm ?_ ?_
    · refine csSup_le hne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mpr (T.le_opNorm y)
    · refine ContinuousLinearMap.opNorm_le_bound T ?_ fun y ↦ ?_
      · obtain ⟨r, y, hy, rfl⟩ := hne
        exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_csSup hbdd ⟨y, hy, rfl⟩)
      · by_cases hy : y = 0
        · simp [hy]
        · exact (div_le_iff₀ (norm_pos_iff.mpr hy)).mp (le_csSup hbdd ⟨y, hy, rfl⟩)

theorem opNorm_bddAbove [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (g₁ : InnerProductForm V) (g₂ : InnerProductForm V') (A : V →ₗ[ℝ] V') :
    BddAbove {r : ℝ | ∃ u : V, u ≠ 0 ∧ r = √(g₂.1 (A u) (A u)) / √(g₁.1 u u)} := by
  let b₁ := Module.finBasis ℝ V
  let b₂ := Module.finBasis ℝ V'
  refine ⟨opNorm g₁ g₂ A, ?_⟩
  rw [opNorm_eq_clm_norm b₁ b₂ g₁ g₂ A]
  let Q₁ := gramMatrixEquiv b₁ g₁
  let Q₂ := gramMatrixEquiv b₂ g₂
  let M := LinearMap.toMatrix b₁ b₂ A
  let T := (Q₂.sqrt.val.toEuclideanLin ∘ₗ M.toEuclideanLin ∘ₗ
    Q₁.invSqrt.val.toEuclideanLin).toContinuousLinearMap
  rintro _ ⟨u, hu, rfl⟩
  rw [sqrt_eval_eq_norm_sqrt_gram b₂ g₂ (A u), sqrt_eval_eq_norm_sqrt_gram b₁ g₁ u]
  let y := Q₁.sqrt.val.toEuclideanLin ((EuclideanSpace.equiv _ ℝ).symm (b₁.equivFun u))
  have hy : 0 < ‖y‖ := by
    rw [← sqrt_eval_eq_norm_sqrt_gram b₁ g₁ u]; exact g₁.sqrt_pos hu
  have hTu : T y = Q₂.sqrt.val.toEuclideanLin
      ((EuclideanSpace.equiv _ ℝ).symm (b₂.equivFun (A u))) := by
    apply WithLp.ofLp_injective 2
    have hmul : Q₁.invSqrt.val *ᵥ (Q₁.sqrt.val *ᵥ b₁.equivFun u) = b₁.equivFun u := by
      rw [mulVec_mulVec, PosDefMatrix.invSqrt_mul_sqrt Q₁, one_mulVec]
    have hM : M *ᵥ b₁.equivFun u = b₂.equivFun (A u) := by
      simpa [M] using LinearMap.toMatrix_mulVec_repr b₁ b₂ A u
    change Q₂.sqrt.val *ᵥ (M *ᵥ (Q₁.invSqrt.val *ᵥ (Q₁.sqrt.val *ᵥ b₁.equivFun u))) =
      Q₂.sqrt.val *ᵥ b₂.equivFun (A u)
    rw [hmul, hM]
  rw [← hTu]
  exact (div_le_iff₀ hy).mpr (T.le_opNorm y)

@[simp]
theorem opNorm_nonneg [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (g₁ : InnerProductForm V) (g₂ : InnerProductForm V') (A : V →ₗ[ℝ] V') :
    0 ≤ opNorm g₁ g₂ A := by
  rw [opNorm_eq_clm_norm (Module.finBasis ℝ V) (Module.finBasis ℝ V') g₁ g₂ A]
  exact norm_nonneg _

/-- Pointwise operator-norm bound `√(g₂ (A u) (A u)) ≤ opNorm g₁ g₂ A * √(g₁ u u)` for all `u`. -/
theorem sqrt_apply_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (g₁ : InnerProductForm V) (g₂ : InnerProductForm V') (A : V →ₗ[ℝ] V') (u : V) :
    √(g₂.1 (A u) (A u)) ≤ opNorm g₁ g₂ A * √(g₁.1 u u) := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (div_le_iff₀ (g₁.sqrt_pos hu)).mp
      (le_csSup (opNorm_bddAbove g₁ g₂ A) ⟨u, hu, rfl⟩)

/-- Characterization of upper bounds on `opNorm g₁ g₂ A`. -/
theorem opNorm_le_iff [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (g₁ : InnerProductForm V) (g₂ : InnerProductForm V') (A : V →ₗ[ℝ] V') {C : ℝ} (hC : 0 ≤ C) :
    opNorm g₁ g₂ A ≤ C ↔ ∀ u : V, √(g₂.1 (A u) (A u)) ≤ C * √(g₁.1 u u) := by
  constructor
  · intro h u
    exact (sqrt_apply_le g₁ g₂ A u).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
  · intro h
    by_cases hsub : Subsingleton V
    · have hempty : {r : ℝ | ∃ u : V, u ≠ 0 ∧ r = √(g₂.1 (A u) (A u)) / √(g₁.1 u u)} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro u hu; exact False.elim (hu (Subsingleton.elim u 0))
      rw [opNorm_def, hempty, Real.sSup_empty]; exact hC
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V)
      refine csSup_le ⟨√(g₂.1 (A u₀) (A u₀)) / √(g₁.1 u₀ u₀), u₀, hu₀, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact (div_le_iff₀ (g₁.sqrt_pos hu)).mpr (h u)

/-- Submultiplicativity of the inner-product operator norm:
`opNorm g₁ g₃ (B ∘ₗ A) ≤ opNorm g₂ g₃ B * opNorm g₁ g₂ A`. -/
theorem opNorm_comp_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ V'']
    (g₁ : InnerProductForm V) (g₂ : InnerProductForm V') (g₃ : InnerProductForm V'')
    (B : V' →ₗ[ℝ] V'') (A : V →ₗ[ℝ] V') :
    opNorm g₁ g₃ (B ∘ₗ A) ≤ opNorm g₂ g₃ B * opNorm g₁ g₂ A := by
  refine (opNorm_le_iff g₁ g₃ (B ∘ₗ A) (mul_nonneg (opNorm_nonneg _ _ _) (opNorm_nonneg _ _ _))).mpr
    fun u ↦ ?_
  calc
    √(g₃.1 (B (A u)) (B (A u))) ≤ opNorm g₂ g₃ B * √(g₂.1 (A u) (A u)) :=
      sqrt_apply_le g₂ g₃ B (A u)
    _ ≤ opNorm g₂ g₃ B * (opNorm g₁ g₂ A * √(g₁.1 u u)) :=
      mul_le_mul_of_nonneg_left (sqrt_apply_le g₁ g₂ A u) (opNorm_nonneg _ _ _)
    _ = (opNorm g₂ g₃ B * opNorm g₁ g₂ A) * √(g₁.1 u u) := by ring

/-- One-sided quadratic-form comparison for operator norms. -/
theorem opNorm_le_of_quad_bounds [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    {g₁ g₁' : InnerProductForm V} {g₂ g₂' : InnerProductForm V'} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ u : V, g₁.1 u u ≤ C₁ * g₁'.1 u u)
    (h₂ : ∀ w : V', g₂'.1 w w ≤ C₂ * g₂.1 w w)
    (A : V →ₗ[ℝ] V') :
    opNorm g₁' g₂' A ≤ √(C₁ * C₂) * opNorm g₁ g₂ A := by
  refine (opNorm_le_iff g₁' g₂' A (mul_nonneg (Real.sqrt_nonneg _) (opNorm_nonneg _ _ _))).mpr
    fun u ↦ ?_
  have h1s : √(g₁.1 u u) ≤ √C₁ * √(g₁'.1 u u) := by
    rw [← Real.sqrt_mul hC₁]; exact Real.sqrt_le_sqrt (h₁ u)
  have h2s : √(g₂'.1 (A u) (A u)) ≤ √C₂ * √(g₂.1 (A u) (A u)) := by
    rw [← Real.sqrt_mul hC₂]; exact Real.sqrt_le_sqrt (h₂ (A u))
  calc
    √(g₂'.1 (A u) (A u)) ≤ √C₂ * √(g₂.1 (A u) (A u)) := h2s
    _ ≤ √C₂ * (opNorm g₁ g₂ A * √(g₁.1 u u)) :=
      mul_le_mul_of_nonneg_left (sqrt_apply_le g₁ g₂ A u) (Real.sqrt_nonneg _)
    _ ≤ √C₂ * (opNorm g₁ g₂ A * (√C₁ * √(g₁'.1 u u))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1s (opNorm_nonneg _ _ _)) (Real.sqrt_nonneg _)
    _ = (√C₁ * √C₂ * opNorm g₁ g₂ A) * √(g₁'.1 u u) := by ring
    _ = (√(C₁ * C₂) * opNorm g₁ g₂ A) * √(g₁'.1 u u) := by rw [Real.sqrt_mul hC₁]

/-- Two-sided quadratic-form comparison: if `C⁻¹ g₁ ≤ g₁' ≤ C g₁` and `C⁻¹ g₂ ≤ g₂' ≤ C g₂` as
quadratic forms with `C > 0`, then `C⁻¹ ‖A‖_{g₁,g₂} ≤ ‖A‖_{g₁',g₂'} ≤ C ‖A‖_{g₁,g₂}`. -/
theorem opNorm_quad_comparison [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    {g₁ g₁' : InnerProductForm V} {g₂ g₂' : InnerProductForm V'} {C : ℝ} (hC : 0 < C)
    (h₁ : ∀ u : V, C⁻¹ * g₁.1 u u ≤ g₁'.1 u u ∧ g₁'.1 u u ≤ C * g₁.1 u u)
    (h₂ : ∀ w : V', C⁻¹ * g₂.1 w w ≤ g₂'.1 w w ∧ g₂'.1 w w ≤ C * g₂.1 w w)
    (A : V →ₗ[ℝ] V') :
    C⁻¹ * opNorm g₁ g₂ A ≤ opNorm g₁' g₂' A ∧ opNorm g₁' g₂' A ≤ C * opNorm g₁ g₂ A := by
  have hup := opNorm_le_of_quad_bounds hC.le hC.le
    (fun u ↦ (inv_mul_le_iff₀ hC).mp (h₁ u).1) (fun w ↦ (h₂ w).2) A
  have hdn := opNorm_le_of_quad_bounds hC.le hC.le
    (fun u ↦ (h₁ u).2) (fun w ↦ (inv_mul_le_iff₀ hC).mp (h₂ w).1) A
  rw [Real.sqrt_mul_self hC.le] at hup hdn
  exact ⟨(inv_mul_le_iff₀ hC).mpr hdn, hup⟩

/-- Joint continuity of `opNorm` in matrix coordinates `(M, g₁, g₂)` with respect to any finite
bases `b₁`, `b₂`. -/
theorem continuous_opNorm_toLin [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    {m m' : ℕ} (b₁ : Module.Basis (Fin m) ℝ V) (b₂ : Module.Basis (Fin m') ℝ V') :
    Continuous (fun p : Matrix (Fin m') (Fin m) ℝ × InnerProductForm V × InnerProductForm V' ↦
      opNorm p.2.1 p.2.2 (Matrix.toLin b₁ b₂ p.1)) := by
  have heq : (fun p : Matrix (Fin m') (Fin m) ℝ × InnerProductForm V × InnerProductForm V' ↦
      opNorm p.2.1 p.2.2 (Matrix.toLin b₁ b₂ p.1)) =
      fun p ↦ ‖(((gramMatrixEquiv b₂ p.2.2).sqrt : Matrix (Fin m') (Fin m') ℝ).toEuclideanLin ∘ₗ
          p.1.toEuclideanLin ∘ₗ
          ((gramMatrixEquiv b₁ p.2.1).invSqrt :
            Matrix (Fin m) (Fin m) ℝ).toEuclideanLin).toContinuousLinearMap‖ := by
    funext p
    rw [opNorm_eq_clm_norm b₁ b₂ p.2.1 p.2.2 (Matrix.toLin b₁ b₂ p.1), LinearMap.toMatrix_toLin]
  rw [heq]
  have htoCLM : ∀ {k l : ℕ}, Continuous
      (fun M : Matrix (Fin k) (Fin l) ℝ ↦ M.toEuclideanLin.toContinuousLinearMap) := by
    intro k l
    let φ : Matrix (Fin k) (Fin l) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
      { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap
        map_add' := fun M N ↦ by ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        map_smul' := fun c M ↦ by ext x i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply] }
    exact φ.continuous_of_finiteDimensional
  let P := Matrix (Fin m') (Fin m) ℝ × InnerProductForm V × InnerProductForm V'
  have hQ₁ : Continuous (fun p : P ↦
      (((gramMatrixEquiv b₁ p.2.1).invSqrt :
        Matrix (Fin m) (Fin m) ℝ).toEuclideanLin).toContinuousLinearMap) :=
    htoCLM.comp ((PosDefMatrix.isEmbedding_coe.continuous.comp PosDefMatrix.continuous_invSqrt).comp
      ((gramMatrixIsometryEquiv b₁).continuous.comp (continuous_fst.comp continuous_snd)))
  have hQ₂ : Continuous (fun p : P ↦
      (((gramMatrixEquiv b₂ p.2.2).sqrt :
        Matrix (Fin m') (Fin m') ℝ).toEuclideanLin).toContinuousLinearMap) :=
    htoCLM.comp ((PosDefMatrix.isEmbedding_coe.continuous.comp PosDefMatrix.continuous_sqrt).comp
      ((gramMatrixIsometryEquiv b₂).continuous.comp (continuous_snd.comp continuous_snd)))
  have hM : Continuous (fun p : P ↦ p.1.toEuclideanLin.toContinuousLinearMap) :=
    htoCLM.comp continuous_fst
  have hMQ₁ : Continuous (fun p : P ↦
      p.1.toEuclideanLin.toContinuousLinearMap ∘L
        (((gramMatrixEquiv b₁ p.2.1).invSqrt :
          Matrix (Fin m) (Fin m) ℝ).toEuclideanLin).toContinuousLinearMap) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m'))).continuous₂.comp (hM.prodMk hQ₁)
  have hcomp : Continuous (fun p : P ↦
      (((gramMatrixEquiv b₂ p.2.2).sqrt :
        Matrix (Fin m') (Fin m') ℝ).toEuclideanLin).toContinuousLinearMap ∘L
        (p.1.toEuclideanLin.toContinuousLinearMap ∘L
          (((gramMatrixEquiv b₁ p.2.1).invSqrt :
            Matrix (Fin m) (Fin m) ℝ).toEuclideanLin).toContinuousLinearMap)) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m'))
      (EuclideanSpace ℝ (Fin m'))).continuous₂.comp (hQ₂.prodMk hMQ₁)
  refine continuous_norm.comp (hcomp.congr fun p ↦ ?_)
  ext x; rfl

/-- Joint continuity of `opNorm` on `(V →L[ℝ] V') × InnerProductForm V × InnerProductForm V'` for
finite-dimensional real normed spaces `V`, `V'`. -/
theorem continuous_opNorm_clm {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] :
    Continuous (fun p : (E →L[ℝ] E') × InnerProductForm E × InnerProductForm E' ↦
      opNorm p.2.1 p.2.2 p.1.toLinearMap) := by
  let b₁ := Module.finBasis ℝ E
  let b₂ := Module.finBasis ℝ E'
  have hmat : Continuous (fun A : E →L[ℝ] E' ↦ LinearMap.toMatrix b₁ b₂ A.toLinearMap) := by
    let ψ : (E →L[ℝ] E') →ₗ[ℝ] Matrix (Fin (Module.finrank ℝ E')) (Fin (Module.finrank ℝ E)) ℝ :=
      { toFun := fun A ↦ LinearMap.toMatrix b₁ b₂ A.toLinearMap
        map_add' := fun A B ↦ by simp [map_add]
        map_smul' := fun c A ↦ by simp [map_smul] }
    exact ψ.continuous_of_finiteDimensional
  refine ((continuous_opNorm_toLin b₁ b₂).comp (hmat.prodMap continuous_id)).congr fun p ↦ ?_
  simp [Matrix.toLin_toMatrix]

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_eq_l2_opNorm_orthonormal
    {m : ℕ} (e₁ : Module.Basis (Fin m) ℝ V) (e₂ : Module.Basis (Fin m) ℝ V')
    (g₁ : InnerProductForm V) (g₂ : InnerProductForm V')
    (h₁ : gramMatrixEquiv e₁ g₁ = 1) (h₂ : gramMatrixEquiv e₂ g₂ = 1) (A : V →ₗ[ℝ] V') :
    opNorm g₁ g₂ A = ‖LinearMap.toMatrix e₁ e₂ A‖ := by
  rw [opNorm_eq_clm_norm e₁ e₂ g₁ g₂ A, h₁, h₂]
  have h1half : ((1 : PosDefMatrix (Fin m)).sqrt : Matrix (Fin m) (Fin m) ℝ) = 1 := CFC.one_rpow
  have h1neghalf : ((1 : PosDefMatrix (Fin m)).invSqrt : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    CFC.one_rpow
  have heq : ((((1 : PosDefMatrix (Fin m)).sqrt : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin ∘ₗ
      (LinearMap.toMatrix e₁ e₂ A).toEuclideanLin ∘ₗ
      ((1 : PosDefMatrix (Fin m)).invSqrt :
        Matrix (Fin m) (Fin m) ℝ).toEuclideanLin).toContinuousLinearMap) =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (LinearMap.toMatrix e₁ e₂ A) := by
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 ?_
    change ((1 : PosDefMatrix (Fin m)).sqrt : Matrix (Fin m) (Fin m) ℝ) *ᵥ
      ((LinearMap.toMatrix e₁ e₂ A) *ᵥ
        (((1 : PosDefMatrix (Fin m)).invSqrt : Matrix (Fin m) (Fin m) ℝ) *ᵥ x.ofLp)) =
      (LinearMap.toMatrix e₁ e₂ A) *ᵥ x.ofLp
    rw [h1half, h1neghalf, one_mulVec, one_mulVec]
  rw [heq, Matrix.l2_opNorm_toEuclideanCLM]

private lemma singular_value_setup [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (g₁ : InnerProductForm V) (g₂ : InnerProductForm V') (A : V ≃ₗ[ℝ] V') :
    ∃ (M : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ) (hM : IsUnit M),
      dist (pullback A.symm g₁) g₂ = dist (PosDefMatrix.invMulTranspose M hM) 1 ∧
      opNorm g₁ g₂ A.toLinearMap =
        @Norm.norm (Matrix _ _ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm M ∧
      opNorm g₂ g₁ A.symm.toLinearMap =
        @Norm.norm (Matrix _ _ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm M⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  let e₁ := orthonormalBasis g₁
  let e₂ : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V' :=
    (orthonormalBasis g₂).reindex (finCongr A.finrank_eq.symm)
  have he₁ : gramMatrixEquiv e₁ g₁ = 1 := gramMatrixEquiv_orthonormalBasis g₁
  have he₂ : gramMatrixEquiv e₂ g₂ = 1 := by
    ext i j
    simp only [gramMatrixEquiv_apply_entry, e₂, Module.Basis.reindex_apply, PosDefMatrix.coe_one]
    have h := gramMatrixEquiv_orthonormalBasis g₂
    have hij := congrFun (congrFun (congrArg PosDefMatrix.val h)
      ((finCongr A.finrank_eq.symm).symm i)) ((finCongr A.finrank_eq.symm).symm j)
    rw [gramMatrixEquiv_apply_entry, PosDefMatrix.coe_one, Matrix.one_apply] at hij
    simpa [Matrix.one_apply, Equiv.apply_eq_iff_eq] using hij
  let M := LinearMap.toMatrix e₁ e₂ A.toLinearMap
  let N := LinearMap.toMatrix e₂ e₁ A.symm.toLinearMap
  have hMN : M * N = 1 := by
    rw [← LinearMap.toMatrix_comp e₂ e₁ e₂ A.toLinearMap A.symm.toLinearMap]
    have hcomp : A.toLinearMap ∘ₗ A.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hcomp, LinearMap.toMatrix_id]
  have hNM : N * M = 1 := by
    rw [← LinearMap.toMatrix_comp e₁ e₂ e₁ A.symm.toLinearMap A.toLinearMap]
    have hcomp : A.symm.toLinearMap ∘ₗ A.toLinearMap = LinearMap.id := by ext x; simp
    rw [hcomp, LinearMap.toMatrix_id]
  have hM : IsUnit M := isUnit_iff_exists.mpr ⟨N, hMN, hNM⟩
  have hN_eq : N = M⁻¹ := (Matrix.inv_eq_right_inv hMN).symm
  have hgram_pb : gramMatrixEquiv e₂ (pullback A.symm g₁) = PosDefMatrix.invMulTranspose M hM := by
    have h1 : LinearMap.BilinForm.toMatrix e₂ (pullback A.symm g₁).1 = Nᵀ * 1 * N := by
      have hcomp :=
        LinearMap.BilinForm.toMatrix_comp e₁ e₂ g₁.1 A.symm.toLinearMap A.symm.toLinearMap
      change LinearMap.BilinForm.toMatrix e₂ (g₁.1.comp A.symm.toLinearMap A.symm.toLinearMap) = _
      rw [hcomp]
      have hhe₁ : LinearMap.BilinForm.toMatrix e₁ g₁.1 = 1 := by
        simpa [coe_gramMatrixEquiv, PosDefMatrix.coe_one] using congrArg PosDefMatrix.val he₁
      rw [hhe₁]
    have h2 : Nᵀ * 1 * N = (M * Mᵀ)⁻¹ := by
      rw [Matrix.mul_one, hN_eq]
      refine (Matrix.inv_eq_right_inv ?_).symm
      have hdet := (isUnit_iff_isUnit_det M).mp hM
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ (M⁻¹)ᵀ, ← transpose_mul,
        Matrix.nonsing_inv_mul _ hdet, transpose_one, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hdet]
    exact PosDefMatrix.ext (h1.trans h2)
  refine ⟨M, hM, ?_, ?_, ?_⟩
  · rw [dist_eq_dist_gramMatrix e₂, hgram_pb, he₂]
  · exact opNorm_eq_l2_opNorm_orthonormal e₁ e₂ g₁ g₂ he₁ he₂ A.toLinearMap
  · rw [opNorm_eq_l2_opNorm_orthonormal e₂ e₁ g₂ g₁ he₂ he₁ A.symm.toLinearMap, ← hN_eq]

/-- Lower singular-value comparison bound on `InnerProductForm`:
`2 * log (max ‖A‖_{g₁,g₂} ‖A⁻¹‖_{g₂,g₁}) ≤ dist (pullback A.symm g₁) g₂`. -/
theorem le_dist_pullback_symm [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (g₁ : InnerProductForm V) (g₂ : InnerProductForm V') (A : V ≃ₗ[ℝ] V') :
    2 * Real.log (max (opNorm g₁ g₂ A.toLinearMap) (opNorm g₂ g₁ A.symm.toLinearMap)) ≤
      dist (pullback A.symm g₁) g₂ := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨M, hM, hdist, hA, hAinv⟩ := singular_value_setup g₁ g₂ A
  rw [hdist, hA, hAinv]
  exact PosDefMatrix.le_dist_inv_mul_transpose_one M hM

/-- Upper singular-value comparison bound on `InnerProductForm`:
`dist (pullback A.symm g₁) g₂ ≤ 2 * √(dim V) * log (max ‖A‖_{g₁,g₂} ‖A⁻¹‖_{g₂,g₁})`. -/
theorem dist_pullback_symm_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
    (g₁ : InnerProductForm V) (g₂ : InnerProductForm V') (A : V ≃ₗ[ℝ] V') :
    dist (pullback A.symm g₁) g₂ ≤
      2 * √(Module.finrank ℝ V : ℝ) *
        Real.log (max (opNorm g₁ g₂ A.toLinearMap) (opNorm g₂ g₁ A.symm.toLinearMap)) := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨M, hM, hdist, hA, hAinv⟩ := singular_value_setup g₁ g₂ A
  rw [hdist, hA, hAinv]
  simpa only [Fintype.card_fin] using PosDefMatrix.dist_inv_mul_transpose_one_le M hM

end OpNorm

/-! ### 5. Nontrivial witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Standard Euclidean inner product on `Fin 2 → ℝ`. -/
def stdFinTwo : InnerProductForm (Fin 2 → ℝ) :=
  (gramMatrixEquiv (Pi.basisFun ℝ (Fin 2))).symm 1

/-- Anisotropic diagonal inner product `diag(exp 1, 1)` on `Fin 2 → ℝ`. -/
def expDiagFinTwo : InnerProductForm (Fin 2 → ℝ) :=
  (gramMatrixEquiv (Pi.basisFun ℝ (Fin 2))).symm
    ⟨diagonal ![Real.exp 1, 1], PosDef.diagonal fun i ↦ by fin_cases i <;> simp [Real.exp_pos]⟩

/-- Concrete witness on `InnerProductForm (Fin 2 → ℝ)`: the anisotropic form `diag(exp 1, 1)`
lies at distance `1` from the standard Euclidean inner product. -/
theorem witness_dist_expDiagFinTwo_stdFinTwo :
    dist expDiagFinTwo stdFinTwo = 1 := by
  rw [dist_eq_dist_gramMatrix (Pi.basisFun ℝ (Fin 2))]
  simpa [expDiagFinTwo, stdFinTwo] using PosDefMatrix.witness_dist_diag_exp_one

/-- Concrete pullback witness: swapping the two coordinates of `Fin 2 → ℝ` is an isometry of
`InnerProductForm (Fin 2 → ℝ)` that moves `expDiagFinTwo` while preserving its distance `1` to
`stdFinTwo`. -/
theorem witness_pullback_swap_finTwo :
    let swap : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
    dist (pullback swap expDiagFinTwo) (pullback swap stdFinTwo) = 1 ∧
      pullback swap expDiagFinTwo ≠ expDiagFinTwo := by
  intro swap
  refine ⟨by rw [dist_pullback, witness_dist_expDiagFinTwo_stdFinTwo], fun h ↦ ?_⟩
  have hev : (pullback swap expDiagFinTwo).1 (Pi.basisFun ℝ (Fin 2) 0) (Pi.basisFun ℝ (Fin 2) 0) =
      expDiagFinTwo.1 (Pi.basisFun ℝ (Fin 2) 0) (Pi.basisFun ℝ (Fin 2) 0) :=
    congrArg (fun g : InnerProductForm (Fin 2 → ℝ) ↦
      g.1 (Pi.basisFun ℝ (Fin 2) 0) (Pi.basisFun ℝ (Fin 2) 0)) h
  have h0 : (pullback swap expDiagFinTwo).1 (Pi.basisFun ℝ (Fin 2) 0) (Pi.basisFun ℝ (Fin 2) 0) =
      1 := by
    simp only [pullback_apply, expDiagFinTwo, gramMatrixEquiv_symm_apply, Matrix.toBilin_apply,
      Pi.basisFun_repr, swap, LinearEquiv.funCongrLeft_apply, Pi.basisFun_apply]
    simp [Fin.sum_univ_two, Matrix.diagonal_apply]
  have h1 : expDiagFinTwo.1 (Pi.basisFun ℝ (Fin 2) 0) (Pi.basisFun ℝ (Fin 2) 0) = Real.exp 1 := by
    simp only [expDiagFinTwo, gramMatrixEquiv_symm_apply, Matrix.toBilin_apply, Pi.basisFun_repr,
      Pi.basisFun_apply]
    simp [Fin.sum_univ_two, Matrix.diagonal_apply]
  have hne : (1 : ℝ) ≠ Real.exp 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).ne
  exact hne (h0.symm.trans (hev.trans h1))

end Witnesses

end InnerProductForm
