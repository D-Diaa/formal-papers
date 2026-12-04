/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HermitianManifold.ChernCurvature

import PaperLib.Geometry.Complex.KahlerPotential
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Griffiths and Nakano Curvature Positivity, Rank-1 / Curve Equivalences, and Line-Bundle Witnesses

Under standard Lean axioms, this module develops the curvature positivity hierarchy of smooth
Hermitian holomorphic vector bundles `(V, h, hI)` over finite-dimensional complex manifolds `M`:

1. **Griffiths and Nakano positivity**:
   the Nakano sesquilinear curvature pairing `nakanoSesquilinearForm`, the Griffiths quadratic form
   `griffithsQuadraticForm`, the Nakano quadratic form `nakanoQuadraticForm`, pointwise and global
   positivity/semipositivity predicates `IsGriffithsPositiveAt`, `IsGriffithsSemipositiveAt`,
   `IsGriffithsPositive`, `IsGriffithsSemipositive`, `IsNonzeroNakanoTensor`,
   `IsNakanoSemipositiveAt`, `IsNakanoPositiveAt`, `IsNakanoPositive`, and `IsNakanoSemipositive`,
   the implications `IsNakanoSemipositive → IsGriffithsSemipositive` and
   `IsNakanoPositive → IsGriffithsPositive`, and exact equivalences `Nakano ↔ Griffiths` both for
   holomorphic line bundles (`Module.finrank ℂ F ≤ 1`) and over complex curves
   (`Module.finrank ℂ E ≤ 1`).
2. **Positivity and flatness witnesses on `Bundle.Trivial ℂ ℂ` over `ℂ`**:
   strict positivity (`IsGriffithsPositive` and `IsNakanoPositive`) of the Gaussian Hermitian line
   bundle metric `gaussianTrivialLineBundleMetric` (`e^{-|z|²}`) together with a concrete nonzero
   Nakano tensor witness, and a flat trivial Hermitian line bundle metric
   `flatTrivialLineBundleMetric` proving strict separation between semipositivity and positivity
   (`IsNakanoSemipositive` and `IsGriffithsSemipositive` while `¬ IsGriffithsPositiveAt` and
   `¬ IsNakanoPositiveAt`).

## Main declarations

- `HermitianManifold.nakanoSesquilinearForm`, `HermitianManifold.griffithsQuadraticForm`,
  `HermitianManifold.nakanoQuadraticForm`.
- `HermitianManifold.IsGriffithsPositiveAt`, `HermitianManifold.IsGriffithsSemipositiveAt`,
  `HermitianManifold.IsGriffithsPositive`, `HermitianManifold.IsGriffithsSemipositive`,
  `HermitianManifold.IsNonzeroNakanoTensor`, `HermitianManifold.IsNakanoSemipositiveAt`,
  `HermitianManifold.IsNakanoPositiveAt`, `HermitianManifold.IsNakanoPositive`,
  `HermitianManifold.IsNakanoSemipositive`.
- `HermitianManifold.IsNakanoSemipositiveAt.isGriffithsSemipositiveAt`,
  `HermitianManifold.IsNakanoSemipositive.isGriffithsSemipositive`,
  `HermitianManifold.IsNakanoPositiveAt.isGriffithsPositiveAt`,
  `HermitianManifold.IsNakanoPositive.isGriffithsPositive`.
- `HermitianManifold.isNakanoSemipositive_iff_isGriffithsSemipositive_of_lineBundle`,
  `HermitianManifold.isNakanoPositive_iff_isGriffithsPositive_of_lineBundle`,
  `HermitianManifold.isNakanoSemipositive_iff_isGriffithsSemipositive_of_curve`,
  `HermitianManifold.isNakanoPositive_iff_isGriffithsPositive_of_curve`.
- `HermitianManifold.griffithsQuadraticForm_gaussianTrivialLineBundleMetric`,
  `HermitianManifold.isGriffithsPositive_gaussianTrivialLineBundleMetric`,
  `HermitianManifold.isNakanoPositive_gaussianTrivialLineBundleMetric`,
  `HermitianManifold.flatTrivialLineBundleMetric`,
  `HermitianManifold.isNakanoSemipositive_flatTrivialLineBundleMetric`,
  `HermitianManifold.not_isGriffithsPositiveAt_flatTrivialLineBundleMetric`,
  `HermitianManifold.not_isNakanoPositiveAt_flatTrivialLineBundleMetric`.
-/

public section
noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Module Set TauCeti
open TopologicalSpace VectorField
open scoped Bundle ComplexConjugate ContDiff InnerProductSpace Manifold Matrix
open scoped TauCeti.ComplexManifold Topology

open SmoothAlmostComplexStructure

namespace HermitianManifold

/-! ### 1. Griffiths and Nakano Curvature Positivity and Rank-1 / Curve Equivalences -/

section Positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- The **Nakano sesquilinear curvature pairing** on pairs `(u₁, w₁), (u₂, w₂) ∈ T_x M × V_x`:
`Q_x((u₁, w₁), (u₂, w₂)) = ⟨w₂, (Θ_x(u₁, u₂) + i · Θ_x(u₁, J_x u₂)) w₁⟩_h`.
With this normalization:
- it is `ℂ`-linear in `u₁` (via `J_x`) and `ℂ`-linear in `w₁`,
- it is conjugate-linear in `u₂` (via `J_x`) and conjugate-linear in `w₂`,
- it is Hermitian symmetric: `conj (Q_x(b, a)) = Q_x(a, b)`,
- on the diagonal `Q_x((u, w), (u, w)) = ⟨w, i · Θ_x(u, J_x u) w⟩_h` is real, matching the
  positive `(i Θ)` convention (`+2 |w|² > 0` for the Gaussian line bundle!). -/
def nakanoSesquilinearForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) : ℂ :=
  hermitianInner h hI x w₂
    (chernCurvatureOp E F V h hI x u₁ u₂ w₁ +
      Complex.I • chernCurvatureOp E F V h hI x u₁ (ofComplexManifold E M x u₂) w₁)

/-- Definitional formula for `HermitianManifold.nakanoSesquilinearForm`. -/
theorem nakanoSesquilinearForm_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ =
      hermitianInner h hI x w₂
        (chernCurvatureOp E F V h hI x u₁ u₂ w₁ +
          Complex.I • chernCurvatureOp E F V h hI x u₁ (ofComplexManifold E M x u₂) w₁) := by
  rfl

/-- Pointwise evaluation of `nakanoSesquilinearForm`. -/
@[grind =]
theorem nakanoSesquilinearForm_apply
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ =
      hermitianInner h hI x w₂ (chernCurvatureOp E F V h hI x u₁ u₂ w₁) +
        Complex.I * hermitianInner h hI x w₂
          (chernCurvatureOp E F V h hI x u₁ (ofComplexManifold E M x u₂) w₁) := by
  rw [nakanoSesquilinearForm_def, hermitianInner_add_right, hermitianInner_smul_right]

/-- Diagonal evaluation `Q_x((u, w), (u, w)) = ⟨w, i · Θ_x(u, J_x u) w⟩_h`. -/
@[simp]
theorem nakanoSesquilinearForm_diag
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    nakanoSesquilinearForm h hI x u u w w =
      hermitianInner h hI x w
        (Complex.I • chernCurvatureOp E F V h hI x u (ofComplexManifold E M x u) w) := by
  simp [nakanoSesquilinearForm_def]

/-- Conjugate symmetry of `nakanoSesquilinearForm`:
`conj (Q_x((u₂, w₂), (u₁, w₁))) = Q_x((u₁, w₁), (u₂, w₂))`. -/
theorem nakanoSesquilinearForm_conj_symm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    conj (nakanoSesquilinearForm h hI x u₂ u₁ w₂ w₁) =
      nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ := by
  rw [nakanoSesquilinearForm_apply, nakanoSesquilinearForm_apply, map_add, map_mul,
    Complex.conj_I, hermitianInner_conj_symm, hermitianInner_conj_symm,
    hermitianInner_chernCurvatureOp_left, hermitianInner_chernCurvatureOp_left,
    chernCurvatureOp_antisymm E F V h hI x u₂ u₁, LinearMap.neg_apply,
    chernCurvatureOp_antisymm E F V h hI x (ofComplexManifold E M x u₁) u₂, LinearMap.neg_apply,
    chernCurvatureOp_J_left_eq E F V h hI x u₁ u₂, LinearMap.neg_apply]
  simp only [hermitianInner_neg_right, _root_.neg_neg, mul_neg]; ring

/-- Applying `J_x` to the first tangent argument multiplies `nakanoSesquilinearForm` by `i`. -/
theorem nakanoSesquilinearForm_J_left
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x (ofComplexManifold E M x u₁) u₂ w₁ w₂ =
      Complex.I * nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ := by
  rw [nakanoSesquilinearForm_apply, nakanoSesquilinearForm_apply,
    chernCurvatureOp_J_left_eq E F V h hI x u₁ u₂,
    chernCurvatureOp_J_invariant E F V h hI x u₁ u₂]
  simp only [LinearMap.neg_apply, hermitianInner_neg_right]
  rw [mul_add, ← mul_assoc, Complex.I_mul_I]; ring

/-- Applying `J_x` to the second tangent argument multiplies `nakanoSesquilinearForm` by `-i`. -/
theorem nakanoSesquilinearForm_J_right
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ (ofComplexManifold E M x u₂) w₁ w₂ =
      -Complex.I * nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ := by
  rw [← nakanoSesquilinearForm_conj_symm, nakanoSesquilinearForm_J_left, map_mul, Complex.conj_I,
    nakanoSesquilinearForm_conj_symm]

/-- `ℂ`-linearity of `nakanoSesquilinearForm` in the first fiber argument `w₁`. -/
theorem nakanoSesquilinearForm_smul_left
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (c : ℂ) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ u₂ (c • w₁) w₂ =
      c * nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ := by
  simp only [nakanoSesquilinearForm_apply, map_smul, hermitianInner_smul_right]; ring

/-- `ℂ`-antilinearity of `nakanoSesquilinearForm` in the second fiber argument `w₂`. -/
theorem nakanoSesquilinearForm_smul_right
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (c : ℂ) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ u₂ w₁ (c • w₂) =
      conj c * nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ := by
  simp only [nakanoSesquilinearForm_apply, hermitianInner_smul_left]; ring

/-- `J_x` on `u₁` transfers to multiplication by `i` on `w₁` in `nakanoSesquilinearForm`. -/
theorem nakanoSesquilinearForm_J_left_eq_smul
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x (ofComplexManifold E M x u₁) u₂ w₁ w₂ =
      nakanoSesquilinearForm h hI x u₁ u₂ (Complex.I • w₁) w₂ := by
  rw [nakanoSesquilinearForm_J_left, nakanoSesquilinearForm_smul_left]

/-- `J_x` on `u₂` transfers to multiplication by `i` on `w₂` in `nakanoSesquilinearForm`. -/
theorem nakanoSesquilinearForm_J_right_eq_smul
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ (ofComplexManifold E M x u₂) w₁ w₂ =
      nakanoSesquilinearForm h hI x u₁ u₂ w₁ (Complex.I • w₂) := by
  rw [nakanoSesquilinearForm_J_right, nakanoSesquilinearForm_smul_right, Complex.conj_I]

/-- Additivity of `nakanoSesquilinearForm` in the first tangent argument. -/
theorem nakanoSesquilinearForm_add_tangent_left
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₁' u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x (u₁ + u₁') u₂ w₁ w₂ =
      nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ +
        nakanoSesquilinearForm h hI x u₁' u₂ w₁ w₂ := by
  simp only [nakanoSesquilinearForm_apply, map_add, LinearMap.add_apply,
    hermitianInner_add_right]; ring

/-- Additivity of `nakanoSesquilinearForm` in the second tangent argument. -/
theorem nakanoSesquilinearForm_add_tangent_right
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ u₂' : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ (u₂ + u₂') w₁ w₂ =
      nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ +
        nakanoSesquilinearForm h hI x u₁ u₂' w₁ w₂ := by
  simp only [nakanoSesquilinearForm_apply, map_add, LinearMap.add_apply,
    hermitianInner_add_right]; ring

/-- `ℝ`-homogeneity of `nakanoSesquilinearForm` in the first tangent argument. -/
theorem nakanoSesquilinearForm_smul_tangent_left
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (r : ℝ) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x (r • u₁) u₂ w₁ w₂ =
      (r : ℂ) * nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ := by
  simp only [nakanoSesquilinearForm_apply, map_smul, LinearMap.smul_apply,
    ← algebraMap_smul ℂ r, hermitianInner_smul_right, Complex.coe_algebraMap]; ring

/-- `ℝ`-homogeneity of `nakanoSesquilinearForm` in the second tangent argument. -/
theorem nakanoSesquilinearForm_smul_tangent_right
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (r : ℝ) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ (r • u₂) w₁ w₂ =
      (r : ℂ) * nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ := by
  rw [← nakanoSesquilinearForm_conj_symm, nakanoSesquilinearForm_smul_tangent_left, map_mul,
    Complex.conj_ofReal, nakanoSesquilinearForm_conj_symm]

/-- Additivity of `nakanoSesquilinearForm` in the first fiber argument. -/
theorem nakanoSesquilinearForm_add_fiber_left
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₁' w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ u₂ (w₁ + w₁') w₂ =
      nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ +
        nakanoSesquilinearForm h hI x u₁ u₂ w₁' w₂ := by
  simp only [nakanoSesquilinearForm_apply, map_add, hermitianInner_add_right]; ring

/-- Additivity of `nakanoSesquilinearForm` in the second fiber argument. -/
theorem nakanoSesquilinearForm_add_fiber_right
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ w₂' : V x) :
    nakanoSesquilinearForm h hI x u₁ u₂ w₁ (w₂ + w₂') =
      nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂ +
        nakanoSesquilinearForm h hI x u₁ u₂ w₁ w₂' := by
  simp only [nakanoSesquilinearForm_apply, hermitianInner_add_left]; ring

/-- Vanishing of `nakanoSesquilinearForm` when the first tangent argument is `0`. -/
theorem nakanoSesquilinearForm_zero_tangent_left
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x 0 u₂ w₁ w₂ = 0 := by
  simp [nakanoSesquilinearForm_apply, hermitianInner_zero_right]

/-- Vanishing of `nakanoSesquilinearForm` when the second tangent argument is `0`. -/
theorem nakanoSesquilinearForm_zero_tangent_right
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ 0 w₁ w₂ = 0 := by
  simp [nakanoSesquilinearForm_apply, hermitianInner_zero_right]

/-- Vanishing of `nakanoSesquilinearForm` when the first fiber argument is `0`. -/
theorem nakanoSesquilinearForm_zero_fiber_left
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ u₂ 0 w₂ = 0 := by
  simp [nakanoSesquilinearForm_apply, hermitianInner_zero_right]

/-- Vanishing of `nakanoSesquilinearForm` when the second fiber argument is `0`. -/
theorem nakanoSesquilinearForm_zero_fiber_right
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ : V x) :
    nakanoSesquilinearForm h hI x u₁ u₂ w₁ 0 = 0 := by
  simp [nakanoSesquilinearForm_apply, hermitianInner_zero_left]

/-- Finite-sum additivity of `nakanoSesquilinearForm` in the first tangent argument. -/
theorem nakanoSesquilinearForm_sum_tangent_left {ι : Type*} (S : Finset ι)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (f : ι → TangentSpace 𝓘(ℝ, E) x) (u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x (∑ j ∈ S, f j) u₂ w₁ w₂ =
      ∑ j ∈ S, nakanoSesquilinearForm h hI x (f j) u₂ w₁ w₂ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nakanoSesquilinearForm_zero_tangent_left]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, nakanoSesquilinearForm_add_tangent_left, ih]

/-- Finite-sum additivity of `nakanoSesquilinearForm` in the second tangent argument. -/
theorem nakanoSesquilinearForm_sum_tangent_right {ι : Type*} (S : Finset ι)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ : TangentSpace 𝓘(ℝ, E) x) (g : ι → TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ (∑ k ∈ S, g k) w₁ w₂ =
      ∑ k ∈ S, nakanoSesquilinearForm h hI x u₁ (g k) w₁ w₂ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nakanoSesquilinearForm_zero_tangent_right]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, nakanoSesquilinearForm_add_tangent_right, ih]

/-- Finite-sum additivity of `nakanoSesquilinearForm` in the first fiber argument. -/
theorem nakanoSesquilinearForm_sum_fiber_left {ι : Type*} (S : Finset ι)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (f : ι → V x) (w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ u₂ (∑ j ∈ S, f j) w₂ =
      ∑ j ∈ S, nakanoSesquilinearForm h hI x u₁ u₂ (f j) w₂ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nakanoSesquilinearForm_zero_fiber_left]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, nakanoSesquilinearForm_add_fiber_left, ih]

/-- Finite-sum additivity of `nakanoSesquilinearForm` in the second fiber argument. -/
theorem nakanoSesquilinearForm_sum_fiber_right {ι : Type*} (S : Finset ι)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u₁ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ : V x) (g : ι → V x) :
    nakanoSesquilinearForm h hI x u₁ u₂ w₁ (∑ k ∈ S, g k) =
      ∑ k ∈ S, nakanoSesquilinearForm h hI x u₁ u₂ w₁ (g k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nakanoSesquilinearForm_zero_fiber_right]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, nakanoSesquilinearForm_add_fiber_right, ih]

/-- The **Griffiths quadratic form** `(i Θ_x)(u ⊗ w, u ⊗ w) = Re ⟨w, i · Θ_x(u, J_x u) w⟩_h`
of `(V, h, hI)` at `x ∈ M`, `u ∈ T_x M`, `w ∈ V x`. -/
def griffithsQuadraticForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) (w : V x) : ℝ :=
  (hermitianInner h hI x w
    (Complex.I • chernCurvatureOp E F V h hI x u (ofComplexManifold E M x u) w)).re

/-- Definitional formula for `HermitianManifold.griffithsQuadraticForm`. -/
theorem griffithsQuadraticForm_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    griffithsQuadraticForm h hI x u w =
      (hermitianInner h hI x w
        (Complex.I • chernCurvatureOp E F V h hI x u (ofComplexManifold E M x u) w)).re := by rfl

/-- Evaluation of `HermitianManifold.griffithsQuadraticForm` via `nakanoSesquilinearForm`. -/
@[simp, grind =]
theorem griffithsQuadraticForm_apply
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    griffithsQuadraticForm h hI x u w =
      (nakanoSesquilinearForm h hI x u u w w).re := by
  rw [griffithsQuadraticForm_def, nakanoSesquilinearForm_diag]

/-- Hermiticity swap for `griffithsQuadraticForm`. -/
theorem griffithsQuadraticForm_eq_re_left
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    griffithsQuadraticForm h hI x u w =
      (hermitianInner h hI x
        (Complex.I • chernCurvatureOp E F V h hI x u (ofComplexManifold E M x u) w) w).re := by
  rw [griffithsQuadraticForm_def, ← Complex.conj_re, hermitianInner_conj_symm]

/-- Complex-scalar identity for `griffithsQuadraticForm` in `u` and `w`. -/
theorem griffithsQuadraticForm_J
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    griffithsQuadraticForm h hI x (ofComplexManifold E M x u) w =
      griffithsQuadraticForm h hI x u w := by
  have hI2 : Complex.I * (-Complex.I) = (1 : ℂ) := by
    rw [mul_neg, Complex.I_mul_I, _root_.neg_neg]
  rw [griffithsQuadraticForm_def, griffithsQuadraticForm_def,
    ← nakanoSesquilinearForm_diag, nakanoSesquilinearForm_J_left,
    nakanoSesquilinearForm_J_right, ← mul_assoc, hI2, one_mul, nakanoSesquilinearForm_diag]

/-- `griffithsQuadraticForm` scales quadratically in `w : V x`. -/
theorem griffithsQuadraticForm_smul_fiber
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : TangentSpace 𝓘(ℝ, E) x) (c : ℂ) (w : V x) :
    griffithsQuadraticForm h hI x u (c • w) =
      Complex.normSq c * griffithsQuadraticForm h hI x u w := by
  rw [griffithsQuadraticForm_def, chernCurvatureOp_smul, smul_comm Complex.I c,
    hermitianInner_smul_left, hermitianInner_smul_right, ← mul_assoc, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq,
    griffithsQuadraticForm_def]

/-- `griffithsQuadraticForm` scales quadratically in `u : T_x M`. -/
theorem griffithsQuadraticForm_smul_tangent
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (r : ℝ) (u : TangentSpace 𝓘(ℝ, E) x) (w : V x) :
    griffithsQuadraticForm h hI x (r • u) w = r ^ 2 * griffithsQuadraticForm h hI x u w := by
  rw [griffithsQuadraticForm_def]
  dsimp only
  rw [((ofComplexManifold E M).toEndomorphism x).map_smul r u,
    LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, ← algebraMap_smul ℂ r,
    smul_comm Complex.I, ← algebraMap_smul ℂ r, smul_comm Complex.I,
    hermitianInner_smul_right, hermitianInner_smul_right, Complex.coe_algebraMap,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, griffithsQuadraticForm_def]; ring

/-- The **Nakano quadratic form** evaluated on a finite sum `∑ j, u_j^{1,0} ⊗ s_j` represented by
`u : Fin m → T_x M` and `s : Fin m → V x`:
`∑ j, ∑ k, Re Q_x((u j, s j), (u k, s k))`. -/
def nakanoQuadraticForm
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) {m : ℕ} (u : Fin m → TangentSpace 𝓘(ℝ, E) x) (s : Fin m → V x) : ℝ :=
  ∑ j : Fin m, ∑ k : Fin m, (nakanoSesquilinearForm h hI x (u j) (u k) (s j) (s k)).re

/-- Definitional formula for `HermitianManifold.nakanoQuadraticForm`. -/
theorem nakanoQuadraticForm_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) {m : ℕ} (u : Fin m → TangentSpace 𝓘(ℝ, E) x) (s : Fin m → V x) :
    nakanoQuadraticForm h hI x u s =
      ∑ j : Fin m, ∑ k : Fin m, (nakanoSesquilinearForm h hI x (u j) (u k) (s j) (s k)).re := by
  rfl

/-- Evaluation of `nakanoQuadraticForm` with real sum pulled outside. -/
theorem nakanoQuadraticForm_eq_re_sum
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) {m : ℕ} (u : Fin m → TangentSpace 𝓘(ℝ, E) x) (s : Fin m → V x) :
    nakanoQuadraticForm h hI x u s =
      (∑ j : Fin m, ∑ k : Fin m, nakanoSesquilinearForm h hI x (u j) (u k) (s j) (s k)).re := by
  simp only [nakanoQuadraticForm_def, Complex.re_sum]

/-- Single-term (`m = 1`) specialization: `nakanoQuadraticForm` reduces to
`griffithsQuadraticForm`. -/
@[simp]
theorem nakanoQuadraticForm_fin_one
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (u : Fin 1 → TangentSpace 𝓘(ℝ, E) x) (s : Fin 1 → V x) :
    nakanoQuadraticForm h hI x u s = griffithsQuadraticForm h hI x (u 0) (s 0) := by
  rw [nakanoQuadraticForm_def, Fin.sum_univ_one, Fin.sum_univ_one, griffithsQuadraticForm_apply]

/-- `(V, h, hI)` is **Griffiths positive at `x`** (`IsGriffithsPositiveAt`) if
`griffithsQuadraticForm h hI x u w > 0` for every nonzero `u ∈ T_x M` and nonzero `w ∈ V x`. -/
def IsGriffithsPositiveAt
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) : Prop :=
  ∀ (u : TangentSpace 𝓘(ℝ, E) x) (w : V x), u ≠ 0 → w ≠ 0 →
    0 < griffithsQuadraticForm h hI x u w

/-- `(V, h, hI)` is **Griffiths semipositive at `x`** (`IsGriffithsSemipositiveAt`) if
`0 ≤ griffithsQuadraticForm h hI x u w` for all `u ∈ T_x M` and `w ∈ V x`. -/
def IsGriffithsSemipositiveAt
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) : Prop :=
  ∀ (u : TangentSpace 𝓘(ℝ, E) x) (w : V x), 0 ≤ griffithsQuadraticForm h hI x u w

/-- `(V, h, hI)` is globally **Griffiths positive** on `M` if it is Griffiths positive at every
`x ∈ M`. -/
def IsGriffithsPositive
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) : Prop :=
  ∀ x : M, IsGriffithsPositiveAt h hI x

/-- `(V, h, hI)` is globally **Griffiths semipositive** on `M` if it is Griffiths semipositive at
every `x ∈ M`. -/
def IsGriffithsSemipositive
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) : Prop :=
  ∀ x : M, IsGriffithsSemipositiveAt h hI x

/-- A tuple `(u_j, s_j)` represents a nonzero tensor `∑ j, u_j^{1,0} ⊗ s_j ≠ 0` in the `(1, 0)`
complex tangent space `(T_x M, J_x) ⊗_ℂ V_x` if there exist an `ℝ`-linear functional
`α : T_x M →ₗ[ℝ] ℂ` satisfying `α(J_x v) = i α(v)` and a `ℂ`-linear functional `β : V_x →ₗ[ℂ] ℂ`
such that `∑ j, α(u_j) * β(s_j) ≠ 0`. -/
def IsNonzeroNakanoTensor
    (V : M → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    (x : M) {m : ℕ} (u : Fin m → TangentSpace 𝓘(ℝ, E) x) (s : Fin m → V x) : Prop :=
  ∃ (α : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℂ) (_hα : ∀ v, α (ofComplexManifold E M x v) =
      Complex.I * α v) (β : V x →ₗ[ℂ] ℂ), ∑ j : Fin m, α (u j) * β (s j) ≠ 0

/-- `(V, h, hI)` is **Nakano semipositive at `x`** (`IsNakanoSemipositiveAt`) if
`0 ≤ nakanoQuadraticForm h hI x u s` for all `m : ℕ`, `u : Fin m → T_x M`, `s : Fin m → V_x`. -/
def IsNakanoSemipositiveAt
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) : Prop :=
  ∀ (m : ℕ) (u : Fin m → TangentSpace 𝓘(ℝ, E) x) (s : Fin m → V x),
    0 ≤ nakanoQuadraticForm h hI x u s

/-- `(V, h, hI)` is **Nakano positive at `x`** (`IsNakanoPositiveAt`) if
`0 < nakanoQuadraticForm h hI x u s` for every finite tensor `∑ j, u_j^{1,0} ⊗ s_j ≠ 0`
(`IsNonzeroNakanoTensor`). -/
def IsNakanoPositiveAt
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) : Prop :=
  ∀ (m : ℕ) (u : Fin m → TangentSpace 𝓘(ℝ, E) x) (s : Fin m → V x),
    IsNonzeroNakanoTensor V x u s → 0 < nakanoQuadraticForm h hI x u s

/-- `(V, h, hI)` is globally **Nakano positive** on `M`. -/
def IsNakanoPositive
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) : Prop :=
  ∀ x : M, IsNakanoPositiveAt h hI x

/-- `(V, h, hI)` is globally **Nakano semipositive** on `M`. -/
def IsNakanoSemipositive
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) : Prop :=
  ∀ x : M, IsNakanoSemipositiveAt h hI x

/-- Definitional formula for `HermitianManifold.IsGriffithsPositiveAt`. -/
theorem isGriffithsPositiveAt_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsGriffithsPositiveAt h hI x ↔ ∀ (u : TangentSpace 𝓘(ℝ, E) x) (w : V x), u ≠ 0 → w ≠ 0 →
      0 < griffithsQuadraticForm h hI x u w := Iff.rfl

/-- Pointwise Griffiths positivity characterization via `griffithsQuadraticForm`. -/
@[simp, grind =]
theorem isGriffithsPositiveAt_iff
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsGriffithsPositiveAt h hI x ↔ ∀ (u : TangentSpace 𝓘(ℝ, E) x) (w : V x), u ≠ 0 → w ≠ 0 →
      0 < griffithsQuadraticForm h hI x u w := Iff.rfl

/-- Definitional formula for `HermitianManifold.IsGriffithsSemipositiveAt`. -/
theorem isGriffithsSemipositiveAt_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsGriffithsSemipositiveAt h hI x ↔
      ∀ (u : TangentSpace 𝓘(ℝ, E) x) (w : V x), 0 ≤ griffithsQuadraticForm h hI x u w := Iff.rfl

/-- Pointwise Griffiths semipositivity characterization via `griffithsQuadraticForm`. -/
@[simp, grind =]
theorem isGriffithsSemipositiveAt_iff
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsGriffithsSemipositiveAt h hI x ↔
      ∀ (u : TangentSpace 𝓘(ℝ, E) x) (w : V x), 0 ≤ griffithsQuadraticForm h hI x u w := Iff.rfl

/-- Definitional formula for `HermitianManifold.IsGriffithsPositive`. -/
theorem isGriffithsPositive_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsGriffithsPositive h hI ↔ ∀ x : M, IsGriffithsPositiveAt h hI x := Iff.rfl

/-- Global Griffiths positivity characterization via pointwise Griffiths positivity. -/
@[simp, grind =]
theorem isGriffithsPositive_iff
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsGriffithsPositive h hI ↔ ∀ x : M, IsGriffithsPositiveAt h hI x := Iff.rfl

/-- Definitional formula for `HermitianManifold.IsGriffithsSemipositive`. -/
theorem isGriffithsSemipositive_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsGriffithsSemipositive h hI ↔ ∀ x : M, IsGriffithsSemipositiveAt h hI x := Iff.rfl

/-- Global Griffiths semipositivity characterization via pointwise semipositivity. -/
@[simp, grind =]
theorem isGriffithsSemipositive_iff
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsGriffithsSemipositive h hI ↔ ∀ x : M, IsGriffithsSemipositiveAt h hI x := Iff.rfl

/-- Definitional formula for `HermitianManifold.IsNakanoSemipositiveAt`. -/
theorem isNakanoSemipositiveAt_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsNakanoSemipositiveAt h hI x ↔
      ∀ (m : ℕ) (u : Fin m → TangentSpace 𝓘(ℝ, E) x) (s : Fin m → V x),
        0 ≤ nakanoQuadraticForm h hI x u s := Iff.rfl

/-- Pointwise Nakano semipositivity characterization via `nakanoQuadraticForm`. -/
@[simp, grind =]
theorem isNakanoSemipositiveAt_iff
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsNakanoSemipositiveAt h hI x ↔
      ∀ (m : ℕ) (u : Fin m → TangentSpace 𝓘(ℝ, E) x) (s : Fin m → V x),
        0 ≤ nakanoQuadraticForm h hI x u s := Iff.rfl

/-- Definitional formula for `HermitianManifold.IsNakanoPositiveAt`. -/
theorem isNakanoPositiveAt_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsNakanoPositiveAt h hI x ↔
      ∀ (m : ℕ) (u : Fin m → TangentSpace 𝓘(ℝ, E) x) (s : Fin m → V x),
        IsNonzeroNakanoTensor V x u s → 0 < nakanoQuadraticForm h hI x u s := Iff.rfl

/-- Pointwise Nakano positivity characterization via `nakanoQuadraticForm`. -/
@[simp, grind =]
theorem isNakanoPositiveAt_iff
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsNakanoPositiveAt h hI x ↔
      ∀ (m : ℕ) (u : Fin m → TangentSpace 𝓘(ℝ, E) x) (s : Fin m → V x),
        IsNonzeroNakanoTensor V x u s → 0 < nakanoQuadraticForm h hI x u s := Iff.rfl

/-- Definitional formula for `HermitianManifold.IsNakanoPositive`. -/
theorem isNakanoPositive_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsNakanoPositive h hI ↔ ∀ x : M, IsNakanoPositiveAt h hI x := Iff.rfl

/-- Global Nakano positivity characterization via pointwise Nakano positivity. -/
@[simp, grind =]
theorem isNakanoPositive_iff
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsNakanoPositive h hI ↔ ∀ x : M, IsNakanoPositiveAt h hI x := Iff.rfl

/-- Definitional formula for `HermitianManifold.IsNakanoSemipositive`. -/
theorem isNakanoSemipositive_def
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsNakanoSemipositive h hI ↔ ∀ x : M, IsNakanoSemipositiveAt h hI x := Iff.rfl

/-- Global Nakano semipositivity characterization via pointwise semipositivity. -/
@[simp, grind =]
theorem isNakanoSemipositive_iff
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsNakanoSemipositive h hI ↔ ∀ x : M, IsNakanoSemipositiveAt h hI x := Iff.rfl

/-- Pointwise **Nakano semipositivity implies Griffiths semipositivity**. -/
theorem IsNakanoSemipositiveAt.isGriffithsSemipositiveAt
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {x : M} (hN : IsNakanoSemipositiveAt h hI x) : IsGriffithsSemipositiveAt h hI x :=
  fun u w ↦ by simpa using hN 1 (fun _ ↦ u) (fun _ ↦ w)

/-- Global **Nakano semipositivity implies Griffiths semipositivity**. -/
theorem IsNakanoSemipositive.isGriffithsSemipositive
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    (hN : IsNakanoSemipositive h hI) : IsGriffithsSemipositive h hI :=
  fun x ↦ (hN x).isGriffithsSemipositiveAt

/-- Pointwise **Nakano positivity implies Griffiths positivity**. -/
theorem IsNakanoPositiveAt.isGriffithsPositiveAt
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {x : M} (hN : IsNakanoPositiveAt h hI x) : IsGriffithsPositiveAt h hI x := by
  intro u w hu hw
  let τ : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  let bE := Module.Free.chooseBasis ℂ E
  have huE : τ u ≠ 0 := fun h0 ↦ hu (τ.injective (by simpa using h0))
  have hcoordE : ∃ i, bE.coord i (τ u) ≠ 0 := by
    by_contra! h0
    exact huE (bE.ext_elem fun i ↦ by simpa [Basis.coord_apply] using h0 i)
  obtain ⟨i, hi⟩ := hcoordE
  let α : TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] ℂ :=
    ((bE.coord i).restrictScalars ℝ).comp τ.toLinearMap
  have hα : ∀ v, α (ofComplexManifold E M x v) = Complex.I * α v := fun v ↦ by
    have hv : τ (ofComplexManifold E M x v) = Complex.I • τ v :=
      ofComplexManifold_apply (E := E) (M := M) x (τ v)
    calc α (ofComplexManifold E M x v)
        = bE.coord i (τ (ofComplexManifold E M x v)) := rfl
      _ = bE.coord i (Complex.I • τ v) := by rw [hv]
      _ = Complex.I * α v := by rw [map_smul, smul_eq_mul]; rfl
  have : Module.Free ℂ (V x) := Module.Free.of_divisionRing ℂ (V x)
  let bV := Module.Free.chooseBasis ℂ (V x)
  have hcoordV : ∃ j, bV.coord j w ≠ 0 := by
    by_contra! h0
    exact hw (bV.ext_elem fun j ↦ by simpa [Basis.coord_apply] using h0 j)
  obtain ⟨j, hj⟩ := hcoordV
  have hne : IsNonzeroNakanoTensor V x (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ w) :=
    ⟨α, hα, bV.coord j, by rw [Fin.sum_univ_one]; exact mul_ne_zero hi hj⟩
  simpa using hN 1 (fun _ ↦ u) (fun _ ↦ w) hne

/-- Global **Nakano positivity implies Griffiths positivity**. -/
theorem IsNakanoPositive.isGriffithsPositive
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    (hN : IsNakanoPositive h hI) : IsGriffithsPositive h hI :=
  fun x ↦ (hN x).isGriffithsPositiveAt

private theorem nakanoSesquilinearForm_complex_left
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (c : ℂ) (v₀ u₂ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x (c.re • v₀ + c.im • ofComplexManifold E M x v₀) u₂ w₁ w₂ =
      c * nakanoSesquilinearForm h hI x v₀ u₂ w₁ w₂ := by
  rw [nakanoSesquilinearForm_add_tangent_left, nakanoSesquilinearForm_smul_tangent_left,
    nakanoSesquilinearForm_smul_tangent_left, nakanoSesquilinearForm_J_left]
  calc (c.re : ℂ) * nakanoSesquilinearForm h hI x v₀ u₂ w₁ w₂ +
        (c.im : ℂ) * (Complex.I * nakanoSesquilinearForm h hI x v₀ u₂ w₁ w₂)
      = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) *
          nakanoSesquilinearForm h hI x v₀ u₂ w₁ w₂ := by ring
    _ = c * nakanoSesquilinearForm h hI x v₀ u₂ w₁ w₂ := by rw [Complex.re_add_im]

private theorem nakanoSesquilinearForm_complex_right
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (c : ℂ) (u₁ v₀ : TangentSpace 𝓘(ℝ, E) x) (w₁ w₂ : V x) :
    nakanoSesquilinearForm h hI x u₁ (c.re • v₀ + c.im • ofComplexManifold E M x v₀) w₁ w₂ =
      conj c * nakanoSesquilinearForm h hI x u₁ v₀ w₁ w₂ := by
  rw [← nakanoSesquilinearForm_conj_symm, nakanoSesquilinearForm_complex_left, map_mul,
    nakanoSesquilinearForm_conj_symm]

/-- If every `u_j` lies in the complex line spanned by `v₀`, then `nakanoQuadraticForm` reduces to
a single `griffithsQuadraticForm` term. -/
private theorem nakanoQuadraticForm_eq_griffiths_of_tangent_span
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {x : M} (v₀ : TangentSpace 𝓘(ℝ, E) x) {m : ℕ} (u : Fin m → TangentSpace 𝓘(ℝ, E) x)
    (s : Fin m → V x) (c : Fin m → ℂ)
    (hu : ∀ j, u j = (c j).re • v₀ + (c j).im • ofComplexManifold E M x v₀) :
    nakanoQuadraticForm h hI x u s =
      griffithsQuadraticForm h hI x v₀ (∑ j : Fin m, c j • s j) := by
  rw [nakanoQuadraticForm_eq_re_sum, griffithsQuadraticForm_apply,
    nakanoSesquilinearForm_sum_fiber_left]
  simp_rw [nakanoSesquilinearForm_sum_fiber_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hu j, hu k, nakanoSesquilinearForm_complex_left, nakanoSesquilinearForm_complex_right,
    nakanoSesquilinearForm_smul_left, nakanoSesquilinearForm_smul_right]

/-- If every `s_j` lies in the complex line spanned by `w₀`, then `nakanoQuadraticForm` reduces to
a single `griffithsQuadraticForm` term. -/
private theorem nakanoQuadraticForm_eq_griffiths_of_fiber_span
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {x : M} (w₀ : V x) {m : ℕ} (u : Fin m → TangentSpace 𝓘(ℝ, E) x)
    (s : Fin m → V x) (c : Fin m → ℂ) (hs : ∀ j, s j = c j • w₀) :
    nakanoQuadraticForm h hI x u s =
      griffithsQuadraticForm h hI x
        (∑ j : Fin m, ((c j).re • u j + (c j).im • ofComplexManifold E M x (u j))) w₀ := by
  rw [nakanoQuadraticForm_eq_re_sum, griffithsQuadraticForm_apply,
    nakanoSesquilinearForm_sum_tangent_left]
  simp_rw [nakanoSesquilinearForm_sum_tangent_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hs j, hs k, nakanoSesquilinearForm_complex_left, nakanoSesquilinearForm_complex_right,
    nakanoSesquilinearForm_smul_left, nakanoSesquilinearForm_smul_right]

omit [FiniteDimensional ℂ E] [T2Space M] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
private theorem nonzeroNakanoTensor_tangent_span_ne_zero
    {x : M} {v₀ : TangentSpace 𝓘(ℝ, E) x} {m : ℕ} {u : Fin m → TangentSpace 𝓘(ℝ, E) x}
    {s : Fin m → V x} {c : Fin m → ℂ}
    (hu : ∀ j, u j = (c j).re • v₀ + (c j).im • ofComplexManifold E M x v₀)
    (hne : IsNonzeroNakanoTensor V x u s) :
    v₀ ≠ 0 ∧ ∑ j : Fin m, c j • s j ≠ 0 := by
  obtain ⟨α, hα, β, hsum⟩ := hne
  have hfac : ∑ j : Fin m, α (u j) * β (s j) = α v₀ * β (∑ j : Fin m, c j • s j) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu j, map_add, map_smul, map_smul, hα v₀, map_smul, smul_eq_mul]
    simp only [Complex.real_smul]
    calc (((c j).re : ℂ) * α v₀ + (c j).im * (Complex.I * α v₀)) * β (s j)
        = (α v₀ * (((c j).re : ℂ) + (c j).im * Complex.I)) * β (s j) := by ring
      _ = α v₀ * (c j * β (s j)) := by rw [Complex.re_add_im, mul_assoc]
  rw [hfac] at hsum
  refine ⟨fun hv0 ↦ hsum ?_, fun hs0 ↦ hsum ?_⟩
  · simp [hv0]
  · simp [hs0]

omit [FiniteDimensional ℂ E] [T2Space M] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
private theorem nonzeroNakanoTensor_fiber_span_ne_zero
    {x : M} {w₀ : V x} {m : ℕ} {u : Fin m → TangentSpace 𝓘(ℝ, E) x}
    {s : Fin m → V x} {c : Fin m → ℂ} (hs : ∀ j, s j = c j • w₀)
    (hne : IsNonzeroNakanoTensor V x u s) :
    (∑ j : Fin m, ((c j).re • u j + (c j).im • ofComplexManifold E M x (u j))) ≠ 0 ∧ w₀ ≠ 0 := by
  obtain ⟨α, hα, β, hsum⟩ := hne
  let u₀ := ∑ j : Fin m, ((c j).re • u j + (c j).im • ofComplexManifold E M x (u j))
  have hfac : ∑ j : Fin m, α (u j) * β (s j) = α u₀ * β w₀ := by
    change _ = α (∑ j : Fin m, ((c j).re • u j + (c j).im • ofComplexManifold E M x (u j))) * β w₀
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hs j, map_smul, smul_eq_mul, map_add, map_smul, map_smul, hα (u j)]
    simp only [Complex.real_smul]
    calc α (u j) * (c j * β w₀)
        = (α (u j) * (((c j).re : ℂ) + (c j).im * Complex.I)) * β w₀ := by
            rw [Complex.re_add_im, mul_assoc]
      _ = (((c j).re : ℂ) * α (u j) + (c j).im * (Complex.I * α (u j))) * β w₀ := by ring
  rw [hfac] at hsum
  refine ⟨fun hu0 ↦ hsum ?_, fun hw0 ↦ hsum ?_⟩
  · have hzero : u₀ = 0 := hu0
    rw [hzero, map_zero, zero_mul]
  · simp [hw0]

omit [T2Space M] in
private theorem exists_curve_tangent_span (hE : Module.finrank ℂ E ≤ 1)
    (x : M) {m : ℕ} (u : Fin m → TangentSpace 𝓘(ℝ, E) x) :
    ∃ (v₀ : TangentSpace 𝓘(ℝ, E) x) (c : Fin m → ℂ),
      ∀ j, u j = (c j).re • v₀ + (c j).im • ofComplexManifold E M x v₀ := by
  let τ : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  obtain ⟨e₀, he₀⟩ := finrank_le_one_iff.mp hE
  choose c hc using fun j ↦ he₀ (τ (u j))
  refine ⟨τ.symm e₀, c, fun j ↦ τ.injective ?_⟩
  rw [map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply, ← hc j]
  have hJ : τ (ofComplexManifold E M x (τ.symm e₀)) = Complex.I • e₀ :=
    ofComplexManifold_apply (E := E) (M := M) x e₀
  rw [hJ, ← algebraMap_smul ℂ (c j).re, ← algebraMap_smul ℂ (c j).im,
    Complex.coe_algebraMap, ← mul_smul, ← add_smul, Complex.re_add_im]

/-- Pointwise Griffiths semipositivity implies Nakano semipositivity when the bundle has rank
`≤ 1` (`Module.finrank ℂ F ≤ 1`). -/
theorem IsGriffithsSemipositiveAt.isNakanoSemipositiveAt_of_finrank_fiber_le_one
    (hF : Module.finrank ℂ F ≤ 1)
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {x : M} (hG : IsGriffithsSemipositiveAt h hI x) : IsNakanoSemipositiveAt h hI x := by
  intro m u s
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have : Module.Finite ℂ (V x) := Module.Finite.equiv (e.linearEquivAt ℂ x hx).symm
  have hV : Module.finrank ℂ (V x) ≤ 1 := by
    rw [(e.linearEquivAt ℂ x hx).finrank_eq]; exact hF
  obtain ⟨w₀, hw₀⟩ := finrank_le_one_iff.mp hV
  choose c hc using fun j ↦ hw₀ (s j)
  rw [nakanoQuadraticForm_eq_griffiths_of_fiber_span h hI w₀ u s c (fun j ↦ (hc j).symm)]
  exact hG _ _

/-- Global Griffiths semipositivity implies Nakano semipositivity on a holomorphic line bundle
(`Module.finrank ℂ F ≤ 1`). -/
theorem IsGriffithsSemipositive.isNakanoSemipositive_of_lineBundle
    (hF : Module.finrank ℂ F ≤ 1)
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    (hG : IsGriffithsSemipositive h hI) : IsNakanoSemipositive h hI :=
  fun x ↦ (hG x).isNakanoSemipositiveAt_of_finrank_fiber_le_one hF

/-- Pointwise Griffiths positivity implies Nakano positivity when the bundle has rank `≤ 1`. -/
theorem IsGriffithsPositiveAt.isNakanoPositiveAt_of_finrank_fiber_le_one
    (hF : Module.finrank ℂ F ≤ 1)
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {x : M} (hG : IsGriffithsPositiveAt h hI x) : IsNakanoPositiveAt h hI x := by
  intro m u s hne
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F V x
  have : Module.Finite ℂ (V x) := Module.Finite.equiv (e.linearEquivAt ℂ x hx).symm
  have hV : Module.finrank ℂ (V x) ≤ 1 := by
    rw [(e.linearEquivAt ℂ x hx).finrank_eq]; exact hF
  obtain ⟨w₀, hw₀⟩ := finrank_le_one_iff.mp hV
  choose c hc using fun j ↦ hw₀ (s j)
  have hnz := nonzeroNakanoTensor_fiber_span_ne_zero (fun j ↦ (hc j).symm) hne
  rw [nakanoQuadraticForm_eq_griffiths_of_fiber_span h hI w₀ u s c (fun j ↦ (hc j).symm)]
  exact hG _ _ hnz.1 hnz.2

/-- Global **Griffiths positivity implies Nakano positivity for holomorphic line bundles**
(`Module.finrank ℂ F ≤ 1`). -/
theorem IsGriffithsPositive.isNakanoPositive_of_lineBundle
    (hF : Module.finrank ℂ F ≤ 1)
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    (hG : IsGriffithsPositive h hI) : IsNakanoPositive h hI :=
  fun x ↦ (hG x).isNakanoPositiveAt_of_finrank_fiber_le_one hF

/-- Pointwise equivalence of Nakano and Griffiths semipositivity in rank `≤ 1`. -/
theorem isNakanoSemipositiveAt_iff_isGriffithsSemipositiveAt_of_finrank_fiber_le_one
    (hF : Module.finrank ℂ F ≤ 1)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsNakanoSemipositiveAt h hI x ↔ IsGriffithsSemipositiveAt h hI x :=
  ⟨fun hN ↦ hN.isGriffithsSemipositiveAt,
    fun hG ↦ hG.isNakanoSemipositiveAt_of_finrank_fiber_le_one hF⟩

/-- Global equivalence of Nakano and Griffiths semipositivity for holomorphic line bundles. -/
theorem isNakanoSemipositive_iff_isGriffithsSemipositive_of_lineBundle
    (hF : Module.finrank ℂ F ≤ 1)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsNakanoSemipositive h hI ↔ IsGriffithsSemipositive h hI :=
  ⟨fun hN ↦ hN.isGriffithsSemipositive,
    fun hG ↦ hG.isNakanoSemipositive_of_lineBundle hF⟩

/-- Pointwise equivalence of Nakano and Griffiths positivity in rank `≤ 1`. -/
theorem isNakanoPositiveAt_iff_isGriffithsPositiveAt_of_finrank_fiber_le_one
    (hF : Module.finrank ℂ F ≤ 1)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsNakanoPositiveAt h hI x ↔ IsGriffithsPositiveAt h hI x :=
  ⟨fun hN ↦ hN.isGriffithsPositiveAt,
    fun hG ↦ hG.isNakanoPositiveAt_of_finrank_fiber_le_one hF⟩

/-- Global equivalence of Nakano and Griffiths positivity for holomorphic line bundles. -/
theorem isNakanoPositive_iff_isGriffithsPositive_of_lineBundle
    (hF : Module.finrank ℂ F ≤ 1)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsNakanoPositive h hI ↔ IsGriffithsPositive h hI :=
  ⟨fun hN ↦ hN.isGriffithsPositive,
    fun hG ↦ hG.isNakanoPositive_of_lineBundle hF⟩

/-- Pointwise Griffiths semipositivity implies Nakano semipositivity over complex curves
(`Module.finrank ℂ E ≤ 1`). -/
theorem IsGriffithsSemipositiveAt.isNakanoSemipositiveAt_of_finrank_tangent_le_one
    (hE : Module.finrank ℂ E ≤ 1)
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {x : M} (hG : IsGriffithsSemipositiveAt h hI x) : IsNakanoSemipositiveAt h hI x := by
  intro m u s
  obtain ⟨v₀, c, hu⟩ := exists_curve_tangent_span hE x u
  rw [nakanoQuadraticForm_eq_griffiths_of_tangent_span h hI v₀ u s c hu]
  exact hG _ _

/-- Global Griffiths semipositivity implies Nakano semipositivity over a complex curve
(`Module.finrank ℂ E ≤ 1`). -/
theorem IsGriffithsSemipositive.isNakanoSemipositive_of_curve
    (hE : Module.finrank ℂ E ≤ 1)
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    (hG : IsGriffithsSemipositive h hI) : IsNakanoSemipositive h hI :=
  fun x ↦ (hG x).isNakanoSemipositiveAt_of_finrank_tangent_le_one hE

/-- Pointwise Griffiths positivity implies Nakano positivity over complex curves
(`Module.finrank ℂ E ≤ 1`). -/
theorem IsGriffithsPositiveAt.isNakanoPositiveAt_of_finrank_tangent_le_one
    (hE : Module.finrank ℂ E ≤ 1)
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    {x : M} (hG : IsGriffithsPositiveAt h hI x) : IsNakanoPositiveAt h hI x := by
  intro m u s hne
  obtain ⟨v₀, c, hu⟩ := exists_curve_tangent_span hE x u
  have hnz := nonzeroNakanoTensor_tangent_span_ne_zero hu hne
  rw [nakanoQuadraticForm_eq_griffiths_of_tangent_span h hI v₀ u s c hu]
  exact hG _ _ hnz.1 hnz.2

/-- Global **Griffiths positivity implies Nakano positivity over complex curves**
(`Module.finrank ℂ E ≤ 1`). -/
theorem IsGriffithsPositive.isNakanoPositive_of_curve
    (hE : Module.finrank ℂ E ≤ 1)
    {h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V}
    {hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w}
    (hG : IsGriffithsPositive h hI) : IsNakanoPositive h hI :=
  fun x ↦ (hG x).isNakanoPositiveAt_of_finrank_tangent_le_one hE

/-- Pointwise equivalence of Nakano and Griffiths semipositivity over complex curves. -/
theorem isNakanoSemipositiveAt_iff_isGriffithsSemipositiveAt_of_finrank_tangent_le_one
    (hE : Module.finrank ℂ E ≤ 1)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsNakanoSemipositiveAt h hI x ↔ IsGriffithsSemipositiveAt h hI x :=
  ⟨fun hN ↦ hN.isGriffithsSemipositiveAt,
    fun hG ↦ hG.isNakanoSemipositiveAt_of_finrank_tangent_le_one hE⟩

/-- Global equivalence of Nakano and Griffiths semipositivity over complex curves. -/
theorem isNakanoSemipositive_iff_isGriffithsSemipositive_of_curve
    (hE : Module.finrank ℂ E ≤ 1)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsNakanoSemipositive h hI ↔ IsGriffithsSemipositive h hI :=
  ⟨fun hN ↦ hN.isGriffithsSemipositive,
    fun hG ↦ hG.isNakanoSemipositive_of_curve hE⟩

/-- Pointwise equivalence of Nakano and Griffiths positivity over complex curves. -/
theorem isNakanoPositiveAt_iff_isGriffithsPositiveAt_of_finrank_tangent_le_one
    (hE : Module.finrank ℂ E ≤ 1)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) :
    IsNakanoPositiveAt h hI x ↔ IsGriffithsPositiveAt h hI x :=
  ⟨fun hN ↦ hN.isGriffithsPositiveAt,
    fun hG ↦ hG.isNakanoPositiveAt_of_finrank_tangent_le_one hE⟩

/-- Global equivalence of Nakano and Griffiths positivity over complex curves. -/
theorem isNakanoPositive_iff_isGriffithsPositive_of_curve
    (hE : Module.finrank ℂ E ≤ 1)
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w) :
    IsNakanoPositive h hI ↔ IsGriffithsPositive h hI :=
  ⟨fun hN ↦ hN.isGriffithsPositive,
    fun hG ↦ hG.isNakanoPositive_of_curve hE⟩

end Positivity

/-! ### 2. Positivity and Flatness Witnesses on `Bundle.Trivial ℂ ℂ` over `ℂ` -/

section Witnesses

/-- Closed-form Griffiths quadratic form of the Gaussian Hermitian line bundle metric
`gaussianTrivialLineBundleMetric` (`e^{-|z|²}`) on `Bundle.Trivial ℂ ℂ` over `ℂ`:
`(i Θ_z)(u ⊗ w, u ⊗ w) = 2 e^{-|z|²} |u|² |w|²`. -/
theorem griffithsQuadraticForm_gaussianTrivialLineBundleMetric
    (z : ℂ) (u : TangentSpace 𝓘(ℝ, ℂ) z) (w : ℂ) :
    griffithsQuadraticForm gaussianTrivialLineBundleMetric
        gaussianTrivialLineBundleMetric_I_invariant z u w =
      2 * gaussianWeight z *
        Complex.normSq (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u) * Complex.normSq w := by
  have hJ : NormedSpace.fromTangentSpace (𝕜 := ℝ) z (ofComplexManifold ℂ ℂ z u) =
      Complex.I * NormedSpace.fromTangentSpace (𝕜 := ℝ) z u :=
    (NormedSpace.fromTangentSpace_apply z _).trans
      ((ofComplexManifold_apply (E := ℂ) (M := ℂ) z u).trans
        (congrArg (Complex.I * ·) (NormedSpace.fromTangentSpace_apply z u).symm))
  have hω : complexPlaneKahlerForm.eval₂ z u (ofComplexManifold ℂ ℂ z u) =
      Complex.normSq (NormedSpace.fromTangentSpace (𝕜 := ℝ) z u) := by
    rw [complexPlaneKahlerForm_eval₂, hJ]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.normSq_apply]
    ring
  rw [griffithsQuadraticForm_def, chernCurvatureOp_gaussianTrivialLineBundleMetric, hω,
    smul_eq_mul, hermitianInner_gaussianTrivialLineBundleMetric]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- Unit evaluation of `griffithsQuadraticForm` on `gaussianTrivialLineBundleMetric` at `z = 0`. -/
theorem griffithsQuadraticForm_gaussianTrivialLineBundleMetric_unit :
    griffithsQuadraticForm gaussianTrivialLineBundleMetric
        gaussianTrivialLineBundleMetric_I_invariant (0 : ℂ)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm (1 : ℂ)) (1 : ℂ) = 2 := by
  rw [griffithsQuadraticForm_gaussianTrivialLineBundleMetric]
  simp [gaussianWeight_apply]

/-- **Strict Griffiths positivity witness**: the Gaussian Hermitian line bundle
`(Bundle.Trivial ℂ ℂ, e^{-|z|²})` over `ℂ` is globally Griffiths positive. -/
theorem isGriffithsPositive_gaussianTrivialLineBundleMetric :
    IsGriffithsPositive gaussianTrivialLineBundleMetric
      gaussianTrivialLineBundleMetric_I_invariant := by
  intro z u w hu hw
  rw [griffithsQuadraticForm_gaussianTrivialLineBundleMetric]
  have hu0 : NormedSpace.fromTangentSpace (𝕜 := ℝ) z u ≠ 0 := fun h0 ↦
    hu ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective (by simpa using h0))
  exact mul_pos
    (mul_pos (mul_pos two_pos (gaussianWeight_pos z)) (Complex.normSq_pos.mpr hu0))
    (Complex.normSq_pos.mpr hw)

/-- **Griffiths semipositivity witness**: the Gaussian Hermitian line bundle over `ℂ` is globally
Griffiths semipositive. -/
theorem isGriffithsSemipositive_gaussianTrivialLineBundleMetric :
    IsGriffithsSemipositive gaussianTrivialLineBundleMetric
      gaussianTrivialLineBundleMetric_I_invariant :=
  fun z u w ↦ (griffithsQuadraticForm_gaussianTrivialLineBundleMetric z u w).symm ▸
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (gaussianWeight_pos z).le)
      (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)

/-- **Strict Nakano positivity witness**: the Gaussian Hermitian line bundle
`(Bundle.Trivial ℂ ℂ, e^{-|z|²})` over `ℂ` is globally Nakano positive. -/
theorem isNakanoPositive_gaussianTrivialLineBundleMetric :
    IsNakanoPositive gaussianTrivialLineBundleMetric
      gaussianTrivialLineBundleMetric_I_invariant :=
  isGriffithsPositive_gaussianTrivialLineBundleMetric.isNakanoPositive_of_lineBundle
    (Module.finrank_self ℂ).le

/-- **Nakano semipositivity witness**: the Gaussian Hermitian line bundle over `ℂ` is globally
Nakano semipositive. -/
theorem isNakanoSemipositive_gaussianTrivialLineBundleMetric :
    IsNakanoSemipositive gaussianTrivialLineBundleMetric
      gaussianTrivialLineBundleMetric_I_invariant :=
  isGriffithsSemipositive_gaussianTrivialLineBundleMetric.isNakanoSemipositive_of_lineBundle
    (Module.finrank_self ℂ).le

/-- Non-vacuity witness for `IsNonzeroNakanoTensor` on the trivial line bundle over `ℂ`. -/
theorem isNonzeroNakanoTensor_trivialLine_one :
    IsNonzeroNakanoTensor (Bundle.Trivial ℂ ℂ) (0 : ℂ)
      (fun _ : Fin 1 ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm (1 : ℂ))
      (fun _ : Fin 1 ↦ (1 : ℂ)) := by
  refine ⟨(NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).toLinearMap, fun v ↦ ?_,
    LinearMap.id, ?_⟩
  · exact (NormedSpace.fromTangentSpace_apply (0 : ℂ) _).trans
      ((ofComplexManifold_apply (E := ℂ) (M := ℂ) (0 : ℂ) v).trans
        (congrArg (Complex.I * ·)
          (NormedSpace.fromTangentSpace_apply (0 : ℂ) v).symm))
  · simp

/-- The constant **flat Hermitian metric** `h_z(u, w) = Re(ū w)` on the trivial holomorphic line
bundle `Bundle.Trivial ℂ ℂ` over `ℂ`. -/
def flatTrivialLineBundleMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (Bundle.Trivial ℂ ℂ) where
  inner _ := innerSL ℝ
  symm _ u v := by rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  pos _ _ hv := by rw [innerSL_apply_apply]; exact real_inner_self_pos.mpr hv
  isVonNBounded _ := by
    have hset : {v : ℂ | ((innerSL ℝ) v) v < 1} = Metric.ball 0 1 := by
      ext v
      simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_lt_one_iff_abs_lt_one, abs_norm]
    rw [hset]
    exact NormedSpace.isVonNBounded_ball ℝ ℂ 1
  contMDiff x := by
    rw [contMDiffAt_section_iff]
    convert! contMDiffAt_const (c := innerSL (𝕜 := ℝ) (E := ℂ))
    ext v w
    simp [hom_trivializationAt_apply, inCoordinates]

/-- Pointwise evaluation of `flatTrivialLineBundleMetric`. -/
@[simp, grind =]
theorem flatTrivialLineBundleMetric_inner (z u w : ℂ) :
    flatTrivialLineBundleMetric.inner z u w = inner ℝ u w := by
  dsimp only [flatTrivialLineBundleMetric]
  rw [innerSL_apply_apply]

/-- `i`-invariance of `flatTrivialLineBundleMetric`. -/
theorem flatTrivialLineBundleMetric_I_invariant (z u w : ℂ) :
    flatTrivialLineBundleMetric.inner z (Complex.I • u) (Complex.I • w) =
      flatTrivialLineBundleMetric.inner z u w := by
  simp only [flatTrivialLineBundleMetric_inner, Complex.inner, smul_eq_mul, map_mul,
    Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Sesquilinear Hermitian inner product of `flatTrivialLineBundleMetric`: `⟨u, w⟩_h = ū w`. -/
@[simp]
theorem hermitianInner_flatTrivialLineBundleMetric (z u w : ℂ) :
    hermitianInner flatTrivialLineBundleMetric flatTrivialLineBundleMetric_I_invariant z u w =
      conj u * w := by
  rw [hermitianInner_apply, flatTrivialLineBundleMetric_inner, flatTrivialLineBundleMetric_inner]
  apply Complex.ext
  · simp [Complex.inner, smul_eq_mul, Complex.mul_re, Complex.mul_im]; ring
  · simp [Complex.inner, smul_eq_mul, Complex.mul_re, Complex.mul_im]; ring

private theorem chernConnection_flatTrivialLineBundleMetric_const
    (a : ℂ) (y : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) y) :
    chernConnection ℂ ℂ (Bundle.Trivial ℂ ℂ) flatTrivialLineBundleMetric
      flatTrivialLineBundleMetric_I_invariant (fun _ : ℂ ↦ a) y v = 0 := by
  let h := flatTrivialLineBundleMetric
  let hI := flatTrivialLineBundleMetric_I_invariant
  let cov := chernConnection ℂ ℂ (Bundle.Trivial ℂ ℂ) h hI
  have hs_holo : ∀ c : ℂ, ∀ z : ℂ,
      MDifferentiableAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ))
        (T% (fun _ : ℂ ↦ c)) z := fun c z ↦
    ((contMDiffAt_section_iff (IB := 𝓘(ℂ, ℂ)) z).2
      (contMDiffAt_const (n := ∞) (c := c))).mdifferentiableAt (by simp)
  have hs_real : ∀ c : ℂ, ∀ z : ℂ,
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (T% (fun _ : ℂ ↦ c)) z := fun c z ↦
    ((contMDiffAt_section_iff (IB := 𝓘(ℝ, ℂ)) z).2
      (contMDiffAt_const (n := ∞) (c := c))).mdifferentiableAt (by simp)
  have h01 : (ofComplexManifold ℂ ℂ).zeroOnePart (cov (fun _ : ℂ ↦ a) y) v = 0 := by
    rw [zeroOnePart_chernConnection,
      holomorphicDbar_eq_zero_of_mdifferentiableAt ℂ ℂ (Bundle.Trivial ℂ ℂ) (hs_holo a y),
      zero_apply]
  have hsplit : cov (fun _ : ℂ ↦ a) y v =
      (ofComplexManifold ℂ ℂ).oneZeroPart (cov (fun _ : ℂ ↦ a) y) v := by
    have hsum := congrArg (fun L ↦ L v)
      ((ofComplexManifold ℂ ℂ).oneZeroPart_add_zeroOnePart (cov (fun _ : ℂ ↦ a) y))
    rw [add_apply, h01, add_zero] at hsum
    exact hsum.symm
  let c₀ : ℂ := cov (fun _ : ℂ ↦ a) y v
  have hwir := wirtinger_oneZeroPart_chernConnection ℂ ℂ (Bundle.Trivial ℂ ℂ) h hI
    (x := y) (s := fun _ : ℂ ↦ c₀) (t := fun _ : ℂ ↦ a) (hs_real c₀ y) (hs_real a y) v
  have hconst_fn : (fun z : ℂ ↦ hermitianInner h hI z c₀ a) = fun _ : ℂ ↦ conj c₀ * a :=
    funext fun z ↦ hermitianInner_flatTrivialLineBundleMetric z c₀ a
  rw [hconst_fn, mvfderiv_const,
    holomorphicDbar_eq_zero_of_mdifferentiableAt ℂ ℂ (Bundle.Trivial ℂ ℂ) (hs_holo c₀ y),
    zero_apply, zero_apply] at hwir
  simp only [hermitianInner_zero_left, sub_zero, mul_zero] at hwir
  rw [← hsplit] at hwir
  exact (hermitianInner_self_eq_zero h hI y c₀).mp hwir

/-- Vanishing Chern curvature of `flatTrivialLineBundleMetric` on `Bundle.Trivial ℂ ℂ`. -/
@[simp]
theorem chernCurvatureOp_flatTrivialLineBundleMetric
    (z : ℂ) (u v : TangentSpace 𝓘(ℝ, ℂ) z) (w : ℂ) :
    chernCurvatureOp ℂ ℂ (Bundle.Trivial ℂ ℂ) flatTrivialLineBundleMetric
      flatTrivialLineBundleMetric_I_invariant z u v w = 0 := by
  let h := flatTrivialLineBundleMetric
  let hI := flatTrivialLineBundleMetric_I_invariant
  let cov := chernConnection ℂ ℂ (Bundle.Trivial ℂ ℂ) h hI
  let u₀ : ℂ := NormedSpace.fromTangentSpace z u
  let v₀ : ℂ := NormedSpace.fromTangentSpace z v
  let X : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y := fun _ ↦ u₀
  let Y : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y := fun _ ↦ v₀
  let σ : Π y : ℂ, Bundle.Trivial ℂ ℂ y := fun _ ↦ w
  have hX : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% X) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hY : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% Y) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hσ : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (T% σ) := fun y ↦
    (contMDiffAt_section_iff (IB := 𝓘(ℝ, ℂ)) y).2 (contMDiffAt_const (n := ∞) (c := w))
  have hXz : X z = u := (NormedSpace.fromTangentSpace_apply z u).symm
  have hYz : Y z = v := (NormedSpace.fromTangentSpace_apply z v).symm
  rw [← hXz, ← hYz]
  change chernCurvatureOp ℂ ℂ (Bundle.Trivial ℂ ℂ) h hI z (X z) (Y z) (σ z) = 0
  rw [chernCurvatureOp_curvatureOperator ℂ ℂ (Bundle.Trivial ℂ ℂ) h hI hX hY hσ z,
    curvatureOperator_apply, VectorField.mlieBracket_const_model_space u₀ v₀ z, map_zero, sub_zero]
  have hX0 : (fun y : ℂ ↦ cov σ y (X y)) = fun _ : ℂ ↦ (0 : ℂ) :=
    funext fun y ↦ chernConnection_flatTrivialLineBundleMetric_const w y (X y)
  have hY0 : (fun y : ℂ ↦ cov σ y (Y y)) = fun _ : ℂ ↦ (0 : ℂ) :=
    funext fun y ↦ chernConnection_flatTrivialLineBundleMetric_const w y (Y y)
  rw [hY0, hX0, chernConnection_flatTrivialLineBundleMetric_const 0 z (X z),
    chernConnection_flatTrivialLineBundleMetric_const 0 z (Y z), sub_self]

/-- The Griffiths quadratic form of `flatTrivialLineBundleMetric` vanishes identically. -/
theorem griffithsQuadraticForm_flatTrivialLineBundleMetric
    (z : ℂ) (u : TangentSpace 𝓘(ℝ, ℂ) z) (w : ℂ) :
    griffithsQuadraticForm flatTrivialLineBundleMetric
        flatTrivialLineBundleMetric_I_invariant z u w = 0 := by
  simp [hermitianInner_zero_right]

/-- The Nakano quadratic form of `flatTrivialLineBundleMetric` vanishes identically. -/
theorem nakanoQuadraticForm_flatTrivialLineBundleMetric
    (z : ℂ) {m : ℕ} (u : Fin m → TangentSpace 𝓘(ℝ, ℂ) z) (s : Fin m → ℂ) :
    nakanoQuadraticForm flatTrivialLineBundleMetric
        flatTrivialLineBundleMetric_I_invariant z u s = 0 := by
  simp [nakanoQuadraticForm_def, nakanoSesquilinearForm_apply, hermitianInner_zero_right]

/-- **Semipositive boundary witness**: `flatTrivialLineBundleMetric` is globally Griffiths
semipositive. -/
theorem isGriffithsSemipositive_flatTrivialLineBundleMetric :
    IsGriffithsSemipositive flatTrivialLineBundleMetric
      flatTrivialLineBundleMetric_I_invariant := fun z u w ↦ by
  rw [griffithsQuadraticForm_flatTrivialLineBundleMetric]

/-- **Semipositive boundary witness**: `flatTrivialLineBundleMetric` is globally Nakano
semipositive. -/
theorem isNakanoSemipositive_flatTrivialLineBundleMetric :
    IsNakanoSemipositive flatTrivialLineBundleMetric
      flatTrivialLineBundleMetric_I_invariant := fun z _ u s ↦ by
  rw [nakanoQuadraticForm_flatTrivialLineBundleMetric]

/-- `flatTrivialLineBundleMetric` fails strict Griffiths positivity at `0`. -/
theorem not_isGriffithsPositiveAt_flatTrivialLineBundleMetric :
    ¬ IsGriffithsPositiveAt flatTrivialLineBundleMetric
        flatTrivialLineBundleMetric_I_invariant (0 : ℂ) := by
  intro hpos
  let u₁ : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm (1 : ℂ)
  have hu₁ : u₁ ≠ 0 := by
    intro h0
    have h1 : (1 : ℂ) = 0 := by
      simpa [u₁] using congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)) h0
    exact one_ne_zero h1
  have h := hpos u₁ (1 : ℂ) hu₁ one_ne_zero
  rw [griffithsQuadraticForm_flatTrivialLineBundleMetric] at h
  exact lt_irrefl 0 h

/-- `flatTrivialLineBundleMetric` is not globally Griffiths positive. -/
theorem not_isGriffithsPositive_flatTrivialLineBundleMetric :
    ¬ IsGriffithsPositive flatTrivialLineBundleMetric
        flatTrivialLineBundleMetric_I_invariant :=
  fun hpos ↦ not_isGriffithsPositiveAt_flatTrivialLineBundleMetric (hpos 0)

/-- `flatTrivialLineBundleMetric` fails strict Nakano positivity at `0`. -/
theorem not_isNakanoPositiveAt_flatTrivialLineBundleMetric :
    ¬ IsNakanoPositiveAt flatTrivialLineBundleMetric
        flatTrivialLineBundleMetric_I_invariant (0 : ℂ) := by
  intro hpos
  have h := hpos 1
    (fun _ ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℂ)).symm (1 : ℂ))
    (fun _ ↦ (1 : ℂ)) isNonzeroNakanoTensor_trivialLine_one
  rw [nakanoQuadraticForm_flatTrivialLineBundleMetric] at h
  exact lt_irrefl 0 h

/-- `flatTrivialLineBundleMetric` is not globally Nakano positive. -/
theorem not_isNakanoPositive_flatTrivialLineBundleMetric :
    ¬ IsNakanoPositive flatTrivialLineBundleMetric
        flatTrivialLineBundleMetric_I_invariant :=
  fun hpos ↦ not_isNakanoPositiveAt_flatTrivialLineBundleMetric (hpos 0)

end Witnesses

end HermitianManifold
