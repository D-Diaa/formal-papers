module

public import PaperLib.RepresentationTheory.Continuous.CompactLieTrace
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.RepresentationTheory.Compact.PeterWeyl

import PaperLib.Geometry.Riemannian.IsometryLaplacian
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Bi-Invariant Laplace–Beltrami Operator and Schur Eigenvalues on Compact Lie Groups

This module develops bi-invariant Riemannian geometry and Laplace–Beltrami spectral theory on
irreducible matrix coefficients of compact Hausdorff smooth Lie groups $K$:

1. **Bi-invariant Riemannian metrics (`LieGroup.IsBiInvariantRiemannian`)**:
   Left translations, right translations, and group inversion are smooth Riemannian isometries, so
   the Laplace–Beltrami operator `TauCeti.Manifold.laplaceBeltrami` commutes with left translation,
   right translation, and inversion on $C^2$ functions.
2. **Global smoothness of irreducible matrix coefficients and Schur Laplace eigenvalues**:
   Every irreducible continuous unitary model `M : TauCeti.IrrepModel ℂ K` is globally $C^\infty$,
   and the complexified positive Laplace–Beltrami operator `LieGroup.posLaplaceBeltramiC` acts on
   the matrix coefficients of each unitary equivalence class `i : TauCeti.IrrepClass ℂ K` by a
   unique nonnegative real scalar `LieGroup.laplaceEigenvalue E i`, which vanishes on the trivial
   class and is invariant under complex conjugation of representations.

## Main declarations

* `LieGroup.IsBiInvariantRiemannian`: bi-invariant Riemannian metric predicate on a Lie group.
* `LieGroup.IsBiInvariantRiemannian.mulLeftIsometry`,
  `LieGroup.IsBiInvariantRiemannian.mulRightIsometry`,
  `LieGroup.IsBiInvariantRiemannian.invIsometry`: smooth Riemannian isometries for translations and
  inversion.
* `LieGroup.IsBiInvariantRiemannian.laplaceBeltrami_comp_mul_left`,
  `LieGroup.IsBiInvariantRiemannian.laplaceBeltrami_comp_mul_right`,
  `LieGroup.IsBiInvariantRiemannian.laplaceBeltrami_comp_inv`: commutation of the
  Laplace–Beltrami operator with translations and inversion.
* `LieGroup.contMDiff_contRepresentation`, `LieGroup.contMDiff_irrepModel_rep`,
  `LieGroup.contMDiff_irrepModel_matrixCoeff`: global $C^\infty$ smoothness of continuous
  unitary representations and their matrix coefficients.
* `LieGroup.posLaplaceBeltramiC`: complexified positive Laplace–Beltrami operator.
* `LieGroup.laplaceEigenvalue`: nonnegative real Laplace–Beltrami eigenvalue of an irreducible
  unitary class.
* `LieGroup.posLaplaceBeltramiC_matrixCoeff`,
  `LieGroup.eq_laplaceEigenvalue_of_posLaplaceBeltramiC_eq`, `LieGroup.laplaceEigenvalue_nonneg`,
  `LieGroup.laplaceEigenvalue_eq_zero_of_rep_eq_one`, `LieGroup.laplaceBeltrami_re_matrixCoeff`,
  `LieGroup.laplaceEigenvalue_eq_of_star_matrixCoeff_eq`: Schur eigenvalue identity, nonnegativity,
  trivial-class vanishing, and conjugation invariance.

## References

* D. Bump, *Lie Groups*, 2nd ed., Springer GTM 225, 2013, Ch. 2.
* M. E. Taylor, *Partial Differential Equations II*, 2nd ed., Springer, 2011, Ch. 8.
-/

public section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace LieGroup

/-! ### 1. Bi-invariant Riemannian metrics and Laplace–Beltrami commutation -/

section BiInvariantDef

variable (E K : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group K] [TopologicalSpace K] [ChartedSpace E K]
  [RiemannianBundle (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- A Riemannian metric on a smooth Lie group `K` modeled on `E` is *bi-invariant* if both left
translations `(g * ·)` and right translations `(· * g)` preserve the tangent inner product at
every point. -/
def IsBiInvariantRiemannian : Prop :=
  (∀ (g x : K) (v w : TangentSpace 𝓘(ℝ, E) x),
    inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x w) =
      inner ℝ v w) ∧
  (∀ (g x : K) (v w : TangentSpace 𝓘(ℝ, E) x),
    inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) x w) =
      inner ℝ v w)

/-- Definitional unfolding of `LieGroup.IsBiInvariantRiemannian`. -/
theorem isBiInvariantRiemannian_def :
    IsBiInvariantRiemannian E K =
      ((∀ (g x : K) (v w : TangentSpace 𝓘(ℝ, E) x),
        inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x w) =
          inner ℝ v w) ∧
      (∀ (g x : K) (v w : TangentSpace 𝓘(ℝ, E) x),
        inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) x w) =
          inner ℝ v w)) := by
  rw [IsBiInvariantRiemannian]

/-- Equivalence characterization of `LieGroup.IsBiInvariantRiemannian`. -/
@[simp]
theorem isBiInvariantRiemannian_iff :
    IsBiInvariantRiemannian E K ↔
      (∀ (g x : K) (v w : TangentSpace 𝓘(ℝ, E) x),
        inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x w) =
          inner ℝ v w) ∧
      (∀ (g x : K) (v w : TangentSpace 𝓘(ℝ, E) x),
        inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) x w) =
          inner ℝ v w) :=
  Iff.rfl

variable {E K}

/-- Left translations preserve inner products for a bi-invariant Riemannian metric. -/
theorem IsBiInvariantRiemannian.inner_mfderiv_mul_left (h : IsBiInvariantRiemannian E K)
    (g x : K) (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) x w) =
      inner ℝ v w :=
  h.1 g x v w

/-- Right translations preserve inner products for a bi-invariant Riemannian metric. -/
theorem IsBiInvariantRiemannian.inner_mfderiv_mul_right (h : IsBiInvariantRiemannian E K)
    (g x : K) (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * g) x w) =
      inner ℝ v w :=
  h.2 g x v w

end BiInvariantDef

section BiInvariantIsometries

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group K] [TopologicalSpace K] [ChartedSpace E K] [LieGroup 𝓘(ℝ, E) ∞ K]
  [RiemannianBundle (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Left translation `(g * ·)` as a smooth Riemannian isometry for a bi-invariant metric. -/
def IsBiInvariantRiemannian.mulLeftIsometry (h : IsBiInvariantRiemannian E K) (g : K) :
    TauCeti.RiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E) K K where
  toFun := (g * ·)
  invFun := (g⁻¹ * ·)
  left_inv := inv_mul_cancel_left g
  right_inv := mul_inv_cancel_left g
  contMDiff_toFun := contMDiff_mul_left
  contMDiff_invFun := contMDiff_mul_left
  inner_mfderiv' := h.inner_mfderiv_mul_left g

@[simp]
theorem IsBiInvariantRiemannian.mulLeftIsometry_apply (h : IsBiInvariantRiemannian E K)
    (g x : K) :
    h.mulLeftIsometry g x = g * x := by
  rw [mulLeftIsometry]
  rfl

/-- Right translation `(· * g)` as a smooth Riemannian isometry for a bi-invariant metric. -/
def IsBiInvariantRiemannian.mulRightIsometry (h : IsBiInvariantRiemannian E K) (g : K) :
    TauCeti.RiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E) K K where
  toFun := (· * g)
  invFun := (· * g⁻¹)
  left_inv := fun x ↦ mul_inv_cancel_right x g
  right_inv := fun x ↦ inv_mul_cancel_right x g
  contMDiff_toFun := contMDiff_mul_right
  contMDiff_invFun := contMDiff_mul_right
  inner_mfderiv' := h.inner_mfderiv_mul_right g

@[simp]
theorem IsBiInvariantRiemannian.mulRightIsometry_apply (h : IsBiInvariantRiemannian E K)
    (g x : K) :
    h.mulRightIsometry g x = x * g := by
  rw [mulRightIsometry]
  rfl

/-- Group inversion `(·⁻¹)` preserves tangent inner products for a bi-invariant Riemannian
metric. -/
theorem IsBiInvariantRiemannian.inner_mfderiv_inv (h : IsBiInvariantRiemannian E K)
    (x : K) (v w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : K ↦ y⁻¹) x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun y : K ↦ y⁻¹) x w) = inner ℝ v w := by
  let invK : K → K := fun y ↦ y⁻¹
  have hmd_L : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) (1 : K) := mdifferentiableAt_mul_left
  have hmd_inv : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) invK (1 : K) :=
    ((LieGroup.contMDiff_inv (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiable (by simp)) 1
  have hmd_R : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x⁻¹) x := mdifferentiableAt_mul_right
  have hmd_invR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (invK ∘ (· * x⁻¹)) x :=
    MDifferentiableAt.comp_of_eq x hmd_inv hmd_R (mul_inv_cancel x)
  have hcomp_eq : invK = (x⁻¹ * ·) ∘ (invK ∘ (· * x⁻¹)) := by
    funext y
    simp [invK]
  let tCast (z : K) : TangentSpace 𝓘(ℝ, E) z ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hinner_cast : ∀ {a b : K} (_ : a = b) (p q : E),
      inner ℝ ((tCast a).symm p) ((tCast a).symm q) =
        inner ℝ ((tCast b).symm p) ((tCast b).symm q) := by
    rintro a _ rfl p q
    rfl
  let w_v : TangentSpace 𝓘(ℝ, E) (1 : K) :=
    (tCast 1).symm (tCast (x * x⁻¹) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x⁻¹) x v))
  let w_w : TangentSpace 𝓘(ℝ, E) (1 : K) :=
    (tCast 1).symm (tCast (x * x⁻¹) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x⁻¹) x w))
  have hderiv : ∀ u : TangentSpace 𝓘(ℝ, E) x,
      tCast x⁻¹ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) invK x u) =
        tCast (x⁻¹ * 1) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) 1
          (-((tCast 1).symm (tCast (x * x⁻¹) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x⁻¹) x u))))) := by
    intro u
    have hc : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) invK x u : E) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((x⁻¹ * ·) ∘ (invK ∘ (· * x⁻¹))) x u : E) := by
      rw [← hcomp_eq]
    have h1 := mfderiv_comp_apply_of_eq x hmd_L hmd_invR (by simp [invK]) u
    have h2 := mfderiv_comp_apply_of_eq x hmd_inv hmd_R (mul_inv_cancel x) u
    have h3 := GroupLieAlgebra.mfderiv_inv_one_apply (I := 𝓘(ℝ, E)) (G := K)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x⁻¹) x u : GroupLieAlgebra 𝓘(ℝ, E) K)
    exact hc.trans (h1.trans (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) 1) (h2.trans h3)))
  calc inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) invK x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) invK x w)
      = inner ℝ ((tCast x⁻¹).symm (tCast x⁻¹ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) invK x v)))
          ((tCast x⁻¹).symm (tCast x⁻¹ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) invK x w))) := rfl
    _ = inner ℝ ((tCast x⁻¹).symm (tCast (x⁻¹ * 1) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) 1 (-w_v))))
          ((tCast x⁻¹).symm (tCast (x⁻¹ * 1) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) 1 (-w_w)))) := by
        rw [hderiv v, hderiv w]
    _ = inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) 1 (-w_v))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) 1 (-w_w)) :=
        hinner_cast (mul_one x⁻¹).symm _ _
    _ = inner ℝ (-w_v) (-w_w) := h.inner_mfderiv_mul_left x⁻¹ 1 (-w_v) (-w_w)
    _ = inner ℝ w_v w_w := by rw [inner_neg_left, inner_neg_right, neg_neg]
    _ = inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x⁻¹) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (· * x⁻¹) x w) :=
        hinner_cast (mul_inv_cancel x).symm _ _
    _ = inner ℝ v w := h.inner_mfderiv_mul_right x⁻¹ x v w

/-- Group inversion `(·⁻¹)` as a smooth Riemannian isometry for a bi-invariant metric. -/
def IsBiInvariantRiemannian.invIsometry (h : IsBiInvariantRiemannian E K) :
    TauCeti.RiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E) K K where
  toFun := fun y ↦ y⁻¹
  invFun := fun y ↦ y⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  contMDiff_toFun := LieGroup.contMDiff_inv (I := 𝓘(ℝ, E)) (n := ∞)
  contMDiff_invFun := LieGroup.contMDiff_inv (I := 𝓘(ℝ, E)) (n := ∞)
  inner_mfderiv' := h.inner_mfderiv_inv

@[simp]
theorem IsBiInvariantRiemannian.invIsometry_apply (h : IsBiInvariantRiemannian E K) (x : K) :
    h.invIsometry x = x⁻¹ := by
  rw [invIsometry]
  rfl

section LaplacianCommutation

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The Laplace–Beltrami operator of a bi-invariant metric commutes with left translation on `C²`
functions. -/
theorem IsBiInvariantRiemannian.laplaceBeltrami_comp_mul_left (h : IsBiInvariantRiemannian E K)
    (g : K) {φ : K → ℝ} {x : K} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ (g * x)) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ φ (g * y)) x =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ (g * x) :=
  (h.mulLeftIsometry g).laplaceBeltrami_comp hφ

/-- The Laplace–Beltrami operator of a bi-invariant metric commutes with right translation on `C²`
functions. -/
theorem IsBiInvariantRiemannian.laplaceBeltrami_comp_mul_right (h : IsBiInvariantRiemannian E K)
    (g : K) {φ : K → ℝ} {x : K} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ (x * g)) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ φ (y * g)) x =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ (x * g) :=
  (h.mulRightIsometry g).laplaceBeltrami_comp hφ

/-- The Laplace–Beltrami operator of a bi-invariant metric commutes with group inversion on `C²`
functions. -/
theorem IsBiInvariantRiemannian.laplaceBeltrami_comp_inv (h : IsBiInvariantRiemannian E K)
    {φ : K → ℝ} {x : K} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x⁻¹) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ φ y⁻¹) x =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x⁻¹ :=
  h.invIsometry.laplaceBeltrami_comp hφ

end LaplacianCommutation

end BiInvariantIsometries

/-! ### 2. Global smoothness of matrix coefficients and Schur Laplace–Beltrami eigenvalues -/

section IrrepSmoothness

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [CompactSpace K] [T2Space K] [ChartedSpace E K]
  [LieGroup 𝓘(ℝ, E) ∞ K]

private lemma contMDiffAt_rep_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (repn : ContRepresentation ℂ K V) (hrepn : Continuous repn) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) ∞ repn 1 := by
  rw [contMDiffAt_iff]
  refine ⟨hrepn.continuousAt, ?_⟩
  have hsub : ContDiffAt ℝ ∞ (fun u : E ↦ u - chartAt E (1 : K) 1)
      ((extChartAt 𝓘(ℝ, E) (1 : K)) 1) :=
    contDiffAt_id.sub contDiffAt_const
  have h0 : (extChartAt 𝓘(ℝ, E) (1 : K)) 1 - chartAt E (1 : K) 1 = 0 := by simp
  have hcomp : ContDiffAt ℝ ∞
      ((fun v : E ↦ repn (localChartInv K E v)) ∘ fun u : E ↦ u - chartAt E (1 : K) 1)
      ((extChartAt 𝓘(ℝ, E) (1 : K)) 1) :=
    ContDiffAt.comp ((extChartAt 𝓘(ℝ, E) (1 : K)) 1)
      (h0.symm ▸ ContRepresentation.contDiffAt_comp_localChartInv E repn hrepn) hsub
  have heq : (extChartAt 𝓘(ℝ, V →L[ℂ] V) (repn 1)) ∘ repn ∘ (extChartAt 𝓘(ℝ, E) (1 : K)).symm =
      (fun v : E ↦ repn (localChartInv K E v)) ∘ fun u ↦ u - chartAt E (1 : K) 1 := by
    ext u w
    simp [localChartInv_apply, add_sub_cancel]
  rw [heq]
  exact hcomp.contDiffWithinAt

include E in
variable (E) in
/-- Every norm-continuous finite-dimensional complex representation `repn` of a compact Hausdorff
smooth Lie group `K` is globally smooth. -/
theorem contMDiff_contRepresentation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (repn : ContRepresentation ℂ K V) (hrepn : Continuous repn) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) ∞ repn := by
  intro x
  let Lx : (V →L[ℂ] V) →L[ℝ] (V →L[ℂ] V) := ContinuousLinearMap.mul ℝ (V →L[ℂ] V) (repn x)
  have hshift : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y : K ↦ x⁻¹ * y) x :=
    contMDiff_mul_left.contMDiffAt
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) ∞ repn (x⁻¹ * x) := by
    rw [inv_mul_cancel]
    exact contMDiffAt_rep_one repn hrepn
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℂ] V) ∞ (fun y : K ↦ Lx (repn (x⁻¹ * y))) x :=
    Lx.contDiff.contMDiff.contMDiffAt.comp x (h1.comp x hshift)
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  change repn y = repn x * repn (x⁻¹ * y)
  rw [← map_mul, mul_inv_cancel_left]

include E in
variable (E) in
/-- For every `M : TauCeti.IrrepModel ℂ K` on a compact Hausdorff smooth Lie group `K`, the
operator-valued map `M.rep` is globally smooth. -/
theorem contMDiff_irrepModel_rep (M : TauCeti.IrrepModel ℂ K) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ (Fin M.dim) →L[ℂ] EuclideanSpace ℂ (Fin M.dim)) ∞
      M.rep :=
  contMDiff_contRepresentation E M.rep M.continuous_rep

include E in
variable (E) in
/-- Matrix coefficients `x ↦ ⟪M.rep x v, w⟫_ℂ` of any `M : TauCeti.IrrepModel ℂ K` on a compact
Hausdorff smooth Lie group `K` are globally smooth as maps `K → ℂ`, together with their real and
imaginary parts. -/
theorem contMDiff_irrepModel_matrixCoeff (M : TauCeti.IrrepModel ℂ K)
    (v w : EuclideanSpace ℂ (Fin M.dim)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : K ↦ ⟪M.rep x v, w⟫_ℂ) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : K ↦ (⟪M.rep x v, w⟫_ℂ).re) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : K ↦ (⟪M.rep x v, w⟫_ℂ).im) := by
  let ev : (EuclideanSpace ℂ (Fin M.dim) →L[ℂ] EuclideanSpace ℂ (Fin M.dim)) →L[ℝ]
      EuclideanSpace ℂ (Fin M.dim) :=
    (ContinuousLinearMap.apply ℂ _ v).restrictScalars ℝ
  let inW : EuclideanSpace ℂ (Fin M.dim) →L[ℝ] ℂ :=
    (innerSL ℂ w).restrictScalars ℝ
  have h_inW : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : K ↦ ⟪w, M.rep x v⟫_ℂ) :=
    (inW.contDiff.contMDiff).comp ((ev.contDiff.contMDiff).comp (contMDiff_irrepModel_rep E M))
  have hC : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x : K ↦ ⟪M.rep x v, w⟫_ℂ) := by
    have hconj : (fun x : K ↦ ⟪M.rep x v, w⟫_ℂ) =
        fun x : K ↦ Complex.conjCLE (⟪w, M.rep x v⟫_ℂ) :=
      funext fun x ↦ (inner_conj_symm (M.rep x v) w).symm
    rw [hconj]
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.contMDiff.comp h_inW
  exact ⟨hC, Complex.reCLM.contDiff.contMDiff.comp hC, Complex.imCLM.contDiff.contMDiff.comp hC⟩

end IrrepSmoothness

private lemma contMDiff_smul_real {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace K] [ChartedSpace E K] (r : ℝ) {g : K → ℝ}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 g) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (r • g) :=
  (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) r).contDiff.contMDiff).comp hg).congr fun y ↦ by
    simp [mul_comm]

section ComplexLaplaceAndSchur

variable (E : Type*) {K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace K] [ChartedSpace E K] [IsManifold 𝓘(ℝ, E) 2 K]
  [RiemannianBundle (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The complexified positive Laplace–Beltrami operator
`(-Δ_K)(f)(x) = -Δ_K(Re f)(x) + i (-Δ_K(Im f)(x))` acting on `f : K → ℂ`. -/
def posLaplaceBeltramiC (f : K → ℂ) (x : K) : ℂ :=
  ((-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).re) x : ℝ) : ℂ) +
    Complex.I * ((-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).im) x : ℝ) : ℂ)

/-- Unapplied definitional formula for `LieGroup.posLaplaceBeltramiC`. -/
theorem posLaplaceBeltramiC_def (f : K → ℂ) :
    posLaplaceBeltramiC E f = fun x : K ↦
      ((-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).re) x : ℝ) : ℂ) +
        Complex.I *
          ((-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).im) x : ℝ) : ℂ) := by
  ext x
  rw [posLaplaceBeltramiC]

/-- Pointwise evaluation formula for `LieGroup.posLaplaceBeltramiC`. -/
@[simp]
theorem posLaplaceBeltramiC_apply (f : K → ℂ) (x : K) :
    posLaplaceBeltramiC E f x =
      ((-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).re) x : ℝ) : ℂ) +
        Complex.I *
          ((-TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).im) x : ℝ) : ℂ) := by
  rw [posLaplaceBeltramiC]

/-- `posLaplaceBeltramiC` vanishes on constant complex functions. -/
theorem posLaplaceBeltramiC_const (c : ℂ) (x : K) :
    posLaplaceBeltramiC E (fun _ : K ↦ c) x = 0 := by
  simp [posLaplaceBeltramiC_apply]

/-- `posLaplaceBeltramiC` commutes with pointwise complex conjugation on functions with `C²`
imaginary part. -/
theorem posLaplaceBeltramiC_star {f : K → ℂ} (him : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ (f y).im))
    (x : K) :
    posLaplaceBeltramiC E (fun y ↦ star (f y)) x = star (posLaplaceBeltramiC E f x) := by
  have hfun : (fun y : K ↦ -(f y).im) = (-1 : ℝ) • (fun y ↦ (f y).im) :=
    funext fun y ↦ by simp
  have hneg : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ -(f y).im) x =
      -TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).im) x := by
    rw [hfun, TauCeti.Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) (-1 : ℝ) him x]
    ring
  simp only [posLaplaceBeltramiC_apply, RCLike.star_def, Complex.conj_re, Complex.conj_im, hneg,
    neg_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma posLaplaceBeltramiC_add {f g : K → ℂ}
    (hfre : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ (f y).re))
    (hfim : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ (f y).im))
    (hgre : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ (g y).re))
    (hgim : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ (g y).im)) (x : K) :
    posLaplaceBeltramiC E (fun y ↦ f y + g y) x =
      posLaplaceBeltramiC E f x + posLaplaceBeltramiC E g x := by
  have hre : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y + g y).re) x =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).re) x +
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (g y).re) x :=
    TauCeti.Manifold.laplaceBeltrami_add 𝓘(ℝ, E) hfre hgre x
  have him : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y + g y).im) x =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).im) x +
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (g y).im) x :=
    TauCeti.Manifold.laplaceBeltrami_add 𝓘(ℝ, E) hfim hgim x
  simp only [posLaplaceBeltramiC_apply, hre, him]
  push_cast
  ring

private lemma posLaplaceBeltramiC_smul (c : ℂ) {f : K → ℂ}
    (hfre : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ (f y).re))
    (hfim : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y ↦ (f y).im)) (x : K) :
    posLaplaceBeltramiC E (fun y ↦ c * f y) x = c * posLaplaceBeltramiC E f x := by
  have hre_eq : (fun y ↦ (c * f y).re) = c.re • (fun y ↦ (f y).re) + (-c.im) • (fun y ↦ (f y).im) :=
    funext fun y ↦ by simp [Complex.mul_re, sub_eq_add_neg]
  have him_eq : (fun y ↦ (c * f y).im) = c.re • (fun y ↦ (f y).im) + c.im • (fun y ↦ (f y).re) :=
    funext fun y ↦ by simp [Complex.mul_im]
  have hre : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (c * f y).re) x =
      c.re * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).re) x -
        c.im * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).im) x := by
    rw [hre_eq, TauCeti.Manifold.laplaceBeltrami_add 𝓘(ℝ, E) (contMDiff_smul_real c.re hfre)
      (contMDiff_smul_real (-c.im) hfim) x,
      TauCeti.Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) c.re hfre x,
      TauCeti.Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) (-c.im) hfim x]
    ring
  have him : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (c * f y).im) x =
      c.re * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).im) x +
        c.im * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y ↦ (f y).re) x := by
    rw [him_eq, TauCeti.Manifold.laplaceBeltrami_add 𝓘(ℝ, E) (contMDiff_smul_real c.re hfim)
      (contMDiff_smul_real c.im hfre) x,
      TauCeti.Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) c.re hfim x,
      TauCeti.Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) c.im hfre x]
  rw [posLaplaceBeltramiC_apply, posLaplaceBeltramiC_apply, hre, him]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

end ComplexLaplaceAndSchur

section EigenvalueDef

variable (E : Type*) {K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [ChartedSpace E K] [IsManifold 𝓘(ℝ, E) 2 K]
  [RiemannianBundle (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- The Laplace–Beltrami eigenvalue of an irreducible unitary representation class
`i : TauCeti.IrrepClass ℂ K`, defined via the normalized trace at the identity of
`posLaplaceBeltramiC` on the standard orthonormal basis of `TauCeti.IrrepClass.model i`. -/
def laplaceEigenvalue (i : TauCeti.IrrepClass ℂ K) : ℝ :=
  let M := TauCeti.IrrepClass.model i
  (M.dim : ℝ)⁻¹ * ∑ a : Fin M.dim,
    (posLaplaceBeltramiC E (fun x : K ↦ ⟪M.rep x (M.basis a), M.basis a⟫_ℂ) 1).re

/-- Definitional formula for `LieGroup.laplaceEigenvalue`. -/
theorem laplaceEigenvalue_def (i : TauCeti.IrrepClass ℂ K) :
    laplaceEigenvalue E i =
      ((TauCeti.IrrepClass.model i).dim : ℝ)⁻¹ *
        ∑ a : Fin (TauCeti.IrrepClass.model i).dim,
          (posLaplaceBeltramiC E
            (fun x : K ↦ ⟪(TauCeti.IrrepClass.model i).rep x ((TauCeti.IrrepClass.model i).basis a),
              (TauCeti.IrrepClass.model i).basis a⟫_ℂ) 1).re := by
  rw [laplaceEigenvalue]

/-- If an irreducible class `i` acts trivially (`∀ g, (IrrepClass.model i).rep g = 1`), its
Laplace–Beltrami eigenvalue vanishes. -/
theorem laplaceEigenvalue_eq_zero_of_rep_eq_one {i : TauCeti.IrrepClass ℂ K}
    (htriv : ∀ g : K, (TauCeti.IrrepClass.model i).rep g = 1) :
    laplaceEigenvalue E i = 0 := by
  rw [laplaceEigenvalue_def]
  have hconst : ∀ a : Fin (TauCeti.IrrepClass.model i).dim,
      (fun x : K ↦ ⟪(TauCeti.IrrepClass.model i).rep x ((TauCeti.IrrepClass.model i).basis a),
        (TauCeti.IrrepClass.model i).basis a⟫_ℂ) =
        fun _ : K ↦ ⟪(TauCeti.IrrepClass.model i).basis a,
          (TauCeti.IrrepClass.model i).basis a⟫_ℂ := by
    intro a
    funext x
    rw [htriv x, one_apply_eq_self]
  simp [hconst]

end EigenvalueDef

section EigenvalueProperties

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group K] [TopologicalSpace K] [CompactSpace K] [T2Space K] [ChartedSpace E K]
  [LieGroup 𝓘(ℝ, E) ∞ K] [RiemannianBundle (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : K ↦ TangentSpace 𝓘(ℝ, E) x)]

private lemma exists_irrepModel_eigenvalue (hbi : IsBiInvariantRiemannian E K)
    (M : TauCeti.IrrepModel ℂ K) :
    ∃ μ : ℝ, 0 ≤ μ ∧
      (∀ v w : EuclideanSpace ℂ (Fin M.dim),
        posLaplaceBeltramiC E (fun x : K ↦ ⟪M.rep x v, w⟫_ℂ) =
          fun x : K ↦ (μ : ℂ) * ⟪M.rep x v, w⟫_ℂ) ∧
      μ = (M.dim : ℝ)⁻¹ * ∑ a : Fin M.dim,
        (posLaplaceBeltramiC E (fun x : K ↦ ⟪M.rep x (M.basis a), M.basis a⟫_ℂ) 1).re := by
  let V := EuclideanSpace ℂ (Fin M.dim)
  have h2le : (2 : ℕ∞ω) ≤ ∞ := by simp
  let B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
    { toFun v :=
        { toFun w := posLaplaceBeltramiC E (fun x : K ↦ ⟪M.rep x v, w⟫_ℂ) 1
          map_add' w₁ w₂ := by
            have h1 := contMDiff_irrepModel_matrixCoeff E M v w₁
            have h2 := contMDiff_irrepModel_matrixCoeff E M v w₂
            simpa [inner_add_right] using
              posLaplaceBeltramiC_add E (h1.2.1.of_le h2le) (h1.2.2.of_le h2le)
                (h2.2.1.of_le h2le) (h2.2.2.of_le h2le) 1
          map_smul' c w := by
            have h1 := contMDiff_irrepModel_matrixCoeff E M v w
            simpa [inner_smul_right] using
              posLaplaceBeltramiC_smul E c (h1.2.1.of_le h2le) (h1.2.2.of_le h2le) 1 }
      map_add' v₁ v₂ := LinearMap.ext fun w ↦ by
        have h1 := contMDiff_irrepModel_matrixCoeff E M v₁ w
        have h2 := contMDiff_irrepModel_matrixCoeff E M v₂ w
        simpa [inner_add_left] using
          posLaplaceBeltramiC_add E (h1.2.1.of_le h2le) (h1.2.2.of_le h2le)
            (h2.2.1.of_le h2le) (h2.2.2.of_le h2le) 1
      map_smul' c v := LinearMap.ext fun w ↦ by
        have h1 := contMDiff_irrepModel_matrixCoeff E M v w
        simpa [inner_smul_left] using
          posLaplaceBeltramiC_smul E (starRingEnd ℂ c)
            (h1.2.1.of_le h2le) (h1.2.2.of_le h2le) 1 }
  have hrep_inv_mul : ∀ (g : K) (u : V), M.rep g⁻¹ (M.rep g u) = u := fun g u ↦ by
    have h := congrArg (fun A : V →L[ℂ] V ↦ A u) (map_mul M.rep g⁻¹ g).symm
    simpa [inv_mul_cancel, one_apply_eq_self] using h
  have hrep_mul_inv : ∀ (g : K) (u : V), M.rep g (M.rep g⁻¹ u) = u := fun g u ↦ by
    simp
  have hB_inv : ∀ (g : K) (v w : V), B (M.rep g v) (M.rep g w) = B v w := by
    intro g v w
    have hcoeff : ∀ x : K, ⟪M.rep x (M.rep g v), M.rep g w⟫_ℂ = ⟪M.rep (g⁻¹ * x * g) v, w⟫_ℂ := by
      intro x
      have hu := M.isUnitary.inner_map_map g⁻¹ (M.rep x (M.rep g v)) (M.rep g w)
      have hmul : M.rep g⁻¹ (M.rep x (M.rep g v)) = M.rep (g⁻¹ * x * g) v := by
        simp [map_mul, mul_assoc]
      rw [← hu, hmul, hrep_inv_mul]
    have hsm := contMDiff_irrepModel_matrixCoeff E M v w
    have hsmR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y : K ↦ (⟪M.rep (y * g) v, w⟫_ℂ).re) :=
      (hsm.2.1.of_le h2le).comp contMDiff_mul_right
    have hsmI : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (fun y : K ↦ (⟪M.rep (y * g) v, w⟫_ℂ).im) :=
      (hsm.2.2.of_le h2le).comp contMDiff_mul_right
    have hre : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E)
        (fun x : K ↦ (⟪M.rep (g⁻¹ * x * g) v, w⟫_ℂ).re) 1 =
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun x : K ↦ (⟪M.rep x v, w⟫_ℂ).re) 1 := by
      have hL := hbi.laplaceBeltrami_comp_mul_left g⁻¹
        (φ := fun y : K ↦ (⟪M.rep (y * g) v, w⟫_ℂ).re) (x := 1) hsmR.contMDiffAt
      have hR := hbi.laplaceBeltrami_comp_mul_right g
        (φ := fun y : K ↦ (⟪M.rep y v, w⟫_ℂ).re) (x := g⁻¹ * 1) (hsm.2.1.of_le h2le).contMDiffAt
      simpa [mul_assoc] using hL.trans hR
    have him : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E)
        (fun x : K ↦ (⟪M.rep (g⁻¹ * x * g) v, w⟫_ℂ).im) 1 =
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun x : K ↦ (⟪M.rep x v, w⟫_ℂ).im) 1 := by
      have hL := hbi.laplaceBeltrami_comp_mul_left g⁻¹
        (φ := fun y : K ↦ (⟪M.rep (y * g) v, w⟫_ℂ).im) (x := 1) hsmI.contMDiffAt
      have hR := hbi.laplaceBeltrami_comp_mul_right g
        (φ := fun y : K ↦ (⟪M.rep y v, w⟫_ℂ).im) (x := g⁻¹ * 1) (hsm.2.2.of_le h2le).contMDiffAt
      simpa [mul_assoc] using hL.trans hR
    change posLaplaceBeltramiC E (fun x : K ↦ ⟪M.rep x (M.rep g v), M.rep g w⟫_ℂ) 1 =
      posLaplaceBeltramiC E (fun x : K ↦ ⟪M.rep x v, w⟫_ℂ) 1
    simp_rw [hcoeff, posLaplaceBeltramiC_apply, hre, him]
  let T : V →ₗ[ℂ] V :=
    { toFun w := ∑ a : Fin M.dim, B (M.basis a) w • M.basis a
      map_add' w₁ w₂ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' c w := by simp [Finset.smul_sum, smul_smul] }
  have hT_inner : ∀ v w : V, ⟪v, T w⟫_ℂ = B v w := by
    intro v w
    conv_lhs => rw [← M.basis.sum_repr' v]
    conv_rhs => rw [← M.basis.sum_repr' v]
    rw [map_sum]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [inner_smul_left, inner_sum]
    have hsum : ∑ b : Fin M.dim, ⟪M.basis a, B (M.basis b) w • M.basis b⟫_ℂ = B (M.basis a) w := by
      classical
      simp [inner_smul_right, orthonormal_iff_ite.mp M.basis.orthonormal]
    rw [hsum, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  let T_int : ContIntertwiningMap M.rep M.rep :=
    { toContinuousLinearMap := T.toContinuousLinearMap
      isIntertwining' g := ContinuousLinearMap.ext fun w ↦ by
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
        refine ext_inner_left ℂ fun u ↦ ?_
        have hu := M.isUnitary.inner_map_map g⁻¹ u (M.rep g (T w))
        rw [hrep_inv_mul] at hu
        rw [hT_inner, ← hu, hT_inner, ← hB_inv g (M.rep g⁻¹ u) w, hrep_mul_inv] }
  obtain ⟨c, hc⟩ := M.rep.exists_eq_smul_one_of_isIrreducible M.isIrreducible T_int
  have hT_eq : ∀ w : V, T w = c • w := fun w ↦ by
    have h := congrArg (fun S : ContIntertwiningMap M.rep M.rep ↦ S.toContinuousLinearMap w) hc
    simpa [T_int] using h
  have hB_eq : ∀ v w : V, B v w = c * ⟪v, w⟫_ℂ := by
    intro v w
    rw [← hT_inner v w, hT_eq w, inner_smul_right]
  have h_pt : ∀ (v w : V) (x : K),
      posLaplaceBeltramiC E (fun y : K ↦ ⟪M.rep y v, w⟫_ℂ) x = c * ⟪M.rep x v, w⟫_ℂ := by
    intro v w x
    have hre := hbi.laplaceBeltrami_comp_mul_left x
      (φ := fun y : K ↦ (⟪M.rep y v, w⟫_ℂ).re) (x := 1)
      ((contMDiff_irrepModel_matrixCoeff E M v w).2.1.of_le h2le).contMDiffAt
    have him := hbi.laplaceBeltrami_comp_mul_left x
      (φ := fun y : K ↦ (⟪M.rep y v, w⟫_ℂ).im) (x := 1)
      ((contMDiff_irrepModel_matrixCoeff E M v w).2.2.of_le h2le).contMDiffAt
    have hshift : ∀ y : K, ⟪M.rep (x * y) v, w⟫_ℂ = ⟪M.rep y v, M.rep x⁻¹ w⟫_ℂ := by
      intro y
      have hu := M.isUnitary.inner_map_map x⁻¹ (M.rep (x * y) v) w
      have hmul : M.rep x⁻¹ (M.rep (x * y) v) = M.rep y v := by
        simpa [map_mul] using hrep_inv_mul x (M.rep y v)
      rw [← hu, hmul]
    have h1 : posLaplaceBeltramiC E (fun y : K ↦ ⟪M.rep y v, w⟫_ℂ) x = B v (M.rep x⁻¹ w) := by
      change _ = posLaplaceBeltramiC E (fun y : K ↦ ⟪M.rep y v, M.rep x⁻¹ w⟫_ℂ) 1
      simp_rw [← hshift, posLaplaceBeltramiC_apply]
      rw [mul_one] at hre him
      rw [← hre, ← him]
    have hshift1 : ⟪v, M.rep x⁻¹ w⟫_ℂ = ⟪M.rep x v, w⟫_ℂ := by
      simpa [one_apply_eq_self] using (hshift 1).symm
    rw [h1, hB_eq, hshift1]
  let i₀ : Fin M.dim := ⟨0, M.dim_pos⟩
  let v₀ : V := M.basis i₀
  have hv₀_inner : ⟪v₀, v₀⟫_ℂ = 1 := M.basis.orthonormal.1 i₀ |> fun h ↦ by
    rw [inner_self_eq_norm_sq_to_K, h]; simp
  have hv₀_norm : ‖v₀‖ = 1 := M.basis.orthonormal.1 i₀
  have hsm₀ := contMDiff_irrepModel_matrixCoeff E M v₀ v₀
  have hc_im : c.im = 0 := by
    have hodd : ∀ y : K, (⟪M.rep y⁻¹ v₀, v₀⟫_ℂ).im = -(⟪M.rep y v₀, v₀⟫_ℂ).im := by
      intro y
      have hu := M.isUnitary.inner_map_map y (M.rep y⁻¹ v₀) v₀
      rw [hrep_mul_inv] at hu
      rw [← hu, ← inner_conj_symm v₀ (M.rep y v₀), Complex.conj_im]
    have hinv_lap := hbi.laplaceBeltrami_comp_inv
      (φ := fun y : K ↦ (⟪M.rep y v₀, v₀⟫_ℂ).im) (x := 1)
      (by simpa using (hsm₀.2.2.of_le h2le).contMDiffAt)
    simp only [inv_one] at hinv_lap
    have hfun_neg : (fun y : K ↦ -(⟪M.rep y v₀, v₀⟫_ℂ).im) =
        (-1 : ℝ) • (fun y : K ↦ (⟪M.rep y v₀, v₀⟫_ℂ).im) := funext fun y ↦ by simp
    have hneg_lap : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E)
        (fun y : K ↦ (⟪M.rep y⁻¹ v₀, v₀⟫_ℂ).im) 1 =
        -TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun y : K ↦ (⟪M.rep y v₀, v₀⟫_ℂ).im) 1 := by
      simp_rw [hodd]
      rw [hfun_neg, TauCeti.Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) (-1 : ℝ) (hsm₀.2.2.of_le h2le) 1]
      ring
    have hlap0 : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E)
        (fun y : K ↦ (⟪M.rep y v₀, v₀⟫_ℂ).im) 1 = 0 := by linarith
    have hval := hB_eq v₀ v₀
    rw [hv₀_inner, mul_one] at hval
    have him_eq := congrArg Complex.im hval.symm
    simpa [B, posLaplaceBeltramiC_apply, hlap0] using him_eq
  have hc_nonneg : 0 ≤ c.re := by
    have hmax : IsLocalMax (fun y : K ↦ (⟪M.rep y v₀, v₀⟫_ℂ).re) 1 := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have hle : (⟪M.rep y v₀, v₀⟫_ℂ).re ≤ ‖M.rep y v₀‖ * ‖v₀‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      rw [M.isUnitary.norm_map, hv₀_norm, mul_one] at hle
      have h1 : (⟪M.rep 1 v₀, v₀⟫_ℂ).re = 1 := by
        rw [map_one, one_apply_eq_self, hv₀_inner, Complex.one_re]
      exact hle.trans_eq h1.symm
    have hnonpos := TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax
      (hsm₀.2.1.of_le h2le).contMDiffAt hmax
    have hval := hB_eq v₀ v₀
    rw [hv₀_inner, mul_one] at hval
    have hre_eq := congrArg Complex.re hval.symm
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, posLaplaceBeltramiC_apply, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      Complex.ofReal_im, sub_zero] at hre_eq
    linarith
  have hc_real : (c.re : ℂ) = c := Complex.ext rfl hc_im.symm
  refine ⟨c.re, hc_nonneg, fun v w ↦ funext fun x ↦ by rw [hc_real, h_pt v w x], ?_⟩
  have hsum : ∑ a : Fin M.dim,
      (posLaplaceBeltramiC E (fun x : K ↦ ⟪M.rep x (M.basis a), M.basis a⟫_ℂ) 1).re =
      (M.dim : ℝ) * c.re := by
    have hterm : ∀ a : Fin M.dim,
        (posLaplaceBeltramiC E (fun x : K ↦ ⟪M.rep x (M.basis a), M.basis a⟫_ℂ) 1).re = c.re := by
      intro a
      have ha : ⟪M.basis a, M.basis a⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, M.basis.orthonormal.1 a]; simp
      rw [h_pt (M.basis a) (M.basis a) 1, map_one, one_apply_eq_self, ha, mul_one]
    simp_rw [hterm]
    simp
  have hdim_ne : (M.dim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.dim_pos.ne'
  rw [hsum, inv_mul_cancel_left₀ hdim_ne]

/-- **Schur Laplace–Beltrami eigenvalue theorem**: on a compact Hausdorff smooth Lie group `K`
with a bi-invariant Riemannian metric, every matrix coefficient of `TauCeti.IrrepClass.model i` is
an eigenfunction of `posLaplaceBeltramiC E` with eigenvalue `laplaceEigenvalue E i`. -/
theorem posLaplaceBeltramiC_matrixCoeff (hbi : IsBiInvariantRiemannian E K)
    (i : TauCeti.IrrepClass ℂ K)
    (v w : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model i).dim)) :
    posLaplaceBeltramiC E (fun x : K ↦ ⟪(TauCeti.IrrepClass.model i).rep x v, w⟫_ℂ) =
      fun x : K ↦ (laplaceEigenvalue E i : ℂ) * ⟪(TauCeti.IrrepClass.model i).rep x v, w⟫_ℂ := by
  obtain ⟨μ, -, hμ_eig, hμ_eq⟩ := exists_irrepModel_eigenvalue hbi (TauCeti.IrrepClass.model i)
  rw [laplaceEigenvalue_def, ← hμ_eq]
  exact hμ_eig v w

/-- Uniqueness of the Schur Laplace–Beltrami eigenvalue on each irreducible unitary class `i`. -/
theorem eq_laplaceEigenvalue_of_posLaplaceBeltramiC_eq (hbi : IsBiInvariantRiemannian E K)
    {i : TauCeti.IrrepClass ℂ K} {μ : ℂ}
    (hμ : ∀ v w : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model i).dim),
      posLaplaceBeltramiC E (fun x : K ↦ ⟪(TauCeti.IrrepClass.model i).rep x v, w⟫_ℂ) =
        fun x : K ↦ μ * ⟪(TauCeti.IrrepClass.model i).rep x v, w⟫_ℂ) :
    μ = laplaceEigenvalue E i := by
  let M := TauCeti.IrrepClass.model i
  let a₀ : Fin M.dim := ⟨0, M.dim_pos⟩
  have h1 := congrFun (hμ (M.basis a₀) (M.basis a₀)) 1
  have h2 := congrFun (posLaplaceBeltramiC_matrixCoeff hbi i (M.basis a₀) (M.basis a₀)) 1
  have ha₀ : ⟪M.basis a₀, M.basis a₀⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, M.basis.orthonormal.1 a₀]; simp
  rw [map_one, one_apply_eq_self, ha₀, mul_one] at h1 h2
  exact h1.symm.trans h2

/-- The Laplace–Beltrami eigenvalue `laplaceEigenvalue E i` is nonnegative for every irreducible
unitary class `i`. -/
theorem laplaceEigenvalue_nonneg (hbi : IsBiInvariantRiemannian E K)
    (i : TauCeti.IrrepClass ℂ K) :
    0 ≤ laplaceEigenvalue E i := by
  obtain ⟨μ, hμ_nn, -, hμ_eq⟩ := exists_irrepModel_eigenvalue hbi (TauCeti.IrrepClass.model i)
  rwa [laplaceEigenvalue_def, ← hμ_eq]

/-- Real-part pointwise eigenfunction equation for matrix coefficients of
`TauCeti.IrrepClass.model i`. -/
theorem laplaceBeltrami_re_matrixCoeff (hbi : IsBiInvariantRiemannian E K)
    (i : TauCeti.IrrepClass ℂ K)
    (v w : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model i).dim)) (x : K) :
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E)
      (fun y : K ↦ (⟪(TauCeti.IrrepClass.model i).rep y v, w⟫_ℂ).re) x =
      -laplaceEigenvalue E i * (⟪(TauCeti.IrrepClass.model i).rep x v, w⟫_ℂ).re := by
  have h := congrArg Complex.re (congrFun (posLaplaceBeltramiC_matrixCoeff hbi i v w) x)
  simp only [posLaplaceBeltramiC_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_zero] at h
  linarith

/-- If two classes `i, j : TauCeti.IrrepClass ℂ K` share a nonzero conjugate matrix coefficient,
they have the same `laplaceEigenvalue`. -/
theorem laplaceEigenvalue_eq_of_star_matrixCoeff_eq (hbi : IsBiInvariantRiemannian E K)
    {i j : TauCeti.IrrepClass ℂ K}
    {v₁ w₁ : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model i).dim)}
    {v₂ w₂ : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model j).dim)}
    (hne : ∃ x : K, ⟪(TauCeti.IrrepClass.model i).rep x v₁, w₁⟫_ℂ ≠ 0)
    (hconj : ∀ x : K, star ⟪(TauCeti.IrrepClass.model i).rep x v₁, w₁⟫_ℂ =
      ⟪(TauCeti.IrrepClass.model j).rep x v₂, w₂⟫_ℂ) :
    laplaceEigenvalue E i = laplaceEigenvalue E j := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hfun : (fun x : K ↦ star ⟪(TauCeti.IrrepClass.model i).rep x v₁, w₁⟫_ℂ) =
      fun x : K ↦ ⟪(TauCeti.IrrepClass.model j).rep x v₂, w₂⟫_ℂ := funext hconj
  have hsm := contMDiff_irrepModel_matrixCoeff E (TauCeti.IrrepClass.model i) v₁ w₁
  have h2le : (2 : ℕ∞ω) ≤ ∞ := by simp
  have h1 := posLaplaceBeltramiC_star E (hsm.2.2.of_le h2le) x₀
  rw [hfun] at h1
  have hi := congrFun (posLaplaceBeltramiC_matrixCoeff hbi i v₁ w₁) x₀
  have hj := congrFun (posLaplaceBeltramiC_matrixCoeff hbi j v₂ w₂) x₀
  rw [hj, hi, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hconj x₀] at h1
  have hne' : ⟪(TauCeti.IrrepClass.model j).rep x₀ v₂, w₂⟫_ℂ ≠ 0 := by
    rw [← hconj x₀, star_ne_zero]
    exact hx₀
  exact Complex.ofReal_injective (mul_right_cancel₀ hne' h1.symm)

end EigenvalueProperties

end LieGroup

end
