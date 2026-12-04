module

public import PaperLib.Geometry.Integral.GeodesicXRayTransform.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Shifted Squared Norms, Convex Foliations, and Simple Domains in Euclidean Space

Flat-space geometric calculus for the geodesic X-ray transform on finite-dimensional real inner
product spaces `E`:
1. Shifted squared-norm functions
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.shiftedNormSq x₀ c x = ‖x - x₀‖ ^ 2 - c`,
   their `C^∞` smoothness, Fréchet derivative, manifold differential `mvfderiv`, Riemannian
   gradient `mgradient`, constant covariant Hessian `2 * ⟪v, w⟫_ℝ`, strict Hessian positivity on
   nonzero tangent vectors, and global
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.IsStrictConvexFoliationOn` properties for
   `shiftedNormSq x₀ c` and `fun x ↦ ‖x‖ ^ 2`.
2. Affine straight-line velocity formulas, unit-speed geodesics
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.isUnitSpeedGeodesicOn_add_smul_univ` and
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.isUnitSpeedGeodesicOn_add_smul_Icc`, and
   global absence of conjugate points
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.isConjugateFreeOn_euclidean` for arbitrary
   subsets `K : Set E`.
3. Global quadratic strictly convex foliations, non-trapping, and simplicity
   (`IsStrictConvexBoundaryDomain.isSimpleRiemannianDomain_of_convex`) for smooth strictly convex
   bounded domains in `E`, specialized to Euclidean balls
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.euclideanBallDomain x₀ R` in dimension
   `2 ≤ Module.finrank ℝ E`.
4. Positive and negative `IsStrictConvexFoliationOn`, `IsStrictConvexBoundaryDomain`, and
   `IsSimpleRiemannianDomain` witnesses on `EuclideanSpace ℝ (Fin 2)` and
   `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

All declarations below live in `namespace PaperLib.Geometry.Integral.GeodesicXRayTransform`:

* `shiftedNormSq`, `contDiff_shiftedNormSq`, `contMDiff_shiftedNormSq`,
  `hasFDerivAt_shiftedNormSq`, `fderiv_shiftedNormSq`, `mvfderiv_shiftedNormSq_apply`,
  `fromTangentSpace_mgradient_shiftedNormSq`, `hessian_shiftedNormSq`,
  `hessian_shiftedNormSq_self_pos`, `hessian_norm_sq_model_space`,
  `isStrictConvexFoliationOn_shiftedNormSq`, `isStrictConvexFoliationOn_norm_sq`
* `fromTangentSpace_curveVelocity_add_smul`, `isUnitSpeedGeodesicOn_add_smul_univ`,
  `isUnitSpeedGeodesicOn_add_smul_Icc`, `isConjugateFreeOn_euclidean`
* `IsStrictConvexBoundaryDomain.admitsStrictConvexFoliation_euclidean`,
  `IsStrictConvexBoundaryDomain.isNonTrappingDomain_euclidean`,
  `IsStrictConvexBoundaryDomain.isSimpleRiemannianDomain_of_convex`
* `euclideanBallDomain`, `euclideanBallDomain_closureSet`, `euclideanBallDomain_boundarySet`,
  `isStrictConvexBoundaryDomain_euclideanBallDomain`,
  `admitsStrictConvexFoliation_euclideanBallDomain`,
  `isSimpleRiemannianDomain_euclideanBallDomain`
* `exists_isStrictConvexFoliationOn_and_not_euclidean2`,
  `exists_isStrictConvexFoliationOn_and_not_euclidean3`,
  `not_isStrictConvexBoundaryDomain_empty_euclidean2`

## References

* V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, De Gruyter, 1994.
* F. Natterer, *The Mathematics of Computerized Tomography*, SIAM, 2001.
* L. Pestov and G. Uhlmann, *Two dimensional compact simple Riemannian manifolds are boundary
  distance rigid*, Ann. of Math. **161** (2005), 1093–1110.
* G. Uhlmann and A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. **205** (2016), 83–120.
-/

public noncomputable section

open Bundle CovariantDerivative Metric Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace PaperLib.Geometry.Integral.GeodesicXRayTransform

/-! ### Shifted Squared-Norm Calculus -/

section ShiftedNormSqNormed
variable {E : Type*} [SeminormedAddCommGroup E]

/-- The **shifted squared norm** `ψ_{x₀, c}(x) = ‖x - x₀‖ ^ 2 - c` centered at `x₀` with shift
`c`. -/
@[expose] def shiftedNormSq (x₀ : E) (c : ℝ) (x : E) : ℝ :=
  ‖x - x₀‖ ^ 2 - c

/-- Evaluation formula for `shiftedNormSq`. -/
@[simp, grind =]
theorem shiftedNormSq_apply (x₀ : E) (c : ℝ) (x : E) :
    shiftedNormSq x₀ c x = ‖x - x₀‖ ^ 2 - c := rfl

/-- At `x₀ = 0` and `c = 0`, `shiftedNormSq` reduces to the squared norm `fun x ↦ ‖x‖ ^ 2`. -/
@[simp]
theorem shiftedNormSq_zero_zero :
    shiftedNormSq (0 : E) 0 = fun x : E ↦ ‖x‖ ^ 2 := by
  ext x
  simp

/-- At the center `x₀`, `shiftedNormSq x₀ c x₀ = -c`. -/
theorem shiftedNormSq_self (x₀ : E) (c : ℝ) :
    shiftedNormSq x₀ c x₀ = -c := by
  simp

end ShiftedNormSqNormed

section ShiftedNormSqInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `shiftedNormSq x₀ c` is `C^n` for every smoothness order `n : WithTop ℕ∞`. -/
theorem contDiff_shiftedNormSq_of_order (x₀ : E) (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (shiftedNormSq x₀ c) :=
  ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const

/-- `shiftedNormSq x₀ c` is `C^∞`-smooth (`ContDiff ℝ ∞`) on any real inner product space `E`. -/
theorem contDiff_shiftedNormSq (x₀ : E) (c : ℝ) :
    ContDiff ℝ ∞ (shiftedNormSq x₀ c) :=
  contDiff_shiftedNormSq_of_order x₀ c

/-- Manifold smoothness `ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞` of `shiftedNormSq x₀ c`. -/
theorem contMDiff_shiftedNormSq (x₀ : E) (c : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (shiftedNormSq x₀ c) :=
  (contDiff_shiftedNormSq x₀ c).contMDiff

/-- Pointwise Fréchet derivative `HasFDerivAt` of `shiftedNormSq x₀ c` at `x`. -/
theorem hasFDerivAt_shiftedNormSq (x₀ : E) (c : ℝ) (x : E) :
    HasFDerivAt (shiftedNormSq x₀ c) ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
  have h := (((hasFDerivAt_id x).sub_const x₀).norm_sq).sub_const c
  refine h.congr_fderiv ?_
  ext v
  simp [two_smul]

/-- Fréchet derivative `fderiv ℝ (shiftedNormSq x₀ c) x = 2 • innerSL ℝ (x - x₀)`. -/
theorem fderiv_shiftedNormSq (x₀ : E) (c : ℝ) (x : E) :
    fderiv ℝ (shiftedNormSq x₀ c) x = (2 : ℝ) • innerSL ℝ (x - x₀) :=
  (hasFDerivAt_shiftedNormSq x₀ c x).fderiv

/-- Applied Fréchet derivative `fderiv ℝ (shiftedNormSq x₀ c) x v = 2 * ⟪x - x₀, v⟫_ℝ`. -/
@[simp]
theorem fderiv_shiftedNormSq_apply (x₀ : E) (c : ℝ) (x v : E) :
    fderiv ℝ (shiftedNormSq x₀ c) x v = 2 * ⟪x - x₀, v⟫_ℝ := by
  rw [fderiv_shiftedNormSq, smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- Manifold differential `mvfderiv 𝓘(ℝ, E) (shiftedNormSq x₀ c) x v` in model coordinates. -/
theorem mvfderiv_shiftedNormSq_apply (x₀ : E) (c : ℝ) (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (shiftedNormSq x₀ c) x v =
      2 * ⟪x - x₀, NormedSpace.fromTangentSpace x v⟫_ℝ := by
  rw [mvfderiv_eq_fderiv]
  exact fderiv_shiftedNormSq_apply x₀ c x (NormedSpace.fromTangentSpace x v)

end ShiftedNormSqInner

section ShiftedNormSqComplete
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Euclidean gradient `gradient (shiftedNormSq x₀ c) x = (2 : ℝ) • (x - x₀)` on a Hilbert space. -/
@[simp]
theorem gradient_shiftedNormSq (x₀ : E) (c : ℝ) (x : E) :
    gradient (shiftedNormSq x₀ c) x = (2 : ℝ) • (x - x₀) := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine (hasFDerivAt_shiftedNormSq x₀ c x).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

end ShiftedNormSqComplete

section ShiftedNormSqFiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Riemannian gradient of `shiftedNormSq x₀ c`.** Under `NormedSpace.fromTangentSpace x`, the
flat Riemannian gradient at `x` equals `(2 : ℝ) • (x - x₀)`. -/
@[simp]
theorem fromTangentSpace_mgradient_shiftedNormSq (x₀ : E) (c : ℝ) (x : E) :
    NormedSpace.fromTangentSpace x (mgradient 𝓘(ℝ, E) (shiftedNormSq x₀ c) x) =
      (2 : ℝ) • (x - x₀) := by
  change mgradient 𝓘(ℝ, E) (shiftedNormSq x₀ c) x = (2 : ℝ) • (x - x₀)
  rw [mgradient_eq_gradient, gradient_shiftedNormSq]

/-- **Constant covariant Hessian of `shiftedNormSq x₀ c`.** On a finite-dimensional real inner
product space `E`, `hessian 𝓘(ℝ, E) (shiftedNormSq x₀ c) x v w = 2 * ⟪v, w⟫_ℝ` in model
coordinates. -/
theorem hessian_shiftedNormSq (x₀ : E) (c : ℝ) (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    hessian 𝓘(ℝ, E) (shiftedNormSq x₀ c) x v w =
      2 * ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ := by
  have hgrad_eq : gradient (shiftedNormSq x₀ c) = fun y : E ↦ (2 : ℝ) • (y - x₀) :=
    funext (gradient_shiftedNormSq x₀ c)
  have hgrad : DifferentiableAt ℝ (gradient (shiftedNormSq x₀ c)) x := by
    rw [hgrad_eq]
    exact (differentiableAt_id.sub_const x₀).const_smul (2 : ℝ)
  rw [hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply]
  have hfd_eq : fderiv ℝ (shiftedNormSq x₀ c) =
      fun y : E ↦ (2 : ℝ) • (innerSL ℝ (E := E) y - innerSL ℝ (E := E) x₀) := by
    funext y
    rw [fderiv_shiftedNormSq, map_sub]
  have hfd2 : HasFDerivAt (fderiv ℝ (shiftedNormSq x₀ c))
      ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) x := by
    rw [hfd_eq]
    exact (((innerSL ℝ (E := E)).hasFDerivAt (x := x)).sub_const (innerSL ℝ x₀)).const_smul (2 : ℝ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hfd2.fderiv,
    smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply]

/-- Quadratic form of the covariant Hessian of `shiftedNormSq x₀ c`:
`hessian 𝓘(ℝ, E) (shiftedNormSq x₀ c) x v v = 2 * ‖v‖ ^ 2`. -/
theorem hessian_shiftedNormSq_self (x₀ : E) (c : ℝ) (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    hessian 𝓘(ℝ, E) (shiftedNormSq x₀ c) x v v = 2 * ‖v‖ ^ 2 := by
  rw [hessian_shiftedNormSq, real_inner_self_eq_norm_sq, ← norm_tangentSpace_vectorSpace]

/-- **Strict positivity of the covariant Hessian of `shiftedNormSq x₀ c`** on nonzero tangent
vectors `v ≠ 0`. -/
theorem hessian_shiftedNormSq_self_pos (x₀ : E) (c : ℝ) (x : E) {v : TangentSpace 𝓘(ℝ, E) x}
    (hv : v ≠ 0) :
    0 < hessian 𝓘(ℝ, E) (shiftedNormSq x₀ c) x v v := by
  rw [hessian_shiftedNormSq_self]
  exact mul_pos zero_lt_two (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- **Constant covariant Hessian of the squared norm `fun y : E ↦ ‖y‖ ^ 2`.** -/
theorem hessian_norm_sq_model_space (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    hessian 𝓘(ℝ, E) (fun y : E ↦ ‖y‖ ^ 2) x v w =
      2 * ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫_ℝ := by
  rw [← shiftedNormSq_zero_zero]
  exact hessian_shiftedNormSq 0 0 x v w

/-- Strict positivity of `hessian 𝓘(ℝ, E) (fun y : E ↦ ‖y‖ ^ 2) x v v` for `v ≠ 0`. -/
theorem hessian_norm_sq_model_space_pos (x : E) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ≠ 0) :
    0 < hessian 𝓘(ℝ, E) (fun y : E ↦ ‖y‖ ^ 2) x v v := by
  rw [← shiftedNormSq_zero_zero]
  exact hessian_shiftedNormSq_self_pos 0 0 x hv

/-- `shiftedNormSq x₀ c` is a smooth strictly convex foliation function on every subset
`K : Set E`. -/
theorem isStrictConvexFoliationOn_shiftedNormSq (x₀ : E) (c : ℝ) (K : Set E) :
    IsStrictConvexFoliationOn 𝓘(ℝ, E) K (shiftedNormSq x₀ c) := by
  rw [isStrictConvexFoliationOn_iff]
  exact ⟨contMDiff_shiftedNormSq x₀ c, fun x _ _ hv ↦ hessian_shiftedNormSq_self_pos x₀ c x hv⟩

/-- The canonical quadratic profile `fun x : E ↦ ‖x‖ ^ 2` is a smooth strictly convex foliation
function on every subset `K : Set E`. -/
theorem isStrictConvexFoliationOn_norm_sq (K : Set E) :
    IsStrictConvexFoliationOn 𝓘(ℝ, E) K (fun x : E ↦ ‖x‖ ^ 2) := by
  rw [← shiftedNormSq_zero_zero]
  exact isStrictConvexFoliationOn_shiftedNormSq 0 0 K

end ShiftedNormSqFiniteDimensional

/-! ### Straight-Line Unit-Speed Geodesics and Global Absence of Conjugate Points -/

section StraightLineVelocity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The velocity of an affine straight line `r ↦ x + r • v` at parameter `s`, read in the model
space `E` via `NormedSpace.fromTangentSpace`, equals `v`. -/
theorem fromTangentSpace_curveVelocity_add_smul (x v : E) (s : ℝ) :
    NormedSpace.fromTangentSpace (x + s • v)
      (curveVelocity 𝓘(ℝ, E) (fun r : ℝ ↦ x + r • v) s) = v := by
  have hderiv : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  change curveVelocity 𝓘(ℝ, E) (fun r : ℝ ↦ x + r • v) s = v
  rw [curveVelocity_eq_deriv]
  exact hderiv.deriv

end StraightLineVelocity

section StraightLineGeodesics
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **All-time straight-line unit-speed geodesics in Euclidean space.** For every `x : E` and unit
vector `v : E` (`‖v‖ = 1`), `s ↦ x + s • v` is a unit-speed geodesic on `univ : Set ℝ`. -/
theorem isUnitSpeedGeodesicOn_add_smul_univ (x : E) {v : E} (hv : ‖v‖ = 1) :
    IsUnitSpeedGeodesicOn 𝓘(ℝ, E) (fun s : ℝ ↦ x + s • v) univ := by
  rw [isUnitSpeedGeodesicOn_iff]
  refine ⟨(isGeodesicCurveOn_univ (I := 𝓘(ℝ, E))).mpr (isGeodesicCurve_add_smul x v),
    fun s _ ↦ ?_⟩
  rw [curveVelocityWithin_univ, norm_tangentSpace_vectorSpace,
    fromTangentSpace_curveVelocity_add_smul, hv]

/-- **Compact-interval straight-line unit-speed geodesics in Euclidean space.** For `a < b` and
`‖v‖ = 1`, `s ↦ x + s • v` is a unit-speed geodesic on `Icc a b`. -/
theorem isUnitSpeedGeodesicOn_add_smul_Icc (x : E) {v : E} (hv : ‖v‖ = 1)
    {a b : ℝ} (hab : a < b) :
    IsUnitSpeedGeodesicOn 𝓘(ℝ, E) (fun s : ℝ ↦ x + s • v) (Icc a b) :=
  (isUnitSpeedGeodesicOn_add_smul_univ x hv).mono (uniqueDiffOn_Icc hab) (subset_univ _)

/-- **Global absence of conjugate points in Euclidean space.** Because the Riemann curvature tensor
of `𝓘(ℝ, E)` vanishes identically, every subset `K : Set E` is free of conjugate points. -/
theorem isConjugateFreeOn_euclidean (K : Set E) :
    IsConjugateFreeOn 𝓘(ℝ, E) K := by
  apply isConjugateFreeOn_of_sectionalCurvature_nonpos
  intro x _ u v _
  simp [curvatureTensor_leviCivitaConnection_model_space]

/-! ### Global Convex Foliations and Simplicity of Smooth Strictly Convex Euclidean Domains -/

/-- **Smooth strictly convex bounded Euclidean domains admit a global strictly convex foliation.**
The canonical quadratic function `x ↦ ‖x‖ ^ 2` has strictly positive definite Hessian `2 * ⟪v, v⟫`
throughout `D.closureSet`. -/
theorem IsStrictConvexBoundaryDomain.admitsStrictConvexFoliation_euclidean
    {D : RiemannianBoundaryDomain E} (hD : IsStrictConvexBoundaryDomain 𝓘(ℝ, E) D) :
    AdmitsStrictConvexFoliation 𝓘(ℝ, E) D := by
  rw [admitsStrictConvexFoliation_iff]
  exact ⟨hD.isCompact_closureSet, ⟨fun x : E ↦ ‖x‖ ^ 2,
    isStrictConvexFoliationOn_norm_sq D.closureSet⟩⟩

/-- **Smooth strictly convex bounded Euclidean domains are non-trapping.** -/
theorem IsStrictConvexBoundaryDomain.isNonTrappingDomain_euclidean
    {D : RiemannianBoundaryDomain E} (hD : IsStrictConvexBoundaryDomain 𝓘(ℝ, E) D) :
    IsNonTrappingDomain 𝓘(ℝ, E) D :=
  hD.admitsStrictConvexFoliation_euclidean.isNonTrappingDomain

/-- **Simplicity of smooth strictly convex bounded convex Euclidean domains.** Every smooth
strictly convex bounded domain `D` in `E` with convex interior `Convex ℝ D.interiorSet` has convex
(hence simply connected) closure, is non-trapping, and is free of conjugate points, so `D` is a
simple Riemannian domain. -/
theorem IsStrictConvexBoundaryDomain.isSimpleRiemannianDomain_of_convex
    {D : RiemannianBoundaryDomain E} (hD : IsStrictConvexBoundaryDomain 𝓘(ℝ, E) D)
    (hconv : Convex ℝ D.interiorSet) :
    IsSimpleRiemannianDomain 𝓘(ℝ, E) D := by
  rw [isSimpleRiemannianDomain_iff]
  have hcl_conv : Convex ℝ D.closureSet := by
    rw [RiemannianBoundaryDomain.closureSet_def]
    exact hconv.closure
  have hsc : SimplyConnectedSpace ↥D.closureSet :=
    (hcl_conv.isSimplyConnected hD.closureSet_nonempty).simplyConnectedSpace
  exact ⟨hD, hD.isNonTrappingDomain_euclidean, hsc, isConjugateFreeOn_euclidean D.closureSet⟩

end StraightLineGeodesics

/-! ### Euclidean Balls as Smooth Strictly Convex Simple Domains -/

section EuclideanBallDomainDefs
variable {E : Type*} [SeminormedAddCommGroup E]

/-- The **Euclidean ball boundary domain** `B(x₀, R)` in `E` with interior `Metric.ball x₀ R` and
quadratic defining function `shiftedNormSq x₀ (R ^ 2) = fun x ↦ ‖x - x₀‖ ^ 2 - R ^ 2`. -/
@[expose] def euclideanBallDomain (x₀ : E) (R : ℝ) : RiemannianBoundaryDomain E :=
  ⟨Metric.ball x₀ R, shiftedNormSq x₀ (R ^ 2)⟩

/-- Definitional formula for `euclideanBallDomain`. -/
theorem euclideanBallDomain_def (x₀ : E) (R : ℝ) :
    euclideanBallDomain x₀ R = ⟨Metric.ball x₀ R, shiftedNormSq x₀ (R ^ 2)⟩ := rfl

@[simp, grind =]
theorem euclideanBallDomain_interiorSet (x₀ : E) (R : ℝ) :
    (euclideanBallDomain x₀ R).interiorSet = Metric.ball x₀ R := rfl

@[simp, grind =]
theorem euclideanBallDomain_definingFun (x₀ : E) (R : ℝ) :
    (euclideanBallDomain x₀ R).definingFun = shiftedNormSq x₀ (R ^ 2) := rfl

end EuclideanBallDomainDefs

section EuclideanBallDomainNormed
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `R ≠ 0` in a real seminormed space `E`, the topological closure of
`euclideanBallDomain x₀ R` is `Metric.closedBall x₀ R`. -/
@[simp]
theorem euclideanBallDomain_closureSet (x₀ : E) {R : ℝ} (hR : R ≠ 0) :
    (euclideanBallDomain x₀ R).closureSet = Metric.closedBall x₀ R := by
  rw [RiemannianBoundaryDomain.closureSet_def, euclideanBallDomain_interiorSet]
  exact closure_ball x₀ hR

/-- For `R ≠ 0` in a real seminormed space `E`, the topological boundary of
`euclideanBallDomain x₀ R` is `Metric.sphere x₀ R`. -/
@[simp]
theorem euclideanBallDomain_boundarySet (x₀ : E) {R : ℝ} (hR : R ≠ 0) :
    (euclideanBallDomain x₀ R).boundarySet = Metric.sphere x₀ R := by
  rw [RiemannianBoundaryDomain.boundarySet_def, euclideanBallDomain_interiorSet]
  exact frontier_ball x₀ hR

end EuclideanBallDomainNormed

section EuclideanBallDomainFiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Euclidean balls of positive radius in dimension `≥ 2` are smooth strictly convex boundary
domains.** -/
theorem isStrictConvexBoundaryDomain_euclideanBallDomain
    (hdim : 2 ≤ Module.finrank ℝ E) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    IsStrictConvexBoundaryDomain 𝓘(ℝ, E) (euclideanBallDomain x₀ R) := by
  rw [isStrictConvexBoundaryDomain_iff]
  refine ⟨hdim, Metric.isOpen_ball, Metric.nonempty_ball.mpr hR, ?_, ?_,
    contMDiff_shiftedNormSq x₀ (R ^ 2), ?_, ?_, ?_, ?_⟩
  · rw [euclideanBallDomain_closureSet x₀ hR.ne']
    exact isCompact_closedBall x₀ R
  · rw [euclideanBallDomain_closureSet x₀ hR.ne']
    exact (isPathConnected_closedBall hR.le).isConnected
  · ext x
    simp only [euclideanBallDomain_interiorSet, euclideanBallDomain_definingFun,
      shiftedNormSq_apply, Metric.mem_ball, dist_eq_norm, mem_ofPred_eq, sub_lt_zero]
    exact ⟨fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR]),
      fun h ↦ lt_of_pow_lt_pow_left₀ 2 hR.le h⟩
  · rw [euclideanBallDomain_boundarySet x₀ hR.ne']
    ext x
    simp only [euclideanBallDomain_definingFun, shiftedNormSq_apply, Metric.mem_sphere,
      dist_eq_norm, mem_ofPred_eq, sub_eq_zero]
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero hR.le h.le)
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h.ge)
  · rw [euclideanBallDomain_boundarySet x₀ hR.ne']
    intro x hx hzero
    rw [Metric.mem_sphere, dist_eq_norm] at hx
    have happ := DFunLike.congr_fun hzero ((NormedSpace.fromTangentSpace x).symm (x - x₀))
    simp only [zero_apply, euclideanBallDomain_definingFun,
      mvfderiv_shiftedNormSq_apply, ContinuousLinearEquiv.apply_symm_apply,
      real_inner_self_eq_norm_sq, hx] at happ
    have hpos : 0 < 2 * R ^ 2 := by positivity
    linarith
  · intro x _ w hw _
    exact hessian_shiftedNormSq_self_pos x₀ (R ^ 2) x hw

/-- **Euclidean balls of positive radius in dimension `≥ 2` admit a global strictly convex
foliation.** -/
theorem admitsStrictConvexFoliation_euclideanBallDomain
    (hdim : 2 ≤ Module.finrank ℝ E) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    AdmitsStrictConvexFoliation 𝓘(ℝ, E) (euclideanBallDomain x₀ R) :=
  (isStrictConvexBoundaryDomain_euclideanBallDomain hdim x₀ hR
    |>.admitsStrictConvexFoliation_euclidean)

/-- **Euclidean balls of positive radius in dimension `≥ 2` are simple Riemannian domains.** -/
theorem isSimpleRiemannianDomain_euclideanBallDomain
    (hdim : 2 ≤ Module.finrank ℝ E) (x₀ : E) {R : ℝ} (hR : 0 < R) :
    IsSimpleRiemannianDomain 𝓘(ℝ, E) (euclideanBallDomain x₀ R) :=
  (isStrictConvexBoundaryDomain_euclideanBallDomain hdim x₀ hR).isSimpleRiemannianDomain_of_convex
    (convex_ball x₀ R)

end EuclideanBallDomainFiniteDimensional

/-! ### Separating Witnesses on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)` -/

section Witnesses

private lemma not_isStrictConvexFoliationOn_neg_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] :
    ¬ IsStrictConvexFoliationOn 𝓘(ℝ, E) (Metric.closedBall (0 : E) 1)
      (fun x : E ↦ -‖x‖ ^ 2) := by
  intro h
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : TangentSpace 𝓘(ℝ, E) (0 : E) := (NormedSpace.fromTangentSpace (0 : E)).symm v₀
  have hv : v ≠ 0 := (NormedSpace.fromTangentSpace (0 : E)).symm.map_ne_zero_iff.mpr hv₀
  have hpos := h.hessian_pos (Metric.mem_closedBall_self zero_le_one) hv
  have hsmul : (fun x : E ↦ -‖x‖ ^ 2) = (-1 : ℝ) • (fun x : E ↦ ‖x‖ ^ 2) := by
    ext x
    simp
  have hneg : hessian 𝓘(ℝ, E) (fun x : E ↦ -‖x‖ ^ 2) 0 v v = -2 * ‖v₀‖ ^ 2 := by
    rw [hsmul, hessian_smul 𝓘(ℝ, E) (-1 : ℝ) (contDiff_norm_sq ℝ (E := E) (n := 2)).contMDiff,
      hessian_norm_sq_model_space]
    simp [v]
  have hv0_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  linarith

private lemma not_isStrictConvexFoliationOn_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] :
    ¬ IsStrictConvexFoliationOn 𝓘(ℝ, E) (Metric.closedBall (0 : E) 1)
      (fun _ : E ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : TangentSpace 𝓘(ℝ, E) (0 : E) := (NormedSpace.fromTangentSpace (0 : E)).symm v₀
  have hv : v ≠ 0 := (NormedSpace.fromTangentSpace (0 : E)).symm.map_ne_zero_iff.mpr hv₀
  have hpos := h.hessian_pos (Metric.mem_closedBall_self zero_le_one) hv
  simp at hpos

/-- Positive and negative `IsStrictConvexFoliationOn` witnesses on the closed unit disk in
`EuclideanSpace ℝ (Fin 2)`: `x ↦ ‖x‖ ^ 2` is a strictly convex foliation function, whereas
`x ↦ -‖x‖ ^ 2` and `x ↦ 0` are not. -/
theorem exists_isStrictConvexFoliationOn_and_not_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    IsStrictConvexFoliationOn 𝓘(ℝ, V) (Metric.closedBall (0 : V) 1) (fun x : V ↦ ‖x‖ ^ 2) ∧
      ¬ IsStrictConvexFoliationOn 𝓘(ℝ, V) (Metric.closedBall (0 : V) 1)
        (fun x : V ↦ -‖x‖ ^ 2) ∧
      ¬ IsStrictConvexFoliationOn 𝓘(ℝ, V) (Metric.closedBall (0 : V) 1)
        (fun _ : V ↦ (0 : ℝ)) :=
  ⟨isStrictConvexFoliationOn_norm_sq _, not_isStrictConvexFoliationOn_neg_norm_sq,
    not_isStrictConvexFoliationOn_zero⟩

/-- Positive and negative `IsStrictConvexFoliationOn` witnesses on the closed unit ball in
`EuclideanSpace ℝ (Fin 3)`: `x ↦ ‖x‖ ^ 2` is a strictly convex foliation function, whereas
`x ↦ -‖x‖ ^ 2` and `x ↦ 0` are not. -/
theorem exists_isStrictConvexFoliationOn_and_not_euclidean3 :
    let V := EuclideanSpace ℝ (Fin 3)
    IsStrictConvexFoliationOn 𝓘(ℝ, V) (Metric.closedBall (0 : V) 1) (fun x : V ↦ ‖x‖ ^ 2) ∧
      ¬ IsStrictConvexFoliationOn 𝓘(ℝ, V) (Metric.closedBall (0 : V) 1)
        (fun x : V ↦ -‖x‖ ^ 2) ∧
      ¬ IsStrictConvexFoliationOn 𝓘(ℝ, V) (Metric.closedBall (0 : V) 1)
        (fun _ : V ↦ (0 : ℝ)) :=
  ⟨isStrictConvexFoliationOn_norm_sq _, not_isStrictConvexFoliationOn_neg_norm_sq,
    not_isStrictConvexFoliationOn_zero⟩

/-- Active positive ball witnesses alongside the negative witness for the empty sublevel domain
`⟨∅, fun x ↦ ‖x‖ ^ 2 + 1⟩` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isStrictConvexBoundaryDomain_empty_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    let D₀ : RiemannianBoundaryDomain V := ⟨∅, fun x : V ↦ ‖x‖ ^ 2 + 1⟩
    IsStrictConvexBoundaryDomain 𝓘(ℝ, V) (euclideanBallDomain (0 : V) 1) ∧
      IsSimpleRiemannianDomain 𝓘(ℝ, V) (euclideanBallDomain (0 : V) 1) ∧
      ¬ IsStrictConvexBoundaryDomain 𝓘(ℝ, V) D₀ ∧
      ¬ IsSimpleRiemannianDomain 𝓘(ℝ, V) D₀ := by
  intro V D₀
  have hdim : 2 ≤ Module.finrank ℝ V := by
    simp [V]
  refine ⟨isStrictConvexBoundaryDomain_euclideanBallDomain hdim 0 zero_lt_one,
    isSimpleRiemannianDomain_euclideanBallDomain hdim 0 zero_lt_one, ?_, ?_⟩
  · intro h
    exact not_nonempty_empty h.interiorSet_nonempty
  · intro h
    exact not_nonempty_empty h.isStrictConvexBoundaryDomain.interiorSet_nonempty

end Witnesses

end PaperLib.Geometry.Integral.GeodesicXRayTransform
