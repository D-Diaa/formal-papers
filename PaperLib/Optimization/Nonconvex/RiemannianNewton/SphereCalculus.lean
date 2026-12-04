/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import PaperLib.Optimization.Nonconvex.RiemannianNewton.Basic
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Extrinsic Spherical Calculus and Second Fundamental Form on $S^n$

Reusable differential-geometric and variational foundations for smooth optimization on the round
unit $n$-sphere $S^n \subset E$:

1. **Orthogonal tangent and normal projectors (`PaperLib.Optimization.sphereTangentProj`,
   `PaperLib.Optimization.sphereNormalProj`)**: algebraic splitting, self-adjointness,
   idempotence, orthogonality, smoothness, and the matrix outer-product correspondence
   `PaperLib.EuclideanSpace.toEuclideanLin_one_sub_vecMulVec` on `EuclideanSpace ℝ n`.
2. **Spherical second fundamental form and geodesic optimality (`PaperLib.Optimization`)**:
   tangent-space dimension `PaperLib.Optimization.finrank_tangentSpace_sphere`, bilinear second
   fundamental form `PaperLib.Optimization.manifoldSecondFundamentalForm_sphere_eq`, and geodesic
   second-order necessary optimality conditions `PaperLib.Optimization.hessian_nonpos_of_isLocalMax`
   and `PaperLib.Optimization.hessian_nonneg_of_isLocalMin`.
3. **Extrinsic spherical gradient and Hessian calculus (`PaperLib.Optimization`)**: directional
   chain rule `PaperLib.Optimization.mvfderiv_comp_coe_sphere`, extrinsic Riemannian gradient
   `PaperLib.Optimization.coe_mgradient_sphere_eq_tangentProj`, critical-point characterization
   `PaperLib.Optimization.mgradient_sphere_eq_zero_iff`, scalar extrinsic Riemannian Hessian
   `PaperLib.Optimization.hessian_sphere_eq_extrinsic`, extrinsic Riemannian Hessian operator
   `PaperLib.Optimization.coe_mhessianOp_sphere_eq_extrinsic`, and quadratic-form specialization
   `PaperLib.Optimization.hessian_sphere_quadraticForm`.

## Main declarations

- **Projectors (`PaperLib.Optimization`, `PaperLib.EuclideanSpace`)**:
  `PaperLib.Optimization.sphereNormalProj`, `PaperLib.Optimization.sphereNormalProj_def`,
  `PaperLib.Optimization.sphereNormalProj_apply`, `PaperLib.Optimization.sphereTangentProj`,
  `PaperLib.Optimization.sphereTangentProj_def`, `PaperLib.Optimization.sphereTangentProj_apply`,
  `PaperLib.Optimization.sphereTangentProj_add_sphereNormalProj`,
  `PaperLib.Optimization.inner_sphereNormalProj_left`,
  `PaperLib.Optimization.inner_sphereTangentProj_left`,
  `PaperLib.Optimization.sphereTangentProj_self`, `PaperLib.Optimization.sphereNormalProj_self`,
  `PaperLib.Optimization.sphereTangentProj_comp_self`,
  `PaperLib.Optimization.sphereNormalProj_comp_self`,
  `PaperLib.Optimization.inner_sphereTangentProj_sphereNormalProj`,
  `PaperLib.Optimization.sphereTangentProj_eq_self_iff`,
  `PaperLib.Optimization.contDiff_sphereTangentProj`,
  `PaperLib.EuclideanSpace.toEuclideanLin_vecMulVec`,
  `PaperLib.EuclideanSpace.toEuclideanLin_one_sub_vecMulVec`.
- **Spherical geometry & geodesic optimality (`PaperLib.Optimization`)**:
  `PaperLib.Optimization.finrank_tangentSpace_sphere`,
  `PaperLib.Optimization.manifoldSecondFundamentalForm_sphere_eq`,
  `PaperLib.Optimization.hessian_nonpos_of_isLocalMax`,
  `PaperLib.Optimization.hessian_nonneg_of_isLocalMin`.
- **Extrinsic spherical calculus (`PaperLib.Optimization`)**:
  `PaperLib.Optimization.mvfderiv_comp_coe_sphere`,
  `PaperLib.Optimization.coe_mgradient_sphere_eq_tangentProj`,
  `PaperLib.Optimization.mgradient_sphere_eq_zero_iff`,
  `PaperLib.Optimization.hessian_sphere_eq_extrinsic`,
  `PaperLib.Optimization.coe_mhessianOp_sphere_eq_extrinsic`,
  `PaperLib.Optimization.hessian_sphere_quadraticForm`.
-/

public section

open Bundle CovariantDerivative Filter Manifold Metric Module Set TauCeti TauCeti.Manifold Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff Gradient InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Orthogonal Tangent and Normal Projectors on `E` -/

namespace PaperLib.Optimization

section SphereProjectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal normal projection `v ↦ inner ℝ x v • x` onto `ℝ • x`. -/
def sphereNormalProj (x : E) : E →L[ℝ] E :=
  (innerSL ℝ x).smulRight x

/-- Definitional expansion of `PaperLib.Optimization.sphereNormalProj`. -/
theorem sphereNormalProj_def (x : E) :
    sphereNormalProj x = (innerSL ℝ x).smulRight x := by
  unfold sphereNormalProj; rfl

/-- Evaluation of `PaperLib.Optimization.sphereNormalProj x` at a vector `v`. -/
@[simp]
theorem sphereNormalProj_apply (x v : E) :
    sphereNormalProj x v = inner ℝ x v • x := by
  unfold sphereNormalProj; rfl

/-- Orthogonal tangent projection `v ↦ v - inner ℝ x v • x` onto `(ℝ ∙ x)ᗮ`. -/
def sphereTangentProj (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - sphereNormalProj x

/-- Definitional expansion of `PaperLib.Optimization.sphereTangentProj`. -/
theorem sphereTangentProj_def (x : E) :
    sphereTangentProj x = ContinuousLinearMap.id ℝ E - sphereNormalProj x := by
  unfold sphereTangentProj; rfl

/-- Evaluation of `PaperLib.Optimization.sphereTangentProj x` at a vector `v`. -/
@[simp]
theorem sphereTangentProj_apply (x v : E) :
    sphereTangentProj x v = v - inner ℝ x v • x := by
  unfold sphereTangentProj sphereNormalProj; rfl

/-- Orthogonal decomposition of the identity: `sphereTangentProj x + sphereNormalProj x = id`. -/
@[simp]
theorem sphereTangentProj_add_sphereNormalProj (x : E) :
    sphereTangentProj x + sphereNormalProj x = ContinuousLinearMap.id ℝ E := by
  ext v
  simp

/-- Pointwise orthogonal decomposition `sphereTangentProj x v + sphereNormalProj x v = v`. -/
theorem sphereTangentProj_add_sphereNormalProj_apply (x v : E) :
    sphereTangentProj x v + sphereNormalProj x v = v := by
  simp

@[simp]
theorem sphereNormalProj_zero : sphereNormalProj (0 : E) = 0 := by
  ext v
  simp

@[simp]
theorem sphereTangentProj_zero : sphereTangentProj (0 : E) = ContinuousLinearMap.id ℝ E := by
  ext v
  simp

@[simp]
theorem sphereNormalProj_neg (x : E) : sphereNormalProj (-x) = sphereNormalProj x := by
  ext v
  simp

@[simp]
theorem sphereTangentProj_neg (x : E) : sphereTangentProj (-x) = sphereTangentProj x := by
  ext v
  simp

/-- Self-adjointness of `sphereNormalProj x` for every `x : E`. -/
theorem inner_sphereNormalProj_left (x u v : E) :
    inner ℝ (sphereNormalProj x u) v = inner ℝ u (sphereNormalProj x v) := by
  simp only [sphereNormalProj_apply, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u x, mul_comm]

/-- Symmetry of the underlying linear map of `sphereNormalProj x`. -/
theorem isSymmetric_sphereNormalProj (x : E) :
    (sphereNormalProj x).toLinearMap.IsSymmetric :=
  inner_sphereNormalProj_left x

/-- Self-adjointness of `sphereTangentProj x` for every `x : E`. -/
theorem inner_sphereTangentProj_left (x u v : E) :
    inner ℝ (sphereTangentProj x u) v = inner ℝ u (sphereTangentProj x v) := by
  simp only [sphereTangentProj_def, sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, inner_sub_right, inner_sphereNormalProj_left]

/-- Symmetry of the underlying linear map of `sphereTangentProj x`. -/
theorem isSymmetric_sphereTangentProj (x : E) :
    (sphereTangentProj x).toLinearMap.IsSymmetric :=
  inner_sphereTangentProj_left x

/-- For a unit vector `‖x‖ = 1`, `sphereTangentProj x x = 0`. -/
theorem sphereTangentProj_self {x : E} (hx : ‖x‖ = 1) :
    sphereTangentProj x x = 0 := by
  have hnorm2 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  simp [hnorm2]

/-- For a unit vector `‖x‖ = 1`, `sphereNormalProj x x = x`. -/
theorem sphereNormalProj_self {x : E} (hx : ‖x‖ = 1) :
    sphereNormalProj x x = x := by
  have hnorm2 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  simp [hnorm2]

/-- For a unit vector `‖x‖ = 1`, `sphereNormalProj x (sphereTangentProj x v) = 0`. -/
theorem sphereNormalProj_sphereTangentProj_apply {x : E} (hx : ‖x‖ = 1) (v : E) :
    sphereNormalProj x (sphereTangentProj x v) = 0 := by
  have hnorm2 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  simp [inner_sub_right, real_inner_smul_right, hnorm2]

/-- For a unit vector `‖x‖ = 1`, `(sphereNormalProj x).comp (sphereTangentProj x) = 0`. -/
@[simp]
theorem sphereNormalProj_comp_sphereTangentProj {x : E} (hx : ‖x‖ = 1) :
    (sphereNormalProj x).comp (sphereTangentProj x) = 0 :=
  ContinuousLinearMap.ext (sphereNormalProj_sphereTangentProj_apply hx)

/-- For a unit vector `‖x‖ = 1`, `sphereTangentProj x (sphereNormalProj x v) = 0`. -/
theorem sphereTangentProj_sphereNormalProj_apply {x : E} (hx : ‖x‖ = 1) (v : E) :
    sphereTangentProj x (sphereNormalProj x v) = 0 := by
  have hnorm2 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  simp [hnorm2]

/-- For a unit vector `‖x‖ = 1`, `(sphereTangentProj x).comp (sphereNormalProj x) = 0`. -/
@[simp]
theorem sphereTangentProj_comp_sphereNormalProj {x : E} (hx : ‖x‖ = 1) :
    (sphereTangentProj x).comp (sphereNormalProj x) = 0 :=
  ContinuousLinearMap.ext (sphereTangentProj_sphereNormalProj_apply hx)

/-- Idempotence of `sphereTangentProj x` on vectors when `‖x‖ = 1`. -/
theorem sphereTangentProj_sphereTangentProj_apply {x : E} (hx : ‖x‖ = 1) (v : E) :
    sphereTangentProj x (sphereTangentProj x v) = sphereTangentProj x v := by
  have hnorm2 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  simp [inner_sub_right, real_inner_smul_right, hnorm2]

/-- Idempotence `(sphereTangentProj x).comp (sphereTangentProj x) = sphereTangentProj x` when
`‖x‖ = 1`. -/
@[simp]
theorem sphereTangentProj_comp_self {x : E} (hx : ‖x‖ = 1) :
    (sphereTangentProj x).comp (sphereTangentProj x) = sphereTangentProj x :=
  ContinuousLinearMap.ext (sphereTangentProj_sphereTangentProj_apply hx)

/-- Idempotence of `sphereNormalProj x` on vectors when `‖x‖ = 1`. -/
theorem sphereNormalProj_sphereNormalProj_apply {x : E} (hx : ‖x‖ = 1) (v : E) :
    sphereNormalProj x (sphereNormalProj x v) = sphereNormalProj x v := by
  have hnorm2 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  simp [hnorm2]

/-- Idempotence `(sphereNormalProj x).comp (sphereNormalProj x) = sphereNormalProj x` when
`‖x‖ = 1`. -/
@[simp]
theorem sphereNormalProj_comp_self {x : E} (hx : ‖x‖ = 1) :
    (sphereNormalProj x).comp (sphereNormalProj x) = sphereNormalProj x :=
  ContinuousLinearMap.ext (sphereNormalProj_sphereNormalProj_apply hx)

/-- Orthogonality of tangent and normal projections when `‖x‖ = 1`. -/
theorem inner_sphereTangentProj_sphereNormalProj {x : E} (hx : ‖x‖ = 1) (u v : E) :
    inner ℝ (sphereTangentProj x u) (sphereNormalProj x v) = 0 := by
  rw [inner_sphereTangentProj_left, sphereTangentProj_sphereNormalProj_apply hx, inner_zero_right]

/-- Pythagorean norm splitting for `sphereTangentProj x` and `sphereNormalProj x` when `‖x‖ = 1`. -/
theorem norm_sq_eq_norm_sq_sphereTangentProj_add_sphereNormalProj
    {x : E} (hx : ‖x‖ = 1) (v : E) :
    ‖v‖ ^ 2 = ‖sphereTangentProj x v‖ ^ 2 + ‖sphereNormalProj x v‖ ^ 2 := by
  conv_lhs => rw [← sphereTangentProj_add_sphereNormalProj_apply x v]
  rw [norm_add_sq_real, inner_sphereTangentProj_sphereNormalProj hx v v]
  ring

/-- Non-expansiveness of `sphereTangentProj x` when `‖x‖ = 1`. -/
theorem norm_sphereTangentProj_le {x : E} (hx : ‖x‖ = 1) (v : E) :
    ‖sphereTangentProj x v‖ ≤ ‖v‖ := by
  have hpyth := norm_sq_eq_norm_sq_sphereTangentProj_add_sphereNormalProj hx v
  have hsq : ‖sphereTangentProj x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    linarith [sq_nonneg ‖sphereNormalProj x v‖]
  nlinarith [hsq, norm_nonneg (sphereTangentProj x v), norm_nonneg v]

/-- For `‖x‖ = 1`, `sphereTangentProj x v` is orthogonal to `x`. -/
theorem inner_self_sphereTangentProj {x : E} (hx : ‖x‖ = 1) (v : E) :
    inner ℝ x (sphereTangentProj x v) = 0 := by
  have hnorm2 : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  simp [inner_sub_right, real_inner_smul_right, hnorm2]

/-- For `‖x‖ = 1`, `sphereTangentProj x v` lies in `(ℝ ∙ x)ᗮ`. -/
theorem sphereTangentProj_mem_orthogonal {x : E} (hx : ‖x‖ = 1) (v : E) :
    sphereTangentProj x v ∈ (ℝ ∙ x)ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_self_sphereTangentProj hx v)

/-- For `‖x‖ = 1`, `sphereTangentProj x v = v` iff `inner ℝ x v = 0`. -/
theorem sphereTangentProj_eq_self_iff {x : E} (hx : ‖x‖ = 1) (v : E) :
    sphereTangentProj x v = v ↔ inner ℝ x v = 0 := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
  rw [sphereTangentProj_apply, sub_eq_self, smul_eq_zero, or_iff_left hx0]

/-- Characterization of the kernel of `sphereTangentProj x`. -/
theorem sphereTangentProj_eq_zero_iff (x v : E) :
    sphereTangentProj x v = 0 ↔ v = inner ℝ x v • x := by
  rw [sphereTangentProj_apply, sub_eq_zero]

/-- Smoothness (`C^ω`) of `x ↦ sphereNormalProj x` from `E` to `E →L[ℝ] E`. -/
theorem contDiff_sphereNormalProj :
    ContDiff ℝ ω (sphereNormalProj : E → E →L[ℝ] E) := by
  let B : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    LinearMap.mkContinuous₂
      { toFun := fun x ↦
          { toFun := fun y ↦ (innerSL ℝ x).smulRight y
            map_add' := fun y₁ y₂ ↦ by ext v; simp [smul_add]
            map_smul' := fun c y ↦ by ext v; simp [smul_smul, mul_comm] }
        map_add' := fun x₁ x₂ ↦ by ext y v; simp [add_smul]
        map_smul' := fun c x ↦ by ext y v; simp [smul_smul] }
      1 fun x y ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        change ‖inner ℝ x v • y‖ ≤ ‖x‖ * ‖y‖ * ‖v‖
        rw [norm_smul, Real.norm_eq_abs]
        calc |inner ℝ x v| * ‖y‖ ≤ (‖x‖ * ‖v‖) * ‖y‖ := by
              gcongr; exact abs_real_inner_le_norm x v
          _ = ‖x‖ * ‖y‖ * ‖v‖ := by ring
  have hcomp : (sphereNormalProj : E → E →L[ℝ] E) = fun x ↦ B x x := by
    ext x v
    rfl
  rw [hcomp]
  exact B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)

/-- Smoothness (`C^ω`) of `x ↦ sphereTangentProj x` from `E` to `E →L[ℝ] E`. -/
theorem contDiff_sphereTangentProj :
    ContDiff ℝ ω (sphereTangentProj : E → E →L[ℝ] E) := by
  have heq : (sphereTangentProj : E → E →L[ℝ] E) =
      fun x ↦ ContinuousLinearMap.id ℝ E - sphereNormalProj x := rfl
  rw [heq]
  exact contDiff_const.sub contDiff_sphereNormalProj

end SphereProjectors

end PaperLib.Optimization

/-! ### 2. Matrix Outer-Product Correspondence on `EuclideanSpace ℝ n` -/

namespace PaperLib.EuclideanSpace

section OuterProduct

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Pointwise action of `Matrix.toEuclideanLin (Matrix.vecMulVec x x)` equals
`PaperLib.Optimization.sphereNormalProj x`. -/
theorem toEuclideanLin_vecMulVec_apply (x v : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin (Matrix.vecMulVec x x) v =
      PaperLib.Optimization.sphereNormalProj x v := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, PaperLib.Optimization.sphereNormalProj_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `Matrix.toEuclideanLin (Matrix.vecMulVec x x)` equals the underlying linear map of
`PaperLib.Optimization.sphereNormalProj x`. -/
theorem toEuclideanLin_vecMulVec (x : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin (Matrix.vecMulVec x x) =
      (PaperLib.Optimization.sphereNormalProj x : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) :=
  LinearMap.ext (toEuclideanLin_vecMulVec_apply x)

/-- Pointwise action of `Matrix.toEuclideanLin (1 - Matrix.vecMulVec x x)` equals
`PaperLib.Optimization.sphereTangentProj x`. -/
theorem toEuclideanLin_one_sub_vecMulVec_apply (x v : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin (1 - Matrix.vecMulVec x x) v =
      PaperLib.Optimization.sphereTangentProj x v := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    PaperLib.Optimization.sphereTangentProj_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine congrArg (v i - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [Matrix.vecMulVec_apply]
  ring

/-- `Matrix.toEuclideanLin (1 - Matrix.vecMulVec x x)` equals the underlying linear map of
`PaperLib.Optimization.sphereTangentProj x`. -/
theorem toEuclideanLin_one_sub_vecMulVec (x : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin (1 - Matrix.vecMulVec x x) =
      (PaperLib.Optimization.sphereTangentProj x :
        EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) :=
  LinearMap.ext (toEuclideanLin_one_sub_vecMulVec_apply x)

end OuterProduct

end PaperLib.EuclideanSpace

/-! ### 3. Spherical Second Fundamental Form, Dimension, and Second-Order Optimality -/

namespace PaperLib.Optimization

section SphereGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- The tangent space `TangentSpace (𝓡 n) p` to the unit sphere of an `(n + 1)`-dimensional
inner product space has dimension `n`. -/
theorem finrank_tangentSpace_sphere (p : Metric.sphere (0 : E) 1) :
    Module.finrank ℝ (TangentSpace (𝓡 n) p) = n := by
  have hdim_pos : 0 < Module.finrank ℝ E := by
    rw [(Fact.out : Module.finrank ℝ E = n + 1)]
    exact Nat.succ_pos n
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos hdim_pos
  exact (TauCeti.sphereTangentEquiv (n := n) p).toLinearEquiv.finrank_eq.trans
    (Submodule.finrank_orthogonal_span_singleton (n := n) (ne_zero_of_mem_sphere one_ne_zero p))

private theorem manifoldSecondFundamentalForm_sphere_self [FiniteDimensional ℝ E]
    (p : Metric.sphere (0 : E) 1) (u : TangentSpace (𝓡 n) p) :
    manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, E) Subtype.val p u u =
      -(inner ℝ u u) • (NormedSpace.fromTangentSpace (p : E)).symm (p : E) := by
  set ι : Metric.sphere (0 : E) 1 → E := Subtype.val
  have hι : PaperLib.Geometry.Riemannian.IsIsometricImmersion (𝓡 n) 𝓘(ℝ, E) ω ι :=
    (isIsometricEmbedding_coe_sphere (E := E) (n := n)).isIsometricImmersion
  have hι2 : ContMDiff (𝓡 n) 𝓘(ℝ, E) 2 ι := contMDiff_coe_sphere
  let b : E := mvfderiv (𝓡 n) ι p u
  have hb_norm : inner ℝ b b = inner ℝ u u := hι.inner_mfderiv p u u
  let V : ∀ y : Metric.sphere (0 : E) 1, TangentSpace (𝓡 n) y :=
    fun y ↦ mgradient (𝓡 n) (fun z : Metric.sphere (0 : E) 1 ↦ inner ℝ b (z : E)) y
  have hV_smooth : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun y ↦ (⟨y, V y⟩ : TangentBundle (𝓡 n) (Metric.sphere (0 : E) 1))) :=
    contMDiff_mgradient (((innerSL ℝ b).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top)
  have hV_mdiff : MDiffAt (T% V) p := (hV_smooth p).mdifferentiableAt (by simp)
  have hVp : V p = u := by
    apply injective_mvfderiv_subtypeVal_sphere p
    change mvfderiv (𝓡 n) ι p (V p) = b
    rw [mvfderiv_coe_mgradient_inner_coe_sphere b p]
    have hbp : inner ℝ b (p : E) = 0 := by
      rw [real_inner_comm]
      exact inner_coe_mvfderiv_subtypeVal_sphere p u
    rw [hbp, zero_smul, sub_zero]
  have hV_coe : (fun y : Metric.sphere (0 : E) 1 ↦ mvfderiv (𝓡 n) ι y (V y)) =
      fun y : Metric.sphere (0 : E) 1 ↦ b - inner ℝ b (y : E) • (y : E) :=
    funext fun y ↦ mvfderiv_coe_mgradient_inner_coe_sphere b y
  have hι_mdiff : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) ι p :=
    (contMDiff_coe_sphere (n := n) (m := 1) p).mdifferentiableAt one_ne_zero
  have hderiv : mvfderiv (𝓡 n) (fun y : Metric.sphere (0 : E) 1 ↦ mvfderiv (𝓡 n) ι y (V y)) p u =
      -(inner ℝ u u) • (p : E) := by
    let g : E → E := fun x ↦ b - inner ℝ b x • x
    have hg_fd : HasFDerivAt g
        ((0 : E →L[ℝ] E) - (inner ℝ b (p : E) • ContinuousLinearMap.id ℝ E +
          (innerSL ℝ b).smulRight (p : E))) (p : E) :=
      (hasFDerivAt_const b (p : E)).sub
        ((innerSL ℝ b).hasFDerivAt.smul (hasFDerivAt_id (p : E)))
    have hcomp_g : (fun y : Metric.sphere (0 : E) 1 ↦ mvfderiv (𝓡 n) ι y (V y)) = g ∘ ι :=
      hV_coe
    rw [hcomp_g, mvfderiv_comp_apply p hg_fd.differentiableAt.mdifferentiableAt hι_mdiff,
      mvfderiv_eq_fderiv, hg_fd.fderiv]
    have hbp : inner ℝ b (p : E) = 0 := by
      rw [real_inner_comm]
      exact inner_coe_mvfderiv_subtypeVal_sphere p u
    simp only [ContinuousLinearMap.comp_apply, sub_apply, zero_apply, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    change 0 - (inner ℝ b (p : E) • b + inner ℝ b b • (p : E)) = -(inner ℝ u u) • (p : E)
    rw [hbp, zero_smul, zero_add, zero_sub, hb_norm, neg_smul]
  let a : TangentSpace 𝓘(ℝ, E) (p : E) :=
    (NormedSpace.fromTangentSpace (p : E)).symm (-(inner ℝ u u) • (p : E))
  have hamb : ambientCovDerivAlong (𝓡 n) 𝓘(ℝ, E) ι V p u = a := by
    apply (NormedSpace.fromTangentSpace (p : E)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ← hderiv]
    let e_N := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (ι p)
    have h1 := continuousLinearMapAt_ambientCovDerivAlong (hι2 p) hV_mdiff u
    have h2 := TangentBundle.continuousLinearMapAt_trivializationAt
      (E := E) (H := E) (I := 𝓘(ℝ, E)) (x₀ := ι p) (x := ι p) (by simp)
    have h4 : e_N.continuousLinearMapAt ℝ (ι p)
        (ambientCovDerivAlong (𝓡 n) 𝓘(ℝ, E) ι V p u) =
        mvfderiv (𝓡 n) (fun y : Metric.sphere (0 : E) 1 ↦ mvfderiv (𝓡 n) ι y (V y)) p u := by
      rw [h1]
      have hψ : extChartAt 𝓘(ℝ, E) (ι p) ∘ ι = ι := by
        ext y
        simp
      rw [hψ, christoffelMap_leviCivita_model_space, zero_apply, zero_apply, add_zero]
    have h5 : (e_N.continuousLinearMapAt ℝ (ι p) :
        TangentSpace 𝓘(ℝ, E) (ι p) → E) = NormedSpace.fromTangentSpace (ι p) := by
      ext z
      rw [h2]
      simp [mfderiv_id]
      rfl
    rwa [h5] at h4
  let K := LinearMap.range (mfderiv (𝓡 n) 𝓘(ℝ, E) ι p).toLinearMap
  have ha_orth : a ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro w ⟨v, rfl⟩
    change inner ℝ a ((mfderiv (𝓡 n) 𝓘(ℝ, E) ι p) v) = 0
    rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    simp only [a, ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_left, neg_mul]
    have hinner0 : inner ℝ (p : E) (mvfderiv (𝓡 n) ι p v) = 0 :=
      inner_coe_mvfderiv_subtypeVal_sphere p v
    change -(inner ℝ u u * inner ℝ (p : E) (mvfderiv (𝓡 n) ι p v)) = 0
    rw [hinner0, mul_zero, neg_zero]
  nth_rw 2 [← hVp]
  rw [manifoldSecondFundamentalForm_eq_of_section (hι2 p) hV_mdiff u, hamb,
    Submodule.starProjection_eq_self_iff.mpr ha_orth]
  simp [a, neg_smul, ι]

/-- **Extrinsic bilinear second fundamental form of the round unit sphere**:
for `p : Metric.sphere (0 : E) 1` and `u, v : TangentSpace (𝓡 n) p`, the bilinear second
fundamental form equals `-(inner ℝ u v) • (NormedSpace.fromTangentSpace (p : E)).symm (p : E)`. -/
theorem manifoldSecondFundamentalForm_sphere_eq [FiniteDimensional ℝ E]
    (p : Metric.sphere (0 : E) 1) (u v : TangentSpace (𝓡 n) p) :
    manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, E) Subtype.val p u v =
      -(inner ℝ u v) • (NormedSpace.fromTangentSpace (p : E)).symm (p : E) := by
  have hι2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) 2 (Subtype.val : Metric.sphere (0 : E) 1 → E) p :=
    contMDiff_coe_sphere.contMDiffAt
  let II := manifoldSecondFundamentalForm (𝓡 n) 𝓘(ℝ, E) Subtype.val p
  let N₀ : TangentSpace 𝓘(ℝ, E) (p : E) :=
    (NormedSpace.fromTangentSpace (p : E)).symm (p : E)
  have hpol : II (u + v) (u + v) = II u u + (2 : ℝ) • II u v + II v v := by
    dsimp only [II]
    rw [manifoldSecondFundamentalForm_add_left hι2, manifoldSecondFundamentalForm_add_right hι2,
      manifoldSecondFundamentalForm_add_right hι2,
      manifoldSecondFundamentalForm_symm hι2 v u, two_smul]
    abel
  have huu : II u u = -(inner ℝ u u) • N₀ := manifoldSecondFundamentalForm_sphere_self p u
  have hvv : II v v = -(inner ℝ v v) • N₀ := manifoldSecondFundamentalForm_sphere_self p v
  have huv : II (u + v) (u + v) = -(inner ℝ (u + v) (u + v)) • N₀ :=
    manifoldSecondFundamentalForm_sphere_self p (u + v)
  have htwo : (2 : ℝ) • II u v = (2 : ℝ) • (-(inner ℝ u v) • N₀) := by
    have hsub : (2 : ℝ) • II u v = II (u + v) (u + v) - II u u - II v v := by
      rw [hpol]
      abel
    rw [hsub, huv, huu, hvv]
    have hinner : inner ℝ (u + v) (u + v) =
        inner ℝ u u + 2 * inner ℝ u v + inner ℝ v v := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm v u]
      ring
    rw [hinner]
    module
  exact smul_right_injective (TangentSpace 𝓘(ℝ, E) (p : E)) two_ne_zero htwo

end SphereGeometry

section GeodesicOptimality

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Second-order necessary condition at a local maximum on a Riemannian manifold**:
if `f` is `C²` at `x` and `IsLocalMax f x`, then `hessian I f x v v ≤ 0` for all `v`. -/
theorem hessian_nonpos_of_isLocalMax {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hmax : IsLocalMax f x) (v : TangentSpace I x) :
    hessian I f x v v ≤ 0 := by
  rw [← PaperLib.Optimization.RiemannianNewton.deriv_deriv_comp_riemannianExp_smul_zero hf v]
  have hγ : ContinuousAt (fun t : ℝ ↦ riemannianExp I M x (t • v)) 0 :=
    (contMDiffAt_riemannianExp_smul_zero x v).continuousAt
  have h0 : riemannianExp I M x ((0 : ℝ) • v) = x := by simp
  have hγ_tend : Tendsto (fun t : ℝ ↦ riemannianExp I M x (t • v)) (𝓝 0) (𝓝 x) := by
    simpa [h0] using hγ.tendsto
  have hmax' : IsLocalMax (fun t : ℝ ↦ f (riemannianExp I M x (t • v))) 0 := by
    rw [IsLocalMax, IsMaxFilter]
    simpa only [h0] using hγ_tend.eventually hmax
  exact TauCeti.deriv_deriv_nonpos_of_isLocalMax
    (hf.continuousAt.comp_of_eq (f := fun t : ℝ ↦ riemannianExp I M x (t • v)) hγ h0) hmax'

/-- **Second-order necessary condition at a local minimum on a Riemannian manifold**:
if `f` is `C²` at `x` and `IsLocalMin f x`, then `0 ≤ hessian I f x v v` for all `v`. -/
theorem hessian_nonneg_of_isLocalMin {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (hmin : IsLocalMin f x) (v : TangentSpace I x) :
    0 ≤ hessian I f x v v := by
  rw [← PaperLib.Optimization.RiemannianNewton.deriv_deriv_comp_riemannianExp_smul_zero hf v]
  have hγ : ContinuousAt (fun t : ℝ ↦ riemannianExp I M x (t • v)) 0 :=
    (contMDiffAt_riemannianExp_smul_zero x v).continuousAt
  have h0 : riemannianExp I M x ((0 : ℝ) • v) = x := by simp
  have hγ_tend : Tendsto (fun t : ℝ ↦ riemannianExp I M x (t • v)) (𝓝 0) (𝓝 x) := by
    simpa [h0] using hγ.tendsto
  have hmin' : IsLocalMin (fun t : ℝ ↦ f (riemannianExp I M x (t • v))) 0 := by
    rw [IsLocalMin, IsMinFilter]
    simpa only [h0] using hγ_tend.eventually hmin
  exact TauCeti.deriv_deriv_nonneg_of_isLocalMin
    (hf.continuousAt.comp_of_eq (f := fun t : ℝ ↦ riemannianExp I M x (t • v)) hγ h0) hmin'

end GeodesicOptimality

end PaperLib.Optimization

/-! ### 4. Extrinsic Spherical Gradient and Hessian Calculus -/

namespace PaperLib.Optimization

section ExtrinsicSphereCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- Directional derivative of `F ∘ Subtype.val` on `Metric.sphere (0 : E) 1` via the ambient
Euclidean gradient. -/
theorem mvfderiv_comp_coe_sphere {F : E → ℝ} {p : Metric.sphere (0 : E) 1}
    (hF : DifferentiableAt ℝ F (p : E)) (v : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) (F ∘ Subtype.val) p v =
      inner ℝ (gradient F (p : E)) (mvfderiv (𝓡 n) Subtype.val p v) := by
  have hι : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) (Subtype.val : Metric.sphere (0 : E) 1 → E) p :=
    (contMDiff_coe_sphere (n := n) (m := 1) p).mdifferentiableAt one_ne_zero
  have hg : HasFDerivAt F (innerSL ℝ (gradient F (p : E))) (p : E) :=
    hasGradientAt_iff_hasFDerivAt.mp hF.hasGradientAt
  rw [mvfderiv_comp_apply p hF.mdifferentiableAt hι, mvfderiv_eq_fderiv, hg.fderiv]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rfl

/-- **Extrinsic Riemannian gradient on `S^n`**: for differentiable `F : E → ℝ` at `p`, the
ambient pushforward of `mgradient (𝓡 n) (F ∘ Subtype.val) p` equals
`sphereTangentProj (p : E) (gradient F (p : E))`. -/
theorem coe_mgradient_sphere_eq_tangentProj {F : E → ℝ} {p : Metric.sphere (0 : E) 1}
    (hF : DifferentiableAt ℝ F (p : E)) :
    mvfderiv (𝓡 n) Subtype.val p (mgradient (𝓡 n) (F ∘ Subtype.val) p) =
      sphereTangentProj (p : E) (gradient F (p : E)) := by
  have hp_norm : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  have hw_orth : sphereTangentProj (p : E) (gradient F (p : E)) ∈ (ℝ ∙ (p : E))ᗮ :=
    sphereTangentProj_mem_orthogonal hp_norm (gradient F (p : E))
  let u : TangentSpace (𝓡 n) p := (TauCeti.sphereTangentEquiv p).symm ⟨_, hw_orth⟩
  have hu : mvfderiv (𝓡 n) Subtype.val p u = sphereTangentProj (p : E) (gradient F (p : E)) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hgrad : mgradient (𝓡 n) (F ∘ Subtype.val) p = u := by
    refine (TauCeti.Manifold.eq_mgradient_iff.2 fun v ↦ ?_).symm
    rw [TauCeti.inner_tangentSpace_sphere, hu, mvfderiv_comp_coe_sphere hF v,
      sphereTangentProj_apply, inner_sub_left, real_inner_smul_left,
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, sub_zero]
  rw [hgrad, hu]

/-- Critical-point characterization on `S^n`: `mgradient (𝓡 n) (F ∘ Subtype.val) p = 0` iff
`gradient F (p : E) = inner ℝ (gradient F (p : E)) (p : E) • (p : E)`. -/
theorem mgradient_sphere_eq_zero_iff {F : E → ℝ} {p : Metric.sphere (0 : E) 1}
    (hF : DifferentiableAt ℝ F (p : E)) :
    mgradient (𝓡 n) (F ∘ Subtype.val) p = 0 ↔
      gradient F (p : E) = inner ℝ (gradient F (p : E)) (p : E) • (p : E) := by
  have hc := coe_mgradient_sphere_eq_tangentProj (n := n) hF
  rw [sphereTangentProj_apply, real_inner_comm] at hc
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, map_zero] at hc
    exact sub_eq_zero.mp hc.symm
  · apply injective_mvfderiv_subtypeVal_sphere p
    rw [hc, map_zero, ← h, sub_self]

/-- **Extrinsic scalar Riemannian Hessian on `S^n`**: for `ContDiffAt ℝ 2 F (p : E)`,
`hessian (𝓡 n) (F ∘ Subtype.val) p u v` equals
`inner ℝ (dι_p u) (gradHessian F p (dι_p v)) - inner ℝ u v * inner ℝ (gradient F p) p`. -/
theorem hessian_sphere_eq_extrinsic {F : E → ℝ} {p : Metric.sphere (0 : E) 1}
    (hF : ContDiffAt ℝ 2 F (p : E)) (u v : TangentSpace (𝓡 n) p) :
    TauCeti.Manifold.hessian (𝓡 n) (F ∘ Subtype.val) p u v =
      inner ℝ (mvfderiv (𝓡 n) Subtype.val p u)
        (Optimization.gradHessian F (p : E) (mvfderiv (𝓡 n) Subtype.val p v)) -
        inner ℝ u v * inner ℝ (gradient F (p : E)) (p : E) := by
  have hι : PaperLib.Geometry.Riemannian.IsIsometricImmersion (𝓡 n) 𝓘(ℝ, E) 2
      (Subtype.val : Metric.sphere (0 : E) 1 → E) :=
    (isIsometricEmbedding_coe_sphere (E := E) (n := n)).isIsometricImmersion.of_le (by simp)
  have hF_m : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 F (p : E) := contMDiffAt_iff_contDiffAt.mpr hF
  rw [TauCeti.Manifold.hessian_comp_isIsometricImmersion hι hF_m u v,
    PaperLib.Optimization.manifoldSecondFundamentalForm_sphere_eq p u v]
  have hgrad_diff : DifferentiableAt ℝ (gradient F) (p : E) :=
    _root_.Optimization.differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
      ((hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have hhess_amb :
      TauCeti.Manifold.hessian 𝓘(ℝ, E) F (p : E)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) Subtype.val p u) (mfderiv (𝓡 n) 𝓘(ℝ, E) Subtype.val p v) =
      inner ℝ (mvfderiv (𝓡 n) Subtype.val p u)
        (Optimization.gradHessian F (p : E) (mvfderiv (𝓡 n) Subtype.val p v)) := by
    rw [← PaperLib.Optimization.RiemannianNewton.inner_mhessianOp,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace,
      PaperLib.Optimization.RiemannianNewton.mhessianOp_model_space_apply hgrad_diff]
    change inner ℝ (Optimization.gradHessian F (p : E) (mvfderiv (𝓡 n) Subtype.val p u))
        (mvfderiv (𝓡 n) Subtype.val p v) =
      inner ℝ (mvfderiv (𝓡 n) Subtype.val p u)
        (Optimization.gradHessian F (p : E) (mvfderiv (𝓡 n) Subtype.val p v))
    exact Optimization.isSymmetric_gradHessian hF le_rfl _ _
  have hnorm_amb :
      inner ℝ (mgradient 𝓘(ℝ, E) F (p : E))
        (-(inner ℝ u v) • (NormedSpace.fromTangentSpace (p : E)).symm (p : E)) =
      -(inner ℝ u v * inner ℝ (gradient F (p : E)) (p : E)) := by
    rw [inner_smul_right, TauCeti.Manifold.inner_tangentSpace_vectorSpace,
      ContinuousLinearEquiv.apply_symm_apply, TauCeti.Manifold.mgradient_eq_gradient]
    change -(inner ℝ u v) * inner ℝ (gradient F (p : E)) (p : E) =
      -(inner ℝ u v * inner ℝ (gradient F (p : E)) (p : E))
    ring
  rw [hhess_amb, hnorm_amb, sub_eq_add_neg]

/-- **Extrinsic Riemannian Hessian linear operator on `S^n`**:
`mvfderiv (𝓡 n) Subtype.val p (mhessianOp (𝓡 n) (F ∘ Subtype.val) p u)` equals
`sphereTangentProj (p : E) (gradHessian F p (dι_p u) - inner ℝ (gradient F p) p • dι_p u)`. -/
theorem coe_mhessianOp_sphere_eq_extrinsic {F : E → ℝ} {p : Metric.sphere (0 : E) 1}
    (hF : ContDiffAt ℝ 2 F (p : E)) (u : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) Subtype.val p
        (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 n) (F ∘ Subtype.val) p u) =
      sphereTangentProj (p : E)
        (Optimization.gradHessian F (p : E) (mvfderiv (𝓡 n) Subtype.val p u) -
          inner ℝ (gradient F (p : E)) (p : E) • mvfderiv (𝓡 n) Subtype.val p u) := by
  have hp_norm : ‖(p : E)‖ = 1 := norm_eq_of_mem_sphere p
  let w : E :=
    Optimization.gradHessian F (p : E) (mvfderiv (𝓡 n) Subtype.val p u) -
      inner ℝ (gradient F (p : E)) (p : E) • mvfderiv (𝓡 n) Subtype.val p u
  have hw_orth : sphereTangentProj (p : E) w ∈ (ℝ ∙ (p : E))ᗮ :=
    sphereTangentProj_mem_orthogonal hp_norm w
  let z : TangentSpace (𝓡 n) p := (TauCeti.sphereTangentEquiv p).symm ⟨_, hw_orth⟩
  have hz : mvfderiv (𝓡 n) Subtype.val p z = sphereTangentProj (p : E) w := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hop :
      PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 n) (F ∘ Subtype.val) p u = z := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [PaperLib.Optimization.RiemannianNewton.inner_mhessianOp,
      hessian_sphere_eq_extrinsic hF u v,
      TauCeti.inner_tangentSpace_sphere p z v, hz, sphereTangentProj_apply, inner_sub_left,
      real_inner_smul_left, TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero, sub_zero]
    dsimp only [w]
    have hsymm :
        inner ℝ (mvfderiv (𝓡 n) Subtype.val p u)
            (Optimization.gradHessian F (p : E) (mvfderiv (𝓡 n) Subtype.val p v)) =
          inner ℝ (Optimization.gradHessian F (p : E) (mvfderiv (𝓡 n) Subtype.val p u))
            (mvfderiv (𝓡 n) Subtype.val p v) :=
      (Optimization.isSymmetric_gradHessian hF le_rfl _ _).symm
    rw [inner_sub_left, real_inner_smul_left, ← TauCeti.inner_tangentSpace_sphere, hsymm,
      mul_comm (inner ℝ u v)]
  rw [hop, hz]

/-- Extrinsic gradient and Hessian of a quadratic form `F x = (1 / 2) * inner ℝ x (A x)` for a
self-adjoint continuous linear operator `A : E →L[ℝ] E` on `S^n`. -/
theorem hessian_sphere_quadraticForm (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (p : Metric.sphere (0 : E) 1) (u v : TangentSpace (𝓡 n) p) :
    let F : E → ℝ := fun x ↦ (1 / 2 : ℝ) * inner ℝ x (A x)
    mvfderiv (𝓡 n) Subtype.val p (mgradient (𝓡 n) (F ∘ Subtype.val) p) =
        sphereTangentProj (p : E) (A (p : E)) ∧
      TauCeti.Manifold.hessian (𝓡 n) (F ∘ Subtype.val) p u v =
        inner ℝ (mvfderiv (𝓡 n) Subtype.val p u) (A (mvfderiv (𝓡 n) Subtype.val p v)) -
          inner ℝ (p : E) (A (p : E)) * inner ℝ u v := by
  intro F
  have hgrad : ∀ x : E, gradient F x = A x := by
    intro x
    have hd : HasFDerivAt F
        (((1 / 2 : ℝ) • (fderivInnerCLM ℝ (x, A x) ∘SL
          (ContinuousLinearMap.id ℝ E).prod A))) x :=
      ((hasFDerivAt_id x).inner ℝ A.hasFDerivAt).const_mul (1 / 2 : ℝ)
    have hgf : HasFDerivAt F (innerSL ℝ (A x)) x := by
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul, innerSL_apply_apply]
      have hxy : inner ℝ x (A y) = inner ℝ (A x) y := (hA x y).symm
      rw [hxy, real_inner_comm y (A x)]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hgf).gradient
  have hhess : Optimization.gradHessian F (p : E) = A := by
    rw [Optimization.gradHessian_def, funext hgrad]
    exact A.hasFDerivAt.fderiv
  have hF_cd : ContDiffAt ℝ 2 F (p : E) :=
    (contDiff_const.mul (contDiff_id.inner ℝ A.contDiff)).contDiffAt
  refine ⟨?_, ?_⟩
  · rw [coe_mgradient_sphere_eq_tangentProj (hF_cd.differentiableAt (by norm_num)), hgrad]
  · rw [hessian_sphere_eq_extrinsic hF_cd u v, hhess, hgrad]
    rw [real_inner_comm (A (p : E)) (p : E)]
    ring

end ExtrinsicSphereCalculus

/-! ### 5. Concrete Projection and Extrinsic Calculus Witnesses -/

section Witnesses

/-- Concrete projection witness on `S¹ ⊂ EuclideanSpace ℝ (Fin 2)`, verifying `sphereTangentProj`,
`sphereNormalProj`, orthogonality, and the matrix outer-product identity
`Matrix.toEuclideanLin (1 - Matrix.vecMulVec x x) = sphereTangentProj x`. -/
private theorem sphereCalculus_fin2_projection_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin 2) := x₀ + (2 : ℝ) • v₁
    ‖x₀‖ = 1 ∧
      sphereNormalProj x₀ v = x₀ ∧
      sphereTangentProj x₀ v = (2 : ℝ) • v₁ ∧
      inner ℝ (sphereTangentProj x₀ v) (sphereNormalProj x₀ v) = 0 ∧
      Matrix.toEuclideanLin (1 - Matrix.vecMulVec x₀ x₀) =
        (sphereTangentProj x₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  intro x₀ v₁ v
  have hx₀ : ‖x₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have hinner01 : inner ℝ x₀ v₁ = 0 := by
    simpa [x₀, v₁] using
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)
  have hinner0v : inner ℝ x₀ v = 1 := by
    simp only [v, inner_add_right, real_inner_smul_right, hinner01, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, hx₀, one_pow]
  have hnorm : sphereNormalProj x₀ v = x₀ := by
    rw [sphereNormalProj_apply, hinner0v, one_smul]
  have htan : sphereTangentProj x₀ v = (2 : ℝ) • v₁ := by
    rw [sphereTangentProj_apply, hinner0v, one_smul]
    simp [v]
  refine ⟨hx₀, hnorm, htan, inner_sphereTangentProj_sphereNormalProj hx₀ v v,
    PaperLib.EuclideanSpace.toEuclideanLin_one_sub_vecMulVec x₀⟩

/-- Concrete extrinsic calculus witness on `S² ⊂ EuclideanSpace ℝ (Fin 3)` for the anisotropic
quadratic form `F x = (1 / 2 : ℝ) * (x 0 ^ 2 + 2 * x 1 ^ 2 + 3 * x 2 ^ 2)` at `p₀ = e₀`:
verifying criticality, the second fundamental form, positive-definite extrinsic Hessian,
and bijectivity of `mhessianOp`. -/
private theorem sphereCalculus_fin3_extrinsic_witness :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1, 2, 3]) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 / 2 : ℝ) * inner ℝ x (A x)
    let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), mem_sphere_zero_iff_norm.mpr
        ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0)⟩
    mgradient (𝓡 2) (F ∘ Subtype.val) p₀ = 0 ∧
      Function.Bijective
        (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 2) (F ∘ Subtype.val) p₀) ∧
      (∀ u : TangentSpace (𝓡 2) p₀,
        TauCeti.Manifold.manifoldSecondFundamentalForm (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            Subtype.val p₀ u u =
          -(inner ℝ u u) • (NormedSpace.fromTangentSpace (p₀ : EuclideanSpace ℝ (Fin 3))).symm
            (p₀ : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ u : TangentSpace (𝓡 2) p₀, u ≠ 0 →
        0 < TauCeti.Manifold.hessian (𝓡 2) (F ∘ Subtype.val) p₀ u u) := by
  intro _ A F p₀
  have hA_symm : A.toLinearMap.IsSymmetric := by
    intro x y
    simp only [A, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      ContinuousLinearMap.coe_coe, Matrix.toEuclideanCLM_apply_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue]
    norm_num
    ring
  have hAp₀ : A (p₀ : EuclideanSpace ℝ (Fin 3)) = (p₀ : EuclideanSpace ℝ (Fin 3)) := by
    ext i
    fin_cases i <;>
      simp [A, p₀]
  have hgrad_F : ∀ x : EuclideanSpace ℝ (Fin 3), gradient F x = A x := by
    intro x
    have hd : HasFDerivAt F
        (((1 / 2 : ℝ) • (fderivInnerCLM ℝ (x, A x) ∘SL
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod A))) x :=
      ((hasFDerivAt_id x).inner ℝ A.hasFDerivAt).const_mul (1 / 2 : ℝ)
    have hgf : HasFDerivAt F (innerSL ℝ (A x)) x := by
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul, innerSL_apply_apply]
      have hxy : inner ℝ x (A y) = inner ℝ (A x) y := (hA_symm x y).symm
      rw [hxy, real_inner_comm y (A x)]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hgf).gradient
  have hgrad_p₀ :
      gradient F (p₀ : EuclideanSpace ℝ (Fin 3)) = (p₀ : EuclideanSpace ℝ (Fin 3)) := by
    rw [hgrad_F, hAp₀]
  have hF_cd : ContDiffAt ℝ 2 F (p₀ : EuclideanSpace ℝ (Fin 3)) :=
    (contDiff_const.mul (contDiff_id.inner ℝ A.contDiff)).contDiffAt
  have hcrit : mgradient (𝓡 2) (F ∘ Subtype.val) p₀ = 0 := by
    rw [mgradient_sphere_eq_zero_iff (hF_cd.differentiableAt (by norm_num)), hgrad_p₀]
    have h1 : inner ℝ (p₀ : EuclideanSpace ℝ (Fin 3)) (p₀ : EuclideanSpace ℝ (Fin 3)) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p₀, one_pow]
    rw [h1, one_smul]
  have hpos : ∀ u : TangentSpace (𝓡 2) p₀, u ≠ 0 →
      0 < TauCeti.Manifold.hessian (𝓡 2) (F ∘ Subtype.val) p₀ u u := by
    intro u hu0
    have hquad := (hessian_sphere_quadraticForm A hA_symm p₀ u u).2
    have hp_inner1 :
        inner ℝ (p₀ : EuclideanSpace ℝ (Fin 3)) (A (p₀ : EuclideanSpace ℝ (Fin 3))) = 1 := by
      rw [hAp₀, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p₀, one_pow]
    rw [hp_inner1, one_mul, TauCeti.inner_tangentSpace_sphere p₀ u u] at hquad
    let w : EuclideanSpace ℝ (Fin 3) := mvfderiv (𝓡 2) Subtype.val p₀ u
    have hw_orth : inner ℝ (p₀ : EuclideanSpace ℝ (Fin 3)) w = 0 :=
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere p₀ u
    have hw0 : w 0 = 0 := by
      simpa [p₀, EuclideanSpace.inner_single_left] using hw_orth
    have hw_ne : w ≠ 0 := fun h ↦ hu0
      (injective_mvfderiv_subtypeVal_sphere p₀ (h.trans (map_zero _).symm))
    have hinner_diff : inner ℝ w (A w) - inner ℝ w w = w 1 ^ 2 + 2 * w 2 ^ 2 := by
      simp only [A, w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
        Fin.isValue, hw0]
      norm_num
      ring
    rw [hquad, hinner_diff]
    by_cases hw1 : w 1 = 0
    · have hw2 : w 2 ≠ 0 := by
        intro h2
        apply hw_ne
        ext i
        fin_cases i <;> simp [hw0, hw1, h2]
      have hsq2 : 0 < w 2 ^ 2 := sq_pos_of_ne_zero hw2
      linarith [sq_nonneg (w 1)]
    · have hsq1 : 0 < w 1 ^ 2 := sq_pos_of_ne_zero hw1
      linarith [sq_nonneg (w 2)]
  have hinj : Function.Injective
      (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 2) (F ∘ Subtype.val) p₀) :=
    PaperLib.Optimization.RiemannianNewton.injective_mhessianOp_of_pos_hessian hpos
  have hbij : Function.Bijective
      (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 2) (F ∘ Subtype.val) p₀) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp
      (show Function.Injective
        (PaperLib.Optimization.RiemannianNewton.mhessianOp (𝓡 2)
          (F ∘ Subtype.val) p₀).toLinearMap from
        hinj)⟩
  exact ⟨hcrit, hbij,
    fun u ↦ PaperLib.Optimization.manifoldSecondFundamentalForm_sphere_eq p₀ u u, hpos⟩

end Witnesses

end PaperLib.Optimization

end
