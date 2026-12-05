module

public import PaperLib.Geometry.DifferentialGeometry.MeanCurvature
public import PaperLib.Geometry.Riemannian.EuclideanPerturbedSurface
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import PaperLib.Geometry.GeometricFlowsMinMax.HawkingMass
import PaperLib.Geometry.Riemannian.SphereMoments
import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

/-!
# Curvature, Willmore Functionals, and `L²` Projections on Perturbed Surfaces

Extrinsic differential geometry and `L²` projection theory for immersed surfaces `f : 𝕊² → ℝ³`
equipped with the pullback metric `f^* g` of an ambient Riemannian metric field `g : ℝ³ → M₃(ℝ)`:
inner unit normal, horizontal plane unit normal, equatorial inner conormal, second fundamental
form, mean curvature, traceless second fundamental form, pullback gradient and Laplace–Beltrami
operator, Willmore operator and upper-hemisphere Willmore energy, horizontal plane second
fundamental form, `L²(𝕊²₊, f^* g)` Gram-matrix orthogonal projections, and round-hemisphere
coordinate moments. Standard Lean axioms only.

## Main declarations

- **Normals, curvature & Willmore (`CurvatureAndWillmore`)**: `innerNormal`, `planeNormal`,
  `boundaryTangentVec`, `innerConormalRefVec`, `innerConormal`, `secondFundamentalFormMatrix`,
  `meanCurvature`, `tracelessSFFNormSq`, `pullbackGrad`, `pullbackLaplacian`, `willmoreOperator`,
  `willmoreEnergy`, `planeSecondFundamentalForm`.
- **`L²` projections & moments (`L2Projections`)**: `l2Inner`, `l2Norm`, `projHPerp`, `gramMatrix`,
  `gramProj`, `gramProjPerp`, `l2Inner_self_projHPerp`, `gramProj_mem_basis`,
  `gramProjPerp_comp_projHPerp`, `l2Inner_roundSphere_coord_sq`, `l2Inner_roundSphere_const_coord`.
-/

public section

noncomputable section

open Bundle Metric Set Topology MeasureTheory Filter
open scoped RealInnerProductSpace Manifold Matrix

namespace PerturbedSurface

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private theorem matrix_inv_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (mul_one 1)

/-! ### 1. Normals, second fundamental form, mean curvature, Laplacian, and Willmore functionals -/

section CurvatureAndWillmore

private theorem cross3_ne_zero_of_linearIndependent {v w : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![v, w]) : cross3 v w ≠ 0 := by
  intro h0
  have hsq : ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫ ^ 2 = 0 := by
    rw [← norm_sq_cross3, h0, norm_zero, zero_pow two_ne_zero]
  set z := ⟪v, w⟫ • v - (‖v‖ ^ 2) • w
  have hz_sq : ‖z‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪⟪v, w⟫ • v - (‖v‖ ^ 2) • w, ⟪v, w⟫ • v - (‖v‖ ^ 2) • w⟫ = 0
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simp only [real_inner_comm v w]
    linear_combination (‖v‖ ^ 2) * hsq
  have hsum : ∑ i : Fin 2, (![⟪v, w⟫, -(‖v‖ ^ 2)] i) • (![v, w] i) = 0 := by
    rw [Fin.sum_univ_two]
    simpa [z, sub_eq_add_neg] using norm_eq_zero.mp (sq_eq_zero_iff.mp hz_sq)
  have h1 := Fintype.linearIndependent_iff.mp hli ![⟪v, w⟫, -(‖v‖ ^ 2)] hsum 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero, sq_eq_zero_iff,
    norm_eq_zero] at h1
  exact (by simpa using hli.ne_zero 0 : v ≠ 0) h1

private theorem metricNorm_inv_smul_eq_one {g : MetricField3} {y w : EuclideanSpace ℝ (Fin 3)}
    (hpos : (g y).PosDef) (hw : w ≠ 0) (s : ℝ) (hs : s ^ 2 = 1) :
    let n₀ := WithLp.toLp 2 ((g y)⁻¹.mulVec w.ofLp)
    metricNorm g y ((s * (metricNorm g y n₀)⁻¹) • n₀) = 1 := by
  dsimp only; set n₀ := WithLp.toLp 2 ((g y)⁻¹.mulVec w.ofLp)
  have hn0 : n₀ ≠ 0 := fun h ↦ hw <| WithLp.ofLp_injective 2 <| by
    have h1 : (g y)⁻¹.mulVec w.ofLp = 0 := by simpa [n₀] using congrArg WithLp.ofLp h
    have h2 : (g y).mulVec ((g y)⁻¹.mulVec w.ofLp) = 0 := by rw [h1, Matrix.mulVec_zero]
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hpos.det_pos.ne'.isUnit,
      Matrix.one_mulVec] at h2
  have hne : metricNorm g y n₀ ≠ 0 := (metricNorm_pos hpos hn0).ne'
  rw [metricNorm_apply, metricInner_smul_left, metricInner_smul_right,
    ← Real.sq_sqrt (metricInner_self_nonneg hpos n₀), ← metricNorm_apply]
  have h1 : s * (metricNorm g y n₀)⁻¹ * (s * (metricNorm g y n₀)⁻¹ * metricNorm g y n₀ ^ 2) =
      s ^ 2 * ((metricNorm g y n₀)⁻¹ * metricNorm g y n₀) ^ 2 := by ring
  rw [h1, hs, inv_mul_cancel₀ hne, one_pow, mul_one, Real.sqrt_one]

/-- The `g`-unit inner normal `ν̃` to `f(𝕊²)` oriented opposite to `(g⁻¹)(df e₀ × df e₁)`. -/
def innerNormal (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) (ω : Sphere2) :
    EuclideanSpace ℝ (Fin 3) :=
  let w := cross3 (sphereDiff f ω (posOrientedSphereONB ω 0))
    (sphereDiff f ω (posOrientedSphereONB ω 1))
  let n₀ := WithLp.toLp 2 ((g (f ω))⁻¹.mulVec w.ofLp)
  (-(metricNorm g (f ω) n₀)⁻¹) • n₀

/-- Explicit formula for `PerturbedSurface.innerNormal`. -/
theorem innerNormal_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    innerNormal f g = fun ω ↦
      let w := cross3 (sphereDiff f ω (posOrientedSphereONB ω 0))
        (sphereDiff f ω (posOrientedSphereONB ω 1))
      let n₀ := WithLp.toLp 2 ((g (f ω))⁻¹.mulVec w.ofLp)
      (-(metricNorm g (f ω) n₀)⁻¹) • n₀ := by rfl

/-- Pointwise evaluation of `PerturbedSurface.innerNormal`. -/
@[simp] theorem innerNormal_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) : innerNormal f g ω =
      let w := cross3 (sphereDiff f ω (posOrientedSphereONB ω 0))
        (sphereDiff f ω (posOrientedSphereONB ω 1))
      let n₀ := WithLp.toLp 2 ((g (f ω))⁻¹.mulVec w.ofLp)
      (-(metricNorm g (f ω) n₀)⁻¹) • n₀ := by rfl

/-- On the round Euclidean sphere, the inner normal is `ν̃(ω) = -ω`. -/
theorem innerNormal_roundSphereInclusion_euclidean (ω : Sphere2) :
    innerNormal roundSphereInclusion euclideanMetric ω = -(ω : EuclideanSpace ℝ (Fin 3)) := by
  rw [innerNormal_apply]; dsimp only
  rw [sphereDiff_roundSphereInclusion, sphereDiff_roundSphereInclusion,
    cross3_posOrientedSphereONB, euclideanMetric_apply, matrix_inv_one, Matrix.one_mulVec,
    WithLp.toLp_ofLp, metricNorm_euclidean, mem_sphere_zero_iff_norm.mp ω.2, inv_one, neg_smul,
    one_smul]

/-- The inner normal `ν̃` is `g`-orthogonal to every tangent vector `df_ω(v)`. -/
theorem metricInner_innerNormal_sphereDiff {f : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {g : MetricField3} {ω : Sphere2} (hpos : (g (f ω)).PosDef) (hsym : (g (f ω)).IsSymm)
    (v : TangentSpace (𝓡 2) ω) :
    metricInner g (f ω) (innerNormal f g ω) (sphereDiff f ω v) = 0 := by
  rw [innerNormal_apply]; dsimp only
  set w := cross3 (sphereDiff f ω (posOrientedSphereONB ω 0))
    (sphereDiff f ω (posOrientedSphereONB ω 1))
  rw [metricInner_smul_left, metricInner_comm hsym, metricInner_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hpos.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hrepr : v = ⟪posOrientedSphereONB ω 0, v⟫ • posOrientedSphereONB ω 0 +
      ⟪posOrientedSphereONB ω 1, v⟫ • posOrientedSphereONB ω 1 := by
    simpa [Fin.sum_univ_two] using ((posOrientedSphereONB ω).sum_repr' v).symm
  have hdot : dotProduct (sphereDiff f ω v).ofLp w.ofLp = ⟪sphereDiff f ω v, w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [hdot, hrepr, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_cross3_left, inner_cross3_right]; ring

/-- At any immersion point where `g(f(ω))` is positive definite, `ν̃` has `g`-unit norm. -/
theorem metricNorm_innerNormal_eq_one {f : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {g : MetricField3} {ω : Sphere2} (hinj : Function.Injective (sphereDiff f ω))
    (hpos : (g (f ω)).PosDef) : metricNorm g (f ω) (innerNormal f g ω) = 1 := by
  rw [innerNormal_apply]
  have hli_onb : LinearIndependent ℝ ![posOrientedSphereONB ω 0, posOrientedSphereONB ω 1] := by
    convert (posOrientedSphereONB ω).orthonormal.linearIndependent using 1
    ext i; fin_cases i <;> rfl
  have hli : LinearIndependent ℝ ![sphereDiff f ω (posOrientedSphereONB ω 0),
      sphereDiff f ω (posOrientedSphereONB ω 1)] := by
    convert hli_onb.map' (sphereDiff f ω).toLinearMap (LinearMap.ker_eq_bot.mpr hinj) using 1
    ext i; fin_cases i <;> rfl
  simpa [neg_one_mul] using
    metricNorm_inv_smul_eq_one hpos (cross3_ne_zero_of_linearIndependent hli) (-1) (by norm_num)

/-- The `g`-unit normal `ν̃_{ℝ²}(y)` to `ℝ² × {0}` pointing in the `+e₃` half-space. -/
def planeNormal (g : MetricField3) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let n₀ := WithLp.toLp 2 ((g y)⁻¹.mulVec (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp)
  (metricNorm g y n₀)⁻¹ • n₀

/-- Explicit formula for `PerturbedSurface.planeNormal`. -/
theorem planeNormal_def (g : MetricField3) :
    planeNormal g = fun y ↦
      let n₀ := WithLp.toLp 2 ((g y)⁻¹.mulVec (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp)
      (metricNorm g y n₀)⁻¹ • n₀ := by rfl

/-- Pointwise evaluation of `PerturbedSurface.planeNormal`. -/
@[simp] theorem planeNormal_apply (g : MetricField3) (y : EuclideanSpace ℝ (Fin 3)) :
    planeNormal g y =
      let n₀ := WithLp.toLp 2 ((g y)⁻¹.mulVec (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp)
      (metricNorm g y n₀)⁻¹ • n₀ := by rfl

/-- For the Euclidean metric, the plane unit normal is `e₃`. -/
theorem planeNormal_euclidean (y : EuclideanSpace ℝ (Fin 3)) :
    planeNormal euclideanMetric y = EuclideanSpace.single 2 1 := by
  rw [planeNormal_apply]; dsimp only
  rw [euclideanMetric_apply, matrix_inv_one, Matrix.one_mulVec, WithLp.toLp_ofLp,
    metricNorm_euclidean, PiLp.norm_single]; simp

private theorem metricInner_planeNormal_single {g : MetricField3} {y : EuclideanSpace ℝ (Fin 3)}
    (hsym : (g y).IsSymm) (hpos : (g y).PosDef) {i : Fin 3} (hi : i ≠ 2) :
    metricInner g y (planeNormal g y) (EuclideanSpace.single i 1) = 0 := by
  rw [planeNormal_apply]; dsimp only
  rw [metricInner_smul_left, metricInner_comm hsym, metricInner_apply, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hpos.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hdot : dotProduct (EuclideanSpace.single i (1 : ℝ)).ofLp
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp = 0 := by
    fin_cases i
    · simp [dotProduct, PiLp.single_apply]
    · simp [dotProduct, PiLp.single_apply]
    · exact absurd rfl hi
  rw [hdot, mul_zero]

/-- `planeNormal g y` is `g(y)`-orthogonal to `e₁`. -/
theorem metricInner_planeNormal_e0 {g : MetricField3} {y : EuclideanSpace ℝ (Fin 3)}
    (hsym : (g y).IsSymm) (hpos : (g y).PosDef) :
    metricInner g y (planeNormal g y) (EuclideanSpace.single 0 1) = 0 :=
  metricInner_planeNormal_single hsym hpos (by decide)

/-- `planeNormal g y` is `g(y)`-orthogonal to `e₂`. -/
theorem metricInner_planeNormal_e1 {g : MetricField3} {y : EuclideanSpace ℝ (Fin 3)}
    (hsym : (g y).IsSymm) (hpos : (g y).PosDef) :
    metricInner g y (planeNormal g y) (EuclideanSpace.single 1 1) = 0 :=
  metricInner_planeNormal_single hsym hpos (by decide)

/-- When `g y` is positive definite, `planeNormal g y` has `g(y)`-unit norm. -/
theorem metricNorm_planeNormal_eq_one {g : MetricField3} {y : EuclideanSpace ℝ (Fin 3)}
    (hpos : (g y).PosDef) : metricNorm g y (planeNormal g y) = 1 := by
  rw [planeNormal_apply]
  have he2 : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 2; simp at this
  simpa [one_mul] using metricNorm_inv_smul_eq_one hpos he2 1 (by norm_num)

/-- The equatorial boundary tangent vector in `T_ω 𝕊²`. -/
def boundaryTangentVec (ω : Sphere2) : TangentSpace (𝓡 2) ω :=
  (TauCeti.sphereTangentEquiv ω).symm
    ⟨Hemisphere.hemisphereBoundaryTangent (ω : EuclideanSpace ℝ (Fin 3)), by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact Hemisphere.inner_hemisphereBoundaryTangent_self_eq_zero _⟩

/-- Explicit formula for `PerturbedSurface.boundaryTangentVec`. -/
theorem boundaryTangentVec_def (ω : Sphere2) :
    boundaryTangentVec ω = (TauCeti.sphereTangentEquiv ω).symm
      ⟨Hemisphere.hemisphereBoundaryTangent (ω : EuclideanSpace ℝ (Fin 3)), by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact Hemisphere.inner_hemisphereBoundaryTangent_self_eq_zero _⟩ := by rfl

/-- The tangent projection of `e₃` onto `T_ω 𝕊²`, agreeing with `e₃` along `∂𝕊²₊`. -/
def innerConormalRefVec (ω : Sphere2) : TangentSpace (𝓡 2) ω :=
  (TauCeti.sphereTangentEquiv ω).symm
    (Submodule.orthogonalProjectionOnto (ℝ ∙ (ω : EuclideanSpace ℝ (Fin 3)))ᗮ
      Hemisphere.hemisphereInnerConormal)

/-- Explicit formula for `PerturbedSurface.innerConormalRefVec`. -/
theorem innerConormalRefVec_def (ω : Sphere2) :
    innerConormalRefVec ω = (TauCeti.sphereTangentEquiv ω).symm
      (Submodule.orthogonalProjectionOnto (ℝ ∙ (ω : EuclideanSpace ℝ (Fin 3)))ᗮ
        Hemisphere.hemisphereInnerConormal) := by rfl

/-- The `f^* g`-unit inward conormal `η̃(ω) ∈ T_ω 𝕊²`. -/
def innerConormal (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) (ω : Sphere2) :
    TangentSpace (𝓡 2) ω :=
  let t := boundaryTangentVec ω; let e3 := innerConormalRefVec ω
  let raw := e3 - (pullbackMetric f g ω e3 t / pullbackMetric f g ω t t) • t
  (Real.sqrt (pullbackMetric f g ω raw raw))⁻¹ • raw

/-- Explicit formula for `PerturbedSurface.innerConormal`. -/
theorem innerConormal_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    innerConormal f g = fun ω ↦
      let t := boundaryTangentVec ω; let e3 := innerConormalRefVec ω
      let raw := e3 - (pullbackMetric f g ω e3 t / pullbackMetric f g ω t t) • t
      (Real.sqrt (pullbackMetric f g ω raw raw))⁻¹ • raw := by rfl

/-- Pointwise evaluation of `PerturbedSurface.innerConormal`. -/
@[simp] theorem innerConormal_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) : innerConormal f g ω =
      let t := boundaryTangentVec ω; let e3 := innerConormalRefVec ω
      let raw := e3 - (pullbackMetric f g ω e3 t / pullbackMetric f g ω t t) • t
      (Real.sqrt (pullbackMetric f g ω raw raw))⁻¹ • raw := by rfl

/-- Along `∂𝕊²₊`, the pushforward of `innerConormal` for `(roundSphereInclusion, euclideanMetric)`
equals `Hemisphere.hemisphereInnerConormal = e₃`. -/
theorem sphereDiff_innerConormal_roundSphereInclusion_euclidean {ω : Sphere2}
    (hω : ω ∈ Hemisphere.hemisphereBoundary) :
    sphereDiff roundSphereInclusion ω (innerConormal roundSphereInclusion euclideanMetric ω) =
      Hemisphere.hemisphereInnerConormal := by
  have he3_mem : Hemisphere.hemisphereInnerConormal ∈ (ℝ ∙ (ω : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, Hemisphere.hemisphereInnerConormal_def,
      EuclideanSpace.inner_single_left]
    simpa [Hemisphere.mem_hemisphereBoundary] using hω
  have he3_coe : (TauCeti.sphereTangentEquiv ω (innerConormalRefVec ω) :
      EuclideanSpace ℝ (Fin 3)) = Hemisphere.hemisphereInnerConormal := by
    rw [innerConormalRefVec_def, LinearIsometryEquiv.apply_symm_apply]
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, he3_mem⟩)
  have h0 : pullbackMetric roundSphereInclusion euclideanMetric ω
      (innerConormalRefVec ω) (boundaryTangentVec ω) = 0 := by
    rw [pullbackMetric_apply, metricInner_euclidean, sphereDiff_roundSphereInclusion,
      sphereDiff_roundSphereInclusion, he3_coe, boundaryTangentVec_def,
      LinearIsometryEquiv.apply_symm_apply]
    exact Hemisphere.inner_hemisphereInnerConormal_tangent_eq_zero _
  have h1 : pullbackMetric roundSphereInclusion euclideanMetric ω
      (innerConormalRefVec ω) (innerConormalRefVec ω) = 1 := by
    rw [pullbackMetric_apply, metricInner_euclidean, sphereDiff_roundSphereInclusion, he3_coe,
      real_inner_self_eq_norm_sq, Hemisphere.norm_hemisphereInnerConormal, one_pow]
  rw [innerConormal_apply]; dsimp only
  rw [h0, zero_div, zero_smul, sub_zero, h1, Real.sqrt_one, inv_one, one_smul,
    sphereDiff_roundSphereInclusion, he3_coe]

section
variable (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)

/-- The `2 × 2` second fundamental form matrix `h[f, g]` against `innerNormal f g ω`. -/
def secondFundamentalFormMatrix (ω : Sphere2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ metricInner g (f ω)
    (CovariantDerivative.manifoldSecondFundamentalForm (𝓡 2) f ω
        (posOrientedSphereONB ω i) (posOrientedSphereONB ω j) +
      christoffelVec g (f ω) (sphereDiff f ω (posOrientedSphereONB ω i))
        (sphereDiff f ω (posOrientedSphereONB ω j)))
    (innerNormal f g ω)

/-- Explicit formula for `PerturbedSurface.secondFundamentalFormMatrix`. -/
theorem secondFundamentalFormMatrix_def :
    secondFundamentalFormMatrix f g = fun ω ↦ Matrix.of fun i j ↦ metricInner g (f ω)
      (CovariantDerivative.manifoldSecondFundamentalForm (𝓡 2) f ω
          (posOrientedSphereONB ω i) (posOrientedSphereONB ω j) +
        christoffelVec g (f ω) (sphereDiff f ω (posOrientedSphereONB ω i))
          (sphereDiff f ω (posOrientedSphereONB ω j)))
      (innerNormal f g ω) := by rfl

/-- Entrywise evaluation of `PerturbedSurface.secondFundamentalFormMatrix`. -/
@[simp] theorem secondFundamentalFormMatrix_apply (ω : Sphere2) (i j : Fin 2) :
    secondFundamentalFormMatrix f g ω i j = metricInner g (f ω)
      (CovariantDerivative.manifoldSecondFundamentalForm (𝓡 2) f ω
          (posOrientedSphereONB ω i) (posOrientedSphereONB ω j) +
        christoffelVec g (f ω) (sphereDiff f ω (posOrientedSphereONB ω i))
          (sphereDiff f ω (posOrientedSphereONB ω j)))
      (innerNormal f g ω) := by rfl

/-- The second fundamental form matrix of `(roundSphereInclusion, euclideanMetric)` is `1`. -/
theorem secondFundamentalFormMatrix_roundSphereInclusion_euclidean (ω : Sphere2) :
    secondFundamentalFormMatrix roundSphereInclusion euclideanMetric ω = 1 := by
  ext i j
  rw [secondFundamentalFormMatrix_apply, christoffelVec_euclidean, add_zero,
    innerNormal_roundSphereInclusion_euclidean, metricInner_euclidean, roundSphereInclusion_def,
    TauCeti.manifoldSecondFundamentalForm_sphere, inner_neg_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp ω.2, one_pow, mul_one, neg_neg,
    Matrix.one_apply]
  exact orthonormal_iff_ite.mp (posOrientedSphereONB ω).orthonormal i j

/-- The scalar mean curvature `H[f, g] = tr(G⁻¹ h)` with respect to the inner normal. -/
def meanCurvature (ω : Sphere2) : ℝ :=
  ((pullbackGramMatrix f g ω)⁻¹ * secondFundamentalFormMatrix f g ω).trace

/-- Explicit formula for `PerturbedSurface.meanCurvature`. -/
theorem meanCurvature_def : meanCurvature f g = fun ω ↦
    ((pullbackGramMatrix f g ω)⁻¹ * secondFundamentalFormMatrix f g ω).trace := by rfl

/-- Pointwise evaluation of `PerturbedSurface.meanCurvature`. -/
@[simp] theorem meanCurvature_apply (ω : Sphere2) : meanCurvature f g ω =
    ((pullbackGramMatrix f g ω)⁻¹ * secondFundamentalFormMatrix f g ω).trace := by rfl

/-- The round Euclidean unit sphere has constant mean curvature `H = 2`. -/
theorem meanCurvature_roundSphereInclusion_euclidean (ω : Sphere2) :
    meanCurvature roundSphereInclusion euclideanMetric ω = 2 := by
  rw [meanCurvature_apply, pullbackGramMatrix_roundSphereInclusion_euclidean,
    secondFundamentalFormMatrix_roundSphereInclusion_euclidean, matrix_inv_one, one_mul,
    Matrix.trace_one, Fintype.card_fin]; norm_num

/-- The squared norm `|h⁰|²_g = tr(A²) - ½ (tr A)²` of the traceless second fundamental form. -/
def tracelessSFFNormSq (ω : Sphere2) : ℝ :=
  let A := (pullbackGramMatrix f g ω)⁻¹ * secondFundamentalFormMatrix f g ω
  (A * A).trace - (2 : ℝ)⁻¹ * A.trace ^ 2

/-- Explicit formula for `PerturbedSurface.tracelessSFFNormSq`. -/
theorem tracelessSFFNormSq_def : tracelessSFFNormSq f g = fun ω ↦
    let A := (pullbackGramMatrix f g ω)⁻¹ * secondFundamentalFormMatrix f g ω
    (A * A).trace - (2 : ℝ)⁻¹ * A.trace ^ 2 := by rfl

/-- Pointwise evaluation of `PerturbedSurface.tracelessSFFNormSq`. -/
@[simp] theorem tracelessSFFNormSq_apply (ω : Sphere2) : tracelessSFFNormSq f g ω =
    let A := (pullbackGramMatrix f g ω)⁻¹ * secondFundamentalFormMatrix f g ω
    (A * A).trace - (2 : ℝ)⁻¹ * A.trace ^ 2 := by rfl

/-- The round Euclidean unit sphere is umbilical: `|h⁰|² = 0`. -/
theorem tracelessSFFNormSq_roundSphereInclusion_euclidean (ω : Sphere2) :
    tracelessSFFNormSq roundSphereInclusion euclideanMetric ω = 0 := by
  rw [tracelessSFFNormSq_apply]; dsimp only
  rw [pullbackGramMatrix_roundSphereInclusion_euclidean,
    secondFundamentalFormMatrix_roundSphereInclusion_euclidean, matrix_inv_one, one_mul,
    one_mul, Matrix.trace_one, Fintype.card_fin]; norm_num

/-- The pullback gradient `∇^{f^* g} ψ = ∑ᵢⱼ (G⁻¹)ᵢⱼ dψ(eᵢ) eⱼ` on `𝕊²`. -/
def pullbackGrad (ψ : Sphere2 → ℝ) (ω : Sphere2) : TangentSpace (𝓡 2) ω :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    ((pullbackGramMatrix f g ω)⁻¹ i j *
      mvfderiv (𝓡 2) ψ ω (posOrientedSphereONB ω i)) • posOrientedSphereONB ω j

/-- Explicit formula for `PerturbedSurface.pullbackGrad`. -/
theorem pullbackGrad_def (ψ : Sphere2 → ℝ) : pullbackGrad f g ψ = fun ω ↦
    ∑ i : Fin 2, ∑ j : Fin 2, ((pullbackGramMatrix f g ω)⁻¹ i j *
      mvfderiv (𝓡 2) ψ ω (posOrientedSphereONB ω i)) • posOrientedSphereONB ω j := by rfl

/-- Pointwise evaluation of `PerturbedSurface.pullbackGrad`. -/
@[simp] theorem pullbackGrad_apply (ψ : Sphere2 → ℝ) (ω : Sphere2) : pullbackGrad f g ψ ω =
    ∑ i : Fin 2, ∑ j : Fin 2, ((pullbackGramMatrix f g ω)⁻¹ i j *
      mvfderiv (𝓡 2) ψ ω (posOrientedSphereONB ω i)) • posOrientedSphereONB ω j := by rfl

/-- The pullback gradient of a constant function vanishes identically. -/
theorem pullbackGrad_const (c : ℝ) (ω : Sphere2) : pullbackGrad f g (fun _ ↦ c) ω = 0 := by
  rw [pullbackGrad_apply]; simp [mvfderiv_const]

/-- On the round Euclidean sphere, `pullbackGrad` equals `TauCeti.Manifold.mgradient`. -/
theorem pullbackGrad_roundSphereInclusion_euclidean (ψ : Sphere2 → ℝ) (ω : Sphere2) :
    pullbackGrad roundSphereInclusion euclideanMetric ψ ω =
      TauCeti.Manifold.mgradient (𝓡 2) ψ ω := by
  rw [TauCeti.Manifold.eq_mgradient_iff]; intro v
  rw [pullbackGrad_apply, pullbackGramMatrix_roundSphereInclusion_euclidean, matrix_inv_one]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sum_inner]
  conv_rhs => rw [← (posOrientedSphereONB ω).sum_repr' v, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, map_smul, smul_eq_mul, mul_comm]

/-- The intrinsic Laplace–Beltrami operator `Δ_{f^* g} ψ = ρ⁻¹ div_{g₀}(ρ ∇^{f^* g} ψ)`. -/
def pullbackLaplacian (ψ : Sphere2 → ℝ) (ω : Sphere2) : ℝ :=
  (areaDensity f g ω)⁻¹ *
    TauCeti.Manifold.divergence (𝓡 2) (fun x ↦ areaDensity f g x • pullbackGrad f g ψ x) ω

/-- Explicit formula for `PerturbedSurface.pullbackLaplacian`. -/
theorem pullbackLaplacian_def (ψ : Sphere2 → ℝ) : pullbackLaplacian f g ψ = fun ω ↦
    (areaDensity f g ω)⁻¹ * TauCeti.Manifold.divergence (𝓡 2)
      (fun x ↦ areaDensity f g x • pullbackGrad f g ψ x) ω := by rfl

/-- Pointwise evaluation of `PerturbedSurface.pullbackLaplacian`. -/
@[simp] theorem pullbackLaplacian_apply (ψ : Sphere2 → ℝ) (ω : Sphere2) :
    pullbackLaplacian f g ψ ω = (areaDensity f g ω)⁻¹ * TauCeti.Manifold.divergence (𝓡 2)
      (fun x ↦ areaDensity f g x • pullbackGrad f g ψ x) ω := by rfl

/-- The pullback Laplacian of any constant function vanishes identically. -/
theorem pullbackLaplacian_const (c : ℝ) (ω : Sphere2) :
    pullbackLaplacian f g (fun _ ↦ c) ω = 0 := by
  rw [pullbackLaplacian_apply]
  have h0 : (fun x ↦ areaDensity f g x • pullbackGrad f g (fun _ ↦ c) x) = 0 := by
    ext x; rw [pullbackGrad_const, smul_zero]; rfl
  rw [h0, TauCeti.Manifold.divergence_zero, mul_zero]

/-- On the round Euclidean sphere, `pullbackLaplacian` equals `laplaceBeltrami`. -/
theorem pullbackLaplacian_roundSphereInclusion_euclidean (ψ : Sphere2 → ℝ) (ω : Sphere2) :
    pullbackLaplacian roundSphereInclusion euclideanMetric ψ ω =
      TauCeti.Manifold.laplaceBeltrami (𝓡 2) ψ ω := by
  rw [pullbackLaplacian_apply, areaDensity_roundSphereInclusion_euclidean, inv_one, one_mul,
    TauCeti.Manifold.laplaceBeltrami_def]
  have hvf : (fun x ↦ areaDensity roundSphereInclusion euclideanMetric x •
      pullbackGrad roundSphereInclusion euclideanMetric ψ x) =
      TauCeti.Manifold.mgradient (𝓡 2) ψ := by
    ext x; rw [areaDensity_roundSphereInclusion_euclidean, one_smul,
      pullbackGrad_roundSphereInclusion_euclidean]
  rw [hvf]

/-- The Willmore operator `W[f, g] = ½ (Δ_g H + (|h⁰|²_g + Ric_g(ν̃, ν̃)) H)`. -/
def willmoreOperator (ω : Sphere2) : ℝ :=
  (2 : ℝ)⁻¹ * (pullbackLaplacian f g (meanCurvature f g) ω +
    (tracelessSFFNormSq f g ω +
      ricciEval g (f ω) (innerNormal f g ω) (innerNormal f g ω)) * meanCurvature f g ω)

/-- Explicit formula for `PerturbedSurface.willmoreOperator`. -/
theorem willmoreOperator_def : willmoreOperator f g = fun ω ↦
    (2 : ℝ)⁻¹ * (pullbackLaplacian f g (meanCurvature f g) ω +
      (tracelessSFFNormSq f g ω +
        ricciEval g (f ω) (innerNormal f g ω) (innerNormal f g ω)) * meanCurvature f g ω) := by rfl

/-- Pointwise evaluation of `PerturbedSurface.willmoreOperator`. -/
@[simp] theorem willmoreOperator_apply (ω : Sphere2) : willmoreOperator f g ω =
    (2 : ℝ)⁻¹ * (pullbackLaplacian f g (meanCurvature f g) ω +
      (tracelessSFFNormSq f g ω +
        ricciEval g (f ω) (innerNormal f g ω) (innerNormal f g ω)) * meanCurvature f g ω) := by rfl

/-- The round Euclidean sphere is a Willmore surface: `W[f₀, δ] = 0`. -/
theorem willmoreOperator_roundSphereInclusion_euclidean (ω : Sphere2) :
    willmoreOperator roundSphereInclusion euclideanMetric ω = 0 := by
  rw [willmoreOperator_apply,
    show meanCurvature roundSphereInclusion euclideanMetric = fun _ ↦ (2 : ℝ) from
      funext meanCurvature_roundSphereInclusion_euclidean,
    pullbackLaplacian_const, tracelessSFFNormSq_roundSphereInclusion_euclidean,
    ricciEval_euclidean]; norm_num

end

/-- The upper-hemisphere Willmore energy `𝒲[f, g] = ¼ ∫_{𝕊²₊} H² dμ_{f^* g}`. -/
def willmoreEnergy (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) : ℝ :=
  (4 : ℝ)⁻¹ * ∫ ω in Hemisphere.upperHemisphere,
    (meanCurvature f g ω) ^ 2 ∂pullbackAreaMeasure f g

/-- Explicit formula for `PerturbedSurface.willmoreEnergy`. -/
theorem willmoreEnergy_def : willmoreEnergy = fun f g ↦ (4 : ℝ)⁻¹ *
    ∫ ω in Hemisphere.upperHemisphere, (meanCurvature f g ω) ^ 2 ∂pullbackAreaMeasure f g := by rfl

/-- Pointwise evaluation of `PerturbedSurface.willmoreEnergy`. -/
@[simp] theorem willmoreEnergy_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    willmoreEnergy f g = (4 : ℝ)⁻¹ * ∫ ω in Hemisphere.upperHemisphere,
      (meanCurvature f g ω) ^ 2 ∂pullbackAreaMeasure f g := by rfl

/-- The upper-hemisphere Willmore energy of the round Euclidean unit sphere is `2π`. -/
theorem willmoreEnergy_roundSphereInclusion_euclidean :
    willmoreEnergy roundSphereInclusion euclideanMetric = 2 * Real.pi := by
  rw [willmoreEnergy_apply, pullbackAreaMeasure_roundSphereInclusion_euclidean,
    show (fun ω : Sphere2 ↦ (meanCurvature roundSphereInclusion euclideanMetric ω) ^ 2) =
      fun _ ↦ (4 : ℝ) from funext fun ω ↦ by
        rw [meanCurvature_roundSphereInclusion_euclidean]; norm_num,
    setIntegral_const, smul_eq_mul, Measure.real_def, sphereSurfaceMeasure_upperHemisphere]; ring

/-- The second fundamental form `h̃^{ℝ²}(y)(v, w) = g(y)(Γ(y)(v, w), ν̃_{ℝ²}(y))` of `ℝ² × {0}`. -/
def planeSecondFundamentalForm (g : MetricField3) (y v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  metricInner g y (christoffelVec g y v w) (planeNormal g y)

/-- Explicit formula for `PerturbedSurface.planeSecondFundamentalForm`. -/
theorem planeSecondFundamentalForm_def (g : MetricField3) :
    planeSecondFundamentalForm g = fun y v w ↦
      metricInner g y (christoffelVec g y v w) (planeNormal g y) := by rfl

/-- Pointwise evaluation of `PerturbedSurface.planeSecondFundamentalForm`. -/
@[simp] theorem planeSecondFundamentalForm_apply (g : MetricField3)
    (y v w : EuclideanSpace ℝ (Fin 3)) : planeSecondFundamentalForm g y v w =
      metricInner g y (christoffelVec g y v w) (planeNormal g y) := by rfl

/-- In the Euclidean metric, the horizontal plane `ℝ² × {0}` is totally geodesic. -/
theorem planeSecondFundamentalForm_euclidean (y v w : EuclideanSpace ℝ (Fin 3)) :
    planeSecondFundamentalForm euclideanMetric y v w = 0 := by
  rw [planeSecondFundamentalForm_apply, christoffelVec_euclidean, metricInner_zero_left]

end CurvatureAndWillmore

/-! ### 2. `L²(f^* g)` inner product, `P_H^⊥`, and Gram-matrix projections -/

section L2Projections

section
variable (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)

/-- The `L²(𝕊²₊, f^* g)` inner product `∫_{𝕊²₊} ψ₁ ψ₂ dμ_{f^* g}`. -/
def l2Inner (ψ₁ ψ₂ : Sphere2 → ℝ) : ℝ :=
  ∫ ω in Hemisphere.upperHemisphere, ψ₁ ω * ψ₂ ω ∂pullbackAreaMeasure f g

/-- Explicit formula for `PerturbedSurface.l2Inner`. -/
theorem l2Inner_def : l2Inner f g = fun ψ₁ ψ₂ ↦
    ∫ ω in Hemisphere.upperHemisphere, ψ₁ ω * ψ₂ ω ∂pullbackAreaMeasure f g := by rfl

/-- Pointwise evaluation of `PerturbedSurface.l2Inner`. -/
@[simp] theorem l2Inner_apply (ψ₁ ψ₂ : Sphere2 → ℝ) : l2Inner f g ψ₁ ψ₂ =
    ∫ ω in Hemisphere.upperHemisphere, ψ₁ ω * ψ₂ ω ∂pullbackAreaMeasure f g := by rfl

/-- The `L²(𝕊²₊, f^* g)` norm `√(l2Inner f g ψ ψ)`. -/
def l2Norm (ψ : Sphere2 → ℝ) : ℝ := Real.sqrt (l2Inner f g ψ ψ)

/-- Explicit formula for `PerturbedSurface.l2Norm`. -/
theorem l2Norm_def : l2Norm f g = fun ψ ↦ Real.sqrt (l2Inner f g ψ ψ) := by rfl

/-- Pointwise evaluation of `PerturbedSurface.l2Norm`. -/
@[simp] theorem l2Norm_apply (ψ : Sphere2 → ℝ) : l2Norm f g ψ = Real.sqrt (l2Inner f g ψ ψ) := by
  rfl

/-- Symmetry of `PerturbedSurface.l2Inner`. -/
theorem l2Inner_comm (ψ₁ ψ₂ : Sphere2 → ℝ) : l2Inner f g ψ₁ ψ₂ = l2Inner f g ψ₂ ψ₁ := by
  rw [l2Inner_apply, l2Inner_apply]; congr 1; ext ω; exact mul_comm _ _

/-- Nonnegativity of `l2Inner f g ψ ψ`. -/
theorem l2Inner_self_nonneg (ψ : Sphere2 → ℝ) : 0 ≤ l2Inner f g ψ ψ :=
  integral_nonneg fun ω ↦ mul_self_nonneg (ψ ω)

end

/-- Left additivity of `PerturbedSurface.l2Inner`. -/
theorem l2Inner_add_left {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3}
    {ψ₁ ψ₂ φ : Sphere2 → ℝ}
    (h₁ : IntegrableOn (fun ω ↦ ψ₁ ω * φ ω) Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (h₂ : IntegrableOn (fun ω ↦ ψ₂ ω * φ ω) Hemisphere.upperHemisphere (pullbackAreaMeasure f g)) :
    l2Inner f g (fun ω ↦ ψ₁ ω + ψ₂ ω) φ = l2Inner f g ψ₁ φ + l2Inner f g ψ₂ φ := by
  rw [l2Inner_apply, l2Inner_apply, l2Inner_apply,
    show (fun ω ↦ (ψ₁ ω + ψ₂ ω) * φ ω) = fun ω ↦ ψ₁ ω * φ ω + ψ₂ ω * φ ω from
      funext fun ω ↦ by ring]
  exact integral_add h₁ h₂

/-- Left subtraction law for `PerturbedSurface.l2Inner`. -/
theorem l2Inner_sub_left {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3}
    {ψ₁ ψ₂ φ : Sphere2 → ℝ}
    (h₁ : IntegrableOn (fun ω ↦ ψ₁ ω * φ ω) Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (h₂ : IntegrableOn (fun ω ↦ ψ₂ ω * φ ω) Hemisphere.upperHemisphere (pullbackAreaMeasure f g)) :
    l2Inner f g (fun ω ↦ ψ₁ ω - ψ₂ ω) φ = l2Inner f g ψ₁ φ - l2Inner f g ψ₂ φ := by
  rw [l2Inner_apply, l2Inner_apply, l2Inner_apply,
    show (fun ω ↦ (ψ₁ ω - ψ₂ ω) * φ ω) = fun ω ↦ ψ₁ ω * φ ω - ψ₂ ω * φ ω from
      funext fun ω ↦ by ring]
  exact integral_sub h₁ h₂

/-- Right subtraction law for `PerturbedSurface.l2Inner`. -/
theorem l2Inner_sub_right {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3}
    {φ ψ₁ ψ₂ : Sphere2 → ℝ}
    (h₁ : IntegrableOn (fun ω ↦ φ ω * ψ₁ ω) Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (h₂ : IntegrableOn (fun ω ↦ φ ω * ψ₂ ω) Hemisphere.upperHemisphere (pullbackAreaMeasure f g)) :
    l2Inner f g φ (fun ω ↦ ψ₁ ω - ψ₂ ω) = l2Inner f g φ ψ₁ - l2Inner f g φ ψ₂ := by
  rw [l2Inner_comm, l2Inner_sub_left (by simpa [mul_comm] using h₁) (by simpa [mul_comm] using h₂),
    l2Inner_comm f g ψ₁ φ, l2Inner_comm f g ψ₂ φ]

/-- Left scalar linearity of `PerturbedSurface.l2Inner`. -/
theorem l2Inner_smul_left (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (c : ℝ) (ψ₁ ψ₂ : Sphere2 → ℝ) :
    l2Inner f g (fun ω ↦ c * ψ₁ ω) ψ₂ = c * l2Inner f g ψ₁ ψ₂ := by
  rw [l2Inner_apply, l2Inner_apply,
    show (fun ω ↦ c * ψ₁ ω * ψ₂ ω) = fun ω ↦ c * (ψ₁ ω * ψ₂ ω) from funext fun ω ↦ by ring,
    integral_const_mul]

/-- Right scalar linearity of `PerturbedSurface.l2Inner`. -/
theorem l2Inner_smul_right (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (c : ℝ) (ψ₁ ψ₂ : Sphere2 → ℝ) :
    l2Inner f g ψ₁ (fun ω ↦ c * ψ₂ ω) = c * l2Inner f g ψ₁ ψ₂ := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

private theorem integrableOn_and_setIntegral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {μ : Measure Sphere2} {t : Set Sphere2} {F : ι → Sphere2 → ℝ}
    (hF : ∀ k ∈ s, IntegrableOn (F k) t μ) :
    IntegrableOn (fun ω ↦ ∑ k ∈ s, F k ω) t μ ∧
      ∫ ω in t, (∑ k ∈ s, F k ω) ∂μ = ∑ k ∈ s, ∫ ω in t, F k ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ k ∈ insert a s, F k ω) = fun ω ↦ F a ω + ∑ k ∈ s, F k ω :=
      funext fun ω ↦ Finset.sum_insert ha
    have ⟨hint, hsum⟩ := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    rw [h1]
    exact ⟨(hF a (Finset.mem_insert_self a s)).add hint,
      by rw [integral_add (hF a (Finset.mem_insert_self a s)) hint, hsum, Finset.sum_insert ha]⟩

section
variable (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)

/-- The `L²`-orthogonal projection `P_H^⊥` onto the orthogonal complement of `meanCurvature f g`. -/
def projHPerp (v : Sphere2 → ℝ) (ω : Sphere2) : ℝ :=
  v ω - (l2Inner f g v (meanCurvature f g) /
    l2Inner f g (meanCurvature f g) (meanCurvature f g)) * meanCurvature f g ω

/-- Explicit formula for `PerturbedSurface.projHPerp`. -/
theorem projHPerp_def : projHPerp f g = fun v ω ↦ v ω - (l2Inner f g v (meanCurvature f g) /
    l2Inner f g (meanCurvature f g) (meanCurvature f g)) * meanCurvature f g ω := by rfl

/-- Pointwise evaluation of `PerturbedSurface.projHPerp`. -/
@[simp] theorem projHPerp_apply (v : Sphere2 → ℝ) (ω : Sphere2) :
    projHPerp f g v ω = v ω - (l2Inner f g v (meanCurvature f g) /
      l2Inner f g (meanCurvature f g) (meanCurvature f g)) * meanCurvature f g ω := by rfl

end

/-- `P_H^⊥(H) = 0` whenever `‖H‖²_{L²} ≠ 0`. -/
theorem projHPerp_meanCurvature_eq_zero {f : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {g : MetricField3} (hH : l2Inner f g (meanCurvature f g) (meanCurvature f g) ≠ 0)
    (ω : Sphere2) : projHPerp f g (meanCurvature f g) ω = 0 := by
  rw [projHPerp_apply, div_self hH, one_mul, sub_self]

/-- `P_H^⊥(v)` is `L²`-orthogonal to `meanCurvature f g`. -/
theorem l2Inner_projHPerp_meanCurvature {f : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {g : MetricField3} {v : Sphere2 → ℝ}
    (hvH : IntegrableOn (fun ω ↦ v ω * meanCurvature f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hHH : IntegrableOn (fun ω ↦ meanCurvature f g ω * meanCurvature f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hH : l2Inner f g (meanCurvature f g) (meanCurvature f g) ≠ 0) :
    l2Inner f g (projHPerp f g v) (meanCurvature f g) = 0 := by
  set c := l2Inner f g v (meanCurvature f g) / l2Inner f g (meanCurvature f g) (meanCurvature f g)
  have hcHH : IntegrableOn (fun ω ↦ c * meanCurvature f g ω * meanCurvature f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g) :=
    (hHH.const_mul c).congr (Filter.Eventually.of_forall fun ω ↦ (mul_assoc _ _ _).symm)
  rw [show projHPerp f g v = fun ω ↦ v ω - c * meanCurvature f g ω from rfl,
    l2Inner_sub_left hvH hcHH, l2Inner_smul_left]
  simp only [c]; rw [div_mul_cancel₀ _ hH, sub_self]

/-- Self-adjointness / idempotence identity `⟪v, P_H^⊥ v⟫_{L²} = ⟪P_H^⊥ v, P_H^⊥ v⟫_{L²}`. -/
theorem l2Inner_self_projHPerp {f : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {g : MetricField3} {v : Sphere2 → ℝ}
    (hvv : IntegrableOn (fun ω ↦ v ω * v ω) Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hvH : IntegrableOn (fun ω ↦ v ω * meanCurvature f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hHH : IntegrableOn (fun ω ↦ meanCurvature f g ω * meanCurvature f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hH : l2Inner f g (meanCurvature f g) (meanCurvature f g) ≠ 0) :
    l2Inner f g v (projHPerp f g v) = l2Inner f g (projHPerp f g v) (projHPerp f g v) := by
  set c := l2Inner f g v (meanCurvature f g) / l2Inner f g (meanCurvature f g) (meanCurvature f g)
  have hv_proj : IntegrableOn (fun ω ↦ v ω * projHPerp f g v ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g) := by
    rw [show (fun ω ↦ v ω * projHPerp f g v ω) =
        (fun ω ↦ v ω * v ω) - fun ω ↦ c * (v ω * meanCurvature f g ω) from
      funext fun ω ↦ by simp only [Pi.sub_apply, projHPerp_apply, c]; ring]
    exact hvv.sub (hvH.const_mul c)
  have hcH_proj : IntegrableOn (fun ω ↦ c * meanCurvature f g ω * projHPerp f g v ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g) := by
    rw [show (fun ω ↦ c * meanCurvature f g ω * projHPerp f g v ω) =
        fun ω ↦ c * ((v ω * meanCurvature f g ω) -
          c * (meanCurvature f g ω * meanCurvature f g ω)) from
      funext fun ω ↦ by simp only [projHPerp_apply, c]; ring]
    exact (hvH.sub (hHH.const_mul c)).const_mul c
  have h1 := l2Inner_sub_left hv_proj hcH_proj
  rw [l2Inner_smul_left, l2Inner_comm f g (meanCurvature f g) (projHPerp f g v),
    l2Inner_projHPerp_meanCurvature hvH hHH hH, mul_zero, sub_zero] at h1
  exact h1.symm

section
variable {m : ℕ} (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)

/-- The `m × m` `L²`-Gram matrix of a finite family `ψ : Fin m → Sphere2 → ℝ`. -/
def gramMatrix (ψ : Fin m → Sphere2 → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ l2Inner f g (ψ i) (ψ j)

/-- Explicit formula for `PerturbedSurface.gramMatrix`. -/
theorem gramMatrix_def (ψ : Fin m → Sphere2 → ℝ) :
    gramMatrix f g ψ = Matrix.of fun i j ↦ l2Inner f g (ψ i) (ψ j) := by rfl

/-- Entrywise evaluation of `PerturbedSurface.gramMatrix`. -/
@[simp] theorem gramMatrix_apply (ψ : Fin m → Sphere2 → ℝ) (i j : Fin m) :
    gramMatrix f g ψ i j = l2Inner f g (ψ i) (ψ j) := by rfl

/-- Every `L²`-Gram matrix is symmetric. -/
theorem gramMatrix_isSymm (ψ : Fin m → Sphere2 → ℝ) : (gramMatrix f g ψ).IsSymm := by
  ext i j; exact l2Inner_comm f g (ψ j) (ψ i)

/-- The `L²`-orthogonal projection `P_K` onto `span {ψ₀, …, ψ_{m-1}}`. -/
def gramProj (ψ : Fin m → Sphere2 → ℝ) (v : Sphere2 → ℝ) (ω : Sphere2) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, (gramMatrix f g ψ)⁻¹ i j * l2Inner f g (ψ i) v * ψ j ω

/-- Explicit formula for `PerturbedSurface.gramProj`. -/
theorem gramProj_def (ψ : Fin m → Sphere2 → ℝ) : gramProj f g ψ = fun v ω ↦
    ∑ i : Fin m, ∑ j : Fin m, (gramMatrix f g ψ)⁻¹ i j * l2Inner f g (ψ i) v * ψ j ω := by rfl

/-- Pointwise evaluation of `PerturbedSurface.gramProj`. -/
@[simp] theorem gramProj_apply (ψ : Fin m → Sphere2 → ℝ) (v : Sphere2 → ℝ) (ω : Sphere2) :
    gramProj f g ψ v ω =
      ∑ i : Fin m, ∑ j : Fin m, (gramMatrix f g ψ)⁻¹ i j * l2Inner f g (ψ i) v * ψ j ω := by rfl

/-- The complementary `L²`-orthogonal projection `P_K^⊥ = I - P_K`. -/
def gramProjPerp (ψ : Fin m → Sphere2 → ℝ) (v : Sphere2 → ℝ) (ω : Sphere2) : ℝ :=
  v ω - gramProj f g ψ v ω

/-- Explicit formula for `PerturbedSurface.gramProjPerp`. -/
theorem gramProjPerp_def (ψ : Fin m → Sphere2 → ℝ) :
    gramProjPerp f g ψ = fun v ω ↦ v ω - gramProj f g ψ v ω := by rfl

/-- Pointwise evaluation of `PerturbedSurface.gramProjPerp`. -/
@[simp] theorem gramProjPerp_apply (ψ : Fin m → Sphere2 → ℝ) (v : Sphere2 → ℝ) (ω : Sphere2) :
    gramProjPerp f g ψ v ω = v ω - gramProj f g ψ v ω := by rfl

/-- Complementary splitting `P_K(v) + P_K^⊥(v) = v`. -/
theorem gramProj_add_gramProjPerp (ψ : Fin m → Sphere2 → ℝ) (v : Sphere2 → ℝ) (ω : Sphere2) :
    gramProj f g ψ v ω + gramProjPerp f g ψ v ω = v ω := by rw [gramProjPerp_apply]; ring

end

/-- When the Gram matrix is invertible, `P_K` fixes every basis member `ψ k`. -/
theorem gramProj_mem_basis {m : ℕ} {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3}
    {ψ : Fin m → Sphere2 → ℝ} (hdet : IsUnit (gramMatrix f g ψ).det) (k : Fin m) (ω : Sphere2) :
    gramProj f g ψ (ψ k) ω = ψ k ω := by
  rw [gramProj_apply, Finset.sum_comm]
  have hmul : gramMatrix f g ψ * (gramMatrix f g ψ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hterm : ∀ j : Fin m,
      (∑ i : Fin m, (gramMatrix f g ψ)⁻¹ i j * l2Inner f g (ψ i) (ψ k) * ψ j ω) =
        (if k = j then (1 : ℝ) else 0) * ψ j ω := fun j ↦ by
    rw [← Finset.sum_mul]; congr 1
    rw [← show (gramMatrix f g ψ * (gramMatrix f g ψ)⁻¹) k j = if k = j then (1 : ℝ) else 0 by
      rw [hmul, Matrix.one_apply], Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [gramMatrix_apply, l2Inner_comm f g (ψ i) (ψ k), mul_comm]
  simp only [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- When the Gram matrix is invertible, `P_K^⊥` annihilates every basis member `ψ k`. -/
theorem gramProjPerp_mem_basis {m : ℕ} {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3}
    {ψ : Fin m → Sphere2 → ℝ} (hdet : IsUnit (gramMatrix f g ψ).det) (k : Fin m) (ω : Sphere2) :
    gramProjPerp f g ψ (ψ k) ω = 0 := by
  rw [gramProjPerp_apply, gramProj_mem_basis hdet k ω, sub_self]

/-- Moving-frame projection identity `P_K^⊥ ∘ P_H^⊥ = P_K^⊥` when `H ∈ span {ψ_k}`. -/
theorem gramProjPerp_comp_projHPerp {m : ℕ} {f : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {g : MetricField3} {ψ : Fin m → Sphere2 → ℝ} {v : Sphere2 → ℝ}
    (hdet : IsUnit (gramMatrix f g ψ).det)
    {a : Fin m → ℝ} (hH : ∀ ω, meanCurvature f g ω = ∑ k : Fin m, a k * ψ k ω)
    (hv : ∀ i, IntegrableOn (fun ω ↦ ψ i ω * v ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hψ : ∀ i k, IntegrableOn (fun ω ↦ ψ i ω * ψ k ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (ω : Sphere2) : gramProjPerp f g ψ (projHPerp f g v) ω = gramProjPerp f g ψ v ω := by
  set c := l2Inner f g v (meanCurvature f g) / l2Inner f g (meanCurvature f g) (meanCurvature f g)
  have hH_decomp : ∀ i, (fun ω' ↦ ψ i ω' * meanCurvature f g ω') =
      fun ω' ↦ ∑ k : Fin m, a k * (ψ i ω' * ψ k ω') := fun i ↦ funext fun ω' ↦ by
    rw [hH ω', Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hH_aux := fun i ↦ integrableOn_and_setIntegral_finset_sum_aux Finset.univ
    (fun k _ ↦ (hψ i k).const_mul (a k))
  have hgramH : gramProj f g ψ (meanCurvature f g) ω = meanCurvature f g ω := by
    have hinner : ∀ i, l2Inner f g (ψ i) (meanCurvature f g) =
        ∑ k : Fin m, a k * l2Inner f g (ψ i) (ψ k) := fun i ↦ by
      rw [l2Inner_apply, hH_decomp i, (hH_aux i).2]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, l2Inner_apply]
    have hcalc : gramProj f g ψ (meanCurvature f g) ω =
        ∑ k : Fin m, a k * gramProj f g ψ (ψ k) ω := by
      simp_rw [gramProj_apply, hinner, Finset.mul_sum, Finset.sum_mul]
      have h1 : ∀ i : Fin m, (∑ j : Fin m, ∑ k : Fin m,
          (gramMatrix f g ψ)⁻¹ i j * (a k * l2Inner f g (ψ i) (ψ k)) * ψ j ω) =
          ∑ k : Fin m, ∑ j : Fin m,
            a k * ((gramMatrix f g ψ)⁻¹ i j * l2Inner f g (ψ i) (ψ k) * ψ j ω) := fun i ↦ by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [h1]; rw [Finset.sum_comm]
    rw [hcalc, hH ω]; exact Finset.sum_congr rfl fun k _ ↦ by rw [gramProj_mem_basis hdet k ω]
  have hgram_sub : gramProj f g ψ (projHPerp f g v) ω =
      gramProj f g ψ v ω - c * gramProj f g ψ (meanCurvature f g) ω := by
    rw [show projHPerp f g v = fun ω' ↦ v ω' - c * meanCurvature f g ω' from rfl,
      gramProj_apply, gramProj_apply, gramProj_apply]
    have hsub : ∀ i, l2Inner f g (ψ i) (fun ω' ↦ v ω' - c * meanCurvature f g ω') =
        l2Inner f g (ψ i) v - c * l2Inner f g (ψ i) (meanCurvature f g) := fun i ↦ by
      have hcH : IntegrableOn (fun ω' ↦ ψ i ω' * (c * meanCurvature f g ω'))
          Hemisphere.upperHemisphere (pullbackAreaMeasure f g) := by
        have hHi : IntegrableOn (fun ω' ↦ ψ i ω' * meanCurvature f g ω')
            Hemisphere.upperHemisphere (pullbackAreaMeasure f g) := by
          rw [hH_decomp i]; exact (hH_aux i).1
        have : (fun ω' ↦ ψ i ω' * (c * meanCurvature f g ω')) =
            fun ω' ↦ c * (ψ i ω' * meanCurvature f g ω') := funext fun ω' ↦ by ring
        rw [this]; exact hHi.const_mul c
      rw [l2Inner_sub_right (hv i) hcH, l2Inner_smul_right]
    simp_rw [hsub, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [gramProjPerp_apply, gramProjPerp_apply, hgram_sub, hgramH, projHPerp_apply]
  simp only [c]; ring

private theorem roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h32 : (((2 : ℕ) : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]; ring

private def lowerHemisphere : Set Sphere2 := {z : Sphere2 | (z : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}

private theorem upper_union_lower : Hemisphere.upperHemisphere ∪ lowerHemisphere = Set.univ := by
  ext z; change (z ∈ Hemisphere.upperHemisphere ∨ (z : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) ↔ True
  rw [Hemisphere.mem_upperHemisphere]
  exact iff_true_intro (le_total 0 ((z : EuclideanSpace ℝ (Fin 3)) 2))

private theorem upper_inter_lower :
    Hemisphere.upperHemisphere ∩ lowerHemisphere = Hemisphere.hemisphereBoundary := by
  ext z; change (z ∈ Hemisphere.upperHemisphere ∧ (z : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0) ↔
    z ∈ Hemisphere.hemisphereBoundary
  rw [Hemisphere.mem_upperHemisphere, Hemisphere.mem_hemisphereBoundary]
  exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h ↦ ⟨h.ge, h.le⟩⟩

private theorem measurableSet_lowerHemisphere : MeasurableSet lowerHemisphere :=
  (isClosed_le ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    continuous_const).measurableSet

/-- On the round Euclidean upper hemisphere, every coordinate satisfies
`∫_{𝕊²₊} ωᵢ² dμ = 2π / 3`. -/
theorem l2Inner_roundSphere_coord_sq (i : Fin 3) :
    l2Inner roundSphereInclusion euclideanMetric
      (fun ω ↦ (ω : EuclideanSpace ℝ (Fin 3)) i)
      (fun ω ↦ (ω : EuclideanSpace ℝ (Fin 3)) i) = 2 * Real.pi / 3 := by
  rw [l2Inner_apply, pullbackAreaMeasure_roundSphereInclusion_euclidean]
  let f : Sphere2 → ℝ := fun ω ↦ (ω : EuclideanSpace ℝ (Fin 3)) i ^ 2
  rw [show (fun ω : Sphere2 ↦
      (ω : EuclideanSpace ℝ (Fin 3)) i * (ω : EuclideanSpace ℝ (Fin 3)) i) = f from
    funext fun ω ↦ by simp [f, sq]]
  have : IsFiniteMeasure sphereSurfaceMeasure := by
    rw [sphereSurfaceMeasure_def]; exact TauCeti.isFiniteMeasure_riemannianVolume_sphere
  have hf_int : Integrable f sphereSurfaceMeasure :=
    Continuous.integrable_of_hasCompactSupport
      (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).pow 2)
      (HasCompactSupport.of_compactSpace f)
  have htotal : ∫ ω : Sphere2, f ω ∂sphereSurfaceMeasure = 4 * Real.pi / 3 := by
    rw [sphereSurfaceMeasure_def,
      PaperLib.Geometry.Riemannian.integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
      smul_eq_mul,
      TauCeti.riemannianTotalVolume_sphere_eq_roundSphereVolume, roundSphereVolume_two,
      PaperLib.Geometry.Riemannian.integral_coord_sq_uniformSphereMeasure]
    norm_num; ring
  have hdisj : AEDisjoint sphereSurfaceMeasure Hemisphere.upperHemisphere lowerHemisphere := by
    change sphereSurfaceMeasure (Hemisphere.upperHemisphere ∩ lowerHemisphere) = 0
    rw [upper_inter_lower]; exact sphereSurfaceMeasure_hemisphereBoundary
  have hmu : MeasurableSet Hemisphere.upperHemisphere := by
    rw [Hemisphere.upperHemisphere_def]
    exact (TauCeti.isClosed_euclideanCoordHemisphere 1).measurableSet
  have hsplit : ∫ ω : Sphere2, f ω ∂sphereSurfaceMeasure =
      (∫ ω in Hemisphere.upperHemisphere, f ω ∂sphereSurfaceMeasure) +
      (∫ ω in lowerHemisphere, f ω ∂sphereSurfaceMeasure) := by
    rw [← setIntegral_univ, ← upper_union_lower,
      setIntegral_union₀ hdisj measurableSet_lowerHemisphere.nullMeasurableSet
        hf_int.integrableOn hf_int.integrableOn]
  let σ := PaperLib.Geometry.Riemannian.coordReflectionSphereIsometry (d := 2) (2 : Fin 3)
  let e : Sphere2 ≃ᵐ Sphere2 := σ.toDiffeomorph.toHomeomorph.toMeasurableEquiv
  have hσ_coord : ∀ (z : Sphere2) (j : Fin 3), ((σ z : Sphere2) : EuclideanSpace ℝ (Fin 3)) j =
      if j = 2 then -(z : EuclideanSpace ℝ (Fin 3)) 2 else (z : EuclideanSpace ℝ (Fin 3)) j :=
    fun z j ↦ PaperLib.Geometry.Riemannian.coe_coordReflectionSphereIsometry_apply (d := 2) 2 z j
  have hpre : e ⁻¹' lowerHemisphere = Hemisphere.upperHemisphere := by
    ext z
    change ((σ z : Sphere2) : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 ↔ z ∈ Hemisphere.upperHemisphere
    rw [hσ_coord z 2, Hemisphere.mem_upperHemisphere]; simp only [↓reduceIte]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hmp : Measure.map e sphereSurfaceMeasure = sphereSurfaceMeasure := by
    rw [sphereSurfaceMeasure_def]; exact σ.measurePreserving_riemannianVolume.map_eq
  have hsym : ∫ ω in lowerHemisphere, f ω ∂sphereSurfaceMeasure =
      ∫ ω in Hemisphere.upperHemisphere, f ω ∂sphereSurfaceMeasure := by
    conv_lhs => rw [← hmp]
    rw [setIntegral_map_equiv e f lowerHemisphere, hpre]
    refine setIntegral_congr_fun hmu fun z _ ↦ ?_
    simp only [f, show (e : Sphere2 → Sphere2) = σ from rfl, hσ_coord z i]
    split_ifs with hi
    · subst hi; ring
    · rfl
  linarith

/-- Any odd function on `ℝ³` has zero `L²` inner product with `1` on `𝕊²₊`. -/
theorem l2Inner_roundSphere_eq_zero_of_isOdd {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : Hemisphere.IsOdd u) :
    l2Inner roundSphereInclusion euclideanMetric (fun _ ↦ 1)
      (fun ω ↦ u (ω : EuclideanSpace ℝ (Fin 3))) = 0 := by
  rw [l2Inner_apply, pullbackAreaMeasure_roundSphereInclusion_euclidean]; simp only [one_mul]
  let μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    sphereSurfaceMeasure.map (Subtype.val : Sphere2 → EuclideanSpace ℝ (Fin 3))
  have hmap : Measure.map Hemisphere.reflection μ = μ := by
    rw [Measure.map_map Hemisphere.isometry_reflection.continuous.measurable
      continuous_subtype_val.measurable]
    let r := Hemisphere.reflectionLI.unitSphereRiemannianIsometry (n := 2) (k := 2)
    have hcomp : Hemisphere.reflection ∘ (Subtype.val : Sphere2 → EuclideanSpace ℝ (Fin 3)) =
        (Subtype.val : Sphere2 → EuclideanSpace ℝ (Fin 3)) ∘ r := by
      ext ω i
      change Hemisphere.reflection (ω : EuclideanSpace ℝ (Fin 3)) i =
        ((r ω : Sphere2) : EuclideanSpace ℝ (Fin 3)) i
      rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply, Hemisphere.reflectionLI_apply]
    have hr_meas : Measurable (r : Sphere2 → Sphere2) :=
      r.toDiffeomorph.toHomeomorph.continuous.measurable
    have hr_mp : Measure.map (r : Sphere2 → Sphere2) sphereSurfaceMeasure =
        sphereSurfaceMeasure := by
      rw [sphereSurfaceMeasure_def]; exact r.measurePreserving_riemannianVolume.map_eq
    rw [hcomp, ← Measure.map_map continuous_subtype_val.measurable hr_meas, hr_mp]
  have hpre : (Subtype.val : Sphere2 → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      Hemisphere.upperHemisphereSet = Hemisphere.upperHemisphere := by
    ext ω; simp [Hemisphere.mem_upperHemisphereSet, Hemisphere.mem_upperHemisphere,
      mem_sphere_zero_iff_norm.mp ω.2]
  have hemb : MeasurableEmbedding (Subtype.val : Sphere2 → EuclideanSpace ℝ (Fin 3)) :=
    (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin 3)))
      (ε := 1)).isClosedEmbedding_subtypeVal.measurableEmbedding
  have hbridge : ∫ x in Hemisphere.upperHemisphereSet, u x ∂μ =
      ∫ ω in Hemisphere.upperHemisphere,
        u (ω : EuclideanSpace ℝ (Fin 3)) ∂sphereSurfaceMeasure := by
    rw [← hpre]; exact hemb.setIntegral_map u Hemisphere.upperHemisphereSet
  rw [← hbridge, Hemisphere.integral_eq_zero_of_isOdd hmap hu]

/-- On the round Euclidean upper hemisphere, `1` is `L²`-orthogonal to `ω₀`. -/
theorem l2Inner_roundSphere_const_coord_zero :
    l2Inner roundSphereInclusion euclideanMetric (fun _ ↦ 1)
      (fun ω ↦ (ω : EuclideanSpace ℝ (Fin 3)) 0) = 0 :=
  l2Inner_roundSphere_eq_zero_of_isOdd Hemisphere.isOdd_coord_zero

/-- On the round Euclidean upper hemisphere, `1` is `L²`-orthogonal to `ω₁`. -/
theorem l2Inner_roundSphere_const_coord_one :
    l2Inner roundSphereInclusion euclideanMetric (fun _ ↦ 1)
      (fun ω ↦ (ω : EuclideanSpace ℝ (Fin 3)) 1) = 0 :=
  l2Inner_roundSphere_eq_zero_of_isOdd Hemisphere.isOdd_coord_one

/-- On the round Euclidean upper hemisphere, `1` is `L²`-orthogonal to `ω_i` for `i ≠ 2`. -/
theorem l2Inner_roundSphere_const_coord {i : Fin 3} (hi : i ≠ 2) :
    l2Inner roundSphereInclusion euclideanMetric (fun _ ↦ 1)
      (fun ω ↦ (ω : EuclideanSpace ℝ (Fin 3)) i) = 0 := by
  fin_cases i
  · exact l2Inner_roundSphere_const_coord_zero
  · exact l2Inner_roundSphere_const_coord_one
  · exact absurd rfl hi

end L2Projections

end PerturbedSurface
