module

public import PaperLib.Geometry.Riemannian.PerturbedSurfaceWillmore
public import PaperLib.Geometry.SmoothBoundary.CkDomain

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Free-Boundary Willmore Flow, Boundary Operators, and Riemannian Barycenters

Extrinsic boundary geometry, orthogonal free-boundary Willmore flows, normal `L²`-gradients,
ambient geodesic exponential/logarithm maps, and Riemannian barycenters for immersed surfaces
`f : 𝕊² → (ℝ³, g)` meeting the horizontal plane `ℝ² × {0}` or a smooth domain boundary `∂Ω`.
Standard Lean axioms only.

## Main declarations

- **Plane boundary geometry & operator (`PlaneBoundaryGeometry`)**: `planeInnerNormal`,
  `planeSecondFundamentalForm`, `conormalDeriv`, `conormalDerivVec`, `boundaryOp`,
  `boundaryOp_roundSphereInclusion_euclidean`,
  `metricInner_innerNormal_planeInnerNormal_eq_zero_iff`.
- **Free-boundary Willmore flow (`FreeBoundaryWillmoreFlow`)**:
  `IsOrthogonalFreeBoundaryImmersion`, `IsWillmoreCriticalPoint`,
  `IsAreaPreservingWillmoreFlow`, `IsNormalWillmoreFlow`,
  `isAreaPreservingWillmoreFlow_const_of_critical`, `isNormalWillmoreFlow_const_of_critical`,
  `isAreaPreservingWillmoreFlow_of_normal`, `upperHalfSpace3`,
  `boundarySecondFundamentalForm_upperHalfSpace3`,
  `isAreaPreservingWillmoreFlow_roundSphere_upperHalfSpace3`,
  `willmore_energy_dissipation_algebra`.
- **Normal `L²`-gradient, geodesics & barycenter (`NormalGradientAndBarycenter`)**:
  `HasNormalL2Gradient`, `hasNormalL2Gradient_radialSupport_roundSphere_euclidean`,
  `embedPlane`, `IsRiemannianPlaneProj`, `riemannianPlaneProj`,
  `riemannianPlaneProj_euclidean`, `IsAmbientGeodesic`, `ambientExp`, `ambientLog`,
  `isAmbientGeodesic_euclidean_iff`, `ambientExp_euclidean`, `ambientLog_euclidean`,
  `barycenterMap`, `IsRiemannianBarycenter`, `riemannianBarycenter`,
  `barycenterMap_roundSphere_euclidean_zero`, `isRiemannianBarycenter_roundSphere_euclidean`.
-/

public section

noncomputable section

open Bundle Metric Set Topology MeasureTheory Filter PerturbedSurface
open scoped RealInnerProductSpace Manifold Matrix

namespace WillmoreFlow

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Boundary Geometry of `ℝ² × {0}` and Boundary Operator `B[f, g]` -/

section PlaneBoundaryGeometry

/-- The `g`-unit normal to the horizontal plane `ℝ² × {0}` at `x` with positive `e₂`-component. -/
def planeInnerNormal (g : MetricField3) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  PerturbedSurface.planeNormal g x

/-- Explicit formula for `WillmoreFlow.planeInnerNormal`. -/
theorem planeInnerNormal_def (g : MetricField3) :
    planeInnerNormal g = PerturbedSurface.planeNormal g := by rfl

/-- Pointwise evaluation of `WillmoreFlow.planeInnerNormal`. -/
@[simp] theorem planeInnerNormal_apply (g : MetricField3) (x : EuclideanSpace ℝ (Fin 3)) :
    planeInnerNormal g x = PerturbedSurface.planeNormal g x := by rfl

/-- For the Euclidean metric, `planeInnerNormal` is the vertical unit vector `e₂`. -/
theorem planeInnerNormal_euclidean (x : EuclideanSpace ℝ (Fin 3)) :
    planeInnerNormal euclideanMetric x = EuclideanSpace.single 2 1 :=
  PerturbedSurface.planeNormal_euclidean x

private theorem metricInner_add_right (g : MetricField3) (x u v w : EuclideanSpace ℝ (Fin 3)) :
    metricInner g x u (v + w) = metricInner g x u v + metricInner g x u w := by
  rw [metricInner_apply, metricInner_apply, metricInner_apply, WithLp.ofLp_add,
    Matrix.mulVec_add, dotProduct_add]

private theorem metricInner_add_left (g : MetricField3) (x u v w : EuclideanSpace ℝ (Fin 3)) :
    metricInner g x (u + v) w = metricInner g x u w + metricInner g x v w := by
  rw [metricInner_apply, metricInner_apply, metricInner_apply, WithLp.ofLp_add, add_dotProduct]

private theorem metricInner_sub_right (g : MetricField3) (x u v w : EuclideanSpace ℝ (Fin 3)) :
    metricInner g x u (v - w) = metricInner g x u v - metricInner g x u w := by
  rw [sub_eq_add_neg, metricInner_add_right, ← neg_one_smul ℝ w, metricInner_smul_right]; ring

private theorem metricInner_sub_left (g : MetricField3) (x u v w : EuclideanSpace ℝ (Fin 3)) :
    metricInner g x (u - v) w = metricInner g x u w - metricInner g x v w := by
  rw [sub_eq_add_neg, metricInner_add_left, ← neg_one_smul ℝ v, metricInner_smul_left]; ring

private theorem horiz_decomp {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [hv]

/-- `planeInnerNormal g x` is `g(x)`-orthogonal to every horizontal vector `v` (`v 2 = 0`). -/
theorem metricInner_planeInnerNormal_horiz {g : MetricField3} {x v : EuclideanSpace ℝ (Fin 3)}
    (hsym : (g x).IsSymm) (hpos : (g x).PosDef) (hv : v 2 = 0) :
    metricInner g x (planeInnerNormal g x) v = 0 := by
  rw [horiz_decomp hv, metricInner_add_right, metricInner_smul_right, metricInner_smul_right,
    planeInnerNormal_apply, PerturbedSurface.metricInner_planeNormal_e0 hsym hpos,
    PerturbedSurface.metricInner_planeNormal_e1 hsym hpos, mul_zero, mul_zero, add_zero]

/-- When `g x` is positive definite, `planeInnerNormal g x` has `g(x)`-unit norm. -/
theorem metricNorm_planeInnerNormal_of_posDef {g : MetricField3} {x : EuclideanSpace ℝ (Fin 3)}
    (hpos : (g x).PosDef) : metricNorm g x (planeInnerNormal g x) = 1 :=
  PerturbedSurface.metricNorm_planeNormal_eq_one hpos

/-- When `g x` is positive definite, `planeInnerNormal g x` has positive `e₂`-entry. -/
theorem planeInnerNormal_coord_two_pos {g : MetricField3} {x : EuclideanSpace ℝ (Fin 3)}
    (hpos : (g x).PosDef) : 0 < planeInnerNormal g x 2 := by
  rw [planeInnerNormal_apply, PerturbedSurface.planeNormal_apply]
  dsimp only
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  set n₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((g x)⁻¹.mulVec e₂.ofLp)
  have he2_ne : e₂.ofLp ≠ 0 := fun h ↦ by
    have := congrFun h 2; simp [e₂] at this
  have hinv_pos : (g x)⁻¹.PosDef := hpos.inv
  have hdot_pos : 0 < dotProduct e₂.ofLp ((g x)⁻¹.mulVec e₂.ofLp) := by
    simpa [star_trivial] using hinv_pos.dotProduct_mulVec_pos he2_ne
  have hn₀_two : n₀ 2 = dotProduct e₂.ofLp ((g x)⁻¹.mulVec e₂.ofLp) := by
    simp [n₀, e₂, dotProduct]
  have hn₀_ne : n₀ ≠ 0 := fun h ↦ by
    have h2 : n₀ 2 = 0 := by rw [h]; rfl
    linarith
  have hnorm_pos : 0 < metricNorm g x n₀ := metricNorm_pos hpos hn₀_ne
  change 0 < (metricNorm g x n₀)⁻¹ * n₀ 2
  rw [hn₀_two]
  exact mul_pos (inv_pos.mpr hnorm_pos) hdot_pos

/-- The second fundamental form of the horizontal plane `ℝ² × {0}` in `(ℝ³, g)`. -/
def planeSecondFundamentalForm (g : MetricField3) (x v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  metricInner g x (christoffelVec g x v w) (planeInnerNormal g x)

/-- Explicit formula for `WillmoreFlow.planeSecondFundamentalForm`. -/
theorem planeSecondFundamentalForm_def (g : MetricField3) :
    planeSecondFundamentalForm g = fun x v w ↦
      metricInner g x (christoffelVec g x v w) (planeInnerNormal g x) := by rfl

/-- Pointwise evaluation of `WillmoreFlow.planeSecondFundamentalForm`. -/
@[simp] theorem planeSecondFundamentalForm_apply (g : MetricField3)
    (x v w : EuclideanSpace ℝ (Fin 3)) :
    planeSecondFundamentalForm g x v w =
      metricInner g x (christoffelVec g x v w) (planeInnerNormal g x) := by rfl

/-- For the Euclidean metric, the plane second fundamental form vanishes identically. -/
theorem planeSecondFundamentalForm_euclidean (x v w : EuclideanSpace ℝ (Fin 3)) :
    planeSecondFundamentalForm euclideanMetric x v w = 0 := by
  rw [planeSecondFundamentalForm_apply, planeInnerNormal_apply,
    ← PerturbedSurface.planeSecondFundamentalForm_apply]
  exact PerturbedSurface.planeSecondFundamentalForm_euclidean x v w

/-- The inward conormal derivative `∂_{η̃} ψ(ω)` of a scalar function `ψ : 𝕊² → ℝ`. -/
def conormalDeriv (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ψ : Sphere2 → ℝ) (ω : Sphere2) : ℝ :=
  mvfderiv (𝓡 2) ψ ω (innerConormal f g ω)

/-- Explicit formula for `WillmoreFlow.conormalDeriv`. -/
theorem conormalDeriv_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ψ : Sphere2 → ℝ) :
    conormalDeriv f g ψ = fun ω ↦ mvfderiv (𝓡 2) ψ ω (innerConormal f g ω) := by rfl

/-- Pointwise evaluation of `WillmoreFlow.conormalDeriv`. -/
@[simp] theorem conormalDeriv_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ψ : Sphere2 → ℝ) (ω : Sphere2) :
    conormalDeriv f g ψ ω = mvfderiv (𝓡 2) ψ ω (innerConormal f g ω) := by rfl

/-- The conormal derivative of a constant function vanishes identically. -/
theorem conormalDeriv_const (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (c : ℝ) (ω : Sphere2) : conormalDeriv f g (fun _ ↦ c) ω = 0 := by
  rw [conormalDeriv_apply, mvfderiv_const]; rfl

/-- The ambient pushforward `df_ω(η̃(ω)) ∈ ℝ³` of the inward unit conormal. -/
def conormalDerivVec (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) : EuclideanSpace ℝ (Fin 3) :=
  sphereDiff f ω (innerConormal f g ω)

/-- Explicit formula for `WillmoreFlow.conormalDerivVec`. -/
theorem conormalDerivVec_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    conormalDerivVec f g = fun ω ↦ sphereDiff f ω (innerConormal f g ω) := by rfl

/-- Pointwise evaluation of `WillmoreFlow.conormalDerivVec`. -/
@[simp] theorem conormalDerivVec_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3))
    (g : MetricField3) (ω : Sphere2) :
    conormalDerivVec f g ω = sphereDiff f ω (innerConormal f g ω) := by rfl

/-- Along `∂𝕊²₊`, the pushforward conormal of the round Euclidean hemisphere is `e₂`. -/
theorem conormalDerivVec_roundSphereInclusion_euclidean {ω : Sphere2}
    (hω : ω ∈ Hemisphere.hemisphereBoundary) :
    conormalDerivVec roundSphereInclusion euclideanMetric ω =
      Hemisphere.hemisphereInnerConormal :=
  PerturbedSurface.sphereDiff_innerConormal_roundSphereInclusion_euclidean hω

/-- The free-boundary Willmore boundary operator
`B[f, g](ω) = (g(ν̃, ν̃_{ℝ²}), ∂_{η̃} H + H · h^{ℝ²}(ν̃, ν̃))`. -/
def boundaryOp (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) : ℝ × ℝ :=
  (metricInner g (f ω) (innerNormal f g ω) (planeInnerNormal g (f ω)),
    conormalDeriv f g (meanCurvature f g) ω +
      meanCurvature f g ω *
        planeSecondFundamentalForm g (f ω) (innerNormal f g ω) (innerNormal f g ω))

/-- Explicit formula for `WillmoreFlow.boundaryOp`. -/
theorem boundaryOp_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    boundaryOp f g = fun ω ↦
      (metricInner g (f ω) (innerNormal f g ω) (planeInnerNormal g (f ω)),
        conormalDeriv f g (meanCurvature f g) ω +
          meanCurvature f g ω *
            planeSecondFundamentalForm g (f ω) (innerNormal f g ω) (innerNormal f g ω)) := by
  rfl

/-- Pointwise evaluation of `WillmoreFlow.boundaryOp`. -/
@[simp] theorem boundaryOp_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) :
    boundaryOp f g ω =
      (metricInner g (f ω) (innerNormal f g ω) (planeInnerNormal g (f ω)),
        conormalDeriv f g (meanCurvature f g) ω +
          meanCurvature f g ω *
            planeSecondFundamentalForm g (f ω) (innerNormal f g ω) (innerNormal f g ω)) := by
  rfl

/-- First component of `WillmoreFlow.boundaryOp`. -/
theorem boundaryOp_fst (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) :
    (boundaryOp f g ω).1 =
      metricInner g (f ω) (innerNormal f g ω) (planeInnerNormal g (f ω)) := by rfl

/-- Second component of `WillmoreFlow.boundaryOp`. -/
theorem boundaryOp_snd (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) :
    (boundaryOp f g ω).2 = conormalDeriv f g (meanCurvature f g) ω +
      meanCurvature f g ω *
        planeSecondFundamentalForm g (f ω) (innerNormal f g ω) (innerNormal f g ω) := by rfl

/-- Along `∂𝕊²₊`, the free-boundary Willmore boundary operator vanishes on the round
hemisphere. -/
theorem boundaryOp_roundSphereInclusion_euclidean {ω : Sphere2}
    (hω : ω ∈ Hemisphere.hemisphereBoundary) :
    boundaryOp roundSphereInclusion euclideanMetric ω = (0, 0) := by
  rw [boundaryOp_apply, innerNormal_roundSphereInclusion_euclidean, planeInnerNormal_euclidean,
    metricInner_euclidean, inner_neg_left, EuclideanSpace.inner_single_right, one_mul,
    Hemisphere.mem_hemisphereBoundary.mp hω, map_zero, neg_zero,
    planeSecondFundamentalForm_euclidean, mul_zero, add_zero]
  have hH : meanCurvature roundSphereInclusion euclideanMetric = fun _ ↦ 2 := by
    ext z; exact meanCurvature_roundSphereInclusion_euclidean z
  rw [hH, conormalDeriv_const]

/-- If `conormalDerivVec f g ω = planeInnerNormal g (f ω)`, then the surface normal is
`g`-orthogonal to the horizontal plane normal. -/
theorem metricInner_innerNormal_planeInnerNormal_eq_zero_of_conormal_eq
    {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3} {ω : Sphere2}
    (hpos : (g (f ω)).PosDef) (hsym : (g (f ω)).IsSymm)
    (heq : conormalDerivVec f g ω = planeInnerNormal g (f ω)) :
    metricInner g (f ω) (innerNormal f g ω) (planeInnerNormal g (f ω)) = 0 := by
  rw [← heq, conormalDerivVec_apply]
  exact metricInner_innerNormal_sphereDiff hpos hsym (innerConormal f g ω)

private theorem metricInner_conormal_boundaryTangent_and_norm
    {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3} {ω : Sphere2}
    (hω : ω ∈ Hemisphere.hemisphereBoundary)
    (hinj : Function.Injective (sphereDiff f ω))
    (hpos : (g (f ω)).PosDef) :
    metricInner g (f ω) (conormalDerivVec f g ω) (sphereDiff f ω (boundaryTangentVec ω)) = 0 ∧
      metricNorm g (f ω) (conormalDerivVec f g ω) = 1 ∧
      sphereDiff f ω (boundaryTangentVec ω) ≠ 0 := by
  have hω2 : (ω : EuclideanSpace ℝ (Fin 3)) 2 = 0 := Hemisphere.mem_hemisphereBoundary.mp hω
  have hω_set : (ω : EuclideanSpace ℝ (Fin 3)) ∈ Hemisphere.hemisphereBoundarySet :=
    Hemisphere.mem_hemisphereBoundarySet.mpr ⟨mem_sphere_zero_iff_norm.mp ω.2, hω2⟩
  have ht_coe : (TauCeti.sphereTangentEquiv ω (boundaryTangentVec ω) :
      EuclideanSpace ℝ (Fin 3)) = Hemisphere.hemisphereBoundaryTangent ω := by
    rw [boundaryTangentVec_def, LinearIsometryEquiv.apply_symm_apply]
  have he3_mem : Hemisphere.hemisphereInnerConormal ∈ (ℝ ∙ (ω : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, Hemisphere.hemisphereInnerConormal_def,
      EuclideanSpace.inner_single_left]
    simpa using hω2
  have he3_coe : (TauCeti.sphereTangentEquiv ω (innerConormalRefVec ω) :
      EuclideanSpace ℝ (Fin 3)) = Hemisphere.hemisphereInnerConormal := by
    rw [innerConormalRefVec_def, LinearIsometryEquiv.apply_symm_apply]
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, he3_mem⟩)
  have ht_ne : boundaryTangentVec ω ≠ 0 := by
    intro h0
    have h1 : ‖Hemisphere.hemisphereBoundaryTangent (ω : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
      Hemisphere.norm_hemisphereBoundaryTangent_of_mem hω_set
    rw [← ht_coe, h0, map_zero] at h1; norm_num at h1
  have hdt_ne : sphereDiff f ω (boundaryTangentVec ω) ≠ 0 := by
    intro h0
    exact ht_ne (hinj (by rw [h0, map_zero]))
  have hraw_ne :
      innerConormalRefVec ω -
        (pullbackMetric f g ω (innerConormalRefVec ω) (boundaryTangentVec ω) /
          pullbackMetric f g ω (boundaryTangentVec ω) (boundaryTangentVec ω)) •
          boundaryTangentVec ω ≠ 0 := by
    intro h0
    have heq := sub_eq_zero.mp h0
    have hcoe := congrArg
      (fun v ↦ (TauCeti.sphereTangentEquiv ω v : EuclideanSpace ℝ (Fin 3))) heq
    rw [he3_coe, map_smul, Submodule.coe_smul, ht_coe] at hcoe
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hcoe
    simp [Hemisphere.hemisphereInnerConormal_apply,
      Hemisphere.hemisphereBoundaryTangent_apply_two] at h2
  set t := boundaryTangentVec ω
  set e3 := innerConormalRefVec ω
  set c := pullbackMetric f g ω e3 t / pullbackMetric f g ω t t
  set raw := e3 - c • t
  have hdraw_ne : sphereDiff f ω raw ≠ 0 := fun h0 ↦ hraw_ne (hinj (by rw [h0, map_zero]))
  have htt_pos : 0 < metricInner g (f ω) (sphereDiff f ω t) (sphereDiff f ω t) :=
    metricInner_self_pos hpos hdt_ne
  have hraw_orth : metricInner g (f ω) (sphereDiff f ω raw) (sphereDiff f ω t) = 0 := by
    simp only [raw, map_sub, map_smul]
    rw [metricInner_sub_left, metricInner_smul_left]
    simp only [c, pullbackMetric_apply]
    field_simp [htt_pos.ne']
    ring
  have hrr_pos : 0 < metricInner g (f ω) (sphereDiff f ω raw) (sphereDiff f ω raw) :=
    metricInner_self_pos hpos hdraw_ne
  have hsqrt_pos : 0 < Real.sqrt (pullbackMetric f g ω raw raw) := by
    rw [pullbackMetric_apply]; exact Real.sqrt_pos.mpr hrr_pos
  have hconorm_eq : conormalDerivVec f g ω =
      (Real.sqrt (pullbackMetric f g ω raw raw))⁻¹ • sphereDiff f ω raw := by
    rw [conormalDerivVec_apply, innerConormal_apply]; dsimp only
    rw [map_smul]
  refine ⟨?_, ?_, hdt_ne⟩
  · rw [hconorm_eq, metricInner_smul_left, hraw_orth, mul_zero]
  · rw [hconorm_eq, metricNorm_apply, metricInner_smul_left, metricInner_smul_right,
      ← pullbackMetric_apply, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt (by rw [pullbackMetric_apply]; exact hrr_pos.le),
      inv_mul_cancel₀ (by rw [pullbackMetric_apply]; exact hrr_pos.ne'), Real.sqrt_one]

/-- Along `∂𝕊²₊`, if `df_ω(t(ω))` is horizontal, then `g(ν̃, ν̃_{ℝ²}) = 0` holds if and only if
the plane normal coincides with `±conormalDerivVec f g ω`. -/
theorem metricInner_innerNormal_planeInnerNormal_eq_zero_iff
    {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3} {ω : Sphere2}
    (hω : ω ∈ Hemisphere.hemisphereBoundary)
    (hinj : Function.Injective (sphereDiff f ω))
    (hsym : (g (f ω)).IsSymm) (hpos : (g (f ω)).PosDef)
    (hhoriz : (sphereDiff f ω (boundaryTangentVec ω)) 2 = 0) :
    metricInner g (f ω) (innerNormal f g ω) (planeInnerNormal g (f ω)) = 0 ↔
      planeInnerNormal g (f ω) = conormalDerivVec f g ω ∨
        planeInnerNormal g (f ω) = -conormalDerivVec f g ω := by
  set y := f ω
  set nP := planeInnerNormal g y
  set ν := innerNormal f g ω
  set η := conormalDerivVec f g ω
  set vt := sphereDiff f ω (boundaryTangentVec ω)
  obtain ⟨hη_vt, hη_norm, hvt_ne⟩ :=
    metricInner_conormal_boundaryTangent_and_norm hω hinj hpos
  have hν_vt : metricInner g y ν vt = 0 :=
    metricInner_innerNormal_sphereDiff hpos hsym (boundaryTangentVec ω)
  have hν_η : metricInner g y ν η = 0 :=
    metricInner_innerNormal_sphereDiff hpos hsym (innerConormal f g ω)
  have hν_norm : metricNorm g y ν = 1 := metricNorm_innerNormal_eq_one hinj hpos
  have hnP_norm : metricNorm g y nP = 1 := metricNorm_planeInnerNormal_of_posDef hpos
  have hnP_vt : metricInner g y nP vt = 0 := metricInner_planeInnerNormal_horiz hsym hpos hhoriz
  have hvt_pos : 0 < metricInner g y vt vt := metricInner_self_pos hpos hvt_ne
  have hν_sq : metricInner g y ν ν = 1 := by
    have h := congrArg (· ^ 2) hν_norm
    rw [metricNorm_apply, Real.sq_sqrt (metricInner_self_nonneg hpos ν)] at h; linarith
  have hη_sq : metricInner g y η η = 1 := by
    have h := congrArg (· ^ 2) hη_norm
    rw [metricNorm_apply, Real.sq_sqrt (metricInner_self_nonneg hpos η)] at h; linarith
  have hnP_sq : metricInner g y nP nP = 1 := by
    have h := congrArg (· ^ 2) hnP_norm
    rw [metricNorm_apply, Real.sq_sqrt (metricInner_self_nonneg hpos nP)] at h; linarith
  constructor
  · intro hν_nP
    have hli : LinearIndependent ℝ ![vt, η, ν] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • vt + c 1 • η + c 2 • ν = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hc
      have h0 : metricInner g y (c 0 • vt + c 1 • η + c 2 • ν) vt = 0 := by
        rw [hsum, metricInner_zero_left]
      rw [metricInner_add_left, metricInner_add_left, metricInner_smul_left,
        metricInner_smul_left, metricInner_smul_left, hη_vt, hν_vt] at h0
      have hc0 : c 0 = 0 := by nlinarith
      have h1 : metricInner g y (c 0 • vt + c 1 • η + c 2 • ν) η = 0 := by
        rw [hsum, metricInner_zero_left]
      rw [metricInner_add_left, metricInner_add_left, metricInner_smul_left,
        metricInner_smul_left, metricInner_smul_left, metricInner_comm hsym vt η, hη_vt, hη_sq,
        hν_η] at h1
      have hc1 : c 1 = 0 := by linarith
      have h2 : metricInner g y (c 0 • vt + c 1 • η + c 2 • ν) ν = 0 := by
        rw [hsum, metricInner_zero_left]
      rw [metricInner_add_left, metricInner_add_left, metricInner_smul_left,
        metricInner_smul_left, metricInner_smul_left, metricInner_comm hsym vt ν, hν_vt,
        metricInner_comm hsym η ν, hν_η, hν_sq] at h2
      have hc2 : c 2 = 0 := by linarith
      intro i; fin_cases i <;> assumption
    let hbasis := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hrepr := hbasis.sum_repr nP
    rw [Fin.sum_univ_three] at hrepr
    set a0 := hbasis.repr nP 0
    set a1 := hbasis.repr nP 1
    set a2 := hbasis.repr nP 2
    have hb_coe : (hbasis : Fin 3 → EuclideanSpace ℝ (Fin 3)) = ![vt, η, ν] :=
      coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hnP_eq : nP = a0 • vt + a1 • η + a2 • ν := by
      have h0 : hbasis 0 = vt := by rw [hb_coe]; rfl
      have h1 : hbasis 1 = η := by rw [hb_coe]; rfl
      have h2 : hbasis 2 = ν := by rw [hb_coe]; rfl
      rw [h0, h1, h2] at hrepr
      exact hrepr.symm
    have ha0 : a0 = 0 := by
      have h := hnP_vt
      rw [hnP_eq, metricInner_add_left, metricInner_add_left, metricInner_smul_left,
        metricInner_smul_left, metricInner_smul_left, hη_vt, hν_vt] at h
      nlinarith
    have ha2 : a2 = 0 := by
      have h := hν_nP
      rw [metricInner_comm hsym ν nP, hnP_eq, metricInner_add_left, metricInner_add_left,
        metricInner_smul_left, metricInner_smul_left, metricInner_smul_left,
        metricInner_comm hsym vt ν, hν_vt, metricInner_comm hsym η ν, hν_η, hν_sq] at h
      linarith
    have hnP_a1 : nP = a1 • η := by rw [hnP_eq, ha0, ha2]; simp
    have ha1_sq : a1 ^ 2 = 1 := by
      have h := hnP_sq
      rw [hnP_a1, metricInner_smul_left, metricInner_smul_right, hη_sq] at h
      nlinarith
    rcases sq_eq_one_iff.mp ha1_sq with h1 | hneg1
    · left; rw [hnP_a1, h1, one_smul]
    · right; rw [hnP_a1, hneg1, neg_one_smul]
  · rintro (heq | heq)
    · rw [heq]; exact hν_η
    · rw [heq, ← neg_one_smul ℝ η, metricInner_smul_right, hν_η, mul_zero]

/-- Under the inward-pointing alignment condition
`g(conormalDerivVec, planeInnerNormal) > 0`, orthogonality `g(ν̃, ν̃_{ℝ²}) = 0` is equivalent
to `conormalDerivVec f g ω = planeInnerNormal g (f ω)`. -/
theorem metricInner_innerNormal_planeInnerNormal_eq_zero_iff_eq_conormal
    {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3} {ω : Sphere2}
    (hω : ω ∈ Hemisphere.hemisphereBoundary)
    (hinj : Function.Injective (sphereDiff f ω))
    (hsym : (g (f ω)).IsSymm) (hpos : (g (f ω)).PosDef)
    (hhoriz : (sphereDiff f ω (boundaryTangentVec ω)) 2 = 0)
    (hinward : 0 < metricInner g (f ω) (conormalDerivVec f g ω) (planeInnerNormal g (f ω))) :
    metricInner g (f ω) (innerNormal f g ω) (planeInnerNormal g (f ω)) = 0 ↔
      conormalDerivVec f g ω = planeInnerNormal g (f ω) := by
  rw [metricInner_innerNormal_planeInnerNormal_eq_zero_iff hω hinj hsym hpos hhoriz]
  constructor
  · rintro (h | h)
    · exact h.symm
    · exfalso
      rw [h, ← neg_one_smul ℝ (conormalDerivVec f g ω), metricInner_smul_right] at hinward
      have hnn := metricInner_self_nonneg hpos (conormalDerivVec f g ω)
      linarith
  · intro h; exact Or.inl h.symm

end PlaneBoundaryGeometry

/-! ### Section 2: Orthogonal Free-Boundary Immersions and Area-Preserving Willmore Flow -/

section FreeBoundaryWillmoreFlow

/-- An immersion `φ : 𝕊² → ℝ³` of class `C⁴` on `𝕊²` that immerses `𝕊²₊`, maps `∂𝕊²₊` into `∂Ω`,
and meets `∂Ω` orthogonally with inward conormal equal to `TauCeti.PDE.boundaryInwardUnitNormal`.
-/
def IsOrthogonalFreeBoundaryImmersion (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Sphere2 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 4 φ ∧
    IsImmersionOn φ Hemisphere.upperHemisphere ∧
    (∀ ω ∈ Hemisphere.hemisphereBoundary, φ ω ∈ frontier Ω) ∧
    (∀ ω ∈ Hemisphere.hemisphereBoundary,
      conormalDerivVec φ euclideanMetric ω = TauCeti.PDE.boundaryInwardUnitNormal Ω (φ ω))

/-- Explicit formula for `WillmoreFlow.IsOrthogonalFreeBoundaryImmersion`. -/
theorem isOrthogonalFreeBoundaryImmersion_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Sphere2 → EuclideanSpace ℝ (Fin 3)) :
    IsOrthogonalFreeBoundaryImmersion Ω φ =
      (ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 4 φ ∧
        IsImmersionOn φ Hemisphere.upperHemisphere ∧
        (∀ ω ∈ Hemisphere.hemisphereBoundary, φ ω ∈ frontier Ω) ∧
        (∀ ω ∈ Hemisphere.hemisphereBoundary,
          conormalDerivVec φ euclideanMetric ω =
            TauCeti.PDE.boundaryInwardUnitNormal Ω (φ ω))) := by rfl

/-- Characterization of `WillmoreFlow.IsOrthogonalFreeBoundaryImmersion`. -/
@[simp] theorem isOrthogonalFreeBoundaryImmersion_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : Sphere2 → EuclideanSpace ℝ (Fin 3)} :
    IsOrthogonalFreeBoundaryImmersion Ω φ ↔
      ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 4 φ ∧
        IsImmersionOn φ Hemisphere.upperHemisphere ∧
        (∀ ω ∈ Hemisphere.hemisphereBoundary, φ ω ∈ frontier Ω) ∧
        (∀ ω ∈ Hemisphere.hemisphereBoundary,
          conormalDerivVec φ euclideanMetric ω =
            TauCeti.PDE.boundaryInwardUnitNormal Ω (φ ω)) := Iff.rfl

/-- An area-constrained free-boundary Willmore critical point in `Ω`. -/
def IsWillmoreCriticalPoint (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Sphere2 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsOrthogonalFreeBoundaryImmersion Ω φ ∧
    (∀ ω ∈ Hemisphere.upperHemisphere,
      projHPerp φ euclideanMetric (willmoreOperator φ euclideanMetric) ω = 0) ∧
    (∀ ω ∈ Hemisphere.hemisphereBoundary,
      conormalDeriv φ euclideanMetric (meanCurvature φ euclideanMetric) ω +
        SmoothBoundary.boundarySecondFundamentalForm Ω (φ ω)
          (innerNormal φ euclideanMetric ω) (innerNormal φ euclideanMetric ω) *
          meanCurvature φ euclideanMetric ω = 0)

/-- Explicit formula for `WillmoreFlow.IsWillmoreCriticalPoint`. -/
theorem isWillmoreCriticalPoint_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : Sphere2 → EuclideanSpace ℝ (Fin 3)) :
    IsWillmoreCriticalPoint Ω φ =
      (IsOrthogonalFreeBoundaryImmersion Ω φ ∧
        (∀ ω ∈ Hemisphere.upperHemisphere,
          projHPerp φ euclideanMetric (willmoreOperator φ euclideanMetric) ω = 0) ∧
        (∀ ω ∈ Hemisphere.hemisphereBoundary,
          conormalDeriv φ euclideanMetric (meanCurvature φ euclideanMetric) ω +
            SmoothBoundary.boundarySecondFundamentalForm Ω (φ ω)
              (innerNormal φ euclideanMetric ω) (innerNormal φ euclideanMetric ω) *
              meanCurvature φ euclideanMetric ω = 0)) := by rfl

/-- Characterization of `WillmoreFlow.IsWillmoreCriticalPoint`. -/
@[simp] theorem isWillmoreCriticalPoint_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {φ : Sphere2 → EuclideanSpace ℝ (Fin 3)} :
    IsWillmoreCriticalPoint Ω φ ↔
      IsOrthogonalFreeBoundaryImmersion Ω φ ∧
        (∀ ω ∈ Hemisphere.upperHemisphere,
          projHPerp φ euclideanMetric (willmoreOperator φ euclideanMetric) ω = 0) ∧
        (∀ ω ∈ Hemisphere.hemisphereBoundary,
          conormalDeriv φ euclideanMetric (meanCurvature φ euclideanMetric) ω +
            SmoothBoundary.boundarySecondFundamentalForm Ω (φ ω)
              (innerNormal φ euclideanMetric ω) (innerNormal φ euclideanMetric ω) *
              meanCurvature φ euclideanMetric ω = 0) := Iff.rfl

/-- An area-preserving free-boundary Willmore flow of area `2πλ²` with initial immersion `φ₀`
and normal velocity `⟪∂_t φ, ν⟫ = -P_H^⊥(W)`. -/
def IsAreaPreservingWillmoreFlow (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (lam : ℝ) (φ₀ : Sphere2 → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ → Sphere2 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  φ 0 = φ₀ ∧
    (∀ ω ∈ Hemisphere.upperHemisphere, ContinuousOn (fun t ↦ φ t ω) (Set.Ici 0)) ∧
    (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere, DifferentiableAt ℝ (fun s ↦ φ s ω) t) ∧
    (∀ t ≥ 0, IsOrthogonalFreeBoundaryImmersion Ω (φ t)) ∧
    (∀ t ≥ 0, areaFunctional (φ t) euclideanMetric = 2 * Real.pi * lam ^ 2) ∧
    (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere,
      ⟪deriv (fun s ↦ φ s ω) t, innerNormal (φ t) euclideanMetric ω⟫ =
        -projHPerp (φ t) euclideanMetric (willmoreOperator (φ t) euclideanMetric) ω) ∧
    (∀ t ≥ 0, ∀ ω ∈ Hemisphere.hemisphereBoundary,
      conormalDeriv (φ t) euclideanMetric (meanCurvature (φ t) euclideanMetric) ω +
        SmoothBoundary.boundarySecondFundamentalForm Ω (φ t ω)
          (innerNormal (φ t) euclideanMetric ω) (innerNormal (φ t) euclideanMetric ω) *
          meanCurvature (φ t) euclideanMetric ω = 0)

/-- Explicit formula for `WillmoreFlow.IsAreaPreservingWillmoreFlow`. -/
theorem isAreaPreservingWillmoreFlow_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (lam : ℝ) (φ₀ : Sphere2 → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ → Sphere2 → EuclideanSpace ℝ (Fin 3)) :
    IsAreaPreservingWillmoreFlow Ω lam φ₀ φ =
      (φ 0 = φ₀ ∧
        (∀ ω ∈ Hemisphere.upperHemisphere, ContinuousOn (fun t ↦ φ t ω) (Set.Ici 0)) ∧
        (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere, DifferentiableAt ℝ (fun s ↦ φ s ω) t) ∧
        (∀ t ≥ 0, IsOrthogonalFreeBoundaryImmersion Ω (φ t)) ∧
        (∀ t ≥ 0, areaFunctional (φ t) euclideanMetric = 2 * Real.pi * lam ^ 2) ∧
        (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere,
          ⟪deriv (fun s ↦ φ s ω) t, innerNormal (φ t) euclideanMetric ω⟫ =
            -projHPerp (φ t) euclideanMetric (willmoreOperator (φ t) euclideanMetric) ω) ∧
        (∀ t ≥ 0, ∀ ω ∈ Hemisphere.hemisphereBoundary,
          conormalDeriv (φ t) euclideanMetric (meanCurvature (φ t) euclideanMetric) ω +
            SmoothBoundary.boundarySecondFundamentalForm Ω (φ t ω)
              (innerNormal (φ t) euclideanMetric ω) (innerNormal (φ t) euclideanMetric ω) *
              meanCurvature (φ t) euclideanMetric ω = 0)) := by rfl

/-- Characterization of `WillmoreFlow.IsAreaPreservingWillmoreFlow`. -/
@[simp] theorem isAreaPreservingWillmoreFlow_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {lam : ℝ} {φ₀ : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {φ : ℝ → Sphere2 → EuclideanSpace ℝ (Fin 3)} :
    IsAreaPreservingWillmoreFlow Ω lam φ₀ φ ↔
      φ 0 = φ₀ ∧
        (∀ ω ∈ Hemisphere.upperHemisphere, ContinuousOn (fun t ↦ φ t ω) (Set.Ici 0)) ∧
        (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere, DifferentiableAt ℝ (fun s ↦ φ s ω) t) ∧
        (∀ t ≥ 0, IsOrthogonalFreeBoundaryImmersion Ω (φ t)) ∧
        (∀ t ≥ 0, areaFunctional (φ t) euclideanMetric = 2 * Real.pi * lam ^ 2) ∧
        (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere,
          ⟪deriv (fun s ↦ φ s ω) t, innerNormal (φ t) euclideanMetric ω⟫ =
            -projHPerp (φ t) euclideanMetric (willmoreOperator (φ t) euclideanMetric) ω) ∧
        (∀ t ≥ 0, ∀ ω ∈ Hemisphere.hemisphereBoundary,
          conormalDeriv (φ t) euclideanMetric (meanCurvature (φ t) euclideanMetric) ω +
            SmoothBoundary.boundarySecondFundamentalForm Ω (φ t ω)
              (innerNormal (φ t) euclideanMetric ω) (innerNormal (φ t) euclideanMetric ω) *
              meanCurvature (φ t) euclideanMetric ω = 0) := Iff.rfl

/-- A purely normal area-preserving free-boundary Willmore flow satisfying
`∂_t φ = (-P_H^⊥(W)) • ν`. -/
def IsNormalWillmoreFlow (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (lam : ℝ) (φ₀ : Sphere2 → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ → Sphere2 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  φ 0 = φ₀ ∧
    (∀ ω ∈ Hemisphere.upperHemisphere, ContinuousOn (fun t ↦ φ t ω) (Set.Ici 0)) ∧
    (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere, DifferentiableAt ℝ (fun s ↦ φ s ω) t) ∧
    (∀ t ≥ 0, IsOrthogonalFreeBoundaryImmersion Ω (φ t)) ∧
    (∀ t ≥ 0, areaFunctional (φ t) euclideanMetric = 2 * Real.pi * lam ^ 2) ∧
    (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere,
      deriv (fun s ↦ φ s ω) t =
        (-projHPerp (φ t) euclideanMetric (willmoreOperator (φ t) euclideanMetric) ω) •
          innerNormal (φ t) euclideanMetric ω) ∧
    (∀ t ≥ 0, ∀ ω ∈ Hemisphere.hemisphereBoundary,
      conormalDeriv (φ t) euclideanMetric (meanCurvature (φ t) euclideanMetric) ω +
        SmoothBoundary.boundarySecondFundamentalForm Ω (φ t ω)
          (innerNormal (φ t) euclideanMetric ω) (innerNormal (φ t) euclideanMetric ω) *
          meanCurvature (φ t) euclideanMetric ω = 0)

/-- Explicit formula for `WillmoreFlow.IsNormalWillmoreFlow`. -/
theorem isNormalWillmoreFlow_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (lam : ℝ) (φ₀ : Sphere2 → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ → Sphere2 → EuclideanSpace ℝ (Fin 3)) :
    IsNormalWillmoreFlow Ω lam φ₀ φ =
      (φ 0 = φ₀ ∧
        (∀ ω ∈ Hemisphere.upperHemisphere, ContinuousOn (fun t ↦ φ t ω) (Set.Ici 0)) ∧
        (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere, DifferentiableAt ℝ (fun s ↦ φ s ω) t) ∧
        (∀ t ≥ 0, IsOrthogonalFreeBoundaryImmersion Ω (φ t)) ∧
        (∀ t ≥ 0, areaFunctional (φ t) euclideanMetric = 2 * Real.pi * lam ^ 2) ∧
        (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere,
          deriv (fun s ↦ φ s ω) t =
            (-projHPerp (φ t) euclideanMetric (willmoreOperator (φ t) euclideanMetric) ω) •
              innerNormal (φ t) euclideanMetric ω) ∧
        (∀ t ≥ 0, ∀ ω ∈ Hemisphere.hemisphereBoundary,
          conormalDeriv (φ t) euclideanMetric (meanCurvature (φ t) euclideanMetric) ω +
            SmoothBoundary.boundarySecondFundamentalForm Ω (φ t ω)
              (innerNormal (φ t) euclideanMetric ω) (innerNormal (φ t) euclideanMetric ω) *
              meanCurvature (φ t) euclideanMetric ω = 0)) := by rfl

/-- Characterization of `WillmoreFlow.IsNormalWillmoreFlow`. -/
@[simp] theorem isNormalWillmoreFlow_iff {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {lam : ℝ} {φ₀ : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {φ : ℝ → Sphere2 → EuclideanSpace ℝ (Fin 3)} :
    IsNormalWillmoreFlow Ω lam φ₀ φ ↔
      φ 0 = φ₀ ∧
        (∀ ω ∈ Hemisphere.upperHemisphere, ContinuousOn (fun t ↦ φ t ω) (Set.Ici 0)) ∧
        (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere, DifferentiableAt ℝ (fun s ↦ φ s ω) t) ∧
        (∀ t ≥ 0, IsOrthogonalFreeBoundaryImmersion Ω (φ t)) ∧
        (∀ t ≥ 0, areaFunctional (φ t) euclideanMetric = 2 * Real.pi * lam ^ 2) ∧
        (∀ t > 0, ∀ ω ∈ Hemisphere.upperHemisphere,
          deriv (fun s ↦ φ s ω) t =
            (-projHPerp (φ t) euclideanMetric (willmoreOperator (φ t) euclideanMetric) ω) •
              innerNormal (φ t) euclideanMetric ω) ∧
        (∀ t ≥ 0, ∀ ω ∈ Hemisphere.hemisphereBoundary,
          conormalDeriv (φ t) euclideanMetric (meanCurvature (φ t) euclideanMetric) ω +
            SmoothBoundary.boundarySecondFundamentalForm Ω (φ t ω)
              (innerNormal (φ t) euclideanMetric ω) (innerNormal (φ t) euclideanMetric ω) *
              meanCurvature (φ t) euclideanMetric ω = 0) := Iff.rfl

/-- Every normal free-boundary Willmore flow is an area-preserving Willmore flow. -/
theorem isAreaPreservingWillmoreFlow_of_normal {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {lam : ℝ} {φ₀ : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {φ : ℝ → Sphere2 → EuclideanSpace ℝ (Fin 3)}
    (h : IsNormalWillmoreFlow Ω lam φ₀ φ) :
    IsAreaPreservingWillmoreFlow Ω lam φ₀ φ := by
  rcases h with ⟨h0, hcont, hdiff, himm, harea, hvel, hbc⟩
  refine ⟨h0, hcont, hdiff, himm, harea, fun t ht ω hω ↦ ?_, hbc⟩
  rw [hvel t ht ω hω, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hinj : Function.Injective (sphereDiff (φ t) ω) :=
    (isImmersionOn_iff (φ t) Hemisphere.upperHemisphere).mp (himm t ht.le).2.1 ω hω
  have hnorm : ‖innerNormal (φ t) euclideanMetric ω‖ = 1 := by
    rw [← metricNorm_euclidean (φ t ω)]
    exact metricNorm_innerNormal_eq_one hinj
      ((isRiemannianMetricFieldOn_iff euclideanMetric Set.univ).mp
        (isRiemannianMetricFieldOn_euclidean Set.univ) (φ t ω) trivial).2
  rw [hnorm, one_pow, mul_one]

/-- Every Willmore critical point of area `2πλ²` yields a stationary normal Willmore flow. -/
theorem isNormalWillmoreFlow_const_of_critical {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {lam : ℝ} {φ₀ : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    (hcrit : IsWillmoreCriticalPoint Ω φ₀)
    (harea : areaFunctional φ₀ euclideanMetric = 2 * Real.pi * lam ^ 2) :
    IsNormalWillmoreFlow Ω lam φ₀ (fun _ ↦ φ₀) := by
  rcases hcrit with ⟨himm, hproj, hbc⟩
  refine ⟨rfl, fun _ _ ↦ continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const _,
    fun _ _ ↦ himm, fun _ _ ↦ harea, fun t _ ω hω ↦ ?_, fun _ _ ↦ hbc⟩
  rw [deriv_const, hproj ω hω, neg_zero, zero_smul]

/-- Every Willmore critical point of area `2πλ²` yields a stationary area-preserving Willmore
flow. -/
theorem isAreaPreservingWillmoreFlow_const_of_critical {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {lam : ℝ} {φ₀ : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    (hcrit : IsWillmoreCriticalPoint Ω φ₀)
    (harea : areaFunctional φ₀ euclideanMetric = 2 * Real.pi * lam ^ 2) :
    IsAreaPreservingWillmoreFlow Ω lam φ₀ (fun _ ↦ φ₀) :=
  isAreaPreservingWillmoreFlow_of_normal (isNormalWillmoreFlow_const_of_critical hcrit harea)

/-- The open upper half-space `{x ∈ ℝ³ | 0 < x₂}`. -/
def upperHalfSpace3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | 0 < x 2}

/-- Explicit formula for `WillmoreFlow.upperHalfSpace3`. -/
theorem upperHalfSpace3_def :
    upperHalfSpace3 = {x : EuclideanSpace ℝ (Fin 3) | 0 < x 2} := by rfl

/-- Membership characterization for `WillmoreFlow.upperHalfSpace3`. -/
@[simp] theorem mem_upperHalfSpace3_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ upperHalfSpace3 ↔ 0 < x 2 := Iff.rfl

/-- The open upper half-space is open in `ℝ³`. -/
theorem isOpen_upperHalfSpace3 : IsOpen upperHalfSpace3 :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 2)

/-- The frontier of `upperHalfSpace3` is the horizontal plane `{x ∈ ℝ³ | x₂ = 0}`. -/
theorem frontier_upperHalfSpace3 :
    frontier upperHalfSpace3 = {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} := by
  ext x
  rw [frontier, isOpen_upperHalfSpace3.interior_eq]
  constructor
  · rintro ⟨hx_cl, hx_not⟩
    rw [mem_upperHalfSpace3_iff, not_lt] at hx_not
    have hx_nonneg : 0 ≤ x 2 := by
      have hsub : upperHalfSpace3 ⊆ {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 2} :=
        fun _ hy ↦ le_of_lt (mem_upperHalfSpace3_iff.mp hy)
      have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 2} :=
        isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)
      exact closure_minimal hsub hclosed hx_cl
    exact le_antisymm hx_not hx_nonneg
  · intro hx2
    have hx2' : x 2 = 0 := hx2
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by simp [hx2']⟩
    refine ⟨x + (ε / 2) • EuclideanSpace.single 2 1, ?_, ?_⟩
    · rw [mem_upperHalfSpace3_iff]
      simp [hx2', half_pos hε]
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, PiLp.norm_single,
        Real.norm_of_nonneg (half_pos hε).le]
      simp; linarith

private theorem hasInwardUnitNormalAt_upperHalfSpace3_iff {x ν : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 = 0) :
    TauCeti.PDE.HasInwardUnitNormalAt upperHalfSpace3 ν x ↔ ν = EuclideanSpace.single 2 1 := by
  rw [TauCeti.PDE.hasInwardUnitNormalAt_iff, frontier_upperHalfSpace3]
  constructor
  · rintro ⟨_, hnorm, ⟨ε, hε, hray⟩, htang⟩
    have hν2_pos : 0 < ν 2 := by
      have hr := hray (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
      rw [mem_upperHalfSpace3_iff] at hr
      have hval : (x + (ε / 2) • ν) 2 = (ε / 2) * ν 2 := by simp [hx]
      rw [hval] at hr
      exact pos_of_mul_pos_right hr (half_pos hε).le
    have horth_zero : ∀ τ : EuclideanSpace ℝ (Fin 3), ⟪τ, ν⟫ = 0 → τ 2 = 0 := by
      intro τ hτ
      obtain ⟨γ, _, hγ', hγ_ev⟩ := htang τ hτ
      have hcoord : HasDerivAt (fun r ↦ γ r 2) (τ 2) 0 := by
        have hproj : HasDerivAt ((EuclideanSpace.proj (2 : Fin 3)) ∘ γ)
            ((EuclideanSpace.proj (2 : Fin 3)) τ) 0 :=
          (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hγ'
        exact hproj
      have hzero_ev : (fun r ↦ γ r 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
        hγ_ev.mono fun r hr ↦ hr
      have h0 : HasDerivAt (fun r ↦ γ r 2) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero_ev
      exact hcoord.unique h0
    have hν0 : ν 0 = 0 := by
      let τ : EuclideanSpace ℝ (Fin 3) :=
        ν 2 • EuclideanSpace.single 0 1 - ν 0 • EuclideanSpace.single 2 1
      have hτ_orth : ⟪τ, ν⟫ = 0 := by
        simp [τ, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left]; ring
      simpa [τ] using horth_zero τ hτ_orth
    have hν1 : ν 1 = 0 := by
      let τ : EuclideanSpace ℝ (Fin 3) :=
        ν 2 • EuclideanSpace.single 1 1 - ν 1 • EuclideanSpace.single 2 1
      have hτ_orth : ⟪τ, ν⟫ = 0 := by
        simp [τ, inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left]; ring
      simpa [τ] using horth_zero τ hτ_orth
    have hsq : (ν 2) ^ 2 = 1 := by
      have h1 : ‖ν‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simp only [Real.norm_eq_abs, sq_abs, hν0, hν1, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add] at h1
      exact h1
    have hν2 : ν 2 = 1 := by nlinarith
    ext i; fin_cases i <;> simp [hν0, hν1, hν2]
  · intro hν
    subst hν
    refine ⟨hx, by simp, ⟨1, zero_lt_one, fun r hr ↦ ?_⟩, fun τ hτ ↦ ?_⟩
    · rw [mem_upperHalfSpace3_iff]
      simp [hx, hr.1]
    · have hτ2 : τ 2 = 0 := by simpa [EuclideanSpace.inner_single_right] using hτ
      refine ⟨fun r ↦ x + r • τ, by simp, ?_, Eventually.of_forall fun r ↦ ?_⟩
      · simpa using (hasDerivAt_id (0 : ℝ)).smul_const τ |>.const_add x
      · change (x + r • τ) 2 = 0
        simp [hx, hτ2]

/-- At every point of `{x₂ = 0}`, the canonical inward unit normal of `upperHalfSpace3`
is `e₂`. -/
theorem boundaryInwardUnitNormal_upperHalfSpace3 {x : EuclideanSpace ℝ (Fin 3)} (hx : x 2 = 0) :
    TauCeti.PDE.boundaryInwardUnitNormal upperHalfSpace3 x = EuclideanSpace.single 2 1 := by
  classical
  rw [TauCeti.PDE.boundaryInwardUnitNormal_def, isOpen_upperHalfSpace3.interior_eq]
  have hex : ∃ ν, TauCeti.PDE.HasInwardUnitNormalAt upperHalfSpace3 ν x :=
    ⟨EuclideanSpace.single 2 1, (hasInwardUnitNormalAt_upperHalfSpace3_iff hx).mpr rfl⟩
  rw [dite_eq_left hex]
  exact (hasInwardUnitNormalAt_upperHalfSpace3_iff hx).mp (Classical.choose_spec hex)

/-- At every point of `{x₂ = 0}`, the boundary second fundamental form of `upperHalfSpace3`
vanishes identically. -/
theorem boundarySecondFundamentalForm_upperHalfSpace3 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x 2 = 0) (v w : EuclideanSpace ℝ (Fin 3)) :
    SmoothBoundary.boundarySecondFundamentalForm upperHalfSpace3 x v w = 0 := by
  rw [SmoothBoundary.boundarySecondFundamentalForm_apply]
  have hcongr : fderivWithin ℝ (TauCeti.PDE.boundaryInwardUnitNormal upperHalfSpace3)
      (frontier upperHalfSpace3) x =
      fderivWithin ℝ (Function.const _ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
        (frontier upperHalfSpace3) x :=
    fderivWithin_congr
      (fun y hy ↦
        boundaryInwardUnitNormal_upperHalfSpace3 (by rwa [frontier_upperHalfSpace3] at hy))
      (boundaryInwardUnitNormal_upperHalfSpace3 hx)
  rw [hcongr, fderivWithin_const]
  simp

/-- Non-vacuity witness: `roundSphereInclusion` is an orthogonal free-boundary immersion in
`upperHalfSpace3`. -/
theorem isOrthogonalFreeBoundaryImmersion_roundSphere_upperHalfSpace3 :
    IsOrthogonalFreeBoundaryImmersion upperHalfSpace3 roundSphereInclusion := by
  refine ⟨?_, isImmersionOn_roundSphereInclusion Hemisphere.upperHemisphere, ?_, ?_⟩
  · rw [roundSphereInclusion_def]
    exact contMDiff_coe_sphere (m := 4)
  · intro ω hω
    rw [frontier_upperHalfSpace3, roundSphereInclusion_apply]
    exact Hemisphere.mem_hemisphereBoundary.mp hω
  · intro ω hω
    rw [conormalDerivVec_roundSphereInclusion_euclidean hω,
      Hemisphere.hemisphereInnerConormal_def, roundSphereInclusion_apply,
      boundaryInwardUnitNormal_upperHalfSpace3 (Hemisphere.mem_hemisphereBoundary.mp hω)]

/-- Non-vacuity witness: `roundSphereInclusion` is a Willmore critical point in `upperHalfSpace3`.
-/
theorem isWillmoreCriticalPoint_roundSphere_upperHalfSpace3 :
    IsWillmoreCriticalPoint upperHalfSpace3 roundSphereInclusion := by
  refine ⟨isOrthogonalFreeBoundaryImmersion_roundSphere_upperHalfSpace3, fun ω _ ↦ ?_, ?_⟩
  · have hW : willmoreOperator roundSphereInclusion euclideanMetric = fun _ ↦ 0 := by
      ext z; exact willmoreOperator_roundSphereInclusion_euclidean z
    rw [projHPerp_apply, hW, l2Inner_apply]
    simp
  · intro ω hω
    have hH : meanCurvature roundSphereInclusion euclideanMetric = fun _ ↦ 2 := by
      ext z; exact meanCurvature_roundSphereInclusion_euclidean z
    rw [hH, conormalDeriv_const, roundSphereInclusion_apply,
      boundarySecondFundamentalForm_upperHalfSpace3 (Hemisphere.mem_hemisphereBoundary.mp hω),
      zero_mul, add_zero]

/-- Non-vacuity witness: the constant family `t ↦ roundSphereInclusion` is a normal free-boundary
Willmore flow in `upperHalfSpace3` with `lam = 1`. -/
theorem isNormalWillmoreFlow_roundSphere_upperHalfSpace3 :
    IsNormalWillmoreFlow upperHalfSpace3 1 roundSphereInclusion
      (fun _ ↦ roundSphereInclusion) :=
  isNormalWillmoreFlow_const_of_critical isWillmoreCriticalPoint_roundSphere_upperHalfSpace3
    (by rw [areaFunctional_roundSphereInclusion_euclidean]; ring)

/-- Non-vacuity witness: the constant family `t ↦ roundSphereInclusion` is an area-preserving
free-boundary Willmore flow in `upperHalfSpace3` with `lam = 1`. -/
theorem isAreaPreservingWillmoreFlow_roundSphere_upperHalfSpace3 :
    IsAreaPreservingWillmoreFlow upperHalfSpace3 1 roundSphereInclusion
      (fun _ ↦ roundSphereInclusion) :=
  isAreaPreservingWillmoreFlow_of_normal isNormalWillmoreFlow_roundSphere_upperHalfSpace3

private theorem measurableSet_hemisphereBoundary :
    MeasurableSet Hemisphere.hemisphereBoundary := by
  have h : Hemisphere.hemisphereBoundary =
      {ω : Sphere2 | (ω : EuclideanSpace ℝ (Fin 3)) 2 = 0} := by
    ext ω; exact Hemisphere.mem_hemisphereBoundary
  rw [h]
  exact (isClosed_eq ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    continuous_const).measurableSet

private theorem measurableSet_upperHemisphere :
    MeasurableSet Hemisphere.upperHemisphere := by
  have h : Hemisphere.upperHemisphere =
      {ω : Sphere2 | 0 ≤ (ω : EuclideanSpace ℝ (Fin 3)) 2} := by
    ext ω; exact Hemisphere.mem_upperHemisphere
  rw [h]
  exact (isClosed_le continuous_const
    ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)).measurableSet

/-- Under the admissible boundary conditions `∂_η φ + φ h^S(ν, ν) = 0`,
`∂_η H + h^S(ν, ν) H = 0`, and `g(ξ, η) = 0`, the Willmore boundary first-variation integral
vanishes identically. -/
theorem willmore_boundary_variation_eq_zero
    {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3} {μB : Measure Sphere2}
    {φ dEtaφ hSnn gXiEta : Sphere2 → ℝ}
    (hbc_φ : ∀ ω ∈ Hemisphere.hemisphereBoundary, dEtaφ ω + φ ω * hSnn ω = 0)
    (hbc_H : ∀ ω ∈ Hemisphere.hemisphereBoundary,
      conormalDeriv f g (meanCurvature f g) ω + hSnn ω * meanCurvature f g ω = 0)
    (hbc_ξ : ∀ ω ∈ Hemisphere.hemisphereBoundary, gXiEta ω = 0) :
    ∫ ω in Hemisphere.hemisphereBoundary,
      (meanCurvature f g ω * dEtaφ ω - φ ω * conormalDeriv f g (meanCurvature f g) ω +
        (2 : ℝ)⁻¹ * (meanCurvature f g ω) ^ 2 * gXiEta ω) ∂μB = 0 := by
  have hzero : EqOn (fun ω ↦ meanCurvature f g ω * dEtaφ ω -
      φ ω * conormalDeriv f g (meanCurvature f g) ω +
      (2 : ℝ)⁻¹ * (meanCurvature f g ω) ^ 2 * gXiEta ω) (fun _ ↦ (0 : ℝ))
      Hemisphere.hemisphereBoundary := by
    intro ω hω
    dsimp only
    have h1 : dEtaφ ω = -(φ ω * hSnn ω) := eq_neg_of_add_eq_zero_left (hbc_φ ω hω)
    have h2 : conormalDeriv f g (meanCurvature f g) ω = -(hSnn ω * meanCurvature f g ω) :=
      eq_neg_of_add_eq_zero_left (hbc_H ω hω)
    rw [h1, h2, hbc_ξ ω hω]; ring
  rw [setIntegral_congr_fun measurableSet_hemisphereBoundary hzero, MeasureTheory.integral_zero]

/-- For the projected Willmore flow law `φ = -P_H^⊥(W)`, the interior Willmore pairing equals
`-∫_{𝕊²₊} (P_H^⊥ W)² dμ`. -/
theorem l2Inner_willmore_neg_projHPerp
    {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3} {φ : Sphere2 → ℝ}
    (hφ : ∀ ω ∈ Hemisphere.upperHemisphere,
      φ ω = -projHPerp f g (willmoreOperator f g) ω)
    (hWW : IntegrableOn (fun ω ↦ willmoreOperator f g ω * willmoreOperator f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hWH : IntegrableOn (fun ω ↦ willmoreOperator f g ω * meanCurvature f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hHH : IntegrableOn (fun ω ↦ meanCurvature f g ω * meanCurvature f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hHne : l2Inner f g (meanCurvature f g) (meanCurvature f g) ≠ 0) :
    l2Inner f g (willmoreOperator f g) φ =
      -∫ ω in Hemisphere.upperHemisphere,
        (projHPerp f g (willmoreOperator f g) ω) ^ 2 ∂pullbackAreaMeasure f g := by
  set W := willmoreOperator f g
  set P := projHPerp f g W
  have h1 : l2Inner f g W φ = -l2Inner f g W P := by
    rw [l2Inner_apply, l2Inner_apply, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_upperHemisphere fun ω hω ↦ ?_
    rw [hφ ω hω, mul_neg]
  have hWP : l2Inner f g W P = l2Inner f g P P :=
    l2Inner_self_projHPerp hWW hWH hHH hHne
  rw [h1, hWP, l2Inner_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_upperHemisphere fun ω _ ↦ (sq (P ω)).symm

/-- Algebraic Willmore energy dissipation identity: under the admissible boundary conditions and
flow velocity `φ = -P_H^⊥(W)`, the boundary variation vanishes and the total first variation
equals `-∫_{𝕊²₊} (P_H^⊥ W)² dμ ≤ 0`. -/
theorem willmore_energy_dissipation_algebra
    {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3} {μB : Measure Sphere2}
    {φ dEtaφ hSnn gXiEta : Sphere2 → ℝ}
    (hφ : ∀ ω ∈ Hemisphere.upperHemisphere,
      φ ω = -projHPerp f g (willmoreOperator f g) ω)
    (hWW : IntegrableOn (fun ω ↦ willmoreOperator f g ω * willmoreOperator f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hWH : IntegrableOn (fun ω ↦ willmoreOperator f g ω * meanCurvature f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hHH : IntegrableOn (fun ω ↦ meanCurvature f g ω * meanCurvature f g ω)
      Hemisphere.upperHemisphere (pullbackAreaMeasure f g))
    (hHne : l2Inner f g (meanCurvature f g) (meanCurvature f g) ≠ 0)
    (hbc_φ : ∀ ω ∈ Hemisphere.hemisphereBoundary, dEtaφ ω + φ ω * hSnn ω = 0)
    (hbc_H : ∀ ω ∈ Hemisphere.hemisphereBoundary,
      conormalDeriv f g (meanCurvature f g) ω + hSnn ω * meanCurvature f g ω = 0)
    (hbc_ξ : ∀ ω ∈ Hemisphere.hemisphereBoundary, gXiEta ω = 0) :
    (l2Inner f g (willmoreOperator f g) φ +
      (2 : ℝ)⁻¹ * ∫ ω in Hemisphere.hemisphereBoundary,
        (meanCurvature f g ω * dEtaφ ω - φ ω * conormalDeriv f g (meanCurvature f g) ω +
          (2 : ℝ)⁻¹ * (meanCurvature f g ω) ^ 2 * gXiEta ω) ∂μB =
      -∫ ω in Hemisphere.upperHemisphere,
        (projHPerp f g (willmoreOperator f g) ω) ^ 2 ∂pullbackAreaMeasure f g) ∧
      -∫ ω in Hemisphere.upperHemisphere,
        (projHPerp f g (willmoreOperator f g) ω) ^ 2 ∂pullbackAreaMeasure f g ≤ 0 := by
  have hb := willmore_boundary_variation_eq_zero (f := f) (g := g) (μB := μB) hbc_φ hbc_H hbc_ξ
  have hi := l2Inner_willmore_neg_projHPerp hφ hWW hWH hHH hHne
  refine ⟨by rw [hb, mul_zero, add_zero, hi], ?_⟩
  rw [neg_nonpos]
  exact setIntegral_nonneg measurableSet_upperHemisphere fun ω _ ↦ sq_nonneg _

end FreeBoundaryWillmoreFlow

/-! ### Section 3: Normal `L²`-Gradient, Geodesic Exponential, and Riemannian Barycenter -/

section NormalGradientAndBarycenter

/-- A geometric functional `F(f, g)` has normal `L²`-gradient `gradF` at `(f, g)` if every normal
variation `s ↦ f + s ψ ν̃` has derivative `⟪gradF, ψ⟫_{L²(𝕊²₊, f^* g)}` at `s = 0`. -/
def HasNormalL2Gradient (F : (Sphere2 → EuclideanSpace ℝ (Fin 3)) → MetricField3 → ℝ)
    (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) (gradF : Sphere2 → ℝ) : Prop :=
  ∀ ψ : Sphere2 → ℝ,
    HasDerivAt (fun s : ℝ ↦ F (fun ω ↦ f ω + s • (ψ ω • innerNormal f g ω)) g)
      (l2Inner f g gradF ψ) 0

/-- Explicit formula for `WillmoreFlow.HasNormalL2Gradient`. -/
theorem hasNormalL2Gradient_def (F : (Sphere2 → EuclideanSpace ℝ (Fin 3)) → MetricField3 → ℝ)
    (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) (gradF : Sphere2 → ℝ) :
    HasNormalL2Gradient F f g gradF =
      (∀ ψ : Sphere2 → ℝ,
        HasDerivAt (fun s : ℝ ↦ F (fun ω ↦ f ω + s • (ψ ω • innerNormal f g ω)) g)
          (l2Inner f g gradF ψ) 0) := by rfl

/-- Characterization of `WillmoreFlow.HasNormalL2Gradient`. -/
@[simp] theorem hasNormalL2Gradient_iff
    {F : (Sphere2 → EuclideanSpace ℝ (Fin 3)) → MetricField3 → ℝ}
    {f : Sphere2 → EuclideanSpace ℝ (Fin 3)} {g : MetricField3} {gradF : Sphere2 → ℝ} :
    HasNormalL2Gradient F f g gradF ↔
      ∀ ψ : Sphere2 → ℝ,
        HasDerivAt (fun s : ℝ ↦ F (fun ω ↦ f ω + s • (ψ ω • innerNormal f g ω)) g)
          (l2Inner f g gradF ψ) 0 := Iff.rfl

/-- Any constant functional has zero normal `L²`-gradient. -/
theorem hasNormalL2Gradient_const (c : ℝ) (f : Sphere2 → EuclideanSpace ℝ (Fin 3))
    (g : MetricField3) : HasNormalL2Gradient (fun _ _ ↦ c) f g (fun _ ↦ 0) := by
  intro ψ
  have h0 : l2Inner f g (fun _ ↦ 0) ψ = 0 := by simp [l2Inner_apply]
  rw [h0]
  exact hasDerivAt_const (0 : ℝ) c

/-- Canonical isometric embedding `ℝ² ↪ ℝ² × {0} ⊂ ℝ³`, `(x₀, x₁) ↦ (x₀, x₁, 0)`. -/
def embedPlane (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0, x 1, 0]

/-- Explicit formula for `WillmoreFlow.embedPlane`. -/
theorem embedPlane_def :
    embedPlane = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, x 1, 0] := by rfl

/-- Zero-th coordinate of `WillmoreFlow.embedPlane`. -/
@[simp] theorem embedPlane_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    embedPlane x 0 = x 0 := by rfl

/-- First coordinate of `WillmoreFlow.embedPlane`. -/
@[simp] theorem embedPlane_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    embedPlane x 1 = x 1 := by rfl

/-- Second coordinate of `WillmoreFlow.embedPlane`. -/
@[simp] theorem embedPlane_apply_two (x : EuclideanSpace ℝ (Fin 2)) :
    embedPlane x 2 = 0 := by rfl

/-- Horizontal coordinates of `WillmoreFlow.embedPlane`. -/
@[simp] theorem embedPlane_apply_castSucc (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    embedPlane x i.castSucc = x i := by
  fin_cases i <;> rfl

/-- `SmoothBoundary.proj2` is a left inverse to `embedPlane`. -/
theorem proj2_embedPlane (x : EuclideanSpace ℝ (Fin 2)) :
    SmoothBoundary.proj2 (embedPlane x) = x := by
  ext i
  rw [SmoothBoundary.proj2_apply, SmoothBoundary.proj2CLM_apply, embedPlane_apply_castSucc]

/-- `embedPlane` maps `0` to `0`. -/
@[simp] theorem embedPlane_zero : embedPlane 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- A point `x ∈ ℝ²` is a `g`-orthogonal projection of `p ∈ ℝ³` onto `ℝ² × {0}` if
`p - embedPlane x` is `g(embedPlane x)`-orthogonal to `e₀` and `e₁`. -/
def IsRiemannianPlaneProj (g : MetricField3) (p : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin 2, metricInner g (embedPlane x) (p - embedPlane x)
    (EuclideanSpace.single i.castSucc 1) = 0

/-- Explicit formula for `WillmoreFlow.IsRiemannianPlaneProj`. -/
theorem isRiemannianPlaneProj_def (g : MetricField3) (p : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsRiemannianPlaneProj g p x =
      (∀ i : Fin 2, metricInner g (embedPlane x) (p - embedPlane x)
        (EuclideanSpace.single i.castSucc 1) = 0) := by rfl

/-- Characterization of `WillmoreFlow.IsRiemannianPlaneProj`. -/
@[simp] theorem isRiemannianPlaneProj_iff {g : MetricField3} {p : EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 2)} :
    IsRiemannianPlaneProj g p x ↔
      ∀ i : Fin 2, metricInner g (embedPlane x) (p - embedPlane x)
        (EuclideanSpace.single i.castSucc 1) = 0 := Iff.rfl

/-- For the Euclidean metric, `x` is a Riemannian plane projection of `p` iff `x = proj2 p`. -/
theorem isRiemannianPlaneProj_euclidean_iff {p : EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 2)} :
    IsRiemannianPlaneProj euclideanMetric p x ↔ x = SmoothBoundary.proj2 p := by
  rw [isRiemannianPlaneProj_iff]
  constructor
  · intro h
    ext i
    have hi := h i
    rw [metricInner_euclidean, EuclideanSpace.inner_single_right, one_mul, PiLp.sub_apply,
      embedPlane_apply_castSucc] at hi
    simp only [starRingEnd_apply, star_trivial, sub_eq_zero] at hi
    rw [SmoothBoundary.proj2_apply, SmoothBoundary.proj2CLM_apply, hi]
  · intro hx i
    rw [metricInner_euclidean, EuclideanSpace.inner_single_right, one_mul, PiLp.sub_apply,
      embedPlane_apply_castSucc, hx, SmoothBoundary.proj2_apply, SmoothBoundary.proj2CLM_apply,
      sub_self, map_zero]

/-- The Riemannian orthogonal projection `ℝ³ → ℝ²` onto `ℝ² × {0}`, choosing the unique solution
in `disk2 2` when it exists and falling back to `SmoothBoundary.proj2` otherwise. -/
def riemannianPlaneProj (g : MetricField3) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if h : ∃! x ∈ SmoothBoundary.disk2 2, IsRiemannianPlaneProj g p x then
    Classical.choose h.exists
  else SmoothBoundary.proj2 p

/-- Explicit formula for `WillmoreFlow.riemannianPlaneProj`. -/
theorem riemannianPlaneProj_def (g : MetricField3) (p : EuclideanSpace ℝ (Fin 3)) :
    riemannianPlaneProj g p =
      by classical
         exact if h : ∃! x ∈ SmoothBoundary.disk2 2, IsRiemannianPlaneProj g p x then
           Classical.choose h.exists
         else SmoothBoundary.proj2 p := by rfl

/-- When `x ∈ disk2 2` is the unique Riemannian plane projection of `p` in `disk2 2`,
`riemannianPlaneProj g p` equals `x`. -/
theorem riemannianPlaneProj_eq_of_unique {g : MetricField3} {p : EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ SmoothBoundary.disk2 2)
    (hproj : IsRiemannianPlaneProj g p x)
    (huniq : ∀ y ∈ SmoothBoundary.disk2 2, IsRiemannianPlaneProj g p y → y = x) :
    riemannianPlaneProj g p = x := by
  classical
  have hex : ∃! y ∈ SmoothBoundary.disk2 2, IsRiemannianPlaneProj g p y :=
    ⟨x, ⟨hx, hproj⟩, fun y ⟨hy1, hy2⟩ ↦ huniq y hy1 hy2⟩
  rw [riemannianPlaneProj_def, dite_eq_left hex]
  obtain ⟨hy1, hy2⟩ := Classical.choose_spec hex.exists
  exact huniq _ hy1 hy2

/-- For the Euclidean metric, `riemannianPlaneProj` coincides identically with
`SmoothBoundary.proj2`. -/
theorem riemannianPlaneProj_euclidean (p : EuclideanSpace ℝ (Fin 3)) :
    riemannianPlaneProj euclideanMetric p = SmoothBoundary.proj2 p := by
  classical
  rw [riemannianPlaneProj_def]
  split_ifs with h
  · exact isRiemannianPlaneProj_euclidean_iff.mp (Classical.choose_spec h.exists).2
  · rfl

/-- A `C²` ambient geodesic `γ` in `(ℝ³, g)` on `[0, 1]` with `γ(0) = x` and `γ'(0) = v`. -/
def IsAmbientGeodesic (g : MetricField3) (x v : EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  γ 0 = x ∧ deriv γ 0 = v ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 γ t) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      deriv (deriv γ) t + christoffelVec g (γ t) (deriv γ t) (deriv γ t) = 0

/-- Explicit formula for `WillmoreFlow.IsAmbientGeodesic`. -/
theorem isAmbientGeodesic_def (g : MetricField3) (x v : EuclideanSpace ℝ (Fin 3))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsAmbientGeodesic g x v γ =
      (γ 0 = x ∧ deriv γ 0 = v ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 γ t) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          deriv (deriv γ) t + christoffelVec g (γ t) (deriv γ t) (deriv γ t) = 0) := by rfl

/-- Characterization of `WillmoreFlow.IsAmbientGeodesic`. -/
@[simp] theorem isAmbientGeodesic_iff {g : MetricField3} {x v : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsAmbientGeodesic g x v γ ↔
      γ 0 = x ∧ deriv γ 0 = v ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 γ t) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          deriv (deriv γ) t + christoffelVec g (γ t) (deriv γ t) (deriv γ t) = 0 := Iff.rfl

/-- Every ambient geodesic is `C²` on `[0, 1]`. -/
theorem IsAmbientGeodesic.contDiffOn {g : MetricField3} {x v : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsAmbientGeodesic g x v γ) :
    ContDiffOn ℝ 2 γ (Set.Icc 0 1) :=
  fun t ht ↦ (hγ.2.2.1 t ht).contDiffWithinAt

private theorem differentiableAt_deriv_of_contDiffAt_two {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hγ : ContDiffAt ℝ 2 γ t) : DifferentiableAt ℝ (deriv γ) t := by
  have hsucc : ContDiffAt ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) γ t := by
    have h2 : (((1 : ℕ) : WithTop ℕ∞) + 1) = (2 : WithTop ℕ∞) := by decide
    rw [h2]
    exact hγ
  obtain ⟨f', ⟨u, hu, hf'⟩, hcont⟩ := (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hsucc
  have heq : deriv γ =ᶠ[𝓝 t] fun s ↦ f' s 1 := by
    filter_upwards [hu] with s hs
    exact (hf' s hs).hasDerivAt.deriv
  have hdiff_eval : DifferentiableAt ℝ (fun s ↦ f' s 1) t :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (1 : ℝ)).differentiableAt.comp t
      (hcont.differentiableAt (by decide))
  exact hdiff_eval.congr_of_eventuallyEq heq

private theorem eq_on_Icc_of_deriv_eq_zero {h : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ h s)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv h s = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : h t = h 0 := by
  refine (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hdiff s hs).differentiableWithinAt) (fun s hs ↦ ?_) ht ⟨le_rfl, zero_le_one⟩
  have h1 : fderivWithin ℝ h (Set.Icc 0 1) s = fderiv ℝ h s :=
    (hdiff s hs).fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  rw [h1]
  refine ContinuousLinearMap.ext fun r ↦ ?_
  rw [fderiv_eq_smul_deriv, hderiv s hs, smul_zero, zero_apply]

/-- For the Euclidean metric, `γ` is an ambient geodesic with initial data `(x, v)` iff `γ` is
`C²` at every point of `[0, 1]` and coincides with the straight line `t ↦ x + t • v` on `[0, 1]`.
-/
theorem isAmbientGeodesic_euclidean_iff {x v : EuclideanSpace ℝ (Fin 3)}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsAmbientGeodesic euclideanMetric x v γ ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 γ t) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = x + t • v := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · rintro ⟨hγ0, hγ'0, hreg, hode⟩
    refine ⟨hreg, ?_⟩
    have hdiff_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t :=
      fun t ht ↦ (hreg t ht).differentiableAt (by decide)
    have hdiff_γ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv γ) t :=
      fun t ht ↦ differentiableAt_deriv_of_contDiffAt_two (hreg t ht)
    have hderiv_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t = v := by
      intro t ht
      have heq := eq_on_Icc_of_deriv_eq_zero hdiff_γ'
        (fun s hs ↦ by
          have h := hode s hs
          rw [christoffelVec_euclidean, add_zero] at h
          exact h) ht
      rw [heq, hγ'0]
    intro t ht
    let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ γ s - (x + s • v)
    have hδ_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ δ s := fun s hs ↦
      (hdiff_γ s hs).sub ((differentiableAt_id.smul_const v).const_add x)
    have hδ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv δ s = 0 := by
      intro s hs
      have h1 : HasDerivAt γ (deriv γ s) s := (hdiff_γ s hs).hasDerivAt
      have h2 : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
        simpa using (hasDerivAt_id s).smul_const v |>.const_add x
      have hsub : HasDerivAt δ (deriv γ s - v) s := h1.sub h2
      rw [hsub.deriv, hderiv_const s hs, sub_self]
    have hδ_const := eq_on_Icc_of_deriv_eq_zero hδ_diff hδ_deriv ht
    have hδ0 : δ 0 = 0 := by simp [δ, hγ0]
    exact sub_eq_zero.mp (hδ_const.trans hδ0)
  · rintro ⟨hreg, hline⟩
    have hdiff_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t :=
      fun t ht ↦ (hreg t ht).differentiableAt (by decide)
    have hdiff_γ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv γ) t :=
      fun t ht ↦ differentiableAt_deriv_of_contDiffAt_two (hreg t ht)
    have hderiv_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t = v := by
      intro t ht
      have h1 : HasDerivWithinAt γ (deriv γ t) (Set.Icc 0 1) t :=
        (hdiff_γ t ht).hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt γ v (Set.Icc 0 1) t := by
        have hlin : HasDerivWithinAt (fun s : ℝ ↦ x + s • v) v (Set.Icc 0 1) t := by
          simpa using ((hasDerivAt_id t).smul_const v |>.const_add x).hasDerivWithinAt
        exact hlin.congr (fun s hs ↦ hline s hs) (hline t ht)
      exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv (Set.Icc 0 1) h1 h2
    refine ⟨by simpa using hline 0 h0_mem, hderiv_eq 0 h0_mem, hreg, fun t ht ↦ ?_⟩
    rw [christoffelVec_euclidean, add_zero]
    have h1 : HasDerivWithinAt (deriv γ) (deriv (deriv γ) t) (Set.Icc 0 1) t :=
      (hdiff_γ' t ht).hasDerivAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt (deriv γ) 0 (Set.Icc 0 1) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 1) v).congr (fun s hs ↦ hderiv_eq s hs)
        (hderiv_eq t ht)
    exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv (Set.Icc 0 1) h1 h2

/-- The ambient geodesic exponential map `exp_x^g(v) = γ(1)` in `(ℝ³, g)`, with Euclidean fallback
`x + v` when no geodesic on `[0, 1]` exists. -/
def ambientExp (g : MetricField3) (x v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : ∃ γ, IsAmbientGeodesic g x v γ then (Classical.choose h) 1 else x + v

/-- Explicit formula for `WillmoreFlow.ambientExp`. -/
theorem ambientExp_def (g : MetricField3) (x v : EuclideanSpace ℝ (Fin 3)) :
    ambientExp g x v =
      by classical
         exact if h : ∃ γ, IsAmbientGeodesic g x v γ then
           (Classical.choose h) 1
         else x + v := by rfl

/-- For the Euclidean metric, the ambient exponential map is `exp_x(v) = x + v`. -/
theorem ambientExp_euclidean (x v : EuclideanSpace ℝ (Fin 3)) :
    ambientExp euclideanMetric x v = x + v := by
  classical
  have hex : ∃ γ, IsAmbientGeodesic euclideanMetric x v γ := by
    refine ⟨fun t ↦ x + t • v, isAmbientGeodesic_euclidean_iff.mpr ⟨fun t _ ↦ ?_, fun _ _ ↦ rfl⟩⟩
    exact contDiff_const.add (contDiff_id.smul contDiff_const) |>.contDiffAt
  rw [ambientExp_def, dite_eq_left hex]
  have hspec := (isAmbientGeodesic_euclidean_iff.mp (Classical.choose_spec hex)).2 1
    ⟨zero_le_one, le_rfl⟩
  simpa using hspec

/-- The ambient geodesic logarithm map `log_x^g(y)`, choosing the unique `v` with `exp_x^g(v) = y`
when it exists and falling back to `y - x` otherwise. -/
def ambientLog (g : MetricField3) (x y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : ∃! v, ambientExp g x v = y then Classical.choose h.exists else y - x

/-- Explicit formula for `WillmoreFlow.ambientLog`. -/
theorem ambientLog_def (g : MetricField3) (x y : EuclideanSpace ℝ (Fin 3)) :
    ambientLog g x y =
      by classical
         exact if h : ∃! v, ambientExp g x v = y then
           Classical.choose h.exists
         else y - x := by rfl

/-- For the Euclidean metric, the ambient logarithm map is `log_x(y) = y - x`. -/
theorem ambientLog_euclidean (x y : EuclideanSpace ℝ (Fin 3)) :
    ambientLog euclideanMetric x y = y - x := by
  classical
  rw [ambientLog_def]
  split_ifs with h
  · have hv : ambientExp euclideanMetric x (Classical.choose h.exists) = y :=
      Classical.choose_spec h.exists
    rw [ambientExp_euclidean] at hv
    exact eq_sub_of_add_eq' hv
  · rfl

/-- The Riemannian barycenter vector field on `ℝ²` associated to `(f, g)`. -/
def barycenterMap (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  riemannianPlaneProj g
    (embedPlane x + (areaFunctional f g)⁻¹ •
      ∫ ω in Hemisphere.upperHemisphere,
        ambientLog g (embedPlane x) (f ω) ∂pullbackAreaMeasure f g) - x

/-- Explicit formula for `WillmoreFlow.barycenterMap`. -/
theorem barycenterMap_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    barycenterMap f g = fun x ↦
      riemannianPlaneProj g
        (embedPlane x + (areaFunctional f g)⁻¹ •
          ∫ ω in Hemisphere.upperHemisphere,
            ambientLog g (embedPlane x) (f ω) ∂pullbackAreaMeasure f g) - x := by rfl

/-- Pointwise evaluation of `WillmoreFlow.barycenterMap`. -/
@[simp] theorem barycenterMap_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    barycenterMap f g x =
      riemannianPlaneProj g
        (embedPlane x + (areaFunctional f g)⁻¹ •
          ∫ ω in Hemisphere.upperHemisphere,
            ambientLog g (embedPlane x) (f ω) ∂pullbackAreaMeasure f g) - x := by rfl

/-- A point `x ∈ ℝ²` is a Riemannian barycenter of `(f, g)` if `barycenterMap f g x = 0`. -/
def IsRiemannianBarycenter (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  barycenterMap f g x = 0

/-- Explicit formula for `WillmoreFlow.IsRiemannianBarycenter`. -/
theorem isRiemannianBarycenter_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsRiemannianBarycenter f g x = (barycenterMap f g x = 0) := by rfl

/-- Characterization of `WillmoreFlow.IsRiemannianBarycenter`. -/
@[simp] theorem isRiemannianBarycenter_iff {f : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {g : MetricField3} {x : EuclideanSpace ℝ (Fin 2)} :
    IsRiemannianBarycenter f g x ↔ barycenterMap f g x = 0 := Iff.rfl

/-- The canonical Riemannian barycenter of `(f, g)` in `disk2 1`, returning `0` when no unique
barycenter exists in `disk2 1`. -/
def riemannianBarycenter (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    EuclideanSpace ℝ (Fin 2) := by
  classical
  exact if h : ∃! x ∈ SmoothBoundary.disk2 1, IsRiemannianBarycenter f g x then
    Classical.choose h.exists
  else 0

/-- Explicit formula for `WillmoreFlow.riemannianBarycenter`. -/
theorem riemannianBarycenter_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    riemannianBarycenter f g =
      by classical
         exact if h : ∃! x ∈ SmoothBoundary.disk2 1, IsRiemannianBarycenter f g x then
           Classical.choose h.exists
         else 0 := by rfl

/-- When `x ∈ disk2 1` is the unique Riemannian barycenter in `disk2 1`, `riemannianBarycenter`
equals `x`. -/
theorem riemannianBarycenter_eq_of_unique {f : Sphere2 → EuclideanSpace ℝ (Fin 3)}
    {g : MetricField3} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ SmoothBoundary.disk2 1) (hb : IsRiemannianBarycenter f g x)
    (huniq : ∀ y ∈ SmoothBoundary.disk2 1, IsRiemannianBarycenter f g y → y = x) :
    riemannianBarycenter f g = x := by
  classical
  have hex : ∃! y ∈ SmoothBoundary.disk2 1, IsRiemannianBarycenter f g y :=
    ⟨x, ⟨hx, hb⟩, fun y ⟨hy1, hy2⟩ ↦ huniq y hy1 hy2⟩
  rw [riemannianBarycenter_def, dite_eq_left hex]
  obtain ⟨hy1, hy2⟩ := Classical.choose_spec hex.exists
  exact huniq _ hy1 hy2

private theorem sphereSurfaceMeasure_upperHemisphere_lt_top :
    sphereSurfaceMeasure Hemisphere.upperHemisphere < ⊤ := by
  have hne : (sphereSurfaceMeasure Hemisphere.upperHemisphere).toReal ≠ 0 := by
    rw [sphereSurfaceMeasure_upperHemisphere]
    positivity
  exact lt_top_iff_ne_top.mpr (fun htop ↦ hne (by rw [htop]; simp))

/-- On the round Euclidean upper hemisphere, `barycenterMap` equals `x ↦ -x`. -/
theorem barycenterMap_roundSphere_euclidean (x : EuclideanSpace ℝ (Fin 2)) :
    barycenterMap roundSphereInclusion euclideanMetric x = -x := by
  rw [barycenterMap_apply, riemannianPlaneProj_euclidean,
    pullbackAreaMeasure_roundSphereInclusion_euclidean,
    areaFunctional_roundSphereInclusion_euclidean]
  have hlog : (fun ω : Sphere2 ↦ ambientLog euclideanMetric (embedPlane x)
      (roundSphereInclusion ω)) =
      fun ω : Sphere2 ↦ (ω : EuclideanSpace ℝ (Fin 3)) - embedPlane x := by
    ext ω; rw [ambientLog_euclidean, roundSphereInclusion_apply]
  rw [hlog]
  have hfin : sphereSurfaceMeasure Hemisphere.upperHemisphere ≠ ⊤ :=
    sphereSurfaceMeasure_upperHemisphere_lt_top.ne
  have hint_id : IntegrableOn (fun ω : Sphere2 ↦ (ω : EuclideanSpace ℝ (Fin 3)))
      Hemisphere.upperHemisphere sphereSurfaceMeasure := by
    have : IsFiniteMeasure (sphereSurfaceMeasure.restrict Hemisphere.upperHemisphere) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact sphereSurfaceMeasure_upperHemisphere_lt_top⟩
    exact (continuous_subtype_val.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hint_const : IntegrableOn (fun _ : Sphere2 ↦ embedPlane x)
      Hemisphere.upperHemisphere sphereSurfaceMeasure :=
    integrableOn_const (hs := hfin)
  rw [integral_sub hint_id hint_const, setIntegral_const, Measure.real,
    sphereSurfaceMeasure_upperHemisphere]
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hsimp : embedPlane x + (2 * Real.pi)⁻¹ •
      ((∫ ω in Hemisphere.upperHemisphere, (ω : EuclideanSpace ℝ (Fin 3)) ∂sphereSurfaceMeasure) -
        (2 * Real.pi) • embedPlane x) =
      (2 * Real.pi)⁻¹ • ∫ ω in Hemisphere.upperHemisphere,
        (ω : EuclideanSpace ℝ (Fin 3)) ∂sphereSurfaceMeasure := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ h2pi, one_smul]
    abel
  rw [hsimp]
  have hproj_zero : SmoothBoundary.proj2
      ((2 * Real.pi)⁻¹ • ∫ ω in Hemisphere.upperHemisphere,
        (ω : EuclideanSpace ℝ (Fin 3)) ∂sphereSurfaceMeasure) = 0 := by
    ext i
    rw [SmoothBoundary.proj2_apply, map_smul, PiLp.smul_apply, smul_eq_mul,
      SmoothBoundary.proj2CLM_apply]
    have hcoord : (∫ ω in Hemisphere.upperHemisphere,
        (ω : EuclideanSpace ℝ (Fin 3)) ∂sphereSurfaceMeasure) i.castSucc =
        ∫ ω in Hemisphere.upperHemisphere,
          (ω : EuclideanSpace ℝ (Fin 3)) i.castSucc ∂sphereSurfaceMeasure := by
      simpa using (EuclideanSpace.proj i.castSucc).integral_comp_comm hint_id |>.symm
    have hl2 : ∫ ω in Hemisphere.upperHemisphere,
        (ω : EuclideanSpace ℝ (Fin 3)) i.castSucc ∂sphereSurfaceMeasure = 0 := by
      have h := PerturbedSurface.l2Inner_roundSphere_const_coord (i := i.castSucc) (by
        fin_cases i <;> decide)
      rw [l2Inner_apply, pullbackAreaMeasure_roundSphereInclusion_euclidean] at h
      simpa [one_mul] using h
    rw [hcoord, hl2, mul_zero]; rfl
  rw [hproj_zero, zero_sub]

/-- On the round Euclidean upper hemisphere, `barycenterMap` vanishes at the origin `0`. -/
theorem barycenterMap_roundSphere_euclidean_zero :
    barycenterMap roundSphereInclusion euclideanMetric 0 = 0 := by
  rw [barycenterMap_roundSphere_euclidean, neg_zero]

/-- On the round Euclidean upper hemisphere, `x` is a Riemannian barycenter iff `x = 0`. -/
theorem isRiemannianBarycenter_roundSphere_euclidean_iff (x : EuclideanSpace ℝ (Fin 2)) :
    IsRiemannianBarycenter roundSphereInclusion euclideanMetric x ↔ x = 0 := by
  rw [isRiemannianBarycenter_iff, barycenterMap_roundSphere_euclidean, neg_eq_zero]

/-- The origin `0` is a Riemannian barycenter of the round Euclidean upper hemisphere. -/
theorem isRiemannianBarycenter_roundSphere_euclidean :
    IsRiemannianBarycenter roundSphereInclusion euclideanMetric 0 :=
  (isRiemannianBarycenter_roundSphere_euclidean_iff 0).mpr rfl

/-- The canonical Riemannian barycenter of the round Euclidean upper hemisphere is `0`. -/
theorem riemannianBarycenter_roundSphere_euclidean :
    riemannianBarycenter roundSphereInclusion euclideanMetric = 0 :=
  riemannianBarycenter_eq_of_unique
    (by rw [SmoothBoundary.mem_disk2_iff, norm_zero]; norm_num)
    isRiemannianBarycenter_roundSphere_euclidean
    (fun y _ hy ↦ (isRiemannianBarycenter_roundSphere_euclidean_iff y).mp hy)

end NormalGradientAndBarycenter

end WillmoreFlow

end

end
