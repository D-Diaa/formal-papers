module

public import PaperLib.Geometry.Sphere.HemisphereParity
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Perturbed Surfaces in Three-Dimensional Euclidean Space with Ambient Metrics

Intrinsic differential geometry of immersed surfaces `f : 𝕊² → ℝ³` with pullback metric `f^* g`
induced by an ambient Riemannian metric field `g : ℝ³ → M₃(ℝ)`: Christoffel symbols, Ricci tensor,
radial graphs, positively oriented sphere tangent frames, pullback Gram matrix, area density,
pullback area measure, and round unit sphere and hemisphere surface areas. Standard Lean axioms
only.

## Main declarations

- **Ambient metrics (`AmbientMetric`)**: `MetricField3`, `euclideanMetric`,
  `IsRiemannianMetricFieldOn`, `metricInner`, `metricNorm`, `christoffel`, `christoffelVec`,
  `ricciMatrix`, `ricciEval`.
- **Pullback metric & area (`SpherePullback`)**: `Sphere2`, `roundSphereInclusion`, `radialGraph`,
  `cross3`, `sphereDiff`, `IsImmersionOn`, `pullbackMetric`, `finrank_tangentSpace_sphere2`,
  `posOrientedSphereONB`, `pullbackGramMatrix`, `areaDensity`, `sphereSurfaceMeasure`,
  `pullbackAreaMeasure`, `areaFunctional`, `sphereSurfaceMeasure_total`,
  `sphereSurfaceMeasure_upperHemisphere`, `sphereSurfaceMeasure_hemisphereBoundary`,
  `areaFunctional_roundSphereInclusion_euclidean`.
-/

public section

noncomputable section

open Bundle Metric Set Topology MeasureTheory Filter
open scoped RealInnerProductSpace Manifold Matrix

namespace PerturbedSurface

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Ambient Riemannian metric fields on `ℝ³` -/

section AmbientMetric

/-- A `3 × 3` matrix-valued metric tensor field on `ℝ³`. -/
abbrev MetricField3 := EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ

/-- The constant Euclidean identity metric field on `ℝ³`. -/
def euclideanMetric : MetricField3 := fun _ ↦ 1

/-- Explicit formula for `PerturbedSurface.euclideanMetric`. -/
theorem euclideanMetric_def : euclideanMetric = fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- Pointwise evaluation of `PerturbedSurface.euclideanMetric`. -/
@[simp] theorem euclideanMetric_apply (y : EuclideanSpace ℝ (Fin 3)) : euclideanMetric y = 1 := by
  rfl

/-- A matrix field `g` is a Riemannian metric field on `U ⊆ ℝ³` when `g y` is symmetric and
positive definite at every `y ∈ U`. -/
def IsRiemannianMetricFieldOn (g : MetricField3) (U : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ y ∈ U, (g y).IsSymm ∧ (g y).PosDef

/-- Explicit formula for `PerturbedSurface.IsRiemannianMetricFieldOn`. -/
theorem isRiemannianMetricFieldOn_def (g : MetricField3) (U : Set (EuclideanSpace ℝ (Fin 3))) :
    IsRiemannianMetricFieldOn g U = ∀ y ∈ U, (g y).IsSymm ∧ (g y).PosDef := by rfl

/-- Characterization of `PerturbedSurface.IsRiemannianMetricFieldOn`. -/
@[simp] theorem isRiemannianMetricFieldOn_iff (g : MetricField3)
    (U : Set (EuclideanSpace ℝ (Fin 3))) :
    IsRiemannianMetricFieldOn g U ↔ ∀ y ∈ U, (g y).IsSymm ∧ (g y).PosDef := Iff.rfl

/-- The Euclidean metric is a Riemannian metric field on any subset `U ⊆ ℝ³`. -/
theorem isRiemannianMetricFieldOn_euclidean (U : Set (EuclideanSpace ℝ (Fin 3))) :
    IsRiemannianMetricFieldOn euclideanMetric U := fun _ _ ↦ ⟨Matrix.isSymm_one, Matrix.PosDef.one⟩

/-- The ambient inner product `g(y)(v, w) = vᵀ g(y) w` on `ℝ³`. -/
def metricInner (g : MetricField3) (y v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dotProduct v.ofLp ((g y).mulVec w.ofLp)

/-- Explicit formula for `PerturbedSurface.metricInner`. -/
theorem metricInner_def (g : MetricField3) :
    metricInner g = fun y v w ↦ dotProduct v.ofLp ((g y).mulVec w.ofLp) := by rfl

/-- Pointwise evaluation of `PerturbedSurface.metricInner`. -/
@[simp] theorem metricInner_apply (g : MetricField3) (y v w : EuclideanSpace ℝ (Fin 3)) :
    metricInner g y v w = dotProduct v.ofLp ((g y).mulVec w.ofLp) := by rfl

/-- The ambient norm `|v|_{g(y)} = √(g(y)(v, v))` on `ℝ³`. -/
def metricNorm (g : MetricField3) (y v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (metricInner g y v v)

/-- Explicit formula for `PerturbedSurface.metricNorm`. -/
theorem metricNorm_def (g : MetricField3) :
    metricNorm g = fun y v ↦ Real.sqrt (metricInner g y v v) := by rfl

/-- Pointwise evaluation of `PerturbedSurface.metricNorm`. -/
@[simp] theorem metricNorm_apply (g : MetricField3) (y v : EuclideanSpace ℝ (Fin 3)) :
    metricNorm g y v = Real.sqrt (metricInner g y v v) := by rfl

/-- For the Euclidean metric, `metricInner` equals the standard inner product. -/
theorem metricInner_euclidean (y v w : EuclideanSpace ℝ (Fin 3)) :
    metricInner euclideanMetric y v w = ⟪v, w⟫ := by
  rw [metricInner_apply, euclideanMetric_apply, Matrix.one_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

/-- For the Euclidean metric, `metricNorm` equals the standard Euclidean norm. -/
theorem metricNorm_euclidean (y v : EuclideanSpace ℝ (Fin 3)) :
    metricNorm euclideanMetric y v = ‖v‖ := by
  rw [metricNorm_apply, metricInner_euclidean, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg v)]

/-- When `g y` is symmetric, `metricInner g y` is symmetric in `v` and `w`. -/
theorem metricInner_comm {g : MetricField3} {y : EuclideanSpace ℝ (Fin 3)}
    (hsym : (g y).IsSymm) (v w : EuclideanSpace ℝ (Fin 3)) :
    metricInner g y v w = metricInner g y w v := by
  rw [metricInner_apply, metricInner_apply, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]

/-- Left scalar linearity of `PerturbedSurface.metricInner`. -/
theorem metricInner_smul_left (g : MetricField3) (y : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) : metricInner g y (c • v) w = c * metricInner g y v w := by
  simp [smul_dotProduct]

/-- Right scalar linearity of `PerturbedSurface.metricInner`. -/
theorem metricInner_smul_right (g : MetricField3) (y : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) : metricInner g y v (c • w) = c * metricInner g y v w := by
  simp [Matrix.mulVec_smul, dotProduct_smul]

/-- Left zero law for `PerturbedSurface.metricInner`. -/
theorem metricInner_zero_left (g : MetricField3) (y w : EuclideanSpace ℝ (Fin 3)) :
    metricInner g y 0 w = 0 := by simp

/-- When `g y` is positive definite, `metricInner g y v v > 0` for `v ≠ 0`. -/
theorem metricInner_self_pos {g : MetricField3} {y v : EuclideanSpace ℝ (Fin 3)}
    (hpos : (g y).PosDef) (hv : v ≠ 0) : 0 < metricInner g y v v := by
  rw [metricInner_apply]
  simpa [star_trivial] using hpos.dotProduct_mulVec_pos (fun h ↦ hv (WithLp.ofLp_injective 2 h))

/-- When `g y` is positive definite, `metricInner g y v v ≥ 0`. -/
theorem metricInner_self_nonneg {g : MetricField3} {y : EuclideanSpace ℝ (Fin 3)}
    (hpos : (g y).PosDef) (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ metricInner g y v v :=
  if hv : v = 0 then by subst hv; simp else (metricInner_self_pos hpos hv).le

/-- When `g y` is positive definite, `metricNorm g y v > 0` for `v ≠ 0`. -/
theorem metricNorm_pos {g : MetricField3} {y v : EuclideanSpace ℝ (Fin 3)}
    (hpos : (g y).PosDef) (hv : v ≠ 0) : 0 < metricNorm g y v :=
  Real.sqrt_pos.mpr (metricInner_self_pos hpos hv)

/-- Christoffel symbols `Γᵏᵢⱼ(y)` of an ambient metric field `g` on `ℝ³`. -/
def christoffel (g : MetricField3) (y : EuclideanSpace ℝ (Fin 3)) (k i j : Fin 3) : ℝ :=
  (2 : ℝ)⁻¹ * ∑ m : Fin 3, (g y)⁻¹ k m *
    (fderiv ℝ (fun z ↦ g z j m) y (EuclideanSpace.single i 1) +
     fderiv ℝ (fun z ↦ g z i m) y (EuclideanSpace.single j 1) -
     fderiv ℝ (fun z ↦ g z i j) y (EuclideanSpace.single m 1))

/-- Explicit formula for `PerturbedSurface.christoffel`. -/
theorem christoffel_def (g : MetricField3) :
    christoffel g = fun y k i j ↦ (2 : ℝ)⁻¹ * ∑ m : Fin 3, (g y)⁻¹ k m *
      (fderiv ℝ (fun z ↦ g z j m) y (EuclideanSpace.single i 1) +
       fderiv ℝ (fun z ↦ g z i m) y (EuclideanSpace.single j 1) -
       fderiv ℝ (fun z ↦ g z i j) y (EuclideanSpace.single m 1)) := by rfl

/-- Pointwise evaluation of `PerturbedSurface.christoffel`. -/
@[simp] theorem christoffel_apply (g : MetricField3) (y : EuclideanSpace ℝ (Fin 3))
    (k i j : Fin 3) : christoffel g y k i j = (2 : ℝ)⁻¹ * ∑ m : Fin 3, (g y)⁻¹ k m *
      (fderiv ℝ (fun z ↦ g z j m) y (EuclideanSpace.single i 1) +
       fderiv ℝ (fun z ↦ g z i m) y (EuclideanSpace.single j 1) -
       fderiv ℝ (fun z ↦ g z i j) y (EuclideanSpace.single m 1)) := by rfl

/-- Symmetry `Γᵏᵢⱼ = Γᵏⱼᵢ` of the Christoffel symbols when `g` is symmetric near `y`. -/
theorem christoffel_symm {g : MetricField3} {y : EuclideanSpace ℝ (Fin 3)}
    (hsym : ∀ᶠ z in 𝓝 y, (g z).IsSymm) (k i j : Fin 3) :
    christoffel g y k i j = christoffel g y k j i := by
  rw [christoffel_apply, christoffel_apply]
  have heq : (fun z ↦ g z i j) =ᶠ[𝓝 y] (fun z ↦ g z j i) := by
    filter_upwards [hsym] with z hz; exact Matrix.IsSymm.apply hz j i
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [heq.fderiv_eq, add_comm (fderiv ℝ (fun z ↦ g z j m) y (EuclideanSpace.single i 1))]

/-- All Christoffel symbols of the Euclidean metric vanish identically. -/
theorem christoffel_euclidean (y : EuclideanSpace ℝ (Fin 3)) (k i j : Fin 3) :
    christoffel euclideanMetric y k i j = 0 := by simp

/-- Bilinear Christoffel vector `Γ(y)(v, w) = ∑ᵢⱼ Γᵏᵢⱼ(y) vⁱ wʲ eₖ`. -/
def christoffelVec (g : MetricField3) (y v w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k : Fin 3 ↦ ∑ i : Fin 3, ∑ j : Fin 3, christoffel g y k i j * v i * w j)

/-- Explicit formula for `PerturbedSurface.christoffelVec`. -/
theorem christoffelVec_def (g : MetricField3) :
    christoffelVec g = fun y v w ↦ WithLp.toLp 2 (fun k : Fin 3 ↦
      ∑ i : Fin 3, ∑ j : Fin 3, christoffel g y k i j * v i * w j) := by rfl

/-- Coordinate evaluation of `PerturbedSurface.christoffelVec`. -/
@[simp] theorem christoffelVec_apply (g : MetricField3) (y v w : EuclideanSpace ℝ (Fin 3))
    (k : Fin 3) : christoffelVec g y v w k =
      ∑ i : Fin 3, ∑ j : Fin 3, christoffel g y k i j * v i * w j := by rfl

/-- The Christoffel vector of the Euclidean metric vanishes identically. -/
theorem christoffelVec_euclidean (y v w : EuclideanSpace ℝ (Fin 3)) :
    christoffelVec euclideanMetric y v w = 0 := by ext k; simp

/-- The ambient Ricci curvature matrix `Rᵢⱼ(y)` in standard coordinates on `ℝ³`. -/
def ricciMatrix (g : MetricField3) (y : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∑ k : Fin 3,
    (fderiv ℝ (fun z ↦ christoffel g z k i j) y (EuclideanSpace.single k 1) -
     fderiv ℝ (fun z ↦ christoffel g z k i k) y (EuclideanSpace.single j 1) +
     ∑ l : Fin 3, (christoffel g y k k l * christoffel g y l i j -
       christoffel g y k j l * christoffel g y l i k))

/-- Explicit formula for `PerturbedSurface.ricciMatrix`. -/
theorem ricciMatrix_def (g : MetricField3) :
    ricciMatrix g = fun y ↦ Matrix.of fun i j ↦ ∑ k : Fin 3,
      (fderiv ℝ (fun z ↦ christoffel g z k i j) y (EuclideanSpace.single k 1) -
       fderiv ℝ (fun z ↦ christoffel g z k i k) y (EuclideanSpace.single j 1) +
       ∑ l : Fin 3, (christoffel g y k k l * christoffel g y l i j -
         christoffel g y k j l * christoffel g y l i k)) := by rfl

/-- Entrywise evaluation of `PerturbedSurface.ricciMatrix`. -/
@[simp] theorem ricciMatrix_apply (g : MetricField3) (y : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : ricciMatrix g y i j = ∑ k : Fin 3,
      (fderiv ℝ (fun z ↦ christoffel g z k i j) y (EuclideanSpace.single k 1) -
       fderiv ℝ (fun z ↦ christoffel g z k i k) y (EuclideanSpace.single j 1) +
       ∑ l : Fin 3, (christoffel g y k k l * christoffel g y l i j -
         christoffel g y k j l * christoffel g y l i k)) := by rfl

/-- The Ricci matrix of the Euclidean metric vanishes identically. -/
theorem ricciMatrix_euclidean (y : EuclideanSpace ℝ (Fin 3)) :
    ricciMatrix euclideanMetric y = 0 := by ext i j; simp

/-- Bilinear evaluation `Ric_g(y)(v, w) = vᵀ R(y) w` of the ambient Ricci tensor. -/
def ricciEval (g : MetricField3) (y v w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dotProduct v.ofLp ((ricciMatrix g y).mulVec w.ofLp)

/-- Explicit formula for `PerturbedSurface.ricciEval`. -/
theorem ricciEval_def (g : MetricField3) :
    ricciEval g = fun y v w ↦ dotProduct v.ofLp ((ricciMatrix g y).mulVec w.ofLp) := by rfl

/-- Pointwise evaluation of `PerturbedSurface.ricciEval`. -/
@[simp] theorem ricciEval_apply (g : MetricField3) (y v w : EuclideanSpace ℝ (Fin 3)) :
    ricciEval g y v w = dotProduct v.ofLp ((ricciMatrix g y).mulVec w.ofLp) := by rfl

/-- The Ricci tensor of the Euclidean metric vanishes identically. -/
theorem ricciEval_euclidean (y v w : EuclideanSpace ℝ (Fin 3)) :
    ricciEval euclideanMetric y v w = 0 := by rw [ricciEval_apply, ricciMatrix_euclidean]; simp

end AmbientMetric

/-! ### 2. Sphere tangent frames, radial graphs, pullback metric, and area measure -/

section SpherePullback

/-- The unit `2`-sphere `𝕊² ⊂ ℝ³`. -/
abbrev Sphere2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The canonical inclusion `f₀ : 𝕊² ↪ ℝ³`. -/
def roundSphereInclusion : Sphere2 → EuclideanSpace ℝ (Fin 3) := Subtype.val

/-- Explicit formula for `PerturbedSurface.roundSphereInclusion`. -/
theorem roundSphereInclusion_def : roundSphereInclusion = Subtype.val := by rfl

/-- Pointwise evaluation of `PerturbedSurface.roundSphereInclusion`. -/
@[simp] theorem roundSphereInclusion_apply (ω : Sphere2) :
    roundSphereInclusion ω = (ω : EuclideanSpace ℝ (Fin 3)) := by rfl

/-- The radial graph immersion `f_u(ω) = (1 + u(ω)) ω` over `𝕊²`. -/
def radialGraph (u : EuclideanSpace ℝ (Fin 3) → ℝ) (ω : Sphere2) : EuclideanSpace ℝ (Fin 3) :=
  (1 + u (ω : EuclideanSpace ℝ (Fin 3))) • (ω : EuclideanSpace ℝ (Fin 3))

/-- Explicit formula for `PerturbedSurface.radialGraph`. -/
theorem radialGraph_def (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    radialGraph u = fun ω : Sphere2 ↦
      (1 + u (ω : EuclideanSpace ℝ (Fin 3))) • (ω : EuclideanSpace ℝ (Fin 3)) := by rfl

/-- Pointwise evaluation of `PerturbedSurface.radialGraph`. -/
@[simp] theorem radialGraph_apply (u : EuclideanSpace ℝ (Fin 3) → ℝ) (ω : Sphere2) :
    radialGraph u ω =
      (1 + u (ω : EuclideanSpace ℝ (Fin 3))) • (ω : EuclideanSpace ℝ (Fin 3)) := by rfl

/-- The zero radial perturbation recovers the round sphere inclusion `f₀`. -/
theorem radialGraph_zero : radialGraph 0 = roundSphereInclusion := by ext ω i; simp

/-- The standard cross product `v × w` on `ℝ³`. -/
def cross3 (v w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]

/-- Explicit formula for `PerturbedSurface.cross3`. -/
theorem cross3_def : cross3 = fun v w : EuclideanSpace ℝ (Fin 3) ↦
    WithLp.toLp 2 ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0] := by rfl

/-- Zeroth coordinate of `PerturbedSurface.cross3`. -/
@[simp] theorem cross3_apply_zero (v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 v w 0 = v 1 * w 2 - v 2 * w 1 := by rfl

/-- First coordinate of `PerturbedSurface.cross3`. -/
@[simp] theorem cross3_apply_one (v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 v w 1 = v 2 * w 0 - v 0 * w 2 := by rfl

/-- Second coordinate of `PerturbedSurface.cross3`. -/
@[simp] theorem cross3_apply_two (v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 v w 2 = v 0 * w 1 - v 1 * w 0 := by rfl

/-- The cross product `v × w` is orthogonal to `v`. -/
theorem inner_cross3_left (v w : EuclideanSpace ℝ (Fin 3)) : ⟪v, cross3 v w⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring

/-- The cross product `v × w` is orthogonal to `w`. -/
theorem inner_cross3_right (v w : EuclideanSpace ℝ (Fin 3)) : ⟪w, cross3 v w⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring

/-- Anticommutativity `w × v = -(v × w)` of the three-dimensional cross product. -/
theorem cross3_anticomm (v w : EuclideanSpace ℝ (Fin 3)) : cross3 w v = -cross3 v w := by
  ext i; fin_cases i <;> simp <;> ring

/-- Lagrange's identity `‖v × w‖² = ‖v‖² ‖w‖² - ⟪v, w⟫²`. -/
theorem norm_sq_cross3 (v w : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 v w‖ ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, dotProduct, star_trivial,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring

/-- The manifold differential `df_ω : T_ω 𝕊² →L[ℝ] ℝ³` of a map `f : 𝕊² → ℝ³`. -/
def sphereDiff (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (ω : Sphere2) :
    TangentSpace (𝓡 2) ω →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f ω

/-- Explicit formula for `PerturbedSurface.sphereDiff`. -/
theorem sphereDiff_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) :
    sphereDiff f = fun ω ↦ mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f ω := by rfl

/-- Pointwise evaluation of `PerturbedSurface.sphereDiff`. -/
@[simp] theorem sphereDiff_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (ω : Sphere2)
    (v : TangentSpace (𝓡 2) ω) :
    sphereDiff f ω v = mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f ω v := by rfl

/-- The differential of `roundSphereInclusion` coincides with `TauCeti.sphereTangentEquiv`. -/
theorem sphereDiff_roundSphereInclusion (ω : Sphere2) (v : TangentSpace (𝓡 2) ω) :
    sphereDiff roundSphereInclusion ω v =
      (TauCeti.sphereTangentEquiv ω v : EuclideanSpace ℝ (Fin 3)) := by
  rw [sphereDiff_apply, roundSphereInclusion_def, TauCeti.coe_sphereTangentEquiv_apply]

/-- A map `f : 𝕊² → ℝ³` is an immersion on `s ⊆ 𝕊²` if `df_ω` is injective at every `ω ∈ s`. -/
def IsImmersionOn (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (s : Set Sphere2) : Prop :=
  ∀ ω ∈ s, Function.Injective (sphereDiff f ω)

/-- Explicit formula for `PerturbedSurface.IsImmersionOn`. -/
theorem isImmersionOn_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (s : Set Sphere2) :
    IsImmersionOn f s = ∀ ω ∈ s, Function.Injective (sphereDiff f ω) := by rfl

/-- Characterization of `PerturbedSurface.IsImmersionOn`. -/
@[simp] theorem isImmersionOn_iff (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (s : Set Sphere2) :
    IsImmersionOn f s ↔ ∀ ω ∈ s, Function.Injective (sphereDiff f ω) := Iff.rfl

/-- The round sphere inclusion `f₀` is an immersion on every subset `s ⊆ 𝕊²`. -/
theorem isImmersionOn_roundSphereInclusion (s : Set Sphere2) :
    IsImmersionOn roundSphereInclusion s := fun ω _ u v huv ↦ by
  rw [sphereDiff_roundSphereInclusion, sphereDiff_roundSphereInclusion] at huv
  exact (TauCeti.sphereTangentEquiv ω).injective (Subtype.ext huv)

/-- The pullback metric `(f^* g)_ω(u, v) = g(f(ω))(df_ω(u), df_ω(v))` on `T_ω 𝕊²`. -/
def pullbackMetric (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) (ω : Sphere2)
    (u v : TangentSpace (𝓡 2) ω) : ℝ :=
  metricInner g (f ω) (sphereDiff f ω u) (sphereDiff f ω v)

/-- Explicit formula for `PerturbedSurface.pullbackMetric`. -/
theorem pullbackMetric_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    pullbackMetric f g = fun ω u v ↦
      metricInner g (f ω) (sphereDiff f ω u) (sphereDiff f ω v) := by rfl

/-- Pointwise evaluation of `PerturbedSurface.pullbackMetric`. -/
@[simp] theorem pullbackMetric_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) (u v : TangentSpace (𝓡 2) ω) :
    pullbackMetric f g ω u v = metricInner g (f ω) (sphereDiff f ω u) (sphereDiff f ω v) := by rfl

/-- The pullback of the Euclidean metric along `roundSphereInclusion` is the round metric. -/
theorem pullbackMetric_roundSphereInclusion_euclidean (ω : Sphere2)
    (u v : TangentSpace (𝓡 2) ω) :
    pullbackMetric roundSphereInclusion euclideanMetric ω u v = ⟪u, v⟫ := by
  rw [pullbackMetric_apply, metricInner_euclidean, sphereDiff_roundSphereInclusion,
    sphereDiff_roundSphereInclusion]
  exact (TauCeti.sphereTangentEquiv ω).inner_map_map u v

/-- The tangent space to the unit `2`-sphere has real dimension `2`. -/
theorem finrank_tangentSpace_sphere2 (ω : Sphere2) :
    Module.finrank ℝ (TangentSpace (𝓡 2) ω) = 2 := by
  have h := (TauCeti.sphereTangentEquiv (n := 2) ω).toLinearEquiv.finrank_eq
  have h1 : Module.finrank ℝ (ℝ ∙ (ω : EuclideanSpace ℝ (Fin 3))) = 1 :=
    finrank_span_singleton fun h0 ↦ by
      have hnorm : ‖(ω : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
      simp [h0] at hnorm
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (ω : EuclideanSpace ℝ (Fin 3)))
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  omega

private theorem cross3_orthonormal_eq_or_neg {u₀ u₁ ω : EuclideanSpace ℝ (Fin 3)}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hω : ‖ω‖ = 1)
    (h01 : ⟪u₀, u₁⟫ = 0) (h0ω : ⟪u₀, ω⟫ = 0) (h1ω : ⟪u₁, ω⟫ = 0) :
    cross3 u₀ u₁ = ω ∨ cross3 u₀ u₁ = -ω := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![u₀, u₁, ω]
  have horth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [v, hu₀, hu₁, hω, h01, h0ω, h1ω, real_inner_comm]
  have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card horth.linearIndependent]; simp)
  let b := Module.Basis.mk horth.linearIndependent htop.ge
  set c := cross3 u₀ u₁
  have hc_repr : c = b.repr c 0 • u₀ + b.repr c 1 • u₁ + b.repr c 2 • ω := by
    have h := (b.sum_repr c).symm; rw [Fin.sum_univ_three] at h; simpa [b, v] using h
  have h0 : b.repr c 0 = 0 := by
    have := congrArg (fun x ↦ ⟪u₀, x⟫) hc_repr
    rw [inner_cross3_left, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀, h01, h0ω]
      at this; linarith
  have h1 : b.repr c 1 = 0 := by
    have := congrArg (fun x ↦ ⟪u₁, x⟫) hc_repr
    rw [inner_cross3_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm u₀ u₁, h01,
      real_inner_self_eq_norm_sq, hu₁, h1ω] at this; linarith
  have hc_eq : c = b.repr c 2 • ω := by
    conv_lhs => rw [hc_repr, h0, h1, zero_smul, zero_smul, zero_add, zero_add]
  have hsq : b.repr c 2 ^ 2 = 1 := by
    have hn : ‖b.repr c 2 • ω‖ ^ 2 = 1 := by
      rw [← hc_eq, norm_sq_cross3, hu₀, hu₁, h01]; norm_num
    rw [norm_smul, Real.norm_eq_abs, hω, mul_one, sq_abs] at hn; exact hn
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · left; rw [hc_eq, hpos, one_smul]
  · right; rw [hc_eq, hneg, neg_one_smul]

/-- A positively oriented orthonormal basis `(e₀, e₁)` of `T_ω 𝕊²` satisfying `e₀ × e₁ = ω`. -/
def posOrientedSphereONB (ω : Sphere2) : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) ω) :=
  let b := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) ω)).reindex
    (finCongr (finrank_tangentSpace_sphere2 ω))
  if cross3 (TauCeti.sphereTangentEquiv ω (b 0) : EuclideanSpace ℝ (Fin 3))
      (TauCeti.sphereTangentEquiv ω (b 1) : EuclideanSpace ℝ (Fin 3)) =
      (ω : EuclideanSpace ℝ (Fin 3)) then b else b.reindex (Equiv.swap 0 1)

/-- Explicit formula for `PerturbedSurface.posOrientedSphereONB`. -/
theorem posOrientedSphereONB_def (ω : Sphere2) :
    posOrientedSphereONB ω =
      let b := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) ω)).reindex
        (finCongr (finrank_tangentSpace_sphere2 ω))
      if cross3 (TauCeti.sphereTangentEquiv ω (b 0) : EuclideanSpace ℝ (Fin 3))
          (TauCeti.sphereTangentEquiv ω (b 1) : EuclideanSpace ℝ (Fin 3)) =
          (ω : EuclideanSpace ℝ (Fin 3)) then b else b.reindex (Equiv.swap 0 1) := by rfl

/-- The positively oriented frame `posOrientedSphereONB ω` satisfies `e₀ × e₁ = ω`. -/
theorem cross3_posOrientedSphereONB (ω : Sphere2) :
    cross3 (TauCeti.sphereTangentEquiv ω (posOrientedSphereONB ω 0) : EuclideanSpace ℝ (Fin 3))
      (TauCeti.sphereTangentEquiv ω (posOrientedSphereONB ω 1) : EuclideanSpace ℝ (Fin 3)) =
      (ω : EuclideanSpace ℝ (Fin 3)) := by
  rw [posOrientedSphereONB_def]; dsimp only
  set b := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) ω)).reindex
    (finCongr (finrank_tangentSpace_sphere2 ω))
  set u₀ : EuclideanSpace ℝ (Fin 3) := (TauCeti.sphereTangentEquiv ω (b 0)).1
  set u₁ : EuclideanSpace ℝ (Fin 3) := (TauCeti.sphereTangentEquiv ω (b 1)).1
  split_ifs with h
  · exact h
  · have h01 : ⟪u₀, u₁⟫ = 0 :=
      ((TauCeti.sphereTangentEquiv ω).inner_map_map (b 0) (b 1)).trans (b.orthonormal.2 (by decide))
    rcases cross3_orthonormal_eq_or_neg
      (((TauCeti.sphereTangentEquiv ω).norm_map (b 0)).trans (b.orthonormal.1 0))
      (((TauCeti.sphereTangentEquiv ω).norm_map (b 1)).trans (b.orthonormal.1 1))
      (mem_sphere_zero_iff_norm.mp ω.2) h01
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (TauCeti.sphereTangentEquiv ω (b 0)).2)
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (TauCeti.sphereTangentEquiv ω (b 1)).2)
      with hpos | hneg
    · exact absurd hpos h
    · have hneg' : cross3 u₀ u₁ = -(ω : EuclideanSpace ℝ (Fin 3)) := hneg
      simp only [OrthonormalBasis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      change cross3 u₁ u₀ = (ω : EuclideanSpace ℝ (Fin 3)); rw [cross3_anticomm, hneg', neg_neg]

/-- The `2 × 2` Gram matrix of `f^* g` in the frame `posOrientedSphereONB ω`. -/
def pullbackGramMatrix (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ pullbackMetric f g ω (posOrientedSphereONB ω i) (posOrientedSphereONB ω j)

/-- Explicit formula for `PerturbedSurface.pullbackGramMatrix`. -/
theorem pullbackGramMatrix_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    pullbackGramMatrix f g = fun ω ↦ Matrix.of fun i j ↦
      pullbackMetric f g ω (posOrientedSphereONB ω i) (posOrientedSphereONB ω j) := by rfl

/-- Entrywise evaluation of `PerturbedSurface.pullbackGramMatrix`. -/
@[simp] theorem pullbackGramMatrix_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) (i j : Fin 2) :
    pullbackGramMatrix f g ω i j =
      pullbackMetric f g ω (posOrientedSphereONB ω i) (posOrientedSphereONB ω j) := by rfl

/-- The pullback Gram matrix of `(roundSphereInclusion, euclideanMetric)` is `1`. -/
theorem pullbackGramMatrix_roundSphereInclusion_euclidean (ω : Sphere2) :
    pullbackGramMatrix roundSphereInclusion euclideanMetric ω = 1 := by
  ext i j
  rw [pullbackGramMatrix_apply, pullbackMetric_roundSphereInclusion_euclidean, Matrix.one_apply]
  exact orthonormal_iff_ite.mp (posOrientedSphereONB ω).orthonormal i j

/-- The area density `√(det G)` of `f^* g` relative to the round sphere metric. -/
def areaDensity (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) (ω : Sphere2) : ℝ :=
  Real.sqrt (pullbackGramMatrix f g ω).det

/-- Explicit formula for `PerturbedSurface.areaDensity`. -/
theorem areaDensity_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    areaDensity f g = fun ω ↦ Real.sqrt (pullbackGramMatrix f g ω).det := by rfl

/-- Pointwise evaluation of `PerturbedSurface.areaDensity`. -/
@[simp] theorem areaDensity_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3)
    (ω : Sphere2) : areaDensity f g ω = Real.sqrt (pullbackGramMatrix f g ω).det := by rfl

/-- The area density of `(roundSphereInclusion, euclideanMetric)` is identically `1`. -/
theorem areaDensity_roundSphereInclusion_euclidean (ω : Sphere2) :
    areaDensity roundSphereInclusion euclideanMetric ω = 1 := by
  rw [areaDensity_apply, pullbackGramMatrix_roundSphereInclusion_euclidean, Matrix.det_one,
    Real.sqrt_one]

/-- The canonical Riemannian surface measure on the round unit `2`-sphere `𝕊²`. -/
def sphereSurfaceMeasure : Measure Sphere2 := TauCeti.riemannianVolume (𝓡 2) Sphere2

/-- Explicit formula for `PerturbedSurface.sphereSurfaceMeasure`. -/
theorem sphereSurfaceMeasure_def :
    sphereSurfaceMeasure = TauCeti.riemannianVolume (𝓡 2) Sphere2 := by rfl

/-- Set evaluation of `PerturbedSurface.sphereSurfaceMeasure`. -/
@[simp] theorem sphereSurfaceMeasure_apply (s : Set Sphere2) :
    sphereSurfaceMeasure s = TauCeti.riemannianVolume (𝓡 2) Sphere2 s := by rfl

/-- The pullback area measure `dμ_{f^* g} = √(det G) dμ_{g₀}` on `𝕊²`. -/
def pullbackAreaMeasure (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    Measure Sphere2 :=
  sphereSurfaceMeasure.withDensity (fun ω ↦ ENNReal.ofReal (areaDensity f g ω))

/-- Explicit formula for `PerturbedSurface.pullbackAreaMeasure`. -/
theorem pullbackAreaMeasure_def (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    pullbackAreaMeasure f g =
      sphereSurfaceMeasure.withDensity (fun ω ↦ ENNReal.ofReal (areaDensity f g ω)) := by rfl

/-- For `(roundSphereInclusion, euclideanMetric)`, `pullbackAreaMeasure` equals
`sphereSurfaceMeasure`. -/
theorem pullbackAreaMeasure_roundSphereInclusion_euclidean :
    pullbackAreaMeasure roundSphereInclusion euclideanMetric = sphereSurfaceMeasure := by
  rw [pullbackAreaMeasure_def]
  have h1 : (fun ω ↦ ENNReal.ofReal (areaDensity roundSphereInclusion euclideanMetric ω)) = 1 := by
    ext ω; rw [areaDensity_roundSphereInclusion_euclidean]; simp
  rw [h1, withDensity_one]

/-- The upper-hemisphere area functional `Area(f(𝕊²₊), g)`. -/
def areaFunctional (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) : ℝ :=
  (pullbackAreaMeasure f g Hemisphere.upperHemisphere).toReal

/-- Explicit formula for `PerturbedSurface.areaFunctional`. -/
theorem areaFunctional_def : areaFunctional = fun f g ↦
    (pullbackAreaMeasure f g Hemisphere.upperHemisphere).toReal := by rfl

/-- Pointwise evaluation of `PerturbedSurface.areaFunctional`. -/
@[simp] theorem areaFunctional_apply (f : Sphere2 → EuclideanSpace ℝ (Fin 3)) (g : MetricField3) :
    areaFunctional f g = (pullbackAreaMeasure f g Hemisphere.upperHemisphere).toReal := by rfl

private theorem roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h32 : (((2 : ℕ) : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]; ring

/-- The total surface area of the round unit `2`-sphere is `4π`. -/
theorem sphereSurfaceMeasure_total : (sphereSurfaceMeasure Set.univ).toReal = 4 * Real.pi := by
  rw [sphereSurfaceMeasure_apply, TauCeti.riemannianVolume_sphere_univ, roundSphereVolume_two,
    ENNReal.toReal_ofReal (by positivity)]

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

private theorem sphereDist_ge_pi_div_two_iff (z ξ : Sphere2) :
    Real.pi / 2 ≤ TauCeti.sphereDist z ξ ↔
      ⟪(z : EuclideanSpace ℝ (Fin 3)), (ξ : EuclideanSpace ℝ (Fin 3))⟫ ≤ 0 := by
  have hd : TauCeti.sphereDist z ξ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨TauCeti.sphereDist_nonneg z ξ, TauCeti.sphereDist_le_pi z ξ⟩
  rw [← Real.strictAntiOn_cos.le_iff_ge hd ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    TauCeti.cos_sphereDist, Real.cos_pi_div_two]

private theorem sphereSurfaceMeasure_upperHemisphere_ennreal :
    sphereSurfaceMeasure Hemisphere.upperHemisphere = ENNReal.ofReal (2 * Real.pi) := by
  let south : Sphere2 := ⟨-EuclideanSpace.single 2 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_neg, PiLp.norm_single]; simp⟩
  have hset : Hemisphere.upperHemisphere =
      {z : Sphere2 | Real.pi / 2 ≤ TauCeti.sphereDist z south} := by
    ext z; change z ∈ Hemisphere.upperHemisphere ↔ Real.pi / 2 ≤ TauCeti.sphereDist z south
    rw [sphereDist_ge_pi_div_two_iff, Hemisphere.mem_upperHemisphere]
    simp [south, EuclideanSpace.inner_single_right]
  rw [sphereSurfaceMeasure_apply, hset,
    TauCeti.riemannianVolume_sphere_hemisphere (by omega), roundSphereVolume_two]; ring_nf

/-- The surface area of the closed upper unit hemisphere `𝕊²₊` is `2π`. -/
theorem sphereSurfaceMeasure_upperHemisphere :
    (sphereSurfaceMeasure Hemisphere.upperHemisphere).toReal = 2 * Real.pi := by
  rw [sphereSurfaceMeasure_upperHemisphere_ennreal, ENNReal.toReal_ofReal (by positivity)]

/-- The equatorial boundary `∂𝕊²₊` has zero surface measure on `𝕊²`. -/
theorem sphereSurfaceMeasure_hemisphereBoundary :
    sphereSurfaceMeasure Hemisphere.hemisphereBoundary = 0 := by
  let north : Sphere2 := ⟨EuclideanSpace.single 2 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; simp⟩
  have hlower_eq : lowerHemisphere = {z : Sphere2 | Real.pi / 2 ≤ TauCeti.sphereDist z north} := by
    ext z; change (z : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 ↔ Real.pi / 2 ≤ TauCeti.sphereDist z north
    rw [sphereDist_ge_pi_div_two_iff]; simp [north, EuclideanSpace.inner_single_right]
  have hlower_meas : sphereSurfaceMeasure lowerHemisphere = ENNReal.ofReal (2 * Real.pi) := by
    rw [sphereSurfaceMeasure_apply, hlower_eq,
      TauCeti.riemannianVolume_sphere_hemisphere (by omega), roundSphereVolume_two]; ring_nf
  have hadd := measure_union_add_inter (μ := sphereSurfaceMeasure)
    Hemisphere.upperHemisphere measurableSet_lowerHemisphere
  rw [upper_union_lower, upper_inter_lower, sphereSurfaceMeasure_upperHemisphere_ennreal,
    hlower_meas, sphereSurfaceMeasure_apply, TauCeti.riemannianVolume_sphere_univ,
    roundSphereVolume_two, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hadd
  have h4 : 2 * Real.pi + 2 * Real.pi = 4 * Real.pi := by ring
  rw [h4] at hadd
  have hne : ENNReal.ofReal (4 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat] at hne
  exact (ENNReal.add_right_inj hne).mp (by simpa [add_zero] using hadd)

/-- The upper-hemisphere area of the round Euclidean sphere is `2π`. -/
theorem areaFunctional_roundSphereInclusion_euclidean :
    areaFunctional roundSphereInclusion euclideanMetric = 2 * Real.pi := by
  rw [areaFunctional_apply, pullbackAreaMeasure_roundSphereInclusion_euclidean,
    sphereSurfaceMeasure_upperHemisphere]

end SpherePullback

end PerturbedSurface
