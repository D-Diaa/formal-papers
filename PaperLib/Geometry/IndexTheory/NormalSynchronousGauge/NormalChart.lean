/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Geodesic Normal Coordinate Charts, Metric Expansion, and Volume Pullback

This module develops the coordinate-chart API for geodesic normal coordinates centred at a point
`x₀` of a smooth Riemannian manifold `M` with respect to an orthonormal basis `e` of
`TangentSpace I x₀`.

## Main declarations

* `TauCeti.normalMap`: the geodesic normal coordinate map `y ↦ exp_{x₀} (∑ i, y i • e i)`,
  together with `normalMap_zero`, `mfderiv_normalMap_eq_riemannianExp`, `mfderiv_normalMap_zero`,
  `contMDiffOn_normalMap`, `injOn_normalMap`, `exists_partialDiffeomorph_normalMap`,
  `isOpenEmbedding_normalMap_restrict`, and `normalCoordinateField_normalMap`.
* `TauCeti.normalMetricMatrix` and `TauCeti.normalInvMetricMatrix`: the metric matrix `g_{ij}(y)`
  and its inverse `g^{ij}(y)` in normal coordinates, together with symmetry, positive definiteness,
  smoothness on normal balls, `g(0) = 1`, `g⁻¹(0) = 1`, and vanishing first derivatives at `0`.
* `TauCeti.normalChristoffel`: Christoffel symbols `Γ_{ij}^k(y)` of the Levi-Civita connection in
  normal coordinates, expanding `∇_{∂_i} ∂_j`, vanishing at `0`, and `C^∞` on normal balls.
* `TauCeti.normalCoordVolDensity`: the normal-coordinate volume density `√(det g(y))`, matching
  `TauCeti.riemannianJacobian`, with `J(0) = 1`, `dJ(0) = 0`, `C^∞` regularity, and the pullback
  theorems `map_withDensity_normalCoordVolDensity` and `setLIntegral_riemannianVolume_normalMap`.
* `TauCeti.normalMap_changeBasis`, `TauCeti.normalMetricMatrix_changeBasis`,
  `TauCeti.normalInvMetricMatrix_changeBasis`, `TauCeti.normalCoordVolDensity_changeBasis`:
  `O(n)` equivariance and invariance under changes of orthonormal basis at `x₀`.
* `TauCeti.exists_uniform_normalRadius` and `TauCeti.exists_uniform_normalChart_data`: uniform
  normal ball radius and bundled 0- and 1-jet normal chart data on compact manifolds.
* `TauCeti.normalChart_euclidean_fin2_witness`: non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix Matrix.Norms.Elementwise Topology

noncomputable section

namespace TauCeti

/-! ### 1. Geodesic normal coordinate map -/

section NormalMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The geodesic normal coordinate map `y ↦ exp_{x₀} (∑ i, y i • e i)` associated to a basepoint
`x₀ : M` and an orthonormal basis `e` of `TangentSpace I x₀`. -/
def normalMap {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) : M :=
  riemannianExp I M x₀ (∑ i : Fin n, y i • e i)

/-- Defining equation for `TauCeti.normalMap`. -/
theorem normalMap_def {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    normalMap I M x₀ e y = riemannianExp I M x₀ (∑ i : Fin n, y i • e i) := rfl

variable {I M}

/-- `normalMap` expressed via the linear isometry equivalence `e.repr.symm`. -/
theorem normalMap_eq_riemannianExp_repr_symm {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    normalMap I M x₀ e y = riemannianExp I M x₀ (e.repr.symm y) := by
  rw [normalMap_def, e.sum_repr_symm]

@[simp]
theorem normalMap_zero [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    normalMap I M x₀ e 0 = x₀ := by
  rw [normalMap_eq_riemannianExp_repr_symm, map_zero, riemannianExp_zero]

private lemma mfderiv_normalMap_of_mdiff {n : ℕ} {x₀ : M}
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)}
    (hexp : MDifferentiableAt 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀)
      (e.repr.symm y))
    (w : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y w =
      mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (e.repr.symm y)
        (e.repr.symm w) := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I x₀ :=
    { toLinearMap := e.repr.symm.toLinearEquiv.toLinearMap
      cont := e.repr.symm.continuous }
  have hfn : normalMap I M x₀ e = riemannianExp I M x₀ ∘ A :=
    funext (normalMap_eq_riemannianExp_repr_symm x₀ e)
  have hA : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, TangentSpace I x₀) A y A :=
    hasMFDerivAt_iff_hasFDerivAt.2 A.hasFDerivAt
  have hcomp := hexp.hasMFDerivAt.comp y hA
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y =
      (mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (e.repr.symm y)).comp A := by
    rw [hfn]
    exact hcomp.mfderiv
  exact congrArg (· w) hmf

/-- On `e.repr.symm y ∈ expDomain I M x₀`, the differential of `normalMap` is the differential of
`riemannianExp` precomposed with `e.repr.symm`. -/
theorem mfderiv_normalMap_eq_riemannianExp [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : e.repr.symm y ∈ expDomain I M x₀)
    (w : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y w =
      mfderiv 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀) (e.repr.symm y)
        (e.repr.symm w) := by
  have hexp : MDifferentiableAt 𝓘(ℝ, TangentSpace I x₀) I (riemannianExp I M x₀)
      (e.repr.symm y) :=
    ((contMDiffOn_riemannianExp (I := I) x₀).contMDiffAt
      ((isOpen_expDomain (I := I) x₀).mem_nhds hy)).mdifferentiableAt (by simp)
  exact mfderiv_normalMap_of_mdiff e hexp w

/-- Differential of the geodesic normal map at the origin maps `w` to `e.repr.symm w`. -/
@[simp]
theorem mfderiv_normalMap_zero [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (w : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) 0 w = e.repr.symm w := by
  have hy : e.repr.symm (0 : EuclideanSpace ℝ (Fin n)) ∈ expDomain I M x₀ := by
    rw [map_zero]
    exact zero_mem_expDomain x₀
  rw [mfderiv_normalMap_eq_riemannianExp x₀ e hy w, map_zero, mfderiv_riemannianExp_apply_zero]

/-- At the origin, the differential of `normalMap` sends the `i`-th coordinate basis vector
`EuclideanSpace.single i 1` to `e i`. -/
theorem mfderiv_normalMap_zero_single [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i : Fin n) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) 0
        (EuclideanSpace.single i (1 : ℝ)) = e i := by
  rw [mfderiv_normalMap_zero, e.repr_symm_single]

section NormalBall

variable {n : ℕ} {x₀ : M} {r : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma repr_symm_mem_ball {e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)}
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    e.repr.symm y ∈ Metric.ball (0 : TangentSpace I x₀) r := by
  simpa only [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy

/-- Smoothness of `normalMap` on a normal ball of radius `r`. -/
theorem contMDiffOn_normalMap [I.Boundaryless] [T2Space M]
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ (normalMap I M x₀ e)
      (Metric.ball 0 r) := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I x₀ :=
    { toLinearMap := e.repr.symm.toLinearEquiv.toLinearMap
      cont := e.repr.symm.continuous }
  have hfn : normalMap I M x₀ e = riemannianExp I M x₀ ∘ A :=
    funext (normalMap_eq_riemannianExp_repr_symm x₀ e)
  rw [hfn]
  exact (contMDiffOn_riemannianExp (I := I) x₀).comp A.contDiff.contMDiff.contMDiffOn
    fun _ hy ↦ h.subset_expDomain (repr_symm_mem_ball hy)

/-- Injectivity of `normalMap` on a normal ball of radius `r`. -/
theorem injOn_normalMap (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    Set.InjOn (normalMap I M x₀ e) (Metric.ball 0 r) := by
  intro y hy z hz hyz
  simp only [normalMap_eq_riemannianExp_repr_symm] at hyz
  exact e.repr.symm.injective (h.injOn (repr_symm_mem_ball hy) (repr_symm_mem_ball hz) hyz)

/-- Image of `Metric.ball 0 r` under `normalMap` equals the exponential image of
`Metric.ball 0 r`. -/
theorem normalMap_image_ball (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    normalMap I M x₀ e '' Metric.ball 0 r = riemannianExp I M x₀ '' Metric.ball 0 r := by
  ext q
  simp only [Set.mem_image, Metric.mem_ball, dist_zero_right,
    normalMap_eq_riemannianExp_repr_symm]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.repr.symm y, by simpa only [LinearIsometryEquiv.norm_map] using hy, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨e.repr v, by simpa only [LinearIsometryEquiv.norm_map] using hv,
      by rw [LinearIsometryEquiv.symm_apply_apply]⟩

/-- Existence of a `C^∞` partial diffeomorphism realizing `normalMap` on a normal ball. -/
theorem exists_partialDiffeomorph_normalMap (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (EuclideanSpace ℝ (Fin n)) M ∞,
      Φ.source = Metric.ball 0 r ∧ ⇑Φ = normalMap I M x₀ e := by
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] TangentSpace I x₀ :=
    { toLinearEquiv := e.repr.symm.toLinearEquiv
      continuous_toFun := e.repr.symm.continuous
      continuous_invFun := e.repr.continuous }
  have hmap : MapsTo A (Metric.ball 0 r) (Metric.ball (0 : TangentSpace I x₀) r) :=
    fun _ hy ↦ repr_symm_mem_ball hy
  obtain ⟨Φ, hsrc, hcoe⟩ :=
    h.exists_partialDiffeomorph_riemannianExp_comp A Metric.isOpen_ball hmap
  refine ⟨Φ, hsrc, ?_⟩
  rw [hcoe]
  funext y
  exact (normalMap_eq_riemannianExp_repr_symm x₀ e y).symm

/-- On a normal ball, the restriction of `normalMap` to `Metric.ball 0 r` is an open embedding. -/
theorem isOpenEmbedding_normalMap_restrict (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    Topology.IsOpenEmbedding
      (Set.domRestrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) (normalMap I M x₀ e)) := by
  obtain ⟨Φ, hsrc, hcoe⟩ := exists_partialDiffeomorph_normalMap h e
  have hemb := Φ.toOpenPartialHomeomorph.isOpenEmbedding_restrict
  have heq : Set.domRestrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) (normalMap I M x₀ e) =
      (Set.domRestrict Φ.source Φ.toOpenPartialHomeomorph) ∘ Homeomorph.setCongr hsrc.symm := by
    ext y
    change normalMap I M x₀ e y.1 = Φ y.1
    rw [hcoe]
  rw [heq]
  exact hemb.comp (Homeomorph.setCongr hsrc.symm).isOpenEmbedding

/-- On a normal ball, the `i`-th normal coordinate vector field evaluated at `normalMap ... y`
equals the `i`-th coordinate partial derivative of `normalMap` at `y`. -/
theorem normalCoordinateField_normalMap [I.Boundaryless] [T2Space M]
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (i : Fin n) :
    normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e y) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y
        (EuclideanSpace.single i (1 : ℝ)) := by
  have hy' := repr_symm_mem_ball (e := e) hy
  rw [mfderiv_normalMap_eq_riemannianExp x₀ e (h.subset_expDomain hy'), e.repr_symm_single,
    normalMap_eq_riemannianExp_repr_symm, h.normalCoordinateField_riemannianExp hy' (e i)]

end NormalBall

end NormalMap

/-! ### 2. Metric matrix, inverse metric, Christoffel symbols, and volume density -/

section MetricAndDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian metric matrix `g_{ij}(y) = ⟪∂_i Φ(y), ∂_j Φ(y)⟫` in geodesic normal
coordinates associated to `(x₀, e)`. -/
def normalMetricMatrix {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y
        (EuclideanSpace.single i (1 : ℝ)),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y
        (EuclideanSpace.single j (1 : ℝ))⟫_ℝ

/-- Entry evaluation for `TauCeti.normalMetricMatrix`. -/
theorem normalMetricMatrix_apply {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    normalMetricMatrix I M x₀ e y i j =
      ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y
          (EuclideanSpace.single i (1 : ℝ)),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y
          (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := rfl

/-- The inverse metric matrix `g^{ij}(y) = (g(y))⁻¹` in geodesic normal coordinates. -/
def normalInvMetricMatrix {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (normalMetricMatrix I M x₀ e y)⁻¹

/-- Defining equation for `TauCeti.normalInvMetricMatrix`. -/
theorem normalInvMetricMatrix_def {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    normalInvMetricMatrix I M x₀ e y = (normalMetricMatrix I M x₀ e y)⁻¹ := rfl

/-- The Christoffel symbols `Γ_{ij}^k(y)` of the Levi-Civita connection in geodesic normal
coordinates relative to a domain `U` and orthonormal basis `e`. -/
def normalChristoffel {n : ℕ} (x₀ : M) (U : Set (TangentSpace I x₀))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i j k : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ l : Fin n, normalInvMetricMatrix I M x₀ e y k l *
    ⟪leviCivitaConnection I M (normalCoordinateField I M x₀ U (e j)) (normalMap I M x₀ e y)
        (normalCoordinateField I M x₀ U (e i) (normalMap I M x₀ e y)),
      normalCoordinateField I M x₀ U (e l) (normalMap I M x₀ e y)⟫_ℝ

/-- Defining equation for `TauCeti.normalChristoffel`. -/
theorem normalChristoffel_def {n : ℕ} (x₀ : M) (U : Set (TangentSpace I x₀))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i j k : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    normalChristoffel I M x₀ U e i j k y =
      ∑ l : Fin n, normalInvMetricMatrix I M x₀ e y k l *
        ⟪leviCivitaConnection I M (normalCoordinateField I M x₀ U (e j)) (normalMap I M x₀ e y)
            (normalCoordinateField I M x₀ U (e i) (normalMap I M x₀ e y)),
          normalCoordinateField I M x₀ U (e l) (normalMap I M x₀ e y)⟫_ℝ := rfl

/-- The Riemannian volume density `√(det g(y))` in geodesic normal coordinates. -/
def normalCoordVolDensity {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (normalMetricMatrix I M x₀ e y).det

/-- Defining equation for `TauCeti.normalCoordVolDensity`. -/
theorem normalCoordVolDensity_def {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    normalCoordVolDensity I M x₀ e y = Real.sqrt (normalMetricMatrix I M x₀ e y).det := rfl

variable {I M}

/-- `normalMetricMatrix` equals the Gram matrix of the coordinate derivatives of `normalMap`. -/
theorem normalMetricMatrix_eq_gram {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    normalMetricMatrix I M x₀ e y =
      Matrix.gram ℝ (fun i : Fin n ↦
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y
          (EuclideanSpace.single i (1 : ℝ))) := by
  ext i j
  rfl

/-- `normalMetricMatrix` is symmetric at every point. -/
theorem normalMetricMatrix_isSymm {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    (normalMetricMatrix I M x₀ e y).IsSymm := by
  ext i j
  exact real_inner_comm (F := TangentSpace I (normalMap I M x₀ e y)) _ _

/-- On a normal ball, `normalMetricMatrix` is positive definite. -/
theorem normalMetricMatrix_posDef [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    (normalMetricMatrix I M x₀ e y).PosDef := by
  rw [normalMetricMatrix_eq_gram]
  apply Matrix.posDef_gram_of_linearIndependent
  have hli := h.linearIndependent_normalCoordinateField e.orthonormal.linearIndependent
    (mem_image_of_mem _ (repr_symm_mem_ball (e := e) hy))
  have hfun : (fun i : Fin n ↦
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y
          (EuclideanSpace.single i (1 : ℝ))) =
      fun i : Fin n ↦ normalCoordinateField I M x₀ (Metric.ball 0 r) (e i)
        (normalMap I M x₀ e y) :=
    funext fun i ↦ (normalCoordinateField_normalMap h e hy i).symm
  rw [hfun, normalMap_eq_riemannianExp_repr_symm]
  exact hli

/-- On a normal ball, `det (normalMetricMatrix ... y) > 0`. -/
theorem det_normalMetricMatrix_pos [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    0 < (normalMetricMatrix I M x₀ e y).det :=
  (normalMetricMatrix_posDef h e hy).det_pos

@[simp]
theorem normalMetricMatrix_zero [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    normalMetricMatrix I M x₀ e 0 = 1 := by
  ext i j
  have h0 : normalMap I M x₀ e 0 = x₀ := normalMap_zero x₀ e
  rw [normalMetricMatrix_apply, Matrix.one_apply]
  have hi := mfderiv_normalMap_zero_single x₀ e i
  have hj := mfderiv_normalMap_zero_single x₀ e j
  have h0_inner : ∀ (q : M) (hq : q = x₀) (u v : TangentSpace I q) (u' v' : TangentSpace I x₀),
      HEq u u' → HEq v v' → ⟪u, v⟫_ℝ = ⟪u', v'⟫_ℝ := by
    intro q hq u v u' v' hu hv
    subst hq
    rw [eq_of_heq hu, eq_of_heq hv]
  have hinner := h0_inner _ h0 _ _ (e i) (e j) (heq_of_eq hi) (heq_of_eq hj)
  rw [hinner]
  exact orthonormal_iff_ite.mp e.orthonormal i j

/-- Each entry of `normalMetricMatrix` is `C^∞` on a normal ball. -/
theorem contDiffOn_normalMetricMatrix_entry [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y ↦ normalMetricMatrix I M x₀ e y i j) (Metric.ball 0 r) := by
  have hfn : (fun y ↦ normalMetricMatrix I M x₀ e y i j) =
      fun y ↦ ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y
          (EuclideanSpace.single i (1 : ℝ)),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y
          (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := rfl
  rw [hfn]
  exact (contMDiffOn_normalMap h e).contDiffOn_inner_mfderiv (m := ∞) (by simp)
    Metric.isOpen_ball (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

/-- `normalMetricMatrix` is `C^∞` on a normal ball as a matrix-valued map. -/
theorem contDiffOn_normalMetricMatrix [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    ContDiffOn ℝ ∞ (normalMetricMatrix I M x₀ e) (Metric.ball 0 r) := by
  classical
  change ContDiffOn ℝ ∞ (fun y i j ↦ normalMetricMatrix I M x₀ e y i j) (Metric.ball 0 r)
  rw [contDiffOn_pi]
  intro i
  rw [contDiffOn_pi]
  intro j
  exact contDiffOn_normalMetricMatrix_entry h e i j

private lemma hasFDerivAt_normalMetricMatrix_entry_zero [I.Boundaryless] [T2Space M] {n : ℕ}
    (x₀ : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i j : Fin n) :
    HasFDerivAt (fun y ↦ normalMetricMatrix I M x₀ e y i j)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
  let _ : NormedAddCommGroup (TangentSpace I x₀ →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (TangentSpace I x₀ →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ) := inferInstance
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I x₀ :=
    { toLinearMap := e.repr.symm.toLinearEquiv.toLinearMap
      cont := e.repr.symm.continuous }
  have hdom : ∀ᶠ y in nhds (0 : EuclideanSpace ℝ (Fin n)), A y ∈ expDomain I M x₀ :=
    A.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact (isOpen_expDomain (I := I) x₀).mem_nhds (zero_mem_expDomain x₀))
  have hev : (fun y ↦ normalMetricMatrix I M x₀ e y i j) =ᶠ[nhds 0]
      fun y ↦ riemannianExpPullbackMetric I M x₀ (A y) (e i) (e j) := by
    filter_upwards [hdom] with y hy
    rw [normalMetricMatrix_apply, mfderiv_normalMap_eq_riemannianExp x₀ e hy,
      mfderiv_normalMap_eq_riemannianExp x₀ e hy, e.repr_symm_single, e.repr_symm_single]
    have hpt := normalMap_eq_riemannianExp_repr_symm x₀ e y
    have haux : ∀ (q₁ q₂ : M) (hq : q₁ = q₂) (u₁ v₁ : TangentSpace I q₁)
        (u₂ v₂ : TangentSpace I q₂),
        HEq u₁ u₂ → HEq v₁ v₂ → ⟪u₁, v₁⟫_ℝ = ⟪u₂, v₂⟫_ℝ := by
      intro q₁ q₂ hq u₁ v₁ u₂ v₂ hu hv
      subst hq
      rw [eq_of_heq hu, eq_of_heq hv]
    exact (haux _ _ hpt _ _ _ _ HEq.rfl HEq.rfl).trans
      (riemannianExpPullbackMetric_apply x₀ (e.repr.symm y) (e i) (e j)).symm
  have hpb := (contDiffAt_riemannianExpPullbackMetric (I := I) x₀).differentiableAt (by simp)
  have heval : HasFDerivAt
      (fun v : TangentSpace I x₀ ↦ riemannianExpPullbackMetric I M x₀ v (e i) (e j))
      (0 : TangentSpace I x₀ →L[ℝ] ℝ) (0 : TangentSpace I x₀) := by
    have hpb_f : HasFDerivAt (riemannianExpPullbackMetric I M x₀)
        (0 : TangentSpace I x₀ →L[ℝ]
          (TangentSpace I x₀ →L[ℝ] TangentSpace I x₀ →L[ℝ] ℝ)) 0 := by
      simpa only [fderiv_riemannianExpPullbackMetric_zero] using hpb.hasFDerivAt
    have h1 := ((hpb_f.clm_apply (hasFDerivAt_const (e i) (0 : TangentSpace I x₀))).clm_apply
      (hasFDerivAt_const (e j) (0 : TangentSpace I x₀)))
    refine h1.congr_fderiv ?_
    ext v
    simp
  have hcomp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ riemannianExpPullbackMetric I M x₀ (A y) (e i) (e j))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have heval' : HasFDerivAt
        (fun v : TangentSpace I x₀ ↦ riemannianExpPullbackMetric I M x₀ v (e i) (e j))
        (0 : TangentSpace I x₀ →L[ℝ] ℝ) (A 0) := by
      rwa [map_zero]
    have hc := heval'.comp (0 : EuclideanSpace ℝ (Fin n)) A.hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using hc
  exact hcomp.congr_of_eventuallyEq hev

/-- Each entry of `normalMetricMatrix` has vanishing first derivative at the origin. -/
theorem fderiv_normalMetricMatrix_entry_zero [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i j : Fin n) :
    fderiv ℝ (fun y ↦ normalMetricMatrix I M x₀ e y i j) 0 = 0 :=
  (hasFDerivAt_normalMetricMatrix_entry_zero x₀ e i j).fderiv

/-- `normalMetricMatrix` has vanishing first derivative at the origin. -/
theorem fderiv_normalMetricMatrix_zero [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    fderiv ℝ (normalMetricMatrix I M x₀ e) 0 = 0 := by
  have hpi : HasFDerivAt (normalMetricMatrix I M x₀ e) (0 : _ →L[ℝ] Matrix (Fin n) (Fin n) ℝ) 0 :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
      hasFDerivAt_normalMetricMatrix_entry_zero x₀ e i j
  exact hpi.fderiv

/-- On a normal ball, `normalInvMetricMatrix` is a left inverse of `normalMetricMatrix`. -/
theorem normalInvMetricMatrix_mul_normalMetricMatrix [I.Boundaryless] [T2Space M] {n : ℕ}
    {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    normalInvMetricMatrix I M x₀ e y * normalMetricMatrix I M x₀ e y = 1 := by
  rw [normalInvMetricMatrix_def]
  exact Matrix.nonsing_inv_mul _ (det_normalMetricMatrix_pos h e hy).ne'.isUnit

/-- On a normal ball, `normalInvMetricMatrix` is a right inverse of `normalMetricMatrix`. -/
theorem normalMetricMatrix_mul_normalInvMetricMatrix [I.Boundaryless] [T2Space M] {n : ℕ}
    {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    normalMetricMatrix I M x₀ e y * normalInvMetricMatrix I M x₀ e y = 1 := by
  rw [normalInvMetricMatrix_def]
  exact Matrix.mul_nonsing_inv _ (det_normalMetricMatrix_pos h e hy).ne'.isUnit

/-- `normalInvMetricMatrix` is symmetric at every point. -/
theorem normalInvMetricMatrix_isSymm {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    (normalInvMetricMatrix I M x₀ e y).IsSymm := by
  rw [Matrix.IsSymm, normalInvMetricMatrix_def, Matrix.transpose_nonsing_inv,
    (normalMetricMatrix_isSymm x₀ e y).eq]

@[simp]
theorem normalInvMetricMatrix_zero [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    normalInvMetricMatrix I M x₀ e 0 = 1 := by
  rw [normalInvMetricMatrix_def, normalMetricMatrix_zero, inv_one]

private lemma contDiffOn_det_of_entries {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ A y i j) s) :
    ContDiffOn ℝ ∞ (fun y ↦ (A y).det) s := by
  classical
  have hexp : (fun y ↦ (A y).det) = fun y ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hA (σ i) i)

/-- Each entry of `normalInvMetricMatrix` is `C^∞` on a normal ball. -/
theorem contDiffOn_normalInvMetricMatrix_entry [I.Boundaryless] [T2Space M] {n : ℕ}
    {x₀ : M} {r : ℝ} (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y ↦ normalInvMetricMatrix I M x₀ e y i j) (Metric.ball 0 r) := by
  classical
  have hcongr : EqOn (fun y ↦ normalInvMetricMatrix I M x₀ e y i j)
      (fun y ↦ ((normalMetricMatrix I M x₀ e y).det)⁻¹ *
        (normalMetricMatrix I M x₀ e y).adjugate i j) (Metric.ball 0 r) := fun y _ ↦ by
    change normalInvMetricMatrix I M x₀ e y i j = _
    rw [normalInvMetricMatrix_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]
  refine ContDiffOn.congr (ContDiffOn.mul ?_ ?_) hcongr
  · exact (contDiffOn_det_of_entries (contDiffOn_normalMetricMatrix_entry h e)).inv
      fun y hy ↦ (det_normalMetricMatrix_pos h e hy).ne'
  · have hadj : (fun y ↦ (normalMetricMatrix I M x₀ e y).adjugate i j) =
        fun y ↦ ((normalMetricMatrix I M x₀ e y).updateRow j (Pi.single i (1 : ℝ))).det :=
      funext fun y ↦ Matrix.adjugate_apply _ i j
    rw [hadj]
    refine contDiffOn_det_of_entries fun k l ↦ ?_
    by_cases hkj : k = j
    · subst k
      simpa only [Matrix.updateRow_self] using contDiffOn_const
    · simp only [Matrix.updateRow_apply, hkj, ite_false]
      exact contDiffOn_normalMetricMatrix_entry h e k l

/-- `normalInvMetricMatrix` is `C^∞` on a normal ball as a matrix-valued map. -/
theorem contDiffOn_normalInvMetricMatrix [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    ContDiffOn ℝ ∞ (normalInvMetricMatrix I M x₀ e) (Metric.ball 0 r) := by
  classical
  change ContDiffOn ℝ ∞ (fun y i j ↦ normalInvMetricMatrix I M x₀ e y i j) (Metric.ball 0 r)
  rw [contDiffOn_pi]
  intro i
  rw [contDiffOn_pi]
  intro j
  exact contDiffOn_normalInvMetricMatrix_entry h e i j

private lemma hasFDerivAt_zero_det_of_entries {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, HasFDerivAt (fun y ↦ A y i j) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0) :
    HasFDerivAt (fun y ↦ (A y).det) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
  classical
  have hexp : (fun y ↦ (A y).det) = fun y ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n)))) fun σ _ ↦ by
    have hprod : ∀ s : Finset (Fin n),
        HasFDerivAt (fun y ↦ ∏ i ∈ s, A y (σ i) i)
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin n))
      | cons a s ha ih =>
        have hm := (hA (σ a) a).mul ih
        change HasFDerivAt (fun y ↦ A y (σ a) a * ∏ i ∈ s, A y (σ i) i)
            (A 0 (σ a) a • (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) +
              (∏ i ∈ s, A 0 (σ i) i) • (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) 0 at hm
        simpa only [Finset.prod_cons, smul_zero, add_zero] using hm
    simpa only [smul_zero] using (hprod Finset.univ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  simpa only [Finset.sum_const_zero] using hsum

private lemma hasFDerivAt_normalInvMetricMatrix_entry_zero [I.Boundaryless] [T2Space M] {n : ℕ}
    (x₀ : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i j : Fin n) :
    HasFDerivAt (fun y ↦ normalInvMetricMatrix I M x₀ e y i j)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
  classical
  have hG : ∀ k l, HasFDerivAt (fun y ↦ normalMetricMatrix I M x₀ e y k l) 0 0 :=
    hasFDerivAt_normalMetricMatrix_entry_zero x₀ e
  have hdet : HasFDerivAt (fun y ↦ (normalMetricMatrix I M x₀ e y).det) 0 0 :=
    hasFDerivAt_zero_det_of_entries hG
  have hdet0 : (normalMetricMatrix I M x₀ e 0).det = 1 := by
    rw [normalMetricMatrix_zero, Matrix.det_one]
  have hinv_det : HasFDerivAt (fun y ↦ ((normalMetricMatrix I M x₀ e y).det)⁻¹)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have h1 := (hasDerivAt_inv (x := (normalMetricMatrix I M x₀ e 0).det)
      (by rw [hdet0]; exact one_ne_zero)).hasFDerivAt
    have hc := h1.comp (0 : EuclideanSpace ℝ (Fin n)) hdet
    simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using hc
  have hadj : HasFDerivAt (fun y ↦ (normalMetricMatrix I M x₀ e y).adjugate i j)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have hfn : (fun y ↦ (normalMetricMatrix I M x₀ e y).adjugate i j) =
        fun y ↦ ((normalMetricMatrix I M x₀ e y).updateRow j (Pi.single i (1 : ℝ))).det :=
      funext fun y ↦ Matrix.adjugate_apply _ i j
    rw [hfn]
    refine hasFDerivAt_zero_det_of_entries fun k l ↦ ?_
    by_cases hkj : k = j
    · subst k
      simpa only [Matrix.updateRow_self] using hasFDerivAt_const _ _
    · simp only [Matrix.updateRow_apply, hkj, ite_false]
      exact hG k l
  have hfn : (fun y ↦ normalInvMetricMatrix I M x₀ e y i j) =
      fun y ↦ ((normalMetricMatrix I M x₀ e y).det)⁻¹ *
        (normalMetricMatrix I M x₀ e y).adjugate i j := funext fun y ↦ by
    rw [normalInvMetricMatrix_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]
  rw [hfn]
  have hmul : HasFDerivAt
      (fun y ↦ ((normalMetricMatrix I M x₀ e y).det)⁻¹ *
        (normalMetricMatrix I M x₀ e y).adjugate i j)
      (((normalMetricMatrix I M x₀ e 0).det)⁻¹ • (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) +
        ((normalMetricMatrix I M x₀ e 0).adjugate i j) •
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) 0 :=
    hinv_det.mul hadj
  simpa only [smul_zero, add_zero] using hmul

/-- Each entry of `normalInvMetricMatrix` has vanishing first derivative at the origin. -/
theorem fderiv_normalInvMetricMatrix_entry_zero [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i j : Fin n) :
    fderiv ℝ (fun y ↦ normalInvMetricMatrix I M x₀ e y i j) 0 = 0 :=
  (hasFDerivAt_normalInvMetricMatrix_entry_zero x₀ e i j).fderiv

/-- `normalInvMetricMatrix` has vanishing first derivative at the origin. -/
theorem fderiv_normalInvMetricMatrix_zero [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    fderiv ℝ (normalInvMetricMatrix I M x₀ e) 0 = 0 := by
  have hpi : HasFDerivAt (normalInvMetricMatrix I M x₀ e)
      (0 : _ →L[ℝ] Matrix (Fin n) (Fin n) ℝ) 0 :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
      hasFDerivAt_normalInvMetricMatrix_entry_zero x₀ e i j
  exact hpi.fderiv

/-- On a normal ball, the Levi-Civita covariant derivative of the `j`-th normal coordinate field
along the `i`-th expands in terms of `normalChristoffel`. -/
theorem leviCivitaConnection_normalCoordinateField_eq_sum_normalChristoffel
    [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) (i j : Fin n) :
    leviCivitaConnection I M (normalCoordinateField I M x₀ (Metric.ball 0 r) (e j))
        (normalMap I M x₀ e y)
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i) (normalMap I M x₀ e y)) =
      ∑ k : Fin n, normalChristoffel I M x₀ (Metric.ball 0 r) e i j k y •
        normalCoordinateField I M x₀ (Metric.ball 0 r) (e k) (normalMap I M x₀ e y) := by
  let q := normalMap I M x₀ e y
  let X : Fin n → TangentSpace I q :=
    fun k ↦ normalCoordinateField I M x₀ (Metric.ball 0 r) (e k) q
  let v : TangentSpace I q :=
    leviCivitaConnection I M (normalCoordinateField I M x₀ (Metric.ball 0 r) (e j)) q (X i)
  have hq : q ∈ riemannianExp I M x₀ '' Metric.ball 0 r := by
    rw [show q = riemannianExp I M x₀ (e.repr.symm y) from normalMap_eq_riemannianExp_repr_symm ..]
    exact mem_image_of_mem _ (repr_symm_mem_ball (e := e) hy)
  have hli : LinearIndependent ℝ X :=
    h.linearIndependent_normalCoordinateField e.orthonormal.linearIndependent hq
  have hspan : Submodule.span ℝ (Set.range X) = ⊤ := by
    apply hli.span_eq_top_of_card_eq_finrank'
    have hcard : Module.finrank ℝ (TangentSpace I q) = n := by
      change Module.finrank ℝ E = n
      rw [show Module.finrank ℝ E = Module.finrank ℝ (TangentSpace I x₀) from rfl,
        Module.finrank_eq_card_basis e.toBasis, Fintype.card_fin]
    rw [Fintype.card_fin, hcard]
  let B : Module.Basis (Fin n) ℝ (TangentSpace I q) := Module.Basis.mk hli hspan.ge
  refine InnerProductSpace.ext_inner_right_basis B fun m ↦ ?_
  have hBm : B m = X m := Module.Basis.mk_apply hli hspan.ge m
  rw [hBm]
  change ⟪v, X m⟫_ℝ =
    ⟪∑ k : Fin n, normalChristoffel I M x₀ (Metric.ball 0 r) e i j k y • X k, X m⟫_ℝ
  rw [sum_inner]
  have hG (k l : Fin n) : ⟪X k, X l⟫_ℝ = normalMetricMatrix I M x₀ e y k l := by
    dsimp only [X, q]
    rw [normalCoordinateField_normalMap h e hy k, normalCoordinateField_normalMap h e hy l,
      normalMetricMatrix_apply]
  have hprod : ∑ k : Fin n, normalChristoffel I M x₀ (Metric.ball 0 r) e i j k y * ⟪X k, X m⟫_ℝ =
      ∑ l : Fin n, ⟪v, X l⟫_ℝ *
        (∑ k : Fin n, normalInvMetricMatrix I M x₀ e y l k *
          normalMetricMatrix I M x₀ e y k m) := by
    simp only [normalChristoffel_def, hG, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym : normalInvMetricMatrix I M x₀ e y k l = normalInvMetricMatrix I M x₀ e y l k :=
      congrFun (congrFun (normalInvMetricMatrix_isSymm x₀ e y).eq l) k
    rw [hsym]
    ring
  have hinv_id : ∀ l : Fin n,
      (∑ k : Fin n, normalInvMetricMatrix I M x₀ e y l k * normalMetricMatrix I M x₀ e y k m) =
        if l = m then 1 else 0 := fun l ↦ by
    have h1 := congrFun (congrFun (normalInvMetricMatrix_mul_normalMetricMatrix h e hy) l) m
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h1
  simp only [real_inner_smul_left]
  rw [hprod]
  simp only [hinv_id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- At the origin of any normal domain, all Christoffel symbols vanish. -/
@[simp]
theorem normalChristoffel_zero [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M}
    {U : Set (TangentSpace I x₀)} (h : IsNormalDomain I M x₀ U)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i j k : Fin n) :
    normalChristoffel I M x₀ U e i j k 0 = 0 := by
  have h0 : normalMap I M x₀ e 0 = x₀ := normalMap_zero x₀ e
  have hzero : ∀ (q : M) (hq : q = x₀) (w : TangentSpace I q),
      HEq (leviCivitaConnection I M (normalCoordinateField I M x₀ U (e j)) q w)
        (0 : TangentSpace I x₀) := by
    intro q hq w
    subst hq
    rw [h.leviCivitaConnection_normalCoordinateField_self (e j), zero_apply]
  have hinner : ∀ l : Fin n,
      ⟪leviCivitaConnection I M (normalCoordinateField I M x₀ U (e j)) (normalMap I M x₀ e 0)
          (normalCoordinateField I M x₀ U (e i) (normalMap I M x₀ e 0)),
        normalCoordinateField I M x₀ U (e l) (normalMap I M x₀ e 0)⟫_ℝ = 0 := by
    intro l
    have ha : ∀ (q : M) (hq : q = x₀) (u v : TangentSpace I q),
        HEq u (0 : TangentSpace I x₀) → ⟪u, v⟫_ℝ = 0 := by
      intro q hq u v hu
      subst hq
      rw [eq_of_heq hu, inner_zero_left]
    exact ha _ h0 _ _ (hzero _ h0 _)
  simp [normalChristoffel_def, hinner]

/-- On a normal ball, the Christoffel symbols `normalChristoffel` are `C^∞`. -/
theorem contDiffOn_normalChristoffel [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) (i j k : Fin n) :
    ContDiffOn ℝ ∞ (normalChristoffel I M x₀ (Metric.ball 0 r) e i j k) (Metric.ball 0 r) := by
  refine ContDiffOn.congr (f := fun y ↦ ∑ l : Fin n, normalInvMetricMatrix I M x₀ e y k l *
      ((2 : ℝ)⁻¹ * koszul I
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i))
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e j))
        (normalCoordinateField I M x₀ (Metric.ball 0 r) (e l))
        (normalMap I M x₀ e y))) ?_ ?_
  · refine ContDiffOn.sum fun l _ ↦
      (contDiffOn_normalInvMetricMatrix_entry h e k l).mul (contDiffOn_const.mul ?_)
    have hkos : ContMDiffOn I 𝓘(ℝ) ∞
        (koszul I
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e i))
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e j))
          (normalCoordinateField I M x₀ (Metric.ball 0 r) (e l)))
        (riemannianExp I M x₀ '' Metric.ball 0 r) := by
      have hXi := h.contMDiffOn_normalCoordinateField (e i)
      have hXj := h.contMDiffOn_normalCoordinateField (e j)
      have hXl := h.contMDiffOn_normalCoordinateField (e l)
      exact contMDiffOn_koszul (m := ∞) (k := ∞) h.isOpen_image (by simp) (by simp) hXi hXj hXl
    have hcomp := hkos.comp (contMDiffOn_normalMap h e) fun y hy ↦ by
      change normalMap I M x₀ e y ∈ riemannianExp I M x₀ '' Metric.ball 0 r
      rw [normalMap_eq_riemannianExp_repr_symm]
      exact mem_image_of_mem _ (repr_symm_mem_ball (e := e) hy)
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  · intro y hy
    rw [normalChristoffel_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hq : normalMap I M x₀ e y ∈ riemannianExp I M x₀ '' Metric.ball 0 r := by
      rw [normalMap_eq_riemannianExp_repr_symm]
      exact mem_image_of_mem _ (repr_symm_mem_ball (e := e) hy)
    have h2 := two_inner_leviCivitaConnection_eq_koszul
      (h.mdifferentiableAt_normalCoordinateField (e i) hq)
      (h.mdifferentiableAt_normalCoordinateField (e j) hq)
      (h.mdifferentiableAt_normalCoordinateField (e l) hq)
    congr 1
    linarith

/-- `normalCoordVolDensity` is everywhere nonnegative. -/
theorem normalCoordVolDensity_nonneg {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ normalCoordVolDensity I M x₀ e y :=
  Real.sqrt_nonneg _

/-- `normalCoordVolDensity` equals `TauCeti.riemannianJacobian` of `normalMap` with respect to
the standard orthonormal basis of `EuclideanSpace ℝ (Fin n)`. -/
theorem normalCoordVolDensity_eq_riemannianJacobian {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    normalCoordVolDensity I M x₀ e y =
      riemannianJacobian (I := I) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (normalMap I M x₀ e) y := by
  simp only [normalCoordVolDensity_def, normalMetricMatrix_eq_gram,
    riemannianJacobian_eq_sqrt_det_gram, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]

/-- On a normal ball, `normalCoordVolDensity` is strictly positive. -/
theorem normalCoordVolDensity_pos [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.ball 0 r) :
    0 < normalCoordVolDensity I M x₀ e y := by
  rw [normalCoordVolDensity_def, Real.sqrt_pos]
  exact det_normalMetricMatrix_pos h e hy

@[simp]
theorem normalCoordVolDensity_zero [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    normalCoordVolDensity I M x₀ e 0 = 1 := by
  rw [normalCoordVolDensity_def, normalMetricMatrix_zero, Matrix.det_one, Real.sqrt_one]

/-- `normalCoordVolDensity` is `C^∞` on a normal ball. -/
theorem contDiffOn_normalCoordVolDensity [I.Boundaryless] [T2Space M] {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    ContDiffOn ℝ ∞ (normalCoordVolDensity I M x₀ e) (Metric.ball 0 r) := by
  have hfn : normalCoordVolDensity I M x₀ e =
      fun y ↦ Real.sqrt (normalMetricMatrix I M x₀ e y).det :=
    funext fun y ↦ normalCoordVolDensity_def I M x₀ e y
  rw [hfn]
  have hdet : ContDiffOn ℝ ∞ (fun y ↦ (normalMetricMatrix I M x₀ e y).det) (Metric.ball 0 r) :=
    contDiffOn_det_of_entries (contDiffOn_normalMetricMatrix_entry h e)
  intro y hy
  exact (Real.contDiffAt_sqrt (det_normalMetricMatrix_pos h e hy).ne').comp_contDiffWithinAt y
    (hdet y hy)

/-- `normalCoordVolDensity` has vanishing first derivative at the origin. -/
theorem fderiv_normalCoordVolDensity_zero [I.Boundaryless] [T2Space M] {n : ℕ} (x₀ : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    fderiv ℝ (normalCoordVolDensity I M x₀ e) 0 = 0 := by
  have hdet : HasFDerivAt (fun y ↦ (normalMetricMatrix I M x₀ e y).det)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 :=
    hasFDerivAt_zero_det_of_entries (hasFDerivAt_normalMetricMatrix_entry_zero x₀ e)
  have hdet0 : (normalMetricMatrix I M x₀ e 0).det = 1 := by
    rw [normalMetricMatrix_zero, Matrix.det_one]
  have hsqrt : HasFDerivAt (normalCoordVolDensity I M x₀ e)
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
    have h1 := (Real.hasDerivAt_sqrt (x := (normalMetricMatrix I M x₀ e 0).det)
      (by rw [hdet0]; exact one_ne_zero)).hasFDerivAt
    have hc := h1.comp (0 : EuclideanSpace ℝ (Fin n)) hdet
    have hfn : normalCoordVolDensity I M x₀ e =
        fun y ↦ Real.sqrt (normalMetricMatrix I M x₀ e y).det :=
      funext fun y ↦ normalCoordVolDensity_def I M x₀ e y
    rw [hfn]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using hc
  exact hsqrt.fderiv

/-- **Riemannian volume pullback in geodesic normal coordinates**: pushing forward Lebesgue
measure on `Metric.ball 0 r` weighted by `normalCoordVolDensity` under `normalMap` gives
the restriction of `riemannianVolume` to the normal ball image. -/
theorem map_withDensity_normalCoordVolDensity
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    Measure.map (normalMap I M x₀ e)
        ((MeasureTheory.volume.restrict (Metric.ball 0 r)).withDensity
          (fun y ↦ ENNReal.ofReal (normalCoordVolDensity I M x₀ e y))) =
      (riemannianVolume I M).restrict (normalMap I M x₀ e '' Metric.ball 0 r) := by
  obtain ⟨Φ, hsrc, hcoe⟩ := exists_partialDiffeomorph_normalMap h e
  let Φ₁ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (EuclideanSpace ℝ (Fin n)) M 1 :=
    { toPartialEquiv := Φ.toPartialEquiv
      open_source := Φ.open_source
      open_target := Φ.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by simp)
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by simp) }
  have hmap := Φ₁.map_withDensity_riemannianJacobian one_ne_zero
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hΦ_coe : ⇑Φ₁ = normalMap I M x₀ e := hcoe
  have hΦ_src : Φ₁.source = Metric.ball 0 r := hsrc
  have hΦ_tgt : Φ₁.target = normalMap I M x₀ e '' Metric.ball 0 r := by
    have h1 := Φ₁.toPartialEquiv.image_source_eq_target
    rw [hΦ_src, hΦ_coe] at h1
    exact h1.symm
  have hvol : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.addHaar =
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    OrthonormalBasis.addHaar_eq_volume (EuclideanSpace.basisFun (Fin n) ℝ)
  change Measure.map (⇑Φ₁)
      (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.addHaar.restrict Φ₁.source).withDensity
        (fun x ↦ ENNReal.ofReal (riemannianJacobian (I := I)
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (⇑Φ₁) x))) =
      (riemannianVolume I M).restrict Φ₁.target at hmap
  rw [hΦ_src, hΦ_tgt, hΦ_coe, hvol] at hmap
  simpa only [← normalCoordVolDensity_eq_riemannianJacobian] using hmap

/-- **Change of variables for Riemannian Lebesgue integrals in normal coordinates**. -/
theorem setLIntegral_riemannianVolume_normalMap [I.Boundaryless] [T2Space M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {x₀ : M} {r : ℝ}
    (h : IsNormalDomain I M x₀ (Metric.ball 0 r))
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    {φ : M → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ q in normalMap I M x₀ e '' Metric.ball 0 r, φ q ∂riemannianVolume I M =
      ∫⁻ y in Metric.ball 0 r,
        ENNReal.ofReal (normalCoordVolDensity I M x₀ e y) * φ (normalMap I M x₀ e y) := by
  have hmeas : AEMeasurable (normalMap I M x₀ e)
      ((MeasureTheory.volume.restrict (Metric.ball 0 r)).withDensity
        (fun y ↦ ENNReal.ofReal (normalCoordVolDensity I M x₀ e y))) :=
    ((contMDiffOn_normalMap h e).continuousOn.aemeasurable Metric.isOpen_ball.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hdens : AEMeasurable (fun y ↦ ENNReal.ofReal (normalCoordVolDensity I M x₀ e y))
      (MeasureTheory.volume.restrict (Metric.ball 0 r)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (contDiffOn_normalCoordVolDensity h e).continuousOn).aemeasurable
      Metric.isOpen_ball.measurableSet
  rw [← map_withDensity_normalCoordVolDensity h e, lintegral_map' hφ.aemeasurable hmeas]
  simpa only [Function.comp_apply, Pi.mul_apply] using
    lintegral_withDensity_eq_lintegral_mul₀' hdens (hφ.comp_aemeasurable hmeas)

end MetricAndDensity

/-! ### 3. `O(n)` change-of-orthonormal-basis invariance -/

section ChangeOfBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Changing orthonormal basis at `x₀` transforms `normalMap` by the linear isometry
`e'.repr ∘ e.repr.symm`. -/
theorem normalMap_changeBasis {n : ℕ} (x₀ : M)
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    normalMap I M x₀ e y = normalMap I M x₀ e' (e'.repr (e.repr.symm y)) := by
  simp only [normalMap_eq_riemannianExp_repr_symm, LinearIsometryEquiv.symm_apply_apply]

private lemma mfderiv_normalMap_changeBasis {n : ℕ} (x₀ : M)
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y w : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) y w =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e')
        (e'.repr (e.repr.symm y)) (e'.repr (e.repr.symm w)) := by
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := (e.repr.symm.trans e'.repr).toLinearEquiv.toLinearMap
      cont := (e.repr.symm.trans e'.repr).continuous }
  let Ainv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := (e'.repr.symm.trans e.repr).toLinearEquiv.toLinearMap
      cont := (e'.repr.symm.trans e.repr).continuous }
  have hfn : normalMap I M x₀ e = normalMap I M x₀ e' ∘ A := funext (normalMap_changeBasis x₀ e e')
  have hAinv : ∀ z, A (Ainv z) = z := fun z ↦ by
    change e'.repr (e.repr.symm (e.repr (e'.repr.symm z))) = z
    simp
  rw [hfn]
  by_cases hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (normalMap I M x₀ e') (A y)
  · have hcomp := hd.hasMFDerivAt.comp y A.hasFDerivAt.hasMFDerivAt
    have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e' ∘ A) y =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e') (A y)).comp A :=
      hcomp.mfderiv
    exact congrArg (· w) hmf
  · have hd' : ¬ MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
        (normalMap I M x₀ e' ∘ A) y := by
      intro hcomp
      have hrec : normalMap I M x₀ e' = (normalMap I M x₀ e' ∘ A) ∘ Ainv := by
        funext z
        simp only [Function.comp_apply, hAinv]
      have hAy : Ainv (A y) = y := by
        change e.repr (e'.repr.symm (e'.repr (e.repr.symm y))) = y
        simp
      have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
          ((normalMap I M x₀ e' ∘ A) ∘ Ainv) (A y) :=
        (hAy.symm ▸ hcomp).comp (A y) Ainv.differentiableAt.mdifferentiableAt
      exact hd (hrec ▸ hmd)
    have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e' ∘ A) y = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt hd'
    have h2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e') (A y) = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt hd
    rw [h1]
    change (0 : TangentSpace I (normalMap I M x₀ e' (A y))) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e') (A y) (A w)
    rw [h2]
    rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma orthogonal_basisChange_mul {n : ℕ} {x₀ : M}
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)) :
    let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ ⟪e' a, e i⟫_ℝ;
    Oᵀ * O = 1 ∧ O * Oᵀ = 1 := by
  let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ ⟪e' a, e i⟫_ℝ
  have hleft : Oᵀ * O = 1 := by
    ext i j
    simp only [O, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hs := e'.sum_inner_mul_inner (e i) (e j)
    have hcomm : ∑ a : Fin n, ⟪e' a, e i⟫_ℝ * ⟪e' a, e j⟫_ℝ =
        ∑ a : Fin n, ⟪e i, e' a⟫_ℝ * ⟪e' a, e j⟫_ℝ :=
      Finset.sum_congr rfl fun a _ ↦ by rw [real_inner_comm (e' a) (e i)]
    rw [hcomm, hs]
    exact orthonormal_iff_ite.mp e.orthonormal i j
  exact ⟨hleft, mul_eq_one_comm.1 hleft⟩

/-- Under a change of orthonormal basis `e ↦ e'` with transition matrix `O a i = ⟪e' a, e i⟫`,
`normalMetricMatrix` transforms as `Oᵀ * G' * O`. -/
theorem normalMetricMatrix_changeBasis {n : ℕ} (x₀ : M)
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ ⟪e' a, e i⟫_ℝ;
    normalMetricMatrix I M x₀ e y =
      Oᵀ * normalMetricMatrix I M x₀ e' (e'.repr (e.repr.symm y)) * O := by
  let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ ⟪e' a, e i⟫_ℝ
  have hsingle (k : Fin n) : e'.repr (e.repr.symm (EuclideanSpace.single k (1 : ℝ))) =
      ∑ a : Fin n, ⟪e' a, e k⟫_ℝ • EuclideanSpace.single a (1 : ℝ) := by
    rw [e.repr_symm_single]
    apply e'.repr.symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply, map_sum]
    have hsum := (e'.sum_repr (e k)).symm
    refine hsum.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    rw [map_smul, e'.repr_symm_single, e'.repr_apply_apply]
  ext i j
  rw [normalMetricMatrix_apply, mfderiv_normalMap_changeBasis x₀ e e' y,
    mfderiv_normalMap_changeBasis x₀ e e' y, hsingle i, hsingle j]
  let q := e'.repr (e.repr.symm y)
  have hq : normalMap I M x₀ e y = normalMap I M x₀ e' q := normalMap_changeBasis x₀ e e' y
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] TangentSpace I (normalMap I M x₀ e' q) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e') q
  have hL (k : Fin n) :
      L (∑ a : Fin n, ⟪e' a, e k⟫_ℝ • EuclideanSpace.single a (1 : ℝ)) =
        ∑ a : Fin n, ⟪e' a, e k⟫_ℝ • L (EuclideanSpace.single a (1 : ℝ)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ L.map_smul _ _
  have hrhs :
      ⟪L (∑ a : Fin n, ⟪e' a, e i⟫_ℝ • EuclideanSpace.single a (1 : ℝ)),
        L (∑ b : Fin n, ⟪e' b, e j⟫_ℝ • EuclideanSpace.single b (1 : ℝ))⟫_ℝ =
        (Oᵀ * normalMetricMatrix I M x₀ e' q * O) i j := by
    rw [hL i, hL j, sum_inner]
    simp only [real_inner_smul_left, inner_sum, real_inner_smul_right,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hLab : ⟪L (EuclideanSpace.single a (1 : ℝ)), L (EuclideanSpace.single b (1 : ℝ))⟫_ℝ =
        normalMetricMatrix I M x₀ e' q a b := (normalMetricMatrix_apply I M x₀ e' q a b).symm
    rw [hLab]
    simp only [O, Matrix.of_apply]
    ring
  have hpt : ∀ (p₁ p₂ : M) (hp : p₁ = p₂) (u v : TangentSpace I p₂),
      @inner ℝ (TangentSpace I p₁) _ u v = @inner ℝ (TangentSpace I p₂) _ u v := by
    intro p₁ p₂ hp u v
    subst hp
    rfl
  exact (hpt _ _ hq _ _).trans hrhs

/-- Under a change of orthonormal basis `e ↦ e'`, `normalInvMetricMatrix` transforms as
`Oᵀ * G'⁻¹ * O`. -/
theorem normalInvMetricMatrix_changeBasis {n : ℕ} (x₀ : M)
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ ⟪e' a, e i⟫_ℝ;
    normalInvMetricMatrix I M x₀ e y =
      Oᵀ * normalInvMetricMatrix I M x₀ e' (e'.repr (e.repr.symm y)) * O := by
  let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ ⟪e' a, e i⟫_ℝ
  obtain ⟨hleft, hright⟩ := orthogonal_basisChange_mul e e'
  set G' := normalMetricMatrix I M x₀ e' (e'.repr (e.repr.symm y))
  have hG : normalMetricMatrix I M x₀ e y = Oᵀ * G' * O :=
    normalMetricMatrix_changeBasis x₀ e e' y
  rw [normalInvMetricMatrix_def, normalInvMetricMatrix_def, hG]
  by_cases hG' : IsUnit G'.det
  · refine Matrix.inv_eq_left_inv ?_
    calc
      (Oᵀ * G'⁻¹ * O) * (Oᵀ * G' * O) = Oᵀ * G'⁻¹ * (O * Oᵀ) * G' * O := by
        simp only [Matrix.mul_assoc]
      _ = Oᵀ * (G'⁻¹ * G') * O := by
        rw [hright, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = Oᵀ * O := by rw [Matrix.nonsing_inv_mul _ hG', Matrix.mul_one]
      _ = 1 := hleft
  · have h0 : G'.det = 0 := by simpa [isUnit_iff_ne_zero] using hG'
    have hdet0 : (Oᵀ * G' * O).det = 0 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0]
      ring
    have hinv1 : (Oᵀ * G' * O)⁻¹ = 0 := by
      rw [Matrix.inv_def, hdet0, Ring.inverse_zero, zero_smul]
    have hinv2 : G'⁻¹ = 0 := by
      rw [Matrix.inv_def, h0, Ring.inverse_zero, zero_smul]
    change (Oᵀ * G' * O)⁻¹ = Oᵀ * G'⁻¹ * O
    rw [hinv1, hinv2, Matrix.mul_zero, Matrix.zero_mul]

/-- `normalCoordVolDensity` is `O(n)`-invariant under change of orthonormal basis at `x₀`. -/
theorem normalCoordVolDensity_changeBasis {n : ℕ} (x₀ : M)
    (e e' : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀))
    (y : EuclideanSpace ℝ (Fin n)) :
    normalCoordVolDensity I M x₀ e y =
      normalCoordVolDensity I M x₀ e' (e'.repr (e.repr.symm y)) := by
  obtain ⟨hleft, _⟩ := orthogonal_basisChange_mul e e'
  let O : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a i ↦ ⟪e' a, e i⟫_ℝ
  have hOsq : O.det * O.det = 1 := by
    calc
      O.det * O.det = Oᵀ.det * O.det := by rw [Matrix.det_transpose]
      _ = (Oᵀ * O).det := (Matrix.det_mul Oᵀ O).symm
      _ = 1 := by rw [hleft, Matrix.det_one]
  rw [normalCoordVolDensity_def, normalCoordVolDensity_def,
    normalMetricMatrix_changeBasis x₀ e e' y, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  congr 1
  calc
    O.det * (normalMetricMatrix I M x₀ e' (e'.repr (e.repr.symm y))).det * O.det
      = (O.det * O.det) *
          (normalMetricMatrix I M x₀ e' (e'.repr (e.repr.symm y))).det := by ring
    _ = (normalMetricMatrix I M x₀ e' (e'.repr (e.repr.symm y))).det := by
      rw [hOsq, one_mul]

end ChangeOfBasis

/-! ### 4. Uniform normal radius on compact manifolds -/

section UniformRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M]

/-- On a compact boundaryless smooth Riemannian manifold, there is a single positive radius `r`
such that `Metric.ball 0 r` is a normal domain at every point `x₀ : M`. -/
theorem exists_uniform_normalRadius :
    ∃ r > 0, ∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r) := by
  obtain ⟨r, hr, _, -, hU, hdom⟩ :=
    isCompact_univ.exists_pos_exists_isOpen_superset_forall_isNormalDomain_ball (I := I) (M := M)
  exact ⟨r, hr, fun x₀ ↦ hdom x₀ (hU (Set.mem_univ x₀))⟩

/-- Bundled uniform normal-chart theorem on a compact boundaryless smooth Riemannian manifold:
there is a uniform radius `r > 0` such that at every `x₀ : M` and every orthonormal basis `e`,
`normalMap` is an open embedding on `Metric.ball 0 r` with canonical 0-jets and vanishing
metric/volume 1-jets and Christoffel symbols at the origin. -/
theorem exists_uniform_normalChart_data :
    ∃ r > 0, ∀ x₀ : M, IsNormalDomain I M x₀ (Metric.ball 0 r) ∧
      ∀ {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x₀)),
        Topology.IsOpenEmbedding
            (Set.domRestrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
              (normalMap I M x₀ e)) ∧
          normalMap I M x₀ e 0 = x₀ ∧
          (∀ i : Fin n,
            mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (normalMap I M x₀ e) 0
              (EuclideanSpace.single i (1 : ℝ)) = e i) ∧
          normalMetricMatrix I M x₀ e 0 = 1 ∧
          fderiv ℝ (normalMetricMatrix I M x₀ e) 0 = 0 ∧
          normalInvMetricMatrix I M x₀ e 0 = 1 ∧
          fderiv ℝ (normalInvMetricMatrix I M x₀ e) 0 = 0 ∧
          (∀ i j k : Fin n, normalChristoffel I M x₀ (Metric.ball 0 r) e i j k 0 = 0) ∧
          normalCoordVolDensity I M x₀ e 0 = 1 ∧
          fderiv ℝ (normalCoordVolDensity I M x₀ e) 0 = 0 := by
  obtain ⟨r, hr, hdom⟩ := exists_uniform_normalRadius I M
  refine ⟨r, hr, fun x₀ ↦ ⟨hdom x₀, fun e ↦ ?_⟩⟩
  exact ⟨isOpenEmbedding_normalMap_restrict (hdom x₀) e, normalMap_zero x₀ e,
    mfderiv_normalMap_zero_single x₀ e, normalMetricMatrix_zero x₀ e,
    fderiv_normalMetricMatrix_zero x₀ e, normalInvMetricMatrix_zero x₀ e,
    fderiv_normalInvMetricMatrix_zero x₀ e, normalChristoffel_zero (hdom x₀) e,
    normalCoordVolDensity_zero x₀ e, fderiv_normalCoordVolDensity_zero x₀ e⟩

end UniformRadius

/-! ### 5. Non-vacuity witness on Euclidean 2-space -/

section EuclideanWitness

/-- Non-vacuity witness on the nontrivial flat Riemannian manifold `EuclideanSpace ℝ (Fin 2)`
at basepoint `0` with the standard orthonormal basis: `Metric.ball 0 1` is a normal domain,
`normalMap` is the identity, `normalMetricMatrix = 1`, `normalInvMetricMatrix = 1`, and
`normalCoordVolDensity = 1`. -/
theorem normalChart_euclidean_fin2_witness (y : EuclideanSpace ℝ (Fin 2)) :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      ∃ e : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0),
        IsNormalDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0
            (Metric.ball 0 (1 : ℝ)) ∧
          normalMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 e y = y ∧
          normalMetricMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0 e y = 1 ∧
          normalInvMetricMatrix 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0
            e y = 1 ∧
          normalCoordVolDensity 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 0
            e y = 1 := by
  let F := EuclideanSpace ℝ (Fin 2)
  let iso : F ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, F) (0 : F) :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace (0 : F)).symm.toLinearEquiv
      norm_map' := fun v ↦ by
        change ‖(NormedSpace.fromTangentSpace (0 : F)).symm v‖ = ‖v‖
        simpa using (norm_tangentSpace_vectorSpace (x := (0 : F))
          (v := (NormedSpace.fromTangentSpace (0 : F)).symm v)) }
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, F) (0 : F)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).map iso
  have hmap : ∀ z : F, normalMap 𝓘(ℝ, F) F 0 e z = z := fun z ↦ by
    rw [normalMap_eq_riemannianExp_repr_symm, riemannianExp_model_space, zero_add]
    rfl
  have hmet : normalMetricMatrix 𝓘(ℝ, F) F 0 e y = 1 := by
    have hfun : normalMap 𝓘(ℝ, F) F 0 e = id := funext hmap
    ext i j
    rw [normalMetricMatrix_apply, hfun, mfderiv_id]
    change ⟪(EuclideanSpace.single i (1 : ℝ) : F),
        (EuclideanSpace.single j (1 : ℝ) : F)⟫_ℝ = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    simp [Matrix.one_apply, EuclideanSpace.inner_single_left]
  refine ⟨inferInstance, e, isNormalDomain_ball_model_space 0 one_pos, hmap y, hmet, ?_, ?_⟩
  · rw [normalInvMetricMatrix_def, hmet, inv_one]
  · rw [normalCoordVolDensity_def, hmet, Matrix.det_one, Real.sqrt_one]

end EuclideanWitness

end TauCeti

end
