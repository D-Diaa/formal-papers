/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.CartanHadamard
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The Positive Orthant as a Flat Hadamard Riemannian Manifold

This module develops the geometry of the open positive orthant
`ℝ^N_{++} = {x ∈ ℝ^N | ∀ i, 0 < x_i}` equipped with the Dikin / logarithmic diagonal Riemannian
metric `G(x) = diag(x₀⁻², ..., x_{N-1}⁻²)`, modeled via `TauCeti.WithMetric` over
`positiveOrthantOpens N : Opens (EuclideanSpace ℝ (Fin N))`.

## Main declarations

* `Manifold.positiveOrthantOpens`, `Manifold.mem_positiveOrthantOpens`: the open
  positive orthant (`ContractibleSpace`, `SimplyConnectedSpace`, `ConnectedSpace`).
* `Manifold.positiveOrthantMetric`, `Manifold.positiveOrthantMetric_def`,
  `Manifold.positiveOrthantMetric_inner`: the smooth (`C^∞`) Dikin diagonal metric.
* `Manifold.PositiveOrthant`, `PositiveOrthant.coord`, `PositiveOrthant.coord_pos`,
  `PositiveOrthant.mk`, `PositiveOrthant.ext`: manifold carrier with induced Riemannian
  `MetricSpace`, `IsRiemannianManifold`, `IsHadamardManifold`, `ConnectedSpace`,
  `SimplyConnectedSpace`, and `T3Space`.
* `Manifold.positiveOrthantLogIsometry`: global `C^∞` Riemannian isometry onto
  `EuclideanSpace ℝ (Fin N)` via coordinatewise `Real.log` and `Real.exp`.
* `Manifold.dist_positiveOrthant_eq`,
  `Manifold.curvatureTensor_positiveOrthant_eq_zero`,
  `Manifold.inner_curvatureTensor_positiveOrthant_nonpos`,
  `Manifold.instIsHadamardManifoldPositiveOrthant`,
  `Manifold.expDomain_positiveOrthant_eq_univ`,
  `Manifold.riemannianExp_positiveOrthant_eq`,
  `Manifold.positiveOrthantGeodesic`,
  `Manifold.isGeodesicSegment_positiveOrthantGeodesic`,
  `Manifold.mgradient_positiveOrthant_coord`,
  `Manifold.mgradient_positiveOrthant_comp_coord`: completeness, properness, distance,
  flatness, Hadamard instance, exponential map, minimizing geodesics, and coordinate gradient
  formulas.
* `Manifold.isGeodesicallyConvex_positiveOrthant_iff_convex_image`: transfer of geodesic
  convexity to Euclidean convexity under `positiveOrthantLogIsometry`, plus box convexity.
* Concrete witnesses on `PositiveOrthant 2` and `PositiveOrthant 3`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### 1. Open Positive Orthant and the Dikin Diagonal Metric -/

section OpenPositiveOrthant

/-- The open positive orthant `{x ∈ EuclideanSpace ℝ (Fin N) | ∀ i, 0 < x i}` as an open subset
of Euclidean `N`-space. -/
def positiveOrthantOpens (N : ℕ) : Opens (EuclideanSpace ℝ (Fin N)) where
  carrier := {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, 0 < x i}
  is_open' := by
    rw [show {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, 0 < x i} =
        ⋂ i : Fin N, {x : EuclideanSpace ℝ (Fin N) | 0 < x i} by ext x; simp]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)

/-- Set coercion of `positiveOrthantOpens N`. -/
@[simp]
theorem coe_positiveOrthantOpens (N : ℕ) :
    (positiveOrthantOpens N : Set (EuclideanSpace ℝ (Fin N))) =
      {x : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, 0 < x i} := by
  rw [positiveOrthantOpens, Opens.coe_mk]

/-- Membership characterization for `positiveOrthantOpens N`. -/
@[simp, grind =]
theorem mem_positiveOrthantOpens {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ positiveOrthantOpens N ↔ ∀ i : Fin N, 0 < x i := Iff.rfl

/-- The open positive orthant is convex in `EuclideanSpace ℝ (Fin N)`. -/
theorem convex_positiveOrthantOpens (N : ℕ) :
    Convex ℝ (positiveOrthantOpens N : Set (EuclideanSpace ℝ (Fin N))) := by
  intro x hx y hy a b ha hb hab i
  simp only [SetLike.mem_coe, mem_positiveOrthantOpens] at hx hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [show b = 1 by linarith, one_mul, zero_mul, zero_add]; exact hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)

/-- The open positive orthant is nonempty (containing the all-ones vector). -/
theorem nonempty_positiveOrthantOpens (N : ℕ) :
    (positiveOrthantOpens N : Set (EuclideanSpace ℝ (Fin N))).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)), fun _ ↦ zero_lt_one⟩

/-- The open positive orthant is contractible. -/
instance instContractibleSpacePositiveOrthantOpens (N : ℕ) :
    ContractibleSpace (positiveOrthantOpens N) :=
  (convex_positiveOrthantOpens N).contractibleSpace (nonempty_positiveOrthantOpens N)

/-- The open positive orthant is simply connected. -/
instance instSimplyConnectedSpacePositiveOrthantOpens (N : ℕ) :
    SimplyConnectedSpace (positiveOrthantOpens N) := SimplyConnectedSpace.ofContractible _

/-- The open positive orthant is connected. -/
instance instConnectedSpacePositiveOrthantOpens (N : ℕ) :
    ConnectedSpace (positiveOrthantOpens N) := PathConnectedSpace.connectedSpace

private def positiveOrthantBilinear (N : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  ∑ i : Fin N, (x i)⁻¹ ^ 2 •
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ))

private lemma positiveOrthantBilinear_apply (N : ℕ) (x u v : EuclideanSpace ℝ (Fin N)) :
    positiveOrthantBilinear N x u v = ∑ i : Fin N, (x i)⁻¹ ^ 2 * u i * v i := by
  simp only [positiveOrthantBilinear, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma positiveOrthantBilinear_pos {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i : Fin N, 0 < x i) {u : EuclideanSpace ℝ (Fin N)} (hu : u ≠ 0) :
    0 < positiveOrthantBilinear N x u u := by
  have hex : ∃ i : Fin N, u i ≠ 0 := by by_contra! h; exact hu (by ext i; exact h i)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [positiveOrthantBilinear_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun i _ ↦ ?_) (Finset.mem_univ i₀))
  · simpa [mul_assoc] using mul_pos (pow_pos (inv_pos.mpr (hx i₀)) 2) (mul_self_pos.mpr hi₀)
  · simpa [mul_assoc] using mul_nonneg (sq_nonneg (x i)⁻¹) (mul_self_nonneg (u i))

private lemma contDiffAt_positiveOrthantBilinear {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i : Fin N, 0 < x i) : ContDiffAt ℝ ∞ (positiveOrthantBilinear N) x := by
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let proj := fun i : Fin N ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
  have hterm : ∀ i : Fin N, ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦
      ((y i)⁻¹ ^ 2 • ((proj i).smulRight (proj i)) :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) x := fun i ↦
    (((proj i).contDiff.contDiffAt.inv (hx i).ne').pow 2).smul
      (contDiffAt_const (𝕜 := ℝ) (c := ((proj i).smulRight (proj i) :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)))
  change ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ i : Fin N, ((y i)⁻¹ ^ 2 •
    ((proj i).smulRight (proj i)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) x
  exact ContDiffAt.sum fun i _ ↦ hterm i

private lemma tangentCoordChange_opens_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens E) (x y : U) : tangentCoordChange 𝓘(ℝ, E) x y y = ContinuousLinearMap.id ℝ E := by
  have hcomp : extChartAt 𝓘(ℝ, E) y ∘ (extChartAt 𝓘(ℝ, E) x).symm =ᶠ[𝓝 (y : E)] id := by
    filter_upwards [U.isOpen.mem_nhds y.2] with z hz
    have hzt : z ∈ (extChartAt 𝓘(ℝ, E) x).target := by rwa [U.extChartAt_opens_target x]
    change (((extChartAt 𝓘(ℝ, E) x).symm z : U) : E) = z
    rw [U.coe_extChartAt_symm_apply x hzt]; rfl
  ext v
  rw [tangentCoordChange_def, show extChartAt 𝓘(ℝ, E) x y = (y : E) from rfl,
    ModelWithCorners.range_eq_univ, fderivWithin_univ, hcomp.fderiv_eq]; simp

/-- The smooth (`C^∞`) Dikin diagonal Riemannian metric `G(x) = diag(x₀⁻², ..., x_{N-1}⁻²)` on
`positiveOrthantOpens N`. -/
def positiveOrthantMetric (N : ℕ) :
    ContMDiffRiemannianMetric (𝓡 N) ∞ (EuclideanSpace ℝ (Fin N))
      (fun x : positiveOrthantOpens N ↦ TangentSpace (𝓡 N) x) where
  inner x := (ContinuousLinearMap.precomp ℝ
      (tangentSpaceCastModel (𝓡 N) x).toContinuousLinearMap).comp
    ((positiveOrthantBilinear N x.1).comp
      (tangentSpaceCastModel (𝓡 N) x).toContinuousLinearMap)
  symm x u v := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearEquiv.coe_coe, positiveOrthantBilinear_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  pos x u hu := by
    have hu' : tangentSpaceCastModel (𝓡 N) x u ≠ 0 :=
      (tangentSpaceCastModel (𝓡 N) x).map_ne_zero_iff.mpr hu
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearEquiv.coe_coe] using positiveOrthantBilinear_pos x.2 hu'
  isVonNBounded x := by
    have hE := (positiveOrthantBilinear N x.1).isVonNBounded_setOf_lt_one_of_pos fun v hv ↦
      positiveOrthantBilinear_pos x.2 hv
    refine (hE.image (tangentSpaceCastModel (𝓡 N) x).symm.toContinuousLinearMap).subset ?_
    intro u hu; exact ⟨tangentSpaceCastModel (𝓡 N) x u, hu, by simp⟩
  contMDiff x := by
    rw [contMDiffAt_section_iff]
    have hsmooth : ContMDiffAt (𝓡 N)
        𝓘(ℝ, EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ∞
        (fun y : positiveOrthantOpens N ↦ positiveOrthantBilinear N y.1) x :=
      (contDiffAt_positiveOrthantBilinear x.2).contMDiffAt.comp x (contMDiff_subtype_val x)
    refine hsmooth.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    have hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin N)) x).source := by simp [Opens.chartAt_eq]
    ext u v; dsimp only
    rw [Bundle.trivializationAt_bilinearForm_apply hy,
      tangentCoordChange_opens_self (positiveOrthantOpens N) x y]; rfl

/-- Definitional unfolding of the fiberwise bilinear form of `positiveOrthantMetric`. -/
theorem positiveOrthantMetric_def (N : ℕ) (x : positiveOrthantOpens N) :
    (positiveOrthantMetric N).inner x =
      (ContinuousLinearMap.precomp ℝ (tangentSpaceCastModel (𝓡 N) x).toContinuousLinearMap).comp
        ((∑ i : Fin N, (x.1 i)⁻¹ ^ 2 •
            ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).smulRight
              (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ))).comp
          (tangentSpaceCastModel (𝓡 N) x).toContinuousLinearMap) := by
  rw [positiveOrthantMetric]; simp only [positiveOrthantBilinear]

/-- Coordinate inner-product formula for `positiveOrthantMetric`:
`(positiveOrthantMetric N).inner x u v = ∑ i, (x.1 i)⁻¹ ^ 2 * u_i * v_i`. -/
@[simp, grind =]
theorem positiveOrthantMetric_inner (N : ℕ) (x : positiveOrthantOpens N)
    (u v : TangentSpace (𝓡 N) x) :
    (positiveOrthantMetric N).inner x u v = ∑ i : Fin N, (x.1 i)⁻¹ ^ 2 *
      (tangentSpaceCastModel (𝓡 N) x u) i * (tangentSpaceCastModel (𝓡 N) x v) i := by
  rw [positiveOrthantMetric_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearEquiv.coe_coe, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end OpenPositiveOrthant

/-! ### 2. The `PositiveOrthant` Manifold Carrier and Metric Space Structure -/

section Carrier

/-- The open positive orthant `ℝ^N_{++}` equipped with the Dikin / logarithmic diagonal metric
`G(x) = diag(x₀⁻², ..., x_{N-1}⁻²)`, packaged via `TauCeti.WithMetric`. -/
abbrev PositiveOrthant (N : ℕ) := TauCeti.WithMetric (positiveOrthantMetric N)

namespace PositiveOrthant

/-- The `i`-th coordinate of a point in `PositiveOrthant N`. -/
def coord {N : ℕ} (x : PositiveOrthant N) (i : Fin N) : ℝ := x.ofWithMetric.1 i

/-- Definitional formula for `PositiveOrthant.coord`. -/
theorem coord_def {N : ℕ} (x : PositiveOrthant N) (i : Fin N) :
    x.coord i = x.ofWithMetric.1 i := by rw [coord]

/-- Every coordinate of a point in `PositiveOrthant N` is strictly positive. -/
theorem coord_pos {N : ℕ} (x : PositiveOrthant N) (i : Fin N) : 0 < x.coord i := by
  rw [coord_def]; exact x.ofWithMetric.2 i

/-- Construct a point of `PositiveOrthant N` from a vector in `EuclideanSpace ℝ (Fin N)` whose
coordinates are all strictly positive. -/
def mk {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (hx : ∀ i : Fin N, 0 < x i) : PositiveOrthant N :=
  WithMetric.toWithMetric (positiveOrthantMetric N) ⟨x, mem_positiveOrthantOpens.2 hx⟩

/-- Definitional formula for `PositiveOrthant.mk`. -/
theorem mk_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (hx : ∀ i : Fin N, 0 < x i) :
    mk x hx =
      WithMetric.toWithMetric (positiveOrthantMetric N) ⟨x, mem_positiveOrthantOpens.2 hx⟩ := by
  rw [mk]

/-- Evaluating the `i`-th coordinate of `PositiveOrthant.mk x hx` gives `x i`. -/
@[simp, grind =]
theorem coord_mk {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (hx : ∀ i : Fin N, 0 < x i) (i : Fin N) :
    (mk x hx).coord i = x i := by
  rw [coord_def, mk_def, WithMetric.ofWithMetric_toWithMetric]

/-- Unwrapping `PositiveOrthant.mk x hx` recovers `x` in `EuclideanSpace ℝ (Fin N)`. -/
@[simp]
theorem ofWithMetric_mk {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (hx : ∀ i : Fin N, 0 < x i) :
    ((mk x hx).ofWithMetric : EuclideanSpace ℝ (Fin N)) = x := by
  rw [mk_def, WithMetric.ofWithMetric_toWithMetric]

/-- Two points of `PositiveOrthant N` are equal if and only if all their coordinates agree. -/
@[ext]
theorem ext {N : ℕ} {x y : PositiveOrthant N} (h : ∀ i : Fin N, x.coord i = y.coord i) :
    x = y := by
  apply WithMetric.ofWithMetric_injective; apply Subtype.ext; ext i
  simpa only [coord_def] using h i

/-- Continuity of the `i`-th coordinate function on `PositiveOrthant N`. -/
@[continuity, fun_prop]
theorem continuous_coord {N : ℕ} (i : Fin N) :
    Continuous (fun x : PositiveOrthant N ↦ x.coord i) := by
  rw [show (fun x : PositiveOrthant N ↦ x.coord i) =
    fun x ↦ x.ofWithMetric.1 i from funext fun x ↦ x.coord_def i]
  exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp
    (continuous_subtype_val.comp WithMetric.continuous_ofWithMetric)

/-- Smoothness (`C^∞`) of the `i`-th coordinate function on `PositiveOrthant N`. -/
theorem contMDiff_coord {N : ℕ} (i : Fin N) :
    ContMDiff (𝓡 N) 𝓘(ℝ) ∞ (fun x : PositiveOrthant N ↦ x.coord i) := by
  rw [show (fun x : PositiveOrthant N ↦ x.coord i) =
    fun x ↦ x.ofWithMetric.1 i from funext fun x ↦ x.coord_def i]
  exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contMDiff.comp
    (contMDiff_subtype_val.comp WithMetric.contMDiff_ofWithMetric)

end PositiveOrthant

/-- `PositiveOrthant N` is contractible. -/
instance instContractibleSpacePositiveOrthant (N : ℕ) : ContractibleSpace (PositiveOrthant N) :=
  (WithMetric.homeomorph (positiveOrthantMetric N)).contractibleSpace_iff.2 inferInstance

/-- `PositiveOrthant N` is simply connected. -/
instance instSimplyConnectedSpacePositiveOrthant (N : ℕ) :
    SimplyConnectedSpace (PositiveOrthant N) := SimplyConnectedSpace.ofContractible _

/-- `PositiveOrthant N` is connected. -/
instance instConnectedSpacePositiveOrthant (N : ℕ) : ConnectedSpace (PositiveOrthant N) :=
  PathConnectedSpace.connectedSpace

/-- `PositiveOrthant N` is a regular topological space. -/
instance instRegularSpacePositiveOrthant (N : ℕ) : RegularSpace (PositiveOrthant N) :=
  (WithMetric.homeomorph (positiveOrthantMetric N)).isInducing.regularSpace

/-- `PositiveOrthant N` is a `T₀` topological space. -/
instance instT0SpacePositiveOrthant (N : ℕ) : T0Space (PositiveOrthant N) :=
  (WithMetric.homeomorph (positiveOrthantMetric N)).isEmbedding.t0Space

/-- `PositiveOrthant N` is a `T₃` topological space. -/
instance instT3SpacePositiveOrthant (N : ℕ) : T3Space (PositiveOrthant N) := ⟨⟩

/-- The Riemannian metric space structure on `PositiveOrthant N`, induced by
`TauCeti.MetricSpace.ofRiemannianMetric` and sharing the manifold topology definitionally. -/
@[reducible]
instance instMetricSpacePositiveOrthant (N : ℕ) : MetricSpace (PositiveOrthant N) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 N) (PositiveOrthant N)

/-- `PositiveOrthant N` equipped with its induced Riemannian metric satisfies
`IsRiemannianManifold`. -/
instance instIsRiemannianManifoldPositiveOrthant (N : ℕ) :
    IsRiemannianManifold (𝓡 N) (PositiveOrthant N) := inferInstance

private lemma tangentSpaceCastModel_mfderiv_ofWithMetric {N : ℕ} (x : PositiveOrthant N)
    (v : TangentSpace (𝓡 N) x) :
    tangentSpaceCastModel (𝓡 N) x.ofWithMetric
        (mfderiv (𝓡 N) (𝓡 N) WithMetric.ofWithMetric x v) = tangentSpaceCastModel (𝓡 N) x v := by
  rw [WithMetric.mfderiv_ofWithMetric_apply]; rfl

/-- Fiberwise Riemannian inner product on `PositiveOrthant N`:
`⟪u, v⟫_x = ∑ i, (x.coord i)⁻¹ ^ 2 * u_i * v_i`. -/
@[simp, grind =]
theorem inner_positiveOrthant {N : ℕ} (x : PositiveOrthant N) (u v : TangentSpace (𝓡 N) x) :
    inner ℝ u v = ∑ i : Fin N, (x.coord i)⁻¹ ^ 2 *
      (tangentSpaceCastModel (𝓡 N) x u) i * (tangentSpaceCastModel (𝓡 N) x v) i := by
  rw [WithMetric.inner_def, positiveOrthantMetric_inner,
    tangentSpaceCastModel_mfderiv_ofWithMetric, tangentSpaceCastModel_mfderiv_ofWithMetric]
  simp only [PositiveOrthant.coord_def]

end Carrier

/-! ### 3. Global Log–Exp Riemannian Isometry to `EuclideanSpace ℝ (Fin N)` -/

section LogIsometry

private def positiveOrthantLogAmbient (N : ℕ) (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i : Fin N ↦ Real.log (y i))

private lemma hasFDerivAt_positiveOrthantLogAmbient {N : ℕ} {y : EuclideanSpace ℝ (Fin N)}
    (hy : ∀ i : Fin N, 0 < y i) :
    HasFDerivAt (positiveOrthantLogAmbient N)
      ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin N ↦
          (y i)⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ))) y := by
  have hpi : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ Real.log (z i))
      (ContinuousLinearMap.pi fun i : Fin N ↦
        (y i)⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) y := by
    rw [hasFDerivAt_pi]; intro i
    exact (Real.hasDerivAt_log (hy i).ne').comp_hasFDerivAt y
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp y hpi

private def positiveOrthantLogMap (N : ℕ) (x : PositiveOrthant N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ Real.log (x.coord i))

private def positiveOrthantExpMap (N : ℕ) (u : EuclideanSpace ℝ (Fin N)) : PositiveOrthant N :=
  PositiveOrthant.mk (WithLp.toLp 2 (fun i : Fin N ↦ Real.exp (u i))) fun i ↦ Real.exp_pos (u i)

private lemma contMDiff_positiveOrthantLogMap (N : ℕ) :
    ContMDiff (𝓡 N) (𝓡 N) ∞ (positiveOrthantLogMap N) := by
  have hpi := contMDiff_pi_module_iff.mpr fun i ↦
    (PositiveOrthant.contMDiff_coord (N := N) i).log fun x ↦ (x.coord_pos i).ne'
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.contMDiff.comp hpi

private lemma contMDiff_positiveOrthantExpMap (N : ℕ) :
    ContMDiff (𝓡 N) (𝓡 N) ∞ (positiveOrthantExpMap N) := by
  have hsub : ContMDiff (𝓡 N) (𝓡 N) ∞
      (fun u : EuclideanSpace ℝ (Fin N) ↦ (⟨WithLp.toLp 2 (fun i : Fin N ↦ Real.exp (u i)),
        fun i ↦ Real.exp_pos (u i)⟩ : positiveOrthantOpens N)) := by
    rw [← ContMDiff.subtypeVal_comp_iff (positiveOrthantOpens N)]
    exact ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearEquiv.contDiff.comp <|
      contDiff_pi.mpr fun i ↦ Real.contDiff_exp.comp
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff).contMDiff
  rw [show positiveOrthantExpMap N = WithMetric.toWithMetric (positiveOrthantMetric N) ∘
      (fun u : EuclideanSpace ℝ (Fin N) ↦ (⟨WithLp.toLp 2 (fun i : Fin N ↦ Real.exp (u i)),
        fun i ↦ Real.exp_pos (u i)⟩ : positiveOrthantOpens N)) from
    funext fun u ↦ by rw [Function.comp_apply, positiveOrthantExpMap, PositiveOrthant.mk_def]]
  exact WithMetric.contMDiff_toWithMetric.comp hsub

private lemma fromTangentSpace_mfderiv_subtypeVal_ofWithMetric {N : ℕ}
    (x : PositiveOrthant N) (v : TangentSpace (𝓡 N) x) :
    NormedSpace.fromTangentSpace x.ofWithMetric.1
        (mfderiv (𝓡 N) (𝓡 N) (Subtype.val : positiveOrthantOpens N → EuclideanSpace ℝ (Fin N))
          x.ofWithMetric (mfderiv (𝓡 N) (𝓡 N) WithMetric.ofWithMetric x v)) =
      tangentSpaceCastModel (𝓡 N) x v := by
  rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, WithMetric.mfderiv_ofWithMetric_apply]; rfl

private lemma mfderiv_positiveOrthantLogMap_apply (N : ℕ)
    (f : PositiveOrthant N → EuclideanSpace ℝ (Fin N)) (hf : f = positiveOrthantLogMap N)
    (x : PositiveOrthant N) (v : TangentSpace (𝓡 N) x) (i : Fin N) :
    (tangentSpaceCastModel (𝓡 N) (f x) (mfderiv (𝓡 N) (𝓡 N) f x v)) i =
      (tangentSpaceCastModel (𝓡 N) x v) i / x.coord i := by
  subst hf
  have hcomp : positiveOrthantLogMap N =
      (positiveOrthantLogAmbient N ∘ Subtype.val) ∘ WithMetric.ofWithMetric := funext fun z ↦ by
    simp [positiveOrthantLogMap, positiveOrthantLogAmbient, PositiveOrthant.coord_def]
  have h1 : MDifferentiableAt (𝓡 N) (𝓡 N) WithMetric.ofWithMetric x :=
    (WithMetric.contMDiff_ofWithMetric (k := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt (𝓡 N) (𝓡 N)
      (Subtype.val : positiveOrthantOpens N → EuclideanSpace ℝ (Fin N)) x.ofWithMetric :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h3f := hasFDerivAt_positiveOrthantLogAmbient x.ofWithMetric.2
  have h3 : MDifferentiableAt (𝓡 N) (𝓡 N) (positiveOrthantLogAmbient N) x.ofWithMetric.1 :=
    h3f.differentiableAt.mdifferentiableAt
  rw [hcomp, mfderiv_comp_apply x (h3.comp x.ofWithMetric h2) h1,
    mfderiv_comp_apply x.ofWithMetric h3 h2]
  have hcast : ∀ (y : EuclideanSpace ℝ (Fin N)) (w : TangentSpace (𝓡 N) x.ofWithMetric.1),
      (tangentSpaceCastModel (𝓡 N) y
          (mfderiv (𝓡 N) (𝓡 N) (positiveOrthantLogAmbient N) x.ofWithMetric.1 w)) i =
        (fderiv ℝ (positiveOrthantLogAmbient N) x.ofWithMetric.1
          (NormedSpace.fromTangentSpace x.ofWithMetric.1 w)) i := fun y w ↦ by
    rw [mfderiv_eq_fderiv]; rfl
  rw [hcast, fromTangentSpace_mfderiv_subtypeVal_ofWithMetric, h3f.fderiv]
  have hsymm : ∀ g : Fin N → ℝ, ((EuclideanSpace.equiv (Fin N) ℝ).symm g) i = g i := fun _ ↦ rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsymm,
    ContinuousLinearMap.pi_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
    PositiveOrthant.coord_def, div_eq_inv_mul]

/-- The global `C^∞` Riemannian isometry `x ↦ (log x₀, ..., log x_{N-1})` from `PositiveOrthant N`
onto `EuclideanSpace ℝ (Fin N)` with inverse `u ↦ (exp u₀, ..., exp u_{N-1})`. -/
def positiveOrthantLogIsometry (N : ℕ) :
    TauCeti.RiemannianIsometry (𝓡 N) (𝓡 N) (PositiveOrthant N) (EuclideanSpace ℝ (Fin N)) where
  toFun := positiveOrthantLogMap N
  invFun := positiveOrthantExpMap N
  left_inv x := by
    ext i; simp [positiveOrthantLogMap, positiveOrthantExpMap, Real.exp_log (x.coord_pos i)]
  right_inv u := by ext i; simp [positiveOrthantLogMap, positiveOrthantExpMap, Real.log_exp]
  contMDiff_toFun := contMDiff_positiveOrthantLogMap N
  contMDiff_invFun := contMDiff_positiveOrthantExpMap N
  inner_mfderiv' x u v := by
    change inner ℝ (mfderiv (𝓡 N) (𝓡 N) (positiveOrthantLogMap N) x u)
      (mfderiv (𝓡 N) (𝓡 N) (positiveOrthantLogMap N) x v) = inner ℝ u v
    rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace, PiLp.inner_apply, inner_positiveOrthant]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial]
    change (tangentSpaceCastModel (𝓡 N) (positiveOrthantLogMap N x)
        (mfderiv (𝓡 N) (𝓡 N) (positiveOrthantLogMap N) x v)) i *
      (tangentSpaceCastModel (𝓡 N) (positiveOrthantLogMap N x)
        (mfderiv (𝓡 N) (𝓡 N) (positiveOrthantLogMap N) x u)) i = _
    rw [mfderiv_positiveOrthantLogMap_apply N _ rfl, mfderiv_positiveOrthantLogMap_apply N _ rfl]
    ring

/-- Definitional evaluation of `positiveOrthantLogIsometry`. -/
theorem positiveOrthantLogIsometry_def (N : ℕ) (x : PositiveOrthant N) :
    positiveOrthantLogIsometry N x = WithLp.toLp 2 (fun i : Fin N ↦ Real.log (x.coord i)) := by
  rw [← RiemannianIsometry.coe_toDiffeomorph]; rfl

/-- Coordinate evaluation of `positiveOrthantLogIsometry`. -/
@[simp, grind =]
theorem positiveOrthantLogIsometry_apply (N : ℕ) (x : PositiveOrthant N) (i : Fin N) :
    (positiveOrthantLogIsometry N x) i = Real.log (x.coord i) := by
  rw [positiveOrthantLogIsometry_def, WithLp.ofLp_toLp]

/-- Definitional evaluation of `(positiveOrthantLogIsometry N).symm`. -/
theorem positiveOrthantLogIsometry_symm_def (N : ℕ) (u : EuclideanSpace ℝ (Fin N)) :
    (positiveOrthantLogIsometry N).symm u =
      PositiveOrthant.mk (WithLp.toLp 2 (fun i : Fin N ↦ Real.exp (u i)))
        (fun i ↦ Real.exp_pos (u i)) := by
  apply (positiveOrthantLogIsometry N).injective
  change (positiveOrthantLogIsometry N) ((positiveOrthantLogIsometry N).symm u) =
    (positiveOrthantLogIsometry N) _
  rw [(positiveOrthantLogIsometry N).apply_symm_apply]; ext i
  rw [positiveOrthantLogIsometry_apply, PositiveOrthant.coord_mk, WithLp.ofLp_toLp, Real.log_exp]

/-- Coordinate evaluation of `(positiveOrthantLogIsometry N).symm`. -/
@[simp, grind =]
theorem coord_positiveOrthantLogIsometry_symm (N : ℕ) (u : EuclideanSpace ℝ (Fin N))
    (i : Fin N) : ((positiveOrthantLogIsometry N).symm u).coord i = Real.exp (u i) := by
  rw [positiveOrthantLogIsometry_symm_def, PositiveOrthant.coord_mk, WithLp.ofLp_toLp]

/-- Coordinate formula for the differential of `positiveOrthantLogIsometry`. -/
theorem mfderiv_positiveOrthantLogIsometry_apply (N : ℕ) (x : PositiveOrthant N)
    (v : TangentSpace (𝓡 N) x) (i : Fin N) :
    (tangentSpaceCastModel (𝓡 N) (positiveOrthantLogIsometry N x)
        (mfderiv (𝓡 N) (𝓡 N) (positiveOrthantLogIsometry N) x v)) i =
      (tangentSpaceCastModel (𝓡 N) x v) i / x.coord i :=
  mfderiv_positiveOrthantLogMap_apply N (positiveOrthantLogIsometry N) rfl x v i

end LogIsometry

/-! ### 4. Completeness, Curvature, Exponential Map, Geodesics, and Gradient -/

section Geometry

/-- `PositiveOrthant N` is a complete metric space. -/
instance instCompleteSpacePositiveOrthant (N : ℕ) : CompleteSpace (PositiveOrthant N) :=
  (IsometryClass.toIsometryEquiv (positiveOrthantLogIsometry N)).completeSpace_iff.2 inferInstance

/-- `PositiveOrthant N` is a proper metric space. -/
instance instProperSpacePositiveOrthant (N : ℕ) : ProperSpace (PositiveOrthant N) := by
  let e := IsometryClass.toIsometryEquiv (positiveOrthantLogIsometry N)
  refine ⟨fun x r ↦ ?_⟩
  have hball : Metric.closedBall x r = e.symm '' Metric.closedBall (e x) r := by
    ext y; simp only [Metric.mem_closedBall, Set.mem_image]
    exact ⟨fun hy ↦ ⟨e y, by rwa [e.dist_eq y x], e.symm_apply_apply y⟩,
      fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by rw [← e.symm_apply_apply x, e.symm.dist_eq]; exact hz⟩
  rw [hball]; exact (isCompact_closedBall (e x) r).image e.symm.continuous

/-- `PositiveOrthant N` is a geodesic metric space. -/
instance instIsGeodesicSpacePositiveOrthant (N : ℕ) : TauCeti.IsGeodesicSpace (PositiveOrthant N) :=
  TauCeti.IsGeodesicSpace.of_isometryEquiv
    (IsometryClass.toIsometryEquiv (positiveOrthantLogIsometry N)).symm

/-- `PositiveOrthant N` is a `CAT(0)` (hence Hadamard) space. -/
instance instIsCATZeroSpacePositiveOrthant (N : ℕ) : TauCeti.IsCATZeroSpace (PositiveOrthant N) :=
  TauCeti.IsCATZeroSpace.of_isometry
    (IsometryClass.toIsometryEquiv (positiveOrthantLogIsometry N)).isometry

/-- Explicit Riemannian distance formula on `PositiveOrthant N`:
`dist x y = √(∑ i, (Real.log (x.coord i / y.coord i)) ^ 2)`. -/
theorem dist_positiveOrthant_eq {N : ℕ} (x y : PositiveOrthant N) :
    dist x y = √(∑ i : Fin N, (Real.log (x.coord i / y.coord i)) ^ 2) := by
  let e := IsometryClass.toIsometryEquiv (positiveOrthantLogIsometry N)
  rw [← e.dist_eq x y, EuclideanSpace.dist_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Real.dist_eq, sq_abs, Real.log_div (x.coord_pos i).ne' (y.coord_pos i).ne']; simp [e]

/-- Flatness of `PositiveOrthant N`: the Riemann curvature tensor vanishes identically. -/
theorem curvatureTensor_positiveOrthant_eq_zero {N : ℕ} (p : PositiveOrthant N) :
    (CovariantDerivative.leviCivitaConnection (𝓡 N) (PositiveOrthant N)).curvatureTensor p = 0 := by
  ext u v w
  apply (positiveOrthantLogIsometry N).isLocalRiemannianIsometry.mfderiv_injective p
  rw [(positiveOrthantLogIsometry N).isLocalRiemannianIsometry.mfderiv_curvatureTensor p u v w,
    curvatureTensor_leviCivitaConnection_model_space]
  simp

/-- Nonpositive sectional-curvature tensor pairing on `PositiveOrthant N` (vanishing). -/
theorem inner_curvatureTensor_positiveOrthant_nonpos {N : ℕ} (p : PositiveOrthant N)
    (u v : TangentSpace (𝓡 N) p) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection (𝓡 N)
      (PositiveOrthant N)).curvatureTensor p u v v) u ≤ 0 := by
  rw [curvatureTensor_positiveOrthant_eq_zero p]; simp

/-- `PositiveOrthant N` equipped with the Dikin diagonal metric is a Hadamard manifold. -/
instance instIsHadamardManifoldPositiveOrthant (N : ℕ) :
    IsHadamardManifold (𝓡 N) (PositiveOrthant N) where
  nonpos_sectionalCurvature := inner_curvatureTensor_positiveOrthant_nonpos

/-- `PositiveOrthant N` has constant sectional curvature `0`. -/
theorem hasConstantSectionalCurvature_positiveOrthant (N : ℕ) :
    (CovariantDerivative.leviCivitaConnection (𝓡 N)
      (PositiveOrthant N)).HasConstantSectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 N)) 0 := by
  rw [← (positiveOrthantLogIsometry N).hasConstantSectionalCurvature_iff 0]
  exact CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero _ _
    curvatureTensor_leviCivitaConnection_model_space

/-- The exponential map of `PositiveOrthant N` is defined on all of `T_x PositiveOrthant N`. -/
@[simp]
theorem expDomain_positiveOrthant_eq_univ {N : ℕ} (x : PositiveOrthant N) :
    expDomain (𝓡 N) (PositiveOrthant N) x = Set.univ :=
  ((positiveOrthantLogIsometry N).expDomain_eq_univ_iff x).2 (expDomain_model_space _)

/-- Closed-form coordinate formula for the Riemannian exponential map on `PositiveOrthant N`:
`(riemannianExp ... x v).coord i = x.coord i * exp (v_i / x_i)`. -/
theorem riemannianExp_positiveOrthant_eq {N : ℕ} (x : PositiveOrthant N)
    (v : TangentSpace (𝓡 N) x) (i : Fin N) :
    (riemannianExp (𝓡 N) (PositiveOrthant N) x v).coord i =
      x.coord i * Real.exp ((tangentSpaceCastModel (𝓡 N) x v) i / x.coord i) := by
  let Φ := positiveOrthantLogIsometry N
  rw [show riemannianExp (𝓡 N) (PositiveOrthant N) x v =
      Φ.symm (riemannianExp (𝓡 N) (EuclideanSpace ℝ (Fin N)) (Φ x) (mfderiv (𝓡 N) (𝓡 N) Φ x v))
      from by rw [Φ.riemannianExp_mfderiv, Φ.symm_apply_apply],
    coord_positiveOrthantLogIsometry_symm, riemannianExp_model_space]
  have hcast : (NormedSpace.fromTangentSpace (Φ x) (mfderiv (𝓡 N) (𝓡 N) Φ x v)) i =
      (tangentSpaceCastModel (𝓡 N) x v) i / x.coord i := by
    rw [← mfderiv_positiveOrthantLogIsometry_apply N x v i]; rfl
  change Real.exp ((Φ x) i +
    (NormedSpace.fromTangentSpace (Φ x) (mfderiv (𝓡 N) (𝓡 N) Φ x v)) i) = _
  rw [hcast, positiveOrthantLogIsometry_apply, Real.exp_add, Real.exp_log (x.coord_pos i)]

/-- The canonical minimizing geodesic connecting `x` and `y` in `PositiveOrthant N`:
`coord (positiveOrthantGeodesic x y t) i = x.coord i * (y.coord i / x.coord i) ^ t`. -/
def positiveOrthantGeodesic {N : ℕ} (x y : PositiveOrthant N) (t : ℝ) : PositiveOrthant N :=
  (positiveOrthantLogIsometry N).symm
    (AffineMap.lineMap (positiveOrthantLogIsometry N x) (positiveOrthantLogIsometry N y) t)

/-- Definitional formula for `positiveOrthantGeodesic`. -/
theorem positiveOrthantGeodesic_def {N : ℕ} (x y : PositiveOrthant N) (t : ℝ) :
    positiveOrthantGeodesic x y t = (positiveOrthantLogIsometry N).symm
      (AffineMap.lineMap (positiveOrthantLogIsometry N x) (positiveOrthantLogIsometry N y) t) := by
  rw [positiveOrthantGeodesic]

/-- Exponential-logarithmic coordinate formula for `positiveOrthantGeodesic`. -/
theorem coord_positiveOrthantGeodesic_eq_exp {N : ℕ} (x y : PositiveOrthant N) (t : ℝ)
    (i : Fin N) :
    (positiveOrthantGeodesic x y t).coord i =
      Real.exp ((1 - t) * Real.log (x.coord i) + t * Real.log (y.coord i)) := by
  rw [positiveOrthantGeodesic_def, coord_positiveOrthantLogIsometry_symm,
    AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, positiveOrthantLogIsometry_apply]

/-- Power-interpolation coordinate formula for `positiveOrthantGeodesic`:
`(positiveOrthantGeodesic x y t).coord i = x.coord i * (y.coord i / x.coord i) ^ t`. -/
@[simp, grind =]
theorem coord_positiveOrthantGeodesic {N : ℕ} (x y : PositiveOrthant N) (t : ℝ) (i : Fin N) :
    (positiveOrthantGeodesic x y t).coord i = x.coord i * (y.coord i / x.coord i) ^ t := by
  rw [coord_positiveOrthantGeodesic_eq_exp,
    Real.rpow_def_of_pos (div_pos (y.coord_pos i) (x.coord_pos i)),
    Real.log_div (y.coord_pos i).ne' (x.coord_pos i).ne',
    ← Real.exp_log (x.coord_pos i), ← Real.exp_add, Real.exp_log (x.coord_pos i)]
  congr 1; ring

/-- `positiveOrthantGeodesic x y` starts at `x` at `t = 0`. -/
@[simp]
theorem positiveOrthantGeodesic_zero {N : ℕ} (x y : PositiveOrthant N) :
    positiveOrthantGeodesic x y 0 = x := by simp [positiveOrthantGeodesic_def]

/-- `positiveOrthantGeodesic x y` ends at `y` at `t = 1`. -/
@[simp]
theorem positiveOrthantGeodesic_one {N : ℕ} (x y : PositiveOrthant N) :
    positiveOrthantGeodesic x y 1 = y := by simp [positiveOrthantGeodesic_def]

/-- `positiveOrthantGeodesic x y` is a metric geodesic segment from `x` to `y`. -/
theorem isGeodesicSegment_positiveOrthantGeodesic {N : ℕ} (x y : PositiveOrthant N) :
    TauCeti.IsGeodesicSegment (positiveOrthantGeodesic x y) x y := by
  let e := IsometryClass.toIsometryEquiv (positiveOrthantLogIsometry N)
  have hcomp : positiveOrthantGeodesic x y = e.symm ∘ AffineMap.lineMap (e x) (e y) :=
    funext fun t ↦ by
      rw [Function.comp_apply, positiveOrthantGeodesic_def]; apply e.injective
      change (positiveOrthantLogIsometry N) ((positiveOrthantLogIsometry N).symm _) = e (e.symm _)
      rw [(positiveOrthantLogIsometry N).apply_symm_apply, e.apply_symm_apply]; rfl
  rw [hcomp]
  simpa using (TauCeti.isGeodesicSegment_lineMap (e x) (e y)).comp_isometry e.symm.isometry

/-- `positiveOrthantGeodesic x y` is an all-time Riemannian geodesic of `PositiveOrthant N`. -/
theorem isGeodesicCurve_positiveOrthantGeodesic {N : ℕ} (x y : PositiveOrthant N) :
    IsGeodesicCurve (𝓡 N) (positiveOrthantGeodesic x y) := by
  rw [← (positiveOrthantLogIsometry N).isGeodesicCurve_comp_iff]
  have hcomp : (positiveOrthantLogIsometry N) ∘ positiveOrthantGeodesic x y =
      fun t : ℝ ↦ (positiveOrthantLogIsometry N x) +
        t • (positiveOrthantLogIsometry N y - positiveOrthantLogIsometry N x) := funext fun t ↦ by
    rw [Function.comp_apply, positiveOrthantGeodesic_def,
      (positiveOrthantLogIsometry N).apply_symm_apply, AffineMap.lineMap_apply_module']
    simp [add_comm]
  rw [hcomp]; exact isGeodesicCurve_add_smul _ _

/-- Uniqueness of minimizing geodesic segments on `PositiveOrthant N`. -/
theorem eqOn_positiveOrthantGeodesic_of_isGeodesicSegment {N : ℕ}
    {γ : ℝ → PositiveOrthant N} {x y : PositiveOrthant N}
    (hγ : TauCeti.IsGeodesicSegment γ x y) : EqOn γ (positiveOrthantGeodesic x y) (Icc 0 1) :=
  hγ.eqOn_of_isometry (IsometryClass.toIsometryEquiv (positiveOrthantLogIsometry N)).isometry
    (isGeodesicSegment_positiveOrthantGeodesic x y)

private lemma mvfderiv_positiveOrthant_eq_fderiv_extend {N : ℕ}
    (f : PositiveOrthant N → ℝ) (x : PositiveOrthant N) :
    let fExt : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun y ↦ if hy : ∀ j : Fin N, 0 < y j then f (PositiveOrthant.mk y hy) else 0
    mvfderiv (𝓡 N) f x = (fderiv ℝ fExt x.ofWithMetric.1).comp
      (tangentSpaceCastModel (𝓡 N) x).toContinuousLinearMap := by
  dsimp only
  let fExt : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ if hy : ∀ j : Fin N, 0 < y j then f (PositiveOrthant.mk y hy) else 0
  let f₀ : positiveOrthantOpens N → ℝ := f ∘ WithMetric.toWithMetric (positiveOrthantMetric N)
  have hf_eq : f = f₀ ∘ WithMetric.ofWithMetric := funext fun z ↦ by simp [f₀]
  have hf₀_eq : f₀ = fExt ∘ Subtype.val := funext fun z ↦ by
    have hz : ∀ j : Fin N, 0 < z.1 j := z.2
    have hmk : PositiveOrthant.mk z.1 hz =
        WithMetric.toWithMetric (positiveOrthantMetric N) z := by rw [PositiveOrthant.mk_def]
    simp [f₀, fExt, hz, hmk]
  have heq : fExt =ᶠ[𝓝 x.ofWithMetric.1]
      f₀ ∘ (extChartAt (𝓡 N) x.ofWithMetric).symm := by
    filter_upwards [(positiveOrthantOpens N).isOpen.mem_nhds x.ofWithMetric.2] with y hy
    have hzt : y ∈ (extChartAt (𝓡 N) x.ofWithMetric).target := by
      rwa [(positiveOrthantOpens N).extChartAt_opens_target x.ofWithMetric]
    have hval : ((extChartAt (𝓡 N) x.ofWithMetric).symm y : EuclideanSpace ℝ (Fin N)) = y := by
      rw [(positiveOrthantOpens N).coe_extChartAt_symm_apply x.ofWithMetric hzt]; rfl
    rw [Function.comp_apply, hf₀_eq, Function.comp_apply, hval]
  have hdiff : MDifferentiableAt (𝓡 N) 𝓘(ℝ) f x ↔ DifferentiableAt ℝ fExt x.ofWithMetric.1 := by
    refine ⟨fun hf ↦ ?_, fun hfd ↦ ?_⟩
    · have hf₀ := WithMetric.mdifferentiableAt_comp_ofWithMetric_iff.mp (hf_eq ▸ hf)
      have hdw := (mdifferentiableWithinAt_univ.2 hf₀).differentiableWithinAt_comp_extChartAt_symm
      rw [ModelWithCorners.range_eq_univ, Set.preimage_univ, Set.univ_inter,
        differentiableWithinAt_univ] at hdw
      exact hdw.congr_of_eventuallyEq heq
    · have hf₀ : MDifferentiableAt (𝓡 N) 𝓘(ℝ) f₀ x.ofWithMetric := hf₀_eq ▸
        hfd.mdifferentiableAt.comp x.ofWithMetric
          ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      exact hf_eq ▸ WithMetric.mdifferentiableAt_comp_ofWithMetric_iff.mpr hf₀
  by_cases hf : MDifferentiableAt (𝓡 N) 𝓘(ℝ) f x
  · have hfd := hdiff.1 hf
    ext v
    conv_lhs =>
      rw [hf_eq, WithMetric.mvfderiv_comp_ofWithMetric_apply, hf₀_eq,
        mvfderiv_comp_apply x.ofWithMetric hfd.mdifferentiableAt
          ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero), mvfderiv_eq_fderiv]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change fderiv ℝ fExt x.ofWithMetric.1 (NormedSpace.fromTangentSpace x.ofWithMetric.1
      (mfderiv (𝓡 N) (𝓡 N) (Subtype.val : positiveOrthantOpens N → EuclideanSpace ℝ (Fin N))
        x.ofWithMetric (mfderiv (𝓡 N) (𝓡 N) WithMetric.ofWithMetric x v))) = _
    rw [fromTangentSpace_mfderiv_subtypeVal_ofWithMetric]; rfl
  · rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf, ContinuousLinearMap.comp_zero,
      fderiv_zero_of_not_differentiableAt (mt hdiff.2 hf), ContinuousLinearMap.zero_comp]

/-- Coordinate formula for the Riemannian gradient `mgradient` on `PositiveOrthant N`:
`(∇_G f)_i = x_i ^ 2 * ∂_i f(x)`. -/
theorem mgradient_positiveOrthant_coord {N : ℕ} (f : PositiveOrthant N → ℝ)
    (x : PositiveOrthant N) (i : Fin N) :
    (tangentSpaceCastModel (𝓡 N) x (mgradient (𝓡 N) f x)) i = x.coord i ^ 2 *
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦
        if hy : ∀ j : Fin N, 0 < y j then f (PositiveOrthant.mk y hy) else 0)
        x.ofWithMetric.1 (EuclideanSpace.single i 1) := by
  let w := (tangentSpaceCastModel (𝓡 N) x).symm (EuclideanSpace.single i 1)
  have hinner := inner_mgradient (I := 𝓡 N) (f := f) (x := x) w
  rw [inner_positiveOrthant, ContinuousLinearEquiv.apply_symm_apply,
    mvfderiv_positiveOrthant_eq_fderiv_extend] at hinner
  have hsum : (∑ j : Fin N, (x.coord j)⁻¹ ^ 2 *
      (tangentSpaceCastModel (𝓡 N) x (mgradient (𝓡 N) f x)) j *
      (EuclideanSpace.single i (1 : ℝ)) j) =
      (x.coord i)⁻¹ ^ 2 * (tangentSpaceCastModel (𝓡 N) x (mgradient (𝓡 N) f x)) i := by
    simp [EuclideanSpace.single, PiLp.single_apply]
  rw [hsum, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hinner
  have hpos := (x.coord_pos i).ne'; rw [← hinner]; field_simp [hpos]

private lemma fderiv_extend_comp_eq {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : PositiveOrthant N) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦
        if hy : ∀ j : Fin N, 0 < y j then g (PositiveOrthant.mk y hy).ofWithMetric.1 else 0)
      x.ofWithMetric.1 = fderiv ℝ g x.ofWithMetric.1 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin N) ↦
      if hy : ∀ j : Fin N, 0 < y j then g (PositiveOrthant.mk y hy).ofWithMetric.1 else 0) =ᶠ[
      𝓝 x.ofWithMetric.1] g := by
    filter_upwards [(positiveOrthantOpens N).isOpen.mem_nhds x.ofWithMetric.2] with y hy
    split_ifs with h'
    · rw [PositiveOrthant.ofWithMetric_mk]
    · exact absurd hy h'
  exact heq.fderiv_eq

/-- Coordinate formula for the Riemannian gradient on `PositiveOrthant N` of an ambient function
`g : EuclideanSpace ℝ (Fin N) → ℝ` restricted to the positive orthant. -/
theorem mgradient_positiveOrthant_comp_coord {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : PositiveOrthant N) (i : Fin N) :
    (tangentSpaceCastModel (𝓡 N) x
        (mgradient (𝓡 N) (fun y : PositiveOrthant N ↦ g y.ofWithMetric.1) x)) i =
      x.coord i ^ 2 * fderiv ℝ g x.ofWithMetric.1 (EuclideanSpace.single i 1) := by
  rw [mgradient_positiveOrthant_coord, fderiv_extend_comp_eq]

/-- Pairing the Riemannian gradient of a restricted ambient function `g` with a tangent vector `v`
evaluates `fderiv ℝ g` at `v`. -/
theorem inner_mgradient_positiveOrthant_comp {N : ℕ} (g : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : PositiveOrthant N) (v : TangentSpace (𝓡 N) x) :
    inner ℝ (mgradient (𝓡 N) (fun y : PositiveOrthant N ↦ g y.ofWithMetric.1) x) v =
      fderiv ℝ g x.ofWithMetric.1 (tangentSpaceCastModel (𝓡 N) x v) := by
  rw [inner_mgradient, mvfderiv_positiveOrthant_eq_fderiv_extend]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, fderiv_extend_comp_eq]

/-- Riemannian inner product of gradients of two restricted ambient functions on
`PositiveOrthant N`: `⟪∇_G g₁, ∇_G g₂⟫_x = ∑ i, x_i ^ 2 * ∂_i g₁(x) * ∂_i g₂(x)`. -/
theorem inner_mgradient_positiveOrthant_comp_mgradient {N : ℕ}
    (g₁ g₂ : EuclideanSpace ℝ (Fin N) → ℝ) (x : PositiveOrthant N) :
    inner ℝ (mgradient (𝓡 N) (fun y : PositiveOrthant N ↦ g₁ y.ofWithMetric.1) x)
        (mgradient (𝓡 N) (fun y : PositiveOrthant N ↦ g₂ y.ofWithMetric.1) x) =
      ∑ i : Fin N, x.coord i ^ 2 * fderiv ℝ g₁ x.ofWithMetric.1 (EuclideanSpace.single i 1) *
        fderiv ℝ g₂ x.ofWithMetric.1 (EuclideanSpace.single i 1) := by
  rw [inner_positiveOrthant]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mgradient_positiveOrthant_comp_coord, mgradient_positiveOrthant_comp_coord]
  have hpos := (x.coord_pos i).ne'; field_simp [hpos]

end Geometry

/-! ### 5. Geodesic Convexity Transfer and Box Convexity -/

section GeodesicConvexity

/-- **Geodesic convexity transfer**: a subset `C ⊆ PositiveOrthant N` is geodesically convex
if and only if its log-image `positiveOrthantLogIsometry N '' C` is Euclidean convex in
`EuclideanSpace ℝ (Fin N)`. -/
theorem isGeodesicallyConvex_positiveOrthant_iff_convex_image {N : ℕ}
    {C : Set (PositiveOrthant N)} :
    Metric.IsGeodesicallyConvex C ↔ Convex ℝ (positiveOrthantLogIsometry N '' C) := by
  let Φ := positiveOrthantLogIsometry N
  rw [Metric.isGeodesicallyConvex_iff]
  constructor
  · intro hC u hu v hv a b ha hb hab
    rcases hu with ⟨x, hx, rfl⟩; rcases hv with ⟨y, hy, rfl⟩
    refine ⟨positiveOrthantGeodesic x y b,
      hC (isGeodesicSegment_positiveOrthantGeodesic x y) hx hy b ⟨hb, by linarith⟩, ?_⟩
    rw [show a • Φ x + b • Φ y = AffineMap.lineMap (Φ x) (Φ y) b from by
      rw [AffineMap.lineMap_apply_module, show a = 1 - b by linarith],
      positiveOrthantGeodesic_def, Φ.apply_symm_apply]
  · intro hconv γ x y hγ hx hy t ht
    let e := IsometryClass.toIsometryEquiv (positiveOrthantLogIsometry N)
    have hline : Φ (γ t) = AffineMap.lineMap (Φ x) (Φ y) t :=
      (hγ.comp_isometry e.isometry).eq_lineMap ht
    rw [AffineMap.lineMap_apply_module] at hline
    rcases (hline ▸ hconv ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)) with ⟨z, hz, hzeq⟩
    exact Φ.injective hzeq ▸ hz

/-- Log-image of a lower-bounded positive orthant box `{x | ∀ i, a i ≤ x.coord i}` when
`∀ i, 0 < a i`. -/
theorem image_positiveOrthantLogIsometry_setOf_le {N : ℕ} {a : Fin N → ℝ}
    (ha : ∀ i : Fin N, 0 < a i) :
    positiveOrthantLogIsometry N '' {x : PositiveOrthant N | ∀ i : Fin N, a i ≤ x.coord i} =
      {u : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, Real.log (a i) ≤ u i} := by
  ext u; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hxu⟩ i ↦ hxu ▸ (Real.log_le_log_iff (ha i) (x.coord_pos i)).2 (hx i),
    fun hu ↦ ⟨(positiveOrthantLogIsometry N).symm u, fun i ↦ ?_,
      (positiveOrthantLogIsometry N).apply_symm_apply u⟩⟩
  rw [coord_positiveOrthantLogIsometry_symm, ← Real.exp_log (ha i)]; exact Real.exp_le_exp.2 (hu i)

/-- Log-image of an open lower-bounded positive orthant box `{x | ∀ i, a i < x.coord i}` when
`∀ i, 0 < a i`. -/
theorem image_positiveOrthantLogIsometry_setOf_lt {N : ℕ} {a : Fin N → ℝ}
    (ha : ∀ i : Fin N, 0 < a i) :
    positiveOrthantLogIsometry N '' {x : PositiveOrthant N | ∀ i : Fin N, a i < x.coord i} =
      {u : EuclideanSpace ℝ (Fin N) | ∀ i : Fin N, Real.log (a i) < u i} := by
  ext u; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, hxu⟩ i ↦ hxu ▸ (Real.log_lt_log_iff (ha i) (x.coord_pos i)).2 (hx i),
    fun hu ↦ ⟨(positiveOrthantLogIsometry N).symm u, fun i ↦ ?_,
      (positiveOrthantLogIsometry N).apply_symm_apply u⟩⟩
  rw [coord_positiveOrthantLogIsometry_symm, ← Real.exp_log (ha i)]; exact Real.exp_lt_exp.2 (hu i)

private lemma isGeodesicallyConvex_setOf_forall {N : ℕ} (P : Fin N → ℝ → Prop)
    (hP : ∀ i : Fin N, Convex ℝ {t : ℝ | P i (Real.exp t)}) :
    Metric.IsGeodesicallyConvex {x : PositiveOrthant N | ∀ i : Fin N, P i (x.coord i)} := by
  rw [isGeodesicallyConvex_positiveOrthant_iff_convex_image]
  have himg : positiveOrthantLogIsometry N ''
      {x : PositiveOrthant N | ∀ i : Fin N, P i (x.coord i)} =
      ⋂ i : Fin N, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).toLinearMap ⁻¹'
        {t : ℝ | P i (Real.exp t)} := by
    ext u; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      ContinuousLinearMap.coe_coe, PiLp.proj_apply]
    exact ⟨fun ⟨x, hx, hxu⟩ i ↦ hxu ▸ by simpa [Real.exp_log (x.coord_pos i)] using hx i,
      fun hu ↦ ⟨(positiveOrthantLogIsometry N).symm u, fun i ↦ by simpa using hu i,
        (positiveOrthantLogIsometry N).apply_symm_apply u⟩⟩
  rw [himg]; exact convex_iInter fun i ↦ (hP i).linear_preimage _

/-- Lower-bounded orthant boxes `{x : PositiveOrthant N | ∀ i, a i ≤ x.coord i}` are geodesically
convex. -/
theorem isGeodesicallyConvex_setOf_le {N : ℕ} (a : Fin N → ℝ) :
    Metric.IsGeodesicallyConvex {x : PositiveOrthant N | ∀ i : Fin N, a i ≤ x.coord i} := by
  refine isGeodesicallyConvex_setOf_forall (fun i y ↦ a i ≤ y) fun i ↦ ?_
  rcases le_or_gt (a i) 0 with hai | hai
  · rw [show {t : ℝ | a i ≤ Real.exp t} = univ from
      Set.ext fun t ↦ iff_of_true (hai.trans (Real.exp_pos t).le) trivial]; exact convex_univ
  · rw [show {t : ℝ | a i ≤ Real.exp t} = Ici (Real.log (a i)) from Set.ext fun t ↦ by
      change a i ≤ Real.exp t ↔ Real.log (a i) ≤ t
      conv_lhs => rw [← Real.exp_log hai]
      exact Real.exp_le_exp]; exact convex_Ici _

/-- Lower-bounded orthant boxes `{x : PositiveOrthant N | ∀ i, a i ≤ x.coord i}` are closed in
`PositiveOrthant N`. -/
theorem isClosed_setOf_le {N : ℕ} (a : Fin N → ℝ) :
    IsClosed {x : PositiveOrthant N | ∀ i : Fin N, a i ≤ x.coord i} := by
  rw [show {x : PositiveOrthant N | ∀ i : Fin N, a i ≤ x.coord i} =
      ⋂ i : Fin N, (fun x : PositiveOrthant N ↦ x.coord i) ⁻¹' Ici (a i) by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (PositiveOrthant.continuous_coord i)

/-- Open lower-bounded orthant boxes `{x : PositiveOrthant N | ∀ i, a i < x.coord i}` are
geodesically convex. -/
theorem isGeodesicallyConvex_setOf_lt {N : ℕ} (a : Fin N → ℝ) :
    Metric.IsGeodesicallyConvex {x : PositiveOrthant N | ∀ i : Fin N, a i < x.coord i} := by
  refine isGeodesicallyConvex_setOf_forall (fun i y ↦ a i < y) fun i ↦ ?_
  rcases le_or_gt (a i) 0 with hai | hai
  · rw [show {t : ℝ | a i < Real.exp t} = univ from
      Set.ext fun t ↦ iff_of_true (hai.trans_lt (Real.exp_pos t)) trivial]; exact convex_univ
  · rw [show {t : ℝ | a i < Real.exp t} = Ioi (Real.log (a i)) from Set.ext fun t ↦ by
      change a i < Real.exp t ↔ Real.log (a i) < t
      conv_lhs => rw [← Real.exp_log hai]
      exact Real.exp_lt_exp]; exact convex_Ioi _

/-- Open lower-bounded orthant boxes `{x : PositiveOrthant N | ∀ i, a i < x.coord i}` are open in
`PositiveOrthant N`. -/
theorem isOpen_setOf_lt {N : ℕ} (a : Fin N → ℝ) :
    IsOpen {x : PositiveOrthant N | ∀ i : Fin N, a i < x.coord i} := by
  rw [show {x : PositiveOrthant N | ∀ i : Fin N, a i < x.coord i} =
      ⋂ i : Fin N, {x : PositiveOrthant N | a i < x.coord i} by ext x; simp]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (PositiveOrthant.continuous_coord i)

/-- Upper-bounded orthant boxes `{x : PositiveOrthant N | ∀ i, x.coord i ≤ b i}` are geodesically
convex. -/
theorem isGeodesicallyConvex_setOf_ge {N : ℕ} (b : Fin N → ℝ) :
    Metric.IsGeodesicallyConvex {x : PositiveOrthant N | ∀ i : Fin N, x.coord i ≤ b i} := by
  refine isGeodesicallyConvex_setOf_forall (fun i y ↦ y ≤ b i) fun i ↦ ?_
  rcases le_or_gt (b i) 0 with hbi | hbi
  · rw [show {t : ℝ | Real.exp t ≤ b i} = ∅ from
      Set.ext fun t ↦ iff_of_false (hbi.trans_lt (Real.exp_pos t)).not_ge id]; exact convex_empty
  · rw [show {t : ℝ | Real.exp t ≤ b i} = Iic (Real.log (b i)) from Set.ext fun t ↦ by
      change Real.exp t ≤ b i ↔ t ≤ Real.log (b i)
      conv_lhs => rw [← Real.exp_log hbi]
      exact Real.exp_le_exp]; exact convex_Iic _

/-- Upper-bounded open orthant boxes `{x : PositiveOrthant N | ∀ i, x.coord i < b i}` are
geodesically convex. -/
theorem isGeodesicallyConvex_setOf_gt {N : ℕ} (b : Fin N → ℝ) :
    Metric.IsGeodesicallyConvex {x : PositiveOrthant N | ∀ i : Fin N, x.coord i < b i} := by
  refine isGeodesicallyConvex_setOf_forall (fun i y ↦ y < b i) fun i ↦ ?_
  rcases le_or_gt (b i) 0 with hbi | hbi
  · rw [show {t : ℝ | Real.exp t < b i} = ∅ from
      Set.ext fun t ↦ iff_of_false (hbi.trans_lt (Real.exp_pos t)).not_gt id]; exact convex_empty
  · rw [show {t : ℝ | Real.exp t < b i} = Iio (Real.log (b i)) from Set.ext fun t ↦ by
      change Real.exp t < b i ↔ t < Real.log (b i)
      conv_lhs => rw [← Real.exp_log hbi]
      exact Real.exp_lt_exp]; exact convex_Iio _

/-- Closed two-sided orthant boxes `{x : PositiveOrthant N | ∀ i, x.coord i ∈ Icc (a i) (b i)}`
are geodesically convex. -/
theorem isGeodesicallyConvex_setOf_mem_Icc {N : ℕ} (a b : Fin N → ℝ) :
    Metric.IsGeodesicallyConvex
      {x : PositiveOrthant N | ∀ i : Fin N, x.coord i ∈ Icc (a i) (b i)} := by
  rw [show {x : PositiveOrthant N | ∀ i : Fin N, x.coord i ∈ Icc (a i) (b i)} =
      {x : PositiveOrthant N | ∀ i : Fin N, a i ≤ x.coord i} ∩
        {x : PositiveOrthant N | ∀ i : Fin N, x.coord i ≤ b i} by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, forall_and]]
  exact (isGeodesicallyConvex_setOf_le a).inter (isGeodesicallyConvex_setOf_ge b)

/-- Closed two-sided orthant boxes `{x : PositiveOrthant N | ∀ i, x.coord i ∈ Icc (a i) (b i)}`
are closed in `PositiveOrthant N`. -/
theorem isClosed_setOf_mem_Icc {N : ℕ} (a b : Fin N → ℝ) :
    IsClosed {x : PositiveOrthant N | ∀ i : Fin N, x.coord i ∈ Icc (a i) (b i)} := by
  rw [show {x : PositiveOrthant N | ∀ i : Fin N, x.coord i ∈ Icc (a i) (b i)} =
      ⋂ i : Fin N, (fun x : PositiveOrthant N ↦ x.coord i) ⁻¹' Icc (a i) (b i) by ext x; simp]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PositiveOrthant.continuous_coord i)

/-- Open two-sided orthant boxes `{x : PositiveOrthant N | ∀ i, x.coord i ∈ Ioo (a i) (b i)}`
are geodesically convex. -/
theorem isGeodesicallyConvex_setOf_mem_Ioo {N : ℕ} (a b : Fin N → ℝ) :
    Metric.IsGeodesicallyConvex
      {x : PositiveOrthant N | ∀ i : Fin N, x.coord i ∈ Ioo (a i) (b i)} := by
  rw [show {x : PositiveOrthant N | ∀ i : Fin N, x.coord i ∈ Ioo (a i) (b i)} =
      {x : PositiveOrthant N | ∀ i : Fin N, a i < x.coord i} ∩
        {x : PositiveOrthant N | ∀ i : Fin N, x.coord i < b i} by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo, forall_and]]
  exact (isGeodesicallyConvex_setOf_lt a).inter (isGeodesicallyConvex_setOf_gt b)

/-- Open two-sided orthant boxes `{x : PositiveOrthant N | ∀ i, x.coord i ∈ Ioo (a i) (b i)}`
are open in `PositiveOrthant N`. -/
theorem isOpen_setOf_mem_Ioo {N : ℕ} (a b : Fin N → ℝ) :
    IsOpen {x : PositiveOrthant N | ∀ i : Fin N, x.coord i ∈ Ioo (a i) (b i)} := by
  rw [show {x : PositiveOrthant N | ∀ i : Fin N, x.coord i ∈ Ioo (a i) (b i)} =
      ⋂ i : Fin N, (fun x : PositiveOrthant N ↦ x.coord i) ⁻¹' Ioo (a i) (b i) by ext x; simp]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PositiveOrthant.continuous_coord i)

end GeodesicConvexity

/-! ### 6. Concrete Witnesses on `PositiveOrthant 2` and `PositiveOrthant 3` -/

section Witnesses

/-- Construct a point in `PositiveOrthant 2` from two positive real coordinates. -/
def mkPositiveOrthant2 (x₀ x₁ : ℝ) (h₀ : 0 < x₀) (h₁ : 0 < x₁) : PositiveOrthant 2 :=
  PositiveOrthant.mk (WithLp.toLp 2 ![x₀, x₁]) fun i ↦ by fin_cases i <;> assumption

/-- Evaluates the coordinates of `mkPositiveOrthant2`. -/
@[simp]
theorem coord_mkPositiveOrthant2 (x₀ x₁ : ℝ) (h₀ : 0 < x₀) (h₁ : 0 < x₁) (i : Fin 2) :
    (mkPositiveOrthant2 x₀ x₁ h₀ h₁).coord i = ![x₀, x₁] i := by
  rw [mkPositiveOrthant2, PositiveOrthant.coord_mk, WithLp.ofLp_toLp]

/-- Construct a point in `PositiveOrthant 3` from three positive real coordinates. -/
def mkPositiveOrthant3 (x₀ x₁ x₂ : ℝ) (h₀ : 0 < x₀) (h₁ : 0 < x₁) (h₂ : 0 < x₂) :
    PositiveOrthant 3 :=
  PositiveOrthant.mk (WithLp.toLp 2 ![x₀, x₁, x₂]) fun i ↦ by fin_cases i <;> assumption

/-- Evaluates the coordinates of `mkPositiveOrthant3`. -/
@[simp]
theorem coord_mkPositiveOrthant3 (x₀ x₁ x₂ : ℝ) (h₀ : 0 < x₀) (h₁ : 0 < x₁) (h₂ : 0 < x₂)
    (i : Fin 3) : (mkPositiveOrthant3 x₀ x₁ x₂ h₀ h₁ h₂).coord i = ![x₀, x₁, x₂] i := by
  rw [mkPositiveOrthant3, PositiveOrthant.coord_mk, WithLp.ofLp_toLp]

/-- Concrete distance witness on `PositiveOrthant 2`: `dist (1, 1) (exp 1, 1) = 1`. -/
theorem dist_positiveOrthant_two_witness :
    dist (mkPositiveOrthant2 1 1 zero_lt_one zero_lt_one)
      (mkPositiveOrthant2 (Real.exp 1) 1 (Real.exp_pos 1) zero_lt_one) = 1 := by
  rw [dist_positiveOrthant_eq, Fin.sum_univ_two]; simp

/-- Concrete geodesic midpoint witness on `PositiveOrthant 2`: the geodesic midpoint of
`(1, 1)` and `(4, 9)` is `(2, 3)`. -/
theorem geodesic_midpoint_positiveOrthant_two_witness :
    let p := mkPositiveOrthant2 1 1 zero_lt_one zero_lt_one
    let q := mkPositiveOrthant2 4 9 (by norm_num) (by norm_num)
    (positiveOrthantGeodesic p q (1 / 2)).coord 0 = 2 ∧
      (positiveOrthantGeodesic p q (1 / 2)).coord 1 = 3 := by
  intro p q
  simp only [coord_positiveOrthantGeodesic, p, q, coord_mkPositiveOrthant2,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, div_one]
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  exact ⟨by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]⟩

/-- Euclidean-convex yet geodesically nonconvex witness on `PositiveOrthant 2`:
`S = {(x₀, x₁) | 4 ≤ x₀ + x₁}` has Euclidean-convex image in `ℝ²`, contains `(1, 3)` and
`(3, 1)`, yet omits their geodesic midpoint `(√3, √3)` (since `√3 + √3 < 4`), and hence is not
geodesically convex. -/
theorem not_isGeodesicallyConvex_halfspace_positiveOrthant_two :
    let S : Set (PositiveOrthant 2) := {x | 4 ≤ x.coord 0 + x.coord 1}
    let p := mkPositiveOrthant2 1 3 zero_lt_one (by norm_num)
    let q := mkPositiveOrthant2 3 1 (by norm_num) zero_lt_one
    Convex ℝ ((fun x : PositiveOrthant 2 ↦ (x.ofWithMetric : EuclideanSpace ℝ (Fin 2))) '' S) ∧
      p ∈ S ∧ q ∈ S ∧ positiveOrthantGeodesic p q (1 / 2) ∉ S ∧
      ¬ Metric.IsGeodesicallyConvex S := by
  intro S p q
  have himg :
      (fun x : PositiveOrthant 2 ↦ (x.ofWithMetric : EuclideanSpace ℝ (Fin 2))) '' S =
        (positiveOrthantOpens 2 : Set (EuclideanSpace ℝ (Fin 2))) ∩
          {y : EuclideanSpace ℝ (Fin 2) | 4 ≤ y 0 + y 1} := by
    ext y; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe,
      mem_positiveOrthantOpens, Set.mem_ofPred_eq, S]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨x.ofWithMetric.2, hx⟩, fun ⟨hypos, hysum⟩ ↦
      ⟨PositiveOrthant.mk y hypos, hysum, PositiveOrthant.ofWithMetric_mk y hypos⟩⟩
  have hconv_half : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | (4 : ℝ) ≤ y 0 + y 1} := by
    intro y hy z hz a b ha hb hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hy hz ⊢
    nlinarith
  have hp : p ∈ S := by simp [S, p]; norm_num
  have hq : q ∈ S := by simp [S, q]; norm_num
  have hmid0 : (positiveOrthantGeodesic p q (1 / 2)).coord 0 = √3 := by
    simp only [coord_positiveOrthantGeodesic, p, q, coord_mkPositiveOrthant2,
      Matrix.cons_val_zero, one_mul, div_one]; rw [← Real.sqrt_eq_rpow]
  have hmid1 : (positiveOrthantGeodesic p q (1 / 2)).coord 1 = √3 := by
    rw [coord_positiveOrthantGeodesic, coord_mkPositiveOrthant2, coord_mkPositiveOrthant2]
    change (3 : ℝ) * (1 / 3 : ℝ) ^ (1 / 2 : ℝ) = √3
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, Real.div_sqrt]
  have hsqrt3 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hmid_nmem : positiveOrthantGeodesic p q (1 / 2) ∉ S := by
    simp only [S, Set.mem_ofPred_eq, hmid0, hmid1]; linarith
  have hnot : ¬ Metric.IsGeodesicallyConvex S := fun hgc ↦
    hmid_nmem ((Metric.isGeodesicallyConvex_iff.1 hgc)
      (isGeodesicSegment_positiveOrthantGeodesic p q) hp hq (1 / 2) ⟨by norm_num, by norm_num⟩)
  exact ⟨himg ▸ (convex_positiveOrthantOpens 2).inter hconv_half, hp, hq, hmid_nmem, hnot⟩

/-- Concrete distance and curvature witness on `PositiveOrthant 3`:
`dist (1, 1, 1) (exp 3, exp 4, 1) = 5` and the curvature tensor at `(1, 1, 1)` vanishes. -/
theorem dist_positiveOrthant_three_witness :
    let p := mkPositiveOrthant3 1 1 1 zero_lt_one zero_lt_one zero_lt_one
    let q := mkPositiveOrthant3 (Real.exp 3) (Real.exp 4) 1
      (Real.exp_pos 3) (Real.exp_pos 4) zero_lt_one
    dist p q = 5 ∧
      (CovariantDerivative.leviCivitaConnection (𝓡 3) (PositiveOrthant 3)).curvatureTensor p =
        0 := by
  intro p q; refine ⟨?_, curvatureTensor_positiveOrthant_eq_zero p⟩
  rw [dist_positiveOrthant_eq, Fin.sum_univ_three]
  simp only [p, q, coord_mkPositiveOrthant3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num [Real.log_exp]; rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete geodesic midpoint witness on `PositiveOrthant 3`: the geodesic midpoint of
`(1, 4, 9)` and `(4, 9, 16)` is `(2, 6, 12)`. -/
theorem geodesic_midpoint_positiveOrthant_three_witness :
    let p := mkPositiveOrthant3 1 4 9 zero_lt_one (by norm_num) (by norm_num)
    let q := mkPositiveOrthant3 4 9 16 (by norm_num) (by norm_num) (by norm_num)
    (positiveOrthantGeodesic p q (1 / 2)).coord 0 = 2 ∧
      (positiveOrthantGeodesic p q (1 / 2)).coord 1 = 6 ∧
      (positiveOrthantGeodesic p q (1 / 2)).coord 2 = 12 := by
  intro p q
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h9 : √(9 : ℝ) = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16 : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · rw [coord_positiveOrthantGeodesic, coord_mkPositiveOrthant3, coord_mkPositiveOrthant3]
    change (1 : ℝ) * (4 / 1 : ℝ) ^ (1 / 2 : ℝ) = 2
    rw [div_one, one_mul, ← Real.sqrt_eq_rpow, h4]
  · rw [coord_positiveOrthantGeodesic, coord_mkPositiveOrthant3, coord_mkPositiveOrthant3]
    change (4 : ℝ) * (9 / 4 : ℝ) ^ (1 / 2 : ℝ) = 6
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), h9, h4]; norm_num
  · rw [coord_positiveOrthantGeodesic, coord_mkPositiveOrthant3, coord_mkPositiveOrthant3]
    change (9 : ℝ) * (16 / 9 : ℝ) ^ (1 / 2 : ℝ) = 12
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), h16, h9]; norm_num

/-- Concrete Riemannian gradient witness on `PositiveOrthant 3`: for the linear functional
`g(y) = y₀ + 2 y₁ + 3 y₂`, the Dikin gradient at `x` has coordinates `(x₀², 2 x₁², 3 x₂²)`. -/
theorem mgradient_positiveOrthant_three_witness (x : PositiveOrthant 3) :
    let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ y 0 + 2 * y 1 + 3 * y 2
    let gradX := tangentSpaceCastModel (𝓡 3) x
      (mgradient (𝓡 3) (fun y : PositiveOrthant 3 ↦ g y.ofWithMetric.1) x)
    gradX 0 = x.coord 0 ^ 2 ∧ gradX 1 = 2 * x.coord 1 ^ 2 ∧ gradX 2 = 3 * x.coord 2 ^ 2 := by
  intro g gradX
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      (2 : ℝ) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
      (3 : ℝ) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  have hf : fderiv ℝ g x.ofWithMetric.1 = L := by
    rw [show g = fun y : EuclideanSpace ℝ (Fin 3) ↦ L y from funext fun y ↦ by simp [L, g]]
    exact L.hasFDerivAt.fderiv
  refine ⟨?_, ?_, ?_⟩ <;>
  · dsimp only [gradX]; rw [mgradient_positiveOrthant_comp_coord, hf]
    simp [L, EuclideanSpace.single, mul_comm]

/-- Concrete closed and open box convexity witness on `PositiveOrthant 3`. -/
theorem box_positiveOrthant_three_witness :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    IsClosed {x : PositiveOrthant 3 | ∀ i : Fin 3, a i ≤ x.coord i} ∧
      Metric.IsGeodesicallyConvex {x : PositiveOrthant 3 | ∀ i : Fin 3, a i ≤ x.coord i} ∧
      IsOpen {x : PositiveOrthant 3 | ∀ i : Fin 3, a i < x.coord i} ∧
      Metric.IsGeodesicallyConvex {x : PositiveOrthant 3 | ∀ i : Fin 3, a i < x.coord i} :=
  ⟨isClosed_setOf_le _, isGeodesicallyConvex_setOf_le _,
    isOpen_setOf_lt _, isGeodesicallyConvex_setOf_lt _⟩

end Witnesses

end Manifold

end
