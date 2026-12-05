/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.Hadamard
public import PaperLib.Geometry.Riemannian.HadamardSpaceForm
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Geodesic Half-Spaces, Fair-Cut Index, and Fair-Cut Conjectures on Cartan–Hadamard Manifolds

Defines geodesically convex bodies, Riemannian geodesic half-spaces and hyperplanes, and the
fair-cut ratio, minimum ratio, fair-cut index, and fair-cut centers on Cartan–Hadamard manifolds
under standard Lean axioms, together with the Euclidean simplex and Riemannian `1 / e` fair-cut
conjectures.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace

namespace Geometry.Riemannian

/-- Scoped continuous Riemannian bundle instance on a real inner product model space. -/
scoped instance instIsContinuousRiemannianBundleTangentSpace
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsContinuousRiemannianBundle V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, V)) (n := ω)

/-! ### 1. Geodesic convex bodies and Riemannian half-spaces -/

section GeodesicConvexBodies

/-- A **geodesically convex body** in a pseudometric space is a compact, geodesically convex
subset with nonempty interior. -/
def IsGeodesicallyConvexBody {M : Type*} [PseudoMetricSpace M] (K : Set M) : Prop :=
  IsCompact K ∧ Metric.IsGeodesicallyConvex K ∧ (interior K).Nonempty

/-- Definitional formula for `Geometry.Riemannian.IsGeodesicallyConvexBody`. -/
theorem isGeodesicallyConvexBody_def {M : Type*} [PseudoMetricSpace M] (K : Set M) :
    IsGeodesicallyConvexBody K =
      (IsCompact K ∧ Metric.IsGeodesicallyConvex K ∧ (interior K).Nonempty) := by rfl

/-- Characterization of `Geometry.Riemannian.IsGeodesicallyConvexBody`. -/
@[simp, grind =]
theorem isGeodesicallyConvexBody_iff {M : Type*} [PseudoMetricSpace M] {K : Set M} :
    IsGeodesicallyConvexBody K ↔
      IsCompact K ∧ Metric.IsGeodesicallyConvex K ∧ (interior K).Nonempty := by exact Iff.rfl

section BodyHelpers
variable {M : Type*} [PseudoMetricSpace M] {K : Set M}
/-- A geodesically convex body is compact. -/
theorem IsGeodesicallyConvexBody.isCompact (hK : IsGeodesicallyConvexBody K) : IsCompact K := hK.1

/-- A geodesically convex body is geodesically convex. -/
theorem IsGeodesicallyConvexBody.isGeodesicallyConvex (hK : IsGeodesicallyConvexBody K) :
    Metric.IsGeodesicallyConvex K := hK.2.1

/-- A geodesically convex body has nonempty interior. -/
theorem IsGeodesicallyConvexBody.interior_nonempty (hK : IsGeodesicallyConvexBody K) :
    (interior K).Nonempty := hK.2.2

/-- A geodesically convex body is nonempty. -/
theorem IsGeodesicallyConvexBody.nonempty (hK : IsGeodesicallyConvexBody K) : K.Nonempty :=
  hK.interior_nonempty.mono interior_subset

/-- A geodesically convex body is bounded. -/
theorem IsGeodesicallyConvexBody.isBounded (hK : IsGeodesicallyConvexBody K) :
    Bornology.IsBounded K := hK.isCompact.isBounded

/-- A geodesically convex body in a Hausdorff space is closed. -/
theorem IsGeodesicallyConvexBody.isClosed [T2Space M] (hK : IsGeodesicallyConvexBody K) :
    IsClosed K := hK.isCompact.isClosed

/-- A geodesically convex body in a Hausdorff Borel space is measurable. -/
theorem IsGeodesicallyConvexBody.measurableSet [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (hK : IsGeodesicallyConvexBody K) : MeasurableSet K := hK.isClosed.measurableSet
end BodyHelpers

/-- Surjective metric isometries preserve geodesically convex bodies. -/
theorem isGeodesicallyConvexBody_image_of_isometryEquiv {M N : Type*}
    [PseudoMetricSpace M] [PseudoMetricSpace N] (e : M ≃ᵢ N) {K : Set M}
    (hK : IsGeodesicallyConvexBody K) : IsGeodesicallyConvexBody (e '' K) := by
  refine ⟨hK.isCompact.image e.continuous, ?_, ?_⟩
  · have hconv := Metric.isGeodesicallyConvex_iff.mp hK.isGeodesicallyConvex
    rw [Metric.isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
    obtain ⟨x', hx', rfl⟩ := hx; obtain ⟨y', hy', rfl⟩ := hy
    have hγ' : TauCeti.IsGeodesicSegment (e.symm ∘ γ) x' y' :=
      ⟨by simp [hγ.source], by simp [hγ.target], fun s hs r hr ↦ by
        simp [e.symm.dist_eq, hγ.dist_eq s hs r hr, e.dist_eq]⟩
    simpa [Function.comp_apply, e.apply_symm_apply] using
      mem_image_of_mem e (hconv hγ' hx' hy' t ht)
  · have himg : e.toHomeomorph '' interior K = e '' interior K := rfl
    have hint : e '' K = e.toHomeomorph '' K := rfl
    rw [hint, ← e.toHomeomorph.image_interior K, himg]; exact hK.interior_nonempty.image e

end GeodesicConvexBodies

section HalfSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **closed Riemannian geodesic half-space** `{q ∈ K | 0 ≤ ⟪log_x q, v⟫}`. -/
def geodesicHalfSpace (K : Set M) (x : M) (v : TangentSpace I x) : Set M :=
  {q ∈ K | 0 ≤ ⟪TauCeti.Manifold.riemannianLog I M x Set.univ q, v⟫_ℝ}

/-- The **Riemannian geodesic hyperplane slice** `{q ∈ K | ⟪log_x q, v⟫ = 0}`. -/
def geodesicHyperplane (K : Set M) (x : M) (v : TangentSpace I x) : Set M :=
  {q ∈ K | ⟪TauCeti.Manifold.riemannianLog I M x Set.univ q, v⟫_ℝ = 0}

/-- Definitional formula for `Geometry.Riemannian.geodesicHalfSpace`. -/
theorem geodesicHalfSpace_def (K : Set M) (x : M) (v : TangentSpace I x) :
    geodesicHalfSpace I M K x v =
      {q ∈ K | 0 ≤ ⟪TauCeti.Manifold.riemannianLog I M x Set.univ q, v⟫_ℝ} := by rfl

/-- Definitional formula for `Geometry.Riemannian.geodesicHyperplane`. -/
theorem geodesicHyperplane_def (K : Set M) (x : M) (v : TangentSpace I x) :
    geodesicHyperplane I M K x v =
      {q ∈ K | ⟪TauCeti.Manifold.riemannianLog I M x Set.univ q, v⟫_ℝ = 0} := by rfl

variable {I M}
/-- Membership characterization for `geodesicHalfSpace`. -/
@[simp, grind =] theorem mem_geodesicHalfSpace {K : Set M} {x q : M} {v : TangentSpace I x} :
    q ∈ geodesicHalfSpace I M K x v ↔
      q ∈ K ∧ 0 ≤ ⟪TauCeti.Manifold.riemannianLog I M x Set.univ q, v⟫_ℝ := by
  exact Iff.rfl

/-- Membership characterization for `geodesicHyperplane`. -/
@[simp, grind =] theorem mem_geodesicHyperplane {K : Set M} {x q : M} {v : TangentSpace I x} :
    q ∈ geodesicHyperplane I M K x v ↔
      q ∈ K ∧ ⟪TauCeti.Manifold.riemannianLog I M x Set.univ q, v⟫_ℝ = 0 := by
  exact Iff.rfl

/-- A geodesic half-space of `K` is a subset of `K`. -/
theorem geodesicHalfSpace_subset (K : Set M) (x : M) (v : TangentSpace I x) :
    geodesicHalfSpace I M K x v ⊆ K := fun _ hq ↦ hq.1

/-- A geodesic hyperplane slice of `K` is a subset of `K`. -/
theorem geodesicHyperplane_subset (K : Set M) (x : M) (v : TangentSpace I x) :
    geodesicHyperplane I M K x v ⊆ K := fun _ hq ↦ hq.1

/-- A geodesic hyperplane slice of `K` is contained in the corresponding half-space. -/
theorem geodesicHyperplane_subset_geodesicHalfSpace (K : Set M) (x : M) (v : TangentSpace I x) :
    geodesicHyperplane I M K x v ⊆ geodesicHalfSpace I M K x v := fun _ hq ↦ ⟨hq.1, hq.2.ge⟩

/-- Opposite geodesic half-spaces cover `K`. -/
@[simp] theorem geodesicHalfSpace_union_neg (K : Set M) (x : M) (v : TangentSpace I x) :
    geodesicHalfSpace I M K x v ∪ geodesicHalfSpace I M K x (-v) = K := by
  ext q; simp only [mem_union, mem_geodesicHalfSpace, inner_neg_right, Right.nonneg_neg_iff]
  refine ⟨by rintro (h | h) <;> exact h.1, fun hq ↦ ?_⟩
  rcases le_total 0 ⟪TauCeti.Manifold.riemannianLog I M x Set.univ q, v⟫_ℝ with h | h
  · exact Or.inl ⟨hq, h⟩
  · exact Or.inr ⟨hq, h⟩

/-- The intersection of opposite geodesic half-spaces equals the geodesic hyperplane slice. -/
@[simp] theorem geodesicHalfSpace_inter_neg (K : Set M) (x : M) (v : TangentSpace I x) :
    geodesicHalfSpace I M K x v ∩ geodesicHalfSpace I M K x (-v) =
      geodesicHyperplane I M K x v := by
  ext q; simp only [mem_inter_iff, mem_geodesicHalfSpace, mem_geodesicHyperplane,
    inner_neg_right, Right.nonneg_neg_iff]
  exact ⟨fun ⟨⟨hq, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hq, le_antisymm h2 h1⟩,
    fun ⟨hq, h0⟩ ↦ ⟨⟨hq, h0.ge⟩, ⟨hq, h0.le⟩⟩⟩

/-- A geodesic hyperplane slice is the intersection of opposite geodesic half-spaces. -/
theorem geodesicHyperplane_eq_inter (K : Set M) (x : M) (v : TangentSpace I x) :
    geodesicHyperplane I M K x v =
      geodesicHalfSpace I M K x v ∩ geodesicHalfSpace I M K x (-v) :=
  (geodesicHalfSpace_inter_neg K x v).symm

/-- For the zero tangent vector, the geodesic half-space equals `K`. -/
@[simp] theorem geodesicHalfSpace_zero (K : Set M) (x : M) : geodesicHalfSpace I M K x 0 = K := by
  ext q; simp

/-- For the zero tangent vector, the geodesic hyperplane slice equals `K`. -/
@[simp] theorem geodesicHyperplane_zero (K : Set M) (x : M) : geodesicHyperplane I M K x 0 = K := by
  ext q; simp

/-- Positive rescaling of `v` leaves the geodesic half-space invariant. -/
theorem geodesicHalfSpace_smul_pos (K : Set M) (x : M) {c : ℝ} (hc : 0 < c)
    (v : TangentSpace I x) : geodesicHalfSpace I M K x (c • v) = geodesicHalfSpace I M K x v := by
  ext q; simp [real_inner_smul_right, mul_nonneg_iff_of_pos_left hc]

/-- Nonzero rescaling of `v` leaves the geodesic hyperplane slice invariant. -/
theorem geodesicHyperplane_smul (K : Set M) (x : M) {c : ℝ} (hc : c ≠ 0)
    (v : TangentSpace I x) : geodesicHyperplane I M K x (c • v) = geodesicHyperplane I M K x v := by
  ext q; simp [real_inner_smul_right, hc]

section CartanHadamardHalfSpaces

variable [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
  (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u z ≤ 0)

include hK in
/-- On a Cartan–Hadamard manifold, `x ∈ K` lies in every geodesic hyperplane slice at `x`. -/
theorem self_mem_geodesicHyperplane {K : Set M} {x : M} (hx : x ∈ K) (v : TangentSpace I x) :
    x ∈ geodesicHyperplane I M K x v := by
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK
  simp [hx, ← Manifold.hadamardLog_eq_riemannianLog, Manifold.hadamardLog_self]

include hK in
/-- On a Cartan–Hadamard manifold, `x ∈ K` lies in every geodesic half-space at `x`. -/
theorem self_mem_geodesicHalfSpace {K : Set M} {x : M} (hx : x ∈ K) (v : TangentSpace I x) :
    x ∈ geodesicHalfSpace I M K x v :=
  geodesicHyperplane_subset_geodesicHalfSpace K x v (self_mem_geodesicHyperplane hK hx v)

private lemma continuous_inner_riemannianLog
    (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u z ≤ 0) (x : M) (v : TangentSpace I x) :
    Continuous (fun q : M ↦ ⟪TauCeti.Manifold.riemannianLog I M x Set.univ q, v⟫_ℝ) := by
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK
  have heq : (fun q : M ↦ ⟪TauCeti.Manifold.riemannianLog I M x Set.univ q, v⟫_ℝ) =
      fun q : M ↦ ⟪Manifold.hadamardLog I x q, v⟫_ℝ :=
    funext fun q ↦ by rw [Manifold.hadamardLog_eq_riemannianLog]
  rw [heq]
  exact (Manifold.continuous_hadamardLog_right I x).inner continuous_const

include hK in
/-- Every geodesic half-space of a closed set `K` on a Cartan–Hadamard manifold is closed. -/
theorem isClosed_geodesicHalfSpace {K : Set M} (hKc : IsClosed K) (x : M)
    (v : TangentSpace I x) : IsClosed (geodesicHalfSpace I M K x v) :=
  hKc.inter (isClosed_le continuous_const (continuous_inner_riemannianLog hK x v))

include hK in
/-- Every geodesic hyperplane slice of a closed set `K` on a Cartan–Hadamard manifold is closed. -/
theorem isClosed_geodesicHyperplane {K : Set M} (hKc : IsClosed K) (x : M)
    (v : TangentSpace I x) : IsClosed (geodesicHyperplane I M K x v) :=
  hKc.inter (isClosed_eq (continuous_inner_riemannianLog hK x v) continuous_const)

include hK in
/-- Every geodesic half-space of a compact set `K` on a Cartan–Hadamard manifold is compact. -/
theorem isCompact_geodesicHalfSpace {K : Set M} (hKc : IsCompact K) (x : M)
    (v : TangentSpace I x) : IsCompact (geodesicHalfSpace I M K x v) :=
  hKc.of_isClosed_subset (isClosed_geodesicHalfSpace hK hKc.isClosed x v)
    (geodesicHalfSpace_subset K x v)

include hK in
/-- Every geodesic hyperplane slice of a compact set `K` on a Cartan–Hadamard manifold is
compact. -/
theorem isCompact_geodesicHyperplane {K : Set M} (hKc : IsCompact K) (x : M)
    (v : TangentSpace I x) : IsCompact (geodesicHyperplane I M K x v) :=
  hKc.of_isClosed_subset (isClosed_geodesicHyperplane hK hKc.isClosed x v)
    (geodesicHyperplane_subset K x v)

include hK in
/-- Every geodesic half-space of a measurable set `K` is measurable. -/
theorem measurableSet_geodesicHalfSpace [MeasurableSpace M] [BorelSpace M] {K : Set M}
    (hKm : MeasurableSet K) (x : M) (v : TangentSpace I x) :
    MeasurableSet (geodesicHalfSpace I M K x v) :=
  hKm.inter (isClosed_le continuous_const (continuous_inner_riemannianLog hK x v)).measurableSet

include hK in
/-- Every geodesic hyperplane slice of a measurable set `K` is measurable. -/
theorem measurableSet_geodesicHyperplane [MeasurableSpace M] [BorelSpace M] {K : Set M}
    (hKm : MeasurableSet K) (x : M) (v : TangentSpace I x) :
    MeasurableSet (geodesicHyperplane I M K x v) :=
  hKm.inter (isClosed_eq (continuous_inner_riemannianLog hK x v) continuous_const).measurableSet

include hK in
/-- On a Cartan–Hadamard manifold, `geodesicHyperplane I M K x v` (`v ≠ 0`) has Riemannian
volume zero, by pulling back along `Manifold.hadamardExpDiffeomorph I x` and applying
`Measure.addHaar_submodule`. -/
theorem riemannianVolume_geodesicHyperplane_eq_zero
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    (K : Set M) (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    TauCeti.riemannianVolume I M (geodesicHyperplane I M K x v) = 0 := by
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK
  let P : Set M := {q : M | ⟪TauCeti.Manifold.riemannianLog I M x Set.univ q, v⟫_ℝ = 0}
  have hP_meas : MeasurableSet P :=
    (isClosed_eq (continuous_inner_riemannianLog hK x v) continuous_const).measurableSet
  refine measure_mono_null (show geodesicHyperplane I M K x v ⊆ P from fun _ hq ↦ hq.2) ?_
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  let Φ : PartialDiffeomorph 𝓘(ℝ, TangentSpace I x) I (TangentSpace I x) M 1 :=
    (Manifold.hadamardExpDiffeomorph I x).toPartialDiffeomorph.ofLE (m := 1) (by simp)
  let b := Module.finBasis ℝ (TangentSpace I x)
  have hcov := Φ.setLIntegral_riemannianVolume_eq one_ne_zero b (P.indicator 1)
  have hpe : Φ.toPartialEquiv =
      (Manifold.hadamardExpDiffeomorph I x).toEquiv.toPartialEquiv := by
    change ((Manifold.hadamardExpDiffeomorph I x).toPartialDiffeomorph.ofLE (m := 1)
      (by simp)).toPartialEquiv = _
    rw [PartialDiffeomorph.ofLE_toPartialEquiv, Diffeomorph.toPartialDiffeomorph_toPartialEquiv]
  have hcoe : (Φ : TangentSpace I x → M) = TauCeti.Manifold.riemannianExp I M x := by
    ext w; rw [hpe]; exact Manifold.coe_hadamardExpDiffeomorph I x w
  rw [congrArg PartialEquiv.target hpe, Equiv.toPartialEquiv_target, Measure.restrict_univ,
    lintegral_indicator_one hP_meas, congrArg PartialEquiv.source hpe, Equiv.toPartialEquiv_source,
    Measure.restrict_univ, hcoe] at hcov
  let S : Submodule ℝ (TangentSpace I x) := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
    have hv_mem : v ∈ S := by rw [htop]; trivial
    have hvv : ⟪v, v⟫_ℝ = 0 := by simpa [S] using hv_mem
    exact hv (inner_self_eq_zero.mp hvv)
  rw [hcov]; simp_rw [show ∀ w : TangentSpace I x,
      (ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b
        (TauCeti.Manifold.riemannianExp I M x) w) *
        P.indicator 1 (TauCeti.Manifold.riemannianExp I M x w)) =
      (S : Set (TangentSpace I x)).indicator (fun u ↦ ENNReal.ofReal (TauCeti.riemannianJacobian
        (I := I) b (TauCeti.Manifold.riemannianExp I M x) u)) w from fun w ↦ by
    have hmem : TauCeti.Manifold.riemannianExp I M x w ∈ P ↔
        w ∈ (S : Set (TangentSpace I x)) := by
      simp only [P, S, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply, ← Manifold.hadamardLog_eq_riemannianLog,
        Manifold.hadamardLog_riemannianExp, real_inner_comm]
    by_cases hw : w ∈ (S : Set (TangentSpace I x))
    · rw [Set.indicator_of_mem (hmem.mpr hw), Pi.one_apply, mul_one, Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (mt hmem.mp hw), mul_zero, Set.indicator_of_notMem hw]]
  rw [lintegral_indicator (Submodule.isClosed_of_finiteDimensional S).measurableSet,
    Measure.restrict_zero_set (Measure.addHaar_submodule b.addHaar S hS_ne_top),
    lintegral_zero_measure]

end CartanHadamardHalfSpaces

end HalfSpaces

/-! ### 2. Fair-cut ratio, minimum ratio, fair-cut index, and fair-cut center -/

section FairCutDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The **fair-cut slice ratio** `Vol(K ∩ H⁺(x, v)) / Vol(K)` at `x ∈ M` in direction `v`. -/
def fairCutSliceRatio (K : Set M) (x : M) (v : TangentSpace I x) : ℝ :=
  (TauCeti.riemannianVolume I M (geodesicHalfSpace I M K x v)).toReal /
    (TauCeti.riemannianVolume I M K).toReal

/-- Definitional formula for `Geometry.Riemannian.fairCutSliceRatio`. -/
theorem fairCutSliceRatio_def (K : Set M) (x : M) (v : TangentSpace I x) :
    fairCutSliceRatio I M K x v =
      (TauCeti.riemannianVolume I M (geodesicHalfSpace I M K x v)).toReal /
        (TauCeti.riemannianVolume I M K).toReal := by rfl

/-- The **minimum fair-cut ratio** of `K` at `x` over unit vectors `v ∈ S(0, 1) ⊂ T_x M`. -/
def fairCutMinRatio (K : Set M) (x : M) : ℝ :=
  ⨅ v : Metric.sphere (0 : TangentSpace I x) 1, fairCutSliceRatio I M K x v

/-- Definitional formula for `Geometry.Riemannian.fairCutMinRatio`. -/
theorem fairCutMinRatio_def (K : Set M) (x : M) : fairCutMinRatio I M K x =
    ⨅ v : Metric.sphere (0 : TangentSpace I x) 1, fairCutSliceRatio I M K x v := by rfl

/-- The **fair-cut index** of `K`, defined as `⨆ x : K, fairCutMinRatio I M K x`. -/
def fairCutIndex (K : Set M) : ℝ := ⨆ x : K, fairCutMinRatio I M K x

/-- Definitional formula for `Geometry.Riemannian.fairCutIndex`. -/
theorem fairCutIndex_def (K : Set M) :
    fairCutIndex I M K = ⨆ x : K, fairCutMinRatio I M K x := by rfl

/-- A point `x` is a **fair-cut center** of `K` if `x ∈ K` and `x` attains `fairCutIndex`. -/
def IsFairCutCenter (K : Set M) (x : M) : Prop :=
  x ∈ K ∧ fairCutMinRatio I M K x = fairCutIndex I M K

/-- Definitional formula for `Geometry.Riemannian.IsFairCutCenter`. -/
theorem isFairCutCenter_def (K : Set M) (x : M) :
    IsFairCutCenter I M K x = (x ∈ K ∧ fairCutMinRatio I M K x = fairCutIndex I M K) := by rfl

/-- Characterization of `Geometry.Riemannian.IsFairCutCenter`. -/
@[simp, grind =] theorem isFairCutCenter_iff {K : Set M} {x : M} :
    IsFairCutCenter I M K x ↔ x ∈ K ∧ fairCutMinRatio I M K x = fairCutIndex I M K := by
  exact Iff.rfl

end FairCutDefs

section VolumeBodyHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every geodesically convex body has strictly positive Riemannian volume. -/
theorem riemannianVolume_convexBody_pos {K : Set M} (hK : IsGeodesicallyConvexBody K) :
    0 < TauCeti.riemannianVolume I M K :=
  (isOpen_interior.measure_pos _ hK.interior_nonempty).trans_le (measure_mono interior_subset)

/-- Every geodesically convex body has finite Riemannian volume. -/
theorem riemannianVolume_convexBody_lt_top {K : Set M} (hK : IsGeodesicallyConvexBody K) :
    TauCeti.riemannianVolume I M K < ⊤ := hK.isCompact.measure_lt_top

/-- Every geodesically convex body has strictly positive real Riemannian volume. -/
theorem riemannianVolume_convexBody_toReal_pos {K : Set M} (hK : IsGeodesicallyConvexBody K) :
    0 < (TauCeti.riemannianVolume I M K).toReal :=
  ENNReal.toReal_pos (riemannianVolume_convexBody_pos hK).ne'
    (riemannianVolume_convexBody_lt_top hK).ne

end VolumeBodyHelpers

section FairCutBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Positive rescaling of `v` leaves `fairCutSliceRatio` invariant. -/
theorem fairCutSliceRatio_smul_pos (K : Set M) (x : M) {c : ℝ} (hc : 0 < c)
    (v : TangentSpace I x) : fairCutSliceRatio I M K x (c • v) = fairCutSliceRatio I M K x v := by
  simp only [fairCutSliceRatio_def, geodesicHalfSpace_smul_pos K x hc v]

/-- The fair-cut slice ratio is always nonnegative. -/
theorem fairCutSliceRatio_nonneg (K : Set M) (x : M) (v : TangentSpace I x) :
    0 ≤ fairCutSliceRatio I M K x v := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The fair-cut slice ratio is always at most `1`. -/
theorem fairCutSliceRatio_le_one (K : Set M) (x : M) (v : TangentSpace I x) :
    fairCutSliceRatio I M K x v ≤ 1 := by
  rw [fairCutSliceRatio_def]; by_cases htop : TauCeti.riemannianVolume I M K = ⊤
  · simp [htop]
  · exact div_le_one_of_le₀
      (ENNReal.toReal_mono htop (measure_mono (geodesicHalfSpace_subset K x v)))
      ENNReal.toReal_nonneg

/-- The minimum fair-cut ratio is always nonnegative. -/
theorem fairCutMinRatio_nonneg (K : Set M) (x : M) : 0 ≤ fairCutMinRatio I M K x :=
  Real.iInf_nonneg fun _ ↦ fairCutSliceRatio_nonneg K x _

/-- The fair-cut index is always nonnegative. -/
theorem fairCutIndex_nonneg (K : Set M) : 0 ≤ fairCutIndex I M K :=
  Real.iSup_nonneg fun _ ↦ fairCutMinRatio_nonneg K _

/-- The minimum fair-cut ratio bounds the slice ratio in every nonzero direction `v`. -/
theorem fairCutMinRatio_le_fairCutSliceRatio (K : Set M) (x : M) {v : TangentSpace I x}
    (hv : v ≠ 0) : fairCutMinRatio I M K x ≤ fairCutSliceRatio I M K x v := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : Metric.sphere (0 : TangentSpace I x) 1 :=
    ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'])⟩
  have hb : BddBelow (Set.range fun w : Metric.sphere (0 : TangentSpace I x) 1 ↦
      fairCutSliceRatio I M K x w.1) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact fairCutSliceRatio_nonneg K x w.1⟩
  exact (ciInf_le hb u).trans_eq (fairCutSliceRatio_smul_pos K x (inv_pos.mpr hv_pos) v)

section CartanHadamardBounds

variable [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
  (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u z ≤ 0)

include hK in
/-- Opposite geodesic half-spaces of a geodesically convex body have slice ratios summing to `1`. -/
theorem fairCutSliceRatio_add_neg {K : Set M} (hK_body : IsGeodesicallyConvexBody K)
    (x : M) {v : TangentSpace I x} (hv : v ≠ 0) :
    fairCutSliceRatio I M K x v + fairCutSliceRatio I M K x (-v) = 1 := by
  let μ := TauCeti.riemannianVolume I M
  let H₁ := geodesicHalfSpace I M K x v; let H₂ := geodesicHalfSpace I M K x (-v)
  have hadd := measure_union_add_inter (μ := μ) H₁
    (measurableSet_geodesicHalfSpace hK hK_body.measurableSet x (-v))
  rw [geodesicHalfSpace_union_neg, geodesicHalfSpace_inter_neg,
    riemannianVolume_geodesicHyperplane_eq_zero hK K x hv, add_zero] at hadd
  have hH1_top : μ H₁ ≠ ⊤ := (lt_of_le_of_lt (measure_mono (geodesicHalfSpace_subset K x v))
    (riemannianVolume_convexBody_lt_top hK_body)).ne
  have hH2_top : μ H₂ ≠ ⊤ := (lt_of_le_of_lt (measure_mono (geodesicHalfSpace_subset K x (-v)))
    (riemannianVolume_convexBody_lt_top hK_body)).ne
  have hreal : (μ H₁).toReal + (μ H₂).toReal = (μ K).toReal := by
    rw [← ENNReal.toReal_add hH1_top hH2_top, hadd]
  rw [fairCutSliceRatio_def, fairCutSliceRatio_def, ← add_div]
  change ((μ H₁).toReal + (μ H₂).toReal) / (μ K).toReal = 1
  rw [hreal, div_self (riemannianVolume_convexBody_toReal_pos hK_body).ne']

include hK in
/-- On a positive-dimensional Cartan–Hadamard manifold, `fairCutMinRatio` is at most `1 / 2`. -/
theorem fairCutMinRatio_le_half (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK_body : IsGeodesicallyConvexBody K) (x : M) :
    fairCutMinRatio I M K x ≤ 1 / 2 := by
  have : Nontrivial (TangentSpace I x) := Module.finrank_pos_iff.mp (by
    rw [TauCeti.finrank_tangentSpace]; exact hdim)
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  have h1 := fairCutMinRatio_le_fairCutSliceRatio K x hv
  have h2 := fairCutMinRatio_le_fairCutSliceRatio K x (neg_ne_zero.mpr hv)
  have hsum := fairCutSliceRatio_add_neg hK hK_body x hv; linarith

include hK in
/-- Every point `x ∈ K` has `fairCutMinRatio I M K x ≤ fairCutIndex I M K`. -/
theorem fairCutMinRatio_le_fairCutIndex (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK_body : IsGeodesicallyConvexBody K) {x : M} (hx : x ∈ K) :
    fairCutMinRatio I M K x ≤ fairCutIndex I M K := by
  have hb : BddAbove (Set.range fun y : K ↦ fairCutMinRatio I M K y.1) :=
    ⟨1 / 2, by rintro _ ⟨y, rfl⟩; exact fairCutMinRatio_le_half hK hdim hK_body y.1⟩
  exact le_ciSup hb ⟨x, hx⟩

include hK in
/-- On any positive-dimensional Cartan–Hadamard manifold, every geodesically convex body `K`
satisfies `fairCutIndex I M K ≤ 1 / 2`. -/
theorem fairCutIndex_le_half (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK_body : IsGeodesicallyConvexBody K) : fairCutIndex I M K ≤ 1 / 2 :=
  Real.iSup_le (fun y ↦ fairCutMinRatio_le_half hK hdim hK_body y.1) (by norm_num)

end CartanHadamardBounds

end FairCutBounds

/-! ### 3. Radially symmetric bodies and Riemannian reflections -/

section RadialSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [SimplyConnectedSpace M]
  (hK : ∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) x u z ≤ 0)

include hK in
/-- If geodesic inversion at `x₀` preserves `K` and `TauCeti.riemannianVolume I M`, then every
nonzero direction `v` at `x₀` has `fairCutSliceRatio I M K x₀ v = 1 / 2`. -/
theorem fairCutSliceRatio_eq_half_of_geodesicSymm
    {K : Set M} (hK_body : IsGeodesicallyConvexBody K) (x₀ : M)
    (hK_inv : ∀ q ∈ K,
      TauCeti.Manifold.riemannianExp I M x₀
        (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q) ∈ K)
    (hmp : MeasurePreserving
      (fun q ↦ TauCeti.Manifold.riemannianExp I M x₀
        (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q))
      (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume I M))
    {v : TangentSpace I x₀} (hv : v ≠ 0) : fairCutSliceRatio I M K x₀ v = 1 / 2 := by
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK
  let ι : M → M := fun q ↦ TauCeti.Manifold.riemannianExp I M x₀
    (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q)
  have hι_inv : ∀ q : M, ι (ι q) = q := fun q ↦ by
    dsimp [ι]
    simp_rw [← Manifold.hadamardLog_eq_riemannianLog]
    rw [Manifold.hadamardLog_riemannianExp, neg_neg, Manifold.riemannianExp_hadamardLog]
  have hK_iff : ∀ q : M, ι q ∈ K ↔ q ∈ K := fun q ↦
    ⟨fun h ↦ by rw [← hι_inv q]; exact hK_inv (ι q) h, hK_inv q⟩
  have hpre : ι ⁻¹' geodesicHalfSpace I M K x₀ v = geodesicHalfSpace I M K x₀ (-v) := by
    ext q
    rw [mem_preimage, mem_geodesicHalfSpace, mem_geodesicHalfSpace, hK_iff q]
    simp only [ι, ← Manifold.hadamardLog_eq_riemannianLog, Manifold.hadamardLog_riemannianExp,
      inner_neg_left, inner_neg_right]
  have hvol_eq : TauCeti.riemannianVolume I M (geodesicHalfSpace I M K x₀ (-v)) =
      TauCeti.riemannianVolume I M (geodesicHalfSpace I M K x₀ v) := by
    rw [← hpre]; exact hmp.measure_preimage
      (measurableSet_geodesicHalfSpace hK hK_body.measurableSet x₀ v).nullMeasurableSet
  have hratio_eq : fairCutSliceRatio I M K x₀ (-v) = fairCutSliceRatio I M K x₀ v := by
    simp only [fairCutSliceRatio_def, hvol_eq]
  have hsum := fairCutSliceRatio_add_neg hK hK_body x₀ hv; linarith

include hK in
/-- If geodesic inversion at `x₀` preserves `K` and `TauCeti.riemannianVolume I M`, then
`fairCutMinRatio I M K x₀ = 1 / 2`. -/
theorem fairCutMinRatio_eq_half_of_geodesicSymm (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK_body : IsGeodesicallyConvexBody K) (x₀ : M)
    (hK_inv : ∀ q ∈ K,
      TauCeti.Manifold.riemannianExp I M x₀
        (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q) ∈ K)
    (hmp : MeasurePreserving
      (fun q ↦ TauCeti.Manifold.riemannianExp I M x₀
        (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q))
      (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume I M)) :
    fairCutMinRatio I M K x₀ = 1 / 2 := by
  have : Nontrivial (TangentSpace I x₀) := Module.finrank_pos_iff.mp (by
    rw [TauCeti.finrank_tangentSpace]; exact hdim)
  obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace I x₀)
  have : Nonempty (Metric.sphere (0 : TangentSpace I x₀) 1) :=
    ⟨⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.mpr (by
      have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwp.le), inv_mul_cancel₀ hwp.ne'])⟩⟩
  have hconst : (fun v : Metric.sphere (0 : TangentSpace I x₀) 1 ↦
      fairCutSliceRatio I M K x₀ v.1) = fun _ ↦ (1 / 2 : ℝ) := by
    ext v; exact fairCutSliceRatio_eq_half_of_geodesicSymm hK hK_body x₀ hK_inv hmp (fun h0 ↦ by
      have hn : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2; simp [h0] at hn)
  rw [fairCutMinRatio_def, hconst, ciInf_const]

include hK in
/-- If `x₀ ∈ K` and geodesic inversion at `x₀` preserves `K` and `TauCeti.riemannianVolume I M`,
then `fairCutIndex I M K = 1 / 2`. -/
theorem fairCutIndex_eq_half_of_geodesicSymm (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK_body : IsGeodesicallyConvexBody K) {x₀ : M} (hx₀ : x₀ ∈ K)
    (hK_inv : ∀ q ∈ K,
      TauCeti.Manifold.riemannianExp I M x₀
        (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q) ∈ K)
    (hmp : MeasurePreserving
      (fun q ↦ TauCeti.Manifold.riemannianExp I M x₀
        (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q))
      (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume I M)) :
    fairCutIndex I M K = 1 / 2 :=
  le_antisymm (fairCutIndex_le_half hK hdim hK_body) <|
    (fairCutMinRatio_eq_half_of_geodesicSymm hK hdim hK_body x₀ hK_inv hmp).symm.trans_le
      (fairCutMinRatio_le_fairCutIndex hK hdim hK_body hx₀)

include hK in
/-- If `x₀ ∈ K` and geodesic inversion at `x₀` preserves `K` and `TauCeti.riemannianVolume I M`,
then `x₀` is a fair-cut center of `K`. -/
theorem isFairCutCenter_of_geodesicSymm (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK_body : IsGeodesicallyConvexBody K) {x₀ : M} (hx₀ : x₀ ∈ K)
    (hK_inv : ∀ q ∈ K,
      TauCeti.Manifold.riemannianExp I M x₀
        (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q) ∈ K)
    (hmp : MeasurePreserving
      (fun q ↦ TauCeti.Manifold.riemannianExp I M x₀
        (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q))
      (TauCeti.riemannianVolume I M) (TauCeti.riemannianVolume I M)) :
    IsFairCutCenter I M K x₀ :=
  ⟨hx₀, (fairCutMinRatio_eq_half_of_geodesicSymm hK hdim hK_body x₀ hK_inv hmp).trans
    (fairCutIndex_eq_half_of_geodesicSymm hK hdim hK_body hx₀ hK_inv hmp).symm⟩

include hK in
omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma riemannianIsometry_eq_geodesicInv (S : TauCeti.RiemannianIsometry I I M M) (x₀ : M)
    (hSx₀ : S x₀ = x₀) (hdS : mfderiv I I S x₀ = -ContinuousLinearMap.id ℝ (TangentSpace I x₀))
    (q : M) : S q = TauCeti.Manifold.riemannianExp I M x₀
      (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q) := by
  let _ : Manifold.IsHadamardManifold I M :=
    (Manifold.isHadamardManifold_iff_sectionalCurvature_nonpos I).2 hK
  have h1 := S.riemannianExp_mfderiv x₀ (Manifold.hadamardLog I x₀ q)
  rw [hSx₀, hdS, neg_apply, ContinuousLinearMap.id_apply,
    Manifold.riemannianExp_hadamardLog, Manifold.hadamardLog_eq_riemannianLog] at h1
  exact h1.symm

include hK in
/-- A Riemannian isometry preserving `K`, fixing `x₀`, with `mfderiv I I S x₀ = -id` forces
`fairCutMinRatio I M K x₀ = 1 / 2`. -/
theorem fairCutMinRatio_eq_half_of_riemannianIsometry (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK_body : IsGeodesicallyConvexBody K)
    (S : TauCeti.RiemannianIsometry I I M M) (x₀ : M) (hSK : S '' K = K) (hSx₀ : S x₀ = x₀)
    (hdS : mfderiv I I S x₀ = -ContinuousLinearMap.id ℝ (TangentSpace I x₀)) :
    fairCutMinRatio I M K x₀ = 1 / 2 := by
  have hfun : (fun q ↦ TauCeti.Manifold.riemannianExp I M x₀
      (-TauCeti.Manifold.riemannianLog I M x₀ Set.univ q)) = S :=
    funext fun q ↦ (riemannianIsometry_eq_geodesicInv hK S x₀ hSx₀ hdS q).symm
  refine fairCutMinRatio_eq_half_of_geodesicSymm hK hdim hK_body x₀ (fun q hq ↦ ?_) ?_
  · rw [← riemannianIsometry_eq_geodesicInv hK S x₀ hSx₀ hdS q, ← hSK]
    exact mem_image_of_mem S hq
  · rw [hfun]; exact S.measurePreserving_riemannianVolume

include hK in
/-- A Riemannian isometry preserving `K`, fixing `x₀ ∈ K`, with `mfderiv I I S x₀ = -id` forces
`fairCutIndex I M K = 1 / 2`. -/
theorem fairCutIndex_eq_half_of_riemannianIsometry (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK_body : IsGeodesicallyConvexBody K)
    (S : TauCeti.RiemannianIsometry I I M M) {x₀ : M} (hx₀ : x₀ ∈ K) (hSK : S '' K = K)
    (hSx₀ : S x₀ = x₀) (hdS : mfderiv I I S x₀ = -ContinuousLinearMap.id ℝ (TangentSpace I x₀)) :
    fairCutIndex I M K = 1 / 2 :=
  le_antisymm (fairCutIndex_le_half hK hdim hK_body) <|
    (fairCutMinRatio_eq_half_of_riemannianIsometry hK hdim hK_body S x₀ hSK hSx₀ hdS).symm.trans_le
      (fairCutMinRatio_le_fairCutIndex hK hdim hK_body hx₀)

include hK in
/-- A Riemannian isometry preserving `K`, fixing `x₀ ∈ K`, with `mfderiv I I S x₀ = -id` certifies
that `x₀` is a fair-cut center of `K`. -/
theorem isFairCutCenter_of_riemannianIsometry (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set M} (hK_body : IsGeodesicallyConvexBody K)
    (S : TauCeti.RiemannianIsometry I I M M) {x₀ : M} (hx₀ : x₀ ∈ K) (hSK : S '' K = K)
    (hSx₀ : S x₀ = x₀) (hdS : mfderiv I I S x₀ = -ContinuousLinearMap.id ℝ (TangentSpace I x₀)) :
    IsFairCutCenter I M K x₀ :=
  ⟨hx₀, (fairCutMinRatio_eq_half_of_riemannianIsometry hK hdim hK_body S x₀ hSK hSx₀ hdS).trans
    (fairCutIndex_eq_half_of_riemannianIsometry hK hdim hK_body S hx₀ hSK hSx₀ hdS).symm⟩

end RadialSymmetry

/-! ### 4. Euclidean convex bodies, 1D evaluations, and open conjectures -/

section EuclideanAndConjectures

open scoped Geometry.Riemannian

private lemma isGeodesicSegment_eq_line {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {γ : ℝ → V} {x y : V} (hγ : TauCeti.IsGeodesicSegment γ x y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t = (1 - t) • x + t • y := by
  have ht0 : 0 ≤ t := ht.1; have ht1 : t ≤ 1 := ht.2
  let u := γ t - x; let w := y - x
  have hu : ‖u‖ = t * ‖w‖ := by
    calc ‖u‖ = dist (γ t) (γ 0) := by rw [← dist_eq_norm, hγ.source]
      _ = |t - 0| * dist x y := hγ.dist_eq t ht 0 (left_mem_Icc.mpr zero_le_one)
      _ = t * ‖w‖ := by rw [sub_zero, abs_of_nonneg ht0, dist_comm, dist_eq_norm]
  have hwu : ‖w - u‖ = (1 - t) * ‖w‖ := by
    calc ‖w - u‖ = dist (γ 1) (γ t) := by
          rw [show w - u = y - γ t by simp [u, w], ← dist_eq_norm, hγ.target]
      _ = |1 - t| * dist x y := hγ.dist_eq 1 (right_mem_Icc.mpr zero_le_one) t ht
      _ = (1 - t) * ‖w‖ := by rw [abs_of_nonneg (sub_nonneg.mpr ht1), dist_comm, dist_eq_norm]
  have hsq1 : ‖u‖ ^ 2 = t ^ 2 * ‖w‖ ^ 2 := by rw [hu, mul_pow]
  have hsq2 : ‖w‖ ^ 2 - 2 * ⟪u, w⟫_ℝ + ‖u‖ ^ 2 = (1 - t) ^ 2 * ‖w‖ ^ 2 := by
    rw [real_inner_comm w u, ← norm_sub_sq_real, hwu, mul_pow]
  have hdot : ⟪u, w⟫_ℝ = t * ‖w‖ ^ 2 := by ring_nf at hsq2; linarith
  have hdiff : ‖u - t • w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0, mul_pow,
      hsq1, hdot]; ring
  have hu_eq : u = t • w := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  calc γ t = x + u := (add_sub_cancel x (γ t)).symm
    _ = x + t • (y - x) := by rw [hu_eq]
    _ = (1 - t) • x + t • y := by rw [smul_sub, sub_smul, one_smul]; abel

/-- Every convex subset of a real inner product space is geodesically convex. -/
theorem convex_isGeodesicallyConvex {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {K : Set V} (hK : Convex ℝ K) : Metric.IsGeodesicallyConvex K := by
  rw [Metric.isGeodesicallyConvex_iff]; intro γ x y hγ hx hy t ht
  rw [isGeodesicSegment_eq_line hγ ht]
  exact hK hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma flatSectionalCurvature_nonpos (m : ℕ) :
    ∀ (x : EuclideanSpace ℝ (Fin m)) (u z : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x),
      LinearIndependent ℝ ![u, z] → (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
        (EuclideanSpace ℝ (Fin m))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) x u z ≤ 0 :=
  fun x u z huz ↦ by
    rw [(CovariantDerivative.hasConstantSectionalCurvature_zero_of_curvatureTensor_eq_zero _ _
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space
      |>.hasSectionalCurvatureAt x).sectionalCurvature_eq u z huz]

private lemma mfderiv_pointReflection (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin m)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
      (AffineIsometryEquiv.pointReflection ℝ x₀).toRiemannianIsometry x₀ =
      -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) x₀) := by
  have hcoe : ((AffineIsometryEquiv.pointReflection ℝ x₀).toRiemannianIsometry :
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) = fun x ↦ (x₀ - x) + x₀ :=
    funext fun x ↦ by
      rw [AffineIsometryEquiv.coe_toRiemannianIsometry, AffineIsometryEquiv.pointReflection_apply]
      rfl
  have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ (x₀ - x) + x₀)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) x₀ := by
    simpa using ((hasFDerivAt_const x₀ x₀).sub (hasFDerivAt_id x₀)).add_const x₀
  ext v; exact DFunLike.congr_fun ((hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun x ↦ congrFun hcoe x)).hasMFDerivAt.mfderiv) v

/-- Every closed ball of positive radius in `EuclideanSpace ℝ (Fin m)` is a geodesically convex
body. -/
theorem isGeodesicallyConvexBody_euclidean_closedBall {m : ℕ} (x₀ : EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hr : 0 < r) : IsGeodesicallyConvexBody (Metric.closedBall x₀ r) :=
  ⟨isCompact_closedBall x₀ r, convex_isGeodesicallyConvex (convex_closedBall x₀ r),
    ⟨x₀, mem_interior.mpr ⟨Metric.ball x₀ r, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩⟩⟩

/-- For `m ≥ 1`, `x₀`, and `r > 0`, `fairCutIndex` of `Metric.closedBall x₀ r` equals `1 / 2`. -/
theorem fairCutIndex_euclidean_closedBall_eq_half {m : ℕ} (hm : 1 ≤ m)
    (x₀ : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
      (Metric.closedBall x₀ r) = 1 / 2 := by
  let S := (AffineIsometryEquiv.pointReflection ℝ x₀).toRiemannianIsometry
  have hS_app : ∀ x : EuclideanSpace ℝ (Fin m), S x = (x₀ - x) + x₀ := fun x ↦ by
    rw [AffineIsometryEquiv.coe_toRiemannianIsometry, AffineIsometryEquiv.pointReflection_apply]
    rfl
  have hSK : S '' Metric.closedBall x₀ r = Metric.closedBall x₀ r := by
    ext y; refine ⟨?_, fun hy ↦ ⟨S y, ?_, by rw [hS_app, hS_app]; abel⟩⟩
    · rintro ⟨x, hx, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm, hS_app]
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      simpa only [add_sub_cancel_right, norm_sub_rev] using hx
    · rw [Metric.mem_closedBall, dist_eq_norm, hS_app]
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      simpa only [add_sub_cancel_right, norm_sub_rev] using hy
  exact fairCutIndex_eq_half_of_riemannianIsometry (flatSectionalCurvature_nonpos m) (by simpa)
    (isGeodesicallyConvexBody_euclidean_closedBall x₀ hr) S (Metric.mem_closedBall_self hr.le)
    hSK (by rw [hS_app, sub_self, zero_add]) (mfderiv_pointReflection m x₀)

private lemma convexHull_fin2_eq_Icc (v : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (hva : v 0 0 ≤ v 1 0) :
    convexHull ℝ (Set.range v) = {x : EuclideanSpace ℝ (Fin 1) | v 0 0 ≤ x 0 ∧ x 0 ≤ v 1 0} := by
  have hrange : Set.range v = {v 0, v 1} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hrange, convexHull_pair, segment_eq_image]; ext x; refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  · rintro ⟨hx1, hx2⟩; rcases eq_or_lt_of_le hva with hEq | hLt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext i; rw [Fin.fin_one_eq_zero i]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · refine ⟨(x 0 - v 0 0) / (v 1 0 - v 0 0), ⟨div_nonneg (sub_nonneg.mpr hx1)
        (sub_pos.mpr hLt).le, (div_le_one (sub_pos.mpr hLt)).mpr (by linarith)⟩, ?_⟩
      ext i; rw [Fin.fin_one_eq_zero i]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [(sub_pos.mpr hLt).ne']; ring

/-- Every nondegenerate closed interval `{x | a 0 ≤ x 0 ∧ x 0 ≤ b 0}` (`a 0 < b 0`) in
`EuclideanSpace ℝ (Fin 1)` is a geodesically convex body. -/
theorem isGeodesicallyConvexBody_euclidean_Icc {a b : EuclideanSpace ℝ (Fin 1)} (hab : a 0 < b 0) :
    IsGeodesicallyConvexBody {x : EuclideanSpace ℝ (Fin 1) | a 0 ≤ x 0 ∧ x 0 ≤ b 0} := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | a 0 ≤ x 0 ∧ x 0 ≤ b 0}
  have hKeq : K = convexHull ℝ (Set.range ![a, b]) := (convexHull_fin2_eq_Icc ![a, b] hab.le).symm
  have hcomp : IsCompact K := by rw [hKeq]; exact (Set.finite_range _).isCompact_convexHull ℝ
  have hconv : Convex ℝ K := by rw [hKeq]; exact convex_convexHull ℝ _
  refine ⟨hcomp, convex_isGeodesicallyConvex hconv, ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (a + b)
  let r : ℝ := (b 0 - a 0) / 2
  refine ⟨x₀, mem_interior.mpr ⟨Metric.ball x₀ r, fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by dsimp [r]; linarith)⟩⟩
  have hdist : |y 0 - x₀ 0| < r :=
    (PiLp.norm_apply_le (y - x₀) 0).trans_lt (by rwa [← dist_eq_norm, ← Metric.mem_ball])
  have hx0 : x₀ 0 = (a 0 + b 0) / 2 := by simp [x₀, PiLp.smul_apply, PiLp.add_apply]; ring
  rcases abs_lt.mp hdist with ⟨hl, hr'⟩; dsimp only [r] at hl hr'
  exact ⟨by linarith, by linarith⟩

/-- For `a 0 < b 0` in `EuclideanSpace ℝ (Fin 1)`, `fairCutIndex` of `{x | a 0 ≤ x 0 ∧ x 0 ≤ b 0}`
equals `1 / 2`. -/
theorem fairCutIndex_euclidean_Icc_eq_half {a b : EuclideanSpace ℝ (Fin 1)} (hab : a 0 < b 0) :
    fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      {x : EuclideanSpace ℝ (Fin 1) | a 0 ≤ x 0 ∧ x 0 ≤ b 0} = 1 / 2 := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | a 0 ≤ x 0 ∧ x 0 ≤ b 0}
  let x₀ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (a + b)
  let S := (AffineIsometryEquiv.pointReflection ℝ x₀).toRiemannianIsometry
  have hx0 : x₀ 0 = (a 0 + b 0) / 2 := by simp [x₀, PiLp.smul_apply, PiLp.add_apply]; ring
  have hS_app : ∀ x : EuclideanSpace ℝ (Fin 1), S x = (x₀ - x) + x₀ := fun x ↦ by
    rw [AffineIsometryEquiv.coe_toRiemannianIsometry, AffineIsometryEquiv.pointReflection_apply]
    rfl
  have hS_coord : ∀ x : EuclideanSpace ℝ (Fin 1), (S x) 0 = a 0 + b 0 - x 0 := fun x ↦ by
    rw [hS_app]; simp only [PiLp.add_apply, PiLp.sub_apply, hx0]; ring
  have hSK : S '' K = K := by
    ext y; refine ⟨?_, fun ⟨hy1, hy2⟩ ↦ ⟨S y, ⟨by linarith [hS_coord y], by linarith [hS_coord y]⟩,
      by rw [hS_app, hS_app]; abel⟩⟩
    rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨by linarith [hS_coord x], by linarith [hS_coord x]⟩
  exact fairCutIndex_eq_half_of_riemannianIsometry (flatSectionalCurvature_nonpos 1) (by simp)
    (isGeodesicallyConvexBody_euclidean_Icc hab) S ⟨by linarith, by linarith⟩ hSK
    (by rw [hS_app, sub_self, zero_add]) (mfderiv_pointReflection 1 x₀)

/-- Every nondegenerate 1-simplex in `EuclideanSpace ℝ (Fin 1)` is a geodesically convex body
with fair-cut index `((1 : ℝ) / ((1 : ℝ) + 1)) ^ 1 = 1 / 2`. -/
theorem fairCutIndex_euclidean_simplex_one_eq_half
    {v : Fin 2 → EuclideanSpace ℝ (Fin 1)} (hv : AffineIndependent ℝ v) :
    IsGeodesicallyConvexBody (convexHull ℝ (Set.range v)) ∧
      fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
        (convexHull ℝ (Set.range v)) = ((1 : ℝ) / ((1 : ℝ) + 1)) ^ 1 := by
  have hne : v 0 ≠ v 1 := fun h ↦ Fin.zero_ne_one (hv.injective h)
  have h0ne : v 0 0 ≠ v 1 0 := fun h ↦ hne (by ext i; rw [Fin.fin_one_eq_zero i]; exact h)
  rw [show ((1 : ℝ) / ((1 : ℝ) + 1)) ^ 1 = 1 / 2 by norm_num]
  rcases lt_or_gt_of_ne h0ne with hlt | hgt
  · rw [convexHull_fin2_eq_Icc v hlt.le]
    exact ⟨isGeodesicallyConvexBody_euclidean_Icc hlt, fairCutIndex_euclidean_Icc_eq_half hlt⟩
  · let w : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![v 1, v 0]
    have hrange : Set.range v = Set.range w := by
      ext x; simp only [Set.mem_range, Fin.exists_fin_two, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; tauto
    rw [hrange, convexHull_fin2_eq_Icc w hgt.le]
    exact ⟨isGeodesicallyConvexBody_euclidean_Icc hgt, fairCutIndex_euclidean_Icc_eq_half hgt⟩

/-- **Euclidean Simplex Fair-Cut Conjecture** (open for `m ≥ 2`): for `m ≥ 1` and every
nondegenerate `m`-simplex `K = convexHull ℝ (Set.range v)` in `ℝᵐ`,
`fairCutIndex K = (m / (m + 1)) ^ m`. -/
def SimplexFairCutConjecture : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (v : Fin (m + 1) → EuclideanSpace ℝ (Fin m)), AffineIndependent ℝ v →
    fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
      (convexHull ℝ (Set.range v)) = ((m : ℝ) / ((m : ℝ) + 1)) ^ m

/-- Definitional unfolding of `Geometry.Riemannian.SimplexFairCutConjecture`. -/
theorem simplexFairCutConjecture_def : SimplexFairCutConjecture =
    (∀ (m : ℕ), 1 ≤ m → ∀ (v : Fin (m + 1) → EuclideanSpace ℝ (Fin m)), AffineIndependent ℝ v →
      fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
        (convexHull ℝ (Set.range v)) = ((m : ℝ) / ((m : ℝ) + 1)) ^ m) := by rfl

/-- Characterization of `Geometry.Riemannian.SimplexFairCutConjecture`. -/
@[simp, grind =] theorem simplexFairCutConjecture_iff : SimplexFairCutConjecture ↔
    ∀ (m : ℕ), 1 ≤ m → ∀ (v : Fin (m + 1) → EuclideanSpace ℝ (Fin m)), AffineIndependent ℝ v →
      fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
        (convexHull ℝ (Set.range v)) = ((m : ℝ) / ((m : ℝ) + 1)) ^ m := by exact Iff.rfl

universe u

/-- **Riemannian `1 / e` Fair-Cut Conjecture** (open): on every positive-dimensional smooth
boundaryless Cartan–Hadamard manifold `(M, I)`, every geodesically convex body `K ⊆ M` satisfies
`(Real.exp 1)⁻¹ ≤ fairCutIndex I M K`. -/
def FairCutOneOverEConjecture : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type u) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [CompleteSpace M] [SimplyConnectedSpace M], 1 ≤ Module.finrank ℝ E →
    (∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u z ≤ 0) →
    ∀ K : Set M, IsGeodesicallyConvexBody K → (Real.exp 1)⁻¹ ≤ fairCutIndex I M K

/-- Definitional unfolding of `Geometry.Riemannian.FairCutOneOverEConjecture`. -/
theorem fairCutOneOverEConjecture_def : FairCutOneOverEConjecture.{u} =
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (M : Type u) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
      [BorelSpace M] [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
      [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
      [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
      [CompleteSpace M] [SimplyConnectedSpace M], 1 ≤ Module.finrank ℝ E →
      (∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u z ≤ 0) →
      ∀ K : Set M, IsGeodesicallyConvexBody K → (Real.exp 1)⁻¹ ≤ fairCutIndex I M K) := by rfl

/-- Characterization of `Geometry.Riemannian.FairCutOneOverEConjecture`. -/
@[simp, grind =] theorem fairCutOneOverEConjecture_iff : FairCutOneOverEConjecture.{u} ↔
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {H : Type u} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (M : Type u) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
      [BorelSpace M] [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
      [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
      [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
      [CompleteSpace M] [SimplyConnectedSpace M], 1 ≤ Module.finrank ℝ E →
      (∀ (x : M) (u z : TangentSpace I x), LinearIndependent ℝ ![u, z] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) x u z ≤ 0) →
      ∀ K : Set M, IsGeodesicallyConvexBody K → (Real.exp 1)⁻¹ ≤ fairCutIndex I M K := by
  exact Iff.rfl

/-- Strict inequality `(Real.exp 1)⁻¹ < 1 / 2`. -/
theorem one_div_exp_lt_half : (Real.exp 1)⁻¹ < 1 / 2 := by
  rw [one_div]; exact inv_strictAnti₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)

/-- Non-strict inequality `(Real.exp 1)⁻¹ ≤ 1 / 2`. -/
theorem one_div_exp_le_half : (Real.exp 1)⁻¹ ≤ 1 / 2 := one_div_exp_lt_half.le

/-- Non-vacuity witness: every nondegenerate 1D interval satisfies the `1 / e` bound. -/
theorem euclidean_Icc_satisfies_fairCutOneOverE_bound {a b : EuclideanSpace ℝ (Fin 1)}
    (hab : a 0 < b 0) :
    (Real.exp 1)⁻¹ ≤ fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      {x : EuclideanSpace ℝ (Fin 1) | a 0 ≤ x 0 ∧ x 0 ≤ b 0} := by
  rw [fairCutIndex_euclidean_Icc_eq_half hab]; exact one_div_exp_le_half

/-- Non-vacuity witness: every positive-radius ball in `ℝᵐ` (`1 ≤ m`) satisfies `(exp 1)⁻¹ ≤`. -/
theorem euclidean_closedBall_satisfies_fairCutOneOverE_bound {m : ℕ} (hm : 1 ≤ m)
    (x₀ : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    (Real.exp 1)⁻¹ ≤ fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
      (Metric.closedBall x₀ r) := by
  rw [fairCutIndex_euclidean_closedBall_eq_half hm x₀ hr]; exact one_div_exp_le_half

/-- Sharpness witness for `1 ≤ Module.finrank ℝ E`: in `EuclideanSpace ℝ (Fin 0)`, `fairCutIndex`
vanishes and violates `(exp 1)⁻¹ ≤`. -/
theorem fairCutIndex_euclidean_zero_eq_zero :
    fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) Set.univ = 0 ∧
      ¬ (Real.exp 1)⁻¹ ≤
        fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) Set.univ := by
  have hzero : fairCutIndex 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
      (EuclideanSpace ℝ (Fin 0)) Set.univ = 0 := by
    have hmin : ∀ x : EuclideanSpace ℝ (Fin 0), fairCutMinRatio 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))
        (EuclideanSpace ℝ (Fin 0)) Set.univ x = 0 := fun x ↦ by
      have : Subsingleton (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x) :=
        Module.finrank_zero_iff.mp
          (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin])
      have hempty : IsEmpty (Metric.sphere (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) x) 1) :=
        ⟨fun ⟨v, hv⟩ ↦ by
          have hv0 : v = 0 := Subsingleton.elim v 0
          have hnorm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv; simp [hv0] at hnorm⟩
      rw [fairCutMinRatio_def, Real.iInf_of_isEmpty]
    rw [fairCutIndex_def]; simp [hmin]
  exact ⟨hzero, hzero ▸ not_le_of_gt (inv_pos.mpr (Real.exp_pos 1))⟩

end EuclideanAndConjectures

end Geometry.Riemannian

end

