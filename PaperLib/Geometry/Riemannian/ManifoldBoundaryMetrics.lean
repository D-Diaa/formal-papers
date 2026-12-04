/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Diffeomorphism.Basic
public import PaperLib.Geometry.Riemannian.BoundaryCodimOne
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import TauCeti.Geometry.Manifold.DerivationBundle
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import PaperLib.Geometry.Riemannian.WangConjecture
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Boundary
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Sphere.Connected

/-!
# Manifolds, Boundary Metrics, Chart Gram Positivity, and the Lie–Rinehart Bridge

Foundational Riemannian geometry for smooth manifolds with and without boundary:
the canonical smooth boundaryless structure and restricted metric on the interior open
submanifold `M^\circ`, symmetry and positive-definiteness of chart Gram matrices and smoothness
of chart volume densities, orthogonal tangential–normal splitting along `∂M` and isometric
embedding of `(∂M, g_{∂M})`, the Lie–Rinehart algebra isomorphism on `(C^∞(M), Γ(TM))` with
the point-derivation bridge and Koszul formula, and round-sphere and flat closed-ball witnesses.

## Main declarations

* **Interior open submanifold (`\label{prop:mbm-boundary-splitting}` (a))**:
  `ModelWithCorners.boundarylessManifold_interiorOpens`,
  `RiemannianGeometry.isPreconnected_interior_euclideanHalfSpace`,
  `RiemannianGeometry.connectedSpace_interiorOpens_euclideanHalfSpace`,
  `RiemannianGeometry.interiorRiemannianMetric`,
  `RiemannianGeometry.isIsometricEmbedding_subtypeVal_opens`,
  `RiemannianGeometry.interiorOpens_riemannian_properties`.
* **Chart Gram positivity (`\label{prop:mbm-boundary-splitting}` (b))**:
  `RiemannianGeometry.isSymm_chartGramMatrix`,
  `RiemannianGeometry.chartGram_posDef_and_density_smooth`.
* **Boundary orthogonal splitting (`\label{prop:mbm-boundary-splitting}` (c))**:
  `RiemannianGeometry.tangentSpace_boundary_range_eq_orthogonal`,
  `RiemannianGeometry.tangentSpace_boundary_orthogonal_decomp`,
  `RiemannianGeometry.isSmoothEmbedding_boundaryInclusion`,
  `RiemannianGeometry.isIsometricEmbedding_boundaryInclusion`.
* **Lie–Rinehart bridge and Koszul formula (`\label{thm:mbm-lie-rinehart-koszul}`)**:
  `RiemannianGeometry.tangentLieAlgebroidEquiv`,
  `RiemannianGeometry.tangentLieAlgebroid_anchorDeriv_eq`,
  `RiemannianGeometry.tangentLieAlgebroid_bracket_eq`,
  `RiemannianGeometry.tangentToPointDerivation_sections_eq`,
  `RiemannianGeometry.innerContMDiffMap`,
  `RiemannianGeometry.two_inner_leviCivitaConnection_sections_eq_koszul`,
  `RiemannianGeometry.two_inner_leviCivitaConnection_eq_koszul_explicit`.
* **Boundaryless and with-boundary witnesses (`\label{ex:mbm-manifold-witnesses}`)**:
  `RiemannianGeometry.sphereRiemannianIsometryBoundaryFlatClosedBall`,
  `RiemannianGeometry.riemannianTotalVolume_boundary_flatClosedBall_eq_sphere`,
  `RiemannianGeometry.sphereTwo_boundaryless_compact_connected_posVolume`,
  `RiemannianGeometry.flatClosedBallTwo_boundary_witness`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Metric Module
  Riemannian.Tensor Set TopologicalSpace Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Interior open submanifold and isometric open inclusions -/

section InteriorManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] {r : ℕ∞ω}

/-- The interior open submanifold `I.interiorOpens M hr` of a `C^r` (`r ≠ 0`) manifold with
corners is a boundaryless manifold. -/
theorem ModelWithCorners.boundarylessManifold_interiorOpens
    [IsManifold I r M] (hr : r ≠ 0) :
    BoundarylessManifold I (I.interiorOpens M hr) where
  isInteriorPoint' x :=
    (I.isInteriorPoint_iff_isInteriorPoint_val (u := I.interiorOpens M hr)).mpr x.2

end InteriorManifold

namespace RiemannianGeometry

open TauCeti TauCeti.Manifold

section InteriorTopologyAndMetric

open scoped TauCeti

/-- On a connected `C^r` (`r ≠ 0`) manifold with boundary modelled on `𝓡∂ (n + 1)`, the
interior `(𝓡∂ (n + 1)).interior M` is preconnected. -/
theorem isPreconnected_interior_euclideanHalfSpace {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {r : ℕ∞ω} [IsManifold (𝓡∂ (n + 1)) r M]
    (hr : r ≠ 0) [ConnectedSpace M] :
    IsPreconnected ((𝓡∂ (n + 1)).interior M) := by
  let U : Set M := (𝓡∂ (n + 1)).interior M
  have hU_open : IsOpen U := (𝓡∂ (n + 1)).isOpen_interior hr
  have hU_dense : Dense U := (𝓡∂ (n + 1)).dense_interior M hr
  have htarget_int (p : M) :
      interior (extChartAt (𝓡∂ (n + 1)) p).target =
        (extChartAt (𝓡∂ (n + 1)) p).target ∩ {z | 0 < z 0} := by
    have hpre : IsOpen ((𝓡∂ (n + 1)).symm ⁻¹' (chartAt (EuclideanHalfSpace (n + 1)) p).target) :=
      (chartAt (EuclideanHalfSpace (n + 1)) p).open_target.preimage (𝓡∂ (n + 1)).continuous_invFun
    rw [extChartAt_target, interior_inter, hpre.interior_eq,
      interior_range_modelWithCornersEuclideanHalfSpace (n + 1)]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq,
      range_modelWithCornersEuclideanHalfSpace]
    exact ⟨fun ⟨hzO, hz⟩ ↦ ⟨⟨hzO, hz.le⟩, hz⟩, fun ⟨⟨hzO, _⟩, hz⟩ ↦ ⟨hzO, hz⟩⟩
  have hmem_int (p y : M) (hy : y ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source) :
      y ∈ U ↔ 0 < (extChartAt (𝓡∂ (n + 1)) p y) 0 := by
    have h1 := (𝓡∂ (n + 1)).isInteriorPoint_iff_of_mem_atlas hr (chart_mem_atlas _ p) hy
    change y ∈ U ↔ extChartAt (𝓡∂ (n + 1)) p y ∈ interior (extChartAt (𝓡∂ (n + 1)) p).target at h1
    rw [h1, htarget_int p, mem_inter_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(extChartAt (𝓡∂ (n + 1)) p).map_source
      ((extChartAt_source (I := 𝓡∂ (n + 1)) p).symm ▸ hy), h⟩⟩
  have hlocal : ∀ p : M, ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ IsPreconnected (V ∩ U) := by
    intro p
    let φ := extChartAt (𝓡∂ (n + 1)) p
    have hnhds : φ.target ∈ 𝓝[range (𝓡∂ (n + 1))] (φ p) :=
      extChartAt_target_mem_nhdsWithin p
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
    let B₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
      Metric.ball (φ p) δ ∩ {z | 0 < z 0}
    let V : Set M := (chartAt (EuclideanHalfSpace (n + 1)) p).source ∩ φ ⁻¹' Metric.ball (φ p) δ
    have hV_open : IsOpen V := isOpen_extChartAt_preimage p Metric.isOpen_ball
    have hpV : p ∈ V := ⟨mem_chart_source _ p, Metric.mem_ball_self hδ_pos⟩
    have hproj : IsLinearMap ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp 0) :=
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    have hB₀_conv : Convex ℝ B₀ :=
      (convex_ball (φ p) δ).inter (convex_halfSpace_gt hproj 0)
    have hB₀_sub : B₀ ⊆ φ.target := fun z hz ↦
      hδ_sub ⟨hz.1, by
        rw [range_modelWithCornersEuclideanHalfSpace]
        exact le_of_lt (show 0 < z 0 from hz.2)⟩
    have him : φ.symm '' B₀ = V ∩ U := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hzt : z ∈ φ.target := hB₀_sub hz
        have hy_src : φ.symm z ∈ (chartAt (EuclideanHalfSpace (n + 1)) p).source := by
          have h := φ.map_target hzt
          rwa [extChartAt_source] at h
        refine ⟨⟨hy_src, ?_⟩, ?_⟩
        · simpa only [mem_preimage, φ.right_inv hzt] using hz.1
        · rw [hmem_int p (φ.symm z) hy_src, φ.right_inv hzt]
          exact hz.2
      · rintro ⟨⟨hy_src, hy_ball⟩, hy_int⟩
        have hy_ext : y ∈ φ.source := by rwa [extChartAt_source]
        refine ⟨φ y, ⟨hy_ball, (hmem_int p y hy_src).mp hy_int⟩, φ.left_inv hy_ext⟩
    refine ⟨V, hV_open, hpV, ?_⟩
    rw [← him]
    exact hB₀_conv.isPreconnected.image _ ((continuousOn_extChartAt_symm p).mono hB₀_sub)
  intro A B hA hB hU_sub hAU hBU
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  let UA : Set M := {p : M | ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ∩ U ⊆ A}
  let UB : Set M := {p : M | ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ∩ U ⊆ B}
  have hUA_open : IsOpen UA := isOpen_iff_mem_nhds.mpr fun p ⟨W, hW, hpW, hWA⟩ ↦
    Filter.mem_of_superset (hW.mem_nhds hpW) fun q hqW ↦ ⟨W, hW, hqW, hWA⟩
  have hUB_open : IsOpen UB := isOpen_iff_mem_nhds.mpr fun p ⟨W, hW, hpW, hWB⟩ ↦
    Filter.mem_of_superset (hW.mem_nhds hpW) fun q hqW ↦ ⟨W, hW, hqW, hWB⟩
  have hUA_ne : (univ ∩ UA).Nonempty := by
    obtain ⟨p, hpU, hpA⟩ := hAU
    exact ⟨p, mem_univ p, U ∩ A, hU_open.inter hA, ⟨hpU, hpA⟩, fun _ h ↦ h.1.2⟩
  have hUB_ne : (univ ∩ UB).Nonempty := by
    obtain ⟨p, hpU, hpB⟩ := hBU
    exact ⟨p, mem_univ p, U ∩ B, hU_open.inter hB, ⟨hpU, hpB⟩, fun _ h ↦ h.1.2⟩
  have hcov : (univ : Set M) ⊆ UA ∪ UB := fun p _ ↦ by
    obtain ⟨V, hV, hpV, hVU_conn⟩ := hlocal p
    by_cases hVA : (V ∩ U ∩ A).Nonempty
    · by_cases hVB : (V ∩ U ∩ B).Nonempty
      · obtain ⟨q, ⟨-, hqU⟩, hqA, hqB⟩ := hVU_conn A B hA hB (fun _ h ↦ hU_sub h.2) hVA hVB
        have hmem : q ∈ U ∩ (A ∩ B) := ⟨hqU, hqA, hqB⟩
        rw [hdisj] at hmem
        exact hmem.elim
      · rw [Set.not_nonempty_iff_eq_empty] at hVB
        refine Or.inl ⟨V, hV, hpV, fun q hq ↦ (hU_sub hq.2).resolve_right fun hqB ↦ ?_⟩
        have hmem : q ∈ V ∩ U ∩ B := ⟨hq, hqB⟩
        rw [hVB] at hmem
        exact hmem
    · rw [Set.not_nonempty_iff_eq_empty] at hVA
      refine Or.inr ⟨V, hV, hpV, fun q hq ↦ (hU_sub hq.2).resolve_left fun hqA ↦ ?_⟩
      have hmem : q ∈ V ∩ U ∩ A := ⟨hq, hqA⟩
      rw [hVA] at hmem
      exact hmem
  obtain ⟨p, -, ⟨W₁, hW₁, hp₁, hW₁A⟩, ⟨W₂, hW₂, hp₂, hW₂B⟩⟩ :=
    isPreconnected_univ UA UB hUA_open hUB_open hcov hUA_ne hUB_ne
  obtain ⟨q, hqW, hqU⟩ := hU_dense.inter_open_nonempty (W₁ ∩ W₂) (hW₁.inter hW₂) ⟨p, hp₁, hp₂⟩
  have hmem : q ∈ U ∩ (A ∩ B) := ⟨hqU, hW₁A ⟨hqW.1, hqU⟩, hW₂B ⟨hqW.2, hqU⟩⟩
  rw [hdisj] at hmem
  exact hmem

/-- The interior open submanifold of a nonempty connected `C^r` (`r ≠ 0`) manifold modelled on
`𝓡∂ (n + 1)` is connected. -/
theorem connectedSpace_interiorOpens_euclideanHalfSpace {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {r : ℕ∞ω} [IsManifold (𝓡∂ (n + 1)) r M]
    (hr : r ≠ 0) [ConnectedSpace M] [Nonempty M] :
    ConnectedSpace ((𝓡∂ (n + 1)).interiorOpens M hr) := by
  refine isConnected_iff_connectedSpace.mp ⟨?_, isPreconnected_interior_euclideanHalfSpace hr⟩
  exact ((𝓡∂ (n + 1)).dense_interior M hr).nonempty

/-- The restricted `C^∞` Riemannian metric on the interior open submanifold of a smooth
Riemannian manifold with boundary. -/
@[expose] def interiorRiemannianMetric {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] :
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : (𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0) ↦
        TangentSpace (𝓡∂ (n + 1)) x) :=
  contMDiffRiemannianMetricOpen (I := 𝓡∂ (n + 1)) (n := ∞)
    ((𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0))

/-- Unfolding identity for `interiorRiemannianMetric`. -/
theorem interiorRiemannianMetric_def {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] :
    interiorRiemannianMetric (n := n) (M := M) =
      contMDiffRiemannianMetricOpen (I := 𝓡∂ (n + 1)) (n := ∞)
        ((𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0)) := rfl

/-- The inner product of `interiorRiemannianMetric` agrees with the ambient inner product under
the canonical open-submanifold tangent-space identification. -/
@[simp, grind =]
theorem interiorRiemannianMetric_inner {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    (x : (𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0))
    (v w : TangentSpace (𝓡∂ (n + 1)) x) :
    (interiorRiemannianMetric (n := n) (M := M)).inner x v w =
      inner ℝ (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x v)
        (tangentSpaceOpenEquiv (I := 𝓡∂ (n + 1)) x w) :=
  contMDiffRiemannianMetricOpen_inner
    ((𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0)) x v w

/-- The inclusion of any open subset `U : Opens M` into `M` is an open topological embedding. -/
private theorem isOpenEmbedding_subtypeVal_opens {M : Type*} [TopologicalSpace M] (U : Opens M) :
    IsOpenEmbedding (Subtype.val : U → M) :=
  U.isOpen.isOpenEmbedding_subtypeVal

/-- With the restricted Riemannian metric, the inclusion `Subtype.val : U → M` of any open
submanifold `U : Opens M` is a `C^r` isometric embedding. -/
theorem isIsometricEmbedding_subtypeVal_opens {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : ℕ∞ω} [IsManifold I r M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (U : Opens M) :
    IsIsometricEmbedding I I r (Subtype.val : U → M) := by
  rw [isIsometricEmbedding_iff]
  refine ⟨IsSmoothEmbedding.of_opens U, fun x v w ↦ ?_⟩
  rw [Manifold.mfderiv_subtype_val x]
  exact (TauCeti.Manifold.inner_tangentSpace_open U x v w).symm

/-- **Interior open submanifold summary** (`\label{prop:mbm-boundary-splitting}` (a)): for any
smooth Riemannian manifold `M` with boundary modelled on `𝓡∂ (n + 1)`, its interior
`M^\circ = (𝓡∂ (n + 1)).interiorOpens M` is a smooth boundaryless Riemannian manifold (inheriting
`C^∞` metric regularity), and `Subtype.val : M^\circ → M` is a smooth isometric open embedding. -/
theorem interiorOpens_riemannian_properties {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] :
    let U := (𝓡∂ (n + 1)).interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0)
    BoundarylessManifold (𝓡∂ (n + 1)) U ∧
      IsManifold (𝓡∂ (n + 1)) ∞ U ∧
      IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
        (fun x : U ↦ TangentSpace (𝓡∂ (n + 1)) x) ∧
      IsOpenEmbedding (Subtype.val : U → M) ∧
      IsIsometricEmbedding (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (Subtype.val : U → M) ∧
      ∀ x y : U, riemannianEDist (𝓡∂ (n + 1)) (x : M) (y : M) ≤
        riemannianEDist (𝓡∂ (n + 1)) x y := by
  intro U
  exact ⟨(𝓡∂ (n + 1)).boundarylessManifold_interiorOpens M (by simp : (∞ : ℕ∞ω) ≠ 0),
    inferInstance, inferInstance, isOpenEmbedding_subtypeVal_opens U,
    isIsometricEmbedding_subtypeVal_opens U,
    fun x y ↦ U.riemannianEDist_le_riemannianEDist_subtype x y⟩

end InteriorTopologyAndMetric

/-! ### 2. Chart Gram positivity and smooth volume densities -/

section ChartGramPositivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The chart metric Gram matrix `chartGramMatrix α x` is symmetric at every point `x : M`. -/
theorem isSymm_chartGramMatrix [IsManifold I 1 M] (α x : M) :
    (chartGramMatrix (I := I) α x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, chartGramMatrix_apply]
  exact real_inner_comm _ _

/-- **Chart Gram positivity and density smoothness** (`\label{prop:mbm-boundary-splitting}` (b)):
in every preferred chart `α : M`, the metric Gram matrix is symmetric and strictly positive
definite on the chart domain, and the chart volume density `ρ_α = √(det G)` is strictly positive
and `C^k` whenever the manifold is `C^(k+1)` and the metric is `C^k`. -/
theorem chartGram_posDef_and_density_smooth {k : ℕ∞ω} [IsManifold I (k + 1) M] (α : M) :
    let _ : IsManifold I 1 M := IsManifold.of_le (n := k + 1) le_add_self
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)] →
    (∀ x ∈ (chartAt H α).source,
      (chartGramMatrix (I := I) α x).IsSymm ∧
      (chartGramMatrix (I := I) α x).PosDef ∧
      0 < (chartGramMatrix (I := I) α x).det ∧
      0 < TauCeti.chartVolumeDensity (I := I) α x) ∧
    ContMDiffOn I 𝓘(ℝ) k (TauCeti.chartVolumeDensity (I := I) α) (chartAt H α).source := by
  intro _ _
  have hbase : (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
    TangentBundle.trivializationAt_baseSet α
  refine ⟨fun x hx ↦ ?_, hbase ▸ TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := k) α⟩
  have hx' : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := hbase ▸ hx
  exact ⟨isSymm_chartGramMatrix α x, posDef_chartGramMatrix α hx',
    chartGramMatrix_det_pos α hx', TauCeti.chartVolumeDensity_pos α hx'⟩

end ChartGramPositivity

/-! ### 3. Boundary orthogonal splitting and isometric embedding of `∂M` -/

section BoundarySplitting

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

/-- The canonical boundary inclusion `boundaryInclusion : ∂M → M` is a `C^r` smooth embedding
for every `r ≠ 0`. -/
theorem isSmoothEmbedding_boundaryInclusion {r : ℕ∞ω}
    [IsManifold (𝓡∂ (n + 1)) r M] (hr : r ≠ 0) :
    let _ : IsManifold (𝓡∂ (n + 1)) 1 M :=
      IsManifold.of_le (ENat.one_le_iff_ne_zero_withTop.2 hr)
    IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) r (boundaryInclusion (n := n) (M := M)) :=
  TauCeti.isSmoothEmbedding_subtypeVal_boundary (n := n) (k := r) M

variable [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- With the canonical induced boundary metric `boundaryRiemannianMetric`, the boundary inclusion
`boundaryInclusion : ∂M → M` is a `C^r` isometric embedding for every nonzero `r ≤ ∞`. -/
theorem isIsometricEmbedding_boundaryInclusion {r : ℕ∞ω} (hr0 : r ≠ 0) (hr : r ≤ ∞) :
    let _ : IsManifold (𝓡∂ (n + 1)) r M := IsManifold.of_le (n := ∞) hr
    IsIsometricEmbedding (𝓡 n) (𝓡∂ (n + 1)) r (boundaryInclusion (n := n) (M := M)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) r M := IsManifold.of_le (n := ∞) hr
  exact isIsometricEmbedding_iff_isIsometricImmersion_and_isEmbedding.mpr
    ⟨isIsometricImmersion_boundaryInclusion hr0 hr, IsEmbedding.subtypeVal⟩

/-- At every boundary point `x ∈ ∂M`, the differential image `dι_{∂, x}(T_x ∂M)` equals the
orthogonal complement `(ℝ ∙ unitOutwardNormal hx)ᗮ`. -/
theorem tangentSpace_boundary_range_eq_orthogonal {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    LinearMap.range
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (boundaryInclusion (n := n) (M := M)) ⟨x, hx⟩).toLinearMap =
      (Submodule.span ℝ {unitOutwardNormal hx})ᗮ := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hle : LinearMap.range
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (boundaryInclusion (n := n) (M := M)) ⟨x, hx⟩).toLinearMap ≤
      (Submodule.span ℝ {unitOutwardNormal hx})ᗮ := by
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_unitOutwardNormal_boundaryTangent hx u
  have hinj : Function.Injective
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (boundaryInclusion (n := n) (M := M)) ⟨x, hx⟩).toLinearMap :=
    (isIsometricImmersion_boundaryInclusion (n := n) (M := M) (r := 1) one_ne_zero
      (by simp)).mfderiv_injective ⟨x, hx⟩
  have hfin : Module.finrank ℝ (LinearMap.range
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (boundaryInclusion (n := n) (M := M)) ⟨x, hx⟩).toLinearMap) =
      Module.finrank ℝ ↥(Submodule.span ℝ {unitOutwardNormal hx})ᗮ := by
    rw [LinearMap.finrank_range_of_inj hinj, TauCeti.finrank_tangentSpace,
      finrank_euclideanSpace_fin, finrank_orthogonal_unitOutwardNormal hx]
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

/-- **Boundary tangential–normal splitting** (`\label{prop:mbm-boundary-splitting}` (c)): at any
boundary point `x ∈ ∂M`, every `v ∈ T_x M` decomposes orthogonally as
`v = v^⊤ + ⟪v, ν_x⟫ ν_x` with `v^⊤ ∈ dι_{∂, x}(T_x ∂M) = (ℝ ∙ ν_x)ᗮ` and
`‖v‖² = ‖v^⊤‖² + ⟪v, ν_x⟫²`. -/
theorem tangentSpace_boundary_orthogonal_decomp {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (v : TangentSpace (𝓡∂ (n + 1)) x) :
    let ν := unitOutwardNormal hx
    let vT := v - inner ℝ v ν • ν
    v = vT + inner ℝ v ν • ν ∧
      vT ∈ LinearMap.range (mfderiv (𝓡 n) (𝓡∂ (n + 1))
        (boundaryInclusion (n := n) (M := M)) ⟨x, hx⟩).toLinearMap ∧
      inner ℝ vT ν = 0 ∧
      ‖v‖ ^ 2 = ‖vT‖ ^ 2 + (inner ℝ v ν) ^ 2 := by
  intro ν vT
  have horth : inner ℝ vT ν = 0 := by
    simp only [vT, ν, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_unitOutwardNormal hx, one_pow, mul_one, sub_self]
  have hvT_mem : vT ∈ LinearMap.range (mfderiv (𝓡 n) (𝓡∂ (n + 1))
      (boundaryInclusion (n := n) (M := M)) ⟨x, hx⟩).toLinearMap := by
    rw [tangentSpace_boundary_range_eq_orthogonal hx,
      Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact horth
  have hpyth : ‖v‖ ^ 2 = ‖vT‖ ^ 2 + (inner ℝ v ν) ^ 2 := by
    have hsum : v = vT + inner ℝ v ν • ν := by simp [vT]
    calc ‖v‖ ^ 2 = inner ℝ (vT + inner ℝ v ν • ν) (vT + inner ℝ v ν • ν) := by
          rw [← hsum, real_inner_self_eq_norm_sq]
      _ = inner ℝ vT vT + 2 * inner ℝ v ν * inner ℝ vT ν +
            (inner ℝ v ν) ^ 2 * inner ℝ ν ν := by
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
          rw [real_inner_comm ν vT]; ring
      _ = ‖vT‖ ^ 2 + (inner ℝ v ν) ^ 2 := by
          rw [real_inner_self_eq_norm_sq, horth, real_inner_self_eq_norm_sq,
            norm_unitOutwardNormal hx, one_pow, mul_zero, mul_one, add_zero]
  exact ⟨by simp [vT], hvT_mem, horth, hpyth⟩

end BoundarySplitting

/-! ### 4. Lie–Rinehart bridge, point derivations, and Koszul formula on `Γ(TM)` -/

section LieRinehartKoszul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- Canonical `C^∞(M, ℝ)`-linear isomorphism between smooth sections of the tangent Lie algebroid
`TauCeti.LieAlgebroid.tangent I M` and `C^∞` vector fields `Γ(TM)`. -/
@[expose] def tangentLieAlgebroidEquiv :
    (TauCeti.LieAlgebroid.tangent I M).Sections ≃ₗ[C^∞⟮I, M; ℝ⟯]
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  TauCeti.LieAlgebroid.sectionsEquiv (TauCeti.LieAlgebroid.tangent I M)

/-- Unfolding identity for `tangentLieAlgebroidEquiv`. -/
theorem tangentLieAlgebroidEquiv_def :
    tangentLieAlgebroidEquiv I M =
      TauCeti.LieAlgebroid.sectionsEquiv (TauCeti.LieAlgebroid.tangent I M) := rfl

/-- Evaluating the Lie–Rinehart action `⁅s, f⁆` on a smooth function `f` yields directional
differentiation `df(s)` (`mvfderiv I f x (s x)`). -/
theorem tangentLieAlgebroid_anchorDeriv_eq [T2Space M]
    (s : (TauCeti.LieAlgebroid.tangent I M).Sections) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    ⁅s, f⁆ x = mvfderiv I f x ((tangentLieAlgebroidEquiv I M s) x) := by
  rw [TauCeti.LieAlgebroid.Sections.lie_apply, TauCeti.LieAlgebroid.tangent_anchor_apply,
    tangentLieAlgebroidEquiv_def]

/-- Under `tangentLieAlgebroidEquiv`, the Lie–Rinehart bracket on `(tangent I M).Sections`
coincides with the smooth vector field Lie bracket `VectorField.mlieBracket`. -/
@[simp, grind =]
theorem tangentLieAlgebroid_bracket_eq
    (s t : (TauCeti.LieAlgebroid.tangent I M).Sections) (x : M) :
    tangentLieAlgebroidEquiv I M ⁅s, t⁆ x =
      VectorField.mlieBracket I (tangentLieAlgebroidEquiv I M s)
        (tangentLieAlgebroidEquiv I M t) x := by
  rw [tangentLieAlgebroidEquiv_def, TauCeti.LieAlgebroid.sectionsEquiv_lie,
    TauCeti.LieAlgebroid.tangent_bracket_apply]

/-- Point-derivation compatibility (`\label{thm:mbm-lie-rinehart-koszul}` (b)): for every `x : M`,
the point derivation associated to `(tangentLieAlgebroidEquiv I M s) x` evaluates `f : C^∞(M, ℝ)`
to `mvfderiv I f x (s x) = ⁅s, f⁆ x`. -/
theorem tangentToPointDerivation_sections_eq [T2Space M]
    (s : (TauCeti.LieAlgebroid.tangent I M).Sections) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    tangentToPointDerivation (I := I) x ((tangentLieAlgebroidEquiv I M s) x) f =
      mvfderiv I f x ((tangentLieAlgebroidEquiv I M s) x) ∧
    tangentToPointDerivation (I := I) x ((tangentLieAlgebroidEquiv I M s) x) f = ⁅s, f⁆ x := by
  rw [tangentToPointDerivation_apply, tangentLieAlgebroid_anchorDeriv_eq]
  exact ⟨rfl, rfl⟩

/-- Canonical `LieRinehartAlgebra ℝ C^∞⟮I, M; ℝ⟯` instance on the smooth sections of the
tangent Lie algebroid. -/
theorem lieRinehartAlgebra_tangentLieAlgebroid [T2Space M] :
    LieRinehartAlgebra ℝ C^∞⟮I, M; ℝ⟯ (TauCeti.LieAlgebroid.tangent I M).Sections :=
  inferInstance

section Koszul

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise Riemannian inner product `y ↦ ⟪Y y, Z y⟫` of two `C^∞` vector fields, packaged as
a `C^∞` scalar function `C^∞⟮I, M; ℝ⟯`. -/
@[expose] def innerContMDiffMap (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun y ↦ inner ℝ (Y y) (Z y),
    ContMDiff.inner_bundle (IB := I) (n := ∞) (F := E) (E := fun x : M ↦ TangentSpace I x)
      (b := id) Y.contMDiff Z.contMDiff⟩

omit [FiniteDimensional ℝ E] in
/-- Unfolding identity for `innerContMDiffMap`. -/
@[simp, grind =]
theorem innerContMDiffMap_apply (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    innerContMDiffMap (I := I) Y Z x = inner ℝ (Y x) (Z x) := rfl

/-- **Koszul formula in Lie–Rinehart form** (`\label{thm:mbm-lie-rinehart-koszul}` (c)): for all
`X, Y, Z : (TauCeti.LieAlgebroid.tangent I M).Sections`, `2 ⟪∇_X Y, Z⟫` equals the Koszul
combination expressed via the Lie–Rinehart action `⁅·, ·⁆` and Lie bracket `⁅·, ·⁆`. -/
theorem two_inner_leviCivitaConnection_sections_eq_koszul [T2Space M]
    (X Y Z : (TauCeti.LieAlgebroid.tangent I M).Sections) (x : M) :
    let e := tangentLieAlgebroidEquiv I M
    2 * inner ℝ (leviCivitaConnection I M (e Y) x (e X x)) (e Z x) =
      ⁅X, innerContMDiffMap (I := I) (e Y) (e Z)⁆ x +
      ⁅Y, innerContMDiffMap (I := I) (e Z) (e X)⁆ x -
      ⁅Z, innerContMDiffMap (I := I) (e X) (e Y)⁆ x +
      inner ℝ (e ⁅X, Y⁆ x) (e Z x) -
      inner ℝ (e ⁅Y, Z⁆ x) (e X x) +
      inner ℝ (e ⁅Z, X⁆ x) (e Y x) := by
  intro e
  dsimp only [e]
  have hX : MDiffAt (T% (tangentLieAlgebroidEquiv I M X : Π y, TangentSpace I y)) x :=
    ((tangentLieAlgebroidEquiv I M X).contMDiff.mdifferentiable (by simp)) x
  have hY : MDiffAt (T% (tangentLieAlgebroidEquiv I M Y : Π y, TangentSpace I y)) x :=
    ((tangentLieAlgebroidEquiv I M Y).contMDiff.mdifferentiable (by simp)) x
  have hZ : MDiffAt (T% (tangentLieAlgebroidEquiv I M Z : Π y, TangentSpace I y)) x :=
    ((tangentLieAlgebroidEquiv I M Z).contMDiff.mdifferentiable (by simp)) x
  have hK := two_inner_leviCivitaConnection_eq_koszul (I := I) (M := M) hX hY hZ
  rw [koszul_apply] at hK
  simp only [tangentLieAlgebroid_anchorDeriv_eq, tangentLieAlgebroid_bracket_eq]
  change 2 * inner ℝ (leviCivitaConnection I M (tangentLieAlgebroidEquiv I M Y) x
    (tangentLieAlgebroidEquiv I M X x)) (tangentLieAlgebroidEquiv I M Z x) = _
  rw [hK]
  have hswap : inner ℝ (VectorField.mlieBracket I (tangentLieAlgebroidEquiv I M X)
      (tangentLieAlgebroidEquiv I M Z) x) (tangentLieAlgebroidEquiv I M Y x) =
      -inner ℝ (VectorField.mlieBracket I (tangentLieAlgebroidEquiv I M Z)
        (tangentLieAlgebroidEquiv I M X) x) (tangentLieAlgebroidEquiv I M Y x) := by
    rw [VectorField.mlieBracket_swap_apply
        (V := (tangentLieAlgebroidEquiv I M X : Π y, TangentSpace I y))
        (W := (tangentLieAlgebroidEquiv I M Z : Π y, TangentSpace I y)),
      inner_neg_left]
  have hfn (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      ⇑(innerContMDiffMap (I := I) U V) = fun y ↦ inner ℝ (U y) (V y) := rfl
  rw [hswap, hfn, hfn, hfn]
  ring

/-- **Explicit Koszul formula on `Γ(TM)`** (`\label{thm:mbm-lie-rinehart-koszul}` (c)): for all
smooth vector fields `X, Y, Z : C^∞(M, TM)`,
`2 ⟪∇_X Y, Z⟫ = X ⟪Y, Z⟫ + Y ⟪Z, X⟫ - Z ⟪X, Y⟫ + ⟪[X, Y], Z⟫ - ⟪[Y, Z], X⟫ + ⟪[Z, X], Y⟫`. -/
theorem two_inner_leviCivitaConnection_eq_koszul_explicit
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    2 * inner ℝ (leviCivitaConnection I M Y x (X x)) (Z x) =
      mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x) +
      mvfderiv I (fun y ↦ inner ℝ (Z y) (X y)) x (Y x) -
      mvfderiv I (fun y ↦ inner ℝ (X y) (Y y)) x (Z x) +
      inner ℝ (VectorField.mlieBracket I X Y x) (Z x) -
      inner ℝ (VectorField.mlieBracket I Y Z x) (X x) +
      inner ℝ (VectorField.mlieBracket I Z X x) (Y x) := by
  have hK := two_inner_leviCivitaConnection_eq_koszul (I := I) (M := M)
    (X.contMDiff.mdifferentiable (by simp) x)
    (Y.contMDiff.mdifferentiable (by simp) x)
    (Z.contMDiff.mdifferentiable (by simp) x)
  rw [koszul_apply] at hK
  have hswap : inner ℝ (VectorField.mlieBracket I X Z x) (Y x) =
      -inner ℝ (VectorField.mlieBracket I Z X x) (Y x) := by
    rw [VectorField.mlieBracket_swap_apply (V := (X : Π y, TangentSpace I y))
      (W := (Z : Π y, TangentSpace I y)), inner_neg_left]
  rw [hK, hswap]
  ring

end Koszul

end LieRinehartKoszul

/-! ### 5. Boundaryless and with-boundary manifold witnesses (`S²` and `FlatClosedBall 2`) -/

section ManifoldWitnesses

private lemma instFactFinrankEuclideanSuccMBM (n : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] instFactFinrankEuclideanSuccMBM

private def mkFlatClosedBallPt {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : ‖x‖ ≤ 1) :
    FlatClosedBall n :=
  WithMetric.toWithMetric (flatClosedBallMetric n) ⟨x, mem_closedBall_zero_iff.mpr hx⟩

private lemma flatClosedBallVal_mkFlatClosedBallPt {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : ‖x‖ ≤ 1) :
    flatClosedBallVal n (mkFlatClosedBallPt x hx) = x :=
  flatClosedBallVal_toWithMetric n ⟨x, mem_closedBall_zero_iff.mpr hx⟩

private lemma mkFlatClosedBallPt_flatClosedBallVal {n : ℕ} (x : FlatClosedBall n) :
    mkFlatClosedBallPt (flatClosedBallVal n x) (norm_flatClosedBallVal_le n x) = x := by
  apply flatClosedBallVal_injective n
  exact flatClosedBallVal_mkFlatClosedBallPt (norm_flatClosedBallVal_le n x)

private lemma inner_boundary_flatClosedBall (n : ℕ)
    (y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))) (u w : TangentSpace (𝓡 n) y) :
    inner ℝ u w =
      inner ℝ (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val y u)
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val y w) :=
  inner_tangentSpace_boundary y u w

/-- **Canonical Riemannian isometry `S^n ≃ ∂(FlatClosedBall n)`**: the round unit `n`-sphere in
`ℝ^{n+1}` is globally isometric to the intrinsic boundary of `FlatClosedBall n` equipped with its
induced boundary metric. -/
def sphereRiemannianIsometryBoundaryFlatClosedBall (n : ℕ) :
    TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) where
  toFun x := ⟨mkFlatClosedBallPt x.1 (mem_sphere_zero_iff_norm.mp x.2).le,
    (mem_boundary_flatClosedBall_iff n _).mpr (by
      rw [flatClosedBallVal_mkFlatClosedBallPt]
      exact mem_sphere_zero_iff_norm.mp x.2)⟩
  invFun y := ⟨flatClosedBallVal n y.1,
    mem_sphere_zero_iff_norm.mpr ((mem_boundary_flatClosedBall_iff n y.1).mp y.2)⟩
  left_inv x := Subtype.ext (flatClosedBallVal_mkFlatClosedBallPt
    (mem_sphere_zero_iff_norm.mp x.2).le)
  right_inv y := Subtype.ext (mkFlatClosedBallPt_flatClosedBallVal y.1)
  contMDiff_toFun := by
    let _ : IsManifold (𝓡∂ (n + 1)) ∞ (FlatClosedBall n) := inferInstance
    apply (contMDiff_iff_comp_subtypeVal_boundary (n := n) (k := ∞)).mpr
    let φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      fun x ↦ ⟨x.1, sphere_subset_closedBall x.2⟩
    have hφ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ φ :=
      (contMDiff_iff_comp_subtypeVal_closedBall (n := n + 1)).mpr contMDiff_coe_sphere
    exact (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric n) (k := ∞)).comp hφ
  contMDiff_invFun := by
    apply ContMDiff.codRestrict_sphere
    exact (contMDiff_flatClosedBallVal n).comp
      (contMDiff_boundaryInclusion (n := n) (M := FlatClosedBall n) (r := ∞) (by simp))
  inner_mfderiv' x v w := by
    let Φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :=
      fun z ↦ ⟨mkFlatClosedBallPt z.1 (mem_sphere_zero_iff_norm.mp z.2).le,
        (mem_boundary_flatClosedBall_iff n _).mpr (by
          rw [flatClosedBallVal_mkFlatClosedBallPt]
          exact mem_sphere_zero_iff_norm.mp z.2)⟩
    have hΦ_md : MDifferentiableAt (𝓡 n) (𝓡 n) Φ x := by
      let φ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
        fun z ↦ ⟨z.1, sphere_subset_closedBall z.2⟩
      have hφ : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ φ :=
        (contMDiff_iff_comp_subtypeVal_closedBall (n := n + 1)).mpr contMDiff_coe_sphere
      have hsub : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ (Subtype.val ∘ Φ) :=
        (WithMetric.contMDiff_toWithMetric (g := flatClosedBallMetric n) (k := ∞)).comp hφ
      exact ((contMDiff_iff_comp_subtypeVal_boundary (n := n) (k := ∞)).mpr hsub
        |>.mdifferentiable (by simp)) x
    have hinc_md : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1))
        (Subtype.val : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) → FlatClosedBall n) (Φ x) :=
      ((contMDiff_boundaryInclusion (n := n) (M := FlatClosedBall n) (r := ∞)
        (by simp)).mdifferentiable (by simp)) (Φ x)
    have hval_md : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        (flatClosedBallVal n) (Φ x).1 :=
      ((contMDiff_flatClosedBallVal n (k := ∞)).mdifferentiable (by simp)) (Φ x).1
    have hcomp_eq : flatClosedBallVal n ∘
        ((Subtype.val : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) → FlatClosedBall n) ∘ Φ) =
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
          EuclideanSpace ℝ (Fin (n + 1))) := by
      ext z i
      simp only [Function.comp_apply, Φ]
      rw [flatClosedBallVal_mkFlatClosedBallPt]
    have hmf_eq (u : TangentSpace (𝓡 n) x) :
        mvfderiv (𝓡∂ (n + 1)) (flatClosedBallVal n) (Φ x).1
            (mfderiv (𝓡 n) (𝓡∂ (n + 1))
              (Subtype.val : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) → FlatClosedBall n) (Φ x)
              (mfderiv (𝓡 n) (𝓡 n) Φ x u)) =
          mvfderiv (𝓡 n) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x u := by
      have h1 := mfderiv_comp (Φ x) hval_md hinc_md
      have h2 := mfderiv_comp x (hval_md.comp (Φ x) hinc_md) hΦ_md
      rw [h1] at h2
      have h3 := congrArg (fun L ↦ L u) h2.symm
      simp only [ContinuousLinearMap.comp_apply] at h3
      change mvfderiv (𝓡∂ (n + 1)) (flatClosedBallVal n) (Φ x).1 _ =
        mvfderiv (𝓡 n) (flatClosedBallVal n ∘
          ((Subtype.val : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) → FlatClosedBall n) ∘ Φ))
          x u at h3
      rw [hcomp_eq] at h3
      exact h3
    change inner ℝ (mfderiv (𝓡 n) (𝓡 n) Φ x v) (mfderiv (𝓡 n) (𝓡 n) Φ x w) = inner ℝ v w
    rw [inner_boundary_flatClosedBall n (Φ x),
      ← (isLocalRiemannianIsometry_flatClosedBallVal n).inner_mfderiv (Φ x).1,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace]
    change inner ℝ
        (mvfderiv (𝓡∂ (n + 1)) (flatClosedBallVal n) (Φ x).1
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) → FlatClosedBall n) (Φ x)
            (mfderiv (𝓡 n) (𝓡 n) Φ x v)))
        (mvfderiv (𝓡∂ (n + 1)) (flatClosedBallVal n) (Φ x).1
          (mfderiv (𝓡 n) (𝓡∂ (n + 1))
            (Subtype.val : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) → FlatClosedBall n) (Φ x)
            (mfderiv (𝓡 n) (𝓡 n) Φ x w))) = inner ℝ v w
    rw [hmf_eq v, hmf_eq w, TauCeti.inner_tangentSpace_sphere]

/-- Evaluating `sphereRiemannianIsometryBoundaryFlatClosedBall n` preserves ambient coordinates. -/
@[simp]
theorem flatClosedBallVal_sphereRiemannianIsometryBoundaryFlatClosedBall (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    flatClosedBallVal n (sphereRiemannianIsometryBoundaryFlatClosedBall n x).1 = x.1 :=
  flatClosedBallVal_mkFlatClosedBallPt (mem_sphere_zero_iff_norm.mp x.2).le

/-- Evaluating the inverse of `sphereRiemannianIsometryBoundaryFlatClosedBall n` recovers
`flatClosedBallVal n`. -/
@[simp]
theorem coe_sphereRiemannianIsometryBoundaryFlatClosedBall_symm (n : ℕ)
    (y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))) :
    ((sphereRiemannianIsometryBoundaryFlatClosedBall n).symm y : EuclideanSpace ℝ (Fin (n + 1))) =
      flatClosedBallVal n y.1 := by
  have h := congrArg (fun z : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) ↦
      flatClosedBallVal n z.1)
    ((sphereRiemannianIsometryBoundaryFlatClosedBall n).toDiffeomorph.apply_symm_apply y)
  rw [TauCeti.RiemannianIsometry.coe_symm]
  simpa only [TauCeti.RiemannianIsometry.coe_toDiffeomorph,
    flatClosedBallVal_sphereRiemannianIsometryBoundaryFlatClosedBall] using h

/-- Total Riemannian volume of `∂(FlatClosedBall n)` equals total volume of the round `n`-sphere. -/
theorem riemannianTotalVolume_boundary_flatClosedBall_eq_sphere (n : ℕ) :
    TauCeti.riemannianTotalVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) =
      TauCeti.riemannianTotalVolume (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (sphereRiemannianIsometryBoundaryFlatClosedBall n).riemannianTotalVolume_eq.symm

/-- **Boundaryless witness**: the unit `2`-sphere `S² ⊂ ℝ³` is a compact, connected, boundaryless
`2`-dimensional smooth Riemannian manifold of strictly positive total Riemannian volume. -/
theorem sphereTwo_boundaryless_compact_connected_posVolume :
    BoundarylessManifold (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      0 < TauCeti.riemannianTotalVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hcomp : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hconn : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_sphere 2
  exact ⟨inferInstance, hcomp, hconn, TauCeti.riemannianTotalVolume_pos⟩

/-- **With-boundary witness**: `FlatClosedBall 2` is a compact, connected `3`-dimensional smooth
Riemannian manifold with nonempty boundary `∂B³`, outward unit normal `ν(x) = x` in ambient
coordinates, and induced boundary manifold globally Riemannian-isometric to the round unit
`2`-sphere `S²`. -/
theorem flatClosedBallTwo_boundary_witness :
    CompactSpace (FlatClosedBall 2) ∧
      ConnectedSpace (FlatClosedBall 2) ∧
      ((𝓡∂ 3).boundary (FlatClosedBall 2)).Nonempty ∧
      (∀ (x : FlatClosedBall 2) (hx : x ∈ (𝓡∂ 3).boundary (FlatClosedBall 2)),
        NormedSpace.fromTangentSpace (flatClosedBallVal 2 x)
          (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (flatClosedBallVal 2) x
            (unitOutwardNormal hx)) = flatClosedBallVal 2 x) ∧
      Nonempty (TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ↥((𝓡∂ 3).boundary (FlatClosedBall 2))) :=
  ⟨inferInstance, inferInstance, boundary_flatClosedBall_nonempty 2,
    fun _ hx ↦ fromTangentSpace_mfderiv_flatClosedBallVal_unitOutwardNormal hx,
    ⟨sphereRiemannianIsometryBoundaryFlatClosedBall 2⟩⟩

end ManifoldWitnesses

end RiemannianGeometry

end
