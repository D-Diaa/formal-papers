/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.HomologyCobordism
public import TauCeti.Geometry.Manifold.Instances.HalfSpace
public import TauCeti.Topology.Homotopy.HomotopyEquiv

import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Topological $h$-cobordisms

Let `J : ModelWithCorners ℝ F G` be a model with corners and let `W` be a compact Hausdorff
topological manifold modelled on `J`. Two continuous maps `ι₀ : C(M, W)` and `ι₁ : C(N, W)`
exhibit `W` as a **topological $h$-cobordism** between `M` and `N`
(`PaperLib.Topology.Manifold.IsTopologicalHCobordism J ι₀ ι₁`) when `ι₀` and `ι₁` are closed
topological embeddings with disjoint images covering the manifold boundary `J.boundary W`, and
each of `ι₀` and `ι₁` is the forward map of a homotopy equivalence into `W`. Two topological
spaces `M` and `N` are **topologically $h$-cobordant in dimension `n`**
(`PaperLib.Topology.Manifold.AreTopologicallyHCobordant n M N`) when they admit a topological
$h$-cobordism modelled on the product half-space model
`TauCeti.modelWithCornersHalfSpace (EuclideanSpace ℝ (Fin n))`.

This module develops the foundational API for topological $h$-cobordisms, mirroring
`TauCeti.IsHomologyCobordism`:

* Interior and frontier characterization of `TauCeti.modelWithCornersHalfSpace`, yielding an
  explicit height-zero criterion for membership in its manifold boundary.
* Symmetry (`IsTopologicalHCobordism.symm`, `AreTopologicallyHCobordant.symm`), homeomorphism
  reparametrization (`IsTopologicalHCobordism.comp_homeomorph_left`,
  `IsTopologicalHCobordism.comp_homeomorph_right`), and induced homotopy equivalences between the
  ends (`IsTopologicalHCobordism.homotopyEquiv`,
  `AreTopologicallyHCobordant.nonempty_homotopyEquiv`).
* Topological consequences of closed boundary embeddings: compactness and Hausdorffness of `M`, `N`,
  and `J.boundary W`, closedness of the boundary components and of `J.boundary W`, clopenness of
  each component inside `J.boundary W`, and the boundary sum homeomorphism `M ⊕ N ≃ₜ J.boundary W`
  (`IsTopologicalHCobordism.boundaryHomeomorph`).
* Invariance of connectedness under homotopy equivalence and topological $h$-cobordism
  (`PaperLib.ContinuousMap.HomotopyEquiv.connectedSpace_iff`,
  `IsTopologicalHCobordism.connectedSpace_left_iff`,
  `IsTopologicalHCobordism.connectedSpace_iff`).
* Induced singular homology isomorphisms `H_k(M; R) ≅ H_k(N; R)`
  (`IsTopologicalHCobordism.singularHomologyIso`) and the bridge to
  `TauCeti.IsHomologyCobordism` when the boundary inclusions are smooth embeddings
  (`IsTopologicalHCobordism.isHomologyCobordism`).
* The explicit half-space cylinder `M × [0, 1]` over any compact Hausdorff boundaryless
  topological `n`-manifold (`AreTopologicallyHCobordant.refl`,
  `AreTopologicallyHCobordant.of_homeomorph`).
* Concrete positive and negative non-vacuity and sharpness witnesses (`Circle` vs `Circle`,
  `Circle` vs `Bool × Circle`, `S²` vs `Circle × Circle`, and `EuclideanSpace ℝ (Fin n)` vs
  `PUnit` for `1 ≤ n`).

## Main declarations

* `PaperLib.Topology.Manifold.interior_range_modelWithCornersHalfSpace`,
  `PaperLib.Topology.Manifold.frontier_range_modelWithCornersHalfSpace`
* `PaperLib.Topology.Manifold.isBoundaryPoint_modelWithCornersHalfSpace_iff`
* `PaperLib.Topology.Manifold.IsTopologicalHCobordism`
* `PaperLib.Topology.Manifold.AreTopologicallyHCobordant`
* `PaperLib.Topology.Manifold.IsTopologicalHCobordism.symm`,
  `PaperLib.Topology.Manifold.AreTopologicallyHCobordant.symm`
* `PaperLib.Topology.Manifold.IsTopologicalHCobordism.compactSpace_left`,
  `PaperLib.Topology.Manifold.IsTopologicalHCobordism.compactSpace_right`,
  `PaperLib.Topology.Manifold.IsTopologicalHCobordism.t2Space_left`,
  `PaperLib.Topology.Manifold.IsTopologicalHCobordism.t2Space_right`,
  `PaperLib.Topology.Manifold.IsTopologicalHCobordism.isClosed_boundary`,
  `PaperLib.Topology.Manifold.IsTopologicalHCobordism.compactSpace_boundary`,
  `PaperLib.Topology.Manifold.IsTopologicalHCobordism.isClopen_preimage_range_left`,
  `PaperLib.Topology.Manifold.IsTopologicalHCobordism.isClopen_preimage_range_right`,
  `PaperLib.Topology.Manifold.IsTopologicalHCobordism.boundaryHomeomorph`
* `PaperLib.Topology.Manifold.IsTopologicalHCobordism.homotopyEquiv`,
  `PaperLib.Topology.Manifold.AreTopologicallyHCobordant.nonempty_homotopyEquiv`
* `PaperLib.Topology.Manifold.IsTopologicalHCobordism.connectedSpace_left_iff`,
  `PaperLib.Topology.Manifold.IsTopologicalHCobordism.connectedSpace_iff`
* `PaperLib.Topology.Manifold.IsTopologicalHCobordism.singularHomologyIso`,
  `PaperLib.Topology.Manifold.IsTopologicalHCobordism.isHomologyCobordism`
* `PaperLib.Topology.Manifold.AreTopologicallyHCobordant.refl`,
  `PaperLib.Topology.Manifold.AreTopologicallyHCobordant.of_homeomorph`
* `PaperLib.Topology.Manifold.areTopologicallyHCobordant_circle_self`,
  `PaperLib.Topology.Manifold.not_areTopologicallyHCobordant_circle_boolProdCircle`,
  `PaperLib.Topology.Manifold.not_areTopologicallyHCobordant_sphereTwo_torus`,
  `PaperLib.Topology.Manifold.not_areTopologicallyHCobordant_euclideanSpace_punit`
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Manifold Set Topology
open scoped ContinuousMap Manifold ContDiff unitInterval

universe u

namespace PaperLib.ContinuousMap.HomotopyEquiv

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Connectedness is a homotopy invariant.** A space homotopy equivalent to a connected space is
connected. -/
theorem connectedSpace [ConnectedSpace X] (e : X ≃ₕ Y) : ConnectedSpace Y := by
  have hne : Nonempty Y := (ConnectedSpace.toNonempty (α := X)).map e.toFun
  have hpreY : PreconnectedSpace Y := by
    refine ⟨(isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).2 ?_⟩
    intro s t hs ht hst hdisj
    obtain ⟨H⟩ := e.right_inv
    have hsubX : (univ : Set X) ⊆ e.toFun ⁻¹' s ∪ e.toFun ⁻¹' t := fun x _ ↦ by
      simpa using hst (mem_univ (e.toFun x))
    have hX := (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).1
      (isPreconnected_univ (α := X)) (e.toFun ⁻¹' s) (e.toFun ⁻¹' t)
      (hs.preimage e.toFun.continuous) (ht.preimage e.toFun.continuous) hsubX
      (hdisj.preimage e.toFun)
    have hmem : ∀ y : Y,
        (e.toFun (e.invFun y) ∈ s → y ∈ s) ∧ (e.toFun (e.invFun y) ∈ t → y ∈ t) := fun y ↦ by
      have hγ : Continuous (fun u : I ↦ H (u, y)) :=
        H.continuous.comp (continuous_id.prodMk continuous_const)
      have hsubI : (univ : Set I) ⊆ (fun u : I ↦ H (u, y)) ⁻¹' s ∪
          (fun u : I ↦ H (u, y)) ⁻¹' t := fun u _ ↦ by
        simpa using hst (mem_univ (H (u, y)))
      rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).1
          (isPreconnected_univ (α := I))
          ((fun u : I ↦ H (u, y)) ⁻¹' s) ((fun u : I ↦ H (u, y)) ⁻¹' t)
          (hs.preimage hγ) (ht.preimage hγ) hsubI (hdisj.preimage _) with hIs | hIt
      · constructor
        · intro _
          have := hIs (mem_univ (1 : I))
          simpa [H.apply_one] using this
        · intro h0t
          have h0s : e.toFun (e.invFun y) ∈ s := by
            have := hIs (mem_univ (0 : I))
            simpa [H.apply_zero] using this
          exact False.elim (Set.disjoint_left.mp hdisj h0s h0t)
      · constructor
        · intro h0s
          have h0t : e.toFun (e.invFun y) ∈ t := by
            have := hIt (mem_univ (0 : I))
            simpa [H.apply_zero] using this
          exact False.elim (Set.disjoint_left.mp hdisj h0s h0t)
        · intro _
          have := hIt (mem_univ (1 : I))
          simpa [H.apply_one] using this
    rcases hX with hXs | hXt
    · left
      exact fun y _ ↦ (hmem y).1 (hXs (mem_univ (e.invFun y)))
    · right
      exact fun y _ ↦ (hmem y).2 (hXt (mem_univ (e.invFun y)))
  exact { toPreconnectedSpace := hpreY, toNonempty := hne }

/-- Two homotopy equivalent spaces are connected if and only if each other is. -/
theorem connectedSpace_iff (e : X ≃ₕ Y) : ConnectedSpace X ↔ ConnectedSpace Y :=
  ⟨fun _ ↦ connectedSpace e, fun _ ↦ connectedSpace e.symm⟩

end PaperLib.ContinuousMap.HomotopyEquiv

namespace PaperLib.Topology.Manifold

open TauCeti

/-! ### Interior and frontier of the product half-space model -/

section HalfSpaceFrontier

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interior of the range of `TauCeti.modelWithCornersHalfSpace E` is the open upper
half-space `{q : E × ℝ | 0 < q.2}`. -/
theorem interior_range_modelWithCornersHalfSpace :
    interior (range (modelWithCornersHalfSpace E)) = {q : E × ℝ | 0 < q.2} := by
  rw [range_modelWithCornersHalfSpace]
  apply Subset.antisymm
  · intro q hq
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
    obtain ⟨ε, hε, hball⟩ := hq
    rw [mem_ofPred_eq]
    by_contra hle
    have hq2 : q.2 ≤ 0 := le_of_not_gt hle
    have hmem : (q.1, q.2 - ε / 2) ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      have : |q.2 - ε / 2 - q.2| = ε / 2 := by
        rw [show q.2 - ε / 2 - q.2 = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hge : 0 ≤ q.2 - ε / 2 := hball hmem
    linarith
  · exact interior_maximal (fun _ hq ↦ le_of_lt (mem_ofPred_eq.mp hq))
      (isOpen_lt continuous_const continuous_snd)

/-- The frontier of the range of `TauCeti.modelWithCornersHalfSpace E` is the boundary hyperplane
`{q : E × ℝ | q.2 = 0}`. -/
theorem frontier_range_modelWithCornersHalfSpace :
    frontier (range (modelWithCornersHalfSpace E)) = {q : E × ℝ | q.2 = 0} := by
  rw [frontier, (modelWithCornersHalfSpace E).isClosed_range.closure_eq,
    interior_range_modelWithCornersHalfSpace, range_modelWithCornersHalfSpace]
  ext q
  simp only [mem_sdiff, mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- A point `w` of a charted space modelled on the half-space `{q : E × ℝ | 0 ≤ q.2}` is a boundary
point for `TauCeti.modelWithCornersHalfSpace E` if and only if the height coordinate of its
preferred chart value vanishes. -/
theorem isBoundaryPoint_modelWithCornersHalfSpace_iff {W : Type*} [TopologicalSpace W]
    [ChartedSpace {q : E × ℝ | 0 ≤ q.2} W] (w : W) :
    (modelWithCornersHalfSpace E).IsBoundaryPoint w ↔
      (chartAt {q : E × ℝ | 0 ≤ q.2} w w).1.2 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersHalfSpace, mem_ofPred_eq,
    extChartAt_coe, Function.comp_apply, modelWithCornersHalfSpace_apply]

/-- Membership in the boundary of a half-space charted space is characterized by vanishing height
coordinate in the preferred chart. -/
theorem mem_boundary_modelWithCornersHalfSpace_iff {W : Type*} [TopologicalSpace W]
    [ChartedSpace {q : E × ℝ | 0 ≤ q.2} W] (w : W) :
    w ∈ (modelWithCornersHalfSpace E).boundary W ↔
      (chartAt {q : E × ℝ | 0 ≤ q.2} w w).1.2 = 0 :=
  isBoundaryPoint_modelWithCornersHalfSpace_iff E w

end HalfSpaceFrontier

/-! ### Topological $h$-cobordisms -/

section Definition

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G)
  {M N W : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W]
  [ChartedSpace G W]

/-- Two continuous maps `ι₀ : C(M, W)` and `ι₁ : C(N, W)` exhibit `W` as a **topological
$h$-cobordism** between `M` and `N` (with respect to the model with corners `J`) when `W` is a
compact Hausdorff topological manifold modelled on `J`, `ι₀` and `ι₁` are closed topological
embeddings with disjoint images whose union is the manifold boundary `J.boundary W`, and both
`ι₀` and `ι₁` are the forward maps of homotopy equivalences into `W`. -/
structure IsTopologicalHCobordism (ι₀ : C(M, W)) (ι₁ : C(N, W)) : Prop where
  /-- A topological $h$-cobordism is compact. -/
  compactSpace : CompactSpace W
  /-- A topological $h$-cobordism is Hausdorff. -/
  t2Space : T2Space W
  /-- A topological $h$-cobordism is a topological ($C^0$) manifold modelled on `J`. -/
  isManifold : IsManifold J 0 W
  /-- The left boundary map is a closed topological embedding. -/
  isClosedEmbedding_left : Topology.IsClosedEmbedding ι₀
  /-- The right boundary map is a closed topological embedding. -/
  isClosedEmbedding_right : Topology.IsClosedEmbedding ι₁
  /-- The two boundary components have disjoint images. -/
  disjoint_range : Disjoint (range ι₀) (range ι₁)
  /-- The two boundary components cover the manifold boundary of `W`. -/
  range_union_range : range ι₀ ∪ range ι₁ = J.boundary W
  /-- The left boundary inclusion is a homotopy equivalence. -/
  isHomotopyEquiv_left : ∃ e : M ≃ₕ W, e.toFun = ι₀
  /-- The right boundary inclusion is a homotopy equivalence. -/
  isHomotopyEquiv_right : ∃ e : N ≃ₕ W, e.toFun = ι₁

end Definition

/-- Two topological spaces `M` and `N` in universe `u` are **topologically $h$-cobordant in
dimension `n`** when there exists a compact Hausdorff topological `(n + 1)`-manifold with boundary
`W : Type u` modelled on `TauCeti.modelWithCornersHalfSpace (EuclideanSpace ℝ (Fin n))` exhibiting
a topological $h$-cobordism between `M` and `N`. -/
def AreTopologicallyHCobordant (n : ℕ) (M N : Type u) [TopologicalSpace M]
    [TopologicalSpace N] : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W)
    (_ : ChartedSpace {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ q.2} W)
    (ι₀ : C(M, W)) (ι₁ : C(N, W)),
    IsTopologicalHCobordism (modelWithCornersHalfSpace (EuclideanSpace ℝ (Fin n))) ι₀ ι₁

/-- Definitional unfolding lemma for `PaperLib.Topology.Manifold.AreTopologicallyHCobordant`. -/
theorem areTopologicallyHCobordant_def (n : ℕ) (M N : Type u) [TopologicalSpace M]
    [TopologicalSpace N] :
    AreTopologicallyHCobordant n M N ↔
      ∃ (W : Type u) (_ : TopologicalSpace W)
        (_ : ChartedSpace {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ q.2} W)
        (ι₀ : C(M, W)) (ι₁ : C(N, W)),
        IsTopologicalHCobordism (modelWithCornersHalfSpace (EuclideanSpace ℝ (Fin n))) ι₀ ι₁ :=
  Iff.rfl

namespace IsTopologicalHCobordism

section General

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  {M N W : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W]
  [ChartedSpace G W] {ι₀ : C(M, W)} {ι₁ : C(N, W)}

/-- A topological $h$-cobordism from `M` to `N` is also a topological $h$-cobordism from `N` to
`M`. -/
theorem symm (h : IsTopologicalHCobordism J ι₀ ι₁) : IsTopologicalHCobordism J ι₁ ι₀ where
  compactSpace := h.compactSpace
  t2Space := h.t2Space
  isManifold := h.isManifold
  isClosedEmbedding_left := h.isClosedEmbedding_right
  isClosedEmbedding_right := h.isClosedEmbedding_left
  disjoint_range := h.disjoint_range.symm
  range_union_range := (union_comm _ _).trans h.range_union_range
  isHomotopyEquiv_left := h.isHomotopyEquiv_right
  isHomotopyEquiv_right := h.isHomotopyEquiv_left

/-- Reparametrizing the left boundary embedding by a homeomorphism preserves a topological
$h$-cobordism. -/
theorem comp_homeomorph_left {M' : Type*} [TopologicalSpace M']
    (h : IsTopologicalHCobordism J ι₀ ι₁) (f : M' ≃ₜ M) :
    IsTopologicalHCobordism J (ι₀.comp (f : C(M', M))) ι₁ where
  compactSpace := h.compactSpace
  t2Space := h.t2Space
  isManifold := h.isManifold
  isClosedEmbedding_left := h.isClosedEmbedding_left.comp f.isClosedEmbedding
  isClosedEmbedding_right := h.isClosedEmbedding_right
  disjoint_range := by
    simpa [ContinuousMap.coe_comp, Set.range_comp, f.surjective.range_eq] using h.disjoint_range
  range_union_range := by
    simpa [ContinuousMap.coe_comp, Set.range_comp, f.surjective.range_eq] using h.range_union_range
  isHomotopyEquiv_left := by
    obtain ⟨e, he⟩ := h.isHomotopyEquiv_left
    refine ⟨f.toHomotopyEquiv.trans e, ?_⟩
    ext x
    simp [he]
  isHomotopyEquiv_right := h.isHomotopyEquiv_right

/-- Reparametrizing the right boundary embedding by a homeomorphism preserves a topological
$h$-cobordism. -/
theorem comp_homeomorph_right {N' : Type*} [TopologicalSpace N']
    (h : IsTopologicalHCobordism J ι₀ ι₁) (f : N' ≃ₜ N) :
    IsTopologicalHCobordism J ι₀ (ι₁.comp (f : C(N', N))) :=
  (h.symm.comp_homeomorph_left f).symm

/-- The left boundary map of a topological $h$-cobordism is a topological embedding. -/
theorem isEmbedding_left (h : IsTopologicalHCobordism J ι₀ ι₁) : Topology.IsEmbedding ι₀ :=
  h.isClosedEmbedding_left.isEmbedding

/-- The right boundary map of a topological $h$-cobordism is a topological embedding. -/
theorem isEmbedding_right (h : IsTopologicalHCobordism J ι₀ ι₁) : Topology.IsEmbedding ι₁ :=
  h.isClosedEmbedding_right.isEmbedding

/-- The left boundary space of a topological $h$-cobordism is compact. -/
theorem compactSpace_left (h : IsTopologicalHCobordism J ι₀ ι₁) : CompactSpace M := by
  have := h.compactSpace
  exact h.isClosedEmbedding_left.compactSpace

/-- The right boundary space of a topological $h$-cobordism is compact. -/
theorem compactSpace_right (h : IsTopologicalHCobordism J ι₀ ι₁) : CompactSpace N :=
  h.symm.compactSpace_left

/-- The left boundary space of a topological $h$-cobordism is Hausdorff. -/
theorem t2Space_left (h : IsTopologicalHCobordism J ι₀ ι₁) : T2Space M := by
  have := h.t2Space
  exact h.isEmbedding_left.t2Space

/-- The right boundary space of a topological $h$-cobordism is Hausdorff. -/
theorem t2Space_right (h : IsTopologicalHCobordism J ι₀ ι₁) : T2Space N :=
  h.symm.t2Space_left

/-- The left boundary image is closed in `W`. -/
theorem isClosed_range_left (h : IsTopologicalHCobordism J ι₀ ι₁) : IsClosed (range ι₀) :=
  h.isClosedEmbedding_left.isClosed_range

/-- The right boundary image is closed in `W`. -/
theorem isClosed_range_right (h : IsTopologicalHCobordism J ι₀ ι₁) : IsClosed (range ι₁) :=
  h.isClosedEmbedding_right.isClosed_range

/-- The manifold boundary `J.boundary W` of a topological $h$-cobordism is closed in `W`. -/
theorem isClosed_boundary (h : IsTopologicalHCobordism J ι₀ ι₁) : IsClosed (J.boundary W) :=
  h.range_union_range ▸ h.isClosed_range_left.union h.isClosed_range_right

/-- The manifold boundary `J.boundary W` of a topological $h$-cobordism is compact. -/
theorem compactSpace_boundary (h : IsTopologicalHCobordism J ι₀ ι₁) :
    CompactSpace (J.boundary W) := by
  have := h.compactSpace
  exact isCompact_iff_compactSpace.mp h.isClosed_boundary.isCompact

/-- Inside `J.boundary W`, the preimage of `range ι₀` is clopen. -/
theorem isClopen_preimage_range_left (h : IsTopologicalHCobordism J ι₀ ι₁) :
    IsClopen ((Subtype.val : J.boundary W → W) ⁻¹' range ι₀) := by
  have hcompl :
      ((Subtype.val : J.boundary W → W) ⁻¹' range ι₀) =
        ((Subtype.val : J.boundary W → W) ⁻¹' range ι₁)ᶜ := by
    ext ⟨w, hw⟩
    rw [mem_compl_iff, mem_preimage, mem_preimage]
    rw [← h.range_union_range] at hw
    rcases hw with hw₀ | hw₁
    · exact ⟨fun _ h1 ↦ Set.disjoint_left.mp h.disjoint_range hw₀ h1, fun _ ↦ hw₀⟩
    · exact ⟨fun h0 ↦ False.elim (Set.disjoint_left.mp h.disjoint_range h0 hw₁),
        fun h1 ↦ False.elim (h1 hw₁)⟩
  refine ⟨h.isClosed_range_left.preimage continuous_subtype_val, ?_⟩
  rw [hcompl]
  exact (h.isClosed_range_right.preimage continuous_subtype_val).isOpen_compl

/-- Inside `J.boundary W`, the preimage of `range ι₁` is clopen. -/
theorem isClopen_preimage_range_right (h : IsTopologicalHCobordism J ι₀ ι₁) :
    IsClopen ((Subtype.val : J.boundary W → W) ⁻¹' range ι₁) :=
  h.symm.isClopen_preimage_range_left

/-- The boundary maps of a topological $h$-cobordism identify `M ⊕ N` homeomorphically with the
manifold boundary `J.boundary W`. -/
def boundaryHomeomorph (h : IsTopologicalHCobordism J ι₀ ι₁) : M ⊕ N ≃ₜ J.boundary W :=
  let f₀ : M → J.boundary W := fun x ↦
    ⟨ι₀ x, h.range_union_range ▸ Or.inl (mem_range_self x)⟩
  let f₁ : N → J.boundary W := fun y ↦
    ⟨ι₁ y, h.range_union_range ▸ Or.inr (mem_range_self y)⟩
  have hf₀ : Topology.IsClosedEmbedding f₀ :=
    Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal
      h.isClosedEmbedding_left
  have hf₁ : Topology.IsClosedEmbedding f₁ :=
    Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal
      h.isClosedEmbedding_right
  have hinj : Function.Injective (Sum.elim f₀ f₁) := by
    rintro (x₁ | y₁) (x₂ | y₂) hEq
    · exact congrArg Sum.inl (h.isEmbedding_left.injective (congrArg Subtype.val hEq))
    · exact False.elim (Set.disjoint_left.mp h.disjoint_range ⟨x₁, rfl⟩
        ⟨y₂, (congrArg Subtype.val hEq).symm⟩)
    · exact False.elim (Set.disjoint_left.mp h.disjoint_range ⟨x₂, rfl⟩
        ⟨y₁, congrArg Subtype.val hEq⟩)
    · exact congrArg Sum.inr (h.isEmbedding_right.injective (congrArg Subtype.val hEq))
  have hsurj : Function.Surjective (Sum.elim f₀ f₁) := by
    rintro ⟨w, hw⟩
    rw [← h.range_union_range] at hw
    rcases hw with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩
  (hf₀.sumElim hf₁ hinj).isEmbedding.toHomeomorphOfSurjective hsurj

/-- Evaluation of `PaperLib.Topology.Manifold.IsTopologicalHCobordism.boundaryHomeomorph` on the
left summand. -/
@[simp]
theorem boundaryHomeomorph_apply_inl (h : IsTopologicalHCobordism J ι₀ ι₁) (x : M) :
    (h.boundaryHomeomorph (Sum.inl x) : W) = ι₀ x := by
  rfl

/-- Evaluation of `PaperLib.Topology.Manifold.IsTopologicalHCobordism.boundaryHomeomorph` on the
right summand. -/
@[simp]
theorem boundaryHomeomorph_apply_inr (h : IsTopologicalHCobordism J ι₀ ι₁) (y : N) :
    (h.boundaryHomeomorph (Sum.inr y) : W) = ι₁ y := by
  rfl

/-- A topological $h$-cobordism between `M` and `N` yields a homotopy equivalence `M ≃ₕ N`. -/
def homotopyEquiv (h : IsTopologicalHCobordism J ι₀ ι₁) : M ≃ₕ N :=
  h.isHomotopyEquiv_left.choose.trans h.isHomotopyEquiv_right.choose.symm

/-- The left boundary `M` is connected if and only if the cobordism `W` is connected. -/
theorem connectedSpace_left_iff (h : IsTopologicalHCobordism J ι₀ ι₁) :
    ConnectedSpace M ↔ ConnectedSpace W :=
  PaperLib.ContinuousMap.HomotopyEquiv.connectedSpace_iff h.isHomotopyEquiv_left.choose

/-- The right boundary `N` is connected if and only if the cobordism `W` is connected. -/
theorem connectedSpace_right_iff (h : IsTopologicalHCobordism J ι₀ ι₁) :
    ConnectedSpace N ↔ ConnectedSpace W :=
  PaperLib.ContinuousMap.HomotopyEquiv.connectedSpace_iff h.isHomotopyEquiv_right.choose

/-- Two ends of a topological $h$-cobordism are connected if and only if each other is. -/
theorem connectedSpace_iff (h : IsTopologicalHCobordism J ι₀ ι₁) :
    ConnectedSpace M ↔ ConnectedSpace N :=
  PaperLib.ContinuousMap.HomotopyEquiv.connectedSpace_iff h.homotopyEquiv

end General

section Homology

variable (R : Type u) [Ring R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G}
  {M N W : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W]
  [ChartedSpace G W] {ι₀ : C(M, W)} {ι₁ : C(N, W)}

/-- The left boundary inclusion of a topological $h$-cobordism induces an isomorphism on singular
homology with coefficients in any ring `R`. -/
theorem isIso_singularHomology_left (h : IsTopologicalHCobordism J ι₀ ι₁) (k : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom ι₀)) := by
  obtain ⟨e, he⟩ := h.isHomotopyEquiv_left
  rw [← he, ← ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
  infer_instance

/-- The right boundary inclusion of a topological $h$-cobordism induces an isomorphism on singular
homology with coefficients in any ring `R`. -/
theorem isIso_singularHomology_right (h : IsTopologicalHCobordism J ι₀ ι₁) (k : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom ι₁)) :=
  h.symm.isIso_singularHomology_left R k

/-- A topological $h$-cobordism between `M` and `N` induces an isomorphism
`H_k(M; R) ≅ H_k(N; R)` on singular homology with coefficients in any ring `R`. -/
def singularHomologyIso (h : IsTopologicalHCobordism J ι₀ ι₁) (k : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj (TopCat.of M) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of N) :=
  have := h.isIso_singularHomology_left R k
  have := h.isIso_singularHomology_right R k
  asIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom ι₀)) ≪≫
    (asIso (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom ι₁))).symm

/-- Compatibility of the induced homology isomorphism with the two boundary inclusions. -/
@[reassoc (attr := simp)]
theorem singularHomologyIso_hom_comp (h : IsTopologicalHCobordism J ι₀ ι₁) (k : ℕ) :
    (h.singularHomologyIso R k).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ι₁) =
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).map
        (TopCat.ofHom ι₀) := by
  simp [singularHomologyIso]

/-- Reading a topological $h$-cobordism backwards inverts its induced singular homology
isomorphism. -/
@[simp]
theorem singularHomologyIso_symm (h : IsTopologicalHCobordism J ι₀ ι₁) (k : ℕ) :
    h.symm.singularHomologyIso R k = (h.singularHomologyIso R k).symm := by
  ext1
  simp [singularHomologyIso]

/-- **Bridge to smooth homology cobordisms.** If the boundary maps of a topological $h$-cobordism
are smooth embeddings of manifolds modelled on `K` into `W`, then they exhibit `W` as an
`R`-homology cobordism (`TauCeti.IsHomologyCobordism`) for every coefficient ring `R`. -/
theorem isHomologyCobordism {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {K : ModelWithCorners ℝ E H} {r : ℕ∞ω}
    [ChartedSpace H M] [ChartedSpace H N]
    {e₀ : SmoothEmbedding K J r M W} {e₁ : SmoothEmbedding K J r N W}
    (h : IsTopologicalHCobordism J e₀.toContinuousMap e₁.toContinuousMap) :
    IsHomologyCobordism R K J r e₀ e₁ where
  compactSpace := h.compactSpace
  disjoint_range := h.disjoint_range
  range_union_range := h.range_union_range
  isIso_left := h.isIso_singularHomology_left R
  isIso_right := h.isIso_singularHomology_right R

end Homology

end IsTopologicalHCobordism

namespace AreTopologicallyHCobordant

/-- Topological $h$-cobordance is symmetric. -/
theorem symm {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (h : AreTopologicallyHCobordant n M N) : AreTopologicallyHCobordant n N M := by
  obtain ⟨W, tW, cW, ι₀, ι₁, hW⟩ := h
  exact ⟨W, tW, cW, ι₁, ι₀, hW.symm⟩

/-- The left space in a topological $h$-cobordance is compact. -/
theorem compactSpace_left {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (h : AreTopologicallyHCobordant n M N) : CompactSpace M := by
  obtain ⟨_, _, _, _, _, hW⟩ := h
  exact hW.compactSpace_left

/-- The right space in a topological $h$-cobordance is compact. -/
theorem compactSpace_right {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (h : AreTopologicallyHCobordant n M N) : CompactSpace N := by
  obtain ⟨_, _, _, _, _, hW⟩ := h
  exact hW.compactSpace_right

/-- The left space in a topological $h$-cobordance is Hausdorff. -/
theorem t2Space_left {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (h : AreTopologicallyHCobordant n M N) : T2Space M := by
  obtain ⟨_, _, _, _, _, hW⟩ := h
  exact hW.t2Space_left

/-- The right space in a topological $h$-cobordance is Hausdorff. -/
theorem t2Space_right {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (h : AreTopologicallyHCobordant n M N) : T2Space N := by
  obtain ⟨_, _, _, _, _, hW⟩ := h
  exact hW.t2Space_right

/-- Topologically $h$-cobordant spaces are homotopy equivalent. -/
theorem nonempty_homotopyEquiv {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (h : AreTopologicallyHCobordant n M N) : Nonempty (M ≃ₕ N) := by
  obtain ⟨_, _, _, _, _, hW⟩ := h
  exact ⟨hW.homotopyEquiv⟩

/-- Topologically $h$-cobordant spaces are connected if and only if each other is. -/
theorem connectedSpace_iff {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (h : AreTopologicallyHCobordant n M N) : ConnectedSpace M ↔ ConnectedSpace N := by
  obtain ⟨_, _, _, _, _, hW⟩ := h
  exact hW.connectedSpace_iff

/-- Topologically $h$-cobordant spaces have isomorphic singular homology in every degree over any
coefficient ring `R`. -/
theorem nonempty_singularHomologyIso (R : Type u) [Ring R] {n : ℕ} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] (h : AreTopologicallyHCobordant n M N) (k : ℕ) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of M) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) k).obj (ModuleCat.of R R)).obj
        (TopCat.of N)) := by
  obtain ⟨_, _, _, _, _, hW⟩ := h
  exact ⟨hW.singularHomologyIso R k⟩

/-- Topological $h$-cobordance is invariant under homeomorphisms of the ends. -/
theorem of_homeomorph_congr {n : ℕ} {M M' N N' : Type u}
    [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']
    (h : AreTopologicallyHCobordant n M N) (f : M' ≃ₜ M) (g : N' ≃ₜ N) :
    AreTopologicallyHCobordant n M' N' := by
  obtain ⟨W, tW, cW, ι₀, ι₁, hW⟩ := h
  exact ⟨W, tW, cW, ι₀.comp (f : C(M', M)), ι₁.comp (g : C(N', N)),
    (hW.comp_homeomorph_left f).comp_homeomorph_right g⟩

end AreTopologicallyHCobordant

/-! ### The product cylinder $h$-cobordism -/

section Cylinder

private def halfSpaceBotChart {E : Type*} [NormedAddCommGroup E]
    {M : Type*} [TopologicalSpace M] (φ : OpenPartialHomeomorph M E) :
    OpenPartialHomeomorph (M × Icc (0 : ℝ) 1) {q : E × ℝ | 0 ≤ q.2} where
  toFun p := ⟨(φ p.1, (p.2 : ℝ)), p.2.2.1⟩
  invFun q := (φ.symm q.1.1, Set.projIcc (0 : ℝ) 1 zero_le_one q.1.2)
  source := φ.source ×ˢ {t : Icc (0 : ℝ) 1 | (t : ℝ) < 1}
  target := {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target ∧ q.1.2 < 1}
  map_source' p hp := ⟨φ.map_source hp.1, hp.2⟩
  map_target' q hq := by
    refine ⟨φ.map_target hq.1, ?_⟩
    have hmem : q.1.2 ∈ Icc (0 : ℝ) 1 := ⟨q.2, le_of_lt hq.2⟩
    have hcoe : (Set.projIcc (0 : ℝ) 1 zero_le_one q.1.2 : ℝ) = q.1.2 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
    change (Set.projIcc (0 : ℝ) 1 zero_le_one q.1.2 : ℝ) < 1
    rw [hcoe]
    exact hq.2
  left_inv' p hp := by
    refine Prod.ext (φ.left_inv hp.1) (Subtype.ext ?_)
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one p.2.2)
  right_inv' q hq := by
    refine Subtype.ext (Prod.ext (φ.right_inv hq.1) ?_)
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨q.2, le_of_lt hq.2⟩)
  open_source := φ.open_source.prod (isOpen_lt continuous_subtype_val continuous_const)
  open_target :=
    (φ.open_target.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
  continuousOn_toFun :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp
          ((φ.continuousOn.comp continuousOn_fst (fun _ (hp : _ ∈ φ.source ×ˢ _) ↦ hp.1)).prodMk
            (continuous_subtype_val.comp continuous_snd).continuousOn)) _
  continuousOn_invFun :=
    (φ.continuousOn_symm.comp (continuous_fst.comp continuous_subtype_val).continuousOn
      (fun _ (hq : _ ∈ {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target ∧ q.1.2 < 1}) ↦
        hq.1)).prodMk
      (continuous_projIcc.comp (continuous_snd.comp continuous_subtype_val)).continuousOn

private def halfSpaceTopChart {E : Type*} [NormedAddCommGroup E]
    {M : Type*} [TopologicalSpace M] (φ : OpenPartialHomeomorph M E) :
    OpenPartialHomeomorph (M × Icc (0 : ℝ) 1) {q : E × ℝ | 0 ≤ q.2} where
  toFun p := ⟨(φ p.1, 1 - (p.2 : ℝ)), sub_nonneg.mpr p.2.2.2⟩
  invFun q := (φ.symm q.1.1, Set.projIcc (0 : ℝ) 1 zero_le_one (1 - q.1.2))
  source := φ.source ×ˢ {t : Icc (0 : ℝ) 1 | 0 < (t : ℝ)}
  target := {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target ∧ q.1.2 < 1}
  map_source' p hp := ⟨φ.map_source hp.1, sub_lt_self 1 hp.2⟩
  map_target' q hq := by
    refine ⟨φ.map_target hq.1, ?_⟩
    have hq0 : 0 ≤ q.1.2 := q.2
    have hq1 : q.1.2 < 1 := hq.2
    have hmem : 1 - q.1.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hcoe : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - q.1.2) : ℝ) = 1 - q.1.2 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
    change 0 < (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - q.1.2) : ℝ)
    rw [hcoe]
    linarith
  left_inv' p hp := by
    refine Prod.ext (φ.left_inv hp.1) (Subtype.ext ?_)
    have hsub : 1 - (1 - (p.2 : ℝ)) = (p.2 : ℝ) := by ring
    change (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - (1 - (p.2 : ℝ))) : ℝ) = (p.2 : ℝ)
    rw [hsub]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one p.2.2)
  right_inv' q hq := by
    refine Subtype.ext (Prod.ext (φ.right_inv hq.1) ?_)
    have hq0 : 0 ≤ q.1.2 := q.2
    have hq1 : q.1.2 < 1 := hq.2
    have hmem : 1 - q.1.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hcoe : (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - q.1.2) : ℝ) = 1 - q.1.2 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
    change 1 - (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - q.1.2) : ℝ) = q.1.2
    rw [hcoe]
    ring
  open_source := φ.open_source.prod (isOpen_lt continuous_const continuous_subtype_val)
  open_target :=
    (φ.open_target.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
  continuousOn_toFun :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      Continuous.subtype_mk
        (continuousOn_iff_continuous_domRestrict.mp
          ((φ.continuousOn.comp continuousOn_fst (fun _ (hp : _ ∈ φ.source ×ˢ _) ↦ hp.1)).prodMk
            (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousOn)) _
  continuousOn_invFun :=
    (φ.continuousOn_symm.comp (continuous_fst.comp continuous_subtype_val).continuousOn
      (fun _ (hq : _ ∈ {q : {q : E × ℝ | 0 ≤ q.2} | q.1.1 ∈ φ.target ∧ q.1.2 < 1}) ↦
        hq.1)).prodMk
      (continuous_projIcc.comp
        (continuous_const.sub (continuous_snd.comp continuous_subtype_val))).continuousOn

/-- Half-space charted space structure on the cylinder `M × [0, 1]` over any charted space `M`
modelled on a real normed space `E`. -/
@[instance_reducible]
def cylinderHalfSpaceChartedSpace {E : Type*} [NormedAddCommGroup E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :
    ChartedSpace {q : E × ℝ | 0 ≤ q.2} (M × Icc (0 : ℝ) 1) where
  atlas :=
    (halfSpaceBotChart '' atlas E M) ∪ (halfSpaceTopChart '' atlas E M)
  chartAt p :=
    if (p.2 : ℝ) < 1 then halfSpaceBotChart (chartAt E p.1)
    else halfSpaceTopChart (chartAt E p.1)
  mem_chart_source p := by
    split_ifs with h
    · exact ⟨mem_chart_source E p.1, h⟩
    · refine ⟨mem_chart_source E p.1, ?_⟩
      have hge : 1 ≤ (p.2 : ℝ) := le_of_not_gt h
      change 0 < (p.2 : ℝ)
      linarith
  chart_mem_atlas p := by
    split_ifs
    · exact Or.inl ⟨chartAt E p.1, chart_mem_atlas E p.1, rfl⟩
    · exact Or.inr ⟨chartAt E p.1, chart_mem_atlas E p.1, rfl⟩

/-- **The product cylinder is a topological $h$-cobordism.** For any compact Hausdorff charted
space `M` modelled on a real normed space `E`, the cylinder `M × [0, 1]` equipped with
`PaperLib.Topology.Manifold.cylinderHalfSpaceChartedSpace` is a topological $h$-cobordism between
`M` and `M` with respect to `TauCeti.modelWithCornersHalfSpace E`. -/
theorem isTopologicalHCobordism_cylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] :
    let _ := cylinderHalfSpaceChartedSpace (E := E) M
    IsTopologicalHCobordism (modelWithCornersHalfSpace E)
      (ContinuousMap.HomotopyEquiv.prodIcc (X := M) (⊥ : Icc (0 : ℝ) 1)).toFun
      (ContinuousMap.HomotopyEquiv.prodIcc (X := M) (⊤ : Icc (0 : ℝ) 1)).toFun := by
  let _ := cylinderHalfSpaceChartedSpace (E := E) M
  have hce : ∀ t : Icc (0 : ℝ) 1,
      Topology.IsClosedEmbedding
        (ContinuousMap.HomotopyEquiv.prodIcc (X := M) t).toFun := fun t ↦ by
    have hleft : Function.LeftInverse (Prod.fst : M × Icc (0 : ℝ) 1 → M)
        (ContinuousMap.HomotopyEquiv.prodIcc (X := M) t).toFun := fun x ↦ by
      simp
    exact (ContinuousMap.HomotopyEquiv.prodIcc (X := M) t).toFun.continuous.isClosedEmbedding
      hleft.injective
  refine
    { compactSpace := inferInstance
      t2Space := inferInstance
      isManifold := inferInstance
      isClosedEmbedding_left := hce ⊥
      isClosedEmbedding_right := hce ⊤
      disjoint_range := ?_
      range_union_range := ?_
      isHomotopyEquiv_left := ⟨ContinuousMap.HomotopyEquiv.prodIcc (⊥ : Icc (0 : ℝ) 1), rfl⟩
      isHomotopyEquiv_right := ⟨ContinuousMap.HomotopyEquiv.prodIcc (⊤ : Icc (0 : ℝ) 1), rfl⟩ }
  · rw [Set.disjoint_iff]
    rintro _ ⟨⟨x, rfl⟩, ⟨y, hxy⟩⟩
    have h2 := congrArg (fun p : M × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) hxy
    have hx : ((ContinuousMap.HomotopyEquiv.prodIcc (X := M) (⊥ : Icc (0 : ℝ) 1)).toFun x).2 = ⊥ :=
      congrArg Prod.snd (ContinuousMap.HomotopyEquiv.prodIcc_apply (⊥ : Icc (0 : ℝ) 1) x)
    have hy : ((ContinuousMap.HomotopyEquiv.prodIcc (X := M) (⊤ : Icc (0 : ℝ) 1)).toFun y).2 = ⊤ :=
      congrArg Prod.snd (ContinuousMap.HomotopyEquiv.prodIcc_apply (⊤ : Icc (0 : ℝ) 1) y)
    rw [hx, hy] at h2
    norm_num at h2
  · ext ⟨x, t⟩
    rw [mem_boundary_modelWithCornersHalfSpace_iff]
    have hmem_iff : (x, t) ∈
        range ⇑(ContinuousMap.HomotopyEquiv.prodIcc (X := M) (⊥ : Icc (0 : ℝ) 1)).toFun ∪
        range ⇑(ContinuousMap.HomotopyEquiv.prodIcc (X := M) (⊤ : Icc (0 : ℝ) 1)).toFun ↔
        (t : ℝ) = 0 ∨ (t : ℝ) = 1 := by
      simp only [mem_union, mem_range]
      constructor
      · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
        · left
          have h2 := congrArg (fun p : M × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) hy
          have hy' : ((ContinuousMap.HomotopyEquiv.prodIcc (X := M)
              (⊥ : Icc (0 : ℝ) 1)).toFun y).2 = ⊥ :=
            congrArg Prod.snd (ContinuousMap.HomotopyEquiv.prodIcc_apply (⊥ : Icc (0 : ℝ) 1) y)
          rw [hy'] at h2
          simpa using h2.symm
        · right
          have h2 := congrArg (fun p : M × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) hy
          have hy' : ((ContinuousMap.HomotopyEquiv.prodIcc (X := M)
              (⊤ : Icc (0 : ℝ) 1)).toFun y).2 = ⊤ :=
            congrArg Prod.snd (ContinuousMap.HomotopyEquiv.prodIcc_apply (⊤ : Icc (0 : ℝ) 1) y)
          rw [hy'] at h2
          simpa using h2.symm
      · rintro (h0 | h1)
        · left
          refine ⟨x, ?_⟩
          have hfx := ContinuousMap.HomotopyEquiv.prodIcc_apply (⊥ : Icc (0 : ℝ) 1) x
          exact hfx.trans (Prod.ext rfl (Subtype.ext h0.symm))
        · right
          refine ⟨x, ?_⟩
          have hfx := ContinuousMap.HomotopyEquiv.prodIcc_apply (⊤ : Icc (0 : ℝ) 1) x
          exact hfx.trans (Prod.ext rfl (Subtype.ext h1.symm))
    rw [hmem_iff]
    change ((t : ℝ) = 0 ∨ (t : ℝ) = 1) ↔
      ((if (t : ℝ) < 1 then halfSpaceBotChart (chartAt E x)
        else halfSpaceTopChart (chartAt E x)) (x, t)).1.2 = 0
    split_ifs with ht
    · change ((t : ℝ) = 0 ∨ (t : ℝ) = 1) ↔ (t : ℝ) = 0
      constructor
      · rintro (h0 | h1)
        · exact h0
        · linarith
      · exact Or.inl
    · have ht1 : (t : ℝ) = 1 := le_antisymm t.2.2 (le_of_not_gt ht)
      change ((t : ℝ) = 0 ∨ (t : ℝ) = 1) ↔ 1 - (t : ℝ) = 0
      constructor
      · intro _
        linarith
      · intro _
        exact Or.inr ht1

/-- **Reflexivity on compact Hausdorff boundaryless topological manifolds.** Every compact Hausdorff
charted space `M` modelled on `EuclideanSpace ℝ (Fin n)` is topologically $h$-cobordant to
itself. -/
theorem AreTopologicallyHCobordant.refl {n : ℕ} (M : Type u) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    AreTopologicallyHCobordant n M M := by
  let e : Icc (0 : ℝ) 1 ≃ₜ ULift.{u} (Icc (0 : ℝ) 1) := Homeomorph.ulift.symm
  let W := M × ULift.{u} (Icc (0 : ℝ) 1)
  let hW : M × Icc (0 : ℝ) 1 ≃ₜ W := (Homeomorph.refl M).prodCongr e
  let _ : ChartedSpace {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ q.2} (M × Icc (0 : ℝ) 1) :=
    cylinderHalfSpaceChartedSpace (E := EuclideanSpace ℝ (Fin n)) M
  let cW : ChartedSpace {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ q.2} W :=
    { atlas := (fun c ↦ hW.symm.toOpenPartialHomeomorph.trans c) ''
        atlas {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ q.2} (M × Icc (0 : ℝ) 1)
      chartAt := fun w ↦
        hW.symm.toOpenPartialHomeomorph.trans
          (chartAt {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ q.2} (hW.symm w))
      mem_chart_source := fun w ↦ ⟨mem_univ _, mem_chart_source _ (hW.symm w)⟩
      chart_mem_atlas := fun w ↦ ⟨chartAt _ (hW.symm w), chart_mem_atlas _ (hW.symm w), rfl⟩ }
  let ι₀ : C(M, W) :=
    (hW : C(M × Icc (0 : ℝ) 1, W)).comp
      (ContinuousMap.HomotopyEquiv.prodIcc (X := M) (⊥ : Icc (0 : ℝ) 1)).toFun
  let ι₁ : C(M, W) :=
    (hW : C(M × Icc (0 : ℝ) 1, W)).comp
      (ContinuousMap.HomotopyEquiv.prodIcc (X := M) (⊤ : Icc (0 : ℝ) 1)).toFun
  refine ⟨W, inferInstance, cW, ι₀, ι₁, ?_⟩
  have hcyl := isTopologicalHCobordism_cylinder (E := EuclideanSpace ℝ (Fin n)) M
  refine
    { compactSpace := inferInstance
      t2Space := inferInstance
      isManifold := inferInstance
      isClosedEmbedding_left := hW.isClosedEmbedding.comp hcyl.isClosedEmbedding_left
      isClosedEmbedding_right := hW.isClosedEmbedding.comp hcyl.isClosedEmbedding_right
      disjoint_range := ?_
      range_union_range := ?_
      isHomotopyEquiv_left := ?_
      isHomotopyEquiv_right := ?_ }
  · rw [Set.disjoint_iff]
    rintro w ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact Set.disjoint_left.mp hcyl.disjoint_range ⟨x, rfl⟩
      ⟨y, hW.injective (hy.trans hx.symm)⟩
  · ext w
    rw [mem_boundary_modelWithCornersHalfSpace_iff]
    have hchart :
        (cW.chartAt w w) =
          (chartAt {q : EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ q.2} (hW.symm w) (hW.symm w)) :=
      rfl
    change w ∈ range ι₀ ∪ range ι₁ ↔ (cW.chartAt w w).1.2 = 0
    rw [hchart, ← mem_boundary_modelWithCornersHalfSpace_iff, ← hcyl.range_union_range]
    simp only [mem_union, mem_range, ι₀, ι₁, ContinuousMap.comp_apply]
    constructor
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
      · left; exact ⟨x, ((hW.symm_apply_eq).mpr hx.symm).symm⟩
      · right; exact ⟨x, ((hW.symm_apply_eq).mpr hx.symm).symm⟩
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
      · left; exact ⟨x, ((hW.symm_apply_eq).mp hx.symm).symm⟩
      · right; exact ⟨x, ((hW.symm_apply_eq).mp hx.symm).symm⟩
  · obtain ⟨e₀, he₀⟩ := hcyl.isHomotopyEquiv_left
    refine ⟨e₀.trans hW.toHomotopyEquiv, ContinuousMap.ext fun x ↦ ?_⟩
    exact congrArg hW (congrArg (fun f : C(M, M × Icc (0 : ℝ) 1) ↦ f x) he₀)
  · obtain ⟨e₁, he₁⟩ := hcyl.isHomotopyEquiv_right
    refine ⟨e₁.trans hW.toHomotopyEquiv, ContinuousMap.ext fun x ↦ ?_⟩
    exact congrArg hW (congrArg (fun f : C(M, M × Icc (0 : ℝ) 1) ↦ f x) he₁)

/-- Homeomorphic compact Hausdorff topological `n`-manifolds without boundary are topologically
$h$-cobordant. -/
theorem AreTopologicallyHCobordant.of_homeomorph {n : ℕ} {M N : Type u} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] (f : M ≃ₜ N) : AreTopologicallyHCobordant n M N :=
  (AreTopologicallyHCobordant.refl M).of_homeomorph_congr (Homeomorph.refl M) f.symm

end Cylinder

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- **Positive non-vacuity witness:** the unit circle `Circle` is topologically $h$-cobordant to
itself in dimension `1`. -/
theorem areTopologicallyHCobordant_circle_self :
    AreTopologicallyHCobordant 1 Circle Circle :=
  AreTopologicallyHCobordant.refl Circle

/-- **Negative non-vacuity witness (via connectedness):** `Circle` is not topologically
$h$-cobordant to `Bool × Circle` in dimension `1`. -/
theorem not_areTopologicallyHCobordant_circle_boolProdCircle :
    ¬ AreTopologicallyHCobordant 1 Circle (Bool × Circle) := by
  intro h
  have hconn : ConnectedSpace (Bool × Circle) := h.connectedSpace_iff.mp inferInstance
  have hbool : ConnectedSpace Bool :=
    (Prod.fst_surjective (α := Bool) (β := Circle)).connectedSpace continuous_fst
  have hcl : IsClopen ({true} : Set Bool) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.mp hcl with h0 | h1
  · exact Set.singleton_ne_empty true h0
  · have hmem : false ∈ ({true} : Set Bool) := by rw [h1]; trivial
    exact Bool.false_ne_true (Set.mem_singleton_iff.mp hmem)

/-- **Negative non-vacuity witness (via simple connectedness):** the unit `2`-sphere is not
topologically $h$-cobordant to the `2`-torus `Circle × Circle` in dimension `2`. -/
theorem not_areTopologicallyHCobordant_sphereTwo_torus :
    ¬ AreTopologicallyHCobordant 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (Circle × Circle) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homotopyEquiv
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  have : SimplyConnectedSpace (Circle × Circle) := e.symm.simplyConnectedSpace
  have hcirc : SimplyConnectedSpace Circle := by
    rw [simply_connected_iff_loops_nullhomotopic]
    refine ⟨inferInstance, fun x γ ↦ ?_⟩
    let s : C(Circle, Circle × Circle) := ⟨fun z ↦ (z, 1), by fun_prop⟩
    let p : C(Circle × Circle, Circle) := ContinuousMap.fst
    have hloop : Path.Homotopic (γ.map s.continuous) (Path.refl (x, (1 : Circle))) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have hmap : Path.Homotopic ((γ.map s.continuous).map p.continuous)
        ((Path.refl (x, (1 : Circle))).map p.continuous) := hloop.map p
    have h1 : (γ.map s.continuous).map p.continuous = γ := by
      ext t
      rfl
    have h2 : (Path.refl (x, (1 : Circle))).map p.continuous = Path.refl x := by
      ext t
      rfl
    rwa [h1, h2] at hmap
  exact Circle.not_simplyConnectedSpace hcirc

/-- **Negative sharpness witness (non-compactness):** for every `n ≥ 1`, Euclidean space
`EuclideanSpace ℝ (Fin n)` is not topologically $h$-cobordant to `PUnit` in dimension `n`. -/
theorem not_areTopologicallyHCobordant_euclideanSpace_punit {n : ℕ} (hn : 1 ≤ n) :
    ¬ AreTopologicallyHCobordant n (EuclideanSpace ℝ (Fin n)) PUnit := by
  intro h
  have hcomp : CompactSpace (EuclideanSpace ℝ (Fin n)) := h.compactSpace_left
  obtain ⟨C, hC⟩ := (isCompact_univ_iff.mpr hcomp).isBounded.exists_norm_le
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (max C 0 + 1)
  have hv_norm : ‖v‖ = max C 0 + 1 := by
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  have hv_le : ‖v‖ ≤ C := hC v (mem_univ v)
  linarith [le_max_left C 0]

end Witnesses

end PaperLib.Topology.Manifold
