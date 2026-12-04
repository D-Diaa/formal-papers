/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict

import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Geometric Simplicial Complexes

This module develops the geometric theory of simplicial complexes `Geometry.SimplicialComplex ℝ E`
in a real normed space `E`, building on `Mathlib`'s `Geometry.SimplicialComplex` and `TauCeti`'s
carrier partition and weak realization. All results are proved under standard Lean axioms.

## Main definitions

* `Geometry.SimplicialComplex.openSimplex`: the open geometric simplex spanned by a finite set,
  defined as the intrinsic interior of its convex hull.
* `Geometry.SimplicialComplex.locationMap`, `Geometry.SimplicialComplex.mapLocationMap`: the
  unique carrier face of `K` containing a point of `K.space`, and its pullback along a continuous
  map.
* `Geometry.SimplicialComplex.skeleton`, `Geometry.SimplicialComplex.mesh`: the `d`-skeleton and
  the vertex-pair diameter mesh of `K`.
* `Geometry.SimplicialComplex.openStarFaces`, `Geometry.SimplicialComplex.openStar`,
  `Geometry.SimplicialComplex.closedStarFaces`, `Geometry.SimplicialComplex.closedStar`,
  `Geometry.SimplicialComplex.link`, `Geometry.SimplicialComplex.closedStarVertices`: open and
  closed stars, links, and closed-star vertex sets.
* `Geometry.SimplicialComplex.toAbstractSimplicialComplex`,
  `Geometry.SimplicialComplex.abstractRealizationEval`,
  `Geometry.SimplicialComplex.abstractRealizationHomeomorph`: the induced abstract simplicial
  complex on `K.vertices` and the canonical homeomorphism between its weak realization and
  `K.space` when `K.faces.Finite`.
* `Geometry.SimplicialComplex.GeometricSimplicialMap`,
  `Geometry.SimplicialComplex.GeometricSimplicialMap.toSimplicialMap`,
  `Geometry.SimplicialComplex.GeometricSimplicialMap.toContinuousMap`,
  `Geometry.SimplicialComplex.AreContiguous`,
  `Geometry.SimplicialComplex.AreContiguous.homotopy`: geometric simplicial maps, their continuous
  barycentric realizations, and straight-line homotopies between contiguous maps.

## Main results

* `Geometry.SimplicialComplex.mem_openSimplex_iff`,
  `Geometry.SimplicialComplex.mem_space_iff_exists_openSimplex`,
  `Geometry.SimplicialComplex.locationMap_eq_iff`: barycentric characterization and partition of
  `K.space` into open simplices.
* `Geometry.SimplicialComplex.mem_openStar_singleton_iff_barycentric`: barycentric coordinate
  positivity criterion for membership in the open star of a vertex.
* `Geometry.SimplicialComplex.isCompact_space`,
  `Geometry.SimplicialComplex.isOpen_openStar_space`,
  `Geometry.SimplicialComplex.closure_openStar_eq_closedStar`: compactness of finite complexes,
  openness of open stars in `K.space`, and equality of the closure of an open star with the
  closed star.
* `Geometry.SimplicialComplex.abstractRealizationEval_bijective`: bijectivity of the evaluation
  map from the weak realization of `K.toAbstractSimplicialComplex` to `K.space`.
* `Geometry.SimplicialComplex.GeometricSimplicialMap.toContinuousMap_convexHull`,
  `Geometry.SimplicialComplex.AreContiguous.homotopic`: simplex convex-hull preservation and
  homotopy equivalence of contiguous geometric simplicial maps.

## References

* James R. Munkres, *Elements of Algebraic Topology*, CRC Press, 2018,
  doi:10.1201/9780429493911.
* Edwin H. Spanier, *Algebraic Topology*, Springer, 1981,
  doi:10.1007/978-1-4684-9322-1.
* Rudolf Fritsch and Renzo Piccinini, *Cellular Structures in Topology*, Cambridge University Press,
  1990, doi:10.1017/cbo9780511983948.

## Tags

simplicial complex, open simplex, open star, closed star, link, simplicial map, contiguity
-/

public section

open Finset Set Topology

namespace Geometry.SimplicialComplex

section OpenSimplexAndLocation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open geometric simplex spanned by `σ` (intrinsic interior of its convex hull). -/
@[expose] def openSimplex (σ : Finset E) : Set E := intrinsicInterior ℝ (convexHull ℝ (σ : Set E))

/-- Definitional unfolding of `openSimplex`. -/
theorem openSimplex_def (σ : Finset E) :
    openSimplex σ = intrinsicInterior ℝ (convexHull ℝ (σ : Set E)) := rfl

/-- The open simplex of a singleton `{v}` is `{v}`. -/
@[simp] theorem openSimplex_singleton (v : E) : openSimplex ({v} : Finset E) = {v} := by
  simp [openSimplex_def]

/-- Every open simplex is contained in the convex hull of its vertices. -/
theorem openSimplex_subset_convexHull (σ : Finset E) :
    openSimplex σ ⊆ convexHull ℝ (σ : Set E) := intrinsicInterior_subset

/-- Barycentric characterization of membership in the open simplex of a face `σ` of `K`. -/
theorem mem_openSimplex_iff {K : SimplicialComplex ℝ E} {σ : Finset E} (hσ : σ ∈ K.faces) {x : E} :
    x ∈ openSimplex σ ↔ ∃ w : σ → ℝ, (∀ v, 0 < w v) ∧ ∑ v, w v = 1 ∧
      Finset.univ.affineCombination ℝ ((↑) : σ → E) w = x := by
  rw [openSimplex_def, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
  exact (K.indep hσ).mem_intrinsicInterior_convexHull_iff

/-- The centroid of any face `σ` of `K` lies in `openSimplex σ`. -/
theorem centroid_mem_openSimplex {K : SimplicialComplex ℝ E} {σ : Finset E} (hσ : σ ∈ K.faces) :
    σ.centroid ℝ id ∈ openSimplex σ := by
  have : Nonempty σ := (K.nonempty_of_mem_faces hσ).coe_sort
  rw [openSimplex_def, ← Finset.centroid_univ, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
  exact (K.indep hσ).centroid_mem_intrinsicInterior_convexHull

/-- A point lies in `K.space` iff it lies in the open simplex of some face of `K`. -/
theorem mem_space_iff_exists_openSimplex (K : SimplicialComplex ℝ E) (x : E) :
    x ∈ K.space ↔ ∃ σ ∈ K.faces, x ∈ openSimplex σ := by
  refine ⟨fun hx ↦ ?_, fun ⟨σ, hσ, hx⟩ ↦ convexHull_subset_space hσ (intrinsicInterior_subset hx)⟩
  obtain ⟨σ, ⟨hσ, hxσ⟩, -⟩ := existsUnique_mem_intrinsicInterior hx; exact ⟨σ, hσ, hxσ⟩

/-- The unique carrier face of `K` whose open simplex contains `x : K.space`. -/
@[expose] noncomputable def locationMap (K : SimplicialComplex ℝ E) (x : K.space) : K.faces :=
  ⟨Classical.choose (existsUnique_mem_intrinsicInterior x.2),
    (Classical.choose_spec (existsUnique_mem_intrinsicInterior x.2)).1.1⟩

/-- Definitional unfolding of `K.locationMap`. -/
theorem locationMap_def (K : SimplicialComplex ℝ E) (x : K.space) :
    K.locationMap x = ⟨Classical.choose (existsUnique_mem_intrinsicInterior x.2),
      (Classical.choose_spec (existsUnique_mem_intrinsicInterior x.2)).1.1⟩ := rfl

/-- Every point `x : K.space` belongs to the open simplex of its carrier face `K.locationMap x`. -/
theorem mem_openSimplex_locationMap (K : SimplicialComplex ℝ E) (x : K.space) :
    (x : E) ∈ openSimplex (K.locationMap x).1 :=
  (Classical.choose_spec (existsUnique_mem_intrinsicInterior x.2)).1.2

/-- Characterization of equality `K.locationMap x = σ` by open-simplex membership. -/
@[simp] theorem locationMap_eq_iff {K : SimplicialComplex ℝ E} {x : K.space} {σ : K.faces} :
    K.locationMap x = σ ↔ (x : E) ∈ openSimplex σ.1 :=
  ⟨fun h ↦ h ▸ K.mem_openSimplex_locationMap x, fun hx ↦ Subtype.ext
    (eq_of_mem_intrinsicInterior (K.locationMap x).2 σ.2 (K.mem_openSimplex_locationMap x) hx)⟩

/-- The location map composed with a continuous map `h : C(X, K.space)`. -/
@[expose] noncomputable def mapLocationMap (K : SimplicialComplex ℝ E) {X : Type*}
    [TopologicalSpace X] (h : C(X, K.space)) (x : X) : K.faces := K.locationMap (h x)

/-- Definitional unfolding of `K.mapLocationMap`. -/
theorem mapLocationMap_def (K : SimplicialComplex ℝ E) {X : Type*} [TopologicalSpace X]
    (h : C(X, K.space)) (x : X) : K.mapLocationMap h x = K.locationMap (h x) := rfl

/-- Simplification of `K.mapLocationMap h x` to `K.locationMap (h x)`. -/
@[simp] theorem mapLocationMap_apply (K : SimplicialComplex ℝ E) {X : Type*} [TopologicalSpace X]
    (h : C(X, K.space)) (x : X) : K.mapLocationMap h x = K.locationMap (h x) := rfl

/-- Characterization of `K.mapLocationMap h x = σ` by open-simplex membership. -/
theorem mapLocationMap_eq_iff {K : SimplicialComplex ℝ E} {X : Type*} [TopologicalSpace X]
    {h : C(X, K.space)} {x : X} {σ : K.faces} :
    K.mapLocationMap h x = σ ↔ (h x : E) ∈ openSimplex σ.1 := locationMap_eq_iff

private theorem subset_of_openSimplex_inter_convexHull {K : SimplicialComplex ℝ E}
    {ρ τ : Finset E} (hρ : ρ ∈ K.faces) (hτ : τ ∈ K.faces) {x : E}
    (hxρ : x ∈ openSimplex ρ) (hxτ : x ∈ convexHull ℝ (τ : Set E)) : ρ ⊆ τ := by
  classical
  have hsub := K.inter_subset_convexHull hρ hτ ⟨openSimplex_subset_convexHull ρ hxρ, hxτ⟩
  have hx' : x ∈ convexHull ℝ ((Subtype.val : ρ → E) '' {v : ρ | v.1 ∈ τ}) := by
    convert hsub using 2; ext y; simp [and_comm]
  have hxint : x ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range (Subtype.val : ρ → E))) := by
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  have huniv := (K.indep hρ).eq_univ_of_mem_intrinsicInterior_convexHull hxint hx'
  intro v hv; have hmem : (⟨v, hv⟩ : ρ) ∈ (Set.univ : Set ρ) := Set.mem_univ _
  rwa [← huniv] at hmem

end OpenSimplexAndLocation

section SkeletonAndMesh
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `d`-skeleton of `K`: faces of `K` of cardinality at most `d + 1`. -/
@[expose] def skeleton (K : SimplicialComplex ℝ E) (d : ℕ) : SimplicialComplex ℝ E where
  faces := {σ ∈ K.faces | σ.card ≤ d + 1}
  isRelLowerSet_faces := fun _ ⟨hσ, hcard⟩ ↦ ⟨K.nonempty_of_mem_faces hσ, fun _ hτσ hτ ↦
    ⟨K.down_closed hσ hτσ hτ, (Finset.card_le_card hτσ).trans hcard⟩⟩
  indep hσ := K.indep hσ.1
  inter_subset_convexHull hσ hτ := K.inter_subset_convexHull hσ.1 hτ.1

/-- Definitional unfolding of `(K.skeleton d).faces`. -/
theorem skeleton_def (K : SimplicialComplex ℝ E) (d : ℕ) :
    (K.skeleton d).faces = {σ ∈ K.faces | σ.card ≤ d + 1} := rfl

/-- Membership characterization for faces of the `d`-skeleton `K.skeleton d`. -/
@[simp] theorem skeleton_faces_iff {K : SimplicialComplex ℝ E} {d : ℕ} {σ : Finset E} :
    σ ∈ (K.skeleton d).faces ↔ σ ∈ K.faces ∧ σ.card ≤ d + 1 := Iff.rfl

/-- Every `d`-skeleton of `K` is a subcomplex of `K`. -/
theorem skeleton_le (K : SimplicialComplex ℝ E) (d : ℕ) : K.skeleton d ≤ K := fun _ h ↦ h.1

/-- The `d`-skeleton is monotone in `d`. -/
theorem skeleton_mono (K : SimplicialComplex ℝ E) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    K.skeleton d₁ ≤ K.skeleton d₂ := fun _ h ↦ ⟨h.1, h.2.trans (Nat.add_le_add_right hd 1)⟩

/-- The mesh of `K`: supremum of distances between vertices sharing a face (0 if empty). -/
@[expose] noncomputable def mesh (K : SimplicialComplex ℝ E) : ℝ :=
  sSup {r : ℝ | ∃ σ ∈ K.faces, ∃ u ∈ σ, ∃ v ∈ σ, r = dist u v}

/-- Definitional unfolding of `K.mesh`. -/
theorem mesh_def (K : SimplicialComplex ℝ E) :
    K.mesh = sSup {r : ℝ | ∃ σ ∈ K.faces, ∃ u ∈ σ, ∃ v ∈ σ, r = dist u v} := rfl

/-- The mesh of any simplicial complex is nonnegative. -/
theorem mesh_nonneg (K : SimplicialComplex ℝ E) : 0 ≤ K.mesh :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ dist_nonneg

private theorem bddAbove_distSet {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    BddAbove {r : ℝ | ∃ σ ∈ K.faces, ∃ u ∈ σ, ∃ v ∈ σ, r = dist u v} := by
  refine (((hK.biUnion fun σ _ ↦ σ.finite_toSet.prod σ.finite_toSet).image
    fun p : E × E ↦ dist p.1 p.2).subset ?_).bddAbove
  rintro r ⟨σ, hσ, u, hu, v, hv, rfl⟩; exact ⟨(u, v), Set.mem_iUnion₂.mpr ⟨σ, hσ, hu, hv⟩, rfl⟩

/-- Distance between two vertices of a common face is bounded above by `K.mesh` when finite. -/
theorem dist_le_mesh {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {σ : Finset E}
    (hσ : σ ∈ K.faces) {u v : E} (hu : u ∈ σ) (hv : v ∈ σ) : dist u v ≤ K.mesh :=
  le_csSup (bddAbove_distSet hK) ⟨σ, hσ, u, hu, v, hv, rfl⟩

/-- Mesh is monotone under subcomplex inclusion into a finite complex. -/
theorem mesh_mono {K L : SimplicialComplex ℝ E} (hKL : K ≤ L) (hL : L.faces.Finite) :
    K.mesh ≤ L.mesh := by
  by_cases hne : {r : ℝ | ∃ σ ∈ K.faces, ∃ u ∈ σ, ∃ v ∈ σ, r = dist u v}.Nonempty
  · exact csSup_le_csSup (bddAbove_distSet hL) hne fun r ⟨σ, hσ, h⟩ ↦ ⟨σ, hKL hσ, h⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [mesh_def, hne, Real.sSup_empty]
    exact L.mesh_nonneg

/-- The empty simplicial complex `⊥` has mesh `0`. -/
@[simp] theorem mesh_bot : (⊥ : SimplicialComplex ℝ E).mesh = 0 := by simp [mesh_def, faces_bot]

end SkeletonAndMesh

section StarsAndLinks
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set of faces of `K` containing `σ`. -/
@[expose] def openStarFaces (K : SimplicialComplex ℝ E) (σ : Finset E) : Set (Finset E) :=
  {τ ∈ K.faces | σ ⊆ τ}

/-- Definitional unfolding of `K.openStarFaces`. -/
theorem openStarFaces_def (K : SimplicialComplex ℝ E) (σ : Finset E) :
    K.openStarFaces σ = {τ ∈ K.faces | σ ⊆ τ} := rfl

/-- Membership characterization for `K.openStarFaces σ`. -/
@[simp] theorem mem_openStarFaces_iff {K : SimplicialComplex ℝ E} {σ τ : Finset E} :
    τ ∈ K.openStarFaces σ ↔ τ ∈ K.faces ∧ σ ⊆ τ := Iff.rfl

/-- The open star of `σ` in `K`. -/
@[expose] def openStar (K : SimplicialComplex ℝ E) (σ : Finset E) : Set E :=
  ⋃ τ ∈ K.openStarFaces σ, openSimplex τ

/-- Definitional unfolding of `K.openStar`. -/
theorem openStar_def (K : SimplicialComplex ℝ E) (σ : Finset E) :
    K.openStar σ = ⋃ τ ∈ K.openStarFaces σ, openSimplex τ := rfl

/-- Membership characterization for `K.openStar σ`. -/
theorem mem_openStar_iff {K : SimplicialComplex ℝ E} {σ : Finset E} {x : E} :
    x ∈ K.openStar σ ↔ ∃ τ ∈ K.faces, σ ⊆ τ ∧ x ∈ openSimplex τ := by
  simp [openStar_def, and_assoc]

/-- The open star `K.openStar σ` is a subset of `K.space`. -/
theorem openStar_subset_space (K : SimplicialComplex ℝ E) (σ : Finset E) :
    K.openStar σ ⊆ K.space := fun _ hx ↦ by
  obtain ⟨τ, hτ, -, hxτ⟩ := mem_openStar_iff.mp hx
  exact convexHull_subset_space hτ (openSimplex_subset_convexHull τ hxτ)

/-- Every open simplex of a face `τ` containing `σ` is contained in `K.openStar σ`. -/
theorem openSimplex_subset_openStar {K : SimplicialComplex ℝ E} {σ τ : Finset E}
    (hτ : τ ∈ K.faces) (hστ : σ ⊆ τ) : openSimplex τ ⊆ K.openStar σ :=
  fun _ hx ↦ mem_openStar_iff.mpr ⟨τ, hτ, hστ, hx⟩

/-- A point `x : K.space` lies in `K.openStar σ` iff `σ` is a subset of `K.locationMap x`. -/
theorem mem_openStar_iff_locationMap {K : SimplicialComplex ℝ E} {σ : Finset E} {x : K.space} :
    (x : E) ∈ K.openStar σ ↔ σ ⊆ (K.locationMap x).1 := by
  refine ⟨fun hx ↦ ?_, fun hσ ↦
    openSimplex_subset_openStar (K.locationMap x).2 hσ (K.mem_openSimplex_locationMap x)⟩
  obtain ⟨τ, hτ, hστ, hxτ⟩ := mem_openStar_iff.mp hx
  have hloc : K.locationMap x = ⟨τ, hτ⟩ := locationMap_eq_iff.mpr hxτ; rwa [hloc]

/-- A point `x : K.space` lies in `K.openStar {v}` iff `v` belongs to `K.locationMap x`. -/
theorem openStar_singleton_mem_iff {K : SimplicialComplex ℝ E} {v : E} {x : K.space} :
    (x : E) ∈ K.openStar {v} ↔ v ∈ (K.locationMap x).1 := by
  rw [mem_openStar_iff_locationMap, Finset.singleton_subset_iff]

/-- Barycentric characterization of membership in the open star of a vertex `v`. -/
theorem mem_openStar_singleton_iff_barycentric {K : SimplicialComplex ℝ E} {τ : Finset E}
    (hτ : τ ∈ K.faces) {v : E} (hv : v ∈ τ) {w : τ → ℝ} (hw₀ : ∀ u, 0 ≤ w u)
    (hw₁ : ∑ u, w u = 1) {x : E}
    (hx : Finset.univ.affineCombination ℝ ((↑) : τ → E) w = x) :
    x ∈ K.openStar {v} ↔ 0 < w ⟨v, hv⟩ := by
  classical
  -- Step 1: restrict `w` to the nonzero support face `ρ ⊆ τ`.
  let wf : E → ℝ := fun y ↦ if hy : y ∈ τ then w ⟨y, hy⟩ else 0
  have hwf (u : τ) : wf u.1 = w u := by dsimp only [wf]; simp [u.2]
  let ρ : Finset E := τ.filter (fun y ↦ wf y ≠ 0)
  have hρτ : ρ ⊆ τ := Finset.filter_subset _ τ
  have hρ_ne : ρ.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∑ u : τ, w u = 0 := Finset.sum_eq_zero fun u _ ↦ by
      by_contra hne
      exact Finset.notMem_empty u.1 (h ▸ Finset.mem_filter.mpr ⟨u.2, by rw [hwf]; exact hne⟩)
    linarith
  have hρ : ρ ∈ K.faces := K.down_closed hτ hρτ hρ_ne
  -- Step 2: show `x` lies in `openSimplex ρ` via the positive restricted weights.
  have hsum_τ : ∑ y ∈ τ, wf y = 1 :=
    (Finset.sum_coe_sort τ wf).symm.trans ((Finset.sum_congr rfl fun u _ ↦ hwf u).trans hw₁)
  have hsum_ρ : ∑ u : ρ, wf u.1 = 1 :=
    (Finset.sum_coe_sort ρ wf).trans
      (hsum_τ ▸ Finset.sum_subset hρτ fun y hy hny ↦ by simpa [ρ, hy] using hny)
  have hxρ : x ∈ openSimplex ρ := by
    refine (mem_openSimplex_iff hρ).mpr ⟨fun u ↦ wf u.1, fun u ↦ ?_, hsum_ρ, ?_⟩
    · have hu_eq : wf u.1 = w ⟨u.1, hρτ u.2⟩ := hwf ⟨u.1, hρτ u.2⟩
      have hge : 0 ≤ wf u.1 := hu_eq ▸ hw₀ ⟨u.1, hρτ u.2⟩
      exact lt_of_le_of_ne hge ((Finset.mem_filter.mp u.2).2).symm
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_ρ,
        Finset.sum_coe_sort ρ (fun y ↦ wf y • y), ← hx,
        Finset.affineCombination_eq_linear_combination _ _ _ hw₁]
      have hcongr : ∑ u : τ, w u • (u : E) = ∑ u : τ, wf u.1 • (u : E) :=
        Finset.sum_congr rfl fun u _ ↦ congrArg (· • (u : E)) (hwf u).symm
      rw [hcongr, Finset.sum_coe_sort τ (fun y ↦ wf y • y)]
      exact Finset.sum_subset hρτ fun y hy hny ↦ by
        rw [show wf y = 0 by simpa [ρ, hy] using hny, zero_smul]
  -- Step 3: conclude using `K.locationMap ⟨x, _⟩ = ρ`.
  have hxsp : x ∈ K.space := convexHull_subset_space hρ (openSimplex_subset_convexHull ρ hxρ)
  have hmem := openStar_singleton_mem_iff (K := K) (v := v) (x := ⟨x, hxsp⟩)
  rw [show K.locationMap ⟨x, hxsp⟩ = ⟨ρ, hρ⟩ from locationMap_eq_iff.mpr hxρ] at hmem
  rw [hmem, Finset.mem_filter, hwf ⟨v, hv⟩]
  exact ⟨fun ⟨_, hne⟩ ↦ lt_of_le_of_ne (hw₀ _) hne.symm, fun hp ↦ ⟨hv, hp.ne'⟩⟩

/-- The set of faces of `K` that share a common superface in `K` with `σ`. -/
@[expose] def closedStarFaces (K : SimplicialComplex ℝ E) (σ : Finset E) : Set (Finset E) :=
  {τ ∈ K.faces | ∃ ρ ∈ K.faces, σ ⊆ ρ ∧ τ ⊆ ρ}

/-- Definitional unfolding of `K.closedStarFaces`. -/
theorem closedStarFaces_def (K : SimplicialComplex ℝ E) (σ : Finset E) :
    K.closedStarFaces σ = {τ ∈ K.faces | ∃ ρ ∈ K.faces, σ ⊆ ρ ∧ τ ⊆ ρ} := rfl

/-- Membership characterization for `K.closedStarFaces σ`. -/
theorem mem_closedStarFaces_iff {K : SimplicialComplex ℝ E} {σ τ : Finset E} :
    τ ∈ K.closedStarFaces σ ↔ τ ∈ K.faces ∧ ∃ ρ ∈ K.faces, σ ⊆ ρ ∧ τ ⊆ ρ := Iff.rfl

/-- Characterization of `K.closedStarFaces σ` via union face membership `τ ∪ σ ∈ K.faces`. -/
theorem mem_closedStarFaces_iff_union [DecidableEq E] {K : SimplicialComplex ℝ E}
    {σ τ : Finset E} : τ ∈ K.closedStarFaces σ ↔ τ ∈ K.faces ∧ τ ∪ σ ∈ K.faces :=
  ⟨fun ⟨hτ, _ρ, hρ, hσρ, hτρ⟩ ↦ ⟨hτ, K.down_closed hρ (Finset.union_subset hτρ hσρ)
    ((K.nonempty_of_mem_faces hτ).mono Finset.subset_union_left)⟩,
   fun ⟨hτ, hunion⟩ ↦ ⟨hτ, τ ∪ σ, hunion, Finset.subset_union_right, Finset.subset_union_left⟩⟩

/-- The closed star of `σ` in `K`. -/
@[expose] def closedStar (K : SimplicialComplex ℝ E) (σ : Finset E) : SimplicialComplex ℝ E where
  faces := K.closedStarFaces σ
  isRelLowerSet_faces := fun _ ⟨hτ, ρ, hρ, hσρ, hτρ⟩ ↦ ⟨K.nonempty_of_mem_faces hτ,
    fun _ hτ'τ hτ' ↦ ⟨K.down_closed hτ hτ'τ hτ', ρ, hρ, hσρ, hτ'τ.trans hτρ⟩⟩
  indep hτ := K.indep hτ.1
  inter_subset_convexHull hτ₁ hτ₂ := K.inter_subset_convexHull hτ₁.1 hτ₂.1

/-- Definitional unfolding of `(K.closedStar σ).faces`. -/
theorem closedStar_def (K : SimplicialComplex ℝ E) (σ : Finset E) :
    (K.closedStar σ).faces = K.closedStarFaces σ := rfl

/-- Membership characterization for faces of `K.closedStar σ`. -/
theorem mem_closedStar_faces {K : SimplicialComplex ℝ E} {σ τ : Finset E} :
    τ ∈ (K.closedStar σ).faces ↔ τ ∈ K.faces ∧ ∃ ρ ∈ K.faces, σ ⊆ ρ ∧ τ ⊆ ρ := Iff.rfl

/-- The closed star `K.closedStar σ` is a subcomplex of `K`. -/
theorem closedStar_le (K : SimplicialComplex ℝ E) (σ : Finset E) : K.closedStar σ ≤ K :=
  fun _ h ↦ h.1

/-- The link of `σ` in `K`: faces in the closed star of `σ` disjoint from `σ`. -/
@[expose] def link (K : SimplicialComplex ℝ E) (σ : Finset E) : SimplicialComplex ℝ E where
  faces := {τ ∈ (K.closedStar σ).faces | Disjoint τ σ}
  isRelLowerSet_faces := fun _ ⟨hτ, hdisj⟩ ↦ ⟨(K.closedStar σ).nonempty_of_mem_faces hτ,
    fun _ hτ'τ hτ' ↦ ⟨(K.closedStar σ).down_closed hτ hτ'τ hτ', hdisj.mono_left hτ'τ⟩⟩
  indep hτ := K.indep hτ.1.1
  inter_subset_convexHull hτ₁ hτ₂ := K.inter_subset_convexHull hτ₁.1.1 hτ₂.1.1

/-- Definitional unfolding of `(K.link σ).faces`. -/
theorem link_def (K : SimplicialComplex ℝ E) (σ : Finset E) :
    (K.link σ).faces = {τ ∈ (K.closedStar σ).faces | Disjoint τ σ} := rfl

/-- Membership characterization for faces of `K.link σ`. -/
theorem mem_link_faces {K : SimplicialComplex ℝ E} {σ τ : Finset E} :
    τ ∈ (K.link σ).faces ↔ (τ ∈ K.faces ∧ ∃ ρ ∈ K.faces, σ ⊆ ρ ∧ τ ⊆ ρ) ∧ Disjoint τ σ :=
  Iff.rfl

/-- The link `K.link σ` is a subcomplex of `K.closedStar σ`. -/
theorem link_le_closedStar (K : SimplicialComplex ℝ E) (σ : Finset E) :
    K.link σ ≤ K.closedStar σ := fun _ h ↦ h.1

/-- The link `K.link σ` is a subcomplex of `K`. -/
theorem link_le (K : SimplicialComplex ℝ E) (σ : Finset E) : K.link σ ≤ K :=
  (K.link_le_closedStar σ).trans (K.closedStar_le σ)

/-- The set of vertices in the closed star of a vertex `v`. -/
@[expose] def closedStarVertices (K : SimplicialComplex ℝ E) (v : E) : Set E :=
  (K.closedStar {v}).vertices

/-- Definitional unfolding of `K.closedStarVertices`. -/
theorem closedStarVertices_def (K : SimplicialComplex ℝ E) (v : E) :
    K.closedStarVertices v = (K.closedStar {v}).vertices := rfl

/-- Membership characterization for `K.closedStarVertices v`. -/
theorem mem_closedStarVertices_iff {K : SimplicialComplex ℝ E} {v w : E} :
    w ∈ K.closedStarVertices v ↔ ∃ ρ ∈ K.faces, v ∈ ρ ∧ w ∈ ρ := by
  simp only [closedStarVertices_def, SimplicialComplex.mem_vertices, mem_closedStar_faces,
    Finset.singleton_subset_iff]
  exact ⟨fun ⟨_, ρ, hρ, hv, hw⟩ ↦ ⟨ρ, hρ, hv, hw⟩,
    fun ⟨ρ, hρ, hv, hw⟩ ↦ ⟨K.down_closed hρ (Finset.singleton_subset_iff.mpr hw)
      (Finset.singleton_nonempty w), ρ, hρ, hv, hw⟩⟩

end StarsAndLinks

section TopologyOfFiniteComplexes
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polyhedron `K.space` of a complex with finitely many faces is compact in `E`. -/
theorem isCompact_space {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) : IsCompact K.space := by
  rw [SimplicialComplex.space]
  exact hK.isCompact_biUnion fun σ _ ↦ σ.finite_toSet.isCompact_convexHull ℝ

/-- The polyhedron `K.space` of a finite complex is a `CompactSpace`. -/
theorem compactSpace_space {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    CompactSpace K.space := isCompact_iff_compactSpace.mp (isCompact_space hK)

/-- Complement of `K.openStar σ` in `K.space` as a union of convex hulls of faces not containing
`σ`. -/
theorem space_sdiff_openStar_eq (K : SimplicialComplex ℝ E) (σ : Finset E) :
    K.space \ K.openStar σ = ⋃ τ ∈ {τ ∈ K.faces | ¬ σ ⊆ τ}, convexHull ℝ (τ : Set E) := by
  ext x; constructor
  · rintro ⟨hx, hnot⟩; obtain ⟨ρ, hρ, hxρ⟩ := (K.mem_space_iff_exists_openSimplex x).mp hx
    exact Set.mem_iUnion₂.mpr ⟨ρ, ⟨hρ, fun hsub ↦ hnot (openSimplex_subset_openStar hρ hsub hxρ)⟩,
      openSimplex_subset_convexHull ρ hxρ⟩
  · intro hx; obtain ⟨τ, ⟨hτ, hnot_sub⟩, hxτ⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨convexHull_subset_space hτ hxτ, fun hopen ↦ ?_⟩
    obtain ⟨ρ, hρ, hσρ, hxρ⟩ := mem_openStar_iff.mp hopen
    exact hnot_sub (hσρ.trans (subset_of_openSimplex_inter_convexHull hρ hτ hxρ hxτ))

/-- In a finite complex `K`, the subspace trace `{x : K.space | (x : E) ∈ K.openStar σ}` is
open in `K.space`. -/
theorem isOpen_openStar_space {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (σ : Finset E) :
    IsOpen {x : K.space | (x : E) ∈ K.openStar σ} := by
  have hcomp : IsCompact (K.space \ K.openStar σ) := by
    rw [K.space_sdiff_openStar_eq σ]
    exact (hK.subset fun (τ : Finset E) (h : τ ∈ {τ ∈ K.faces | ¬ σ ⊆ τ}) ↦ h.1).isCompact_biUnion
      fun τ _ ↦ τ.finite_toSet.isCompact_convexHull ℝ
  have hclosed : IsClosed ((Subtype.val : K.space → E) ⁻¹' (K.space \ K.openStar σ)) :=
    hcomp.isClosed.preimage continuous_subtype_val
  convert hclosed.isOpen_compl using 1; ext x; simp

private theorem convexHull_subset_closure_openSimplex {K : SimplicialComplex ℝ E}
    {ρ : Finset E} (hρ : ρ ∈ K.faces) : convexHull ℝ (ρ : Set E) ⊆ closure (openSimplex ρ) := by
  intro x hx
  obtain ⟨w, hw₀, hw₁, hwx⟩ := Finset.mem_convexHull'.mp hx
  obtain ⟨wc, hwc₀, hwc₁, hwc⟩ := (mem_openSimplex_iff hρ).mp (centroid_mem_openSimplex hρ)
  let f : ℝ → E := fun t ↦ (1 - t) • x + t • ρ.centroid ℝ id
  have hf_cont : Continuous f := ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)
  have hf_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t ∈ openSimplex ρ := fun t ht ↦ by
    have hsum : ∑ u : ρ, ((1 - t) * w u.1 + t * wc u) = 1 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hwc₁, mul_one]
      rw [Finset.sum_coe_sort ρ w, hw₁, mul_one]; ring
    refine (mem_openSimplex_iff hρ).mpr ⟨fun u ↦ (1 - t) * w u.1 + t * wc u, fun u ↦ ?_, hsum, ?_⟩
    · linarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (hw₀ u.1 u.2), mul_pos ht.1 (hwc₀ u)]
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwc₁] at hwc
      dsimp only [f]; rw [← hwc, ← hwx]
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
        Finset.sum_coe_sort ρ (fun y ↦ w y • y)]
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact Set.left_mem_Icc.mpr zero_le_one
  rw [← show f 0 = x by simp [f]]
  exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact hf_mem t ht)
    (image_closure_subset_closure_image hf_cont (Set.mem_image_of_mem f h0))

/-- For a finite complex `K` and face `σ`, the closure of `K.openStar σ` in `E` equals
`(K.closedStar σ).space`. -/
theorem closure_openStar_eq_closedStar {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {σ : Finset E} (_hσ : σ ∈ K.faces) :
    closure (K.openStar σ) = (K.closedStar σ).space := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ ((isCompact_space (hK.subset (K.closedStar_le σ))).isClosed)
    intro x hx; obtain ⟨τ, hτ, hστ, hxτ⟩ := mem_openStar_iff.mp hx
    exact convexHull_subset_space (K := K.closedStar σ) ⟨hτ, τ, hτ, hστ, Finset.Subset.rfl⟩
      (openSimplex_subset_convexHull τ hxτ)
  · intro x hx; obtain ⟨τ, ⟨_, ρ, hρ, hσρ, hτρ⟩, hxτ⟩ := (K.closedStar σ).mem_space_iff.mp hx
    exact closure_mono (openSimplex_subset_openStar hρ hσρ)
      (convexHull_subset_closure_openSimplex hρ (convexHull_mono (Finset.coe_subset.mpr hτρ) hxτ))

end TopologyOfFiniteComplexes

section AbstractRealizationBridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The abstract simplicial complex on the active vertex set `K.vertices` induced by `K`. -/
@[expose] def toAbstractSimplicialComplex (K : SimplicialComplex ℝ E) :
    AbstractSimplicialComplex K.vertices where
  faces := {τ : Finset K.vertices | τ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.faces}
  isRelLowerSet_faces := fun τ hτ ↦ ⟨by simpa using K.nonempty_of_mem_faces hτ, fun _ hστ hσ ↦
    K.down_closed hτ (Finset.map_subset_map.mpr hστ)
      (Finset.Nonempty.map (f := ⟨Subtype.val, Subtype.val_injective⟩) hσ)⟩
  singleton_mem v := by
    change ({v} : Finset K.vertices).map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.faces
    rw [Finset.map_singleton]; exact v.2

/-- Definitional unfolding of `K.toAbstractSimplicialComplex.faces`. -/
theorem toAbstractSimplicialComplex_def (K : SimplicialComplex ℝ E) :
    K.toAbstractSimplicialComplex.faces =
      {τ : Finset K.vertices | τ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.faces} := rfl

/-- Membership characterization for faces of `K.toAbstractSimplicialComplex`. -/
@[simp] theorem mem_toAbstractSimplicialComplex [DecidableEq E] {K : SimplicialComplex ℝ E}
    {τ : Finset K.vertices} :
    τ ∈ K.toAbstractSimplicialComplex ↔ τ.image Subtype.val ∈ K.faces := by
  change τ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ K.faces ↔ _; rw [Finset.map_eq_image]; rfl

/-- Finiteness of faces transfers from `K` to `K.toAbstractSimplicialComplex`. -/
theorem toAbstractSimplicialComplex_faces_finite {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) : K.toAbstractSimplicialComplex.faces.Finite :=
  hK.preimage (Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩).injOn

/-- Ambient evaluation of `x : K.toAbstractSimplicialComplex.Realization` lies in the open simplex
of its support face. -/
theorem linearCombination_mem_openSimplex_support [DecidableEq E] {K : SimplicialComplex ℝ E}
    (x : K.toAbstractSimplicialComplex.Realization) :
    x.1.linearCombination ℝ Subtype.val ∈ openSimplex (x.1.support.image Subtype.val) := by
  classical
  let σ := x.1.support.image Subtype.val
  have hface : σ ∈ K.faces := mem_toAbstractSimplicialComplex.mp
    (AbstractSimplicialComplex.support_mem K.toAbstractSimplicialComplex x)
  let wf : E → ℝ := fun z ↦ if hz : z ∈ K.vertices then x.1 ⟨z, hz⟩ else 0
  have hw_pos : ∀ y : σ, 0 < wf y.1 := fun y ↦ by
    obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp y.2
    have hy : y.1 ∈ K.vertices := huy ▸ u.2
    simpa [wf, hy, show (⟨y.1, hy⟩ : K.vertices) = u from Subtype.ext huy.symm] using
      AbstractSimplicialComplex.Realization.pos_of_mem_support K.toAbstractSimplicialComplex x hu
  have hw_sum : ∑ y : σ, wf y.1 = 1 := by
    rw [Finset.sum_coe_sort σ wf, Finset.sum_image (fun _ _ _ _ heq ↦ Subtype.ext heq)]
    have hsum1 := AbstractSimplicialComplex.Realization.sum_eq_one K.toAbstractSimplicialComplex x
    rw [Finsupp.sum] at hsum1; exact (Finset.sum_congr rfl fun u _ ↦ by simp [wf, u.2]).trans hsum1
  refine (mem_openSimplex_iff hface).mpr ⟨fun y ↦ wf y.1, hw_pos, hw_sum, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum,
    Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_coe_sort σ (fun z ↦ wf z • z),
    Finset.sum_image (fun _ _ _ _ heq ↦ Subtype.ext heq)]
  exact (Finset.sum_congr rfl fun u _ ↦ by simp [wf, u.2]).symm

private noncomputable def barycentricFinsupp {K : SimplicialComplex ℝ E}
    {σ : Finset E} (hσ : σ ∈ K.faces) (w : σ → ℝ) : K.vertices →₀ ℝ :=
  ∑ u : σ, Finsupp.single
    ⟨u.1, K.down_closed hσ (Finset.singleton_subset_iff.mpr u.2) (Finset.singleton_nonempty u.1)⟩
    (w u)

private theorem barycentricFinsupp_mem_realization {K : SimplicialComplex ℝ E}
    {σ : Finset E} (hσ : σ ∈ K.faces) {w : σ → ℝ} (hw₀ : ∀ u, 0 ≤ w u) (hw₁ : ∑ u, w u = 1) :
    barycentricFinsupp hσ w ∈ (AbstractSimplicialComplex.standardGeometricComplex
      K.toAbstractSimplicialComplex).space := by
  classical
  let v : σ → K.vertices := fun u ↦ ⟨u.1, K.down_closed hσ
    (Finset.singleton_subset_iff.mpr u.2) (Finset.singleton_nonempty u.1)⟩
  let τ : Finset K.vertices := Finset.univ.image v
  have hτ : τ ∈ K.toAbstractSimplicialComplex := by
    refine mem_toAbstractSimplicialComplex.mpr ?_
    have himg : τ.image Subtype.val = σ := by
      ext y; simp only [τ, v, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ h ▸ u.2, fun hy ↦ ⟨v ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩⟩
    rwa [himg]
  refine AbstractSimplicialComplex.mem_realization_iff.mpr ⟨τ, hτ, ?_⟩
  rw [@Finset.coe_image _ _
      (@Finsupp.instDecidableEq K.vertices ℝ Real.instZero
        (Classical.decEq K.vertices) Real.decidableEq),
    AbstractSimplicialComplex.mem_standardSimplex_iff]
  refine ⟨fun z ↦ Finset.sum_induction _ (fun (f : K.vertices →₀ ℝ) ↦ 0 ≤ f z)
    (fun _ _ ha hb ↦ add_nonneg ha hb) le_rfl (fun u _ ↦ ?_), ?_, ?_⟩
  · by_cases h : (⟨u.1, K.down_closed hσ (Finset.singleton_subset_iff.mpr u.2)
      (Finset.singleton_nonempty u.1)⟩ : K.vertices) = z <;> simp [h, hw₀ u]
  · simp only [barycentricFinsupp]
    have hsum : ∀ s : Finset σ, (∑ u ∈ s, Finsupp.single (v u) (w u)).sum (fun _ r ↦ r) =
        ∑ u ∈ s, w u := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl, ih]
    exact (hsum Finset.univ).trans hw₁
  · exact Finset.sum_induction _ (fun (f : K.vertices →₀ ℝ) ↦ f.support ⊆ τ)
      (fun _ _ ha hb ↦ Finsupp.support_add.trans (Finset.union_subset ha hb))
      (by simp) (fun u _ ↦ Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem v (Finset.mem_univ u))))

private theorem barycentricFinsupp_linearCombination {K : SimplicialComplex ℝ E}
    {σ : Finset E} (hσ : σ ∈ K.faces) {w : σ → ℝ} (hw₁ : ∑ u, w u = 1) :
    (barycentricFinsupp hσ w).linearCombination ℝ Subtype.val =
      Finset.univ.affineCombination ℝ ((↑) : σ → E) w := by
  simp only [barycentricFinsupp, map_sum, Finsupp.linearCombination_single]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁]

/-- The canonical continuous evaluation map from `K.toAbstractSimplicialComplex.Realization` to
`K.space`. -/
@[expose] noncomputable def abstractRealizationEval (K : SimplicialComplex ℝ E) :
    C(K.toAbstractSimplicialComplex.Realization, K.space) where
  toFun x := ⟨x.1.linearCombination ℝ Subtype.val, by
    classical
    exact convexHull_subset_space (mem_toAbstractSimplicialComplex.mp
      (AbstractSimplicialComplex.support_mem K.toAbstractSimplicialComplex x))
      (openSimplex_subset_convexHull _ (linearCombination_mem_openSimplex_support x))⟩
  continuous_toFun := by
    rw [AbstractSimplicialComplex.continuous_iff_faceInclusion]
    intro τ; rw [continuous_induced_rng]
    have hcont : ∀ s : Finset K.vertices,
        Continuous (fun y : AbstractSimplicialComplex.StandardSimplex τ.1 ↦
          ∑ v ∈ s, y.1 v • (v : E)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (((continuous_apply a).comp continuous_induced_dom).smul continuous_const).add ih
    refine (hcont τ.1).congr fun y ↦ ?_
    simp only [Function.comp_apply, AbstractSimplicialComplex.faceInclusion_val,
      Finsupp.linearCombination_apply, Finsupp.sum]
    exact (Finset.sum_subset (AbstractSimplicialComplex.StandardSimplex.support_subset y)
      fun v _ hv ↦ by simp [Finsupp.notMem_support_iff.mp hv]).symm

/-- Evaluation of `K.abstractRealizationEval` as an ambient linear combination. -/
@[simp] theorem abstractRealizationEval_apply (K : SimplicialComplex ℝ E)
    (x : K.toAbstractSimplicialComplex.Realization) :
    (K.abstractRealizationEval x : E) = x.1.linearCombination ℝ Subtype.val := rfl

/-- `K.abstractRealizationEval` is bijective. -/
theorem abstractRealizationEval_bijective (K : SimplicialComplex ℝ E) :
    Function.Bijective K.abstractRealizationEval := by
  classical
  constructor
  · -- Step 1: injectivity via equality of open-simplex supports and affine independence.
    intro x₁ x₂ h
    have hval : x₁.1.linearCombination ℝ Subtype.val = x₂.1.linearCombination ℝ Subtype.val :=
      congrArg Subtype.val h
    have hface₁ : x₁.1.support.image Subtype.val ∈ K.faces := mem_toAbstractSimplicialComplex.mp
      (AbstractSimplicialComplex.support_mem K.toAbstractSimplicialComplex x₁)
    have hface₂ : x₂.1.support.image Subtype.val ∈ K.faces := mem_toAbstractSimplicialComplex.mp
      (AbstractSimplicialComplex.support_mem K.toAbstractSimplicialComplex x₂)
    have hsupp_eq : x₁.1.support = x₂.1.support := Finset.image_injective Subtype.val_injective
      (eq_of_mem_intrinsicInterior hface₁ hface₂
        (linearCombination_mem_openSimplex_support x₁)
        (hval ▸ linearCombination_mem_openSimplex_support x₂))
    let emb : x₁.1.support ↪ x₁.1.support.image Subtype.val :=
      ⟨fun u ↦ ⟨u.1.1, Finset.mem_image_of_mem _ u.2⟩,
        fun _ _ heq ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj heq))⟩
    have hindep : AffineIndependent ℝ (fun u : x₁.1.support ↦ (u.1 : E)) :=
      (K.indep hface₁).comp_embedding emb
    have hsum₁ : ∑ u : x₁.1.support, x₁.1 u = 1 :=
      (Finset.sum_coe_sort x₁.1.support (fun u ↦ x₁.1 u)).trans
        (AbstractSimplicialComplex.Realization.sum_eq_one K.toAbstractSimplicialComplex x₁)
    have hsum₂ : ∑ u : x₁.1.support, x₂.1 u = 1 :=
      (Finset.sum_coe_sort x₁.1.support (fun u ↦ x₂.1 u)).trans (hsupp_eq ▸
        AbstractSimplicialComplex.Realization.sum_eq_one K.toAbstractSimplicialComplex x₂)
    have hzero_sum : ∑ u ∈ (Finset.univ : Finset x₁.1.support), (x₁.1 u.1 - x₂.1 u.1) = 0 := by
      rw [Finset.sum_sub_distrib, hsum₁, hsum₂, sub_self]
    have hzero_comb : (Finset.univ : Finset x₁.1.support).weightedVSub
        (fun u : x₁.1.support ↦ (u.1 : E)) (fun u ↦ x₁.1 u.1 - x₂.1 u.1) = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination Finset.univ hzero_sum]
      simp only [sub_smul, Finset.sum_sub_distrib,
        Finset.sum_coe_sort x₁.1.support (fun u ↦ x₁.1 u • (u : E)),
        Finset.sum_coe_sort x₁.1.support (fun u ↦ x₂.1 u • (u : E))]
      rw [show ∑ u ∈ x₁.1.support, x₁.1 u • (u : E) = x₁.1.linearCombination ℝ Subtype.val from rfl,
        show ∑ u ∈ x₁.1.support, x₂.1 u • (u : E) = x₂.1.linearCombination ℝ Subtype.val by
          rw [hsupp_eq]; rfl, hval, sub_self]
    have hcoeff := hindep Finset.univ (fun u ↦ x₁.1 u.1 - x₂.1 u.1) hzero_sum hzero_comb
    refine Subtype.ext (Finsupp.ext fun u ↦ ?_)
    by_cases hu : u ∈ x₁.1.support
    · exact sub_eq_zero.mp (hcoeff ⟨u, hu⟩ (Finset.mem_univ _))
    · rw [Finsupp.notMem_support_iff.mp hu, Finsupp.notMem_support_iff.mp (hsupp_eq ▸ hu)]
  · -- Step 2: surjectivity from the barycentric weights of `K.locationMap z`.
    intro z
    let σ := (K.locationMap z).1; have hσ : σ ∈ K.faces := (K.locationMap z).2
    obtain ⟨w, hw₀, hw₁, hwz⟩ := (mem_openSimplex_iff hσ).mp (K.mem_openSimplex_locationMap z)
    exact ⟨⟨barycentricFinsupp hσ w,
      barycentricFinsupp_mem_realization hσ (fun u ↦ (hw₀ u).le) hw₁⟩,
      Subtype.ext ((barycentricFinsupp_linearCombination hσ hw₁).trans hwz)⟩

/-- Canonical homeomorphism `K.toAbstractSimplicialComplex.Realization ≃ₜ K.space` when finite. -/
@[expose] noncomputable def abstractRealizationHomeomorph {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) : K.toAbstractSimplicialComplex.Realization ≃ₜ K.space :=
  have : CompactSpace K.toAbstractSimplicialComplex.Realization :=
    AbstractSimplicialComplex.compactSpace_realization_of_finite_faces K.toAbstractSimplicialComplex
      (toAbstractSimplicialComplex_faces_finite hK)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective K.abstractRealizationEval K.abstractRealizationEval_bijective)
    K.abstractRealizationEval.continuous

/-- Evaluation of `K.abstractRealizationHomeomorph hK` as an ambient linear combination. -/
@[simp] theorem abstractRealizationHomeomorph_apply {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (x : K.toAbstractSimplicialComplex.Realization) :
    (K.abstractRealizationHomeomorph hK x : E) = x.1.linearCombination ℝ Subtype.val := rfl

/-- `K.abstractRealizationHomeomorph hK` sends each abstract vertex to its ambient vertex. -/
@[simp] theorem abstractRealizationHomeomorph_vertex {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (v : K.vertices) :
    K.abstractRealizationHomeomorph hK
        (AbstractSimplicialComplex.vertex K.toAbstractSimplicialComplex v) =
      ⟨v.1, K.vertices_subset_space v.2⟩ :=
  Subtype.ext (by simp [abstractRealizationHomeomorph_apply, AbstractSimplicialComplex.vertex_val])

/-- The inverse of `K.abstractRealizationHomeomorph hK` evaluates back to the original point. -/
@[simp] theorem coe_abstractRealizationHomeomorph_symm_linearCombination
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (x : K.space) :
    ((K.abstractRealizationHomeomorph hK).symm x).1.linearCombination ℝ Subtype.val = x.1 :=
  congrArg Subtype.val ((K.abstractRealizationHomeomorph hK).apply_symm_apply x)

end AbstractRealizationBridge

section SimplicialMapsAndContiguity
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A geometric simplicial map from `K : SimplicialComplex ℝ E` to `L : SimplicialComplex ℝ F`. -/
@[ext] structure GeometricSimplicialMap [DecidableEq F] (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) where
  /-- The underlying map on ambient points. -/
  toFun : E → F
  /-- Every face of `K` maps to a face of `L`. -/
  map_face' : ∀ ⦃σ : Finset E⦄, σ ∈ K.faces → σ.image toFun ∈ L.faces

namespace GeometricSimplicialMap
variable {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

/-- Coercion from a `GeometricSimplicialMap` to its underlying ambient function. -/
instance [DecidableEq F] : FunLike (GeometricSimplicialMap K L) E F where
  coe := toFun; coe_injective g₁ g₂ h := by cases g₁; cases g₂; congr

/-- Simplification of applying a constructed `GeometricSimplicialMap`. -/
@[simp] theorem coe_mk [DecidableEq F] (f : E → F)
    (hf : ∀ ⦃σ : Finset E⦄, σ ∈ K.faces → σ.image f ∈ L.faces) :
    ⇑(mk f hf : GeometricSimplicialMap K L) = f := rfl

/-- A geometric simplicial map sends every face of `K` to a face of `L`. -/
theorem map_face [DecidableEq F] (g : GeometricSimplicialMap K L) {σ : Finset E}
    (hσ : σ ∈ K.faces) : σ.image g ∈ L.faces := g.map_face' hσ

/-- A geometric simplicial map sends vertices of `K` to vertices of `L`. -/
theorem map_mem_vertices [DecidableEq F] (g : GeometricSimplicialMap K L) {v : E}
    (hv : v ∈ K.vertices) : g v ∈ L.vertices := by
  simpa [SimplicialComplex.mem_vertices] using g.map_face hv

/-- The induced abstract simplicial map on active vertex complexes. -/
@[expose] def toSimplicialMap [DecidableEq F] (g : GeometricSimplicialMap K L) :
    PreAbstractSimplicialComplex.SimplicialMap
      K.toAbstractSimplicialComplex.toPreAbstractSimplicialComplex
      L.toAbstractSimplicialComplex.toPreAbstractSimplicialComplex where
  toFun v := ⟨g v.1, g.map_mem_vertices v.2⟩
  map_face' σ hσ := by
    classical
    have hg : (σ.image Subtype.val).image g ∈ L.faces := g.map_face (by
      simpa [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex] using hσ)
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_toAbstractSimplicialComplex]
    convert hg using 1; ext w; simp only [Finset.mem_image]; constructor
    · rintro ⟨_, ⟨v, hvσ, rfl⟩, rfl⟩; exact ⟨v.1, ⟨v, hvσ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hvσ, rfl⟩, rfl⟩; exact ⟨⟨g v.1, g.map_mem_vertices v.2⟩, ⟨v, hvσ, rfl⟩, rfl⟩

/-- Ambient coercion of the induced abstract simplicial map `g.toSimplicialMap`. -/
@[simp] theorem coe_toSimplicialMap [DecidableEq F] (g : GeometricSimplicialMap K L)
    (v : K.vertices) : (g.toSimplicialMap v : F) = g v.1 := rfl

/-- The continuous barycentric realization `C(K.space, L.space)` when `K.faces.Finite`. -/
@[expose] noncomputable def toContinuousMap [DecidableEq F] (g : GeometricSimplicialMap K L)
    (hK : K.faces.Finite) : C(K.space, L.space) :=
  (abstractRealizationEval L).comp (g.toSimplicialMap.realizationMap.comp
    ⟨(K.abstractRealizationHomeomorph hK).symm,
      (K.abstractRealizationHomeomorph hK).symm.continuous⟩)

/-- Definitional unfolding of `g.toContinuousMap hK`. -/
theorem toContinuousMap_def [DecidableEq F] (g : GeometricSimplicialMap K L)
    (hK : K.faces.Finite) :
    g.toContinuousMap hK = (abstractRealizationEval L).comp (g.toSimplicialMap.realizationMap.comp
      ⟨(K.abstractRealizationHomeomorph hK).symm,
        (K.abstractRealizationHomeomorph hK).symm.continuous⟩) := rfl

/-- Evaluation formula for `g.toContinuousMap hK` via `Finsupp.mapDomain`. -/
@[simp] theorem toContinuousMap_apply [DecidableEq F] (g : GeometricSimplicialMap K L)
    (hK : K.faces.Finite) (x : K.space) :
    (g.toContinuousMap hK x : F) = (((K.abstractRealizationHomeomorph hK).symm x).1.mapDomain
      g.toSimplicialMap).linearCombination ℝ Subtype.val := by
  simp [toContinuousMap_def, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]

/-- `g.toContinuousMap hK` acts linearly on barycentric coordinates of any face of `K`. -/
theorem toContinuousMap_affineCombination [DecidableEq F] (g : GeometricSimplicialMap K L)
    (hK : K.faces.Finite) {σ : Finset E} (hσ : σ ∈ K.faces) {w : σ → ℝ}
    (hw₀ : ∀ v, 0 ≤ w v) (hw₁ : ∑ v, w v = 1) {x : K.space}
    (hx : Finset.univ.affineCombination ℝ ((↑) : σ → E) w = x.1) :
    (g.toContinuousMap hK x : F) = Finset.univ.affineCombination ℝ (fun v : σ ↦ g v.1) w := by
  classical
  let c := barycentricFinsupp hσ w
  have hsymm : (K.abstractRealizationHomeomorph hK).symm x =
      ⟨c, barycentricFinsupp_mem_realization hσ hw₀ hw₁⟩ :=
    (K.abstractRealizationHomeomorph hK).symm_apply_eq.mpr
      (Subtype.ext ((barycentricFinsupp_linearCombination hσ hw₁).trans hx)).symm
  rw [toContinuousMap_apply, hsymm]
  have hmap : c.mapDomain g.toSimplicialMap = ∑ u : σ, Finsupp.single (g.toSimplicialMap
      ⟨u.1, K.down_closed hσ (Finset.singleton_subset_iff.mpr u.2)
        (Finset.singleton_nonempty u.1)⟩) (w u) := by
    dsimp only [c, barycentricFinsupp]
    induction (Finset.univ : Finset σ) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single, ih]
  rw [hmap]; simp only [map_sum, Finsupp.linearCombination_single, coe_toSimplicialMap]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁]

/-- `g.toContinuousMap hK` agrees with `g` on vertices of `K`. -/
@[simp] theorem toContinuousMap_vertex [DecidableEq F] (g : GeometricSimplicialMap K L)
    (hK : K.faces.Finite) {v : E} (hv : v ∈ K.vertices) :
    g.toContinuousMap hK ⟨v, K.vertices_subset_space hv⟩ =
      ⟨g v, L.vertices_subset_space (g.map_mem_vertices hv)⟩ := by
  ext
  have hsymm : (K.abstractRealizationHomeomorph hK).symm ⟨v, K.vertices_subset_space hv⟩ =
      AbstractSimplicialComplex.vertex K.toAbstractSimplicialComplex ⟨v, hv⟩ :=
    (K.abstractRealizationHomeomorph hK).symm_apply_eq.mpr
      (K.abstractRealizationHomeomorph_vertex hK ⟨v, hv⟩).symm
  simp only [toContinuousMap_def, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [hsymm, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex]
  simp [AbstractSimplicialComplex.vertex_val]

/-- `g.toContinuousMap hK` maps the convex hull of `σ ∈ K.faces` into the convex hull of
`σ.image g`. -/
theorem toContinuousMap_convexHull [DecidableEq F] (g : GeometricSimplicialMap K L)
    (hK : K.faces.Finite) {σ : Finset E} (hσ : σ ∈ K.faces) {x : K.space}
    (hx : (x : E) ∈ convexHull ℝ (σ : Set E)) :
    (g.toContinuousMap hK x : F) ∈ convexHull ℝ ((σ.image g : Finset F) : Set F) := by
  -- Step 1: express `x` in barycentric coordinates on `σ` and evaluate `g.toContinuousMap`.
  obtain ⟨w, hw₀, hw₁, hwx⟩ := Finset.mem_convexHull'.mp hx
  have hsum : ∑ v : σ, w v.1 = 1 := (Finset.sum_coe_sort σ w).trans hw₁
  have hcomb : Finset.univ.affineCombination ℝ ((↑) : σ → E) (fun v : σ ↦ w v.1) = x.1 := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
      Finset.sum_coe_sort σ (fun y ↦ w y • y), hwx]
  rw [g.toContinuousMap_affineCombination hK hσ (fun v ↦ hw₀ v.1 v.2) hsum hcomb]
  -- Step 2: push the weights forward along `g` onto `σ.image g`.
  refine Finset.mem_convexHull'.mpr ⟨fun y ↦ ∑ v : σ, if g v.1 = y then w v.1 else 0,
    fun y _ ↦ Finset.sum_nonneg fun v _ ↦ by split_ifs <;> [exact hw₀ v.1 v.2; exact le_rfl],
    ?_, ?_⟩
  · rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hsum
    rw [Finset.sum_eq_single (g v.1)]
    · simp
    · intro y _ hne; exact ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim
    · intro h; exact (h (Finset.mem_image_of_mem g v.2)).elim
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
    simp only [Finset.sum_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_eq_single (g v.1)]
    · simp
    · intro y _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_image_of_mem g v.2)).elim

end GeometricSimplicialMap

/-- Two geometric simplicial maps `g₁, g₂` are contiguous if `σ.image g₁ ∪ σ.image g₂ ∈ L.faces`
for every `σ ∈ K.faces`. -/
@[expose] def AreContiguous [DecidableEq F] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (g₁ g₂ : GeometricSimplicialMap K L) : Prop :=
  ∀ ⦃σ : Finset E⦄, σ ∈ K.faces → σ.image g₁ ∪ σ.image g₂ ∈ L.faces

/-- Definitional unfolding of `AreContiguous`. -/
theorem areContiguous_def [DecidableEq F] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (g₁ g₂ : GeometricSimplicialMap K L) :
    AreContiguous g₁ g₂ ↔ ∀ ⦃σ : Finset E⦄, σ ∈ K.faces → σ.image g₁ ∪ σ.image g₂ ∈ L.faces :=
  Iff.rfl

/-- Every geometric simplicial map is contiguous to itself. -/
@[simp] theorem areContiguous_refl [DecidableEq F] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (g : GeometricSimplicialMap K L) : AreContiguous g g :=
  fun _ hσ ↦ by simpa using g.map_face hσ

/-- Contiguity of geometric simplicial maps is symmetric. -/
theorem AreContiguous.symm [DecidableEq F] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {g₁ g₂ : GeometricSimplicialMap K L} (h : AreContiguous g₁ g₂) :
    AreContiguous g₂ g₁ := fun _ hσ ↦ by rw [Finset.union_comm]; exact h hσ

/-- Straight-line homotopy between the continuous realizations of two contiguous geometric
simplicial maps. -/
@[expose] noncomputable def AreContiguous.homotopy [DecidableEq F] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {g₁ g₂ : GeometricSimplicialMap K L} (hK : K.faces.Finite)
    (h : AreContiguous g₁ g₂) :
    (g₁.toContinuousMap hK).Homotopy (g₂.toContinuousMap hK) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (g₁.toContinuousMap hK p.2 : F) +
      (p.1 : ℝ) • (g₂.toContinuousMap hK p.2 : F), by
    let σ := (K.locationMap p.2).1; have hσ : σ ∈ K.faces := (K.locationMap p.2).2
    have hx : (p.2 : E) ∈ convexHull ℝ (σ : Set E) :=
      openSimplex_subset_convexHull σ (K.mem_openSimplex_locationMap p.2)
    have hg₁ := convexHull_mono (Finset.coe_subset.mpr (Finset.subset_union_left (s₂ :=
      σ.image g₂))) (g₁.toContinuousMap_convexHull hK hσ hx)
    have hg₂ := convexHull_mono (Finset.coe_subset.mpr (Finset.subset_union_right (s₁ :=
      σ.image g₁))) (g₂.toContinuousMap_convexHull hK hσ hx)
    have hmem := (convex_convexHull ℝ _).add_smul_sub_mem hg₁ hg₂ p.1.2
    refine convexHull_subset_space (h hσ) ?_
    convert hmem using 1; simp only [sub_smul, one_smul, smul_sub]; abel⟩
  continuous_toFun := by
    rw [continuous_induced_rng]
    have ht : Continuous (fun p : unitInterval × K.space ↦ (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).smul (continuous_subtype_val.comp
      ((g₁.toContinuousMap hK).continuous.comp continuous_snd))).add (ht.smul
      (continuous_subtype_val.comp ((g₂.toContinuousMap hK).continuous.comp continuous_snd)))
  map_zero_left x := by ext; simp
  map_one_left x := by ext; simp

/-- Pointwise formula for the straight-line homotopy `h.homotopy hK`. -/
@[simp] theorem AreContiguous.homotopy_apply [DecidableEq F] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {g₁ g₂ : GeometricSimplicialMap K L} (hK : K.faces.Finite)
    (h : AreContiguous g₁ g₂) (t : unitInterval) (x : K.space) :
    (h.homotopy hK (t, x) : F) = (1 - (t : ℝ)) • (g₁.toContinuousMap hK x : F) +
      (t : ℝ) • (g₂.toContinuousMap hK x : F) := rfl

/-- Continuous realizations of contiguous geometric simplicial maps are homotopic. -/
theorem AreContiguous.homotopic [DecidableEq F] {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} {g₁ g₂ : GeometricSimplicialMap K L} (hK : K.faces.Finite)
    (h : AreContiguous g₁ g₂) :
    (g₁.toContinuousMap hK).Homotopic (g₂.toContinuousMap hK) := ⟨h.homotopy hK⟩

end SimplicialMapsAndContiguity

section Examples

example : (openSimplex ({(0 : ℝ)} : Finset ℝ)) = {(0 : ℝ)} := openSimplex_singleton 0

example : (⊥ : SimplicialComplex ℝ ℝ).mesh = 0 := mesh_bot

end Examples

end Geometry.SimplicialComplex
