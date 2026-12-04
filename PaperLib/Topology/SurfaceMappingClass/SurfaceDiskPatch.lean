module

public import PaperLib.Topology.SurfaceMappingClass.PlanarDomainSplit

import PaperLib.Topology.Path.Arc

/-!
# Surface Graphs, Topological Disk Patches, and Vertex Subdivision

This module defines finite embedded graphs (`SurfaceGraph`) and finite topological disk patches
(`SurfaceDiskPatch`) on a Hausdorff topological space `S`, together with vertex subdivision and
shared-edge matching:

1. **Structures and basic topology**: `SurfaceGraph`, `SurfaceDiskPatch`, compactness/closedness,
   edge-boundary dichotomy, and the fact that when `P.carrier = univ` every edge lies in two cells.
2. **Vertex subdivision and matching**: `SurfaceGraph.exists_subdivide_one`,
   `SurfaceDiskPatch.exists_subdivide_point`, `SurfaceDiskPatch.exists_subdivide_finset`, and
   `SurfaceGraph.edges_on_subset_eq_of_verts_eq`.
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-! ### 1. Embedded Graphs and Disk Patches on a Surface -/

/-- A finite embedded graph on a topological space `S`, specified by a finite vertex set and a
finite set of compact simple arcs meeting `verts` only at their distinct endpoints and intersecting
pairwise only at vertices. -/
structure SurfaceGraph (S : Type*) [TopologicalSpace S] where
  /-- The finite vertex set. -/
  verts : Finset S
  /-- The finite edge set (each edge stored as its compact image in `S`). -/
  edges : Finset (Set S)
  /-- Every edge is the range of an injective path between two distinct vertices, meeting `verts`
  only at its endpoints. -/
  edge_arc : ∀ e ∈ edges, ∃ a ∈ verts, ∃ b ∈ verts, a ≠ b ∧
    ∃ γ : Path a b, Injective γ ∧ range γ = e ∧ e ∩ (verts : Set S) = {a, b}
  /-- Distinct edges intersect only at vertices. -/
  edge_disj : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁ ≠ e₂ → e₁ ∩ e₂ ⊆ (verts : Set S)
  /-- Every vertex is incident to at least one edge. -/
  vert_mem_edge : ∀ v ∈ verts, ∃ e ∈ edges, v ∈ e

/-- The union of all edges of a `SurfaceGraph`. -/
def SurfaceGraph.locus {S : Type*} [TopologicalSpace S] (G : SurfaceGraph S) : Set S :=
  ⋃ e ∈ G.edges, e

/-- Definitional unfolding of `SurfaceGraph.locus`. -/
theorem SurfaceGraph.locus_def {S : Type*} [TopologicalSpace S] (G : SurfaceGraph S) :
    G.locus = ⋃ e ∈ G.edges, e := by rfl

/-- Membership characterization of `SurfaceGraph.locus`. -/
@[simp]
theorem SurfaceGraph.mem_locus_iff {S : Type*} [TopologicalSpace S] (G : SurfaceGraph S)
    {x : S} : x ∈ G.locus ↔ ∃ e ∈ G.edges, x ∈ e := by
  simp [locus_def]

/-- Every vertex of `G` belongs to `G.locus`. -/
theorem SurfaceGraph.verts_subset_locus {S : Type*} [TopologicalSpace S] (G : SurfaceGraph S) :
    (G.verts : Set S) ⊆ G.locus := by
  intro v hv
  obtain ⟨e, he, hve⟩ := G.vert_mem_edge v hv
  exact mem_iUnion₂.mpr ⟨e, he, hve⟩

/-- Every edge of `G` is compact. -/
theorem SurfaceGraph.isCompact_edge {S : Type*} [TopologicalSpace S] (G : SurfaceGraph S)
    {e : Set S} (he : e ∈ G.edges) : IsCompact e := by
  obtain ⟨_, _, _, _, _, γ, _, rfl, _⟩ := G.edge_arc e he
  exact isCompact_range γ.continuous

/-- Every edge of `G` is closed in a Hausdorff space. -/
theorem SurfaceGraph.isClosed_edge {S : Type*} [TopologicalSpace S] [T2Space S]
    (G : SurfaceGraph S) {e : Set S} (he : e ∈ G.edges) : IsClosed e :=
  (G.isCompact_edge he).isClosed

/-- Every edge of `G` is connected. -/
theorem SurfaceGraph.isConnected_edge {S : Type*} [TopologicalSpace S] (G : SurfaceGraph S)
    {e : Set S} (he : e ∈ G.edges) : IsConnected e := by
  obtain ⟨_, _, _, _, _, γ, _, rfl, _⟩ := G.edge_arc e he
  exact isConnected_range γ.continuous

/-- `G.locus` is compact. -/
theorem SurfaceGraph.isCompact_locus {S : Type*} [TopologicalSpace S] (G : SurfaceGraph S) :
    IsCompact G.locus :=
  G.edges.isCompact_biUnion fun _ he ↦ G.isCompact_edge he

/-- `G.locus` is closed in a Hausdorff space. -/
theorem SurfaceGraph.isClosed_locus {S : Type*} [TopologicalSpace S] [T2Space S]
    (G : SurfaceGraph S) : IsClosed G.locus :=
  G.isCompact_locus.isClosed

/-- The closure of the open interior of an edge `e ∈ G.edges` is `e`. -/
theorem SurfaceGraph.closure_edge_sdiff_verts {S : Type*} [TopologicalSpace S] [T2Space S]
    (G : SurfaceGraph S) {e : Set S} (he : e ∈ G.edges) :
    closure (e \ (G.verts : Set S)) = e := by
  obtain ⟨a, _, b, _, _, γ, hγ, rfl, hinter⟩ := G.edge_arc e he
  refine Subset.antisymm ((G.isClosed_edge he).closure_subset_iff.mpr sdiff_subset) ?_
  have hioo_sub : γ '' Ioo (0 : I) 1 ⊆ range γ \ (G.verts : Set S) := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨mem_range_self t, fun hvt ↦ ?_⟩
    rcases hinter.subset ⟨mem_range_self t, hvt⟩ with h0 | h1
    · exact ht0.ne' (hγ (h0.trans γ.source.symm))
    · exact ht1.ne (hγ (h1.trans γ.target.symm))
  have hcl : range γ ⊆ closure (γ '' Ioo (0 : I) 1) := by
    have h1 : closure (Ioo (0 : I) 1) = univ := by
      ext t; simp only [mem_univ, iff_true]
      rw [Metric.mem_closure_iff]; intro ε hε
      let δ := min (ε / 2) (1 / 4)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
      rcases le_total (t : ℝ) (1 / 2) with hhalf | hhalf
      · refine ⟨⟨t.1 + δ, by linarith [t.2.1], by linarith⟩,
          ⟨show (0 : ℝ) < t.1 + δ by linarith [t.2.1], show t.1 + δ < 1 by linarith⟩, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, show (t : ℝ) - (t.1 + δ) = -δ by ring,
          abs_neg, abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      · refine ⟨⟨t.1 - δ, by linarith, by linarith [t.2.2]⟩,
          ⟨show (0 : ℝ) < t.1 - δ by linarith, show t.1 - δ < 1 by linarith [t.2.2]⟩, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, show (t : ℝ) - (t.1 - δ) = δ by ring,
          abs_of_pos hδ_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    rw [← image_univ, ← h1]
    exact image_closure_subset_closure_image γ.continuous
  exact hcl.trans (closure_mono hioo_sub)

/-- Every open edge `e \ G.verts` is nonempty. -/
theorem SurfaceGraph.edge_sdiff_verts_nonempty {S : Type*} [TopologicalSpace S] [T2Space S]
    (G : SurfaceGraph S) {e : Set S} (he : e ∈ G.edges) :
    (e \ (G.verts : Set S)).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  have hcl := G.closure_edge_sdiff_verts he
  rw [hempty, closure_empty] at hcl
  obtain ⟨a, _, _, _, _, γ, _, rfl, _⟩ := G.edge_arc e he
  have hmem : a ∈ (∅ : Set S) := hcl ▸ γ.source_mem_range
  exact hmem

/-- Every open edge `e \ G.verts` is connected. -/
theorem SurfaceGraph.isConnected_edge_sdiff_verts {S : Type*} [TopologicalSpace S]
    (G : SurfaceGraph S) {e : Set S} (he : e ∈ G.edges) :
    IsConnected (e \ (G.verts : Set S)) := by
  obtain ⟨a, haV, b, hbV, _, γ, hγ, rfl, hinter⟩ := G.edge_arc e he
  have hEq : range γ \ (G.verts : Set S) = γ '' Ioo (0 : I) 1 := by
    ext z; constructor
    · rintro ⟨⟨t, rfl⟩, hzV⟩
      refine ⟨t, ⟨lt_of_le_of_ne t.2.1 fun h ↦ hzV (by rw [← h, γ.source]; exact haV),
        lt_of_le_of_ne t.2.2 fun h ↦ hzV (by rw [h, γ.target]; exact hbV)⟩, rfl⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      refine ⟨mem_range_self t, fun hzV ↦ ?_⟩
      rcases hinter.subset ⟨mem_range_self t, hzV⟩ with h | h
      · exact h0.ne' (hγ (h.trans γ.source.symm))
      · exact h1.ne (hγ (h.trans γ.target.symm))
  rw [hEq]
  exact (isConnected_Ioo zero_lt_one).image γ γ.continuous.continuousOn

/-- A finite collection of closed topological disks on a surface `S` whose 1-skeleton is a
`SurfaceGraph S`, with pairwise disjoint interiors and every edge incident to `1` or `2` cells. -/
structure SurfaceDiskPatch (S : Type*) [TopologicalSpace S] where
  /-- The 1-skeleton embedded graph. -/
  graph : SurfaceGraph S
  /-- The finite set of closed topological disk cells. -/
  cells : Finset (Set S)
  /-- Each cell `C` is a closed topological disk whose open-ball image is `interior C`, whose
  boundary sphere is `frontier C ⊆ graph.locus`, compatible with edges and containing at least two
  vertices. -/
  cell_disk : ∀ C ∈ cells, ∃ e : closedBall (0 : ℂ) 1 ≃ₜ C,
    ((fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) = interior C ∧
    ((fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}) =
      frontier C ∧
    frontier C ⊆ graph.locus ∧
    (∀ edge ∈ graph.edges,
      edge ⊆ frontier C ∨ Disjoint (edge \ (graph.verts : Set S)) (frontier C)) ∧
    (∃ v₁ ∈ graph.verts, ∃ v₂ ∈ graph.verts, v₁ ≠ v₂ ∧ v₁ ∈ frontier C ∧ v₂ ∈ frontier C) ∧
    Disjoint (interior C) graph.locus
  /-- Distinct cells intersect only along `graph.locus`. -/
  cell_disj : ∀ C₁ ∈ cells, ∀ C₂ ∈ cells, C₁ ≠ C₂ → C₁ ∩ C₂ ⊆ graph.locus
  /-- Every edge belongs to either `1` cell (a boundary edge) or `2` distinct cells (an interior
  edge). -/
  edge_cells : ∀ edge ∈ graph.edges,
    (∃! C, C ∈ cells ∧ edge ⊆ C) ∨
    (∃ C₁ ∈ cells, ∃ C₂ ∈ cells, C₁ ≠ C₂ ∧ edge ⊆ C₁ ∧ edge ⊆ C₂ ∧
      ∀ C ∈ cells, edge ⊆ C → C = C₁ ∨ C = C₂)

/-- The compact subset of `S` covered by the cells of `P`. -/
def SurfaceDiskPatch.carrier {S : Type*} [TopologicalSpace S] (P : SurfaceDiskPatch S) : Set S :=
  ⋃ C ∈ P.cells, C

/-- Definitional unfolding of `SurfaceDiskPatch.carrier`. -/
theorem SurfaceDiskPatch.carrier_def {S : Type*} [TopologicalSpace S] (P : SurfaceDiskPatch S) :
    P.carrier = ⋃ C ∈ P.cells, C := by rfl

/-- Every cell of `P` is compact. -/
theorem SurfaceDiskPatch.isCompact_cell {S : Type*} [TopologicalSpace S] (P : SurfaceDiskPatch S)
    {C : Set S} (hC : C ∈ P.cells) : IsCompact C := by
  obtain ⟨e, -, -, -, -, -, -⟩ := P.cell_disk C hC
  have hcomp : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
    isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1))
  have himg : (fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) '' univ = C := by
    ext x; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (e z).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val
      (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
  rw [← himg]
  exact hcomp.image (continuous_subtype_val.comp e.continuous)

/-- Every cell of `P` is closed in a Hausdorff space. -/
theorem SurfaceDiskPatch.isClosed_cell {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {C : Set S} (hC : C ∈ P.cells) : IsClosed C :=
  (P.isCompact_cell hC).isClosed

/-- `P.carrier` is compact. -/
theorem SurfaceDiskPatch.isCompact_carrier {S : Type*} [TopologicalSpace S]
    (P : SurfaceDiskPatch S) : IsCompact P.carrier :=
  P.cells.isCompact_biUnion fun _ hC ↦ P.isCompact_cell hC

/-- `P.carrier` is closed in a Hausdorff space. -/
theorem SurfaceDiskPatch.isClosed_carrier {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) : IsClosed P.carrier :=
  P.isCompact_carrier.isClosed

/-- Every cell equals the union of its interior and frontier. -/
theorem SurfaceDiskPatch.cell_eq_interior_union_frontier {S : Type*} [TopologicalSpace S]
    [T2Space S] (P : SurfaceDiskPatch S) {C : Set S} (hC : C ∈ P.cells) :
    C = interior C ∪ frontier C := by
  have hcl := P.isClosed_cell hC
  calc C = closure C := hcl.closure_eq.symm
    _ = interior C ∪ frontier C := closure_eq_interior_union_frontier C

/-- The closure of the interior of any cell is the cell itself. -/
theorem SurfaceDiskPatch.closure_interior_cell {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {C : Set S} (hC : C ∈ P.cells) : closure (interior C) = C := by
  refine Subset.antisymm ((P.isClosed_cell hC).closure_subset_iff.mpr interior_subset) ?_
  obtain ⟨e, hint, -, -, -, -, -⟩ := P.cell_disk C hC
  intro x hx
  let u : closedBall (0 : ℂ) 1 := e.symm ⟨x, hx⟩
  have hu_cl : u ∈ closure {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1} := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let r : ℝ := max 0 (1 - ε / 2)
    have hr0 : 0 ≤ r := le_max_left _ _
    have hr1 : r < 1 := max_lt one_pos (by linarith)
    let w : closedBall (0 : ℂ) 1 := ⟨r • (u : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0]
      nlinarith [mem_closedBall_zero_iff.mp u.2]⟩
    refine ⟨w, ?_, ?_⟩
    · rw [mem_ofPred_eq, mem_ball_zero_iff]
      change ‖r • (u : ℂ)‖ < 1
      rw [norm_smul, Real.norm_of_nonneg hr0]
      nlinarith [mem_closedBall_zero_iff.mp u.2]
    · rw [Subtype.dist_eq, dist_eq_norm]
      have hsub : (u : ℂ) - r • (u : ℂ) = (1 - r) • (u : ℂ) := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
      have h1r : 1 - r ≤ ε / 2 := by
        have := le_max_right (0 : ℝ) (1 - ε / 2); linarith
      nlinarith [mem_closedBall_zero_iff.mp u.2]
  have hx_eq : x = (e u : S) := (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)).symm
  rw [hx_eq, ← hint]
  exact image_closure_subset_closure_image (continuous_subtype_val.comp e.continuous)
    ⟨u, hu_cl, rfl⟩

/-- `P.graph.locus` is contained in `P.carrier`. -/
theorem SurfaceDiskPatch.locus_subset_carrier {S : Type*} [TopologicalSpace S]
    (P : SurfaceDiskPatch S) : P.graph.locus ⊆ P.carrier := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
  rcases P.edge_cells e he with ⟨C, ⟨hC, heC⟩, -⟩ | ⟨C, hC, _, _, _, heC, -⟩
  · exact mem_iUnion₂.mpr ⟨C, hC, heC hxe⟩
  · exact mem_iUnion₂.mpr ⟨C, hC, heC hxe⟩

/-- If an edge `e` is contained in a cell `C`, then `e ⊆ frontier C`. -/
theorem SurfaceDiskPatch.edge_subset_frontier_of_subset_cell {S : Type*} [TopologicalSpace S]
    [T2Space S] (P : SurfaceDiskPatch S) {e C : Set S} (he : e ∈ P.graph.edges)
    (hC : C ∈ P.cells) (heC : e ⊆ C) : e ⊆ frontier C := by
  obtain ⟨-, -, -, -, -, -, hdisj⟩ := P.cell_disk C hC
  intro x hxe
  have hxC : x ∈ interior C ∪ frontier C := (P.cell_eq_interior_union_frontier hC).subset (heC hxe)
  exact hxC.resolve_left fun hxint ↦
    disjoint_left.mp hdisj hxint (mem_iUnion₂.mpr ⟨e, he, hxe⟩)

/-- If an edge `e` is not contained in a cell `C`, then `e \ verts` is disjoint from `C`. -/
theorem SurfaceDiskPatch.disjoint_edge_sdiff_verts_cell_of_not_subset {S : Type*}
    [TopologicalSpace S] [T2Space S] (P : SurfaceDiskPatch S) {e C : Set S}
    (he : e ∈ P.graph.edges) (hC : C ∈ P.cells) (hnot : ¬ e ⊆ C) :
    Disjoint (e \ (P.graph.verts : Set S)) C := by
  obtain ⟨-, -, -, -, hfr_dich, -, hdisj_int⟩ := P.cell_disk C hC
  have hfr_disj : Disjoint (e \ (P.graph.verts : Set S)) (frontier C) :=
    (hfr_dich e he).resolve_left fun hfr ↦
      hnot (hfr.trans (P.isClosed_cell hC).frontier_subset)
  rw [P.cell_eq_interior_union_frontier hC, disjoint_union_right]
  refine ⟨disjoint_left.mpr fun x ⟨hxe, _⟩ hxint ↦
    disjoint_left.mp hdisj_int hxint (mem_iUnion₂.mpr ⟨e, he, hxe⟩), hfr_disj⟩

/-- When a `SurfaceDiskPatch` covers all of `S`, every edge belongs to two distinct cells. -/
theorem SurfaceDiskPatch.edge_two_cells_of_carrier_univ {S : Type*} [TopologicalSpace S]
    [T2Space S] (P : SurfaceDiskPatch S) (hcov : P.carrier = univ)
    {e : Set S} (he : e ∈ P.graph.edges) :
    ∃ C₁ ∈ P.cells, ∃ C₂ ∈ P.cells, C₁ ≠ C₂ ∧ e ⊆ C₁ ∧ e ⊆ C₂ ∧
      ∀ C ∈ P.cells, e ⊆ C → C = C₁ ∨ C = C₂ := by
  classical
  rcases P.edge_cells e he with ⟨C, ⟨hC, heC⟩, huniq⟩ | htwo
  · exfalso
    obtain ⟨x, hxe, hxV⟩ := P.graph.edge_sdiff_verts_nonempty he
    let rest : Set S := ⋃ C' ∈ P.cells.erase C, C'
    have hrest_closed : IsClosed rest :=
      isClosed_biUnion_finset fun _ hC' ↦ P.isClosed_cell (Finset.mem_erase.mp hC').2
    have hx_not_rest : x ∉ rest := by
      intro hx
      obtain ⟨C', hC', hxC'⟩ := mem_iUnion₂.mp hx
      obtain ⟨hne, hC'P⟩ := Finset.mem_erase.mp hC'
      have hnot : ¬ e ⊆ C' := fun hsub ↦ hne (huniq C' ⟨hC'P, hsub⟩)
      exact disjoint_left.mp (P.disjoint_edge_sdiff_verts_cell_of_not_subset he hC'P hnot)
        ⟨hxe, hxV⟩ hxC'
    have hsubC : restᶜ ⊆ C := fun y hy ↦ by
      have hyU : y ∈ P.carrier := hcov.symm ▸ mem_univ y
      obtain ⟨C', hC', hyC'⟩ := mem_iUnion₂.mp hyU
      by_cases hEq : C' = C
      · exact hEq ▸ hyC'
      · exact (hy (mem_iUnion₂.mpr ⟨C', Finset.mem_erase.mpr ⟨hEq, hC'⟩, hyC'⟩)).elim
    have hxint : x ∈ interior C :=
      mem_interior.mpr ⟨restᶜ, hsubC, hrest_closed.isOpen_compl, hx_not_rest⟩
    obtain ⟨-, -, -, -, -, -, hdisj_int⟩ := P.cell_disk C hC
    exact disjoint_left.mp hdisj_int hxint (mem_iUnion₂.mpr ⟨e, he, hxe⟩)
  · exact htwo

/-! ### 2. Vertex Subdivision and Edge Matching -/

/-- Splitting one edge `e₀ ∈ G.edges` at an interior point `w ∈ e₀ \ G.verts` yields a refined
`SurfaceGraph` with the same locus, replacing `e₀` by two subarcs meeting at `w`. -/
theorem SurfaceGraph.exists_subdivide_one {S : Type*} [TopologicalSpace S]
    (G : SurfaceGraph S) {e₀ : Set S} (he₀ : e₀ ∈ G.edges)
    {w : S} (hw : w ∈ e₀ \ (G.verts : Set S)) :
    ∃ (G' : SurfaceGraph S) (e₁ e₂ : Set S),
      (G'.verts : Set S) = insert w (G.verts : Set S) ∧
      (G'.edges : Set (Set S)) = insert e₁ (insert e₂ ((G.edges : Set (Set S)) \ {e₀})) ∧
      e₁ ≠ e₂ ∧ e₁ ∉ G.edges ∧ e₂ ∉ G.edges ∧
      e₁ ∪ e₂ = e₀ ∧ e₁ ∩ e₂ = {w} ∧ G'.locus = G.locus := by
  classical
  obtain ⟨a, haV, b, hbV, hab, γ, hγ, rfl, hinter⟩ := G.edge_arc e₀ he₀
  obtain ⟨t₀, ht₀⟩ := hw.1
  have ht₀_pos : (0 : I) < t₀ := lt_of_le_of_ne t₀.2.1 fun h ↦
    hw.2 (by rw [← ht₀, ← h, γ.source]; exact haV)
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne t₀.2.2 fun h ↦
    hw.2 (by rw [← ht₀, h, γ.target]; exact hbV)
  have hwa : a ≠ w := fun h ↦ hw.2 (h ▸ haV)
  have hwb : w ≠ b := fun h ↦ hw.2 (h.symm ▸ hbV)
  let γ₁ : Path a w := Path.cast (γ.subpath 0 t₀) γ.source.symm ht₀.symm
  let γ₂ : Path w b := Path.cast (γ.subpath t₀ 1) ht₀.symm γ.target.symm
  let e₁ : Set S := range γ₁
  let e₂ : Set S := range γ₂
  have hγ₁_inj : Injective γ₁ := (Path.injective_subpath_iff hγ 0 t₀).mpr ht₀_pos.ne
  have hγ₂_inj : Injective γ₂ := (Path.injective_subpath_iff hγ t₀ 1).mpr ht₀_lt1.ne
  have he₁_eq : e₁ = γ '' Icc 0 t₀ := by
    change range (γ.subpath 0 t₀) = _
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ t₀ from t₀.2.1)]
  have he₂_eq : e₂ = γ '' Icc t₀ 1 := by
    change range (γ.subpath t₀ 1) = _
    rw [Path.range_subpath, Set.uIcc_of_le (show t₀ ≤ (1 : I) from t₀.2.2)]
  have hunion : e₁ ∪ e₂ = range γ := by
    rw [he₁_eq, he₂_eq, ← image_union]
    have hI : Icc (0 : I) t₀ ∪ Icc t₀ 1 = univ := by
      ext t; simp only [mem_union, mem_Icc, mem_univ, iff_true]
      exact (le_total t t₀).imp (fun h ↦ ⟨t.2.1, h⟩) (fun h ↦ ⟨h, t.2.2⟩)
    rw [hI, image_univ]
  have hinter12 : e₁ ∩ e₂ = {w} := by
    rw [he₁_eq, he₂_eq]
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨⟨t₀, ⟨t₀.2.1, le_rfl⟩, ht₀⟩, ⟨t₀, ⟨le_rfl, t₀.2.2⟩, ht₀⟩⟩)
    rintro z ⟨⟨u, hu, rfl⟩, ⟨v, hv, hEq⟩⟩
    have huv : u = v := hγ hEq.symm
    have hut : u = t₀ := le_antisymm hu.2 (huv ▸ hv.1)
    exact mem_singleton_iff.mpr (by rw [hut, ht₀])
  have he₁_sub : e₁ ⊆ range γ := hunion ▸ subset_union_left
  have he₂_sub : e₂ ⊆ range γ := hunion ▸ subset_union_right
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun h ↦ by
    have ha2 : a ∈ e₁ ∩ e₂ := ⟨γ₁.source_mem_range, h ▸ γ₁.source_mem_range⟩
    rw [hinter12, mem_singleton_iff] at ha2; exact hwa ha2
  have he₁_not_mem : e₁ ∉ G.edges := fun h ↦ by
    have hne : e₁ ≠ range γ := fun hEq ↦ by
      have hb1 : b ∈ e₁ ∩ e₂ := ⟨hEq ▸ γ.target_mem_range, γ₂.target_mem_range⟩
      rw [hinter12, mem_singleton_iff] at hb1; exact hwb hb1.symm
    have ht0_real : (0 : ℝ) < t₀.1 := ht₀_pos
    let tm : I := ⟨t₀.1 / 2, by linarith, by linarith [t₀.2.2]⟩
    have hmem1 : γ tm ∈ e₁ := he₁_eq ▸ ⟨tm, ⟨by change (0 : ℝ) ≤ t₀.1 / 2; linarith,
      by change t₀.1 / 2 ≤ t₀.1; linarith⟩, rfl⟩
    have hV := G.edge_disj e₁ h (range γ) he₀ hne ⟨hmem1, he₁_sub hmem1⟩
    rcases hinter.subset ⟨mem_range_self tm, hV⟩ with h0 | h1
    · have := congrArg Subtype.val (hγ (h0.trans γ.source.symm))
      change t₀.1 / 2 = 0 at this; linarith
    · have := congrArg Subtype.val (hγ (h1.trans γ.target.symm))
      change t₀.1 / 2 = 1 at this; linarith [t₀.2.2]
  have he₂_not_mem : e₂ ∉ G.edges := fun h ↦ by
    have hne : e₂ ≠ range γ := fun hEq ↦ by
      have ha2 : a ∈ e₁ ∩ e₂ := ⟨γ₁.source_mem_range, hEq ▸ γ.source_mem_range⟩
      rw [hinter12, mem_singleton_iff] at ha2; exact hwa ha2
    have ht1_real : t₀.1 < 1 := ht₀_lt1
    let tm : I := ⟨(t₀.1 + 1) / 2, by linarith [t₀.2.1], by linarith⟩
    have hmem2 : γ tm ∈ e₂ := he₂_eq ▸ ⟨tm, ⟨show t₀.1 ≤ (t₀.1 + 1) / 2 by linarith,
      show (t₀.1 + 1) / 2 ≤ 1 by linarith⟩, rfl⟩
    have hV := G.edge_disj e₂ h (range γ) he₀ hne ⟨hmem2, he₂_sub hmem2⟩
    rcases hinter.subset ⟨mem_range_self tm, hV⟩ with h0 | h1
    · have := congrArg Subtype.val (hγ (h0.trans γ.source.symm))
      change (t₀.1 + 1) / 2 = 0 at this; linarith [t₀.2.1]
    · have := congrArg Subtype.val (hγ (h1.trans γ.target.symm))
      change (t₀.1 + 1) / 2 = 1 at this; linarith
  have he₁_inter_V : e₁ ∩ (insert w G.verts : Finset S) = {a, w} := by
    rw [Finset.coe_insert]; refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨γ₁.source_mem_range, Or.inr haV⟩
      · exact ⟨γ₁.target_mem_range, Or.inl rfl⟩)
    rintro z ⟨hz1, hzw | hzV⟩
    · exact Or.inr hzw
    · rcases hinter.subset ⟨he₁_sub hz1, hzV⟩ with hza | hzb
      · exact Or.inl hza
      · have hb12 : b ∈ e₁ ∩ e₂ := ⟨hzb ▸ hz1, γ₂.target_mem_range⟩
        rw [hinter12, mem_singleton_iff] at hb12; exact (hwb hb12.symm).elim
  have he₂_inter_V : e₂ ∩ (insert w G.verts : Finset S) = {w, b} := by
    rw [Finset.coe_insert]; refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨γ₂.source_mem_range, Or.inl rfl⟩
      · exact ⟨γ₂.target_mem_range, Or.inr hbV⟩)
    rintro z ⟨hz2, hzw | hzV⟩
    · exact Or.inl hzw
    · rcases hinter.subset ⟨he₂_sub hz2, hzV⟩ with hza | hzb
      · have ha12 : a ∈ e₁ ∩ e₂ := ⟨γ₁.source_mem_range, hza ▸ hz2⟩
        rw [hinter12, mem_singleton_iff] at ha12; exact (hwa ha12).elim
      · exact Or.inr hzb
  let G' : SurfaceGraph S :=
    { verts := insert w G.verts
      edges := insert e₁ (insert e₂ (G.edges.erase (range γ)))
      edge_arc := fun e he ↦ by
        rcases Finset.mem_insert.mp he with rfl | h1
        · exact ⟨a, Finset.mem_insert_of_mem haV, w, Finset.mem_insert_self _ _,
            hwa, γ₁, hγ₁_inj, rfl, he₁_inter_V⟩
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · exact ⟨w, Finset.mem_insert_self _ _, b, Finset.mem_insert_of_mem hbV,
              hwb, γ₂, hγ₂_inj, rfl, he₂_inter_V⟩
          · obtain ⟨hne, heG⟩ := Finset.mem_erase.mp h2
            obtain ⟨x, hxV, y, hyV, hxy, δ, hδ, rfl, hδV⟩ := G.edge_arc e heG
            refine ⟨x, Finset.mem_insert_of_mem hxV, y, Finset.mem_insert_of_mem hyV,
              hxy, δ, hδ, rfl, ?_⟩
            rw [Finset.coe_insert, inter_insert_of_notMem (fun hwδ ↦
              hw.2 (G.edge_disj _ heG _ he₀ hne ⟨hwδ, hw.1⟩)), hδV]
      edge_disj := fun d₁ hd₁ d₂ hd₂ hne z ⟨hz1, hz2⟩ ↦ by
        rw [Finset.coe_insert]
        rcases Finset.mem_insert.mp hd₁ with rfl | h1
        · rcases Finset.mem_insert.mp hd₂ with rfl | h2
          · exact (hne rfl).elim
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact Or.inl (hinter12.subset ⟨hz1, hz2⟩)
            · obtain ⟨hne0, h3G⟩ := Finset.mem_erase.mp h3
              exact Or.inr (G.edge_disj _ he₀ d₂ h3G hne0.symm ⟨he₁_sub hz1, hz2⟩)
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · rcases Finset.mem_insert.mp hd₂ with rfl | h2
            · exact Or.inl (hinter12.subset ⟨hz2, hz1⟩)
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact (hne rfl).elim
              · obtain ⟨hne0, h3G⟩ := Finset.mem_erase.mp h3
                exact Or.inr (G.edge_disj _ he₀ d₂ h3G hne0.symm ⟨he₂_sub hz1, hz2⟩)
          · obtain ⟨hne1, h1G⟩ := Finset.mem_erase.mp h1'
            rcases Finset.mem_insert.mp hd₂ with rfl | h2
            · exact Or.inr (G.edge_disj d₁ h1G _ he₀ hne1 ⟨hz1, he₁_sub hz2⟩)
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact Or.inr (G.edge_disj d₁ h1G _ he₀ hne1 ⟨hz1, he₂_sub hz2⟩)
              · exact Or.inr (G.edge_disj d₁ h1G d₂ (Finset.mem_erase.mp h3).2 hne ⟨hz1, hz2⟩)
      vert_mem_edge := fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hvG
        · exact ⟨e₁, Finset.mem_insert_self _ _, γ₁.target_mem_range⟩
        · obtain ⟨e, heG, hve⟩ := G.vert_mem_edge v hvG
          by_cases heq : e = range γ
          · rw [heq, ← hunion] at hve
            rcases hve with h1 | h2
            · exact ⟨e₁, Finset.mem_insert_self _ _, h1⟩
            · exact ⟨e₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h2⟩
          · exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨heq, heG⟩)), hve⟩ }
  refine ⟨G', e₁, e₂, Finset.coe_insert _ _, by
      simp only [G', Finset.coe_insert, Finset.coe_erase],
    he₁_ne_e₂, he₁_not_mem, he₂_not_mem, hunion, hinter12, ?_⟩
  ext z; simp only [SurfaceGraph.locus_def, G', mem_iUnion, exists_prop, Finset.mem_insert,
    Finset.mem_erase]
  constructor
  · rintro ⟨e, rfl | rfl | ⟨_, heG⟩, hze⟩
    · exact ⟨range γ, he₀, he₁_sub hze⟩
    · exact ⟨range γ, he₀, he₂_sub hze⟩
    · exact ⟨e, heG, hze⟩
  · rintro ⟨e, heG, hze⟩
    by_cases heq : e = range γ
    · rw [heq, ← hunion] at hze
      rcases hze with h1 | h2
      · exact ⟨e₁, Or.inl rfl, h1⟩
      · exact ⟨e₂, Or.inr (Or.inl rfl), h2⟩
    · exact ⟨e, Or.inr (Or.inr ⟨heq, heG⟩), hze⟩

/-- Subdividing a `SurfaceDiskPatch` at a single point `w ∈ P.graph.locus` preserves cells and
carrier. -/
theorem SurfaceDiskPatch.exists_subdivide_point {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {w : S} (hw : w ∈ P.graph.locus) :
    ∃ P' : SurfaceDiskPatch S,
      P'.cells = P.cells ∧
      P'.carrier = P.carrier ∧
      (P'.graph.verts : Set S) = insert w (P.graph.verts : Set S) ∧
      P'.graph.locus = P.graph.locus ∧
      ∀ e' ∈ P'.graph.edges, ∃ e ∈ P.graph.edges, e' ⊆ e := by
  classical
  by_cases hwV : w ∈ P.graph.verts
  · exact ⟨P, rfl, rfl, (insert_eq_of_mem (Finset.mem_coe.mpr hwV)).symm, rfl,
      fun e he ↦ ⟨e, he, Subset.rfl⟩⟩
  · obtain ⟨e₀, he₀, hwe₀⟩ := mem_iUnion₂.mp hw
    obtain ⟨G', e₁, e₂, hV', hE', _, _, _, hunion, _, hlocus⟩ :=
      P.graph.exists_subdivide_one he₀ ⟨hwe₀, hwV⟩
    have he₁_sub : e₁ ⊆ e₀ := hunion ▸ subset_union_left
    have he₂_sub : e₂ ⊆ e₀ := hunion ▸ subset_union_right
    have he_mem_iff : ∀ e' : Set S,
        e' ∈ G'.edges ↔ e' = e₁ ∨ e' = e₂ ∨ (e' ∈ P.graph.edges ∧ e' ≠ e₀) := fun e' ↦ by
      have := Set.ext_iff.mp hE' e'
      simpa only [Finset.mem_coe, mem_insert_iff, mem_sdiff, mem_singleton_iff] using this
    have he_map : ∀ e' ∈ G'.edges, ∃ e ∈ P.graph.edges, e' ⊆ e := fun e' he' ↦ by
      rcases (he_mem_iff e').mp he' with rfl | rfl | ⟨he'P, _⟩
      · exact ⟨e₀, he₀, he₁_sub⟩
      · exact ⟨e₀, he₀, he₂_sub⟩
      · exact ⟨e', he'P, Subset.rfl⟩
    have hV_sub : (P.graph.verts : Set S) ⊆ (G'.verts : Set S) := hV'.symm ▸ subset_insert _ _
    have hcell_sub_iff : ∀ C ∈ P.cells, ∀ e' ∈ ({e₁, e₂} : Set (Set S)),
        e' ⊆ C ↔ e₀ ⊆ C := fun C hC e' he' ↦ by
      have he'sub : e' ⊆ e₀ := by rcases he' with rfl | rfl <;> assumption
      have he'G' : e' ∈ G'.edges := (he_mem_iff e').mpr (by
        rcases he' with rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl)])
      constructor
      · intro hsub
        by_contra hnot
        obtain ⟨z, hz1, hzV'⟩ := G'.edge_sdiff_verts_nonempty he'G'
        exact disjoint_left.mp (P.disjoint_edge_sdiff_verts_cell_of_not_subset he₀ hC hnot)
          ⟨he'sub hz1, fun hV ↦ hzV' (hV_sub hV)⟩ (hsub hz1)
      · exact he'sub.trans
    let P' : SurfaceDiskPatch S :=
      { graph := G'
        cells := P.cells
        cell_disk := fun C hC ↦ by
          obtain ⟨e, hint, hfr, hfrl, hfre, ⟨v₁, hv₁, v₂, hv₂, hne, hv₁f, hv₂f⟩, hdisj⟩ :=
            P.cell_disk C hC
          refine ⟨e, hint, hfr, hlocus ▸ hfrl, fun e' he' ↦ ?_,
            ⟨v₁, hV_sub hv₁, v₂, hV_sub hv₂, hne, hv₁f, hv₂f⟩, hlocus ▸ hdisj⟩
          obtain ⟨ed, hed, hsub⟩ := he_map e' he'
          rcases hfre ed hed with hed_f | hdisj_f
          · exact Or.inl (hsub.trans hed_f)
          · refine Or.inr (hdisj_f.mono_left
              (show e' \ (G'.verts : Set S) ⊆ ed \ (P.graph.verts : Set S) from
                fun z ⟨hz1, hz2⟩ ↦ ⟨hsub hz1, fun hV ↦ hz2 (hV_sub hV)⟩))
        cell_disj := fun C₁ hC₁ C₂ hC₂ hne ↦ hlocus ▸ P.cell_disj C₁ hC₁ C₂ hC₂ hne
        edge_cells := fun e' he' ↦ by
          rcases (he_mem_iff e').mp he' with rfl | rfl | ⟨he'P, _⟩
          · rcases P.edge_cells e₀ he₀ with ⟨C, ⟨hC, hCe₀⟩, huniq⟩ |
              ⟨C₁, hC₁, C₂, hC₂, hne, h1C, h2C, hall⟩
            · exact Or.inl ⟨C, ⟨hC, (hcell_sub_iff C hC e' (Or.inl rfl)).mpr hCe₀⟩,
                fun C' ⟨hC', hC'e⟩ ↦ huniq C' ⟨hC', (hcell_sub_iff C' hC' e' (Or.inl rfl)).mp hC'e⟩⟩
            · exact Or.inr ⟨C₁, hC₁, C₂, hC₂, hne,
                (hcell_sub_iff C₁ hC₁ e' (Or.inl rfl)).mpr h1C,
                (hcell_sub_iff C₂ hC₂ e' (Or.inl rfl)).mpr h2C,
                fun C hC hCe ↦ hall C hC ((hcell_sub_iff C hC e' (Or.inl rfl)).mp hCe)⟩
          · rcases P.edge_cells e₀ he₀ with ⟨C, ⟨hC, hCe₀⟩, huniq⟩ |
              ⟨C₁, hC₁, C₂, hC₂, hne, h1C, h2C, hall⟩
            · exact Or.inl ⟨C, ⟨hC, (hcell_sub_iff C hC e' (Or.inr rfl)).mpr hCe₀⟩,
                fun C' ⟨hC', hC'e⟩ ↦ huniq C' ⟨hC', (hcell_sub_iff C' hC' e' (Or.inr rfl)).mp hC'e⟩⟩
            · exact Or.inr ⟨C₁, hC₁, C₂, hC₂, hne,
                (hcell_sub_iff C₁ hC₁ e' (Or.inr rfl)).mpr h1C,
                (hcell_sub_iff C₂ hC₂ e' (Or.inr rfl)).mpr h2C,
                fun C hC hCe ↦ hall C hC ((hcell_sub_iff C hC e' (Or.inr rfl)).mp hCe)⟩
          · exact P.edge_cells e' he'P }
    exact ⟨P', rfl, rfl, hV', hlocus, he_map⟩

/-- Subdividing a `SurfaceDiskPatch` at any finite set `W` of points on `P.graph.locus`. -/
theorem SurfaceDiskPatch.exists_subdivide_finset {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) (W : Finset S) (hW : (W : Set S) ⊆ P.graph.locus) :
    ∃ P' : SurfaceDiskPatch S,
      P'.cells = P.cells ∧
      P'.carrier = P.carrier ∧
      (P'.graph.verts : Set S) = (W : Set S) ∪ (P.graph.verts : Set S) ∧
      P'.graph.locus = P.graph.locus ∧
      ∀ e' ∈ P'.graph.edges, ∃ e ∈ P.graph.edges, e' ⊆ e := by
  classical
  induction W using Finset.induction_on generalizing P with
  | empty => exact ⟨P, rfl, rfl, by simp, rfl, fun e he ↦ ⟨e, he, Subset.rfl⟩⟩
  | @insert w s _ ih =>
    have hw : w ∈ P.graph.locus := hW (Finset.mem_coe.mpr (Finset.mem_insert_self w s))
    have hs : (s : Set S) ⊆ P.graph.locus :=
      (Finset.coe_subset.mpr (Finset.subset_insert w s)).trans hW
    obtain ⟨P₁, hC₁, hcar₁, hV₁, hL₁, hE₁⟩ := P.exists_subdivide_point hw
    obtain ⟨P₂, hC₂, hcar₂, hV₂, hL₂, hE₂⟩ := ih P₁ (hL₁.symm ▸ hs)
    refine ⟨P₂, hC₂.trans hC₁, hcar₂.trans hcar₁, ?_, hL₂.trans hL₁, fun e' he' ↦ ?_⟩
    · rw [hV₂, hV₁, Finset.coe_insert]; ext x; simp only [mem_union, mem_insert_iff]; tauto
    · obtain ⟨e₁, he₁, h1⟩ := hE₂ e' he'
      obtain ⟨e, he, h2⟩ := hE₁ e₁ he₁
      exact ⟨e, he, h1.trans h2⟩

/-- **Shared-Edge Matching Lemma on a Surface.** Two `SurfaceGraph`s covering a subset `A`
compatibly and having the same vertices on `A` have the exact same edges contained in `A`. -/
theorem SurfaceGraph.edges_on_subset_eq_of_verts_eq {S : Type*} [TopologicalSpace S] [T2Space S]
    {G₁ G₂ : SurfaceGraph S} {A : Set S}
    (hA₁ : A ⊆ G₁.locus) (hA₂ : A ⊆ G₂.locus)
    (hdich₁ : ∀ e ∈ G₁.edges, e ⊆ A ∨ Disjoint (e \ (G₁.verts : Set S)) A)
    (hdich₂ : ∀ e ∈ G₂.edges, e ⊆ A ∨ Disjoint (e \ (G₂.verts : Set S)) A)
    (hverts : (G₁.verts : Set S) ∩ A = (G₂.verts : Set S) ∩ A) :
    ∀ e : Set S, (e ∈ G₁.edges ∧ e ⊆ A) ↔ (e ∈ G₂.edges ∧ e ⊆ A) := by
  have hdir : ∀ (H₁ H₂ : SurfaceGraph S),
      A ⊆ H₂.locus →
      (∀ e ∈ H₂.edges, e ⊆ A ∨ Disjoint (e \ (H₂.verts : Set S)) A) →
      (H₁.verts : Set S) ∩ A = (H₂.verts : Set S) ∩ A →
      ∀ e ∈ H₁.edges, e ⊆ A → e ∈ H₂.edges ∧ e ⊆ A := by
    intro H₁ H₂ hcov₂ hd₂ hv e he₁ heA
    obtain ⟨z₀, hz₀e, hz₀V₁⟩ := H₁.edge_sdiff_verts_nonempty he₁
    have hz₀A : z₀ ∈ A := heA hz₀e
    have hz₀V₂ : z₀ ∉ (H₂.verts : Set S) := fun h ↦ hz₀V₁ ((hv.symm.subset ⟨h, hz₀A⟩).1)
    obtain ⟨e₂, he₂, hz₀e₂⟩ := mem_iUnion₂.mp (hcov₂ hz₀A)
    have he₂A : e₂ ⊆ A := (hd₂ e₂ he₂).resolve_right fun hd ↦
      disjoint_left.mp hd ⟨hz₀e₂, hz₀V₂⟩ hz₀A
    have hsub12 : e \ (H₁.verts : Set S) ⊆ e₂ := by
      classical
      let rest : Set S := ⋃ e' ∈ H₂.edges.erase e₂, e'
      have hrest_closed : IsClosed rest :=
        isClosed_biUnion_finset fun _ he' ↦ H₂.isClosed_edge (Finset.mem_erase.mp he').2
      have hcov : e \ (H₁.verts : Set S) ⊆ e₂ ∪ rest := fun z ⟨hze, _⟩ ↦ by
        obtain ⟨e', he', hze'⟩ := mem_iUnion₂.mp (hcov₂ (heA hze))
        by_cases hEq : e' = e₂
        · exact Or.inl (hEq ▸ hze')
        · exact Or.inr (mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨hEq, he'⟩, hze'⟩)
      have hdisj_er : Disjoint (e \ (H₁.verts : Set S)) (e₂ ∩ rest) := by
        rw [disjoint_left]
        rintro z ⟨hze, hzV₁⟩ ⟨hze₂, hzr⟩
        obtain ⟨e', he', hze'⟩ := mem_iUnion₂.mp hzr
        obtain ⟨hne, he'H₂⟩ := Finset.mem_erase.mp he'
        have hzV₂ : z ∈ (H₂.verts : Set S) := H₂.edge_disj e' he'H₂ e₂ he₂ hne ⟨hze', hze₂⟩
        exact hzV₁ (hv.symm.subset ⟨hzV₂, heA hze⟩).1
      by_contra hnot
      obtain ⟨z, hz, hznot⟩ := not_subset.mp hnot
      have hcov2 : e \ (H₁.verts : Set S) ⊆ e₂ᶜ ∪ restᶜ := fun w hw ↦ by
        by_contra hboth
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hboth
        exact disjoint_left.mp hdisj_er hw hboth
      obtain ⟨w, hw, hwn2, hwnr⟩ := (H₁.isConnected_edge_sdiff_verts he₁).isPreconnected e₂ᶜ restᶜ
        (H₂.isClosed_edge he₂).isOpen_compl hrest_closed.isOpen_compl hcov2 ⟨z, hz, hznot⟩
        ⟨z₀, ⟨hz₀e, hz₀V₁⟩, fun hr ↦ disjoint_left.mp hdisj_er ⟨hz₀e, hz₀V₁⟩ ⟨hz₀e₂, hr⟩⟩
      exact (hcov hw).elim hwn2 hwnr
    have hsub_cl : e ⊆ e₂ := by
      rw [← H₁.closure_edge_sdiff_verts he₁]
      exact (H₂.isClosed_edge he₂).closure_subset_iff.mpr hsub12
    have hsub21 : e₂ \ (H₂.verts : Set S) ⊆ e := by
      obtain ⟨a₂, _, b₂, _, _, γ₂, hγ₂, hγ₂_eq, hγ₂V⟩ := H₂.edge_arc e₂ he₂
      subst hγ₂_eq
      obtain ⟨a₁, ha₁V, b₁, hb₁V, hab₁, γ₁, _, hγ₁_eq, _⟩ := H₁.edge_arc e he₁
      have ha₁_end : a₁ ∈ ({a₂, b₂} : Set S) :=
        hγ₂V.subset ⟨hsub_cl (hγ₁_eq ▸ γ₁.source_mem_range),
          (hv.subset ⟨ha₁V, heA (hγ₁_eq ▸ γ₁.source_mem_range)⟩).1⟩
      have hb₁_end : b₁ ∈ ({a₂, b₂} : Set S) :=
        hγ₂V.subset ⟨hsub_cl (hγ₁_eq ▸ γ₁.target_mem_range),
          (hv.subset ⟨hb₁V, heA (hγ₁_eq ▸ γ₁.target_mem_range)⟩).1⟩
      have h0_mem : (0 : I) ∈ γ₂ ⁻¹' e := by
        change γ₂ 0 ∈ e; rw [γ₂.source, ← hγ₁_eq]
        rcases ha₁_end with rfl | rfl
        · exact γ₁.source_mem_range
        · rcases hb₁_end with rfl | hEq
          · exact γ₁.target_mem_range
          · exact (hab₁ hEq.symm).elim
      have h1_mem : (1 : I) ∈ γ₂ ⁻¹' e := by
        change γ₂ 1 ∈ e; rw [γ₂.target, ← hγ₁_eq]
        rcases ha₁_end with rfl | rfl
        · rcases hb₁_end with hEq | rfl
          · exact (hab₁ hEq.symm).elim
          · exact γ₁.target_mem_range
        · exact γ₁.source_mem_range
      let emb := γ₂.continuous.isClosedEmbedding hγ₂
      have hpre_conn : IsPreconnected (γ₂ ⁻¹' e) := by
        have himg : γ₂ '' (γ₂ ⁻¹' e) = e := image_preimage_eq_iff.mpr hsub_cl
        exact (emb.isInducing.isPreconnected_image (s := γ₂ ⁻¹' e)).mp
          (by rw [himg]; exact (H₁.isConnected_edge he₁).isPreconnected)
      rintro z ⟨⟨t, rfl⟩, -⟩
      exact hpre_conn.Icc_subset h0_mem h1_mem ⟨t.2.1, t.2.2⟩
    have hEq : e = e₂ := Subset.antisymm hsub_cl (by
      rw [← H₂.closure_edge_sdiff_verts he₂]
      exact (H₁.isClosed_edge he₁).closure_subset_iff.mpr hsub21)
    exact ⟨hEq ▸ he₂, heA⟩
  intro e
  exact ⟨fun ⟨h1, h2⟩ ↦ hdir G₁ G₂ hA₂ hdich₂ hverts e h1 h2,
    fun ⟨h1, h2⟩ ↦ hdir G₂ G₁ hA₁ hdich₁ hverts.symm e h1 h2⟩

end Homeomorph.MappingClassGroup
