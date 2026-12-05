module

public import PaperLib.Combinatorics.GraphMinor.BlockTreeDecomposition
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.Grid.RectGrid

/-!
# Meshes, Elementary Walls, and Tangles

This module develops elementary walls (`PaperLib.Combinatorics.Grid.elementaryWall`,
`PaperLib.SimpleGraph.IsWall`), meshes (`PaperLib.SimpleGraph.Mesh`,
`PaperLib.Combinatorics.Grid.rectGridGraphMesh`), tangle operations
(`PaperLib.SimpleGraph.IsTangleTruncation`, `PaperLib.SimpleGraph.tangleDelete`,
`PaperLib.SimpleGraph.meshTangle`, `PaperLib.SimpleGraph.cliqueMinorTangle`,
`PaperLib.SimpleGraph.blockTangle`, `PaperLib.SimpleGraph.IsLargeBlockOfTangle`), and control of
minor models by tangles and meshes (`PaperLib.SimpleGraph.IsControlledByTangle`,
`PaperLib.SimpleGraph.Mesh.IsLinkedTo`, `PaperLib.SimpleGraph.IsControlledByMesh`).
All proofs use standard Lean axioms only.

## Main definitions

* `PaperLib.Combinatorics.Grid.elementaryWallGrid`,
  `PaperLib.Combinatorics.Grid.elementaryWallVertices`,
  `PaperLib.Combinatorics.Grid.elementaryWall`, `PaperLib.SimpleGraph.IsWall`:
  elementary $(n \times m)$-walls and topological-minor wall containment.
* `PaperLib.SimpleGraph.Mesh`, `PaperLib.SimpleGraph.Mesh.horizSet`,
  `PaperLib.SimpleGraph.Mesh.vertSet`, `PaperLib.SimpleGraph.Mesh.vertexSet`,
  `PaperLib.SimpleGraph.Mesh.graph`, `PaperLib.SimpleGraph.Mesh.IsBipartite`,
  `PaperLib.SimpleGraph.Mesh.IsSubmesh`: $(n \times m)$-meshes, union graphs, bipartiteness, and
  submeshes.
* `PaperLib.Combinatorics.Grid.rectGridRowWalk`, `PaperLib.Combinatorics.Grid.rectGridColWalk`,
  `PaperLib.Combinatorics.Grid.rectGridGraphMesh`: canonical $(n \times m)$-mesh in
  `Combinatorics.Grid.rectGridGraph`.
* `PaperLib.SimpleGraph.IsTangleTruncation`, `PaperLib.SimpleGraph.tangleDelete`,
  `PaperLib.SimpleGraph.meshTangle`, `PaperLib.SimpleGraph.cliqueMinorTangle`,
  `PaperLib.SimpleGraph.blockTangle`, `PaperLib.SimpleGraph.IsLargeBlockOfTangle`:
  tangle truncation, vertex deletion, mesh tangles, clique-minor tangles, and large blocks.
* `PaperLib.SimpleGraph.IsControlledByTangle`, `PaperLib.SimpleGraph.Mesh.IsLinkedTo`,
  `PaperLib.SimpleGraph.IsControlledByMesh`: control of minor models by tangles and meshes.

## Main results

* `PaperLib.Combinatorics.Grid.isBipartite_elementaryWall`,
  `PaperLib.SimpleGraph.isWall_rectGridGraph`, `PaperLib.SimpleGraph.IsWall.mono`,
  `PaperLib.SimpleGraph.IsWall.isMinor`: bipartiteness and minor properties of elementary walls.
* `PaperLib.SimpleGraph.Mesh.inter_nonempty`, `PaperLib.SimpleGraph.Mesh.inter_graph_connected`,
  `PaperLib.SimpleGraph.Mesh.inter_connected`,
  `PaperLib.SimpleGraph.Mesh.isBipartite_of_isBipartite`,
  `PaperLib.Combinatorics.Grid.rectGridGraphMesh_isBipartite`: mesh intersection connectivity and
  bipartiteness.
* `PaperLib.SimpleGraph.IsTangle.tangleDelete`: vertex-deletion stability of tangles on
  `G.induce Xᶜ`.
* `PaperLib.SimpleGraph.Mesh.isTangle_meshTangle`,
  `PaperLib.SimpleGraph.Mesh.isTangle_meshTangle_three`: tangle axioms for mesh tangles.
* `PaperLib.SimpleGraph.IsMinorModel.isTangle_cliqueMinorTangle`,
  `PaperLib.SimpleGraph.not_isTangle_completeGraph_of_lt`: clique-minor tangles and sharp order
  threshold.
* `PaperLib.SimpleGraph.blockTangle_isTangle`,
  `PaperLib.SimpleGraph.IsTangle.eq_of_isLargeBlockOfTangle`: block tangles and uniqueness of the
  large block.
* `PaperLib.SimpleGraph.Mesh.isLinkedTo_of_forall_hasXYLinkage`,
  `PaperLib.SimpleGraph.Mesh.isLinkedTo_of_le_minXYSepOrder`,
  `PaperLib.SimpleGraph.Mesh.IsLinkedTo.not_subset_left_of_mem_meshTangle`,
  `PaperLib.SimpleGraph.IsControlledByMesh.isControlledByTangle`: Menger linkage sufficiency and
  tangle control from mesh control.

## References

* Reinhard Diestel, *Graph Theory*, 6th edition, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.
* Bojan Mohar and Carsten Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001,
  doi:10.56021/9780801866890.
* Neil Robertson and Paul D. Seymour, *Graph Minors. X. Obstructions to tree-decomposition*,
  *J. Combin. Theory Ser. B* **52** (1991), no. 2, 153–190,
  doi:10.1016/0095-8956(91)90061-N.
* Neil Robertson and Paul D. Seymour, *Graph Minors. XIII. The Disjoint Paths Problem*,
  *J. Combin. Theory Ser. B* **63** (1995), no. 1, 65–110,
  doi:10.1006/jctb.1995.1006.
* Ken-ichi Kawarabayashi, Robin Thomas, and Paul Wollan, *A new proof of the flat wall theorem*,
  *J. Combin. Theory Ser. B* **129** (2018), 204–238,
  doi:10.1016/j.jctb.2017.09.006.
-/

public section

universe u

namespace PaperLib

namespace Combinatorics.Grid

open _root_.Combinatorics.Grid

/-! ### Elementary walls -/

/-- The $(n \times 2m)$-grid without vertical edges `{(i, j), (i + 1, j)}` where
`i % 2 ≠ j % 2`. -/
@[expose] def elementaryWallGrid (n m : ℕ) : _root_.SimpleGraph (Fin n × Fin (2 * m)) where
  Adj u v := (rectGridGraph n (2 * m)).Adj u v ∧
    (u.2 = v.2 → min (u.1 : ℕ) (v.1 : ℕ) % 2 = (u.2 : ℕ) % 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hc ↦ by rw [min_comm, hc]; exact h.2 hc.symm⟩⟩
  loopless := ⟨fun u h ↦ (rectGridGraph n (2 * m)).loopless.irrefl u h.1⟩

/-- Adjacency characterization in `PaperLib.Combinatorics.Grid.elementaryWallGrid`. -/
@[simp, grind =] lemma elementaryWallGrid_adj {n m : ℕ} {u v : Fin n × Fin (2 * m)} :
    (elementaryWallGrid n m).Adj u v ↔ (rectGridGraph n (2 * m)).Adj u v ∧
      (u.2 = v.2 → min (u.1 : ℕ) (v.1 : ℕ) % 2 = (u.2 : ℕ) % 2) := Iff.rfl

/-- Adjacency in `PaperLib.Combinatorics.Grid.elementaryWallGrid` is decidable. -/
instance instDecidableRelElementaryWallGridAdj (n m : ℕ) :
    DecidableRel (elementaryWallGrid n m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((rectGridGraph n (2 * m)).Adj u v ∧
    (u.2 = v.2 → min (u.1 : ℕ) (v.1 : ℕ) % 2 = (u.2 : ℕ) % 2)))

/-- `elementaryWallGrid n m` is a spanning subgraph of `rectGridGraph n (2 * m)`. -/
theorem elementaryWallGrid_le_rectGridGraph (n m : ℕ) :
    elementaryWallGrid n m ≤ rectGridGraph n (2 * m) := fun _ _ h ↦ h.1

/-- Every `elementaryWallGrid n m` is bipartite. -/
theorem isBipartite_elementaryWallGrid (n m : ℕ) : (elementaryWallGrid n m).IsBipartite :=
  let ⟨c⟩ := isBipartite_rectGridGraph n (2 * m)
  ⟨c.comp (_root_.SimpleGraph.Hom.ofLE (elementaryWallGrid_le_rectGridGraph n m))⟩

/-- Vertices of `elementaryWallGrid n m` of degree at least $2$. -/
@[expose] def elementaryWallVertices (n m : ℕ) : Set (Fin n × Fin (2 * m)) :=
  {v | 2 ≤ (elementaryWallGrid n m).degree v}

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.elementaryWallVertices`. -/
lemma elementaryWallVertices_def (n m : ℕ) :
    elementaryWallVertices n m = {v | 2 ≤ (elementaryWallGrid n m).degree v} := rfl

/-- Membership characterization for `PaperLib.Combinatorics.Grid.elementaryWallVertices`. -/
@[simp, grind =] lemma mem_elementaryWallVertices_iff {n m : ℕ} {v : Fin n × Fin (2 * m)} :
    v ∈ elementaryWallVertices n m ↔ 2 ≤ (elementaryWallGrid n m).degree v := Iff.rfl

/-- The elementary $(n \times m)$-wall obtained by deleting vertices of degree at most $1$. -/
@[expose] def elementaryWall (n m : ℕ) : _root_.SimpleGraph (elementaryWallVertices n m) :=
  (elementaryWallGrid n m).induce (elementaryWallVertices n m)

/-- Definitional unfolding of `PaperLib.Combinatorics.Grid.elementaryWall`. -/
lemma elementaryWall_def (n m : ℕ) :
    elementaryWall n m = (elementaryWallGrid n m).induce (elementaryWallVertices n m) := rfl

/-- Adjacency characterization in `PaperLib.Combinatorics.Grid.elementaryWall`. -/
@[simp, grind =] lemma elementaryWall_adj {n m : ℕ} {u v : elementaryWallVertices n m} :
    (elementaryWall n m).Adj u v ↔ (elementaryWallGrid n m).Adj u.1 v.1 := Iff.rfl

/-- Every elementary $(n \times m)$-wall is bipartite. -/
theorem isBipartite_elementaryWall (n m : ℕ) : (elementaryWall n m).IsBipartite :=
  let ⟨c⟩ := isBipartite_elementaryWallGrid n m
  ⟨c.comp (_root_.SimpleGraph.Embedding.induce (elementaryWallVertices n m)).toHom⟩

end Combinatorics.Grid

namespace SimpleGraph

open _root_.SimpleGraph

variable {V : Type u}

/-! ### Walls as topological minors -/

section WallSection
open PaperLib.Combinatorics.Grid
open _root_.Combinatorics.Grid

/-- A graph `G` contains an $(n \times m)$-wall if `elementaryWall n m` is a topological minor. -/
@[expose] def IsWall (G : SimpleGraph V) (n m : ℕ) : Prop :=
  IsTopologicalMinor (elementaryWall n m) G

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsWall`. -/
lemma isWall_def (G : SimpleGraph V) (n m : ℕ) :
    IsWall G n m = IsTopologicalMinor (elementaryWall n m) G := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsWall`. -/
@[grind =] lemma isWall_iff {G : SimpleGraph V} {n m : ℕ} :
    IsWall G n m ↔ IsTopologicalMinor (elementaryWall n m) G := Iff.rfl

/-- The elementary $(n \times m)$-wall contains an $(n \times m)$-wall. -/
theorem isWall_elementaryWall (n m : ℕ) : IsWall (elementaryWall n m) n m :=
  IsTopologicalMinor.refl _

/-- The pre-trimmed elementary wall grid contains an $(n \times m)$-wall. -/
theorem isWall_elementaryWallGrid (n m : ℕ) : IsWall (elementaryWallGrid n m) n m :=
  (SimpleGraph.Embedding.induce (elementaryWallVertices n m)).toCopy.isTopologicalMinor

/-- The $(n \times 2m)$-grid contains an $(n \times m)$-wall. -/
theorem isWall_rectGridGraph (n m : ℕ) : IsWall (rectGridGraph n (2 * m)) n m :=
  (isWall_elementaryWallGrid n m).trans
    (SimpleGraph.Copy.ofLE _ _ (elementaryWallGrid_le_rectGridGraph n m)).isTopologicalMinor

/-- Containing an $(n \times m)$-wall is monotone with respect to supergraphs. -/
theorem IsWall.mono {G₁ G₂ : SimpleGraph V} {n m : ℕ} (hle : G₁ ≤ G₂) (h : IsWall G₁ n m) :
    IsWall G₂ n m := h.trans (SimpleGraph.Copy.ofLE G₁ G₂ hle).isTopologicalMinor

/-- Every graph containing an $(n \times m)$-wall has `elementaryWall n m` as a minor. -/
theorem IsWall.isMinor {G : SimpleGraph V} {n m : ℕ} (h : IsWall G n m) :
    IsMinor (elementaryWall n m) G := IsTopologicalMinor.isMinor h

end WallSection

/-! ### Meshes -/

/-- An $(n \times m)$-mesh in `G`: $n$ pairwise vertex-disjoint horizontal paths and $m$ pairwise
vertex-disjoint vertical paths meeting in order along shared intersection paths. -/
structure Mesh (G : SimpleGraph V) (n m : ℕ) where
  /-- Starting vertex of each horizontal path. -/
  horizStart : Fin n → V
  /-- Ending vertex of each horizontal path. -/
  horizEnd : Fin n → V
  /-- The $n$ horizontal walks in `G`. -/
  horiz : ∀ i : Fin n, G.Walk (horizStart i) (horizEnd i)
  /-- Each horizontal walk is a simple path. -/
  horiz_isPath : ∀ i : Fin n, (horiz i).IsPath
  /-- Horizontal paths are pairwise vertex-disjoint. -/
  horiz_disjoint : Pairwise fun i₁ i₂ ↦
    Disjoint {v : V | v ∈ (horiz i₁).support} {v : V | v ∈ (horiz i₂).support}
  /-- Starting vertex of each vertical path. -/
  vertStart : Fin m → V
  /-- Ending vertex of each vertical path. -/
  vertEnd : Fin m → V
  /-- The $m$ vertical walks in `G`. -/
  vert : ∀ j : Fin m, G.Walk (vertStart j) (vertEnd j)
  /-- Each vertical walk is a simple path. -/
  vert_isPath : ∀ j : Fin m, (vert j).IsPath
  /-- Vertical paths are pairwise vertex-disjoint. -/
  vert_disjoint : Pairwise fun j₁ j₂ ↦
    Disjoint {v : V | v ∈ (vert j₁).support} {v : V | v ∈ (vert j₂).support}
  /-- Every horizontal path meets every vertical path in a nonempty path shared by both walks. -/
  inter_isPath : ∀ (i : Fin n) (j : Fin m), ∃ (a b : V) (q : G.Walk a b), q.IsPath ∧
    (∀ v : V, v ∈ q.support ↔ v ∈ (horiz i).support ∧ v ∈ (vert j).support) ∧
    (∀ e ∈ q.edges, e ∈ (horiz i).edges ∧ e ∈ (vert j).edges)
  /-- Each horizontal path visits `vert 0, ..., vert (m - 1)` in strictly increasing order. -/
  horiz_order : ∀ (i : Fin n) ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ →
    ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ (horiz i).length → k₂ ≤ (horiz i).length →
      (horiz i).getVert k₁ ∈ (vert j₁).support →
      (horiz i).getVert k₂ ∈ (vert j₂).support → k₁ < k₂
  /-- Each vertical path visits `horiz 0, ..., horiz (n - 1)` in strictly increasing order. -/
  vert_order : ∀ (j : Fin m) ⦃i₁ i₂ : Fin n⦄, i₁ < i₂ →
    ∀ ⦃k₁ k₂ : ℕ⦄, k₁ ≤ (vert j).length → k₂ ≤ (vert j).length →
      (vert j).getVert k₁ ∈ (horiz i₁).support →
      (vert j).getVert k₂ ∈ (horiz i₂).support → k₁ < k₂

namespace Mesh
variable {G : SimpleGraph V} {n m w h : ℕ}

/-- The vertex set of the $i$-th horizontal path of a mesh. -/
@[expose] def horizSet (M : Mesh G n m) (i : Fin n) : Set V := {v : V | v ∈ (M.horiz i).support}

/-- Definitional unfolding of `PaperLib.SimpleGraph.Mesh.horizSet`. -/
lemma horizSet_def (M : Mesh G n m) (i : Fin n) :
    M.horizSet i = {v : V | v ∈ (M.horiz i).support} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.Mesh.horizSet`. -/
@[simp, grind =] lemma mem_horizSet_iff {M : Mesh G n m} {i : Fin n} {v : V} :
    v ∈ M.horizSet i ↔ v ∈ (M.horiz i).support := Iff.rfl

/-- The vertex set of the $j$-th vertical path of a mesh. -/
@[expose] def vertSet (M : Mesh G n m) (j : Fin m) : Set V := {v : V | v ∈ (M.vert j).support}

/-- Definitional unfolding of `PaperLib.SimpleGraph.Mesh.vertSet`. -/
lemma vertSet_def (M : Mesh G n m) (j : Fin m) :
    M.vertSet j = {v : V | v ∈ (M.vert j).support} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.Mesh.vertSet`. -/
@[simp, grind =] lemma mem_vertSet_iff {M : Mesh G n m} {j : Fin m} {v : V} :
    v ∈ M.vertSet j ↔ v ∈ (M.vert j).support := Iff.rfl

/-- Every horizontal path of a mesh has nonempty vertex set. -/
theorem horizSet_nonempty (M : Mesh G n m) (i : Fin n) : (M.horizSet i).Nonempty :=
  ⟨M.horizStart i, Walk.start_mem_support _⟩

/-- Every vertical path of a mesh has nonempty vertex set. -/
theorem vertSet_nonempty (M : Mesh G n m) (j : Fin m) : (M.vertSet j).Nonempty :=
  ⟨M.vertStart j, Walk.start_mem_support _⟩

/-- Every horizontal path meets every vertical path in a nonempty set of vertices. -/
theorem inter_nonempty (M : Mesh G n m) (i : Fin n) (j : Fin m) :
    (M.horizSet i ∩ M.vertSet j).Nonempty :=
  let ⟨a, _, q, _, hsupp, _⟩ := M.inter_isPath i j
  ⟨a, (hsupp a).mp (Walk.start_mem_support q)⟩

/-- The union of all vertex sets of horizontal and vertical paths of a mesh. -/
@[expose] def vertexSet (M : Mesh G n m) : Set V :=
  (⋃ i : Fin n, M.horizSet i) ∪ (⋃ j : Fin m, M.vertSet j)

/-- Definitional unfolding of `PaperLib.SimpleGraph.Mesh.vertexSet`. -/
lemma vertexSet_def (M : Mesh G n m) :
    M.vertexSet = (⋃ i : Fin n, M.horizSet i) ∪ (⋃ j : Fin m, M.vertSet j) := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.Mesh.vertexSet`. -/
@[grind =] lemma mem_vertexSet_iff {M : Mesh G n m} {v : V} :
    v ∈ M.vertexSet ↔ (∃ i : Fin n, v ∈ M.horizSet i) ∨ (∃ j : Fin m, v ∈ M.vertSet j) := by
  simp [vertexSet_def]

/-- The union subgraph of a mesh `M` on `M.vertexSet`. -/
@[expose] def graph (M : Mesh G n m) : SimpleGraph M.vertexSet where
  Adj u v := (∃ i : Fin n, s(u.1, v.1) ∈ (M.horiz i).edges) ∨
    (∃ j : Fin m, s(u.1, v.1) ∈ (M.vert j).edges)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, by rwa [Sym2.eq_swap]⟩)
    (fun ⟨j, hj⟩ ↦ Or.inr ⟨j, by rwa [Sym2.eq_swap]⟩)⟩
  loopless := ⟨fun u h ↦ h.elim
    (fun ⟨i, hi⟩ ↦ G.loopless.irrefl u.1 ((M.horiz i).edges_subset_edgeSet hi))
    (fun ⟨j, hj⟩ ↦ G.loopless.irrefl u.1 ((M.vert j).edges_subset_edgeSet hj))⟩

/-- Adjacency characterization in `PaperLib.SimpleGraph.Mesh.graph`. -/
@[simp, grind =] lemma graph_adj {M : Mesh G n m} {u v : M.vertexSet} :
    M.graph.Adj u v ↔ (∃ i : Fin n, s(u.1, v.1) ∈ (M.horiz i).edges) ∨
      (∃ j : Fin m, s(u.1, v.1) ∈ (M.vert j).edges) := Iff.rfl

/-- Every edge of `M.graph` is an edge of `G.induce M.vertexSet`. -/
theorem graph_le_induce (M : Mesh G n m) : M.graph ≤ G.induce M.vertexSet := fun _ _ h ↦
  h.elim (fun ⟨i, hi⟩ ↦ (M.horiz i).edges_subset_edgeSet hi)
    (fun ⟨j, hj⟩ ↦ (M.vert j).edges_subset_edgeSet hj)

private lemma inter_walk_reachable (M : Mesh G n m) (i : Fin n) (j : Fin m)
    {u v : V} (r : G.Walk u v)
    (hsupp : ∀ x ∈ r.support, x ∈ M.horizSet i ∩ M.vertSet j)
    (hedge : ∀ e ∈ r.edges, e ∈ (M.horiz i).edges ∧ e ∈ (M.vert j).edges)
    {z : V} (hz : z ∈ r.support) :
    (M.graph.induce {w : M.vertexSet | w.1 ∈ M.horizSet i ∩ M.vertSet j}).Reachable
      ⟨⟨u, mem_vertexSet_iff.mpr (Or.inl ⟨i, (hsupp u (Walk.start_mem_support r)).1⟩)⟩,
        hsupp u (Walk.start_mem_support r)⟩
      ⟨⟨z, mem_vertexSet_iff.mpr (Or.inl ⟨i, (hsupp z hz).1⟩)⟩, hsupp z hz⟩ := by
  induction r with
  | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz; exact Reachable.refl _
  | @cons a b c hab r' ih =>
      rcases List.mem_cons.mp (Walk.support_cons hab r' ▸ hz) with rfl | hz'
      · exact Reachable.refl _
      · have hadj : (M.graph.induce {w : M.vertexSet | w.1 ∈ M.horizSet i ∩ M.vertSet j}).Adj
            ⟨⟨a, mem_vertexSet_iff.mpr (Or.inl ⟨i, (hsupp a (Walk.start_mem_support _)).1⟩)⟩,
              hsupp a (Walk.start_mem_support _)⟩
            ⟨⟨b, mem_vertexSet_iff.mpr (Or.inl ⟨i, (hsupp b (by simp)).1⟩)⟩,
              hsupp b (by simp)⟩ :=
          Or.inl ⟨i, (hedge s(a, b) (by simp)).1⟩
        exact hadj.reachable.trans
          (ih (fun x hx ↦ hsupp x (List.mem_cons_of_mem a hx))
            (fun e he ↦ hedge e (List.mem_cons_of_mem s(a, b) he)) hz')

/-- In `M.graph`, every intersection `M.horizSet i ∩ M.vertSet j` induces a connected subgraph. -/
theorem inter_graph_connected (M : Mesh G n m) (i : Fin n) (j : Fin m) :
    (M.graph.induce {v : M.vertexSet | v.1 ∈ M.horizSet i ∩ M.vertSet j}).Connected := by
  obtain ⟨a, b, q, _, hsupp, hedge⟩ := M.inter_isPath i j
  have hsupp' : ∀ x ∈ q.support, x ∈ M.horizSet i ∩ M.vertSet j := fun x hx ↦ (hsupp x).mp hx
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨⟨a, mem_vertexSet_iff.mpr
    (Or.inl ⟨i, ((hsupp a).mp (Walk.start_mem_support q)).1⟩)⟩,
    (hsupp a).mp (Walk.start_mem_support q)⟩⟩ }
  have hu := inter_walk_reachable M i j q hsupp' hedge ((hsupp u.1.1).mpr u.2)
  have hv := inter_walk_reachable M i j q hsupp' hedge ((hsupp v.1.1).mpr v.2)
  rw [show (⟨⟨u.1.1, mem_vertexSet_iff.mpr (Or.inl ⟨i, u.2.1⟩)⟩, u.2⟩ :
      {w : M.vertexSet // w.1 ∈ M.horizSet i ∩ M.vertSet j}) = u from
    Subtype.ext (Subtype.ext rfl)] at hu
  rw [show (⟨⟨v.1.1, mem_vertexSet_iff.mpr (Or.inl ⟨i, v.2.1⟩)⟩, v.2⟩ :
      {w : M.vertexSet // w.1 ∈ M.horizSet i ∩ M.vertSet j}) = v from
    Subtype.ext (Subtype.ext rfl)] at hv
  exact hu.symm.trans hv

/-- Every horizontal path meets every vertical path in a connected induced subgraph of `G`. -/
theorem inter_connected (M : Mesh G n m) (i : Fin n) (j : Fin m) :
    (G.induce (M.horizSet i ∩ M.vertSet j)).Connected := by
  have hc := M.inter_graph_connected i j
  let f : M.graph.induce {v : M.vertexSet | v.1 ∈ M.horizSet i ∩ M.vertSet j} →g
      G.induce (M.horizSet i ∩ M.vertSet j) :=
    ⟨fun v ↦ ⟨v.1.1, v.2⟩, fun h ↦ M.graph_le_induce h⟩
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨f hc.nonempty.some⟩ }
  obtain ⟨p⟩ := hc.preconnected
    ⟨⟨u.1, mem_vertexSet_iff.mpr (Or.inl ⟨i, u.2.1⟩)⟩, u.2⟩
    ⟨⟨v.1, mem_vertexSet_iff.mpr (Or.inl ⟨i, v.2.1⟩)⟩, v.2⟩
  exact ⟨p.map f⟩

/-- A mesh is *bipartite* if its union graph `M.graph` is bipartite. -/
@[expose] def IsBipartite (M : Mesh G n m) : Prop := M.graph.IsBipartite

/-- Definitional unfolding of `PaperLib.SimpleGraph.Mesh.IsBipartite`. -/
lemma isBipartite_def (M : Mesh G n m) : M.IsBipartite = M.graph.IsBipartite := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.Mesh.IsBipartite`. -/
@[simp, grind =] lemma isBipartite_iff {M : Mesh G n m} :
    M.IsBipartite ↔ M.graph.IsBipartite := Iff.rfl

/-- Every mesh in a bipartite graph is bipartite. -/
theorem isBipartite_of_isBipartite (M : Mesh G n m) (hG : G.IsBipartite) : M.IsBipartite :=
  let ⟨c⟩ := hG
  ⟨c.comp ((SimpleGraph.Embedding.induce M.vertexSet).toHom.comp
    (SimpleGraph.Hom.ofLE M.graph_le_induce))⟩

/-- A mesh `M'` is a *submesh* of `M` if every horizontal (resp. vertical) path of `M'` is a
subpath (up to reversal) of some horizontal (resp. vertical) path of `M`. -/
@[expose] def IsSubmesh {n' m' n m : ℕ} (M' : Mesh G n' m') (M : Mesh G n m) : Prop :=
  (∀ i' : Fin n', ∃ i : Fin n, (M'.horiz i').support <:+: (M.horiz i).support ∨
    (M'.horiz i').support <:+: (M.horiz i).support.reverse) ∧
  (∀ j' : Fin m', ∃ j : Fin m, (M'.vert j').support <:+: (M.vert j).support ∨
    (M'.vert j').support <:+: (M.vert j).support.reverse)

/-- Definitional unfolding of `PaperLib.SimpleGraph.Mesh.IsSubmesh`. -/
lemma isSubmesh_def {n' m' n m : ℕ} (M' : Mesh G n' m') (M : Mesh G n m) :
    M'.IsSubmesh M = ((∀ i' : Fin n', ∃ i : Fin n,
      (M'.horiz i').support <:+: (M.horiz i).support ∨
      (M'.horiz i').support <:+: (M.horiz i).support.reverse) ∧
      (∀ j' : Fin m', ∃ j : Fin m, (M'.vert j').support <:+: (M.vert j).support ∨
        (M'.vert j').support <:+: (M.vert j).support.reverse)) := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.Mesh.IsSubmesh`. -/
@[grind =] lemma isSubmesh_iff {n' m' n m : ℕ} {M' : Mesh G n' m'} {M : Mesh G n m} :
    M'.IsSubmesh M ↔ (∀ i' : Fin n', ∃ i : Fin n,
      (M'.horiz i').support <:+: (M.horiz i).support ∨
      (M'.horiz i').support <:+: (M.horiz i).support.reverse) ∧
      (∀ j' : Fin m', ∃ j : Fin m, (M'.vert j').support <:+: (M.vert j).support ∨
        (M'.vert j').support <:+: (M.vert j).support.reverse) := Iff.rfl

/-- Every mesh is a submesh of itself. -/
theorem IsSubmesh.refl (M : Mesh G n m) : M.IsSubmesh M :=
  ⟨fun i ↦ ⟨i, Or.inl List.infix_rfl⟩, fun j ↦ ⟨j, Or.inl List.infix_rfl⟩⟩

private lemma infix_or_rev_trans {α : Type*} {l₁ l₂ l₃ : List α}
    (h₁₂ : l₁ <:+: l₂ ∨ l₁ <:+: l₂.reverse) (h₂₃ : l₂ <:+: l₃ ∨ l₂ <:+: l₃.reverse) :
    l₁ <:+: l₃ ∨ l₁ <:+: l₃.reverse := by
  rcases h₁₂ with h₁₂ | h₁₂ <;> rcases h₂₃ with h₂₃ | h₂₃
  exacts [Or.inl (h₁₂.trans h₂₃), Or.inr (h₁₂.trans h₂₃),
    Or.inr (h₁₂.trans (List.reverse_infix.mpr h₂₃)),
    Or.inl (h₁₂.trans (by simpa using List.reverse_infix.mpr h₂₃))]

/-- The submesh relation is transitive. -/
theorem IsSubmesh.trans {n₁ m₁ n₂ m₂ n₃ m₃ : ℕ} {M₁ : Mesh G n₁ m₁} {M₂ : Mesh G n₂ m₂}
    {M₃ : Mesh G n₃ m₃} (h₁₂ : M₁.IsSubmesh M₂) (h₂₃ : M₂.IsSubmesh M₃) : M₁.IsSubmesh M₃ :=
  ⟨fun i₁ ↦ let ⟨i₂, h1⟩ := h₁₂.1 i₁; let ⟨i₃, h2⟩ := h₂₃.1 i₂; ⟨i₃, infix_or_rev_trans h1 h2⟩,
    fun j₁ ↦ let ⟨j₂, h1⟩ := h₁₂.2 j₁; let ⟨j₃, h2⟩ := h₂₃.2 j₂; ⟨j₃, infix_or_rev_trans h1 h2⟩⟩

/-- A submesh has vertex set contained in the ambient mesh. -/
theorem IsSubmesh.vertexSet_subset {n' m' n m : ℕ} {M' : Mesh G n' m'} {M : Mesh G n m}
    (hsub : M'.IsSubmesh M) : M'.vertexSet ⊆ M.vertexSet := fun _ hv ↦ by
  simp only [mem_vertexSet_iff, mem_horizSet_iff, mem_vertSet_iff] at hv ⊢
  rcases hv with ⟨i', hi'⟩ | ⟨j', hj'⟩
  · obtain ⟨i, hi | hi⟩ := hsub.1 i'
    exacts [Or.inl ⟨i, hi.subset hi'⟩, Or.inl ⟨i, List.mem_reverse.mp (hi.subset hi')⟩]
  · obtain ⟨j, hj | hj⟩ := hsub.2 j'
    exacts [Or.inr ⟨j, hj.subset hj'⟩, Or.inr ⟨j, List.mem_reverse.mp (hj.subset hj')⟩]

end Mesh

end SimpleGraph

namespace Combinatorics.Grid

open _root_.Combinatorics.Grid
open PaperLib.SimpleGraph

/-! ### Canonical mesh in a rectangular grid -/

/-- Horizontal walk along row `i` of `rectGridGraph n m` from column `0` to column `k`. -/
@[expose] def rectGridRowWalk (n m : ℕ) (i : Fin n) :
    ∀ (k : ℕ) (h : k < m), (rectGridGraph n m).Walk (i, ⟨0, by omega⟩) (i, ⟨k, h⟩)
  | 0, _ => .nil
  | k + 1, h => (rectGridRowWalk n m i k (by omega)).concat
      (by rw [rectGridGraph_adj_iff]; exact Or.inl ⟨rfl, Or.inl rfl⟩)

/-- Vertical walk along column `j` of `rectGridGraph n m` from row `0` to row `k`. -/
@[expose] def rectGridColWalk (n m : ℕ) (j : Fin m) :
    ∀ (k : ℕ) (h : k < n), (rectGridGraph n m).Walk (⟨0, by omega⟩, j) (⟨k, h⟩, j)
  | 0, _ => .nil
  | k + 1, h => (rectGridColWalk n m j k (by omega)).concat
      (by rw [rectGridGraph_adj_iff]; exact Or.inr ⟨rfl, Or.inl rfl⟩)

private lemma rectGridRowWalk_support (n m : ℕ) (i : Fin n) (k : ℕ) (h : k < m) :
    (rectGridRowWalk n m i k h).support =
      List.ofFn fun t : Fin (k + 1) ↦ (i, (⟨t.1, by omega⟩ : Fin m)) := by
  induction k with
  | zero => simp [rectGridRowWalk]
  | succ k ih =>
      rw [rectGridRowWalk, _root_.SimpleGraph.Walk.support_concat, ih (by omega),
        ← List.concat_eq_append]
      exact (List.ofFn_succ' (fun t : Fin (k + 2) ↦ (i, (⟨t.1, by omega⟩ : Fin m)))).symm

private lemma rectGridColWalk_support (n m : ℕ) (j : Fin m) (k : ℕ) (h : k < n) :
    (rectGridColWalk n m j k h).support =
      List.ofFn fun t : Fin (k + 1) ↦ ((⟨t.1, by omega⟩ : Fin n), j) := by
  induction k with
  | zero => simp [rectGridColWalk]
  | succ k ih =>
      rw [rectGridColWalk, _root_.SimpleGraph.Walk.support_concat, ih (by omega),
        ← List.concat_eq_append]
      exact (List.ofFn_succ' (fun t : Fin (k + 2) ↦ ((⟨t.1, by omega⟩ : Fin n), j))).symm

private lemma mem_rectGridRowWalk_support (n m : ℕ) (i : Fin n) (hm : 0 < m)
    {v : Fin n × Fin m} : v ∈ (rectGridRowWalk n m i (m - 1) (by omega)).support ↔ v.1 = i := by
  rw [rectGridRowWalk_support, List.mem_ofFn]
  exact ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hv ↦ ⟨⟨v.2.1, by omega⟩, Prod.ext hv.symm rfl⟩⟩

private lemma mem_rectGridColWalk_support (n m : ℕ) (j : Fin m) (hn : 0 < n)
    {v : Fin n × Fin m} : v ∈ (rectGridColWalk n m j (n - 1) (by omega)).support ↔ v.2 = j := by
  rw [rectGridColWalk_support, List.mem_ofFn]
  exact ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hv ↦ ⟨⟨v.1.1, by omega⟩, Prod.ext rfl hv.symm⟩⟩

/-- The canonical $(n \times m)$-mesh in `rectGridGraph n m` for $n, m \ge 1$. -/
def rectGridGraphMesh (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Mesh (rectGridGraph n m) n m where
  horizStart i := (i, ⟨0, by omega⟩)
  horizEnd i := (i, ⟨m - 1, by omega⟩)
  horiz i := rectGridRowWalk n m i (m - 1) (by omega)
  horiz_isPath i := by
    rw [_root_.SimpleGraph.Walk.isPath_def, rectGridRowWalk_support, List.nodup_ofFn]
    exact fun _ _ h ↦ Fin.ext (congrArg (fun p : Fin n × Fin m ↦ (p.2 : ℕ)) h)
  horiz_disjoint _ _ hne := Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne (((mem_rectGridRowWalk_support n m _ hm).mp h1).symm.trans
      ((mem_rectGridRowWalk_support n m _ hm).mp h2))
  vertStart j := (⟨0, by omega⟩, j)
  vertEnd j := (⟨n - 1, by omega⟩, j)
  vert j := rectGridColWalk n m j (n - 1) (by omega)
  vert_isPath j := by
    rw [_root_.SimpleGraph.Walk.isPath_def, rectGridColWalk_support, List.nodup_ofFn]
    exact fun _ _ h ↦ Fin.ext (congrArg (fun p : Fin n × Fin m ↦ (p.1 : ℕ)) h)
  vert_disjoint _ _ hne := Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne (((mem_rectGridColWalk_support n m _ hn).mp h1).symm.trans
      ((mem_rectGridColWalk_support n m _ hn).mp h2))
  inter_isPath i j := ⟨(i, j), (i, j), .nil, _root_.SimpleGraph.Walk.IsPath.nil,
    fun v ↦ by
      rw [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton,
        mem_rectGridRowWalk_support n m i hm, mem_rectGridColWalk_support n m j hn,
        Prod.ext_iff],
    fun _ he ↦ by simp at he⟩
  horiz_order i j₁ j₂ _ k₁ k₂ hk₁ hk₂ hm₁ hm₂ := by
    simp only [_root_.SimpleGraph.Walk.getVert_eq_support_getElem _ hk₁,
      _root_.SimpleGraph.Walk.getVert_eq_support_getElem _ hk₂, rectGridRowWalk_support,
      List.getElem_ofFn, mem_rectGridColWalk_support n m _ hn] at hm₁ hm₂
    have h1 := congrArg Fin.val hm₁; have h2 := congrArg Fin.val hm₂; dsimp at h1 h2; omega
  vert_order j i₁ i₂ _ k₁ k₂ hk₁ hk₂ hm₁ hm₂ := by
    simp only [_root_.SimpleGraph.Walk.getVert_eq_support_getElem _ hk₁,
      _root_.SimpleGraph.Walk.getVert_eq_support_getElem _ hk₂, rectGridColWalk_support,
      List.getElem_ofFn, mem_rectGridRowWalk_support n m _ hm] at hm₁ hm₂
    have h1 := congrArg Fin.val hm₁; have h2 := congrArg Fin.val hm₂; dsimp at h1 h2; omega

/-- The horizontal path vertex sets of `rectGridGraphMesh n m` are the grid rows. -/
@[simp, grind =] lemma rectGridGraphMesh_horizSet (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (i : Fin n) : (rectGridGraphMesh n m hn hm).horizSet i = {v : Fin n × Fin m | v.1 = i} := by
  ext v; exact mem_rectGridRowWalk_support n m i hm

/-- The vertical path vertex sets of `rectGridGraphMesh n m` are the grid columns. -/
@[simp, grind =] lemma rectGridGraphMesh_vertSet (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (j : Fin m) : (rectGridGraphMesh n m hn hm).vertSet j = {v : Fin n × Fin m | v.2 = j} := by
  ext v; exact mem_rectGridColWalk_support n m j hn

/-- The canonical mesh of every rectangular grid is bipartite. -/
theorem rectGridGraphMesh_isBipartite (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (rectGridGraphMesh n m hn hm).IsBipartite :=
  Mesh.isBipartite_of_isBipartite _ (isBipartite_rectGridGraph n m)

example : Nonempty (Mesh (rectGridGraph 1 1) 1 1) :=
  ⟨rectGridGraphMesh 1 1 (by omega) (by omega)⟩

end Combinatorics.Grid

namespace SimpleGraph

open _root_.SimpleGraph

variable {V : Type u}

/-! ### Tangle truncation and vertex deletion -/

/-- A tangle (or orientation) `𝒟` is a *truncation* of `𝒯` if `𝒟 ⊆ 𝒯`. -/
@[expose] def IsTangleTruncation (𝒟 𝒯 : Set (Set V × Set V)) : Prop := 𝒟 ⊆ 𝒯

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsTangleTruncation`. -/
lemma isTangleTruncation_def (𝒟 𝒯 : Set (Set V × Set V)) :
    IsTangleTruncation 𝒟 𝒯 = (𝒟 ⊆ 𝒯) := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsTangleTruncation`. -/
@[grind =] lemma isTangleTruncation_iff {𝒟 𝒯 : Set (Set V × Set V)} :
    IsTangleTruncation 𝒟 𝒯 ↔ 𝒟 ⊆ 𝒯 := Iff.rfl

/-- Tangle truncation is reflexive. -/
theorem IsTangleTruncation.refl (𝒯 : Set (Set V × Set V)) : IsTangleTruncation 𝒯 𝒯 := Set.Subset.rfl

/-- Tangle truncation is transitive. -/
theorem IsTangleTruncation.trans {𝒯₁ 𝒯₂ 𝒯₃ : Set (Set V × Set V)}
    (h₁₂ : IsTangleTruncation 𝒯₁ 𝒯₂) (h₂₃ : IsTangleTruncation 𝒯₂ 𝒯₃) :
    IsTangleTruncation 𝒯₁ 𝒯₃ := Set.Subset.trans h₁₂ h₂₃

/-- The tangle deletion $\mathcal{T} - X$ of order $k$, as separations of `G.induce Xᶜ`. -/
@[expose] def tangleDelete (G : _root_.SimpleGraph V) (𝒯 : Set (Set V × Set V))
    (k : ℕ) (X : Set V) : Set (Set (Xᶜ : Set V) × Set (Xᶜ : Set V)) :=
  {p | (G.induce Xᶜ).IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (k : ℕ∞) ∧
    (Subtype.val '' p.1 ∪ X, Subtype.val '' p.2 ∪ X) ∈ 𝒯}

/-- Definitional unfolding of `PaperLib.SimpleGraph.tangleDelete`. -/
lemma tangleDelete_def (G : _root_.SimpleGraph V) (𝒯 : Set (Set V × Set V)) (k : ℕ) (X : Set V) :
    tangleDelete G 𝒯 k X =
      {p | (G.induce Xᶜ).IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (k : ℕ∞) ∧
        (Subtype.val '' p.1 ∪ X, Subtype.val '' p.2 ∪ X) ∈ 𝒯} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.tangleDelete`. -/
@[grind =] lemma mem_tangleDelete_iff {G : _root_.SimpleGraph V} {𝒯 : Set (Set V × Set V)}
    {k : ℕ} {X : Set V} {p : Set (Xᶜ : Set V) × Set (Xᶜ : Set V)} :
    p ∈ tangleDelete G 𝒯 k X ↔
      (G.induce Xᶜ).IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (k : ℕ∞) ∧
        (Subtype.val '' p.1 ∪ X, Subtype.val '' p.2 ∪ X) ∈ 𝒯 := Iff.rfl

private lemma isSeparation_lift_union {G : _root_.SimpleGraph V} {X : Set V}
    {A B : Set (Xᶜ : Set V)} (hsep : (G.induce Xᶜ).IsSeparation A B) :
    G.IsSeparation (Subtype.val '' A ∪ X) (Subtype.val '' B ∪ X) := by
  refine ⟨?_, fun u hu v hv hadj ↦ ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_image, Subtype.exists, Set.mem_compl_iff, Set.mem_univ,
      iff_true]
    by_cases hx : x ∈ X
    · exact Or.inr (Or.inr hx)
    · rcases (show (⟨x, hx⟩ : (Xᶜ : Set V)) ∈ A ∪ B from hsep.1.symm ▸ Set.mem_univ _) with
        hA | hB
      · exact Or.inl (Or.inl ⟨x, hx, hA, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, hB, rfl⟩)
  · have huX : u ∉ X := fun h ↦ hu.2 (Or.inr h)
    have hvX : v ∉ X := fun h ↦ hv.2 (Or.inr h)
    have huA : (⟨u, huX⟩ : (Xᶜ : Set V)) ∈ A := by
      rcases hu.1 with ⟨⟨u', _⟩, hu'A, rfl⟩ | h
      · exact hu'A
      · exact (huX h).elim
    have huB : (⟨u, huX⟩ : (Xᶜ : Set V)) ∉ B := fun h ↦ hu.2 (Or.inl ⟨_, h, rfl⟩)
    have hvB : (⟨v, hvX⟩ : (Xᶜ : Set V)) ∈ B := by
      rcases hv.1 with ⟨⟨v', _⟩, hv'B, rfl⟩ | h
      · exact hv'B
      · exact (hvX h).elim
    have hvA : (⟨v, hvX⟩ : (Xᶜ : Set V)) ∉ A := fun h ↦ hv.2 (Or.inl ⟨_, h, rfl⟩)
    exact hsep.2 ⟨huA, huB⟩ ⟨hvB, hvA⟩ hadj

private lemma enat_add_lt_of_lt_of_le {a b : ℕ∞} {k m : ℕ}
    (ha : a < (k : ℕ∞)) (hb : b ≤ (m : ℕ∞)) : a + b < ((k + m : ℕ) : ℕ∞) := by
  lift a to ℕ using ne_top_of_lt ha
  lift b to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top m) hb; norm_cast at ha hb ⊢; omega

/-- Deleting a set `X` of size at most `m` from a `(k + m)`-tangle produces a `k`-tangle on
`G.induce Xᶜ`. -/
theorem IsTangle.tangleDelete {G : _root_.SimpleGraph V} {𝒯 : Set (Set V × Set V)}
    {k m : ℕ} {X : Set V} (hT : G.IsTangle (k + m) 𝒯) (hX : X.encard ≤ (m : ℕ∞)) :
    (G.induce Xᶜ).IsTangle k (tangleDelete G 𝒯 k X) := by
  refine ⟨fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A B hsep hord ↦ ?_, fun p₁ hp₁ p₂ hp₂ p₃ hp₃ hcov ↦ ?_⟩
  · have hdist : (Subtype.val '' A ∪ X) ∩ (Subtype.val '' B ∪ X) =
        (Subtype.val '' A ∩ Subtype.val '' B) ∪ X := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
    have hordX : ((Subtype.val '' A ∪ X) ∩ (Subtype.val '' B ∪ X)).encard <
        ((k + m : ℕ) : ℕ∞) := by
      rw [hdist, ← Set.image_inter Subtype.coe_injective]
      refine lt_of_le_of_lt (Set.encard_union_le _ _) ?_
      rw [Function.Injective.encard_image Subtype.coe_injective]
      exact enat_add_lt_of_lt_of_le hord hX
    rcases hT.2.1 (Subtype.val '' A ∪ X) (Subtype.val '' B ∪ X)
        (isSeparation_lift_union hsep) hordX with h1 | h2
    exacts [Or.inl ⟨hsep, hord, h1⟩, Or.inr ⟨hsep.symm, by rwa [Set.inter_comm], h2⟩]
  · refine hT.2.2 (Subtype.val '' p₁.1 ∪ X, Subtype.val '' p₁.2 ∪ X) hp₁.2.2
      (Subtype.val '' p₂.1 ∪ X, Subtype.val '' p₂.2 ∪ X) hp₂.2.2
      (Subtype.val '' p₃.1 ∪ X, Subtype.val '' p₃.2 ∪ X) hp₃.2.2 ⟨?_, fun u v hadj ↦ ?_⟩
    · ext x
      simp only [Set.mem_union, Set.mem_image, Subtype.exists, Set.mem_compl_iff, Set.mem_univ,
        iff_true]
      by_cases hx : x ∈ X
      · exact Or.inl (Or.inl (Or.inr hx))
      · rcases (show (⟨x, hx⟩ : (Xᶜ : Set V)) ∈ p₁.1 ∪ p₂.1 ∪ p₃.1 from
          hcov.1.symm ▸ Set.mem_univ _) with (h | h) | h
        · exact Or.inl (Or.inl (Or.inl ⟨x, hx, h, rfl⟩))
        · exact Or.inl (Or.inr (Or.inl ⟨x, hx, h, rfl⟩))
        · exact Or.inr (Or.inl ⟨x, hx, h, rfl⟩)
    · by_cases hu : u ∈ X
      · by_cases hv : v ∈ X
        · exact Or.inl ⟨Or.inr hu, Or.inr hv⟩
        · rcases (show (⟨v, hv⟩ : (Xᶜ : Set V)) ∈ p₁.1 ∪ p₂.1 ∪ p₃.1 from
            hcov.1.symm ▸ Set.mem_univ _) with (h | h) | h
          · exact Or.inl ⟨Or.inr hu, Or.inl ⟨⟨v, hv⟩, h, rfl⟩⟩
          · exact Or.inr (Or.inl ⟨Or.inr hu, Or.inl ⟨⟨v, hv⟩, h, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨Or.inr hu, Or.inl ⟨⟨v, hv⟩, h, rfl⟩⟩)
      · by_cases hv : v ∈ X
        · rcases (show (⟨u, hu⟩ : (Xᶜ : Set V)) ∈ p₁.1 ∪ p₂.1 ∪ p₃.1 from
            hcov.1.symm ▸ Set.mem_univ _) with (h | h) | h
          · exact Or.inl ⟨Or.inl ⟨⟨u, hu⟩, h, rfl⟩, Or.inr hv⟩
          · exact Or.inr (Or.inl ⟨Or.inl ⟨⟨u, hu⟩, h, rfl⟩, Or.inr hv⟩)
          · exact Or.inr (Or.inr ⟨Or.inl ⟨⟨u, hu⟩, h, rfl⟩, Or.inr hv⟩)
        · rcases hcov.2 (show (G.induce Xᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from hadj) with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Or.inl ⟨⟨u, hu⟩, h1, rfl⟩, Or.inl ⟨⟨v, hv⟩, h2, rfl⟩⟩
          · exact Or.inr (Or.inl ⟨Or.inl ⟨⟨u, hu⟩, h1, rfl⟩, Or.inl ⟨⟨v, hv⟩, h2, rfl⟩⟩)
          · exact Or.inr (Or.inr ⟨Or.inl ⟨⟨u, hu⟩, h1, rfl⟩, Or.inl ⟨⟨v, hv⟩, h2, rfl⟩⟩)

/-! ### Mesh tangles and clique-minor tangles -/

private lemma connected_subset_sdiff_of_disjoint_inter {G : SimpleGraph V} {A B S : Set V}
    (hsep : G.IsSeparation A B) (hconn : (G.induce S).Connected) (hdisj : Disjoint S (A ∩ B)) :
    S ⊆ A \ B ∨ S ⊆ B \ A := by
  have hwalk (a b : V) (ha : a ∈ S) (hb : b ∈ S) (haA : a ∈ A) (hbB : b ∈ B) : False := by
    obtain ⟨p⟩ := hconn.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨z, hz, hzAB⟩ := hsep.exists_mem_inter_of_walk haA hbB
      (p.map (SimpleGraph.Embedding.induce S).toHom)
    have hz' : z ∈ (p.map (SimpleGraph.Embedding.induce S).toHom).support := hz
    rw [Walk.support_map, List.mem_map] at hz'
    obtain ⟨⟨_, hw⟩, _, rfl⟩ := hz'; exact Set.disjoint_left.mp hdisj hw hzAB
  obtain ⟨⟨u, hu⟩⟩ := hconn.nonempty
  rcases (show u ∈ A ∪ B from hsep.1.symm ▸ Set.mem_univ u) with huA | huB
  · exact Or.inl fun v hv ↦ by
      by_cases hvA : v ∈ A
      · exact ⟨hvA, fun hvB ↦ Set.disjoint_left.mp hdisj hv ⟨hvA, hvB⟩⟩
      · exact (hwalk u v hu hv huA ((hsep.1.symm ▸ Set.mem_univ v).resolve_left hvA)).elim
  · exact Or.inr fun v hv ↦ by
      by_cases hvB : v ∈ B
      · exact ⟨hvB, fun hvA ↦ Set.disjoint_left.mp hdisj hv ⟨hvA, hvB⟩⟩
      · exact (hwalk v u hv hu ((hsep.1.symm ▸ Set.mem_univ v).resolve_right hvB) huB).elim

private lemma walk_reachable_start {G : SimpleGraph V} {u v : V} (p : G.Walk u v) {z : V}
    (hz : z ∈ p.support) :
    (G.induce {x : V | x ∈ p.support}).Reachable ⟨u, Walk.start_mem_support p⟩ ⟨z, hz⟩ := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact Reachable.refl _
  | @cons a b _ hab q ih =>
      rcases (List.mem_cons.mp (Walk.support_cons hab q ▸ hz)) with rfl | hz'
      · exact Reachable.refl _
      · let f : G.induce {x : V | x ∈ q.support} →g
            G.induce {x : V | x ∈ (Walk.cons hab q).support} :=
          ⟨fun w ↦ ⟨w.1, List.mem_cons_of_mem a w.2⟩, fun h ↦ h⟩
        exact (show (G.induce {x : V | x ∈ (Walk.cons hab q).support}).Adj
          ⟨a, Walk.start_mem_support _⟩ ⟨b, by simp⟩ from hab).reachable.trans ((ih hz').map f)

private lemma walk_support_connected {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (G.induce {x : V | x ∈ p.support}).Connected :=
  { preconnected := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ (walk_reachable_start p hx).symm.trans
      (walk_reachable_start p hy)
    nonempty := ⟨⟨u, Walk.start_mem_support p⟩⟩ }

private lemma card_filter_disjoint_ge {n r : ℕ} {F : Fin n → Set V} {S : Set V}
    [DecidablePred fun i : Fin n ↦ Disjoint (F i) S]
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (F i₁) (F i₂)) (hS : S.encard < (r : ℕ∞)) :
    n + 1 ≤ (Finset.univ.filter fun i : Fin n ↦ Disjoint (F i) S).card + r := by
  let H : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Disjoint (F i) S
  have hcompl : ∀ i ∈ (Finset.univ \ H), (F i ∩ S).Nonempty := fun i hi ↦
    Set.not_disjoint_iff_nonempty_inter.mp (by simpa [H] using (Finset.mem_sdiff.mp hi).2)
  let f : ((Finset.univ \ H : Finset (Fin n)) : Set (Fin n)) → S := fun i ↦
    ⟨(hcompl i.1 i.2).choose, (hcompl i.1 i.2).choose_spec.2⟩
  have hf : Function.Injective f := fun i₁ i₂ heq ↦ by
    by_contra hne
    have hval : (hcompl i₁.1 i₁.2).choose = (hcompl i₂.1 i₂.2).choose := congrArg Subtype.val heq
    exact Set.disjoint_left.mp (hdisj fun h ↦ hne (Subtype.ext h))
      (hval ▸ (hcompl i₁.1 i₁.2).choose_spec.1) (hcompl i₂.1 i₂.2).choose_spec.1
  have hle : ((Finset.univ \ H).card : ℕ∞) ≤ S.encard := by
    rw [← Set.encard_coe_eq_coe_finsetCard, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq S]
    exact ENat.card_le_card_of_injective hf
  have hlt : (Finset.univ \ H).card < r := by exact_mod_cast lt_of_le_of_lt hle hS
  have hadd : (Finset.univ \ H).card + H.card = n := by
    simpa [Finset.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
  change n + 1 ≤ H.card + r; omega

private lemma card_three_disjoint_le {n : ℕ} {A B C : Finset (Fin n)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    A.card + B.card + C.card ≤ n := by
  rw [← Finset.card_union_of_disjoint hAB,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)]
  exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin n)

private lemma cov_perm {G : SimpleGraph V} {p₁ p₂ p₃ a b c : Set V × Set V}
    (hcov : p₁.1 ∪ p₂.1 ∪ p₃.1 = Set.univ ∧ ∀ ⦃u v : V⦄, G.Adj u v →
      (u ∈ p₁.1 ∧ v ∈ p₁.1) ∨ (u ∈ p₂.1 ∧ v ∈ p₂.1) ∨ (u ∈ p₃.1 ∧ v ∈ p₃.1))
    (h1 : p₁ = a ∨ p₁ = b ∨ p₁ = c) (h2 : p₂ = a ∨ p₂ = b ∨ p₂ = c)
    (h3 : p₃ = a ∨ p₃ = b ∨ p₃ = c) :
    a.1 ∪ b.1 ∪ c.1 = Set.univ ∧ ∀ ⦃u v : V⦄, G.Adj u v →
      (u ∈ a.1 ∧ v ∈ a.1) ∨ (u ∈ b.1 ∧ v ∈ b.1) ∨ (u ∈ c.1 ∧ v ∈ c.1) :=
  ⟨by ext x; have hx : x ∈ p₁.1 ∪ p₂.1 ∪ p₃.1 := hcov.1.symm ▸ Set.mem_univ x
      simp only [Set.mem_union, Set.mem_univ, iff_true] at hx ⊢
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        rcases h3 with rfl | rfl | rfl <;> tauto,
   fun _ _ hadj ↦ by
      have := hcov.2 hadj
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
        rcases h3 with rfl | rfl | rfl <;> tauto⟩

/-- The tangle $\mathcal{T}_M$ of order $r$ induced by a mesh `M`. -/
@[expose] def meshTangle (G : SimpleGraph V) {w h : ℕ} (M : Mesh G w h) (r : ℕ) :
    Set (Set V × Set V) :=
  {p | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (r : ℕ∞) ∧
    (∃ i : Fin w, M.horizSet i ⊆ p.2 \ p.1) ∧ (∃ j : Fin h, M.vertSet j ⊆ p.2 \ p.1)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.meshTangle`. -/
lemma meshTangle_def (G : SimpleGraph V) {w h : ℕ} (M : Mesh G w h) (r : ℕ) :
    meshTangle G M r = {p | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (r : ℕ∞) ∧
      (∃ i : Fin w, M.horizSet i ⊆ p.2 \ p.1) ∧ (∃ j : Fin h, M.vertSet j ⊆ p.2 \ p.1)} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.meshTangle`. -/
@[grind =] lemma mem_meshTangle_iff {G : SimpleGraph V} {w h : ℕ} {M : Mesh G w h}
    {r : ℕ} {p : Set V × Set V} :
    p ∈ meshTangle G M r ↔ G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (r : ℕ∞) ∧
      (∃ i : Fin w, M.horizSet i ⊆ p.2 \ p.1) ∧ (∃ j : Fin h, M.vertSet j ⊆ p.2 \ p.1) := Iff.rfl

/-- For `r ≤ min w h`, `meshTangle G M r` orients every separation of order `< r` uniquely. -/
theorem Mesh.meshTangle_orients {G : SimpleGraph V} {w h : ℕ} (M : Mesh G w h) {r : ℕ}
    (hr : r ≤ min w h) {A B : Set V} (hsep : G.IsSeparation A B)
    (hord : (A ∩ B).encard < (r : ℕ∞)) :
    ((A, B) ∈ meshTangle G M r ∨ (B, A) ∈ meshTangle G M r) ∧
      ¬ ((A, B) ∈ meshTangle G M r ∧ (B, A) ∈ meshTangle G M r) := by
  classical
  have hH := card_filter_disjoint_ge (F := M.horizSet) M.horiz_disjoint hord
  have hV := card_filter_disjoint_ge (F := M.vertSet) M.vert_disjoint hord
  have hw := le_trans hr (min_le_left w h); have hh := le_trans hr (min_le_right w h)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 <
    (Finset.univ.filter fun i : Fin w ↦ Disjoint (M.horizSet i) (A ∩ B)).card by omega)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 <
    (Finset.univ.filter fun j : Fin h ↦ Disjoint (M.vertSet j) (A ∩ B)).card by omega)
  have hi_s := connected_subset_sdiff_of_disjoint_inter hsep
    (walk_support_connected (M.horiz i)) (Finset.mem_filter.mp hi).2
  have hj_s := connected_subset_sdiff_of_disjoint_inter hsep
    (walk_support_connected (M.vert j)) (Finset.mem_filter.mp hj).2
  obtain ⟨x, hxi, hxj⟩ := M.inter_nonempty i j
  refine ⟨?_, fun ⟨⟨_, _, ⟨i₁, hi₁⟩, _⟩, ⟨_, _, _, ⟨j₂, hj₂⟩⟩⟩ ↦
    let ⟨_, hy₁, hy₂⟩ := M.inter_nonempty i₁ j₂; (hi₁ hy₁).2 (hj₂ hy₂).1⟩
  rcases hi_s with hiA | hiB <;> rcases hj_s with hjA | hjB
  exacts [Or.inr ⟨hsep.symm, by rwa [Set.inter_comm], ⟨i, hiA⟩, ⟨j, hjA⟩⟩,
    ((hiA hxi).2 (hjB hxj).1).elim, ((hjA hxj).2 (hiB hxi).1).elim,
    Or.inl ⟨hsep, hord, ⟨i, hiB⟩, ⟨j, hjB⟩⟩]

private lemma mesh_horizSet_subset_right {G : SimpleGraph V} {w h r : ℕ}
    {M : Mesh G w h} {p : Set V × Set V} (hp : p ∈ meshTangle G M r) {i : Fin w}
    (hdisj : Disjoint (M.horizSet i) (p.1 ∩ p.2)) : M.horizSet i ⊆ p.2 \ p.1 :=
  (connected_subset_sdiff_of_disjoint_inter hp.1 (walk_support_connected (M.horiz i)) hdisj).elim
    (fun hL ↦ let ⟨j, hj⟩ := hp.2.2.2; let ⟨_, hxi, hxj⟩ := M.inter_nonempty i j
      ((hL hxi).2 (hj hxj).1).elim) id

private lemma mesh_vertSet_subset_right {G : SimpleGraph V} {w h r : ℕ}
    {M : Mesh G w h} {p : Set V × Set V} (hp : p ∈ meshTangle G M r) {j : Fin h}
    (hdisj : Disjoint (M.vertSet j) (p.1 ∩ p.2)) : M.vertSet j ⊆ p.2 \ p.1 :=
  (connected_subset_sdiff_of_disjoint_inter hp.1 (walk_support_connected (M.vert j)) hdisj).elim
    (fun hL ↦ let ⟨i, hi⟩ := hp.2.2.1; let ⟨_, hxi, hxj⟩ := M.inter_nonempty i j
      ((hL hxj).2 (hi hxi).1).elim) id

/-- A $(w \times h)$-mesh `M` induces a tangle `meshTangle G M r` of order `r` whenever
`r ≤ min w h` and `3 * r ≤ 2 * min w h + 2`. -/
theorem Mesh.isTangle_meshTangle {G : SimpleGraph V} {w h : ℕ} (M : Mesh G w h) {r : ℕ}
    (hr : r ≤ min w h) (h3r : 3 * r ≤ 2 * min w h + 2) : G.IsTangle r (meshTangle G M r) := by
  classical
  refine ⟨fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A B hsep hord ↦ (M.meshTangle_orients hr hsep hord).1,
    fun p₁ hp₁ p₂ hp₂ p₃ hp₃ hcov ↦ ?_⟩
  let H (p : Set V × Set V) : Finset (Fin w) :=
    Finset.univ.filter fun i : Fin w ↦ Disjoint (M.horizSet i) (p.1 ∩ p.2)
  have h1 := card_filter_disjoint_ge (F := M.horizSet) M.horiz_disjoint hp₁.2.1
  have h2 := card_filter_disjoint_ge (F := M.horizSet) M.horiz_disjoint hp₂.2.1
  have h3 := card_filter_disjoint_ge (F := M.horizSet) M.horiz_disjoint hp₃.2.1
  have hdisj (a b c : Set V × Set V) (ha : a ∈ meshTangle G M r) (hb : b ∈ meshTangle G M r)
      (hc : c ∈ meshTangle G M r) (huni : a.1 ∪ b.1 ∪ c.1 = Set.univ) :
      Disjoint (H a) (H b) := Finset.disjoint_left.mpr fun i hia hib ↦ by
    obtain ⟨jc, hjc⟩ := hc.2.2.2; obtain ⟨x, hxi, hxj⟩ := M.inter_nonempty i jc
    rcases (show x ∈ a.1 ∪ b.1 ∪ c.1 from huni.symm ▸ Set.mem_univ x) with (h | h) | h
    exacts [(mesh_horizSet_subset_right ha (Finset.mem_filter.mp hia).2 hxi).2 h,
      (mesh_horizSet_subset_right hb (Finset.mem_filter.mp hib).2 hxi).2 h, (hjc hxj).2 h]
  have hcard := card_three_disjoint_le (hdisj p₁ p₂ p₃ hp₁ hp₂ hp₃ hcov.1)
    (hdisj p₁ p₃ p₂ hp₁ hp₃ hp₂ (cov_perm hcov (by tauto) (by tauto) (by tauto)).1)
    (hdisj p₂ p₃ p₁ hp₂ hp₃ hp₁ (cov_perm hcov (by tauto) (by tauto) (by tauto)).1)
  have hw := min_le_left w h; change w + 1 ≤ (H p₁).card + r at h1
  change w + 1 ≤ (H p₂).card + r at h2; change w + 1 ≤ (H p₃).card + r at h3; omega

private lemma walk_exists_crossing_vert {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {A : Set V} {k₁ k₂ : ℕ} (hk₁₂ : k₁ < k₂) (hk₂ : k₂ ≤ p.length)
    (h1 : p.getVert k₁ ∉ A) (h2 : p.getVert k₂ ∈ A) :
    ∃ k : ℕ, k₁ < k ∧ k ≤ k₂ ∧ p.getVert (k - 1) ∉ A ∧ p.getVert k ∈ A ∧
      G.Adj (p.getVert (k - 1)) (p.getVert k) := by
  classical
  have hex : ∃ m : ℕ, k₁ ≤ m ∧ m ≤ k₂ ∧ p.getVert m ∈ A := ⟨k₂, le_of_lt hk₁₂, le_rfl, h2⟩
  let k := Nat.find hex; have hk := Nat.find_spec hex
  have hk_gt : k₁ < k := (eq_or_lt_of_le hk.1).elim (fun e ↦ (h1 (e ▸ hk.2.2)).elim) id
  refine ⟨k, hk_gt, hk.2.1, fun hm ↦ Nat.find_min hex (by omega) ⟨by omega, by omega, hm⟩, hk.2.2,
    by have := p.adj_getVert_succ (i := k - 1) (by omega)
       rwa [show k - 1 + 1 = k by omega] at this⟩

private lemma mesh_three_contradiction {G : SimpleGraph V} {w : ℕ} (M : Mesh G w 3)
    {p_a p_b p_c : Set V × Set V}
    (ha : p_a ∈ meshTangle G M 3) (hb : p_b ∈ meshTangle G M 3) (hc : p_c ∈ meshTangle G M 3)
    (hcov : p_a.1 ∪ p_b.1 ∪ p_c.1 = Set.univ ∧ ∀ ⦃u v : V⦄, G.Adj u v →
      (u ∈ p_a.1 ∧ v ∈ p_a.1) ∨ (u ∈ p_b.1 ∧ v ∈ p_b.1) ∨ (u ∈ p_c.1 ∧ v ∈ p_c.1))
    (h0a : M.vertSet 0 ⊆ p_a.2 \ p_a.1) (h1b : M.vertSet 1 ⊆ p_b.2 \ p_b.1)
    (h2c : M.vertSet 2 ⊆ p_c.2 \ p_c.1) : False := by
  obtain ⟨i, hic⟩ := hc.2.2.1
  obtain ⟨u₀, hu₀i, hu₀v⟩ := M.inter_nonempty i 0; obtain ⟨u₁, hu₁i, hu₁v⟩ := M.inter_nonempty i 1
  obtain ⟨k₀, hk₀eq, hk₀len⟩ := Walk.mem_support_iff_exists_getVert.mp hu₀i
  obtain ⟨k₁, hk₁eq, hk₁len⟩ := Walk.mem_support_iff_exists_getVert.mp hu₁i
  have hk01 : k₀ < k₁ := M.horiz_order i (j₁ := 0) (j₂ := 1) (by decide) hk₀len hk₁len
    (by rwa [hk₀eq]) (by rwa [hk₁eq])
  have hu₁_in_a : (M.horiz i).getVert k₁ ∈ p_a.1 := by
    rw [hk₁eq]
    rcases (show u₁ ∈ p_a.1 ∪ p_b.1 ∪ p_c.1 from hcov.1.symm ▸ Set.mem_univ u₁) with (h | h) | h
    exacts [h, ((h1b hu₁v).2 h).elim, ((hic hu₁i).2 h).elim]
  obtain ⟨k, _, hkle, hx_not_a, hy_in_a, hadj⟩ := walk_exists_crossing_vert (M.horiz i)
    hk01 hk₁len (by rw [hk₀eq]; exact (h0a hu₀v).2) hu₁_in_a
  set x := (M.horiz i).getVert (k - 1); set y := (M.horiz i).getVert k
  have hy_in_b : y ∈ p_b.1 := by
    rcases hcov.2 hadj with ⟨hxa, _⟩ | ⟨_, hyb⟩ | ⟨hxc, _⟩
    exacts [(hx_not_a hxa).elim, hyb, ((hic (Walk.getVert_mem_support _ _)).2 hxc).elim]
  have hy_in_Sa : y ∈ p_a.1 ∩ p_a.2 := ⟨hy_in_a, by
    by_contra hna
    exact ha.1.2 ⟨hy_in_a, hna⟩ ⟨(show x ∈ p_a.1 ∪ p_a.2 from
      ha.1.1.symm ▸ Set.mem_univ x).resolve_left hx_not_a, hx_not_a⟩ hadj.symm⟩
  have hy_not_v2 : y ∉ M.vertSet 2 := fun hm ↦ by
    have := M.horiz_order i (j₁ := 1) (j₂ := 2) (by decide) hk₁len (le_trans hkle hk₁len)
      (by rwa [hk₁eq]) hm; omega
  have hit_Sa (j : Fin 3) (i' : Fin w)
      (hj : M.vertSet j ⊆ p_b.2 \ p_b.1 ∧ M.horizSet i' ⊆ p_c.2 \ p_c.1 ∨
        M.vertSet j ⊆ p_c.2 \ p_c.1 ∧ M.horizSet i' ⊆ p_b.2 \ p_b.1) :
      (M.vertSet j ∩ (p_a.1 ∩ p_a.2)).Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hne
    have hsub := mesh_vertSet_subset_right ha hne
    obtain ⟨z, hz1, hz2⟩ := M.inter_nonempty i' j
    rcases hj with ⟨hjb, hic'⟩ | ⟨hjc, hib'⟩ <;>
      rcases (show z ∈ p_a.1 ∪ p_b.1 ∪ p_c.1 from hcov.1.symm ▸ Set.mem_univ z) with (h | h) | h
    exacts [(hsub hz2).2 h, (hjb hz2).2 h, (hic' hz1).2 h,
      (hsub hz2).2 h, (hib' hz1).2 h, (hjc hz2).2 h]
  obtain ⟨i', hi'⟩ := hb.2.2.1
  obtain ⟨z₁, hz₁v, hz₁S⟩ := hit_Sa 1 i (Or.inl ⟨h1b, hic⟩)
  obtain ⟨z₂, hz₂v, hz₂S⟩ := hit_Sa 2 i' (Or.inr ⟨h2c, hi'⟩)
  have hyz₁ : y ≠ z₁ := fun e ↦ (h1b (e ▸ hz₁v)).2 hy_in_b
  have hyz₂ : y ≠ z₂ := fun e ↦ hy_not_v2 (e ▸ hz₂v)
  have hz₁₂ : z₁ ≠ z₂ := fun e ↦ Set.disjoint_left.mp
    (M.vert_disjoint (by decide : (1 : Fin 3) ≠ 2)) hz₁v (e ▸ hz₂v)
  refine not_lt_of_ge (le_trans (le_of_eq ?_) (Set.encard_le_encard (s := {y, z₁, z₂})
    fun _ hv ↦ by rcases hv with rfl | rfl | rfl <;> assumption)) ha.2.1
  rw [Set.encard_insert_of_notMem (by simp [hyz₁, hyz₂]),
    Set.encard_insert_of_notMem (by simp [hz₁₂]), Set.encard_singleton]; norm_num

private lemma mesh_three_of_h_eq_three {G : SimpleGraph V} {w : ℕ} (M : Mesh G w 3)
    {p₁ p₂ p₃ : Set V × Set V}
    (hp₁ : p₁ ∈ meshTangle G M 3) (hp₂ : p₂ ∈ meshTangle G M 3) (hp₃ : p₃ ∈ meshTangle G M 3)
    (hcov : p₁.1 ∪ p₂.1 ∪ p₃.1 = Set.univ ∧ ∀ ⦃u v : V⦄, G.Adj u v →
      (u ∈ p₁.1 ∧ v ∈ p₁.1) ∨ (u ∈ p₂.1 ∧ v ∈ p₂.1) ∨ (u ∈ p₃.1 ∧ v ∈ p₃.1)) : False := by
  obtain ⟨j₁, hj₁⟩ := hp₁.2.2.2; obtain ⟨j₂, hj₂⟩ := hp₂.2.2.2; obtain ⟨j₃, hj₃⟩ := hp₃.2.2.2
  have hne (a b c : Set V × Set V) {ja jb : Fin 3} (hja : M.vertSet ja ⊆ a.2 \ a.1)
      (hjb : M.vertSet jb ⊆ b.2 \ b.1) (hc : c ∈ meshTangle G M 3)
      (huni : a.1 ∪ b.1 ∪ c.1 = Set.univ) : ja ≠ jb := fun e ↦ by
    subst e; obtain ⟨ic, hic⟩ := hc.2.2.1; obtain ⟨x, hxi, hxj⟩ := M.inter_nonempty ic ja
    rcases (show x ∈ a.1 ∪ b.1 ∪ c.1 from huni.symm ▸ Set.mem_univ x) with (h | h) | h
    exacts [(hja hxj).2 h, (hjb hxj).2 h, (hic hxi).2 h]
  have h12 := hne p₁ p₂ p₃ hj₁ hj₂ hp₃ hcov.1
  have h13 := hne p₁ p₃ p₂ hj₁ hj₃ hp₂ (cov_perm hcov (by tauto) (by tauto) (by tauto)).1
  have h23 := hne p₂ p₃ p₁ hj₂ hj₃ hp₁ (cov_perm hcov (by tauto) (by tauto) (by tauto)).1
  have run (a b c : Set V × Set V) (ha : a ∈ meshTangle G M 3) (hb : b ∈ meshTangle G M 3)
      (hc : c ∈ meshTangle G M 3) (h0 : M.vertSet 0 ⊆ a.2 \ a.1) (h1 : M.vertSet 1 ⊆ b.2 \ b.1)
      (h2 : M.vertSet 2 ⊆ c.2 \ c.1) (ha' : p₁ = a ∨ p₁ = b ∨ p₁ = c)
      (hb' : p₂ = a ∨ p₂ = b ∨ p₂ = c) (hc' : p₃ = a ∨ p₃ = b ∨ p₃ = c) : False :=
    mesh_three_contradiction M ha hb hc (cov_perm hcov ha' hb' hc') h0 h1 h2
  fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;>
    try first | exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim
  · exact run p₁ p₂ p₃ hp₁ hp₂ hp₃ hj₁ hj₂ hj₃ (by tauto) (by tauto) (by tauto)
  · exact run p₁ p₃ p₂ hp₁ hp₃ hp₂ hj₁ hj₃ hj₂ (by tauto) (by tauto) (by tauto)
  · exact run p₂ p₁ p₃ hp₂ hp₁ hp₃ hj₂ hj₁ hj₃ (by tauto) (by tauto) (by tauto)
  · exact run p₃ p₁ p₂ hp₃ hp₁ hp₂ hj₃ hj₁ hj₂ (by tauto) (by tauto) (by tauto)
  · exact run p₂ p₃ p₁ hp₂ hp₃ hp₁ hj₂ hj₃ hj₁ (by tauto) (by tauto) (by tauto)
  · exact run p₃ p₂ p₁ hp₃ hp₂ hp₁ hj₃ hj₂ hj₁ (by tauto) (by tauto) (by tauto)

/-- Every $(w \times h)$-mesh with `3 ≤ min w h` induces a tangle of order $3$. -/
theorem Mesh.isTangle_meshTangle_three {G : SimpleGraph V} {w h : ℕ} (M : Mesh G w h)
    (hmin : 3 ≤ min w h) : G.IsTangle 3 (meshTangle G M 3) := by
  by_cases h4 : 4 ≤ min w h
  · exact M.isTangle_meshTangle (by omega) (by omega)
  · refine ⟨fun _ hp ↦ ⟨hp.1, hp.2.1⟩,
      fun A B hsep hord ↦ (M.meshTangle_orients hmin hsep hord).1,
      fun p₁ hp₁ p₂ hp₂ p₃ hp₃ hcov ↦ ?_⟩
    rcases (show w = 3 ∨ h = 3 by omega) with rfl | rfl
    · exact mesh_three_of_h_eq_three
        ⟨M.vertStart, M.vertEnd, M.vert, M.vert_isPath, M.vert_disjoint,
          M.horizStart, M.horizEnd, M.horiz, M.horiz_isPath, M.horiz_disjoint,
          fun j i ↦
            let ⟨a, b, q, hq, hsupp, hedge⟩ := M.inter_isPath i j
            ⟨a, b, q, hq, fun v ↦ (hsupp v).trans and_comm,
              fun e he ↦ ⟨(hedge e he).2, (hedge e he).1⟩⟩,
          M.vert_order, M.horiz_order⟩
        ⟨hp₁.1, hp₁.2.1, hp₁.2.2.2, hp₁.2.2.1⟩ ⟨hp₂.1, hp₂.2.1, hp₂.2.2.2, hp₂.2.2.1⟩
        ⟨hp₃.1, hp₃.2.1, hp₃.2.2.2, hp₃.2.2.1⟩ hcov
    · exact mesh_three_of_h_eq_three M hp₁ hp₂ hp₃ hcov

/-- The tangle of order `k` induced by a $K_t$-minor model `B : Fin t → Set V`. -/
@[expose] def cliqueMinorTangle (G : SimpleGraph V) {t : ℕ} (B : Fin t → Set V) (k : ℕ) :
    Set (Set V × Set V) :=
  {p | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (k : ℕ∞) ∧ ∃ i : Fin t, B i ⊆ p.2 \ p.1}

/-- Definitional unfolding of `PaperLib.SimpleGraph.cliqueMinorTangle`. -/
lemma cliqueMinorTangle_def (G : SimpleGraph V) {t : ℕ} (B : Fin t → Set V) (k : ℕ) :
    cliqueMinorTangle G B k = {p | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (k : ℕ∞) ∧
      ∃ i : Fin t, B i ⊆ p.2 \ p.1} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.cliqueMinorTangle`. -/
@[grind =] lemma mem_cliqueMinorTangle_iff {G : SimpleGraph V} {t : ℕ} {B : Fin t → Set V}
    {k : ℕ} {p : Set V × Set V} : p ∈ cliqueMinorTangle G B k ↔
      G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (k : ℕ∞) ∧ ∃ i : Fin t, B i ⊆ p.2 \ p.1 :=
  Iff.rfl

private lemma clique_branch_subset_right {G : SimpleGraph V} {t k : ℕ} {B : Fin t → Set V}
    (hB : IsMinorModel (completeGraph (Fin t)) G B) {p : Set V × Set V}
    (hp : p ∈ cliqueMinorTangle G B k) {i : Fin t} (hdisj : Disjoint (B i) (p.1 ∩ p.2)) :
    B i ⊆ p.2 \ p.1 :=
  (connected_subset_sdiff_of_disjoint_inter hp.1 (hB.connected i) hdisj).elim (fun hL ↦ by
    obtain ⟨j, hj⟩ := hp.2.2
    by_cases hij : i = j
    · subst hij; obtain ⟨x, hx⟩ := hB.nonempty i; exact ((hL hx).2 (hj hx).1).elim
    · obtain ⟨_, hx, _, hy, hadj⟩ := hB.exists_adj hij; exact (hp.1.2 (hL hx) (hj hy) hadj).elim) id

/-- A $K_t$-minor model induces a tangle of order `k` whenever `k ≤ t` and `3 * k ≤ 2 * t + 2`
(the sharp Robertson–Seymour threshold $k \le \lceil 2t/3 \rceil$). -/
theorem IsMinorModel.isTangle_cliqueMinorTangle {G : SimpleGraph V} {t k : ℕ} {B : Fin t → Set V}
    (hB : IsMinorModel (completeGraph (Fin t)) G B) (hkt : k ≤ t) (h3k : 3 * k ≤ 2 * t + 2) :
    G.IsTangle k (cliqueMinorTangle G B k) := by
  classical
  refine ⟨fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A C hsep hord ↦ ?_, fun p₁ hp₁ p₂ hp₂ p₃ hp₃ hcov ↦ ?_⟩
  · have hI := card_filter_disjoint_ge hB.2.2.1 hord
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 <
      (Finset.univ.filter fun i : Fin t ↦ Disjoint (B i) (A ∩ C)).card by omega)
    rcases connected_subset_sdiff_of_disjoint_inter hsep (hB.connected i)
        (Finset.mem_filter.mp hi).2 with hL | hR
    exacts [Or.inr ⟨hsep.symm, by rwa [Set.inter_comm], ⟨i, hL⟩⟩, Or.inl ⟨hsep, hord, ⟨i, hR⟩⟩]
  · let I (p : Set V × Set V) : Finset (Fin t) :=
      Finset.univ.filter fun i : Fin t ↦ Disjoint (B i) (p.1 ∩ p.2)
    have h1 := card_filter_disjoint_ge hB.2.2.1 hp₁.2.1
    have h2 := card_filter_disjoint_ge hB.2.2.1 hp₂.2.1
    have h3 := card_filter_disjoint_ge hB.2.2.1 hp₃.2.1
    have hdisj (a b c : Set V × Set V) (ha : a ∈ cliqueMinorTangle G B k)
        (hb : b ∈ cliqueMinorTangle G B k) (hc : c ∈ cliqueMinorTangle G B k)
        (hcov' : a.1 ∪ b.1 ∪ c.1 = Set.univ ∧ ∀ ⦃u v : V⦄, G.Adj u v →
          (u ∈ a.1 ∧ v ∈ a.1) ∨ (u ∈ b.1 ∧ v ∈ b.1) ∨ (u ∈ c.1 ∧ v ∈ c.1)) :
        Disjoint (I a) (I b) := Finset.disjoint_left.mpr fun i hia hib ↦ by
      have ha' := clique_branch_subset_right hB ha (Finset.mem_filter.mp hia).2
      have hb' := clique_branch_subset_right hB hb (Finset.mem_filter.mp hib).2
      obtain ⟨j, hj⟩ := hc.2.2
      by_cases hij : i = j
      · subst hij; obtain ⟨x, hx⟩ := hB.nonempty i
        rcases (show x ∈ a.1 ∪ b.1 ∪ c.1 from hcov'.1.symm ▸ Set.mem_univ x) with (h | h) | h
        exacts [(ha' hx).2 h, (hb' hx).2 h, (hj hx).2 h]
      · obtain ⟨_, hx, _, hy, hadj⟩ := hB.exists_adj hij
        rcases hcov'.2 hadj with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        exacts [(ha' hx).2 h, (hb' hx).2 h, (hj hy).2 h]
    have hcard := card_three_disjoint_le (hdisj p₁ p₂ p₃ hp₁ hp₂ hp₃ hcov)
      (hdisj p₁ p₃ p₂ hp₁ hp₃ hp₂ (cov_perm hcov (by tauto) (by tauto) (by tauto)))
      (hdisj p₂ p₃ p₁ hp₂ hp₃ hp₁ (cov_perm hcov (by tauto) (by tauto) (by tauto)))
    change t + 1 ≤ (I p₁).card + k at h1; change t + 1 ≤ (I p₂).card + k at h2
    change t + 1 ≤ (I p₃).card + k at h3; omega

private lemma encard_fin_interval {t a d : ℕ} (h : a + d ≤ t) :
    ({i : Fin t | a ≤ (i : ℕ) ∧ (i : ℕ) < a + d} : Set (Fin t)).encard = (d : ℕ∞) := by
  classical
  let s : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ a ≤ (i : ℕ) ∧ (i : ℕ) < a + d
  rw [show ({i : Fin t | a ≤ (i : ℕ) ∧ (i : ℕ) < a + d} : Set (Fin t)) = (s : Set (Fin t)) by
    ext i; simp [s], Set.encard_coe_eq_coe_finsetCard]; congr 1
  simpa using (Finset.card_bij (s := s) (t := Finset.range d) (fun (i : Fin t) _ ↦ (i : ℕ) - a)
    (fun _ hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
    (fun _ hi₁ _ hi₂ heq ↦ Fin.ext (by
      have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2; omega))
    (fun m hm ↦ ⟨⟨a + m, by have := Finset.mem_range.mp hm; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := Finset.mem_range.mp hm; omega⟩,
      by dsimp; omega⟩))

/-- Sharpness of the clique tangle order bound: for `2 * t + 2 < 3 * k`, `completeGraph (Fin t)`
admits no tangle of order `k`. -/
theorem not_isTangle_completeGraph_of_lt {t k : ℕ} (hk : 2 * t + 2 < 3 * k)
    (𝒯 : Set (Set (Fin t) × Set (Fin t))) : ¬ (completeGraph (Fin t)).IsTangle k 𝒯 := fun hT ↦ by
  by_cases htk : t < k
  · exact not_isTangle_of_natCard_lt (by simpa [Nat.card_eq_fintype_card] using htk) 𝒯 hT
  · push Not at htk; set d := t + 1 - k
    let D (m : ℕ) : Set (Fin t) := {i | m * d ≤ (i : ℕ) ∧ (i : ℕ) < m * d + d}
    have hmem (m : ℕ) (hm : m * d + d ≤ t) : ((D m)ᶜ, Set.univ) ∈ 𝒯 := by
      refine hT.mem_of_sdiff_eq_empty
        ⟨Set.union_univ _, fun _ hu _ _ ↦ (hu.2 (Set.mem_univ _)).elim⟩ ?_ (by simp)
      rw [Set.inter_univ]
      have hu : (D m).encard + (D m)ᶜ.encard = (t : ℕ∞) := by
        rw [← Set.encard_union_eq disjoint_compl_right, Set.union_compl_self]; simp
      rw [encard_fin_interval hm] at hu
      have hne : (D m)ᶜ.encard ≠ ⊤ := fun ht ↦ by
        rw [ht, add_top] at hu; exact ENat.natCast_ne_top t hu.symm
      lift (D m)ᶜ.encard to ℕ using hne with c hc; norm_cast at hu ⊢; omega
    refine hT.2.2 _ (hmem 0 (by omega)) _ (hmem 1 (by omega)) _ (hmem 2 (by omega))
      ⟨by ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true, D,
            Set.mem_ofPred_eq]; omega,
        fun _ _ _ ↦ by simp only [Set.mem_compl_iff, D, Set.mem_ofPred_eq]; omega⟩

/-! ### Block tangles and large blocks -/

/-- The order-$2$ orientation `blockTangle G B` determined by a block `B : G.BlockVertex`. -/
@[expose] def blockTangle (G : SimpleGraph V) (B : G.BlockVertex) : Set (Set V × Set V) :=
  {p | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (2 : ℕ∞) ∧
    (B : Set V) ⊆ p.2 ∧ ¬ ((B : Set V) ⊆ p.1)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.blockTangle`. -/
lemma blockTangle_def (G : SimpleGraph V) (B : G.BlockVertex) :
    blockTangle G B = {p | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < (2 : ℕ∞) ∧
      (B : Set V) ⊆ p.2 ∧ ¬ ((B : Set V) ⊆ p.1)} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.blockTangle`. -/
@[grind =] lemma mem_blockTangle_iff {G : SimpleGraph V} {B : G.BlockVertex}
    {p : Set V × Set V} : p ∈ blockTangle G B ↔ G.IsSeparation p.1 p.2 ∧
      (p.1 ∩ p.2).encard < (2 : ℕ∞) ∧ (B : Set V) ⊆ p.2 ∧ ¬ ((B : Set V) ⊆ p.1) := Iff.rfl

private lemma block_subset_left_or_right_of_lt_two {G : SimpleGraph V} (B : G.BlockVertex)
    {A C : Set V} (hsep : G.IsSeparation A C) (hord : (A ∩ C).encard < (2 : ℕ∞)) :
    (B : Set V) ⊆ A ∨ (B : Set V) ⊆ C := by
  by_contra h; push Not at h; obtain ⟨hA, hC⟩ := h; rw [Set.not_subset] at hA hC
  obtain ⟨x, hxB, hxA⟩ := hA; obtain ⟨y, hyB, hyC⟩ := hC
  have hxC : x ∈ C := (show x ∈ A ∪ C from hsep.1.symm ▸ Set.mem_univ x).resolve_left hxA
  have hyA : y ∈ A := (show y ∈ A ∪ C from hsep.1.symm ▸ Set.mem_univ y).resolve_right hyC
  have hsub := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_natCast_add_one_iff.mp hord)
  obtain ⟨p⟩ := B.2.connected.preconnected ⟨y, hyB⟩ ⟨x, hxB⟩
  obtain ⟨z, _, hzAC⟩ := hsep.exists_mem_inter_of_walk hyA hxC
    (p.map (SimpleGraph.Embedding.induce (B : Set V)).toHom)
  obtain ⟨w, hw⟩ := exists_walk_forall_mem_support_mem_and_ne B.2.connected B.2.not_isCutVertex
    hyB hxB (fun e ↦ hyC (e ▸ hzAC.2)) (fun e ↦ hxA (e ▸ hzAC.1))
  obtain ⟨z', hz', hz'AC⟩ := hsep.exists_mem_inter_of_walk hyA hxC w
  exact (hw z' hz').2 (hsub hz'AC hzAC)

/-- Every nontrivial block `B` induces a tangle `blockTangle G B` of order $2$. -/
theorem blockTangle_isTangle {G : SimpleGraph V} (B : G.BlockVertex)
    (hnt : (B : Set V).Nontrivial) : G.IsTangle 2 (blockTangle G B) := by
  refine ⟨fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A C hsep hord ↦ ?_, fun p₁ hp₁ p₂ hp₂ p₃ hp₃ hcov ↦ ?_⟩
  · have hsub := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_natCast_add_one_iff.mp hord)
    have hnb : ¬ ((B : Set V) ⊆ A ∧ (B : Set V) ⊆ C) := fun ⟨hA, hC⟩ ↦
      let ⟨_, hx, _, hy, hne⟩ := hnt; hne (hsub ⟨hA hx, hC hx⟩ ⟨hA hy, hC hy⟩)
    rcases block_subset_left_or_right_of_lt_two B hsep hord with hA | hC
    exacts [Or.inr ⟨hsep.symm, by rwa [Set.inter_comm], hA, fun hC ↦ hnb ⟨hA, hC⟩⟩,
      Or.inl ⟨hsep, hord, hC, fun hA ↦ hnb ⟨hA, hC⟩⟩]
  · obtain ⟨u, hu, v, hv, hne⟩ := hnt
    obtain ⟨w, hwB, hadj⟩ := B.2.exists_adj_of_mem_of_ne hu hv hne
    have hm (p : Set V × Set V) (hp : p ∈ blockTangle G B) : ¬ (u ∈ p.1 ∧ w ∈ p.1) :=
      fun ⟨hu1, hw1⟩ ↦ hadj.ne (Set.encard_le_one_iff_subsingleton.mp
        (ENat.lt_natCast_add_one_iff.mp hp.2.1) ⟨hu1, hp.2.2.1 hu⟩ ⟨hw1, hp.2.2.1 hwB⟩)
    rcases hcov.2 hadj with h1 | h2 | h3
    exacts [hm p₁ hp₁ h1, hm p₂ hp₂ h2, hm p₃ hp₃ h3]

/-- A block `B` is a *large block* of a tangle `𝒯` if `blockTangle G B` is a truncation of `𝒯`. -/
@[expose] def IsLargeBlockOfTangle (G : SimpleGraph V) (𝒯 : Set (Set V × Set V))
    (B : G.BlockVertex) : Prop := IsTangleTruncation (blockTangle G B) 𝒯

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsLargeBlockOfTangle`. -/
lemma isLargeBlockOfTangle_def (G : SimpleGraph V) (𝒯 : Set (Set V × Set V)) (B : G.BlockVertex) :
    IsLargeBlockOfTangle G 𝒯 B = IsTangleTruncation (blockTangle G B) 𝒯 := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsLargeBlockOfTangle`. -/
@[grind =] lemma isLargeBlockOfTangle_iff {G : SimpleGraph V} {𝒯 : Set (Set V × Set V)}
    {B : G.BlockVertex} : IsLargeBlockOfTangle G 𝒯 B ↔ blockTangle G B ⊆ 𝒯 := Iff.rfl

private lemma not_both_largeBlock_of_subsingleton {G : SimpleGraph V} {𝒯 : Set (Set V × Set V)}
    {k : ℕ} (hT : G.IsTangle k 𝒯) {B₁ B₂ : G.BlockVertex} (hne : B₁ ≠ B₂)
    (hsub : (B₁ : Set V).Subsingleton) (h₁ : IsLargeBlockOfTangle G 𝒯 B₁)
    (h₂ : IsLargeBlockOfTangle G 𝒯 B₂) : False := by
  obtain ⟨v, hv⟩ := B₁.2.nonempty
  have hB1 : (B₁ : Set V) = {v} :=
    Set.Subset.antisymm (fun _ hx ↦ hsub hx hv) (Set.singleton_subset_iff.mpr hv)
  have hiso : G.IsIsolated v := (G.isBlock_singleton_iff_isIsolated v).mp (hB1 ▸ B₁.2)
  have hv2 : v ∉ (B₂ : Set V) := fun h ↦ hne (Subtype.ext (hB1.trans
    (B₂.2.eq_of_subset (hB1 ▸ B₁.2.connected) (hB1 ▸ B₁.2.not_isCutVertex) (fun x hx ↦ by
      obtain ⟨w⟩ := B₂.2.connected.preconnected ⟨v, h⟩ ⟨x, hx⟩
      cases w with | nil => rfl | cons hadj _ => exact (hiso _ hadj).elim)).symm))
  have hsep : G.IsSeparation ({v}ᶜ : Set V) {v} :=
    ⟨Set.compl_union_self _, fun u _ _ hw hadj ↦ hiso u (hw.1 ▸ hadj.symm)⟩
  exact hT.not_swap_mem (h₁ ⟨hsep, by simp, hB1.le, fun h ↦ (h hv) rfl⟩)
    (h₂ ⟨hsep.symm, by simp, fun _ hx hxv ↦ hv2 (hxv ▸ hx),
      fun h ↦ let ⟨_, hw⟩ := B₂.2.nonempty; hv2 (h hw ▸ hw)⟩)

/-- Uniqueness of the large block: in a finite graph, any tangle of order at least $2$ has at most
one large block. -/
theorem IsTangle.eq_of_isLargeBlockOfTangle [Finite V] {G : SimpleGraph V}
    {𝒯 : Set (Set V × Set V)} {k : ℕ} (_hk : 2 ≤ k) (hT : G.IsTangle k 𝒯)
    {B₁ B₂ : G.BlockVertex} (h₁ : IsLargeBlockOfTangle G 𝒯 B₁)
    (h₂ : IsLargeBlockOfTangle G 𝒯 B₂) : B₁ = B₂ := by
  by_contra hne
  have hTD := G.isTreeDecomposition_rootedBlockCutGraph
  have hadh := G.hasAdhesionLe_one_rootedBlockCutGraph
  obtain ⟨t₁, ht₁, _⟩ := G.existsUnique_rootedBlockCutBag_eq_block B₁
  obtain ⟨t₂, ht₂, _⟩ := G.existsUnique_rootedBlockCutBag_eq_block B₂
  obtain ⟨p, hp⟩ := G.isTree_rootedBlockCutGraph.existsUnique_path t₁ t₂
  cases p with
  | nil => exact hne (Subtype.ext (ht₁.symm.trans ht₂))
  | @cons _ c _ hac q =>
      set s := edgeSep G.rootedBlockCutGraph G.rootedBlockCutBag t₁ c
      have hsep := hTD.isSeparation_edgeSep hac
      have hord_le : (s.1 ∩ s.2).encard ≤ 1 := by
        rw [hTD.edgeSep_inter_eq hac, ← (hadh hac).1.cast_ncard_eq]; exact_mod_cast (hadh hac).2
      have hord : (s.1 ∩ s.2).encard < (2 : ℕ∞) := lt_of_le_of_lt hord_le (by norm_num)
      have hB1 : (B₁ : Set V) ⊆ s.1 :=
        ht₁ ▸ edgeSep_fst .. ▸ Set.subset_biUnion_of_mem (self_mem_treeSide _ t₁ c)
      have hB2 : (B₂ : Set V) ⊆ s.2 := by
        rw [← ht₂, edgeSep_snd]; refine Set.subset_biUnion_of_mem (mem_treeSide_iff.mpr ?_)
        have hnot : s(c, t₁) ∉ q.edges := fun hmem ↦ by
          have hn := hp.1.edges_nodup; rw [Walk.edges_cons, List.nodup_cons] at hn
          exact hn.1 (by rwa [Sym2.eq_swap])
        exact ⟨q.toDeleteEdges {s(c, t₁)} fun _ he heq ↦ hnot ((Set.mem_singleton_iff.mp heq) ▸ he)⟩
      have hss := Set.encard_le_one_iff_subsingleton.mp hord_le
      by_cases h12 : (B₁ : Set V) ⊆ s.2
      · exact not_both_largeBlock_of_subsingleton hT hne
          (fun _ hx _ hy ↦ hss ⟨hB1 hx, h12 hx⟩ ⟨hB1 hy, h12 hy⟩) h₁ h₂
      · by_cases h21 : (B₂ : Set V) ⊆ s.1
        · exact not_both_largeBlock_of_subsingleton hT (Ne.symm hne)
            (fun _ hx _ hy ↦ hss ⟨h21 hx, hB2 hx⟩ ⟨h21 hy, hB2 hy⟩) h₂ h₁
        · exact hT.not_swap_mem (h₂ ⟨hsep, hord, hB2, h21⟩)
            (h₁ ⟨hsep.symm, by rwa [Set.inter_comm], hB1, h12⟩)

/-! ### Minor models controlled by tangles and meshes -/

/-- A minor model `B : W → Set V` in `G` is *controlled by a tangle* `𝒯` if no separation
`(A, C) ∈ 𝒯` of `G` of order `< Nat.card W` has `B x ⊆ A \ C` for some `x : W`. -/
@[expose] def IsControlledByTangle (G : SimpleGraph V) (𝒯 : Set (Set V × Set V))
    {W : Type*} (B : W → Set V) : Prop :=
  ∀ ⦃A C : Set V⦄, G.IsSeparation A C → (A, C) ∈ 𝒯 →
    (A ∩ C).encard < (Nat.card W : ℕ∞) → ∀ x : W, ¬ (B x ⊆ A \ C)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsControlledByTangle`. -/
lemma isControlledByTangle_def (G : SimpleGraph V) (𝒯 : Set (Set V × Set V)) {W : Type*}
    (B : W → Set V) : IsControlledByTangle G 𝒯 B = (∀ ⦃A C : Set V⦄, G.IsSeparation A C →
      (A, C) ∈ 𝒯 → (A ∩ C).encard < (Nat.card W : ℕ∞) → ∀ x : W, ¬ (B x ⊆ A \ C)) := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsControlledByTangle`. -/
@[grind =] lemma isControlledByTangle_iff {G : SimpleGraph V} {𝒯 : Set (Set V × Set V)}
    {W : Type*} {B : W → Set V} : IsControlledByTangle G 𝒯 B ↔ ∀ ⦃A C : Set V⦄, G.IsSeparation A C →
      (A, C) ∈ 𝒯 → (A ∩ C).encard < (Nat.card W : ℕ∞) → ∀ x : W, ¬ (B x ⊆ A \ C) := Iff.rfl

/-- A set `S ⊆ V` is *$t$-linked to a mesh* `M` if every separator `Z` of size `< t` disjoint
from `S` leaves `S` connected in `G - Z` to every `Z`-disjoint horizontal path of `M`. -/
@[expose] def Mesh.IsLinkedTo {G : SimpleGraph V} {w h : ℕ} (M : Mesh G w h) (t : ℕ)
    (S : Set V) : Prop :=
  ∀ Z : Set V, Z.encard < (t : ℕ∞) → Disjoint S Z →
    ∀ i : Fin w, Disjoint (M.horizSet i) Z →
      ∀ x ∈ S, ∀ y ∈ M.horizSet i, ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∉ Z

/-- Definitional unfolding of `PaperLib.SimpleGraph.Mesh.IsLinkedTo`. -/
lemma Mesh.isLinkedTo_def {G : SimpleGraph V} {w h : ℕ} (M : Mesh G w h) (t : ℕ) (S : Set V) :
    M.IsLinkedTo t S = (∀ Z : Set V, Z.encard < (t : ℕ∞) → Disjoint S Z →
      ∀ i : Fin w, Disjoint (M.horizSet i) Z →
        ∀ x ∈ S, ∀ y ∈ M.horizSet i, ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∉ Z) := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.Mesh.IsLinkedTo`. -/
@[grind =] lemma Mesh.isLinkedTo_iff {G : SimpleGraph V} {w h : ℕ} {M : Mesh G w h}
    {t : ℕ} {S : Set V} : M.IsLinkedTo t S ↔ ∀ Z : Set V, Z.encard < (t : ℕ∞) → Disjoint S Z →
      ∀ i : Fin w, Disjoint (M.horizSet i) Z →
        ∀ x ∈ S, ∀ y ∈ M.horizSet i, ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∉ Z := Iff.rfl

private lemma exists_walk_avoiding_of_connected {G : SimpleGraph V} {S Z : Set V}
    (hconn : (G.induce S).Connected) (hdisj : Disjoint S Z) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ∃ q : G.Walk x y, ∀ v ∈ q.support, v ∉ Z := by
  obtain ⟨p⟩ := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨p.map (SimpleGraph.Embedding.induce S).toHom, fun v hv ↦ ?_⟩
  have hv' : v ∈ (p.map (SimpleGraph.Embedding.induce S).toHom).support := hv
  rw [Walk.support_map, List.mem_map] at hv'
  obtain ⟨⟨_, hw⟩, _, rfl⟩ := hv'; exact Set.disjoint_left.mp hdisj hw

/-- Menger characterization (sufficiency): if `S` is connected and has a `t`-linkage to every
horizontal path of `M`, then `S` is `t`-linked to `M`. -/
theorem Mesh.isLinkedTo_of_forall_hasXYLinkage [Finite V] {G : SimpleGraph V} {w h : ℕ}
    (M : Mesh G w h) {t : ℕ} {S : Set V} (hconn : (G.induce S).Connected)
    (hlink : ∀ i : Fin w, G.HasXYLinkage S (M.horizSet i) t) : M.IsLinkedTo t S := by
  intro Z hZ hSZ i hMiZ x hx y hy
  have hZncard : Z.ncard < t := by rw [← (Set.toFinite Z).cast_ncard_eq] at hZ; exact_mod_cast hZ
  by_contra hno
  have hno_all : ∀ a ∈ S, ∀ b ∈ M.horizSet i, ∀ p : G.Walk a b, ∃ z ∈ p.support, z ∈ Z := by
    intro a ha b hb p; by_contra hall; push Not at hall
    obtain ⟨q₁, hq₁⟩ := exists_walk_avoiding_of_connected hconn hSZ hx ha
    obtain ⟨q₂, hq₂⟩ := exists_walk_avoiding_of_connected (walk_support_connected (M.horiz i))
      hMiZ hb hy
    refine hno ⟨(q₁.append p).append q₂, fun v hv ↦ ?_⟩
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hv
    rcases hv with (h1 | h2) | h3; exacts [hq₁ v h1, hall v h2, hq₂ v h3]
  obtain ⟨_, _, hsep, hAB⟩ := G.exists_isXYSeparation_of_forall_walk S (M.horizSet i) Z hno_all
  have hle := (hlink i).card_le_inter_ncard hsep (Set.toFinite _); rw [hAB] at hle; omega

/-- Menger characterization via minimum $X$--$Y$ separator order. -/
theorem Mesh.isLinkedTo_of_le_minXYSepOrder [Finite V] {G : SimpleGraph V} {w h : ℕ}
    (M : Mesh G w h) {t : ℕ} {S : Set V} (hconn : (G.induce S).Connected)
    (hsep : ∀ i : Fin w, t ≤ G.minXYSepOrder S (M.horizSet i)) : M.IsLinkedTo t S :=
  M.isLinkedTo_of_forall_hasXYLinkage hconn fun i ↦ by
    rw [← G.le_maxXYLinkageSize_iff, ← G.menger_minXYSepOrder_eq_maxXYLinkageSize]; exact hsep i

/-- If `S` is nonempty and `t`-linked to `M`, then no separation `(A, C) ∈ meshTangle G M r`
of order `< t` contains `S` in its strict left side `A \ C`. -/
theorem Mesh.IsLinkedTo.not_subset_left_of_mem_meshTangle {G : SimpleGraph V}
    {w h t r : ℕ} {M : Mesh G w h} {S : Set V} (hlink : M.IsLinkedTo t S) (hne : S.Nonempty)
    {A C : Set V} (hAC : (A, C) ∈ meshTangle G M r) (hord : (A ∩ C).encard < (t : ℕ∞)) :
    ¬ (S ⊆ A \ C) := fun hsub ↦ by
  obtain ⟨i, hi⟩ := hAC.2.2.1; obtain ⟨u, hu⟩ := hne; obtain ⟨v, hv⟩ := M.horizSet_nonempty i
  obtain ⟨p, hp⟩ := hlink (A ∩ C) hord
    (Set.disjoint_left.mpr fun _ hz hACz ↦ (hsub hz).2 hACz.2)
    i (Set.disjoint_left.mpr fun _ hz hACz ↦ (hi hz).2 hACz.1) u hu v hv
  obtain ⟨z, hz, hzAC⟩ := hAC.1.exists_mem_inter_of_walk (hsub hu).1 (hi hv).1 p
  exact hp z hz hzAC

/-- A $K_t$-minor model `B : Fin t → Set V` is *controlled by a mesh* `M` if `t ≤ min w h` and
every branch set `B x` is `t`-linked to `M`. -/
@[expose] def IsControlledByMesh {G : SimpleGraph V} {w h t : ℕ} (M : Mesh G w h)
    (B : Fin t → Set V) : Prop := t ≤ min w h ∧ ∀ x : Fin t, M.IsLinkedTo t (B x)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsControlledByMesh`. -/
lemma isControlledByMesh_def {G : SimpleGraph V} {w h t : ℕ} (M : Mesh G w h) (B : Fin t → Set V) :
    IsControlledByMesh M B = (t ≤ min w h ∧ ∀ x : Fin t, M.IsLinkedTo t (B x)) := rfl

/-- Unfolding characterization of `PaperLib.SimpleGraph.IsControlledByMesh`. -/
@[grind =] lemma isControlledByMesh_iff {G : SimpleGraph V} {w h t : ℕ} {M : Mesh G w h}
    {B : Fin t → Set V} : IsControlledByMesh M B ↔
      t ≤ min w h ∧ ∀ x : Fin t, M.IsLinkedTo t (B x) := Iff.rfl

/-- A $K_t$-minor model controlled by `M` is controlled by `meshTangle G M r`. -/
theorem IsControlledByMesh.isControlledByTangle {G : SimpleGraph V} {w h t r : ℕ}
    {M : Mesh G w h} {B : Fin t → Set V} (hB : IsMinorModel (completeGraph (Fin t)) G B)
    (hctrl : IsControlledByMesh M B) : IsControlledByTangle G (meshTangle G M r) B :=
  fun _ _ _ hAC hord x ↦ (hctrl.2 x).not_subset_left_of_mem_meshTangle (hB.nonempty x) hAC
    (by simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using hord)

/-! ### Concrete positive and negative witnesses -/

section ConcreteWitnesses
open PaperLib.Combinatorics.Grid
open _root_.Combinatorics.Grid

/-- Positive witness: `rectGridGraph 4 4` carries a $(4 \times 4)$-mesh with an order-$3$ tangle. -/
theorem rectGridGraph_four_mesh_isTangle_three :
    (rectGridGraph 4 4).IsTangle 3
      (meshTangle (rectGridGraph 4 4) (rectGridGraphMesh 4 4 (by omega) (by omega)) 3) :=
  (rectGridGraphMesh 4 4 (by omega) (by omega)).isTangle_meshTangle (by omega) (by omega)

/-- Positive witness: `rectGridGraph 3 3` carries a $(3 \times 3)$-mesh with an order-$3$ tangle. -/
theorem rectGridGraph_three_mesh_isTangle_three :
    (rectGridGraph 3 3).IsTangle 3
      (meshTangle (rectGridGraph 3 3) (rectGridGraphMesh 3 3 (by omega) (by omega)) 3) :=
  (rectGridGraphMesh 3 3 (by omega) (by omega)).isTangle_meshTangle_three (by omega)

private lemma isMinorModel_self_singleton {G : SimpleGraph V} :
    IsMinorModel G G (fun v : V ↦ ({v} : Set V)) :=
  ⟨fun u ↦ Set.singleton_nonempty u,
    fun u ↦ { preconnected := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by subst hx; subst hy; exact Reachable.refl _
              nonempty := ⟨⟨u, rfl⟩⟩ },
    fun _ _ hne ↦ Set.disjoint_singleton.mpr hne, fun u v hadj ↦ ⟨u, rfl, v, rfl, hadj⟩⟩

/-- Positive witness: `completeGraph (Fin 4)` has a clique-minor tangle of order $3$. -/
theorem isTangle_cliqueMinorTangle_completeGraph_fin4_three :
    (completeGraph (Fin 4)).IsTangle 3
      (cliqueMinorTangle (completeGraph (Fin 4)) (fun i : Fin 4 ↦ ({i} : Set (Fin 4))) 3) :=
  IsMinorModel.isTangle_cliqueMinorTangle isMinorModel_self_singleton (by omega) (by omega)

example : ((completeGraph (Fin 4)).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4))).IsTangle 2
    (tangleDelete (completeGraph (Fin 4))
      (cliqueMinorTangle (completeGraph (Fin 4)) (fun i : Fin 4 ↦ ({i} : Set (Fin 4))) 3)
      2 {0}) :=
  IsTangle.tangleDelete (m := 1) isTangle_cliqueMinorTangle_completeGraph_fin4_three (by simp)

/-- Negative sharpness witness: `completeGraph (Fin 4)` admits no tangle of order $4$. -/
theorem not_isTangle_completeGraph_fin4_four (𝒯 : Set (Set (Fin 4) × Set (Fin 4))) :
    ¬ (completeGraph (Fin 4)).IsTangle 4 𝒯 := not_isTangle_completeGraph_of_lt (by omega) 𝒯

/-- Positive witness: `completeGraph (Fin 5)` has a clique-minor tangle of order $4$. -/
theorem isTangle_cliqueMinorTangle_completeGraph_fin5_four :
    (completeGraph (Fin 5)).IsTangle 4
      (cliqueMinorTangle (completeGraph (Fin 5)) (fun i : Fin 5 ↦ ({i} : Set (Fin 5))) 4) :=
  IsMinorModel.isTangle_cliqueMinorTangle isMinorModel_self_singleton (by omega) (by omega)

/-- Negative witness: an edgeless graph `⊥` has no $(2 \times 2)$-mesh. -/
theorem isEmpty_mesh_bot_two : IsEmpty (Mesh (⊥ : SimpleGraph V) 2 2) := ⟨fun M ↦ by
  have hwalk : ∀ {u v : V} (p : (⊥ : SimpleGraph V).Walk u v), p.support = [u] := fun p ↦ by
    cases p with | nil => rfl | cons h _ => exact h.elim
  obtain ⟨_, hx0, hxv0⟩ := M.inter_nonempty 0 0; obtain ⟨_, hy0, hyv1⟩ := M.inter_nonempty 0 1
  rw [Mesh.mem_horizSet_iff, hwalk (M.horiz 0), List.mem_singleton] at hx0 hy0
  exact Set.disjoint_left.mp (M.vert_disjoint (by decide : (0 : Fin 2) ≠ 1))
    (hx0 ▸ hxv0) (hy0 ▸ hyv1)⟩

/-- Negative witness: `⊥` on `Fin 2` does not contain a $(2 \times 1)$-wall. -/
theorem not_isWall_bot_two_one : ¬ IsWall (⊥ : SimpleGraph (Fin 2)) 2 1 := fun hwall ↦ by
  have hbot : elementaryWall 2 1 = ⊥ := IsMinor.eq_bot_of_eq_bot hwall.isMinor rfl
  have hadj : (elementaryWall 2 1).Adj
      ⟨((0 : Fin 2), (0 : Fin 2)), by rw [mem_elementaryWallVertices_iff]; decide⟩
      ⟨((1 : Fin 2), (0 : Fin 2)), by rw [mem_elementaryWallVertices_iff]; decide⟩ := by
    rw [elementaryWall_adj, elementaryWallGrid_adj]; dsimp only; decide
  rw [hbot] at hadj; exact hadj

end ConcreteWitnesses

end SimpleGraph

end PaperLib
