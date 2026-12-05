module

public import CslibFrontier.Computability.Complexity.Classes.P
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Computability.Complexity.EdmondsMatching.PolyTime
public import PaperLib.Computability.Complexity.MaxWeightMatching

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.List.GetD

/-!
# Rooted-Tree Edge Partition, Feasible Color Sets, and Bipartite Matching Reduction

This module develops the general combinatorial theory underlying the Marcotte–Seymour theorem on
list edge coloring of finite trees, defines the decision language
`PaperLib.Complexity.TreeListEdgeCol` and its polynomial-time encoding
`PaperLib.Complexity.encTreeListEdgeCol`, and reduces bipartite left-saturating matching to
`PaperLib.Complexity.MaxWeightMatching` in polynomial time under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Proper list edge colorings**: `PaperLib.Complexity.IsProperListEdgeColoring`,
   `PaperLib.Complexity.IsListEdgeColorable`, and `PaperLib.Complexity.IsProperListEdgeColoringOn`.
2. **Rooted-tree edge partition and incidence structure**: rooting any finite tree `G` at `r`, we
   define the parent edge bijection `PaperLib.Complexity.parentEdgeEquiv` and rooted branch edge
   sets `PaperLib.Complexity.branchEdges`, proving their disjoint union decomposition and incidence
   structure (`PaperLib.Complexity.branchEdges_eq_insert_biUnion`,
   `PaperLib.Complexity.lineGraph_adj_branchEdges_children`,
   `PaperLib.Complexity.lineGraph_adj_parentEdge_branchEdges`).
3. **Feasible parent-edge color sets and Hall characterization**: we define bottom-up feasible
   color sets `PaperLib.Complexity.feasibleColors` and child-color bipartite graphs
   `PaperLib.Complexity.childColorBipartite`, prove the exact branch and root characterizations
   (`PaperLib.Complexity.feasibleColors_iff`,
   `PaperLib.Complexity.isListEdgeColorable_iff_exists_injective`,
   `PaperLib.Complexity.isListEdgeColorable_iff_childColorBipartite`), and deduce the Hall-type
   characterizations (`PaperLib.Complexity.feasibleColors_iff_hall`,
   `PaperLib.Complexity.isListEdgeColorable_iff_hall`).
4. **Decision language and bipartite matching reduction**: defines `TreeListEdgeCol`, proves the
   finite-tree characterization of well-formed instances
   (`PaperLib.Complexity.TreeListEdgeColInstance.isWellFormed_iff_isTree`), and reduces bipartite
   saturating matching to `MaxWeightMatching` in polynomial time
   (`PaperLib.Complexity.bipartiteMatchingInstance`,
   `PaperLib.Complexity.bipartiteMatchingInstance_mem_iff`,
   `PaperLib.Complexity.computableInPolyTime_decideBipartiteMatching`).

## Main definitions

* `PaperLib.Complexity.IsProperListEdgeColoring`: proper `L`-list edge colorings of a simple graph.
* `PaperLib.Complexity.IsListEdgeColorable`: existence of a proper `L`-list edge coloring.
* `PaperLib.Complexity.parentEdge`: the parent edge `{v, p(v)}` in a rooted tree.
* `PaperLib.Complexity.branchEdges`: the rooted branch edge set `E_v^+`.
* `PaperLib.Complexity.feasibleColors`: bottom-up feasible parent-edge colors `F(v)`.
* `PaperLib.Complexity.childColorBipartite`: the bipartite graph `B_v - α` / `B_r`.
* `PaperLib.Complexity.ListColoredEdge`: an undirected edge with a list of allowed colors.
* `PaperLib.Complexity.TreeListEdgeColInstance`: instances `(numVertices, edges)`.
* `PaperLib.Complexity.encTreeListEdgeCol`: canonical polynomial-time encoding `e_TLEC`.
* `PaperLib.Complexity.TreeListEdgeCol`: the tree list edge-coloring decision language.
* `PaperLib.Complexity.bipartiteMatchingInstance`: reduction `M(r, K, rows)` to
  `MaxWeightMatching`.

## Main results

* `PaperLib.Complexity.feasibleColors_iff`: Marcotte–Seymour feasible-set characterization for
  rooted branches `E_v^+`.
* `PaperLib.Complexity.isListEdgeColorable_iff_exists_injective`,
  `PaperLib.Complexity.isListEdgeColorable_iff_childColorBipartite`: Marcotte–Seymour
  characterization of `L`-list edge-colorability of `T` via `B_r`.
* `PaperLib.Complexity.feasibleColors_iff_hall`,
  `PaperLib.Complexity.isListEdgeColorable_iff_hall`: Hall-type characterizations.
* `PaperLib.Complexity.TreeListEdgeColInstance.isWellFormed_iff_isTree`: finite-tree
  characterization of well-formed instances.
* `PaperLib.Complexity.bipartiteMatchingInstance_isWellFormed`,
  `PaperLib.Complexity.bipartiteMatchingInstance_mem_iff`,
  `PaperLib.Complexity.computableInPolyTime_decideBipartiteMatching`: polynomial-time reduction of
  bipartite saturating matching to `MaxWeightMatching`.

## References

* O. Marcotte and P. D. Seymour, *Extending an edge-coloring*,
  J. Graph Theory **14** (1990), no. 5, 565–573, doi:10.1002/jgt.3190140508.
-/

public section

namespace PaperLib.Complexity

open Finset
open _root_.SimpleGraph

section Combinatorics

variable {V C : Type*}

/-- A map `c : G.EdgeLabeling C` is a proper `L`-list edge coloring of `G` if `c e ∈ L e` for
every edge `e : G.edgeSet` and distinct incident edges receive distinct colors. -/
@[expose]
def IsProperListEdgeColoring (G : SimpleGraph V) (L : G.edgeSet → Finset C)
    (c : G.EdgeLabeling C) : Prop :=
  (∀ e : G.edgeSet, c e ∈ L e) ∧ G.IsProperEdgeColoring c

lemma isProperListEdgeColoring_iff (G : SimpleGraph V) (L : G.edgeSet → Finset C)
    (c : G.EdgeLabeling C) :
    IsProperListEdgeColoring G L c ↔
      (∀ e : G.edgeSet, c e ∈ L e) ∧ G.IsProperEdgeColoring c :=
  Iff.rfl

/-- A simple graph `G` is `L`-list edge-colorable if it admits a proper `L`-list edge coloring. -/
@[expose]
def IsListEdgeColorable (G : SimpleGraph V) (L : G.edgeSet → Finset C) : Prop :=
  ∃ c : G.EdgeLabeling C, IsProperListEdgeColoring G L c

lemma isListEdgeColorable_iff (G : SimpleGraph V) (L : G.edgeSet → Finset C) :
    IsListEdgeColorable G L ↔ ∃ c : G.EdgeLabeling C, IsProperListEdgeColoring G L c :=
  Iff.rfl

/-- A map `c : G.EdgeLabeling C` is a proper `L`-list edge coloring restricted to an edge subset
`E ⊆ G.edgeSet` if `c e ∈ L e` for every `e ∈ E` and distinct incident edges in `E` receive
distinct colors. -/
@[expose]
def IsProperListEdgeColoringOn (G : SimpleGraph V) (L : G.edgeSet → Finset C)
    (E : Set G.edgeSet) (c : G.EdgeLabeling C) : Prop :=
  (∀ e ∈ E, c e ∈ L e) ∧ ∀ ⦃e₁ e₂ : G.edgeSet⦄, e₁ ∈ E → e₂ ∈ E →
    G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂

lemma isProperListEdgeColoringOn_univ_iff (G : SimpleGraph V) (L : G.edgeSet → Finset C)
    (c : G.EdgeLabeling C) :
    IsProperListEdgeColoringOn G L Set.univ c ↔ IsProperListEdgeColoring G L c := by
  simp [IsProperListEdgeColoringOn, IsProperListEdgeColoring, SimpleGraph.isProperEdgeColoring_iff]

section RootedTreeEdges

variable {G : SimpleGraph V} (hG : G.IsTree) (r : V)

/-- For a non-root vertex `v ≠ r` in a rooted tree `(G, r)`, its parent edge `{v, p(v)}` in
`G.edgeSet`. -/
noncomputable def parentEdge (v : V) (hv : v ≠ r) : G.edgeSet :=
  ⟨s(v, hG.treeParent r v), (hG.adj_treeParent hv).symm⟩

theorem parentEdge_mem_left {v : V} (hv : v ≠ r) :
    v ∈ (parentEdge hG r v hv).1 :=
  Sym2.mem_mk_left v (hG.treeParent r v)

theorem parentEdge_mem_right {v : V} (hv : v ≠ r) :
    hG.treeParent r v ∈ (parentEdge hG r v hv).1 :=
  Sym2.mem_mk_right v (hG.treeParent r v)

theorem parentEdge_eq_of_isChild {w v : V} (hw : hG.IsChild r w v) :
    parentEdge hG r v hw.ne_root = ⟨s(w, v), hw.adj⟩ := by
  refine Subtype.ext ?_
  dsimp [parentEdge]
  rw [hG.isAncestor_treeParent_of_isChild hw, Sym2.eq_swap]

theorem parentEdge_inj {v₁ v₂ : V} (hv₁ : v₁ ≠ r) (hv₂ : v₂ ≠ r)
    (h : parentEdge hG r v₁ hv₁ = parentEdge hG r v₂ hv₂) : v₁ = v₂ := by
  have hsym : s(v₁, hG.treeParent r v₁) = s(v₂, hG.treeParent r v₂) := congrArg Subtype.val h
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h12, _⟩ | ⟨h1p, h2p⟩
  · exact h12
  · have hd1 : G.vertexLength r (hG.treeParent r v₁) + 1 = G.vertexLength r v₁ :=
      hG.vertexLength_treeParent_add_one hv₁
    have hd2 : G.vertexLength r (hG.treeParent r v₂) + 1 = G.vertexLength r v₂ :=
      hG.vertexLength_treeParent_add_one hv₂
    rw [h2p] at hd1
    rw [← h1p] at hd2
    omega

theorem existsUnique_parentEdge (e : G.edgeSet) :
    ∃! u : {v : V // v ≠ r}, parentEdge hG r u.1 u.2 = e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := he
    rcases (hG.adj_iff_isChild_or_isChild (o := r)).mp hadj with hab | hba
    · refine ⟨⟨b, hab.ne_root⟩, parentEdge_eq_of_isChild hG r hab, ?_⟩
      rintro ⟨u, hu⟩ heq
      exact Subtype.ext (parentEdge_inj hG r hu hab.ne_root
        (heq.trans (parentEdge_eq_of_isChild hG r hab).symm))
    · refine ⟨⟨a, hba.ne_root⟩, ?_, ?_⟩
      · simpa [Sym2.eq_swap] using parentEdge_eq_of_isChild hG r hba
      · rintro ⟨u, hu⟩ heq
        have hba' : parentEdge hG r a hba.ne_root = ⟨s(a, b), he⟩ := by
          simpa [Sym2.eq_swap] using parentEdge_eq_of_isChild hG r hba
        exact Subtype.ext (parentEdge_inj hG r hu hba.ne_root (heq.trans hba'.symm))

/-- Canonical bijection from non-root vertices `{v : V // v ≠ r}` to edges `G.edgeSet` via
`v ↦ e_v`. -/
noncomputable def parentEdgeEquiv : {v : V // v ≠ r} ≃ G.edgeSet :=
  Equiv.ofBijective (fun u => parentEdge hG r u.1 u.2)
    ⟨fun _ _ h => Subtype.ext (parentEdge_inj hG r _ _ h),
     fun e => (existsUnique_parentEdge hG r e).exists⟩

@[simp]
theorem parentEdgeEquiv_apply (u : {v : V // v ≠ r}) :
    parentEdgeEquiv hG r u = parentEdge hG r u.1 u.2 :=
  Equiv.ofBijective_apply _ _ u

theorem parentEdge_ne_of_ne {v₁ v₂ : V} (hv₁ : v₁ ≠ r) (hv₂ : v₂ ≠ r) (hne : v₁ ≠ v₂) :
    parentEdge hG r v₁ hv₁ ≠ parentEdge hG r v₂ hv₂ :=
  fun h => hne (parentEdge_inj hG r hv₁ hv₂ h)

/-- The rooted branch edge set `E_v^+`: `{e_v} ∪ E(T[V_v])` when `v ≠ r`, and `Set.univ` when
`v = r`. -/
noncomputable def branchEdges (v : V) : Set G.edgeSet := by
  classical
  exact if hv : v = r then Set.univ
  else insert (parentEdge hG r v hv) {e : G.edgeSet | ∀ x ∈ e.1, x ∈ hG.sector r v}

theorem branchEdges_root : branchEdges hG r r = Set.univ := by
  simp [branchEdges]

theorem mem_branchEdges_iff {v : V} {e : G.edgeSet} :
    e ∈ branchEdges hG r v ↔
      ∃ (u : V) (hu : u ≠ r), u ∈ hG.sector r v ∧ e = parentEdge hG r u hu := by
  by_cases hv : v = r
  · subst hv
    rw [branchEdges_root]
    constructor
    · intro _
      obtain ⟨⟨u, hu⟩, rfl⟩ := (parentEdgeEquiv hG v).surjective e
      exact ⟨u, hu, by simp, rfl⟩
    · intro _; trivial
  · simp only [branchEdges, hv, ↓reduceDIte, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | hsub)
      · exact ⟨v, hv, hG.self_mem_sector r v, rfl⟩
      · obtain ⟨⟨u, hu⟩, rfl⟩ := (parentEdgeEquiv hG r).surjective e
        exact ⟨u, hu, hsub u (parentEdge_mem_left hG r hu), rfl⟩
    · rintro ⟨u, hu, husec, rfl⟩
      by_cases huv : u = v
      · subst huv; left; rfl
      · right
        intro x hx
        have hxuv : x = u ∨ x = hG.treeParent r u := by
          simpa [parentEdge, Sym2.mem_iff] using hx
        rcases hxuv with rfl | rfl
        · exact husec
        · have hanc : hG.IsAncestor r v u := husec
          rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hu).mp hanc with hvu | hp
          · exact absurd hvu.symm huv
          · exact hp

theorem branchEdges_eq_insert_biUnion {v : V} (hv : v ≠ r) :
    branchEdges hG r v =
      insert (parentEdge hG r v hv) (⋃ w ∈ hG.children r v, branchEdges hG r w) := by
  ext e
  rw [mem_branchEdges_iff, Set.mem_insert_iff, Set.mem_iUnion₂]
  constructor
  · rintro ⟨u, hu, husec, rfl⟩
    by_cases huv : u = v
    · subst huv; left; rfl
    · right
      obtain ⟨w, ⟨hwc, hwsec⟩, _⟩ :=
        (hG.mem_sector_ne_iff_existsUnique_child (o := r) (u := v) (v := u)).mp ⟨husec, huv⟩
      exact ⟨w, hwc, (mem_branchEdges_iff hG r).mpr ⟨u, hu, hwsec, rfl⟩⟩
  · rintro (rfl | ⟨w, hwc, hwmem⟩)
    · exact ⟨v, hv, hG.self_mem_sector r v, rfl⟩
    · obtain ⟨u, hu, husec, rfl⟩ := (mem_branchEdges_iff hG r).mp hwmem
      exact ⟨u, hu, hG.isAncestor_trans hwc.isAncestor husec, rfl⟩

theorem branchEdges_root_eq_biUnion :
    branchEdges hG r r = ⋃ w ∈ hG.children r r, branchEdges hG r w := by
  ext e
  rw [branchEdges_root, Set.mem_iUnion₂]
  constructor
  · intro _
    obtain ⟨⟨u, hu⟩, rfl⟩ := (parentEdgeEquiv hG r).surjective e
    have husec : u ∈ hG.sector r r ∧ u ≠ r := ⟨by simp, hu⟩
    obtain ⟨w, ⟨hwc, hwsec⟩, _⟩ :=
      (hG.mem_sector_ne_iff_existsUnique_child (o := r) (u := r) (v := u)).mp husec
    exact ⟨w, hwc, (mem_branchEdges_iff hG r).mpr ⟨u, hu, hwsec, rfl⟩⟩
  · intro _; trivial

theorem parentEdge_mem_branchEdges {v : V} (hv : v ≠ r) :
    parentEdge hG r v hv ∈ branchEdges hG r v :=
  (mem_branchEdges_iff hG r).mpr ⟨v, hv, hG.self_mem_sector r v, rfl⟩

theorem parentEdge_notMem_branchEdges_of_isChild {v w : V} (hv : v ≠ r)
    (hw : hG.IsChild r v w) :
    parentEdge hG r v hv ∉ branchEdges hG r w := by
  intro hmem
  obtain ⟨u, hu, husec, heq⟩ := (mem_branchEdges_iff hG r).mp hmem
  obtain rfl := parentEdge_inj hG r hv hu heq
  exact hG.notMem_sector_of_isChild hw husec

theorem disjoint_branchEdges_of_isChild_ne {v w₁ w₂ : V}
    (hw₁ : hG.IsChild r v w₁) (hw₂ : hG.IsChild r v w₂) (hne : w₁ ≠ w₂) :
    Disjoint (branchEdges hG r w₁) (branchEdges hG r w₂) := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  obtain ⟨u₁, hu₁, hu₁sec, rfl⟩ := (mem_branchEdges_iff hG r).mp he₁
  obtain ⟨u₂, hu₂, hu₂sec, heq⟩ := (mem_branchEdges_iff hG r).mp he₂
  obtain rfl := parentEdge_inj hG r hu₁ hu₂ heq
  exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hw₁ hw₂ hne) hu₁sec hu₂sec

theorem mem_branchEdges_endpoint_subset {w : V} (hw : w ≠ r) {e : G.edgeSet}
    (he : e ∈ branchEdges hG r w) {x : V} (hx : x ∈ e.1) :
    x ∈ hG.sector r w ∨ x = hG.treeParent r w := by
  obtain ⟨u, hu, husec, rfl⟩ := (mem_branchEdges_iff hG r).mp he
  have hxuv : x = u ∨ x = hG.treeParent r u := by
    simpa [parentEdge, Sym2.mem_iff] using hx
  rcases hxuv with rfl | rfl
  · exact Or.inl husec
  · by_cases huw : u = w
    · subst huw; exact Or.inr rfl
    · have hp : hG.IsAncestor r w (hG.treeParent r u) := by
        rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hu).mp husec with h | h
        · exact absurd h.symm huw
        · exact h
      exact Or.inl hp

theorem mem_branchEdges_parent_mem_iff {v w : V} (hw : hG.IsChild r v w)
    {e : G.edgeSet} (he : e ∈ branchEdges hG r w) :
    v ∈ e.1 ↔ e = parentEdge hG r w hw.ne_root := by
  constructor
  · intro hvmem
    rcases mem_branchEdges_endpoint_subset hG r hw.ne_root he hvmem with hvsec | _
    · exact absurd hvsec (hG.notMem_sector_of_isChild hw)
    · obtain ⟨u, hu, husec, rfl⟩ := (mem_branchEdges_iff hG r).mp he
      by_cases huw : u = w
      · subst huw; rfl
      · have hp : hG.IsAncestor r w (hG.treeParent r u) := by
          rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hu).mp husec with h | h
          · exact absurd h.symm huw
          · exact h
        have hmem : ∀ x ∈ (parentEdge hG r u hu).1, x ∈ hG.sector r w := by
          intro x hx
          have hxuv : x = u ∨ x = hG.treeParent r u := by
            simpa [parentEdge, Sym2.mem_iff] using hx
          rcases hxuv with rfl | rfl
          · exact husec
          · exact hp
        exact absurd (hmem v hvmem) (hG.notMem_sector_of_isChild hw)
  · rintro rfl
    exact hG.isAncestor_treeParent_of_isChild hw ▸ parentEdge_mem_right hG r hw.ne_root

theorem lineGraph_adj_branchEdges_children {v w₁ w₂ : V}
    (hw₁ : hG.IsChild r v w₁) (hw₂ : hG.IsChild r v w₂) (hne : w₁ ≠ w₂)
    {e₁ e₂ : G.edgeSet} (he₁ : e₁ ∈ branchEdges hG r w₁) (he₂ : e₂ ∈ branchEdges hG r w₂)
    (hadj : G.lineGraph.Adj e₁ e₂) :
    e₁ = parentEdge hG r w₁ hw₁.ne_root ∧ e₂ = parentEdge hG r w₂ hw₂.ne_root := by
  obtain ⟨_, x, hx₁, hx₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
  have hx1' := mem_branchEdges_endpoint_subset hG r hw₁.ne_root he₁ hx₁
  have hx2' := mem_branchEdges_endpoint_subset hG r hw₂.ne_root he₂ hx₂
  have hp1 : hG.treeParent r w₁ = v := hG.isAncestor_treeParent_of_isChild hw₁
  have hp2 : hG.treeParent r w₂ = v := hG.isAncestor_treeParent_of_isChild hw₂
  have hxv : x = v := by
    rcases hx1' with hx1s | rfl
    · rcases hx2' with hx2s | rfl
      · exact absurd hx2s (Set.disjoint_left.mp
          (hG.disjoint_sector_of_isChild_ne hw₁ hw₂ hne) hx1s)
      · exact hp2
    · exact hp1
  subst hxv
  exact ⟨(mem_branchEdges_parent_mem_iff hG r hw₁ he₁).mp hx₁,
    (mem_branchEdges_parent_mem_iff hG r hw₂ he₂).mp hx₂⟩

theorem lineGraph_adj_parentEdge_branchEdges {v w : V} (hv : v ≠ r)
    (hw : hG.IsChild r v w) {e : G.edgeSet} (he : e ∈ branchEdges hG r w)
    (hadj : G.lineGraph.Adj (parentEdge hG r v hv) e) :
    e = parentEdge hG r w hw.ne_root := by
  obtain ⟨_, x, hxv, hxe⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
  have hxv' : x = v ∨ x = hG.treeParent r v := by
    simpa [parentEdge, Sym2.mem_iff] using hxv
  have hxw' := mem_branchEdges_endpoint_subset hG r hw.ne_root he hxe
  have hpw : hG.treeParent r w = v := hG.isAncestor_treeParent_of_isChild hw
  have hx_eq : x = v := by
    rcases hxv' with rfl | rfl
    · rfl
    · rcases hxw' with hxs | hxp
      · have hanc_w : hG.IsAncestor r (hG.treeParent r v) v := hG.treeParent_isAncestor hv
        have hanc_v : hG.IsAncestor r v (hG.treeParent r v) := hG.isAncestor_trans hw.isAncestor hxs
        have hEq : hG.treeParent r v = v := hG.isAncestor_antisymm hanc_w hanc_v
        exact absurd hEq (hG.adj_treeParent hv).ne
      · rw [hpw] at hxp
        exact hxp
  subst hx_eq
  exact (mem_branchEdges_parent_mem_iff hG r hw he).mp hxe

end RootedTreeEdges

section FeasibleSets

variable {V C : Type*}

private lemma feasibleColors_wf_lt [Finite V] {G : SimpleGraph V} (hG : G.IsTree) (r v : V)
    (w : hG.children r v) :
    Nat.card V - G.dist r w.1 < Nat.card V - G.dist r v := by
  have hdist : G.dist r w.1 = G.dist r v + 1 := (hG.isChild_iff_adj_and_dist_eq.mp w.2).2
  have hlt : G.dist r w.1 < Nat.card V := by
    have : Fintype V := Fintype.ofFinite V
    rw [@Nat.card_eq_fintype_card V this, ← hG.uniquePath_length_eq_dist]
    exact (hG.uniquePath_isPath r w.1).length_lt
  omega

/-- Bottom-up feasible parent-edge color set `F(v) ⊆ L(e_v)` for `v ≠ r` (and `∅` at `v = r`). -/
noncomputable def feasibleColors [Finite V] {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    (L : G.edgeSet → Finset C) (v : V) : Finset C :=
  @dite _ (v = r) (Classical.propDecidable _) (fun _ => ∅) fun hv =>
    @Finset.filter C
      (fun α => ∃ μ : hG.children r v → C, Function.Injective μ ∧
        ∀ w : hG.children r v, μ w ∈ feasibleColors hG r L w.1 ∧ μ w ≠ α)
      (Classical.decPred _) (L (parentEdge hG r v hv))
termination_by Nat.card V - G.dist r v
decreasing_by
  exact feasibleColors_wf_lt hG r v ‹_›

theorem mem_feasibleColors_iff [Finite V] {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    (L : G.edgeSet → Finset C) {v : V} (hv : v ≠ r) {α : C} :
    α ∈ feasibleColors hG r L v ↔
      α ∈ L (parentEdge hG r v hv) ∧
        ∃ μ : hG.children r v → C, Function.Injective μ ∧
          ∀ w : hG.children r v, μ w ∈ feasibleColors hG r L w.1 ∧ μ w ≠ α := by
  rw [feasibleColors]
  simp [hv]

theorem feasibleColors_subset_list [Finite V] {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    (L : G.edgeSet → Finset C) {v : V} (hv : v ≠ r) :
    feasibleColors hG r L v ⊆ L (parentEdge hG r v hv) := by
  intro α hα
  exact ((mem_feasibleColors_iff hG r L hv).mp hα).1

/-- Bipartite graph on `S ⊕ R` with edges between `w ∈ S` and `β ∈ R` whenever `β ∈ F w`. -/
@[expose]
def childColorBipartite (F : V → Finset C) (S : Finset V) (R : Finset C) :
    SimpleGraph (↥S ⊕ ↥R) where
  Adj x y :=
    match x, y with
    | .inl w, .inr β => β.1 ∈ F w.1
    | .inr β, .inl w => β.1 ∈ F w.1
    | _, _ => False
  symm := ⟨fun {x y} h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

/-- A subgraph `M` of a bipartite graph on `L ⊕ R` is an `L`-saturating matching if `M` is a
matching and covers every vertex in `L`. -/
@[expose]
def IsLeftSaturatingMatching {L R : Type*} (B : SimpleGraph (L ⊕ R)) : Prop :=
  ∃ M : B.Subgraph, M.IsMatching ∧ ∀ l : L, Sum.inl l ∈ M.verts

theorem isLeftSaturatingMatching_childColorBipartite_iff (F : V → Finset C) (S : Finset V)
    (R : Finset C) (hsub : ∀ w ∈ S, F w ⊆ R) :
    IsLeftSaturatingMatching (childColorBipartite F S R) ↔
      ∃ μ : ↥S → C, Function.Injective μ ∧ ∀ w : ↥S, μ w ∈ F w.1 := by
  constructor
  · rintro ⟨M, hM, hcov⟩
    choose f hf using fun w : ↥S => hM (hcov w)
    have hright : ∀ w : ↥S, ∃ β : ↥R, f w = Sum.inr β := by
      intro w
      have hadj : (childColorBipartite F S R).Adj (.inl w) (f w) := M.adj_sub (hf w).1
      cases hfw : f w with
      | inl w' => simp [childColorBipartite, hfw] at hadj
      | inr β => exact ⟨β, rfl⟩
    choose β hβ using hright
    refine ⟨fun w => (β w).1, ?_, ?_⟩
    · intro w₁ w₂ heq
      have hβeq : β w₁ = β w₂ := Subtype.ext heq
      have h1 : M.Adj (.inl w₁) (.inr (β w₁)) := by simpa [hβ w₁] using (hf w₁).1
      have h2 : M.Adj (.inl w₂) (.inr (β w₁)) := by simpa [hβ w₂, hβeq] using (hf w₂).1
      have hmem : Sum.inr (β w₁) ∈ M.verts := M.edge_vert h1.symm
      have hu := (hM hmem).unique h1.symm h2.symm
      exact Sum.inl.inj hu
    · intro w
      have hadj : (childColorBipartite F S R).Adj (.inl w) (.inr (β w)) := by
        simpa [hβ w] using M.adj_sub (hf w).1
      exact hadj
  · rintro ⟨μ, hinj, hmem⟩
    let β : ↥S → ↥R := fun w => ⟨μ w, hsub w.1 w.2 (hmem w)⟩
    have hβinj : Function.Injective β := fun w₁ w₂ h => hinj (congrArg Subtype.val h)
    let M : (childColorBipartite F S R).Subgraph :=
      { verts := {x | (∃ w, x = .inl w) ∨ ∃ w, x = .inr (β w)}
        Adj := fun x y => ∃ w : ↥S,
          (x = .inl w ∧ y = .inr (β w)) ∨ (x = .inr (β w) ∧ y = .inl w)
        adj_sub := by
          rintro x y ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hmem w
          · exact hmem w
        edge_vert := by
          rintro x y ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨w, rfl⟩
          · exact Or.inr ⟨w, rfl⟩
        symm := ⟨fun {x y} h => by
          rcases h with ⟨w, hxy | hxy⟩
          · exact ⟨w, Or.inr ⟨hxy.2, hxy.1⟩⟩
          · exact ⟨w, Or.inl ⟨hxy.2, hxy.1⟩⟩⟩ }
    refine ⟨M, ?_, fun l => Or.inl ⟨l, rfl⟩⟩
    rintro x (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · refine ⟨.inr (β w), ⟨w, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro y ⟨w', ⟨hw', rfl⟩ | ⟨habs, _⟩⟩
      · cases Sum.inl.inj hw'; rfl
      · cases habs
    · refine ⟨.inl w, ⟨w, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro y ⟨w', ⟨habs, _⟩ | ⟨hβ', rfl⟩⟩
      · cases habs
      · rw [hβinj (Sum.inr.inj hβ')]

/-- **Marcotte–Seymour Feasible-Set Characterization (Theorem 1(i))**: `α ∈ F(v)` iff `E_v^+`
admits a proper `L`-list edge coloring with `c(e_v) = α`. -/
theorem feasibleColors_iff [Finite V] {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    (L : G.edgeSet → Finset C) :
    ∀ (v : V) (hv : v ≠ r) (α : C),
      α ∈ feasibleColors hG r L v ↔
        ∃ c : G.EdgeLabeling C,
          IsProperListEdgeColoringOn G L (branchEdges hG r v) c ∧
            c (parentEdge hG r v hv) = α := by
  have : Fintype V := Fintype.ofFinite V
  intro v
  have hwf : ∀ k (u : V), Nat.card V - G.dist r u = k →
      ∀ (hu : u ≠ r) (α : C),
        α ∈ feasibleColors hG r L u ↔
          ∃ c : G.EdgeLabeling C,
            IsProperListEdgeColoringOn G L (branchEdges hG r u) c ∧
              c (parentEdge hG r u hu) = α := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rintro u rfl hu α
      rw [mem_feasibleColors_iff hG r L hu]
      constructor
      · rintro ⟨hαL, μ, hμinj, hμmem⟩
        have hchild : ∀ w : hG.children r u,
            ∃ cw : G.EdgeLabeling C,
              IsProperListEdgeColoringOn G L (branchEdges hG r w.1) cw ∧
                cw (parentEdge hG r w.1 w.2.ne_root) = μ w := by
          intro w
          have hdist : G.dist r w.1 = G.dist r u + 1 :=
            (hG.isChild_iff_adj_and_dist_eq.mp w.2).2
          have hlt : G.dist r w.1 < Nat.card V := by
            rw [Nat.card_eq_fintype_card, ← hG.uniquePath_length_eq_dist]
            exact (hG.uniquePath_isPath r w.1).length_lt
          have hlt_k : Nat.card V - G.dist r w.1 < Nat.card V - G.dist r u := by omega
          exact (ih _ hlt_k w.1 rfl w.2.ne_root (μ w)).mp (hμmem w).1
        choose cw hcw_prop hcw_val using hchild
        classical
        let c : G.EdgeLabeling C := fun e =>
          if e = parentEdge hG r u hu then α
          else if h : ∃ w : hG.children r u, e ∈ branchEdges hG r w.1 then
            cw h.choose e
          else α
        have hc_parent : c (parentEdge hG r u hu) = α := by simp [c]
        have hc_child : ∀ (w : hG.children r u) {e : G.edgeSet},
            e ∈ branchEdges hG r w.1 → c e = cw w e := by
          intro w e he
          have hne_p : e ≠ parentEdge hG r u hu := by
            intro heq
            rw [heq] at he
            exact parentEdge_notMem_branchEdges_of_isChild hG r hu w.2 he
          have hex : ∃ w' : hG.children r u, e ∈ branchEdges hG r w'.1 := ⟨w, he⟩
          have hch : hex.choose = w := by
            by_contra hne
            have hdisj := disjoint_branchEdges_of_isChild_ne hG r hex.choose.2 w.2
              (fun h => hne (Subtype.ext h))
            exact Set.disjoint_left.mp hdisj hex.choose_spec he
          simp only [c, hne_p, ↓reduceIte, hex, ↓reduceDIte, hch]
        refine ⟨c, ⟨?_, ?_⟩, hc_parent⟩
        · intro e he
          rw [branchEdges_eq_insert_biUnion hG r hu, Set.mem_insert_iff, Set.mem_iUnion₂] at he
          rcases he with rfl | ⟨w, hwc, hew⟩
          · rw [hc_parent]; exact hαL
          · rw [hc_child ⟨w, hwc⟩ hew]
            exact (hcw_prop ⟨w, hwc⟩).1 e hew
        · intro e₁ e₂ he₁ he₂ hadj
          rw [branchEdges_eq_insert_biUnion hG r hu, Set.mem_insert_iff, Set.mem_iUnion₂]
            at he₁ he₂
          rcases he₁ with rfl | ⟨w₁, hw₁, he₁w⟩ <;> rcases he₂ with rfl | ⟨w₂, hw₂, he₂w⟩
          · exact absurd hadj (G.lineGraph.loopless.irrefl _)
          · have he2p := lineGraph_adj_parentEdge_branchEdges hG r hu hw₂ he₂w hadj
            rw [hc_parent, hc_child ⟨w₂, hw₂⟩ he₂w, he2p, hcw_val ⟨w₂, hw₂⟩]
            exact (hμmem ⟨w₂, hw₂⟩).2.symm
          · have he1p := lineGraph_adj_parentEdge_branchEdges hG r hu hw₁ he₁w hadj.symm
            rw [hc_parent, hc_child ⟨w₁, hw₁⟩ he₁w, he1p, hcw_val ⟨w₁, hw₁⟩]
            exact (hμmem ⟨w₁, hw₁⟩).2
          · by_cases hw12 : w₁ = w₂
            · subst hw12
              rw [hc_child ⟨w₁, hw₁⟩ he₁w, hc_child ⟨w₁, hw₂⟩ he₂w]
              exact (hcw_prop ⟨w₁, hw₁⟩).2 he₁w he₂w hadj
            · obtain ⟨he1p, he2p⟩ :=
                lineGraph_adj_branchEdges_children hG r hw₁ hw₂ hw12 he₁w he₂w hadj
              rw [hc_child ⟨w₁, hw₁⟩ he₁w, hc_child ⟨w₂, hw₂⟩ he₂w,
                he1p, he2p, hcw_val ⟨w₁, hw₁⟩, hcw_val ⟨w₂, hw₂⟩]
              intro heq
              exact hw12 (congrArg Subtype.val (hμinj heq))
      · rintro ⟨c, hc_prop, hc_val⟩
        refine ⟨hc_val ▸ hc_prop.1 _ (parentEdge_mem_branchEdges hG r hu),
          fun w => c (parentEdge hG r w.1 w.2.ne_root), ?_, ?_⟩
        · intro w₁ w₂ heq
          by_contra hne
          have hw₁ : hG.IsChild r u w₁.1 := w₁.2
          have hw₂ : hG.IsChild r u w₂.1 := w₂.2
          have hne_val : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
          have hmem1 : parentEdge hG r w₁.1 hw₁.ne_root ∈ branchEdges hG r u := by
            rw [branchEdges_eq_insert_biUnion hG r hu, Set.mem_insert_iff, Set.mem_iUnion₂]
            exact Or.inr ⟨w₁.1, hw₁, parentEdge_mem_branchEdges hG r hw₁.ne_root⟩
          have hmem2 : parentEdge hG r w₂.1 hw₂.ne_root ∈ branchEdges hG r u := by
            rw [branchEdges_eq_insert_biUnion hG r hu, Set.mem_insert_iff, Set.mem_iUnion₂]
            exact Or.inr ⟨w₂.1, hw₂, parentEdge_mem_branchEdges hG r hw₂.ne_root⟩
          have hadj : G.lineGraph.Adj (parentEdge hG r w₁.1 hw₁.ne_root)
              (parentEdge hG r w₂.1 hw₂.ne_root) := by
            refine SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, u, ?_, ?_⟩
            · exact parentEdge_ne_of_ne hG r hw₁.ne_root hw₂.ne_root hne_val
            · dsimp [parentEdge]
              rw [hG.isAncestor_treeParent_of_isChild hw₁]
              exact Sym2.mem_mk_right _ _
            · dsimp [parentEdge]
              rw [hG.isAncestor_treeParent_of_isChild hw₂]
              exact Sym2.mem_mk_right _ _
          exact hc_prop.2 hmem1 hmem2 hadj heq
        · intro w
          have hw : hG.IsChild r u w.1 := w.2
          have hdist : G.dist r w.1 = G.dist r u + 1 :=
            (hG.isChild_iff_adj_and_dist_eq.mp hw).2
          have hlt : G.dist r w.1 < Nat.card V := by
            rw [Nat.card_eq_fintype_card, ← hG.uniquePath_length_eq_dist]
            exact (hG.uniquePath_isPath r w.1).length_lt
          have hlt_k : Nat.card V - G.dist r w.1 < Nat.card V - G.dist r u := by omega
          have hsub : branchEdges hG r w.1 ⊆ branchEdges hG r u := by
            intro e he
            rw [branchEdges_eq_insert_biUnion hG r hu, Set.mem_insert_iff, Set.mem_iUnion₂]
            exact Or.inr ⟨w.1, hw, he⟩
          have hc_w : IsProperListEdgeColoringOn G L (branchEdges hG r w.1) c :=
            ⟨fun e he => hc_prop.1 e (hsub he),
              fun e₁ e₂ he₁ he₂ hadj => hc_prop.2 (hsub he₁) (hsub he₂) hadj⟩
          refine ⟨(ih _ hlt_k w.1 rfl hw.ne_root (c (parentEdge hG r w.1 hw.ne_root))).mpr
            ⟨c, hc_w, rfl⟩, ?_⟩
          have hmem_w : parentEdge hG r w.1 hw.ne_root ∈ branchEdges hG r u :=
            hsub (parentEdge_mem_branchEdges hG r hw.ne_root)
          have hmem_u : parentEdge hG r u hu ∈ branchEdges hG r u :=
            parentEdge_mem_branchEdges hG r hu
          have hadj : G.lineGraph.Adj (parentEdge hG r w.1 hw.ne_root)
              (parentEdge hG r u hu) := by
            refine SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, u, ?_, ?_⟩
            · exact parentEdge_ne_of_ne hG r hw.ne_root hu hw.ne.symm
            · dsimp [parentEdge]
              rw [hG.isAncestor_treeParent_of_isChild hw]
              exact Sym2.mem_mk_right _ _
            · exact parentEdge_mem_left hG r hu
          rw [← hc_val]
          exact hc_prop.2 hmem_w hmem_u hadj
  exact hwf _ v rfl

/-- **Marcotte–Seymour Root Characterization (Theorem 1(ii))**: `T` is `L`-list edge-colorable iff
there exists an injective map `μ : C(r) → C` with `μ(w) ∈ F(w)` for every `w ∈ C(r)`. -/
theorem isListEdgeColorable_iff_exists_injective [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (r : V) (L : G.edgeSet → Finset C) :
    IsListEdgeColorable G L ↔
      ∃ μ : hG.children r r → C, Function.Injective μ ∧
        ∀ w : hG.children r r, μ w ∈ feasibleColors hG r L w.1 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun w => c (parentEdge hG r w.1 w.2.ne_root), ?_, ?_⟩
    · intro w₁ w₂ heq
      by_contra hne
      have hw₁ : hG.IsChild r r w₁.1 := w₁.2
      have hw₂ : hG.IsChild r r w₂.1 := w₂.2
      have hne_val : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
      have hadj : G.lineGraph.Adj (parentEdge hG r w₁.1 hw₁.ne_root)
          (parentEdge hG r w₂.1 hw₂.ne_root) := by
        refine SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨?_, r, ?_, ?_⟩
        · exact parentEdge_ne_of_ne hG r hw₁.ne_root hw₂.ne_root hne_val
        · dsimp [parentEdge]
          rw [hG.isAncestor_treeParent_of_isChild hw₁]
          exact Sym2.mem_mk_right _ _
        · dsimp [parentEdge]
          rw [hG.isAncestor_treeParent_of_isChild hw₂]
          exact Sym2.mem_mk_right _ _
      exact hc.2 hadj heq
    · intro w
      have hw : hG.IsChild r r w.1 := w.2
      refine (feasibleColors_iff hG r L w.1 hw.ne_root _).mpr ⟨c, ⟨?_, ?_⟩, rfl⟩
      · intro e _; exact hc.1 e
      · intro e₁ e₂ _ _ hadj; exact hc.2 hadj
  · rintro ⟨μ, hμinj, hμmem⟩
    have hchild : ∀ w : hG.children r r,
        ∃ cw : G.EdgeLabeling C,
          IsProperListEdgeColoringOn G L (branchEdges hG r w.1) cw ∧
            cw (parentEdge hG r w.1 w.2.ne_root) = μ w :=
      fun w => (feasibleColors_iff hG r L w.1 w.2.ne_root (μ w)).mp (hμmem w)
    choose cw hcw_prop hcw_val using hchild
    have hcov : ∀ e : G.edgeSet, ∃ w : hG.children r r, e ∈ branchEdges hG r w.1 := by
      intro e
      have he : e ∈ branchEdges hG r r := by rw [branchEdges_root]; trivial
      rw [branchEdges_root_eq_biUnion, Set.mem_iUnion₂] at he
      obtain ⟨w, hwc, hew⟩ := he
      exact ⟨⟨w, hwc⟩, hew⟩
    let c : G.EdgeLabeling C := fun e => cw (hcov e).choose e
    have hc_child : ∀ (w : hG.children r r) {e : G.edgeSet},
        e ∈ branchEdges hG r w.1 → c e = cw w e := by
      intro w e he
      have hch : (hcov e).choose = w := by
        by_contra hne
        have hdisj := disjoint_branchEdges_of_isChild_ne hG r (hcov e).choose.2 w.2
          (fun h => hne (Subtype.ext h))
        exact Set.disjoint_left.mp hdisj (hcov e).choose_spec he
      simp only [c, hch]
    refine ⟨c, ?_, ?_⟩
    · intro e
      obtain ⟨w, hew⟩ := hcov e
      rw [hc_child w hew]
      exact (hcw_prop w).1 e hew
    · intro e₁ e₂ hadj
      obtain ⟨w₁, he₁⟩ := hcov e₁
      obtain ⟨w₂, he₂⟩ := hcov e₂
      by_cases hw12 : w₁ = w₂
      · subst hw12
        rw [hc_child w₁ he₁, hc_child w₁ he₂]
        exact (hcw_prop w₁).2 he₁ he₂ hadj
      · have hne_val : w₁.1 ≠ w₂.1 := fun h => hw12 (Subtype.ext h)
        obtain ⟨he1p, he2p⟩ :=
          lineGraph_adj_branchEdges_children hG r w₁.2 w₂.2 hne_val he₁ he₂ hadj
        rw [hc_child w₁ he₁, hc_child w₂ he₂, he1p, he2p, hcw_val w₁, hcw_val w₂]
        intro heq
        exact hw12 (hμinj heq)

/-- **Marcotte–Seymour Root Characterization via Bipartite Matching (Theorem 1(ii))**:
`G` is `L`-list edge-colorable iff the root bipartite graph `B_r` admits a `C(r)`-saturating
matching. -/
theorem isListEdgeColorable_iff_childColorBipartite [Fintype V] [DecidableEq C]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (r : V) (L : G.edgeSet → Finset C) :
    IsListEdgeColorable G L ↔
      let ch := hG.childrenFinset r r
      IsLeftSaturatingMatching
        (childColorBipartite (feasibleColors hG r L) ch (ch.biUnion (feasibleColors hG r L))) := by
  classical
  rw [isListEdgeColorable_iff_exists_injective hG r L,
    isLeftSaturatingMatching_childColorBipartite_iff]
  · constructor
    · rintro ⟨μ, hμinj, hμmem⟩
      refine ⟨fun w => μ ⟨w.1, (hG.mem_childrenFinset_iff).mp w.2⟩, ?_, ?_⟩
      · intro w₁ w₂ heq
        exact Subtype.ext (congrArg (fun x : ↥(hG.children r r) => x.1) (hμinj heq))
      · intro w; exact hμmem ⟨w.1, (hG.mem_childrenFinset_iff).mp w.2⟩
    · rintro ⟨μ, hμinj, hμmem⟩
      refine ⟨fun w => μ ⟨w.1, (hG.mem_childrenFinset_iff).mpr w.2⟩, ?_, ?_⟩
      · intro w₁ w₂ heq
        exact Subtype.ext (congrArg (fun x : ↥(hG.childrenFinset r r) => x.1) (hμinj heq))
      · intro w; exact hμmem ⟨w.1, (hG.mem_childrenFinset_iff).mpr w.2⟩
  · intro w hw
    exact Finset.subset_biUnion_of_mem (feasibleColors hG r L) hw

/-- **Hall-Type Characterization for `F(v)` (Corollary 1(i))**: for `v ≠ r` and `α ∈ L(e_v)`,
`α ∈ F(v)` iff every subset `S ⊆ C(v)` satisfies `|(⋃ w ∈ S, F(w)) \ {α}| ≥ |S|`. -/
theorem feasibleColors_iff_hall [Fintype V] [DecidableEq C] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (r : V) (L : G.edgeSet → Finset C) {v : V}
    (hv : v ≠ r) {α : C} (hα : α ∈ L (parentEdge hG r v hv)) :
    α ∈ feasibleColors hG r L v ↔
      ∀ S ⊆ hG.childrenFinset r v,
        S.card ≤ ((S.biUnion (feasibleColors hG r L)).erase α).card := by
  classical
  rw [mem_feasibleColors_iff hG r L hv]
  have hhall := Finset.all_card_le_biUnion_card_iff_exists_injective
    (ι := ↥(hG.childrenFinset r v))
    (fun w => (feasibleColors hG r L w.1).erase α)
  constructor
  · rintro ⟨_, μ, hμinj, hμmem⟩ S hS
    let Sf : Finset ↥(hG.childrenFinset r v) :=
      S.attach.map ⟨fun w : ↥S => ⟨w.1, hS w.2⟩,
        fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
    have hcard : Sf.card = S.card := by simp [Sf]
    have hbi : Sf.biUnion (fun w => (feasibleColors hG r L w.1).erase α) =
        (S.biUnion (feasibleColors hG r L)).erase α := by
      ext c
      simp only [Finset.mem_biUnion, Finset.mem_erase]
      constructor
      · rintro ⟨w, hwSf, hcne, hcw⟩
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hwSf
        exact ⟨hcne, u.1, u.2, hcw⟩
      · rintro ⟨hcne, w, hwS, hcw⟩
        exact ⟨⟨w, hS hwS⟩, Finset.mem_map.mpr ⟨⟨w, hwS⟩, Finset.mem_attach _ _, rfl⟩, hcne, hcw⟩
    calc S.card = Sf.card := hcard.symm
      _ ≤ (Sf.biUnion (fun w => (feasibleColors hG r L w.1).erase α)).card :=
        hhall.mpr ⟨fun w => μ ⟨w.1, (hG.mem_childrenFinset_iff).mp w.2⟩,
          fun w₁ w₂ h => Subtype.ext (congrArg (fun x : ↥(hG.children r v) => x.1) (hμinj h)),
          fun w => Finset.mem_erase.mpr ⟨(hμmem _).2, (hμmem _).1⟩⟩ Sf
      _ = ((S.biUnion (feasibleColors hG r L)).erase α).card := by rw [hbi]
  · intro hS
    refine ⟨hα, ?_⟩
    have hcond : ∀ s : Finset ↥(hG.childrenFinset r v),
        s.card ≤ (s.biUnion fun w => (feasibleColors hG r L w.1).erase α).card := by
      intro s
      let S : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSsub : S ⊆ hG.childrenFinset r v := by
        intro w hw
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw
        exact u.2
      have hcard : s.card = S.card := by simp [S]
      have hbi : s.biUnion (fun w => (feasibleColors hG r L w.1).erase α) =
          (S.biUnion (feasibleColors hG r L)).erase α := by
        ext c
        simp only [Finset.mem_biUnion, Finset.mem_erase]
        constructor
        · rintro ⟨w, hws, hcne, hcw⟩
          exact ⟨hcne, w.1, Finset.mem_map.mpr ⟨w, hws, rfl⟩, hcw⟩
        · rintro ⟨hcne, w, hwS, hcw⟩
          obtain ⟨u, hus, rfl⟩ := Finset.mem_map.mp hwS
          exact ⟨u, hus, hcne, hcw⟩
      rw [hcard, hbi]
      exact hS S hSsub
    obtain ⟨μ, hμinj, hμmem⟩ := hhall.mp hcond
    refine ⟨fun w => μ ⟨w.1, (hG.mem_childrenFinset_iff).mpr w.2⟩, ?_, ?_⟩
    · intro w₁ w₂ h
      exact Subtype.ext (congrArg (fun x : ↥(hG.childrenFinset r v) => x.1) (hμinj h))
    · intro w
      have hm := Finset.mem_erase.mp (hμmem ⟨w.1, (hG.mem_childrenFinset_iff).mpr w.2⟩)
      exact ⟨hm.2, hm.1⟩

/-- **Hall-Type Characterization for Tree List Edge-Colorability (Corollary 1(ii))**:
`G` is `L`-list edge-colorable iff every subset `S ⊆ C(r)` satisfies `|⋃ w ∈ S, F(w)| ≥ |S|`. -/
theorem isListEdgeColorable_iff_hall [Fintype V] [DecidableEq C] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) (r : V) (L : G.edgeSet → Finset C) :
    IsListEdgeColorable G L ↔
      ∀ S ⊆ hG.childrenFinset r r, S.card ≤ (S.biUnion (feasibleColors hG r L)).card := by
  classical
  rw [isListEdgeColorable_iff_exists_injective hG r L]
  have hhall := Finset.all_card_le_biUnion_card_iff_exists_injective
    (ι := ↥(hG.childrenFinset r r))
    (fun w => feasibleColors hG r L w.1)
  constructor
  · rintro ⟨μ, hμinj, hμmem⟩ S hS
    let Sf : Finset ↥(hG.childrenFinset r r) :=
      S.attach.map ⟨fun w : ↥S => ⟨w.1, hS w.2⟩,
        fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
    have hcard : Sf.card = S.card := by simp [Sf]
    have hbi : Sf.biUnion (fun w => feasibleColors hG r L w.1) =
        S.biUnion (feasibleColors hG r L) := by
      ext c
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨w, hwSf, hcw⟩
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hwSf
        exact ⟨u.1, u.2, hcw⟩
      · rintro ⟨w, hwS, hcw⟩
        exact ⟨⟨w, hS hwS⟩, Finset.mem_map.mpr ⟨⟨w, hwS⟩, Finset.mem_attach _ _, rfl⟩, hcw⟩
    calc S.card = Sf.card := hcard.symm
      _ ≤ (Sf.biUnion (fun w => feasibleColors hG r L w.1)).card :=
        hhall.mpr ⟨fun w => μ ⟨w.1, (hG.mem_childrenFinset_iff).mp w.2⟩,
          fun w₁ w₂ h => Subtype.ext (congrArg (fun x : ↥(hG.children r r) => x.1) (hμinj h)),
          fun w => hμmem _⟩ Sf
      _ = (S.biUnion (feasibleColors hG r L)).card := by rw [hbi]
  · intro hS
    have hcond : ∀ s : Finset ↥(hG.childrenFinset r r),
        s.card ≤ (s.biUnion fun w => feasibleColors hG r L w.1).card := by
      intro s
      let S : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSsub : S ⊆ hG.childrenFinset r r := by
        intro w hw
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw
        exact u.2
      have hcard : s.card = S.card := by simp [S]
      have hbi : s.biUnion (fun w => feasibleColors hG r L w.1) =
          S.biUnion (feasibleColors hG r L) := by
        ext c
        simp only [Finset.mem_biUnion]
        constructor
        · rintro ⟨w, hws, hcw⟩
          exact ⟨w.1, Finset.mem_map.mpr ⟨w, hws, rfl⟩, hcw⟩
        · rintro ⟨w, hwS, hcw⟩
          obtain ⟨u, hus, rfl⟩ := Finset.mem_map.mp hwS
          exact ⟨u, hus, hcw⟩
      rw [hcard, hbi]
      exact hS S hSsub
    obtain ⟨μ, hμinj, hμmem⟩ := hhall.mp hcond
    refine ⟨fun w => μ ⟨w.1, (hG.mem_childrenFinset_iff).mpr w.2⟩, ?_, ?_⟩
    · intro w₁ w₂ h
      exact Subtype.ext (congrArg (fun x : ↥(hG.childrenFinset r r) => x.1) (hμinj h))
    · intro w; exact hμmem ⟨w.1, (hG.mem_childrenFinset_iff).mpr w.2⟩

end FeasibleSets

end Combinatorics

section BipartiteMatching

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- An undirected graph edge `(u, v)` equipped with a finite list `colors` of allowed colors. -/
@[ext]
structure ListColoredEdge where
  /-- First endpoint. -/
  u : ℕ
  /-- Second endpoint. -/
  v : ℕ
  /-- Allowed colors for this edge. -/
  colors : List ℕ
  deriving DecidableEq, Repr

/-- List encoding of binary naturals for `enc_structure`. -/
abbrev encNatList : List ℕ ↪ List Bool := encList encNat

/-- Binary encoding of a `ListColoredEdge` as `(u, v, colors)`. -/
enc_structure encListColoredEdge : ListColoredEdge where
  u : encNat, v : encNat, colors : encNatList

attribute [fun_prop] encListColoredEdge_u_polyTime encListColoredEdge_v_polyTime
  encListColoredEdge_colors_polyTime encListColoredEdge_mk_polyTime

/-- An instance of the tree list edge-coloring decision problem on `{0, ..., numVertices - 1}`. -/
@[ext]
structure TreeListEdgeColInstance where
  /-- Number of vertices (encoded in unary). -/
  numVertices : ℕ
  /-- Listed edges with their color lists. -/
  edges : List ListColoredEdge
  deriving DecidableEq, Repr

/-- List encoding of list-colored edges for `enc_structure`. -/
abbrev encListColoredEdgeList : List ListColoredEdge ↪ List Bool := encList encListColoredEdge

/-- Canonical encoding of `TreeListEdgeColInstance` (`numVertices` in unary, edges/colors binary).
-/
enc_structure encTreeListEdgeCol : TreeListEdgeColInstance where
  numVertices : encUnary, edges : encListColoredEdgeList

attribute [fun_prop] encTreeListEdgeCol_numVertices_polyTime
  encTreeListEdgeCol_edges_polyTime encTreeListEdgeCol_mk_polyTime

theorem numVertices_le_enc_length (x : TreeListEdgeColInstance) :
    x.numVertices ≤ (encTreeListEdgeCol x).length := by
  simpa only [encUnary_apply, List.length_replicate] using
    encTreeListEdgeCol_numVertices_length_le x

theorem edges_length_le_enc_length (x : TreeListEdgeColInstance) :
    x.edges.length ≤ (encTreeListEdgeCol x).length :=
  (SizedListEncoding.length_le (encA := encListColoredEdge)
    (encL := encListColoredEdgeList) x.edges).trans (encTreeListEdgeCol_edges_length_le x)

private theorem length_encList_flatMap_colors_le (l : List ListColoredEdge) :
    (l.map fun e => e.colors.length).sum ≤ (encList encListColoredEdge l).length := by
  induction l with
  | nil => simp
  | cons e es ih =>
    have h1 : e.colors.length ≤ (encListColoredEdge e).length := by
      have hlen : e.colors.length ≤ (encNatList e.colors).length :=
        SizedListEncoding.length_le (encA := encNat) (encL := encNatList) e.colors
      exact hlen.trans (encListColoredEdge_colors_length_le e)
    rw [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
    omega

theorem sum_colors_length_le_enc_length (x : TreeListEdgeColInstance) :
    (x.edges.map fun e => e.colors.length).sum ≤ (encTreeListEdgeCol x).length :=
  (length_encList_flatMap_colors_le x.edges).trans (encTreeListEdgeCol_edges_length_le x)

/-- Canonical unordered endpoint pair key of a `ListColoredEdge`. -/
@[expose]
def ListColoredEdge.pairKey (e : ListColoredEdge) : ℕ × ℕ :=
  (min e.u e.v, max e.u e.v)

theorem ListColoredEdge.pairKey_eq (e : ListColoredEdge) :
    e.pairKey = (min e.u e.v, max e.u e.v) := rfl

private lemma pairKey_eq_iff_sym2 {e₁ e₂ : ListColoredEdge} :
    e₁.pairKey = e₂.pairKey ↔ s(e₁.u, e₁.v) = s(e₂.u, e₂.v) := by
  simp only [ListColoredEdge.pairKey, Prod.mk.injEq, Sym2.eq_iff]
  omega

/-- The simple graph on `Fin x.numVertices` whose edges are `{e.u, e.v}` for `e ∈ x.edges`
(with loopless guard `a ≠ b`). -/
@[expose]
def TreeListEdgeColInstance.toSimpleGraph (x : TreeListEdgeColInstance) :
    SimpleGraph (Fin x.numVertices) where
  Adj a b := a ≠ b ∧ ∃ e ∈ x.edges, (e.u = a.1 ∧ e.v = b.1) ∨ (e.u = b.1 ∧ e.v = a.1)
  symm := ⟨fun {_ _} ⟨hne, e, he, h⟩ =>
    ⟨hne.symm, e, he, h.elim (fun h => Or.inr h) (fun h => Or.inl h)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The finite color list assignment on edges of `x.toSimpleGraph`, looking up the matching edge
record in `x.edges`. -/
@[expose]
def TreeListEdgeColInstance.toEdgeColors (x : TreeListEdgeColInstance) :
    x.toSimpleGraph.edgeSet → Finset ℕ :=
  fun e =>
    (x.edges.find? fun ed => Sym2.map Fin.val e.1 == s(ed.u, ed.v)).elim ∅ fun ed =>
      ed.colors.toFinset

/-- Conditions (i)–(iii) of well-formedness: `1 ≤ numVertices`, `edges.length = numVertices - 1`,
valid loopless endpoints in `{0, ..., numVertices - 1}`, and duplicate-free edge keys. -/
@[expose]
def TreeListEdgeColInstance.IsPreWellFormed (x : TreeListEdgeColInstance) : Prop :=
  1 ≤ x.numVertices ∧
    x.edges.length = x.numVertices - 1 ∧
    (∀ e ∈ x.edges, e.u < x.numVertices ∧ e.v < x.numVertices ∧ e.u ≠ e.v) ∧
    (x.edges.map ListColoredEdge.pairKey).Nodup

/-- Well-formedness of a tree list edge-coloring instance: conditions (i)–(iii) together with
connectivity of `x.toSimpleGraph`. -/
@[expose]
def TreeListEdgeColInstance.IsWellFormed (x : TreeListEdgeColInstance) : Prop :=
  x.IsPreWellFormed ∧ x.toSimpleGraph.Connected

/-- The **Tree List Edge Coloring** decision language: well-formed tree instances admitting a
proper list edge coloring. -/
@[expose]
def TreeListEdgeCol : Set TreeListEdgeColInstance :=
  {x | x.IsWellFormed ∧ IsListEdgeColorable x.toSimpleGraph x.toEdgeColors}

theorem TreeListEdgeColInstance.toEdgeColors_apply (x : TreeListEdgeColInstance)
    (e : x.toSimpleGraph.edgeSet) :
    x.toEdgeColors e =
      (x.edges.find? fun ed => Sym2.map Fin.val e.1 == s(ed.u, ed.v)).elim ∅ fun ed =>
        ed.colors.toFinset := rfl

theorem TreeListEdgeColInstance.isPreWellFormed_iff (x : TreeListEdgeColInstance) :
    x.IsPreWellFormed ↔
      1 ≤ x.numVertices ∧
        x.edges.length = x.numVertices - 1 ∧
        (∀ e ∈ x.edges, e.u < x.numVertices ∧ e.v < x.numVertices ∧ e.u ≠ e.v) ∧
        (x.edges.map ListColoredEdge.pairKey).Nodup := by rfl

theorem TreeListEdgeColInstance.isWellFormed_iff (x : TreeListEdgeColInstance) :
    x.IsWellFormed ↔ x.IsPreWellFormed ∧ x.toSimpleGraph.Connected := by rfl

theorem mem_treeListEdgeCol_iff (x : TreeListEdgeColInstance) :
    x ∈ TreeListEdgeCol ↔ x.IsWellFormed ∧ IsListEdgeColorable x.toSimpleGraph x.toEdgeColors :=
  by rfl

theorem toSimpleGraph_adj_iff (x : TreeListEdgeColInstance) {a b : Fin x.numVertices} :
    x.toSimpleGraph.Adj a b ↔
      a ≠ b ∧ ∃ e ∈ x.edges, s(e.u, e.v) = s(a.1, b.1) := by
  change (a ≠ b ∧ ∃ e ∈ x.edges, (e.u = a.1 ∧ e.v = b.1) ∨ (e.u = b.1 ∧ e.v = a.1)) ↔ _
  simp only [Sym2.eq_iff]

theorem toEdgeColors_eq_of_mem {x : TreeListEdgeColInstance}
    (hnodup : (x.edges.map ListColoredEdge.pairKey).Nodup)
    {ed : ListColoredEdge} (hed : ed ∈ x.edges)
    {a b : Fin x.numVertices} (hadj : x.toSimpleGraph.Adj a b)
    (hsym : s(ed.u, ed.v) = s(a.1, b.1)) :
    x.toEdgeColors ⟨s(a, b), hadj⟩ = ed.colors.toFinset := by
  unfold TreeListEdgeColInstance.toEdgeColors
  have hmap : Sym2.map Fin.val (s(a, b) : Sym2 (Fin x.numVertices)) = s(a.1, b.1) := rfl
  rcases hfind : x.edges.find? (fun e => Sym2.map Fin.val (s(a, b)) == s(e.u, e.v)) with
    _ | ed'
  · have hnone := List.find?_eq_none.mp hfind ed hed
    simp only [hmap, beq_iff_eq] at hnone
    exact absurd hsym.symm hnone
  · have hmem := List.find?_some hfind
    have hed'_mem : ed' ∈ x.edges := List.mem_of_find?_eq_some hfind
    simp only [hmap, beq_iff_eq] at hmem
    have hkey : ed.pairKey = ed'.pairKey := pairKey_eq_iff_sym2.mpr (hsym.trans hmem)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hed
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hed'_mem
    have hij : i = j := by
      have hget : (x.edges.map ListColoredEdge.pairKey)[i]'(by simpa) =
          (x.edges.map ListColoredEdge.pairKey)[j]'(by simpa) := by
        simpa using hkey
      exact hnodup.getElem_inj_iff.mp hget
    subst hij
    change ((x.edges.find? fun e => Sym2.map Fin.val (s(a, b)) == s(e.u, e.v)).elim ∅
      fun e => e.colors.toFinset) = _
    rw [hfind, Option.elim_some]

private noncomputable def edgesEquivEdgeSet (x : TreeListEdgeColInstance)
    (hpre : x.IsPreWellFormed) :
    Fin x.edges.length ≃ x.toSimpleGraph.edgeSet := by
  let f : Fin x.edges.length → x.toSimpleGraph.edgeSet := fun i =>
    let e := x.edges[i]
    let he := List.getElem_mem i.isLt
    let h := hpre.2.2.1 e he
    let a : Fin x.numVertices := ⟨e.u, h.1⟩
    let b : Fin x.numVertices := ⟨e.v, h.2.1⟩
    ⟨s(a, b), by
      refine (toSimpleGraph_adj_iff x).mpr ⟨?_, e, he, rfl⟩
      intro hab
      exact h.2.2 (congrArg Fin.val hab)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j hij
    have hval := congrArg (Sym2.map Fin.val ∘ Subtype.val) hij
    dsimp [f] at hval
    have hsym : s(x.edges[i].u, x.edges[i].v) = s(x.edges[j].u, x.edges[j].v) := hval
    have hkey := pairKey_eq_iff_sym2.mpr hsym
    have hget : (x.edges.map ListColoredEdge.pairKey)[i.1]'(by simp) =
        (x.edges.map ListColoredEdge.pairKey)[j.1]'(by simp) := by
      simpa using hkey
    exact Fin.ext (hpre.2.2.2.getElem_inj_iff.mp hget)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨_, ed, hed, hsym⟩ := (toSimpleGraph_adj_iff x).mp he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hed
      refine ⟨⟨i, hi⟩, Subtype.ext ?_⟩
      have hsym' : s(x.edges[i].u, x.edges[i].v) = s(a.1, b.1) := hsym
      rw [Sym2.eq_iff] at hsym'
      rw [Sym2.eq_iff]
      rcases hsym' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩

/-- **Tree Characterization of Well-Formed Instances**: assuming conditions (i)–(iii),
`|E(G_I)| = |E| = n - 1` and `I.IsWellFormed ↔ I.toSimpleGraph.IsTree`. -/
theorem TreeListEdgeColInstance.isWellFormed_iff_isTree (x : TreeListEdgeColInstance)
    (hpre : x.IsPreWellFormed) :
    Nat.card x.toSimpleGraph.edgeSet = x.edges.length ∧
      (x.IsWellFormed ↔ x.toSimpleGraph.IsTree) := by
  have hcard : Nat.card x.toSimpleGraph.edgeSet = x.edges.length := by
    rw [Nat.card_congr (edgesEquivEdgeSet x hpre).symm, Nat.card_fin]
  refine ⟨hcard, ?_⟩
  rw [SimpleGraph.isTree_iff_connected_and_card, hcard, Nat.card_fin]
  have hlen : x.edges.length + 1 = x.numVertices := by
    have h1 := hpre.1
    have h2 := hpre.2.1
    omega
  constructor
  · intro ⟨_, hconn⟩
    exact ⟨hconn, hlen⟩
  · intro ⟨hconn, _⟩
    exact ⟨hpre, hconn⟩

/-! ### Reduction of Bipartite Saturating Matching to Maximum-Weight Matching -/

/-- Reduction mapping an `r × K` Boolean matrix `rows` to the `MaxWeightMatchingInstance`
`M(r, K, rows)` with `r + K` vertices, unit-weight edges `(j, r + β)` where `rows[j][β] = true`,
and weight threshold `r`. -/
@[expose]
def bipartiteMatchingInstance (r K : ℕ) (rows : List (List Bool)) :
    MaxWeightMatchingInstance :=
  let edges := (List.range r).flatMap fun j =>
    let row := rows.getD j []
    ((List.range K).filter fun β => row.getD β false).map fun β => ⟨j, r + β, 1⟩
  ⟨r + K, edges, (r : ℚ)⟩

private lemma mem_bipartiteMatchingEdges_iff {r K : ℕ} {rows : List (List Bool)}
    {e : WeightedEdge} :
    e ∈ (bipartiteMatchingInstance r K rows).edges ↔
      ∃ j < r, ∃ β < K, (rows.getD j []).getD β false = true ∧ e = ⟨j, r + β, 1⟩ := by
  simp only [bipartiteMatchingInstance, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter]
  constructor
  · rintro ⟨j, hj, β, ⟨hβ, htrue⟩, rfl⟩
    exact ⟨j, hj, β, hβ, htrue, rfl⟩
  · rintro ⟨j, hj, β, hβ, htrue, rfl⟩
    exact ⟨j, hj, β, ⟨hβ, htrue⟩, rfl⟩

/-- `bipartiteMatchingInstance r K rows` is always a well-formed `MaxWeightMatchingInstance`. -/
theorem bipartiteMatchingInstance_isWellFormed (r K : ℕ) (rows : List (List Bool)) :
    (bipartiteMatchingInstance r K rows).IsWellFormed := by
  constructor
  · intro e he
    obtain ⟨j, hj, β, hβ, _, rfl⟩ := mem_bipartiteMatchingEdges_iff.mp he
    dsimp [bipartiteMatchingInstance]
    refine ⟨by omega, by omega, by omega, by norm_num⟩
  · dsimp [bipartiteMatchingInstance]
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [List.map_map]
      refine List.Nodup.map ?_ (List.nodup_range.filter _)
      intro β₁ β₂ h
      have h' : r + β₁ = r + β₂ := by
        simp only [Function.comp_apply, WeightedEdge.pairKey_eq, Prod.mk.injEq] at h
        omega
      omega
    · rw [List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt
      simp only [List.length_range] at hi₁ hi₂
      simp only [List.getElem_range]
      intro a ha₁ ha₂
      simp only [List.mem_map, List.mem_filter, List.mem_range] at ha₁ ha₂
      rcases ha₁ with ⟨e₁, ⟨β₁, ⟨_, _⟩, rfl⟩, rfl⟩
      rcases ha₂ with ⟨e₂, ⟨β₂, ⟨_, _⟩, rfl⟩, ha₂⟩
      have hj1 : i₁ < r + β₁ := by omega
      have hj2 : i₂ < r + β₂ := by omega
      simp only [WeightedEdge.pairKey_eq, Prod.mk.injEq, min_eq_left hj1.le, min_eq_left hj2.le]
        at ha₂
      omega

/-- `bipartiteMatchingInstance r K rows ∈ MaxWeightMatching` iff there exists an injection
`μ : Fin r → Fin K` with `rows[j][μ j] = true` for all `j : Fin r`. -/
theorem bipartiteMatchingInstance_mem_iff (r K : ℕ) (rows : List (List Bool)) :
    bipartiteMatchingInstance r K rows ∈ MaxWeightMatching ↔
      ∃ μ : Fin r → Fin K, Function.Injective μ ∧
        ∀ j : Fin r, (rows.getD j.1 []).getD (μ j).1 false = true := by
  constructor
  · rintro ⟨_, M, hM, hwt⟩
    have hsub : ∀ e ∈ M, ∃ j < r, ∃ β < K,
        (rows.getD j []).getD β false = true ∧ e = ⟨j, r + β, 1⟩ :=
      fun e he => mem_bipartiteMatchingEdges_iff.mp (hM.1 e he)
    have hsum : matchingWeight M = (M.card : ℚ) := by
      rw [matchingWeight_eq_sum]
      trans ∑ _e ∈ M, (1 : ℚ)
      · refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨_, _, _, _, _, rfl⟩ := hsub e he
        rfl
      · simp
    rw [bipartiteMatchingInstance, hsum, Nat.cast_le] at hwt
    have heu_lt : ∀ e : M, e.1.u < r := by
      intro e
      obtain ⟨j, hj, _, _, _, heq⟩ := hsub e.1 e.2
      rw [heq]
      exact hj
    let leftIdx : M → Fin r := fun e => ⟨e.1.u, heu_lt e⟩
    have hleft_inj : Function.Injective leftIdx := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
      by_contra hne
      have hdisj := hM.2 e₁ he₁ e₂ he₂ (fun h => hne (Subtype.ext h))
      exact hdisj.1 (congrArg Fin.val heq)
    have hcard_le : M.card ≤ r := by
      simpa using Fintype.card_le_of_injective leftIdx hleft_inj
    have hcard_eq : M.card = r := le_antisymm hcard_le hwt
    have hleft_bij : Function.Bijective leftIdx := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hleft_inj, by simp [hcard_eq]⟩
    let eOf : Fin r → M := Function.surjInv hleft_bij.surjective
    have heOf_u : ∀ j : Fin r, (eOf j).1.u = j.1 :=
      fun j => congrArg Fin.val (Function.surjInv_eq hleft_bij.surjective j)
    have hex_edge : ∀ j : Fin r, ∃ β : Fin K,
        (rows.getD j.1 []).getD β.1 false = true ∧ (eOf j).1 = ⟨j.1, r + β.1, 1⟩ := by
      intro j
      obtain ⟨j', _, β, hβ, htrue, hEq⟩ := hsub (eOf j).1 (eOf j).2
      have hjj' : j.1 = j' := by rw [← heOf_u j, hEq]
      subst hjj'
      exact ⟨⟨β, hβ⟩, htrue, hEq⟩
    choose μ hμ_true hμ_eq using hex_edge
    refine ⟨μ, ?_, hμ_true⟩
    intro j₁ j₂ heq
    by_contra hne
    have hne_e : (eOf j₁).1 ≠ (eOf j₂).1 := by
      intro h
      apply hne
      exact Fin.ext (by rw [← heOf_u j₁, h, heOf_u j₂])
    have hdisj := hM.2 (eOf j₁).1 (eOf j₁).2 (eOf j₂).1 (eOf j₂).2 hne_e
    have hveq : (eOf j₁).1.v = (eOf j₂).1.v := by
      rw [hμ_eq j₁, hμ_eq j₂]
      exact congrArg (fun b : Fin K => r + b.1) heq
    exact hdisj.2.2.2 hveq
  · rintro ⟨μ, hμinj, hμtrue⟩
    refine ⟨bipartiteMatchingInstance_isWellFormed r K rows, ?_⟩
    let f : Fin r → WeightedEdge := fun j => ⟨j.1, r + (μ j).1, 1⟩
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ h
      exact Fin.ext (congrArg WeightedEdge.u h)
    let M : Finset WeightedEdge := Finset.univ.image f
    refine ⟨M, ⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact mem_bipartiteMatchingEdges_iff.mpr ⟨j.1, j.isLt, (μ j).1, (μ j).isLt, hμtrue j, rfl⟩
    · intro e₁ he₁ e₂ he₂ hne
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp he₂
      have hjne : j₁ ≠ j₂ := fun h => hne (congrArg f h)
      have hjval : j₁.1 ≠ j₂.1 := fun h => hjne (Fin.ext h)
      have hμval : (μ j₁).1 ≠ (μ j₂).1 := fun h => hjne (hμinj (Fin.ext h))
      refine ⟨hjval, ?_, ?_, ?_⟩ <;> dsimp [f] <;> omega
    · rw [matchingWeight_eq_sum, Finset.sum_image (fun j₁ _ j₂ _ h => hf_inj h)]
      simp [f, bipartiteMatchingInstance]

attribute [local irreducible] encMaxWeightMatching encWeightedEdge encUnary encNat in
/-- Deciding `bipartiteMatchingInstance r K rows ∈ MaxWeightMatching` via Edmonds' algorithm is
computable in polynomial time when `r` and `K` are encoded in unary and `rows` in `encList encBits`.
-/
theorem computableInPolyTime_decideBipartiteMatching :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) =>
        Edmonds.decideMaxWeightMatching (bipartiteMatchingInstance p.1.1 p.1.2 p.2))
      (encPair (encPair encUnary encUnary) (encList encBits)) encBool := by
  let encIn := encPair (encPair encUnary encUnary) (encList encBits)
  have hr : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => p.1.1) encIn encUnary :=
    by fun_prop
  have hK : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => p.1.2) encIn encUnary :=
    by fun_prop
  have hrows : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => p.2)
      encIn (encList encBits) := by fun_prop
  have hnumV : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => p.1.1 + p.1.2)
      encIn encUnary := by fun_prop
  have hthr : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => (p.1.1 : ℚ))
      encIn encRat :=
    rat_natCast.comp (unary_to_binary.comp hr)
  have hrangeR : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) => List.range p.1.1) encIn (encList encUnary) :=
    range.comp hr
  have hstepR : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List Bool)) × ℕ =>
        ((List.range q.1.1.2).filter fun β => (q.1.2.getD q.2 []).getD β false).map
          fun β => (⟨q.2, q.1.1.1 + β, 1⟩ : WeightedEdge))
      (encPair encIn encUnary) (encList encWeightedEdge) := by
    let encQ := encPair encIn encUnary
    have hp : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List Bool)) × ℕ => q.1)
        encQ encIn := by fun_prop
    have hj : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List Bool)) × ℕ => q.2)
        encQ encUnary := by fun_prop
    have hr' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List Bool)) × ℕ => q.1.1.1)
        encQ encUnary := hr.comp hp
    have hK' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List Bool)) × ℕ => q.1.1.2)
        encQ encUnary := hK.comp hp
    have hrows' : ComputableInPolyTime (fun q : ((ℕ × ℕ) × List (List Bool)) × ℕ => q.1.2)
        encQ (encList encBits) := hrows.comp hp
    have hrow : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List Bool)) × ℕ => q.1.2.getD q.2 [])
        encQ encBits :=
      listGetDWithInput hrows' hj []
    have hfilt : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List Bool)) × ℕ =>
          (List.range q.1.1.2).filter fun β => (q.1.2.getD q.2 []).getD β false)
        encQ (encList encUnary) := by
      have htest : ComputableInPolyTime
          (fun b : (((ℕ × ℕ) × List (List Bool)) × ℕ) × ℕ =>
            (b.1.1.2.getD b.1.2 []).getD b.2 false)
          (encPair encQ encUnary) encBool :=
        bitsGetDWithInput (hrow.comp (fst encQ encUnary)) (snd encQ encUnary) false
      exact filterWithInput (range.comp hK') htest
    have hmap : ComputableInPolyTime
        (fun b : (((ℕ × ℕ) × List (List Bool)) × ℕ) × ℕ =>
          (⟨b.1.2, b.1.1.1.1 + b.2, 1⟩ : WeightedEdge))
        (encPair encQ encUnary) encWeightedEdge := by
      have hjB : ComputableInPolyTime (fun b : (((ℕ × ℕ) × List (List Bool)) × ℕ) × ℕ => b.1.2)
          (encPair encQ encUnary) encNat :=
        unary_to_binary.comp (hj.comp (fst encQ encUnary))
      have hrb : ComputableInPolyTime
          (fun b : (((ℕ × ℕ) × List (List Bool)) × ℕ) × ℕ => b.1.1.1.1 + b.2)
          (encPair encQ encUnary) encNat :=
        unary_to_binary.comp
          (unary_add' (hr'.comp (fst encQ encUnary)) (snd encQ encUnary))
      exact encWeightedEdge_mk_polyTime hjB hrb (const (1 : ℚ))
    exact mapWithInput hfilt hmap
  have hedges : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) => (bipartiteMatchingInstance p.1.1 p.1.2 p.2).edges)
      encIn encWeightedEdgeList :=
    (flatMapWithInput
      (f := fun p j =>
        ((List.range p.1.2).filter fun β => (p.2.getD j []).getD β false).map
          fun β => (⟨j, p.1.1 + β, 1⟩ : WeightedEdge))
      hrangeR hstepR).of_enc_eq fun p => by
      simp [bipartiteMatchingInstance]
  have hinst : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List Bool) => bipartiteMatchingInstance p.1.1 p.1.2 p.2)
      encIn encMaxWeightMatching :=
    (encMaxWeightMatching_mk_polyTime hnumV hedges hthr).of_enc_eq fun _ => rfl
  exact Edmonds.computableInPolyTime_decideMaxWeightMatching.comp hinst

end BipartiteMatching

end PaperLib.Complexity
