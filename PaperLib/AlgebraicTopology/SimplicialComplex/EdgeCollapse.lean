module

public import PaperLib.AlgebraicTopology.SimplicialComplex.NerveTheorem
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.DominatedVertex

import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Order.Preorder.Finite

/-!
# Edge Domination, Clique-Complex Edge Collapse, and Homological Invariance

Edge neighborhoods `SimpleGraph.edgeNeighborSet` and `SimpleGraph.edgeClosedNeighborSet`,
edge domination (`SimpleGraph.IsEdgeDominatedBy`, `SimpleGraph.IsEdgeDominated`), the
adjacency-addition criterion (`SimpleGraph.IsEdgeDominatedBy.sup_fromEdgeSet_singleton`), the
face-collapse theorem `PreAbstractSimplicialComplex.collapsesTo_deletion_of_dominated`,
clique-complex edge-deletion and edge-collapse theorems, homotopy equivalences and singular /
ordered simplicial homology isomorphisms induced by simplicial collapses and dominated-edge
deletions, and concrete `Fin 4` positive, negative, and `Finsupp`-chain witnesses.

## Main declarations

- **Edge neighborhoods and domination (`SimpleGraph`)**:
  `SimpleGraph.edgeNeighborSet`, `SimpleGraph.edgeClosedNeighborSet`,
  `SimpleGraph.edgeNeighborFinset`, `SimpleGraph.edgeClosedNeighborFinset`,
  `SimpleGraph.IsEdgeDominatedBy`, `SimpleGraph.IsEdgeDominated`,
  `SimpleGraph.isEdgeDominatedBy_iff_adj_subset_closedNeighborSet`,
  `SimpleGraph.Iso.isEdgeDominated_iff`,
  `SimpleGraph.IsEdgeDominatedBy.mono_of_edgeNeighborSet_eq`,
  `SimpleGraph.IsEdgeDominated.mono_of_edgeNeighborSet_eq`,
  `SimpleGraph.edgeNeighborSet_sup_fromEdgeSet_singleton`,
  `SimpleGraph.IsEdgeDominatedBy.sup_fromEdgeSet_singleton`,
  `SimpleGraph.IsEdgeDominated.sup_fromEdgeSet_singleton`.
- **Face and edge collapse (`PreAbstractSimplicialComplex`, `SimpleGraph`)**:
  `PreAbstractSimplicialComplex.collapsesTo_deletion_of_dominated`,
  `SimpleGraph.supportedCliqueComplex_deleteEdges_singleton`,
  `SimpleGraph.cliqueComplex_deleteEdges_singleton_toPre`,
  `SimpleGraph.IsEdgeDominatedBy.collapsesTo_deleteEdges_supportedCliqueComplex`,
  `SimpleGraph.IsEdgeDominatedBy.collapsesTo_deleteEdges_cliqueComplex`,
  `SimpleGraph.IsEdgeDominated.collapsesTo_deleteEdges_cliqueComplex`.
- **Homotopy equivalence and homology isomorphisms**:
  `PreAbstractSimplicialComplex.CollapsesTo.homotopyEquiv`,
  `PreAbstractSimplicialComplex.CollapsesTo.isIso_singularHomology_map_inclusion`,
  `PreAbstractSimplicialComplex.CollapsesTo.isIso_singularHomology_map_realizationMap`,
  `SimpleGraph.IsEdgeDominatedBy.isIso_singularHomology_map_deleteEdges`,
  `SimpleGraph.IsEdgeDominatedBy.isIso_singularHomology_map_simplicialInclusion_deleteEdges`,
  `SimpleGraph.IsEdgeDominatedBy.isIso_homologyMap_orderedSimplicialChainComplexMap_deleteEdges`.
- **Concrete `Fin 4` witnesses**:
  `SimpleGraph.isEdgeDominatedBy_top_fin_four`,
  `SimpleGraph.isEdgeDominatedBy_diamond_fin_four`,
  `SimpleGraph.not_isEdgeDominated_diamond_chord_fin_four`,
  `SimpleGraph.isIso_singularHomology_map_deleteEdges_diamond_fin_four`,
  `SimpleGraph.not_isEdgeDominated_cycleGraph_four`,
  `SimpleGraph.exists_nonbounding_orderedSimplicialCycle_cycleGraph_four`.
-/

@[expose] public section

open CategoryTheory Limits TauCeti TauCeti.SetLike
open scoped Topology

/-! ### 1. Edge Neighborhoods and Edge Domination -/

namespace SimpleGraph

section EdgeNeighborhoods

variable {ι κ : Type*}

/-- The open edge neighborhood $N(a, b) = N(a) \cap N(b)$ of a pair of vertices `a, b` in `G`:
all common neighbors of `a` and `b`. -/
def edgeNeighborSet (G : SimpleGraph ι) (a b : ι) : Set ι :=
  G.neighborSet a ∩ G.neighborSet b

/-- Definitional equation for `SimpleGraph.edgeNeighborSet`. -/
lemma edgeNeighborSet_def (G : SimpleGraph ι) (a b : ι) :
    G.edgeNeighborSet a b = G.neighborSet a ∩ G.neighborSet b := rfl

@[simp, grind =]
lemma mem_edgeNeighborSet (G : SimpleGraph ι) (a b w : ι) :
    w ∈ G.edgeNeighborSet a b ↔ G.Adj a w ∧ G.Adj b w := Iff.rfl

lemma edgeNeighborSet_comm (G : SimpleGraph ι) (a b : ι) :
    G.edgeNeighborSet a b = G.edgeNeighborSet b a :=
  Set.inter_comm _ _

@[gcongr]
lemma edgeNeighborSet_mono {G H : SimpleGraph ι} (h : G ≤ H) (a b : ι) :
    G.edgeNeighborSet a b ⊆ H.edgeNeighborSet a b :=
  fun _ ⟨ha, hb⟩ ↦ ⟨h ha, h hb⟩

lemma notMem_edgeNeighborSet_left (G : SimpleGraph ι) (a b : ι) :
    a ∉ G.edgeNeighborSet a b := fun h ↦ G.loopless.irrefl a h.1

lemma notMem_edgeNeighborSet_right (G : SimpleGraph ι) (a b : ι) :
    b ∉ G.edgeNeighborSet a b := fun h ↦ G.loopless.irrefl b h.2

@[simp]
lemma edgeNeighborSet_bot (a b : ι) :
    (⊥ : SimpleGraph ι).edgeNeighborSet a b = ∅ := by ext; simp

lemma Iso.image_edgeNeighborSet {G : SimpleGraph ι} {H : SimpleGraph κ}
    (e : G ≃g H) (a b : ι) :
    e '' G.edgeNeighborSet a b = H.edgeNeighborSet (e a) (e b) := by
  ext w
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨hau, hbu⟩, rfl⟩
    exact ⟨e.map_adj_iff.mpr hau, e.map_adj_iff.mpr hbu⟩
  · rintro ⟨haw, hbw⟩
    refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
    · exact e.map_adj_iff.mp (by simpa using haw)
    · exact e.map_adj_iff.mp (by simpa using hbw)

/-- The closed edge neighborhood $N[a, b] = N[a] \cap N[b]$ of a pair of vertices `a, b` in
`G`. -/
def edgeClosedNeighborSet (G : SimpleGraph ι) (a b : ι) : Set ι :=
  G.closedNeighborSet a ∩ G.closedNeighborSet b

/-- Definitional equation for `SimpleGraph.edgeClosedNeighborSet`. -/
lemma edgeClosedNeighborSet_def (G : SimpleGraph ι) (a b : ι) :
    G.edgeClosedNeighborSet a b = G.closedNeighborSet a ∩ G.closedNeighborSet b := rfl

@[simp, grind =]
lemma mem_edgeClosedNeighborSet (G : SimpleGraph ι) (a b w : ι) :
    w ∈ G.edgeClosedNeighborSet a b ↔ (w = a ∨ G.Adj a w) ∧ (w = b ∨ G.Adj b w) := Iff.rfl

lemma edgeClosedNeighborSet_comm (G : SimpleGraph ι) (a b : ι) :
    G.edgeClosedNeighborSet a b = G.edgeClosedNeighborSet b a :=
  Set.inter_comm _ _

@[gcongr]
lemma edgeClosedNeighborSet_mono {G H : SimpleGraph ι} (h : G ≤ H) (a b : ι) :
    G.edgeClosedNeighborSet a b ⊆ H.edgeClosedNeighborSet a b :=
  Set.inter_subset_inter (closedNeighborSet_mono h a) (closedNeighborSet_mono h b)

lemma edgeNeighborSet_subset_edgeClosedNeighborSet (G : SimpleGraph ι) (a b : ι) :
    G.edgeNeighborSet a b ⊆ G.edgeClosedNeighborSet a b :=
  fun _ ⟨ha, hb⟩ ↦ ⟨Or.inr ha, Or.inr hb⟩

/-- When `G.Adj a b`, the closed edge neighborhood `N[a, b]` decomposes as
`{a, b} ∪ N(a, b)`. -/
theorem edgeClosedNeighborSet_eq_of_adj {G : SimpleGraph ι} {a b : ι} (hab : G.Adj a b) :
    G.edgeClosedNeighborSet a b = {a, b} ∪ G.edgeNeighborSet a b := by
  ext w
  simp only [mem_edgeClosedNeighborSet, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, mem_edgeNeighborSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | haw, rfl | hbw⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨haw, hbw⟩
  · rintro ((rfl | rfl) | ⟨haw, hbw⟩)
    · exact ⟨Or.inl rfl, Or.inr hab.symm⟩
    · exact ⟨Or.inr hab, Or.inl rfl⟩
    · exact ⟨Or.inr haw, Or.inr hbw⟩

lemma Iso.image_edgeClosedNeighborSet {G : SimpleGraph ι} {H : SimpleGraph κ}
    (e : G ≃g H) (a b : ι) :
    e '' G.edgeClosedNeighborSet a b = H.edgeClosedNeighborSet (e a) (e b) := by
  rw [edgeClosedNeighborSet_def, edgeClosedNeighborSet_def, Set.image_inter e.injective,
    e.image_closedNeighborSet, e.image_closedNeighborSet]

/-- The open edge neighborhood $N(a, b)$ of a pair of vertices `a, b` as a `Finset ι`. -/
noncomputable def edgeNeighborFinset [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    (a b : ι) : Finset ι := by
  classical exact G.neighborFinset a ∩ G.neighborFinset b

lemma edgeNeighborFinset_def [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) (a b : ι)
    [Fintype (G.neighborSet a)] [Fintype (G.neighborSet b)] :
    G.edgeNeighborFinset a b = G.neighborFinset a ∩ G.neighborFinset b := by
  ext w; simp [edgeNeighborFinset]

@[simp, norm_cast]
lemma coe_edgeNeighborFinset [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) (a b : ι) :
    (G.edgeNeighborFinset a b : Set ι) = G.edgeNeighborSet a b := by
  ext w; simp [edgeNeighborFinset]

@[simp, grind =]
lemma mem_edgeNeighborFinset [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) (a b w : ι) :
    w ∈ G.edgeNeighborFinset a b ↔ G.Adj a w ∧ G.Adj b w := by
  simp [edgeNeighborFinset]

lemma edgeNeighborFinset_comm [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) (a b : ι) :
    G.edgeNeighborFinset a b = G.edgeNeighborFinset b a := by
  ext w; simp [and_comm]

/-- The closed edge neighborhood $N[a, b]$ of a pair of vertices `a, b` as a `Finset ι`. -/
noncomputable def edgeClosedNeighborFinset [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι)
    (a b : ι) : Finset ι :=
  G.closedNeighborFinset a ∩ G.closedNeighborFinset b

lemma edgeClosedNeighborFinset_def [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) (a b : ι) :
    G.edgeClosedNeighborFinset a b = G.closedNeighborFinset a ∩ G.closedNeighborFinset b := rfl

@[simp, norm_cast]
lemma coe_edgeClosedNeighborFinset [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) (a b : ι) :
    (G.edgeClosedNeighborFinset a b : Set ι) = G.edgeClosedNeighborSet a b := by
  ext w; simp [edgeClosedNeighborFinset]

@[simp, grind =]
lemma mem_edgeClosedNeighborFinset [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) (a b w : ι) :
    w ∈ G.edgeClosedNeighborFinset a b ↔ (w = a ∨ G.Adj a w) ∧ (w = b ∨ G.Adj b w) := by
  simp [edgeClosedNeighborFinset]

lemma edgeClosedNeighborFinset_comm [Fintype ι] [DecidableEq ι] (G : SimpleGraph ι) (a b : ι) :
    G.edgeClosedNeighborFinset a b = G.edgeClosedNeighborFinset b a :=
  Finset.inter_comm _ _

theorem edgeClosedNeighborFinset_eq_of_adj [Fintype ι] [DecidableEq ι] {G : SimpleGraph ι}
    {a b : ι} (hab : G.Adj a b) :
    G.edgeClosedNeighborFinset a b = {a, b} ∪ G.edgeNeighborFinset a b := by
  rw [← Finset.coe_inj]
  push_cast
  exact edgeClosedNeighborSet_eq_of_adj hab

end EdgeNeighborhoods

section EdgeDomination

variable {ι κ : Type*}

/-- An edge `{a, b}` of `G` is **dominated by** a vertex `v` if `a` and `b` are adjacent,
`v ∉ {a, b}`, and `N[a, b] ⊆ N[v]`. -/
def IsEdgeDominatedBy (G : SimpleGraph ι) (a b v : ι) : Prop :=
  G.Adj a b ∧ v ≠ a ∧ v ≠ b ∧ G.edgeClosedNeighborSet a b ⊆ G.closedNeighborSet v

/-- Definitional equation for `SimpleGraph.IsEdgeDominatedBy`. -/
lemma isEdgeDominatedBy_def (G : SimpleGraph ι) (a b v : ι) :
    G.IsEdgeDominatedBy a b v =
      (G.Adj a b ∧ v ≠ a ∧ v ≠ b ∧ G.edgeClosedNeighborSet a b ⊆ G.closedNeighborSet v) :=
  rfl

@[simp, grind =]
lemma isEdgeDominatedBy_iff {G : SimpleGraph ι} {a b v : ι} :
    G.IsEdgeDominatedBy a b v ↔
      G.Adj a b ∧ v ≠ a ∧ v ≠ b ∧ G.edgeClosedNeighborSet a b ⊆ G.closedNeighborSet v :=
  Iff.rfl

lemma IsEdgeDominatedBy.adj {G : SimpleGraph ι} {a b v : ι}
    (h : G.IsEdgeDominatedBy a b v) : G.Adj a b := h.1

lemma IsEdgeDominatedBy.ne_left {G : SimpleGraph ι} {a b v : ι}
    (h : G.IsEdgeDominatedBy a b v) : v ≠ a := h.2.1

lemma IsEdgeDominatedBy.ne_right {G : SimpleGraph ι} {a b v : ι}
    (h : G.IsEdgeDominatedBy a b v) : v ≠ b := h.2.2.1

lemma IsEdgeDominatedBy.subset {G : SimpleGraph ι} {a b v : ι}
    (h : G.IsEdgeDominatedBy a b v) : G.edgeClosedNeighborSet a b ⊆ G.closedNeighborSet v :=
  h.2.2.2

lemma IsEdgeDominatedBy.symm {G : SimpleGraph ι} {a b v : ι}
    (h : G.IsEdgeDominatedBy a b v) : G.IsEdgeDominatedBy b a v :=
  ⟨h.1.symm, h.2.2.1, h.2.1, (edgeClosedNeighborSet_comm G b a).symm ▸ h.2.2.2⟩

lemma isEdgeDominatedBy_comm (G : SimpleGraph ι) (a b v : ι) :
    G.IsEdgeDominatedBy a b v ↔ G.IsEdgeDominatedBy b a v :=
  ⟨IsEdgeDominatedBy.symm, IsEdgeDominatedBy.symm⟩

/-- Characterization of edge domination in terms of open edge neighborhoods: `v` dominates
`{a, b}` iff `G.Adj a b`, `G.Adj v a`, `G.Adj v b`, and `N(a, b) ⊆ N[v]`. -/
theorem isEdgeDominatedBy_iff_adj_subset_closedNeighborSet (G : SimpleGraph ι) (a b v : ι) :
    G.IsEdgeDominatedBy a b v ↔
      G.Adj a b ∧ G.Adj v a ∧ G.Adj v b ∧ G.edgeNeighborSet a b ⊆ G.closedNeighborSet v := by
  refine ⟨fun ⟨hab, hva, hvb, hsub⟩ ↦ ?_, fun ⟨hab, hva, hvb, hsub⟩ ↦ ?_⟩
  · have hclosed := edgeClosedNeighborSet_eq_of_adj hab
    have ha : a ∈ G.closedNeighborSet v := hsub (hclosed ▸ Or.inl (Set.mem_insert a {b}))
    have hb : b ∈ G.closedNeighborSet v :=
      hsub (hclosed ▸ Or.inl (Set.mem_insert_of_mem a (Set.mem_singleton b)))
    refine ⟨hab, ?_, ?_, (edgeNeighborSet_subset_edgeClosedNeighborSet G a b).trans hsub⟩
    · exact ((mem_closedNeighborSet G v a).mp ha).resolve_left hva.symm
    · exact ((mem_closedNeighborSet G v b).mp hb).resolve_left hvb.symm
  · refine ⟨hab, hva.ne, hvb.ne, ?_⟩
    rw [edgeClosedNeighborSet_eq_of_adj hab]
    refine Set.union_subset ?_ hsub
    intro w hw
    rcases hw with rfl | rfl
    · exact Or.inr hva
    · exact Or.inr hvb

lemma IsEdgeDominatedBy.adj_left {G : SimpleGraph ι} {a b v : ι}
    (h : G.IsEdgeDominatedBy a b v) : G.Adj v a :=
  ((isEdgeDominatedBy_iff_adj_subset_closedNeighborSet G a b v).mp h).2.1

lemma IsEdgeDominatedBy.adj_right {G : SimpleGraph ι} {a b v : ι}
    (h : G.IsEdgeDominatedBy a b v) : G.Adj v b :=
  ((isEdgeDominatedBy_iff_adj_subset_closedNeighborSet G a b v).mp h).2.2.1

/-- An edge `{a, b}` of `G` is **dominated** if there exists a vertex `v` dominating it. -/
def IsEdgeDominated (G : SimpleGraph ι) (a b : ι) : Prop :=
  ∃ v, G.IsEdgeDominatedBy a b v

/-- Definitional equation for `SimpleGraph.IsEdgeDominated`. -/
lemma isEdgeDominated_def (G : SimpleGraph ι) (a b : ι) :
    G.IsEdgeDominated a b = ∃ v, G.IsEdgeDominatedBy a b v := rfl

@[simp, grind =]
lemma isEdgeDominated_iff {G : SimpleGraph ι} {a b : ι} :
    G.IsEdgeDominated a b ↔ ∃ v, G.IsEdgeDominatedBy a b v := Iff.rfl

lemma IsEdgeDominated.adj {G : SimpleGraph ι} {a b : ι}
    (h : G.IsEdgeDominated a b) : G.Adj a b :=
  let ⟨_, hv⟩ := h; hv.adj

lemma IsEdgeDominated.symm {G : SimpleGraph ι} {a b : ι}
    (h : G.IsEdgeDominated a b) : G.IsEdgeDominated b a :=
  let ⟨v, hv⟩ := h; ⟨v, hv.symm⟩

lemma isEdgeDominated_symm {G : SimpleGraph ι} {a b : ι} :
    G.IsEdgeDominated a b → G.IsEdgeDominated b a :=
  IsEdgeDominated.symm

lemma isEdgeDominated_comm (G : SimpleGraph ι) (a b : ι) :
    G.IsEdgeDominated a b ↔ G.IsEdgeDominated b a :=
  ⟨IsEdgeDominated.symm, IsEdgeDominated.symm⟩

lemma Iso.isEdgeDominatedBy_iff {G : SimpleGraph ι} {H : SimpleGraph κ}
    (e : G ≃g H) (a b v : ι) :
    G.IsEdgeDominatedBy a b v ↔ H.IsEdgeDominatedBy (e a) (e b) (e v) := by
  rw [SimpleGraph.isEdgeDominatedBy_iff, SimpleGraph.isEdgeDominatedBy_iff]
  simp only [e.map_adj_iff, e.injective.ne_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← e.image_edgeClosedNeighborSet, ← e.image_closedNeighborSet]
  exact (Set.image_subset_image_iff e.injective).symm

/-- Graph isomorphisms preserve and reflect edge domination. -/
theorem Iso.isEdgeDominated_iff {G : SimpleGraph ι} {H : SimpleGraph κ}
    (e : G ≃g H) (a b : ι) :
    G.IsEdgeDominated a b ↔ H.IsEdgeDominated (e a) (e b) := by
  rw [SimpleGraph.isEdgeDominated_iff, SimpleGraph.isEdgeDominated_iff]
  exact e.exists_congr (fun v ↦ e.isEdgeDominatedBy_iff a b v)

end EdgeDomination

section AdjacencyLemma

variable {ι : Type*}

/-- **Monotonicity of edge domination under preserved open edge neighborhoods (subset form)**:
if `G ≤ G'` and `G'.edgeNeighborSet a b ⊆ G.edgeNeighborSet a b`, then every vertex `v` dominating
`{a, b}` in `G` also dominates `{a, b}` in `G'`. -/
theorem IsEdgeDominatedBy.mono_of_edgeNeighborSet_subset {G G' : SimpleGraph ι} {a b v : ι}
    (hle : G ≤ G') (hsub : G'.edgeNeighborSet a b ⊆ G.edgeNeighborSet a b)
    (hdom : G.IsEdgeDominatedBy a b v) : G'.IsEdgeDominatedBy a b v := by
  rw [isEdgeDominatedBy_iff_adj_subset_closedNeighborSet] at hdom ⊢
  rcases hdom with ⟨hab, hva, hvb, hN⟩
  exact ⟨hle hab, hle hva, hle hvb, hsub.trans (hN.trans (closedNeighborSet_mono hle v))⟩

/-- **Monotonicity of edge domination under equal open edge neighborhoods**: if `G ≤ G'` and
`G'.edgeNeighborSet a b = G.edgeNeighborSet a b`, then `G.IsEdgeDominatedBy a b v` implies
`G'.IsEdgeDominatedBy a b v`. -/
theorem IsEdgeDominatedBy.mono_of_edgeNeighborSet_eq {G G' : SimpleGraph ι} {a b v : ι}
    (hle : G ≤ G') (heq : G'.edgeNeighborSet a b = G.edgeNeighborSet a b)
    (hdom : G.IsEdgeDominatedBy a b v) : G'.IsEdgeDominatedBy a b v :=
  hdom.mono_of_edgeNeighborSet_subset hle heq.subset

/-- Monotonicity of `IsEdgeDominated` under `G ≤ G'` and `G'.edgeNeighborSet a b ⊆ ...`. -/
theorem IsEdgeDominated.mono_of_edgeNeighborSet_subset {G G' : SimpleGraph ι} {a b : ι}
    (hle : G ≤ G') (hsub : G'.edgeNeighborSet a b ⊆ G.edgeNeighborSet a b)
    (hdom : G.IsEdgeDominated a b) : G'.IsEdgeDominated a b :=
  let ⟨v, hv⟩ := hdom; ⟨v, hv.mono_of_edgeNeighborSet_subset hle hsub⟩

/-- Monotonicity of `IsEdgeDominated` under `G ≤ G'` and `G'.edgeNeighborSet a b = ...`. -/
theorem IsEdgeDominated.mono_of_edgeNeighborSet_eq {G G' : SimpleGraph ι} {a b : ι}
    (hle : G ≤ G') (heq : G'.edgeNeighborSet a b = G.edgeNeighborSet a b)
    (hdom : G.IsEdgeDominated a b) : G'.IsEdgeDominated a b :=
  hdom.mono_of_edgeNeighborSet_subset hle heq.subset

/-- Adding an edge `s(c, d)` preserves the open edge neighborhood `N(a, b)` whenever the enlarged
graph contains no triangle `{a, b, w}` using both `s(a, b)` and `s(c, d)`. -/
theorem edgeNeighborSet_sup_fromEdgeSet_singleton (G : SimpleGraph ι) (a b c d : ι)
    (hno : ¬ ∃ w, w ∈ (G ⊔ fromEdgeSet {s(c, d)}).edgeNeighborSet a b ∧
      (s(a, w) = s(c, d) ∨ s(b, w) = s(c, d))) :
    (G ⊔ fromEdgeSet {s(c, d)}).edgeNeighborSet a b = G.edgeNeighborSet a b := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (edgeNeighborSet_mono le_sup_left a b)
  rw [mem_edgeNeighborSet] at hw
  rcases hw with ⟨haw, hbw⟩
  rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff] at haw hbw
  refine ⟨haw.elim id fun h ↦ (hno ⟨w, ⟨haw, hbw⟩, Or.inl h.1⟩).elim,
    hbw.elim id fun h ↦ (hno ⟨w, ⟨haw, hbw⟩, Or.inr h.1⟩).elim⟩

/-- **Triangle-free edge addition preserves `IsEdgeDominatedBy`**: adding `s(c, d)` to `G`
preserves domination of `{a, b}` by `v` whenever `G ⊔ fromEdgeSet {s(c, d)}` contains no
common neighbor `w` of `a` and `b` joined to `a` or `b` by `s(c, d)`. -/
theorem IsEdgeDominatedBy.sup_fromEdgeSet_singleton {G : SimpleGraph ι} {a b v : ι}
    (hdom : G.IsEdgeDominatedBy a b v) (c d : ι)
    (hno : ¬ ∃ w, w ∈ (G ⊔ fromEdgeSet {s(c, d)}).edgeNeighborSet a b ∧
      (s(a, w) = s(c, d) ∨ s(b, w) = s(c, d))) :
    (G ⊔ fromEdgeSet {s(c, d)}).IsEdgeDominatedBy a b v :=
  hdom.mono_of_edgeNeighborSet_eq le_sup_left
    (edgeNeighborSet_sup_fromEdgeSet_singleton G a b c d hno)

/-- **Triangle-free edge addition preserves `IsEdgeDominated`**: adding `s(c, d)` to `G` preserves
edge domination of `{a, b}` whenever no common neighbor `w` of `a` and `b` uses `s(c, d)`. -/
theorem IsEdgeDominated.sup_fromEdgeSet_singleton {G : SimpleGraph ι} {a b : ι}
    (hdom : G.IsEdgeDominated a b) (c d : ι)
    (hno : ¬ ∃ w, w ∈ (G ⊔ fromEdgeSet {s(c, d)}).edgeNeighborSet a b ∧
      (s(a, w) = s(c, d) ∨ s(b, w) = s(c, d))) :
    (G ⊔ fromEdgeSet {s(c, d)}).IsEdgeDominated a b :=
  let ⟨v, hv⟩ := hdom; ⟨v, hv.sup_fromEdgeSet_singleton c d hno⟩

end AdjacencyLemma

end SimpleGraph

/-! ### 2. Face Collapse and Clique-Complex Edge Collapse -/

namespace PreAbstractSimplicialComplex

section FaceCollapse

variable {ι : Type*}

private theorem deletion_eq_of_forall_not_subset {K : PreAbstractSimplicialComplex ι}
    {ρ : Finset ι} (hempty : ∀ σ ∈ K, ¬ ρ ⊆ σ) : deletion K ρ = K := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_deletion]
  exact ⟨And.left, fun hσ ↦ ⟨hσ, hempty σ hσ⟩⟩

private theorem deletion_deletion_of_subset {K : PreAbstractSimplicialComplex ι}
    {ρ σ : Finset ι} (hρσ : ρ ⊆ σ) : deletion (deletion K σ) ρ = deletion K ρ := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_deletion]
  exact ⟨fun ⟨⟨hτK, _⟩, hnot⟩ ↦ ⟨hτK, hnot⟩,
    fun ⟨hτK, hnot⟩ ↦ ⟨⟨hτK, fun hστ ↦ hnot (hρσ.trans hστ)⟩, hnot⟩⟩

private theorem ncard_coface_deletion_lt {K : PreAbstractSimplicialComplex ι} {ρ σ : Finset ι}
    (hσ : σ ∈ K) (hρσ : ρ ⊆ σ) (hfin : {τ : Finset ι | τ ∈ K ∧ ρ ⊆ τ}.Finite) :
    {τ : Finset ι | τ ∈ deletion K σ ∧ ρ ⊆ τ}.ncard <
      {τ : Finset ι | τ ∈ K ∧ ρ ⊆ τ}.ncard := by
  refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
    ⟨fun _ h ↦ ⟨deletion_le h.1, h.2⟩, fun heq ↦ ?_⟩) hfin
  have hσmem : σ ∈ {τ : Finset ι | τ ∈ deletion K σ ∧ ρ ⊆ τ} := by
    rw [heq]; exact ⟨hσ, hρσ⟩
  exact (mem_deletion.mp hσmem.1).2 Finset.Subset.rfl

private theorem insert_mem_deletion_of_notMem' [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {ρ σ : Finset ι} {v : ι} (hvσ : v ∉ σ)
    (hdom : ∀ τ ∈ K, ρ ⊆ τ → insert v τ ∈ K) :
    ∀ τ ∈ deletion K σ, ρ ⊆ τ → insert v τ ∈ deletion K σ := by
  intro τ hτ hρτ
  obtain ⟨hτK, hστ⟩ := mem_deletion.mp hτ
  exact mem_deletion.mpr ⟨hdom τ hτK hρτ,
    fun hsub ↦ hστ ((Finset.subset_insert_iff_of_notMem hvσ).mp hsub)⟩

private theorem exists_isFreePair_of_dominated_face [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {ρ : Finset ι} {v : ι} (hρne : ρ.Nonempty)
    (hvρ : v ∉ ρ) (hfin : {σ : Finset ι | σ ∈ K ∧ ρ ⊆ σ}.Finite)
    (hdom : ∀ σ ∈ K, ρ ⊆ σ → insert v σ ∈ K)
    (hempty : ∃ σ ∈ K, ρ ⊆ σ) :
    ∃ σ, IsFreePair K σ (insert v σ) ∧ ρ ⊆ σ ∧ v ∉ σ := by
  obtain ⟨τ₀, hτ₀, hρτ₀⟩ := hempty
  have hsub₀ : ρ ⊆ τ₀.erase v := Finset.subset_erase.mpr ⟨hρτ₀, hvρ⟩
  have hτ₀erase : τ₀.erase v ∈ K :=
    (K.isRelLowerSet_faces hτ₀).2 (Finset.erase_subset _ _) (hρne.mono hsub₀)
  let S : Set (Finset ι) := {σ | σ ∈ K ∧ ρ ⊆ σ ∧ v ∉ σ}
  have hS : S.Finite := hfin.subset fun _ h ↦ ⟨h.1, h.2.1⟩
  have hτ₀S : τ₀.erase v ∈ S := ⟨hτ₀erase, hsub₀, Finset.notMem_erase _ _⟩
  obtain ⟨σ, _, hmax⟩ := hS.exists_le_maximal hτ₀S
  have hσ : σ ∈ K := hmax.prop.1
  have hρσ : ρ ⊆ σ := hmax.prop.2.1
  have hvσ : v ∉ σ := hmax.prop.2.2
  refine ⟨σ, ⟨hσ, hdom σ hσ hρσ, Finset.ssubset_insert hvσ, ?_⟩, hρσ, hvσ⟩
  intro ω hω hσω
  by_cases hvω : v ∈ ω
  · have hsub : σ ⊆ ω.erase v := Finset.subset_erase.mpr ⟨hσω, hvσ⟩
    have hmem : ω.erase v ∈ K :=
      (K.isRelLowerSet_faces hω).2 (Finset.erase_subset _ _) (hρne.mono (hρσ.trans hsub))
    have hωS : ω.erase v ∈ S := ⟨hmem, hρσ.trans hsub, Finset.notMem_erase _ _⟩
    have heq := hmax.eq_of_ge hωS hsub
    exact Or.inr (by rw [← heq, Finset.insert_erase hvω])
  · exact Or.inl (hmax.eq_of_ge ⟨hω, hρσ.trans hσω, hvω⟩ hσω)

private theorem collapsesTo_deletion_of_dominated_aux [DecidableEq ι] (ρ : Finset ι) (v : ι)
    (hρne : ρ.Nonempty) (hvρ : v ∉ ρ) :
    ∀ (n : ℕ) (K : PreAbstractSimplicialComplex ι),
      {σ : Finset ι | σ ∈ K ∧ ρ ⊆ σ}.Finite →
      {σ : Finset ι | σ ∈ K ∧ ρ ⊆ σ}.ncard ≤ n →
      (∀ σ ∈ K, ρ ⊆ σ → insert v σ ∈ K) →
      CollapsesTo K (deletion K ρ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K hfin hcard hdom
    by_cases hempty : ∀ σ ∈ K, ¬ ρ ⊆ σ
    · rw [deletion_eq_of_forall_not_subset hempty]
    push Not at hempty
    obtain ⟨σ, hfree, hρσ, hvσ⟩ :=
      exists_isFreePair_of_dominated_face hρne hvρ hfin hdom hempty
    have hσ : σ ∈ K := hfree.1
    have hstep : ElementaryCollapsesTo K (deletion K σ) :=
      ElementaryCollapsesTo.of_isFreePair hfree rfl
    have hT : {τ : Finset ι | τ ∈ deletion K σ ∧ ρ ⊆ τ}.Finite :=
      hfin.subset fun _ h ↦ ⟨deletion_le h.1, h.2⟩
    have hTlt := (ncard_coface_deletion_lt hσ hρσ hfin).trans_le hcard
    rw [← deletion_deletion_of_subset (K := K) hρσ]
    exact CollapsesTo.head hstep
      (ih _ hTlt (deletion K σ) hT le_rfl (insert_mem_deletion_of_notMem' hvσ hdom))

/-- **Dominated-face simplicial collapse**: if a nonempty face `ρ` has finitely many cofaces in
`K` and every coface `σ ⊇ ρ` in `K` extends by a fixed vertex `v ∉ ρ` to a face `insert v σ ∈ K`,
then `K` collapses onto the deletion `deletion K ρ`. -/
theorem collapsesTo_deletion_of_dominated [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {ρ : Finset ι} {v : ι} (hρne : ρ.Nonempty) (hvρ : v ∉ ρ)
    (hfin : {σ : Finset ι | σ ∈ K ∧ ρ ⊆ σ}.Finite)
    (hdom : ∀ σ ∈ K, ρ ⊆ σ → insert v σ ∈ K) :
    CollapsesTo K (deletion K ρ) :=
  collapsesTo_deletion_of_dominated_aux ρ v hρne hvρ _ K hfin le_rfl hdom

end FaceCollapse

end PreAbstractSimplicialComplex

namespace SimpleGraph

section CliqueEdgeCollapse

variable {ι : Type*}

private theorem isClique_deleteEdges_singleton_iff [DecidableEq ι] {G : SimpleGraph ι}
    {a b : ι} (hab : a ≠ b) {σ : Finset ι} :
    (G.deleteEdges {s(a, b)}).IsClique (σ : Set ι) ↔
      G.IsClique (σ : Set ι) ∧ ¬ ({a, b} : Finset ι) ⊆ σ := by
  refine ⟨fun h ↦ ⟨h.mono (G.deleteEdges_le _), fun hsub ↦ ?_⟩,
    fun ⟨hcl, hnot⟩ x hx y hy hne ↦ ?_⟩
  · have hpair := h (Finset.mem_coe.mpr (hsub (Finset.mem_insert_self a {b})))
      (Finset.mem_coe.mpr (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))) hab
    exact ((G.deleteEdges_adj.mp hpair).2 (Set.mem_singleton _)).elim
  · refine G.deleteEdges_adj.mpr ⟨hcl hx hy hne, fun heq ↦ hnot ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    · exact Finset.insert_subset_iff.mpr ⟨hy, Finset.singleton_subset_iff.mpr hx⟩

/-- Deleting a pair of distinct vertices `{a, b}` as an edge from `G` deletes the face `{a, b}`
from `G.supportedCliqueComplex S`. -/
theorem supportedCliqueComplex_deleteEdges_singleton [DecidableEq ι]
    (G : SimpleGraph ι) (S : Set ι) {a b : ι} (hab : a ≠ b) :
    (G.deleteEdges {s(a, b)}).supportedCliqueComplex S =
      PreAbstractSimplicialComplex.deletion (G.supportedCliqueComplex S) {a, b} := by
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_deletion, mem_supportedCliqueComplex_iff,
    mem_supportedCliqueComplex_iff, isClique_deleteEdges_singleton_iff hab]
  tauto

/-- Variant of `supportedCliqueComplex_deleteEdges_singleton` taking `G.Adj a b`. -/
theorem supportedCliqueComplex_deleteEdges_singleton_of_adj [DecidableEq ι]
    {G : SimpleGraph ι} (S : Set ι) {a b : ι} (hab : G.Adj a b) :
    (G.deleteEdges {s(a, b)}).supportedCliqueComplex S =
      PreAbstractSimplicialComplex.deletion (G.supportedCliqueComplex S) {a, b} :=
  supportedCliqueComplex_deleteEdges_singleton G S hab.ne

/-- Deleting a pair of distinct vertices `{a, b}` as an edge from `G` deletes the face `{a, b}`
from the underlying precomplex of `G.cliqueComplex`. -/
theorem cliqueComplex_deleteEdges_singleton_toPre [DecidableEq ι]
    (G : SimpleGraph ι) {a b : ι} (hab : a ≠ b) :
    (G.deleteEdges {s(a, b)}).cliqueComplex.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.deletion G.cliqueComplex.toPreAbstractSimplicialComplex
        {a, b} := by
  rw [cliqueComplex_toPreAbstractSimplicialComplex, cliqueComplex_toPreAbstractSimplicialComplex]
  exact supportedCliqueComplex_deleteEdges_singleton G Set.univ hab

/-- Variant of `cliqueComplex_deleteEdges_singleton_toPre` taking `G.Adj a b`. -/
theorem cliqueComplex_deleteEdges_singleton_toPre_of_adj [DecidableEq ι]
    {G : SimpleGraph ι} {a b : ι} (hab : G.Adj a b) :
    (G.deleteEdges {s(a, b)}).cliqueComplex.toPreAbstractSimplicialComplex =
      PreAbstractSimplicialComplex.deletion G.cliqueComplex.toPreAbstractSimplicialComplex
        {a, b} :=
  cliqueComplex_deleteEdges_singleton_toPre G hab.ne

private theorem insert_mem_supportedCliqueComplex_of_isEdgeDominatedBy [DecidableEq ι]
    {G : SimpleGraph ι} {S : Set ι} {a b v : ι} (hdom : G.IsEdgeDominatedBy a b v)
    (hvS : v ∈ S) {σ : Finset ι} (hσ : σ ∈ G.supportedCliqueComplex S)
    (hsub : ({a, b} : Finset ι) ⊆ σ) :
    insert v σ ∈ G.supportedCliqueComplex S := by
  obtain ⟨_, hσS, hσcl⟩ := (mem_supportedCliqueComplex_iff).mp hσ
  refine (mem_supportedCliqueComplex_iff).mpr ⟨Finset.insert_nonempty v σ, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact Set.insert_subset_iff.mpr ⟨hvS, hσS⟩
  · rw [Finset.coe_insert]
    refine hσcl.insert fun w hw hvw ↦ ?_
    by_cases hwa : w = a
    · exact hwa ▸ hdom.adj_left
    · by_cases hwb : w = b
      · exact hwb ▸ hdom.adj_right
      · have haσ : a ∈ σ := hsub (Finset.mem_insert_self a {b})
        have hbσ : b ∈ σ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        have haw : G.Adj a w := hσcl haσ hw (Ne.symm hwa)
        have hbw : G.Adj b w := hσcl hbσ hw (Ne.symm hwb)
        have hwN := ((isEdgeDominatedBy_iff_adj_subset_closedNeighborSet G a b v).mp hdom).2.2.2
          ⟨haw, hbw⟩
        exact ((mem_closedNeighborSet G v w).mp hwN).resolve_left hvw.symm

/-- **Edge collapse for supported clique complexes**: if `{a, b}` is dominated by `v ∈ S` in `G`
and finitely many faces of `G.supportedCliqueComplex S` contain `{a, b}`, then
`G.supportedCliqueComplex S` collapses onto `(G.deleteEdges {s(a, b)}).supportedCliqueComplex S`. -/
theorem IsEdgeDominatedBy.collapsesTo_deleteEdges_supportedCliqueComplex [DecidableEq ι]
    {G : SimpleGraph ι} {S : Set ι} {a b v : ι}
    (hdom : G.IsEdgeDominatedBy a b v) (hvS : v ∈ S)
    (hfin : {σ : Finset ι | σ ∈ G.supportedCliqueComplex S ∧ ({a, b} : Finset ι) ⊆ σ}.Finite) :
    PreAbstractSimplicialComplex.CollapsesTo (G.supportedCliqueComplex S)
      ((G.deleteEdges {s(a, b)}).supportedCliqueComplex S) := by
  rw [supportedCliqueComplex_deleteEdges_singleton G S hdom.adj.ne]
  refine PreAbstractSimplicialComplex.collapsesTo_deletion_of_dominated
    (Finset.insert_nonempty a {b}) ?_ hfin
    fun σ hσ hsub ↦ insert_mem_supportedCliqueComplex_of_isEdgeDominatedBy hdom hvS hσ hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨hdom.ne_left, hdom.ne_right⟩

/-- Specialization of `IsEdgeDominatedBy.collapsesTo_deleteEdges_supportedCliqueComplex` when
`S` is finite. -/
theorem IsEdgeDominatedBy.collapsesTo_deleteEdges_supportedCliqueComplex_of_finite
    {G : SimpleGraph ι} {S : Set ι} (hS : S.Finite) {a b v : ι}
    (hdom : G.IsEdgeDominatedBy a b v) (hvS : v ∈ S) :
    PreAbstractSimplicialComplex.CollapsesTo (G.supportedCliqueComplex S)
      ((G.deleteEdges {s(a, b)}).supportedCliqueComplex S) := by
  classical
  refine hdom.collapsesTo_deleteEdges_supportedCliqueComplex hvS ?_
  refine (hS.toFinset.powerset.finite_toSet).subset fun σ hσ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro x hx
  exact hS.mem_toFinset.mpr ((mem_supportedCliqueComplex_iff.mp hσ.1).2.1 hx)

private theorem finite_cofaces_cliqueComplex_of_edgeNeighborSet_finite [DecidableEq ι]
    {G : SimpleGraph ι} {a b : ι} (hfin : (G.edgeNeighborSet a b).Finite) :
    {σ : Finset ι | σ ∈ G.cliqueComplex ∧ ({a, b} : Finset ι) ⊆ σ}.Finite := by
  have hT : ({a, b} ∪ G.edgeNeighborSet a b : Set ι).Finite :=
    ((Set.finite_singleton b).insert a).union hfin
  refine (hT.toFinset.powerset.finite_toSet).subset fun σ ⟨hσ, hsub⟩ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro w hw
  rw [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hwa : w = a
  · exact Or.inl (Or.inl hwa)
  · by_cases hwb : w = b
    · exact Or.inl (Or.inr hwb)
    · have hcl := (mem_cliqueComplex_iff.mp hσ).2
      have haσ : a ∈ σ := hsub (Finset.mem_insert_self a {b})
      have hbσ : b ∈ σ := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      exact Or.inr ⟨hcl haσ hw (Ne.symm hwa), hcl hbσ hw (Ne.symm hwb)⟩

/-- **Edge collapse for Whitney clique complexes**: if `G.IsEdgeDominatedBy a b v` and
`G.edgeNeighborSet a b` is finite, then `G.cliqueComplex` collapses onto
`(G.deleteEdges {s(a, b)}).cliqueComplex`. -/
theorem IsEdgeDominatedBy.collapsesTo_deleteEdges_cliqueComplex
    {G : SimpleGraph ι} {a b v : ι} (hdom : G.IsEdgeDominatedBy a b v)
    (hfin : (G.edgeNeighborSet a b).Finite) :
    PreAbstractSimplicialComplex.CollapsesTo G.cliqueComplex.toPreAbstractSimplicialComplex
      (G.deleteEdges {s(a, b)}).cliqueComplex.toPreAbstractSimplicialComplex := by
  classical
  rw [cliqueComplex_toPreAbstractSimplicialComplex, cliqueComplex_toPreAbstractSimplicialComplex]
  exact hdom.collapsesTo_deleteEdges_supportedCliqueComplex (Set.mem_univ v)
    (finite_cofaces_cliqueComplex_of_edgeNeighborSet_finite hfin)

/-- Specialization of `IsEdgeDominatedBy.collapsesTo_deleteEdges_cliqueComplex` when `ι` is
finite. -/
theorem IsEdgeDominatedBy.collapsesTo_deleteEdges_cliqueComplex_of_finite
    [Finite ι] {G : SimpleGraph ι} {a b v : ι} (hdom : G.IsEdgeDominatedBy a b v) :
    PreAbstractSimplicialComplex.CollapsesTo G.cliqueComplex.toPreAbstractSimplicialComplex
      (G.deleteEdges {s(a, b)}).cliqueComplex.toPreAbstractSimplicialComplex :=
  hdom.collapsesTo_deleteEdges_cliqueComplex (Set.toFinite _)

/-- **Edge collapse for Whitney clique complexes** from existential `IsEdgeDominated`. -/
theorem IsEdgeDominated.collapsesTo_deleteEdges_cliqueComplex
    {G : SimpleGraph ι} {a b : ι} (hdom : G.IsEdgeDominated a b)
    (hfin : (G.edgeNeighborSet a b).Finite) :
    PreAbstractSimplicialComplex.CollapsesTo G.cliqueComplex.toPreAbstractSimplicialComplex
      (G.deleteEdges {s(a, b)}).cliqueComplex.toPreAbstractSimplicialComplex :=
  let ⟨_, hv⟩ := hdom; hv.collapsesTo_deleteEdges_cliqueComplex hfin

/-- Finite specialization of `IsEdgeDominated.collapsesTo_deleteEdges_cliqueComplex`. -/
theorem IsEdgeDominated.collapsesTo_deleteEdges_cliqueComplex_of_finite
    [Finite ι] {G : SimpleGraph ι} {a b : ι} (hdom : G.IsEdgeDominated a b) :
    PreAbstractSimplicialComplex.CollapsesTo G.cliqueComplex.toPreAbstractSimplicialComplex
      (G.deleteEdges {s(a, b)}).cliqueComplex.toPreAbstractSimplicialComplex :=
  hdom.collapsesTo_deleteEdges_cliqueComplex (Set.toFinite _)

end CliqueEdgeCollapse

end SimpleGraph

/-! ### 3. Homotopy Equivalence and Homological Invariance -/

namespace PreAbstractSimplicialComplex

section HomotopyAndHomology

universe w v v'

/-- A finite simplicial collapse `CollapsesTo K L` induces a homotopy equivalence
`L.Realization ≃ₕ K.Realization` whose forward map is `PreAbstractSimplicialComplex.inclusion`. -/
noncomputable def CollapsesTo.homotopyEquiv {ι : Type*}
    {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) :
    ContinuousMap.HomotopyEquiv L.Realization K.Realization :=
  let hex := h.exists_strong_deformation_retraction (le_top K)
  { toFun := PreAbstractSimplicialComplex.inclusion h.le
    invFun := hex.choose
    left_inv := by
      have hcomp : hex.choose.comp (PreAbstractSimplicialComplex.inclusion h.le) =
          ContinuousMap.id L.Realization :=
        ContinuousMap.ext fun y ↦ hex.choose_spec.1 y
      rw [hcomp]
    right_inv := hex.choose_spec.2.homotopic.symm }

@[simp]
theorem CollapsesTo.homotopyEquiv_toFun {ι : Type*}
    {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) :
    h.homotopyEquiv.toFun = PreAbstractSimplicialComplex.inclusion h.le := rfl

/-- The inclusion `|L| → |K|` of a collapse `CollapsesTo K L` induces an isomorphism on degree-`p`
singular homology with coefficients in any object `R : C`. -/
theorem CollapsesTo.isIso_singularHomology_map_inclusion {ι : Type w}
    {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L)
    (C : Type v') [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    [CategoryWithHomology C] (R : C) (p : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor.{w} C p).obj R).map
      (TopCat.ofHom (PreAbstractSimplicialComplex.inclusion h.le))) := by
  let F := (AlgebraicTopology.singularHomologyFunctor.{w} C p).obj R
  let e := h.homotopyEquiv
  refine ⟨F.map (TopCat.ofHom e.invFun), ?_, ?_⟩
  · change F.map (TopCat.ofHom e.toFun) ≫ F.map (TopCat.ofHom e.invFun) =
      𝟙 (F.obj (TopCat.of L.Realization))
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun)
      (g := 𝟙 (TopCat.of L.Realization)) e.left_inv.some R p
  · change F.map (TopCat.ofHom e.invFun) ≫ F.map (TopCat.ofHom e.toFun) =
      𝟙 (F.obj (TopCat.of K.Realization))
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun)
      (g := 𝟙 (TopCat.of K.Realization)) e.right_inv.some R p

private noncomputable def abstractHomeomorph {ι : Type*} (A : AbstractSimplicialComplex ι) :
    A.toPreAbstractSimplicialComplex.Realization ≃ₜ AbstractSimplicialComplex.Realization A :=
  (A.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl).trans
    ((Homeomorph.setCongr (Set.eq_univ_of_forall (s :=
      { x : AbstractSimplicialComplex.Realization A |
        x.1.support ∈ A.toPreAbstractSimplicialComplex })
      fun x ↦ AbstractSimplicialComplex.support_mem A x)).trans (Homeomorph.Set.univ _))

private lemma abstractHomeomorph_comp_inclusion_eq {ι : Type*}
    {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) :
    (ContinuousMap.mk (abstractHomeomorph L) (abstractHomeomorph L).continuous).comp
        (PreAbstractSimplicialComplex.inclusion hKL) =
      (ContinuousMap.mk (AbstractSimplicialComplex.realizationMap hKL)
        (AbstractSimplicialComplex.continuous_realizationMap hKL)).comp
        (ContinuousMap.mk (abstractHomeomorph K) (abstractHomeomorph K).continuous) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  ext i
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ContinuousMap.coe_mk, ContinuousMap.coe_mk, AbstractSimplicialComplex.realizationMap_val]
  dsimp only [abstractHomeomorph]
  simp only [Homeomorph.trans_apply, Homeomorph.Set.univ_apply]
  change ((L.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl
      (PreAbstractSimplicialComplex.inclusion hKL x)).1.1 : ι → ℝ) i =
    ((K.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl x).1.1 : ι → ℝ) i
  rw [L.toPreAbstractSimplicialComplex.topRealizationHomeomorph_val le_rfl _,
    K.toPreAbstractSimplicialComplex.topRealizationHomeomorph_val le_rfl x]
  rfl

private lemma isIso_singularHomology_map_homeomorph {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (C : Type v') [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    [CategoryWithHomology C] (R : C) (p : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor.{w} C p).obj R).map
      (TopCat.ofHom (ContinuousMap.mk e e.continuous))) := by
  let h : TopCat.of X ≅ TopCat.of Y := TopCat.isoOfHomeo e
  exact (((AlgebraicTopology.singularHomologyFunctor.{w} C p).obj R).mapIso h).isIso_hom

/-- Transferring singular homology invariance across `abstractHomeomorph` (the coordinate
identification `A.toPreAbstractSimplicialComplex.Realization ≃ₜ A.Realization`): if
`L.toPreAbstractSimplicialComplex` collapses onto `K.toPreAbstractSimplicialComplex`, then the
realization inclusion `|K| → |L|` induces an isomorphism on singular homology. -/
theorem CollapsesTo.isIso_singularHomology_map_realizationMap {ι : Type w}
    {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L)
    (hcol : CollapsesTo L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
    (C : Type v') [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    [CategoryWithHomology C] (R : C) (p : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor.{w} C p).obj R).map
      (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap hKL,
        AbstractSimplicialComplex.continuous_realizationMap hKL⟩)) := by
  let F := (AlgebraicTopology.singularHomologyFunctor.{w} C p).obj R
  let eK := ContinuousMap.mk (abstractHomeomorph K) (abstractHomeomorph K).continuous
  let eL := ContinuousMap.mk (abstractHomeomorph L) (abstractHomeomorph L).continuous
  have _ : IsIso (F.map (TopCat.ofHom (PreAbstractSimplicialComplex.inclusion hKL))) :=
    hcol.isIso_singularHomology_map_inclusion C R p
  have _ : IsIso (F.map (TopCat.ofHom eK)) :=
    isIso_singularHomology_map_homeomorph (abstractHomeomorph K) C R p
  have _ : IsIso (F.map (TopCat.ofHom eL)) :=
    isIso_singularHomology_map_homeomorph (abstractHomeomorph L) C R p
  have hsq : F.map (TopCat.ofHom (PreAbstractSimplicialComplex.inclusion hKL)) ≫
        F.map (TopCat.ofHom eL) =
      F.map (TopCat.ofHom eK) ≫
        F.map (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap hKL,
          AbstractSimplicialComplex.continuous_realizationMap hKL⟩) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    congr 1
    exact TopCat.hom_ext (abstractHomeomorph_comp_inclusion_eq hKL)
  have hcomp : IsIso (F.map (TopCat.ofHom eK) ≫
      F.map (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap hKL,
        AbstractSimplicialComplex.continuous_realizationMap hKL⟩)) := by
    rw [← hsq]; infer_instance
  exact IsIso.of_isIso_comp_left (F.map (TopCat.ofHom eK)) _

end HomotopyAndHomology

end PreAbstractSimplicialComplex

namespace SimpleGraph

section EdgeCollapseHomology

universe u w v v'

/-- **Singular homology invariance under dominated-edge deletion**: if `G.IsEdgeDominatedBy a b v`
and `G.edgeNeighborSet a b` is finite, then the realization inclusion
`|(G.deleteEdges {s(a, b)}).cliqueComplex| → |G.cliqueComplex|` induces an isomorphism on
singular homology in every degree `p` with coefficients in any object `R : C`. -/
theorem IsEdgeDominatedBy.isIso_singularHomology_map_deleteEdges {ι : Type w}
    {G : SimpleGraph ι} {a b v : ι} (hdom : G.IsEdgeDominatedBy a b v)
    (hfin : (G.edgeNeighborSet a b).Finite)
    (C : Type v') [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    [CategoryWithHomology C] (R : C) (p : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor.{w} C p).obj R).map
      (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap
          (cliqueComplex_mono (G.deleteEdges_le {s(a, b)})),
        AbstractSimplicialComplex.continuous_realizationMap _⟩)) := by
  classical
  exact PreAbstractSimplicialComplex.CollapsesTo.isIso_singularHomology_map_realizationMap
    (cliqueComplex_mono (G.deleteEdges_le {s(a, b)}))
    (hdom.collapsesTo_deleteEdges_cliqueComplex hfin) C R p

/-- Simplicial-inclusion version of `IsEdgeDominatedBy.isIso_singularHomology_map_deleteEdges`
over `[DecidableEq ι]`. -/
theorem IsEdgeDominatedBy.isIso_singularHomology_map_simplicialInclusion_deleteEdges
    {ι : Type w} [DecidableEq ι] {G : SimpleGraph ι} {a b v : ι}
    (hdom : G.IsEdgeDominatedBy a b v) (hfin : (G.edgeNeighborSet a b).Finite)
    (C : Type v') [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    [CategoryWithHomology C] (R : C) (p : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor.{w} C p).obj R).map (TopCat.ofHom
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (cliqueComplex_mono (G.deleteEdges_le {s(a, b)}))).realizationMap)) := by
  have heq : (PreAbstractSimplicialComplex.SimplicialMap.inclusion
      (cliqueComplex_mono (G.deleteEdges_le {s(a, b)}))).realizationMap =
      ⟨AbstractSimplicialComplex.realizationMap
          (cliqueComplex_mono (G.deleteEdges_le {s(a, b)})),
        AbstractSimplicialComplex.continuous_realizationMap _⟩ := by
    apply ContinuousMap.ext
    intro x
    exact congrFun (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_inclusion _) x
  rw [heq]
  exact hdom.isIso_singularHomology_map_deleteEdges hfin C R p

/-- **Ordered simplicial homology invariance under dominated-edge deletion**: when
`[LinearOrder ι]`, the simplicial inclusion `(G.deleteEdges {s(a, b)}).cliqueComplex ⟶
G.cliqueComplex` induces an isomorphism on degree-`p` homology of
`TauCeti.orderedSimplicialChainComplex` over any ring `R`. -/
theorem IsEdgeDominatedBy.isIso_homologyMap_orderedSimplicialChainComplexMap_deleteEdges
    {ι : Type u} [LinearOrder ι] {G : SimpleGraph ι} {a b v : ι}
    (hdom : G.IsEdgeDominatedBy a b v) (hfin : (G.edgeNeighborSet a b).Finite)
    (R : Type u) [Ring R] (p : ℕ) :
    IsIso (HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (cliqueComplex_mono (G.deleteEdges_le {s(a, b)})))) p) := by
  let g := PreAbstractSimplicialComplex.SimplicialMap.inclusion
    (cliqueComplex_mono (G.deleteEdges_le {s(a, b)}))
  have hg : ∀ n (c : AbstractSimplicialComplex.RealizationCell
      (G.deleteEdges {s(a, b)}).cliqueComplex n), StrictMonoOn g (↑c.1.1 : Set ι) :=
    fun _ _ _ _ _ _ hlt ↦ by
      dsimp only [g]
      simpa only [PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion, id_eq] using hlt
  have hnat := AbstractSimplicialComplex.orderedSimplicialHomologyIsoSingularHomology_hom_naturality
    g hg R p
  have _ : IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) p).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g.realizationMap)) :=
    hdom.isIso_singularHomology_map_simplicialInclusion_deleteEdges hfin (ModuleCat.{u} R)
      (ModuleCat.of R R) p
  have hcomp : IsIso (HomologicalComplex.homologyMap
        (TauCeti.orderedSimplicialChainComplexMap R g) p ≫
      (TauCeti.orderedSimplicialHomologyIsoSingularHomology G.cliqueComplex R p).hom) := by
    rw [hnat]; infer_instance
  exact IsIso.of_isIso_comp_right _
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology G.cliqueComplex R p).hom

/-- Finite-type specialization of `IsEdgeDominated.isIso_singularHomology_map_deleteEdges`. -/
theorem IsEdgeDominated.isIso_singularHomology_map_deleteEdges_of_finite {ι : Type w} [Finite ι]
    {G : SimpleGraph ι} {a b : ι} (hdom : G.IsEdgeDominated a b)
    (C : Type v') [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    [CategoryWithHomology C] (R : C) (p : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor.{w} C p).obj R).map
      (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap
          (cliqueComplex_mono (G.deleteEdges_le {s(a, b)})),
        AbstractSimplicialComplex.continuous_realizationMap _⟩)) :=
  let ⟨_, hv⟩ := hdom
  hv.isIso_singularHomology_map_deleteEdges (Set.toFinite _) C R p

end EdgeCollapseHomology

/-! ### 4. Domain-Authentic Positive, Negative, and `Finsupp`-Chain Witnesses on `Fin 4` -/

section Witnesses

universe v v'

private lemma cell1_face_zero {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b : ι} (hab : a < b) (c : AbstractSimplicialComplex.RealizationCell K 1)
    (hc : c.1.1 = {a, b}) :
    c.face 0 = AbstractSimplicialComplex.RealizationCell.vertex K b := by
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  have h0mem : c.vertexEmbedding 0 ∈ ({a, b} : Finset ι) := hc ▸ c.vertexEmbedding_mem 0
  have h1mem : c.vertexEmbedding 1 ∈ ({a, b} : Finset ι) := hc ▸ c.vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem h1mem
  have hv0 : c.vertexEmbedding 0 = a := by
    rcases h0mem with h0 | rfl
    · exact h0
    · rcases h1mem with h1 | h1
      · exact False.elim (lt_asymm hab (h1 ▸ hlt))
      · exact False.elim (ne_of_lt hlt h1.symm)
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [c.face_val, hc, hv0, AbstractSimplicialComplex.RealizationCell.vertex_val]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hxa, h⟩ ↦ h.resolve_left hxa, fun hx ↦ ⟨hx ▸ hab.ne', Or.inr hx⟩⟩

private lemma cell1_face_one {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b : ι} (hab : a < b) (c : AbstractSimplicialComplex.RealizationCell K 1)
    (hc : c.1.1 = {a, b}) :
    c.face 1 = AbstractSimplicialComplex.RealizationCell.vertex K a := by
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  have h0mem : c.vertexEmbedding 0 ∈ ({a, b} : Finset ι) := hc ▸ c.vertexEmbedding_mem 0
  have h1mem : c.vertexEmbedding 1 ∈ ({a, b} : Finset ι) := hc ▸ c.vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0mem h1mem
  have hv1 : c.vertexEmbedding 1 = b := by
    rcases h1mem with rfl | h1
    · rcases h0mem with h0 | h0
      · exact False.elim (ne_of_lt hlt h0)
      · exact False.elim (lt_asymm hab (h0 ▸ hlt))
    · exact h1
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [c.face_val, hc, hv1, AbstractSimplicialComplex.RealizationCell.vertex_val]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hxb, h⟩ ↦ h.resolve_right hxb, fun hx ↦ ⟨hx ▸ hab.ne, Or.inl hx⟩⟩

private lemma boundary_cell1_eq {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b : ι} (hab : a < b) (c : AbstractSimplicialComplex.RealizationCell K 1)
    (hc : c.1.1 = {a, b}) :
    TauCeti.OrderedSimplicialChain.boundary ℤ 0 (Finsupp.single c (1 : ℤ)) =
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K b) 1 -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K a) 1 := by
  rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
    cell1_face_zero hab c hc, cell1_face_one hab c hc]
  simp [sub_eq_add_neg]

private lemma cell2_vertexEmbeddings {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {a b d : ι} (hab : a < b) (hbd : b < d)
    (c : AbstractSimplicialComplex.RealizationCell K 2) (hc : c.1.1 = {a, b, d}) :
    c.vertexEmbedding 0 = a ∧ c.vertexEmbedding 1 = b ∧ c.vertexEmbedding 2 = d := by
  have h01 : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
  have h12 : c.vertexEmbedding 1 < c.vertexEmbedding 2 :=
    c.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
  have h0 : c.vertexEmbedding 0 ∈ ({a, b, d} : Finset ι) := hc ▸ c.vertexEmbedding_mem 0
  have h1 : c.vertexEmbedding 1 ∈ ({a, b, d} : Finset ι) := hc ▸ c.vertexEmbedding_mem 1
  have h2 : c.vertexEmbedding 2 ∈ ({a, b, d} : Finset ι) := hc ▸ c.vertexEmbedding_mem 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  have had : a < d := hab.trans hbd
  have hv0 : c.vertexEmbedding 0 = a := by
    rcases h0 with h0 | h0 | h0
    · exact h0
    · rw [h0] at h01
      rcases h1 with h1 | h1 | h1 <;> rw [h1] at h01 h12
      · exact (lt_asymm hab h01).elim
      · exact (lt_irrefl _ h01).elim
      · rcases h2 with h2 | h2 | h2 <;> rw [h2] at h12
        · exact (lt_asymm hab (h01.trans h12)).elim
        · exact (lt_asymm hbd h12).elim
        · exact (lt_irrefl _ h12).elim
    · rw [h0] at h01
      rcases h1 with h1 | h1 | h1 <;> rw [h1] at h01
      · exact (lt_asymm had h01).elim
      · exact (lt_asymm hbd h01).elim
      · exact (lt_irrefl _ h01).elim
  have hv1 : c.vertexEmbedding 1 = b := by
    rw [hv0] at h01
    rcases h1 with h1 | h1 | h1
    · rw [h1] at h01; exact (lt_irrefl _ h01).elim
    · exact h1
    · rw [h1] at h12
      rcases h2 with h2 | h2 | h2 <;> rw [h2] at h12
      · exact (lt_asymm had h12).elim
      · exact (lt_asymm hbd h12).elim
      · exact (lt_irrefl _ h12).elim
  have hv2 : c.vertexEmbedding 2 = d := by
    rw [hv1] at h12
    rcases h2 with h2 | h2 | h2
    · rw [h2] at h12; exact (lt_asymm hab h12).elim
    · rw [h2] at h12; exact (lt_irrefl _ h12).elim
    · exact h2
  exact ⟨hv0, hv1, hv2⟩

private lemma cell2_face_zero {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b d : ι} (hab : a < b) (hbd : b < d)
    (c : AbstractSimplicialComplex.RealizationCell K 2) (hc : c.1.1 = {a, b, d})
    (e : AbstractSimplicialComplex.RealizationCell K 1) (he : e.1.1 = {b, d}) :
    c.face 0 = e := by
  obtain ⟨hv0, _, _⟩ := cell2_vertexEmbeddings hab hbd c hc
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [c.face_val, hc, hv0, he]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hxa, h⟩ ↦ h.resolve_left hxa, fun hx ↦ ⟨?_, Or.inr hx⟩⟩
  rcases hx with rfl | rfl
  · exact hab.ne'
  · exact (hab.trans hbd).ne'

private lemma cell2_face_one {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b d : ι} (hab : a < b) (hbd : b < d)
    (c : AbstractSimplicialComplex.RealizationCell K 2) (hc : c.1.1 = {a, b, d})
    (e : AbstractSimplicialComplex.RealizationCell K 1) (he : e.1.1 = {a, d}) :
    c.face 1 = e := by
  obtain ⟨_, hv1, _⟩ := cell2_vertexEmbeddings hab hbd c hc
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [c.face_val, hc, hv1, he]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hxb, h⟩ ↦ h.elim Or.inl fun h' ↦ Or.inr (h'.resolve_left hxb),
    fun hx ↦ ⟨?_, hx.elim Or.inl (Or.inr ∘ Or.inr)⟩⟩
  rcases hx with rfl | rfl
  · exact hab.ne
  · exact hbd.ne'

private lemma cell2_face_two {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b d : ι} (hab : a < b) (hbd : b < d)
    (c : AbstractSimplicialComplex.RealizationCell K 2) (hc : c.1.1 = {a, b, d})
    (e : AbstractSimplicialComplex.RealizationCell K 1) (he : e.1.1 = {a, b}) :
    c.face 2 = e := by
  obtain ⟨_, _, hv2⟩ := cell2_vertexEmbeddings hab hbd c hc
  apply AbstractSimplicialComplex.RealizationCell.ext
  rw [c.face_val, hc, hv2, he]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hxd, h⟩ ↦ h.elim Or.inl fun h' ↦ Or.inr (h'.resolve_right hxd),
    fun hx ↦ ⟨?_, hx.elim Or.inl (Or.inr ∘ Or.inl)⟩⟩
  rcases hx with rfl | rfl
  · exact (hab.trans hbd).ne
  · exact hbd.ne

/-- Positive witness on `Fin 4` ($K_4$ collapsing to the diamond graph): in
`⊤ : SimpleGraph (Fin 4)`, the edge `s(0, 1)` is dominated by both `2` and `3`,
`(⊤.deleteEdges {s(0, 1)}).cliqueComplex` collapses from `⊤.cliqueComplex`, and the inclusion
induces singular homology isomorphisms. -/
theorem isEdgeDominatedBy_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsEdgeDominatedBy 0 1 2 ∧
      (⊤ : SimpleGraph (Fin 4)).IsEdgeDominatedBy 0 1 3 ∧
      PreAbstractSimplicialComplex.CollapsesTo
        (⊤ : SimpleGraph (Fin 4)).cliqueComplex.toPreAbstractSimplicialComplex
        (SimpleGraph.cliqueComplex
          ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)})).toPreAbstractSimplicialComplex ∧
      (∀ p : ℕ, IsIso (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) p).obj
          (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap
            (cliqueComplex_mono ((⊤ : SimpleGraph (Fin 4)).deleteEdges_le {s(0, 1)})),
          AbstractSimplicialComplex.continuous_realizationMap _⟩))) := by
  have h2 : (⊤ : SimpleGraph (Fin 4)).IsEdgeDominatedBy 0 1 2 := by
    rw [isEdgeDominatedBy_iff_adj_subset_closedNeighborSet]
    refine ⟨by decide, by decide, by decide, fun w _ ↦ ?_⟩
    rw [closedNeighborSet_top]; exact Set.mem_univ w
  have h3 : (⊤ : SimpleGraph (Fin 4)).IsEdgeDominatedBy 0 1 3 := by
    rw [isEdgeDominatedBy_iff_adj_subset_closedNeighborSet]
    refine ⟨by decide, by decide, by decide, fun w _ ↦ ?_⟩
    rw [closedNeighborSet_top]; exact Set.mem_univ w
  refine ⟨h2, h3, h2.collapsesTo_deleteEdges_cliqueComplex_of_finite, fun p ↦ ?_⟩
  exact h2.isIso_singularHomology_map_deleteEdges (Set.toFinite _) (ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ ℤ) p

/-- Positive witness on the 4-vertex diamond graph `D = K₄ \ {s(2, 3)}` on `Fin 4`: the boundary
edge `s(0, 2)` is dominated by `1`, `(D.deleteEdges {s(0, 2)}).cliqueComplex` collapses from
`D.cliqueComplex`, and the inclusion induces an isomorphism on singular homology and ordered
simplicial homology. -/
theorem isEdgeDominatedBy_diamond_fin_four :
    let D : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}
    D.IsEdgeDominatedBy 0 2 1 ∧
      PreAbstractSimplicialComplex.CollapsesTo D.cliqueComplex.toPreAbstractSimplicialComplex
        (D.deleteEdges {s(0, 2)}).cliqueComplex.toPreAbstractSimplicialComplex ∧
      (∀ p : ℕ, IsIso (((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) p).obj
          (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap
            (cliqueComplex_mono (D.deleteEdges_le {s(0, 2)})),
          AbstractSimplicialComplex.continuous_realizationMap _⟩))) ∧
      (∀ p : ℕ, IsIso (HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap ℤ
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (cliqueComplex_mono (D.deleteEdges_le {s(0, 2)})))) p)) := by
  intro D
  have hdom : D.IsEdgeDominatedBy 0 2 1 := by
    rw [isEdgeDominatedBy_iff_adj_subset_closedNeighborSet]
    refine ⟨by simp [D], by simp [D], by simp [D], fun w hw ↦ ?_⟩
    fin_cases w
    · exact False.elim (D.loopless.irrefl 0 hw.1)
    · exact Or.inl rfl
    · exact False.elim (D.loopless.irrefl 2 hw.2)
    · exfalso; have h := hw.2; simp [D] at h
  exact ⟨hdom, hdom.collapsesTo_deleteEdges_cliqueComplex_of_finite,
    fun p ↦ hdom.isIso_singularHomology_map_deleteEdges (Set.toFinite _) (ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ ℤ) p,
    fun p ↦ hdom.isIso_homologyMap_orderedSimplicialChainComplexMap_deleteEdges
      (Set.toFinite _) ℤ p⟩

/-- Alias showcasing singular homology isomorphism under dominated-edge deletion on the 4-vertex
diamond graph for arbitrary categorical coefficients `R : C`. -/
theorem isIso_singularHomology_map_deleteEdges_diamond_fin_four
    (C : Type v') [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C]
    [CategoryWithHomology C] (R : C) (p : ℕ) :
    let D : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}
    IsIso (((AlgebraicTopology.singularHomologyFunctor.{0} C p).obj R).map
      (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap
          (cliqueComplex_mono (D.deleteEdges_le {s(0, 2)})),
        AbstractSimplicialComplex.continuous_realizationMap _⟩)) := by
  intro D
  exact (isEdgeDominatedBy_diamond_fin_four.1).isIso_singularHomology_map_deleteEdges
    (Set.toFinite _) C R p

/-- Negative witness on the 4-vertex diamond graph `D = K₄ \ {s(2, 3)}`: the shared chord
`s(0, 1)` is NOT edge-dominated, and deleting `s(0, 1)` destroys the 2-simplices filling the
4-cycle `[1, 2] - [0, 2] - [1, 3] + [0, 3]` so it ceases to be a `1`-boundary. -/
theorem not_isEdgeDominated_diamond_chord_fin_four :
    let D : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}
    ¬ D.IsEdgeDominated 0 1 ∧
      (∃ z ∈ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := D.cliqueComplex) ℤ 1),
        z ≠ 0) ∧
      (∀ z ∈ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary
        (K := (D.deleteEdges {s(0, 1)}).cliqueComplex) ℤ 1), z = 0) := by
  intro D
  have hnot : ¬ D.IsEdgeDominated 0 1 := by
    rintro ⟨v, hv⟩
    rw [isEdgeDominatedBy_iff_adj_subset_closedNeighborSet] at hv
    rcases hv with ⟨_, hva, hvb, hsub⟩
    fin_cases v
    · exact D.loopless.irrefl 0 hva
    · exact D.loopless.irrefl 1 hvb
    · have h3 : (3 : Fin 4) ∈ D.edgeNeighborSet 0 1 := by simp [D]
      have hc := hsub h3
      simp [D, mem_closedNeighborSet] at hc
    · have h2 : (2 : Fin 4) ∈ D.edgeNeighborSet 0 1 := by simp [D]
      have hc := hsub h2
      simp [D, mem_closedNeighborSet] at hc
  have h012 : ({0, 1, 2} : Finset (Fin 4)) ∈ D.cliqueComplex := by
    rw [mem_cliqueComplex_iff]
    refine ⟨by simp, fun x hx y hy hne ↦ ?_⟩
    dsimp only [D]
    rw [deleteEdges_adj, Set.mem_singleton_iff, top_adj]
    fin_cases x <;> fin_cases y <;> revert hx hy hne <;> decide
  have h013 : ({0, 1, 3} : Finset (Fin 4)) ∈ D.cliqueComplex := by
    rw [mem_cliqueComplex_iff]
    refine ⟨by simp, fun x hx y hy hne ↦ ?_⟩
    dsimp only [D]
    rw [deleteEdges_adj, Set.mem_singleton_iff, top_adj]
    fin_cases x <;> fin_cases y <;> revert hx hy hne <;> decide
  let c012 : AbstractSimplicialComplex.RealizationCell D.cliqueComplex 2 :=
    ⟨⟨{0, 1, 2}, h012⟩, by dsimp only; decide⟩
  let c013 : AbstractSimplicialComplex.RealizationCell D.cliqueComplex 2 :=
    ⟨⟨{0, 1, 3}, h013⟩, by dsimp only; decide⟩
  let c12 : AbstractSimplicialComplex.RealizationCell D.cliqueComplex 1 :=
    ⟨⟨{1, 2}, (D.cliqueComplex.isRelLowerSet_faces h012).2 (by decide) (by decide)⟩,
      by dsimp only; decide⟩
  have hbne : TauCeti.OrderedSimplicialChain.boundary ℤ 1
      (Finsupp.single c012 (1 : ℤ) - Finsupp.single c013 1) ≠ 0 := by
    intro heq
    have hcoeff := congrArg (fun f ↦ f c12) heq
    have hf0 : c012.face 0 = c12 :=
      cell2_face_zero (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) c012 rfl c12 rfl
    have h013_ne : ∀ j : Fin 3, c013.face j ≠ c12 := fun j h ↦ by
      have hsub : ({1, 2} : Finset (Fin 4)) ⊆ {0, 1, 3} := by
        change c12.1.1 ⊆ c013.1.1
        rw [← h, c013.face_val]
        exact Finset.erase_subset _ _
      revert hsub; decide
    have h012_ne : ∀ j : Fin 3, j ≠ 0 → c012.face j ≠ c12 := fun j hj h ↦ by
      have hj' : j = 1 ∨ j = 2 := by
        fin_cases j
        · exact (hj rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hj' with rfl | rfl
      · have h13 : (c012.face 1).1.1 = {0, 2} := congrArg (fun x ↦ x.1.1)
          (cell2_face_one (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) c012 rfl
            ⟨⟨{0, 2}, (D.cliqueComplex.isRelLowerSet_faces h012).2 (by decide) (by decide)⟩,
              by dsimp only; decide⟩ rfl)
        have hmem : (1 : Fin 4) ∈ ({0, 2} : Finset (Fin 4)) := by
          rw [← h13, h]; change (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)); decide
        revert hmem; decide
      · have h01 : (c012.face 2).1.1 = {0, 1} := congrArg (fun x ↦ x.1.1)
          (cell2_face_two (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) c012 rfl
            ⟨⟨{0, 1}, (D.cliqueComplex.isRelLowerSet_faces h012).2 (by decide) (by decide)⟩,
              by dsimp only; decide⟩ rfl)
        have hmem : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by
          rw [← h01, h]; change (2 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)); decide
        revert hmem; decide
    rw [map_sub, TauCeti.OrderedSimplicialChain.boundary_single,
      TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.sub_apply,
      Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single 0, Finset.sum_eq_zero] at hcoeff
    · simp [hf0] at hcoeff
    · intro j _; simp [h013_ne j]
    · intro j _ hj; simp [h012_ne j hj]
    · simp
  refine ⟨hnot, ⟨_, ⟨_, rfl⟩, hbne⟩, fun z hz ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hz
  have hempty : IsEmpty (AbstractSimplicialComplex.RealizationCell
      (D.deleteEdges {s(0, 1)}).cliqueComplex 2) := ⟨fun c ↦ by
    have hcl := (mem_cliqueComplex_iff.mp c.1.2).2
    have h01 : ¬ ((0 : Fin 4) ∈ c.1.1 ∧ (1 : Fin 4) ∈ c.1.1) := fun ⟨h0, h1⟩ ↦ by
      have hadj := hcl h0 h1 (by decide)
      simp [D] at hadj
    have h23 : ¬ ((2 : Fin 4) ∈ c.1.1 ∧ (3 : Fin 4) ∈ c.1.1) := fun ⟨h2, h3⟩ ↦ by
      have hadj := hcl h2 h3 (by decide)
      simp [D] at hadj
    have hsub : c.1.1 ⊆ (if (0 : Fin 4) ∈ c.1.1 then ({0} : Finset (Fin 4)) else {1}) ∪
        (if (2 : Fin 4) ∈ c.1.1 then {2} else {3}) := by
      intro w hw
      fin_cases w
      · have h0 : (0 : Fin 4) ∈ c.1.1 := hw; simp [h0]
      · have h0n : (0 : Fin 4) ∉ c.1.1 := fun h0 ↦ h01 ⟨h0, hw⟩
        simp [h0n]
      · have h2 : (2 : Fin 4) ∈ c.1.1 := hw; simp [h2]
      · have h2n : (2 : Fin 4) ∉ c.1.1 := fun h2 ↦ h23 ⟨h2, hw⟩
        simp [h2n]
    have hc2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc3 := c.2
    split_ifs at hc2 <;> simp only [Finset.card_singleton] at hc2 <;> omega⟩
  have hy0 : y = 0 := Finsupp.ext fun c ↦ hempty.elim c
  rw [hy0, map_zero]

/-- Negative witness on `Fin 4`: no edge of `SimpleGraph.cycleGraph 4` is edge-dominated,
showing sharpness of the edge-domination hypothesis. -/
theorem not_isEdgeDominated_cycleGraph_four (a b : Fin 4) :
    ¬ (cycleGraph 4).IsEdgeDominated a b := by
  rintro ⟨v, hv⟩
  rw [isEdgeDominatedBy_iff_adj_subset_closedNeighborSet] at hv
  rcases hv with ⟨hab, hva, hvb, _⟩
  fin_cases a <;> fin_cases b <;> fin_cases v <;> revert hab hva hvb <;> decide

/-- Explicit `Finsupp` `1`-cycle witness on `(cycleGraph 4).cliqueComplex`: the cycle
`[0, 1] + [1, 2] + [2, 3] - [0, 3]` is nonzero and lies in the kernel of `boundary ℤ 0`, yet does
not lie in the range of `boundary ℤ 1` (since `(cycleGraph 4).cliqueComplex` has no `2`-cells). -/
theorem exists_nonbounding_orderedSimplicialCycle_cycleGraph_four :
    ∃ z : TauCeti.OrderedSimplicialChain (cycleGraph 4).cliqueComplex ℤ 1,
      z ≠ 0 ∧
      TauCeti.OrderedSimplicialChain.boundary ℤ 0 z = 0 ∧
      z ∉ LinearMap.range
        (TauCeti.OrderedSimplicialChain.boundary (K := (cycleGraph 4).cliqueComplex) ℤ 1) := by
  have hmem01 : ({0, 1} : Finset (Fin 4)) ∈ (cycleGraph 4).cliqueComplex := by
    rw [mem_cliqueComplex_iff]
    refine ⟨by simp, fun x hx y hy hne ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> revert hx hy hne <;> decide
  have hmem12 : ({1, 2} : Finset (Fin 4)) ∈ (cycleGraph 4).cliqueComplex := by
    rw [mem_cliqueComplex_iff]
    refine ⟨by simp, fun x hx y hy hne ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> revert hx hy hne <;> decide
  have hmem23 : ({2, 3} : Finset (Fin 4)) ∈ (cycleGraph 4).cliqueComplex := by
    rw [mem_cliqueComplex_iff]
    refine ⟨by simp, fun x hx y hy hne ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> revert hx hy hne <;> decide
  have hmem03 : ({0, 3} : Finset (Fin 4)) ∈ (cycleGraph 4).cliqueComplex := by
    rw [mem_cliqueComplex_iff]
    refine ⟨by simp, fun x hx y hy hne ↦ ?_⟩
    fin_cases x <;> fin_cases y <;> revert hx hy hne <;> decide
  let c01 : AbstractSimplicialComplex.RealizationCell (cycleGraph 4).cliqueComplex 1 :=
    ⟨⟨{0, 1}, hmem01⟩, by dsimp only; decide⟩
  let c12 : AbstractSimplicialComplex.RealizationCell (cycleGraph 4).cliqueComplex 1 :=
    ⟨⟨{1, 2}, hmem12⟩, by dsimp only; decide⟩
  let c23 : AbstractSimplicialComplex.RealizationCell (cycleGraph 4).cliqueComplex 1 :=
    ⟨⟨{2, 3}, hmem23⟩, by dsimp only; decide⟩
  let c03 : AbstractSimplicialComplex.RealizationCell (cycleGraph 4).cliqueComplex 1 :=
    ⟨⟨{0, 3}, hmem03⟩, by dsimp only; decide⟩
  let z : TauCeti.OrderedSimplicialChain (cycleGraph 4).cliqueComplex ℤ 1 :=
    Finsupp.single c01 1 + Finsupp.single c12 1 + Finsupp.single c23 1 - Finsupp.single c03 1
  have hne01_12 : c01 ≠ c12 := fun h ↦ by
    have : ({0, 1} : Finset (Fin 4)) = {1, 2} := congrArg (fun c ↦ c.1.1) h
    revert this; decide
  have hne01_23 : c01 ≠ c23 := fun h ↦ by
    have : ({0, 1} : Finset (Fin 4)) = {2, 3} := congrArg (fun c ↦ c.1.1) h
    revert this; decide
  have hne01_03 : c01 ≠ c03 := fun h ↦ by
    have : ({0, 1} : Finset (Fin 4)) = {0, 3} := congrArg (fun c ↦ c.1.1) h
    revert this; decide
  have hz_eval : z c01 = 1 := by
    simp only [z, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne01_12, Finsupp.single_eq_of_ne hne01_23,
      Finsupp.single_eq_of_ne hne01_03]
    omega
  refine ⟨z, ?_, ?_, ?_⟩
  · intro hz0
    have h0 : z c01 = 0 := by rw [hz0]; rfl
    omega
  · simp only [z, map_sub, map_add,
      boundary_cell1_eq (by decide : (0 : Fin 4) < 1) c01 rfl,
      boundary_cell1_eq (by decide : (1 : Fin 4) < 2) c12 rfl,
      boundary_cell1_eq (by decide : (2 : Fin 4) < 3) c23 rfl,
      boundary_cell1_eq (by decide : (0 : Fin 4) < 3) c03 rfl]
    abel
  · rintro ⟨y, hy⟩
    have hempty : IsEmpty (AbstractSimplicialComplex.RealizationCell
        (cycleGraph 4).cliqueComplex 2) := ⟨fun c ↦ by
      have hle := card_le_two_of_mem_cliqueComplex_cycleGraph_four c.1.2
      have h3 := c.2
      omega⟩
    have hy0 : y = 0 := Finsupp.ext fun c ↦ hempty.elim c
    rw [hy0, map_zero] at hy
    have h0 : z c01 = 0 := by rw [← hy]; rfl
    omega

end Witnesses

end SimpleGraph
