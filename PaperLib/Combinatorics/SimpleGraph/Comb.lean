module

public import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Wedge
public import PaperLib.Combinatorics.SimpleGraph.OneComplex.FundamentalGroup
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing

/-!
# Combs Over Subgraphs, Tooth Decompositions, and Wedge Comb Theorems

This module develops combs over connected subgraphs of simple graphs (extending Friedman 1993),
tooth decompositions and constant extensions, tree-comb and fundamental-group comb theorems, and
comb-over-base / single-tooth isomorphism bridges to canonical graph wedges
(`PaperLib.SimpleGraph.wedge` and `PaperLib.SimpleGraph.multiWedge`):

1. **Deleting subgraph edges (`SimpleGraph.deleteSubgraphEdges`)**: removes all edges of a subgraph
   `G : G'.Subgraph` from `G'` while preserving `V`, showing that every vertex of a connected graph
   `G'` is reachable in `G'.deleteSubgraphEdges G` from some vertex of a nonempty subgraph `G`.
2. **Combs over subgraphs (`SimpleGraph.IsCombOver`)**: defines a comb over `G : G'.Subgraph` by
   connectivity of `G'` and `G` together with bijectivity of `G.verts → (G'.deleteSubgraphEdges
   G).ConnectedComponent`, characterizes finite combs by component cardinality and injectivity,
   defines tooth projection `IsCombOver.proj`, tooth vertex sets `combToothVerts`, induced tooth
   graphs `combTooth`, tooth boundary finsets `combToothBoundary`, exact edge partition, degree
   preservation on teeth, and constant extension `IsCombOver.constExtend`.
3. **Tree-comb and leaf-count theorems**: proves that every connected subgraph of a tree yields a
   comb whose teeth are all trees (`IsTree.isCombOver`, `IsTree.isTree_combTooth`), and establishes
   leaf existence and singleton-tooth criteria on tree teeth.
4. **Fundamental-group comb theorem**: constructs the canonical continuous inclusion
   `Subgraph.oneComplexIncl : G.coe.OneComplex → G'.OneComplex` and its induced fundamental group
   homomorphism `Subgraph.oneComplexInclFundamentalGroupHom`, and proves that an isomorphism
   between the fundamental groups of `G.coe.OneComplex` and `G'.OneComplex` (in particular,
   bijectivity of the inclusion-induced homomorphism) forces `G'` to be a comb over `G` with all
   teeth trees.
5. **Wedge comb theorems, $r$-fold wedge powers, and single-tooth comb isomorphism**: equips
   `PaperLib.SimpleGraph.wedge` and `PaperLib.SimpleGraph.multiWedge` with finiteness,
   decidability, swap symmetry,
   and comb-over-summand structure (`SimpleGraph.wedge_isCombOver_inl`), specializes `multiWedge`
   to homogeneous $r$-fold wedge powers `SimpleGraph.wedgePower` with branch permutations and
   sub-power comb embeddings (`SimpleGraph.wedgePower_isCombOver_sub`), and proves the single-tooth
   comb isomorphism `SimpleGraph.combSingleToothIsoWedge`.
6. **Concrete `[Nontrivial]` witnesses**: `pathGraph 4` is a comb over its middle `K₂` edge
   subgraph, while `⊤ : SimpleGraph (Fin 3)` (`K₃`) is not a comb over a `K₂` edge subgraph.

## Main declarations

* `SimpleGraph.deleteSubgraphEdges`, `SimpleGraph.deleteSubgraphEdges_le`,
  `SimpleGraph.reachable_deleteSubgraphEdges_of_connected`
* `SimpleGraph.IsCombOver`, `SimpleGraph.isCombOver_iff_injective`,
  `SimpleGraph.isCombOver_iff_card_connectedComponent_eq`, `SimpleGraph.IsCombOver.proj`,
  `SimpleGraph.combToothVerts`, `SimpleGraph.combTooth`, `SimpleGraph.combToothVertsFinset`,
  `SimpleGraph.combToothBoundary`, `SimpleGraph.IsCombOver.adj_iff_subgraph_or_tooth`,
  `SimpleGraph.IsCombOver.degree_combTooth_of_ne`,
  `SimpleGraph.degree_eq_subgraph_of_combToothVerts_eq_singleton`,
  `SimpleGraph.IsCombOver.constExtend`
* `SimpleGraph.IsTree.isCombOver`, `SimpleGraph.IsTree.isTree_combTooth`,
  `SimpleGraph.IsCombOver.exists_degree_eq_one_in_combTooth`,
  `SimpleGraph.IsCombOver.combToothVerts_eq_singleton_of_isTree_of_boundary_empty`
* `SimpleGraph.Subgraph.oneComplexIncl`, `SimpleGraph.Subgraph.oneComplexInclFundamentalGroupHom`,
  `SimpleGraph.isCombOver_and_isTree_combTooth_of_fundamentalGroup_mulEquiv`,
  `SimpleGraph.isCombOver_and_isTree_combTooth_of_fundamentalGroup_bijective`
* `SimpleGraph.wedgeSwapIso`, `SimpleGraph.wedge_isCombOver_inl`
* `SimpleGraph.wedgePower`, `SimpleGraph.wedgePowerPermIso`, `SimpleGraph.wedgePowerTwoIsoWedge`,
  `SimpleGraph.wedgePowerSubEmb`, `SimpleGraph.wedgePower_isCombOver_sub`,
  `SimpleGraph.combSingleToothIsoWedge`
* `SimpleGraph.isCombOver_pathGraph_four_middle_edge`,
  `SimpleGraph.not_isCombOver_top_fin_three_edge`
-/

public section

namespace SimpleGraph

/-! ### 1. Deleting Subgraph Edges -/

section DeleteSubgraphEdges
variable {V : Type*}

/-- The spanning subgraph obtained from `G'` by deleting all edges of a subgraph `G : G'.Subgraph`.
-/
def deleteSubgraphEdges (G' : SimpleGraph V) (G : G'.Subgraph) : SimpleGraph V where
  Adj u v := G'.Adj u v ∧ ¬ G.Adj u v
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun h ↦ h2 h.symm⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ G'.loopless.irrefl _ h1⟩

theorem deleteSubgraphEdges_def (G' : SimpleGraph V) (G : G'.Subgraph) (u v : V) :
    (G'.deleteSubgraphEdges G).Adj u v ↔ G'.Adj u v ∧ ¬ G.Adj u v := Iff.rfl

@[simp, grind =] theorem deleteSubgraphEdges_adj (G' : SimpleGraph V) (G : G'.Subgraph) (u v : V) :
    (G'.deleteSubgraphEdges G).Adj u v ↔ G'.Adj u v ∧ ¬ G.Adj u v := Iff.rfl

/-- Deleting the edges of `G` yields a subgraph of `G'`. -/
theorem deleteSubgraphEdges_le (G' : SimpleGraph V) (G : G'.Subgraph) :
    G'.deleteSubgraphEdges G ≤ G' := fun _ _ h ↦ h.1

/-- Decidability of adjacency in `G'.deleteSubgraphEdges G`. -/
instance instDecidableRelDeleteSubgraphEdgesAdj (G' : SimpleGraph V) (G : G'.Subgraph)
    [DecidableRel G'.Adj] [DecidableRel G.Adj] :
    DecidableRel (G'.deleteSubgraphEdges G).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G'.Adj u v ∧ ¬ G.Adj u v))

/-- In a connected graph `G'`, every vertex `v` is reachable in `G'.deleteSubgraphEdges G` from
some vertex of any nonempty subgraph `G`. -/
theorem reachable_deleteSubgraphEdges_of_connected {G' : SimpleGraph V} {G : G'.Subgraph}
    (hG' : G'.Connected) (hne : G.verts.Nonempty) (v : V) :
    ∃ x ∈ G.verts, (G'.deleteSubgraphEdges G).Reachable x v := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨p⟩ := hG' v x₀
  have haux : ∀ {u w : V} (q : G'.Walk u w), w ∈ G.verts →
      ∃ x ∈ G.verts, (G'.deleteSubgraphEdges G).Reachable x u := by
    intro u w q hw; induction q with
    | nil => exact ⟨_, hw, Reachable.rfl⟩
    | @cons a b c hab _ ih =>
      by_cases hG : G.Adj a b
      · exact ⟨a, hG.fst_mem, Reachable.rfl⟩
      · obtain ⟨x, hx, hreach⟩ := ih hw
        exact ⟨x, hx, hreach.trans (Adj.reachable ⟨hab.symm, fun h ↦ hG h.symm⟩)⟩
  exact haux p hx₀

/-- For connected `G'` and nonempty subgraph `G`, the canonical map from `G.verts` to
`(G'.deleteSubgraphEdges G).ConnectedComponent` is surjective. -/
theorem surjective_connectedComponentMk_deleteSubgraphEdges {G' : SimpleGraph V} {G : G'.Subgraph}
    (hG' : G'.Connected) (hne : G.verts.Nonempty) :
    Function.Surjective
      (fun x : G.verts ↦ (G'.deleteSubgraphEdges G).connectedComponentMk x.1) := fun C ↦ by
  obtain ⟨v, rfl⟩ := C.exists_rep
  obtain ⟨x, hx, hreach⟩ := reachable_deleteSubgraphEdges_of_connected hG' hne v
  exact ⟨⟨x, hx⟩, ConnectedComponent.eq.mpr hreach⟩

end DeleteSubgraphEdges

/-! ### 2. Combs Over Subgraphs, Tooth Decomposition, and Constant Extension -/

section CombOver
variable {V : Type*} {G' : SimpleGraph V} {G : G'.Subgraph}

/-- A simple graph `G'` is a *comb* over a subgraph `G : G'.Subgraph` if both `G'` and `G` are
connected and deleting the edges of `G` from `G'` yields connected components in canonical bijection
with the vertices of `G`. -/
def IsCombOver (G' : SimpleGraph V) (G : G'.Subgraph) : Prop :=
  G'.Connected ∧ G.Connected ∧
    Function.Bijective (fun x : G.verts ↦ (G'.deleteSubgraphEdges G).connectedComponentMk x.1)

theorem isCombOver_def (G' : SimpleGraph V) (G : G'.Subgraph) :
    G'.IsCombOver G ↔
      G'.Connected ∧ G.Connected ∧
        Function.Bijective
          (fun x : G.verts ↦ (G'.deleteSubgraphEdges G).connectedComponentMk x.1) := Iff.rfl

theorem isCombOver_iff :
    G'.IsCombOver G ↔
      G'.Connected ∧ G.Connected ∧
        Function.Bijective
          (fun x : G.verts ↦ (G'.deleteSubgraphEdges G).connectedComponentMk x.1) := Iff.rfl

theorem IsCombOver.connected (h : G'.IsCombOver G) : G'.Connected := h.1

theorem IsCombOver.subgraph_connected (h : G'.IsCombOver G) : G.Connected := h.2.1

theorem IsCombOver.bijective (h : G'.IsCombOver G) :
    Function.Bijective (fun x : G.verts ↦ (G'.deleteSubgraphEdges G).connectedComponentMk x.1) :=
  h.2.2

/-- Given that `G'` and `G` are connected, `G'` is a comb over `G` iff no two distinct vertices of
`G` remain reachable after deleting the edges of `G`. -/
theorem isCombOver_iff_injective (hG' : G'.Connected) (hG : G.Connected) :
    G'.IsCombOver G ↔ ∀ x ∈ G.verts, ∀ y ∈ G.verts,
      (G'.deleteSubgraphEdges G).Reachable x y → x = y := by
  refine ⟨fun h x hx y hy hreach ↦ ?_, fun hinj ↦ ⟨hG', hG, ?_, ?_⟩⟩
  · exact congrArg Subtype.val
      (h.bijective.1 (a₁ := (⟨x, hx⟩ : G.verts)) (a₂ := ⟨y, hy⟩) (ConnectedComponent.eq.mpr hreach))
  · exact fun x y hxy ↦ Subtype.ext (hinj x.1 x.2 y.1 y.2 (ConnectedComponent.eq.mp hxy))
  · exact surjective_connectedComponentMk_deleteSubgraphEdges hG' hG.nonempty

/-- Finite cardinality characterization of combs: for connected `G'` and `G`, `G'` is a comb over
`G` iff `G'.deleteSubgraphEdges G` has exactly `|V(G)|` connected components. -/
theorem isCombOver_iff_card_connectedComponent_eq [Fintype G.verts]
    [Fintype (G'.deleteSubgraphEdges G).ConnectedComponent]
    (hG' : G'.Connected) (hG : G.Connected) :
    G'.IsCombOver G ↔
      Fintype.card (G'.deleteSubgraphEdges G).ConnectedComponent = Fintype.card G.verts := by
  have hsurj := surjective_connectedComponentMk_deleteSubgraphEdges hG' hG.nonempty
  exact ⟨fun h ↦ (Fintype.card_of_bijective h.bijective).symm, fun hcard ↦
    ⟨hG', hG, (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard.symm⟩⟩⟩

/-- The tooth projection `V → G.verts` of a comb `h : G'.IsCombOver G`, sending each vertex `v` to
the unique base vertex `x ∈ G.verts` in its connected component of `G'.deleteSubgraphEdges G`. -/
noncomputable def IsCombOver.proj (h : G'.IsCombOver G) (v : V) : G.verts :=
  (Equiv.ofBijective _ h.bijective).symm ((G'.deleteSubgraphEdges G).connectedComponentMk v)

theorem IsCombOver.proj_def (h : G'.IsCombOver G) (v : V) :
    h.proj v = (Equiv.ofBijective _ h.bijective).symm
      ((G'.deleteSubgraphEdges G).connectedComponentMk v) := by rfl

@[simp, grind =] theorem IsCombOver.proj_of_mem (h : G'.IsCombOver G) {x : V} (hx : x ∈ G.verts) :
    h.proj x = ⟨x, hx⟩ := (Equiv.ofBijective _ h.bijective).symm_apply_apply ⟨x, hx⟩

theorem IsCombOver.reachable_deleteSubgraphEdges_proj (h : G'.IsCombOver G) (v : V) :
    (G'.deleteSubgraphEdges G).Reachable (h.proj v).1 v :=
  ConnectedComponent.eq.mp ((Equiv.ofBijective _ h.bijective).apply_symm_apply
    ((G'.deleteSubgraphEdges G).connectedComponentMk v))

theorem IsCombOver.proj_eq_iff (h : G'.IsCombOver G) (v : V) (x : G.verts) :
    h.proj v = x ↔ (G'.deleteSubgraphEdges G).Reachable x.1 v := by
  refine ⟨fun hv ↦ hv ▸ h.reachable_deleteSubgraphEdges_proj v, fun hreach ↦ ?_⟩
  rw [IsCombOver.proj_def, ← ConnectedComponent.eq.mpr hreach]
  exact (Equiv.ofBijective _ h.bijective).symm_apply_apply x

theorem IsCombOver.proj_eq_of_deleteSubgraphEdges_reachable (h : G'.IsCombOver G) {u v : V}
    (hreach : (G'.deleteSubgraphEdges G).Reachable u v) : h.proj u = h.proj v := by
  rw [IsCombOver.proj_def, IsCombOver.proj_def, ConnectedComponent.eq.mpr hreach]

theorem IsCombOver.proj_eq_of_deleteSubgraphEdges_adj (h : G'.IsCombOver G) {u v : V}
    (hadj : (G'.deleteSubgraphEdges G).Adj u v) : h.proj u = h.proj v :=
  h.proj_eq_of_deleteSubgraphEdges_reachable hadj.reachable

/-- The tooth vertex set attached at `x : V` relative to `G : G'.Subgraph`: all vertices reachable
from `x` in `G'.deleteSubgraphEdges G`. -/
def combToothVerts (G' : SimpleGraph V) (G : G'.Subgraph) (x : V) : Set V :=
  {v : V | (G'.deleteSubgraphEdges G).Reachable x v}

theorem combToothVerts_def (G' : SimpleGraph V) (G : G'.Subgraph) (x : V) :
    G'.combToothVerts G x = {v : V | (G'.deleteSubgraphEdges G).Reachable x v} := by rfl

@[simp, grind =] theorem mem_combToothVerts_iff (G' : SimpleGraph V) (G : G'.Subgraph) {x v : V} :
    v ∈ G'.combToothVerts G x ↔ (G'.deleteSubgraphEdges G).Reachable x v := Iff.rfl

theorem self_mem_combToothVerts (G' : SimpleGraph V) (G : G'.Subgraph) (x : V) :
    x ∈ G'.combToothVerts G x := Reachable.rfl

theorem IsCombOver.mem_combToothVerts_iff_proj_eq (h : G'.IsCombOver G) {x : G.verts} {v : V} :
    v ∈ G'.combToothVerts G x.1 ↔ h.proj v = x := (h.proj_eq_iff v x).symm

theorem IsCombOver.mem_combToothVerts_proj (h : G'.IsCombOver G) (v : V) :
    v ∈ G'.combToothVerts G (h.proj v).1 := h.reachable_deleteSubgraphEdges_proj v

/-- Distinct base vertices of a comb have disjoint teeth. -/
theorem IsCombOver.disjoint_combToothVerts (h : G'.IsCombOver G) {x y : G.verts} (hxy : x ≠ y) :
    Disjoint (G'.combToothVerts G x.1) (G'.combToothVerts G y.1) :=
  Set.disjoint_left.mpr fun _ hx hy ↦
    hxy (((h.mem_combToothVerts_iff_proj_eq.mp hx).symm).trans
      (h.mem_combToothVerts_iff_proj_eq.mp hy))

/-- The teeth of a comb partition the entire vertex set `V`. -/
theorem IsCombOver.iUnion_combToothVerts (h : G'.IsCombOver G) :
    (⋃ x : G.verts, G'.combToothVerts G x.1) = Set.univ := by
  ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨h.proj v, h.mem_combToothVerts_proj v⟩

/-- In a comb, the intersection of a tooth with `G.verts` is the singleton base vertex. -/
theorem IsCombOver.combToothVerts_inter_verts (h : G'.IsCombOver G) (x : G.verts) :
    G'.combToothVerts G x.1 ∩ G.verts = {x.1} := by
  ext v; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv, hvG⟩ ↦ ?_, fun hv ↦ by subst hv; exact ⟨G'.self_mem_combToothVerts G x.1, x.2⟩⟩
  have hproj : h.proj v = x := h.mem_combToothVerts_iff_proj_eq.mp hv
  rw [h.proj_of_mem hvG] at hproj; exact congrArg Subtype.val hproj

/-- The induced tooth subgraph of `G'` attached at vertex `x : V`. -/
def combTooth (G' : SimpleGraph V) (G : G'.Subgraph) (x : V) :
    SimpleGraph (G'.combToothVerts G x) := G'.induce (G'.combToothVerts G x)

theorem combTooth_def (G' : SimpleGraph V) (G : G'.Subgraph) (x : V) :
    G'.combTooth G x = G'.induce (G'.combToothVerts G x) := by rfl

@[simp, grind =] theorem combTooth_adj (G' : SimpleGraph V) (G : G'.Subgraph) (x : V)
    (u v : G'.combToothVerts G x) : (G'.combTooth G x).Adj u v ↔ G'.Adj u.1 v.1 := Iff.rfl

/-- Decidability of adjacency in `G'.combTooth G x`. -/
instance instDecidableRelCombToothAdj (G' : SimpleGraph V) (G : G'.Subgraph) (x : V)
    [DecidableRel G'.Adj] : DecidableRel (G'.combTooth G x).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G'.Adj u.1 v.1))

/-- Every edge of a tooth is disjoint from `G`: adjacency in `G'.combTooth G x` coincides with
adjacency in `G'.deleteSubgraphEdges G`. -/
theorem IsCombOver.combTooth_adj_iff_deleteSubgraphEdges (h : G'.IsCombOver G) {x : G.verts}
    (u v : G'.combToothVerts G x.1) :
    (G'.combTooth G x.1).Adj u v ↔ (G'.deleteSubgraphEdges G).Adj u.1 v.1 := by
  refine ⟨fun huv ↦ ⟨huv, fun hG ↦ ?_⟩, fun hdel ↦ hdel.1⟩
  have hu : u.1 = x.1 :=
    Set.mem_singleton_iff.mp (h.combToothVerts_inter_verts x ▸ ⟨u.2, hG.fst_mem⟩)
  have hv : v.1 = x.1 :=
    Set.mem_singleton_iff.mp (h.combToothVerts_inter_verts x ▸ ⟨v.2, hG.snd_mem⟩)
  exact huv.ne (Subtype.ext (hu.trans hv.symm))

/-- Every tooth `G'.combTooth G x` is connected. -/
theorem combTooth_connected (G' : SimpleGraph V) (G : G'.Subgraph) (x : V) :
    (G'.combTooth G x).Connected := by
  classical
  have hreach : ∀ u : G'.combToothVerts G x,
      (G'.combTooth G x).Reachable ⟨x, G'.self_mem_combToothVerts G x⟩ u := fun u ↦ by
    obtain ⟨w⟩ := (mem_combToothVerts_iff G' G).mp u.2
    exact ⟨(w.mapLe (G'.deleteSubgraphEdges_le G)).induce (G'.combToothVerts G x) fun v hv ↦ by
      rw [Walk.support_mapLe_eq_support] at hv; exact ⟨w.takeUntil v hv⟩⟩
  exact (connected_iff _).mpr ⟨fun u v ↦ (hreach u).symm.trans (hreach v),
    ⟨⟨x, G'.self_mem_combToothVerts G x⟩⟩⟩

/-- Every tooth `G'.combTooth G x` of a comb is connected. -/
theorem IsCombOver.combTooth_connected (_h : G'.IsCombOver G) (x : G.verts) :
    (G'.combTooth G x.1).Connected := G'.combTooth_connected G x.1

/-- **Exact Edge Partition of a Comb**: every edge `G'.Adj u v` belongs either to the base subgraph
`G` or to a single tooth (`h.proj u = h.proj v` and `(G'.deleteSubgraphEdges G).Adj u v`), and the
two cases are mutually exclusive. -/
theorem IsCombOver.adj_iff_subgraph_or_tooth (h : G'.IsCombOver G) {u v : V} :
    G'.Adj u v ↔ G.Adj u v ∨ (h.proj u = h.proj v ∧ (G'.deleteSubgraphEdges G).Adj u v) := by
  refine ⟨fun huv ↦ ?_, fun hdisj ↦ hdisj.elim (fun hG ↦ hG.adj_sub) (fun hT ↦ hT.2.1)⟩
  by_cases hG : G.Adj u v
  · exact Or.inl hG
  · exact Or.inr ⟨h.proj_eq_of_deleteSubgraphEdges_adj ⟨huv, hG⟩, ⟨huv, hG⟩⟩

/-- Base edges of a comb connect vertices in distinct teeth. -/
theorem IsCombOver.proj_ne_of_subgraph_adj (h : G'.IsCombOver G) {u v : V} (hG : G.Adj u v) :
    h.proj u ≠ h.proj v := by
  rw [h.proj_of_mem hG.fst_mem, h.proj_of_mem hG.snd_mem]
  exact fun heq ↦ hG.ne (congrArg Subtype.val heq)

/-- If `u` and `v` lie in the same tooth (`h.proj u = h.proj v`), then `¬ G.Adj u v`. -/
theorem IsCombOver.not_subgraph_adj_of_proj_eq (h : G'.IsCombOver G) {u v : V}
    (hp : h.proj u = h.proj v) : ¬ G.Adj u v := fun hG ↦ h.proj_ne_of_subgraph_adj hG hp

/-- Finite vertex set of the tooth attached at `x`. -/
noncomputable def combToothVertsFinset [Fintype V] (G' : SimpleGraph V) (G : G'.Subgraph) (x : V) :
    Finset V := by classical exact Finset.univ.filter (fun v ↦ v ∈ G'.combToothVerts G x)

theorem combToothVertsFinset_def [Fintype V] (G' : SimpleGraph V) (G : G'.Subgraph) (x : V)
    [DecidablePred (· ∈ G'.combToothVerts G x)] :
    G'.combToothVertsFinset G x = Finset.univ.filter (fun v ↦ v ∈ G'.combToothVerts G x) := by
  ext v; simp [combToothVertsFinset]

@[simp, grind =] theorem mem_combToothVertsFinset_iff [Fintype V] (G' : SimpleGraph V)
    (G : G'.Subgraph) {x v : V} : v ∈ G'.combToothVertsFinset G x ↔ v ∈ G'.combToothVerts G x := by
  classical simp [combToothVertsFinset]

/-- The portion of a boundary finset `B' : Finset V` lying in the tooth attached at `x`. -/
noncomputable def combToothBoundary (G' : SimpleGraph V) (G : G'.Subgraph)
    (B' : Finset V) (x : V) : Finset V := by
  classical exact B'.filter (fun v ↦ v ∈ G'.combToothVerts G x)

theorem combToothBoundary_def (G' : SimpleGraph V) (G : G'.Subgraph) (B' : Finset V)
    (x : V) [DecidablePred (· ∈ G'.combToothVerts G x)] :
    G'.combToothBoundary G B' x = B'.filter (fun v ↦ v ∈ G'.combToothVerts G x) := by
  ext v; simp [combToothBoundary]

@[simp, grind =] theorem mem_combToothBoundary_iff (G' : SimpleGraph V)
    (G : G'.Subgraph) (B' : Finset V) {x v : V} :
    v ∈ G'.combToothBoundary G B' x ↔ v ∈ B' ∧ v ∈ G'.combToothVerts G x := by
  classical simp [combToothBoundary]

/-- Tooth boundaries at distinct base vertices of a comb are pairwise disjoint. -/
theorem IsCombOver.pairwiseDisjoint_combToothBoundary (h : G'.IsCombOver G)
    (B' : Finset V) (s : Set G.verts) :
    s.PairwiseDisjoint (fun x : G.verts ↦ G'.combToothBoundary G B' x.1) := fun _ _ _ _ hxy ↦
  Finset.disjoint_left.mpr fun _ hvx hvy ↦ Set.disjoint_left.mp (h.disjoint_combToothVerts hxy)
    ((mem_combToothBoundary_iff G' G B').mp hvx).2 ((mem_combToothBoundary_iff G' G B').mp hvy).2

/-- The tooth boundaries of a comb partition `B'`. -/
theorem IsCombOver.biUnion_combToothBoundary_eq [Fintype G.verts] [DecidableEq V]
    (h : G'.IsCombOver G) (B' : Finset V) :
    Finset.univ.biUnion (fun x : G.verts ↦ G'.combToothBoundary G B' x.1) = B' := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_combToothBoundary_iff]
  exact ⟨fun ⟨_, hvB, _⟩ ↦ hvB, fun hvB ↦ ⟨h.proj v, hvB, h.mem_combToothVerts_proj v⟩⟩

/-- Every `G'`-neighbor of a non-base tooth vertex `v ∈ combToothVerts G x` (`v ≠ x`) remains in
the same tooth `combToothVerts G x`. -/
theorem IsCombOver.neighbor_mem_combToothVerts_of_ne (h : G'.IsCombOver G) {x : G.verts} {v w : V}
    (hv : v ∈ G'.combToothVerts G x.1) (hvx : v ≠ x.1) (hvw : G'.Adj v w) :
    w ∈ G'.combToothVerts G x.1 := by
  have hv_notG : v ∉ G.verts := fun hvG ↦
    hvx (Set.mem_singleton_iff.mp (h.combToothVerts_inter_verts x ▸ ⟨hv, hvG⟩))
  exact ((mem_combToothVerts_iff G' G).mp hv).trans
    (Adj.reachable (G := G'.deleteSubgraphEdges G) ⟨hvw, fun hG ↦ hv_notG hG.fst_mem⟩)

/-- Non-base vertices of a tooth have identical degree in `G'` and in `G'.combTooth G x`. -/
theorem IsCombOver.degree_combTooth_of_ne [Fintype V] [DecidableRel G'.Adj]
    (h : G'.IsCombOver G) {x : G.verts} [Fintype (G'.combToothVerts G x.1)]
    {v : V} (hv : v ∈ G'.combToothVerts G x.1) (hvx : v ≠ x.1) :
    G'.degree v = (G'.combTooth G x.1).degree ⟨v, hv⟩ := by
  classical
  have hsub : G'.neighborSet v ⊆ G'.combToothVerts G x.1 :=
    fun _ hw ↦ h.neighbor_mem_combToothVerts_of_ne hv hvx hw
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  exact Fintype.card_congr
    ⟨fun w ↦ ⟨⟨w.1, hsub w.2⟩, w.2⟩, fun w ↦ ⟨w.1.1, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- If the tooth at `x ∈ G.verts` is trivial (`combToothVerts G x = {x}`), then `x` has the same
degree in `G'` and in `G.coe`. -/
theorem degree_eq_subgraph_of_combToothVerts_eq_singleton [Fintype V]
    [DecidableRel G'.Adj] {x : G.verts} [Fintype (G.coe.neighborSet x)]
    (htriv : G'.combToothVerts G x.1 = {x.1}) : G'.degree x.1 = G.coe.degree x := by
  classical
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun w ↦
        have hG : G.Adj x.1 w.1 := by
          by_contra hnotG
          have hwmem : w.1 ∈ G'.combToothVerts G x.1 :=
            Adj.reachable (G := G'.deleteSubgraphEdges G) ⟨w.2, hnotG⟩
          rw [htriv] at hwmem; exact w.2.ne (Set.mem_singleton_iff.mp hwmem).symm
        ⟨⟨w.1, hG.snd_mem⟩, hG⟩
      invFun := fun y ↦ ⟨y.1.1, y.2.adj_sub⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Constant extension of a function `f : G.verts → ℝ` to `V` along the tooth projection `h.proj`.
-/
noncomputable def IsCombOver.constExtend (h : G'.IsCombOver G) (f : G.verts → ℝ) (v : V) : ℝ :=
  f (h.proj v)

theorem IsCombOver.constExtend_def (h : G'.IsCombOver G) (f : G.verts → ℝ) (v : V) :
    h.constExtend f v = f (h.proj v) := by rfl

@[simp, grind =] theorem IsCombOver.constExtend_of_mem (h : G'.IsCombOver G) (f : G.verts → ℝ)
    {x : V} (hx : x ∈ G.verts) : h.constExtend f x = f ⟨x, hx⟩ := by
  rw [constExtend_def, h.proj_of_mem hx]

theorem IsCombOver.constExtend_eq_of_mem_combToothVerts (h : G'.IsCombOver G) (f : G.verts → ℝ)
    {x : G.verts} {v : V} (hv : v ∈ G'.combToothVerts G x.1) : h.constExtend f v = f x := by
  rw [constExtend_def, h.mem_combToothVerts_iff_proj_eq.mp hv]

@[simp] theorem IsCombOver.constExtend_add (h : G'.IsCombOver G) (f g : G.verts → ℝ) (v : V) :
    h.constExtend (f + g) v = h.constExtend f v + h.constExtend g v := by rfl

@[simp] theorem IsCombOver.constExtend_smul (h : G'.IsCombOver G) (c : ℝ) (f : G.verts → ℝ)
    (v : V) : h.constExtend (c • f) v = c * h.constExtend f v := by rfl

@[simp] theorem IsCombOver.constExtend_const (h : G'.IsCombOver G) (c : ℝ) (v : V) :
    h.constExtend (fun _ ↦ c) v = c := by rfl

/-- Constant extension takes identical values on endpoints of every non-subgraph edge of `G'`. -/
theorem IsCombOver.constExtend_adj_eq_of_not_adj (h : G'.IsCombOver G) (f : G.verts → ℝ)
    {u v : V} (huv : G'.Adj u v) (hnotG : ¬ G.Adj u v) :
    h.constExtend f u = h.constExtend f v := by
  rw [constExtend_def, constExtend_def, h.proj_eq_of_deleteSubgraphEdges_adj ⟨huv, hnotG⟩]

end CombOver

/-! ### 3. Tree-Comb and Leaf-Count Theorems -/

section TreeComb
variable {V : Type*} {G' : SimpleGraph V} {G : G'.Subgraph}

private theorem first_edge_mem_edges {H : SimpleGraph V} {u v : V} (p : H.Walk u v)
    (hne : ¬ p.Nil) : s(u, p.snd) ∈ p.edges := by
  have hcons : Walk.cons (p.adj_snd hne) p.tail = p := Walk.cons_tail_eq p hne
  have hmem : s(u, p.snd) ∈ (Walk.cons (p.adj_snd hne) p.tail).edges := by
    simp only [Walk.edges_cons, List.mem_cons, true_or]
  rwa [hcons] at hmem

/-- Every connected subgraph `G` of a tree `G'` makes `G'` a comb over `G`. -/
theorem IsTree.isCombOver (hT : G'.IsTree) (hG : G.Connected) : G'.IsCombOver G := by
  classical
  rw [isCombOver_iff_injective hT.connected hG]
  intro x hx y hy ⟨w₁⟩
  obtain ⟨w₂⟩ := hG ⟨x, hx⟩ ⟨y, hy⟩
  let p₁ : G'.Path x y := (w₁.mapLe (G'.deleteSubgraphEdges_le G)).toPath
  let p₂ : G'.Path x y := (w₂.map G.hom).toPath
  have hp : p₁ = p₂ := (hT.isAcyclic.subsingleton_path x y).elim p₁ p₂
  by_contra hxy
  have hedge₁ : s(x, p₁.1.snd) ∈ p₁.1.edges := first_edge_mem_edges p₁.1 (Walk.not_nil_of_ne hxy)
  have hsub₁ : s(x, p₁.1.snd) ∈ w₁.edges := by
    rw [← Walk.edges_mapLe_eq_edges (G'.deleteSubgraphEdges_le G) w₁]
    exact Walk.edges_toPath_subset_edges _ hedge₁
  have hnotG : ¬ G.Adj x p₁.1.snd :=
    ((G'.deleteSubgraphEdges_adj G x p₁.1.snd).mp (w₁.edges_subset_edgeSet hsub₁)).2
  have hedge₂ : s(x, p₁.1.snd) ∈ (w₂.map G.hom).edges :=
    Walk.edges_toPath_subset_edges (w₂.map G.hom) (hp ▸ hedge₁)
  rw [Walk.edges_map] at hedge₂
  obtain ⟨e, he, hmap⟩ := List.mem_map.mp hedge₂
  have hmemG : s(x, p₁.1.snd) ∈ G.edgeSet := by
    rw [← hmap]
    exact (Subgraph.image_coe_edgeSet_coe G) ▸ Set.mem_image_of_mem _ (w₂.edges_subset_edgeSet he)
  exact hnotG hmemG

/-- In a tree `G'`, every tooth over a connected subgraph `G` is itself a tree. -/
theorem IsTree.isTree_combTooth (hT : G'.IsTree) (hG : G.Connected) (x : G.verts) :
    (G'.combTooth G x.1).IsTree :=
  ⟨(hT.isCombOver hG).combTooth_connected x, hT.isAcyclic.induce (G'.combToothVerts G x.1)⟩

private theorem combToothVerts_eq_singleton_of_card_le_one {x : V}
    [Fintype (G'.combToothVerts G x)] (hle : Fintype.card (G'.combToothVerts G x) ≤ 1) :
    G'.combToothVerts G x = {x} := by
  ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ hv ▸ G'.self_mem_combToothVerts G x⟩
  have := Fintype.card_le_one_iff_subsingleton.mp hle
  exact Set.mem_singleton_iff.mpr (congrArg Subtype.val
    (Subsingleton.elim (⟨v, hv⟩ : G'.combToothVerts G x) ⟨x, G'.self_mem_combToothVerts G x⟩))

/-- In a finite comb `h : G'.IsCombOver G`, if the tooth at a degree-1 base vertex `x ∈ G.verts`
is a tree, then the tooth contains at least one leaf of `G'`. -/
theorem IsCombOver.exists_degree_eq_one_in_combTooth [Fintype V] [DecidableRel G'.Adj]
    (h : G'.IsCombOver G) {x : G.verts} [Fintype (G.coe.neighborSet x)]
    (hTx : (G'.combTooth G x.1).IsTree) (hxdeg : G.coe.degree x = 1) :
    ∃ y ∈ G'.combToothVerts G x.1, G'.degree y = 1 := by
  classical
  by_cases hcard : Fintype.card (G'.combToothVerts G x.1) ≤ 1
  · exact ⟨x.1, G'.self_mem_combToothVerts G x.1,
      (degree_eq_subgraph_of_combToothVerts_eq_singleton
        (combToothVerts_eq_singleton_of_card_le_one hcard)).trans hxdeg⟩
  · have hleaves := hTx.two_le_card_leaves (by omega)
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by omega) hleaves)
      ⟨x.1, G'.self_mem_combToothVerts G x.1⟩
    have hyne : y.1 ≠ x.1 := fun heq ↦ hyx (Subtype.ext heq)
    exact ⟨y.1, y.2, (h.degree_combTooth_of_ne y.2 hyne).trans (mem_leaves_iff.mp hy)⟩

/-- If a tooth `G'.combTooth G x` of a finite comb is a tree and contains no degree-1 vertex of `G'`
other than possibly `x`, then the tooth is the singleton `{x}`. -/
theorem IsCombOver.combToothVerts_eq_singleton_of_isTree_of_boundary_empty [Fintype V]
    [DecidableRel G'.Adj] (h : G'.IsCombOver G) {x : G.verts}
    (hTx : (G'.combTooth G x.1).IsTree)
    (hno : ∀ y ∈ G'.combToothVerts G x.1, y ≠ x.1 → G'.degree y ≠ 1) :
    G'.combToothVerts G x.1 = {x.1} := by
  classical
  refine combToothVerts_eq_singleton_of_card_le_one ?_
  by_contra hgt
  have hleaves := hTx.two_le_card_leaves (by omega)
  obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (lt_of_lt_of_le (by omega) hleaves)
    ⟨x.1, G'.self_mem_combToothVerts G x.1⟩
  have hyne : y.1 ≠ x.1 := fun heq ↦ hyx (Subtype.ext heq)
  exact hno y.1 y.2 hyne ((h.degree_combTooth_of_ne y.2 hyne).trans (mem_leaves_iff.mp hy))

end TreeComb

/-! ### 4. Fundamental-Group Comb Theorem -/

section FundamentalGroupComb
universe u
variable {V : Type u} {G' : SimpleGraph V}

/-- The canonical continuous inclusion of topological 1-complexes
`G.coe.OneComplex → G'.OneComplex` induced by a subgraph `G : G'.Subgraph`. -/
noncomputable def Subgraph.oneComplexIncl (G : G'.Subgraph) : G.coe.OneComplex → G'.OneComplex :=
  G.coe.descend (fun v ↦ G'.vertexMap v.1)
    (fun e t ↦ edgePath (G.adj_sub (G.coe.defaultOrientation.adj_src_dst e)) t)
    (fun e ↦ (edgePath (G.adj_sub (G.coe.defaultOrientation.adj_src_dst e))).source)
    (fun e ↦ (edgePath (G.adj_sub (G.coe.defaultOrientation.adj_src_dst e))).target)

theorem Subgraph.oneComplexIncl_def (G : G'.Subgraph) :
    G.oneComplexIncl = G.coe.descend (fun v ↦ G'.vertexMap v.1)
      (fun e t ↦ edgePath (G.adj_sub (G.coe.defaultOrientation.adj_src_dst e)) t)
      (fun e ↦ (edgePath (G.adj_sub (G.coe.defaultOrientation.adj_src_dst e))).source)
      (fun e ↦ (edgePath (G.adj_sub (G.coe.defaultOrientation.adj_src_dst e))).target) := by rfl

@[simp, grind =] theorem Subgraph.oneComplexIncl_vertexMap (G : G'.Subgraph) (x : G.verts) :
    G.oneComplexIncl (G.coe.vertexMap x) = G'.vertexMap x.1 := by rfl

@[continuity, fun_prop] theorem Subgraph.continuous_oneComplexIncl (G : G'.Subgraph) :
    Continuous G.oneComplexIncl :=
  G.coe.continuous_descend _ _ _ _ fun e ↦
    (edgePath (G.adj_sub (G.coe.defaultOrientation.adj_src_dst e))).continuous

/-- The induced homomorphism on fundamental groups
`π₁(|G.coe|₁, x₀) →* π₁(|G'|₁, x₀)` associated with a subgraph `G : G'.Subgraph`. -/
noncomputable def Subgraph.oneComplexInclFundamentalGroupHom (G : G'.Subgraph) (x₀ : G.verts) :
    FundamentalGroup G.coe.OneComplex (G.coe.vertexMap x₀) →*
      FundamentalGroup G'.OneComplex (G'.vertexMap x₀.1) :=
  FundamentalGroup.mapOfEq ⟨G.oneComplexIncl, G.continuous_oneComplexIncl⟩
    (G.oneComplexIncl_vertexMap x₀)

theorem Subgraph.oneComplexInclFundamentalGroupHom_def (G : G'.Subgraph) (x₀ : G.verts) :
    G.oneComplexInclFundamentalGroupHom x₀ =
      FundamentalGroup.mapOfEq ⟨G.oneComplexIncl, G.continuous_oneComplexIncl⟩
        (G.oneComplexIncl_vertexMap x₀) := by rfl

private theorem eq_of_freeGroup_fin_mulEquiv {m n : ℕ}
    (e : FreeGroup (Fin m) ≃* FreeGroup (Fin n)) : m = n := by
  classical
  let H := Multiplicative (ZMod 2)
  have hhom : (FreeGroup (Fin m) →* H) ≃ (FreeGroup (Fin n) →* H) :=
    ⟨fun f ↦ f.comp e.symm.toMonoidHom, fun g ↦ g.comp e.toMonoidHom,
      fun f ↦ by ext x; simp, fun g ↦ by ext x; simp⟩
  have hcard := Fintype.card_congr ((FreeGroup.lift.trans hhom).trans FreeGroup.lift.symm)
  have hH : Fintype.card H = 2 := by
    change Fintype.card (Multiplicative (ZMod 2)) = 2
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  simp only [Fintype.card_fun, Fintype.card_fin, hH] at hcard
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) hcard

private theorem edgeFinset_card_spanningCoe {s : Set V} (H : SimpleGraph s)
    [Fintype H.edgeSet] [Fintype H.spanningCoe.edgeSet] :
    H.spanningCoe.edgeFinset.card = H.edgeFinset.card := by
  classical
  rw [edgeFinset_card, edgeFinset_card]
  have himg : Sym2.map (Function.Embedding.subtype (· ∈ s)) '' H.edgeSet = H.spanningCoe.edgeSet :=
    (edgeSet_map (Function.Embedding.subtype (· ∈ s)) H).symm
  exact (Fintype.card_congr
    ((Equiv.Set.imageOfInjOn (Sym2.map (Function.Embedding.subtype (· ∈ s))) H.edgeSet
      (Sym2.map.injective Subtype.val_injective).injOn).trans
      (Equiv.cast (congrArg Set.Elem himg)))).symm

private theorem isAcyclic_spanningCoe {s : Set V} {H : SimpleGraph s} (hH : H.IsAcyclic) :
    H.spanningCoe.IsAcyclic := by
  classical
  intro u c hc
  have hmem : ∀ w ∈ c.support, w ∈ s := fun w hw ↦ by
    have hedge_mem : ∀ {a b : V} (p : H.spanningCoe.Walk a b), ¬ p.Nil →
        ∀ z ∈ p.support, ∃ e ∈ p.edges, z ∈ e := by
      intro a b p hp z hz; induction p with
      | nil => exact absurd Walk.Nil.nil hp
      | @cons a₁ b₁ _ _ q ih =>
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ⟨s(z, b₁), by simp, Sym2.mem_mk_left z b₁⟩
        · cases q with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hz'; subst hz'
            exact ⟨s(a₁, z), by simp, Sym2.mem_mk_right a₁ z⟩
          | cons _ _ =>
            obtain ⟨e, he, hze⟩ := ih (by simp) hz'
            exact ⟨e, List.mem_cons_of_mem _ he, hze⟩
    obtain ⟨e, he_edges, hw_mem⟩ := hedge_mem c hc.not_nil w hw
    have he_set : e ∈ H.spanningCoe.edgeSet := c.edges_subset_edgeSet he_edges
    induction e using Sym2.ind with | _ a b =>
    rcases he_set with ⟨_, x, y, _, rfl, rfl⟩
    exact (Sym2.mem_iff.mp hw_mem).elim (fun h ↦ h ▸ x.2) (fun h ↦ h ▸ y.2)
  let c₀ : (H.spanningCoe.induce s).Walk ⟨u, hmem u c.start_mem_support⟩
      ⟨u, hmem u c.start_mem_support⟩ := c.induce s hmem
  let f : H.spanningCoe.induce s →g H.spanningCoe := (Embedding.induce s).toHom
  have hmap : c₀.map f = c := Walk.map_induce c hmem
  have hc₀_cycle : c₀.IsCycle := by
    have hne : c₀ ≠ Walk.nil := fun hnil ↦ by
      rw [hnil, Walk.map_nil] at hmap; exact hc.ne_nil hmap.symm
    have htrail : c₀.IsTrail := by
      rw [Walk.isTrail_def]
      have hnd := hc.isTrail.edges_nodup
      rw [(congrArg Walk.edges hmap.symm).trans (Walk.edges_map f c₀)] at hnd
      exact List.Nodup.of_map _ hnd
    have hnodup : c₀.support.tail.Nodup := by
      have hnd := hc.support_nodup
      rw [(congrArg Walk.support hmap.symm).trans (Walk.support_map f c₀), ← List.map_tail] at hnd
      exact List.Nodup.of_map _ hnd
    exact ⟨⟨htrail, hne⟩, hnodup⟩
  have hH_ind : (H.spanningCoe.induce s).IsAcyclic := by rw [induce_spanningCoe]; exact hH
  exact hH_ind c₀ hc₀_cycle

/-- **Fundamental-Group Comb Theorem**: if `G'` is a finite connected graph and `G : G'.Subgraph`
is a connected subgraph whose 1-complex has fundamental group isomorphic to that of `G'`, then `G'`
is a comb over `G` and every tooth of `G'` over `G` is a tree. -/
theorem isCombOver_and_isTree_combTooth_of_fundamentalGroup_mulEquiv [Finite V]
    {G : G'.Subgraph} (hG' : G'.Connected) (hG : G.Connected) (x₀ : G.verts)
    (heq : Nonempty (FundamentalGroup G.coe.OneComplex (G.coe.vertexMap x₀) ≃*
      FundamentalGroup G'.OneComplex (G'.vertexMap x₀.1))) :
    G'.IsCombOver G ∧ ∀ x : G.verts, (G'.combTooth G x.1).IsTree := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨eπ⟩ := heq
  obtain ⟨eG⟩ := fundamentalGroupOneComplexEquivFreeGroupFin hG.coe x₀
  obtain ⟨eG'⟩ := fundamentalGroupOneComplexEquivFreeGroupFin hG' x₀.1
  have hrank : G.coe.edgeFinset.card + 1 - Fintype.card G.verts =
      G'.edgeFinset.card + 1 - Fintype.card V :=
    eq_of_freeGroup_fin_mulEquiv ((eG.symm.trans eπ).trans eG')
  obtain ⟨TG, hTGle, hTGtree⟩ := hG.coe.exists_isTree_le
  have hTGspan_le_G : TG.spanningCoe ≤ G.spanningCoe := by
    rintro u v ⟨_, x, y, hxy, rfl, rfl⟩; exact hTGle hxy
  obtain ⟨T', hTG_le_T', hT'_le_G', hT'_tree⟩ :=
    hG'.exists_isTree_le_of_le_of_isAcyclic (hTGspan_le_G.trans G.spanningCoe_le)
      (isAcyclic_spanningCoe hTGtree.isAcyclic)
  have hG_ge : Fintype.card G.verts ≤ G.coe.edgeFinset.card + 1 := by
    have h := hG.coe.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  have hG'_ge : Fintype.card V ≤ G'.edgeFinset.card + 1 := by
    have h := hG'.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  have hcard_TGspan : TG.spanningCoe.edgeFinset.card + 1 = Fintype.card G.verts := by
    rw [edgeFinset_card_spanningCoe TG]; exact hTGtree.card_edgeFinset
  have hcard_T' : T'.edgeFinset.card + 1 = Fintype.card V := hT'_tree.card_edgeFinset
  have hGcoe_eq : G.coe.edgeFinset.card = G.spanningCoe.edgeFinset.card := by
    have h1 := edgeFinset_card_spanningCoe G.coe
    have h2 : G.coe.spanningCoe = G.spanningCoe := Subgraph.spanningCoe_coe G
    convert h1.symm using 1; rw [edgeFinset_card, edgeFinset_card]
    exact Fintype.card_congr
      (Equiv.cast (congrArg (fun K : SimpleGraph V ↦ (K.edgeSet : Type u)) h2.symm))
  have hdel_card : (G'.deleteSubgraphEdges G).edgeFinset.card =
      G'.edgeFinset.card - G.spanningCoe.edgeFinset.card := by
    have hdisj : Disjoint (G'.deleteSubgraphEdges G).edgeFinset G.spanningCoe.edgeFinset :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        rw [mem_edgeFinset] at h1 h2; induction e using Sym2.ind with | _ a b => exact h1.2 h2
    have hunion : (G'.deleteSubgraphEdges G).edgeFinset ∪ G.spanningCoe.edgeFinset =
        G'.edgeFinset := by
      ext e; simp only [Finset.mem_union, mem_edgeFinset]
      induction e using Sym2.ind with | _ a b =>
      change (G'.Adj a b ∧ ¬ G.Adj a b) ∨ G.Adj a b ↔ G'.Adj a b
      exact ⟨fun h ↦ h.elim And.left G.adj_sub, fun h ↦ by by_cases hG : G.Adj a b <;> tauto⟩
    have hsum := Finset.card_union_of_disjoint hdisj; rw [hunion] at hsum; omega
  have hT'_inter_G : ∀ u v : V, T'.Adj u v → G.Adj u v → TG.spanningCoe.Adj u v := by
    intro u v hT'uv hGuv; by_contra hnot
    obtain ⟨p⟩ := hTGtree.connected ⟨u, hGuv.fst_mem⟩ ⟨v, hGuv.snd_mem⟩
    let p_path := p.toPath
    let q : T'.Walk u v := (p_path.1.map (Embedding.spanningCoe TG).toHom).mapLe hTG_le_T'
    have hq_path : q.IsPath := (p_path.2.map Subtype.val_injective).mapLe hTG_le_T'
    have huniq : (⟨q, hq_path⟩ : T'.Path u v) =
        ⟨Walk.cons hT'uv Walk.nil, Walk.IsPath.cons .nil (by simp [hT'uv.ne])⟩ :=
      (hT'_tree.isAcyclic.subsingleton_path u v).elim _ _
    have hlen : q.length = 1 := by simpa using congrArg (fun r : T'.Path u v ↦ r.1.length) huniq
    have hp_len : p_path.1.length = 1 := by
      have hqlen : q.length = p_path.1.length :=
        (Walk.length_mapLe hTG_le_T' (p_path.1.map (Embedding.spanningCoe TG).toHom)).trans
          (Walk.length_map (Embedding.spanningCoe TG).toHom p_path.1)
      omega
    have hp_adj : TG.Adj ⟨u, hGuv.fst_mem⟩ ⟨v, hGuv.snd_mem⟩ := by
      cases hpw : p_path.1 with
      | nil => simp [hpw] at hp_len
      | cons h1 q' => cases q' with | nil => exact h1 | cons _ _ => simp [hpw] at hp_len
    exact hnot ⟨hGuv.ne, ⟨u, hGuv.fst_mem⟩, ⟨v, hGuv.snd_mem⟩, hp_adj, rfl, rfl⟩
  let T'del : SimpleGraph V := T' \ G.spanningCoe
  have hT'del_sub : T'del.edgeFinset ⊆ (G'.deleteSubgraphEdges G).edgeFinset := fun e he ↦ by
    rw [mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with | _ a b => exact ⟨hT'_le_G' he.1, he.2⟩
  have hT'del_card : T'del.edgeFinset.card =
      T'.edgeFinset.card - TG.spanningCoe.edgeFinset.card := by
    have hdisj : Disjoint T'del.edgeFinset TG.spanningCoe.edgeFinset :=
      Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        rw [mem_edgeFinset] at h1 h2
        induction e using Sym2.ind with | _ a b => exact h1.2 (hTGspan_le_G h2)
    have hunion : T'del.edgeFinset ∪ TG.spanningCoe.edgeFinset = T'.edgeFinset := by
      ext e; simp only [Finset.mem_union, mem_edgeFinset]
      induction e using Sym2.ind with | _ a b =>
      change (T'.Adj a b ∧ ¬ G.Adj a b) ∨ TG.spanningCoe.Adj a b ↔ T'.Adj a b
      refine ⟨fun h ↦ h.elim And.left (fun ht ↦ hTG_le_T' ht), fun h ↦ ?_⟩
      by_cases hGuv : G.Adj a b
      · exact Or.inr (hT'_inter_G a b h hGuv)
      · exact Or.inl ⟨h, hGuv⟩
    have hsum := Finset.card_union_of_disjoint hdisj; rw [hunion] at hsum; omega
  have hcard_eq : T'del.edgeFinset.card = (G'.deleteSubgraphEdges G).edgeFinset.card := by
    have hle1 : TG.spanningCoe.edgeFinset.card ≤ T'.edgeFinset.card :=
      Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr hTG_le_T')
    have hle2 : G.spanningCoe.edgeFinset.card ≤ G'.edgeFinset.card :=
      Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr G.spanningCoe_le)
    omega
  have hdel_eq : G'.deleteSubgraphEdges G = T'del := by
    have hfin := Finset.eq_of_subset_of_card_le hT'del_sub hcard_eq.ge
    ext u v; simpa [mem_edgeFinset] using (show s(u, v) ∈ T'del.edgeFinset ↔
      s(u, v) ∈ (G'.deleteSubgraphEdges G).edgeFinset by rw [hfin]).symm
  have hdel_le_T' : G'.deleteSubgraphEdges G ≤ T' := by rw [hdel_eq]; exact sdiff_le
  have hcomb : G'.IsCombOver G := by
    rw [isCombOver_iff_injective hG' hG]
    intro x hx y hy ⟨w₁⟩
    obtain ⟨w₂⟩ := hTGtree.connected ⟨x, hx⟩ ⟨y, hy⟩
    let p₁ : T'.Path x y := (w₁.mapLe hdel_le_T').toPath
    let p₂ : T'.Path x y := ((w₂.map (Embedding.spanningCoe TG).toHom).mapLe hTG_le_T').toPath
    have hp : p₁ = p₂ := (hT'_tree.isAcyclic.subsingleton_path x y).elim p₁ p₂
    by_contra hxy
    have hedge₁ : s(x, p₁.1.snd) ∈ p₁.1.edges := first_edge_mem_edges p₁.1 (Walk.not_nil_of_ne hxy)
    have hsub₁ : s(x, p₁.1.snd) ∈ w₁.edges := by
      rw [← Walk.edges_mapLe_eq_edges hdel_le_T' w₁]
      exact Walk.edges_toPath_subset_edges _ hedge₁
    have hnotG : ¬ G.Adj x p₁.1.snd :=
      ((G'.deleteSubgraphEdges_adj G x p₁.1.snd).mp (w₁.edges_subset_edgeSet hsub₁)).2
    have hedge₂ : s(x, p₁.1.snd) ∈
        ((w₂.map (Embedding.spanningCoe TG).toHom).mapLe hTG_le_T').edges :=
      Walk.edges_toPath_subset_edges _ (hp ▸ hedge₁)
    rw [Walk.edges_mapLe_eq_edges, Walk.edges_map] at hedge₂
    obtain ⟨e, he, hmap⟩ := List.mem_map.mp hedge₂
    have hmemG : s(x, p₁.1.snd) ∈ G.edgeSet := by
      rw [← hmap]
      exact (Subgraph.image_coe_edgeSet_coe G) ▸
        Set.mem_image_of_mem _ (edgeSet_mono hTGle (w₂.edges_subset_edgeSet he))
    exact hnotG hmemG
  refine ⟨hcomb, fun x ↦ ⟨hcomb.combTooth_connected x, ?_⟩⟩
  have htooth_eq : G'.combTooth G x.1 =
      (G'.deleteSubgraphEdges G).induce (G'.combToothVerts G x.1) := by
    ext u v; exact hcomb.combTooth_adj_iff_deleteSubgraphEdges u v
  rw [htooth_eq]; exact (hT'_tree.isAcyclic.anti hdel_le_T').induce _

/-- **Fundamental-Group Comb Theorem (bijective inclusion form)**: if `G'` is a finite connected
graph and `G : G'.Subgraph` is a connected subgraph such that
`G.oneComplexInclFundamentalGroupHom x₀` is bijective, then `G'` is a comb over `G` and every tooth
is a tree. -/
theorem isCombOver_and_isTree_combTooth_of_fundamentalGroup_bijective [Finite V]
    {G : G'.Subgraph} (hG' : G'.Connected) (hG : G.Connected) (x₀ : G.verts)
    (hbij : Function.Bijective (G.oneComplexInclFundamentalGroupHom x₀)) :
    G'.IsCombOver G ∧ ∀ x : G.verts, (G'.combTooth G x.1).IsTree :=
  isCombOver_and_isTree_combTooth_of_fundamentalGroup_mulEquiv hG' hG x₀
    ⟨MulEquiv.ofBijective (G.oneComplexInclFundamentalGroupHom x₀) hbij⟩

end FundamentalGroupComb

/-! ### 5. Wedge Comb Theorems, $r$-Fold Wedge Powers, and Single-Tooth Comb Isomorphism -/

section WedgeComb
open PaperLib.SimpleGraph
variable {V₁ V₂ : Type*}

/-- `Fintype` instance on `WedgeVertex z₁ z₂`. -/
instance instFintypeWedgeVertex [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (z₁ : V₁) (z₂ : V₂) : Fintype (WedgeVertex z₁ z₂) :=
  Fintype.ofEquiv (V₁ ⊕ {b : V₂ // b ≠ z₂})
    { toFun := fun | .inl a => wedgeInl z₁ z₂ a | .inr b => wedgeInr z₁ z₂ b.1
      invFun := wedgeLift Sum.inl
        (fun b ↦ if hb : b = z₂ then .inl z₁ else .inr ⟨b, hb⟩) (by simp)
      left_inv := fun
        | .inl _ => by simp
        | .inr ⟨b, hb⟩ => by simp [hb]
      right_inv := fun u ↦ by
        rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · simp
        · by_cases hb : b = z₂
          · subst hb; simp [wedgeInl_base_eq_wedgeInr_base]
          · simp [hb] }

/-- Decidable adjacency on `wedge G₁ G₂ z₁ z₂`. -/
instance instDecidableRelWedgeAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (z₁ : V₁) (z₂ : V₂)
    [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (wedge G₁ G₂ z₁ z₂).Adj := fun u v ↦ by
  let e : WedgeVertex z₁ z₂ ≃ V₁ ⊕ {b : V₂ // b ≠ z₂} :=
    { toFun := wedgeLift Sum.inl
        (fun b ↦ if hb : b = z₂ then .inl z₁ else .inr ⟨b, hb⟩) (by simp)
      invFun := fun | .inl a => wedgeInl z₁ z₂ a | .inr b => wedgeInr z₁ z₂ b.1
      left_inv := fun w ↦ by
        rcases wedgeVertex_eq_inl_or_inr w with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · simp
        · by_cases hb : b = z₂
          · subst hb; simp [wedgeInl_base_eq_wedgeInr_base]
          · simp [hb]
      right_inv := fun
        | .inl _ => by simp
        | .inr ⟨b, hb⟩ => by simp [hb] }
  rw [← e.symm_apply_apply u, ← e.symm_apply_apply v]
  cases e u with
  | inl a₁ => cases e v with
    | inl a₂ =>
      change Decidable ((wedge G₁ G₂ z₁ z₂).Adj (wedgeInl z₁ z₂ a₁) (wedgeInl z₁ z₂ a₂))
      exact decidable_of_iff (G₁.Adj a₁ a₂) (wedge_adj_inl_inl a₁ a₂).symm
    | inr b₂ =>
      change Decidable ((wedge G₁ G₂ z₁ z₂).Adj (wedgeInl z₁ z₂ a₁) (wedgeInr z₁ z₂ b₂.1))
      refine decidable_of_iff (a₁ = z₁ ∧ G₂.Adj z₂ b₂.1) ⟨fun ⟨ha, h2⟩ ↦ ?_, fun hadj ↦ ?_⟩
      · subst ha; rw [wedgeInl_base_eq_wedgeInr_base]; exact (wedge_adj_inr_inr z₂ b₂.1).mpr h2
      · by_cases ha : a₁ = z₁
        · subst ha
          rw [wedgeInl_base_eq_wedgeInr_base] at hadj
          exact ⟨rfl, (wedge_adj_inr_inr z₂ b₂.1).mp hadj⟩
        · exact absurd hadj (not_wedge_adj_inl_inr ha b₂.2)
  | inr b₁ => cases e v with
    | inl a₂ =>
      change Decidable ((wedge G₁ G₂ z₁ z₂).Adj (wedgeInr z₁ z₂ b₁.1) (wedgeInl z₁ z₂ a₂))
      refine decidable_of_iff (a₂ = z₁ ∧ G₂.Adj b₁.1 z₂) ⟨fun ⟨ha, h2⟩ ↦ ?_, fun hadj ↦ ?_⟩
      · subst ha; rw [wedgeInl_base_eq_wedgeInr_base]; exact (wedge_adj_inr_inr b₁.1 z₂).mpr h2
      · by_cases ha : a₂ = z₁
        · subst ha
          rw [wedgeInl_base_eq_wedgeInr_base] at hadj
          exact ⟨rfl, (wedge_adj_inr_inr b₁.1 z₂).mp hadj⟩
        · exact absurd hadj.symm (not_wedge_adj_inl_inr ha b₁.2)
    | inr b₂ =>
      change Decidable ((wedge G₁ G₂ z₁ z₂).Adj (wedgeInr z₁ z₂ b₁.1) (wedgeInr z₁ z₂ b₂.1))
      exact decidable_of_iff (G₂.Adj b₁.1 b₂.1) (wedge_adj_inr_inr b₁.1 b₂.1).symm

/-- Canonical swap isomorphism exchanging the two summands of `wedge G₁ G₂ z₁ z₂`. -/
def wedgeSwapIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (z₁ : V₁) (z₂ : V₂) :
    wedge G₁ G₂ z₁ z₂ ≃g wedge G₂ G₁ z₂ z₁ where
  toFun := wedgeLift (wedgeInr z₂ z₁) (wedgeInl z₂ z₁) (wedgeInl_base_eq_wedgeInr_base z₂ z₁).symm
  invFun := wedgeLift (wedgeInr z₁ z₂) (wedgeInl z₁ z₂) (wedgeInl_base_eq_wedgeInr_base z₁ z₂).symm
  left_inv u := by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> simp
  right_inv u := by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨b, rfl⟩ | ⟨a, rfl⟩ <;> simp
  map_rel_iff' := fun {u v} ↦ by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
      rcases wedgeVertex_eq_inl_or_inr v with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
    · simp
    · simp only [Equiv.coe_fn_mk, wedgeLift_inl, wedgeLift_inr]
      by_cases ha : a₁ = z₁
      · subst ha
        rw [← wedgeInl_base_eq_wedgeInr_base z₂ a₁, wedge_adj_inl_inl,
          wedgeInl_base_eq_wedgeInr_base a₁ z₂, wedge_adj_inr_inr]
      · by_cases hb : b₂ = z₂
        · subst hb
          rw [wedgeInl_base_eq_wedgeInr_base b₂ z₁, wedge_adj_inr_inr,
            ← wedgeInl_base_eq_wedgeInr_base z₁ b₂, wedge_adj_inl_inl]
        · exact iff_of_false (fun h ↦ not_wedge_adj_inl_inr hb ha h.symm)
            (not_wedge_adj_inl_inr ha hb)
    · simp only [Equiv.coe_fn_mk, wedgeLift_inl, wedgeLift_inr]
      by_cases ha : a₂ = z₁
      · subst ha
        rw [← wedgeInl_base_eq_wedgeInr_base z₂ a₂, wedge_adj_inl_inl,
          wedgeInl_base_eq_wedgeInr_base a₂ z₂, wedge_adj_inr_inr]
      · by_cases hb : b₁ = z₂
        · subst hb
          rw [wedgeInl_base_eq_wedgeInr_base b₁ z₁, wedge_adj_inr_inr,
            ← wedgeInl_base_eq_wedgeInr_base z₁ b₁, wedge_adj_inl_inl]
        · exact iff_of_false (not_wedge_adj_inl_inr hb ha)
            (fun h ↦ not_wedge_adj_inl_inr ha hb h.symm)
    · simp

@[simp, grind =] theorem wedgeSwapIso_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (z₁ : V₁) (z₂ : V₂) (a : V₁) :
    wedgeSwapIso G₁ G₂ z₁ z₂ (wedgeInl z₁ z₂ a) = wedgeInr z₂ z₁ a := by simp [wedgeSwapIso]

@[simp, grind =] theorem wedgeSwapIso_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (z₁ : V₁) (z₂ : V₂) (b : V₂) :
    wedgeSwapIso G₁ G₂ z₁ z₂ (wedgeInr z₁ z₂ b) = wedgeInl z₂ z₁ b := by simp [wedgeSwapIso]

/-- For connected `G₁` and `G₂`, `wedge G₁ G₂ z₁ z₂` is a comb over the canonical `G₁`-copy
`(Embedding.wedgeInl G₁ G₂ z₁ z₂).toCopy.toSubgraph`. -/
theorem wedge_isCombOver_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {z₁ : V₁} {z₂ : V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    (wedge G₁ G₂ z₁ z₂).IsCombOver (Embedding.wedgeInl G₁ G₂ z₁ z₂).toCopy.toSubgraph := by
  let sub := (Embedding.wedgeInl G₁ G₂ z₁ z₂).toCopy.toSubgraph
  have hsub_conn : sub.Connected :=
    ⟨(Embedding.wedgeInl G₁ G₂ z₁ z₂).toCopy.isoToSubgraph.connected_iff.mp h₁⟩
  rw [isCombOver_iff_injective (connected_wedge_iff.mpr ⟨h₁, h₂⟩) hsub_conn]
  intro x hx y hy ⟨w⟩
  obtain ⟨a, rfl⟩ : ∃ a : V₁, wedgeInl z₁ z₂ a = x := by
    simpa [sub, Copy.toSubgraph] using hx
  obtain ⟨b, rfl⟩ : ∃ b : V₁, wedgeInl z₁ z₂ b = y := by
    simpa [sub, Copy.toSubgraph] using hy
  have hwalk : ∀ {u v : WedgeVertex z₁ z₂}
      (p : ((wedge G₁ G₂ z₁ z₂).deleteSubgraphEdges sub).Walk u v),
      ∀ c : V₁, u = wedgeInl z₁ z₂ c → c ≠ z₁ → v = wedgeInl z₁ z₂ c := by
    intro u v p; induction p with
    | nil => intro c hu _; exact hu
    | @cons u v _ huv _ _ =>
      intro c hu hcz; subst hu
      rcases huv.1 with ⟨a₁, a₂, h1, h2, ha⟩ | ⟨b₁, b₂, h1, _, _⟩
      · exfalso; apply huv.2
        have h1' : a₁ = c := wedgeInl_inj.mp h1
        subst h1'; subst h2; exact ⟨a₁, a₂, ha, rfl, rfl⟩
      · exact absurd (wedgeInr_eq_wedgeInl_iff.mp h1).1 hcz
  by_cases ha : a = z₁
  · by_cases hb : b = z₁
    · rw [ha, hb]
    · exact hwalk w.reverse b rfl hb
  · exact (hwalk w a rfl ha).symm

end WedgeComb

/-! ### 6. $r$-Fold Wedge Power and Single-Tooth Comb Isomorphism -/

section WedgePower
open PaperLib.SimpleGraph
variable {V : Type*}

/-- Decidable adjacency on `PaperLib.SimpleGraph.multiWedge`. -/
instance instDecidableRelMultiWedgeAdj {ι : Type*} {W : ι → Type*} [DecidableEq ι]
    (G : ∀ i, SimpleGraph (W i)) (base : ∀ i, W i) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (multiWedge G base).Adj := fun x y ↦ by
  rcases x with _ | ⟨i, u⟩ <;> rcases y with _ | ⟨j, v⟩
  · exact isFalse id
  · change Decidable ((G j).Adj (base j) v.1); infer_instance
  · change Decidable ((G i).Adj u.1 (base i)); infer_instance
  · by_cases hij : i = j
    · subst hij
      exact decidable_of_iff ((G i).Adj u.1 v.1)
        ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · exact isFalse fun ⟨h, _⟩ ↦ hij h

/-- The $r$-fold wedge power of `G` at distinguished vertex `z : V`, realized on the canonical
pointed wedge carrier `PointedWedgeVertex (fun _ : Fin r ↦ z)` via
`PaperLib.SimpleGraph.multiWedge`. -/
abbrev wedgePower (G : SimpleGraph V) (z : V) (r : ℕ) :
    SimpleGraph (PointedWedgeVertex (fun _ : Fin r ↦ z)) :=
  multiWedge (fun _ : Fin r ↦ G) (fun _ : Fin r ↦ z)

/-- Branch-permutation automorphism of `wedgePower G z r` induced by `σ : Equiv.Perm (Fin r)`. -/
def wedgePowerPermIso (G : SimpleGraph V) (z : V) {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    wedgePower G z r ≃g wedgePower G z r where
  toFun | none => none | some ⟨i, v⟩ => some ⟨σ i, v⟩
  invFun | none => none | some ⟨i, v⟩ => some ⟨σ.symm i, v⟩
  left_inv | none => rfl | some ⟨i, v⟩ => by dsimp only; rw [σ.symm_apply_apply]
  right_inv | none => rfl | some ⟨i, v⟩ => by dsimp only; rw [σ.apply_symm_apply]
  map_rel_iff' := fun {a b} ↦ by
    rcases a with _ | ⟨i, u⟩ <;> rcases b with _ | ⟨j, v⟩
    · rfl
    · rfl
    · rfl
    · simp only [Equiv.coe_fn_mk, multiWedge_adj_some_some]
      refine ⟨fun ⟨h, hadj⟩ ↦ ?_, fun ⟨h, hadj⟩ ↦ ?_⟩
      · have hij := σ.injective h; subst hij; exact ⟨rfl, hadj⟩
      · subst h; exact ⟨rfl, hadj⟩

@[simp, grind =] theorem wedgePowerPermIso_none (G : SimpleGraph V) (z : V) {r : ℕ}
    (σ : Equiv.Perm (Fin r)) : wedgePowerPermIso G z σ none = none := by rfl

@[simp, grind =] theorem wedgePowerPermIso_some (G : SimpleGraph V) (z : V) {r : ℕ}
    (σ : Equiv.Perm (Fin r)) (i : Fin r) (v : {x : V // x ≠ z}) :
    wedgePowerPermIso G z σ (some ⟨i, v⟩) = some ⟨σ i, v⟩ := by rfl

/-- Explicit graph isomorphism `wedgePower G z 2 ≃g wedge G G z z`. -/
def wedgePowerTwoIsoWedge [DecidableEq V] (G : SimpleGraph V) (z : V) :
    wedgePower G z 2 ≃g wedge G G z z :=
  let toF : PointedWedgeVertex (fun _ : Fin 2 ↦ z) → WedgeVertex z z := fun
    | none => wedgeCenter z z
    | some ⟨i, v⟩ => if i = 0 then wedgeInl z z v.1 else wedgeInr z z v.1
  let invF : WedgeVertex z z → PointedWedgeVertex (fun _ : Fin 2 ↦ z) :=
    wedgeLift
      (fun a ↦ if ha : a = z then none else some ⟨0, ⟨a, ha⟩⟩)
      (fun b ↦ if hb : b = z then none else some ⟨1, ⟨b, hb⟩⟩)
      (by simp)
  { toFun := toF
    invFun := invF
    left_inv := fun
      | none => by simp [toF, invF, wedgeCenter_def]
      | some ⟨i, v⟩ => by
        fin_cases i
        · simp [toF, invF, v.2]
        · simp [toF, invF, v.2]
    right_inv := fun u ↦ by
      rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · by_cases ha : a = z
        · subst ha; simp [toF, invF, wedgeCenter_def]
        · simp [toF, invF, ha]
      · by_cases hb : b = z
        · subst hb; simp [toF, invF, wedgeCenter_def, wedgeInl_base_eq_wedgeInr_base]
        · simp [toF, invF, hb]
    map_rel_iff' := fun {a b} ↦ by
      change (wedge G G z z).Adj (toF a) (toF b) ↔ (wedgePower G z 2).Adj a b
      rcases a with _ | ⟨i, u⟩ <;> rcases b with _ | ⟨j, v⟩
      · simp [toF, wedgeCenter_def]
      · fin_cases j
        · simp [toF, wedgeCenter_def]
        · simp [toF, wedgeCenter_def, wedgeInl_base_eq_wedgeInr_base]
      · fin_cases i
        · simp [toF, wedgeCenter_def]
        · simp [toF, wedgeCenter_def, wedgeInl_base_eq_wedgeInr_base]
      · fin_cases i <;> fin_cases j
        · simp [toF]
        · exact iff_of_false (not_wedge_adj_inl_inr u.2 v.2) (by simp)
        · exact iff_of_false (fun h ↦ not_wedge_adj_inl_inr v.2 u.2 h.symm) (by simp)
        · simp [toF] }

/-- Canonical induced graph embedding `wedgePower G z r₁ ↪g wedgePower G z r₂` for `r₁ ≤ r₂`. -/
def wedgePowerSubEmb (G : SimpleGraph V) (z : V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    wedgePower G z r₁ ↪g wedgePower G z r₂ :=
  let f : PointedWedgeVertex (fun _ : Fin r₁ ↦ z) →
      PointedWedgeVertex (fun _ : Fin r₂ ↦ z) := fun
    | none => none
    | some ⟨i, v⟩ => some ⟨Fin.castLE h i, v⟩
  { toFun := f
    inj' := fun a b hab ↦ by
      dsimp only [f] at hab
      rcases a with _ | ⟨i, u⟩ <;> rcases b with _ | ⟨j, v⟩
      · rfl
      · cases hab
      · cases hab
      · simp only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq] at hab
        exact congrArg Option.some (Sigma.ext (Fin.castLE_injective h hab.1) (heq_of_eq hab.2))
    map_rel_iff' := fun {a b} ↦ by
      change (wedgePower G z r₂).Adj (f a) (f b) ↔ (wedgePower G z r₁).Adj a b
      rcases a with _ | ⟨i, u⟩ <;> rcases b with _ | ⟨j, v⟩
      · rfl
      · rfl
      · rfl
      · simp only [f, multiWedge_adj_some_some]
        refine ⟨fun ⟨hij, hadj⟩ ↦ ?_, fun ⟨hij, hadj⟩ ↦ ?_⟩
        · have hij' := Fin.castLE_injective h hij; subst hij'; exact ⟨rfl, hadj⟩
        · subst hij; exact ⟨rfl, hadj⟩ }

@[simp, grind =] theorem wedgePowerSubEmb_none (G : SimpleGraph V) (z : V) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : wedgePowerSubEmb G z h none = none := by rfl

@[simp, grind =] theorem wedgePowerSubEmb_some (G : SimpleGraph V) (z : V) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) (i : Fin r₁) (v : {x : V // x ≠ z}) :
    wedgePowerSubEmb G z h (some ⟨i, v⟩) = some ⟨Fin.castLE h i, v⟩ := by rfl

/-- For connected `G` and `r₁ ≤ r₂`, `wedgePower G z r₂` is a comb over the canonical sub-power
`(wedgePowerSubEmb G z h).toCopy.toSubgraph`. -/
theorem wedgePower_isCombOver_sub {G : SimpleGraph V} (hG : G.Connected) (z : V)
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (wedgePower G z r₂).IsCombOver (wedgePowerSubEmb G z h).toCopy.toSubgraph := by
  let sub := (wedgePowerSubEmb G z h).toCopy.toSubgraph
  have hconn₁ : (wedgePower G z r₁).Connected := connected_multiWedge fun _ ↦ hG
  have hconn₂ : (wedgePower G z r₂).Connected := connected_multiWedge fun _ ↦ hG
  have hsub_conn : sub.Connected :=
    ⟨(wedgePowerSubEmb G z h).toCopy.isoToSubgraph.connected_iff.mp hconn₁⟩
  rw [isCombOver_iff_injective hconn₂ hsub_conn]
  intro x hx y hy ⟨w⟩
  obtain ⟨a, rfl⟩ : ∃ a : PointedWedgeVertex (fun _ : Fin r₁ ↦ z),
      wedgePowerSubEmb G z h a = x := by
    simpa [sub, Copy.toSubgraph] using hx
  obtain ⟨b, rfl⟩ : ∃ b : PointedWedgeVertex (fun _ : Fin r₁ ↦ z),
      wedgePowerSubEmb G z h b = y := by
    simpa [sub, Copy.toSubgraph] using hy
  have hwalk : ∀ {u v : PointedWedgeVertex (fun _ : Fin r₂ ↦ z)}
      (p : ((wedgePower G z r₂).deleteSubgraphEdges sub).Walk u v),
      ∀ (i : Fin r₁) (c : {x : V // x ≠ z}),
        u = some ⟨Fin.castLE h i, c⟩ → v = some ⟨Fin.castLE h i, c⟩ := by
    intro u v p; induction p with
    | nil => intro i c hu; exact hu
    | @cons u v _ huv _ _ =>
      intro i c hu; subst hu; exfalso; apply huv.2
      rcases v with _ | ⟨j, d⟩
      · exact ⟨some ⟨i, c⟩, none, huv.1, rfl, rfl⟩
      · obtain ⟨hj, hadj⟩ := huv.1; subst hj
        exact ⟨some ⟨i, c⟩, some ⟨i, d⟩, ⟨rfl, hadj⟩, rfl, rfl⟩
  rcases a with _ | ⟨i, c⟩ <;> rcases b with _ | ⟨j, d⟩
  · rfl
  · exact hwalk w.reverse j d rfl
  · exact (hwalk w i c rfl).symm
  · exact (hwalk w i c rfl).symm

/-- **Single-Tooth Comb Isomorphism**: if `h : G'.IsCombOver G` has only one nontrivial tooth,
located at `z : G.verts` (all other teeth being singletons), then `G'` is isomorphic to the wedge
`wedge G.coe (G'.combTooth G z.1) z ⟨z.1, G'.self_mem_combToothVerts G z.1⟩`. -/
noncomputable def combSingleToothIsoWedge {G' : SimpleGraph V} {G : G'.Subgraph}
    (h : G'.IsCombOver G) (z : G.verts)
    (htriv : ∀ y : G.verts, y ≠ z → G'.combToothVerts G y.1 = {y.1}) :
    G' ≃g wedge G.coe (G'.combTooth G z.1) z ⟨z.1, G'.self_mem_combToothVerts G z.1⟩ := by
  classical
  let zT : G'.combToothVerts G z.1 := ⟨z.1, G'.self_mem_combToothVerts G z.1⟩
  change G' ≃g wedge G.coe (G'.combTooth G z.1) z zT
  have hmem_or : ∀ v : V, v ∈ G'.combToothVerts G z.1 ∨ v ∈ G.verts := fun v ↦ by
    by_cases hp : h.proj v = z
    · exact Or.inl (h.mem_combToothVerts_iff_proj_eq.mpr hp)
    · have hv := h.mem_combToothVerts_proj v
      rw [htriv (h.proj v) hp, Set.mem_singleton_iff] at hv; exact Or.inr (hv ▸ (h.proj v).2)
  refine
    { toFun := fun v ↦ if hv : v ∈ G'.combToothVerts G z.1 then
          wedgeInr z zT ⟨v, hv⟩
        else wedgeInl z zT ⟨v, (hmem_or v).resolve_left hv⟩
      invFun := wedgeLift Subtype.val Subtype.val rfl
      left_inv := fun v ↦ by
        by_cases hv : v ∈ G'.combToothVerts G z.1 <;> simp [hv]
      right_inv := fun u ↦ by
        rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · simp only [wedgeLift_inl]
          by_cases ha : a.1 ∈ G'.combToothVerts G z.1
          · have haz : a = z := Subtype.ext (Set.mem_singleton_iff.mp
              (h.combToothVerts_inter_verts z ▸ ⟨ha, a.2⟩))
            subst haz; simp [ha, zT, wedgeInl_base_eq_wedgeInr_base]
          · simp [ha]
        · simp [b.2]
      map_rel_iff' := fun {u v} ↦ ?_ }
  dsimp only [Equiv.coe_fn_mk]
  by_cases hu : u ∈ G'.combToothVerts G z.1 <;> by_cases hv : v ∈ G'.combToothVerts G z.1
  · simp only [hu, hv, ↓reduceDIte]
    exact (wedge_adj_inr_inr (v₁ := z) (v₂ := zT) ⟨u, hu⟩ ⟨v, hv⟩).trans
      (combTooth_adj G' G z.1 ⟨u, hu⟩ ⟨v, hv⟩)
  · simp only [hu, hv, ↓reduceDIte]
    have hv_ne_z : (⟨v, (hmem_or v).resolve_left hv⟩ : G.verts) ≠ z :=
      fun heq ↦ hv (congrArg Subtype.val heq ▸ G'.self_mem_combToothVerts G z.1)
    by_cases huz : u = z.1
    · subst huz
      change (wedge G.coe (G'.combTooth G z.1) z zT).Adj (wedgeInr z zT zT) _ ↔ _
      rw [← wedgeInl_base_eq_wedgeInr_base z zT, wedge_adj_inl_inl]
      refine ⟨fun hG ↦ hG.adj_sub, fun huv ↦ ?_⟩
      rcases h.adj_iff_subgraph_or_tooth.mp huv with hG | ⟨hp, _⟩
      · exact hG
      · exact absurd (h.mem_combToothVerts_iff_proj_eq.mpr (hp.symm.trans (h.proj_of_mem z.2))) hv
    · refine iff_of_false (fun hadj ↦ not_wedge_adj_inl_inr hv_ne_z
        (fun heq ↦ huz (congrArg Subtype.val heq)) hadj.symm)
        (fun huv ↦ hv (h.neighbor_mem_combToothVerts_of_ne hu huz huv))
  · simp only [hu, hv, ↓reduceDIte]
    have hu_ne_z : (⟨u, (hmem_or u).resolve_left hu⟩ : G.verts) ≠ z :=
      fun heq ↦ hu (congrArg Subtype.val heq ▸ G'.self_mem_combToothVerts G z.1)
    by_cases hvz : v = z.1
    · subst hvz
      change (wedge G.coe (G'.combTooth G z.1) z zT).Adj _ (wedgeInr z zT zT) ↔ _
      rw [← wedgeInl_base_eq_wedgeInr_base z zT, wedge_adj_inl_inl]
      refine ⟨fun hG ↦ hG.adj_sub, fun huv ↦ ?_⟩
      rcases h.adj_iff_subgraph_or_tooth.mp huv with hG | ⟨hp, _⟩
      · exact hG
      · exact absurd (h.mem_combToothVerts_iff_proj_eq.mpr (hp.trans (h.proj_of_mem z.2))) hu
    · refine iff_of_false (not_wedge_adj_inl_inr hu_ne_z
        (fun heq ↦ hvz (congrArg Subtype.val heq)))
        (fun huv ↦ hu (h.neighbor_mem_combToothVerts_of_ne hv hvz huv.symm))
  · simp only [hu, hv, ↓reduceDIte]
    rw [wedge_adj_inl_inl]
    refine ⟨fun hG ↦ hG.adj_sub, fun huv ↦ ?_⟩
    rcases h.adj_iff_subgraph_or_tooth.mp huv with hG | ⟨hp, _⟩
    · exact hG
    · have hpu_ne : h.proj u ≠ z := fun heq ↦ hu (h.mem_combToothVerts_iff_proj_eq.mpr heq)
      have hu_eq : u = (h.proj u).1 := Set.mem_singleton_iff.mp
        (htriv (h.proj u) hpu_ne ▸ h.mem_combToothVerts_proj u)
      have hv_eq : v = (h.proj u).1 := Set.mem_singleton_iff.mp
        (htriv (h.proj u) hpu_ne ▸ (hp ▸ h.mem_combToothVerts_proj v))
      exact absurd (hu_eq.trans hv_eq.symm) huv.ne

end WedgePower

/-! ### 7. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive witness: `pathGraph 4` is a comb over its middle edge subgraph `{1, 2}`. -/
theorem isCombOver_pathGraph_four_middle_edge :
    (pathGraph 4).IsCombOver
      ((pathGraph 4).subgraphOfAdj (show (pathGraph 4).Adj 1 2 by simp [pathGraph_adj])) :=
  (isTree_pathGraph_add_one 3).isCombOver
    (Subgraph.subgraphOfAdj_connected (show (pathGraph 4).Adj 1 2 by simp [pathGraph_adj]))

/-- Negative witness: the complete graph `K₃` (`⊤ : SimpleGraph (Fin 3)`) is not a comb over its
edge subgraph `{0, 1}`. -/
theorem not_isCombOver_top_fin_three_edge :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsCombOver
      ((⊤ : SimpleGraph (Fin 3)).subgraphOfAdj
        (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)) := by
  let G := (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj
    (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  intro hcomb
  have h02 : ((⊤ : SimpleGraph (Fin 3)).deleteSubgraphEdges G).Adj 0 2 :=
    ⟨by decide, fun hG ↦ by have hm := hG.snd_mem; simp [G, subgraphOfAdj] at hm⟩
  have h21 : ((⊤ : SimpleGraph (Fin 3)).deleteSubgraphEdges G).Adj 2 1 :=
    ⟨by decide, fun hG ↦ by have hm := hG.fst_mem; simp [G, subgraphOfAdj] at hm⟩
  have heq : (0 : Fin 3) = 1 :=
    (isCombOver_iff_injective hcomb.connected hcomb.subgraph_connected).mp hcomb
      0 (by simp) 1 (by simp) (h02.reachable.trans h21.reachable)
  exact absurd heq (by decide)

end Witnesses

end SimpleGraph
