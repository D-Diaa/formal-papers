module

public import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Wedge
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Pointed Graph Wedging: Edge Decomposition, Spanning Trees, and Geodesic Paths

This module extends the canonical pointed wedge `PaperLib.SimpleGraph.wedge` from
`PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Wedge` with edge-set and edge-weight
decompositions, vertex-set sum equivalences, retractions, spanning-tree factorizations, and unique
geodesic path identities on wedged trees:

1. **Point-wedge embeddings, symmetry, and edge decomposition**:
   - `SimpleGraph.range_wedgeInl_union_range_wedgeInr`,
     `SimpleGraph.range_wedgeInl_inter_range_wedgeInr`, `SimpleGraph.wedge_adj_inl_inr_iff`,
     `SimpleGraph.wedge_adj_inr_inl_iff`, `SimpleGraph.wedge_adj_center_inl`,
     `SimpleGraph.wedge_adj_center_inr`, `SimpleGraph.wedgeSymmIso`,
     `SimpleGraph.wedgeVertexEquivSum`, `SimpleGraph.card_wedgeVertex_add`.
   - `SimpleGraph.wedgeEdgeEquivSum`, `SimpleGraph.disjoint_image_wedge_edgeSet`,
     `SimpleGraph.edgeSet_wedge`, `SimpleGraph.edgeFinset_wedge_eq_disjUnion`,
     `SimpleGraph.edgeFinset_wedge_eq_image_union`, `SimpleGraph.card_edgeFinset_wedge`,
     `SimpleGraph.prod_edgeFinset_wedge`, `SimpleGraph.sum_edgeFinset_wedge`,
     `SimpleGraph.prod_edgeFinset_wedge_sym2Weight`,
     `SimpleGraph.sum_edgeFinset_wedge_sym2Weight`.
2. **Retractions and spanning-tree decomposition**:
   - `SimpleGraph.wedgeProjLeft`, `SimpleGraph.wedgeProjRight`,
     `SimpleGraph.wedgeSpanningTree`, `SimpleGraph.wedgeSpanningTreeEquiv`,
     `SimpleGraph.card_spanningTree_wedge`, `SimpleGraph.natCard_spanningTree_wedge`,
     `SimpleGraph.IsTree.uniqueSpanningTree`, `SimpleGraph.IsTree.card_spanningTree`.
3. **Unique geodesic paths and distances on wedged trees**:
   - `SimpleGraph.IsTree.uniquePath_wedge_inl_inl`,
     `SimpleGraph.IsTree.uniquePath_wedge_inr_inr`,
     `SimpleGraph.IsTree.uniquePath_wedge_inl_inr`,
     `SimpleGraph.IsTree.uniquePath_wedge_inr_inl`,
     `SimpleGraph.IsTree.dist_wedge_inl_inl`, `SimpleGraph.IsTree.dist_wedge_inl_inr`.
4. **Concrete `[Nontrivial]` witnesses**:
   - Wedging `cycleGraph 3` at `0` with `pathGraph 2` at `0` produces a connected non-acyclic
     `4`-vertex graph with `3` spanning trees (`card_wedgeVertex_cycleThree_pathTwo`,
     `connected_wedge_cycleThree_pathTwo`, `not_isTree_wedge_cycleThree_pathTwo`,
     `card_spanningTree_wedge_cycleThree_pathTwo`).
   - Wedging `pathGraph 2` at `1` with `pathGraph 2` at `0` produces a `3`-vertex tree with
     `1` spanning tree and exact endpoint distance `2` (`isTree_wedge_pathGraph_two_pathGraph_two`,
     `dist_wedge_pathGraph_two_endpoints`).

## Main declarations

* `SimpleGraph.wedge_adj_inl_inr_iff`, `SimpleGraph.wedgeSymmIso`,
  `SimpleGraph.wedgeVertexEquivSum`, `SimpleGraph.card_wedgeVertex_add`
* `SimpleGraph.wedgeEdgeEquivSum`, `SimpleGraph.edgeFinset_wedge_eq_disjUnion`,
  `SimpleGraph.sum_edgeFinset_wedge`, `SimpleGraph.sum_edgeFinset_wedge_sym2Weight`
* `SimpleGraph.wedgeProjLeft`, `SimpleGraph.wedgeProjRight`, `SimpleGraph.wedgeSpanningTree`,
  `SimpleGraph.wedgeSpanningTreeEquiv`, `SimpleGraph.card_spanningTree_wedge`
* `SimpleGraph.IsTree.uniquePath_wedge_inl_inl`, `SimpleGraph.IsTree.uniquePath_wedge_inl_inr`,
  `SimpleGraph.IsTree.dist_wedge_inl_inr`
* `SimpleGraph.card_wedgeVertex_cycleThree_pathTwo`,
  `SimpleGraph.connected_wedge_cycleThree_pathTwo`,
  `SimpleGraph.card_spanningTree_wedge_cycleThree_pathTwo`
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Point-Wedge Embeddings, Symmetry, and Edge Decomposition -/

section PointWedge

variable {V₁ V₂ : Type*} (G : SimpleGraph V₁) (v₁ : V₁) (H : SimpleGraph V₂) (v₂ : V₂)

theorem wedgeCenter_eq_inl : wedgeCenter v₁ v₂ = wedgeInl v₁ v₂ v₁ := rfl

theorem wedgeCenter_eq_inr : wedgeCenter v₁ v₂ = wedgeInr v₁ v₂ v₂ :=
  wedgeInl_base_eq_wedgeInr_base v₁ v₂

theorem range_wedgeInl_union_range_wedgeInr :
    Set.range (wedgeInl v₁ v₂) ∪ Set.range (wedgeInr v₁ v₂) = Set.univ :=
  range_gluingInl_union_range_gluingInr (wedgePointBotIso v₁ v₂)

theorem range_wedgeInl_inter_range_wedgeInr :
    Set.range (wedgeInl v₁ v₂) ∩ Set.range (wedgeInr v₁ v₂) = {wedgeCenter v₁ v₂} := by
  ext u; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨rfl, _⟩ := wedgeInr_eq_wedgeInl_iff.mp hb; rfl
  · rintro rfl; exact ⟨⟨v₁, rfl⟩, ⟨v₂, (wedgeInl_base_eq_wedgeInr_base v₁ v₂).symm⟩⟩

@[simp, grind =] theorem wedge_adj_inl_inr_iff (a : V₁) (b : V₂) :
    (wedge G H v₁ v₂).Adj (wedgeInl v₁ v₂ a) (wedgeInr v₁ v₂ b) ↔
      (a = v₁ ∧ H.Adj v₂ b) ∨ (b = v₂ ∧ G.Adj a v₁) := by
  constructor
  · intro hadj; rw [wedge_def] at hadj
    rcases hadj with ⟨a₁, a₂, h₁, h₂, hG⟩ | ⟨b₁, b₂, h₁, h₂, hH⟩
    · rw [wedgeInl_inj] at h₁
      obtain ⟨rfl, rfl⟩ := wedgeInl_eq_wedgeInr_iff.mp h₂
      subst h₁; exact Or.inr ⟨rfl, hG⟩
    · obtain ⟨rfl, rfl⟩ := wedgeInr_eq_wedgeInl_iff.mp h₁
      rw [wedgeInr_inj] at h₂; subst h₂; exact Or.inl ⟨rfl, hH⟩
  · rintro (⟨rfl, hH⟩ | ⟨rfl, hG⟩)
    · rw [wedgeInl_base_eq_wedgeInr_base, wedge_adj_inr_inr]; exact hH
    · rw [← wedgeInl_base_eq_wedgeInr_base, wedge_adj_inl_inl]; exact hG

@[simp, grind =] theorem wedge_adj_inr_inl_iff (b : V₂) (a : V₁) :
    (wedge G H v₁ v₂).Adj (wedgeInr v₁ v₂ b) (wedgeInl v₁ v₂ a) ↔
      (a = v₁ ∧ H.Adj b v₂) ∨ (b = v₂ ∧ G.Adj v₁ a) := by
  rw [adj_comm, wedge_adj_inl_inr_iff, H.adj_comm (u := v₂), G.adj_comm (u := a)]

@[simp, grind =] theorem wedge_adj_center_inl (a : V₁) :
    (wedge G H v₁ v₂).Adj (wedgeCenter v₁ v₂) (wedgeInl v₁ v₂ a) ↔ G.Adj v₁ a := by
  rw [wedgeCenter_eq_inl, wedge_adj_inl_inl]

@[simp, grind =] theorem wedge_adj_center_inr (b : V₂) :
    (wedge G H v₁ v₂).Adj (wedgeCenter v₁ v₂) (wedgeInr v₁ v₂ b) ↔ H.Adj v₂ b := by
  rw [wedgeCenter_eq_inr, wedge_adj_inr_inr]

theorem wedgeInl_toHom_center_eq :
    (Embedding.wedgeInl G H v₁ v₂).toHom v₁ = (Embedding.wedgeInr G H v₁ v₂).toHom v₂ :=
  wedgeInl_base_eq_wedgeInr_base v₁ v₂

/-- Underlying vertex map swapping the two branches of a point-wedge. -/
def wedgeSymmMap {x₁ : V₁} {x₂ : V₂} : WedgeVertex x₁ x₂ → WedgeVertex x₂ x₁ :=
  wedgeLift (wedgeInr x₂ x₁) (wedgeInl x₂ x₁) (wedgeInl_base_eq_wedgeInr_base x₂ x₁).symm

/-- Symmetry graph isomorphism `wedge G H v₁ v₂ ≃g wedge H G v₂ v₁`. -/
def wedgeSymmIso : wedge G H v₁ v₂ ≃g wedge H G v₂ v₁ where
  toFun := wedgeSymmMap
  invFun := wedgeSymmMap
  left_inv u := by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      simp [wedgeSymmMap]
  right_inv u := by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨b, rfl⟩ | ⟨a, rfl⟩ <;>
      simp [wedgeSymmMap]
  map_rel_iff' {u v} := by
    rcases wedgeVertex_eq_inl_or_inr u with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
    rcases wedgeVertex_eq_inl_or_inr v with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
    · change (wedge H G v₂ v₁).Adj (wedgeInr v₂ v₁ a₁) (wedgeInr v₂ v₁ a₂) ↔ _; simp
    · change (wedge H G v₂ v₁).Adj (wedgeInr v₂ v₁ a₁) (wedgeInl v₂ v₁ b₂) ↔ _
      simp [or_comm]
    · change (wedge H G v₂ v₁).Adj (wedgeInl v₂ v₁ b₁) (wedgeInr v₂ v₁ a₂) ↔ _
      simp [or_comm]
    · change (wedge H G v₂ v₁).Adj (wedgeInl v₂ v₁ b₁) (wedgeInl v₂ v₁ b₂) ↔ _; simp

@[simp, grind =] theorem wedgeSymmIso_inl (a : V₁) :
    wedgeSymmIso G v₁ H v₂ (wedgeInl v₁ v₂ a) = wedgeInr v₂ v₁ a := by
  simp [wedgeSymmIso, wedgeSymmMap]

@[simp, grind =] theorem wedgeSymmIso_inr (b : V₂) :
    wedgeSymmIso G v₁ H v₂ (wedgeInr v₁ v₂ b) = wedgeInl v₂ v₁ b := by
  simp [wedgeSymmIso, wedgeSymmMap]

@[simp, grind =] theorem wedgeSymmIso_symm_inl (b : V₂) :
    (wedgeSymmIso G v₁ H v₂).symm (wedgeInl v₂ v₁ b) = wedgeInr v₁ v₂ b := by
  simp [wedgeSymmIso, wedgeSymmMap]

@[simp, grind =] theorem wedgeSymmIso_symm_inr (a : V₁) :
    (wedgeSymmIso G v₁ H v₂).symm (wedgeInr v₂ v₁ a) = wedgeInl v₁ v₂ a := by
  simp [wedgeSymmIso, wedgeSymmMap]

/-- Decomposition of `WedgeVertex v₁ v₂` into `V₁` and `{b : V₂ // b ≠ v₂}`. -/
noncomputable def wedgeVertexEquivSum : WedgeVertex v₁ v₂ ≃ V₁ ⊕ {b : V₂ // b ≠ v₂} :=
  (gluingVertexEquivSum (wedgePointBotIso v₁ v₂)).trans
    (Equiv.sumCongr (Equiv.refl V₁)
      (Equiv.subtypeEquivRight fun _ ↦ Set.mem_singleton_iff.not))

@[simp, grind =] theorem wedgeVertexEquivSum_inl (a : V₁) :
    wedgeVertexEquivSum v₁ v₂ (wedgeInl v₁ v₂ a) = .inl a := rfl

@[simp, grind =] theorem wedgeVertexEquivSum_root_inr :
    wedgeVertexEquivSum v₁ v₂ (wedgeInr v₁ v₂ v₂) = .inl v₁ := by
  rw [← wedgeInl_base_eq_wedgeInr_base, wedgeVertexEquivSum_inl]

@[simp, grind =] theorem wedgeVertexEquivSum_inr_of_ne {b : V₂} (hb : b ≠ v₂) :
    wedgeVertexEquivSum v₁ v₂ (wedgeInr v₁ v₂ b) = .inr ⟨b, hb⟩ := by
  rw [wedgeVertexEquivSum, Equiv.trans_apply, wedgeInr_def,
    gluingVertexEquivSum_inr_of_notMem _ (Set.mem_singleton_iff.not.mpr hb)]; rfl

@[simp, grind =] theorem wedgeVertexEquivSum_symm_inl (a : V₁) :
    (wedgeVertexEquivSum v₁ v₂).symm (.inl a) = wedgeInl v₁ v₂ a := rfl

@[simp, grind =] theorem wedgeVertexEquivSum_symm_inr (b : {b : V₂ // b ≠ v₂}) :
    (wedgeVertexEquivSum v₁ v₂).symm (.inr b) = wedgeInr v₁ v₂ b.1 := rfl

/-- Classical `Fintype` instance on `WedgeVertex v₁ v₂` when `V₁` and `V₂` are finite. -/
noncomputable instance instFintypeWedgeVertex [Fintype V₁] [Fintype V₂] (v₁ : V₁) (v₂ : V₂) :
    Fintype (WedgeVertex v₁ v₂) := by
  classical
  exact Fintype.ofEquiv _ (wedgeVertexEquivSum v₁ v₂).symm

/-- Finite vertex-count identity for point-wedging: `|V(G ∧ H)| + 1 = |V₁| + |V₂|`. -/
theorem card_wedgeVertex_add [Fintype V₁] [Fintype V₂] :
    Fintype.card (WedgeVertex v₁ v₂) + 1 = Fintype.card V₁ + Fintype.card V₂ := by
  simpa using card_gluingVertex_add (wedgePointBotIso v₁ v₂)

/-- No embedded edge of `G` coincides with an embedded edge of `H` in `wedge G H v₁ v₂`. -/
theorem sym2_map_wedgeInl_ne_wedgeInr {e₁ : G.edgeSet} {e₂ : H.edgeSet} :
    Sym2.map (wedgeInl v₁ v₂) e₁.1 ≠ Sym2.map (wedgeInr v₁ v₂) e₂.1 := by
  rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with | _ a₁ a₂ =>
  induction e₂ using Sym2.ind with | _ b₁ b₂ =>
  intro hval; simp only [Sym2.map_mk] at hval
  have hmem : ∀ a ∈ s(a₁, a₂), wedgeInl v₁ v₂ a ∈
      s(wedgeInr v₁ v₂ b₁, wedgeInr v₁ v₂ b₂) → a = v₁ := by
    intro a _ hm; rcases Sym2.mem_iff.mp hm with h | h <;>
      exact (wedgeInl_eq_wedgeInr_iff.mp h).1
  have ha₁ := hmem a₁ (Sym2.mem_mk_left _ _) (hval ▸ Sym2.mem_mk_left _ _)
  have ha₂ := hmem a₂ (Sym2.mem_mk_right _ _) (hval ▸ Sym2.mem_mk_right _ _)
  exact he₁.ne (ha₁.trans ha₂.symm)

/-- Every edge of `wedge G H v₁ v₂` not lying in the `G`-branch comes from an edge of `H`. -/
theorem exists_inr_edge_of_not_inl {e : Sym2 (WedgeVertex v₁ v₂)}
    (he : e ∈ (wedge G H v₁ v₂).edgeSet)
    (hnot : ¬ ∃ e₁ ∈ G.edgeSet, Sym2.map (wedgeInl v₁ v₂) e₁ = e) :
    ∃ e₂ ∈ H.edgeSet, Sym2.map (wedgeInr v₁ v₂) e₂ = e := by
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet, wedge_def] at he
  rcases he with ⟨a₁, a₂, rfl, rfl, hG⟩ | ⟨b₁, b₂, rfl, rfl, hH⟩
  · exact absurd ⟨s(a₁, a₂), hG, rfl⟩ hnot
  · exact ⟨s(b₁, b₂), hH, rfl⟩

/-- Canonical equivalence decomposing the edge set of `wedge G H v₁ v₂` as
`G.edgeSet ⊕ H.edgeSet`. -/
noncomputable def wedgeEdgeEquivSum : (wedge G H v₁ v₂).edgeSet ≃ G.edgeSet ⊕ H.edgeSet where
  toFun e := by
    classical
    exact if h : ∃ e₁ ∈ G.edgeSet, Sym2.map (wedgeInl v₁ v₂) e₁ = e.1 then
      .inl ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    else
      let hr := exists_inr_edge_of_not_inl G v₁ H v₂ e.2 h
      .inr ⟨Classical.choose hr, (Classical.choose_spec hr).1⟩
  invFun
    | .inl e₁ => (Embedding.wedgeInl G H v₁ v₂).mapEdgeSet e₁
    | .inr e₂ => (Embedding.wedgeInr G H v₁ v₂).mapEdgeSet e₂
  left_inv e := by
    classical
    dsimp only; split_ifs with h
    · exact Subtype.ext (Classical.choose_spec h).2
    · exact Subtype.ext (Classical.choose_spec (exists_inr_edge_of_not_inl G v₁ H v₂ e.2 h)).2
  right_inv s := by
    classical
    rcases s with e₁ | e₂ <;> dsimp only <;> split_ifs with h
    · exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective (wedgeInl_injective v₁ v₂)
        (Classical.choose_spec h).2))
    · exact (h ⟨e₁.1, e₁.2, rfl⟩).elim
    · rcases Classical.choose_spec h with ⟨he', heq⟩
      exact absurd heq (sym2_map_wedgeInl_ne_wedgeInr G v₁ H v₂ (e₁ := ⟨_, he'⟩) (e₂ := e₂))
    · exact congrArg Sum.inr (Subtype.ext (Sym2.map.injective (wedgeInr_injective v₁ v₂)
        (Classical.choose_spec (exists_inr_edge_of_not_inl G v₁ H v₂
          ((Embedding.wedgeInr G H v₁ v₂).mapEdgeSet e₂).2 h)).2))

@[simp, grind =] theorem wedgeEdgeEquivSum_symm_inl (e : G.edgeSet) :
    (wedgeEdgeEquivSum G v₁ H v₂).symm (.inl e) =
      (Embedding.wedgeInl G H v₁ v₂).mapEdgeSet e := rfl

@[simp, grind =] theorem wedgeEdgeEquivSum_symm_inr (e : H.edgeSet) :
    (wedgeEdgeEquivSum G v₁ H v₂).symm (.inr e) =
      (Embedding.wedgeInr G H v₁ v₂).mapEdgeSet e := rfl

@[grind =] theorem wedgeEdgeEquivSum_mapEdgeSet_inl (e : G.edgeSet) :
    wedgeEdgeEquivSum G v₁ H v₂ ((Embedding.wedgeInl G H v₁ v₂).mapEdgeSet e) = .inl e :=
  (wedgeEdgeEquivSum G v₁ H v₂).apply_symm_apply (.inl e)

@[grind =] theorem wedgeEdgeEquivSum_mapEdgeSet_inr (e : H.edgeSet) :
    wedgeEdgeEquivSum G v₁ H v₂ ((Embedding.wedgeInr G H v₁ v₂).mapEdgeSet e) = .inr e :=
  (wedgeEdgeEquivSum G v₁ H v₂).apply_symm_apply (.inr e)

/-- The embedded edge sets of `G` and `H` inside `wedge G H v₁ v₂` are disjoint. -/
theorem disjoint_image_wedge_edgeSet :
    Disjoint (Sym2.map (wedgeInl v₁ v₂) '' G.edgeSet)
      (Sym2.map (wedgeInr v₁ v₂) '' H.edgeSet) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
  exact sym2_map_wedgeInl_ne_wedgeInr G v₁ H v₂ (e₁ := ⟨e₁, he₁⟩) (e₂ := ⟨e₂, he₂⟩) heq.symm

/-- Set-level edge partition of `wedge G H v₁ v₂`. -/
theorem edgeSet_wedge :
    (wedge G H v₁ v₂).edgeSet =
      Sym2.map (wedgeInl v₁ v₂) '' G.edgeSet ∪ Sym2.map (wedgeInr v₁ v₂) '' H.edgeSet := by
  ext e; constructor
  · intro he; obtain ⟨s, hs⟩ := (wedgeEdgeEquivSum G v₁ H v₂).symm.surjective ⟨e, he⟩
    have hval := congrArg Subtype.val hs; rcases s with e₁ | e₂
    · have hL : ⇑(Embedding.wedgeInl G H v₁ v₂) = wedgeInl v₁ v₂ := rfl
      rw [wedgeEdgeEquivSum_symm_inl] at hval
      change Sym2.map ⇑(Embedding.wedgeInl G H v₁ v₂) e₁.1 = e at hval
      rw [hL] at hval; exact Or.inl ⟨e₁.1, e₁.2, hval⟩
    · have hR : ⇑(Embedding.wedgeInr G H v₁ v₂) = wedgeInr v₁ v₂ := rfl
      rw [wedgeEdgeEquivSum_symm_inr] at hval
      change Sym2.map ⇑(Embedding.wedgeInr G H v₁ v₂) e₂.1 = e at hval
      rw [hR] at hval; exact Or.inr ⟨e₂.1, e₂.2, hval⟩
  · rintro (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩)
    · exact ((Embedding.wedgeInl G H v₁ v₂).mapEdgeSet ⟨e₁, he₁⟩).2
    · exact ((Embedding.wedgeInr G H v₁ v₂).mapEdgeSet ⟨e₂, he₂⟩).2

/-- Disjointness of the embedded `edgeFinset`s of `G` and `H` in `wedge G H v₁ v₂`. -/
theorem disjoint_map_edgeFinset_wedge [Fintype G.edgeSet] [Fintype H.edgeSet] :
    Disjoint (G.edgeFinset.map (Embedding.wedgeInl G H v₁ v₂).toEmbedding.sym2Map)
      (H.edgeFinset.map (Embedding.wedgeInr G H v₁ v₂).toEmbedding.sym2Map) := by
  rw [Finset.disjoint_left]; intro e h₁ h₂; rw [Finset.mem_map] at h₁ h₂
  rcases h₁ with ⟨e₁, he₁, rfl⟩; rcases h₂ with ⟨e₂, he₂, heq⟩
  exact Set.disjoint_left.mp (disjoint_image_wedge_edgeSet G v₁ H v₂)
    ⟨e₁, mem_edgeFinset.mp he₁, rfl⟩ ⟨e₂, mem_edgeFinset.mp he₂, heq⟩

/-- Disjoint-union decomposition of `(wedge G H v₁ v₂).edgeFinset`. -/
theorem edgeFinset_wedge_eq_disjUnion [Fintype (wedge G H v₁ v₂).edgeSet]
    [Fintype G.edgeSet] [Fintype H.edgeSet] :
    (wedge G H v₁ v₂).edgeFinset =
      (G.edgeFinset.map (Embedding.wedgeInl G H v₁ v₂).toEmbedding.sym2Map).disjUnion
        (H.edgeFinset.map (Embedding.wedgeInr G H v₁ v₂).toEmbedding.sym2Map)
        (disjoint_map_edgeFinset_wedge G v₁ H v₂) := by
  ext e
  simp only [mem_edgeFinset, Finset.mem_disjUnion, Finset.mem_map, Function.Embedding.sym2Map_apply,
    edgeSet_wedge, Set.mem_union, Set.mem_image]
  have hL : ⇑(Embedding.wedgeInl G H v₁ v₂).toEmbedding = wedgeInl v₁ v₂ := rfl
  have hR : ⇑(Embedding.wedgeInr G H v₁ v₂).toEmbedding = wedgeInr v₁ v₂ := rfl
  rw [hL, hR]

/-- `Finset.image` union decomposition of `(wedge G H v₁ v₂).edgeFinset`. -/
theorem edgeFinset_wedge_eq_image_union [DecidableEq (WedgeVertex v₁ v₂)]
    [Fintype (wedge G H v₁ v₂).edgeSet] [Fintype G.edgeSet] [Fintype H.edgeSet] :
    (wedge G H v₁ v₂).edgeFinset =
      G.edgeFinset.image (Sym2.map (wedgeInl v₁ v₂)) ∪
        H.edgeFinset.image (Sym2.map (wedgeInr v₁ v₂)) := by
  rw [edgeFinset_wedge_eq_disjUnion, Finset.disjUnion_eq_union, Finset.map_eq_image,
    Finset.map_eq_image]
  rfl

/-- Finite edge-count identity for point-wedging: `|E(G ∧ H)| = |E(G)| + |E(H)|`. -/
theorem card_edgeFinset_wedge [Fintype (wedge G H v₁ v₂).edgeSet]
    [Fintype G.edgeSet] [Fintype H.edgeSet] :
    (wedge G H v₁ v₂).edgeFinset.card = G.edgeFinset.card + H.edgeFinset.card := by
  rw [edgeFinset_wedge_eq_disjUnion, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

/-- Multiplicative edge-weight factorization across `wedge G H v₁ v₂`. -/
@[to_additive /-- Additive edge-weight decomposition across `wedge G H v₁ v₂`. -/]
theorem prod_edgeFinset_wedge [Fintype (wedge G H v₁ v₂).edgeSet]
    [Fintype G.edgeSet] [Fintype H.edgeSet]
    {R : Type*} [CommMonoid R] (f : Sym2 (WedgeVertex v₁ v₂) → R) :
    ∏ e ∈ (wedge G H v₁ v₂).edgeFinset, f e =
      (∏ e ∈ G.edgeFinset, f (Sym2.map (wedgeInl v₁ v₂) e)) *
        (∏ e ∈ H.edgeFinset, f (Sym2.map (wedgeInr v₁ v₂) e)) := by
  rw [edgeFinset_wedge_eq_disjUnion, Finset.prod_disjUnion, Finset.prod_map, Finset.prod_map]
  rfl

/-- Multiplicative `sym2Weight` factorization across `wedge G H v₁ v₂`. -/
@[to_additive /-- Additive `sym2Weight` decomposition across `wedge G H v₁ v₂`. -/]
theorem prod_edgeFinset_wedge_sym2Weight [Fintype (wedge G H v₁ v₂).edgeSet]
    [Fintype G.edgeSet] [Fintype H.edgeSet]
    {R : Type*} [CommMonoid R] {w : WedgeVertex v₁ v₂ → WedgeVertex v₁ v₂ → R}
    (hw : ∀ u v, w u v = w v u) :
    ∏ e ∈ (wedge G H v₁ v₂).edgeFinset, sym2Weight w e =
      (∏ e ∈ G.edgeFinset,
        sym2Weight (fun a₁ a₂ ↦ w (wedgeInl v₁ v₂ a₁) (wedgeInl v₁ v₂ a₂)) e) *
      (∏ e ∈ H.edgeFinset,
        sym2Weight (fun b₁ b₂ ↦ w (wedgeInr v₁ v₂ b₁) (wedgeInr v₁ v₂ b₂)) e) := by
  rw [prod_edgeFinset_wedge]
  congr 1
  · exact Finset.prod_congr rfl fun e _ ↦ sym2Weight_map_of_symm (wedgeInl v₁ v₂) hw e
  · exact Finset.prod_congr rfl fun e _ ↦ sym2Weight_map_of_symm (wedgeInr v₁ v₂) hw e

end PointWedge

/-! ### 2. Retractions and Spanning-Tree Decomposition of Wedges -/

section WedgeTrees

variable {V₁ V₂ : Type*} (G : SimpleGraph V₁) (v₁ : V₁) (H : SimpleGraph V₂) (v₂ : V₂)

/-- Retraction `WedgeVertex v₁ v₂ → V₁` collapsing the `H`-branch onto `v₁`. -/
def wedgeProjLeft : WedgeVertex v₁ v₂ → V₁ :=
  wedgeLift id (fun _ ↦ v₁) rfl

/-- Retraction `WedgeVertex v₁ v₂ → V₂` collapsing the `G`-branch onto `v₂`. -/
def wedgeProjRight : WedgeVertex v₁ v₂ → V₂ :=
  wedgeLift (fun _ ↦ v₂) id rfl

@[simp, grind =] theorem wedgeProjLeft_inl (a : V₁) :
    wedgeProjLeft v₁ v₂ (wedgeInl v₁ v₂ a) = a := wedgeLift_inl _ _ _ a

@[simp, grind =] theorem wedgeProjLeft_inr (b : V₂) :
    wedgeProjLeft v₁ v₂ (wedgeInr v₁ v₂ b) = v₁ := wedgeLift_inr _ _ _ b

@[simp, grind =] theorem wedgeProjRight_inl (a : V₁) :
    wedgeProjRight v₁ v₂ (wedgeInl v₁ v₂ a) = v₂ := wedgeLift_inl _ _ _ a

@[simp, grind =] theorem wedgeProjRight_inr (b : V₂) :
    wedgeProjRight v₁ v₂ (wedgeInr v₁ v₂ b) = b := wedgeLift_inr _ _ _ b

/-- Point-wedging a spanning tree of `G` and a spanning tree of `H` yields a spanning tree of
`wedge G H v₁ v₂`. -/
def wedgeSpanningTree (T₁ : G.SpanningTree) (T₂ : H.SpanningTree) :
    (wedge G H v₁ v₂).SpanningTree where
  toSimpleGraph := wedge T₁.toSimpleGraph T₂.toSimpleGraph v₁ v₂
  le := wedge_mono T₁.le T₂.le v₁ v₂
  isTree := wedge_isTree_iff.mpr ⟨T₁.isTree, T₂.isTree⟩

@[simp]
theorem wedgeSpanningTree_toSimpleGraph (T₁ : G.SpanningTree) (T₂ : H.SpanningTree) :
    (wedgeSpanningTree G v₁ H v₂ T₁ T₂).toSimpleGraph =
      wedge T₁.toSimpleGraph T₂.toSimpleGraph v₁ v₂ := rfl

/-- Pulling back a spanning tree of `wedge G H v₁ v₂` along `wedgeInl` is connected. -/
theorem SpanningTree.connected_comap_wedgeInl (T : (wedge G H v₁ v₂).SpanningTree) :
    (T.toSimpleGraph.comap (wedgeInl v₁ v₂)).Connected := by
  refine (connected_iff _).mpr ⟨fun a₁ a₂ ↦ ?_, ⟨v₁⟩⟩
  obtain ⟨p⟩ := T.isTree.connected (wedgeInl v₁ v₂ a₁) (wedgeInl v₁ v₂ a₂)
  suffices h : ∀ {u w : WedgeVertex v₁ v₂}, T.toSimpleGraph.Walk u w →
      (T.toSimpleGraph.comap (wedgeInl v₁ v₂)).Reachable
        (wedgeProjLeft v₁ v₂ u) (wedgeProjLeft v₁ v₂ w) by simpa using h p
  intro u w q; induction q with
  | nil => exact Reachable.rfl
  | @cons x y _ hxy _ ih =>
    rcases (wedge_def (K := G) (L := H)).mp (T.le hxy) with
      ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩
    · exact Reachable.trans (Adj.reachable (by simpa using hxy)) ih
    · simpa using ih

/-- Pulling back a spanning tree of `wedge G H v₁ v₂` along `wedgeInr` is connected. -/
theorem SpanningTree.connected_comap_wedgeInr (T : (wedge G H v₁ v₂).SpanningTree) :
    (T.toSimpleGraph.comap (wedgeInr v₁ v₂)).Connected := by
  refine (connected_iff _).mpr ⟨fun b₁ b₂ ↦ ?_, ⟨v₂⟩⟩
  obtain ⟨p⟩ := T.isTree.connected (wedgeInr v₁ v₂ b₁) (wedgeInr v₁ v₂ b₂)
  suffices h : ∀ {u w : WedgeVertex v₁ v₂}, T.toSimpleGraph.Walk u w →
      (T.toSimpleGraph.comap (wedgeInr v₁ v₂)).Reachable
        (wedgeProjRight v₁ v₂ u) (wedgeProjRight v₁ v₂ w) by simpa using h p
  intro u w q; induction q with
  | nil => exact Reachable.rfl
  | @cons x y _ hxy _ ih =>
    rcases (wedge_def (K := G) (L := H)).mp (T.le hxy) with
      ⟨_, _, rfl, rfl, _⟩ | ⟨_, _, rfl, rfl, _⟩
    · simpa using ih
    · exact Reachable.trans (Adj.reachable (by simpa using hxy)) ih

/-- **Spanning-tree decomposition of wedges**: spanning trees of `wedge G H v₁ v₂` are in
explicit bijection with pairs `(T₁, T₂) : G.SpanningTree × H.SpanningTree`. -/
def wedgeSpanningTreeEquiv :
    (wedge G H v₁ v₂).SpanningTree ≃ G.SpanningTree × H.SpanningTree where
  toFun T :=
    (⟨T.toSimpleGraph.comap (wedgeInl v₁ v₂),
      fun _ _ h ↦ (wedge_adj_inl_inl _ _).mp (T.le h),
      ⟨T.connected_comap_wedgeInl G v₁ H v₂,
        T.isTree.isAcyclic.of_comap ⟨wedgeInl v₁ v₂, wedgeInl_injective v₁ v₂⟩⟩⟩,
     ⟨T.toSimpleGraph.comap (wedgeInr v₁ v₂),
      fun _ _ h ↦ (wedge_adj_inr_inr _ _).mp (T.le h),
      ⟨T.connected_comap_wedgeInr G v₁ H v₂,
        T.isTree.isAcyclic.of_comap ⟨wedgeInr v₁ v₂, wedgeInr_injective v₁ v₂⟩⟩⟩)
  invFun p := wedgeSpanningTree G v₁ H v₂ p.1 p.2
  left_inv T := by
    apply SpanningTree.ext; ext u w; constructor
    · intro h
      rcases (wedge_def (K := T.toSimpleGraph.comap (wedgeInl v₁ v₂))
          (L := T.toSimpleGraph.comap (wedgeInr v₁ v₂))).mp h with
        ⟨_, _, rfl, rfl, h1⟩ | ⟨_, _, rfl, rfl, h2⟩
      · exact h1
      · exact h2
    · intro h
      rcases (wedge_def (K := G) (L := H)).mp (T.le h) with
        ⟨a₁, a₂, rfl, rfl, _⟩ | ⟨b₁, b₂, rfl, rfl, _⟩
      · exact (wedge_adj_inl_inl a₁ a₂).mpr h
      · exact (wedge_adj_inr_inr b₁ b₂).mpr h
  right_inv p := by
    ext a₁ a₂
    · exact wedge_adj_inl_inl a₁ a₂
    · exact wedge_adj_inr_inr a₁ a₂

@[simp] theorem wedgeSpanningTreeEquiv_apply_fst_toSimpleGraph
    (T : (wedge G H v₁ v₂).SpanningTree) :
    (wedgeSpanningTreeEquiv G v₁ H v₂ T).1.toSimpleGraph =
      T.toSimpleGraph.comap (wedgeInl v₁ v₂) := rfl

@[simp] theorem wedgeSpanningTreeEquiv_apply_snd_toSimpleGraph
    (T : (wedge G H v₁ v₂).SpanningTree) :
    (wedgeSpanningTreeEquiv G v₁ H v₂ T).2.toSimpleGraph =
      T.toSimpleGraph.comap (wedgeInr v₁ v₂) := rfl

@[simp] theorem wedgeSpanningTreeEquiv_symm_apply (p : G.SpanningTree × H.SpanningTree) :
    (wedgeSpanningTreeEquiv G v₁ H v₂).symm p = wedgeSpanningTree G v₁ H v₂ p.1 p.2 := rfl

@[simp] theorem wedgeSpanningTreeEquiv_wedgeSpanningTree
    (T₁ : G.SpanningTree) (T₂ : H.SpanningTree) :
    wedgeSpanningTreeEquiv G v₁ H v₂ (wedgeSpanningTree G v₁ H v₂ T₁ T₂) = (T₁, T₂) :=
  (wedgeSpanningTreeEquiv G v₁ H v₂).apply_symm_apply (T₁, T₂)

/-- Product formula for the number of spanning trees of a point-wedge (`Nat.card`). -/
theorem natCard_spanningTree_wedge :
    Nat.card (wedge G H v₁ v₂).SpanningTree =
      Nat.card G.SpanningTree * Nat.card H.SpanningTree := by
  rw [Nat.card_congr (wedgeSpanningTreeEquiv G v₁ H v₂), Nat.card_prod]

/-- Product formula for the number of spanning trees of a point-wedge (`Fintype.card`). -/
theorem card_spanningTree_wedge [Fintype V₁] [Fintype V₂] :
    Fintype.card (wedge G H v₁ v₂).SpanningTree =
      Fintype.card G.SpanningTree * Fintype.card H.SpanningTree := by
  rw [Fintype.card_congr (wedgeSpanningTreeEquiv G v₁ H v₂), Fintype.card_prod]

/-- Every tree has a unique spanning tree (itself). -/
@[instance_reducible]
def IsTree.uniqueSpanningTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    Unique T.SpanningTree where
  default := ⟨T, le_rfl, hT⟩
  uniq S := SpanningTree.ext (le_antisymm S.le
    ((isTree_iff_minimal_connected.mp hT).2 S.isTree.connected S.le))

/-- A tree has exactly `1` spanning tree. -/
theorem IsTree.card_spanningTree {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) :
    Fintype.card T.SpanningTree = 1 :=
  let _ : Unique T.SpanningTree := hT.uniqueSpanningTree
  Fintype.card_unique

end WedgeTrees

/-! ### 3. Unique Geodesic Paths on Wedged Trees -/

section WedgeUniquePath

variable {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {v₁ : V₁} {T₂ : SimpleGraph V₂} {v₂ : V₂}

/-- The unique simple path between two left-branch vertices of a wedged tree `T₁ ∧ T₂` stays
inside `T₁` via `Embedding.wedgeInl`. -/
theorem IsTree.uniquePath_wedge_inl_inl (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r x : V₁) :
    (wedge_isTree_iff (K := T₁) (L := T₂) (v₁ := v₁) (v₂ := v₂).mpr ⟨hT₁, hT₂⟩).uniquePath
      (wedgeInl v₁ v₂ r) (wedgeInl v₁ v₂ x) =
      (hT₁.uniquePath r x).map (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom :=
  ((wedge_isTree_iff (K := T₁) (L := T₂) (v₁ := v₁) (v₂ := v₂).mpr
    ⟨hT₁, hT₂⟩).uniquePath_eq_of_isPath
    ((hT₁.uniquePath_isPath r x).map (f := (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom)
      (wedgeInl_injective v₁ v₂))).symm

/-- The unique simple path between two right-branch vertices of a wedged tree `T₁ ∧ T₂` stays
inside `T₂` via `Embedding.wedgeInr`. -/
theorem IsTree.uniquePath_wedge_inr_inr (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (y₁ y₂ : V₂) :
    (wedge_isTree_iff (K := T₁) (L := T₂) (v₁ := v₁) (v₂ := v₂).mpr ⟨hT₁, hT₂⟩).uniquePath
      (wedgeInr v₁ v₂ y₁) (wedgeInr v₁ v₂ y₂) =
      (hT₂.uniquePath y₁ y₂).map (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom :=
  ((wedge_isTree_iff (K := T₁) (L := T₂) (v₁ := v₁) (v₂ := v₂).mpr
    ⟨hT₁, hT₂⟩).uniquePath_eq_of_isPath
    ((hT₂.uniquePath_isPath y₁ y₂).map (f := (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom)
      (wedgeInr_injective v₁ v₂))).symm

private lemma isPath_wedge_inl_append_inr {r : V₁} {y : V₂} {p₁ : T₁.Walk r v₁}
    {p₂ : T₂.Walk v₂ y} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) :
    ((p₁.map (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom).append
      ((p₂.map (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom).copy
        (wedgeInl_toHom_center_eq T₁ v₁ T₂ v₂).symm rfl)).IsPath := by
  let q₁ := p₁.map (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom
  let q₂ := (p₂.map (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom).copy
    (wedgeInl_toHom_center_eq T₁ v₁ T₂ v₂).symm rfl
  have hq₁ : q₁.IsPath := hp₁.map (f := (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom)
    (wedgeInl_injective v₁ v₂)
  have hq₂ : q₂.IsPath := (Walk.isPath_copy _ _ _).mpr
    (hp₂.map (f := (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom) (wedgeInr_injective v₁ v₂))
  have hdisj : q₁.support.Disjoint q₂.support.tail := by
    rw [List.disjoint_left]; intro z hz₁ hz₂
    simp only [q₁, Walk.support_map, List.mem_map] at hz₁; obtain ⟨a, -, rfl⟩ := hz₁
    have hsupp₂ : q₂.support = (p₂.map (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom).support :=
      Walk.support_copy _ _ _
    rw [hsupp₂, Walk.support_map, ← List.map_tail, List.mem_map] at hz₂
    obtain ⟨b, hb, hEq⟩ := hz₂
    have hbv₂ : b = v₂ := (wedgeInr_eq_wedgeInl_iff.mp hEq).2
    have hnodup := hp₂.support_nodup
    cases p₂ with
    | nil => simp at hb
    | cons _ _ =>
      rw [Walk.support_cons, List.nodup_cons] at hnodup
      rw [Walk.support_cons, List.tail_cons, hbv₂] at hb; exact hnodup.1 hb
  exact (Walk.isPath_append q₁ q₂).mpr ⟨hq₁, hq₂.tail, hdisj⟩

private lemma isPath_wedge_inr_append_inl {y : V₂} {r : V₁} {p₂ : T₂.Walk y v₂}
    {p₁ : T₁.Walk v₁ r} (hp₂ : p₂.IsPath) (hp₁ : p₁.IsPath) :
    ((p₂.map (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom).append
      ((p₁.map (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom).copy
        (wedgeInl_toHom_center_eq T₁ v₁ T₂ v₂) rfl)).IsPath := by
  let q₂ := p₂.map (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom
  let q₁ := (p₁.map (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom).copy
    (wedgeInl_toHom_center_eq T₁ v₁ T₂ v₂) rfl
  have hq₂ : q₂.IsPath := hp₂.map (f := (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom)
    (wedgeInr_injective v₁ v₂)
  have hq₁ : q₁.IsPath := (Walk.isPath_copy _ _ _).mpr
    (hp₁.map (f := (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom) (wedgeInl_injective v₁ v₂))
  have hdisj : q₂.support.Disjoint q₁.support.tail := by
    rw [List.disjoint_left]; intro z hz₂ hz₁
    simp only [q₂, Walk.support_map, List.mem_map] at hz₂; obtain ⟨b, -, rfl⟩ := hz₂
    have hsupp₁ : q₁.support = (p₁.map (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom).support :=
      Walk.support_copy _ _ _
    rw [hsupp₁, Walk.support_map, ← List.map_tail, List.mem_map] at hz₁
    obtain ⟨a, ha, hEq⟩ := hz₁
    have hav₁ : a = v₁ := (wedgeInl_eq_wedgeInr_iff.mp hEq).1
    have hnodup := hp₁.support_nodup
    cases p₁ with
    | nil => simp at ha
    | cons _ _ =>
      rw [Walk.support_cons, List.nodup_cons] at hnodup
      rw [Walk.support_cons, List.tail_cons, hav₁] at ha; exact hnodup.1 ha
  exact (Walk.isPath_append q₂ q₁).mpr ⟨hq₂, hq₁.tail, hdisj⟩

/-- The unique simple path from a left-branch root `wedgeInl v₁ v₂ r` to a right-branch vertex
`wedgeInr v₁ v₂ y` in a wedged tree `wedge T₁ T₂ v₁ v₂` is the concatenation of `uniquePath r v₁`
in `T₁` and `uniquePath v₂ y` in `T₂` across the wedge point. -/
theorem IsTree.uniquePath_wedge_inl_inr (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r : V₁) (y : V₂) :
    (wedge_isTree_iff (K := T₁) (L := T₂) (v₁ := v₁) (v₂ := v₂).mpr ⟨hT₁, hT₂⟩).uniquePath
      (wedgeInl v₁ v₂ r) (wedgeInr v₁ v₂ y) =
      ((hT₁.uniquePath r v₁).map (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom).append
        (((hT₂.uniquePath v₂ y).map (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom).copy
          (wedgeInl_toHom_center_eq T₁ v₁ T₂ v₂).symm rfl) :=
  ((wedge_isTree_iff (K := T₁) (L := T₂) (v₁ := v₁) (v₂ := v₂).mpr
    ⟨hT₁, hT₂⟩).uniquePath_eq_of_isPath
    (isPath_wedge_inl_append_inr (hT₁.uniquePath_isPath r v₁)
      (hT₂.uniquePath_isPath v₂ y))).symm

/-- Reverse form of `IsTree.uniquePath_wedge_inl_inr` from a right-branch vertex
`wedgeInr v₁ v₂ y` to a left-branch root `wedgeInl v₁ v₂ r`. -/
theorem IsTree.uniquePath_wedge_inr_inl (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (y : V₂) (r : V₁) :
    (wedge_isTree_iff (K := T₁) (L := T₂) (v₁ := v₁) (v₂ := v₂).mpr ⟨hT₁, hT₂⟩).uniquePath
      (wedgeInr v₁ v₂ y) (wedgeInl v₁ v₂ r) =
      ((hT₂.uniquePath y v₂).map (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom).append
        (((hT₁.uniquePath v₁ r).map (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom).copy
          (wedgeInl_toHom_center_eq T₁ v₁ T₂ v₂) rfl) :=
  ((wedge_isTree_iff (K := T₁) (L := T₂) (v₁ := v₁) (v₂ := v₂).mpr
    ⟨hT₁, hT₂⟩).uniquePath_eq_of_isPath
    (isPath_wedge_inr_append_inl (hT₂.uniquePath_isPath y v₂)
      (hT₁.uniquePath_isPath v₁ r))).symm

/-- In a wedged tree `wedge T₁ T₂ v₁ v₂`, distances within the `T₁`-branch coincide with
`T₁.dist`. -/
theorem IsTree.dist_wedge_inl_inl (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r x : V₁) :
    (wedge T₁ T₂ v₁ v₂).dist (wedgeInl v₁ v₂ r) (wedgeInl v₁ v₂ x) = T₁.dist r x := by
  let hW := wedge_isTree_iff (K := T₁) (L := T₂) (v₁ := v₁) (v₂ := v₂).mpr ⟨hT₁, hT₂⟩
  have h1 : ((hT₁.uniquePath r x).map (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom).length =
      T₁.dist r x := by
    rw [Walk.length_map, hT₁.uniquePath_length_eq_dist]
  have h2 := congrArg Walk.length (hT₁.uniquePath_wedge_inl_inl (v₁ := v₁) (v₂ := v₂) hT₂ r x)
  exact (hW.uniquePath_length_eq_dist _ _).symm.trans (h2.trans h1)

/-- In a wedged tree `wedge T₁ T₂ v₁ v₂`, distances across branches equal the sum of distances to
the wedge point. -/
theorem IsTree.dist_wedge_inl_inr (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r : V₁) (y : V₂) :
    (wedge T₁ T₂ v₁ v₂).dist (wedgeInl v₁ v₂ r) (wedgeInr v₁ v₂ y) =
      T₁.dist r v₁ + T₂.dist v₂ y := by
  let hW := wedge_isTree_iff (K := T₁) (L := T₂) (v₁ := v₁) (v₂ := v₂).mpr ⟨hT₁, hT₂⟩
  have h1 : (((hT₁.uniquePath r v₁).map (Embedding.wedgeInl T₁ T₂ v₁ v₂).toHom).append
      (((hT₂.uniquePath v₂ y).map (Embedding.wedgeInr T₁ T₂ v₁ v₂).toHom).copy
        (wedgeInl_toHom_center_eq T₁ v₁ T₂ v₂).symm rfl)).length =
      T₁.dist r v₁ + T₂.dist v₂ y := by
    rw [Walk.length_append, Walk.length_copy, Walk.length_map, Walk.length_map,
      hT₁.uniquePath_length_eq_dist, hT₂.uniquePath_length_eq_dist]
  have h2 := congrArg Walk.length (hT₁.uniquePath_wedge_inl_inr (v₁ := v₁) (v₂ := v₂) hT₂ r y)
  exact (hW.uniquePath_length_eq_dist _ _).symm.trans (h2.trans h1)

end WedgeUniquePath

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Deleting any single edge from `cycleGraph 3` yields a tree. -/
theorem isTree_cycleThree_deleteEdge (e : (cycleGraph 3).edgeFinset) :
    ((cycleGraph 3).deleteEdges {e.1}).IsTree := by
  have he := mem_edgeFinset.mp e.2
  induction hval : e.1 using Sym2.ind with | _ x y =>
  have hxy : (cycleGraph 3).Adj x y := by simpa [hval] using he
  let z : Fin 3 := -(x + y)
  have hzx : z ≠ x := by
    fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | decide
  have hzy : z ≠ y := by
    fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | decide
  have hzu : ((cycleGraph 3).deleteEdges {s(x, y)}).IsUniversal z := by
    intro w hzw; rw [deleteEdges_adj, cycleGraph_three_eq_top, top_adj]
    refine ⟨hzw, fun hmem ↦ ?_⟩
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hzx h1
    · exact hzy h1
  rw [isTree_iff_connected_and_card]
  refine ⟨Connected.of_isUniversal hzu, ?_⟩
  have hemem : s(x, y) ∈ (cycleGraph 3).edgeFinset := by rw [mem_edgeFinset, ← hval]; exact he
  have hcardC : (cycleGraph 3).edgeFinset.card = 3 := by decide
  have hedg : ((cycleGraph 3).deleteEdges {s(x, y)}).edgeFinset =
      (cycleGraph 3).edgeFinset.erase s(x, y) := by
    ext e'; rw [mem_edgeFinset, edgeSet_deleteEdges, Finset.mem_erase, mem_edgeFinset,
      Set.mem_sdiff, Set.mem_singleton_iff, and_comm]
  have hcardD : ((cycleGraph 3).deleteEdges {s(x, y)}).edgeFinset.card = 2 := by
    rw [hedg, Finset.card_erase_of_mem hemem, hcardC]
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, hcardD, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Explicit bijection between spanning trees of `cycleGraph 3` and its `3` edges (each
spanning tree is obtained by deleting one edge). -/
noncomputable def cycleThreeSpanningTreeEquivEdgeFinset :
    (cycleGraph 3).SpanningTree ≃ (cycleGraph 3).edgeFinset := by
  classical
  let f : (cycleGraph 3).edgeFinset → (cycleGraph 3).SpanningTree := fun e ↦
    ⟨(cycleGraph 3).deleteEdges {e.1}, deleteEdges_le _, isTree_cycleThree_deleteEdge e⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro e₁ e₂ h
    have heq := congrArg (fun T : (cycleGraph 3).SpanningTree ↦ T.toSimpleGraph.edgeSet) h
    have hnot : e₁.1 ∉ ((cycleGraph 3).deleteEdges {e₁.1}).edgeSet := by simp
    have hnot' : e₁.1 ∉ ((cycleGraph 3).deleteEdges {e₂.1}).edgeSet := by
      change e₁.1 ∉ (f e₁).toSimpleGraph.edgeSet at hnot
      change e₁.1 ∉ (f e₂).toSimpleGraph.edgeSet
      rwa [← heq]
    have he₁ : e₁.1 ∈ (cycleGraph 3).edgeSet := mem_edgeFinset.mp e₁.2
    simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
      not_and, not_not] at hnot'
    exact Subtype.ext (hnot' he₁)
  · intro T
    have hsub : T.toSimpleGraph.edgeFinset ⊆ (cycleGraph 3).edgeFinset := edgeFinset_mono T.le
    have hcardT : T.toSimpleGraph.edgeFinset.card = 2 := by
      have h := T.isTree.card_edgeFinset; rw [Fintype.card_fin] at h; omega
    have hcardC : (cycleGraph 3).edgeFinset.card = 3 := by decide
    have hsdiff : ((cycleGraph 3).edgeFinset \ T.toSimpleGraph.edgeFinset).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hcardC, hcardT]
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hsdiff
    have heC : e ∈ (cycleGraph 3).edgeFinset := by
      have hm : e ∈ (cycleGraph 3).edgeFinset \ T.toSimpleGraph.edgeFinset := by rw [he]; simp
      exact (Finset.mem_sdiff.mp hm).1
    refine ⟨⟨e, heC⟩, SpanningTree.ext (edgeFinset_inj.mp ?_)⟩
    ext e'
    rw [mem_edgeFinset, mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨he'C, hne⟩
      by_contra hnot
      have hm : e' ∈ (cycleGraph 3).edgeFinset \ T.toSimpleGraph.edgeFinset :=
        Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr he'C, mt mem_edgeFinset.mp hnot⟩
      rw [he, Finset.mem_singleton] at hm
      exact hne hm
    · intro he'
      refine ⟨mem_edgeFinset.mp (hsub (mem_edgeFinset.mpr he')), fun hee ↦ ?_⟩
      subst hee
      have hm : e' ∈ (cycleGraph 3).edgeFinset \ T.toSimpleGraph.edgeFinset := by rw [he]; simp
      exact (Finset.mem_sdiff.mp hm).2 (mem_edgeFinset.mpr he')

/-- `cycleGraph 3` has exactly `3` spanning trees. -/
theorem card_spanningTree_cycleGraph_three :
    Fintype.card (cycleGraph 3).SpanningTree = 3 := by
  rw [Fintype.card_congr cycleThreeSpanningTreeEquivEdgeFinset, Fintype.card_coe]; decide

/-- `pathGraph 2` has a unique spanning tree. -/
theorem card_spanningTree_pathGraph_two : Fintype.card (pathGraph 2).SpanningTree = 1 :=
  (isTree_pathGraph_add_one 1).card_spanningTree

/-- Concrete witness: wedging `cycleGraph 3` (at `0`) and `pathGraph 2` (at `0`) produces a
`4`-vertex graph. -/
theorem card_wedgeVertex_cycleThree_pathTwo :
    Fintype.card (WedgeVertex (0 : Fin 3) (0 : Fin 2)) = 4 := by
  have h := card_wedgeVertex_add (0 : Fin 3) (0 : Fin 2)
  rw [Fintype.card_fin, Fintype.card_fin] at h; omega

/-- Concrete witness: wedging `cycleGraph 3` and `pathGraph 2` yields a connected graph. -/
theorem connected_wedge_cycleThree_pathTwo :
    (wedge (cycleGraph 3) (pathGraph 2) (0 : Fin 3) (0 : Fin 2)).Connected :=
  connected_wedge_iff.mpr ⟨connected_cycleGraph_add_one (n := 2), connected_pathGraph_add_one 1⟩

/-- Negative witness: `wedge (cycleGraph 3) (pathGraph 2) 0 0` is neither acyclic nor a tree. -/
theorem not_isTree_wedge_cycleThree_pathTwo :
    ¬ (wedge (cycleGraph 3) (pathGraph 2) (0 : Fin 3) (0 : Fin 2)).IsAcyclic ∧
      ¬ (wedge (cycleGraph 3) (pathGraph 2) (0 : Fin 3) (0 : Fin 2)).IsTree := by
  have hcyc : ¬ (cycleGraph 3).IsAcyclic := fun h ↦ h (cycleGraph.cycle 0) cycleGraph.isCycle_cycle
  exact ⟨fun h ↦ hcyc (wedge_isAcyclic_iff.mp h).1,
    fun h ↦ hcyc (wedge_isTree_iff.mp h).1.isAcyclic⟩

/-- Concrete witness: `wedge (cycleGraph 3) (pathGraph 2) 0 0` has `3` spanning trees. -/
theorem card_spanningTree_wedge_cycleThree_pathTwo :
    Fintype.card (wedge (cycleGraph 3) (pathGraph 2) (0 : Fin 3) (0 : Fin 2)).SpanningTree = 3 := by
  rw [card_spanningTree_wedge, card_spanningTree_cycleGraph_three, card_spanningTree_pathGraph_two]

/-- Positive tree-wedge witness on `[Nontrivial] Fin 2`: wedging two copies of `pathGraph 2`
yields a `3`-vertex tree with `1` spanning tree and distance `2` between opposite endpoints. -/
theorem isTree_wedge_pathGraph_two_pathGraph_two :
    (wedge (pathGraph 2) (pathGraph 2) (1 : Fin 2) (0 : Fin 2)).IsTree ∧
      Fintype.card (WedgeVertex (1 : Fin 2) (0 : Fin 2)) = 3 ∧
      Fintype.card
        (wedge (pathGraph 2) (pathGraph 2) (1 : Fin 2) (0 : Fin 2)).SpanningTree = 1 := by
  have hT : (wedge (pathGraph 2) (pathGraph 2) (1 : Fin 2) (0 : Fin 2)).IsTree :=
    wedge_isTree_iff.mpr ⟨isTree_pathGraph_add_one 1, isTree_pathGraph_add_one 1⟩
  have hcard : Fintype.card (WedgeVertex (1 : Fin 2) (0 : Fin 2)) = 3 := by
    have h := card_wedgeVertex_add (1 : Fin 2) (0 : Fin 2)
    rw [Fintype.card_fin] at h; omega
  exact ⟨hT, hcard, hT.card_spanningTree⟩

/-- Distance check on `wedge (pathGraph 2) (pathGraph 2) 1 0`: the outer endpoints lie at
distance `2`. -/
theorem dist_wedge_pathGraph_two_endpoints :
    (wedge (pathGraph 2) (pathGraph 2) (1 : Fin 2) (0 : Fin 2)).dist
      (wedgeInl (1 : Fin 2) (0 : Fin 2) 0) (wedgeInr (1 : Fin 2) (0 : Fin 2) 1) = 2 := by
  have hT := isTree_pathGraph_add_one 1; rw [hT.dist_wedge_inl_inr hT 0 1]
  have h01 : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  rw [dist_eq_one_iff_adj.mpr h01]

end Witnesses
end SimpleGraph
