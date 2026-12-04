module

public import PaperLib.Combinatorics.Digraph.PhylogeneticNetwork.Defs

/-!
# Phylogenetic Trees: Minimum-Taxon Node Labeling and Lineage Taxon Strings

This module develops the canonical node-labeling and lineage-taxon-string (LTS) theory of
phylogenetic trees (`T : PhylogeneticNetwork V X` with `T.IsTree`) over a linearly ordered
taxon type `[LinearOrder X]`:

1. **Minimum-taxon and Zhang node labeling** (`taxaBelow`, `minTaxon`, `nodeLabel`):
   every vertex `v` carries `N.minTaxon v`, the minimum taxon below `v`; on a tree `hT : T.IsTree`,
   `T.nodeLabel hT` assigns `T.minTaxon T.root` to the root, the taxon itself to leaves, and
   `max (T.minTaxon c₁) (T.minTaxon c₂)` to each tree node with children `c₁ ≠ c₂`, yielding a
   bijection `T.internalEquiv hT : {v : V // ¬ T.IsLeaf v} ≃ X` (`bijOn_nodeLabel_internal`,
   `existsUnique_internal_nodeLabel_eq`).
2. **Lineage taxon strings** (`T.lts hT x`):
   the list of `nodeLabel` values along the strictly intermediate vertices of the unique directed
   path from the unique internal node labeled `x` to `T.taxonVertex x`, satisfying **(C1)**
   (`lts_c1`), **(C2)** (`lts_c2`), duplicate-freeness (`lts_nodup`), disjointness across distinct
   taxa (`lts_disjoint`), exact partition of non-minimum taxa (`existsUnique_mem_lts_of_lt`),
   total-length identity (`sum_length_lts_eq_card_sub_one`), and isomorphism invariance
   (`Iso.lts_eq`).

## Main definitions

- `PaperLib.PhylogeneticNetwork.taxaBelow`, `PaperLib.PhylogeneticNetwork.minTaxon`,
  `PaperLib.PhylogeneticNetwork.nodeLabel`, `PaperLib.PhylogeneticNetwork.internalEquiv`,
  `PaperLib.PhylogeneticNetwork.pathFromTo`, `PaperLib.PhylogeneticNetwork.internalNodeOf`,
  `PaperLib.PhylogeneticNetwork.lts`.

## Main results

- `PaperLib.PhylogeneticNetwork.existsUnique_internal_nodeLabel_eq`,
  `PaperLib.PhylogeneticNetwork.bijOn_nodeLabel_internal`,
  `PaperLib.PhylogeneticNetwork.mem_lts_iff`, `PaperLib.PhylogeneticNetwork.lts_c1`,
  `PaperLib.PhylogeneticNetwork.lts_c2`, `PaperLib.PhylogeneticNetwork.lts_nodup`,
  `PaperLib.PhylogeneticNetwork.lts_disjoint`,
  `PaperLib.PhylogeneticNetwork.existsUnique_mem_lts_of_lt`,
  `PaperLib.PhylogeneticNetwork.sum_length_lts_eq_card_sub_one`,
  `PaperLib.PhylogeneticNetwork.Iso.lts_eq`.

## References

- A. Dress, K. T. Huber, J. Koolen, V. Moulton, and A. Spillner, *Basic Phylogenetic
  Combinatorics*, Cambridge University Press, 2011. DOI: `10.1017/cbo9781139019767`.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer, 2017.
  DOI: `10.1007/978-3-662-53622-3`.
- G. Cardona, F. Rossello, and G. Valiente, *Comparison of tree-child phylogenetic networks*,
  IEEE/ACM Trans. Comput. Biol. Bioinform. **6** (2009), no. 4, 552–569.
  DOI: `10.1109/tcbb.2007.70270`.
- G. Cardona and L. Zhang, *Counting and enumerating tree-child networks and their subclasses*,
  J. Comput. System Sci. **114** (2020), 84–104. DOI: `10.1016/j.jcss.2020.06.001`.
- D. F. Robinson and L. R. Foulds, *Comparison of phylogenetic trees*, Math. Biosci. **53**
  (1981), no. 1-2, 131–147. DOI: `10.1016/0025-5564(81)90043-2`.
-/

public section

open Finset Function Relation

namespace PaperLib.PhylogeneticNetwork

/-! ### Section 1: Minimum Taxon Below a Vertex -/

section MinTaxon
variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The finite set of all taxon labels occurring at leaves below `v` in `N`. -/
noncomputable def taxaBelow (N : PhylogeneticNetwork V X) (v : V) : Finset X := by
  classical
  exact (Finset.univ.filter fun w : {w : V // N.digraph.outDegree w = 0} ↦
    N.IsBelow w.1 v).image N.leafEquiv

lemma taxaBelow_def (N : PhylogeneticNetwork V X) (v : V) :
    N.taxaBelow v = by
      classical
      exact (Finset.univ.filter fun w : {w : V // N.digraph.outDegree w = 0} ↦
        N.IsBelow w.1 v).image N.leafEquiv := by rfl

@[simp, grind =] theorem mem_taxaBelow_iff {N : PhylogeneticNetwork V X} {v : V} {x : X} :
    x ∈ N.taxaBelow v ↔ N.IsBelow (N.taxonVertex x) v := by
  classical
  simp only [taxaBelow_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩; rwa [taxonVertex_leafEquiv]
  · intro hx
    refine ⟨⟨N.taxonVertex x, isLeaf_iff.mp (N.isLeaf_taxonVertex x)⟩, hx, ?_⟩
    exact N.leafEquiv_taxonVertex x _

/-- Every vertex `v` of a phylogenetic network reaches at least one leaf taxon. -/
theorem nonempty_taxaBelow (N : PhylogeneticNetwork V X) (v : V) : (N.taxaBelow v).Nonempty := by
  obtain ⟨l, hl, hvl⟩ := Digraph.IsAcyclic.exists_isSink_reflTransGen N.isAcyclic v
  have hl0 : N.digraph.outDegree l = 0 := Digraph.isSink_iff_outDegree_eq_zero.mp hl
  let x := N.leafEquiv ⟨l, hl0⟩
  refine ⟨x, mem_taxaBelow_iff.mpr ?_⟩
  rw [isBelow_iff]
  simpa [x] using hvl

variable [LinearOrder X]

/-- The minimum taxon label among all leaves below `v` in `N`. -/
noncomputable def minTaxon (N : PhylogeneticNetwork V X) (v : V) : X :=
  (N.taxaBelow v).min' (N.nonempty_taxaBelow v)

lemma minTaxon_def (N : PhylogeneticNetwork V X) (v : V) :
    N.minTaxon v = (N.taxaBelow v).min' (N.nonempty_taxaBelow v) := by rfl

/-- The taxon `N.minTaxon v` is indeed located at a leaf below `v`. -/
theorem minTaxon_isBelow (N : PhylogeneticNetwork V X) (v : V) :
    N.IsBelow (N.taxonVertex (N.minTaxon v)) v :=
  mem_taxaBelow_iff.mp (Finset.min'_mem _ (N.nonempty_taxaBelow v))

/-- Every taxon below `v` is bounded below by `N.minTaxon v`. -/
theorem minTaxon_le_of_isBelow {N : PhylogeneticNetwork V X} {v : V} {x : X}
    (hx : N.IsBelow (N.taxonVertex x) v) : N.minTaxon v ≤ x :=
  Finset.min'_le _ x (mem_taxaBelow_iff.mpr hx)

@[simp] theorem minTaxon_taxonVertex (N : PhylogeneticNetwork V X) (x : X) :
    N.minTaxon (N.taxonVertex x) = x := by
  apply le_antisymm
  · exact N.minTaxon_le_of_isBelow (N.isBelow_refl _)
  · have hbel := N.minTaxon_isBelow (N.taxonVertex x)
    have heq := (N.isLeaf_taxonVertex x).eq_of_isBelow hbel
    rw [N.taxonVertex.injective heq]

/-- `N.minTaxon N.root` is the global minimum of `X`. -/
theorem minTaxon_root_le (N : PhylogeneticNetwork V X) (x : X) : N.minTaxon N.root ≤ x :=
  N.minTaxon_le_of_isBelow (N.isBelow_root _)

/-- Moving downward in `N` can only increase `minTaxon`. -/
theorem minTaxon_le_of_isBelow_vertex {N : PhylogeneticNetwork V X} {u v : V}
    (huv : N.IsBelow u v) : N.minTaxon v ≤ N.minTaxon u :=
  N.minTaxon_le_of_isBelow ((N.minTaxon_isBelow u).trans huv)

/-- Along any arc `N.digraph.Adj u v`, `N.minTaxon u ≤ N.minTaxon v`. -/
theorem minTaxon_le_of_adj {N : PhylogeneticNetwork V X} {u v : V} (huv : N.digraph.Adj u v) :
    N.minTaxon u ≤ N.minTaxon v :=
  N.minTaxon_le_of_isBelow_vertex (isBelow_of_adj huv)

/-- If `v` has outdegree `1` and unique child `c`, then `N.minTaxon v = N.minTaxon c`. -/
theorem minTaxon_eq_of_outDegree_one {N : PhylogeneticNetwork V X} {v c : V}
    (hout : N.digraph.outDegree v = 1) (hvc : N.digraph.Adj v c) :
    N.minTaxon v = N.minTaxon c := by
  apply le_antisymm (N.minTaxon_le_of_adj hvc)
  have hbel : N.IsBelow (N.taxonVertex (N.minTaxon v)) v := N.minTaxon_isBelow v
  rw [isBelow_iff] at hbel
  rcases ReflTransGen.cases_head hbel with heq | ⟨c', hvc', hc'bel⟩
  · have hvleaf : N.IsLeaf (N.taxonVertex (N.minTaxon v)) := N.isLeaf_taxonVertex _
    rw [← heq, isLeaf_iff, hout] at hvleaf
    exact absurd hvleaf (by decide)
  · have h1 : (N.digraph.outNeighborSet v).ncard = 1 := by rw [← Digraph.outDegree_def, hout]
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp h1
    have hc1 : c ∈ N.digraph.outNeighborSet v := Digraph.mem_outNeighborSet_iff.mpr hvc
    have hc2 : c' ∈ N.digraph.outNeighborSet v := Digraph.mem_outNeighborSet_iff.mpr hvc'
    rw [hu, Set.mem_singleton_iff] at hc1 hc2
    rw [hc2, ← hc1] at hc'bel
    exact N.minTaxon_le_of_isBelow (isBelow_iff.mpr hc'bel)

/-- Isomorphisms preserve `minTaxon`. -/
theorem Iso.minTaxon_eq {N₁ : PhylogeneticNetwork V X} {N₂ : PhylogeneticNetwork W X}
    (φ : N₁.Iso N₂) (v : V) : N₂.minTaxon (φ v) = N₁.minTaxon v := by
  apply le_antisymm
  · apply N₂.minTaxon_le_of_isBelow
    rw [← φ.map_taxonVertex, φ.isBelow_iff]
    exact N₁.minTaxon_isBelow v
  · apply N₁.minTaxon_le_of_isBelow
    rw [← φ.isBelow_iff, φ.map_taxonVertex]
    exact N₂.minTaxon_isBelow (φ v)

end MinTaxon

/-! ### Section 2: Tree Subtree Disjointness and Zhang's Node Labeling -/

section NodeLabel
variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **Subtree disjointness in a tree**: if two children `c₁, c₂` of `v` both lie above the same
vertex `u`, then `c₁ = c₂`. -/
theorem IsTree.eq_of_isBelow_of_adj {T : PhylogeneticNetwork V X} (hT : T.IsTree)
    {v c₁ c₂ u : V} (hc₁ : T.digraph.Adj v c₁) (hc₂ : T.digraph.Adj v c₂)
    (hu₁ : T.IsBelow u c₁) (hu₂ : T.IsBelow u c₂) : c₁ = c₂ := by
  rw [isBelow_iff] at hu₁ hu₂
  rcases hT.isOutForest.comparable_of_reflTransGen_right hu₁ hu₂ with h12 | h21
  · by_contra hne
    exact hT.isOutForest.isAntichain_outNeighborSet v
      (Digraph.mem_outNeighborSet_iff.mpr hc₁) (Digraph.mem_outNeighborSet_iff.mpr hc₂) hne h12
  · by_contra hne
    exact hT.isOutForest.isAntichain_outNeighborSet v
      (Digraph.mem_outNeighborSet_iff.mpr hc₂) (Digraph.mem_outNeighborSet_iff.mpr hc₁)
      (Ne.symm hne) h21

/-- Every tree node has exactly two distinct children. -/
theorem IsTreeNode.exists_children {N : PhylogeneticNetwork V X} {v : V} (hv : N.IsTreeNode v) :
    ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ N.digraph.outNeighborSet v = {c₁, c₂} := by
  have h2 : (N.digraph.outNeighborSet v).ncard = 2 := by
    rw [← Digraph.outDegree_def, hv.outDegree_eq_two]
  exact Set.ncard_eq_two.mp h2

/-- Any vertex strictly below `v` is below one of `v`'s children. -/
theorem isBelow_child_of_isBelow_ne {N : PhylogeneticNetwork V X} {v u : V}
    (hvu : N.IsBelow u v) (hne : u ≠ v) :
    ∃ c : V, N.digraph.Adj v c ∧ N.IsBelow u c := by
  rw [isBelow_iff] at hvu
  rcases ReflTransGen.cases_head hvu with heq | ⟨c, hvc, hcu⟩
  · exact absurd heq.symm hne
  · exact ⟨c, hvc, isBelow_iff.mpr hcu⟩

variable [LinearOrder X]

/-- In a tree, distinct children of a vertex have distinct `minTaxon` values. -/
theorem IsTree.minTaxon_ne_of_adj_ne {T : PhylogeneticNetwork V X} (hT : T.IsTree)
    {v c₁ c₂ : V} (hc₁ : T.digraph.Adj v c₁) (hc₂ : T.digraph.Adj v c₂) (hne : c₁ ≠ c₂) :
    T.minTaxon c₁ ≠ T.minTaxon c₂ := fun heq ↦
  hne (hT.eq_of_isBelow_of_adj hc₁ hc₂ (T.minTaxon_isBelow c₁) (heq ▸ T.minTaxon_isBelow c₂))

/-- In a tree, `T.minTaxon v` for a non-leaf vertex with child set `{c₁, c₂}` equals
`min (T.minTaxon c₁) (T.minTaxon c₂)`. -/
theorem IsTree.minTaxon_eq_min_of_children {T : PhylogeneticNetwork V X} (_hT : T.IsTree)
    {v c₁ c₂ : V} (hnl : ¬ T.IsLeaf v) (hset : T.digraph.outNeighborSet v = {c₁, c₂}) :
    T.minTaxon v = min (T.minTaxon c₁) (T.minTaxon c₂) := by
  have hc₁ : T.digraph.Adj v c₁ := by
    rw [← Digraph.mem_outNeighborSet_iff, hset]; exact Set.mem_insert c₁ _
  have hc₂ : T.digraph.Adj v c₂ := by
    rw [← Digraph.mem_outNeighborSet_iff, hset]; exact Set.mem_insert_of_mem c₁ rfl
  apply le_antisymm (le_min (T.minTaxon_le_of_adj hc₁) (T.minTaxon_le_of_adj hc₂))
  have hbel := T.minTaxon_isBelow v
  have hne : T.taxonVertex (T.minTaxon v) ≠ v := fun h ↦ hnl (h ▸ T.isLeaf_taxonVertex _)
  obtain ⟨c, hvc, hcb⟩ := isBelow_child_of_isBelow_ne hbel hne
  have hcmem : c ∈ ({c₁, c₂} : Set V) := by
    rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hvc
  rcases hcmem with rfl | rfl
  · exact min_le_of_left_le (T.minTaxon_le_of_isBelow hcb)
  · exact min_le_of_right_le (T.minTaxon_le_of_isBelow hcb)

/-- Zhang's canonical node labeling on a phylogenetic tree `T` (`hT : T.IsTree`):
- at the root, `T.minTaxon T.root` (the minimum taxon in `X`);
- at a leaf, its taxon label;
- at any tree node `v`, the larger of the minimum taxa of its two child subtrees. -/
noncomputable def nodeLabel (T : PhylogeneticNetwork V X) (hT : T.IsTree) (v : V) : X := by
  classical
  if hv : v = T.root then exact T.minTaxon T.root
  else if hl : T.IsLeaf v then exact T.leafEquiv ⟨v, isLeaf_iff.mp hl⟩
  else
    have hne : (Finset.univ.filter (T.digraph.Adj v)).Nonempty := by
      have htree := hT.isTreeNode_of_ne_root_of_not_isLeaf hv hl
      have hpos : 0 < T.digraph.outDegree v := by rw [htree.outDegree_eq_two]; decide
      obtain ⟨c, hvc⟩ := Digraph.outDegree_pos_iff.mp hpos
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hvc⟩⟩
    exact ((Finset.univ.filter (T.digraph.Adj v)).image T.minTaxon).max' (hne.image _)

@[simp] theorem nodeLabel_root (T : PhylogeneticNetwork V X) (hT : T.IsTree) :
    T.nodeLabel hT T.root = T.minTaxon T.root := by
  classical
  simp [nodeLabel]

theorem nodeLabel_of_isLeaf (T : PhylogeneticNetwork V X) (hT : T.IsTree) {v : V}
    (hv : T.IsLeaf v) : T.nodeLabel hT v = T.leafEquiv ⟨v, isLeaf_iff.mp hv⟩ := by
  classical
  simp only [nodeLabel, hv.ne_root, ↓reduceDIte, hv]

@[simp] theorem nodeLabel_taxonVertex (T : PhylogeneticNetwork V X) (hT : T.IsTree) (x : X) :
    T.nodeLabel hT (T.taxonVertex x) = x := by
  rw [nodeLabel_of_isLeaf T hT (T.isLeaf_taxonVertex x), T.leafEquiv_taxonVertex]

theorem nodeLabel_of_children (T : PhylogeneticNetwork V X) (hT : T.IsTree) {v c₁ c₂ : V}
    (ht : T.IsTreeNode v) (hset : T.digraph.outNeighborSet v = {c₁, c₂}) :
    T.nodeLabel hT v = max (T.minTaxon c₁) (T.minTaxon c₂) := by
  classical
  have hnr : v ≠ T.root := ht.ne_root
  have hnl : ¬ T.IsLeaf v := ht.not_isLeaf
  have hfilt : Finset.univ.filter (T.digraph.Adj v) = {c₁, c₂} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hmem : u ∈ T.digraph.outNeighborSet v ↔ u = c₁ ∨ u = c₂ := by rw [hset]; rfl
    simpa [Digraph.mem_outNeighborSet_iff] using hmem
  have himg : (Finset.univ.filter (T.digraph.Adj v)).image T.minTaxon =
      {T.minTaxon c₁, T.minTaxon c₂} := by
    simp [hfilt, Finset.image_insert]
  simp only [nodeLabel, hnr, ↓reduceDIte, hnl]
  have hmax : ∀ (s : Finset X) (hs : s.Nonempty), s = {T.minTaxon c₁, T.minTaxon c₂} →
      s.max' hs = max (T.minTaxon c₁) (T.minTaxon c₂) := by
    rintro s hs rfl; exact Finset.max'_pair _ _
  exact hmax _ _ himg

/-- For every tree node `v`, `T.minTaxon v < T.nodeLabel hT v`. -/
theorem IsTreeNode.minTaxon_lt_nodeLabel {T : PhylogeneticNetwork V X} (hT : T.IsTree) {v : V}
    (hv : T.IsTreeNode v) : T.minTaxon v < T.nodeLabel hT v := by
  obtain ⟨c₁, c₂, hne, hset⟩ := hv.exists_children
  have hc₁ : T.digraph.Adj v c₁ := by
    rw [← Digraph.mem_outNeighborSet_iff, hset]; exact Set.mem_insert c₁ _
  have hc₂ : T.digraph.Adj v c₂ := by
    rw [← Digraph.mem_outNeighborSet_iff, hset]; exact Set.mem_insert_of_mem c₁ rfl
  rw [hT.minTaxon_eq_min_of_children hv.not_isLeaf hset, T.nodeLabel_of_children hT hv hset]
  exact min_lt_max.mpr (hT.minTaxon_ne_of_adj_ne hc₁ hc₂ hne)

/-- Every internal node `v` lies above the leaf labeled `T.nodeLabel hT v`. -/
theorem isBelow_taxonVertex_nodeLabel (T : PhylogeneticNetwork V X) (hT : T.IsTree) {v : V}
    (hv : ¬ T.IsLeaf v) : T.IsBelow (T.taxonVertex (T.nodeLabel hT v)) v := by
  by_cases hr : v = T.root
  · subst hr; exact T.isBelow_root _
  · have ht := hT.isTreeNode_of_ne_root_of_not_isLeaf hr hv
    obtain ⟨c₁, c₂, _, hset⟩ := ht.exists_children
    have hc₁ : T.digraph.Adj v c₁ := by
      rw [← Digraph.mem_outNeighborSet_iff, hset]; exact Set.mem_insert c₁ _
    have hc₂ : T.digraph.Adj v c₂ := by
      rw [← Digraph.mem_outNeighborSet_iff, hset]; exact Set.mem_insert_of_mem c₁ rfl
    rw [T.nodeLabel_of_children hT ht hset]
    rcases max_choice (T.minTaxon c₁) (T.minTaxon c₂) with hmax | hmax <;> rw [hmax]
    · exact (T.minTaxon_isBelow c₁).trans (isBelow_of_adj hc₁)
    · exact (T.minTaxon_isBelow c₂).trans (isBelow_of_adj hc₂)

/-- At a tree node `w`, the child subtree containing `T.taxonVertex (T.nodeLabel hT w)` has
`minTaxon` equal to `T.nodeLabel hT w`. -/
theorem IsTreeNode.minTaxon_child_eq_nodeLabel {T : PhylogeneticNetwork V X} (hT : T.IsTree)
    {w c : V} (hw : T.IsTreeNode w) (hwc : T.digraph.Adj w c)
    (hbel : T.IsBelow (T.taxonVertex (T.nodeLabel hT w)) c) :
    T.minTaxon c = T.nodeLabel hT w := by
  obtain ⟨c₁, c₂, hne, hset⟩ := hw.exists_children
  have hc₁ : T.digraph.Adj w c₁ := by
    rw [← Digraph.mem_outNeighborSet_iff, hset]; exact Set.mem_insert c₁ _
  have hc₂ : T.digraph.Adj w c₂ := by
    rw [← Digraph.mem_outNeighborSet_iff, hset]; exact Set.mem_insert_of_mem c₁ rfl
  have hmem : c ∈ ({c₁, c₂} : Set V) := by
    rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hwc
  rw [T.nodeLabel_of_children hT hw hset]
  rcases hmem with rfl | rfl
  · rcases le_total (T.minTaxon c) (T.minTaxon c₂) with hle | hle
    · rw [T.nodeLabel_of_children hT hw hset, max_eq_right hle] at hbel
      have hce := hT.eq_of_isBelow_of_adj hwc hc₂ hbel (T.minTaxon_isBelow c₂)
      exact absurd hce hne
    · rw [max_eq_left hle]
  · rcases le_total (T.minTaxon c₁) (T.minTaxon c) with hle | hle
    · rw [max_eq_right hle]
    · rw [T.nodeLabel_of_children hT hw hset, max_eq_left hle] at hbel
      have hce := hT.eq_of_isBelow_of_adj hwc hc₁ hbel (T.minTaxon_isBelow c₁)
      exact absurd hce.symm hne

/-- Isomorphisms preserve Zhang's `nodeLabel`. -/
theorem Iso.nodeLabel_eq {T₁ : PhylogeneticNetwork V X} {T₂ : PhylogeneticNetwork W X}
    (φ : T₁.Iso T₂) (hT₁ : T₁.IsTree) (v : V) :
    T₂.nodeLabel (φ.isTree_iff.mp hT₁) (φ v) = T₁.nodeLabel hT₁ v := by
  have hT₂ := φ.isTree_iff.mp hT₁
  by_cases hr : v = T₁.root
  · subst hr; rw [φ.map_root, nodeLabel_root, nodeLabel_root, ← φ.map_root, φ.minTaxon_eq]
  · by_cases hl : T₁.IsLeaf v
    · have hl₂ : T₂.IsLeaf (φ v) := (φ.isLeaf_iff v).mpr hl
      rw [nodeLabel_of_isLeaf T₂ hT₂ hl₂, nodeLabel_of_isLeaf T₁ hT₁ hl, φ.leafEquiv_apply]
    · have ht₁ := hT₁.isTreeNode_of_ne_root_of_not_isLeaf hr hl
      have ht₂ := (φ.isTreeNode_iff v).mpr ht₁
      obtain ⟨c₁, c₂, _, hset⟩ := ht₁.exists_children
      have hset₂ : T₂.digraph.outNeighborSet (φ v) = {φ c₁, φ c₂} := by
        ext w; obtain ⟨u, rfl⟩ := φ.toIso.surjective w
        simp only [Digraph.mem_outNeighborSet_iff, φ.adj_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, φ.toIso.injective.eq_iff]
        have hu : u ∈ T₁.digraph.outNeighborSet v ↔ u = c₁ ∨ u = c₂ := by rw [hset]; rfl
        simpa [Digraph.mem_outNeighborSet_iff] using hu
      rw [T₂.nodeLabel_of_children hT₂ ht₂ hset₂, T₁.nodeLabel_of_children hT₁ ht₁ hset,
        φ.minTaxon_eq c₁, φ.minTaxon_eq c₂]

/-- Injectivity of `T.nodeLabel hT` on internal (non-leaf) vertices. -/
theorem eq_of_nodeLabel_eq_internal {T : PhylogeneticNetwork V X} (hT : T.IsTree)
    {w₁ w₂ : V} (hw₁ : ¬ T.IsLeaf w₁) (hw₂ : ¬ T.IsLeaf w₂)
    (hlab : T.nodeLabel hT w₁ = T.nodeLabel hT w₂) : w₁ = w₂ := by
  by_cases hr₁ : w₁ = T.root <;> by_cases hr₂ : w₂ = T.root
  · exact hr₁.trans hr₂.symm
  · exfalso
    have ht₂ := hT.isTreeNode_of_ne_root_of_not_isLeaf hr₂ hw₂
    rw [hr₁, nodeLabel_root] at hlab
    exact not_lt_of_ge (T.minTaxon_root_le (T.minTaxon w₂)) (hlab ▸ ht₂.minTaxon_lt_nodeLabel hT)
  · exfalso
    have ht₁ := hT.isTreeNode_of_ne_root_of_not_isLeaf hr₁ hw₁
    rw [hr₂, nodeLabel_root] at hlab
    exact not_lt_of_ge (T.minTaxon_root_le (T.minTaxon w₁))
      (hlab.symm ▸ ht₁.minTaxon_lt_nodeLabel hT)
  · have ht₁ := hT.isTreeNode_of_ne_root_of_not_isLeaf hr₁ hw₁
    have ht₂ := hT.isTreeNode_of_ne_root_of_not_isLeaf hr₂ hw₂
    have hb₁ := T.isBelow_taxonVertex_nodeLabel hT hw₁
    have hb₂ := hlab ▸ T.isBelow_taxonVertex_nodeLabel hT hw₂
    rw [isBelow_iff] at hb₁ hb₂
    rcases hT.isOutForest.comparable_of_reflTransGen_right hb₁ hb₂ with h12 | h21
    · by_contra hne
      obtain ⟨c, hwc, hcb⟩ := isBelow_child_of_isBelow_ne (isBelow_iff.mpr h12) (Ne.symm hne)
      have hbelc : T.IsBelow (T.taxonVertex (T.nodeLabel hT w₁)) c :=
        (hlab ▸ T.isBelow_taxonVertex_nodeLabel hT hw₂).trans hcb
      have hmc := ht₁.minTaxon_child_eq_nodeLabel hT hwc hbelc
      have hle := T.minTaxon_le_of_isBelow_vertex hcb
      have hlt := ht₂.minTaxon_lt_nodeLabel hT
      exact not_lt_of_ge hle (hmc ▸ hlab ▸ hlt)
    · by_contra hne
      obtain ⟨c, hwc, hcb⟩ := isBelow_child_of_isBelow_ne (isBelow_iff.mpr h21) hne
      have hbelc : T.IsBelow (T.taxonVertex (T.nodeLabel hT w₂)) c :=
        (hlab.symm ▸ T.isBelow_taxonVertex_nodeLabel hT hw₁).trans hcb
      have hmc := ht₂.minTaxon_child_eq_nodeLabel hT hwc hbelc
      have hle := T.minTaxon_le_of_isBelow_vertex hcb
      have hlt := ht₁.minTaxon_lt_nodeLabel hT
      exact not_lt_of_ge hle (hmc ▸ hlab.symm ▸ hlt)

/-- **Uniqueness and existence of labeled internal node**: for every taxon `x : X`, there is a
unique internal node `w` with `T.nodeLabel hT w = x`, and `T.IsBelow (T.taxonVertex x) w`. -/
theorem existsUnique_internal_nodeLabel_eq (T : PhylogeneticNetwork V X) (hT : T.IsTree) (x : X) :
    ∃! w : V, ¬ T.IsLeaf w ∧ T.nodeLabel hT w = x ∧ T.IsBelow (T.taxonVertex x) w := by
  classical
  by_cases hxmin : x = T.minTaxon T.root
  · refine ⟨T.root, ⟨T.not_isLeaf_root, ?_, T.isBelow_root _⟩, fun w' ⟨hw', hw'lab, _⟩ ↦
      eq_of_nodeLabel_eq_internal hT hw' T.not_isLeaf_root
        (hw'lab.trans (by rw [hxmin, nodeLabel_root]))⟩
    rw [nodeLabel_root, hxmin]
  · have hlt_root : T.minTaxon T.root < x := lt_of_le_of_ne (T.minTaxon_root_le x) (Ne.symm hxmin)
    let A : Finset V :=
      Finset.univ.filter fun u : V ↦ T.IsBelow (T.taxonVertex x) u ∧ T.minTaxon u < x
    have hAne : A.Nonempty := ⟨T.root, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, T.isBelow_root _, hlt_root⟩⟩
    let descCount : V → ℕ := fun u ↦ (Finset.univ.filter fun y : V ↦ T.IsBelow y u).card
    have hdesc_lt : ∀ {a b : V}, T.digraph.Adj a b → descCount b < descCount a := by
      intro a b hab
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun hEq ↦ ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact hy.trans (isBelow_of_adj hab)
      · have ha : a ∈ Finset.univ.filter fun y : V ↦ T.IsBelow y a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.isBelow_refl _⟩
        rw [← hEq, Finset.mem_filter] at ha
        have heq := (isBelow_of_adj hab).antisymm ha.2
        exact T.isAcyclic.isLoopless b (heq ▸ hab)
    obtain ⟨w, hwA, hwmin⟩ := A.exists_min_image descCount hAne
    obtain ⟨hw_bel, hw_lt⟩ := (Finset.mem_filter.mp hwA).2
    have hne_leaf : w ≠ T.taxonVertex x := by
      rintro rfl; rw [T.minTaxon_taxonVertex] at hw_lt; exact lt_irrefl x hw_lt
    obtain ⟨c₁, hwc₁, hc₁_bel⟩ := isBelow_child_of_isBelow_ne hw_bel hne_leaf.symm
    have hnl : ¬ T.IsLeaf w := fun hl ↦ by
      rw [isLeaf_iff, Digraph.outDegree_eq_zero_iff] at hl; exact hl c₁ hwc₁
    have hc₁_nmem : c₁ ∉ A := fun hc₁A ↦
      Nat.not_lt.mpr (hwmin c₁ hc₁A) (hdesc_lt hwc₁)
    have hc₁_min : T.minTaxon c₁ = x := by
      refine le_antisymm (T.minTaxon_le_of_isBelow hc₁_bel) ?_
      by_contra hlt
      push Not at hlt
      exact hc₁_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁_bel, hlt⟩)
    have hne_root : w ≠ T.root := by
      rintro rfl
      have heq := T.minTaxon_eq_of_outDegree_one T.outDegree_root hwc₁
      rw [hc₁_min] at heq
      exact lt_irrefl x (heq ▸ hw_lt)
    have htw := hT.isTreeNode_of_ne_root_of_not_isLeaf hne_root hnl
    obtain ⟨d₁, d₂, hdne, hset⟩ := htw.exists_children
    have hd₁ : T.digraph.Adj w d₁ := by
      rw [← Digraph.mem_outNeighborSet_iff, hset]; exact Set.mem_insert d₁ _
    have hd₂ : T.digraph.Adj w d₂ := by
      rw [← Digraph.mem_outNeighborSet_iff, hset]; exact Set.mem_insert_of_mem d₁ rfl
    have hc₁mem : c₁ ∈ ({d₁, d₂} : Set V) := by
      rw [← hset]; exact Digraph.mem_outNeighborSet_iff.mpr hwc₁
    have hlab : T.nodeLabel hT w = x := by
      rw [T.nodeLabel_of_children hT htw hset]
      have hmin_eq := hT.minTaxon_eq_min_of_children hnl hset
      rcases hc₁mem with rfl | rfl
      · have hlt2 : T.minTaxon d₂ < x := by
          have : min (T.minTaxon c₁) (T.minTaxon d₂) < x := hmin_eq ▸ hw_lt
          rw [hc₁_min] at this
          rcases min_choice x (T.minTaxon d₂) with hm | hm <;> rw [hm] at this
          · exact absurd this (lt_irrefl x)
          · exact this
        rw [hc₁_min, max_eq_left hlt2.le]
      · have hlt1 : T.minTaxon d₁ < x := by
          have : min (T.minTaxon d₁) (T.minTaxon c₁) < x := hmin_eq ▸ hw_lt
          rw [hc₁_min] at this
          rcases min_choice (T.minTaxon d₁) x with hm | hm <;> rw [hm] at this
          · exact this
          · exact absurd this (lt_irrefl x)
        rw [hc₁_min, max_eq_right hlt1.le]
    refine ⟨w, ⟨hnl, hlab, hw_bel⟩, fun w' ⟨hw', hw'lab, _⟩ ↦
      eq_of_nodeLabel_eq_internal hT hw' hnl (hw'lab.trans hlab.symm)⟩

/-- Variant of `existsUnique_internal_nodeLabel_eq` without the reachability conjunct. -/
theorem existsUnique_internal_nodeLabel_eq' (T : PhylogeneticNetwork V X) (hT : T.IsTree) (x : X) :
    ∃! w : V, ¬ T.IsLeaf w ∧ T.nodeLabel hT w = x := by
  obtain ⟨w, ⟨hw1, hw2, _⟩, huniq⟩ := T.existsUnique_internal_nodeLabel_eq hT x
  exact ⟨w, ⟨hw1, hw2⟩, fun w' ⟨h1, h2⟩ ↦
    huniq w' ⟨h1, h2, h2 ▸ T.isBelow_taxonVertex_nodeLabel hT h1⟩⟩

/-- The canonical bijection from internal nodes `{v : V // ¬ T.IsLeaf v}` to `X` induced by
`T.nodeLabel hT`. -/
noncomputable def internalEquiv (T : PhylogeneticNetwork V X) (hT : T.IsTree) :
    {v : V // ¬ T.IsLeaf v} ≃ X :=
  Equiv.ofBijective (fun v ↦ T.nodeLabel hT v.1)
    ⟨fun ⟨_, h₁⟩ ⟨_, h₂⟩ hEq ↦ Subtype.ext (eq_of_nodeLabel_eq_internal hT h₁ h₂ hEq),
     fun x ↦ let ⟨w, hw, _⟩ := T.existsUnique_internal_nodeLabel_eq' hT x; ⟨⟨w, hw.1⟩, hw.2⟩⟩

@[simp] theorem internalEquiv_apply (T : PhylogeneticNetwork V X) (hT : T.IsTree)
    (v : {v : V // ¬ T.IsLeaf v}) : T.internalEquiv hT v = T.nodeLabel hT v.1 := by rfl

/-- `T.nodeLabel hT` restricts to a bijection from `{v : V | ¬ T.IsLeaf v}` onto `Set.univ`. -/
theorem bijOn_nodeLabel_internal (T : PhylogeneticNetwork V X) (hT : T.IsTree) :
    Set.BijOn (T.nodeLabel hT) {v : V | ¬ T.IsLeaf v} Set.univ :=
  ⟨fun _ _ ↦ Set.mem_univ _,
   fun _ h₁ _ h₂ hEq ↦ eq_of_nodeLabel_eq_internal hT h₁ h₂ hEq,
   fun x _ ↦ let ⟨w, hw, _⟩ := T.existsUnique_internal_nodeLabel_eq' hT x; ⟨w, hw.1, hw.2⟩⟩

end NodeLabel

/-! ### Section 3: Unique Directed Paths and Lineage Taxon Strings (LTS) -/

section TreePaths
variable {V X : Type*} [Fintype V] [DecidableEq V]

/-- The unique directed vertex path in `T` from `u` to `v` whenever `v` is below `u`. -/
noncomputable def pathFromTo (T : PhylogeneticNetwork V X) (hT : T.IsTree) {u v : V}
    (hvu : T.IsBelow v u) : List V :=
  (hT.existsUnique_isDirectedPathFromTo_of_isBelow hvu).choose

theorem isDirectedPathFromTo_pathFromTo (T : PhylogeneticNetwork V X) (hT : T.IsTree)
    {u v : V} (hvu : T.IsBelow v u) :
    T.digraph.IsDirectedPathFromTo (T.pathFromTo hT hvu) u v :=
  (hT.existsUnique_isDirectedPathFromTo_of_isBelow hvu).choose_spec.1

theorem eq_pathFromTo_of_isDirectedPathFromTo (T : PhylogeneticNetwork V X) (hT : T.IsTree)
    {u v : V} (hvu : T.IsBelow v u) {P : List V}
    (hP : T.digraph.IsDirectedPathFromTo P u v) : P = T.pathFromTo hT hvu :=
  (hT.existsUnique_isDirectedPathFromTo_of_isBelow hvu).choose_spec.2 P hP

private lemma mem_isDirectedPathFromTo_isBelow {T : PhylogeneticNetwork V X}
    {P : List V} {u v z : V} (hP : T.digraph.IsDirectedPathFromTo P u v) (hz : z ∈ P) :
    T.IsBelow z u ∧ T.IsBelow v z := by
  obtain ⟨k, hklen, rfl⟩ := List.mem_iff_getElem.mp hz
  have htake : T.digraph.IsDirectedPath (P.take (k + 1)) := hP.1.take (Nat.succ_pos k)
  have hdrop : T.digraph.IsDirectedPath (P.drop k) := hP.1.drop hklen
  have hz1 : T.IsBelow P[k] u := by
    have hhead : (P.take (k + 1)).head? = some u := by
      cases P with | nil => exact absurd rfl hP.1.ne_nil | cons a t => simpa using hP.2.1
    have hlast : (P.take (k + 1)).getLast? = some P[k] := by
      rw [List.getLast?_take]; simp [hklen]
    let p := (T.digraph.arrowWalkEquiv u P[k]).symm
      ⟨P.take (k + 1), htake.isChain, hhead, hlast⟩
    exact isBelow_iff.mpr (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)
  have hz2 : T.IsBelow v P[k] := by
    have hhead : (P.drop k).head? = some P[k] := by rw [List.head?_drop]; simp [hklen]
    have hlast : (P.drop k).getLast? = some v := by
      rw [List.getLast?_eq_getElem?, List.getElem?_drop, List.length_drop]
      have hidx : k + (P.length - k - 1) = P.length - 1 := by omega
      rw [hidx, ← List.getLast?_eq_getElem?]
      exact hP.2.2
    let p := (T.digraph.arrowWalkEquiv P[k] v).symm
      ⟨P.drop k, hdrop.isChain, hhead, hlast⟩
    exact isBelow_iff.mpr (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)
  exact ⟨hz1, hz2⟩

private lemma not_mem_tail_of_head?_eq {α : Type*} {L : List α} {y : α}
    (hnd : L.Nodup) (hh : L.head? = some y) : y ∉ L.tail := by
  cases L with
  | nil => simp at hh
  | cons a t =>
    obtain rfl : a = y := Option.some.inj (by simpa using hh)
    exact (List.nodup_cons.mp hnd).1

theorem mem_pathFromTo_iff (T : PhylogeneticNetwork V X) (hT : T.IsTree) {u v : V}
    (hvu : T.IsBelow v u) {z : V} :
    z ∈ T.pathFromTo hT hvu ↔ T.IsBelow z u ∧ T.IsBelow v z := by
  constructor
  · exact mem_isDirectedPathFromTo_isBelow (T.isDirectedPathFromTo_pathFromTo hT hvu)
  · rintro ⟨hzu, hvz⟩
    let P₁ := T.pathFromTo hT hzu
    let P₂ := T.pathFromTo hT hvz
    have hP₁ := T.isDirectedPathFromTo_pathFromTo hT hzu
    have hP₂ := T.isDirectedPathFromTo_pathFromTo hT hvz
    have hdisj : List.Disjoint P₁ P₂.tail := by
      intro y hy₁ hy₂
      have hy₁' := mem_isDirectedPathFromTo_isBelow hP₁ hy₁
      have hy₂' := mem_isDirectedPathFromTo_isBelow hP₂ (List.mem_of_mem_tail hy₂)
      have heq : y = z := hy₂'.1.antisymm hy₁'.2
      subst heq
      exact not_mem_tail_of_head?_eq hP₂.1.nodup hP₂.2.1 hy₂
    have hcat := hP₁.append_tail hP₂ hdisj
    rw [← T.eq_pathFromTo_of_isDirectedPathFromTo hT hvu hcat]
    refine List.mem_append_left _ ?_
    exact List.mem_of_getLast? hP₁.2.2

end TreePaths

section LTS
variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [LinearOrder X]

/-- The unique internal node labeled by `x` in `T`. -/
noncomputable def internalNodeOf (T : PhylogeneticNetwork V X) (hT : T.IsTree) (x : X) : V :=
  ((T.internalEquiv hT).symm x).1

theorem not_isLeaf_internalNodeOf (T : PhylogeneticNetwork V X) (hT : T.IsTree) (x : X) :
    ¬ T.IsLeaf (T.internalNodeOf hT x) :=
  ((T.internalEquiv hT).symm x).2

@[simp] theorem nodeLabel_internalNodeOf (T : PhylogeneticNetwork V X) (hT : T.IsTree) (x : X) :
    T.nodeLabel hT (T.internalNodeOf hT x) = x := by
  change T.internalEquiv hT ((T.internalEquiv hT).symm x) = x
  exact Equiv.apply_symm_apply _ x

theorem isBelow_taxonVertex_internalNodeOf (T : PhylogeneticNetwork V X) (hT : T.IsTree)
    (x : X) : T.IsBelow (T.taxonVertex x) (T.internalNodeOf hT x) := by
  have hbel := T.isBelow_taxonVertex_nodeLabel hT (T.not_isLeaf_internalNodeOf hT x)
  rwa [T.nodeLabel_internalNodeOf hT x] at hbel

theorem internalNodeOf_eq_iff (T : PhylogeneticNetwork V X) (hT : T.IsTree) {x : X} {w : V}
    (hw : ¬ T.IsLeaf w) : T.internalNodeOf hT x = w ↔ T.nodeLabel hT w = x := by
  constructor
  · rintro rfl; exact T.nodeLabel_internalNodeOf hT x
  · intro hlab
    exact eq_of_nodeLabel_eq_internal hT (T.not_isLeaf_internalNodeOf hT x) hw
      ((T.nodeLabel_internalNodeOf hT x).trans hlab.symm)

theorem internalNodeOf_minTaxon_root (T : PhylogeneticNetwork V X) (hT : T.IsTree) :
    T.internalNodeOf hT (T.minTaxon T.root) = T.root :=
  (T.internalNodeOf_eq_iff hT T.not_isLeaf_root).mpr (T.nodeLabel_root hT)

theorem Iso.internalNodeOf_eq {T₁ : PhylogeneticNetwork V X} {T₂ : PhylogeneticNetwork W X}
    (φ : T₁.Iso T₂) (hT₁ : T₁.IsTree) (x : X) :
    T₂.internalNodeOf (φ.isTree_iff.mp hT₁) x = φ (T₁.internalNodeOf hT₁ x) := by
  have hT₂ := φ.isTree_iff.mp hT₁
  have hnl : ¬ T₂.IsLeaf (φ (T₁.internalNodeOf hT₁ x)) :=
    mt (φ.isLeaf_iff _).mp (T₁.not_isLeaf_internalNodeOf hT₁ x)
  refine (T₂.internalNodeOf_eq_iff hT₂ hnl).mpr ?_
  rw [φ.nodeLabel_eq hT₁, T₁.nodeLabel_internalNodeOf hT₁ x]

/-- The **lineage taxon string (LTS)** of taxon `x` in tree `T`: the list of `nodeLabel`
values at the strictly intermediate vertices on the unique directed path from the internal node
labeled `x` to the leaf `T.taxonVertex x`. -/
noncomputable def lts (T : PhylogeneticNetwork V X) (hT : T.IsTree) (x : X) : List X :=
  (Digraph.pathInterior (T.pathFromTo hT (T.isBelow_taxonVertex_internalNodeOf hT x))).map
    (T.nodeLabel hT)

lemma lts_def (T : PhylogeneticNetwork V X) (hT : T.IsTree) (x : X) :
    T.lts hT x = (Digraph.pathInterior
      (T.pathFromTo hT (T.isBelow_taxonVertex_internalNodeOf hT x))).map (T.nodeLabel hT) := by rfl

/-- Characterization of membership in `T.lts hT x`: `y ∈ T.lts hT x` iff there is a tree node `u`
with `T.nodeLabel hT u = y` and `T.minTaxon u = x`. -/
theorem mem_lts_iff (T : PhylogeneticNetwork V X) (hT : T.IsTree) {x y : X} :
    y ∈ T.lts hT x ↔ ∃ u : V, T.IsTreeNode u ∧ T.nodeLabel hT u = y ∧ T.minTaxon u = x := by
  set w := T.internalNodeOf hT x
  have hlab_w : T.nodeLabel hT w = x := T.nodeLabel_internalNodeOf hT x
  have hnl_w : ¬ T.IsLeaf w := T.not_isLeaf_internalNodeOf hT x
  have hbel := T.isBelow_taxonVertex_internalNodeOf hT x
  have hP := T.isDirectedPathFromTo_pathFromTo hT hbel
  rw [lts_def, List.mem_map]
  constructor
  · rintro ⟨u, hu_int, rfl⟩
    rw [Digraph.mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2,
      T.mem_pathFromTo_iff hT hbel] at hu_int
    rcases hu_int with ⟨⟨huw, hxu⟩, huw_ne, hux_ne⟩
    have hnl : ¬ T.IsLeaf u := fun hl ↦ hux_ne (hl.eq_of_isBelow hxu).symm
    have hnr : u ≠ T.root := by
      rintro rfl
      exact huw_ne ((T.isBelow_root w).antisymm huw).symm
    have htu := hT.isTreeNode_of_ne_root_of_not_isLeaf hnr hnl
    refine ⟨u, htu, rfl, le_antisymm (T.minTaxon_le_of_isBelow hxu) ?_⟩
    obtain ⟨c, hwc, huc⟩ := isBelow_child_of_isBelow_ne huw huw_ne
    by_cases hwr : w = T.root
    · have hmin_w : T.minTaxon w = x := by rw [← hlab_w, hwr, T.nodeLabel_root]
      exact hmin_w ▸ T.minTaxon_le_of_isBelow_vertex huw
    · have htw := hT.isTreeNode_of_ne_root_of_not_isLeaf hwr hnl_w
      have hbelc : T.IsBelow (T.taxonVertex (T.nodeLabel hT w)) c := hlab_w ▸ hxu.trans huc
      have hmc := htw.minTaxon_child_eq_nodeLabel hT hwc hbelc
      rw [hlab_w] at hmc
      exact hmc ▸ T.minTaxon_le_of_isBelow_vertex huc
  · rintro ⟨u, htu, rfl, hmin_u⟩
    have hxu : T.IsBelow (T.taxonVertex x) u := hmin_u ▸ T.minTaxon_isBelow u
    have hux_ne : u ≠ T.taxonVertex x := fun h ↦ htu.not_isLeaf (h ▸ T.isLeaf_taxonVertex x)
    have hlt_uy : x < T.nodeLabel hT u := hmin_u ▸ htu.minTaxon_lt_nodeLabel hT
    have hbel_w := hbel
    rw [isBelow_iff] at hbel_w hxu
    have huw : T.IsBelow u w := by
      rcases hT.isOutForest.comparable_of_reflTransGen_right hxu hbel_w with hwu' | huw'
      · exfalso
        by_cases heq : u = w
        · rw [heq, hlab_w] at hlt_uy; exact lt_irrefl x hlt_uy
        · have hwr : w ≠ T.root := by
            intro hr
            have hwu_bel : T.IsBelow w u := isBelow_iff.mpr hwu'
            rw [hr] at hwu_bel
            exact htu.ne_root ((T.isBelow_root u).antisymm hwu_bel)
          have htw := hT.isTreeNode_of_ne_root_of_not_isLeaf hwr hnl_w
          obtain ⟨c, huc, hwc⟩ := isBelow_child_of_isBelow_ne (isBelow_iff.mpr hwu') (Ne.symm heq)
          have hx_le_c : x ≤ T.minTaxon c := hmin_u ▸ T.minTaxon_le_of_adj huc
          have hc_le_w : T.minTaxon c ≤ T.minTaxon w := T.minTaxon_le_of_isBelow_vertex hwc
          have hw_lt : T.minTaxon w < T.nodeLabel hT w := htw.minTaxon_lt_nodeLabel hT
          exact not_lt_of_ge (hx_le_c.trans hc_le_w) (hlab_w ▸ hw_lt)
      · exact isBelow_iff.mpr huw'
    have huw_ne : u ≠ w := fun heq ↦ lt_irrefl x (by
      have hlab' := heq ▸ hlab_w
      rwa [hlab'] at hlt_uy)
    refine ⟨u, ?_, rfl⟩
    rw [Digraph.mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2, T.mem_pathFromTo_iff hT hbel]
    exact ⟨⟨huw, isBelow_iff.mpr hxu⟩, huw_ne, hux_ne⟩

/-- **Condition (C1)**: every taxon appearing in `T.lts hT x` is strictly greater than `x`. -/
theorem lts_c1 (T : PhylogeneticNetwork V X) (hT : T.IsTree) {x y : X} (hy : y ∈ T.lts hT x) :
    x < y := by
  obtain ⟨u, htu, rfl, rfl⟩ := (T.mem_lts_iff hT).mp hy
  exact htu.minTaxon_lt_nodeLabel hT

/-- **Condition (C2)**: the maximum taxon in `X` has empty lineage taxon string. -/
theorem lts_c2 (T : PhylogeneticNetwork V X) (hT : T.IsTree) {x : X} (hmax : ∀ y : X, y ≤ x) :
    T.lts hT x = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro y hy
  exact absurd (hmax y) (not_le_of_gt (T.lts_c1 hT hy))

/-- Every lineage taxon string is duplicate-free. -/
theorem lts_nodup (T : PhylogeneticNetwork V X) (hT : T.IsTree) (x : X) :
    (T.lts hT x).Nodup := by
  have hP := T.isDirectedPathFromTo_pathFromTo hT (T.isBelow_taxonVertex_internalNodeOf hT x)
  have hnd : (Digraph.pathInterior (T.pathFromTo hT _)).Nodup :=
    hP.1.nodup.sublist (List.dropLast_sublist _ |>.trans (List.tail_sublist _))
  refine hnd.map_on fun u hu v hv hlab ↦ ?_
  rw [Digraph.mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2] at hu hv
  have hnl_u : ¬ T.IsLeaf u := fun hl ↦ hu.2.2 (hl.eq_of_isBelow
    ((T.mem_pathFromTo_iff hT _).mp hu.1).2).symm
  have hnl_v : ¬ T.IsLeaf v := fun hl ↦ hv.2.2 (hl.eq_of_isBelow
    ((T.mem_pathFromTo_iff hT _).mp hv.1).2).symm
  exact eq_of_nodeLabel_eq_internal hT hnl_u hnl_v hlab

/-- Lineage taxon strings for distinct taxa are disjoint. -/
theorem lts_disjoint (T : PhylogeneticNetwork V X) (hT : T.IsTree) {x₁ x₂ : X} (hne : x₁ ≠ x₂) :
    List.Disjoint (T.lts hT x₁) (T.lts hT x₂) := by
  intro y hy₁ hy₂
  obtain ⟨u₁, hu₁, hlab₁, rfl⟩ := (T.mem_lts_iff hT).mp hy₁
  obtain ⟨u₂, hu₂, hlab₂, rfl⟩ := (T.mem_lts_iff hT).mp hy₂
  have heq : u₁ = u₂ := eq_of_nodeLabel_eq_internal hT hu₁.not_isLeaf hu₂.not_isLeaf
    (hlab₁.trans hlab₂.symm)
  exact hne (congrArg T.minTaxon heq)

/-- A taxon `y` appears in some `T.lts hT x` if and only if `y` is not the minimum taxon of `X`. -/
theorem mem_lts_iff_exists_lt (T : PhylogeneticNetwork V X) (hT : T.IsTree) (y : X) :
    (∃ x : X, y ∈ T.lts hT x) ↔ ∃ z : X, z < y := by
  constructor
  · rintro ⟨x, hy⟩; exact ⟨x, T.lts_c1 hT hy⟩
  · rintro ⟨z, hz⟩
    let u := T.internalNodeOf hT y
    have hnl := T.not_isLeaf_internalNodeOf hT y
    have hne_root : u ≠ T.root := by
      intro hr
      have hlab : T.nodeLabel hT u = y := T.nodeLabel_internalNodeOf hT y
      rw [hr, T.nodeLabel_root] at hlab
      exact not_lt_of_ge (T.minTaxon_root_le z) (hlab ▸ hz)
    have htu := hT.isTreeNode_of_ne_root_of_not_isLeaf hne_root hnl
    exact ⟨T.minTaxon u, (T.mem_lts_iff hT).mpr ⟨u, htu, T.nodeLabel_internalNodeOf hT y, rfl⟩⟩

/-- **Exact partition property**: every non-minimum taxon `y` occurs in `T.lts hT x` for a unique
taxon `x`. -/
theorem existsUnique_mem_lts_of_lt (T : PhylogeneticNetwork V X) (hT : T.IsTree) {y : X}
    (hy : ∃ z : X, z < y) : ∃! x : X, y ∈ T.lts hT x := by
  obtain ⟨x, hx⟩ := (T.mem_lts_iff_exists_lt hT y).mpr hy
  exact ⟨x, hx, fun x' hx' ↦ by_contra fun hne ↦ T.lts_disjoint hT (Ne.symm hne) hx hx'⟩

/-- Total length of all lineage taxon strings equals `Fintype.card X - 1`. -/
theorem sum_length_lts_eq_card_sub_one [Fintype X] (T : PhylogeneticNetwork V X) (hT : T.IsTree) :
    ∑ x : X, (T.lts hT x).length = Fintype.card X - 1 := by
  let f : X → Finset X := fun x ↦ (T.lts hT x).toFinset
  have hlen : ∀ x : X, (T.lts hT x).length = (f x).card := fun x ↦
    (List.toFinset_card_of_nodup (T.lts_nodup hT x)).symm
  have hdisj : (↑(Finset.univ : Finset X) : Set X).PairwiseDisjoint f := fun x₁ _ x₂ _ hne ↦
    Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
      T.lts_disjoint hT hne (List.mem_toFinset.mp hy₁) (List.mem_toFinset.mp hy₂)
  have hbi : Finset.univ.biUnion f = Finset.univ.erase (T.minTaxon T.root) := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, List.mem_toFinset,
      Finset.mem_erase, and_true]
    rw [T.mem_lts_iff_exists_lt hT y]
    exact ⟨fun ⟨z, hz⟩ heq ↦ absurd (heq ▸ hz) (not_lt_of_ge (T.minTaxon_root_le z)),
      fun hne ↦ ⟨T.minTaxon T.root, lt_of_le_of_ne (T.minTaxon_root_le y) hne.symm⟩⟩
  calc
    ∑ x : X, (T.lts hT x).length = ∑ x : X, (f x).card := Finset.sum_congr rfl fun x _ ↦ hlen x
    _ = (Finset.univ.biUnion f).card := (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ.erase (T.minTaxon T.root)).card := by rw [hbi]
    _ = Fintype.card X - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma pathInterior_map {α β : Type*} (f : α → β) (l : List α) :
    Digraph.pathInterior (l.map f) = (Digraph.pathInterior l).map f := by
  simp [Digraph.pathInterior_def, List.map_tail, List.map_dropLast]

/-- Isomorphisms preserve lineage taxon strings. -/
theorem Iso.lts_eq {T₁ : PhylogeneticNetwork V X} {T₂ : PhylogeneticNetwork W X}
    (φ : T₁.Iso T₂) (hT₁ : T₁.IsTree) (x : X) :
    T₂.lts (φ.isTree_iff.mp hT₁) x = T₁.lts hT₁ x := by
  have hT₂ := φ.isTree_iff.mp hT₁
  let P₁ := T₁.pathFromTo hT₁ (T₁.isBelow_taxonVertex_internalNodeOf hT₁ x)
  have hP₁ := T₁.isDirectedPathFromTo_pathFromTo hT₁ (T₁.isBelow_taxonVertex_internalNodeOf hT₁ x)
  have hPmap : T₂.digraph.IsDirectedPathFromTo (P₁.map φ)
      (T₂.internalNodeOf hT₂ x) (T₂.taxonVertex x) := by
    refine ⟨⟨fun hnil ↦ hP₁.1.ne_nil (List.map_eq_nil_iff.mp hnil),
      hP₁.1.nodup.map φ.toIso.injective, ?_⟩, ?_, ?_⟩
    · rw [List.isChain_map]; exact hP₁.1.isChain.imp fun _ _ h ↦ φ.adj_iff.mpr h
    · rw [List.head?_map, hP₁.2.1]; simp [φ.internalNodeOf_eq hT₁ x]
    · rw [List.getLast?_map, hP₁.2.2]; simp [φ.map_taxonVertex x]
  have hP₂ := (T₂.eq_pathFromTo_of_isDirectedPathFromTo hT₂
    (T₂.isBelow_taxonVertex_internalNodeOf hT₂ x) hPmap).symm
  rw [lts_def, lts_def, hP₂, pathInterior_map, List.map_map]
  refine List.map_congr_left fun v _ ↦ ?_
  exact φ.nodeLabel_eq hT₁ v

end LTS

end PaperLib.PhylogeneticNetwork
