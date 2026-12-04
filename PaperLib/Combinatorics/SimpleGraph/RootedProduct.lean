module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SignedGraph.RootedProduct
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Structural API for Uniform Rooted Products of Simple Graphs

This module extends the canonical uniform rooted product `SimpleGraph.uniformRootedProduct`
($G \circ_r H$, defined in `PaperLib.Combinatorics.SignedGraph.RootedProduct`) with structural,
categorical, neighborhood, connectivity, and witness results under standard Lean axioms:

1. **Adjacency and subgraph relations**: `SimpleGraph.uniformRootedProduct_adj_of_ne_fst`,
   monotonicity (`SimpleGraph.uniformRootedProduct_mono`), edgeless specialization
   (`SimpleGraph.bot_uniformRootedProduct_bot`), and spanning-subgraph inclusion into the Cartesian
   (box) product (`SimpleGraph.uniformRootedProduct_le_boxProd`).
2. **Canonical embeddings and isomorphisms**: induced base and fiber embeddings
   (`SimpleGraph.Embedding.uniformRootedProductBase`,
   `SimpleGraph.Embedding.uniformRootedProductFiber`), factor isomorphism congruence
   (`SimpleGraph.Iso.uniformRootedProductCongr`, `SimpleGraph.Iso.uniformRootedProductCongr_refl`,
   `SimpleGraph.Iso.uniformRootedProductCongr_trans`), and single-vertex factor collapses
   (`SimpleGraph.uniformRootedProductUniqueLeftIso`,
   `SimpleGraph.uniformRootedProductUniqueRightIso`).
3. **Open neighborhoods, closed neighborhoods, and vertex degrees**: exact set and finset
   decompositions at root vertices `(g, r)` and non-root vertices `(g, w)` (`w ≠ r`)
   (`SimpleGraph.neighborSet_uniformRootedProduct_root`,
   `SimpleGraph.neighborSet_uniformRootedProduct_of_ne`,
   `SimpleGraph.closedNeighborSet_uniformRootedProduct_root`,
   `SimpleGraph.closedNeighborSet_uniformRootedProduct_of_ne`,
   `SimpleGraph.neighborFinset_uniformRootedProduct_root`,
   `SimpleGraph.neighborFinset_uniformRootedProduct_of_ne`,
   `SimpleGraph.closedNeighborFinset_uniformRootedProduct_root`,
   `SimpleGraph.closedNeighborFinset_uniformRootedProduct_of_ne`), local finiteness
   (`SimpleGraph.uniformRootedProductFintypeNeighborSet`), and degree formulas
   (`SimpleGraph.degree_uniformRootedProduct_root`,
   `SimpleGraph.degree_uniformRootedProduct_of_ne`).
4. **Isolated vertices, reachability, and connectivity**: absence of isolated vertices
   (`SimpleGraph.HasNoIsolatedVertices.uniformRootedProduct_of_right`,
   `SimpleGraph.HasNoIsolatedVertices.uniformRootedProduct_of_connected`,
   `SimpleGraph.hasNoIsolatedVertices_uniformRootedProduct_iff`), exact walk-reachability
   decomposition (`SimpleGraph.reachable_uniformRootedProduct_iff`), and preconnectedness /
   connectedness preservation and reflection (`SimpleGraph.Preconnected.uniformRootedProduct`,
   `SimpleGraph.Preconnected.of_uniformRootedProduct_left`,
   `SimpleGraph.Preconnected.of_uniformRootedProduct_right`,
   `SimpleGraph.Connected.of_uniformRootedProduct_left`,
   `SimpleGraph.Connected.of_uniformRootedProduct_right`,
   `SimpleGraph.connected_uniformRootedProduct`).
5. **Non-trivial witnesses**: existence of adjacent pairs and distinct non-adjacent pairs in
   rooted products of complete graphs on nontrivial vertex types
   (`SimpleGraph.exists_adj_uniformRootedProduct_nontrivial`,
   `SimpleGraph.exists_not_adj_uniformRootedProduct_nontrivial`).

## Main declarations

- `SimpleGraph.uniformRootedProduct_adj_of_ne_fst`, `SimpleGraph.uniformRootedProduct_mono`,
  `SimpleGraph.bot_uniformRootedProduct_bot`, `SimpleGraph.uniformRootedProduct_le_boxProd`
- `SimpleGraph.Embedding.uniformRootedProductBase`,
  `SimpleGraph.Embedding.uniformRootedProductBase_apply`,
  `SimpleGraph.Embedding.uniformRootedProductFiber`,
  `SimpleGraph.Embedding.uniformRootedProductFiber_apply`,
  `SimpleGraph.Iso.uniformRootedProductCongr`, `SimpleGraph.Iso.uniformRootedProductCongr_apply`,
  `SimpleGraph.Iso.uniformRootedProductCongr_symm_apply`,
  `SimpleGraph.Iso.uniformRootedProductCongr_refl`,
  `SimpleGraph.Iso.uniformRootedProductCongr_trans`,
  `SimpleGraph.uniformRootedProductUniqueLeftIso`,
  `SimpleGraph.uniformRootedProductUniqueLeftIso_apply`,
  `SimpleGraph.uniformRootedProductUniqueLeftIso_symm_apply`,
  `SimpleGraph.uniformRootedProductUniqueRightIso`,
  `SimpleGraph.uniformRootedProductUniqueRightIso_apply`,
  `SimpleGraph.uniformRootedProductUniqueRightIso_symm_apply`
- `SimpleGraph.neighborSet_uniformRootedProduct_root`,
  `SimpleGraph.neighborSet_uniformRootedProduct_of_ne`,
  `SimpleGraph.closedNeighborSet_uniformRootedProduct_root`,
  `SimpleGraph.closedNeighborSet_uniformRootedProduct_of_ne`,
  `SimpleGraph.uniformRootedProductFintypeNeighborSet`,
  `SimpleGraph.neighborFinset_uniformRootedProduct_root`,
  `SimpleGraph.neighborFinset_uniformRootedProduct_of_ne`,
  `SimpleGraph.closedNeighborFinset_uniformRootedProduct_root`,
  `SimpleGraph.closedNeighborFinset_uniformRootedProduct_of_ne`,
  `SimpleGraph.degree_uniformRootedProduct_root`, `SimpleGraph.degree_uniformRootedProduct_of_ne`
- `SimpleGraph.HasNoIsolatedVertices.uniformRootedProduct_of_right`,
  `SimpleGraph.HasNoIsolatedVertices.uniformRootedProduct_of_connected`,
  `SimpleGraph.hasNoIsolatedVertices_uniformRootedProduct_iff`,
  `SimpleGraph.reachable_uniformRootedProduct_iff`, `SimpleGraph.Preconnected.uniformRootedProduct`,
  `SimpleGraph.Preconnected.of_uniformRootedProduct_left`,
  `SimpleGraph.Preconnected.of_uniformRootedProduct_right`,
  `SimpleGraph.Connected.of_uniformRootedProduct_left`,
  `SimpleGraph.Connected.of_uniformRootedProduct_right`,
  `SimpleGraph.connected_uniformRootedProduct`
- `SimpleGraph.exists_adj_uniformRootedProduct_nontrivial`,
  `SimpleGraph.exists_not_adj_uniformRootedProduct_nontrivial`
-/

public section

namespace SimpleGraph

/-! ### 1. Adjacency and Subgraph Structure -/

section SubgraphStructure

variable {V W : Type*}

/-- Adjacency between vertices in distinct fibers of `G.uniformRootedProduct H r` requires both
vertices to lie in the root slice `V × {r}` and be adjacent in `G`. -/
theorem uniformRootedProduct_adj_of_ne_fst {G : SimpleGraph V} {H : SimpleGraph W} {r : W}
    {x y : V × W} (h : x.1 ≠ y.1) :
    (G.uniformRootedProduct H r).Adj x y ↔ G.Adj x.1 y.1 ∧ x.2 = r ∧ y.2 = r := by
  simp [h]

/-- Monotonicity of `SimpleGraph.uniformRootedProduct` in both graph factors. -/
@[gcongr]
theorem uniformRootedProduct_mono {G₁ G₂ : SimpleGraph V} {H₁ H₂ : SimpleGraph W}
    (hG : G₁ ≤ G₂) (hH : H₁ ≤ H₂) (r : W) :
    G₁.uniformRootedProduct H₁ r ≤ G₂.uniformRootedProduct H₂ r := by
  intro x y hxy
  rw [uniformRootedProduct_adj] at hxy ⊢
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, hx, hy⟩
  · exact Or.inl ⟨h1, hH h2⟩
  · exact Or.inr ⟨hG h1, hx, hy⟩

/-- The uniform rooted product of two edgeless graphs is edgeless. -/
@[simp]
theorem bot_uniformRootedProduct_bot (r : W) :
    (⊥ : SimpleGraph V).uniformRootedProduct (⊥ : SimpleGraph W) r = ⊥ := by
  ext x y; simp

/-- The uniform rooted product `G.uniformRootedProduct H r` is a spanning subgraph of the
Cartesian (box) product `G □ H`. -/
theorem uniformRootedProduct_le_boxProd (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    G.uniformRootedProduct H r ≤ G □ H := by
  intro x y hxy
  rw [uniformRootedProduct_adj] at hxy
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, hx, hy⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl ⟨h1, hx.trans hy.symm⟩

end SubgraphStructure

/-! ### 2. Canonical Embeddings and Isomorphisms -/

section EmbeddingsAndIsos

variable {V V' V'' W W' W'' : Type*}

/-- Canonical induced graph embedding of the base graph `G` into the root slice `V × {r}` of
`G.uniformRootedProduct H r`. -/
def Embedding.uniformRootedProductBase (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    G ↪g G.uniformRootedProduct H r where
  toFun g := (g, r)
  inj' := Prod.mk_left_injective r
  map_rel_iff' {_ _} := uniformRootedProduct_adj_root

@[simp]
lemma Embedding.uniformRootedProductBase_apply (G : SimpleGraph V) (H : SimpleGraph W) (r : W)
    (g : V) : Embedding.uniformRootedProductBase G H r g = (g, r) := by rfl

/-- Canonical induced graph embedding of the fiber graph `H` at base vertex `g : V` into
`G.uniformRootedProduct H r`. -/
def Embedding.uniformRootedProductFiber (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (g : V) :
    H ↪g G.uniformRootedProduct H r where
  toFun := Prod.mk g
  inj' := Prod.mk_right_injective g
  map_rel_iff' {_ _} := uniformRootedProduct_adj_same_fst

@[simp]
lemma Embedding.uniformRootedProductFiber_apply (G : SimpleGraph V) (H : SimpleGraph W) (r : W)
    (g : V) (w : W) : Embedding.uniformRootedProductFiber G H r g w = (g, w) := by rfl

/-- Congruence isomorphism
`G.uniformRootedProduct H r ≃g G'.uniformRootedProduct H' (e₂ r)` induced by factor
isomorphisms `e₁ : G ≃g G'` and `e₂ : H ≃g H'`. -/
def Iso.uniformRootedProductCongr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e₁ : G ≃g G') (e₂ : H ≃g H') (r : W) :
    G.uniformRootedProduct H r ≃g G'.uniformRootedProduct H' (e₂ r) where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with ⟨g₁, w₁⟩; rcases y with ⟨g₂, w₂⟩
    simp [e₁.injective.eq_iff, e₂.injective.eq_iff, e₁.map_adj_iff, e₂.map_adj_iff]

@[simp]
lemma Iso.uniformRootedProductCongr_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e₁ : G ≃g G') (e₂ : H ≃g H') (r : W) (p : V × W) :
    Iso.uniformRootedProductCongr e₁ e₂ r p = (e₁ p.1, e₂ p.2) := by rfl

@[simp]
lemma Iso.uniformRootedProductCongr_symm_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e₁ : G ≃g G') (e₂ : H ≃g H') (r : W) (p : V' × W') :
    (Iso.uniformRootedProductCongr e₁ e₂ r).symm p = (e₁.symm p.1, e₂.symm p.2) := by rfl

@[simp]
lemma Iso.uniformRootedProductCongr_refl (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    Iso.uniformRootedProductCongr (Iso.refl (G := G)) (Iso.refl (G := H)) r = Iso.refl := by
  ext ⟨g, w⟩ <;> rfl

lemma Iso.uniformRootedProductCongr_trans {G : SimpleGraph V} {G' : SimpleGraph V'}
    {G'' : SimpleGraph V''} {H : SimpleGraph W} {H' : SimpleGraph W'} {H'' : SimpleGraph W''}
    (e₁ : G ≃g G') (e₂ : H ≃g H') (f₁ : G' ≃g G'') (f₂ : H' ≃g H'') (r : W) :
    (Iso.uniformRootedProductCongr e₁ e₂ r).trans (Iso.uniformRootedProductCongr f₁ f₂ (e₂ r)) =
      Iso.uniformRootedProductCongr (e₁.trans f₁) (e₂.trans f₂) r := by
  ext ⟨g, w⟩ <;> rfl

/-- When the base vertex type `V` has a unique element, `G.uniformRootedProduct H r` is
canonically isomorphic to `H`. -/
def uniformRootedProductUniqueLeftIso [Unique V] (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) : G.uniformRootedProduct H r ≃g H where
  toEquiv := Equiv.uniqueProd W V
  map_rel_iff' {x y} := by
    rcases x with ⟨g₁, w₁⟩; rcases y with ⟨g₂, w₂⟩
    have hg : g₁ = g₂ := Subsingleton.elim g₁ g₂
    subst hg
    exact uniformRootedProduct_adj_same_fst.symm

@[simp]
lemma uniformRootedProductUniqueLeftIso_apply [Unique V] (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (p : V × W) : uniformRootedProductUniqueLeftIso G H r p = p.2 := by rfl

@[simp]
lemma uniformRootedProductUniqueLeftIso_symm_apply [Unique V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (w : W) :
    (uniformRootedProductUniqueLeftIso G H r).symm w = (default, w) := by rfl

/-- When the fiber vertex type `W` has a unique element, `G.uniformRootedProduct H r` is
canonically isomorphic to `G`. -/
def uniformRootedProductUniqueRightIso [Unique W] (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) : G.uniformRootedProduct H r ≃g G where
  toEquiv := Equiv.prodUnique V W
  map_rel_iff' {x y} := by
    rcases x with ⟨g₁, w₁⟩; rcases y with ⟨g₂, w₂⟩
    have hw₁ : w₁ = r := Subsingleton.elim w₁ r
    have hw₂ : w₂ = r := Subsingleton.elim w₂ r
    subst hw₁ hw₂
    exact uniformRootedProduct_adj_root.symm

@[simp]
lemma uniformRootedProductUniqueRightIso_apply [Unique W] (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (p : V × W) : uniformRootedProductUniqueRightIso G H r p = p.1 := by rfl

@[simp]
lemma uniformRootedProductUniqueRightIso_symm_apply [Unique W] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (g : V) :
    (uniformRootedProductUniqueRightIso G H r).symm g = (g, default) := by rfl

end EmbeddingsAndIsos

/-! ### 3. Neighborhoods, Closed Neighborhoods, and Degrees -/

section NeighborhoodsAndDegrees

variable {V W : Type*}

/-- Open neighborhood of a root-slice vertex `(g, r)` in `G.uniformRootedProduct H r`. -/
theorem neighborSet_uniformRootedProduct_root (G : SimpleGraph V) (H : SimpleGraph W) (r : W)
    (g : V) :
    (G.uniformRootedProduct H r).neighborSet (g, r) =
      (G.neighborSet g ×ˢ {r}) ∪ ({g} ×ˢ H.neighborSet r) := by
  ext ⟨g', w'⟩
  simp only [mem_neighborSet, uniformRootedProduct_adj, Set.mem_union, Set.mem_prod,
    Set.mem_singleton_iff, true_and, eq_comm]
  tauto

/-- Open neighborhood of a non-root vertex `(g, w)` (`w ≠ r`) in `G.uniformRootedProduct H r`. -/
theorem neighborSet_uniformRootedProduct_of_ne (G : SimpleGraph V) (H : SimpleGraph W) {r w : W}
    (hw : w ≠ r) (g : V) :
    (G.uniformRootedProduct H r).neighborSet (g, w) = {g} ×ˢ H.neighborSet w := by
  ext ⟨g', w'⟩
  simp [mem_neighborSet, hw, eq_comm]

/-- Closed neighborhood of a root-slice vertex `(g, r)` in `G.uniformRootedProduct H r`. -/
theorem closedNeighborSet_uniformRootedProduct_root (G : SimpleGraph V) (H : SimpleGraph W)
    (r : W) (g : V) :
    (G.uniformRootedProduct H r).closedNeighborSet (g, r) =
      (G.neighborSet g ×ˢ {r}) ∪ ({g} ×ˢ H.closedNeighborSet r) := by
  ext ⟨g', w'⟩
  simp only [mem_closedNeighborSet, Prod.mk.injEq, uniformRootedProduct_adj, Set.mem_union,
    Set.mem_prod, mem_neighborSet, Set.mem_singleton_iff]
  by_cases hw : w' = r
  · subst hw
    simp [eq_comm, or_comm]
  · simp [hw, eq_comm]

/-- Closed neighborhood of a non-root vertex `(g, w)` (`w ≠ r`) in
`G.uniformRootedProduct H r`. -/
theorem closedNeighborSet_uniformRootedProduct_of_ne (G : SimpleGraph V) (H : SimpleGraph W)
    {r w : W} (hw : w ≠ r) (g : V) :
    (G.uniformRootedProduct H r).closedNeighborSet (g, w) = {g} ×ˢ H.closedNeighborSet w := by
  ext ⟨g', w'⟩
  simp [mem_closedNeighborSet, hw, eq_comm, and_or_left]

/-- Local finiteness of `G.uniformRootedProduct H r` at `(g, w)` inherited from local finiteness of
`G` at `g` and `H` at `w`. -/
noncomputable instance uniformRootedProductFintypeNeighborSet (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) (x : V × W) [Fintype (G.neighborSet x.1)]
    [Fintype (H.neighborSet x.2)] :
    Fintype ((G.uniformRootedProduct H r).neighborSet x) := by
  classical
  exact Fintype.subtype
    (if x.2 = r then (G.neighborFinset x.1 ×ˢ {r}) ∪ ({x.1} ×ˢ H.neighborFinset x.2)
     else {x.1} ×ˢ H.neighborFinset x.2)
    (fun y ↦ by
      rcases x with ⟨g, w⟩
      split_ifs with hw
      · subst hw
        rw [← Finset.mem_coe, Finset.coe_union, Finset.coe_product, Finset.coe_product,
          coe_neighborFinset, coe_neighborFinset, Finset.coe_singleton, Finset.coe_singleton,
          ← neighborSet_uniformRootedProduct_root]
      · rw [← Finset.mem_coe, Finset.coe_product, Finset.coe_singleton, coe_neighborFinset,
          ← neighborSet_uniformRootedProduct_of_ne G H hw g])

/-- Open neighborhood finset of a root-slice vertex `(g, r)` in `G.uniformRootedProduct H r`. -/
theorem neighborFinset_uniformRootedProduct_root [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (g : V)
    [Fintype (G.neighborSet g)] [Fintype (H.neighborSet r)]
    [Fintype ((G.uniformRootedProduct H r).neighborSet (g, r))] :
    (G.uniformRootedProduct H r).neighborFinset (g, r) =
      (G.neighborFinset g ×ˢ {r}) ∪ ({g} ×ˢ H.neighborFinset r) := by
  rw [← Finset.coe_inj, coe_neighborFinset, Finset.coe_union, Finset.coe_product,
    Finset.coe_product, coe_neighborFinset, coe_neighborFinset, Finset.coe_singleton,
    Finset.coe_singleton, neighborSet_uniformRootedProduct_root]

/-- Open neighborhood finset of a non-root vertex `(g, w)` (`w ≠ r`) in
`G.uniformRootedProduct H r`. -/
theorem neighborFinset_uniformRootedProduct_of_ne
    (G : SimpleGraph V) (H : SimpleGraph W) {r w : W} (hw : w ≠ r) (g : V)
    [Fintype (H.neighborSet w)] [Fintype ((G.uniformRootedProduct H r).neighborSet (g, w))] :
    (G.uniformRootedProduct H r).neighborFinset (g, w) = {g} ×ˢ H.neighborFinset w := by
  rw [← Finset.coe_inj, coe_neighborFinset, Finset.coe_product, Finset.coe_singleton,
    coe_neighborFinset, neighborSet_uniformRootedProduct_of_ne G H hw g]

/-- Closed neighborhood finset of a root-slice vertex `(g, r)` in
`G.uniformRootedProduct H r`. -/
theorem closedNeighborFinset_uniformRootedProduct_root [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (g : V)
    [Fintype (G.neighborSet g)] :
    (G.uniformRootedProduct H r).closedNeighborFinset (g, r) =
      (G.neighborFinset g ×ˢ {r}) ∪ ({g} ×ˢ H.closedNeighborFinset r) := by
  rw [← Finset.coe_inj, coe_closedNeighborFinset, Finset.coe_union, Finset.coe_product,
    Finset.coe_product, coe_neighborFinset, Finset.coe_singleton, Finset.coe_singleton,
    coe_closedNeighborFinset, closedNeighborSet_uniformRootedProduct_root]

/-- Closed neighborhood finset of a non-root vertex `(g, w)` (`w ≠ r`) in
`G.uniformRootedProduct H r`. -/
theorem closedNeighborFinset_uniformRootedProduct_of_ne [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) {r w : W} (hw : w ≠ r) (g : V) :
    (G.uniformRootedProduct H r).closedNeighborFinset (g, w) =
      {g} ×ˢ H.closedNeighborFinset w := by
  rw [← Finset.coe_inj, coe_closedNeighborFinset, Finset.coe_product, Finset.coe_singleton,
    coe_closedNeighborFinset, closedNeighborSet_uniformRootedProduct_of_ne G H hw g]

/-- Degree of a root-slice vertex `(g, r)` in `G.uniformRootedProduct H r`:
`deg_{G ∘_r H}(g, r) = deg_G(g) + deg_H(r)`. -/
theorem degree_uniformRootedProduct_root (G : SimpleGraph V) (H : SimpleGraph W) (r : W) (g : V)
    [Fintype (G.neighborSet g)] [Fintype (H.neighborSet r)]
    [Fintype ((G.uniformRootedProduct H r).neighborSet (g, r))] :
    (G.uniformRootedProduct H r).degree (g, r) = G.degree g + H.degree r := by
  classical
  have hdisj : Disjoint (G.neighborFinset g ×ˢ ({r} : Finset W))
      ({g} ×ˢ H.neighborFinset r) :=
    Finset.disjoint_product.mpr <| Or.inl <| G.neighborFinset_disjoint_singleton g
  rw [degree, degree, degree, neighborFinset_uniformRootedProduct_root,
    Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_singleton, Finset.card_singleton, mul_one, one_mul]

/-- Degree of a non-root vertex `(g, w)` (`w ≠ r`) in `G.uniformRootedProduct H r`:
`deg_{G ∘_r H}(g, w) = deg_H(w)`. -/
theorem degree_uniformRootedProduct_of_ne (G : SimpleGraph V) (H : SimpleGraph W) {r w : W}
    (hw : w ≠ r) (g : V) [Fintype (H.neighborSet w)]
    [Fintype ((G.uniformRootedProduct H r).neighborSet (g, w))] :
    (G.uniformRootedProduct H r).degree (g, w) = H.degree w := by
  rw [degree, degree, neighborFinset_uniformRootedProduct_of_ne G H hw g, Finset.card_product,
    Finset.card_singleton, one_mul]

end NeighborhoodsAndDegrees

/-! ### 4. Isolated Vertices, Reachability, and Connectivity -/

section Connectivity

variable {V W : Type*}

/-- If `H` has no isolated vertices, then `G.uniformRootedProduct H r` has no isolated vertices for
any base graph `G` and root `r`. -/
theorem HasNoIsolatedVertices.uniformRootedProduct_of_right {H : SimpleGraph W}
    (hH : H.HasNoIsolatedVertices) (G : SimpleGraph V) (r : W) :
    (G.uniformRootedProduct H r).HasNoIsolatedVertices := by
  rintro ⟨g, w⟩
  obtain ⟨w', hw'⟩ := hH w
  exact ⟨(g, w'), uniformRootedProduct_adj.mpr (Or.inl ⟨rfl, hw'⟩)⟩

/-- If `G` has no isolated vertices and `H` is connected, then `G.uniformRootedProduct H r` has
no isolated vertices. -/
theorem HasNoIsolatedVertices.uniformRootedProduct_of_connected {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.HasNoIsolatedVertices) (hH : H.Connected) (r : W) :
    (G.uniformRootedProduct H r).HasNoIsolatedVertices := by
  by_cases hnt : Nontrivial W
  · refine HasNoIsolatedVertices.uniformRootedProduct_of_right (fun w ↦ ?_) G r
    obtain ⟨w', hw'⟩ := exists_ne w
    obtain ⟨p⟩ := hH w w'
    cases p with
    | nil => exact absurd rfl hw'
    | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rintro ⟨g, w⟩
    obtain ⟨g', hg'⟩ := hG g
    exact ⟨(g', r), uniformRootedProduct_adj.mpr (Or.inr ⟨hg', Subsingleton.elim w r, rfl⟩)⟩

/-- Necessary and sufficient characterization of when `G.uniformRootedProduct H r` has no isolated
vertices on a nonempty base vertex type `V`. -/
theorem hasNoIsolatedVertices_uniformRootedProduct_iff [Nonempty V] (G : SimpleGraph V)
    (H : SimpleGraph W) (r : W) :
    (G.uniformRootedProduct H r).HasNoIsolatedVertices ↔
      H.HasNoIsolatedVertices ∨
        (G.HasNoIsolatedVertices ∧ ∀ w : W, w ≠ r → ∃ w' : W, H.Adj w w') := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hv : ∃ w' : W, H.Adj r w'
    · left
      intro w
      by_cases hwr : w = r
      · subst hwr; exact hv
      · obtain ⟨⟨g', w'⟩, hadj⟩ := h (Classical.arbitrary V, w)
        rcases uniformRootedProduct_adj.mp hadj with ⟨_, hadjH⟩ | ⟨_, hw_eq, _⟩
        · exact ⟨w', hadjH⟩
        · exact absurd hw_eq hwr
    · right
      refine ⟨fun g ↦ ?_, fun w hwr ↦ ?_⟩
      · obtain ⟨⟨g', w'⟩, hadj⟩ := h (g, r)
        rcases uniformRootedProduct_adj.mp hadj with ⟨_, hadjH⟩ | ⟨hadjG, _, _⟩
        · exact absurd ⟨w', hadjH⟩ hv
        · exact ⟨g', hadjG⟩
      · obtain ⟨⟨g', w'⟩, hadj⟩ := h (Classical.arbitrary V, w)
        rcases uniformRootedProduct_adj.mp hadj with ⟨_, hadjH⟩ | ⟨_, hw_eq, _⟩
        · exact ⟨w', hadjH⟩
        · exact absurd hw_eq hwr
  · rintro (hH | ⟨hG, hHne⟩)
    · exact hH.uniformRootedProduct_of_right G r
    · rintro ⟨g, w⟩
      by_cases hwr : w = r
      · subst hwr
        obtain ⟨g', hg'⟩ := hG g
        exact ⟨(g', w), uniformRootedProduct_adj.mpr (Or.inr ⟨hg', rfl, rfl⟩)⟩
      · obtain ⟨w', hw'⟩ := hHne w hwr
        exact ⟨(g, w'), uniformRootedProduct_adj.mpr (Or.inl ⟨rfl, hw'⟩)⟩

/-- Exact characterization of walk reachability in `G.uniformRootedProduct H r`: two vertices lie
in the same connected component iff either they lie in the same fiber and are reachable in `H`, or
both reach the root slice in their respective fibers and their base projections are reachable in
`G`. -/
theorem reachable_uniformRootedProduct_iff (G : SimpleGraph V) (H : SimpleGraph W) (r : W)
    (x y : V × W) :
    (G.uniformRootedProduct H r).Reachable x y ↔
      (x.1 = y.1 ∧ H.Reachable x.2 y.2) ∨
        (H.Reachable x.2 r ∧ G.Reachable x.1 y.1 ∧ H.Reachable r y.2) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl ⟨rfl, Reachable.refl _⟩
    | @cons x z y hadj q ih =>
      rcases ih with ⟨hzy1, hzy2⟩ | ⟨hzr, hzy1, hry2⟩
      · rcases uniformRootedProduct_adj.mp hadj with ⟨hxz1, hxz2⟩ | ⟨hxz1, hxr, hzr⟩
        · exact Or.inl ⟨hxz1.trans hzy1, hxz2.reachable.trans hzy2⟩
        · exact Or.inr ⟨by rw [hxr], hzy1 ▸ hxz1.reachable, hzr ▸ hzy2⟩
      · rcases uniformRootedProduct_adj.mp hadj with ⟨hxz1, hxz2⟩ | ⟨hxz1, hxr, _⟩
        · exact Or.inr ⟨hxz2.reachable.trans hzr, hxz1 ▸ hzy1, hry2⟩
        · exact Or.inr ⟨by rw [hxr], hxz1.reachable.trans hzy1, hry2⟩
  · rintro (⟨h1, ⟨p⟩⟩ | ⟨⟨p₁⟩, ⟨p₂⟩, ⟨p₃⟩⟩)
    · rcases x with ⟨g₁, w₁⟩; rcases y with ⟨g₂, w₂⟩
      dsimp at h1; subst h1
      exact ⟨p.map (Embedding.uniformRootedProductFiber G H r g₁).toHom⟩
    · exact ⟨((p₁.map (Embedding.uniformRootedProductFiber G H r x.1).toHom).append
        (p₂.map (Embedding.uniformRootedProductBase G H r).toHom)).append
        (p₃.map (Embedding.uniformRootedProductFiber G H r y.1).toHom)⟩

/-- The uniform rooted product of two preconnected graphs is preconnected. -/
protected theorem Preconnected.uniformRootedProduct {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Preconnected) (hH : H.Preconnected) (r : W) :
    (G.uniformRootedProduct H r).Preconnected := fun x y ↦
  (reachable_uniformRootedProduct_iff G H r x y).mpr <| Or.inr ⟨hH x.2 r, hG x.1 y.1, hH r y.2⟩

/-- If `G.uniformRootedProduct H r` is preconnected, then the base graph `G` is preconnected. -/
protected theorem Preconnected.of_uniformRootedProduct_left {G : SimpleGraph V} {H : SimpleGraph W}
    {r : W} (h : (G.uniformRootedProduct H r).Preconnected) : G.Preconnected :=
  have : Nonempty W := ⟨r⟩
  (h.mono (uniformRootedProduct_le_boxProd G H r)).ofBoxProdLeft

/-- If `G.uniformRootedProduct H r` is preconnected and `V` is nonempty, then the fiber graph `H`
is preconnected. -/
protected theorem Preconnected.of_uniformRootedProduct_right [Nonempty V] {G : SimpleGraph V}
    {H : SimpleGraph W} {r : W} (h : (G.uniformRootedProduct H r).Preconnected) :
    H.Preconnected :=
  (h.mono (uniformRootedProduct_le_boxProd G H r)).ofBoxProdRight

/-- If `G.uniformRootedProduct H r` is connected, then the base graph `G` is connected. -/
protected theorem Connected.of_uniformRootedProduct_left {G : SimpleGraph V} {H : SimpleGraph W}
    {r : W} (h : (G.uniformRootedProduct H r).Connected) : G.Connected :=
  (h.mono (uniformRootedProduct_le_boxProd G H r)).ofBoxProdLeft

/-- If `G.uniformRootedProduct H r` is connected, then the fiber graph `H` is connected. -/
protected theorem Connected.of_uniformRootedProduct_right {G : SimpleGraph V} {H : SimpleGraph W}
    {r : W} (h : (G.uniformRootedProduct H r).Connected) : H.Connected :=
  (h.mono (uniformRootedProduct_le_boxProd G H r)).ofBoxProdRight

/-- The uniform rooted product `G.uniformRootedProduct H r` is connected if and only if both `G`
and `H` are connected. -/
@[simp]
theorem connected_uniformRootedProduct (G : SimpleGraph V) (H : SimpleGraph W) (r : W) :
    (G.uniformRootedProduct H r).Connected ↔ G.Connected ∧ H.Connected :=
  ⟨fun h ↦ ⟨h.of_uniformRootedProduct_left, h.of_uniformRootedProduct_right⟩,
    fun ⟨hG, hH⟩ ↦ hG.uniformRootedProduct hH r⟩

end Connectivity

/-! ### 5. Non-Trivial Witnesses -/

section Witnesses

variable {V W : Type*}

/-- Positive witness for `SimpleGraph.uniformRootedProduct`: whenever `V` is nontrivial, the
uniform rooted product of complete graphs
`(⊤ : SimpleGraph V).uniformRootedProduct (⊤ : SimpleGraph W) r` contains adjacent vertices. -/
theorem exists_adj_uniformRootedProduct_nontrivial [Nontrivial V] (r : W) :
    ∃ x y : V × W,
      ((⊤ : SimpleGraph V).uniformRootedProduct (⊤ : SimpleGraph W) r).Adj x y := by
  obtain ⟨g₁, g₂, hg⟩ := exists_pair_ne V
  exact ⟨(g₁, r), (g₂, r), uniformRootedProduct_adj.mpr (Or.inr ⟨hg, rfl, rfl⟩)⟩

/-- Negative witness for `SimpleGraph.uniformRootedProduct`: whenever `V` and `W` are nontrivial,
even the uniform rooted product
`(⊤ : SimpleGraph V).uniformRootedProduct (⊤ : SimpleGraph W) r` of complete graphs contains
distinct non-adjacent vertices. -/
theorem exists_not_adj_uniformRootedProduct_nontrivial [Nontrivial V] [Nontrivial W] (r : W) :
    ∃ x y : V × W,
      x ≠ y ∧ ¬ ((⊤ : SimpleGraph V).uniformRootedProduct (⊤ : SimpleGraph W) r).Adj x y := by
  obtain ⟨g₁, g₂, hg⟩ := exists_pair_ne V
  obtain ⟨w, hw⟩ := exists_ne r
  refine ⟨(g₁, w), (g₂, r), fun h ↦ hg (congrArg Prod.fst h), fun hadj ↦ ?_⟩
  rcases uniformRootedProduct_adj.mp hadj with ⟨h1, _⟩ | ⟨_, h2, _⟩
  · exact hg h1
  · exact hw h2

end Witnesses

end SimpleGraph
