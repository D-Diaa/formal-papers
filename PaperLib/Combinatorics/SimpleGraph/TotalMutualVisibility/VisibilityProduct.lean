/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.IndepVisibility

/-!
# Isometric Subgraph Visibility Monotonicity, Maximum Degree Bounds, and Cartesian Products

This module develops distance-preserving (isometric) subgraph monotonicity for the
mutual-visibility number $\mu(G)$, the maximum-degree lower bound $\Delta(G) \le \mu(G)$, and
Cartesian product bounds and exact formulas for $\mu(G \mathbin{\square} H)$ on arbitrary (possibly
infinite, unless finiteness is stated) simple graphs:

1. **Distance-preserving (isometric) subgraphs and monotonicity of $\mu$**:
   - Stating isometricity directly on `SimpleGraph.edist` and `SimpleGraph.dist` (avoiding the
     upstream `SimpleGraph.wheelGraph` symbol conflict between `FailedZeroForcing.Products` and
     `VertexSpan.Metric` via `PartialCube.Wiener`), establishes one-sided distance domination
     (`Subgraph.edist_coe_eq_iff_le`, `edist_induce_eq_iff_le`), finite-distance preservation and
     equivalence on connected graphs (`Subgraph.dist_coe_of_edist_eq`,
     `Subgraph.edist_coe_eq_of_dist_eq`, `dist_induce_of_edist_eq`), inducedness, and connectivity
     inheritance (`Subgraph.isInduced_of_edist_eq`, `Subgraph.connected_of_edist_eq`,
     `connected_induce_of_edist_eq`).
   - One-way transfer of mutual visibility and mutual-visibility sets from a distance-preserving
     subgraph or induced subset to the ambient graph (`Subgraph.isMutualVisible_of_coe_of_edist_eq`,
     `Subgraph.isMutualVisibilitySet_image_of_edist_eq`, `isMutualVisible_of_induce_of_edist_eq`,
     `isMutualVisibilitySet_image_of_edist_induce_eq`), yielding monotonicity
     `Subgraph.mutualVisibilityNumber_le_of_edist_eq`,
     `Subgraph.mutualVisibilityNumber_le_of_dist_eq`, and
     `mutualVisibilityNumber_induce_le_of_edist_eq` on finite graphs.
   - Mutual-visibility restriction to convex subsets (`IsConvexSet.isMutualVisibilitySet_induce`)
     and convex subgraphs (`Subgraph.IsConvex.isMutualVisibilitySet_coe`).
2. **Maximum-degree lower bound**:
   - Every vertex neighborhood `G.neighborSet v` is a mutual-visibility set
     (`PaperLib.SimpleGraph.isMutualVisibilitySet_neighborSet`), yielding
     `PaperLib.SimpleGraph.degree_le_mutualVisibilityNumber` and
     `PaperLib.SimpleGraph.maxDegree_le_mutualVisibilityNumber`.
3. **Complete graphs and Cartesian product visibility bounds**:
   - Exact evaluation `mutualVisibilityNumber (⊤ : SimpleGraph V) = Nat.card V`
     (`PaperLib.SimpleGraph.mutualVisibilityNumber_top`).
   - Layer-convexity upper bounds
     `PaperLib.SimpleGraph.mutualVisibilityNumber_boxProd_le_mul_card_right`,
     `PaperLib.SimpleGraph.mutualVisibilityNumber_boxProd_le_mul_card_left`, and
     `PaperLib.SimpleGraph.mutualVisibilityNumber_boxProd_le_min` (for all finite graphs, without
     connectivity assumptions).
   - Product of a mutual-visibility set and an independent mutual-visibility set
     (`PaperLib.SimpleGraph.isMutualVisibilitySet_boxProd_of_isIndepSet`), general lower and
     two-sided bounds
     (`PaperLib.SimpleGraph.indepMutualVisibilityNumber_mul_mutualVisibilityNumber_le_boxProd`,
     `PaperLib.SimpleGraph.mutualVisibilityNumber_mul_indepMutualVisibilityNumber_le_boxProd`,
     `PaperLib.SimpleGraph.max_mul_indepMutualVisibilityNumber_le_boxProd`,
     `PaperLib.SimpleGraph.mutualVisibilityNumber_boxProd_bounds`), the prism product formula
     `PaperLib.SimpleGraph.mutualVisibilityNumber_top_boxProd` (for all `k : ℕ` when
     `mutualVisibilityNumber G = indepMutualVisibilityNumber G`), and the tree Cartesian product
     lower bound `PaperLib.SimpleGraph.IsTree.mul_mutualVisibilityNumber_le_boxProd`.
4. **Concrete non-vacuity and sharpness witnesses**:
   - Isometric non-convex subgraph witness on `cycleGraph 4` and a non-isometric spanning path
     subgraph inside `completeGraph (Fin 3)`.
   - Sharpness of $\Delta(G) \le \mu(G)$ on `starGraph (0 : Fin 4)` and strict inequality on
     `cycleGraph 4`.
   - Tree-product lower bound witness on `pathGraph 3 □ pathGraph 3`, two-sided bound witness on
     `(⊤ : SimpleGraph (Fin 2)) □ cycleGraph 5`, and exact prism formulas on
     `(⊤ : SimpleGraph (Fin k)) □ pathGraph 3` and `(⊤ : SimpleGraph (Fin k)) □ cycleGraph m`.

## Main declarations

- **Isometric subgraphs & subsets**:
  `PaperLib.SimpleGraph.Subgraph.edist_coe_eq_iff_le`,
  `PaperLib.SimpleGraph.Subgraph.dist_coe_of_edist_eq`,
  `PaperLib.SimpleGraph.Subgraph.edist_coe_eq_of_dist_eq`,
  `PaperLib.SimpleGraph.Subgraph.connected_of_edist_eq`,
  `PaperLib.SimpleGraph.Subgraph.isInduced_of_edist_eq`,
  `PaperLib.SimpleGraph.Subgraph.edist_top_coe`,
  `PaperLib.SimpleGraph.Subgraph.isMutualVisible_of_coe_of_edist_eq`,
  `PaperLib.SimpleGraph.Subgraph.isMutualVisibilitySet_image_of_edist_eq`,
  `PaperLib.SimpleGraph.Subgraph.mutualVisibilityNumber_le_of_edist_eq`,
  `PaperLib.SimpleGraph.Subgraph.mutualVisibilityNumber_le_of_dist_eq`,
  `PaperLib.SimpleGraph.edist_induce_eq_iff_le`,
  `PaperLib.SimpleGraph.dist_induce_of_edist_eq`,
  `PaperLib.SimpleGraph.connected_induce_of_edist_eq`,
  `PaperLib.SimpleGraph.Subgraph.edist_induce_verts_of_edist_eq`,
  `PaperLib.SimpleGraph.isMutualVisible_of_induce_of_edist_eq`,
  `PaperLib.SimpleGraph.isMutualVisibilitySet_image_of_edist_induce_eq`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_induce_le_of_edist_eq`,
  `PaperLib.SimpleGraph.IsConvexSet.isMutualVisibilitySet_induce`,
  `PaperLib.SimpleGraph.Subgraph.IsConvex.isMutualVisibilitySet_coe`.
- **Maximum degree bound**: `PaperLib.SimpleGraph.isMutualVisibilitySet_neighborSet`,
  `PaperLib.SimpleGraph.degree_le_mutualVisibilityNumber`,
  `PaperLib.SimpleGraph.maxDegree_le_mutualVisibilityNumber`.
- **Complete & Cartesian product bounds**: `PaperLib.SimpleGraph.mutualVisibilityNumber_top`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_boxProd_le_mul_card_right`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_boxProd_le_mul_card_left`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_boxProd_le_min`,
  `PaperLib.SimpleGraph.isMutualVisibilitySet_boxProd_of_isIndepSet`,
  `PaperLib.SimpleGraph.indepMutualVisibilityNumber_mul_mutualVisibilityNumber_le_boxProd`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_mul_indepMutualVisibilityNumber_le_boxProd`,
  `PaperLib.SimpleGraph.max_mul_indepMutualVisibilityNumber_le_boxProd`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_boxProd_bounds`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_top_boxProd`,
  `PaperLib.SimpleGraph.IsTree.mul_mutualVisibilityNumber_le_boxProd`.
- **Concrete witnesses**:
  `PaperLib.SimpleGraph.edist_induce_cycleGraph_four_zero_one_two`,
  `PaperLib.SimpleGraph.edist_top_induce_cycleGraph_four_zero_one_two`,
  `PaperLib.SimpleGraph.not_edist_eq_pathGraph_three_toSubgraph_top`,
  `PaperLib.SimpleGraph.maxDegree_starGraph_four_eq_mutualVisibilityNumber`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_cycleGraph_four`,
  `PaperLib.SimpleGraph.maxDegree_lt_mutualVisibilityNumber_cycleGraph_four`,
  `PaperLib.SimpleGraph.four_le_mutualVisibilityNumber_pathGraph_three_boxProd_self`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_top_boxProd_pathGraph_three`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_top_two_boxProd_pathGraph_three`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_top_boxProd_cycleGraph`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_top_four_boxProd_cycleGraph_six`,
  `PaperLib.SimpleGraph.mutualVisibilityNumber_bounds_top_two_boxProd_cycleGraph_five`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section WalkHelpers

private lemma nat_sSup_le {S : Set ℕ} {k : ℕ} (h : ∀ n ∈ S, n ≤ k) : sSup S ≤ k := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private lemma mem_internalVertices_cons {V : Type*} {G : SimpleGraph V} {u v w : V}
    (hadj : G.Adj u v) (p : G.Walk v w) {x : V}
    (hx : x ∈ (Walk.cons hadj p).internalVertices) : x = v ∨ x ∈ p.internalVertices := by
  cases p with
  | nil => simp at hx
  | cons h₂ q =>
    have heq : (Walk.cons hadj (Walk.cons h₂ q)).internalVertices =
        v :: (Walk.cons h₂ q).internalVertices := by
      simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
      exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)
    rw [heq, List.mem_cons] at hx
    exact hx

private lemma mem_internalVertices_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} {x : V} (hx : x ∈ (p.append q).internalVertices) :
    x ∈ p.internalVertices ∨ x = v ∨ x ∈ q.internalVertices := by
  induction p with
  | nil => exact Or.inr (Or.inr hx)
  | @cons a b c hab p' ih =>
    rw [Walk.cons_append] at hx
    rcases mem_internalVertices_cons hab (p'.append q) hx with hxb | hrec
    · subst hxb
      cases p' with
      | nil => exact Or.inr (Or.inl rfl)
      | cons hbc p'' =>
        left
        have heq : (Walk.cons hab (Walk.cons hbc p'')).internalVertices =
            x :: (Walk.cons hbc p'').internalVertices := by
          simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
          exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p'')
        rw [heq]
        exact List.mem_cons_self
    · rcases ih hrec with hp' | rfl | hq
      · left
        cases p' with
        | nil => simp at hp'
        | cons hbc p'' =>
          have heq : (Walk.cons hab (Walk.cons hbc p'')).internalVertices =
              b :: (Walk.cons hbc p'').internalVertices := by
            simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
            exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p'')
          rw [heq]
          exact List.mem_cons_of_mem _ hp'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hq)

private lemma length_boxProdLeft {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {g₁ g₂ : V} (p : G.Walk g₁ g₂) (h : W) :
    (p.boxProdLeft H h).length = p.length :=
  Walk.length_map _ p

private lemma length_boxProdRight {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : V) {h₁ h₂ : W} (q : H.Walk h₁ h₂) :
    (q.boxProdRight G g).length = q.length :=
  Walk.length_map _ q

private lemma mem_internalVertices_boxProdLeft {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {g₁ g₂ : V} (p : G.Walk g₁ g₂) (h : W)
    {z : V × W} (hz : z ∈ (p.boxProdLeft H h).internalVertices) :
    z.1 ∈ p.internalVertices ∧ z.2 = h := by
  change z ∈ (p.map (G.boxProdLeft H h).toHom).internalVertices at hz
  rw [Walk.internalVertices_map, List.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact ⟨ha, rfl⟩

private lemma mem_internalVertices_boxProdRight {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (g : V) {h₁ h₂ : W} (q : H.Walk h₁ h₂)
    {z : V × W} (hz : z ∈ (q.boxProdRight G g).internalVertices) :
    z.1 = g ∧ z.2 ∈ q.internalVertices := by
  change z ∈ (q.map (G.boxProdRight H g).toHom).internalVertices at hz
  rw [Walk.internalVertices_map, List.mem_map] at hz
  obtain ⟨b, hb, rfl⟩ := hz
  exact ⟨rfl, hb⟩

end WalkHelpers

/-! ### 1. Isometric Subgraphs and Monotonicity of $\mu$ -/

section IsometricSubgraphs

variable {V : Type*} {G : SimpleGraph V}

/-- A subgraph `K : G.Subgraph` preserves `edist` iff `K.coe.edist u v ≤ G.edist u.1 v.1` for all
vertices `u v : K.verts` (the reverse inequality holds for every subgraph). -/
theorem Subgraph.edist_coe_eq_iff_le {K : G.Subgraph} :
    (∀ u v : K.verts, K.coe.edist u v = G.edist u.1 v.1) ↔
      ∀ ⦃u v : K.verts⦄, K.coe.edist u v ≤ G.edist u.1 v.1 :=
  ⟨fun h u v ↦ (h u v).le, fun h u v ↦ le_antisymm (@h u v) (K.hom.edist_le u v)⟩

/-- Every `edist`-preserving subgraph preserves natural-number distances `SimpleGraph.dist`. -/
theorem Subgraph.dist_coe_of_edist_eq {K : G.Subgraph}
    (hK : ∀ u v : K.verts, K.coe.edist u v = G.edist u.1 v.1) (u v : K.verts) :
    K.coe.dist u v = G.dist u.1 v.1 := by
  simp only [_root_.SimpleGraph.dist, hK u v]

/-- On connected graphs `G` and `K`, preservation of finite graph distances `SimpleGraph.dist`
implies preservation of extended graph distances `SimpleGraph.edist`. -/
theorem Subgraph.edist_coe_eq_of_dist_eq {K : G.Subgraph}
    (hG : G.Connected) (hK : K.Connected)
    (hd : ∀ u v : K.verts, K.coe.dist u v = G.dist u.1 v.1) (u v : K.verts) :
    K.coe.edist u v = G.edist u.1 v.1 := by
  rw [← (hK.coe u v).coe_dist_eq_edist, ← (hG u.1 v.1).coe_dist_eq_edist, hd u v]

/-- A nonempty `edist`-preserving subgraph of a connected graph is connected. -/
theorem Subgraph.connected_of_edist_eq {K : G.Subgraph}
    (hK : ∀ u v : K.verts, K.coe.edist u v = G.edist u.1 v.1) (hG : G.Connected)
    (hne : K.verts.Nonempty) : K.Connected := by
  refine Subgraph.connected_iff.mpr ⟨⟨fun u v ↦ ?_⟩, hne⟩
  exact reachable_of_edist_ne_top
    ((hK u v).symm ▸ edist_ne_top_iff_reachable.mpr (hG u.1 v.1))

/-- Every `edist`-preserving subgraph is an induced subgraph. -/
theorem Subgraph.isInduced_of_edist_eq {K : G.Subgraph}
    (hK : ∀ u v : K.verts, K.coe.edist u v = G.edist u.1 v.1) : K.IsInduced := by
  intro u hu v hv hadj
  have hed : K.coe.edist ⟨u, hu⟩ ⟨v, hv⟩ = 1 :=
    (hK ⟨u, hu⟩ ⟨v, hv⟩).trans (edist_eq_one_iff_adj.mpr hadj)
  exact edist_eq_one_iff_adj.mp hed

/-- The top subgraph `(⊤ : G.Subgraph)` preserves `edist` in `G`. -/
theorem Subgraph.edist_top_coe (G : SimpleGraph V) (u v : (⊤ : G.Subgraph).verts) :
    (⊤ : G.Subgraph).coe.edist u v = G.edist u.1 v.1 :=
  (Subgraph.topIso.edist_eq u v).symm

/-- Mutual visibility in an `edist`-preserving subgraph `K.coe` transfers to mutual visibility in
`G` under `Subtype.val '' X`. -/
theorem Subgraph.isMutualVisible_of_coe_of_edist_eq {K : G.Subgraph}
    (hK : ∀ u v : K.verts, K.coe.edist u v = G.edist u.1 v.1)
    {X : Set K.verts} {u v : K.verts} :
    K.coe.IsMutualVisible X u v → G.IsMutualVisible (Subtype.val '' X) u.1 v.1 := by
  rintro ⟨p, hplen, hpint⟩
  have hmap_len : ((p.map K.hom).length : ℕ∞) = G.edist u.1 v.1 := by
    rw [Walk.length_map, hplen, hK u v]
  refine ⟨p.map K.hom, hmap_len, fun z hz hzimg ↦ ?_⟩
  have hz' : z ∈ (p.map K.hom).internalVertices := hz
  rw [Walk.internalVertices_map, List.mem_map] at hz'
  obtain ⟨x, hx, rfl⟩ := hz'
  obtain ⟨y, hy, hyx⟩ := hzimg
  exact hpint x hx (Subtype.ext hyx.symm ▸ hy)

/-- The image of a mutual-visibility set in an `edist`-preserving subgraph `K.coe` is a
mutual-visibility set in `G`. -/
theorem Subgraph.isMutualVisibilitySet_image_of_edist_eq {K : G.Subgraph}
    (hK : ∀ u v : K.verts, K.coe.edist u v = G.edist u.1 v.1)
    {X : Set K.verts} (hX : K.coe.IsMutualVisibilitySet X) :
    G.IsMutualVisibilitySet (Subtype.val '' X) := by
  rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  exact Subgraph.isMutualVisible_of_coe_of_edist_eq hK (hX hu hv)

/-- **Isometric subgraph monotonicity of $\mu$.** If `K` is an `edist`-preserving subgraph of a
finite graph `G`, then `mutualVisibilityNumber K.coe ≤ mutualVisibilityNumber G`. -/
theorem Subgraph.mutualVisibilityNumber_le_of_edist_eq [Finite V] {K : G.Subgraph}
    (hK : ∀ u v : K.verts, K.coe.edist u v = G.edist u.1 v.1) :
    mutualVisibilityNumber K.coe ≤ mutualVisibilityNumber G := by
  obtain ⟨X, hX, hcard⟩ := exists_isMutualVisibilitySet_ncard_eq_mutualVisibilityNumber K.coe
  rw [← hcard, ← Set.ncard_image_of_injective X Subtype.val_injective]
  exact PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber
    (Subgraph.isMutualVisibilitySet_image_of_edist_eq hK hX)

/-- **Connected finite-distance monotonicity of $\mu$.** If `G` and `K` are connected and `K`
preserves natural-number distances `SimpleGraph.dist`, then
`mutualVisibilityNumber K.coe ≤ mutualVisibilityNumber G`. -/
theorem Subgraph.mutualVisibilityNumber_le_of_dist_eq [Finite V] {K : G.Subgraph}
    (hG : G.Connected) (hK : K.Connected)
    (hd : ∀ u v : K.verts, K.coe.dist u v = G.dist u.1 v.1) :
    mutualVisibilityNumber K.coe ≤ mutualVisibilityNumber G :=
  Subgraph.mutualVisibilityNumber_le_of_edist_eq (Subgraph.edist_coe_eq_of_dist_eq hG hK hd)

/-- A vertex subset `S` preserves `edist` under `G.induce` iff `(G.induce S).edist u v ≤
G.edist u.1 v.1` for all `u v : S`. -/
theorem edist_induce_eq_iff_le {S : Set V} :
    (∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1) ↔
      ∀ ⦃u v : S⦄, (G.induce S).edist u v ≤ G.edist u.1 v.1 :=
  ⟨fun h u v ↦ (h u v).le,
    fun h u v ↦ le_antisymm (@h u v) ((Embedding.induce S).toHom.edist_le u v)⟩

/-- An `edist`-preserving vertex subset preserves `SimpleGraph.dist` under `G.induce`. -/
theorem dist_induce_of_edist_eq {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1) (u v : S) :
    (G.induce S).dist u v = G.dist u.1 v.1 := by
  simp only [_root_.SimpleGraph.dist, hS u v]

/-- A nonempty `edist`-preserving vertex subset of a connected graph induces a connected graph. -/
theorem connected_induce_of_edist_eq {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1) (hG : G.Connected)
    (hne : S.Nonempty) : (G.induce S).Connected := by
  refine (connected_iff (G.induce S)).mpr ⟨fun u v ↦ ?_, hne.coe_sort⟩
  exact reachable_of_edist_ne_top
    ((hS u v).symm ▸ edist_ne_top_iff_reachable.mpr (hG u.1 v.1))

private def Subgraph.IsInduced.coeIsoInduce {K : G.Subgraph} (hK : K.IsInduced) :
    K.coe ≃g G.induce K.verts where
  toEquiv := Equiv.refl K.verts
  map_rel_iff' := @fun _ _ ↦ hK.adj.symm

/-- The vertex set of an `edist`-preserving subgraph preserves `edist` under `G.induce`. -/
theorem Subgraph.edist_induce_verts_of_edist_eq {K : G.Subgraph}
    (hK : ∀ u v : K.verts, K.coe.edist u v = G.edist u.1 v.1) (u v : K.verts) :
    (G.induce K.verts).edist u v = G.edist u.1 v.1 := by
  have heq : (G.induce K.verts).edist u v = K.coe.edist u v :=
    (Subgraph.IsInduced.coeIsoInduce (Subgraph.isInduced_of_edist_eq hK)).edist_eq u v
  exact heq.trans (hK u v)

/-- Mutual visibility in `G.induce S` for an `edist`-preserving subset `S` transfers to `G` under
`Subtype.val '' X`. -/
theorem isMutualVisible_of_induce_of_edist_eq {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1)
    {X : Set S} {u v : S} :
    (G.induce S).IsMutualVisible X u v → G.IsMutualVisible (Subtype.val '' X) u.1 v.1 := by
  rintro ⟨p, hplen, hpint⟩
  have hmap_len : ((p.map (Embedding.induce S).toHom).length : ℕ∞) = G.edist u.1 v.1 := by
    rw [Walk.length_map, hplen, hS u v]
  refine ⟨p.map (Embedding.induce S).toHom, hmap_len, fun z hz hzimg ↦ ?_⟩
  have hz' : z ∈ (p.map (Embedding.induce S).toHom).internalVertices := hz
  rw [Walk.internalVertices_map, List.mem_map] at hz'
  obtain ⟨x, hx, rfl⟩ := hz'
  obtain ⟨y, hy, hyx⟩ := hzimg
  exact hpint x hx (Subtype.ext hyx.symm ▸ hy)

/-- The image of a mutual-visibility set in `G.induce S` for an `edist`-preserving subset `S` is a
mutual-visibility set in `G`. -/
theorem isMutualVisibilitySet_image_of_edist_induce_eq {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1)
    {X : Set S} (hX : (G.induce S).IsMutualVisibilitySet X) :
    G.IsMutualVisibilitySet (Subtype.val '' X) := by
  rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  exact isMutualVisible_of_induce_of_edist_eq hS (hX hu hv)

/-- **Isometric subset monotonicity of $\mu$.** If `S` preserves `edist` under `G.induce` in a
finite graph `G`, then `mutualVisibilityNumber (G.induce S) ≤ mutualVisibilityNumber G`. -/
theorem mutualVisibilityNumber_induce_le_of_edist_eq [Finite V] {S : Set V}
    (hS : ∀ u v : S, (G.induce S).edist u v = G.edist u.1 v.1) :
    mutualVisibilityNumber (G.induce S) ≤ mutualVisibilityNumber G := by
  obtain ⟨X, hX, hcard⟩ :=
    exists_isMutualVisibilitySet_ncard_eq_mutualVisibilityNumber (G.induce S)
  rw [← hcard, ← Set.ncard_image_of_injective X Subtype.val_injective]
  exact PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber
    (isMutualVisibilitySet_image_of_edist_induce_eq hS hX)

/-- Restricting a mutual-visibility set `X` of `G` to a geodesically convex subset `S` yields a
mutual-visibility set in `G.induce S`. -/
theorem IsConvexSet.isMutualVisibilitySet_induce {S X : Set V} (hS : IsConvexSet G S)
    (hX : G.IsMutualVisibilitySet X) :
    (G.induce S).IsMutualVisibilitySet (Subtype.val ⁻¹' X) :=
  fun u v hu hv ↦ (hS.isMutualVisible_induce_iff u.2 v.2).mpr (hX hu hv)

/-- Restricting a mutual-visibility set `X` of `G` to a geodesically convex subgraph `K` yields a
mutual-visibility set in `K.coe`. -/
theorem Subgraph.IsConvex.isMutualVisibilitySet_coe {K : G.Subgraph} (hK : Subgraph.IsConvex K)
    {X : Set V} (hX : G.IsMutualVisibilitySet X) :
    K.coe.IsMutualVisibilitySet (Subtype.val ⁻¹' X) :=
  fun u v hu hv ↦ (hK.isMutualVisible_coe_iff u.2 v.2).mpr (hX hu hv)

end IsometricSubgraphs

/-! ### 2. Maximum Degree Lower Bound -/

section MaxDegreeBound

variable {V : Type*}

/-- The open neighborhood `G.neighborSet v` of any vertex `v` is a mutual-visibility set of `G`. -/
theorem isMutualVisibilitySet_neighborSet (G : SimpleGraph V) (v : V) :
    G.IsMutualVisibilitySet (G.neighborSet v) := by
  intro x y hx hy
  rw [mem_neighborSet] at hx hy
  by_cases hxy : x = y
  · exact hxy ▸ G.isMutualVisible_self (G.neighborSet v) x
  · by_cases hadj : G.Adj x y
    · exact hadj.isMutualVisible (G.neighborSet v)
    · have hed : G.edist x y = 2 :=
        edist_eq_two_iff.mpr ⟨hxy, hadj, ⟨v, hx.symm, hy.symm⟩⟩
      refine ⟨Walk.cons hx.symm (Walk.cons hy Walk.nil), by simp [hed], fun z hz hzv ↦ ?_⟩
      rw [Walk.internalVertices_cons_cons_nil, List.mem_singleton] at hz
      rw [hz, mem_neighborSet] at hzv
      exact G.loopless.irrefl v hzv

/-- On a finite graph, the degree of any vertex is at most `mutualVisibilityNumber G`. -/
theorem degree_le_mutualVisibilityNumber [Finite V] (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)] :
    G.degree v ≤ mutualVisibilityNumber G := by
  rw [← ncard_neighborSet]
  exact PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber
    (isMutualVisibilitySet_neighborSet G v)

/-- **Maximum-degree lower bound.** On any finite graph with decidable adjacency,
`G.maxDegree ≤ mutualVisibilityNumber G`. -/
theorem maxDegree_le_mutualVisibilityNumber [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ mutualVisibilityNumber G := by
  cases isEmpty_or_nonempty V
  · simp
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    exact hv ▸ degree_le_mutualVisibilityNumber G v

end MaxDegreeBound

/-! ### 3. Complete Graphs and Cartesian Product Visibility Bounds -/

section BoxProductBounds

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- On any finite vertex type, `mutualVisibilityNumber (⊤ : SimpleGraph V) = Nat.card V`. -/
theorem mutualVisibilityNumber_top [Finite V] :
    mutualVisibilityNumber (⊤ : SimpleGraph V) = Nat.card V := by
  refine le_antisymm (mutualVisibilityNumber_le_card ⊤) ?_
  have hle : (Set.univ : Set V).ncard ≤ mutualVisibilityNumber (⊤ : SimpleGraph V) :=
    PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber
      (isMutualVisibilitySet_top Set.univ)
  rwa [Set.ncard_univ] at hle

private def boxProdLeftIsoInduce (G : SimpleGraph V) (H : SimpleGraph W) (h : W) :
    G ≃g (G □ H).induce (Set.range (G.boxProdLeft H h)) where
  toFun g := ⟨(g, h), g, rfl⟩
  invFun x := x.1.1
  left_inv _ := rfl
  right_inv x := by obtain ⟨_, g, rfl⟩ := x; rfl
  map_rel_iff' := by simp

private lemma isMutualVisibilitySet_fst_fiber {X : Set (V × W)}
    (hX : (G □ H).IsMutualVisibilitySet X) (h : W) :
    G.IsMutualVisibilitySet {g : V | (g, h) ∈ X} := by
  have hind := IsConvexSet.isMutualVisibilitySet_induce
    (isConvexSet_range_boxProdLeft G H h) hX
  exact (boxProdLeftIsoInduce G H h).isMutualVisibilitySet_preimage_iff.mpr hind

/-- **Layer upper bound (right card).** On finite graphs,
`mutualVisibilityNumber (G □ H) ≤ mutualVisibilityNumber G * Nat.card W`. -/
theorem mutualVisibilityNumber_boxProd_le_mul_card_right [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    mutualVisibilityNumber (G □ H) ≤ mutualVisibilityNumber G * Nat.card W := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  rw [mutualVisibilityNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, hS⟩
  have hfib : ∀ h : W, (S.filter fun p : V × W ↦ p.2 = h).card ≤
      mutualVisibilityNumber G := fun h ↦ by
    let T : Set V := {g : V | (g, h) ∈ (S : Set (V × W))}
    have hT : G.IsMutualVisibilitySet T := isMutualVisibilitySet_fst_fiber hS h
    have hinj : (S.filter fun p : V × W ↦ p.2 = h).card ≤ T.ncard := by
      have himg : ((S.filter fun p : V × W ↦ p.2 = h) : Set (V × W)) ⊆
          (fun g : V ↦ (g, h)) '' T := by
        rintro ⟨g, b⟩ hp
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
        rcases hp with ⟨hpS, rfl⟩
        exact ⟨g, hpS, rfl⟩
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective T (Prod.mk_left_injective h)]
      exact Set.ncard_le_ncard himg
    exact hinj.trans
      (PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber hT)
  have hsplit : S.card = ∑ h : W, (S.filter fun p : V × W ↦ p.2 = h).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨g, b⟩
      simp
    · intro h₁ _ h₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨g, b⟩ hx hy
      simp only [Finset.mem_filter] at hx hy
      exact hne (hx.2.symm.trans hy.2)
  calc
    S.card = ∑ h : W, (S.filter fun p : V × W ↦ p.2 = h).card := hsplit
    _ ≤ ∑ _h : W, mutualVisibilityNumber G := Finset.sum_le_sum fun h _ ↦ hfib h
    _ = mutualVisibilityNumber G * Nat.card W := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-- **Layer upper bound (left card).** On finite graphs,
`mutualVisibilityNumber (G □ H) ≤ mutualVisibilityNumber H * Nat.card V`. -/
theorem mutualVisibilityNumber_boxProd_le_mul_card_left [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    mutualVisibilityNumber (G □ H) ≤ mutualVisibilityNumber H * Nat.card V := by
  rw [PaperLib.SimpleGraph.Iso.mutualVisibilityNumber_eq (boxProdComm G H)]
  exact mutualVisibilityNumber_boxProd_le_mul_card_right H G

/-- **Cartesian product upper bound.** On finite graphs `G` and `H`,
`mutualVisibilityNumber (G □ H) ≤ min (mutualVisibilityNumber G * Nat.card W)
(mutualVisibilityNumber H * Nat.card V)`. -/
theorem mutualVisibilityNumber_boxProd_le_min [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    mutualVisibilityNumber (G □ H) ≤
      min (mutualVisibilityNumber G * Nat.card W) (mutualVisibilityNumber H * Nat.card V) :=
  le_min (mutualVisibilityNumber_boxProd_le_mul_card_right G H)
    (mutualVisibilityNumber_boxProd_le_mul_card_left G H)

/-- The Cartesian product `X_G ×ˢ X_H` of a mutual-visibility set `X_G` in `G` and an independent
mutual-visibility set `X_H` in `H` is a mutual-visibility set in `G □ H`. -/
theorem isMutualVisibilitySet_boxProd_of_isIndepSet {X_G : Set V} {X_H : Set W}
    (hXG : G.IsMutualVisibilitySet X_G) (hXH_ind : H.IsIndepSet X_H)
    (hXH : H.IsMutualVisibilitySet X_H) :
    (G □ H).IsMutualVisibilitySet (X_G ×ˢ X_H) := by
  intro ⟨g, h⟩ ⟨g', h'⟩ ⟨hg, hh⟩ ⟨hg', hh'⟩
  by_cases hhh : h = h'
  · subst hhh
    obtain ⟨p, hplen, hpint⟩ := hXG hg hg'
    refine ⟨p.boxProdLeft H h, ?_, fun z hz hmem ↦ ?_⟩
    · rw [length_boxProdLeft, hplen, edist_boxProd, edist_self, add_zero]
    · obtain ⟨hza, rfl⟩ := mem_internalVertices_boxProdLeft p h hz
      exact hpint z.1 hza hmem.1
  · by_cases hgg : g = g'
    · subst hgg
      obtain ⟨q, hqlen, hqint⟩ := hXH hh hh'
      refine ⟨q.boxProdRight G g, ?_, fun z hz hmem ↦ ?_⟩
      · rw [length_boxProdRight, hqlen, edist_boxProd, edist_self, zero_add]
      · obtain ⟨rfl, hzb⟩ := mem_internalVertices_boxProdRight g q hz
        exact hqint z.2 hzb hmem.2
    · obtain ⟨p, hplen, _⟩ := hXG hg hg'
      obtain ⟨q, hqlen, hqint⟩ := hXH hh hh'
      cases q with
      | nil => exact (hhh rfl).elim
      | cons hadj q' =>
        next h'' =>
        cases q' with
        | nil => exact (hXH_ind hh hh' hhh hadj).elim
        | cons hadj₂ q'' =>
          have h''_mem : h'' ∈ (Walk.cons hadj (Walk.cons hadj₂ q'')).internalVertices := by
            have heq : (Walk.cons hadj (Walk.cons hadj₂ q'')).internalVertices =
                h'' :: (Walk.cons hadj₂ q'').internalVertices := by
              simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
              exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q'')
            rw [heq]
            exact List.mem_cons_self
          have hh''X : h'' ∉ X_H := hqint h'' h''_mem
          have hq'_int : ∀ b ∈ (Walk.cons hadj₂ q'').internalVertices, b ∉ X_H := by
            intro b hb
            refine hqint b ?_
            have heq : (Walk.cons hadj (Walk.cons hadj₂ q'')).internalVertices =
                h'' :: (Walk.cons hadj₂ q'').internalVertices := by
              simp only [Walk.internalVertices_def, Walk.support_cons, List.tail_cons]
              exact List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q'')
            rw [heq]
            exact List.mem_cons_of_mem _ hb
          let w : (G □ H).Walk (g, h) (g', h') :=
            Walk.cons (boxProd_adj_right.mpr hadj)
              ((p.boxProdLeft H h'').append ((Walk.cons hadj₂ q'').boxProdRight G g'))
          refine ⟨w, ?_, fun z hz hmem ↦ ?_⟩
          · dsimp only [w]
            rw [Walk.length_cons, Walk.length_append, length_boxProdLeft, length_boxProdRight]
            have hlen : p.length + (Walk.cons hadj₂ q'').length + 1 =
                p.length + (Walk.cons hadj (Walk.cons hadj₂ q'')).length := by
              simp [Walk.length_cons]; omega
            rw [hlen, Nat.cast_add, hplen, hqlen, edist_boxProd]
          · rcases mem_internalVertices_cons (boxProd_adj_right.mpr hadj) _ hz with rfl | happ
            · exact hh''X hmem.2
            · rcases mem_internalVertices_append happ with hzp | rfl | hzq
              · obtain ⟨_, hzb⟩ := mem_internalVertices_boxProdLeft p h'' hzp
                exact hh''X (hzb ▸ hmem.2)
              · exact hh''X hmem.2
              · obtain ⟨_, hzb⟩ :=
                  mem_internalVertices_boxProdRight g' (Walk.cons hadj₂ q'') hzq
                exact hq'_int z.2 hzb hmem.2

/-- **Cartesian product lower bound (independent first factor).** On finite graphs `G` and `H`,
`indepMutualVisibilityNumber G * mutualVisibilityNumber H ≤ mutualVisibilityNumber (G □ H)`. -/
theorem indepMutualVisibilityNumber_mul_mutualVisibilityNumber_le_boxProd [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    indepMutualVisibilityNumber G * mutualVisibilityNumber H ≤
      mutualVisibilityNumber (G □ H) := by
  obtain ⟨X_G, hXG_ind, hXG_mv, hcardG⟩ := exists_isIndepSet_isMutualVisibilitySet_ncard_eq G
  obtain ⟨X_H, hXH, hcardH⟩ := exists_isMutualVisibilitySet_ncard_eq_mutualVisibilityNumber H
  have hprod := isMutualVisibilitySet_boxProd_of_isIndepSet hXH hXG_ind hXG_mv
  rw [PaperLib.SimpleGraph.Iso.mutualVisibilityNumber_eq (boxProdComm G H)]
  calc
    indepMutualVisibilityNumber G * mutualVisibilityNumber H
        = X_G.ncard * X_H.ncard := by rw [hcardG, hcardH]
    _ = X_H.ncard * X_G.ncard := Nat.mul_comm _ _
    _ = (X_H ×ˢ X_G).ncard := (Set.ncard_prod).symm
    _ ≤ mutualVisibilityNumber (H □ G) :=
      PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber hprod

/-- **Cartesian product lower bound (independent second factor).** On finite graphs `G` and `H`,
`mutualVisibilityNumber G * indepMutualVisibilityNumber H ≤ mutualVisibilityNumber (G □ H)`. -/
theorem mutualVisibilityNumber_mul_indepMutualVisibilityNumber_le_boxProd [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    mutualVisibilityNumber G * indepMutualVisibilityNumber H ≤
      mutualVisibilityNumber (G □ H) := by
  rw [mul_comm, PaperLib.SimpleGraph.Iso.mutualVisibilityNumber_eq (boxProdComm G H)]
  exact indepMutualVisibilityNumber_mul_mutualVisibilityNumber_le_boxProd H G

/-- **Symmetric Cartesian product lower bound.** On finite graphs `G` and `H`,
`max (mutualVisibilityNumber G * indepMutualVisibilityNumber H)
(mutualVisibilityNumber H * indepMutualVisibilityNumber G) ≤ mutualVisibilityNumber (G □ H)`. -/
theorem max_mul_indepMutualVisibilityNumber_le_boxProd [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    max (mutualVisibilityNumber G * indepMutualVisibilityNumber H)
        (mutualVisibilityNumber H * indepMutualVisibilityNumber G) ≤
      mutualVisibilityNumber (G □ H) := by
  refine max_le (mutualVisibilityNumber_mul_indepMutualVisibilityNumber_le_boxProd G H) ?_
  rw [mul_comm]
  exact indepMutualVisibilityNumber_mul_mutualVisibilityNumber_le_boxProd G H

/-- **Two-sided Cartesian product bounds for $\mu$.** On finite graphs `G` and `H`,
`mutualVisibilityNumber (G □ H)` lies between
`max (mutualVisibilityNumber G * indepMutualVisibilityNumber H)
(mutualVisibilityNumber H * indepMutualVisibilityNumber G)` and
`min (mutualVisibilityNumber G * Nat.card W) (mutualVisibilityNumber H * Nat.card V)`. -/
theorem mutualVisibilityNumber_boxProd_bounds [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    max (mutualVisibilityNumber G * indepMutualVisibilityNumber H)
        (mutualVisibilityNumber H * indepMutualVisibilityNumber G) ≤
      mutualVisibilityNumber (G □ H) ∧
    mutualVisibilityNumber (G □ H) ≤
      min (mutualVisibilityNumber G * Nat.card W) (mutualVisibilityNumber H * Nat.card V) :=
  ⟨max_mul_indepMutualVisibilityNumber_le_boxProd G H, mutualVisibilityNumber_boxProd_le_min G H⟩

/-- **Exact prism product formula.** For every `k : ℕ` and every finite graph `G` satisfying
`mutualVisibilityNumber G = indepMutualVisibilityNumber G`,
`mutualVisibilityNumber ((⊤ : SimpleGraph (Fin k)) □ G) = k * mutualVisibilityNumber G`. -/
theorem mutualVisibilityNumber_top_boxProd [Finite V] (k : ℕ) (G : SimpleGraph V)
    (hG : mutualVisibilityNumber G = indepMutualVisibilityNumber G) :
    mutualVisibilityNumber ((⊤ : SimpleGraph (Fin k)) □ G) = k * mutualVisibilityNumber G := by
  have hup := mutualVisibilityNumber_boxProd_le_mul_card_left (⊤ : SimpleGraph (Fin k)) G
  rw [Nat.card_fin, mul_comm] at hup
  have hlow := mutualVisibilityNumber_mul_indepMutualVisibilityNumber_le_boxProd
    (⊤ : SimpleGraph (Fin k)) G
  rw [mutualVisibilityNumber_top, Nat.card_fin, ← hG] at hlow
  exact le_antisymm hup hlow

/-- **Tree product lower bound.** If `G` and `H` are finite trees with at least `3` vertices each,
then `mutualVisibilityNumber G * mutualVisibilityNumber H ≤ mutualVisibilityNumber (G □ H)`. -/
theorem IsTree.mul_mutualVisibilityNumber_le_boxProd [Finite V] [Finite W]
    (hT₁ : G.IsTree) (hT₂ : H.IsTree) (hV : 3 ≤ Nat.card V) (hW : 3 ≤ Nat.card W) :
    mutualVisibilityNumber G * mutualVisibilityNumber H ≤ mutualVisibilityNumber (G □ H) := by
  have _ : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have _ : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hprod : (G □ H).IsMutualVisibilitySet (G.leafSet ×ˢ H.leafSet) :=
    isMutualVisibilitySet_boxProd_of_isIndepSet
      (PaperLib.SimpleGraph.IsTree.isMutualVisibilitySet_leafSet hT₁)
      (hT₂.connected.isIndepSet_leafSet hW)
      (PaperLib.SimpleGraph.IsTree.isMutualVisibilitySet_leafSet hT₂)
  calc
    mutualVisibilityNumber G * mutualVisibilityNumber H
        = G.leafSet.ncard * H.leafSet.ncard := by
      rw [PaperLib.SimpleGraph.IsTree.mutualVisibilityNumber_eq_ncard_leafSet hT₁,
        PaperLib.SimpleGraph.IsTree.mutualVisibilityNumber_eq_ncard_leafSet hT₂]
    _ = (G.leafSet ×ˢ H.leafSet).ncard := (Set.ncard_prod).symm
    _ ≤ mutualVisibilityNumber (G □ H) :=
      PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber hprod

end BoxProductBounds

/-! ### 4. Concrete Witnesses -/

section ConcreteWitnesses

/-- Positive isometric subset witness: `{0, 1, 2}` in `cycleGraph 4` preserves `edist` under
`(cycleGraph 4).induce` (while `{0, 1, 2}` is not geodesically convex, as `0 - 3 - 2` leaves it). -/
theorem edist_induce_cycleGraph_four_zero_one_two
    (u v : ({0, 1, 2} : Set (Fin 4))) :
    ((cycleGraph 4).induce ({0, 1, 2} : Set (Fin 4))).edist u v =
      (cycleGraph 4).edist u.1 v.1 := by
  let m : ({0, 1, 2} : Set (Fin 4)) := ⟨1, by simp⟩
  refine edist_induce_eq_iff_le.mpr (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_) u v
  by_cases hab : a = b
  · subst hab; simp
  fin_cases a <;> fin_cases b <;> dsimp at ha hb hab ⊢
  all_goals first
    | exact (hab rfl).elim
    | (exfalso; revert ha; decide)
    | (exfalso; revert hb; decide)
    | (rw [edist_eq_one_iff_adj.mpr (by decide +revert), edist_eq_one_iff_adj.mpr (by decide)])
    | (refine (Walk.cons (v := m) (by decide +revert)
          (Walk.cons (by decide +revert) Walk.nil)).edist_le.trans ?_
       rw [edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩]
       exact le_rfl)

/-- Positive isometric subgraph witness: `(⊤ : (cycleGraph 4).Subgraph).induce {0, 1, 2}`
preserves `edist` in `cycleGraph 4`. -/
theorem edist_top_induce_cycleGraph_four_zero_one_two
    (u v : ((⊤ : (cycleGraph 4).Subgraph).induce ({0, 1, 2} : Set (Fin 4))).verts) :
    ((⊤ : (cycleGraph 4).Subgraph).induce ({0, 1, 2} : Set (Fin 4))).coe.edist u v =
      (cycleGraph 4).edist u.1 v.1 := by
  let e : ((⊤ : (cycleGraph 4).Subgraph).induce ({0, 1, 2} : Set (Fin 4))).coe ≃g
      (cycleGraph 4).induce ({0, 1, 2} : Set (Fin 4)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := @fun x y ↦ ⟨fun h ↦ ⟨x.2, y.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }
  exact (e.edist_eq u v).symm.trans (edist_induce_cycleGraph_four_zero_one_two (e u) (e v))

/-- Negative non-isometric subgraph witness: the spanning path `pathGraph 3` inside
`completeGraph (Fin 3)` does not preserve `edist` (`edist 0 2` is `2` in `pathGraph 3` versus `1`
in `⊤`). -/
theorem not_edist_eq_pathGraph_three_toSubgraph_top :
    ¬ ∀ u v : (_root_.SimpleGraph.toSubgraph (G := (⊤ : SimpleGraph (Fin 3)))
        (pathGraph 3) le_top).verts,
      (_root_.SimpleGraph.toSubgraph (G := (⊤ : SimpleGraph (Fin 3)))
          (pathGraph 3) le_top).coe.edist u v =
        (⊤ : SimpleGraph (Fin 3)).edist u.1 v.1 := by
  intro hiso
  let K := _root_.SimpleGraph.toSubgraph (G := (⊤ : SimpleGraph (Fin 3))) (pathGraph 3) le_top
  have hed : K.coe.edist ⟨0, trivial⟩ ⟨2, trivial⟩ = 1 :=
    (hiso ⟨0, trivial⟩ ⟨2, trivial⟩).trans (edist_top_of_ne (by decide))
  have hadj : K.coe.Adj ⟨0, trivial⟩ ⟨2, trivial⟩ := edist_eq_one_iff_adj.mp hed
  have hadj' : (pathGraph 3).Adj 0 2 := hadj
  revert hadj'
  decide

/-- Sharpness witness for $\Delta(G) \le \mu(G)$: `starGraph (0 : Fin 4)` satisfies
`maxDegree = 3 = mutualVisibilityNumber`. -/
theorem maxDegree_starGraph_four_eq_mutualVisibilityNumber :
    (starGraph (0 : Fin 4)).maxDegree = 3 ∧
      mutualVisibilityNumber (starGraph (0 : Fin 4)) = 3 := by
  have hdeg : (starGraph (0 : Fin 4)).maxDegree = 3 := by
    refine le_antisymm ?_ ?_
    · refine maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
      fin_cases v <;> simp [degree_starGraph_center, degree_starGraph_of_ne_center]
    · have h0 := (starGraph (0 : Fin 4)).degree_le_maxDegree 0
      simpa [degree_starGraph_center] using h0
  have hmv : mutualVisibilityNumber (starGraph (0 : Fin 4)) = 3 := by
    refine le_antisymm ?_ ?_
    · by_contra! hgt
      have hcard := mutualVisibilityNumber_le_card (starGraph (0 : Fin 4))
      rw [Nat.card_fin] at hcard
      have heq4 : mutualVisibilityNumber (starGraph (0 : Fin 4)) = 4 := by omega
      obtain ⟨S, hS, hScard⟩ :=
        exists_isMutualVisibilitySet_ncard_eq_mutualVisibilityNumber (starGraph (0 : Fin 4))
      have hSuniv : S = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ S)
          (by rw [Set.ncard_univ, Nat.card_fin, hScard, heq4])
      have htop : starGraph (0 : Fin 4) = ⊤ := isMutualVisibilitySet_univ_iff.mp (hSuniv ▸ hS)
      have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 1 2 := by decide
      rw [← htop] at hadj
      revert hadj
      decide
    · have hle := maxDegree_le_mutualVisibilityNumber (starGraph (0 : Fin 4))
      omega
  exact ⟨hdeg, hmv⟩

/-- The $4$-cycle `cycleGraph 4` has mutual-visibility number `3`. -/
theorem mutualVisibilityNumber_cycleGraph_four :
    mutualVisibilityNumber (cycleGraph 4) = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := mutualVisibilityNumber_le_card (cycleGraph 4)
    rw [Nat.card_fin] at hle
    by_contra! hgt
    have heq4 : mutualVisibilityNumber (cycleGraph 4) = 4 := by omega
    obtain ⟨S, hS, hScard⟩ :=
      exists_isMutualVisibilitySet_ncard_eq_mutualVisibilityNumber (cycleGraph 4)
    have hSuniv : S = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ S)
        (by rw [Set.ncard_univ, Nat.card_fin, hScard, heq4])
    have htop : cycleGraph 4 = ⊤ := isMutualVisibilitySet_univ_iff.mp (hSuniv ▸ hS)
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 2 := by decide
    rw [← htop] at hadj
    revert hadj
    decide
  · have hmv : (cycleGraph 4).IsMutualVisibilitySet ({0, 1, 2} : Set (Fin 4)) := by
      intro x y hx hy
      fin_cases x <;> fin_cases y
      all_goals first
        | (simp at hx; contradiction)
        | (simp at hy; contradiction)
        | exact (cycleGraph 4).isMutualVisible_self _ _
        | exact Adj.isMutualVisible (by decide) _
        | (have h03 : (cycleGraph 4).Adj 0 3 := by decide
           have h32 : (cycleGraph 4).Adj 3 2 := by decide
           have hed : (cycleGraph 4).edist 0 2 = 2 :=
             edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨3, h03, h32.symm⟩⟩
           exact ⟨Walk.cons h03 (Walk.cons h32 Walk.nil), by simp [hed], by simp⟩)
        | (have h23 : (cycleGraph 4).Adj 2 3 := by decide
           have h30 : (cycleGraph 4).Adj 3 0 := by decide
           have hed : (cycleGraph 4).edist 2 0 = 2 :=
             edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨3, h23, h30.symm⟩⟩
           exact ⟨Walk.cons h23 (Walk.cons h30 Walk.nil), by simp [hed], by simp⟩)
    have hcard := PaperLib.SimpleGraph.IsMutualVisibilitySet.ncard_le_mutualVisibilityNumber hmv
    have h3 : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
    omega

/-- Strict gap witness for $\Delta(G) \le \mu(G)$: `cycleGraph 4` has
`maxDegree = 2 < 3 = mutualVisibilityNumber`. -/
theorem maxDegree_lt_mutualVisibilityNumber_cycleGraph_four :
    (cycleGraph 4).maxDegree < mutualVisibilityNumber (cycleGraph 4) := by
  have hmax : (cycleGraph 4).maxDegree = 2 := by
    refine le_antisymm ?_ ?_
    · exact maxDegree_le_of_forall_degree_le _ _ fun v ↦ by fin_cases v <;> decide
    · have h0 := (cycleGraph 4).degree_le_maxDegree 0
      have hd0 : (cycleGraph 4).degree 0 = 2 := by decide
      omega
  rw [hmax, mutualVisibilityNumber_cycleGraph_four]
  decide

/-- Tree Cartesian product witness: `4 ≤ mutualVisibilityNumber (pathGraph 3 □ pathGraph 3)`. -/
theorem four_le_mutualVisibilityNumber_pathGraph_three_boxProd_self :
    4 ≤ mutualVisibilityNumber (pathGraph 3 □ pathGraph 3) := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hleaf : (pathGraph 3).leafSet = ({0, 2} : Set (Fin 3)) := by
    ext v
    rw [mem_leafSet_iff_degree_eq_one]
    fin_cases v <;> decide
  have hmv : mutualVisibilityNumber (pathGraph 3) = 2 := by
    rw [PaperLib.SimpleGraph.IsTree.mutualVisibilityNumber_eq_ncard_leafSet hT,
      hleaf, Set.ncard_pair (by decide)]
  have hle := IsTree.mul_mutualVisibilityNumber_le_boxProd hT hT (by simp) (by simp)
  simpa [hmv] using hle

/-- Exact complete-factor product witness derived via `mutualVisibilityNumber_top_boxProd`:
`mutualVisibilityNumber ((⊤ : SimpleGraph (Fin k)) □ pathGraph 3) = 2 * k`. -/
theorem mutualVisibilityNumber_top_boxProd_pathGraph_three (k : ℕ) :
    mutualVisibilityNumber ((⊤ : SimpleGraph (Fin k)) □ pathGraph 3) = 2 * k := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have hleaf : (pathGraph 3).leafSet = ({0, 2} : Set (Fin 3)) := by
    ext v
    rw [mem_leafSet_iff_degree_eq_one]
    fin_cases v <;> decide
  have hmv : mutualVisibilityNumber (pathGraph 3) = 2 := by
    rw [PaperLib.SimpleGraph.IsTree.mutualVisibilityNumber_eq_ncard_leafSet hT,
      hleaf, Set.ncard_pair (by decide)]
  rw [mutualVisibilityNumber_top_boxProd k (pathGraph 3)
      (IsTree.indepMutualVisibilityNumber_eq_mutualVisibilityNumber hT (by simp)).symm,
    hmv, mul_comm]

/-- Concrete prism witness derived via `mutualVisibilityNumber_top_boxProd`:
`mutualVisibilityNumber ((⊤ : SimpleGraph (Fin 2)) □ pathGraph 3) = 4`. -/
theorem mutualVisibilityNumber_top_two_boxProd_pathGraph_three :
    mutualVisibilityNumber ((⊤ : SimpleGraph (Fin 2)) □ pathGraph 3) = 4 := by
  simpa using mutualVisibilityNumber_top_boxProd_pathGraph_three 2

/-- Exact prism-over-cycle product witness for all `k : ℕ` and `6 ≤ m`:
`mutualVisibilityNumber ((⊤ : SimpleGraph (Fin k)) □ cycleGraph m) = 3 * k`. -/
theorem mutualVisibilityNumber_top_boxProd_cycleGraph (k : ℕ) {m : ℕ} (hm : 6 ≤ m) :
    mutualVisibilityNumber ((⊤ : SimpleGraph (Fin k)) □ cycleGraph m) = 3 * k := by
  have heq :
      mutualVisibilityNumber (cycleGraph m) = indepMutualVisibilityNumber (cycleGraph m) := by
    rw [mutualVisibilityNumber_cycleGraph (by omega),
      indepMutualVisibilityNumber_cycleGraph_of_six_le hm]
  rw [mutualVisibilityNumber_top_boxProd k (cycleGraph m) heq,
    mutualVisibilityNumber_cycleGraph (by omega), mul_comm]

/-- Concrete prism-over-cycle witness derived via `mutualVisibilityNumber_top_boxProd`:
`mutualVisibilityNumber ((⊤ : SimpleGraph (Fin 4)) □ cycleGraph 6) = 12`. -/
theorem mutualVisibilityNumber_top_four_boxProd_cycleGraph_six :
    mutualVisibilityNumber ((⊤ : SimpleGraph (Fin 4)) □ cycleGraph 6) = 12 := by
  simpa using mutualVisibilityNumber_top_boxProd_cycleGraph 4 (by decide : 6 ≤ 6)

/-- Two-sided Cartesian product bound witness on `(⊤ : SimpleGraph (Fin 2)) □ cycleGraph 5`:
`4 ≤ μ(K_2 □ C_5) ≤ 6`. -/
theorem mutualVisibilityNumber_bounds_top_two_boxProd_cycleGraph_five :
    4 ≤ mutualVisibilityNumber ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph 5) ∧
      mutualVisibilityNumber ((⊤ : SimpleGraph (Fin 2)) □ cycleGraph 5) ≤ 6 := by
  have h := mutualVisibilityNumber_boxProd_bounds (⊤ : SimpleGraph (Fin 2)) (cycleGraph 5)
  rw [mutualVisibilityNumber_top, indepMutualVisibilityNumber_top, Nat.card_fin, Nat.card_fin,
    mutualVisibilityNumber_cycleGraph (by decide), indepMutualVisibilityNumber_cycleGraph_five]
    at h
  simpa using h

end ConcreteWitnesses

end PaperLib.SimpleGraph
