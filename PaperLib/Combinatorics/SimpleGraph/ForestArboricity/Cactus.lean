module

public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.ForestArboricity.Wedge

import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Arboricity of Cactus Graphs

This module computes the reduced forest arboricity of finite cactus graphs (`SimpleGraph.IsCactus`),
proves that every cycle of a simple graph lies in a single block
(`PaperLib.SimpleGraph.Walk.IsCycle.exists_isBlock_support_subset`), shows that binary pointed
wedges preserve cactus graphs (`PaperLib.SimpleGraph.IsCactus.wedge`), and establishes that every
finite cactus graph has reduced arboricity `0` when acyclic and `1` otherwise. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All public declarations live in `namespace PaperLib.SimpleGraph`.

## Main results

- `PaperLib.SimpleGraph.Walk.IsCycle.exists_isBlock_support_subset`: every simple cycle in a simple
  graph has its vertex support contained in a single block.
- `PaperLib.SimpleGraph.IsCactus.wedge`: the binary pointed wedge of two cactus graphs is a cactus
  graph.
- `PaperLib.SimpleGraph.IsCactus.reducedArboricity_le_one`: every finite cactus graph has reduced
  arboricity at most `1`.
- `PaperLib.SimpleGraph.IsCactus.reducedArboricity_eq_one_of_not_isAcyclic`: a non-acyclic finite
  cactus graph has reduced arboricity `1`.
- `PaperLib.SimpleGraph.IsCactus.reducedArboricity_eq`: exact formula
  `reducedArboricity G = if G.IsAcyclic then 0 else 1` for finite cactus graphs.

## References

- C. St. J. A. Nash-Williams (1964), *Decomposition of finite graphs into forests*, Journal of the
  London Mathematical Society **39**, 12, `doi:10.1112/jlms/s1-39.1.12`.
- A. M. Dean, J. P. Hutchinson, and E. R. Scheinerman (1991), *On the thickness and arboricity of a
  graph*, Journal of Combinatorial Theory, Series B **52**, 147–151,
  `doi:10.1016/0095-8956(91)90100-x`.
- R. Diestel (2017), *Graph Theory*, 5th ed., Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-3-662-53622-3`.
- J. A. Bondy and U. S. R. Murty (2007), *Graph Theory*, Graduate Texts in Mathematics, Springer,
  `doi:10.1007/978-1-84628-970-5`.

## Tags

simple graph, cactus graph, block, arboricity, reduced arboricity
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Cycle Containment in Blocks and Wedge Preservation -/

section CactusBlocks

/-- Every simple cycle of a simple graph has its support contained in a single block. -/
theorem Walk.IsCycle.exists_isBlock_support_subset {V : Type*} {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ B : Set V, G.IsBlock B ∧ ∀ x ∈ c.support, x ∈ B := by
  classical
  let S : Set V := {x | x ∈ c.support}; have h2 := hc.isVertexConnected_two_toSubgraph
  have hconn_sub := (isVertexConnected_two_iff.mp h2).2.1
  have hcut_sub := (isVertexConnected_two_iff.mp h2).2.2
  have : Nonempty S := ⟨⟨u, c.start_mem_support⟩⟩
  let φ : c.toSubgraph.coe →g G.induce S :=
    ⟨fun y ↦ ⟨y.1, c.mem_verts_toSubgraph.mp y.2⟩, fun {y z} hyz ↦ hyz.adj_sub⟩
  have hconn : (G.induce S).Connected := ⟨fun a b ↦
    (hconn_sub.preconnected ⟨a.1, c.mem_verts_toSubgraph.mpr a.2⟩
      ⟨b.1, c.mem_verts_toSubgraph.mpr b.2⟩).map φ⟩
  have hcut : ∀ x, ¬(G.induce S).IsCutVertex x := fun x hx ↦ by
    apply hcut_sub ⟨x.1, c.mem_verts_toSubgraph.mpr x.2⟩
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx ⊢
    obtain ⟨a, b, hax, hbx, _, hall⟩ := hx
    refine ⟨⟨a.1, c.mem_verts_toSubgraph.mpr a.2⟩, ⟨b.1, c.mem_verts_toSubgraph.mpr b.2⟩,
      fun h ↦ hax (Subtype.ext (congrArg (fun z : c.toSubgraph.verts ↦ z.1) h)),
      fun h ↦ hbx (Subtype.ext (congrArg (fun z : c.toSubgraph.verts ↦ z.1) h)),
      hconn_sub.preconnected _ _, fun p ↦ ?_⟩
    have hp := hall (p.map φ); rw [Walk.support_map, List.mem_map] at hp
    obtain ⟨y, hy, hyx⟩ := hp
    exact (Subtype.ext (show y.1 = x.1 from congrArg Subtype.val hyx) :
      y = ⟨x.1, c.mem_verts_toSubgraph.mpr x.2⟩) ▸ hy
  obtain ⟨B, hB, hSB⟩ := exists_isBlock_superset hconn hcut
  exact ⟨B, hB, fun x hx ↦ hSB hx⟩

private noncomputable def induceImageIso {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (B : Set W) : H.induce B ≃g G.induce (f '' B) := by
  classical
  exact
    { toFun := fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
      invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
      left_inv := fun x ↦ Subtype.ext (f.injective (Set.mem_image_of_mem f x.2).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
      map_rel_iff' := fun {x y} ↦ f.map_adj_iff }

private lemma isCactus_block_of_embedding_subset_range {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (hH : H.IsCactus) (f : H ↪g G) {C : Set V} (hC : G.IsBlock C)
    (hsub : C ⊆ Set.range f) : C.Subsingleton ∨ G.IsEdgeBlock C ∨ G.IsCycleBlock C := by
  let B : Set W := f ⁻¹' C; have himg : f '' B = C := Set.image_preimage_eq_iff.mpr hsub
  have hB : H.IsBlock B := by
    let ψ₀ := induceImageIso f B
    have hCimg : G.IsBlock (f '' B) := himg ▸ hC
    refine isBlock_iff.mpr ⟨ψ₀.connected_iff.mpr hCimg.connected, fun v hv ↦
      hCimg.not_isCutVertex (ψ₀ v) ((ψ₀.isCutVertex_iff (v :=
        v)).mpr hv), fun B' hconnB' hcutB' hBB' ↦ ?_⟩
    let φ := induceImageIso f B'
    have hcut' : ∀ v, ¬(G.induce (f '' B')).IsCutVertex v := fun v hv ↦ by
      obtain ⟨w, rfl⟩ := φ.surjective v; exact hcutB' w ((φ.isCutVertex_iff (v := w)).mp hv)
    exact Set.image_injective.mpr f.injective
      (hCimg.eq_of_subset (φ.connected_iff.mp hconnB') hcut' (Set.image_mono hBB'))
  rcases hH.2 B hB with hsubB | hedgeB | ⟨_, i, hi, ⟨χ⟩⟩
  · exact Or.inl (himg ▸ hsubB.image f)
  · refine Or.inr (Or.inl ⟨hC, ?_⟩)
    rw [← himg, Set.ncard_image_of_injective _ f.injective]; exact hedgeB.2
  · let χ' : (G.induce (f '' B)) ≃g cycleGraph i := (induceImageIso f B).symm.trans χ
    let isoC : G.induce C ≃g G.induce (f '' B) :=
      ⟨⟨fun x ↦ ⟨x.1, himg.symm ▸ x.2⟩, fun y ↦ ⟨y.1, himg ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun {_ _} ↦ Iff.rfl⟩
    exact Or.inr (Or.inr ⟨hC, i, hi, ⟨isoC.trans χ'⟩⟩)

/-- The binary pointed wedge of two cactus graphs is a cactus graph. -/
theorem IsCactus.wedge {V₁ V₂ : Type*} {K : SimpleGraph V₁} {L : SimpleGraph V₂}
    (hK : K.IsCactus) (hL : L.IsCactus) (v₁ : V₁) (v₂ : V₂) : (wedge K L v₁ v₂).IsCactus := by
  refine isCactus_iff.mpr ⟨connected_wedge_iff.mpr ⟨hK.1, hL.1⟩, fun C hC ↦ ?_⟩
  let w := wedgeCenter v₁ v₂
  have hcross : ∀ {x y : WedgeVertex v₁ v₂}, (∃ a ≠ v₁, wedgeInl v₁ v₂ a = x) →
      (∃ b ≠ v₂, wedgeInr v₁ v₂ b = y) →
      ∀ (p : (PaperLib.SimpleGraph.wedge K L v₁ v₂).Walk x y), w ∈ p.support := fun hx hy p ↦ by
    induction p with
    | nil =>
      rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, _, heq⟩
      exact absurd (wedgeInr_eq_wedgeInl_iff.mp heq).1 ha
    | @cons u z y hadj q ih =>
      rcases eq_or_ne z w with rfl | hzw
      · exact List.mem_cons_of_mem _ q.start_mem_support
      · apply List.mem_cons_of_mem; refine ih ?_ hy
        rcases hx with ⟨a, ha, rfl⟩
        rcases wedgeVertex_eq_inl_or_inr z with ⟨a', rfl⟩ | ⟨b', rfl⟩
        · exact ⟨a', fun h ↦ hzw (by rw [h]; rfl), rfl⟩
        · exact absurd hadj (not_wedge_adj_inl_inr ha
            (fun h ↦ hzw (by rw [h]; exact (wedgeInl_base_eq_wedgeInr_base v₁ v₂).symm)))
  have hside : C ⊆ Set.range (wedgeInl v₁ v₂) ∨ C ⊆ Set.range (wedgeInr v₁ v₂) := by
    by_contra hboth; rw [not_or, Set.not_subset, Set.not_subset] at hboth
    obtain ⟨⟨y, hyC, hyn⟩, ⟨x, hxC, hxn⟩⟩ := hboth
    have hx_inl : ∃ a ≠ v₁, wedgeInl v₁ v₂ a = x := by
      rcases wedgeVertex_eq_inl_or_inr x with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨a, fun h ↦ hxn ⟨v₂, by rw [h]; exact (wedgeInl_base_eq_wedgeInr_base v₁ v₂).symm⟩,
          rfl⟩
      · exact absurd ⟨b, rfl⟩ hxn
    have hy_inr : ∃ b ≠ v₂, wedgeInr v₁ v₂ b = y := by
      rcases wedgeVertex_eq_inl_or_inr y with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact absurd ⟨a, rfl⟩ hyn
      · exact ⟨b, fun h ↦ hyn ⟨v₁, by rw [h]; exact wedgeInl_base_eq_wedgeInr_base v₁ v₂⟩, rfl⟩
    obtain ⟨p⟩ := hC.connected.preconnected ⟨x, hxC⟩ ⟨y, hyC⟩
    have hw_supp : w ∈ (p.map (_root_.SimpleGraph.Embedding.induce C).toHom).support :=
      hcross hx_inl hy_inr (p.map (_root_.SimpleGraph.Embedding.induce C).toHom)
    rw [Walk.support_map, List.mem_map] at hw_supp
    obtain ⟨⟨z, hzC⟩, _, rfl⟩ := hw_supp
    refine hC.not_isCutVertex ⟨w, hzC⟩ ?_
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨⟨x, hxC⟩, ⟨y, hyC⟩,
      fun h ↦ by
        rcases hx_inl with ⟨a, ha, rfl⟩
        exact ha (wedgeInl_inj.mp (congrArg Subtype.val h)),
      fun h ↦ by
        rcases hy_inr with ⟨b, hb, rfl⟩
        have h' : wedgeInr v₁ v₂ b = wedgeInr v₁ v₂ v₂ := by
          simpa [w, wedgeCenter_def, wedgeInl_base_eq_wedgeInr_base] using
            congrArg Subtype.val h
        exact hb (wedgeInr_inj.mp h'),
      hC.connected.preconnected _ _, fun q ↦ ?_⟩
    have hq : w ∈ (q.map (_root_.SimpleGraph.Embedding.induce C).toHom).support :=
      hcross hx_inl hy_inr (q.map (_root_.SimpleGraph.Embedding.induce C).toHom)
    rw [Walk.support_map, List.mem_map] at hq
    obtain ⟨z', hz', hz'eq⟩ := hq
    exact (Subtype.ext hz'eq : z' = ⟨w, hzC⟩) ▸ hz'
  rcases hside with hsub | hsub
  · exact isCactus_block_of_embedding_subset_range hK (Embedding.wedgeInl K L v₁ v₂) hC hsub
  · exact isCactus_block_of_embedding_subset_range hL (Embedding.wedgeInr K L v₁ v₂) hC hsub

end CactusBlocks

/-! ### 2. Cactus Arboricity Formulas -/

section CactusArboricity

private lemma three_le_ncard_of_isCycle_support_subset {V : Type*} [Finite V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) {B : Set V} (hsupp : ∀ x ∈ c.support, x ∈ B) :
    3 ≤ B.ncard := by
  have hlen := hc.three_le_length
  have h01 : c.getVert 0 ≠ c.getVert 1 := fun h ↦ by
    rw [Walk.getVert_zero] at h
    have := (hc.getVert_endpoint_iff (by omega : 1 ≤ c.length)).mp h.symm; omega
  have h02 : c.getVert 0 ≠ c.getVert 2 := fun h ↦ by
    rw [Walk.getVert_zero] at h
    have := (hc.getVert_endpoint_iff (by omega : 2 ≤ c.length)).mp h.symm; omega
  have h12 : c.getVert 1 ≠ c.getVert 2 := fun h ↦ by
    have := hc.getVert_injOn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h; omega
  have hsub3 : ({c.getVert 0, c.getVert 1, c.getVert 2} : Set V) ⊆ B := by
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> exact hsupp _ (c.getVert_mem_support _)
  have hnot : c.getVert 0 ∉ ({c.getVert 1, c.getVert 2} : Set V) := by
    rintro (h | h)
    · exact h01 h
    · exact h02 h
  have hnc : ({c.getVert 0, c.getVert 1, c.getVert 2} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), Set.ncard_pair h12]
  exact hnc ▸ Set.ncard_le_ncard hsub3 (Set.toFinite B)

private noncomputable def cactusCycleIso {V : Type*} {G : SimpleGraph V} {B : Set V}
    (hB : G.IsCycleBlock B) : G.induce B ≃g cycleGraph hB.2.choose :=
  hB.2.choose_spec.2.some

private noncomputable def cactusChosenEdge {V : Type*} {G : SimpleGraph V} (B : Set V)
    (hB : G.IsCycleBlock B) : Sym2 V :=
  let _ : NeZero hB.2.choose := ⟨by have := hB.2.choose_spec.1; omega⟩
  s(((cactusCycleIso hB).symm 0).1, ((cactusCycleIso hB).symm 1).1)

private lemma cactusChosenEdge_mem {V : Type*} {G : SimpleGraph V} (B : Set V)
    (hB : G.IsCycleBlock B) : cactusChosenEdge B hB ∈ G.edgeSet := by
  let _ : NeZero hB.2.choose := ⟨by have := hB.2.choose_spec.1; omega⟩
  exact (cactusCycleIso hB).symm.map_adj_iff.mpr
    (by simpa using TauCeti.cycleGraph_adj_add_one hB.2.choose_spec.1 (0 : Fin hB.2.choose))

/-- Every finite cactus graph has reduced arboricity at most `1`. -/
theorem IsCactus.reducedArboricity_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCactus) : reducedArboricity G ≤ 1 := by
  classical
  let S : Set (Sym2 V) := {e | ∃ (B : Set V) (hB : G.IsCycleBlock B), e = cactusChosenEdge B hB}
  have hS_sub : S ⊆ G.edgeSet := by rintro e ⟨B, hB, rfl⟩; exact cactusChosenEdge_mem B hB
  let F₁ : SimpleGraph V := G.deleteEdges S; let F₂ : SimpleGraph V := fromEdgeSet S
  have hF2_edges : F₂.edgeSet = S := edgeSet_fromEdgeSet_of_subset hS_sub
  have hF1_le : F₁ ≤ G := deleteEdges_le S
  have hF2_le : F₂ ≤ G := fun u v huv ↦
    G.mem_edgeSet.mp (hS_sub (hF2_edges ▸ (huv : s(u, v) ∈ F₂.edgeSet)))
  have hF1_acyc : F₁.IsAcyclic := by
    rw [isAcyclic_iff_forall_not_isCycle]; intro u c hc
    let cG : G.Walk u u := c.mapLe hF1_le; have hcG : cG.IsCycle := hc.mapLe hF1_le
    obtain ⟨B, hB, hsupp⟩ := Walk.IsCycle.exists_isBlock_support_subset hcG
    have hcard3 := three_le_ncard_of_isCycle_support_subset hcG hsupp
    have hBcyc : G.IsCycleBlock B := by
      rcases hG.2 B hB with hsub | hedge | hcyc
      · have := (Set.ncard_le_one (Set.toFinite B)).mpr hsub; omega
      · have := hedge.2; omega
      · exact hcyc
    let φ := cactusCycleIso hBcyc; let hi : 3 ≤ hBcyc.2.choose := hBcyc.2.choose_spec.1
    let _ : NeZero hBcyc.2.choose := ⟨by omega⟩
    let cB := cG.induce B hsupp
    have hcB : cB.IsCycle :=
      (Walk.isCycle_map_iff_of_injective
        (f := (_root_.SimpleGraph.Embedding.induce (G := G) B).toHom)
        (_root_.SimpleGraph.Embedding.induce (G := G) B).injective).mp
        (by simpa [cB, Walk.map_induce] using hcG)
    have hcC : (cB.map φ.toHom).IsCycle := hcB.map φ.injective
    let sDel : Set (Sym2 (Fin hBcyc.2.choose)) := {s((0 : Fin hBcyc.2.choose), 1)}
    have havoid : ∀ e ∈ (cB.map φ.toHom).edges, e ∉ sDel := by
      intro e he hmem; rw [Set.mem_singleton_iff] at hmem; subst hmem
      rw [Walk.edges_map, List.mem_map] at he; obtain ⟨eB, heB, heq⟩ := he
      have heG : Sym2.map (_root_.SimpleGraph.Embedding.induce (G := G) B) eB ∈ cG.edges := by
        have h1 := Walk.edges_map (_root_.SimpleGraph.Embedding.induce (G := G) B).toHom cB
        rw [Walk.map_induce] at h1
        exact h1 ▸ List.mem_map.mpr ⟨eB, heB, rfl⟩
      have heF1 : Sym2.map (_root_.SimpleGraph.Embedding.induce (G := G) B) eB ∈ F₁.edgeSet :=
        c.edges_subset_edgeSet (by simpa [cG, Walk.edges_map] using heG)
      rw [edgeSet_deleteEdges, Set.mem_sdiff] at heF1; apply heF1.2; refine ⟨B, hBcyc, ?_⟩
      induction eB using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, RelIso.coe_toRelEmbedding, RelEmbedding.coe_toRelHom,
          Sym2.eq_iff] at heq
        simp only [Sym2.map_mk, cactusChosenEdge]
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have ha' : a = φ.symm 0 := φ.injective (by simpa using ha)
          have hb' : b = φ.symm 1 := φ.injective (by simpa using hb)
          rw [ha', hb']; rfl
        · have ha' : a = φ.symm 1 := φ.injective (by simpa using ha)
          have hb' : b = φ.symm 0 := φ.injective (by simpa using hb)
          rw [ha', hb', Sym2.eq_swap]; rfl
    have hadj01 : s((0 : Fin hBcyc.2.choose), 1) ∈ (cycleGraph hBcyc.2.choose).edgeSet := by
      simpa [mem_edgeSet] using TauCeti.cycleGraph_adj_add_one hi (0 : Fin hBcyc.2.choose)
    exact isAcyclic_cycleGraph_deleteEdges_singleton hi hadj01
      ((cB.map φ.toHom).toDeleteEdges sDel havoid)
      (hcC.transfer (H := (cycleGraph hBcyc.2.choose).deleteEdges sDel) fun e he ↦ by
        induction e using Sym2.ind with
        | _ x y =>
          exact deleteEdges_adj.mpr ⟨(cB.map φ.toHom).adj_of_mem_edges he, havoid _ he⟩)
  have hF2_acyc : F₂.IsAcyclic := by
    rw [isAcyclic_iff_forall_not_isCycle]; intro u c hc
    let cG : G.Walk u u := c.mapLe hF2_le; have hcG : cG.IsCycle := hc.mapLe hF2_le
    obtain ⟨B, hB, hsupp⟩ := Walk.IsCycle.exists_isBlock_support_subset hcG
    have hnodup : c.edges.Nodup := hc.isTrail.edges_nodup
    have hlen : 3 ≤ c.edges.length := by rw [Walk.length_edges]; exact hc.three_le_length
    have he01 : c.edges[0] ≠ c.edges[1] := fun h ↦ by
      have := hnodup.getElem_inj_iff.mp h; omega
    have he_eq : ∀ e ∈ c.edges, ∃ hBcyc : G.IsCycleBlock B, e = cactusChosenEdge B hBcyc :=
      fun e he ↦ by
        have heF2 : e ∈ F₂.edgeSet := c.edges_subset_edgeSet he
        rw [hF2_edges] at heF2; obtain ⟨B', hB', rfl⟩ := heF2
        have hedG : cactusChosenEdge B' hB' ∈ cG.edges := by simpa [cG, Walk.edges_map] using he
        induction hch : cactusChosenEdge B' hB' using Sym2.ind with
        | _ x y =>
          have hadj' : G.Adj x y := G.mem_edgeSet.mp (hch ▸ cactusChosenEdge_mem B' hB')
          have hxB : x ∈ B := hsupp x (cG.fst_mem_support_of_mem_edges (hch ▸ hedG))
          have hyB : y ∈ B := hsupp y (cG.snd_mem_support_of_mem_edges (hch ▸ hedG))
          have hxB' : x ∈ B' ∧ y ∈ B' := by
            dsimp [cactusChosenEdge] at hch; rw [Sym2.eq_iff] at hch
            rcases hch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Subtype.coe_prop _, Subtype.coe_prop _⟩
            · exact ⟨Subtype.coe_prop _, Subtype.coe_prop _⟩
          have hBB' : B = B' := hB.eq_of_adj_mem hB'.1 hadj' hxB hyB hxB'.1 hxB'.2
          subst hBB'; exact ⟨hB', hch.symm⟩
    obtain ⟨_, h0⟩ := he_eq c.edges[0] (List.getElem_mem _)
    obtain ⟨_, h1⟩ := he_eq c.edges[1] (List.getElem_mem _)
    exact he01 (h0.trans h1.symm)
  let F : Fin 2 → SimpleGraph V := Fin.cons F₁ (Fin.cons F₂ Fin.elim0)
  refine reducedArboricity_le_of_cover F (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption) ?_
  ext x y; rw [iSup_adj]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hxy ↦ ?_⟩
  · fin_cases i
    · exact hF1_le hi
    · exact hF2_le hi
  · by_cases hs : s(x, y) ∈ S
    · refine ⟨1, ?_⟩; change F₂.Adj x y; rw [← mem_edgeSet, hF2_edges]; exact hs
    · exact ⟨0, deleteEdges_adj.mpr ⟨hxy, hs⟩⟩

/-- A finite non-acyclic cactus graph has reduced arboricity `1`. -/
theorem IsCactus.reducedArboricity_eq_one_of_not_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsCactus) (hNotAcyc : ¬G.IsAcyclic) :
    reducedArboricity G = 1 := by
  have hle : reducedArboricity G ≤ 1 := IsCactus.reducedArboricity_le_one hG
  have hne : reducedArboricity G ≠ 0 := mt reducedArboricity_eq_zero_iff_isAcyclic.mp hNotAcyc
  omega

/-- Exact reduced arboricity of a finite cactus graph: `0` if acyclic and `1` otherwise. -/
theorem IsCactus.reducedArboricity_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCactus) :
    reducedArboricity G = by classical exact if G.IsAcyclic then 0 else 1 := by
  classical
  split_ifs with h
  · exact reducedArboricity_eq_zero_iff_isAcyclic.mpr h
  · exact IsCactus.reducedArboricity_eq_one_of_not_isAcyclic hG h

end CactusArboricity

/-! ### 3. Concrete Cactus Consistency Example -/

example :
    (wedge (cycleGraph 3) (cycleGraph 3) 0 0).IsCactus ∧
      reducedArboricity (wedge (cycleGraph 3) (cycleGraph 3) 0 0) = 1 := by
  have hcac := IsCactus.wedge isCactus_cycleGraph_three isCactus_cycleGraph_three 0 0
  have harb : reducedArboricity (wedge (cycleGraph 3) (cycleGraph 3) 0 0) = 1 := by
    rw [reducedArboricity_wedge, reducedArboricity_cycleGraph_three, max_self]
  exact ⟨hcac, harb⟩

end PaperLib.SimpleGraph
