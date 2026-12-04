/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle

/-!
# Harary's Cycle Characterization, Block Closure, and Block Spanning Trees

Continuation of `PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic`: establishes Harary's cycle
characterization (`PaperLib.SimpleGraph.isBlockGraph_iff_forall_isCycle_isClique`), induced-diamond
exclusion (`PaperLib.SimpleGraph.IsBlockGraph.not_exists_diamond_copy`), the idempotent block
closure operator (`PaperLib.SimpleGraph.blockClosure`), the block-cut vertex-sum identity
(`PaperLib.SimpleGraph.sum_ncard_sub_one_eq_card_sub_one`), and block-wise spanning-tree gluing
(`PaperLib.SimpleGraph.glueBlockTrees`).

## Main declarations

- **Subsingleton family & Harary's cycle characterization**:
  `PaperLib.SimpleGraph.isBlockGraph_of_subsingleton`,
  `PaperLib.SimpleGraph.IsBlockGraph.isClique_of_isCycle`,
  `PaperLib.SimpleGraph.IsBlockGraph.isClique_cycle_support`,
  `PaperLib.SimpleGraph.isBlockGraph_iff_forall_isCycle_isClique_verts`,
  `PaperLib.SimpleGraph.isBlockGraph_iff_forall_isCycle_isClique`,
  `PaperLib.SimpleGraph.IsBlockGraph.isEmpty_diamondGraph_embedding`,
  `PaperLib.SimpleGraph.IsBlockGraph.not_exists_diamond_copy`.
- **Block closure**: `PaperLib.SimpleGraph.blockClosure`,
  `PaperLib.SimpleGraph.blockClosure_def`, `PaperLib.SimpleGraph.blockClosure_adj`,
  `PaperLib.SimpleGraph.le_blockClosure`, `PaperLib.SimpleGraph.blockClosure_mono`,
  `PaperLib.SimpleGraph.isBlock_blockClosure_iff`,
  `PaperLib.SimpleGraph.isBlockGraph_blockClosure`,
  `PaperLib.SimpleGraph.blockClosure_eq_self_iff`,
  `PaperLib.SimpleGraph.blockClosure_idempotent`.
- **Block-cut cardinality formula and block spanning trees**:
  `PaperLib.SimpleGraph.blocksFinset`, `PaperLib.SimpleGraph.blocksFinset_def`,
  `PaperLib.SimpleGraph.mem_blocksFinset_iff`,
  `PaperLib.SimpleGraph.sum_ncard_sub_one_eq_card_sub_one`,
  `PaperLib.SimpleGraph.glueBlockTrees`, `PaperLib.SimpleGraph.glueBlockTrees_def`,
  `PaperLib.SimpleGraph.glueBlockTrees_adj`, `PaperLib.SimpleGraph.glueBlockTrees_le`,
  `PaperLib.SimpleGraph.glueBlockTrees_induce_eq`,
  `PaperLib.SimpleGraph.isTree_glueBlockTrees`,
  `PaperLib.SimpleGraph.exists_spanningTree_of_block_trees`,
  `PaperLib.SimpleGraph.exists_two_spanningTrees_of_block_trees`,
  `PaperLib.SimpleGraph.IsBlock.exists_two_spanningTrees_induce`,
  `PaperLib.SimpleGraph.Connected.exists_two_spanningTrees_differing_in_block`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.isBlockGraph_pawGraph`,
  `PaperLib.SimpleGraph.not_isBlockGraph_diamondGraph`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set

/-! ### 1. Harary's Cycle Characterization and Induced-Diamond Exclusion -/

section HararyCycle

variable {V : Type*} {G : SimpleGraph V}

/-- Every simple graph on a nonempty subsingleton vertex type is a block graph. -/
theorem isBlockGraph_of_subsingleton [Nonempty V] [Subsingleton V] : IsBlockGraph G :=
  IsTree.isBlockGraph IsTree.of_subsingleton

/-- Every connected induced subgraph without cut vertices extends to a block, with no finiteness
assumption on the vertex type. -/
private lemma exists_isBlock_superset_of_no_cut {G : SimpleGraph V} {B : Set V}
    (hconn : (G.induce B).Connected) (hcut : ∀ v, ¬(G.induce B).IsCutVertex v) :
    ∃ C : Set V, G.IsBlock C ∧ B ⊆ C := by
  let P : Set (Set V) :=
    {C : Set V | (G.induce C).Connected ∧ ∀ v, ¬(G.induce C).IsCutVertex v}
  have hBP : B ∈ P := ⟨hconn, hcut⟩
  have hzorn : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hcP hchain ⟨C₀, hC₀⟩
    have hneU : Nonempty ↑(⋃₀ c) := by
      let ⟨x₀⟩ := (hcP hC₀).1.nonempty
      exact ⟨⟨x₀.1, mem_sUnion_of_mem x₀.2 hC₀⟩⟩
    refine ⟨⋃₀ c, ⟨Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, fun z hzcut ↦ ?_⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨Cx, hCx, hxCx⟩ := mem_sUnion.mp hx
      obtain ⟨Cy, hCy, hyCy⟩ := mem_sUnion.mp hy
      rcases hchain.total hCx hCy with hxy | hyx
      · obtain ⟨p⟩ := (hcP hCy).1.preconnected ⟨x, hxy hxCx⟩ ⟨y, hyCy⟩
        let φ : G.induce Cy →g G.induce (⋃₀ c) :=
          ⟨fun w ↦ ⟨w.1, mem_sUnion_of_mem w.2 hCy⟩, id⟩
        exact ⟨p.map φ⟩
      · obtain ⟨p⟩ := (hcP hCx).1.preconnected ⟨x, hxCx⟩ ⟨y, hyx hyCy⟩
        let φ : G.induce Cx →g G.induce (⋃₀ c) :=
          ⟨fun w ↦ ⟨w.1, mem_sUnion_of_mem w.2 hCx⟩, id⟩
        exact ⟨p.map φ⟩
    · rw [isCutVertex_iff_exists_forall_walk_mem_support] at hzcut
      obtain ⟨a, b, haz, hbz, -, hall⟩ := hzcut
      obtain ⟨Cz, hCz, _⟩ := mem_sUnion.mp z.2
      obtain ⟨Ca, hCa, haCa⟩ := mem_sUnion.mp a.2
      obtain ⟨Cb, hCb, hbCb⟩ := mem_sUnion.mp b.2
      have hsub3 : ∃ C ∈ c, Cz ⊆ C ∧ Ca ⊆ C ∧ Cb ⊆ C := by
        rcases hchain.total hCz hCa with hza | haz'
        · rcases hchain.total hCa hCb with hab | hba
          · exact ⟨Cb, hCb, hza.trans hab, hab, Subset.rfl⟩
          · exact ⟨Ca, hCa, hza, Subset.rfl, hba⟩
        · rcases hchain.total hCz hCb with hzb | hbz'
          · exact ⟨Cb, hCb, hzb, haz'.trans hzb, Subset.rfl⟩
          · exact ⟨Cz, hCz, Subset.rfl, haz', hbz'⟩
      obtain ⟨C, hCc, _, hasub, hbsub⟩ := hsub3
      obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne (hcP hCc).1 (hcP hCc).2
        (hasub haCa) (hbsub hbCb)
        (fun h ↦ haz (Subtype.ext h)) (fun h ↦ hbz (Subtype.ext h))
      let pU : (G.induce (⋃₀ c)).Walk a b :=
        p.induce (⋃₀ c) fun w hw ↦ mem_sUnion_of_mem (hp w hw).1 hCc
      have hzmem := hall pU
      rw [Walk.support_induce, List.mem_attachWith] at hzmem
      exact (hp z.1 hzmem).2 rfl
  obtain ⟨C, hBC, hC⟩ := zorn_subset_nonempty P hzorn B hBP
  refine ⟨C, isBlock_iff.mpr ⟨hC.prop.1, hC.prop.2, fun {D} hDc hDcut hCD ↦ ?_⟩, hBC⟩
  exact hC.eq_of_subset ⟨hDc, hDcut⟩ hCD

/-- The vertex set of any cycle in `G` is contained in some block of `G`. -/
private lemma exists_isBlock_superset_of_isCycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ B : Set V, G.IsBlock B ∧ ∀ z ∈ c.support, z ∈ B := by
  let S : Set V := {x : V | x ∈ c.support}
  let e : S ≃ c.toSubgraph.verts :=
    { toFun := fun x ↦ ⟨x.1, c.mem_verts_toSubgraph.mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, c.mem_verts_toSubgraph.mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let H : SimpleGraph S := c.toSubgraph.coe.comap e
  have hIso : H ≃g c.toSubgraph.coe :=
    { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hHconn : H.IsVertexConnected 2 :=
    (hIso.isVertexConnected_iff).mp hc.isVertexConnected_two_toSubgraph
  have hle : H ≤ G.induce S := fun _ _ hadj ↦ hadj.adj_sub
  have hSconn : (G.induce S).IsVertexConnected 2 := hHconn.mono hle
  obtain ⟨-, hconn, hcut⟩ := isVertexConnected_two_iff.mp hSconn
  obtain ⟨B, hB, hSB⟩ := exists_isBlock_superset_of_no_cut hconn hcut
  exact ⟨B, hB, fun z hz ↦ hSB hz⟩

/-- In any block graph (possibly infinite), the vertices of every simple cycle form a clique. -/
theorem IsBlockGraph.isClique_of_isCycle (hG : IsBlockGraph G) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : G.IsClique {x : V | x ∈ c.support} := by
  obtain ⟨B, hB, hsub⟩ := exists_isBlock_superset_of_isCycle hc
  exact (hG.isClique_of_isBlock hB).subset hsub

/-- In any block graph, the support finset of every simple cycle forms a clique. -/
theorem IsBlockGraph.isClique_cycle_support [DecidableEq V] (hG : IsBlockGraph G) {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) : G.IsClique (c.support.toFinset : Set V) := by
  simpa only [List.coe_toFinset, List.mem_toFinset] using
    IsBlockGraph.isClique_of_isCycle hG hc

private lemma isClique_of_isBlock_of_cycle_clique [Finite V]
    (hcyc : ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → G.IsClique {x : V | x ∈ c.support})
    {B : Set V} (hB : G.IsBlock B) : G.IsClique B := by
  by_cases hcard : 3 ≤ B.encard
  · have hvc : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two hcard
    intro u huB v hvB huv
    obtain ⟨c, hc, hvc_mem⟩ := hvc.exists_isCycle_mem_support
      (show (⟨u, huB⟩ : B) ≠ ⟨v, hvB⟩ from fun h ↦ huv (congrArg Subtype.val h))
    have hcG : (c.map (Embedding.induce (G := G) B).toHom).IsCycle :=
      hc.map (Embedding.induce (G := G) B).injective
    have hcl := hcyc _ hcG
    have hu_supp : u ∈ (c.map (Embedding.induce (G := G) B).toHom).support :=
      (c.map (Embedding.induce (G := G) B).toHom).start_mem_support
    have hv_supp : v ∈ (c.map (Embedding.induce (G := G) B).toHom).support := by
      rw [Walk.support_map, List.mem_map]
      exact ⟨⟨v, hvB⟩, hvc_mem, rfl⟩
    exact hcl hu_supp hv_supp huv
  · intro x hxB y hyB hxy
    obtain ⟨w, hwB, hxw⟩ := hB.exists_adj_of_mem_of_ne hxB hyB hxy
    have hwy : w = y := by
      by_contra hne
      have hsub : ({x, y, w} : Set V) ⊆ B := by
        rintro z (rfl | rfl | rfl) <;> assumption
      have henc : ({x, y, w} : Set V).encard = 3 :=
        Set.encard_eq_three.mpr ⟨x, y, w, hxy, hxw.ne, Ne.symm hne, rfl⟩
      exact hcard (henc ▸ Set.encard_le_encard hsub)
    exact hwy ▸ hxw

/-- **Harary's Cycle Characterization (1963)** (decidability-free vertex-set form): a connected
finite graph is a block graph if and only if the vertex set of every simple cycle is a clique. -/
theorem isBlockGraph_iff_forall_isCycle_isClique_verts [Finite V] (hG : G.Connected) :
    IsBlockGraph G ↔
      ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → G.IsClique {x : V | x ∈ c.support} :=
  ⟨fun h _ _ hc ↦ IsBlockGraph.isClique_of_isCycle h hc,
    fun hcyc ↦ ⟨hG, fun _ hB ↦ isClique_of_isBlock_of_cycle_clique hcyc hB⟩⟩

/-- **Harary's Cycle Characterization (1963)**: a connected finite graph is a block graph if and
only if the support finset of every simple cycle induces a clique. -/
theorem isBlockGraph_iff_forall_isCycle_isClique [Finite V] [DecidableEq V] (hG : G.Connected) :
    IsBlockGraph G ↔
      ∀ ⦃u : V⦄ (c : G.Walk u u), c.IsCycle → G.IsClique (c.support.toFinset : Set V) := by
  rw [isBlockGraph_iff_forall_isCycle_isClique_verts hG]
  refine forall₂_congr fun _ c ↦ imp_congr_right fun _ ↦ ?_
  have heq : (c.support.toFinset : Set V) = {x : V | x ∈ c.support} := by
    ext x
    simp
  rw [heq]

private noncomputable def diamondCycle : diamondGraph.Walk (0 : Fin 4) 0 :=
  Walk.cons (by decide : diamondGraph.Adj 0 1)
    (Walk.cons (by decide : diamondGraph.Adj 1 3)
      (Walk.cons (by decide : diamondGraph.Adj 3 2)
        (Walk.cons (by decide : diamondGraph.Adj 2 0) Walk.nil)))

private lemma isCycle_diamondCycle : diamondCycle.IsCycle ∧ (3 : Fin 4) ∈ diamondCycle.support :=
  ⟨(Walk.isCycle_def diamondCycle).mpr
    ⟨⟨by simp [diamondCycle]⟩, by simp [diamondCycle], by simp [diamondCycle]⟩,
    by simp [diamondCycle]⟩

/-- No block graph contains an induced embedding of `_root_.SimpleGraph.diamondGraph`. -/
theorem IsBlockGraph.isEmpty_diamondGraph_embedding (hG : IsBlockGraph G) :
    IsEmpty (diamondGraph ↪g G) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨hc, h3mem⟩ := isCycle_diamondCycle
  have hcG : (diamondCycle.map f.toHom).IsCycle := hc.map f.injective
  have hcl := IsBlockGraph.isClique_of_isCycle hG hcG
  have h0mem : f 0 ∈ (diamondCycle.map f.toHom).support :=
    (diamondCycle.map f.toHom).start_mem_support
  have h3mem' : f 3 ∈ (diamondCycle.map f.toHom).support := by
    rw [Walk.support_map, List.mem_map]
    exact ⟨3, h3mem, rfl⟩
  have hadj : G.Adj (f 0) (f 3) := hcl h0mem h3mem' (f.injective.ne (by decide))
  exact not_adj_diamondGraph_zero_three (f.map_adj_iff.mp hadj)

/-- Every block graph forbids `_root_.SimpleGraph.diamondGraph` as an induced subgraph. -/
theorem IsBlockGraph.not_exists_diamond_copy (hG : IsBlockGraph G) : ¬ diamondGraph ⊴ G :=
  fun ⟨f⟩ ↦ (IsBlockGraph.isEmpty_diamondGraph_embedding hG).false f

end HararyCycle

/-! ### 2. Block Closure -/

section BlockClosure

variable {V : Type*} {G H : SimpleGraph V} {B : Set V}

/-- The **block closure** of `G`: two distinct vertices are adjacent in `G.blockClosure` iff they
belong to a common block of `G`. -/
@[expose]
def blockClosure (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ B : Set V, G.IsBlock B ∧ u ∈ B ∧ v ∈ B
  symm := ⟨fun _ _ ⟨hne, B, hB, hu, hv⟩ ↦ ⟨hne.symm, B, hB, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.blockClosure`. -/
lemma blockClosure_def (G : SimpleGraph V) :
    blockClosure G =
      { Adj := fun u v ↦ u ≠ v ∧ ∃ B : Set V, G.IsBlock B ∧ u ∈ B ∧ v ∈ B
        symm := ⟨fun _ _ ⟨hne, B, hB, hu, hv⟩ ↦ ⟨hne.symm, B, hB, hv, hu⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.blockClosure`. -/
@[simp, grind =]
theorem blockClosure_adj {u v : V} :
    (blockClosure G).Adj u v ↔ u ≠ v ∧ ∃ B : Set V, G.IsBlock B ∧ u ∈ B ∧ v ∈ B :=
  Iff.rfl

/-- Every simple graph is a spanning subgraph of its block closure. -/
theorem le_blockClosure : G ≤ blockClosure G := by
  intro u v huv
  obtain ⟨B, hB, hpair⟩ :=
    exists_isBlock_superset_of_no_cut (G.induce_pair_connected_of_adj huv)
      (G.not_isCutVertex_induce_pair u v)
  exact blockClosure_adj.mpr ⟨huv.ne, B, hB, hpair (by simp), hpair (by simp)⟩

/-- Block closure is monotone under subgraph inclusion. -/
theorem blockClosure_mono (hGH : G ≤ H) : blockClosure G ≤ blockClosure H := by
  intro u v huv
  rw [blockClosure_adj] at huv ⊢
  obtain ⟨hne, B, hB, huB, hvB⟩ := huv
  have hmono : G.induce B ≤ H.induce B := fun _ _ h ↦ hGH h
  have hconnH : (H.induce B).Connected := hB.connected.mono hmono
  have hcutH : ∀ x : B, ¬(H.induce B).IsCutVertex x := by
    intro x hx
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx
    obtain ⟨a, b, hax, hbx, -, hall⟩ := hx
    obtain ⟨p, hp⟩ :=
      (hB.connected.preconnected a b).exists_walk_notMem_support_of_not_isCutVertex
        (hB.not_isCutVertex x) hax hbx
    have hxmem := hall (p.mapLe hmono)
    rw [Walk.mapLe, Walk.support_map, Hom.coe_ofLE, List.map_id] at hxmem
    exact hp hxmem
  obtain ⟨C, hCH, hBC⟩ := exists_isBlock_superset_of_no_cut hconnH hcutH
  exact ⟨hne, C, hCH, hBC huB, hBC hvB⟩

private lemma isBlock_blockClosure_of_isBlock (hB : G.IsBlock B) :
    (blockClosure G).IsBlock B := by
  have hindTop : (blockClosure G).induce B = ⊤ := by
    ext ⟨u, huB⟩ ⟨v, hvB⟩
    simp only [induce_adj, blockClosure_adj, top_adj, ne_eq, Subtype.mk.injEq]
    exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, B, hB, huB, hvB⟩⟩
  have ⟨b⟩ := hB.connected.nonempty
  have : Nonempty B := ⟨b⟩
  refine isBlock_iff.mpr ⟨by rw [hindTop]; exact connected_top,
    fun v ↦ by rw [hindTop]; exact not_isCutVertex_completeGraph v,
    fun {C} hCconn hCcut hBC ↦ ?_⟩
  by_contra hne
  obtain ⟨z, hzC, hzB⟩ : ∃ z ∈ C, z ∉ B := by
    by_contra! hall
    exact hne (Subset.antisymm hBC hall)
  obtain ⟨b₀', hb₀'B⟩ := hB.nonempty
  obtain ⟨p⟩ := hCconn.preconnected ⟨b₀', hBC hb₀'B⟩ ⟨z, hzC⟩
  obtain ⟨d, -, hvB, hwB⟩ := p.exists_boundary_dart {x : C | x.1 ∈ B} hb₀'B hzB
  set v : V := d.fst.1
  set w : V := d.snd.1
  obtain ⟨-, D, hD, hvD, hwD⟩ := blockClosure_adj.mp (induce_adj.mp d.adj)
  have hBD : B ≠ D := fun heq ↦ hwB (heq ▸ hwD)
  obtain ⟨b₀, hb₀B, hvb₀⟩ := hB.exists_adj_of_ne hD hBD hvB hvD
  obtain ⟨q, hqv⟩ :=
    (hCconn.preconnected ⟨b₀, hBC hb₀B⟩ ⟨w, d.snd.2⟩).exists_walk_notMem_support_of_not_isCutVertex
      (hCcut ⟨v, hBC hvB⟩) (fun h ↦ hvb₀.ne' (congrArg Subtype.val h))
      (fun h ↦ hwB (show d.snd.1 ∈ B from (congrArg Subtype.val h).symm ▸ hvB))
  have hwalkG : ∀ {x y : C} (r : ((blockClosure G).induce C).Walk x y),
      ⟨v, hBC hvB⟩ ∉ r.support → ∃ rG : G.Walk x.1 y.1, v ∉ rG.support := by
    intro x y r hr
    induction r with
    | nil =>
      exact ⟨Walk.nil, fun h ↦ hr (by
        rw [Walk.support_nil, List.mem_singleton] at h ⊢
        exact Subtype.ext h)⟩
    | @cons a m e hadj rest ih =>
      have ham : a.1 ≠ v := fun h ↦ hr (by
        have ha : a = ⟨v, hBC hvB⟩ := Subtype.ext h
        exact ha ▸ Walk.start_mem_support _)
      have hmv : m.1 ≠ v := fun h ↦ hr (by
        have hm : m = ⟨v, hBC hvB⟩ := Subtype.ext h
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ (hm ▸ rest.start_mem_support))
      have hrest : ⟨v, hBC hvB⟩ ∉ rest.support := fun h ↦ hr (by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ h)
      obtain ⟨rG, hrG⟩ := ih hrest
      obtain ⟨-, D', hD', haD', hmD'⟩ := blockClosure_adj.mp (induce_adj.mp hadj)
      obtain ⟨s, hs⟩ := exists_walk_forall_mem_support_mem_and_ne hD'.connected hD'.not_isCutVertex
        haD' hmD' ham hmv
      refine ⟨s.append rG, fun hvmem ↦ ?_⟩
      rcases (Walk.mem_support_append_iff s rG).mp hvmem with hv1 | hv2
      · exact (hs v hv1).2 rfl
      · exact hrG hv2
  obtain ⟨qG, hqG⟩ := hwalkG q hqv
  exact hqG (hB.mem_support_of_ne hD hBD hvB hvD hb₀B hwD qG)

/-- A vertex subset is a block of `blockClosure G` if and only if it is a block of `G`. -/
theorem isBlock_blockClosure_iff : (blockClosure G).IsBlock B ↔ G.IsBlock B := by
  refine ⟨fun hBH ↦ ?_, isBlock_blockClosure_of_isBlock⟩
  by_cases hsub : B.Subsingleton
  · obtain ⟨v, hvB⟩ := hBH.nonempty
    have hBv : B = {v} := hsub.eq_singleton_of_mem hvB
    have hisoH : (blockClosure G).IsIsolated v :=
      ((blockClosure G).isBlock_singleton_iff_isIsolated v).mp (hBv ▸ hBH)
    have hisoG : G.IsIsolated v := fun w hvw ↦ hisoH w (le_blockClosure hvw)
    exact hBv ▸ (G.isBlock_singleton_iff_isIsolated v).mpr hisoG
  · obtain ⟨u, huB, v, hvB, huv⟩ := Set.not_subsingleton_iff.mp hsub
    obtain ⟨w, hwB, huw⟩ := hBH.exists_adj_of_mem_of_ne huB hvB huv
    obtain ⟨huw_ne, D, hD, huD, hwD⟩ := blockClosure_adj.mp huw
    have hDH : (blockClosure G).IsBlock D := isBlock_blockClosure_of_isBlock hD
    have hinter : (B ∩ D).Nontrivial := ⟨u, ⟨huB, huD⟩, w, ⟨hwB, hwD⟩, huw_ne⟩
    exact (hBH.eq_of_inter_nontrivial hDH hinter).symm ▸ hD

/-- The block closure of any connected simple graph is a block graph. -/
theorem isBlockGraph_blockClosure (hG : G.Connected) : IsBlockGraph (blockClosure G) := by
  refine ⟨hG.mono le_blockClosure, fun B hBH ↦ ?_⟩
  have hB : G.IsBlock B := isBlock_blockClosure_iff.mp hBH
  intro u hu v hv hne
  exact blockClosure_adj.mpr ⟨hne, B, hB, hu, hv⟩

/-- A connected graph equals its block closure if and only if it is a block graph. -/
theorem blockClosure_eq_self_iff (hG : G.Connected) : blockClosure G = G ↔ IsBlockGraph G := by
  refine ⟨fun heq ↦ heq ▸ isBlockGraph_blockClosure hG, fun hBG ↦ le_antisymm ?_ le_blockClosure⟩
  intro u v huv
  obtain ⟨hne, B, hB, hu, hv⟩ := blockClosure_adj.mp huv
  exact hBG.isClique_of_isBlock hB hu hv hne

/-- The block closure operator is idempotent. -/
theorem blockClosure_idempotent (G : SimpleGraph V) :
    blockClosure (blockClosure G) = blockClosure G := by
  refine le_antisymm ?_ le_blockClosure
  intro u v huv
  obtain ⟨hne, B, hB, hu, hv⟩ := blockClosure_adj.mp huv
  exact blockClosure_adj.mpr ⟨hne, B, isBlock_blockClosure_iff.mp hB, hu, hv⟩

end BlockClosure

/-! ### 3. Block-Cut Cardinality Formula and Block Spanning Trees -/

section BlockCountAndSpanningTrees

variable {V : Type*} {G : SimpleGraph V}

/-- The finset of all blocks of a finite simple graph `G`. -/
@[expose]
noncomputable def blocksFinset (G : SimpleGraph V) [Fintype V] : Finset (Set V) := by
  classical
  exact (Set.toFinite {B : Set V | G.IsBlock B}).toFinset

/-- Definitional expansion of `PaperLib.SimpleGraph.blocksFinset`. -/
lemma blocksFinset_def (G : SimpleGraph V) [Fintype V] :
    blocksFinset G = (Set.toFinite {B : Set V | G.IsBlock B}).toFinset := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.blocksFinset`. -/
@[simp, grind =]
theorem mem_blocksFinset_iff [Fintype V] {B : Set V} : B ∈ blocksFinset G ↔ G.IsBlock B := by
  classical
  rw [blocksFinset]
  simp

private noncomputable def blockCutEdgeEquiv (G : SimpleGraph V) :
    (Σ v : G.CutVertex, {B : G.BlockVertex // (v : V) ∈ (B : Set V)}) ≃
      G.blockCutGraph.edgeSet :=
  Equiv.ofBijective
    (fun p ↦ ⟨s(.inr p.1, .inl p.2.1), (G.blockCutGraph_adj_cutVertex_block p.1 p.2.1).mpr p.2.2⟩)
    (by
      refine ⟨fun ⟨v₁, ⟨B₁, h₁⟩⟩ ⟨v₂, ⟨B₂, h₂⟩⟩ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · have hsym := congrArg Subtype.val heq
        dsimp only at hsym
        rcases Sym2.eq_iff.mp hsym with ⟨hv, hB⟩ | ⟨h1, _⟩
        · obtain rfl := Sum.inr.inj hv
          obtain rfl := Sum.inl.inj hB
          rfl
        · cases h1
      · induction e using Sym2.ind with | _ x y =>
        rcases x with B | v <;> rcases y with C | w
        · exact (not_blockCutGraph_adj_block_block G B C he).elim
        · exact ⟨⟨w, ⟨B, (G.blockCutGraph_adj_block_cutVertex B w).mp he⟩⟩,
            Subtype.ext Sym2.eq_swap⟩
        · exact ⟨⟨v, ⟨C, (G.blockCutGraph_adj_cutVertex_block v C).mp he⟩⟩, rfl⟩
        · exact (not_blockCutGraph_adj_cutVertex_cutVertex G v w he).elim)

/-- **Block-Cut Tree Cardinality Formula**: in a connected finite nonempty simple graph `G`,
the sum of `|B| - 1` over all blocks `B` of `G` equals `|V| - 1`. -/
theorem sum_ncard_sub_one_eq_card_sub_one [Fintype V] [Nonempty V] (hG : G.Connected) :
    ∑ B ∈ blocksFinset G, (B.ncard - 1) = Fintype.card V - 1 := by
  classical
  let _ : Fintype G.BlockVertex := Fintype.ofFinite _
  let _ : Fintype G.CutVertex := Fintype.ofFinite _
  let _ : Fintype G.blockCutGraph.edgeSet := Fintype.ofFinite _
  let incCount : V → ℕ := fun v ↦ ((blocksFinset G).filter (v ∈ ·)).card
  have hsum_blocks : ∑ B ∈ blocksFinset G, B.ncard = ∑ v : V, incCount v := by
    have hcard_eq : ∀ B : Set V, B.ncard = ∑ v : V, if v ∈ B then 1 else 0 := fun B ↦ by
      conv_lhs => rw [show B = ↑(Finset.univ.filter (· ∈ B)) by ext x; simp]
      rw [Set.ncard_coe_finset, Finset.card_filter]
    simp_rw [hcard_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [incCount, Finset.card_filter]
  have hsum_sub : ∑ B ∈ blocksFinset G, (B.ncard - 1) + (blocksFinset G).card =
      ∑ B ∈ blocksFinset G, B.ncard := by
    have hones : (blocksFinset G).card = ∑ _B ∈ blocksFinset G, 1 := by simp
    rw [hones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hpos : 0 < B.ncard :=
      (Set.ncard_pos (Set.toFinite B)).mpr (mem_blocksFinset_iff.mp hB).nonempty
    omega
  have hnoncut_one : ∀ v : V, ¬G.IsCutVertex v → incCount v = 1 := by
    intro v hv
    obtain ⟨B, ⟨hB, hvB⟩, huniq⟩ := not_isCutVertex_iff_existsUnique_isBlock_mem.mp hv
    have hfilt : (blocksFinset G).filter (v ∈ ·) = {B} := by
      ext C
      simp only [Finset.mem_filter, mem_blocksFinset_iff, Finset.mem_singleton]
      exact ⟨fun h ↦ huniq C h, fun h ↦ h ▸ ⟨hB, hvB⟩⟩
    simp [incCount, hfilt]
  have hcut_sum :
      ∑ v ∈ Finset.univ.filter G.IsCutVertex, incCount v = G.blockCutGraph.edgeSet.ncard := by
    have hequiv (v : G.CutVertex) :
        {B : G.BlockVertex // (v : V) ∈ (B : Set V)} ≃
          {B : Set V // B ∈ (blocksFinset G).filter (v.1 ∈ ·)} :=
      { toFun := fun B ↦ ⟨B.1.1, Finset.mem_filter.mpr ⟨mem_blocksFinset_iff.mpr B.1.2, B.2⟩⟩
        invFun := fun B ↦ ⟨⟨B.1, mem_blocksFinset_iff.mp (Finset.mem_filter.mp B.2).1⟩,
          (Finset.mem_filter.mp B.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard_eq (v : G.CutVertex) :
        incCount v.1 = Fintype.card {B : G.BlockVertex // (v : V) ∈ (B : Set V)} := by
      rw [Fintype.card_congr (hequiv v), Fintype.card_coe]
    have hsub_sum :
        ∑ v ∈ Finset.univ.filter G.IsCutVertex, incCount v = ∑ v : G.CutVertex, incCount v.1 := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter G.IsCutVertex)]
      exact Finset.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp)
        (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    rw [hsub_sum]
    simp_rw [hcard_eq]
    rw [← Fintype.card_sigma, Fintype.card_congr (blockCutEdgeEquiv G),
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hnoncut_sum :
      ∑ v ∈ Finset.univ.filter (fun v ↦ ¬G.IsCutVertex v), incCount v =
        (Finset.univ.filter (fun v ↦ ¬G.IsCutVertex v)).card := by
    rw [Finset.sum_congr rfl fun v hv ↦ hnoncut_one v (Finset.mem_filter.mp hv).2,
      Finset.sum_const, smul_eq_mul, mul_one]
  have hsplit : ∑ v : V, incCount v =
      (∑ v ∈ Finset.univ.filter G.IsCutVertex, incCount v) +
        (∑ v ∈ Finset.univ.filter (fun v ↦ ¬G.IsCutVertex v), incCount v) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ G.IsCutVertex incCount).symm
  have htree_card : G.blockCutGraph.edgeSet.ncard + 1 = Nat.card G.BlockCutVertex :=
    (blockCutGraph_isTree_iff.mpr hG).ncard_edgeSet_add_one
  have hbc_card : Nat.card G.BlockCutVertex =
      (blocksFinset G).card + (Finset.univ.filter G.IsCutVertex).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Fintype.card_coe (blocksFinset G),
      ← Fintype.card_coe (Finset.univ.filter G.IsCutVertex)]
    exact congrArg₂ (· + ·)
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_blocksFinset_iff.symm))
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp))
  have hpart : (Finset.univ.filter G.IsCutVertex).card +
      (Finset.univ.filter (fun v ↦ ¬G.IsCutVertex v)).card = Fintype.card V := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hmain : ∑ B ∈ blocksFinset G, (B.ncard - 1) + 1 = Fintype.card V - 1 + 1 := by
    rw [Nat.sub_add_cancel (Fintype.card_pos (α := V))]
    omega
  exact Nat.add_right_cancel hmain

/-- Gluing a family of subgraphs `T B hB : SimpleGraph B` indexed by the blocks `B` of `G` into a
graph on `V`. -/
@[expose]
def glueBlockTrees (G : SimpleGraph V) (T : ∀ B : Set V, G.IsBlock B → SimpleGraph B) :
    SimpleGraph V where
  Adj u v := ∃ (B : Set V) (hB : G.IsBlock B) (hu : u ∈ B) (hv : v ∈ B),
    (T B hB).Adj ⟨u, hu⟩ ⟨v, hv⟩
  symm := ⟨fun _ _ ⟨B, hB, hu, hv, hadj⟩ ↦ ⟨B, hB, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨B, hB, _, _, hadj⟩ ↦ (T B hB).irrefl hadj⟩

/-- Definitional expansion of `PaperLib.SimpleGraph.glueBlockTrees`. -/
lemma glueBlockTrees_def (G : SimpleGraph V) (T : ∀ B : Set V, G.IsBlock B → SimpleGraph B) :
    glueBlockTrees G T =
      { Adj := fun u v ↦ ∃ (B : Set V) (hB : G.IsBlock B) (hu : u ∈ B) (hv : v ∈ B),
          (T B hB).Adj ⟨u, hu⟩ ⟨v, hv⟩
        symm := ⟨fun _ _ ⟨B, hB, hu, hv, hadj⟩ ↦ ⟨B, hB, hv, hu, hadj.symm⟩⟩
        loopless := ⟨fun _ ⟨B, hB, _, _, hadj⟩ ↦ (T B hB).irrefl hadj⟩ } := by
  rfl

/-- Adjacency characterization of `PaperLib.SimpleGraph.glueBlockTrees`. -/
@[simp, grind =]
theorem glueBlockTrees_adj (T : ∀ B : Set V, G.IsBlock B → SimpleGraph B) {u v : V} :
    (glueBlockTrees G T).Adj u v ↔
      ∃ (B : Set V) (hB : G.IsBlock B) (hu : u ∈ B) (hv : v ∈ B),
        (T B hB).Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  Iff.rfl

/-- Gluing subgraphs of `G.induce B` over all blocks `B` yields a subgraph of `G`. -/
theorem glueBlockTrees_le {T : ∀ B : Set V, G.IsBlock B → SimpleGraph B}
    (hT_le : ∀ B (hB : G.IsBlock B), T B hB ≤ G.induce B) :
    glueBlockTrees G T ≤ G := by
  intro u v huv
  obtain ⟨B, hB, hu, hv, hadj⟩ := (glueBlockTrees_adj T).mp huv
  exact induce_adj.mp (hT_le B hB hadj)

/-- Restricting `glueBlockTrees G T` back to any block `B` recovers `T B hB`. -/
theorem glueBlockTrees_induce_eq {T : ∀ B : Set V, G.IsBlock B → SimpleGraph B}
    (hT_le : ∀ B (hB : G.IsBlock B), T B hB ≤ G.induce B) {B : Set V} (hB : G.IsBlock B) :
    (glueBlockTrees G T).induce B = T B hB := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [induce_adj, glueBlockTrees_adj]
  refine ⟨fun ⟨B', hB', hu', hv', hadj⟩ ↦ ?_, fun hadj ↦ ⟨B, hB, hu, hv, hadj⟩⟩
  have hGadj : G.Adj u v := induce_adj.mp (hT_le B' hB' hadj)
  obtain rfl : B' = B := hB'.eq_of_adj_mem hB hGadj hu' hv' hu hv
  exact hadj

/-- Gluing spanning trees on all blocks of a connected graph `G` yields a spanning tree of `G`. -/
theorem isTree_glueBlockTrees (hG : G.Connected)
    {T : ∀ B : Set V, G.IsBlock B → SimpleGraph B}
    (hT_le : ∀ B (hB : G.IsBlock B), T B hB ≤ G.induce B)
    (hT_tree : ∀ B (hB : G.IsBlock B), (T B hB).IsTree) :
    (glueBlockTrees G T).IsTree := by
  have : Nonempty V := hG.nonempty
  refine ⟨Connected.mk fun u v ↦ ?_, fun u c hc ↦ ?_⟩
  · obtain ⟨p⟩ := hG.preconnected u v
    induction p with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      refine Reachable.trans ?_ ih
      obtain ⟨B, hB, hpair⟩ := exists_isBlock_superset_of_no_cut
        (G.induce_pair_connected_of_adj hxy) (G.not_isCutVertex_induce_pair x y)
      have hxB : x ∈ B := hpair (by simp)
      have hyB : y ∈ B := hpair (by simp)
      let φ : T B hB →g glueBlockTrees G T :=
        { toFun := Subtype.val
          map_rel' := fun {a b} hab ↦ (glueBlockTrees_adj T).mpr ⟨B, hB, a.2, b.2, hab⟩ }
      exact ((hT_tree B hB).connected.preconnected ⟨x, hxB⟩ ⟨y, hyB⟩).map φ
  · have hle : glueBlockTrees G T ≤ G := glueBlockTrees_le hT_le
    have hcG : (c.mapLe hle).IsCycle := hc.map Function.injective_id
    obtain ⟨B, hB, hsub⟩ := exists_isBlock_superset_of_isCycle hcG
    have hsub' : ∀ z ∈ c.support, z ∈ B := fun z hz ↦ by
      apply hsub z
      simpa only [Walk.mapLe, Walk.support_map, Hom.coe_ofLE, List.map_id] using hz
    let cB := c.induce B hsub'
    have hcB_map : (cB.map (Embedding.induce B).toHom).IsCycle := by
      rwa [Walk.map_induce c hsub']
    have hcB : cB.IsCycle := Walk.IsCycle.of_map hcB_map
    have hind : (glueBlockTrees G T).induce B ≤ T B hB := (glueBlockTrees_induce_eq hT_le hB).le
    exact (hT_tree B hB).isAcyclic _ (hcB.map (f := Hom.ofLE hind) Function.injective_id)

/-- Given a spanning tree `T B hB` of `G.induce B` for every block `B` of a connected simple graph
`G`, gluing their lifted edges produces a spanning tree `S ≤ G` restricting to `T B hB` on each
block `B`. -/
theorem exists_spanningTree_of_block_trees (hG : G.Connected)
    (T : ∀ B : Set V, G.IsBlock B → SimpleGraph B)
    (hT_le : ∀ B (hB : G.IsBlock B), T B hB ≤ G.induce B)
    (hT_tree : ∀ B (hB : G.IsBlock B), (T B hB).IsTree) :
    ∃ S : SimpleGraph V, S ≤ G ∧ S.IsTree ∧ ∀ B (hB : G.IsBlock B), S.induce B = T B hB :=
  ⟨glueBlockTrees G T, glueBlockTrees_le hT_le, isTree_glueBlockTrees hG hT_le hT_tree,
    fun _ hB ↦ glueBlockTrees_induce_eq hT_le hB⟩

/-- Extending any two distinct spanning trees `T₁ ≠ T₂` of a single block `G.induce B₀` by fixed
spanning trees on all other blocks produces two spanning trees of `G` differing only inside `B₀`. -/
theorem exists_two_spanningTrees_of_block_trees (hG : G.Connected) {B₀ : Set V}
    (hB₀ : G.IsBlock B₀) {T₁ T₂ : SimpleGraph B₀}
    (hT₁_le : T₁ ≤ G.induce B₀) (hT₁ : T₁.IsTree)
    (hT₂_le : T₂ ≤ G.induce B₀) (hT₂ : T₂.IsTree) (hne : T₁ ≠ T₂) :
    ∃ S₁ S₂ : SimpleGraph V,
      S₁ ≤ G ∧ S₁.IsTree ∧ S₂ ≤ G ∧ S₂.IsTree ∧ S₁ ≠ S₂ ∧
        S₁.induce B₀ = T₁ ∧ S₂.induce B₀ = T₂ ∧
        ∀ u v : V, ¬(u ∈ B₀ ∧ v ∈ B₀) → (S₁.Adj u v ↔ S₂.Adj u v) := by
  classical
  let pickTree : ∀ B : Set V, G.IsBlock B → SimpleGraph B := fun B hB ↦
    (hB.connected.exists_isTree_le).choose
  have hpick_le : ∀ B (hB : G.IsBlock B), pickTree B hB ≤ G.induce B := fun B hB ↦
    (hB.connected.exists_isTree_le).choose_spec.1
  have hpick_tree : ∀ B (hB : G.IsBlock B), (pickTree B hB).IsTree := fun B hB ↦
    (hB.connected.exists_isTree_le).choose_spec.2
  let fam : SimpleGraph B₀ → ∀ B : Set V, G.IsBlock B → SimpleGraph B := fun T₀ B hB ↦
    if h : B = B₀ then h ▸ T₀ else pickTree B hB
  have hfam_le : ∀ {T₀ : SimpleGraph B₀}, T₀ ≤ G.induce B₀ →
      ∀ B (hB : G.IsBlock B), fam T₀ B hB ≤ G.induce B := by
    intro T₀ hT₀ B hB
    by_cases h : B = B₀
    · subst h; simp only [fam, ↓reduceDIte]; exact hT₀
    · simp only [fam, h, ↓reduceDIte]; exact hpick_le B hB
  have hfam_tree : ∀ {T₀ : SimpleGraph B₀}, T₀.IsTree →
      ∀ B (hB : G.IsBlock B), (fam T₀ B hB).IsTree := by
    intro T₀ hT₀ B hB
    by_cases h : B = B₀
    · subst h; simp only [fam, ↓reduceDIte]; exact hT₀
    · simp only [fam, h, ↓reduceDIte]; exact hpick_tree B hB
  refine ⟨glueBlockTrees G (fam T₁), glueBlockTrees G (fam T₂),
    glueBlockTrees_le (hfam_le hT₁_le), isTree_glueBlockTrees hG (hfam_le hT₁_le) (hfam_tree hT₁),
    glueBlockTrees_le (hfam_le hT₂_le), isTree_glueBlockTrees hG (hfam_le hT₂_le) (hfam_tree hT₂),
    fun heq ↦ hne ?_, ?_, ?_, fun u v huv ↦ ?_⟩
  · have h1 := glueBlockTrees_induce_eq (hfam_le hT₁_le) hB₀
    have h2 := glueBlockTrees_induce_eq (hfam_le hT₂_le) hB₀
    simp only [fam, ↓reduceDIte] at h1 h2
    exact h1.symm.trans ((congrArg (SimpleGraph.induce B₀) heq).trans h2)
  · simpa [fam] using glueBlockTrees_induce_eq (hfam_le hT₁_le) hB₀
  · simpa [fam] using glueBlockTrees_induce_eq (hfam_le hT₂_le) hB₀
  · simp only [glueBlockTrees_adj]
    constructor <;> rintro ⟨B, hB, hu, hv, hadj⟩ <;>
      have hneB : B ≠ B₀ := fun heq ↦ huv ⟨heq ▸ hu, heq ▸ hv⟩
    · refine ⟨B, hB, hu, hv, ?_⟩
      simpa only [fam, hneB, ↓reduceDIte] using hadj
    · refine ⟨B, hB, hu, hv, ?_⟩
      simpa only [fam, hneB, ↓reduceDIte] using hadj

/-- Every block `B` with `3 ≤ B.encard` induces a graph admitting at least two distinct spanning
trees. -/
theorem IsBlock.exists_two_spanningTrees_induce {B : Set V} (hB : G.IsBlock B)
    (hcard : 3 ≤ B.encard) :
    ∃ T₁ T₂ : SimpleGraph B,
      T₁ ≤ G.induce B ∧ T₁.IsTree ∧ T₂ ≤ G.induce B ∧ T₂.IsTree ∧ T₁ ≠ T₂ := by
  classical
  have hvc : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two hcard
  have hnt : B.Nontrivial :=
    Set.one_lt_encard_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) hcard)
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  obtain ⟨T₁, hT₁_le, hT₁⟩ := hB.connected.exists_isTree_le
  have hne_bot : T₁ ≠ ⊥ := by
    intro hbot
    obtain ⟨p⟩ := hbot ▸ hT₁.connected.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    cases p with
    | nil => exact hxy rfl
    | cons hadj _ => exact absurd hadj (by simp)
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hne_bot
  have hnotBridge : ¬(G.induce B).IsBridge s(u, v) :=
    isEdgeConnected_two_iff_forall_not_isBridge.mp hvc.isEdgeConnected s(u, v)
  have hconn_del : ((G.induce B).deleteEdges {s(u, v)}).Connected :=
    hB.connected.preconnected.connected_deleteEdges_of_not_isBridge hnotBridge
  obtain ⟨T₂, hT₂_del, hT₂⟩ := hconn_del.exists_isTree_le
  refine ⟨T₁, T₂, hT₁_le, hT₁, hT₂_del.trans (deleteEdges_le _), hT₂, fun heq ↦ ?_⟩
  have hadj2 : ((G.induce B).deleteEdges {s(u, v)}).Adj u v := hT₂_del (heq ▸ huv)
  exact (deleteEdges_adj.mp hadj2).2 rfl

/-- If a connected graph `G` has a block `B` with `3 ≤ B.encard`, then `G` admits at least two
distinct spanning trees differing only inside `B`. -/
theorem Connected.exists_two_spanningTrees_differing_in_block (hG : G.Connected) {B : Set V}
    (hB : G.IsBlock B) (hcard : 3 ≤ B.encard) :
    ∃ S₁ S₂ : SimpleGraph V,
      S₁ ≤ G ∧ S₁.IsTree ∧ S₂ ≤ G ∧ S₂.IsTree ∧ S₁ ≠ S₂ ∧
        ∀ u v : V, ¬(u ∈ B ∧ v ∈ B) → (S₁.Adj u v ↔ S₂.Adj u v) := by
  obtain ⟨T₁, T₂, hT₁_le, hT₁, hT₂_le, hT₂, hne⟩ :=
    IsBlock.exists_two_spanningTrees_induce hB hcard
  obtain ⟨S₁, S₂, hS₁_le, hS₁, hS₂_le, hS₂, hSne, -, -, hdiff⟩ :=
    exists_two_spanningTrees_of_block_trees hG hB hT₁_le hT₁ hT₂_le hT₂ hne
  exact ⟨S₁, S₂, hS₁_le, hS₁, hS₂_le, hS₂, hSne, hdiff⟩

end BlockCountAndSpanningTrees

/-! ### 4. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- The complete graph `K₄ = (⊤ : SimpleGraph (Fin 4))` is a block graph. -/
private theorem isBlockGraph_top_fin_four : IsBlockGraph (⊤ : SimpleGraph (Fin 4)) :=
  isBlockGraph_completeGraph

/-- The paw graph on `Fin 4` (triangle `{0, 1, 2}` plus pendant edge `{2, 3}`) is a block
graph. -/
theorem isBlockGraph_pawGraph : IsBlockGraph pawGraph := by
  have hconn : pawGraph.Connected :=
    isTree_pawSpanningTree.connected.mono pawSpanningTree_le_pawGraph
  refine (isBlockGraph_iff_forall_isCycle_isClique hconn).mpr fun u c hc ↦ ?_
  have h3not : (3 : Fin 4) ∉ c.support := by
    intro h3
    let c' := c.rotate 3 h3
    have hc' : c'.IsCycle := hc.rotate h3
    have hadj_snd : pawGraph.Adj 3 c'.snd := c'.adj_snd hc'.not_nil
    have hadj_pen : pawGraph.Adj 3 c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm
    have hnbr : ∀ y : Fin 4, pawGraph.Adj 3 y → y = 2 := fun y hy ↦ by
      fin_cases y <;> simp_all [pawGraph_adj]
    exact hc'.snd_ne_penultimate ((hnbr _ hadj_snd).trans (hnbr _ hadj_pen).symm)
  intro x hx y hy hxy
  have hx' : x ∈ c.support := List.mem_toFinset.mp (Finset.mem_coe.mp hx)
  have hy' : y ∈ c.support := List.mem_toFinset.mp (Finset.mem_coe.mp hy)
  have hx3 : x ≠ 3 := fun h ↦ h3not (h ▸ hx')
  have hy3 : y ≠ 3 := fun h ↦ h3not (h ▸ hy')
  fin_cases x <;> fin_cases y <;> simp_all [pawGraph_adj]

/-- Negative witness: `_root_.SimpleGraph.diamondGraph` is chordal yet not a block graph. -/
theorem not_isBlockGraph_diamondGraph : ¬ IsBlockGraph diamondGraph :=
  fun h ↦ IsBlockGraph.not_exists_diamond_copy h ⟨Embedding.refl⟩

end Witnesses

end PaperLib.SimpleGraph
