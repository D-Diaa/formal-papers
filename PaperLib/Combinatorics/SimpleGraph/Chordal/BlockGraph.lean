/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Basic

import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Cactus
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Structural Theory of Finite Block Graphs: Bandelt–Mulder, Junction Trees, and Clique Counting

Develops the structural, junction-tree, clique-counting, and vertex-deletion theory for finite
block graphs (`PaperLib.SimpleGraph.IsBlockGraph`) and possibly-disconnected finite simple graphs
whose blocks are cliques (`∀ B : Set V, G.IsBlock B → G.IsClique B`) under standard Lean axioms:

1. **Bandelt–Mulder (1986) and Howorka (1979) characterizations**: a finite graph has every block
   a clique iff it is chordal and `diamondGraph`-free, iff it is chordal and has
   `cliqueOverlapDefect = 0` (yielding hereditary closure on induced subgraphs).
2. **Blocks, maximal cliques, cycles, and neighborhood cliques**: in a nonempty finite graph whose
   blocks are cliques, blocks coincide with inclusion-maximal cliques, simple cycle supports are
   cliques, and neighborhoods `G.neighborSet x ∩ S` into connected subsets `S ∌ x` form cliques
   (maximal in `G.induce S` when nontrivial).
3. **Junction trees, vertex-clique identity, and clique bounds**: every finite block graph admits
   a junction tree with singleton separators; rooting the tree gives the partition identity
   `|V| = 1 + ∑ C ∈ G.maximalCliquesFinset, (C.card - 1)` and yields `n_Q < |V|`, the
   closed-twin-free bound `|V| ≤ 2 n_Q - 1` (extended across connected components), the leaf
   inequality `n_Q + 3 ≤ |V| + |{v | G.degree v = 1}|`, existence of a degree-`1` leaf vertex in
   closed-twin-free block graphs, and maximal-clique decrement under degree-`1` deletion.

## Main declarations

- `SimpleGraph.isChordal_of_forall_isBlock_isClique`,
  `SimpleGraph.cliqueOverlapDefect_eq_zero_iff_isEmpty_diamondGraph`,
  `SimpleGraph.isEmpty_diamondGraph_of_forall_isBlock_isClique`,
  `SimpleGraph.cliqueOverlapDefect_eq_zero_of_forall_isBlock_isClique`,
  `SimpleGraph.forall_isBlock_isClique_iff_isChordal_and_cliqueOverlapDefect_eq_zero`,
  `SimpleGraph.forall_isBlock_isClique_iff_isChordal_and_isEmpty_diamondGraph`,
  `SimpleGraph.isBlockGraph_iff_connected_and_isChordal_and_isEmpty_diamondGraph`,
  `SimpleGraph.isBlockGraph_iff_connected_and_isChordal_and_cliqueOverlapDefect_eq_zero`,
  `SimpleGraph.forall_isBlock_isClique_induce`,
  `SimpleGraph.IsBlockGraph.induce_of_connected`
- `SimpleGraph.isBlock_iff_maximal_isClique_of_forall_isBlock_isClique`,
  `SimpleGraph.isClique_support_of_isCycle_of_forall_isBlock_isClique`,
  `SimpleGraph.isClique_neighborSet_inter_of_connected`,
  `SimpleGraph.maximal_isClique_neighborSet_inter_of_connected`
- `SimpleGraph.exists_isJunctionTree_hasSingletonSeparators_of_isBlockGraph`,
  `SimpleGraph.card_eq_one_add_sum_maximalCliquesFinset_sub_one`,
  `SimpleGraph.IsBlockGraph.card_maximalCliquesFinset_lt_card`,
  `SimpleGraph.card_maximalCliquesFinset_lt_card_of_forall_isBlock_isClique`,
  `SimpleGraph.card_le_two_mul_card_maximalCliquesFinset_sub_one_of_isClosedTwinFree`,
  `SimpleGraph.card_maximalCliquesFinset_add_three_le_card_add_degree_one`,
  `SimpleGraph.IsBlockGraph.exists_degree_eq_one_of_isClosedTwinFree`,
  `SimpleGraph.card_maximalCliquesFinset_induce_compl_singleton_of_degree_eq_one`
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph
open Set

private lemma isClique_finset_pair {V : Type*} {G : SimpleGraph V} [DecidableEq V] {u v : V}
    (huv : G.Adj u v) : G.IsClique (({u, v} : Finset V) : Set V) := by
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [(hab rfl).elim, huv, huv.symm, (hab rfl).elim]

private lemma isClique_finset_triple {V : Type*} {G : SimpleGraph V} [DecidableEq V] {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.IsClique (({a, b, c} : Finset V) : Set V) := by
  intro u hu v hv huv
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  exacts [(huv rfl).elim, hab, hac, hab.symm, (huv rfl).elim, hbc, hac.symm, hbc.symm,
    (huv rfl).elim]

section Characterizations

variable {V : Type*} {G : SimpleGraph V}

/-! ### Bandelt–Mulder and Howorka characterizations -/

/-- Every simple graph whose blocks are cliques is chordal (even if disconnected). -/
theorem isChordal_of_forall_isBlock_isClique
    (h : ∀ B : Set V, G.IsBlock B → G.IsClique B) : G.IsChordal := by
  intro u c hc hlen hcl
  obtain ⟨B, hB, hSB⟩ := Walk.IsCycle.exists_isBlock_superset_support hc
  have hclB : G.IsClique B := h B hB
  obtain ⟨hne, hnotMem⟩ := isCycle_getVert_zero_two_notMem_edges hc hlen
  have hadj : G.Adj u (c.getVert 2) :=
    hclB (hSB c.start_mem_support) (hSB (c.getVert_mem_support 2)) hne
  exact hnotMem (hcl.mem_edges c.start_mem_support (c.getVert_mem_support 2) hadj)

private def embedDiamondOfFour {x a b y : V}
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hab : G.Adj a b)
    (hay : G.Adj a y) (hby : G.Adj b y) (hnxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    diamondGraph ↪g G where
  toFun
    | 0 => x
    | 1 => a
    | 2 => b
    | 3 => y
  inj' u v huv := by
    fin_cases u <;> fin_cases v <;> simp only at huv ⊢
    all_goals first
      | exact (hnxy huv).elim | exact (hnxy huv.symm).elim
      | exact (hxa.ne huv).elim | exact (hxb.ne huv).elim
      | exact (hab.ne huv).elim | exact (hay.ne huv).elim | exact (hby.ne huv).elim
      | exact (hxa.ne' huv).elim | exact (hxb.ne' huv).elim
      | exact (hab.ne' huv).elim | exact (hay.ne' huv).elim | exact (hby.ne' huv).elim
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> dsimp <;> first
      | exact iff_of_false (fun h ↦ h.ne rfl) (by decide)
      | exact iff_of_false hnadj (by decide)
      | exact iff_of_false (fun h ↦ hnadj h.symm) (by decide)
      | exact iff_of_true hxa (by decide)
      | exact iff_of_true hxb (by decide)
      | exact iff_of_true hab (by decide)
      | exact iff_of_true hay (by decide)
      | exact iff_of_true hby (by decide)
      | exact iff_of_true hxa.symm (by decide)
      | exact iff_of_true hxb.symm (by decide)
      | exact iff_of_true hab.symm (by decide)
      | exact iff_of_true hay.symm (by decide)
      | exact iff_of_true hby.symm (by decide)

private def diamondCycle : diamondGraph.Walk (0 : Fin 4) 0 :=
  Walk.cons (v := (1 : Fin 4)) (by decide)
    (Walk.cons (v := (3 : Fin 4)) (by decide)
      (Walk.cons (v := (2 : Fin 4)) (by decide)
        (Walk.cons (v := (0 : Fin 4)) (by decide) .nil)))

private lemma isCycle_diamondCycle : diamondCycle.IsCycle := by
  rw [Walk.isCycle_def]
  exact ⟨⟨by decide⟩, by simp [diamondCycle], by decide⟩

/-- A simple graph whose blocks are cliques contains no induced `diamondGraph`. -/
theorem isEmpty_diamondGraph_of_forall_isBlock_isClique
    (h : ∀ B : Set V, G.IsBlock B → G.IsClique B) : IsEmpty (diamondGraph ↪g G) := by
  refine ⟨fun f ↦ ?_⟩
  have hc : (diamondCycle.map f.toHom).IsCycle := isCycle_diamondCycle.map f.injective
  obtain ⟨B, hB, hSB⟩ := Walk.IsCycle.exists_isBlock_superset_support hc
  have h0B : f 0 ∈ B := hSB (by simp [diamondCycle])
  have h3B : f 3 ∈ B := hSB (by simp [diamondCycle])
  have hadj : G.Adj (f 0) (f 3) :=
    (h B hB) h0B h3B (f.injective.ne (by decide : (0 : Fin 4) ≠ 3))
  exact not_adj_diamondGraph_zero_three (f.map_adj_iff.mp hadj)

/-- For any finite simple graph `G`, `G.cliqueOverlapDefect = 0` iff `G` has no induced
`diamondGraph`. -/
theorem cliqueOverlapDefect_eq_zero_iff_isEmpty_diamondGraph [Fintype V] :
    G.cliqueOverlapDefect = 0 ↔ IsEmpty (diamondGraph ↪g G) := by
  classical
  constructor
  · intro hdef
    rw [cliqueOverlapDefect_eq_zero_iff_subsingleton] at hdef
    refine ⟨fun f ↦ ?_⟩
    have hcl₁ : G.IsClique (({f 0, f 1, f 2} : Finset V) : Set V) :=
      isClique_finset_triple (f.map_adj_iff.mpr (by decide)) (f.map_adj_iff.mpr (by decide))
        (f.map_adj_iff.mpr (by decide))
    have hcl₂ : G.IsClique (({f 1, f 2, f 3} : Finset V) : Set V) :=
      isClique_finset_triple (f.map_adj_iff.mpr (by decide)) (f.map_adj_iff.mpr (by decide))
        (f.map_adj_iff.mpr (by decide))
    obtain ⟨C₁, hC₁, hsub₁⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl₁
    obtain ⟨C₂, hC₂, hsub₂⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl₂
    have hne : C₁ ≠ C₂ := fun heq ↦ by
      have h0 : f 0 ∈ C₁ := hsub₁ (by simp)
      have h3 : f 3 ∈ C₁ := heq ▸ hsub₂ (by simp)
      have hadj : G.Adj (f 0) (f 3) :=
        (G.isClique_of_mem_maximalCliquesFinset hC₁) h0 h3 (f.injective.ne (by decide))
      exact not_adj_diamondGraph_zero_three (f.map_adj_iff.mp hadj)
    have hsub := hdef C₁ hC₁ C₂ hC₂ hne
    have h1 : f 1 ∈ (C₁ : Set V) ∩ C₂ := ⟨hsub₁ (by simp), hsub₂ (by simp)⟩
    have h2 : f 2 ∈ (C₁ : Set V) ∩ C₂ := ⟨hsub₁ (by simp), hsub₂ (by simp)⟩
    exact f.injective.ne (by decide : (1 : Fin 4) ≠ 2) (hsub h1 h2)
  · intro hempty
    rw [cliqueOverlapDefect_eq_zero_iff_subsingleton]
    intro C₁ hC₁ C₂ hC₂ hne a ha b hb
    by_contra hab
    have hnot_sub : ¬ (C₁ ⊆ C₂) := fun hsub ↦ by
      have hm₁ := G.maximal_isClique_of_mem_maximalCliquesFinset hC₁
      have hm₂ := G.maximal_isClique_of_mem_maximalCliquesFinset hC₂
      exact hne (Finset.coe_injective (hm₁.eq_of_le hm₂.prop (Finset.coe_subset.mpr hsub)))
    obtain ⟨x, hx₁, hx₂⟩ := Finset.not_subset.mp hnot_sub
    have hm₂ := maximal_isClique_iff_forall_notMem_exists_not_adj.mp
      (G.maximal_isClique_of_mem_maximalCliquesFinset hC₂)
    obtain ⟨y, hy₂, hnxy⟩ := hm₂.2 x (by simpa using hx₂)
    have hcl₁ := G.isClique_of_mem_maximalCliquesFinset hC₁
    have hcl₂ := G.isClique_of_mem_maximalCliquesFinset hC₂
    have hy₁ : y ∉ (C₁ : Set V) := fun hy₁ ↦ by
      rcases eq_or_ne x y with rfl | hxy
      · exact hx₂ hy₂
      · exact hnxy (hcl₁ hx₁ hy₁ hxy)
    have hxa_ne : x ≠ a := fun h ↦ hx₂ (h ▸ ha.2)
    have hxb_ne : x ≠ b := fun h ↦ hx₂ (h ▸ hb.2)
    have hay_ne : a ≠ y := fun h ↦ hy₁ (h ▸ ha.1)
    have hby_ne : b ≠ y := fun h ↦ hy₁ (h ▸ hb.1)
    have hxy_ne : x ≠ y := fun h ↦ hy₁ (h ▸ hx₁)
    exact hempty.false (embedDiamondOfFour (hcl₁ hx₁ ha.1 hxa_ne) (hcl₁ hx₁ hb.1 hxb_ne)
      (hcl₁ ha.1 hb.1 hab) (hcl₂ ha.2 hy₂ hay_ne) (hcl₂ hb.2 hy₂ hby_ne) hxy_ne hnxy)

/-- Every finite simple graph whose blocks are cliques has `cliqueOverlapDefect = 0`. -/
theorem cliqueOverlapDefect_eq_zero_of_forall_isBlock_isClique [Fintype V]
    (h : ∀ B : Set V, G.IsBlock B → G.IsClique B) : G.cliqueOverlapDefect = 0 :=
  cliqueOverlapDefect_eq_zero_iff_isEmpty_diamondGraph.mpr
    (isEmpty_diamondGraph_of_forall_isBlock_isClique h)

private lemma exists_adj_mem_notMem_walk {W : Type*} {H : SimpleGraph W} {S : Set W}
    {a b : W} (p : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x y : W, H.Adj x y ∧ x ∈ S ∧ y ∉ S ∧ x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj q ih =>
    by_cases hv : v ∈ S
    · obtain ⟨x, y, hxy, hxS, hyS, hxp, hyp⟩ := ih hv hb
      exact ⟨x, y, hxy, hxS, hyS, List.mem_cons_of_mem _ hxp, List.mem_cons_of_mem _ hyp⟩
    · exact ⟨u, v, hadj, ha, hv, Walk.start_mem_support _,
        List.mem_cons_of_mem _ q.start_mem_support⟩

private lemma eq_of_adj_sector_notMem {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {i j x y : I} (hij : T.Adj i j) (hxy : T.Adj x y)
    (hx : x ∈ hT.sector i j) (hy : y ∉ hT.sector i j) : x = j ∧ y = i := by
  have hchild_ij : hT.IsChild i i j := ⟨hij, hT.isAncestor_root i j⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := i)).mp hxy with hchild | hpar
  · exact (hy (hT.isAncestor_trans hx hchild.isAncestor)).elim
  · have hxi : x ≠ i := fun heq ↦ hT.notMem_sector_of_isChild hchild_ij (heq ▸ hx)
    have hparent : hT.treeParent i x = y := hT.isAncestor_treeParent_of_isChild hpar
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxi).mp hx with rfl | hanc
    · exact ⟨rfl, hpar.unique_parent hchild_ij⟩
    · exact (hy (hparent ▸ hanc)).elim

private lemma induce_cliqueOverlapDefect_eq_zero [Fintype V] (hdef : G.cliqueOverlapDefect = 0)
    (S : Set V) [Fintype S] : (G.induce S).cliqueOverlapDefect = 0 := by
  classical
  rw [cliqueOverlapDefect_eq_zero_iff_subsingleton] at hdef ⊢
  intro C₁ hC₁ C₂ hC₂ hne
  let S₁ : Finset V := C₁.map ⟨Subtype.val, Subtype.val_injective⟩
  let S₂ : Finset V := C₂.map ⟨Subtype.val, Subtype.val_injective⟩
  have hcl₁ : G.IsClique (S₁ : Set V) := by
    simpa [S₁, isClique_induce_iff] using (G.induce S).isClique_of_mem_maximalCliquesFinset hC₁
  have hcl₂ : G.IsClique (S₂ : Set V) := by
    simpa [S₂, isClique_induce_iff] using (G.induce S).isClique_of_mem_maximalCliquesFinset hC₂
  obtain ⟨D₁, hD₁, hSD₁⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl₁
  obtain ⟨D₂, hD₂, hSD₂⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl₂
  have hDne : D₁ ≠ D₂ := fun heq ↦ by
    subst heq
    let K : Set S := Subtype.val ⁻¹' (D₁ : Set V)
    have hKcl : (G.induce S).IsClique K := by
      rw [isClique_induce_iff]
      exact Set.Pairwise.mono (Set.image_preimage_subset _ _)
        (G.isClique_of_mem_maximalCliquesFinset hD₁)
    have hCK₁ : (C₁ : Set S) ⊆ K := fun x hx ↦ hSD₁ (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    have hCK₂ : (C₂ : Set S) ⊆ K := fun x hx ↦ hSD₂ (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    have hm₁ := (G.induce S).maximal_isClique_of_mem_maximalCliquesFinset hC₁
    have hm₂ := (G.induce S).maximal_isClique_of_mem_maximalCliquesFinset hC₂
    exact hne (Finset.coe_injective
      ((hm₁.eq_of_le hKcl hCK₁).trans (hm₂.eq_of_le hKcl hCK₂).symm))
  have hDsub := hdef D₁ hD₁ D₂ hD₂ hDne
  intro a ha b hb
  apply Subtype.ext
  exact hDsub ⟨hSD₁ (Finset.mem_map.mpr ⟨a, ha.1, rfl⟩), hSD₂ (Finset.mem_map.mpr ⟨a, ha.2, rfl⟩)⟩
    ⟨hSD₁ (Finset.mem_map.mpr ⟨b, hb.1, rfl⟩), hSD₂ (Finset.mem_map.mpr ⟨b, hb.2, rfl⟩)⟩

/-- **Bandelt–Mulder (1986) / Howorka (1979) characterization (clique-overlap form)**: a finite
simple graph has every block a clique iff it is chordal and `cliqueOverlapDefect = 0`. -/
theorem forall_isBlock_isClique_iff_isChordal_and_cliqueOverlapDefect_eq_zero [Fintype V] :
    (∀ B : Set V, G.IsBlock B → G.IsClique B) ↔
      G.IsChordal ∧ G.cliqueOverlapDefect = 0 := by
  refine ⟨fun h ↦ ⟨isChordal_of_forall_isBlock_isClique h,
    cliqueOverlapDefect_eq_zero_of_forall_isBlock_isClique h⟩, fun ⟨hch, hdef⟩ B hB ↦ ?_⟩
  classical
  by_contra hnot_cl
  let H : SimpleGraph B := G.induce B
  have hHch : H.IsChordal := hch.induce B
  have hHdef : H.cliqueOverlapDefect = 0 := induce_cliqueOverlapDefect_eq_zero hdef B
  obtain ⟨T, hJT⟩ := hHch.exists_isJunctionTree_on_maximalCliques
  have hsing : HasSingletonSeparators T (fun C ↦ (C.1 : Set B)) :=
    hJT.hasSingletonSeparators_of_connected_of_cliqueOverlapDefect_eq_zero hB.connected hHdef
  obtain ⟨v₀, hv₀⟩ := hB.nonempty
  obtain ⟨C₀, hC₀, -⟩ := H.exists_mem_maximalCliquesFinset_of_isClique
    (S := {⟨v₀, hv₀⟩}) (by simp)
  have hnot_univ : ¬ H.IsClique Set.univ := fun huniv ↦ hnot_cl fun x hx y hy hxy ↦
    induce_adj.mp (huniv (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ ⟨y, hy⟩)
      fun heq ↦ hxy (congrArg Subtype.val heq))
  have hhex : ∃ C₁ : {C : Finset B // C ∈ H.maximalCliquesFinset}, C₁ ≠ ⟨C₀, hC₀⟩ := by
    by_contra hall
    push Not at hall
    have huniv : H.IsClique Set.univ := fun x _ y _ hxy ↦ by
      obtain ⟨Cx, hCx, hxCx⟩ := H.exists_mem_maximalCliquesFinset_of_isClique (S := {x}) (by simp)
      obtain ⟨Cy, hCy, hyCy⟩ := H.exists_mem_maximalCliquesFinset_of_isClique (S := {y}) (by simp)
      have hCx_eq : Cx = C₀ := congrArg Subtype.val (hall ⟨Cx, hCx⟩)
      have hCy_eq : Cy = C₀ := congrArg Subtype.val (hall ⟨Cy, hCy⟩)
      exact (H.isClique_of_mem_maximalCliquesFinset hC₀)
        (hCx_eq ▸ Finset.singleton_subset_iff.mp hxCx)
        (hCy_eq ▸ Finset.singleton_subset_iff.mp hyCy) hxy
    exact hnot_univ huniv
  obtain ⟨i, hi_ne⟩ := hhex
  obtain ⟨p⟩ := hJT.isTree.connected i ⟨C₀, hC₀⟩
  let j : {C : Finset B // C ∈ H.maximalCliquesFinset} := p.snd
  have hij : T.Adj i j := p.adj_snd (Walk.not_nil_of_ne hi_ne)
  obtain ⟨v, hv_mem, hv_uniq⟩ := hsing hij
  have ha_ex : ((i.1 : Set B) \ j.1).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
    have hij_eq := (hJT.bag_maximal_isClique i).eq_of_le (hJT.bag_isClique j) hem
    exact hij.ne (hJT.bag_injective hij_eq)
  have hb_ex : ((j.1 : Set B) \ i.1).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
    have hji_eq := (hJT.bag_maximal_isClique j).eq_of_le (hJT.bag_isClique i) hem
    exact hij.ne (hJT.bag_injective hji_eq.symm)
  obtain ⟨a, ha_i, ha_nj⟩ := ha_ex
  obtain ⟨b, hb_j, hb_ni⟩ := hb_ex
  have hav : a ≠ v := fun h ↦ ha_nj (h ▸ hv_mem.2)
  have hbv : b ≠ v := fun h ↦ hb_ni (h ▸ hv_mem.1)
  have hcut : H.IsCutVertex v := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨a, b, hav, hbv, hB.connected a b, fun q ↦ ?_⟩
    let A := hJT.isTree.sector i j
    let U : Set B := ⋃ t ∈ A, (t.1 : Set B)
    have hbU : b ∈ U := Set.mem_biUnion (hJT.isTree.self_mem_sector i j) hb_j
    have haU : a ∉ U := fun haU ↦ by
      obtain ⟨t, htA, hat⟩ := Set.mem_iUnion₂.mp haU
      have hj_supp : j ∈ (hJT.isTree.uniquePath i t).support :=
        (hJT.isTree.isAncestor_def i j t).mp htA
      have haj := hJT.isTreeDecomposition.inter_subset_of_mem_path
        (hJT.isTree.uniquePath_isPath i t) hj_supp ⟨ha_i, hat⟩
      exact ha_nj haj
    obtain ⟨x, y, hxy, hxU, hynU, hxsupp, -⟩ := exists_adj_mem_notMem_walk q.reverse hbU haU
    obtain ⟨t, hxt, hyt⟩ := hJT.isTreeDecomposition.exists_bag_of_adj hxy
    have ht_nA : t ∉ A := fun htA ↦ hynU (Set.mem_biUnion htA hyt)
    obtain ⟨t', ht'A, hxt'⟩ := Set.mem_iUnion₂.mp hxU
    obtain ⟨u₁, u₂, hadj, hu₁A, hu₂nA, hu₁p, hu₂p⟩ :=
      exists_adj_mem_notMem_walk (hJT.isTree.uniquePath t' t) ht'A ht_nA
    obtain ⟨hu₁_eq, hu₂_eq⟩ := eq_of_adj_sector_notMem hJT.isTree hij hadj hu₁A hu₂nA
    rw [hu₁_eq] at hu₁p
    rw [hu₂_eq] at hu₂p
    have hpath := hJT.isTree.uniquePath_isPath t' t
    have hxj : x ∈ (j.1 : Set B) :=
      hJT.isTreeDecomposition.inter_subset_of_mem_path hpath hu₁p ⟨hxt', hxt⟩
    have hxi : x ∈ (i.1 : Set B) :=
      hJT.isTreeDecomposition.inter_subset_of_mem_path hpath hu₂p ⟨hxt', hxt⟩
    have hxv : x = v := hv_uniq x ⟨hxi, hxj⟩
    rw [← hxv]
    exact List.mem_reverse.mp (Walk.support_reverse q ▸ hxsupp)
  exact hB.not_isCutVertex v hcut

/-- **Bandelt–Mulder (1986) / Howorka (1979) characterization (diamond-free form)**: a finite
simple graph has every block a clique iff it is chordal and contains no induced `diamondGraph`. -/
theorem forall_isBlock_isClique_iff_isChordal_and_isEmpty_diamondGraph [Finite V] :
    (∀ B : Set V, G.IsBlock B → G.IsClique B) ↔
      G.IsChordal ∧ IsEmpty (diamondGraph ↪g G) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [forall_isBlock_isClique_iff_isChordal_and_cliqueOverlapDefect_eq_zero,
    cliqueOverlapDefect_eq_zero_iff_isEmpty_diamondGraph]

/-- A finite simple graph is a block graph iff it is connected, chordal, and
`diamondGraph`-free. -/
theorem isBlockGraph_iff_connected_and_isChordal_and_isEmpty_diamondGraph [Finite V] :
    IsBlockGraph G ↔ G.Connected ∧ G.IsChordal ∧ IsEmpty (diamondGraph ↪g G) := by
  rw [isBlockGraph_iff, forall_isBlock_isClique_iff_isChordal_and_isEmpty_diamondGraph]

/-- A finite simple graph is a block graph iff it is connected, chordal, and has
`cliqueOverlapDefect = 0`. -/
theorem isBlockGraph_iff_connected_and_isChordal_and_cliqueOverlapDefect_eq_zero [Fintype V] :
    IsBlockGraph G ↔ G.Connected ∧ G.IsChordal ∧ G.cliqueOverlapDefect = 0 := by
  rw [isBlockGraph_iff, forall_isBlock_isClique_iff_isChordal_and_cliqueOverlapDefect_eq_zero]

/-- Hereditary closure: every induced subgraph of a finite graph whose blocks are cliques also has
every block a clique. -/
theorem forall_isBlock_isClique_induce [Finite V]
    (h : ∀ B : Set V, G.IsBlock B → G.IsClique B) (S : Set V) :
    ∀ B : Set S, (G.induce S).IsBlock B → (G.induce S).IsClique B := by
  rw [forall_isBlock_isClique_iff_isChordal_and_isEmpty_diamondGraph] at h ⊢
  exact ⟨h.1.induce S, ⟨fun f ↦ h.2.false ((Embedding.induce S).comp f)⟩⟩

/-- Any connected induced subgraph of a finite block graph is a block graph. -/
theorem IsBlockGraph.induce_of_connected [Finite V] (hG : IsBlockGraph G) {S : Set V}
    (hS : (G.induce S).Connected) : IsBlockGraph (G.induce S) :=
  ⟨hS, forall_isBlock_isClique_induce hG.2 S⟩

end Characterizations

section BlocksAndNeighborhoods

variable {V : Type*} {G : SimpleGraph V}

/-! ### Blocks vs maximal cliques, cycles, and neighborhood cliques -/

private lemma isClique_connected_and_not_isCutVertex {K : Set V}
    (hne : K.Nonempty) (hcl : G.IsClique K) :
    (G.induce K).Connected ∧ ∀ v : K, ¬ (G.induce K).IsCutVertex v := by
  obtain ⟨k₀, hk₀⟩ := hne
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨k₀, hk₀⟩⟩⟩, fun v hv ↦ ?_⟩
  · by_cases hab : a = b
    · exact hab ▸ .refl _
    · exact Adj.reachable (hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab))
  · rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
    obtain ⟨a, b, hav, hbv, -, hall⟩ := hv
    by_cases hab : a = b
    · subst hab
      have hnil := hall .nil
      rw [Walk.support_nil, List.mem_singleton] at hnil
      exact hav hnil.symm
    · have hadj : (G.induce K).Adj a b := hcl a.2 b.2 (Subtype.coe_ne_coe.mpr hab)
      have hmem := hall (Walk.cons hadj .nil)
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      exact hmem.elim hav.symm hbv.symm

private lemma nonempty_of_maximal_isClique [Nonempty V] {C : Set V}
    (hC : Maximal G.IsClique C) : C.Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_contra hem
  rw [Set.not_nonempty_iff_eq_empty] at hem
  subst hem
  exact hC.le_of_ge (isClique_singleton v₀) (Set.empty_subset _) (Set.mem_singleton v₀)

/-- In a nonempty simple graph whose blocks are cliques, the blocks are precisely the
inclusion-maximal cliques. -/
theorem isBlock_iff_maximal_isClique_of_forall_isBlock_isClique [Nonempty V]
    (h : ∀ B : Set V, G.IsBlock B → G.IsClique B) {C : Set V} :
    G.IsBlock C ↔ Maximal G.IsClique C := by
  constructor
  · intro hC
    refine ⟨h C hC, fun K hK hCK ↦ ?_⟩
    obtain ⟨hcK, hnocut⟩ := isClique_connected_and_not_isCutVertex (hC.nonempty.mono hCK) hK
    exact (hC.eq_of_subset hcK hnocut hCK).symm.subset
  · intro hC
    obtain ⟨hcC, hnocut⟩ :=
      isClique_connected_and_not_isCutVertex (nonempty_of_maximal_isClique hC) hC.prop
    obtain ⟨B, hB, hCB⟩ := exists_isBlock_superset hcC hnocut
    exact (Set.Subset.antisymm hCB (hC.le_of_ge (h B hB) hCB)) ▸ hB

/-- In any simple graph whose blocks are cliques, the vertex support of every simple cycle is a
clique. -/
theorem isClique_support_of_isCycle_of_forall_isBlock_isClique
    (h : ∀ B : Set V, G.IsBlock B → G.IsClique B) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    G.IsClique {x | x ∈ c.support} := by
  obtain ⟨B, hB, hSB⟩ := Walk.IsCycle.exists_isBlock_superset_support hc
  exact Set.Pairwise.mono hSB (h B hB)

private lemma Walk.IsPath.isCycle_cons_concat {a b x : V} {p : G.Walk a b} (hp : p.IsPath)
    (hne : a ≠ b) (hxa : G.Adj x a) (hbx : G.Adj b x) (hx : x ∉ p.support) :
    (Walk.cons hxa (p.concat hbx)).IsCycle := by
  rw [Walk.isCycle_def]
  have hn_xa : s(x, a) ∉ p.edges := fun hm ↦
    hx (Walk.fst_mem_support_of_mem_edges p hm)
  have hn_bx : s(b, x) ∉ p.edges := fun hm ↦
    hx (Walk.snd_mem_support_of_mem_edges p hm)
  have hne_sym : s(x, a) ≠ s(b, x) := fun heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨hxb', _⟩ | ⟨_, hab'⟩
    · exact hx (hxb' ▸ p.end_mem_support)
    · exact hne hab'
  have he_nodup : (Walk.cons hxa (p.concat hbx)).edges.Nodup := by
    rw [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.nodup_cons,
      List.mem_append, List.mem_singleton]
    refine ⟨not_or.mpr ⟨hn_xa, hne_sym⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨hp.isTrail.edges_nodup, List.nodup_singleton _, fun e he e' he' ↦ ?_⟩
    rw [List.mem_singleton] at he'
    subst he'
    intro heq
    exact hn_bx (heq ▸ he)
  have hs_nodup : (Walk.cons hxa (p.concat hbx)).support.tail.Nodup := by
    rw [Walk.support_cons, List.tail_cons, Walk.support_concat, List.nodup_append]
    refine ⟨hp.support_nodup, List.nodup_singleton _, fun z hz w hw heq ↦ ?_⟩
    rw [List.mem_singleton] at hw
    subst heq hw
    exact hx hz
  exact ⟨⟨he_nodup⟩, by simp, hs_nodup⟩

/-- In any simple graph whose blocks are cliques, if `S` induces a connected subgraph and `x ∉ S`,
then `G.neighborSet x ∩ S` is a clique in `G`. -/
theorem isClique_neighborSet_inter_of_connected
    (h : ∀ B : Set V, G.IsBlock B → G.IsClique B) {S : Set V}
    (hS : (G.induce S).Connected) {x : V} (hx : x ∉ S) :
    G.IsClique (G.neighborSet x ∩ S) := by
  intro a ha b hb hab
  have ha_adj : G.Adj x a := ha.1
  have ha_S : a ∈ S := ha.2
  have hb_adj : G.Adj x b := hb.1
  have hb_S : b ∈ S := hb.2
  obtain ⟨p, hp⟩ := hS.exists_isPath ⟨a, ha_S⟩ ⟨b, hb_S⟩
  let f := (Embedding.induce (G := G) S).toHom
  let q := p.map f
  have hq : q.IsPath := hp.map Subtype.coe_injective
  have hxq : x ∉ q.support := fun hmem ↦ by
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨y, -, hy⟩ := hmem
    exact hx (hy ▸ y.2)
  have hqa : G.Adj x (f ⟨a, ha_S⟩) := ha_adj
  have hqb : G.Adj (f ⟨b, hb_S⟩) x := hb_adj.symm
  have hqne : f ⟨a, ha_S⟩ ≠ f ⟨b, hb_S⟩ := hab
  let c := Walk.cons hqa (q.concat hqb)
  have hc : c.IsCycle := hq.isCycle_cons_concat hqne hqa hqb hxq
  have hcl := isClique_support_of_isCycle_of_forall_isBlock_isClique h hc
  have ha_supp : a ∈ c.support := by
    dsimp only [c]
    rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (show a ∈ q.support from q.start_mem_support))
  have hb_supp : b ∈ c.support := by
    dsimp only [c]
    rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (show b ∈ q.support from q.end_mem_support))
  exact hcl ha_supp hb_supp hab

/-- Under the hypotheses of `isClique_neighborSet_inter_of_connected`, if `G.neighborSet x ∩ S` is
nontrivial, then it is an inclusion-maximal clique of `G.induce S`. -/
theorem maximal_isClique_neighborSet_inter_of_connected
    (h : ∀ B : Set V, G.IsBlock B → G.IsClique B) {S : Set V}
    (hS : (G.induce S).Connected) {x : V} (hx : x ∉ S)
    (hnt : (G.neighborSet x ∩ S).Nontrivial) :
    Maximal (G.induce S).IsClique (Subtype.val ⁻¹' (G.neighborSet x ∩ S)) := by
  rw [maximal_isClique_iff_forall_notMem_exists_not_adj]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · rw [isClique_induce_iff]
    exact Set.Pairwise.mono (Set.image_preimage_subset _ _)
      (isClique_neighborSet_inter_of_connected h hS hx)
  · by_contra! hall
    obtain ⟨a, ha, b, hb, hab⟩ := hnt
    have hca : (G.induce S).Adj c ⟨a, ha.2⟩ := hall ⟨a, ha.2⟩ ha
    have hcb : (G.induce S).Adj c ⟨b, hb.2⟩ := hall ⟨b, hb.2⟩ hb
    have hcl := isClique_neighborSet_inter_of_connected h hS hx
    have hnxc : ¬ G.Adj x c.1 := fun hadj ↦ hc ⟨hadj, c.2⟩
    have hxc_ne : x ≠ c.1 := fun heq ↦ hx (heq ▸ c.2)
    exact (isEmpty_diamondGraph_of_forall_isBlock_isClique h).false
      (embedDiamondOfFour ha.1 hb.1 (hcl ha hb hab) (induce_adj.mp hca).symm
        (induce_adj.mp hcb).symm hxc_ne hnxc)

end BlocksAndNeighborhoods

section JunctionTreeCounting

variable {V : Type*} {G : SimpleGraph V}

/-! ### Junction trees, clique counting, and vertex deletion -/

private lemma nonempty_maximalCliquesFinset [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.maximalCliquesFinset.Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨C, hC, -⟩ := G.exists_mem_maximalCliquesFinset_of_isClique (S := {v₀}) (by simp)
  exact ⟨C, hC⟩

private lemma nonempty_of_mem_maximalCliquesFinset [Fintype V] [Nonempty V] {C : Finset V}
    (hC : C ∈ G.maximalCliquesFinset) : C.Nonempty := by
  by_contra hem
  rw [Finset.not_nonempty_iff_eq_empty] at hem
  subst hem
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hmax := G.maximal_isClique_of_mem_maximalCliquesFinset hC
  have := hmax.le_of_ge (isClique_singleton v₀) (by simp) (Set.mem_singleton v₀)
  simp at this

private lemma two_le_card_of_mem_maximalCliquesFinset_of_connected [Fintype V]
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) {C : Finset V}
    (hC : C ∈ G.maximalCliquesFinset) : 2 ≤ C.card := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hvC⟩ := nonempty_of_mem_maximalCliquesFinset hC
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := hconn.preconnected.exists_adj_of_nontrivial v
  by_contra hlt
  have hC_card : C.card = 1 := by
    have := Finset.card_pos.mpr ⟨v, hvC⟩
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hC_card
  subst hu
  have hv_eq : v = u := Finset.mem_singleton.mp hvC
  subst hv_eq
  have hcl : G.IsClique (({v, w} : Finset V) : Set V) := isClique_finset_pair hvw
  have hmax := G.maximal_isClique_of_mem_maximalCliquesFinset hC
  have hwC := hmax.le_of_ge hcl (by simp) (by simp : w ∈ (({v, w} : Finset V) : Set V))
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hwC
  exact hvw.ne' hwC

/-- Every finite block graph admits a junction tree on its maximal cliques with singleton
separators. -/
theorem exists_isJunctionTree_hasSingletonSeparators_of_isBlockGraph [Fintype V]
    (hG : IsBlockGraph G) :
    ∃ T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset},
      G.IsJunctionTree T (fun C ↦ (C.1 : Set V)) ∧
        HasSingletonSeparators T (fun C ↦ (C.1 : Set V)) := by
  obtain ⟨T, hJT⟩ := hG.isChordal.exists_isJunctionTree_on_maximalCliques
  exact ⟨T, hJT, hJT.hasSingletonSeparators_of_connected_of_cliqueOverlapDefect_eq_zero
    hG.connected (cliqueOverlapDefect_eq_zero_of_forall_isBlock_isClique hG.2)⟩

private lemma eq_of_adj_sector_target_notMem {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {r i x y : I} (hi : i ≠ r) (hxy : T.Adj x y)
    (hx : x ∈ hT.sector r i) (hy : y ∉ hT.sector r i) :
    x = i ∧ y = hT.treeParent r i := by
  have hx' : hT.IsAncestor r i x := (hT.mem_sector_iff).mp hx
  have hxr : x ≠ r := fun heq ↦ hi ((hT.isAncestor_root_iff (o := r)).mp (heq ▸ hx'))
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hxy with hchild | hpar
  · exact (hy (hT.isAncestor_trans hx hchild.isAncestor)).elim
  · have hparent : hT.treeParent r x = y := hT.isAncestor_treeParent_of_isChild hpar
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hx' with rfl | hanc
    · exact ⟨rfl, hparent.symm⟩
    · exact (hy (hparent ▸ hanc)).elim

/-- **Block-graph vertex-clique identity**: in any nonempty finite block graph,
`Fintype.card V = 1 + ∑ C ∈ G.maximalCliquesFinset, (C.card - 1)`. -/
theorem card_eq_one_add_sum_maximalCliquesFinset_sub_one [Fintype V] [Nonempty V]
    (hG : IsBlockGraph G) :
    Fintype.card V = 1 + ∑ C ∈ G.maximalCliquesFinset, (C.card - 1) := by
  classical
  obtain ⟨T, hJT, hsing⟩ := exists_isJunctionTree_hasSingletonSeparators_of_isBlockGraph hG
  let I := {C : Finset V // C ∈ G.maximalCliquesFinset}
  obtain ⟨C₀, hC₀⟩ := nonempty_maximalCliquesFinset G
  let r : I := ⟨C₀, hC₀⟩
  let sep (i : I) (hi : i ≠ r) : V := Classical.choose (hsing (hJT.isTree.adj_treeParent hi))
  have hsep_mem (i : I) (hi : i ≠ r) :
      sep i hi ∈ (hJT.isTree.treeParent r i).1 ∧ sep i hi ∈ i.1 :=
    (Classical.choose_spec (hsing (hJT.isTree.adj_treeParent hi))).1
  have hsep_uniq (i : I) (hi : i ≠ r) (v : V)
      (hvp : v ∈ (hJT.isTree.treeParent r i).1) (hvi : v ∈ i.1) : v = sep i hi :=
    (Classical.choose_spec (hsing (hJT.isTree.adj_treeParent hi))).2 v ⟨hvp, hvi⟩
  let rem (i : I) : Finset V := if hi : i = r then i.1 else i.1.erase (sep i hi)
  have hcover : Finset.univ = Finset.univ.biUnion rem := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
    let Fv : Finset I := Finset.univ.filter fun i : I ↦ v ∈ i.1
    have hFv_ne : Fv.Nonempty := by
      obtain ⟨i, hi⟩ := hJT.isTreeDecomposition.exists_mem_of_vertex v
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Fv.exists_min_image (T.vertexLength r) hFv_ne
    have hvi₀ : v ∈ i₀.1 := (Finset.mem_filter.mp hi₀_mem).2
    refine ⟨i₀, ?_⟩
    by_cases hi₀ : i₀ = r
    · simpa [rem, hi₀] using hvi₀
    · have hne_sep : v ≠ sep i₀ hi₀ := fun heq ↦ by
        have hv_par : v ∈ (hJT.isTree.treeParent r i₀).1 := heq ▸ (hsep_mem i₀ hi₀).1
        have hlen := hJT.isTree.vertexLength_treeParent_add_one hi₀
        have hle := hi₀_min (hJT.isTree.treeParent r i₀)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_par⟩)
        omega
      simpa [rem, hi₀] using Finset.mem_erase.mpr ⟨hne_sep, hvi₀⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset I) rem := by
    intro i₁ _ i₂ _ hne
    change Disjoint (rem i₁) (rem i₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have key : ∀ {a b : I}, a ≠ b → T.vertexLength r a ≤ T.vertexLength r b →
        v ∈ rem a → v ∈ rem b → False := fun {a b} hab hlen hva hvb ↦ by
      have hb_ne : b ≠ r := fun hbr ↦ by
        rw [hbr, vertexLength_self] at hlen
        exact hab ((hJT.isTree.vertexLength_eq_zero_iff).mp (Nat.eq_zero_of_le_zero hlen) |>.trans
          hbr.symm)
      have hva_bag : v ∈ a.1 := by
        by_cases har : a = r
        · simpa [rem, har] using hva
        · simp only [rem, har, ↓reduceDIte, Finset.mem_erase] at hva; exact hva.2
      simp only [rem, hb_ne, ↓reduceDIte, Finset.mem_erase] at hvb
      have hn_anc : a ∉ hJT.isTree.sector r b := fun ha_sec ↦ by
        have hlt := hJT.isTree.vertexLength_lt_of_isAncestor_ne ha_sec hab.symm
        omega
      obtain ⟨x, y, hxy, hx_sec, hy_sec, _, hy_supp⟩ := exists_adj_mem_notMem_walk
        (hJT.isTree.uniquePath b a) (hJT.isTree.self_mem_sector r b) hn_anc
      obtain ⟨-, hy_eq⟩ := eq_of_adj_sector_target_notMem hJT.isTree hb_ne hxy hx_sec hy_sec
      rw [hy_eq] at hy_supp
      have hv_par := hJT.isTreeDecomposition.inter_subset_of_mem_path
        (hJT.isTree.uniquePath_isPath b a) hy_supp ⟨hvb.2, hva_bag⟩
      exact hvb.1 (hsep_uniq b hb_ne v hv_par hvb.2)
    rcases le_total (T.vertexLength r i₁) (T.vertexLength r i₂) with h12 | h21
    · exact key hne h12 hv₁ hv₂
    · exact key hne.symm h21 hv₂ hv₁
  have hcard_sum : Fintype.card V = ∑ i : I, (rem i).card := by
    rw [← Finset.card_univ, hcover, Finset.card_biUnion (fun a ha b hb hne ↦ hdisj ha hb hne)]
  have hrem_r : (rem r).card = 1 + (r.1.card - 1) := by
    have hpos : 0 < r.1.card := (nonempty_of_mem_maximalCliquesFinset r.2).card_pos
    simp only [rem, ↓reduceDIte]
    omega
  have hrem_ne : ∀ i ∈ Finset.univ.erase r, (rem i).card = i.1.card - 1 := fun i hi ↦ by
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    simp only [rem, hir, ↓reduceDIte]
    exact Finset.card_erase_of_mem (hsep_mem i hir).2
  rw [hcard_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), hrem_r,
    Finset.sum_congr rfl hrem_ne]
  have hsum_eq : (r.1.card - 1) + ∑ i ∈ Finset.univ.erase r, (i.1.card - 1) =
      ∑ i : I, (i.1.card - 1) :=
    Finset.add_sum_erase _ (fun i : I ↦ i.1.card - 1) (Finset.mem_univ r)
  have hcoe_sum : ∑ i : I, (i.1.card - 1) = ∑ C ∈ G.maximalCliquesFinset, (C.card - 1) :=
    Finset.sum_coe_sort G.maximalCliquesFinset (fun C ↦ C.card - 1)
  omega

/-- Every finite connected block graph on at least `2` vertices has strictly fewer maximal
cliques than vertices. -/
theorem IsBlockGraph.card_maximalCliquesFinset_lt_card [Fintype V] (hG : IsBlockGraph G)
    (hcard : 2 ≤ Fintype.card V) :
    G.maximalCliquesFinset.card < Fintype.card V := by
  have : Nonempty V := hG.connected.nonempty
  have hle : G.maximalCliquesFinset.card ≤ ∑ C ∈ G.maximalCliquesFinset, (C.card - 1) := by
    calc G.maximalCliquesFinset.card = ∑ _C ∈ G.maximalCliquesFinset, 1 := by simp
      _ ≤ ∑ C ∈ G.maximalCliquesFinset, (C.card - 1) := Finset.sum_le_sum fun C hC ↦ by
        have := two_le_card_of_mem_maximalCliquesFinset_of_connected hG.connected hcard hC
        omega
  have hid := card_eq_one_add_sum_maximalCliquesFinset_sub_one hG
  omega

private lemma card_maximalCliquesFinset_eq_sum_connectedComponent [Fintype V] [Nonempty V]
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.maximalCliquesFinset.card =
      ∑ c : G.ConnectedComponent, (G.induce c.supp).maximalCliquesFinset.card := by
  classical
  let I := {C : Finset V // C ∈ G.maximalCliquesFinset}
  let J := Σ c : G.ConnectedComponent,
    {D : Finset c.supp // D ∈ (G.induce c.supp).maximalCliquesFinset}
  have mem_comp {C : Finset V} (hC : C ∈ G.maximalCliquesFinset) {v₀ : V} (hv₀ : v₀ ∈ C) :
      ∀ w ∈ C, w ∈ (G.connectedComponentMk v₀).supp := fun w hw ↦ by
    rw [ConnectedComponent.mem_supp_iff]
    by_cases hwv : w = v₀
    · rw [hwv]
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj
        ((G.isClique_of_mem_maximalCliquesFinset hC) hv₀ hw (Ne.symm hwv))).symm
  let toSigma (x : I) : J :=
    let hv := nonempty_of_mem_maximalCliquesFinset x.2
    let v₀ := Classical.choose hv
    let hv₀ := Classical.choose_spec hv
    let c := G.connectedComponentMk v₀
    let D : Finset c.supp := x.1.subtype (· ∈ c.supp)
    have hD_coe : (Subtype.val '' (D : Set c.supp)) = (x.1 : Set V) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_subtype, D]
      exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hz ↦
        ⟨⟨z, mem_comp x.2 hv₀ z hz⟩, hz, rfl⟩⟩
    have hD_max : Maximal (G.induce c.supp).IsClique (D : Set c.supp) := by
      refine ⟨(isClique_induce_iff).mpr (hD_coe ▸ G.isClique_of_mem_maximalCliquesFinset x.2),
        fun L hL hDL u hu ↦ ?_⟩
      have hLcl : G.IsClique (Subtype.val '' L) := isClique_induce_iff.mp hL
      have hsub : (x.1 : Set V) ⊆ Subtype.val '' L := hD_coe ▸ Set.image_mono hDL
      have hu_mem : u.1 ∈ (x.1 : Set V) :=
        (G.maximal_isClique_of_mem_maximalCliquesFinset x.2).le_of_ge hLcl hsub ⟨u, hu, rfl⟩
      simpa [D] using hu_mem
    ⟨c, ⟨D, (G.induce c.supp).mem_maximalCliquesFinset_iff.mpr hD_max⟩⟩
  let ofSigma (y : J) : I :=
    let C : Finset V := y.2.1.map ⟨Subtype.val, Subtype.val_injective⟩
    have : Nonempty y.1.supp := y.1.nonempty_supp.to_subtype
    have hDne : y.2.1.Nonempty := nonempty_of_mem_maximalCliquesFinset y.2.2
    have hC_max : Maximal G.IsClique (C : Set V) := by
      refine ⟨?_, fun K hK hCK z hz ↦ ?_⟩
      · simpa [C, isClique_induce_iff] using
          (G.induce y.1.supp).isClique_of_mem_maximalCliquesFinset y.2.2
      · obtain ⟨d, hd⟩ := hDne
        have hdK : d.1 ∈ K := hCK (Finset.mem_map.mpr ⟨d, hd, rfl⟩)
        have hK_supp : ∀ w ∈ K, w ∈ y.1.supp := fun w hw ↦ by
          by_cases hwd : w = d.1
          · exact hwd ▸ d.2
          · exact y.1.mem_supp_of_adj_mem_supp d.2 (hK hdK hw (Ne.symm hwd))
        let L : Set y.1.supp := Subtype.val ⁻¹' K
        have hLcl : (G.induce y.1.supp).IsClique L :=
          isClique_induce_iff.mpr (Set.Pairwise.mono (Set.image_preimage_subset _ _) hK)
        have hDL : (y.2.1 : Set y.1.supp) ⊆ L := fun a ha ↦ hCK (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        have hzL : (⟨z, hK_supp z hz⟩ : y.1.supp) ∈ (y.2.1 : Set y.1.supp) :=
          ((G.induce y.1.supp).maximal_isClique_of_mem_maximalCliquesFinset y.2.2).le_of_ge
            hLcl hDL hz
        exact Finset.mem_map.mpr ⟨⟨z, hK_supp z hz⟩, hzL, rfl⟩
    ⟨C, G.mem_maximalCliquesFinset_iff.mpr hC_max⟩
  have sigma_eq : ∀ {c₁ c₂ : G.ConnectedComponent} (hc : c₁ = c₂)
      {x₁ : {D : Finset c₁.supp // D ∈ (G.induce c₁.supp).maximalCliquesFinset}}
      {x₂ : {D : Finset c₂.supp // D ∈ (G.induce c₂.supp).maximalCliquesFinset}},
      (∀ a : V, (∃ ha₁ : a ∈ c₁.supp, ⟨a, ha₁⟩ ∈ x₁.1) ↔
        (∃ ha₂ : a ∈ c₂.supp, ⟨a, ha₂⟩ ∈ x₂.1)) →
      (⟨c₁, x₁⟩ : J) = ⟨c₂, x₂⟩ := by
    rintro c₁ _ rfl ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ hiff
    congr 1
    apply Subtype.ext
    ext ⟨a, ha⟩
    simpa [ha] using hiff a
  let e : I ≃ J :=
    { toFun := toSigma
      invFun := ofSigma
      left_inv := fun x ↦ by
        apply Subtype.ext
        ext z
        simp only [ofSigma, toSigma, Finset.mem_map, Function.Embedding.coeFn_mk,
          Finset.mem_subtype, Subtype.exists]
        refine ⟨?_, fun hz ↦ ?_⟩
        · rintro ⟨a, _, ha', rfl⟩
          exact ha'
        · exact ⟨z, mem_comp x.2
            (Classical.choose_spec (nonempty_of_mem_maximalCliquesFinset x.2)) z hz, hz, rfl⟩
      right_inv := fun ⟨c, ⟨D, hD⟩⟩ ↦ by
        have hne_C : (ofSigma ⟨c, ⟨D, hD⟩⟩).1.Nonempty := by
          have : Nonempty c.supp := c.nonempty_supp.to_subtype
          obtain ⟨d, hd⟩ := nonempty_of_mem_maximalCliquesFinset hD
          exact ⟨d.1, Finset.mem_map.mpr ⟨d, hd, rfl⟩⟩
        have hv₀_mem := Classical.choose_spec hne_C
        simp only [ofSigma, Finset.mem_map, Function.Embedding.coeFn_mk,
          Subtype.exists] at hv₀_mem
        obtain ⟨u, hu_supp, _, hu_eq⟩ := hv₀_mem
        have hc_eq : G.connectedComponentMk (Classical.choose hne_C) = c := by
          rw [← hu_eq, ← ConnectedComponent.mem_supp_iff]
          exact hu_supp
        refine sigma_eq hc_eq fun a ↦ ?_
        dsimp only [toSigma, ofSigma]
        simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk,
          Subtype.exists]
        constructor
        · rintro ⟨ha₁, b, hb, hmem, heq⟩
          exact ⟨heq ▸ hb, (Subtype.ext heq : ⟨b, hb⟩ = ⟨a, heq ▸ hb⟩) ▸ hmem⟩
        · rintro ⟨ha, haD⟩
          refine ⟨?_, a, ha, haD, rfl⟩
          rw [hc_eq]
          exact ha }
  rw [← Fintype.card_coe G.maximalCliquesFinset, Fintype.card_congr e, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.card_coe]

/-- In any nonempty finite graph whose blocks are cliques and which has no isolated vertices, the
number of maximal cliques is strictly less than the number of vertices. -/
theorem card_maximalCliquesFinset_lt_card_of_forall_isBlock_isClique
    [Fintype V] [DecidableRel G.Adj] [Nonempty V]
    (hG : ∀ B : Set V, G.IsBlock B → G.IsClique B) (hnoiso : ∀ v : V, 0 < G.degree v) :
    G.maximalCliquesFinset.card < Fintype.card V := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ (c : G.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
  have hcomp_card : Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
    rw [Fintype.card_congr G.verticesEquivSigmaConnectedComponent, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ ↦ rfl
  rw [card_maximalCliquesFinset_eq_sum_connectedComponent, hcomp_card]
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ ↦ ?_
  have hGc : IsBlockGraph (G.induce c.supp) :=
    ⟨c.maximal_connected_induce_supp.prop, forall_isBlock_isClique_induce hG c.supp⟩
  obtain ⟨v, hv⟩ := c.nonempty_supp
  obtain ⟨w, hw_adj⟩ := Finset.card_pos.mp (hnoiso v)
  have hw_supp : w ∈ c.supp :=
    c.mem_supp_of_adj_mem_supp hv ((mem_neighborFinset G v w).mp hw_adj)
  have hne : (⟨v, hv⟩ : c.supp) ≠ ⟨w, hw_supp⟩ :=
    fun heq ↦ ((mem_neighborFinset G v w).mp hw_adj).ne (congrArg Subtype.val heq)
  have h2 : 2 ≤ Fintype.card c.supp :=
    Fintype.one_lt_card_iff.mpr ⟨⟨v, hv⟩, ⟨w, hw_supp⟩, hne⟩
  exact IsBlockGraph.card_maximalCliquesFinset_lt_card hGc h2

private lemma card_le_two_mul_card_maximalCliquesFinset_sub_one_connected [Fintype V]
    (hG : IsBlockGraph G) (htf : G.IsClosedTwinFree) :
    Fintype.card V ≤ 2 * G.maximalCliquesFinset.card - 1 := by
  classical
  have : Nonempty V := hG.connected.nonempty
  let S₁ := Finset.univ.filter fun v : V ↦ G.cliqueDegree v = 1
  let S₂ := Finset.univ.filter fun v : V ↦ 2 ≤ G.cliqueDegree v
  have hpart : Fintype.card V = S₁.card + S₂.card := by
    rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not
      (p := fun v : V ↦ G.cliqueDegree v = 1)]
    congr 1
    refine congrArg Finset.card (Finset.filter_congr fun v _ ↦ ?_)
    have := G.cliqueDegree_pos v
    omega
  have hclosed_eq : ∀ {C : Finset V} {u : V}, C ∈ G.maximalCliquesFinset →
      u ∈ C → G.cliqueDegree u = 1 → G.closedNeighborSet u = (C : Set V) := by
    intro C u hC hu hdeg
    ext w
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · rw [mem_closedNeighborSet] at hw
      rcases hw with rfl | hadj
      · exact hu
      · have hcl : G.IsClique (({u, w} : Finset V) : Set V) := isClique_finset_pair hadj
        obtain ⟨C', hC', hsub⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl
        have hfilt : (G.maximalCliquesFinset.filter (u ∈ ·)).card = 1 := by
          simpa [cliqueDegree_def] using hdeg
        obtain ⟨D, hD⟩ := Finset.card_eq_one.mp hfilt
        have hC_eq : C = D := Finset.mem_singleton.mp (hD ▸ Finset.mem_filter.mpr ⟨hC, hu⟩)
        have hC'_eq : C' = D := Finset.mem_singleton.mp
          (hD ▸ Finset.mem_filter.mpr ⟨hC', hsub (by simp)⟩)
        rw [hC_eq, ← hC'_eq]
        exact hsub (by simp)
    · rw [mem_closedNeighborSet]
      by_cases hwu : w = u
      · exact Or.inl hwu
      · exact Or.inr ((G.isClique_of_mem_maximalCliquesFinset hC) hu hw (Ne.symm hwu))
  have hS₁_le : S₁.card ≤ G.maximalCliquesFinset.card := by
    let pick (v : V) : Finset V :=
      Classical.choose (G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp))
    have hpick_mem (v : V) : pick v ∈ G.maximalCliquesFinset :=
      (Classical.choose_spec
        (G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp))).1
    have hv_pick (v : V) : v ∈ pick v :=
      Finset.singleton_subset_iff.mp (Classical.choose_spec
        (G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp))).2
    refine Finset.card_le_card_of_injOn pick (fun v _ ↦ hpick_mem v) fun u hu v hv heq ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter] at hu hv
    have hu_set := hclosed_eq (hpick_mem u) (hv_pick u) hu.2
    have hv_set := hclosed_eq (hpick_mem v) (hv_pick v) hv.2
    exact htf (hu_set.trans (congrArg ((↑) : Finset V → Set V) heq) |>.trans hv_set.symm)
  have hdouble : ∑ C ∈ G.maximalCliquesFinset, C.card = ∑ v : V, G.cliqueDegree v := by
    calc ∑ C ∈ G.maximalCliquesFinset, C.card
        = ∑ C ∈ G.maximalCliquesFinset, ∑ v : V, (if v ∈ C then 1 else 0) :=
          Finset.sum_congr rfl fun C _ ↦ by simp
      _ = ∑ v : V, ∑ C ∈ G.maximalCliquesFinset, (if v ∈ C then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ v : V, G.cliqueDegree v := Finset.sum_congr rfl fun v _ ↦ by
          simp [cliqueDegree_def]
  have hsum_deg_sub : ∑ v : V, (G.cliqueDegree v - 1) = G.maximalCliquesFinset.card - 1 := by
    have h1 : ∀ v : V, G.cliqueDegree v = (G.cliqueDegree v - 1) + 1 := fun v ↦ by
      have := G.cliqueDegree_pos v; omega
    have hsum1 :
        ∑ v : V, G.cliqueDegree v = (∑ v : V, (G.cliqueDegree v - 1)) + Fintype.card V := by
      calc ∑ v : V, G.cliqueDegree v
          = ∑ v : V, ((G.cliqueDegree v - 1) + 1) := Finset.sum_congr rfl fun v _ ↦ h1 v
        _ = (∑ v : V, (G.cliqueDegree v - 1)) + ∑ _v : V, 1 := Finset.sum_add_distrib
        _ = (∑ v : V, (G.cliqueDegree v - 1)) + Fintype.card V := by simp
    have hC1 : ∀ C ∈ G.maximalCliquesFinset, C.card = (C.card - 1) + 1 := fun C hC ↦ by
      have := (nonempty_of_mem_maximalCliquesFinset hC).card_pos; omega
    have hsum2 : ∑ C ∈ G.maximalCliquesFinset, C.card =
        (∑ C ∈ G.maximalCliquesFinset, (C.card - 1)) + G.maximalCliquesFinset.card := by
      calc ∑ C ∈ G.maximalCliquesFinset, C.card
          = ∑ C ∈ G.maximalCliquesFinset, ((C.card - 1) + 1) :=
            Finset.sum_congr rfl fun C hC ↦ hC1 C hC
        _ = (∑ C ∈ G.maximalCliquesFinset, (C.card - 1)) + ∑ _C ∈ G.maximalCliquesFinset, 1 :=
            Finset.sum_add_distrib
        _ = (∑ C ∈ G.maximalCliquesFinset, (C.card - 1)) + G.maximalCliquesFinset.card := by simp
    have hid := card_eq_one_add_sum_maximalCliquesFinset_sub_one hG
    omega
  have hS₂_le : S₂.card ≤ G.maximalCliquesFinset.card - 1 := by
    calc S₂.card = ∑ _v ∈ S₂, 1 := by simp
      _ ≤ ∑ v ∈ S₂, (G.cliqueDegree v - 1) := Finset.sum_le_sum fun v hv ↦ by
        have := (Finset.mem_filter.mp hv).2; omega
      _ ≤ ∑ v : V, (G.cliqueDegree v - 1) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = G.maximalCliquesFinset.card - 1 := hsum_deg_sub
  have hpos : 0 < G.maximalCliquesFinset.card := (nonempty_maximalCliquesFinset G).card_pos
  omega

/-- In any nonempty finite closed-twin-free graph whose blocks are cliques (even if disconnected),
`Fintype.card V ≤ 2 * G.maximalCliquesFinset.card - 1`. -/
theorem card_le_two_mul_card_maximalCliquesFinset_sub_one_of_isClosedTwinFree
    [Fintype V] [Nonempty V] (hG : ∀ B : Set V, G.IsBlock B → G.IsClique B)
    (htf : G.IsClosedTwinFree) :
    Fintype.card V ≤ 2 * G.maximalCliquesFinset.card - 1 := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let _ (c : G.ConnectedComponent) : Fintype c.supp := Fintype.ofFinite _
  have hcomp_card : Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
    rw [Fintype.card_congr G.verticesEquivSigmaConnectedComponent, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun c _ ↦ rfl
  have hcomp_bound : ∀ c : G.ConnectedComponent,
      Fintype.card c.supp + 1 ≤ 2 * (G.induce c.supp).maximalCliquesFinset.card := fun c ↦ by
    have hGc : IsBlockGraph (G.induce c.supp) :=
      ⟨c.maximal_connected_induce_supp.prop, forall_isBlock_isClique_induce hG c.supp⟩
    have htfc : (G.induce c.supp).IsClosedTwinFree := fun u v heq ↦ by
      apply Subtype.ext
      apply htf
      ext w
      refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · have hws : w ∈ c.supp := by
          rw [mem_closedNeighborSet] at hw
          rcases hw with rfl | hadj
          · exact u.2
          · exact c.mem_supp_of_adj_mem_supp u.2 hadj
        have hmem : (⟨w, hws⟩ : c.supp) ∈ (G.induce c.supp).closedNeighborSet u := by
          simpa [mem_closedNeighborSet, Subtype.ext_iff] using hw
        rw [heq] at hmem
        simpa [mem_closedNeighborSet, Subtype.ext_iff] using hmem
      · have hws : w ∈ c.supp := by
          rw [mem_closedNeighborSet] at hw
          rcases hw with rfl | hadj
          · exact v.2
          · exact c.mem_supp_of_adj_mem_supp v.2 hadj
        have hmem : (⟨w, hws⟩ : c.supp) ∈ (G.induce c.supp).closedNeighborSet v := by
          simpa [mem_closedNeighborSet, Subtype.ext_iff] using hw
        rw [← heq] at hmem
        simpa [mem_closedNeighborSet, Subtype.ext_iff] using hmem
    have : Nonempty c.supp := c.nonempty_supp.to_subtype
    have hne_c : 0 < (G.induce c.supp).maximalCliquesFinset.card :=
      (nonempty_maximalCliquesFinset (G.induce c.supp)).card_pos
    have hle := card_le_two_mul_card_maximalCliquesFinset_sub_one_connected hGc htfc
    omega
  have hsum_le : Fintype.card V + Fintype.card G.ConnectedComponent ≤
      2 * G.maximalCliquesFinset.card := by
    calc Fintype.card V + Fintype.card G.ConnectedComponent
        = ∑ c : G.ConnectedComponent, (Fintype.card c.supp + 1) := by
          rw [hcomp_card, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            mul_one]
      _ ≤ ∑ c : G.ConnectedComponent, 2 * (G.induce c.supp).maximalCliquesFinset.card :=
          Finset.sum_le_sum fun c _ ↦ hcomp_bound c
      _ = 2 * ∑ c : G.ConnectedComponent, (G.induce c.supp).maximalCliquesFinset.card := by
          rw [Finset.mul_sum]
      _ = 2 * G.maximalCliquesFinset.card := by
          rw [card_maximalCliquesFinset_eq_sum_connectedComponent]
  have hk : 0 < Fintype.card G.ConnectedComponent := Fintype.card_pos
  omega

private lemma mem_maximalCliquesFinset_eq_of_degree_eq_one [Fintype V] [DecidableRel G.Adj]
    {x : V} (hdeg : G.degree x = 1) {C₁ C₂ : Finset V}
    (hC₁ : C₁ ∈ G.maximalCliquesFinset) (hC₂ : C₂ ∈ G.maximalCliquesFinset)
    (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂ := by
  classical
  obtain ⟨y, hy_adj, hy_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hsub (C : Finset V) (hC : C ∈ G.maximalCliquesFinset) (hx : x ∈ C) : C = {x, y} := by
    have hcl : G.IsClique (({x, y} : Finset V) : Set V) := isClique_finset_pair hy_adj
    have hC_sub : (C : Set V) ⊆ (({x, y} : Finset V) : Set V) := fun z hz ↦ by
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr (hy_uniq z ((G.isClique_of_mem_maximalCliquesFinset hC) hx hz (Ne.symm hzx)))
    exact Finset.coe_injective
      ((G.maximal_isClique_of_mem_maximalCliquesFinset hC).eq_of_le hcl hC_sub)
  exact (hsub C₁ hC₁ hx₁).trans (hsub C₂ hC₂ hx₂).symm

private lemma leaf_bag_vertex_degree_and_closedNeighborSet [Fintype V] [DecidableRel G.Adj]
    {T : SimpleGraph {C : Finset V // C ∈ G.maximalCliquesFinset}}
    (hJT : G.IsJunctionTree T (fun C ↦ (C.1 : Set V)))
    (hsing : HasSingletonSeparators T (fun C ↦ (C.1 : Set V)))
    {L : {C : Finset V // C ∈ G.maximalCliquesFinset}} [Fintype (T.neighborSet L)]
    (hdegL : T.degree L = 1) :
    ∃ P : {C : Finset V // C ∈ G.maximalCliquesFinset}, ∃ u : V,
      T.Adj L P ∧ P ≠ L ∧ (L.1 : Set V) ∩ P.1 = {u} ∧ u ∈ L.1 ∧ u ∈ P.1 ∧
      ∀ x ∈ L.1, x ≠ u →
        G.degree x = L.1.card - 1 ∧ G.closedNeighborSet x = (L.1 : Set V) ∧
        ∀ C ∈ G.maximalCliquesFinset, x ∈ C → C = L.1 := by
  classical
  have hnb : (T.neighborFinset L).card = 1 := by
    rw [card_neighborFinset_eq_degree]; exact hdegL
  obtain ⟨P, hP_eq⟩ := Finset.card_eq_one.mp hnb
  have hLP : T.Adj L P := by
    have : P ∈ T.neighborFinset L := hP_eq ▸ Finset.mem_singleton_self P
    exact (mem_neighborFinset T L P).mp this
  have hP_uniq : ∀ Q, T.Adj L Q → Q = P := fun Q hLQ ↦ by
    have : Q ∈ T.neighborFinset L := (mem_neighborFinset T L Q).mpr hLQ
    rw [hP_eq, Finset.mem_singleton] at this
    exact this
  obtain ⟨u, hu_inter⟩ := hasSingletonSeparators_iff_exists_inter_eq_singleton.mp hsing hLP
  have hu_mem : u ∈ (L.1 : Set V) ∩ P.1 := hu_inter ▸ Set.mem_singleton u
  refine ⟨P, u, hLP, hLP.ne', hu_inter, hu_mem.1, hu_mem.2, fun x hxL hxu ↦ ?_⟩
  have hunique_C : ∀ C ∈ G.maximalCliquesFinset, x ∈ C → C = L.1 := fun C hC hxC ↦ by
    by_contra hne
    let Ci : {C : Finset V // C ∈ G.maximalCliquesFinset} := ⟨C, hC⟩
    have hne_i : L ≠ Ci := fun h ↦ hne (congrArg Subtype.val h.symm)
    obtain ⟨p, hp, -⟩ := hJT.isTree.existsUnique_path L Ci
    have hp_nil : ¬ p.Nil := Walk.not_nil_of_ne hne_i
    have hsnd_eq : p.snd = P := hP_uniq p.snd (p.adj_snd hp_nil)
    have hP_supp : P ∈ p.support := hsnd_eq ▸ p.getVert_mem_support 1
    have hxP := hJT.isTreeDecomposition.inter_subset_of_mem_path hp hP_supp ⟨hxL, hxC⟩
    have hx_sing : x ∈ ({u} : Set V) := hu_inter ▸ ⟨hxL, hxP⟩
    exact hxu (Set.mem_singleton_iff.mp hx_sing)
  have hnb_eq : G.neighborFinset x = L.1.erase x := by
    ext w
    rw [mem_neighborFinset, Finset.mem_erase]
    refine ⟨fun hadj ↦ ⟨hadj.ne', ?_⟩, fun ⟨hwx, hwL⟩ ↦
      (G.isClique_of_mem_maximalCliquesFinset L.2) hxL hwL (Ne.symm hwx)⟩
    have hcl : G.IsClique (({x, w} : Finset V) : Set V) := isClique_finset_pair hadj
    obtain ⟨C, hC, hsub⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl
    rw [← hunique_C C hC (hsub (by simp))]
    exact hsub (by simp)
  have hdegx : G.degree x = L.1.card - 1 := by
    rw [← card_neighborFinset_eq_degree, hnb_eq, Finset.card_erase_of_mem hxL]
  have hcl_eq : G.closedNeighborSet x = (L.1 : Set V) := by
    ext w
    rw [mem_closedNeighborSet, Finset.mem_coe]
    refine ⟨fun hw ↦ hw.elim (· ▸ hxL) fun hadj ↦ ?_, fun hwL ↦ ?_⟩
    · have : w ∈ G.neighborFinset x := (mem_neighborFinset G x w).mpr hadj
      rw [hnb_eq, Finset.mem_erase] at this
      exact this.2
    · by_cases hwx : w = x
      · exact Or.inl hwx
      · exact Or.inr ((G.isClique_of_mem_maximalCliquesFinset L.2) hxL hwL (Ne.symm hwx))
  exact ⟨hdegx, hcl_eq, hunique_C⟩

/-- In any finite block graph on at least `2` vertices that is not a triangle `K₃` (or has at
least `2` maximal cliques), `n_Q + 3 ≤ |V| + |{v | G.degree v = 1}|`. -/
theorem card_maximalCliquesFinset_add_three_le_card_add_degree_one
    [Fintype V] [DecidableRel G.Adj] (hG : IsBlockGraph G)
    (hcrit : 2 ≤ G.maximalCliquesFinset.card ∨ Fintype.card V ≠ 3)
    (hne2 : 2 ≤ Fintype.card V) :
    G.maximalCliquesFinset.card + 3 ≤
      Fintype.card V + (Finset.univ.filter fun v : V ↦ G.degree v = 1).card := by
  classical
  have : Nonempty V := hG.connected.nonempty
  let D₁ : Finset V := Finset.univ.filter fun v : V ↦ G.degree v = 1
  change G.maximalCliquesFinset.card + 3 ≤ Fintype.card V + D₁.card
  by_cases hnq : G.maximalCliquesFinset.card = 1
  · have hne3 : Fintype.card V ≠ 3 := hcrit.resolve_left (by omega)
    rcases Nat.lt_trichotomy (Fintype.card V) 3 with hlt3 | heq3 | hgt3
    · have h2 : Fintype.card V = 2 := by omega
      have hall1 : D₁ = Finset.univ := by
        ext v
        simp only [D₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        have hpos : 0 < G.degree v := hG.connected.preconnected.degree_pos_of_nontrivial v
        have hle1 : G.degree v ≤ 1 := by
          have := G.degree_lt_card_verts v
          omega
        omega
      rw [hnq, h2, hall1, Finset.card_univ, h2]
    · exact (hne3 heq3).elim
    · omega
  · have hnq_pos : 0 < G.maximalCliquesFinset.card := (nonempty_maximalCliquesFinset G).card_pos
    have h2nq : 2 ≤ G.maximalCliquesFinset.card := by omega
    obtain ⟨T, hJT, hsing⟩ := exists_isJunctionTree_hasSingletonSeparators_of_isBlockGraph hG
    let I := {C : Finset V // C ∈ G.maximalCliquesFinset}
    have hI2 : 2 ≤ Fintype.card I := by
      rw [Fintype.card_coe]
      exact h2nq
    have hInt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨L₁, L₂, hL_ne, hdeg₁, hdeg₂⟩ := hJT.isTree.exists_ne_and_degree_eq_one
    have hid := card_eq_one_add_sum_maximalCliquesFinset_sub_one hG
    have h2_sub : ∑ C ∈ G.maximalCliquesFinset, (C.card - 1) =
        G.maximalCliquesFinset.card + ∑ C ∈ G.maximalCliquesFinset, (C.card - 2) := by
      have hC_step : ∀ C ∈ G.maximalCliquesFinset, C.card - 1 = 1 + (C.card - 2) := fun C hC ↦ by
        have := two_le_card_of_mem_maximalCliquesFinset_of_connected hG.connected hne2 hC
        omega
      calc ∑ C ∈ G.maximalCliquesFinset, (C.card - 1)
          = ∑ C ∈ G.maximalCliquesFinset, (1 + (C.card - 2)) :=
            Finset.sum_congr rfl hC_step
        _ = G.maximalCliquesFinset.card + ∑ C ∈ G.maximalCliquesFinset, (C.card - 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hdisj_D₁ : Set.PairwiseDisjoint (G.maximalCliquesFinset : Set (Finset V))
        (fun C ↦ C ∩ D₁) := fun C₁ hC₁ C₂ hC₂ hne ↦ by
      change Disjoint (C₁ ∩ D₁) (C₂ ∩ D₁)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_inter] at hx₁ hx₂
      have hxdeg : G.degree x = 1 := (Finset.mem_filter.mp hx₁.2).2
      exact hne (mem_maximalCliquesFinset_eq_of_degree_eq_one hxdeg hC₁ hC₂ hx₁.1 hx₂.1)
    have hsum_D₁ : ∑ C ∈ G.maximalCliquesFinset, (C ∩ D₁).card ≤ D₁.card := by
      rw [← Finset.card_biUnion (fun a ha b hb hne ↦ hdisj_D₁ ha hb hne)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
    have hleaf_score : ∀ L : I, T.degree L = 1 → 1 ≤ (L.1.card - 2) + (L.1 ∩ D₁).card := by
      intro L hdegL
      obtain ⟨P, u, -, -, -, huL, -, hpriv⟩ :=
        leaf_bag_vertex_degree_and_closedNeighborSet hJT hsing hdegL
      have h2L := two_le_card_of_mem_maximalCliquesFinset_of_connected hG.connected hne2 L.2
      by_cases h3L : 3 ≤ L.1.card
      · omega
      · have hL_eq2 : L.1.card = 2 := by omega
        have hpos_erase : 0 < (L.1.erase u).card := by
          rw [Finset.card_erase_of_mem huL]; omega
        obtain ⟨x, hx_erase⟩ := Finset.card_pos.mp hpos_erase
        obtain ⟨hxu, hxL⟩ := Finset.mem_erase.mp hx_erase
        have hdegx : G.degree x = 1 := by
          rw [(hpriv x hxL hxu).1, hL_eq2]
        have hx_D₁ : x ∈ L.1 ∩ D₁ :=
          Finset.mem_inter.mpr ⟨hxL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdegx⟩⟩
        have : 0 < (L.1 ∩ D₁).card := Finset.card_pos.mpr ⟨x, hx_D₁⟩
        omega
    have hC_ne : L₁.1 ≠ L₂.1 := fun heq ↦ hL_ne (Subtype.ext heq)
    have hpair_sub : ({L₁.1, L₂.1} : Finset (Finset V)) ⊆ G.maximalCliquesFinset := by
      intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      exacts [L₁.2, L₂.2]
    have h2_le_sum : 2 ≤ ∑ C ∈ G.maximalCliquesFinset, ((C.card - 2) + (C ∩ D₁).card) := by
      have hpair : 2 ≤ ∑ C ∈ ({L₁.1, L₂.1} : Finset (Finset V)),
          ((C.card - 2) + (C ∩ D₁).card) := by
        rw [Finset.sum_pair hC_ne]
        have s1 := hleaf_score L₁ hdeg₁
        have s2 := hleaf_score L₂ hdeg₂
        omega
      exact hpair.trans (Finset.sum_le_sum_of_subset hpair_sub)
    rw [Finset.sum_add_distrib] at h2_le_sum
    omega

/-- Every finite connected closed-twin-free block graph on at least `2` vertices possesses a
degree-`1` leaf vertex adjacent to a vertex of degree at least `2`. -/
theorem IsBlockGraph.exists_degree_eq_one_of_isClosedTwinFree [Fintype V] [DecidableRel G.Adj]
    (hG : IsBlockGraph G) (htf : G.IsClosedTwinFree) (hcard : 2 ≤ Fintype.card V) :
    ∃ x y : V, x ≠ y ∧ G.degree x = 1 ∧ G.Adj x y ∧ 2 ≤ G.degree y := by
  classical
  have : Nonempty V := hG.connected.nonempty
  have h2nq : 2 ≤ G.maximalCliquesFinset.card := by
    by_contra hlt
    have hpos := (nonempty_maximalCliquesFinset G).card_pos
    have heq1 : G.maximalCliquesFinset.card = 1 := by omega
    obtain ⟨C₀, hC₀_eq⟩ := Finset.card_eq_one.mp heq1
    have hC₀_mem : C₀ ∈ G.maximalCliquesFinset := hC₀_eq ▸ Finset.mem_singleton_self C₀
    have hall : ∀ v : V, v ∈ C₀ := fun v ↦ by
      obtain ⟨C, hC, hvC⟩ := G.exists_mem_maximalCliquesFinset_of_isClique (S := {v}) (by simp)
      rw [hC₀_eq, Finset.mem_singleton] at hC
      exact hC ▸ hvC (by simp)
    have hcl_univ : G.IsClique Set.univ := fun a _ b _ hab ↦
      (G.isClique_of_mem_maximalCliquesFinset hC₀_mem) (hall a) (hall b) hab
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have heq_cn : G.closedNeighborSet u = G.closedNeighborSet v := by
      ext w
      simp only [mem_closedNeighborSet]
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · by_cases hwv : w = v
        · exact Or.inl hwv
        · exact Or.inr (hcl_univ (Set.mem_univ v) (Set.mem_univ w) (Ne.symm hwv))
      · by_cases hwu : w = u
        · exact Or.inl hwu
        · exact Or.inr (hcl_univ (Set.mem_univ u) (Set.mem_univ w) (Ne.symm hwu))
    exact huv (htf heq_cn)
  obtain ⟨T, hJT, hsing⟩ := exists_isJunctionTree_hasSingletonSeparators_of_isBlockGraph hG
  let I := {C : Finset V // C ∈ G.maximalCliquesFinset}
  have hI2 : 2 ≤ Fintype.card I := by
    rw [Fintype.card_coe]
    exact h2nq
  have hInt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨L, -, -, hdegL, -⟩ := hJT.isTree.exists_ne_and_degree_eq_one
  obtain ⟨P, y, -, hPL, -, hyL, hyP, hpriv⟩ :=
    leaf_bag_vertex_degree_and_closedNeighborSet hJT hsing hdegL
  have hLP_ne : L.1 ≠ P.1 := fun heq ↦ hPL (Subtype.ext heq.symm)
  have hL_not_sub : ¬ (L.1 ⊆ P.1) := fun hsub ↦
    hLP_ne (Finset.coe_injective ((G.maximal_isClique_of_mem_maximalCliquesFinset L.2).eq_of_le
      (G.isClique_of_mem_maximalCliquesFinset P.2) (Finset.coe_subset.mpr hsub)))
  have hP_not_sub : ¬ (P.1 ⊆ L.1) := fun hsub ↦
    hLP_ne.symm (Finset.coe_injective
      ((G.maximal_isClique_of_mem_maximalCliquesFinset P.2).eq_of_le
        (G.isClique_of_mem_maximalCliquesFinset L.2) (Finset.coe_subset.mpr hsub)))
  have hsub_erase : (L.1.erase y : Set V).Subsingleton := fun a ha b hb ↦ by
    obtain ⟨hay, haL⟩ := Finset.mem_erase.mp ha
    obtain ⟨hby, hbL⟩ := Finset.mem_erase.mp hb
    exact htf ((hpriv a haL hay).2.1.trans (hpriv b hbL hby).2.1.symm)
  have h2L := two_le_card_of_mem_maximalCliquesFinset_of_connected hG.connected hcard L.2
  have herase_card : (L.1.erase y).card = 1 := by
    have hle1 : (L.1.erase y).card ≤ 1 := Finset.card_le_one.mpr hsub_erase
    have hcard_er : (L.1.erase y).card = L.1.card - 1 := Finset.card_erase_of_mem hyL
    omega
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp herase_card
  have hx_erase : x ∈ L.1.erase y := hx_eq ▸ Finset.mem_singleton_self x
  obtain ⟨hxy, hxL⟩ := Finset.mem_erase.mp hx_erase
  have hdegx : G.degree x = 1 := by
    have hL2 : L.1.card = 2 := by
      have hcard_er : (L.1.erase y).card = L.1.card - 1 := Finset.card_erase_of_mem hyL
      omega
    rw [(hpriv x hxL hxy).1, hL2]
  have hadj_xy : G.Adj x y := (G.isClique_of_mem_maximalCliquesFinset L.2) hxL hyL hxy
  obtain ⟨z, hzP, hznL⟩ := Finset.not_subset.mp hP_not_sub
  have hzx : z ≠ x := fun heq ↦ hznL (heq ▸ hxL)
  have hzy : z ≠ y := fun heq ↦ hznL (heq ▸ hyL)
  have hadj_yz : G.Adj y z := (G.isClique_of_mem_maximalCliquesFinset P.2) hyP hzP hzy.symm
  have hsub_nb : ({x, z} : Finset V) ⊆ G.neighborFinset y := fun w hw ↦ by
    rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [hadj_xy.symm, hadj_yz]
  have hdegy : 2 ≤ G.degree y := by
    rw [← card_neighborFinset_eq_degree]
    calc 2 = ({x, z} : Finset V).card := (Finset.card_pair hzx.symm).symm
      _ ≤ (G.neighborFinset y).card := Finset.card_le_card hsub_nb
  exact ⟨x, y, hxy, hdegx, hadj_xy, hdegy⟩

/-- Deleting a degree-`1` vertex `x` whose unique neighbor `y` has degree at least `2` reduces the
number of maximal cliques by exactly `1` (for any finite simple graph). -/
theorem card_maximalCliquesFinset_induce_compl_singleton_of_degree_eq_one
    [Fintype V] [DecidableRel G.Adj] {x y : V} [Fintype ({x}ᶜ : Set V)]
    (hdegx : G.degree x = 1) (hadj : G.Adj x y) (hdegy : 2 ≤ G.degree y) :
    (G.induce {x}ᶜ).maximalCliquesFinset.card + 1 = G.maximalCliquesFinset.card := by
  classical
  obtain ⟨y', hy'_adj, hy'_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdegx
  have hy_eq : y = y' := hy'_uniq y hadj
  subst hy_eq
  have hxy_cl : G.IsClique (({x, y} : Finset V) : Set V) := isClique_finset_pair hadj
  have hxy_max : ({x, y} : Finset V) ∈ G.maximalCliquesFinset := by
    rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨hxy_cl, fun z hz ↦ ⟨x, by simp, fun hxz ↦ hz ?_⟩⟩
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr (hy'_uniq z hxz.symm)
  have hx_mem_eq : ∀ C ∈ G.maximalCliquesFinset, x ∈ C → C = {x, y} := fun C hC hxC ↦
    mem_maximalCliquesFinset_eq_of_degree_eq_one hdegx hC hxy_max hxC (by simp)
  have hcard_erase :
      (G.maximalCliquesFinset.erase {x, y}).card + 1 = G.maximalCliquesFinset.card :=
    Finset.card_erase_add_one hxy_max
  rw [← hcard_erase]
  congr 1
  have hu_ex : ∃ u : V, G.Adj y u ∧ u ≠ x := by
    have hpos : 0 < ((G.neighborFinset y).erase x).card := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G y x).mpr hadj.symm),
        card_neighborFinset_eq_degree]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    obtain ⟨hux, hu_adj⟩ := Finset.mem_erase.mp hu
    exact ⟨u, (mem_neighborFinset G y u).mp hu_adj, hux⟩
  obtain ⟨u, hyu, hux⟩ := hu_ex
  let f : Finset ({x}ᶜ : Set V) ↪ Finset V := ⟨Finset.map ⟨Subtype.val, Subtype.val_injective⟩,
    Finset.map_injective _⟩
  have hmap_eq : (G.induce {x}ᶜ).maximalCliquesFinset.map f =
      G.maximalCliquesFinset.erase {x, y} := by
    ext C
    simp only [Finset.mem_map, Finset.mem_erase, f, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨D, hD, rfl⟩
      have hx_not : x ∉ D.map ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro a _ ha; exact a.2 ha
      refine ⟨fun heq ↦ hx_not (heq ▸ by simp), ?_⟩
      rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj]
      refine ⟨?_, fun z hz ↦ ?_⟩
      · simpa [isClique_induce_iff] using
          (G.induce {x}ᶜ).isClique_of_mem_maximalCliquesFinset hD
      · by_cases hzx : z = x
        · by_contra! hall
          have hall' : ∀ w ∈ D.map ⟨Subtype.val, Subtype.val_injective⟩, G.Adj x w :=
            hzx ▸ hall
          have hsub_y : (D : Set ({x}ᶜ : Set V)) ⊆ ({⟨y, hadj.ne.symm⟩} : Set ({x}ᶜ : Set V)) :=
            fun a ha ↦ by
              have hadj_xa : G.Adj x a.1 := hall' a.1 (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
              exact Set.mem_singleton_iff.mpr (Subtype.ext (hy'_uniq a.1 hadj_xa))
          have hcl_Dy : (G.induce {x}ᶜ).IsClique
              (insert (⟨u, hux⟩ : ({x}ᶜ : Set V)) (D : Set ({x}ᶜ : Set V))) := by
            rw [isClique_insert]
            refine ⟨(G.induce {x}ᶜ).isClique_of_mem_maximalCliquesFinset hD, fun w hw _ ↦ ?_⟩
            have hwy : w = ⟨y, hadj.ne.symm⟩ := Set.mem_singleton_iff.mp (hsub_y hw)
            rw [hwy]
            exact hyu.symm
          have hu_in_D : (⟨u, hux⟩ : ({x}ᶜ : Set V)) ∈ (D : Set ({x}ᶜ : Set V)) :=
            ((G.induce {x}ᶜ).maximal_isClique_of_mem_maximalCliquesFinset hD).le_of_ge hcl_Dy
              (Set.subset_insert _ _) (Set.mem_insert _ _)
          have hu_eq_y : u = y := congrArg Subtype.val (Set.mem_singleton_iff.mp (hsub_y hu_in_D))
          exact hyu.ne' hu_eq_y
        · have hz_notD : (⟨z, hzx⟩ : ({x}ᶜ : Set V)) ∉ D := fun hm ↦
            hz (Finset.mem_map.mpr ⟨⟨z, hzx⟩, hm, rfl⟩)
          have hmD := maximal_isClique_iff_forall_notMem_exists_not_adj.mp
            ((G.induce {x}ᶜ).maximal_isClique_of_mem_maximalCliquesFinset hD)
          obtain ⟨w, hwD, hnadj⟩ := hmD.2 ⟨z, hzx⟩ hz_notD
          exact ⟨w.1, Finset.mem_map.mpr ⟨w, hwD, rfl⟩, hnadj⟩
    · rintro ⟨hne, hC⟩
      have hxC : x ∉ C := fun hx ↦ hne (hx_mem_eq C hC hx)
      let D : Finset ({x}ᶜ : Set V) := C.subtype (· ∈ ({x}ᶜ : Set V))
      have hD_map : D.map ⟨Subtype.val, Subtype.val_injective⟩ = C := by
        ext z
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype, D,
          Subtype.exists]
        exact ⟨fun ⟨a, _, haC, ha_eq⟩ ↦ ha_eq ▸ haC, fun hzC ↦
          ⟨z, fun heq ↦ hxC (heq ▸ hzC), hzC, rfl⟩⟩
      have hD_max : D ∈ (G.induce {x}ᶜ).maximalCliquesFinset := by
        rw [mem_maximalCliquesFinset_iff]
        have hD_coe : Subtype.val '' (D : Set ({x}ᶜ : Set V)) = (C : Set V) := by
          simp [← hD_map]
        refine ⟨isClique_induce_iff.mpr (hD_coe ▸ G.isClique_of_mem_maximalCliquesFinset hC),
          fun L hL hDL z hzL ↦ ?_⟩
        have hzC : z.1 ∈ (C : Set V) :=
          (G.maximal_isClique_of_mem_maximalCliquesFinset hC).le_of_ge (isClique_induce_iff.mp hL)
            (hD_coe ▸ Set.image_mono hDL) ⟨z, hzL, rfl⟩
        simpa [D] using hzC
      exact ⟨D, hD_max, hD_map⟩
  rw [← hmap_eq, Finset.card_map]

end JunctionTreeCounting

end SimpleGraph
