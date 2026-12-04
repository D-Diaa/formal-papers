module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing

import Mathlib.Data.Finset.Card

/-!
# Maximum Leaf Number of a Finite Simple Graph

This module defines the *maximum leaf number* (`PaperLib.SimpleGraph.maxLeafNum`) of a finite simple
graph as the maximum number of leaves (degree-`1` vertices) over all spanning trees of the graph,
and establishes its fundamental properties: upper bound by `Fintype.card V`, monotonicity from
spanning trees, vanishing on disconnected graphs, the `2 ≤ maxLeafNum G` lower bound on connected
graphs with at least `2` vertices, invariance under graph isomorphism, and evaluation on trees.

## Main definitions

* `PaperLib.SimpleGraph.maxLeafNum`: the maximum number of degree-`1` vertices over all spanning
  trees `T` of a finite simple graph `G` (and `0` if `G` has no spanning tree).

## Main results

* `PaperLib.SimpleGraph.maxLeafNum_le_card_verts`: `maxLeafNum G ≤ Fintype.card V`.
* `PaperLib.SimpleGraph.le_maxLeafNum_of_le_of_isTree`: every spanning tree `T ≤ G` satisfies
  `T.leaves.card ≤ maxLeafNum G`.
* `PaperLib.SimpleGraph.maxLeafNum_eq_zero_of_not_connected`: disconnected graphs have
  `maxLeafNum G = 0`.
* `PaperLib.SimpleGraph.two_le_maxLeafNum_of_connected`: every connected graph on at least `2`
  vertices satisfies `2 ≤ maxLeafNum G`.
* `PaperLib.SimpleGraph.maxLeafNum_iso_eq`: isomorphic finite graphs have equal `maxLeafNum`.
* `PaperLib.SimpleGraph.maxLeafNum_isTree_eq`: for a tree `T`, `maxLeafNum T = T.leaves.card`.
* `PaperLib.SimpleGraph.exists_isSpanningTree_leaves_eq_maxLeafNum`: every finite connected graph
  admits a spanning tree attaining `maxLeafNum G`.

## References

* D. J. Kleitman and D. B. West, "Spanning trees with many leaves," *SIAM Journal on Discrete
  Mathematics* 4(1):99–106, 1991. doi:10.1137/0404010.
* M. R. Fellows, D. Lokshtanov, N. Misra, M. Mnich, F. Rosamond, and S. Saurabh, "The complexity
  ecology of parameters: an illustration using bounded max leaf number," *Theory of Computing
  Systems* 45(4):822–848, 2009. doi:10.1007/s00224-009-9167-9.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V W : Type*}

/-- The *maximum leaf number* of a finite simple graph `G`: the maximum number of leaves
(degree-`1` vertices) among all spanning trees `T` of `G`, and `0` if `G` is disconnected. -/
noncomputable def maxLeafNum [Fintype V] (G : _root_.SimpleGraph V) : ℕ :=
  sSup (insert 0 {k : ℕ | ∃ T : _root_.SimpleGraph V,
    G.IsSpanningTree T ∧ (@leaves V T _ (Classical.decRel _)).card = k})

private lemma bddAbove_leafCardSet [Fintype V] (G : _root_.SimpleGraph V) :
    BddAbove (insert 0 {k : ℕ | ∃ T : _root_.SimpleGraph V,
      G.IsSpanningTree T ∧ (@leaves V T _ (Classical.decRel _)).card = k}) := by
  refine ⟨Fintype.card V, ?_⟩
  rintro k (rfl | ⟨T, -, rfl⟩)
  · exact Nat.zero_le _
  · exact Finset.card_le_univ _

/-- The maximum leaf number of a finite graph never exceeds its number of vertices. -/
theorem maxLeafNum_le_card_verts [Fintype V] (G : _root_.SimpleGraph V) :
    maxLeafNum G ≤ Fintype.card V := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro k (rfl | ⟨T, -, rfl⟩)
  · exact Nat.zero_le _
  · exact Finset.card_le_univ _

/-- Any spanning tree `T` of `G` has at most `maxLeafNum G` leaves. -/
theorem le_maxLeafNum_of_le_of_isTree [Fintype V] {G T : _root_.SimpleGraph V}
    [DecidableRel T.Adj] (hle : T ≤ G) (hT : T.IsTree) :
    T.leaves.card ≤ maxLeafNum G := by
  refine le_csSup (bddAbove_leafCardSet G) (Or.inr ⟨T, ⟨hle, hT⟩, ?_⟩)
  exact congrArg Finset.card (by congr 1)

/-- Every disconnected finite graph has `maxLeafNum G = 0`. -/
theorem maxLeafNum_eq_zero_of_not_connected [Fintype V] {G : _root_.SimpleGraph V}
    (hG : ¬G.Connected) : maxLeafNum G = 0 := by
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_) (Nat.zero_le _)
  rintro k (rfl | ⟨T, ⟨hle, hT⟩, rfl⟩)
  · exact le_rfl
  · exact (hG (hT.connected.mono hle)).elim

/-- Every connected finite graph on at least `2` vertices has `2 ≤ maxLeafNum G`. -/
theorem two_le_maxLeafNum_of_connected [Fintype V] {G : _root_.SimpleGraph V}
    (hConn : G.Connected) (hcard : 2 ≤ Fintype.card V) : 2 ≤ maxLeafNum G := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨T, hle, hT⟩ := hConn.exists_isTree_le
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  have hsub : ({u, v} : Finset V) ⊆ T.leaves := by
    intro z hz
    rw [mem_leaves_iff]
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hu
    · rw [Finset.mem_singleton.mp hz']; exact hv
  have h2 : 2 ≤ T.leaves.card := by
    calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
      _ ≤ T.leaves.card := Finset.card_le_card hsub
  exact h2.trans (le_maxLeafNum_of_le_of_isTree hle hT)

/-- Transporting a spanning tree across a graph isomorphism preserves leaves and `maxLeafNum`. -/
private lemma maxLeafNum_le_of_iso [Fintype V] [Fintype W] {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (e : G ≃g H) : maxLeafNum G ≤ maxLeafNum H := by
  classical
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro k (rfl | ⟨T, ⟨hTle, hTtree⟩, rfl⟩)
  · exact Nat.zero_le _
  · let T' : _root_.SimpleGraph W := T.map e.toEquiv.toEmbedding
    have hmap_adj : ∀ x y : W, T'.Adj x y ↔ T.Adj (e.symm x) (e.symm y) := fun x y => by
      simp only [T', Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨_, a, b, hab, rfl, rfl⟩; simpa using hab
      · intro hab
        exact ⟨fun h => hab.ne (congrArg e.symm h), e.symm x, e.symm y, hab, by simp, by simp⟩
    let hT'iso : T ≃g T' :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} => by rw [hmap_adj]; simp }
    have hT'le : T' ≤ H := fun x y hxy => by
      have h1 := hTle ((hmap_adj x y).mp hxy)
      simpa using e.map_rel_iff.mpr h1
    have hT'tree : T'.IsTree := by
      refine ⟨?_, ?_⟩
      · exact hT'iso.connected_iff.mp hTtree.connected
      · exact hTtree.isAcyclic.embedding hT'iso.symm.toEmbedding
    have hcard_eq : T.leaves.card = T'.leaves.card := by
      refine Finset.card_bij (fun v _ => e v) (fun v hv => ?_) (fun _ _ _ _ h => e.injective h)
        (fun w hw => ⟨e.symm w, ?_, by simp⟩)
      · rw [mem_leaves_iff] at hv ⊢
        rw [show e v = hT'iso v from rfl, hT'iso.degree_eq v]; exact hv
      · rw [mem_leaves_iff] at hw ⊢
        rw [← hT'iso.degree_eq (e.symm w)]
        rw [show hT'iso (e.symm w) = w from e.apply_symm_apply w]
        exact hw
    have hle := le_maxLeafNum_of_le_of_isTree hT'le hT'tree
    have hsub : (@leaves V T _ (Classical.decRel _)).card = T.leaves.card :=
      congrArg Finset.card (by congr 1)
    omega

/-- Isomorphic finite simple graphs have the same maximum leaf number. -/
theorem maxLeafNum_iso_eq [Fintype V] [Fintype W] {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (e : G ≃g H) : maxLeafNum G = maxLeafNum H :=
  le_antisymm (maxLeafNum_le_of_iso e) (maxLeafNum_le_of_iso e.symm)

/-- For a finite tree `T`, `maxLeafNum T` equals the number of leaves of `T`. -/
theorem maxLeafNum_isTree_eq [Fintype V] {T : _root_.SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) : maxLeafNum T = T.leaves.card := by
  classical
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_)
    (le_maxLeafNum_of_le_of_isTree le_rfl hT)
  rintro k (rfl | ⟨T', ⟨hT'le, hT'tree⟩, rfl⟩)
  · exact Nat.zero_le _
  · have hsub : T'.edgeFinset ⊆ T.edgeFinset := edgeFinset_mono hT'le
    have hcard : T'.edgeFinset.card = T.edgeFinset.card := by
      have h1 := hT'tree.card_edgeFinset
      have h2 := hT.card_edgeFinset
      omega
    have hfin_eq : T'.edgeFinset = T.edgeFinset := Finset.eq_of_subset_of_card_le hsub hcard.ge
    have hEq : T' = T := by
      rw [← _root_.SimpleGraph.edgeSet_inj, ← T'.coe_edgeFinset, ← T.coe_edgeFinset, hfin_eq]
    subst hEq
    exact le_of_eq (congrArg Finset.card (by congr 1))

/-- Every finite connected graph admits a spanning tree whose number of leaves equals
`maxLeafNum G`. -/
theorem exists_isSpanningTree_leaves_eq_maxLeafNum [Fintype V] {G : _root_.SimpleGraph V}
    (hConn : G.Connected) :
    ∃ T : _root_.SimpleGraph V, G.IsSpanningTree T ∧
      (@leaves V T _ (Classical.decRel _)).card = maxLeafNum G := by
  classical
  let S := insert 0 {k : ℕ | ∃ T : _root_.SimpleGraph V,
    G.IsSpanningTree T ∧ (@leaves V T _ (Classical.decRel _)).card = k}
  have hmem : maxLeafNum G ∈ S := Nat.sSup_mem (Set.insert_nonempty _ _) (bddAbove_leafCardSet G)
  rcases hmem with h0 | ⟨T, hST, hcard⟩
  · obtain ⟨T₀, hle₀, hT₀⟩ := hConn.exists_isTree_le
    refine ⟨T₀, ⟨hle₀, hT₀⟩, ?_⟩
    have hle := le_maxLeafNum_of_le_of_isTree hle₀ hT₀
    have hsub : (@leaves V T₀ _ (Classical.decRel _)).card = T₀.leaves.card :=
      congrArg Finset.card (by congr 1)
    omega
  · exact ⟨T, hST, hcard⟩

end PaperLib.SimpleGraph
