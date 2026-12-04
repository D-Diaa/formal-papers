module

public import PaperLib.Combinatorics.RibbonGraph.CleanMap.DegreeFormula
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Simple Ribbon-Graph Embeddings, Face-Walk Girth Bounds, Euler Rigidity, and Edge Swaps

This module develops the combinatorial bridge between `PaperLib.RibbonGraph` and Mathlib's
`SimpleGraph`, proves the general non-backtracking face-walk girth bound and Euler-girth rigidity
theorems for triangulations, quadrangulations, and hexangulations, and establishes degree, girth,
and `2`-colorability preservation for the `SimpleGraph.edgeSwap` surgery:

1. **Simple ribbon graphs and `1`-skeleton `SimpleGraph`** (`PaperLib.RibbonGraph.IsSimple`,
   `PaperLib.RibbonGraph.toSimpleGraph`): loop-free and parallel-edge-free ribbon graphs, agreement
   of `toSimpleGraph.degree v` with `M.vertexDegree v`, and equivalence of `M.IsVertexBipartite`
   with `M.toSimpleGraph.Colorable 2`.
2. **Non-backtracking closed walks and face-walk girth bound**
   (`SimpleGraph.Walk.exists_isCycle_length_le_of_isChain_ne`,
   `PaperLib.RibbonGraph.IsSimple.le_faceDegree_of_le_egirth`): every nonempty closed walk without
   immediate edge backtracking contains a cycle of at most its length; when `M.IsSimple` and every
   vertex has degree `≥ 2`, every face walk is non-backtracking, so `(g : ℕ∞) ≤ egirth` forces
   `g ≤ M.faceDegree f` for every face `f`.
3. **Euler-girth rigidity** (`PaperLib.RibbonGraph.IsSimple.eulerChar_eq_zero_and_isTriangulation`,
   `PaperLib.RibbonGraph.IsSimple.eulerChar_eq_zero_and_isQuadrangulation`,
   `PaperLib.RibbonGraph.IsSimple.eulerChar_eq_zero_and_isHexangulation`): on any simple ribbon
     graph
   with minimum vertex degree `≥ 2` and `0 ≤ M.eulerChar`, average vertex degree `6`, `4`, or `3`
   combined with extended girth `≥ 3`, `≥ 4`, or `≥ 6` forces `M.eulerChar = 0` and exact face
   regularity (`IsTriangulation`, `IsQuadrangulation`, `IsHexangulation`).
4. **Edge-swap surgery on `SimpleGraph`** (`SimpleGraph.edgeSwap`): removing `{i, j}` (`G.Adj i j`)
   and inserting `{i, k}` (`i ≠ k`, `¬ G.Adj i k`) decreases `deg j` by `1`, increases `deg k` by
   `1`, preserves all other degrees (including `deg i`), preserves `egirth ≥ 4` when
   `3 ≤ G.edist i k`, preserves `egirth ≥ 6` when `5 ≤ G.edist i k`, and preserves `2`-colorability
   whenever `G` admits a `2`-coloring giving `i` and `k` opposite colors.

## Main declarations

- `PaperLib.RibbonGraph.IsSimple`, `PaperLib.RibbonGraph.isSimple_iff`,
  `PaperLib.RibbonGraph.toSimpleGraph`, `PaperLib.RibbonGraph.toSimpleGraph_adj`,
  `PaperLib.RibbonGraph.IsSimple.degree_toSimpleGraph`,
  `PaperLib.RibbonGraph.IsSimple.isVertexBipartite_iff_colorable_two`: simple ribbon graphs and
  their `1`-skeleton `SimpleGraph`.
- `SimpleGraph.Walk.exists_isCycle_length_le_of_isChain_ne`,
  `PaperLib.RibbonGraph.IsSimple.egirth_toSimpleGraph_le_faceDegree`,
  `PaperLib.RibbonGraph.IsSimple.le_faceDegree_of_le_egirth`: non-backtracking closed walk cycle
  extraction and face-degree girth lower bound.
- `PaperLib.RibbonGraph.IsSimple.eulerChar_eq_zero_and_isTriangulation`,
  `PaperLib.RibbonGraph.IsSimple.eulerChar_eq_zero_and_isQuadrangulation`,
  `PaperLib.RibbonGraph.IsSimple.eulerChar_eq_zero_and_isHexangulation`: Euler-girth rigidity for
  average degrees `6`, `4`, and `3`.
- `SimpleGraph.edgeSwap`, `SimpleGraph.edgeSwap_adj`,
  `SimpleGraph.degree_edgeSwap_left`, `SimpleGraph.degree_edgeSwap_removed`,
  `SimpleGraph.degree_edgeSwap_added`, `SimpleGraph.degree_edgeSwap_of_ne`,
  `SimpleGraph.three_le_egirth_edgeSwap`, `SimpleGraph.four_le_egirth_edgeSwap`,
  `SimpleGraph.six_le_egirth_edgeSwap`, `SimpleGraph.colorable_two_edgeSwap`: edge-swap surgery.
-/

public section

namespace SimpleGraph

/-! ### Part 1: Cycle Extraction from Non-Backtracking Closed Walks -/

section NonBacktrackingClosedWalk

variable {V : Type*} {G : SimpleGraph V}

/-- Every nonempty closed walk `w : G.Walk u u` whose edge list `w.edges` has no adjacent equal
edges (`List.IsChain (· ≠ ·) w.edges`, i.e., no immediate backtracking along an open walk) contains
a cycle in `G` of length at most `w.length`. -/
theorem Walk.exists_isCycle_length_le_of_isChain_ne {u : V} {w : G.Walk u u}
    (hne : w ≠ .nil) (hchain : List.IsChain (· ≠ ·) w.edges) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ c.length ≤ w.length := by
  classical
  let H : SimpleGraph V := G ⊓ fromEdgeSet {e : Sym2 V | e ∈ w.edges}
  have hHG : H ≤ G := inf_le_left
  have hwH : ∀ e ∈ w.edges, e ∈ H.edgeSet := fun e he ↦ by
    rw [edgeSet_inf, Set.mem_inter_iff, edgeSet_fromEdgeSet, Set.mem_sdiff]
    exact ⟨w.edges_subset_edgeSet he, he,
      G.edgeSet_subset_compl_diagSet (w.edges_subset_edgeSet he)⟩
  let wH : H.Walk u u := w.transfer H hwH
  have hwH_not_nil : ¬ wH.Nil := by
    intro hnil
    apply hne
    have hlen : w.length = 0 := by
      rw [← w.length_transfer hwH]
      exact hnil.length_eq_zero
    cases w with
    | nil => rfl
    | cons _ _ => simp at hlen
  have hwH_chain : List.IsChain (· ≠ ·) wH.edges := by
    rwa [Walk.edges_transfer]
  have hnot_acyc : ¬ H.IsAcyclic := fun hacyc ↦
    hwH_not_nil (Walk.isPath_iff_nil.mp ((hacyc.isPath_iff_isChain wH).mpr hwH_chain))
  obtain ⟨x, cH, hcH⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot_acyc
  refine ⟨x, cH.mapLe hHG, hcH.mapLe hHG, ?_⟩
  rw [Walk.length_mapLe, ← Walk.length_edges, ← w.length_edges]
  have hsub : cH.edges.toFinset ⊆ w.edges.toFinset := fun e he ↦ by
    have heH : e ∈ H.edgeSet := cH.edges_subset_edgeSet (List.mem_toFinset.mp he)
    rw [edgeSet_inf, edgeSet_fromEdgeSet] at heH
    exact List.mem_toFinset.mpr heH.2.1
  calc
    cH.edges.length = cH.edges.toFinset.card := (List.toFinset_card_of_nodup hcH.edges_nodup).symm
    _ ≤ w.edges.toFinset.card := Finset.card_le_card hsub
    _ ≤ w.edges.length := List.toFinset_card_le w.edges

/-- For any nonempty closed walk `w : G.Walk u u` without immediate backtracking
(`List.IsChain (· ≠ ·) w.edges`), the extended girth `G.egirth` is at most `w.length`. -/
theorem Walk.egirth_le_length_of_isChain_ne {u : V} {w : G.Walk u u}
    (hne : w ≠ .nil) (hchain : List.IsChain (· ≠ ·) w.edges) :
    G.egirth ≤ w.length := by
  obtain ⟨_, c, hc, hlen⟩ := w.exists_isCycle_length_le_of_isChain_ne hne hchain
  exact hc.egirth_le_length.trans (Nat.cast_le.mpr hlen)

end NonBacktrackingClosedWalk

/-! ### Part 2: Edge-Swap Construction on `SimpleGraph` -/

section EdgeSwap

variable {V : Type*}

/-- **Single-edge swap** on `G : SimpleGraph V`: removes the unordered edge `s(i, j)` and adds the
unordered edge `s(i, k)` (`(G.deleteEdges {s(i, j)}) ⊔ SimpleGraph.edge i k`). -/
def edgeSwap (G : SimpleGraph V) (i j k : V) : SimpleGraph V :=
  G.deleteEdges {s(i, j)} ⊔ edge i k

/-- Definitional unfolding of `SimpleGraph.edgeSwap`. -/
theorem edgeSwap_def (G : SimpleGraph V) (i j k : V) :
    G.edgeSwap i j k = G.deleteEdges {s(i, j)} ⊔ edge i k := (rfl)

/-- Adjacency characterization in `G.edgeSwap i j k`. -/
@[simp, grind =]
theorem edgeSwap_adj (G : SimpleGraph V) (i j k u v : V) :
    (G.edgeSwap i j k).Adj u v ↔
      (G.Adj u v ∧ s(u, v) ≠ s(i, j)) ∨ ((u = i ∧ v = k ∨ u = k ∧ v = i) ∧ u ≠ v) := by
  rw [edgeSwap_def, sup_adj, deleteEdges_adj, Set.mem_singleton_iff, edge_adj]

/-- Computable decidability of adjacency in `G.edgeSwap i j k`. -/
instance instDecidableRelEdgeSwapAdj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (i j k : V) : DecidableRel (G.edgeSwap i j k).Adj := fun u v ↦
  decidable_of_iff _ (G.edgeSwap_adj i j k u v).symm

/-- When `i ≠ k`, `i` and `k` are adjacent in `G.edgeSwap i j k`. -/
theorem edgeSwap_adj_added (G : SimpleGraph V) {i j k : V} (hne : i ≠ k) :
    (G.edgeSwap i j k).Adj i k :=
  (G.edgeSwap_adj i j k i k).mpr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)

/-- When `j ≠ k` (in particular whenever `G.Adj i j` and `¬ G.Adj i k`), `i` and `j` are not
adjacent in `G.edgeSwap i j k`. -/
theorem not_edgeSwap_adj_removed (G : SimpleGraph V) {i j k : V} (hjk : j ≠ k) :
    ¬ (G.edgeSwap i j k).Adj i j := by
  rw [edgeSwap_adj]
  rintro (⟨_, hne⟩ | ⟨(⟨_, hjk'⟩ | ⟨_, hji⟩), hij_ne⟩)
  · exact hne rfl
  · exact hjk hjk'
  · exact hij_ne hji.symm

section EdgeSwapDegrees

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Under `G.Adj i j`, `i ≠ k`, and `¬ G.Adj i k`, the neighbor finset of `i` in `G.edgeSwap i j k`
is obtained from `G.neighborFinset i` by erasing `j` and inserting `k`. -/
theorem neighborFinset_edgeSwap_left {i j k : V} (hadj : G.Adj i j) (hne : i ≠ k) :
    (G.edgeSwap i j k).neighborFinset i = insert k ((G.neighborFinset i).erase j) := by
  ext x
  simp only [mem_neighborFinset, edgeSwap_adj, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (⟨hix, hnot⟩ | ⟨(⟨_, hxk⟩ | ⟨_, hxi⟩), hne'⟩)
    · exact Or.inr ⟨fun hxj ↦ hnot (by rw [hxj]), hix⟩
    · exact Or.inl hxk
    · exact (hne' hxi.symm).elim
  · rintro (rfl | ⟨hxj, hix⟩)
    · exact Or.inr ⟨Or.inl ⟨trivial, rfl⟩, hne⟩
    · refine Or.inl ⟨hix, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨hij, _⟩
      · exact hxj rfl
      · exact hadj.ne hij

/-- Under `G.Adj i j`, `i ≠ k`, and `¬ G.Adj i k`, the neighbor finset of `j` in `G.edgeSwap i j k`
is `(G.neighborFinset j).erase i`. -/
theorem neighborFinset_edgeSwap_removed {i j k : V} (hadj : G.Adj i j) (hnadj : ¬ G.Adj i k) :
    (G.edgeSwap i j k).neighborFinset j = (G.neighborFinset j).erase i := by
  have hjk : j ≠ k := fun h ↦ hnadj (h ▸ hadj)
  ext x
  simp only [mem_neighborFinset, edgeSwap_adj, Finset.mem_erase]
  constructor
  · rintro (⟨hjx, hnot⟩ | ⟨(⟨hji, _⟩ | ⟨hjk', _⟩), _⟩)
    · exact ⟨fun hxi ↦ hnot (by rw [hxi, Sym2.eq_swap]), hjx⟩
    · exact (hadj.ne hji.symm).elim
    · exact (hjk hjk').elim
  · rintro ⟨hxi, hjx⟩
    refine Or.inl ⟨hjx, fun heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hji, _⟩ | ⟨_, rfl⟩
    · exact hadj.ne hji.symm
    · exact hxi rfl

/-- Under `G.Adj i j`, `i ≠ k`, and `¬ G.Adj i k`, the neighbor finset of `k` in `G.edgeSwap i j k`
is `insert i (G.neighborFinset k)`. -/
theorem neighborFinset_edgeSwap_added {i j k : V} (hadj : G.Adj i j) (hne : i ≠ k)
    (hnadj : ¬ G.Adj i k) :
    (G.edgeSwap i j k).neighborFinset k = insert i (G.neighborFinset k) := by
  have hjk : j ≠ k := fun h ↦ hnadj (h ▸ hadj)
  ext x
  simp only [mem_neighborFinset, edgeSwap_adj, Finset.mem_insert]
  constructor
  · rintro (⟨hkx, _⟩ | ⟨(⟨hki, _⟩ | ⟨_, hxi⟩), _⟩)
    · exact Or.inr hkx
    · exact (hne hki.symm).elim
    · exact Or.inl hxi
  · rintro (rfl | hkx)
    · exact Or.inr ⟨Or.inr ⟨trivial, rfl⟩, hne.symm⟩
    · refine Or.inl ⟨hkx, fun heq ↦ ?_⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hki, _⟩ | ⟨hkj, _⟩
      · exact hne hki.symm
      · exact hjk hkj.symm

/-- For any vertex `v` distinct from `i`, `j`, and `k`, the neighbor finset of `v` in
`G.edgeSwap i j k` equals `G.neighborFinset v`. -/
theorem neighborFinset_edgeSwap_of_ne {i j k v : V} (hvi : v ≠ i) (hvj : v ≠ j) (hvk : v ≠ k) :
    (G.edgeSwap i j k).neighborFinset v = G.neighborFinset v := by
  ext x
  simp only [mem_neighborFinset, edgeSwap_adj]
  constructor
  · rintro (⟨hvx, _⟩ | ⟨(⟨hvi', _⟩ | ⟨hvk', _⟩), _⟩)
    · exact hvx
    · exact (hvi hvi').elim
    · exact (hvk hvk').elim
  · intro hvx
    refine Or.inl ⟨hvx, fun heq ↦ ?_⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hvi', _⟩ | ⟨hvj', _⟩
    · exact hvi hvi'
    · exact hvj hvj'

/-- **Pivot degree preservation**: under `G.Adj i j`, `i ≠ k`, and `¬ G.Adj i k`, the degree of `i`
in `G.edgeSwap i j k` equals `G.degree i`. -/
@[simp]
theorem degree_edgeSwap_left {i j k : V} (hadj : G.Adj i j) (hne : i ≠ k) (hnadj : ¬ G.Adj i k) :
    (G.edgeSwap i j k).degree i = G.degree i := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    G.neighborFinset_edgeSwap_left hadj hne]
  have hk_not : k ∉ (G.neighborFinset i).erase j := fun hk ↦
    hnadj ((mem_neighborFinset G i k).mp (Finset.mem_of_mem_erase hk))
  have hj_mem : j ∈ G.neighborFinset i := (mem_neighborFinset G i j).mpr hadj
  rw [Finset.card_insert_of_notMem hk_not, Finset.card_erase_of_mem hj_mem,
    Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hj_mem⟩)]

/-- **Removed-endpoint degree decrease**: under `G.Adj i j` and `¬ G.Adj i k`, the degree of `j` in
`G.edgeSwap i j k` equals `G.degree j - 1` (and `G.degree j ≥ 1`). -/
theorem degree_edgeSwap_removed {i j k : V} (hadj : G.Adj i j) (hnadj : ¬ G.Adj i k) :
    (G.edgeSwap i j k).degree j + 1 = G.degree j ∧
      (G.edgeSwap i j k).degree j = G.degree j - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    G.neighborFinset_edgeSwap_removed hadj hnadj]
  have hi_mem : i ∈ G.neighborFinset j := (mem_neighborFinset G j i).mpr hadj.symm
  have hcard := Finset.card_erase_add_one hi_mem
  exact ⟨hcard, by omega⟩

/-- **Added-endpoint degree increase**: under `G.Adj i j`, `i ≠ k`, and `¬ G.Adj i k`, the degree of
`k` in `G.edgeSwap i j k` equals `G.degree k + 1`. -/
@[simp]
theorem degree_edgeSwap_added {i j k : V} (hadj : G.Adj i j) (hne : i ≠ k) (hnadj : ¬ G.Adj i k) :
    (G.edgeSwap i j k).degree k = G.degree k + 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    G.neighborFinset_edgeSwap_added hadj hne hnadj]
  have hi_not : i ∉ G.neighborFinset k := fun hi ↦
    hnadj ((mem_neighborFinset G k i).mp hi).symm
  exact Finset.card_insert_of_notMem hi_not

/-- **Non-endpoint degree preservation**: under `G.Adj i j`, `i ≠ k`, and `¬ G.Adj i k`, every
vertex `v` with `v ≠ j` and `v ≠ k` (including `v = i`) satisfies
`(G.edgeSwap i j k).degree v = G.degree v`. -/
theorem degree_edgeSwap_of_ne {i j k v : V} (hadj : G.Adj i j) (hne : i ≠ k) (hnadj : ¬ G.Adj i k)
    (hvj : v ≠ j) (hvk : v ≠ k) :
    (G.edgeSwap i j k).degree v = G.degree v := by
  by_cases hvi : v = i
  · subst hvi
    exact G.degree_edgeSwap_left hadj hne hnadj
  · rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
      G.neighborFinset_edgeSwap_of_ne hvi hvj hvk]

end EdgeSwapDegrees

section EdgeSwapGirthAndColoring

/-- Every simple graph obtained by `edgeSwap` has extended girth at least `3`. -/
theorem three_le_egirth_edgeSwap (G : SimpleGraph V) (i j k : V) :
    3 ≤ (G.edgeSwap i j k).egirth :=
  three_le_egirth

/-- General extended-girth preservation under `SimpleGraph.edgeSwap`: if `(g : ℕ∞) ≤ G.egirth` and
`g ≤ G.edist i k + 1`, then `(g : ℕ∞) ≤ (G.edgeSwap i j k).egirth`. -/
theorem le_egirth_edgeSwap {G : SimpleGraph V} {i j k : V} {g : ℕ∞}
    (hg : g ≤ G.egirth) (hdist : g ≤ G.edist i k + 1) :
    g ≤ (G.edgeSwap i j k).egirth := by
  classical
  rw [le_egirth]
  intro a c hc
  by_cases hmem : s(i, k) ∈ c.edges
  · have hi_supp : i ∈ c.support := c.fst_mem_support_of_mem_edges hmem
    let c₀ : (G.edgeSwap i j k).Walk i i := c.rotate i hi_supp
    have hc₀ : c₀.IsCycle := hc.rotate hi_supp
    have hlen₀ : c₀.length = c.length := c.length_rotate i hi_supp
    have hmem₀ : s(i, k) ∈ c₀.edges := (c.rotate_edges i hi_supp).perm.mem_iff.mpr hmem
    have hk_cases : k = c₀.snd ∨ k = c₀.penultimate :=
      hc₀.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hmem₀
    have hexists_path : ∃ p : (G.edgeSwap i j k).Walk k i,
        p.IsPath ∧ s(i, k) ∉ p.edges ∧ p.length + 1 = c.length := by
      rcases hk_cases with hks | hkp
      · cases hc0_eq : c₀ with
        | nil => exact (hc₀.ne_nil hc0_eq).elim
        | cons hadj tail =>
          rw [hc0_eq] at hks hc₀ hlen₀
          rw [Walk.snd_cons] at hks
          subst hks
          obtain ⟨htail_path, hnot_mem⟩ := (Walk.cons_isCycle_iff tail hadj).mp hc₀
          exact ⟨tail, htail_path, hnot_mem, hlen₀⟩
      · let c₁ := c₀.reverse
        have hc₁ : c₁.IsCycle := hc₀.reverse
        have hlen₁ : c₁.length = c.length := (Walk.length_reverse c₀).trans hlen₀
        have hks₁ : k = c₁.snd := by rwa [Walk.snd_reverse]
        cases hc1_eq : c₁ with
        | nil => exact (hc₁.ne_nil hc1_eq).elim
        | cons hadj tail =>
          rw [hc1_eq] at hks₁ hc₁ hlen₁
          rw [Walk.snd_cons] at hks₁
          subst hks₁
          obtain ⟨htail_path, hnot_mem⟩ := (Walk.cons_isCycle_iff tail hadj).mp hc₁
          exact ⟨tail, htail_path, hnot_mem, hlen₁⟩
    obtain ⟨p, _, hnot_ik, hp_len⟩ := hexists_path
    have hpG : ∀ e ∈ p.edges, e ∈ G.edgeSet := fun e he ↦ by
      have he_swap : e ∈ (G.edgeSwap i j k).edgeSet := p.edges_subset_edgeSet he
      induction e using Sym2.ind with
      | _ u v =>
        change (G.edgeSwap i j k).Adj u v at he_swap
        rw [edgeSwap_adj] at he_swap
        rcases he_swap with ⟨huv, _⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
        · exact huv
        · exact (hnot_ik he).elim
        · rw [Sym2.eq_swap] at he
          exact (hnot_ik he).elim
    let pG : G.Walk k i := p.transfer G hpG
    have hed : G.edist i k ≤ pG.length := by
      rw [edist_comm]
      exact pG.edist_le
    rw [Walk.length_transfer] at hed
    calc
      g ≤ G.edist i k + 1 := hdist
      _ ≤ (p.length : ℕ∞) + 1 := add_le_add_left hed 1
      _ = ((p.length + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      _ = (c.length : ℕ∞) := by rw [hp_len]
  · have hcG : ∀ e ∈ c.edges, e ∈ G.edgeSet := fun e he ↦ by
      have he_swap : e ∈ (G.edgeSwap i j k).edgeSet := c.edges_subset_edgeSet he
      induction e using Sym2.ind with
      | _ u v =>
        change (G.edgeSwap i j k).Adj u v at he_swap
        rw [edgeSwap_adj] at he_swap
        rcases he_swap with ⟨huv, _⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
        · exact huv
        · exact (hmem he).elim
        · rw [Sym2.eq_swap] at he
          exact (hmem he).elim
    let cG : G.Walk a a := c.transfer G hcG
    have hcG_cyc : cG.IsCycle := hc.transfer hcG
    calc
      g ≤ G.egirth := hg
      _ ≤ cG.length := hcG_cyc.egirth_le_length
      _ = c.length := by rw [Walk.length_transfer]

/-- If `4 ≤ G.egirth` and `3 ≤ G.edist i k`, then `4 ≤ (G.edgeSwap i j k).egirth`. -/
theorem four_le_egirth_edgeSwap {G : SimpleGraph V} {i j k : V}
    (hg : 4 ≤ G.egirth) (hdist : 3 ≤ G.edist i k) :
    4 ≤ (G.edgeSwap i j k).egirth :=
  le_egirth_edgeSwap hg (by simpa [show (3 : ℕ∞) + 1 = 4 from rfl] using add_le_add_left hdist 1)

/-- If `6 ≤ G.egirth` and `5 ≤ G.edist i k`, then `6 ≤ (G.edgeSwap i j k).egirth`. -/
theorem six_le_egirth_edgeSwap {G : SimpleGraph V} {i j k : V}
    (hg : 6 ≤ G.egirth) (hdist : 5 ≤ G.edist i k) :
    6 ≤ (G.edgeSwap i j k).egirth :=
  le_egirth_edgeSwap hg (by simpa [show (5 : ℕ∞) + 1 = 6 from rfl] using add_le_add_left hdist 1)

/-- Any `α`-coloring `c : G.Coloring α` with `c i ≠ c k` remains a valid `α`-coloring of
`G.edgeSwap i j k`. -/
def Coloring.toEdgeSwap {α : Type*} {G : SimpleGraph V} (i j k : V)
    (c : G.Coloring α) (hc : c i ≠ c k) : (G.edgeSwap i j k).Coloring α :=
  Coloring.mk c fun {u v} hadj ↦ by
    rw [edgeSwap_adj] at hadj
    rcases hadj with ⟨huv, _⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact c.valid huv
    · exact hc
    · exact hc.symm

@[simp, grind =]
theorem Coloring.toEdgeSwap_apply {α : Type*} {G : SimpleGraph V} (i j k : V)
    (c : G.Coloring α) (hc : c i ≠ c k) (v : V) :
    c.toEdgeSwap i j k hc v = c v := (rfl)

/-- If `c : G.Coloring (Fin 2)` satisfies `c i ≠ c k`, then `G.edgeSwap i j k` is `2`-colorable. -/
theorem colorable_two_edgeSwap {G : SimpleGraph V} {i j k : V}
    (c : G.Coloring (Fin 2)) (hc : c i ≠ c k) :
    (G.edgeSwap i j k).Colorable 2 :=
  ⟨c.toEdgeSwap i j k hc⟩

end EdgeSwapGirthAndColoring

end EdgeSwap

end SimpleGraph

/-! ### Part 3: Simple Ribbon Graphs, `toSimpleGraph`, Face-Walk Girth Bound, and Euler Rigidity -/

namespace PaperLib.RibbonGraph
open TauCeti

universe u

section SimpleSkeleton

variable (M : RibbonGraph.{u})

/-- A ribbon graph `M` is **simple** (`IsSimple`) if it has neither self-loops
(`M.vertexOf d ≠ M.vertexOf (M.edgeRev d)`) nor parallel edges (at most one dart connects any
ordered pair of vertices `(u, v)`). -/
def IsSimple : Prop :=
  (∀ d : M.D, M.vertexOf d ≠ M.vertexOf (M.edgeRev d)) ∧
    ∀ d₁ d₂ : M.D, M.vertexOf d₁ = M.vertexOf d₂ →
      M.vertexOf (M.edgeRev d₁) = M.vertexOf (M.edgeRev d₂) → d₁ = d₂

/-- Definitional characterization of `RibbonGraph.IsSimple`. -/
@[simp, grind =]
theorem isSimple_iff :
    M.IsSimple ↔
      (∀ d : M.D, M.vertexOf d ≠ M.vertexOf (M.edgeRev d)) ∧
        ∀ d₁ d₂ : M.D, M.vertexOf d₁ = M.vertexOf d₂ →
          M.vertexOf (M.edgeRev d₁) = M.vertexOf (M.edgeRev d₂) → d₁ = d₂ :=
  Iff.rfl

/-- Ribbon-graph isomorphisms preserve simplicity. -/
theorem Iso.isSimple_iff {M N : RibbonGraph.{u}} (f : M.Iso N) :
    M.IsSimple ↔ N.IsSimple := by
  have hmp : ∀ {A B : RibbonGraph.{u}} (g : A.Iso B), A.IsSimple → B.IsSimple := by
    intro A B g ⟨hloop, hpar⟩
    refine ⟨fun d hd ↦ hloop (g.dart.symm d) ?_, fun d₁ d₂ hsrc htgt ↦ ?_⟩
    · apply g.vertexEquiv.injective
      rw [g.vertexEquiv_vertexOf, g.vertexEquiv_vertexOf, g.map_edgeRev, g.dart.apply_symm_apply]
      exact hd
    · have heq := hpar (g.dart.symm d₁) (g.dart.symm d₂)
        (g.vertexEquiv.injective (by
          rw [g.vertexEquiv_vertexOf, g.vertexEquiv_vertexOf, g.dart.apply_symm_apply,
            g.dart.apply_symm_apply, hsrc]))
        (g.vertexEquiv.injective (by
          rw [g.vertexEquiv_vertexOf, g.vertexEquiv_vertexOf, g.map_edgeRev, g.map_edgeRev,
            g.dart.apply_symm_apply, g.dart.apply_symm_apply, htgt]))
      simpa using congrArg g.dart heq
  exact ⟨hmp f, hmp f.symm⟩

/-- The underlying `SimpleGraph M.Vertex` (`1`-skeleton without loops or multi-edges) of a ribbon
graph `M`: two distinct vertices `u ≠ v` are adjacent iff some dart `d : M.D` has source `u` and
target `M.vertexOf (M.edgeRev d) = v`. -/
def toSimpleGraph : SimpleGraph M.Vertex where
  Adj u v := u ≠ v ∧ ∃ d : M.D, M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v
  symm := ⟨fun _ _ ⟨hne, d, hu, hv⟩ ↦
    ⟨hne.symm, M.edgeRev d, hv, by rw [M.edgeRev_apply_apply, hu]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `RibbonGraph.toSimpleGraph` adjacency. -/
@[simp, grind =]
theorem toSimpleGraph_adj (u v : M.Vertex) :
    M.toSimpleGraph.Adj u v ↔
      u ≠ v ∧ ∃ d : M.D, M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v :=
  Iff.rfl

/-- Computable decidability of adjacency in `M.toSimpleGraph`. -/
instance instDecidableRelToSimpleGraphAdj : DecidableRel M.toSimpleGraph.Adj := fun u v ↦
  inferInstanceAs
    (Decidable (u ≠ v ∧ ∃ d : M.D, M.vertexOf d = u ∧ M.vertexOf (M.edgeRev d) = v))

/-- Every ribbon-graph isomorphism `f : M.Iso N` induces a graph isomorphism
`M.toSimpleGraph ≃g N.toSimpleGraph` via `f.vertexEquiv`. -/
def Iso.toSimpleGraphIso {M N : RibbonGraph.{u}} (f : M.Iso N) :
    M.toSimpleGraph ≃g N.toSimpleGraph where
  toEquiv := f.vertexEquiv
  map_rel_iff' {u v} := by
    simp only [toSimpleGraph_adj, f.vertexEquiv.injective.ne_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨d, hu, hv⟩
      refine ⟨f.dart.symm d, f.vertexEquiv.injective ?_, f.vertexEquiv.injective ?_⟩
      · rw [f.vertexEquiv_vertexOf, f.dart.apply_symm_apply, hu]
      · rw [f.vertexEquiv_vertexOf, f.map_edgeRev, f.dart.apply_symm_apply, hv]
    · rintro ⟨d, rfl, rfl⟩
      exact ⟨f.dart d, (f.vertexEquiv_vertexOf d).symm,
        by rw [← f.map_edgeRev, ← f.vertexEquiv_vertexOf]⟩

@[simp, grind =]
theorem Iso.toSimpleGraphIso_apply {M N : RibbonGraph.{u}} (f : M.Iso N) (v : M.Vertex) :
    f.toSimpleGraphIso v = f.vertexEquiv v := (rfl)

namespace IsSimple

variable {M : RibbonGraph.{u}} (hM : M.IsSimple)

include hM in
/-- In a simple ribbon graph, every dart `d` induces an adjacency between `M.vertexOf d` and
`M.vertexOf (M.edgeRev d)` in `M.toSimpleGraph`. -/
theorem toSimpleGraph_adj_of_dart (d : M.D) :
    M.toSimpleGraph.Adj (M.vertexOf d) (M.vertexOf (M.edgeRev d)) :=
  ⟨hM.1 d, d, rfl, rfl⟩

include hM in
/-- **Degree agreement**: when `M.IsSimple`, the `SimpleGraph` degree of every vertex `v` in
`M.toSimpleGraph` equals the ribbon-graph dart valency `M.vertexDegree v`. -/
theorem degree_toSimpleGraph (v : M.Vertex) :
    M.toSimpleGraph.degree v = M.vertexDegree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, M.vertexDegree_def]
  symm
  refine Finset.card_bij (fun d _ ↦ M.vertexOf (M.edgeRev d)) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd
    rw [SimpleGraph.mem_neighborFinset, M.toSimpleGraph_adj]
    exact ⟨hd.2 ▸ hM.1 d, d, hd.2, rfl⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rw [Finset.mem_filter] at hd₁ hd₂
    exact hM.2 d₁ d₂ (hd₁.2.trans hd₂.2.symm) heq
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, M.toSimpleGraph_adj] at hw
    obtain ⟨_, d, hd_src, hd_tgt⟩ := hw
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd_src⟩, hd_tgt⟩

include hM in
/-- **Bipartiteness vs `2`-colorability**: when `M.IsSimple`, `M.IsVertexBipartite` holds if and
only if `M.toSimpleGraph.Colorable 2`. -/
theorem isVertexBipartite_iff_colorable_two :
    M.IsVertexBipartite ↔ M.toSimpleGraph.Colorable 2 := by
  rw [M.isVertexBipartite_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if c v then (1 : Fin 2) else 0) fun {u v} hadj ↦ ?_⟩
    rw [M.toSimpleGraph_adj] at hadj
    obtain ⟨_, d, rfl, rfl⟩ := hadj
    have hcd := hc d
    cases h1 : c (M.vertexOf d) <;> cases h2 : c (M.vertexOf (M.edgeRev d)) <;>
      simp_all
  · rintro ⟨col⟩
    refine ⟨fun v ↦ decide (col v = 1), fun d ↦ ?_⟩
    have hneq : col (M.vertexOf d) ≠ col (M.vertexOf (M.edgeRev d)) :=
      col.valid (hM.toSimpleGraph_adj_of_dart d)
    have h01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases h01 (col (M.vertexOf d)) with ha | ha <;>
      rcases h01 (col (M.vertexOf (M.edgeRev d))) with hb | hb <;>
      simp_all

/-! ### Part 4: General Non-Backtracking Face-Walk Girth Bound -/

private def faceStepWalk (hM : M.IsSimple) :
    ∀ (k : ℕ) (d : M.D), M.toSimpleGraph.Walk (M.vertexOf d) (M.vertexOf (M.facePerm^[k] d))
  | 0, _ => .nil
  | k + 1, d =>
    have hadj : M.toSimpleGraph.Adj (M.vertexOf d) (M.vertexOf (M.facePerm d)) := by
      have hvert : M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
        rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
        simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm
      rw [hvert]
      exact hM.toSimpleGraph_adj_of_dart d
    .cons hadj ((faceStepWalk hM k (M.facePerm d)).copy rfl
      (by rw [Function.iterate_succ_apply]))

private theorem faceStepWalk_length (hM : M.IsSimple) :
    ∀ (k : ℕ) (d : M.D), (faceStepWalk hM k d).length = k
  | 0, _ => rfl
  | k + 1, d => by
    simp only [faceStepWalk, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy,
      faceStepWalk_length hM k (M.facePerm d)]

private theorem faceStepWalk_edges (hM : M.IsSimple) :
    ∀ (k : ℕ) (d : M.D),
      (faceStepWalk hM k d).edges =
        (List.range k).map fun i ↦
          s(M.vertexOf (M.facePerm^[i] d), M.vertexOf (M.edgeRev (M.facePerm^[i] d)))
  | 0, _ => rfl
  | k + 1, d => by
    have hvert : M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
      simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm
    simp only [faceStepWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy,
      faceStepWalk_edges hM k (M.facePerm d), hvert, List.range_succ_eq_map, List.map_cons,
      Function.iterate_zero, id_eq, List.map_map]
    congr 1

include hM in
private theorem facePerm_edge_ne_self_of_two_le_deg
    (hdeg : ∀ v : M.Vertex, 2 ≤ M.vertexDegree v) (d : M.D) :
    s(M.vertexOf d, M.vertexOf (M.edgeRev d)) ≠
      s(M.vertexOf (M.facePerm d), M.vertexOf (M.edgeRev (M.facePerm d))) := by
  have hvert : M.vertexOf (M.facePerm d) = M.vertexOf (M.edgeRev d) := by
    rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply]
    simpa using (M.vertexOf_rot (M.rot⁻¹ (M.edgeRev d))).symm
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · rw [hvert] at h1
    exact hM.1 d h1
  · have hfp_eq : M.facePerm d = M.edgeRev d :=
      hM.2 (M.facePerm d) (M.edgeRev d) h2.symm
        (by rw [M.edgeRev_apply_apply]; exact h1.symm)
    have hrot_fix : M.rot (M.edgeRev d) = M.edgeRev d := by
      have := congrArg M.rot hfp_eq
      rw [M.facePerm_eq_rot_inv_mul_edgeRev, Equiv.Perm.mul_apply] at this
      simpa [eq_comm] using this
    have hdeg1 : M.vertexDegree (M.vertexOf (M.edgeRev d)) = 1 := by
      rw [M.vertexDegree_vertexOf_eq_minimalPeriod, Function.minimalPeriod_eq_one_iff_isFixedPt]
      exact hrot_fix
    have hge2 := hdeg (M.vertexOf (M.edgeRev d))
    omega

include hM in
private theorem faceStepWalk_isChain_ne
    (hdeg : ∀ v : M.Vertex, 2 ≤ M.vertexDegree v) (k : ℕ) (d : M.D) :
    List.IsChain (· ≠ ·) (faceStepWalk hM k d).edges := by
  rw [faceStepWalk_edges]
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have htail :
          (List.map ((fun i ↦ s(M.vertexOf (M.facePerm^[i] d),
              M.vertexOf (M.edgeRev (M.facePerm^[i] d)))) ∘ Nat.succ) (List.range (m + 1))) =
          (List.range (m + 1)).map fun i ↦
            s(M.vertexOf (M.facePerm^[i] (M.facePerm d)),
              M.vertexOf (M.edgeRev (M.facePerm^[i] (M.facePerm d)))) := by
        refine List.map_congr_left fun i _ ↦ ?_
        simp only [Function.comp_apply, Function.iterate_succ_apply]
      rw [htail]
      refine List.IsChain.cons_of_ne_nil ?_ (ih (M.facePerm d)) ?_
      · simp
      · simp only [List.range_succ_eq_map, List.map_cons, List.head_cons, Function.iterate_zero,
          id_eq]
        exact hM.facePerm_edge_ne_self_of_two_le_deg hdeg d

include hM in
/-- **Face-walk extended-girth bound**: in any simple ribbon graph `M` with minimum vertex degree
`∀ v, 2 ≤ M.vertexDegree v`, the extended girth `M.toSimpleGraph.egirth` is at most the degree of
every face `f : M.Face`. -/
theorem egirth_toSimpleGraph_le_faceDegree
    (hdeg : ∀ v : M.Vertex, 2 ≤ M.vertexDegree v) (f : M.Face) :
    M.toSimpleGraph.egirth ≤ M.faceDegree f := by
  obtain ⟨d, rfl⟩ := M.faceOf_surjective f
  set L := M.faceDegree (M.faceOf d)
  have hL_pos : 0 < L := M.faceDegree_pos (M.faceOf d)
  have hiter : M.facePerm^[L] d = d := by
    dsimp only [L]
    rw [M.faceDegree_faceOf_eq_minimalPeriod]
    exact Function.iterate_minimalPeriod
  let w : M.toSimpleGraph.Walk (M.vertexOf d) (M.vertexOf d) :=
    (faceStepWalk hM L d).copy rfl (congrArg M.vertexOf hiter)
  have hw_len : w.length = L := by
    dsimp only [w]
    rw [SimpleGraph.Walk.length_copy, faceStepWalk_length]
  have hw_ne : w ≠ .nil := fun h0 ↦ by
    rw [h0, SimpleGraph.Walk.length_nil] at hw_len
    exact hL_pos.ne' hw_len.symm
  have hw_chain : List.IsChain (· ≠ ·) w.edges := by
    dsimp only [w]
    rw [SimpleGraph.Walk.edges_copy]
    exact hM.faceStepWalk_isChain_ne hdeg L d
  simpa only [hw_len] using w.egirth_le_length_of_isChain_ne hw_ne hw_chain

include hM in
/-- **General Non-Backtracking Face-Walk Girth Bound**: if `M` is simple, every vertex has degree
at least `2`, and `(g : ℕ∞) ≤ M.toSimpleGraph.egirth`, then every face `f : M.Face` satisfies
`g ≤ M.faceDegree f`. -/
theorem le_faceDegree_of_le_egirth
    (hdeg : ∀ v : M.Vertex, 2 ≤ M.vertexDegree v) {g : ℕ}
    (hg : (g : ℕ∞) ≤ M.toSimpleGraph.egirth) (f : M.Face) :
    g ≤ M.faceDegree f :=
  ENat.natCast_le_natCast.mp (hg.trans (hM.egirth_toSimpleGraph_le_faceDegree hdeg f))

/-! ### Part 5: Euler-Girth Rigidity for Average Degrees `6`, `4`, and `3` -/

include hM in
private theorem euler_girth_rigidity_exact {k a : ℕ}
    (hka : 2 * k = a * (k - 2)) (hk2 : 2 < k)
    (hdeg : ∀ v : M.Vertex, 2 ≤ M.vertexDegree v)
    (hχ : 0 ≤ M.eulerChar)
    (hsum : ∑ v : M.Vertex, M.vertexDegree v = a * M.vertexCount)
    (hg : (k : ℕ∞) ≤ M.toSimpleGraph.egirth) :
    M.eulerChar = 0 ∧ M.IsRegularFaceMap k := by
  have hface_ge : ∀ f : M.Face, k ≤ M.faceDegree f :=
    hM.le_faceDegree_of_le_egirth hdeg hg
  have hvZ : 2 * (M.edgeCount : ℤ) = (a : ℤ) * (M.vertexCount : ℤ) := by
    have hv_two_edge : 2 * M.edgeCount = a * M.vertexCount := by
      rw [← M.sum_vertexDegree_eq_two_mul_edgeCount, hsum]
    exact_mod_cast hv_two_edge
  have hf_le : k * M.faceCount ≤ 2 * M.edgeCount := by
    calc
      k * M.faceCount = ∑ _f : M.Face, k := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← M.faceCount_def, mul_comm]
      _ ≤ ∑ f : M.Face, M.faceDegree f := Finset.sum_le_sum fun f _ ↦ hface_ge f
      _ = 2 * M.edgeCount := M.sum_faceDegree_eq_two_mul_edgeCount
  have hfZ : (k : ℤ) * (M.faceCount : ℤ) ≤ 2 * (M.edgeCount : ℤ) := by exact_mod_cast hf_le
  have hrel : 2 * (k : ℤ) - (a : ℤ) * ((k : ℤ) - 2) = 0 := by
    have hk_le : 2 ≤ k := by omega
    have hcast := congrArg (Nat.cast (R := ℤ)) hka
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hk_le, Nat.cast_ofNat] at hcast
    exact sub_eq_zero.mpr hcast
  have hident : 2 * (k : ℤ) * M.eulerChar =
      2 * ((k : ℤ) * (M.faceCount : ℤ) - 2 * (M.edgeCount : ℤ)) := by
    calc
      2 * (k : ℤ) * M.eulerChar
        = (2 * (k : ℤ) - (a : ℤ) * ((k : ℤ) - 2)) * (M.vertexCount : ℤ) +
            ((a : ℤ) * (M.vertexCount : ℤ) - 2 * (M.edgeCount : ℤ)) * ((k : ℤ) - 2) +
            2 * ((k : ℤ) * (M.faceCount : ℤ) - 2 * (M.edgeCount : ℤ)) := by
          rw [M.eulerChar_def]; ring
      _ = 2 * ((k : ℤ) * (M.faceCount : ℤ) - 2 * (M.edgeCount : ℤ)) := by
          rw [hrel, hvZ, sub_self, zero_mul, zero_mul, zero_add, zero_add]
  have h2k_chi : 2 * (k : ℤ) * M.eulerChar ≤ 0 := by omega
  have hchi0 : M.eulerChar = 0 := by
    have hle : M.eulerChar ≤ 0 := by
      have hk_pos : (0 : ℤ) < 2 * (k : ℤ) := by omega
      exact nonpos_of_mul_nonpos_right h2k_chi hk_pos
    exact le_antisymm hle hχ
  have hf_eq : k * M.faceCount = 2 * M.edgeCount := by
    rw [hchi0, mul_zero] at hident
    exact_mod_cast (by omega : (k : ℤ) * (M.faceCount : ℤ) = 2 * (M.edgeCount : ℤ))
  refine ⟨hchi0, (M.isRegularFaceMap_iff k).mpr fun f ↦ ?_⟩
  have hsum_eq : ∑ f' : M.Face, k = ∑ f' : M.Face, M.faceDegree f' := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← M.faceCount_def, mul_comm, hf_eq,
      M.sum_faceDegree_eq_two_mul_edgeCount]
  exact ((Finset.sum_eq_sum_iff_of_le fun f' _ ↦ hface_ge f').mp hsum_eq f (Finset.mem_univ f)).symm

include hM in
/-- **Euler-Girth Rigidity for Triangulations (`a = 6, k = 3`)**: if `M` is simple with minimum
vertex degree `≥ 2`, `0 ≤ M.eulerChar`, `∑ v, M.vertexDegree v = 6 * M.vertexCount`, and
`3 ≤ M.toSimpleGraph.egirth`, then `M.eulerChar = 0 ∧ M.IsTriangulation`. -/
theorem eulerChar_eq_zero_and_isTriangulation
    (hdeg : ∀ v : M.Vertex, 2 ≤ M.vertexDegree v)
    (hχ : 0 ≤ M.eulerChar)
    (hsum : ∑ v : M.Vertex, M.vertexDegree v = 6 * M.vertexCount)
    (hg : 3 ≤ M.toSimpleGraph.egirth) :
    M.eulerChar = 0 ∧ M.IsTriangulation := by
  simpa only [M.isTriangulation_iff, M.isRegularFaceMap_iff] using
    hM.euler_girth_rigidity_exact (k := 3) (a := 6) rfl (by decide) hdeg hχ hsum hg

include hM in
/-- **Euler-Girth Rigidity for Quadrangulations (`a = 4, k = 4`)**: if `M` is simple with minimum
vertex degree `≥ 2`, `0 ≤ M.eulerChar`, `∑ v, M.vertexDegree v = 4 * M.vertexCount`, and
`4 ≤ M.toSimpleGraph.egirth`, then `M.eulerChar = 0 ∧ M.IsQuadrangulation`. -/
theorem eulerChar_eq_zero_and_isQuadrangulation
    (hdeg : ∀ v : M.Vertex, 2 ≤ M.vertexDegree v)
    (hχ : 0 ≤ M.eulerChar)
    (hsum : ∑ v : M.Vertex, M.vertexDegree v = 4 * M.vertexCount)
    (hg : 4 ≤ M.toSimpleGraph.egirth) :
    M.eulerChar = 0 ∧ M.IsQuadrangulation := by
  simpa only [M.isQuadrangulation_iff, M.isRegularFaceMap_iff] using
    hM.euler_girth_rigidity_exact (k := 4) (a := 4) rfl (by decide) hdeg hχ hsum hg

include hM in
/-- **Euler-Girth Rigidity for Hexangulations (`a = 3, k = 6`)**: if `M` is simple with minimum
vertex degree `≥ 2`, `0 ≤ M.eulerChar`, `∑ v, M.vertexDegree v = 3 * M.vertexCount`, and
`6 ≤ M.toSimpleGraph.egirth`, then `M.eulerChar = 0 ∧ M.IsHexangulation`. -/
theorem eulerChar_eq_zero_and_isHexangulation
    (hdeg : ∀ v : M.Vertex, 2 ≤ M.vertexDegree v)
    (hχ : 0 ≤ M.eulerChar)
    (hsum : ∑ v : M.Vertex, M.vertexDegree v = 3 * M.vertexCount)
    (hg : 6 ≤ M.toSimpleGraph.egirth) :
    M.eulerChar = 0 ∧ M.IsHexangulation := by
  simpa only [M.isHexangulation_iff, M.isRegularFaceMap_iff] using
    hM.euler_girth_rigidity_exact (k := 6) (a := 3) rfl (by decide) hdeg hχ hsum hg

end IsSimple

/-! ### Part 6: Concrete `[Nontrivial]` Non-Vacuity Witnesses -/

/-- The `4`-cycle planar ribbon graph on `Fin 8` darts (`4` vertices of degree `2`, `4` edges,
`2` quadrilateral faces). -/
@[expose] def planarSquareCycle : RibbonGraph.{0} where
  D := Fin 8
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := Equiv.mk (![1, 0, 3, 2, 5, 4, 7, 6] : Fin 8 → Fin 8)
    ![1, 0, 3, 2, 5, 4, 7, 6] (by decide) (by decide)
  edgeRev := Equiv.mk (![3, 6, 5, 0, 7, 2, 1, 4] : Fin 8 → Fin 8)
    ![3, 6, 5, 0, 7, 2, 1, 4] (by decide) (by decide)
  isPerfectMatching_edgeRev := by rw [isPerfectMatching_iff]; decide

/-- Positive `[Nontrivial]` witness for `RibbonGraph.IsSimple`: `planarSquareCycle` on `Fin 8`
darts is simple, vertex-bipartite, and has `2`-colorable `toSimpleGraph`. -/
theorem exists_nontrivial_isSimple :
    ∃ (M : RibbonGraph.{0}) (_ : Nontrivial M.D),
      M.IsSimple ∧ M.IsVertexBipartite ∧ M.toSimpleGraph.Colorable 2 := by
  have hsimp : planarSquareCycle.IsSimple := by
    rw [planarSquareCycle.isSimple_iff]
    exact ⟨by decide, by decide⟩
  have hbip : planarSquareCycle.IsVertexBipartite := by
    rw [planarSquareCycle.isVertexBipartite_iff]
    exact ⟨fun v ↦ decide (v = planarSquareCycle.vertexOf (0 : Fin 8) ∨
      v = planarSquareCycle.vertexOf (4 : Fin 8)), by decide⟩
  exact ⟨planarSquareCycle,
    Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 8); decide),
    hsimp, hbip, hsimp.isVertexBipartite_iff_colorable_two.mp hbip⟩

/-- Negative `[Nontrivial]` witness for `RibbonGraph.IsSimple`: `torusTriangulation1` (one vertex,
three self-loops on `Fin 6` darts) is not simple. -/
theorem not_isSimple_torusTriangulation1 :
    Nontrivial torusTriangulation1.D ∧ ¬ torusTriangulation1.IsSimple := by
  refine ⟨Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < Fintype.card (Fin 6); decide),
    fun hsimp ↦ ?_⟩
  have h1 : torusTriangulation1.vertexCount = 1 := vertexCount_torusTriangulation1
  have hsub : Subsingleton torusTriangulation1.Vertex :=
    Fintype.card_le_one_iff_subsingleton.mp (by rw [← torusTriangulation1.vertexCount_def, h1])
  exact hsimp.1 (0 : Fin 6) (Subsingleton.elim _ _)

/-- Concrete `[Nontrivial]` witness for `SimpleGraph.edgeSwap`: on the `4`-cycle over `Fin 4`
(`0 ~ 1 ~ 2 ~ 3 ~ 0`) together with an isolated fifth vertex `4` (`V = Fin 5`), swapping edge
`{0, 1}` to `{0, 4}` yields a `2`-colorable graph of extended girth `⊤ ≥ 4`, decreasing `deg 1`
from `2` to `1`, increasing `deg 4` from `0` to `1`, and keeping `deg 0 = 2`. -/
theorem exists_nontrivial_edgeSwap_witness :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (i j k : Fin 5)
      (_ : G.Adj i j) (_ : i ≠ k) (_ : ¬ G.Adj i k),
      4 ≤ (G.edgeSwap i j k).egirth ∧
      (G.edgeSwap i j k).Colorable 2 ∧
      (G.edgeSwap i j k).degree i = G.degree i ∧
      (G.edgeSwap i j k).degree k = G.degree k + 1 ∧
      (G.edgeSwap i j k).degree j + 1 = G.degree j := by
  classical
  let G : SimpleGraph (Fin 5) :=
    SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 0)}
  have hadj01 : G.Adj 0 1 := by
    simp [G, SimpleGraph.fromEdgeSet_adj]
  have hne04 : (0 : Fin 5) ≠ 4 := by decide
  have hnadj04 : ¬ G.Adj 0 4 := by
    simp [G, SimpleGraph.fromEdgeSet_adj]
  have hnreach : ¬ G.Reachable 0 4 := by
    rintro ⟨w⟩
    have hno4 : ∀ u : Fin 5, ¬ G.Adj u 4 := fun u ↦ by
      fin_cases u <;> simp [G, SimpleGraph.fromEdgeSet_adj]
    cases w.reverse with
    | cons hadj_last _ => exact hno4 _ hadj_last.symm
  have hedist : G.edist 0 4 = ⊤ := SimpleGraph.edist_eq_top_of_not_reachable hnreach
  let colFun : Fin 5 → Fin 2 := ![0, 1, 0, 1, 1]
  let col : G.Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk colFun fun {u v} huv ↦ by
      fin_cases u <;> fin_cases v <;>
        simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_iff] at huv <;>
        revert huv <;> decide
  have hcol04 : col 0 ≠ col 4 := by decide
  have hg4 : 4 ≤ G.egirth := by
    rw [SimpleGraph.le_egirth]
    intro a c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hnot3 : c.length ≠ 3 := fun hlen3 ↦ by
      rcases c with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3', _ | _⟩⟩⟩
      · simp at hlen3
      · simp at hlen3
      · simp at hlen3
      · have h01 := col.valid h1
        have h12 := col.valid h2
        have h20 := col.valid h3'
        have htri : ∀ x y z : Fin 2, x ≠ y → y ≠ z → z ≠ x → False := by decide
        exact htri _ _ _ h01 h12 h20
      · simp at hlen3
    exact Nat.cast_le.mpr (by omega : 4 ≤ c.length)
  refine ⟨G, inferInstance, 0, 1, 4, hadj01, hne04, hnadj04,
    SimpleGraph.four_le_egirth_edgeSwap hg4 (by rw [hedist]; exact le_top),
    SimpleGraph.colorable_two_edgeSwap col hcol04,
    G.degree_edgeSwap_left hadj01 hne04 hnadj04,
    G.degree_edgeSwap_added hadj01 hne04 hnadj04,
    (G.degree_edgeSwap_removed hadj01 hnadj04).1⟩

end SimpleSkeleton

end PaperLib.RibbonGraph
