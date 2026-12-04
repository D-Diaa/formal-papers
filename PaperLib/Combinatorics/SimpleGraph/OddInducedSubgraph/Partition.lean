module

public import PaperLib.Combinatorics.SimpleGraph.OddInducedSubgraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Even Simple Graphs and Odd-Subgraph Vertex Partitions

Develops even simple graphs, tree-edge parity splitting, spanning-tree cycle-swap parity flips,
and Scott's theorem (2001) on partitioning the vertex set of any finite connected graph of even
order into odd induced subgraphs under standard Lean axioms:

1. **Even simple graphs (`PaperLib.SimpleGraph.IsEvenGraph`)**: graphs in which every vertex has
   even degree `Even (G.neighborSet v).ncard`, equivalence with `Even (G.degree v)`, edgeless
   graphs, isomorphism invariance, and incompatibility with `PaperLib.SimpleGraph.IsOddGraph` on
   nonempty types.
2. **Tree-edge parity splitting**:
   `PaperLib.SimpleGraph.IsTree.exists_adj_even_card_reachable_of_not_isOddGraph` shows that if a
   finite tree `T` of even order is not an odd graph, then it possesses an edge `s(u, v)` whose
   removal splits `V` into two nonempty even-order subtrees.
3. **Spanning-tree cycle-swap parity flip**:
   `PaperLib.SimpleGraph.IsTree.exists_isTree_le_not_isOddGraph_of_ne` shows that if a spanning
   tree `T ≤ G` on a finite vertex type is an odd graph and `T ≠ G`, then swapping a non-tree edge
   of `G` with an adjacent edge on the fundamental cycle produces a spanning tree `T' ≤ G` that is
   not an odd graph.
4. **Scott's Theorem (2001)**: every finite connected graph `G` of even order admits a vertex
   partition into nonempty parts inducing odd subgraphs (both as `Set (Set V)` and as
   `Finpartition (Finset.univ : Finset V)`), and hence contains a spanning odd subgraph `H ≤ G`.
5. **Concrete benchmarks**: `cycleGraph 4` is an even graph (not an odd graph), admits an
   odd-subgraph `Finpartition` and spanning odd subgraph, and `(⊤ : SimpleGraph V)` is even on
   nonempty finite `V` iff `Odd (Fintype.card V)`.

## Main declarations

- **Even graphs**: `PaperLib.SimpleGraph.IsEvenGraph`, `PaperLib.SimpleGraph.isEvenGraph_def`,
  `PaperLib.SimpleGraph.isEvenGraph_iff`, `PaperLib.SimpleGraph.isEvenGraph_iff_degree`,
  `PaperLib.SimpleGraph.isEvenGraph_bot`, `PaperLib.SimpleGraph.Iso.isEvenGraph_iff`,
  `PaperLib.SimpleGraph.IsEvenGraph.not_isOddGraph`.
- **Tree parity & cycle-swap lemmas**:
  `PaperLib.SimpleGraph.IsTree.exists_adj_even_card_reachable_of_not_isOddGraph`,
  `PaperLib.SimpleGraph.IsTree.exists_isTree_le_not_isOddGraph_of_ne`.
- **Scott's Theorem (2001)**:
  `PaperLib.SimpleGraph.Connected.exists_set_partition_isOddGraph_induce`,
  `PaperLib.SimpleGraph.Connected.exists_finpartition_isOddGraph_induce`,
  `PaperLib.SimpleGraph.Connected.exists_isOddGraph_le`.
- **Concrete benchmarks**: `PaperLib.SimpleGraph.isEvenGraph_cycleGraph`,
  `PaperLib.SimpleGraph.isEvenGraph_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_isOddGraph_cycleGraph_four`,
  `PaperLib.SimpleGraph.exists_finpartition_isOddGraph_induce_cycleGraph_four`,
  `PaperLib.SimpleGraph.exists_isOddGraph_le_cycleGraph_four`,
  `PaperLib.SimpleGraph.isEvenGraph_top_iff`.

## References

- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, 1998.
- L. Lovász, *Combinatorial Problems and Exercises*, American Mathematical Society, 2007.
- A. J. Radcliffe and A. D. Scott, *Every tree contains a large induced subgraph with all degrees
  odd*, Discrete Mathematics 140 (1995), 275–279.
- A. D. Scott, *On induced subgraphs with all degrees odd*, Graphs and Combinatorics 17 (2001),
  539–553.
- A. Ferber and M. Krivelevich, *Every graph contains a linearly sized induced subgraph with all
  degrees odd*, Advances in Mathematics 406 (2022), 108534.
-/

open SimpleGraph

public section

namespace PaperLib.SimpleGraph

/-! ### 1. Even Simple Graphs -/

section EvenGraphs

variable {V W : Type*}

/-- A simple graph `G` is an **even graph** if every vertex `v` has an even number of neighbors
`(G.neighborSet v).ncard`. -/
@[expose] def IsEvenGraph (G : SimpleGraph V) : Prop :=
  ∀ v : V, Even (G.neighborSet v).ncard

/-- Definitional expansion of `PaperLib.SimpleGraph.IsEvenGraph`. -/
theorem isEvenGraph_def (G : SimpleGraph V) :
    IsEvenGraph G = ∀ v : V, Even (G.neighborSet v).ncard := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsEvenGraph` via `Set.ncard` of every neighbor
set. -/
@[grind =]
theorem isEvenGraph_iff {G : SimpleGraph V} :
    IsEvenGraph G ↔ ∀ v : V, Even (G.neighborSet v).ncard := Iff.rfl

/-- On a finite vertex type with decidable adjacency, `G` is an even graph if and only if every
vertex has even `G.degree`. -/
theorem isEvenGraph_iff_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsEvenGraph G ↔ ∀ v : V, Even (G.degree v) := by
  simp_rw [isEvenGraph_iff, G.ncard_neighborSet]

/-- The edgeless graph `⊥` is an even graph. -/
theorem isEvenGraph_bot : IsEvenGraph (⊥ : SimpleGraph V) := fun v ↦ by
  simp

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsEvenGraph`. -/
theorem Iso.isEvenGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsEvenGraph G ↔ IsEvenGraph H := by
  refine ⟨fun hG w ↦ ?_, fun hH v ↦ ?_⟩
  · rw [← e.apply_symm_apply w, ← e.image_neighborSet,
      Set.ncard_image_of_injective _ e.injective]
    exact hG (e.symm w)
  · rw [← Set.ncard_image_of_injective _ e.injective, e.image_neighborSet]
    exact hH (e v)

/-- On a nonempty vertex type, no graph is both even and odd. -/
theorem IsEvenGraph.not_isOddGraph [Nonempty V] {G : SimpleGraph V} (hG : IsEvenGraph G) :
    ¬ IsOddGraph G := fun hodd ↦
  let ⟨v⟩ := ‹Nonempty V›
  (Nat.not_odd_iff_even.mpr (hG v)) (hodd v)

end EvenGraphs

/-! ### 2. Tree-Edge Parity Splitting -/

section TreeSplitting

variable {V : Type*}

private lemma isTree_induce_reachable_deleteEdges {T : SimpleGraph V} (hT : T.IsTree) {u v : V} :
    (T.induce {w | (T.deleteEdges {s(u, v)}).Reachable u w}).IsTree :=
  { connected :=
      { preconnected := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ by
          obtain ⟨p⟩ := hx.symm.trans hy
          have hp : ∀ z ∈ p.support, z ∈ {w | (T.deleteEdges {s(u, v)}).Reachable u w} :=
            fun z hz ↦ hx.trans (p.reachable_of_mem_support p.start_mem_support hz)
          exact ⟨(p.mapLe (T.deleteEdges_le {s(u, v)})).induce _ (by simpa using hp)⟩
        nonempty := ⟨⟨u, Reachable.rfl⟩⟩ }
    isAcyclic := hT.isAcyclic.induce _ }

private lemma disjoint_reachable_deleteEdges_of_adj {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) :
    Disjoint {w | (T.deleteEdges {s(u, v)}).Reachable u w}
      {w | (T.deleteEdges {s(u, v)}).Reachable v w} := by
  have hbridge : ¬ (T.deleteEdges {s(u, v)}).Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj)
  exact Set.disjoint_left.mpr fun w hwu hwv ↦ hbridge (hwu.trans hwv.symm)

private lemma union_reachable_deleteEdges_of_adj {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} :
    {w | (T.deleteEdges {s(u, v)}).Reachable u w} ∪
      {w | (T.deleteEdges {s(u, v)}).Reachable v w} = Set.univ := by
  classical
  refine Set.eq_univ_iff_forall.mpr fun w ↦ ?_
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u w
  by_cases hmem : s(u, v) ∈ p.edges
  · have hnil : ¬ p.Nil := Walk.edges_eq_nil.not.mp (List.ne_nil_of_mem hmem)
    have hvsnd : v = p.snd := hp.eq_snd_of_mem_edges hmem
    have htrail : (Walk.cons (p.adj_snd hnil) p.tail).IsTrail := by
      rw [p.cons_tail_eq hnil]
      exact hp.isTrail
    have hnot : s(u, v) ∉ p.tail.edges := by
      rw [hvsnd]
      exact ((Walk.isTrail_cons (p.adj_snd hnil) p.tail).mp htrail).2
    refine Or.inr ?_
    have hr : (T.deleteEdges {s(u, v)}).Reachable p.snd w :=
      (p.tail.toDeleteEdge s(u, v) hnot).reachable
    rwa [← hvsnd] at hr
  · exact Or.inl (p.toDeleteEdge s(u, v) hmem).reachable

private lemma pairwiseDisjoint_reachable_deleteEdges {T : SimpleGraph V} (hT : T.IsTree) (x : V) :
    (T.neighborSet x).PairwiseDisjoint
      (fun w ↦ {y | (T.deleteEdges {s(x, w)}).Reachable w y}) := by
  classical
  intro w₁ hw₁ w₂ hw₂ hne
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  have hadj₁ : T.Adj x w₁ := hw₁
  have hadj₂ : T.Adj x w₂ := hw₂
  obtain ⟨q₁, hq₁⟩ := (hy₁ : (T.deleteEdges {s(x, w₁)}).Reachable w₁ y).exists_isPath
  obtain ⟨q₂, hq₂⟩ := (hy₂ : (T.deleteEdges {s(x, w₂)}).Reachable w₂ y).exists_isPath
  let p₁ : T.Walk w₁ y := q₁.mapLe (T.deleteEdges_le {s(x, w₁)})
  let p₂ : T.Walk w₂ y := q₂.mapLe (T.deleteEdges_le {s(x, w₂)})
  have hp₁ : p₁.IsPath := Walk.IsPath.mk' (by simpa [p₁] using hq₁.support_nodup)
  have hp₂ : p₂.IsPath := Walk.IsPath.mk' (by simpa [p₂] using hq₂.support_nodup)
  have hx₁ : x ∉ p₁.support := fun hx ↦ by
    have hsub : (p₁.takeUntil x hx).edges ⊆ p₁.edges := p₁.edges_takeUntil_subset_edges hx
    have hnot₁ : s(x, w₁) ∉ (p₁.takeUntil x hx).edges := fun hmem ↦ by
      have hqmem : s(x, w₁) ∈ q₁.edges := by simpa [p₁] using hsub hmem
      have he := q₁.edges_subset_edgeSet hqmem
      simp at he
    have hr : (T.deleteEdges {s(x, w₁)}).Reachable x w₁ :=
      ((p₁.takeUntil x hx).toDeleteEdge s(x, w₁) hnot₁).reachable.symm
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj₁) hr
  have hx₂ : x ∉ p₂.support := fun hx ↦ by
    have hsub : (p₂.takeUntil x hx).edges ⊆ p₂.edges := p₂.edges_takeUntil_subset_edges hx
    have hnot₂ : s(x, w₂) ∉ (p₂.takeUntil x hx).edges := fun hmem ↦ by
      have hqmem : s(x, w₂) ∈ q₂.edges := by simpa [p₂] using hsub hmem
      have he := q₂.edges_subset_edgeSet hqmem
      simp at he
    have hr : (T.deleteEdges {s(x, w₂)}).Reachable x w₂ :=
      ((p₂.takeUntil x hx).toDeleteEdge s(x, w₂) hnot₂).reachable.symm
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj₂) hr
  have hpath₁ : (Walk.cons hadj₁ p₁).IsPath := hp₁.cons hx₁
  have hpath₂ : (Walk.cons hadj₂ p₂).IsPath := hp₂.cons hx₂
  have heq : Walk.cons hadj₁ p₁ = Walk.cons hadj₂ p₂ :=
    congrArg Subtype.val (hT.isAcyclic.subsingleton_path x y |>.elim ⟨_, hpath₁⟩ ⟨_, hpath₂⟩)
  have hsnd := congrArg Walk.snd heq
  simp only [Walk.snd_cons] at hsnd
  exact hne hsnd

private lemma biUnion_reachable_deleteEdges_eq_compl {T : SimpleGraph V} (hT : T.IsTree) (x : V) :
    (⋃ w ∈ T.neighborSet x, {y | (T.deleteEdges {s(x, w)}).Reachable w y}) = ({x} : Set V)ᶜ := by
  classical
  ext y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_neighborSet, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, fun hyx ↦ ?_⟩
  · rintro ⟨w, hadj, hr⟩ rfl
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj) hr.symm
  · obtain ⟨p, hp⟩ := hT.connected.exists_isPath x y
    have hnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hyx)
    have htrail : (Walk.cons (p.adj_snd hnil) p.tail).IsTrail := by
      rw [p.cons_tail_eq hnil]
      exact hp.isTrail
    have hnot : s(x, p.snd) ∉ p.tail.edges :=
      ((Walk.isTrail_cons (p.adj_snd hnil) p.tail).mp htrail).2
    exact ⟨p.snd, p.adj_snd hnil, (p.tail.toDeleteEdge s(x, p.snd) hnot).reachable⟩

private lemma sum_mod_two_eq_card_mod_two {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, Odd (f i)) : (∑ i ∈ s, f i) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a % 2 = 1 := Nat.odd_iff.mp (hf a (Finset.mem_insert_self a s))
    have hfs : (∑ i ∈ s, f i) % 2 = s.card % 2 :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    omega

private lemma IsTree.isOddGraph_of_forall_adj_odd_ncard [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (heven : Even (Fintype.card V))
    (hodd : ∀ u v : V, T.Adj u v → Odd {w | (T.deleteEdges {s(u, v)}).Reachable v w}.ncard) :
    IsOddGraph T := by
  classical
  intro x
  let B : V → Finset V := fun w ↦
    Finset.univ.filter fun y ↦ (T.deleteEdges {s(x, w)}).Reachable w y
  have hcoe : ∀ w : V, (B w : Set V) = {y | (T.deleteEdges {s(x, w)}).Reachable w y} := by
    intro w; ext y; simp [B]
  have hunion : (T.neighborFinset x).biUnion B = Finset.univ.erase x := by
    ext y
    have hbi := Set.ext_iff.mp (biUnion_reachable_deleteEdges_eq_compl hT x) y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_neighborSet, Set.mem_compl_iff,
      Set.mem_singleton_iff] at hbi
    simp only [B, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_neighborFinset, Finset.mem_erase, and_true]
    simpa [exists_prop] using hbi
  have hdisj : (T.neighborFinset x : Set V).PairwiseDisjoint B := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (B w₁) (B w₂)
    rw [← Finset.disjoint_coe, hcoe w₁, hcoe w₂]
    have hadj₁ : w₁ ∈ T.neighborSet x := (mem_neighborFinset T x w₁).mp hw₁
    have hadj₂ : w₂ ∈ T.neighborSet x := (mem_neighborFinset T x w₂).mp hw₂
    exact pairwiseDisjoint_reachable_deleteEdges hT x hadj₁ hadj₂ hne
  have hsum : (Finset.univ.erase x).card = ∑ w ∈ T.neighborFinset x, (B w).card := by
    rw [← hunion, Finset.card_biUnion fun w₁ hw₁ w₂ hw₂ hne ↦ hdisj hw₁ hw₂ hne]
  have hcard_erase : (Finset.univ.erase x).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hBodd : ∀ w ∈ T.neighborFinset x, Odd (B w).card := fun w hw ↦ by
    have hadj : T.Adj x w := (mem_neighborFinset T x w).mp hw
    have hnc : (B w).card = {y | (T.deleteEdges {s(x, w)}).Reachable w y}.ncard := by
      rw [← Set.ncard_coe_finset, hcoe]
    rw [hnc]
    exact hodd x w hadj
  have hmod := sum_mod_two_eq_card_mod_two (T.neighborFinset x) (fun w ↦ (B w).card) hBodd
  rw [← hsum, hcard_erase, card_neighborFinset_eq_degree] at hmod
  obtain ⟨k, hk⟩ := heven
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hdeg_odd : Odd (T.degree x) := Nat.odd_iff.mpr (by omega)
  rwa [T.ncard_neighborSet]

/-- **Tree-edge parity splitting lemma**: if a finite tree `T` of even order is not an odd graph,
then there is an edge `T.Adj u v` such that deleting `s(u, v)` splits `V` into two nonempty
even-order subtrees. -/
theorem IsTree.exists_adj_even_card_reachable_of_not_isOddGraph [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (heven : Even (Fintype.card V)) (hnot : ¬ IsOddGraph T) :
    ∃ u v : V, T.Adj u v ∧
      let S₁ : Set V := {w | (T.deleteEdges {s(u, v)}).Reachable u w}
      let S₂ : Set V := {w | (T.deleteEdges {s(u, v)}).Reachable v w}
      Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Set.univ ∧ u ∈ S₁ ∧ v ∈ S₂ ∧
        Even S₁.ncard ∧ Even S₂.ncard ∧
        1 ≤ S₁.ncard ∧ S₁.ncard < Fintype.card V ∧
        1 ≤ S₂.ncard ∧ S₂.ncard < Fintype.card V ∧
        (T.induce S₁).IsTree ∧ (T.induce S₂).IsTree := by
  classical
  have hex : ∃ u v : V, T.Adj u v ∧
      Even {w | (T.deleteEdges {s(u, v)}).Reachable v w}.ncard := by
    by_contra hno
    push Not at hno
    exact hnot (IsTree.isOddGraph_of_forall_adj_odd_ncard hT heven fun u v hadj ↦ hno u v hadj)
  obtain ⟨u, v, hadj, hev₂⟩ := hex
  let S₁ : Set V := {w | (T.deleteEdges {s(u, v)}).Reachable u w}
  let S₂ : Set V := {w | (T.deleteEdges {s(u, v)}).Reachable v w}
  have hdisj : Disjoint S₁ S₂ := disjoint_reachable_deleteEdges_of_adj hT hadj
  have hunion : S₁ ∪ S₂ = Set.univ := union_reachable_deleteEdges_of_adj hT
  have hsum : S₁.ncard + S₂.ncard = Fintype.card V := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite S₁) (Set.toFinite S₂), hunion,
      Set.ncard_univ, Nat.card_eq_fintype_card]
  have hev₂' : Even S₂.ncard := hev₂
  have hev₁ : Even S₁.ncard := by
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hev₂'
    exact ⟨a - b, by omega⟩
  have hu₁ : u ∈ S₁ := Reachable.rfl
  have hv₂ : v ∈ S₂ := Reachable.rfl
  have h1_pos : 1 ≤ S₁.ncard := (Set.ncard_pos (Set.toFinite S₁)).mpr ⟨u, hu₁⟩
  have h2_pos : 1 ≤ S₂.ncard := (Set.ncard_pos (Set.toFinite S₂)).mpr ⟨v, hv₂⟩
  have hlt₁ : S₁.ncard < Fintype.card V := by omega
  have hlt₂ : S₂.ncard < Fintype.card V := by omega
  have hT₁ : (T.induce S₁).IsTree := isTree_induce_reachable_deleteEdges hT
  have hT₂ : (T.induce S₂).IsTree := by
    have hS₂_eq : S₂ = {w | (T.deleteEdges {s(v, u)}).Reachable v w} := by
      simp [S₂, Sym2.eq_swap]
    rw [hS₂_eq]
    exact isTree_induce_reachable_deleteEdges hT
  exact ⟨u, v, hadj, hdisj, hunion, hu₁, hv₂, hev₁, hev₂', h1_pos, hlt₁, h2_pos, hlt₂,
    hT₁, hT₂⟩

end TreeSplitting

/-! ### 3. Spanning-Tree Cycle-Swap Parity Flip -/

section CycleSwap

variable {V : Type*}

/-- **Spanning-tree cycle-swap parity flip**: if `T ≤ G` is a spanning tree of a finite graph `G`
such that `IsOddGraph T` and `T ≠ G`, then swapping a non-tree edge of `G` with an adjacent edge on
the fundamental cycle yields a spanning tree `T' ≤ G` with `¬ IsOddGraph T'`. -/
theorem IsTree.exists_isTree_le_not_isOddGraph_of_ne [Finite V] {G T : SimpleGraph V}
    (hT : T.IsTree) (hTG : T ≤ G) (hodd : IsOddGraph T) (hne : T ≠ G) :
    ∃ T' ≤ G, T'.IsTree ∧ ¬ IsOddGraph T' := by
  classical
  have hex : ∃ u v : V, G.Adj u v ∧ ¬ T.Adj u v := by
    by_contra hno
    push Not at hno
    exact hne (le_antisymm hTG hno)
  obtain ⟨u, v, hGuv, hnTuv⟩ := hex
  have huv : u ≠ v := hGuv.ne
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath u v
  have hp_nil : ¬ p.Nil := Walk.not_nil_of_ne huv
  have hp_len : 2 ≤ p.length := by
    by_contra hlt
    have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hp_nil
    have h1 : p.length = 1 := by omega
    have hadj : T.Adj u (p.getVert 1) := p.adj_snd hp_nil
    rw [← h1, Walk.getVert_length] at hadj
    exact hnTuv hadj
  let w : V := p.penultimate
  have hwv : T.Adj w v := p.adj_penultimate hp_nil
  have hwu : w ≠ u := by
    intro hweq
    have h0 := (hp.getVert_eq_start_iff (by omega : p.length - 1 ≤ p.length)).mp hweq
    omega
  have hswv_mem : s(w, v) ∈ p.edges := p.mk_penultimate_end_mem_edges hp_nil
  let T₀ : SimpleGraph V := T.deleteEdges {s(w, v)}
  let T' : SimpleGraph V := T₀ ⊔ edge u v
  have hT'G : T' ≤ G := sup_le ((T.deleteEdges_le _).trans hTG) (by simp [hGuv])
  have hnreach : ¬ T₀.Reachable u v := fun ⟨q⟩ ↦ by
    let q' : T.Walk u v := q.toPath.val.mapLe (T.deleteEdges_le {s(w, v)})
    have hq' : q'.IsPath := Walk.IsPath.mk' (by simp [q'])
    have heq : q' = p :=
      congrArg Subtype.val (hT.isAcyclic.subsingleton_path u v |>.elim ⟨q', hq'⟩ ⟨p, hp⟩)
    have hmem_q : s(w, v) ∈ q.toPath.val.edges := by
      have : s(w, v) ∈ q'.edges := heq ▸ hswv_mem
      simpa [q'] using this
    have he := q.toPath.val.edges_subset_edgeSet hmem_q
    simp [T₀] at he
  have hT'_acyc : T'.IsAcyclic :=
    (hT.isAcyclic.anti (T.deleteEdges_le {s(w, v)})).sup_edge_of_not_reachable hnreach
  have hT₀_edge : T₀.edgeSet.ncard + 1 = T.edgeSet.ncard := by
    have hins : insert s(w, v) T₀.edgeSet = T.edgeSet := by
      rw [edgeSet_deleteEdges]
      exact Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hwv)
    have hnot : s(w, v) ∉ T₀.edgeSet := by simp [T₀]
    rw [← hins, Set.ncard_insert_of_notMem hnot (Set.toFinite T₀.edgeSet)]
  have hT'_edge : T'.edgeSet.ncard = T₀.edgeSet.ncard + 1 := by
    have heq : T'.edgeSet = insert s(u, v) T₀.edgeSet := by
      rw [edgeSet_sup, edgeSet_edge_of_ne huv, Set.union_singleton]
    have hnot : s(u, v) ∉ T₀.edgeSet := fun h ↦ by
      rw [edgeSet_deleteEdges] at h
      exact hnTuv h.1
    rw [heq, Set.ncard_insert_of_notMem hnot (Set.toFinite T₀.edgeSet)]
  have hT'_card : T'.edgeSet.ncard + 1 = Nat.card V := by
    rw [hT'_edge, hT₀_edge]
    exact hT.ncard_edgeSet_add_one
  have hT'_tree : T'.IsTree :=
    isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr ⟨hT'_acyc, hT'_card⟩
  have hT₀_nb : T₀.neighborSet u = T.neighborSet u := by
    ext z
    simp only [mem_neighborSet, T₀, deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
    intro _ hsym
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨huw, _⟩ | ⟨huv', _⟩
    · exact hwu huw.symm
    · exact huv huv'
  have hedge_nb : (edge u v).neighborSet u = {v} := by
    ext z
    simp only [mem_neighborSet, edge_adj, Set.mem_singleton_iff]
    refine ⟨fun ⟨hor, _⟩ ↦ ?_, ?_⟩
    · rcases hor with ⟨_, rfl⟩ | ⟨huv', _⟩
      · rfl
      · exact False.elim (huv huv')
    · rintro rfl
      exact ⟨Or.inl ⟨trivial, rfl⟩, huv⟩
  have hT'_nb : T'.neighborSet u = insert v (T.neighborSet u) := by
    rw [show T' = T₀ ⊔ edge u v from rfl, neighborSet_sup, hT₀_nb, hedge_nb, Set.union_singleton]
  have hv_not : v ∉ T.neighborSet u := hnTuv
  have hT'_ncard : (T'.neighborSet u).ncard = (T.neighborSet u).ncard + 1 := by
    rw [hT'_nb, Set.ncard_insert_of_notMem hv_not (Set.toFinite (T.neighborSet u))]
  have hT'_not_odd : ¬ IsOddGraph T' := fun hT'odd ↦ by
    have h1 := hodd u
    have h2 := hT'odd u
    rw [hT'_ncard] at h2
    obtain ⟨k, hk⟩ := h1
    obtain ⟨m, hm⟩ := h2
    omega
  exact ⟨T', hT'G, hT'_tree, hT'_not_odd⟩

end CycleSwap

/-! ### 4. Scott's Theorem (2001): Odd-Subgraph Vertex Partitions -/

section ScottsTheorem

universe u

private def induceInduceIso {V : Type*} (G : SimpleGraph V) (S : Set V) (A : Set S) :
    (G.induce S).induce A ≃g G.induce (Subtype.val '' A) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    ⟨⟨y.1, ((Classical.choose_spec y.2).2 ▸ (Classical.choose y.2).2)⟩, by
      have hspec := Classical.choose_spec y.2
      have h : Classical.choose y.2 =
          ⟨y.1, (hspec.2 ▸ (Classical.choose y.2).2)⟩ := Subtype.ext hspec.2
      exact h ▸ hspec.1⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv y := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private lemma isOddGraph_induce_image_iff {V : Type*} (G : SimpleGraph V) (S : Set V) (A : Set S) :
    IsOddGraph (G.induce (Subtype.val '' A)) ↔ IsOddGraph ((G.induce S).induce A) :=
  (Iso.isOddGraph_iff (induceInduceIso G S A)).symm

private lemma scott_split_step {n : ℕ}
    (ih : ∀ m < n, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = m → H.Connected → Even m →
        ∃ P : Set (Set W), (∀ S ∈ P, S.Nonempty) ∧ P.PairwiseDisjoint id ∧
          ⋃₀ P = Set.univ ∧ ∀ S ∈ P, IsOddGraph (H.induce S))
    {V : Type u} [Fintype V] {G T : SimpleGraph V}
    (hcard : Fintype.card V = n) (heven : Even n)
    (hTG : T ≤ G) (hT : T.IsTree) (hnot : ¬ IsOddGraph T) :
    ∃ P : Set (Set V), (∀ S ∈ P, S.Nonempty) ∧ P.PairwiseDisjoint id ∧
      ⋃₀ P = Set.univ ∧ ∀ S ∈ P, IsOddGraph (G.induce S) := by
  classical
  obtain ⟨u, v, _, hdisj, hunion, _, _, hev₁, hev₂, _, hlt₁, _, hlt₂, hT₁, hT₂⟩ :=
    IsTree.exists_adj_even_card_reachable_of_not_isOddGraph hT (hcard ▸ heven) hnot
  set S₁ : Set V := {w | (T.deleteEdges {s(u, v)}).Reachable u w}
  set S₂ : Set V := {w | (T.deleteEdges {s(u, v)}).Reachable v w}
  have hcard₁ : Fintype.card S₁ = S₁.ncard := Set.fintypeCard_eq_ncard S₁
  have hcard₂ : Fintype.card S₂ = S₂.ncard := Set.fintypeCard_eq_ncard S₂
  have hconn₁ : (G.induce S₁).Connected :=
    hT₁.connected.mono (SimpleGraph.comap_monotone _ hTG)
  have hconn₂ : (G.induce S₂).Connected :=
    hT₂.connected.mono (SimpleGraph.comap_monotone _ hTG)
  obtain ⟨P₁, hne₁, hdisj₁, hunion₁, hodd₁⟩ :=
    ih (Fintype.card S₁) (hcard ▸ hcard₁ ▸ hlt₁) S₁ (G.induce S₁) rfl hconn₁ (hcard₁ ▸ hev₁)
  obtain ⟨P₂, hne₂, hdisj₂, hunion₂, hodd₂⟩ :=
    ih (Fintype.card S₂) (hcard ▸ hcard₂ ▸ hlt₂) S₂ (G.induce S₂) rfl hconn₂ (hcard₂ ▸ hev₂)
  let Q₁ : Set (Set V) := (fun A : Set S₁ ↦ Subtype.val '' A) '' P₁
  let Q₂ : Set (Set V) := (fun B : Set S₂ ↦ Subtype.val '' B) '' P₂
  refine ⟨Q₁ ∪ Q₂, ?_, ?_, ?_, ?_⟩
  · rintro S (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
    · exact (hne₁ A hA).image _
    · exact (hne₂ B hB).image _
  · rintro X hX Y hY hXY
    rcases hX with ⟨A₁, hA₁, rfl⟩ | ⟨B₁, hB₁, rfl⟩ <;>
      rcases hY with ⟨A₂, hA₂, rfl⟩ | ⟨B₂, hB₂, rfl⟩
    · have hneA : A₁ ≠ A₂ := fun h ↦ hXY (congrArg _ h)
      exact Set.disjoint_image_of_injective Subtype.val_injective (hdisj₁ hA₁ hA₂ hneA)
    · exact hdisj.mono (Subtype.coe_image_subset S₁ A₁) (Subtype.coe_image_subset S₂ B₂)
    · exact hdisj.symm.mono (Subtype.coe_image_subset S₂ B₁) (Subtype.coe_image_subset S₁ A₂)
    · have hneB : B₁ ≠ B₂ := fun h ↦ hXY (congrArg _ h)
      exact Set.disjoint_image_of_injective Subtype.val_injective (hdisj₂ hB₁ hB₂ hneB)
  · rw [Set.sUnion_union, Set.sUnion_image, Set.sUnion_image]
    have hsU₁ : (⋃ A ∈ P₁, (Subtype.val '' A : Set V)) = S₁ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨A, _, y, _, rfl⟩
        exact y.2
      · have hxmem : (⟨x, hx⟩ : S₁) ∈ ⋃₀ P₁ := hunion₁ ▸ Set.mem_univ _
        obtain ⟨A, hAP₁, hxA⟩ := Set.mem_sUnion.mp hxmem
        exact ⟨A, hAP₁, ⟨x, hx⟩, hxA, rfl⟩
    have hsU₂ : (⋃ B ∈ P₂, (Subtype.val '' B : Set V)) = S₂ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨B, _, y, _, rfl⟩
        exact y.2
      · have hxmem : (⟨x, hx⟩ : S₂) ∈ ⋃₀ P₂ := hunion₂ ▸ Set.mem_univ _
        obtain ⟨B, hBP₂, hxB⟩ := Set.mem_sUnion.mp hxmem
        exact ⟨B, hBP₂, ⟨x, hx⟩, hxB, rfl⟩
    rw [hsU₁, hsU₂, hunion]
  · rintro S (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
    · exact (isOddGraph_induce_image_iff G S₁ A).mpr (hodd₁ A hA)
    · exact (isOddGraph_induce_image_iff G S₂ B).mpr (hodd₂ B hB)

private lemma exists_set_partition_isOddGraph_induce_aux :
    ∀ n : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → Even n →
        ∃ P : Set (Set V), (∀ S ∈ P, S.Nonempty) ∧ P.PairwiseDisjoint id ∧
          ⋃₀ P = Set.univ ∧ ∀ S ∈ P, IsOddGraph (G.induce S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hG heven
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    by_cases hodd : IsOddGraph T
    · by_cases heq : T = G
      · have hGodd : IsOddGraph G := heq ▸ hodd
        have : Nonempty V := hG.nonempty
        refine ⟨{Set.univ}, fun S hS ↦ (Set.mem_singleton_iff.mp hS) ▸ Set.univ_nonempty,
          Set.pairwiseDisjoint_singleton _ _, Set.sUnion_singleton _, fun S hS ↦ ?_⟩
        rw [Set.mem_singleton_iff.mp hS]
        exact (Iso.isOddGraph_iff G.induceUnivIso).mpr hGodd
      · obtain ⟨T', hT'G, hT', hT'_not⟩ :=
          IsTree.exists_isTree_le_not_isOddGraph_of_ne hT hTG hodd heq
        exact scott_split_step ih hcard heven hT'G hT' hT'_not
    · exact scott_split_step ih hcard heven hTG hT hodd

/-- **Scott's Theorem (2001)** (`Set`-partition form): if `G` is a finite connected simple graph
of even order, then its vertex set admits a partition into nonempty parts each inducing an odd
subgraph of `G`. -/
theorem Connected.exists_set_partition_isOddGraph_induce {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (heven : Even (Fintype.card V)) :
    ∃ P : Set (Set V), (∀ S ∈ P, S.Nonempty) ∧ P.PairwiseDisjoint id ∧
      ⋃₀ P = Set.univ ∧ ∀ S ∈ P, IsOddGraph (G.induce S) :=
  exists_set_partition_isOddGraph_induce_aux (Fintype.card V) V G rfl hG heven

/-- **Scott's Theorem (2001)** (`Finpartition` form): if `G` is a finite connected simple graph of
even order, then there exists a `Finpartition` of `Finset.univ` whose parts all induce odd
subgraphs of `G`. -/
theorem Connected.exists_finpartition_isOddGraph_induce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (heven : Even (Fintype.card V)) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      ∀ P ∈ π.parts, IsOddGraph (G.induce (P : Set V)) := by
  classical
  obtain ⟨P, hne, hdisj, hunion, hodd⟩ :=
    Connected.exists_set_partition_isOddGraph_induce hG heven
  let Pfin : Finset (Set V) := (Set.toFinite P).toFinset
  let parts : Finset (Finset V) := Pfin.image fun S ↦ S.toFinset
  have hexu : ∀ a ∈ (Finset.univ : Finset V), ∃! t ∈ parts, a ∈ t := fun a _ ↦ by
    have ha : a ∈ ⋃₀ P := hunion ▸ Set.mem_univ a
    obtain ⟨S, hSP, haS⟩ := Set.mem_sUnion.mp ha
    refine ⟨S.toFinset, ⟨Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hSP),
      Set.mem_toFinset.mpr haS⟩, fun t ⟨htparts, hat⟩ ↦ ?_⟩
    obtain ⟨S', hS'Pfin, rfl⟩ := Finset.mem_image.mp htparts
    have hS'P : S' ∈ P := (Set.Finite.mem_toFinset _).mp hS'Pfin
    have haS' : a ∈ S' := Set.mem_toFinset.mp hat
    have hSS' : S' = S := by
      by_contra hne'
      exact Set.disjoint_left.mp (hdisj hS'P hSP hne') haS' haS
    simp [hSS']
  have hnotbot : ∅ ∉ parts := fun hmem ↦ by
    obtain ⟨S, hSPfin, hemp⟩ := Finset.mem_image.mp hmem
    have hSP : S ∈ P := (Set.Finite.mem_toFinset _).mp hSPfin
    have hS_emp : S = ∅ := Set.toFinset_eq_empty.mp hemp
    exact (hne S hSP).ne_empty hS_emp
  refine ⟨Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _) hexu hnotbot,
    fun Q hQ ↦ ?_⟩
  obtain ⟨S, hSPfin, rfl⟩ := Finset.mem_image.mp hQ
  have hSP : S ∈ P := (Set.Finite.mem_toFinset _).mp hSPfin
  rw [Set.coe_toFinset]
  exact hodd S hSP

/-- **Scott's Theorem (2001)** (spanning odd subgraph corollary): every finite connected simple
graph `G` of even order contains a spanning odd subgraph `H ≤ G`. -/
theorem Connected.exists_isOddGraph_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (heven : Even (Fintype.card V)) :
    ∃ H ≤ G, IsOddGraph H := by
  obtain ⟨P, _, hdisj, hunion, hodd⟩ :=
    Connected.exists_set_partition_isOddGraph_induce hG heven
  let H : SimpleGraph V := ⨆ S : P, (G.induce S.1).spanningCoe
  refine ⟨H, iSup_le fun S ↦ G.spanningCoe_induce_le S.1, fun v ↦ ?_⟩
  obtain ⟨S, hSP, hvS⟩ := Set.mem_sUnion.mp (hunion ▸ Set.mem_univ v : v ∈ ⋃₀ P)
  have hnb : H.neighborSet v = Subtype.val '' (G.induce S).neighborSet ⟨v, hvS⟩ := by
    ext w
    simp only [H, neighborSet_iSup, Set.mem_iUnion, mem_neighborSet, map_adj,
      Function.Embedding.coe_subtype, Subtype.exists, induce_adj, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨S', hS'P, a, ha, b, hb, hadj, rfl, rfl⟩
      have hSS' : S' = S := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hS'P hSP hne) ha hvS
      subst hSS'
      exact ⟨b, hb, hadj, rfl⟩
    · rintro ⟨b, hb, hadj, rfl⟩
      exact ⟨S, hSP, v, hvS, b, hb, hadj, rfl, rfl⟩
  rw [hnb, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact hodd S hSP ⟨v, hvS⟩

end ScottsTheorem

/-! ### 5. Concrete Benchmarks -/

section Benchmarks

/-- Every cycle graph $C_n$ with $n \ge 3$ is an even graph. -/
theorem isEvenGraph_cycleGraph {n : ℕ} (hn : 3 ≤ n) : IsEvenGraph (cycleGraph n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [isEvenGraph_iff_degree]
  intro v
  rw [cycleGraph_degree_three_le]
  exact even_two

/-- The $4$-cycle $C_4$ (`cycleGraph 4`) is an even graph. -/
theorem isEvenGraph_cycleGraph_four : IsEvenGraph (cycleGraph 4) :=
  isEvenGraph_cycleGraph (by decide)

/-- The $4$-cycle $C_4$ (`cycleGraph 4`) is not an odd graph. -/
theorem not_isOddGraph_cycleGraph_four : ¬ IsOddGraph (cycleGraph 4) :=
  isEvenGraph_cycleGraph_four.not_isOddGraph

/-- The $4$-cycle $C_4$ admits a vertex `Finpartition` into parts inducing odd subgraphs. -/
theorem exists_finpartition_isOddGraph_induce_cycleGraph_four :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 4)),
      ∀ P ∈ π.parts, IsOddGraph ((cycleGraph 4).induce (P : Set (Fin 4))) :=
  Connected.exists_finpartition_isOddGraph_induce connected_cycleGraph_add_one (by decide)

/-- The $4$-cycle $C_4$ contains a spanning odd subgraph `H ≤ cycleGraph 4`. -/
theorem exists_isOddGraph_le_cycleGraph_four :
    ∃ H ≤ cycleGraph 4, IsOddGraph H :=
  Connected.exists_isOddGraph_le connected_cycleGraph_add_one (by decide)

/-- On a nonempty finite vertex type `V`, the complete graph `⊤` is an even graph if and only if
`Odd (Fintype.card V)`. -/
theorem isEvenGraph_top_iff {V : Type*} [Fintype V] [Nonempty V] :
    IsEvenGraph (⊤ : SimpleGraph V) ↔ Odd (Fintype.card V) := by
  classical
  rw [isEvenGraph_iff_degree]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  refine ⟨fun h ↦ ?_, fun hodd v ↦ ?_⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hev := h v
    rw [complete_graph_degree] at hev
    obtain ⟨k, hk⟩ := hev
    exact ⟨k, by omega⟩
  · rw [complete_graph_degree]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩

end Benchmarks

end PaperLib.SimpleGraph
