/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Complete `k`-Partite Graphs, Singleton Parts, and Spanning Star Subgraphs

This module develops (in Lean with standard Lean axioms) complete `k`-partite simple graphs with
`k ≥ 2` nonempty disjoint parts, singleton parts, universal vertices, and spanning star subgraphs.

Whereas `SimpleGraph.IsCompleteMultipartite` characterizes complete multipartite graphs by the
transitivity of non-adjacency—thereby admitting the degenerate `1`-partite empty graph `⊥`—
standard textbook conventions (e.g., Diestel, *Graph Theory*, p. 17) define a complete `k`-partite
graph as one partitioned into `k ≥ 2` nonempty pairwise-disjoint independent sets with all
cross-part edges present. We formalize this nondegenerate notion, establish its equivalence with
`IsCompleteMultipartite` plus the existence of at least one edge, prove uniqueness of parts via
non-adjacency classes, and characterize complete `k`-partite graphs possessing a singleton part
both by universal vertices and (for nontrivial vertex types) by spanning star subgraphs.

## Main declarations

- `SimpleGraph.IsCompleteKPartite`, `SimpleGraph.isCompleteKPartite_def`,
  `SimpleGraph.isCompleteKPartite_iff`, `SimpleGraph.IsCompleteKPartite.isCompleteMultipartite`,
  `SimpleGraph.IsCompleteKPartite.exists_adj`, `SimpleGraph.IsCompleteKPartite.nontrivial`,
  `SimpleGraph.isCompleteKPartite_iff_isCompleteMultipartite_and_exists_adj`: complete `k`-partite
  graphs (`k ≥ 2` nonempty disjoint parts) and their equivalence with edge-nonempty complete
  multipartite graphs.
- `SimpleGraph.IsCompleteKPartite.part_eq_iff_not_adj`,
  `SimpleGraph.IsCompleteKPartite.part_eq_setOf_not_adj`,
  `SimpleGraph.IsCompleteKPartite.part_eq_singleton_iff_isUniversal`: non-adjacency recovery of
  parts and equivalence between singleton parts and universal vertices in any complete `k`-partite
  partition.
- `SimpleGraph.HasSingletonPart`, `SimpleGraph.hasSingletonPart_def`,
  `SimpleGraph.hasSingletonPart_iff`, `SimpleGraph.HasSingletonPart.isCompleteKPartite`,
  `SimpleGraph.isCompleteKPartite_hasSingletonPart_iff_exists_isUniversal`: complete `k`-partite
  graphs with at least one singleton part and their universal-vertex characterization.
- `SimpleGraph.IsUniversal.exists_spanning_isStar`,
  `SimpleGraph.exists_spanning_isStar_iff_exists_isUniversal`,
  `SimpleGraph.hasSingletonPart_iff_isCompleteKPartite_and_exists_spanning_isStar`,
  `SimpleGraph.IsCompleteMultipartite.hasSingletonPart_iff_exists_spanning_isStar`: equivalence
  between universal vertices, spanning star subgraphs, and singleton parts on nontrivial vertex
  types.
- `SimpleGraph.Iso.isCompleteKPartite_iff`, `SimpleGraph.Iso.hasSingletonPart_iff`: invariance of
  `IsCompleteKPartite` and `HasSingletonPart` under graph isomorphism.
- `SimpleGraph.hasSingletonPart_completeBipartiteGraph_unit_fin_two`,
  `SimpleGraph.exists_spanning_isStar_completeBipartiteGraph_unit_fin_two`,
  `SimpleGraph.isCompleteKPartite_completeEquipartiteGraph_two_two`,
  `SimpleGraph.not_hasSingletonPart_completeEquipartiteGraph_two_two`,
  `SimpleGraph.not_exists_spanning_isStar_completeEquipartiteGraph_two_two`,
  `SimpleGraph.isCompleteMultipartite_bot_fin_two`,
  `SimpleGraph.not_isCompleteKPartite_bot_fin_two`: concrete nontrivial positive and negative
  witnesses separating `IsCompleteMultipartite`, `IsCompleteKPartite`, and `HasSingletonPart`.
-/

public section

universe u v

namespace SimpleGraph

/-! ### 1. Complete `k`-Partite Graphs (`k ≥ 2`) and Part Recovery -/

section CompleteKPartite

/-- A simple graph `G` on `V` is *complete `k`-partite* (with `k ≥ 2`) if `V` admits a partition
indexed by a nontrivial type `ι` into nonempty pairwise-disjoint subsets `P i` such that two
vertices are adjacent if and only if they belong to distinct parts. -/
def IsCompleteKPartite {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (ι : Type u) (_ : Nontrivial ι) (P : ι → Set V),
    (∀ i, (P i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = Set.univ ∧
    ∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ P i ∧ v ∈ P j

/-- Definitional expansion of `SimpleGraph.IsCompleteKPartite`. -/
theorem isCompleteKPartite_def {V : Type u} (G : SimpleGraph V) :
    G.IsCompleteKPartite =
      ∃ (ι : Type u) (_ : Nontrivial ι) (P : ι → Set V),
        (∀ i, (P i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (⋃ i, P i) = Set.univ ∧
        ∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ P i ∧ v ∈ P j := by rfl

/-- Logical characterization of `SimpleGraph.IsCompleteKPartite`. -/
@[simp, grind =]
theorem isCompleteKPartite_iff {V : Type u} (G : SimpleGraph V) :
    G.IsCompleteKPartite ↔
      ∃ (ι : Type u) (_ : Nontrivial ι) (P : ι → Set V),
        (∀ i, (P i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (⋃ i, P i) = Set.univ ∧
        ∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ P i ∧ v ∈ P j := by rfl

/-- In any complete `k`-partite partition `P : ι → Set V` of `G`, two vertices belong to a common
part if and only if they are non-adjacent in `G`. -/
theorem IsCompleteKPartite.part_eq_iff_not_adj {V : Type*} {G : SimpleGraph V} {ι : Type*}
    (P : ι → Set V) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hcov : (⋃ i, P i) = Set.univ)
    (hadj : ∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ P i ∧ v ∈ P j) (u v : V) :
    (∃ i, u ∈ P i ∧ v ∈ P i) ↔ ¬ G.Adj u v := by
  constructor
  · rintro ⟨i, hu, hv⟩ hG
    obtain ⟨i', j', hne, hu', hv'⟩ := (hadj u v).mp hG
    have hi : i' = i := by
      by_contra h
      exact Set.disjoint_left.mp (hdisj i' i h) hu' hu
    have hj : j' = i := by
      by_contra h
      exact Set.disjoint_left.mp (hdisj j' i h) hv' hv
    exact hne (hi.trans hj.symm)
  · intro hnadj
    have hu_mem : u ∈ ⋃ i, P i := hcov.symm ▸ Set.mem_univ u
    have hv_mem : v ∈ ⋃ i, P i := hcov.symm ▸ Set.mem_univ v
    obtain ⟨i, hu⟩ := Set.mem_iUnion.mp hu_mem
    obtain ⟨j, hv⟩ := Set.mem_iUnion.mp hv_mem
    by_cases hij : i = j
    · exact ⟨i, hu, hij ▸ hv⟩
    · exact False.elim (hnadj ((hadj u v).mpr ⟨i, j, hij, hu, hv⟩))

/-- In any complete `k`-partite partition `P : ι → Set V` of `G`, the part containing `u` equals
the set of vertices non-adjacent to `u`. -/
theorem IsCompleteKPartite.part_eq_setOf_not_adj {V : Type*} {G : SimpleGraph V} {ι : Type*}
    (P : ι → Set V) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hcov : (⋃ i, P i) = Set.univ)
    (hadj : ∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ P i ∧ v ∈ P j)
    {i : ι} {u : V} (hu : u ∈ P i) :
    P i = {v : V | ¬ G.Adj u v} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [← IsCompleteKPartite.part_eq_iff_not_adj P hdisj hcov hadj u v]
  constructor
  · intro hv
    exact ⟨i, hu, hv⟩
  · rintro ⟨j, hu', hv'⟩
    by_cases hij : j = i
    · exact hij ▸ hv'
    · exact False.elim (Set.disjoint_left.mp (hdisj j i hij) hu' hu)

/-- In any complete `k`-partite partition `P : ι → Set V` of `G`, a part `P i` equals the
singleton `{c}` if and only if `c ∈ P i` and `c` is a universal vertex of `G`. -/
theorem IsCompleteKPartite.part_eq_singleton_iff_isUniversal {V : Type*} {G : SimpleGraph V}
    {ι : Type*} (P : ι → Set V) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hcov : (⋃ i, P i) = Set.univ)
    (hadj : ∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ P i ∧ v ∈ P j) (i : ι) (c : V) :
    P i = {c} ↔ c ∈ P i ∧ G.IsUniversal c := by
  constructor
  · intro hP
    have hc : c ∈ P i := hP ▸ Set.mem_singleton c
    refine ⟨hc, fun w hne ↦ ?_⟩
    by_contra hnadj
    have hw : w ∈ P i := by
      rw [IsCompleteKPartite.part_eq_setOf_not_adj P hdisj hcov hadj hc]
      exact hnadj
    rw [hP, Set.mem_singleton_iff] at hw
    exact hne hw.symm
  · rintro ⟨hc, huniv⟩
    rw [IsCompleteKPartite.part_eq_setOf_not_adj P hdisj hcov hadj hc]
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hnadj
      by_contra hne
      exact hnadj (huniv (Ne.symm hne))
    · rintro rfl
      exact G.loopless.irrefl w

/-- Every complete `k`-partite graph is complete multipartite. -/
theorem IsCompleteKPartite.isCompleteMultipartite {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCompleteKPartite) : G.IsCompleteMultipartite := by
  rcases hG with ⟨ι, _, P, _, hdisj, hcov, hadj⟩
  refine ⟨fun u v w huv hvw ↦ ?_⟩
  obtain ⟨i, hu, hv⟩ := (IsCompleteKPartite.part_eq_iff_not_adj P hdisj hcov hadj u v).mpr huv
  obtain ⟨j, hv', hw⟩ := (IsCompleteKPartite.part_eq_iff_not_adj P hdisj hcov hadj v w).mpr hvw
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj i j hne) hv hv'
  exact (IsCompleteKPartite.part_eq_iff_not_adj P hdisj hcov hadj u w).mp ⟨i, hu, hij ▸ hw⟩

/-- Every complete `k`-partite graph contains at least one edge. -/
theorem IsCompleteKPartite.exists_adj {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCompleteKPartite) : ∃ u v : V, G.Adj u v := by
  rcases hG with ⟨ι, hnt, P, hne, _, _, hadj⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨u, hu⟩ := hne i
  obtain ⟨v, hv⟩ := hne j
  exact ⟨u, v, (hadj u v).mpr ⟨i, j, hij, hu, hv⟩⟩

/-- The vertex type of any complete `k`-partite graph is nontrivial. -/
theorem IsCompleteKPartite.nontrivial {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCompleteKPartite) : Nontrivial V := by
  obtain ⟨u, v, huv⟩ := hG.exists_adj
  exact ⟨⟨u, v, huv.ne⟩⟩

/-- A simple graph is complete `k`-partite (`k ≥ 2`) if and only if it is complete multipartite
and contains at least one edge. -/
theorem isCompleteKPartite_iff_isCompleteMultipartite_and_exists_adj {V : Type u}
    {G : SimpleGraph V} :
    G.IsCompleteKPartite ↔ G.IsCompleteMultipartite ∧ ∃ u v : V, G.Adj u v := by
  constructor
  · exact fun hG ↦ ⟨hG.isCompleteMultipartite, hG.exists_adj⟩
  · rintro ⟨hm, u₀, v₀, hadj₀⟩
    let s := hm.setoid
    let ι : Type u := Quotient s
    have hnt : Nontrivial ι := by
      refine ⟨⟨Quotient.mk s u₀, Quotient.mk s v₀, fun heq ↦ ?_⟩⟩
      exact Quotient.exact heq hadj₀
    let P : ι → Set V := fun c ↦ {x : V | Quotient.mk s x = c}
    refine ⟨ι, hnt, P, ?_, ?_, ?_, ?_⟩
    · intro c
      obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      exact ⟨x, rfl⟩
    · intro c₁ c₂ hne
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
      exact hx₁.symm.trans hx₂
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨Quotient.mk s x, rfl⟩
    · intro u v
      constructor
      · intro huv
        refine ⟨Quotient.mk s u, Quotient.mk s v, ?_, rfl, rfl⟩
        intro heq
        exact Quotient.exact heq huv
      · rintro ⟨c₁, c₂, hne, hu, hv⟩
        change Quotient.mk s u = c₁ at hu
        change Quotient.mk s v = c₂ at hv
        by_contra hnadj
        have heq : Quotient.mk s u = Quotient.mk s v := Quotient.sound hnadj
        exact hne (hu.symm.trans (heq.trans hv))

end CompleteKPartite

/-! ### 2. Singleton Parts and Universal Vertices -/

section SingletonPart

/-- A simple graph `G` *has a singleton part* if `G` admits a complete `k`-partite partition
(`k ≥ 2`) in which at least one part is a singleton `{c}`. -/
def HasSingletonPart {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (ι : Type u) (_ : Nontrivial ι) (P : ι → Set V),
    (∀ i, (P i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
    (⋃ i, P i) = Set.univ ∧
    (∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ P i ∧ v ∈ P j) ∧
    ∃ i : ι, ∃ c : V, P i = {c}

/-- Definitional expansion of `SimpleGraph.HasSingletonPart`. -/
theorem hasSingletonPart_def {V : Type u} (G : SimpleGraph V) :
    G.HasSingletonPart =
      ∃ (ι : Type u) (_ : Nontrivial ι) (P : ι → Set V),
        (∀ i, (P i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (⋃ i, P i) = Set.univ ∧
        (∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ P i ∧ v ∈ P j) ∧
        ∃ i : ι, ∃ c : V, P i = {c} := by rfl

/-- Logical characterization of `SimpleGraph.HasSingletonPart`. -/
@[simp, grind =]
theorem hasSingletonPart_iff {V : Type u} (G : SimpleGraph V) :
    G.HasSingletonPart ↔
      ∃ (ι : Type u) (_ : Nontrivial ι) (P : ι → Set V),
        (∀ i, (P i).Nonempty) ∧
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        (⋃ i, P i) = Set.univ ∧
        (∀ u v : V, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ P i ∧ v ∈ P j) ∧
        ∃ i : ι, ∃ c : V, P i = {c} := by rfl

/-- Every graph satisfying `SimpleGraph.HasSingletonPart` is complete `k`-partite. -/
theorem HasSingletonPart.isCompleteKPartite {V : Type u} {G : SimpleGraph V}
    (hG : G.HasSingletonPart) : G.IsCompleteKPartite := by
  rcases hG with ⟨ι, hnt, P, hne, hdisj, hcov, hadj, _⟩
  exact ⟨ι, hnt, P, hne, hdisj, hcov, hadj⟩

/-- A simple graph has a singleton part in a complete `k`-partite partition if and only if it is
complete `k`-partite and possesses a universal vertex. -/
theorem isCompleteKPartite_hasSingletonPart_iff_exists_isUniversal {V : Type u}
    {G : SimpleGraph V} :
    G.HasSingletonPart ↔ G.IsCompleteKPartite ∧ ∃ c : V, G.IsUniversal c := by
  constructor
  · rintro ⟨ι, hnt, P, hne, hdisj, hcov, hadj, i, c, hPi⟩
    refine ⟨⟨ι, hnt, P, hne, hdisj, hcov, hadj⟩, c, ?_⟩
    exact ((IsCompleteKPartite.part_eq_singleton_iff_isUniversal P hdisj hcov hadj i c).mp hPi).2
  · rintro ⟨⟨ι, hnt, P, hne, hdisj, hcov, hadj⟩, c, hc⟩
    have hc_mem : c ∈ ⋃ i, P i := hcov.symm ▸ Set.mem_univ c
    obtain ⟨i, hci⟩ := Set.mem_iUnion.mp hc_mem
    refine ⟨ι, hnt, P, hne, hdisj, hcov, hadj, i, c, ?_⟩
    exact (IsCompleteKPartite.part_eq_singleton_iff_isUniversal P hdisj hcov hadj i c).mpr
      ⟨hci, hc⟩

end SingletonPart

/-! ### 3. Spanning Star Subgraph Characterizations -/

section SpanningStar

/-- Every universal vertex `c` of `G` induces a spanning star subgraph of `G`. -/
theorem IsUniversal.exists_spanning_isStar {V : Type*} {G : SimpleGraph V} {c : V}
    (hc : G.IsUniversal c) : ∃ S : G.Subgraph, S.IsSpanning ∧ S.IsStar := by
  refine ⟨G.toSubgraph (starGraph c) (starGraph_le_iff.mpr hc),
    toSubgraph.isSpanning (starGraph c) (starGraph_le_iff.mpr hc), ?_⟩
  rw [Subgraph.isStar_iff_exists_center]
  refine ⟨c, Set.mem_univ c, fun u v ↦ ?_⟩
  simp only [toSubgraph_adj, toSubgraph_verts, starGraph_adj, Set.mem_univ, true_and]

/-- A simple graph `G` admits a spanning star subgraph if and only if `G` admits a universal
vertex. -/
theorem exists_spanning_isStar_iff_exists_isUniversal {V : Type*} {G : SimpleGraph V} :
    (∃ S : G.Subgraph, S.IsSpanning ∧ S.IsStar) ↔ ∃ c : V, G.IsUniversal c := by
  constructor
  · rintro ⟨S, hspan, hstar⟩
    rw [Subgraph.isStar_iff_exists_center] at hstar
    rcases hstar with ⟨c, _, hc⟩
    refine ⟨c, fun w hne ↦ ?_⟩
    exact S.adj_sub ((hc c w).mpr ⟨hspan c, hspan w, hne, Or.inl rfl⟩)
  · rintro ⟨c, hc⟩
    exact hc.exists_spanning_isStar

/-- A simple graph `G` has a singleton part in a complete `k`-partite partition if and only if `G`
is complete `k`-partite and admits a spanning star subgraph. -/
theorem hasSingletonPart_iff_isCompleteKPartite_and_exists_spanning_isStar {V : Type u}
    {G : SimpleGraph V} :
    G.HasSingletonPart ↔ G.IsCompleteKPartite ∧ ∃ S : G.Subgraph, S.IsSpanning ∧ S.IsStar := by
  rw [isCompleteKPartite_hasSingletonPart_iff_exists_isUniversal,
    exists_spanning_isStar_iff_exists_isUniversal]

/-- On a nontrivial vertex type `V`, a complete multipartite graph `G` has a singleton part in a
complete `k`-partite partition if and only if `G` admits a spanning star subgraph. -/
theorem IsCompleteMultipartite.hasSingletonPart_iff_exists_spanning_isStar {V : Type u}
    [Nontrivial V] {G : SimpleGraph V} (hG : G.IsCompleteMultipartite) :
    G.HasSingletonPart ↔ ∃ S : G.Subgraph, S.IsSpanning ∧ S.IsStar := by
  rw [hasSingletonPart_iff_isCompleteKPartite_and_exists_spanning_isStar]
  refine ⟨fun h ↦ h.2, fun hstar ↦ ⟨?_, hstar⟩⟩
  obtain ⟨c, hc⟩ := exists_spanning_isStar_iff_exists_isUniversal.mp hstar
  obtain ⟨w, hw⟩ := exists_ne c
  exact isCompleteKPartite_iff_isCompleteMultipartite_and_exists_adj.mpr ⟨hG, c, w, hc hw.symm⟩

end SpanningStar

/-! ### 4. Graph Isomorphism Invariance -/

section IsoInvariance

private lemma isCompleteMultipartite_of_iso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hH : H.IsCompleteMultipartite) : G.IsCompleteMultipartite :=
  hH.comap e.toEmbedding

private lemma isUniversal_of_iso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {c : V}
    (hc : G.IsUniversal c) : H.IsUniversal (e c) := by
  intro w hne
  have hne' : c ≠ e.symm w := fun heq ↦ hne (by simpa using congrArg e heq)
  simpa using e.map_rel_iff.mpr (hc hne')

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsCompleteKPartite`. -/
theorem Iso.isCompleteKPartite_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCompleteKPartite ↔ H.IsCompleteKPartite := by
  rw [isCompleteKPartite_iff_isCompleteMultipartite_and_exists_adj,
    isCompleteKPartite_iff_isCompleteMultipartite_and_exists_adj]
  constructor
  · rintro ⟨hm, u, v, hadj⟩
    exact ⟨isCompleteMultipartite_of_iso e.symm hm, e u, e v, e.map_rel_iff.mpr hadj⟩
  · rintro ⟨hm, u, v, hadj⟩
    exact ⟨isCompleteMultipartite_of_iso e hm, e.symm u, e.symm v, e.symm.map_rel_iff.mpr hadj⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasSingletonPart`. -/
theorem Iso.hasSingletonPart_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasSingletonPart ↔ H.HasSingletonPart := by
  rw [isCompleteKPartite_hasSingletonPart_iff_exists_isUniversal,
    isCompleteKPartite_hasSingletonPart_iff_exists_isUniversal, e.isCompleteKPartite_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact ⟨e c, isUniversal_of_iso e hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨e.symm c, isUniversal_of_iso e.symm hc⟩

end IsoInvariance

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive singleton-part witness: the complete bipartite graph `K_{1,2}`
(`completeBipartiteGraph Unit (Fin 2)`) has a singleton part. -/
theorem hasSingletonPart_completeBipartiteGraph_unit_fin_two :
    (completeBipartiteGraph Unit (Fin 2)).HasSingletonPart := by
  rw [isCompleteKPartite_hasSingletonPart_iff_exists_isUniversal]
  refine ⟨?_, Sum.inl (), ?_⟩
  · rw [isCompleteKPartite_iff_isCompleteMultipartite_and_exists_adj]
    exact ⟨IsCompleteMultipartite.completeBipartiteGraph Unit (Fin 2),
      Sum.inl (), Sum.inr 0, by simp⟩
  · rintro (⟨⟨⟩⟩ | b) hne
    · exact False.elim (hne rfl)
    · simp

/-- Positive spanning-star witness: `completeBipartiteGraph Unit (Fin 2)` admits a spanning star
subgraph. -/
theorem exists_spanning_isStar_completeBipartiteGraph_unit_fin_two :
    ∃ S : (completeBipartiteGraph Unit (Fin 2)).Subgraph, S.IsSpanning ∧ S.IsStar := by
  have h : HasSingletonPart (completeBipartiteGraph Unit (Fin 2)) :=
    hasSingletonPart_completeBipartiteGraph_unit_fin_two
  exact (hasSingletonPart_iff_isCompleteKPartite_and_exists_spanning_isStar.mp h).2

/-- Positive complete `k`-partite witness: the complete equipartite graph `K_{2,2}`
(`completeEquipartiteGraph 2 2`) is complete `k`-partite. -/
theorem isCompleteKPartite_completeEquipartiteGraph_two_two :
    (completeEquipartiteGraph 2 2).IsCompleteKPartite := by
  rw [isCompleteKPartite_iff_isCompleteMultipartite_and_exists_adj]
  refine ⟨?_, (0, 0), (1, 0), by decide⟩
  exact isCompleteMultipartite_of_iso completeEquipartiteGraph.completeMultipartiteGraph
    (completeMultipartiteGraph.isCompleteMultipartite _)

/-- Negative singleton-part witness: `completeEquipartiteGraph 2 2` has no singleton part. -/
theorem not_hasSingletonPart_completeEquipartiteGraph_two_two :
    ¬ (completeEquipartiteGraph 2 2).HasSingletonPart := by
  rw [isCompleteKPartite_hasSingletonPart_iff_exists_isUniversal]
  rintro ⟨_, c, hc⟩
  let w : Fin 2 × Fin 2 := (c.1, ⟨1 - c.2.1, by omega⟩)
  have hne : c ≠ w := by
    intro heq
    have h2 : c.2.1 = 1 - c.2.1 := congrArg (fun p : Fin 2 × Fin 2 ↦ p.2.1) heq
    omega
  have hadj : (completeEquipartiteGraph 2 2).Adj c w := hc hne
  exact (completeEquipartiteGraph_adj.mp hadj) rfl

/-- Negative spanning-star witness: `completeEquipartiteGraph 2 2` admits no spanning star
subgraph. -/
theorem not_exists_spanning_isStar_completeEquipartiteGraph_two_two :
    ¬ ∃ S : (completeEquipartiteGraph 2 2).Subgraph, S.IsSpanning ∧ S.IsStar := by
  rw [exists_spanning_isStar_iff_exists_isUniversal]
  rintro ⟨c, hc⟩
  exact not_hasSingletonPart_completeEquipartiteGraph_two_two
    (isCompleteKPartite_hasSingletonPart_iff_exists_isUniversal.mpr
      ⟨isCompleteKPartite_completeEquipartiteGraph_two_two, c, hc⟩)

/-- Degenerate `1`-partite witness: the empty graph `⊥` on `Fin 2` is complete multipartite. -/
theorem isCompleteMultipartite_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).IsCompleteMultipartite :=
  IsCompleteMultipartite.bot

/-- Negative complete `k`-partite witness: the empty graph `⊥` on `Fin 2` is not complete
`k`-partite (`k ≥ 2`). -/
theorem not_isCompleteKPartite_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsCompleteKPartite := by
  rw [isCompleteKPartite_iff_isCompleteMultipartite_and_exists_adj]
  rintro ⟨_, u, v, hadj⟩
  exact hadj

end Witnesses

end SimpleGraph
