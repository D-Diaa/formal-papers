/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Graph $s$-Plexes and the $s$-Plex Number

This module develops the combinatorial theory of $s$-plexes (the degree-based clique relaxation
introduced by Seidman and Foster) and the $s$-plex number $w_s^p(G)$ on simple graphs
(`SimpleGraph V`), proved under standard Lean axioms.

For a positive integer $s$, a subset of vertices $S \subseteq V$ is an **$s$-plex** in $G$ if every
vertex $v \in S$ has at most $s - 1$ non-neighbors within $S$ (equivalently, on a finite set $S$,
every $v \in S$ is adjacent in $G$ to at least $|S| - s$ vertices of $S$, or the induced complement
graph $G^{\mathrm{c}}[S]$ has maximum degree at most $s - 1$). In particular, $1$-plexes coincide
with cliques, every subset of an $s$-plex is an $s$-plex (heredity), and the $s$-plex property is
monotone in both $s$ and the edge set of $G$ and invariant under graph embeddings and isomorphisms.
On a finite vertex type $V$, `PaperLib.SimpleGraph.sPlexNum G s` denotes the maximum cardinality
$w_s^p(G)$ of an $s$-plex in $G$.

## Main declarations

- **`s`-plexes on general graphs**: `PaperLib.SimpleGraph.IsSPlex`,
  `PaperLib.SimpleGraph.isSPlex_def`, `PaperLib.SimpleGraph.isSPlex_iff`,
  `PaperLib.SimpleGraph.IsSPlex.card_le`, `PaperLib.SimpleGraph.IsSPlex.subset`,
  `PaperLib.SimpleGraph.IsSPlex.mono_s`, `PaperLib.SimpleGraph.IsSPlex.mono`,
  `PaperLib.SimpleGraph.isSPlex_empty`, `PaperLib.SimpleGraph.isSPlex_one_iff_isClique`,
  `PaperLib.SimpleGraph.IsClique.isSPlex`, `PaperLib.SimpleGraph.isSPlex_singleton`,
  `PaperLib.SimpleGraph.isSPlex_top`, `PaperLib.SimpleGraph.isSPlex_of_card_le`,
  `PaperLib.SimpleGraph.isSPlex_bot_finset_iff`,
  `PaperLib.SimpleGraph.IsSPlex.cliqueFreeOn_compl`,
  `PaperLib.SimpleGraph.Embedding.isSPlex_iff`, `PaperLib.SimpleGraph.Iso.isSPlex_iff`,
  `PaperLib.SimpleGraph.Iso.isSPlex_preimage_iff`, `PaperLib.SimpleGraph.isSPlex_induce_iff`,
  `PaperLib.SimpleGraph.isSPlex_induce_univ_iff`.
- **Finite, neighborhood-cardinality, complement-degree, and clique-completion characterizations**:
  `PaperLib.SimpleGraph.isSPlex_finset_iff`, `PaperLib.SimpleGraph.instDecidableIsSPlexCoe`,
  `PaperLib.SimpleGraph.isSPlex_finset_iff_adj_card`,
  `PaperLib.SimpleGraph.IsSPlex.card_le_degree_add`,
  `PaperLib.SimpleGraph.isSPlex_iff_compl_degree_le`,
  `PaperLib.SimpleGraph.isSPlex_iff_compl_maxDegree_le`,
  `PaperLib.SimpleGraph.IsClique.isSPlex_of_sup_degree_le`,
  `PaperLib.SimpleGraph.induce_eq_compl_induce_of_le_compl_of_sup_isClique`,
  `PaperLib.SimpleGraph.sup_spanningCoe_compl_induce_isClique`,
  `PaperLib.SimpleGraph.IsSPlex.degree_spanningCoe_compl_induce_le`,
  `PaperLib.SimpleGraph.isSPlex_iff_exists_le_compl_isClique`.
- **The `s`-plex number**: `PaperLib.SimpleGraph.sPlexNum`, `PaperLib.SimpleGraph.sPlexNum_def`,
  `PaperLib.SimpleGraph.card_le_sPlexNum`, `PaperLib.SimpleGraph.sPlexNum_le_iff`,
  `PaperLib.SimpleGraph.exists_finset_isSPlex_card_eq_sPlexNum`,
  `PaperLib.SimpleGraph.le_sPlexNum_iff`, `PaperLib.SimpleGraph.sPlexNum_mono_s`,
  `PaperLib.SimpleGraph.sPlexNum_mono`, `PaperLib.SimpleGraph.sPlexNum_one_eq_cliqueNum`,
  `PaperLib.SimpleGraph.cliqueNum_le_sPlexNum`, `PaperLib.SimpleGraph.cliqueFree_of_sPlexNum_lt`,
  `PaperLib.SimpleGraph.one_le_sPlexNum`,
  `PaperLib.SimpleGraph.exists_isSPlex_card_eq_sPlexNum`,
  `PaperLib.SimpleGraph.sPlexNum_of_isEmpty`, `PaperLib.SimpleGraph.sPlexNum_le_card`,
  `PaperLib.SimpleGraph.min_card_le_sPlexNum`, `PaperLib.SimpleGraph.sPlexNum_eq_card_iff`,
  `PaperLib.SimpleGraph.sPlexNum_top`, `PaperLib.SimpleGraph.sPlexNum_bot`,
  `PaperLib.SimpleGraph.sPlexNum_le_maxDegree_add`, `PaperLib.SimpleGraph.Embedding.sPlexNum_le`,
  `PaperLib.SimpleGraph.sPlexNum_induce_le`, `PaperLib.SimpleGraph.Iso.sPlexNum_eq`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.isSPlex_two_pathGraph_four`,
  `PaperLib.SimpleGraph.not_isSPlex_two_pathGraph_four_univ`,
  `PaperLib.SimpleGraph.sPlexNum_pathGraph_four_two`,
  `PaperLib.SimpleGraph.isSPlex_two_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_isSPlex_two_cycleGraph_five_univ`,
  `PaperLib.SimpleGraph.sPlexNum_cycleGraph_five_two`.

## References

- S. B. Seidman and B. L. Foster, *A graph-theoretic generalization of the clique concept*,
  J. Math. Sociol. 6 (1978), 139–154, doi:10.1080/0022250x.1978.9989883.
- M. M. Halldórsson and J. Radhakrishnan, *Greed is good: Approximating independent sets in
  sparse and bounded-degree graphs*, Algorithmica 18 (1997), 145–163, doi:10.1007/bf02523693.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, vol. 184, Springer, 1998,
  doi:10.1007/978-1-4612-0619-4.
-/

public section

open Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Graph `s`-Plexes on General Vertex Types -/

section IsSPlex

variable {V W : Type*}

/-- For a positive integer `s`, a vertex subset `S : Set V` is an **`s`-plex** in `G` if for every
vertex `v ∈ S`, every finite subset `T : Finset V` of `S` consisting of vertices distinct from and
nonadjacent to `v` has cardinality at most `s - 1`. -/
@[expose] def IsSPlex (G : SimpleGraph V) (s : ℕ) (S : Set V) : Prop :=
  ∀ v ∈ S, ∀ T : Finset V, (T : Set V) ⊆ S → (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) → #T ≤ s - 1

/-- Definitional expansion of `PaperLib.SimpleGraph.IsSPlex`. -/
theorem isSPlex_def (G : SimpleGraph V) (s : ℕ) (S : Set V) :
    IsSPlex G s S = (∀ v ∈ S, ∀ T : Finset V, (T : Set V) ⊆ S →
      (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) → #T ≤ s - 1) :=
  rfl

/-- Characterization of `PaperLib.SimpleGraph.IsSPlex` in terms of finite non-neighbor subsets in
`S`. -/
@[grind =]
theorem isSPlex_iff {G : SimpleGraph V} {s : ℕ} {S : Set V} :
    IsSPlex G s S ↔ ∀ v ∈ S, ∀ T : Finset V, (T : Set V) ⊆ S →
      (∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) → #T ≤ s - 1 :=
  Iff.rfl

/-- Elimination rule for `PaperLib.SimpleGraph.IsSPlex`: any finite subset `T ⊆ S` of
non-neighbors of `v ∈ S` has cardinality at most `s - 1`. -/
theorem IsSPlex.card_le {G : SimpleGraph V} {s : ℕ} {S : Set V} (h : IsSPlex G s S)
    {v : V} (hv : v ∈ S) {T : Finset V} (hTS : (T : Set V) ⊆ S)
    (hT : ∀ u ∈ T, u ≠ v ∧ ¬ G.Adj v u) : #T ≤ s - 1 :=
  h v hv T hTS hT

/-- Heredity of `s`-plexes: every subset of an `s`-plex is an `s`-plex. -/
@[gcongr]
theorem IsSPlex.subset {G : SimpleGraph V} {s : ℕ} {S T : Set V} (hTS : T ⊆ S)
    (hS : IsSPlex G s S) : IsSPlex G s T :=
  fun v hv U hUT hU ↦ hS v (hTS hv) U (hUT.trans hTS) hU

/-- Monotonicity of `s`-plexes in the relaxation parameter `s`. -/
@[gcongr]
theorem IsSPlex.mono_s {G : SimpleGraph V} {s₁ s₂ : ℕ} {S : Set V} (hs : s₁ ≤ s₂)
    (h : IsSPlex G s₁ S) : IsSPlex G s₂ S :=
  fun v hv T hTS hT ↦ (h v hv T hTS hT).trans (Nat.sub_le_sub_right hs 1)

/-- Monotonicity of `s`-plexes with respect to adding edges (`G ≤ H`). -/
@[gcongr]
theorem IsSPlex.mono {G H : SimpleGraph V} {s : ℕ} {S : Set V} (hGH : G ≤ H)
    (h : IsSPlex G s S) : IsSPlex H s S :=
  fun v hv T hTS hT ↦ h v hv T hTS fun u hu ↦ ⟨(hT u hu).1, fun hadj ↦ (hT u hu).2 (hGH hadj)⟩

/-- The empty vertex set is an `s`-plex in every graph for every `s`. -/
theorem isSPlex_empty {G : SimpleGraph V} {s : ℕ} : IsSPlex G s ∅ :=
  fun _ hv ↦ (Set.notMem_empty _ hv).elim

/-- A vertex subset is a `1`-plex if and only if it is a clique. -/
theorem isSPlex_one_iff_isClique {G : SimpleGraph V} {S : Set V} :
    IsSPlex G 1 S ↔ G.IsClique S := by
  rw [isSPlex_iff, isClique_iff]
  refine ⟨fun h v hv u hu hvu ↦ ?_, fun h v hv T hTS hT ↦ ?_⟩
  · by_contra hnot
    have hsub : (({u} : Finset V) : Set V) ⊆ S := by simpa using hu
    have hcard := h v hv {u} hsub fun w hw ↦ by
      rw [mem_singleton.mp hw]
      exact ⟨hvu.symm, hnot⟩
    simp at hcard
  · have hempty : T = ∅ := eq_empty_of_forall_notMem fun u hu ↦
      (hT u hu).2 (h hv (hTS hu) (hT u hu).1.symm)
    simp [hempty]

/-- Every clique in `G` is an `s`-plex for any `1 ≤ s`. -/
theorem IsClique.isSPlex {G : SimpleGraph V} {s : ℕ} {S : Set V} (hs : 1 ≤ s)
    (h : G.IsClique S) : IsSPlex G s S :=
  (isSPlex_one_iff_isClique.mpr h).mono_s hs

/-- Every singleton vertex set `{v}` is an `s`-plex for any `1 ≤ s`. -/
theorem isSPlex_singleton {G : SimpleGraph V} {s : ℕ} {v : V} (hs : 1 ≤ s) :
    IsSPlex G s {v} :=
  IsClique.isSPlex hs (G.isClique_singleton v)

/-- In the complete graph `⊤`, every vertex set is an `s`-plex for every `s`. -/
theorem isSPlex_top {s : ℕ} {S : Set V} : IsSPlex (⊤ : SimpleGraph V) s S := by
  intro v _ T _ hT
  have hempty : T = ∅ := eq_empty_of_forall_notMem fun u hu ↦
    (hT u hu).2 (by simpa using (hT u hu).1.symm)
  simp [hempty]

/-- Any finite vertex set `S` of cardinality at most `s` is an `s`-plex in every graph. -/
theorem isSPlex_of_card_le {G : SimpleGraph V} {s : ℕ} {S : Finset V} (hcard : #S ≤ s) :
    IsSPlex G s (S : Set V) := by
  classical
  intro v hv T hTS hT
  have hsub : T ⊆ S.erase v := fun u hu ↦ mem_erase.mpr ⟨(hT u hu).1, hTS hu⟩
  have hle : #T ≤ #(S.erase v) := card_le_card hsub
  rw [card_erase_of_mem hv] at hle
  exact hle.trans (Nat.sub_le_sub_right hcard 1)

/-- In the empty graph `⊥`, a finite set `S` is an `s`-plex (`1 ≤ s`) if and only if `#S ≤ s`. -/
theorem isSPlex_bot_finset_iff {s : ℕ} {S : Finset V} (hs : 1 ≤ s) :
    IsSPlex (⊥ : SimpleGraph V) s (S : Set V) ↔ #S ≤ s := by
  classical
  refine ⟨fun h ↦ ?_, isSPlex_of_card_le⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact Nat.zero_le s
  · have hle := h v hv (S.erase v)
      (coe_subset.mpr (erase_subset v S))
      (fun u hu ↦ ⟨(mem_erase.mp hu).1, not_false⟩)
    rw [card_erase_of_mem hv] at hle
    have hpos : 1 ≤ #S := card_pos.mpr ⟨v, hv⟩
    omega

/-- Every `s`-plex (`1 ≤ s`) in `G` is `(s + 1)`-clique-free in `Gᶜ` (contains no `s + 1` pairwise
nonadjacent vertices of `G`). -/
theorem IsSPlex.cliqueFreeOn_compl {G : SimpleGraph V} {s : ℕ} {S : Set V}
    (hs : 1 ≤ s) (h : IsSPlex G s S) : Gᶜ.CliqueFreeOn S (s + 1) := by
  classical
  intro T hTS hT
  have hpos : 0 < #T := by rw [hT.card_eq]; omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  have hle := h v (hTS hv) (T.erase v) ((coe_subset.mpr (erase_subset v T)).trans hTS) fun u hu ↦
    ⟨(mem_erase.mp hu).1, (hT.isClique hv (mem_erase.mp hu).2 (mem_erase.mp hu).1.symm).2⟩
  rw [card_erase_of_mem hv, hT.card_eq] at hle
  omega

/-- Graph embeddings preserve and reflect `s`-plexes on images of vertex sets. -/
theorem Embedding.isSPlex_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {s : ℕ} {S : Set V} : IsSPlex H s (f '' S) ↔ IsSPlex G s S := by
  refine ⟨fun h v hv T hTS hT ↦ ?_, fun h w hw T' hT'S hT' ↦ ?_⟩
  · let T' : Finset W := T.map f.toEmbedding
    have hsub : (T' : Set W) ⊆ f '' S := by
      rw [coe_map]
      exact Set.image_mono hTS
    have hcard := h (f v) (Set.mem_image_of_mem f hv) T' hsub fun w hw ↦ by
      rcases mem_map.mp hw with ⟨u, hu, rfl⟩
      exact ⟨f.injective.ne (hT u hu).1, mt f.map_adj_iff.mp (hT u hu).2⟩
    simpa [T'] using hcard
  · rcases hw with ⟨v, hv, rfl⟩
    let T : Finset V := T'.preimage f f.injective.injOn
    have hmap : T.map f.toEmbedding = T' := by
      ext x
      simp only [T, mem_map, mem_preimage]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ?_⟩
      rcases hT'S hx with ⟨u, _, rfl⟩
      exact ⟨u, hx, rfl⟩
    have hsub : (T : Set V) ⊆ S := fun u hu ↦ by
      rcases hT'S (mem_preimage.mp hu) with ⟨u', hu', hfu⟩
      exact f.injective hfu ▸ hu'
    have hcard := h v hv T hsub fun u hu ↦ by
      have hfu := hT' (f u) (mem_preimage.mp hu)
      exact ⟨fun huv ↦ hfu.1 (congrArg f huv), mt f.map_adj_iff.mpr hfu.2⟩
    rwa [← hmap, card_map]

/-- Graph isomorphisms preserve and reflect `s`-plexes under direct image. -/
theorem Iso.isSPlex_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {s : ℕ} {S : Set V} : IsSPlex H s (e '' S) ↔ IsSPlex G s S :=
  Embedding.isSPlex_iff e.toEmbedding

/-- Graph isomorphisms preserve and reflect `s`-plexes under preimage. -/
theorem Iso.isSPlex_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {s : ℕ} {T : Set W} : IsSPlex G s (e ⁻¹' T) ↔ IsSPlex H s T := by
  rw [← Iso.isSPlex_iff e, e.surjective.image_preimage]

/-- A subset `T` of `S` is an `s`-plex in the induced graph `G.induce S` if and only if its
ambient image `Subtype.val '' T` is an `s`-plex in `G`. -/
theorem isSPlex_induce_iff {G : SimpleGraph V} {s : ℕ} {S : Set V} {T : Set S} :
    IsSPlex (G.induce S) s T ↔ IsSPlex G s (Subtype.val '' T) :=
  (Embedding.isSPlex_iff (Embedding.induce S)).symm

/-- The entire vertex type of `G.induce S` is an `s`-plex if and only if `S` is an `s`-plex in
`G`. -/
theorem isSPlex_induce_univ_iff {G : SimpleGraph V} {s : ℕ} {S : Set V} :
    IsSPlex (G.induce S) s Set.univ ↔ IsSPlex G s S := by
  rw [isSPlex_induce_iff, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]

end IsSPlex

/-! ### 2. Finite, Neighborhood-Cardinality, Complement-Degree, and Completion APIs -/

section FiniteSPlex

variable {V : Type*}

/-- Finite characterization of an `s`-plex on `S : Finset V`: every vertex `v ∈ S` has at most
`s - 1` non-neighbors in `S`. -/
theorem isSPlex_finset_iff {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {s : ℕ} {S : Finset V} :
    IsSPlex G s (S : Set V) ↔ ∀ v ∈ S, #(S.filter fun u ↦ u ≠ v ∧ ¬ G.Adj v u) ≤ s - 1 := by
  rw [isSPlex_iff]
  refine ⟨fun h v hv ↦ h v hv _ (coe_subset.mpr (filter_subset _ S))
      fun u hu ↦ (mem_filter.mp hu).2,
    fun h v hv T hTS hT ↦ ?_⟩
  have hsub : T ⊆ S.filter fun u ↦ u ≠ v ∧ ¬ G.Adj v u :=
    fun u hu ↦ mem_filter.mpr ⟨hTS hu, hT u hu⟩
  exact (card_le_card hsub).trans (h v hv)

/-- Decidability of `PaperLib.SimpleGraph.IsSPlex G s (S : Set V)` for finite subsets
`S : Finset V` when equality on `V` and adjacency in `G` are decidable. -/
instance instDecidableIsSPlexCoe (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (s : ℕ) (S : Finset V) : Decidable (IsSPlex G s (S : Set V)) :=
  decidable_of_iff' _ isSPlex_finset_iff

/-- Adjacency-count characterization of a finite `s`-plex (`1 ≤ s`): `S : Finset V` is an `s`-plex
in `G` if and only if every vertex `v ∈ S` has at least `#S - s` neighbors inside `S`. -/
theorem isSPlex_finset_iff_adj_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : ℕ} (hs : 1 ≤ s) {S : Finset V} :
    IsSPlex G s (S : Set V) ↔ ∀ v ∈ S, #S - s ≤ #(S.filter (G.Adj v)) := by
  classical
  rw [isSPlex_finset_iff]
  refine forall₂_congr fun v hv ↦ ?_
  have hadj_eq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
    ext u
    simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_, huS⟩, hadj⟩ ↦ ⟨huS, hadj⟩, fun ⟨huS, hadj⟩ ↦ ⟨⟨hadj.ne', huS⟩, hadj⟩⟩
  have hnonadj_eq :
      (S.erase v).filter (fun u ↦ ¬ G.Adj v u) = S.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u) := by
    ext u
    simp only [mem_filter, mem_erase, and_assoc, and_left_comm]
  have hpart := card_filter_add_card_filter_not (s := S.erase v) (p := G.Adj v)
  rw [hadj_eq, hnonadj_eq, card_erase_of_mem hv] at hpart
  have hpos : 1 ≤ #S := card_pos.mpr ⟨v, hv⟩
  omega

/-- Degree bound for members of a finite `s`-plex (`1 ≤ s`): if `v ∈ S` and `S` is an `s`-plex,
then `#S ≤ G.degree v + s`. -/
theorem IsSPlex.card_le_degree_add {G : SimpleGraph V} {s : ℕ} {S : Finset V} {v : V}
    [Fintype (G.neighborSet v)] (hs : 1 ≤ s) (hS : IsSPlex G s (S : Set V)) (hv : v ∈ S) :
    #S ≤ G.degree v + s := by
  classical
  have hadj : #S - s ≤ #(S.filter (G.Adj v)) := (isSPlex_finset_iff_adj_card hs).mp hS v hv
  have hsub : S.filter (G.Adj v) ⊆ G.neighborFinset v := fun u hu ↦
    (G.mem_neighborFinset v u).mpr (mem_filter.mp hu).2
  have hdeg : #(S.filter (G.Adj v)) ≤ G.degree v := card_le_card hsub
  omega

/-- Complement-degree characterization of an `s`-plex: `S : Set V` is an `s`-plex in `G` if and
only if every vertex in the induced complement graph `Gᶜ.induce S` has degree at most `s - 1`. -/
theorem isSPlex_iff_compl_degree_le {G : SimpleGraph V} {s : ℕ} {S : Set V}
    [∀ v : S, Fintype ((Gᶜ.induce S).neighborSet v)] :
    IsSPlex G s S ↔ ∀ v : S, (Gᶜ.induce S).degree v ≤ s - 1 := by
  rw [isSPlex_iff]
  refine ⟨fun h v ↦ ?_, fun h v hv T hTS hT ↦ ?_⟩
  · let T : Finset V := ((Gᶜ.induce S).neighborFinset v).map (Function.Embedding.subtype _)
    have hsub : (T : Set V) ⊆ S := fun u hu ↦ by
      rcases mem_map.mp hu with ⟨w, _, rfl⟩
      exact w.2
    have hcard := h v.1 v.2 T hsub fun u hu ↦ by
      rcases mem_map.mp hu with ⟨w, hw, rfl⟩
      have hadj : Gᶜ.Adj v.1 w.1 := (mem_neighborFinset (Gᶜ.induce S) v w).mp hw
      exact ⟨hadj.ne.symm, hadj.2⟩
    simpa [T, card_neighborFinset_eq_degree] using hcard
  · let emb : {u // u ∈ T} ↪ S :=
      ⟨fun u ↦ ⟨u.1, hTS u.2⟩, by
        intro a b hab
        exact Subtype.ext (Subtype.mk.inj hab)⟩
    let T' : Finset S := T.attach.map emb
    have hsub : T' ⊆ (Gᶜ.induce S).neighborFinset ⟨v, hv⟩ := fun w hw ↦ by
      rcases mem_map.mp hw with ⟨u, _, rfl⟩
      rw [mem_neighborFinset, induce_adj, compl_adj]
      exact ⟨(hT u.1 u.2).1.symm, (hT u.1 u.2).2⟩
    have hle : #T' ≤ (Gᶜ.induce S).degree ⟨v, hv⟩ := card_le_card hsub
    simpa [T'] using hle.trans (h ⟨v, hv⟩)

/-- Maximum-degree characterization of a finite `s`-plex via `Gᶜ.induce S`: `S` is an `s`-plex in
`G` if and only if `(Gᶜ.induce S).maxDegree ≤ s - 1`. -/
theorem isSPlex_iff_compl_maxDegree_le {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {s : ℕ} {S : Set V} [Fintype S] :
    IsSPlex G s S ↔ (Gᶜ.induce S).maxDegree ≤ s - 1 := by
  rw [isSPlex_iff_compl_degree_le]
  exact ⟨(Gᶜ.induce S).maxDegree_le_of_forall_degree_le (s - 1),
    fun h v ↦ ((Gᶜ.induce S).degree_le_maxDegree v).trans h⟩

/-- If `S` is a clique in `G ⊔ H` where every vertex of `S` has degree at most `s - 1` in `H`,
then `S` is an `s`-plex in `G`. -/
theorem IsClique.isSPlex_of_sup_degree_le {G H : SimpleGraph V} {s : ℕ} {S : Set V}
    [∀ v, Fintype (H.neighborSet v)] (hClique : (G ⊔ H).IsClique S)
    (hdeg : ∀ v ∈ S, H.degree v ≤ s - 1) : IsSPlex G s S := by
  intro v hv T hTS hT
  have hsub : T ⊆ H.neighborFinset v := fun u hu ↦ by
    rw [mem_neighborFinset]
    have hsup : (G ⊔ H).Adj v u := hClique hv (hTS hu) (hT u hu).1.symm
    rw [sup_adj] at hsup
    exact hsup.resolve_left (hT u hu).2
  exact (card_le_card hsub).trans (hdeg v hv)

/-- If `H ≤ Gᶜ` completes `S` into a clique of `G ⊔ H`, then `H` induces precisely the complement
graph `Gᶜ.induce S` on `S` (every missing edge of `G` inside `S` belongs to `H`). -/
theorem induce_eq_compl_induce_of_le_compl_of_sup_isClique {G H : SimpleGraph V} {S : Set V}
    (hH : H ≤ Gᶜ) (hClique : (G ⊔ H).IsClique S) : H.induce S = Gᶜ.induce S := by
  ext u v
  simp only [induce_adj]
  refine ⟨fun h ↦ hH h, fun h ↦ ?_⟩
  have hsup : (G ⊔ H).Adj u.1 v.1 := hClique u.2 v.2 h.ne
  rw [sup_adj] at hsup
  exact hsup.resolve_left h.2

/-- Adding the missing edges `(Gᶜ.induce S).spanningCoe` of `S` turns `S` into a clique of
`G ⊔ (Gᶜ.induce S).spanningCoe`. -/
theorem sup_spanningCoe_compl_induce_isClique (G : SimpleGraph V) (S : Set V) :
    (G ⊔ (Gᶜ.induce S).spanningCoe).IsClique S := by
  intro u hu v hv huv
  rw [sup_adj]
  by_cases hadj : G.Adj u v
  · exact Or.inl hadj
  · exact Or.inr ⟨huv, ⟨u, hu⟩, ⟨v, hv⟩, ⟨huv, hadj⟩, rfl, rfl⟩

/-- Degree bound on the canonical missing-edge completion `(Gᶜ.induce S).spanningCoe` of an
`s`-plex `S`: every vertex `v : V` has degree at most `s - 1` in `(Gᶜ.induce S).spanningCoe`. -/
theorem IsSPlex.degree_spanningCoe_compl_induce_le {G : SimpleGraph V} {s : ℕ} {S : Set V}
    [∀ v, Fintype (((Gᶜ.induce S).spanningCoe).neighborSet v)]
    (hS : IsSPlex G s S) (v : V) : ((Gᶜ.induce S).spanningCoe).degree v ≤ s - 1 := by
  by_cases hv : v ∈ S
  · have hsub : (((Gᶜ.induce S).spanningCoe).neighborFinset v : Set V) ⊆ S := fun u hu ↦ by
      have hadj := (mem_neighborFinset ((Gᶜ.induce S).spanningCoe) v u).mp hu
      rcases hadj with ⟨_, _, w, _, _, rfl⟩
      exact w.2
    refine hS v hv (((Gᶜ.induce S).spanningCoe).neighborFinset v) hsub fun u hu ↦ ?_
    have hadj := (mem_neighborFinset ((Gᶜ.induce S).spanningCoe) v u).mp hu
    have hc : Gᶜ.Adj v u := Gᶜ.spanningCoe_induce_le S hadj
    exact ⟨hc.ne.symm, hc.2⟩
  · have hempty : ((Gᶜ.induce S).spanningCoe).neighborFinset v = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu ↦ hv ?_
      have hadj := (mem_neighborFinset ((Gᶜ.induce S).spanningCoe) v u).mp hu
      rcases hadj with ⟨_, w, _, _, rfl, _⟩
      exact w.2
    rw [← card_neighborFinset_eq_degree, hempty]
    simp

/-- Missing-edge completion characterization of `PaperLib.SimpleGraph.IsSPlex`: `S` is an
`s`-plex in `G` if and only if there exists a subgraph `H ≤ Gᶜ` whose neighborhoods have finite
subsets of cardinality at most `s - 1` and such that `S` is a clique in `G ⊔ H`. -/
theorem isSPlex_iff_exists_le_compl_isClique {G : SimpleGraph V} {s : ℕ} {S : Set V} :
    IsSPlex G s S ↔
      ∃ H : SimpleGraph V, H ≤ Gᶜ ∧
        (∀ v, ∀ T : Finset V, (T : Set V) ⊆ H.neighborSet v → #T ≤ s - 1) ∧
        (G ⊔ H).IsClique S := by
  refine ⟨fun hS ↦ ⟨(Gᶜ.induce S).spanningCoe, Gᶜ.spanningCoe_induce_le S, ?_,
      sup_spanningCoe_compl_induce_isClique G S⟩,
    fun ⟨H, _, hdeg, hClique⟩ v hv T hTS hT ↦ ?_⟩
  · intro v T hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · simp
    · rcases hT hu₀ with ⟨_, w, _, _, rfl, _⟩
      have hsub : (T : Set V) ⊆ S := fun u hu ↦ by
        rcases hT hu with ⟨_, _, z, _, _, rfl⟩
        exact z.2
      refine hS w.1 w.2 T hsub fun u hu ↦ ?_
      have hc : Gᶜ.Adj w.1 u := Gᶜ.spanningCoe_induce_le S (hT hu)
      exact ⟨hc.ne.symm, hc.2⟩
  · refine hdeg v T fun u hu ↦ ?_
    have hsup : (G ⊔ H).Adj v u := hClique hv (hTS hu) (hT u hu).1.symm
    rw [sup_adj] at hsup
    exact hsup.resolve_left (hT u hu).2

end FiniteSPlex

/-! ### 3. The `s`-Plex Number `w_s^p(G)` -/

section SPlexNum

variable {V W : Type*}

/-- The **`s`-plex number** $w_s^p(G)$ of a finite simple graph `G`: the maximum cardinality of a
finite `s`-plex `S : Finset V` in `G`. -/
noncomputable def sPlexNum (G : SimpleGraph V) [Fintype V] (s : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset V).powerset.filter fun S : Finset V ↦
    IsSPlex G s (S : Set V)).sup Finset.card

/-- Definitional expansion of `PaperLib.SimpleGraph.sPlexNum` over any `DecidablePred` instance
for finite `s`-plexes. -/
theorem sPlexNum_def (G : SimpleGraph V) [Fintype V] (s : ℕ)
    [DecidablePred fun S : Finset V ↦ IsSPlex G s (S : Set V)] :
    sPlexNum G s =
      ((Finset.univ : Finset V).powerset.filter fun S : Finset V ↦
        IsSPlex G s (S : Set V)).sup Finset.card := by
  unfold sPlexNum
  congr 1
  ext S
  simp

/-- Every finite `s`-plex in `G` has cardinality at most `sPlexNum G s`. -/
theorem card_le_sPlexNum {G : SimpleGraph V} [Fintype V] {s : ℕ} {S : Finset V}
    (hS : IsSPlex G s (S : Set V)) : #S ≤ sPlexNum G s := by
  classical
  rw [sPlexNum_def]
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hS⟩)

/-- `sPlexNum G s` is bounded above by `k` if and only if every finite `s`-plex in `G` has
cardinality at most `k`. -/
theorem sPlexNum_le_iff {G : SimpleGraph V} [Fintype V] {s k : ℕ} :
    sPlexNum G s ≤ k ↔ ∀ S : Finset V, IsSPlex G s (S : Set V) → #S ≤ k := by
  classical
  rw [sPlexNum_def, Finset.sup_le_iff]
  refine ⟨fun h S hS ↦ h S (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hS⟩),
    fun h S hS ↦ h S (mem_filter.mp hS).2⟩

/-- Every finite graph `G` admits an `s`-plex `S : Finset V` attaining `#S = sPlexNum G s`. -/
theorem exists_finset_isSPlex_card_eq_sPlexNum (G : SimpleGraph V) [Fintype V] (s : ℕ) :
    ∃ S : Finset V, IsSPlex G s (S : Set V) ∧ #S = sPlexNum G s := by
  classical
  have hne : ((Finset.univ : Finset V).powerset.filter fun S : Finset V ↦
      IsSPlex G s (S : Set V)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
      simpa using (isSPlex_empty (G := G) (s := s))⟩⟩
  obtain ⟨S, hS, hsup⟩ := exists_mem_eq_sup _ hne Finset.card
  rw [← sPlexNum_def G s] at hsup
  exact ⟨S, (mem_filter.mp hS).2, hsup.symm⟩

/-- `k ≤ sPlexNum G s` if and only if `G` contains a finite `s`-plex of cardinality at least
`k`. -/
theorem le_sPlexNum_iff {G : SimpleGraph V} [Fintype V] {s k : ℕ} :
    k ≤ sPlexNum G s ↔ ∃ S : Finset V, IsSPlex G s (S : Set V) ∧ k ≤ #S := by
  refine ⟨fun hk ↦ ?_, fun ⟨S, hS, hk⟩ ↦ hk.trans (card_le_sPlexNum hS)⟩
  obtain ⟨S, hS, hcard⟩ := exists_finset_isSPlex_card_eq_sPlexNum G s
  exact ⟨S, hS, hcard.symm ▸ hk⟩

/-- Monotonicity of `PaperLib.SimpleGraph.sPlexNum` in the relaxation parameter `s`. -/
@[gcongr]
theorem sPlexNum_mono_s {G : SimpleGraph V} [Fintype V] {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    sPlexNum G s₁ ≤ sPlexNum G s₂ :=
  sPlexNum_le_iff.mpr fun _ hS ↦ card_le_sPlexNum (hS.mono_s hs)

/-- Monotonicity of `PaperLib.SimpleGraph.sPlexNum` with respect to adding edges (`G ≤ H`). -/
@[gcongr]
theorem sPlexNum_mono {G H : SimpleGraph V} [Fintype V] {s : ℕ} (hGH : G ≤ H) :
    sPlexNum G s ≤ sPlexNum H s :=
  sPlexNum_le_iff.mpr fun _ hS ↦ card_le_sPlexNum (hS.mono hGH)

/-- The `1`-plex number of a finite simple graph coincides with its clique number `G.cliqueNum`. -/
theorem sPlexNum_one_eq_cliqueNum (G : SimpleGraph V) [Fintype V] :
    sPlexNum G 1 = G.cliqueNum := by
  refine le_antisymm ?_ ?_
  · exact sPlexNum_le_iff.mpr fun S hS ↦ (isSPlex_one_iff_isClique.mp hS).card_le_cliqueNum
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    exact card_le_sPlexNum (isSPlex_one_iff_isClique.mpr hS.isClique)

/-- For every `1 ≤ s`, the clique number of `G` is at most its `s`-plex number. -/
theorem cliqueNum_le_sPlexNum {G : SimpleGraph V} [Fintype V] {s : ℕ} (hs : 1 ≤ s) :
    G.cliqueNum ≤ sPlexNum G s := by
  rw [← sPlexNum_one_eq_cliqueNum G]
  exact sPlexNum_mono_s hs

/-- If `sPlexNum G s < k` (`1 ≤ s`), then `G` has no `k`-cliques (`G.CliqueFree k`). -/
theorem cliqueFree_of_sPlexNum_lt {G : SimpleGraph V} [Fintype V] {s k : ℕ}
    (hs : 1 ≤ s) (hk : sPlexNum G s < k) : G.CliqueFree k := by
  intro T hT
  have hle : #T ≤ sPlexNum G s :=
    hT.isClique.card_le_cliqueNum.trans (cliqueNum_le_sPlexNum hs)
  exact not_lt_of_ge (hT.card_eq ▸ hle) hk

/-- On a nonempty finite vertex type, `1 ≤ sPlexNum G s` for every `1 ≤ s`. -/
theorem one_le_sPlexNum {G : SimpleGraph V} [Fintype V] [Nonempty V] {s : ℕ} (hs : 1 ≤ s) :
    1 ≤ sPlexNum G s :=
  (Nat.succ_le_of_lt (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite)).trans
    (cliqueNum_le_sPlexNum hs)

/-- On a nonempty finite graph, for every `1 ≤ s` there exists a nonempty `s`-plex achieving the
maximum cardinality `sPlexNum G s`. -/
theorem exists_isSPlex_card_eq_sPlexNum (G : SimpleGraph V) [Fintype V] [Nonempty V] {s : ℕ}
    (hs : 1 ≤ s) :
    ∃ S : Finset V, S.Nonempty ∧ IsSPlex G s (S : Set V) ∧ #S = sPlexNum G s := by
  obtain ⟨S, hS, hcard⟩ := exists_finset_isSPlex_card_eq_sPlexNum G s
  have hpos : 0 < #S := hcard.symm ▸ (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_sPlexNum hs))
  exact ⟨S, card_pos.mp hpos, hS, hcard⟩

/-- On an empty vertex type, `sPlexNum G s = 0`. -/
@[simp]
theorem sPlexNum_of_isEmpty (G : SimpleGraph V) [Fintype V] [IsEmpty V] (s : ℕ) :
    sPlexNum G s = 0 :=
  Nat.le_zero.mp (sPlexNum_le_iff.mpr fun S _ ↦ by simp [S.eq_empty_of_isEmpty])

/-- `sPlexNum G s` never exceeds the total number of vertices `Fintype.card V`. -/
theorem sPlexNum_le_card (G : SimpleGraph V) [Fintype V] (s : ℕ) :
    sPlexNum G s ≤ Fintype.card V :=
  sPlexNum_le_iff.mpr fun S _ ↦ S.card_le_univ

/-- Every finite graph satisfies `min (Fintype.card V) s ≤ sPlexNum G s`. -/
theorem min_card_le_sPlexNum (G : SimpleGraph V) [Fintype V] (s : ℕ) :
    min (Fintype.card V) s ≤ sPlexNum G s := by
  obtain ⟨S, -, hcard⟩ := exists_subset_card_eq (s := (Finset.univ : Finset V))
    (Nat.min_le_left (Fintype.card V) s)
  rw [← hcard]
  exact card_le_sPlexNum (isSPlex_of_card_le (hcard ▸ Nat.min_le_right (Fintype.card V) s))

/-- `sPlexNum G s = Fintype.card V` if and only if the entire vertex set `Set.univ` is an `s`-plex
in `G`. -/
theorem sPlexNum_eq_card_iff {G : SimpleGraph V} [Fintype V] {s : ℕ} :
    sPlexNum G s = Fintype.card V ↔ IsSPlex G s Set.univ := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm (sPlexNum_le_card G s) ?_⟩
  · obtain ⟨S, hS, hcard⟩ := exists_finset_isSPlex_card_eq_sPlexNum G s
    have huniv : S = Finset.univ := eq_univ_of_card S (hcard.trans h)
    rwa [huniv, coe_univ] at hS
  · simpa using card_le_sPlexNum (S := Finset.univ) (by simpa using h)

/-- The `s`-plex number of the complete graph `⊤` on `V` equals `Fintype.card V`. -/
@[simp]
theorem sPlexNum_top [Fintype V] (s : ℕ) :
    sPlexNum (⊤ : SimpleGraph V) s = Fintype.card V :=
  sPlexNum_eq_card_iff.mpr isSPlex_top

/-- For `1 ≤ s`, the `s`-plex number of the empty graph `⊥` on `V` equals `min (Fintype.card V) s`.
-/
theorem sPlexNum_bot [Fintype V] {s : ℕ} (hs : 1 ≤ s) :
    sPlexNum (⊥ : SimpleGraph V) s = min (Fintype.card V) s := by
  refine le_antisymm ?_ (min_card_le_sPlexNum (⊥ : SimpleGraph V) s)
  exact sPlexNum_le_iff.mpr fun S hS ↦
    le_min S.card_le_univ ((isSPlex_bot_finset_iff hs).mp hS)

/-- On a nonempty finite graph (`1 ≤ s`), `sPlexNum G s ≤ G.maxDegree + s`. -/
theorem sPlexNum_le_maxDegree_add (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [Nonempty V] {s : ℕ} (hs : 1 ≤ s) : sPlexNum G s ≤ G.maxDegree + s := by
  obtain ⟨S, ⟨v, hv⟩, hS, hcard⟩ := exists_isSPlex_card_eq_sPlexNum G hs
  rw [← hcard]
  exact (hS.card_le_degree_add hs hv).trans (Nat.add_le_add_right (G.degree_le_maxDegree v) s)

/-- Graph embeddings are monotone with respect to `PaperLib.SimpleGraph.sPlexNum`. -/
theorem Embedding.sPlexNum_le {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (f : G ↪g H) {s : ℕ} : sPlexNum G s ≤ sPlexNum H s := by
  refine sPlexNum_le_iff.mpr fun S hS ↦ ?_
  have himg : IsSPlex H s ((S.map f.toEmbedding : Finset W) : Set W) := by
    rw [coe_map]
    exact (Embedding.isSPlex_iff f).mpr hS
  simpa using card_le_sPlexNum himg

/-- Passing to an induced subgraph does not increase the `s`-plex number. -/
theorem sPlexNum_induce_le (G : SimpleGraph V) [Fintype V] (S : Set V) [Fintype S] (s : ℕ) :
    sPlexNum (G.induce S) s ≤ sPlexNum G s :=
  Embedding.sPlexNum_le (Embedding.induce S)

/-- Graph isomorphisms preserve the `s`-plex number. -/
theorem Iso.sPlexNum_eq {G : SimpleGraph V} {H : SimpleGraph W} [Fintype V] [Fintype W]
    (e : G ≃g H) {s : ℕ} : sPlexNum G s = sPlexNum H s :=
  le_antisymm (Embedding.sPlexNum_le e.toEmbedding) (Embedding.sPlexNum_le e.symm.toEmbedding)

end SPlexNum

/-! ### 4. Concrete Benchmark Witnesses on `pathGraph 4` and `cycleGraph 5` -/

section Witnesses

/-- On `pathGraph 4`, the three-vertex subset `{0, 1, 2}` is a `2`-plex. -/
theorem isSPlex_two_pathGraph_four : IsSPlex (pathGraph 4) 2 {0, 1, 2} := by
  have hset : ({0, 1, 2} : Set (Fin 4)) = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    simp
  rw [hset]
  decide

/-- On `pathGraph 4`, the full vertex set `Set.univ` is not a `2`-plex (endpoint `0` has two
non-neighbors `2` and `3`). -/
theorem not_isSPlex_two_pathGraph_four_univ : ¬ IsSPlex (pathGraph 4) 2 Set.univ := by
  rw [← coe_univ]
  decide

/-- The `2`-plex number of `pathGraph 4` is `3`. -/
theorem sPlexNum_pathGraph_four_two : sPlexNum (pathGraph 4) 2 = 3 := by
  have hle : sPlexNum (pathGraph 4) 2 ≤ 4 := sPlexNum_le_card (pathGraph 4) 2
  have hne : sPlexNum (pathGraph 4) 2 ≠ 4 := by
    intro heq
    have hcard : sPlexNum (pathGraph 4) 2 = Fintype.card (Fin 4) := by simpa using heq
    exact not_isSPlex_two_pathGraph_four_univ (sPlexNum_eq_card_iff.mp hcard)
  have hge : 3 ≤ sPlexNum (pathGraph 4) 2 := by
    have hplex : IsSPlex (pathGraph 4) 2 (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      simpa using isSPlex_two_pathGraph_four
    simpa using card_le_sPlexNum hplex
  omega

/-- On `cycleGraph 5`, the three-vertex subset `{0, 1, 2}` is a `2`-plex. -/
theorem isSPlex_two_cycleGraph_five : IsSPlex (cycleGraph 5) 2 {0, 1, 2} := by
  have hset : ({0, 1, 2} : Set (Fin 5)) = (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
    simp
  rw [hset]
  decide

/-- On `cycleGraph 5`, the full vertex set `Set.univ` is not a `2`-plex (each vertex has degree `2`
and hence two non-neighbors). -/
theorem not_isSPlex_two_cycleGraph_five_univ : ¬ IsSPlex (cycleGraph 5) 2 Set.univ := by
  rw [← coe_univ]
  decide

/-- The `2`-plex number of `cycleGraph 5` is `3`. -/
theorem sPlexNum_cycleGraph_five_two : sPlexNum (cycleGraph 5) 2 = 3 := by
  rw [sPlexNum_def]
  decide

end Witnesses

end PaperLib.SimpleGraph
