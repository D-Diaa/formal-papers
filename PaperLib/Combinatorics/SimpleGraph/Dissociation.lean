module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hall
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Dissociation Sets, Path Vertex Covers, and Bipartite Saturating Matchings

This module develops the structural and extremal theory of dissociation sets, the dissociation
number, $m$-path vertex covers, and saturating bipartite matchings on simple graphs:

1. **Dissociation sets** (`SimpleGraph.IsDissociationSet`, `SimpleGraph.IsNDissociationSet`):
   vertex subsets in which every vertex has at most one neighbor inside the subset (equivalently,
   subsets inducing subgraphs of maximum degree at most `1`), together with subset heredity,
   subgraph antitonicity, neighborhood and `maxDegree` characterizations, edge-isolation properties,
   and transport under graph embeddings and isomorphisms.
2. **Dissociation number** (`SimpleGraph.dissocNumENat`, `SimpleGraph.dissocNum`): extended and
   natural-number maximum dissociation-set cardinalities, their agreement and attainment on finite
   vertex types, upper and lower bound characterizations, isomorphism invariance, behavior under
   subgraphs, embeddings, induced subgraphs, and disjoint sums `G ⊕g H`, and exact values on empty,
   edgeless, and complete graphs.
3. **Comparison with the independence number** (`SimpleGraph.indepNum_le_dissocNum`,
   `SimpleGraph.dissocNum_le_two_mul_indepNum`, `SimpleGraph.dissocNum_eq_indepNum_iff`): the sharp
   bounds `G.indepNum ≤ G.dissocNum ≤ 2 * G.indepNum` proved by matching vertices outside a maximum
   independent subset of a maximum dissociation set injectively to their unique neighbors inside it,
   together with the criterion for `G.dissocNum = G.indepNum`.
4. **Path vertex covers and complement duality** (`SimpleGraph.IsPathVertexCover`,
   `SimpleGraph.pathVertexCoverNum`, `SimpleGraph.isPathVertexCover_two_iff_isVertexCover`,
   `SimpleGraph.isPathVertexCover_three_iff_isDissociationSet_compl`,
   `SimpleGraph.dissocNum_add_pathVertexCoverNum_three`): subsets intersecting every $m$-vertex
   path, specialization to vertex covers at `m = 2` and complements of dissociation sets at `m = 3`,
   and the Gallai-type identity `G.dissocNum + G.pathVertexCoverNum 3 = Fintype.card V`.
5. **Bipartite saturating matchings** (`SimpleGraph.exists_isMatching_iff_forall_ncard_le`,
   `SimpleGraph.exists_isMatching_iff_forall_ncard_le_of_finite`): two-sided Hall marriage
   characterizations of matchings saturating one part of a bipartite graph.
6. **Sharpness witnesses**: exact evaluations on `cycleGraph 6`,
   `completeBipartiteGraph (Fin 1) (Fin 3)`, and `⊤ : SimpleGraph (Fin 4)` witnessing all three
   regimes of `indepNum ≤ dissocNum ≤ 2 * indepNum`.

## Main declarations

- `SimpleGraph.IsDissociationSet`, `SimpleGraph.isDissociationSet_def`,
  `SimpleGraph.isDissociationSet_iff`, `SimpleGraph.IsNDissociationSet`,
  `SimpleGraph.isNDissociationSet_def`, `SimpleGraph.isNDissociationSet_iff`.
- `SimpleGraph.isDissociationSet_iff_neighborSet_inter_subsingleton`,
  `SimpleGraph.isDissociationSet_iff_encard_induce_neighborSet_le_one`,
  `SimpleGraph.isDissociationSet_coe_iff_card_filter_adj_le_one`,
  `SimpleGraph.isDissociationSet_coe_iff_maxDegree_induce_le_one`.
- `SimpleGraph.IsDissociationSet.not_adj_of_adj`,
  `SimpleGraph.IsDissociationSet.not_adj_left_and_not_adj_right`,
  `SimpleGraph.IsDissociationSet.preimage_embedding`,
  `SimpleGraph.isDissociationSet_image_embedding_iff`,
  `SimpleGraph.isDissociationSet_preimage_iso`, `SimpleGraph.isDissociationSet_image_iso`.
- `SimpleGraph.dissocNumENat`, `SimpleGraph.dissocNum`,
  `SimpleGraph.coe_dissocNum_eq_dissocNumENat`, `SimpleGraph.IsDissociationSet.card_le_dissocNum`,
  `SimpleGraph.exists_isNDissociationSet_dissocNum`, `SimpleGraph.dissocNum_le_iff`,
  `SimpleGraph.le_dissocNum_iff`, `SimpleGraph.dissocNum_le_card`,
  `SimpleGraph.dissocNum_eq_card_iff_univ`, `SimpleGraph.dissocNum_eq_of_iso`,
  `SimpleGraph.dissocNum_anti`, `SimpleGraph.dissocNum_mono_embedding`,
  `SimpleGraph.dissocNum_induce_le`, `SimpleGraph.dissocNum_sum_eq_add`.
- `SimpleGraph.indepNum_le_dissocNum`, `SimpleGraph.dissocNum_le_two_mul_indepNum`,
  `SimpleGraph.dissocNum_eq_indepNum_iff`.
- `SimpleGraph.IsPathVertexCover`, `SimpleGraph.isPathVertexCover_two_iff_isVertexCover`,
  `SimpleGraph.isPathVertexCover_three_iff_isDissociationSet_compl`,
  `SimpleGraph.isDissociationSet_iff_isPathVertexCover_three_compl`,
  `SimpleGraph.pathVertexCoverNum`, `SimpleGraph.dissocNum_add_pathVertexCoverNum_three`,
  `SimpleGraph.dissocNum_eq_card_sub_pathVertexCoverNum_three`.
- `SimpleGraph.exists_isMatching_iff_forall_ncard_le`,
  `SimpleGraph.exists_isMatching_iff_forall_ncard_le_of_finite`.
- `SimpleGraph.dissocNum_cycleGraph_six`, `SimpleGraph.indepNum_cycleGraph_six`,
  `SimpleGraph.pathVertexCoverNum_three_cycleGraph_six`,
  `SimpleGraph.indepNum_lt_dissocNum_lt_two_mul_indepNum_cycleGraph_six`,
  `SimpleGraph.dissocNum_completeBipartiteGraph_one_three`,
  `SimpleGraph.indepNum_completeBipartiteGraph_one_three`,
  `SimpleGraph.dissocNum_top_fin_four`,
  `SimpleGraph.dissocNum_eq_two_mul_indepNum_top_fin_four`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Dissociation Sets -/

section IsDissociationSet

variable {V W : Type*}

/-- A subset `s` of vertices of a simple graph `G` is a **dissociation set** if every vertex in `s`
is adjacent to at most one vertex in `s`; equivalently, the subgraph induced by `s` has maximum
degree at most `1`. -/
@[expose]
def IsDissociationSet (G : SimpleGraph V) (s : Set V) : Prop :=
  ∀ ⦃u v w : V⦄, u ∈ s → v ∈ s → w ∈ s → G.Adj u v → G.Adj u w → v = w

/-- Definitional expansion of `SimpleGraph.IsDissociationSet`. -/
theorem isDissociationSet_def (G : SimpleGraph V) (s : Set V) :
    G.IsDissociationSet s =
      (∀ ⦃u v w : V⦄, u ∈ s → v ∈ s → w ∈ s → G.Adj u v → G.Adj u w → v = w) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsDissociationSet`. -/
theorem isDissociationSet_iff {G : SimpleGraph V} {s : Set V} :
    G.IsDissociationSet s ↔
      ∀ ⦃u v w : V⦄, u ∈ s → v ∈ s → w ∈ s → G.Adj u v → G.Adj u w → v = w :=
  Iff.rfl

/-- The empty vertex set is a dissociation set in any simple graph. -/
@[simp]
theorem isDissociationSet_empty (G : SimpleGraph V) : G.IsDissociationSet ∅ := by
  simp [IsDissociationSet]

/-- Every singleton vertex set is a dissociation set in any simple graph. -/
@[simp]
theorem isDissociationSet_singleton (G : SimpleGraph V) (u : V) :
    G.IsDissociationSet {u} := by
  intro _ _ _ _ hv hw _ _
  exact hv.trans hw.symm

/-- Every vertex set is a dissociation set in the edgeless graph `⊥`. -/
@[simp]
theorem isDissociationSet_bot (s : Set V) : (⊥ : SimpleGraph V).IsDissociationSet s := by
  simp [IsDissociationSet]

/-- Any pair `{x, y}` of vertices forms a dissociation set in any simple graph. -/
theorem isDissociationSet_pair (G : SimpleGraph V) (x y : V) :
    G.IsDissociationSet {x, y} := by
  rintro u v w (rfl | rfl) (rfl | rfl) (rfl | rfl) huv huw
  all_goals
    first
    | rfl
    | exact (G.ne_of_adj huv rfl).elim
    | exact (G.ne_of_adj huw rfl).elim

/-- Any two-element finset `{x, y}` coerced to `Set V` is a dissociation set in any simple
graph. -/
theorem isDissociationSet_coe_pair [DecidableEq V] (G : SimpleGraph V) (x y : V) :
    G.IsDissociationSet (({x, y} : Finset V) : Set V) := by
  simpa using G.isDissociationSet_pair x y

/-- Every independent set of `G` is a dissociation set of `G`. -/
theorem IsIndepSet.isDissociationSet {G : SimpleGraph V} {s : Set V} (hs : G.IsIndepSet s) :
    G.IsDissociationSet s :=
  fun _ _ _ hu hv _ huv _ ↦ (hs hu hv huv.ne huv).elim

/-- Any subset of a dissociation set is a dissociation set. -/
theorem IsDissociationSet.subset {G : SimpleGraph V} {s t : Set V}
    (hs : G.IsDissociationSet s) (hts : t ⊆ s) : G.IsDissociationSet t :=
  fun _ _ _ hu hv hw huv huw ↦ hs (hts hu) (hts hv) (hts hw) huv huw

/-- Dissociation sets are antitone with respect to the subgraph order: if `G ≤ H` and `s` is a
dissociation set of `H`, then `s` is a dissociation set of `G`. -/
theorem IsDissociationSet.anti {G H : SimpleGraph V} {s : Set V}
    (hGH : G ≤ H) (hs : H.IsDissociationSet s) : G.IsDissociationSet s :=
  fun _ _ _ hu hv hw huv huw ↦ hs hu hv hw (hGH huv) (hGH huw)

/-- A set `s` is a dissociation set of `G` if and only if for every `u ∈ s`, the intersection
`G.neighborSet u ∩ s` is subsingleton. -/
theorem isDissociationSet_iff_neighborSet_inter_subsingleton {G : SimpleGraph V} {s : Set V} :
    G.IsDissociationSet s ↔ ∀ u ∈ s, (G.neighborSet u ∩ s).Subsingleton := by
  constructor
  · intro hs u hu v ⟨huv, hv⟩ w ⟨huw, hw⟩
    exact hs hu hv hw huv huw
  · intro h u v w hu hv hw huv huw
    exact h u hu ⟨huv, hv⟩ ⟨huw, hw⟩

/-- A set `s` is a dissociation set of `G` if and only if every vertex in the induced subgraph
`G.induce s` has extended neighborhood cardinality at most `1`. -/
theorem isDissociationSet_iff_encard_induce_neighborSet_le_one {G : SimpleGraph V} {s : Set V} :
    G.IsDissociationSet s ↔ ∀ u : s, ((G.induce s).neighborSet u).encard ≤ 1 := by
  simp_rw [Set.encard_le_one_iff_subsingleton]
  constructor
  · intro hs ⟨u, hu⟩ ⟨v, hv⟩ huv ⟨w, hw⟩ huw
    exact Subtype.ext (hs hu hv hw huv huw)
  · intro h u v w hu hv hw huv huw
    have hv' : (⟨v, hv⟩ : s) ∈ (G.induce s).neighborSet ⟨u, hu⟩ := huv
    have hw' : (⟨w, hw⟩ : s) ∈ (G.induce s).neighborSet ⟨u, hu⟩ := huw
    exact congrArg Subtype.val (h ⟨u, hu⟩ hv' hw')

/-- A finset `s` is a dissociation set of `G` if and only if every `u ∈ s` is adjacent to at most
one vertex of `s`. -/
theorem isDissociationSet_coe_iff_card_filter_adj_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Finset V} :
    G.IsDissociationSet (s : Set V) ↔ ∀ u ∈ s, #(s.filter (G.Adj u)) ≤ 1 := by
  simp_rw [Finset.card_le_one, Finset.mem_filter]
  constructor
  · intro hs u hu v ⟨hv, huv⟩ w ⟨hw, huw⟩
    exact hs hu hv hw huv huw
  · intro h u v w hu hv hw huv huw
    exact h u hu v ⟨hv, huv⟩ w ⟨hw, huw⟩

/-- A finset `s` is a dissociation set of `G` if and only if the induced subgraph
`G.induce (s : Set V)` has maximum degree at most `1`. -/
theorem isDissociationSet_coe_iff_maxDegree_induce_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Finset V} :
    G.IsDissociationSet (s : Set V) ↔ (G.induce (s : Set V)).maxDegree ≤ 1 := by
  constructor
  · intro hs
    refine maxDegree_le_of_forall_degree_le _ 1 fun ⟨u, hu⟩ ↦ ?_
    rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
    intro ⟨v, hv⟩ huv ⟨w, hw⟩ huw
    rw [mem_neighborFinset] at huv huw
    exact Subtype.ext (hs hu hv hw huv huw)
  · intro h u v w hu hv hw huv huw
    have hdeg : (G.induce (s : Set V)).degree ⟨u, hu⟩ ≤ 1 :=
      (degree_le_maxDegree (G.induce (s : Set V)) ⟨u, hu⟩).trans h
    rw [← card_neighborFinset_eq_degree, Finset.card_le_one] at hdeg
    exact congrArg Subtype.val
      (hdeg ⟨v, hv⟩ ((mem_neighborFinset _ _ _).mpr huv)
        ⟨w, hw⟩ ((mem_neighborFinset _ _ _).mpr huw))

/-- In a dissociation set `s`, if `u, v ∈ s` are adjacent, then `u` is not adjacent to any other
vertex `w ∈ s` with `w ≠ v`. -/
theorem IsDissociationSet.not_adj_of_adj {G : SimpleGraph V} {s : Set V} {u v w : V}
    (hs : G.IsDissociationSet s) (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s)
    (huv : G.Adj u v) (hwv : w ≠ v) : ¬ G.Adj u w :=
  fun huw ↦ hwv (hs hu hw hv huw huv)

/-- In a dissociation set `s`, if `x, y ∈ s` form an edge of `G`, then every third vertex `z ∈ s`
distinct from `x` and `y` is nonadjacent to both `x` and `y`. -/
theorem IsDissociationSet.not_adj_left_and_not_adj_right {G : SimpleGraph V} {s : Set V}
    {x y z : V} (hs : G.IsDissociationSet s) (hx : x ∈ s) (hy : y ∈ s) (hxy : G.Adj x y)
    (hz : z ∈ s) (hzx : z ≠ x) (hzy : z ≠ y) : ¬ G.Adj x z ∧ ¬ G.Adj y z :=
  ⟨hs.not_adj_of_adj hx hy hz hxy hzy, hs.not_adj_of_adj hy hx hz hxy.symm hzx⟩

/-- Preimages of dissociation sets along graph embeddings are dissociation sets. -/
theorem IsDissociationSet.preimage_embedding {G : SimpleGraph V} {H : SimpleGraph W} {s : Set V}
    (hs : G.IsDissociationSet s) (f : H ↪g G) : H.IsDissociationSet (f ⁻¹' s) :=
  fun _ _ _ hu hv hw huv huw ↦
    f.injective (hs hu hv hw (f.map_rel_iff.mpr huv) (f.map_rel_iff.mpr huw))

/-- Graph embeddings preserve and reflect dissociation sets under forward images. -/
theorem isDissociationSet_image_embedding_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {s : Set W} :
    G.IsDissociationSet (f '' s) ↔ H.IsDissociationSet s := by
  constructor
  · intro hs
    simpa [Set.preimage_image_eq _ f.injective] using hs.preimage_embedding f
  · rintro hs _ _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ huv huw
    exact congrArg f (hs hu hv hw (f.map_rel_iff.mp huv) (f.map_rel_iff.mp huw))

/-- Graph isomorphisms preserve and reflect dissociation sets under preimages. -/
@[simp]
theorem isDissociationSet_preimage_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) {s : Set V} :
    H.IsDissociationSet (e ⁻¹' s) ↔ G.IsDissociationSet s :=
  ⟨fun hs ↦ by
      simpa [Set.image_preimage_eq _ e.surjective] using
        (isDissociationSet_image_embedding_iff e.toEmbedding).mpr hs,
    fun hs ↦ hs.preimage_embedding e.toEmbedding⟩

/-- Graph isomorphisms preserve and reflect dissociation sets under forward images. -/
@[simp]
theorem isDissociationSet_image_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) {s : Set W} :
    G.IsDissociationSet (e '' s) ↔ H.IsDissociationSet s :=
  isDissociationSet_image_embedding_iff e.toEmbedding

/-- A finset `s` is an **`n`-dissociation set** of `G` if `(s : Set V)` is a dissociation set of
`G` and `#s = n`. -/
@[expose]
def IsNDissociationSet (G : SimpleGraph V) (n : ℕ) (s : Finset V) : Prop :=
  G.IsDissociationSet (s : Set V) ∧ #s = n

/-- Definitional expansion of `SimpleGraph.IsNDissociationSet`. -/
theorem isNDissociationSet_def (G : SimpleGraph V) (n : ℕ) (s : Finset V) :
    G.IsNDissociationSet n s = (G.IsDissociationSet (s : Set V) ∧ #s = n) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsNDissociationSet`. -/
@[simp, grind =]
theorem isNDissociationSet_iff {G : SimpleGraph V} {n : ℕ} {s : Finset V} :
    G.IsNDissociationSet n s ↔ G.IsDissociationSet (s : Set V) ∧ #s = n :=
  Iff.rfl

/-- Every `n`-independent set of `G` is an `n`-dissociation set of `G`. -/
theorem IsNIndepSet.isNDissociationSet {G : SimpleGraph V} {n : ℕ} {s : Finset V}
    (hs : G.IsNIndepSet n s) : G.IsNDissociationSet n s :=
  ⟨hs.isIndepSet.isDissociationSet, hs.card_eq⟩

end IsDissociationSet

/-! ### 2. Dissociation Number -/

section DissocNum

variable {V W : Type*}

/-- The **extended dissociation number** of `G` in `ℕ∞`: the supremum of `s.encard` over all
dissociation sets `s` of `G`. -/
@[expose]
noncomputable def dissocNumENat (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (s : Set V) (_ : G.IsDissociationSet s), s.encard

/-- Definitional expansion of `SimpleGraph.dissocNumENat`. -/
theorem dissocNumENat_def (G : SimpleGraph V) :
    G.dissocNumENat = ⨆ (s : Set V) (_ : G.IsDissociationSet s), s.encard :=
  rfl

/-- The **dissociation number** of `G` in `ℕ`: the supremum of cardinalities of finite
dissociation sets of `G`. -/
@[expose]
noncomputable def dissocNum (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ s, G.IsNDissociationSet n s}

/-- Definitional expansion of `SimpleGraph.dissocNum`. -/
theorem dissocNum_def (G : SimpleGraph V) :
    G.dissocNum = sSup {n | ∃ s, G.IsNDissociationSet n s} :=
  rfl

private lemma bddAbove_isNDissociationSet [Finite V] (G : SimpleGraph V) :
    BddAbove {n | ∃ s, G.IsNDissociationSet n s} :=
  ⟨Nat.card V, fun _ ⟨s, _, hn⟩ ↦ hn ▸ s.card_le_natCard⟩

private lemma nonempty_isNDissociationSet (G : SimpleGraph V) :
    {n | ∃ s, G.IsNDissociationSet n s}.Nonempty :=
  ⟨0, ∅, by simp⟩

/-- Every finite dissociation set of a graph on a finite vertex type has cardinality at most
`G.dissocNum`. -/
theorem IsDissociationSet.card_le_dissocNum [Finite V] {G : SimpleGraph V} {s : Finset V}
    (hs : G.IsDissociationSet (s : Set V)) : #s ≤ G.dissocNum :=
  le_csSup G.bddAbove_isNDissociationSet ⟨s, hs, rfl⟩

/-- Every graph on a finite vertex type admits a finite dissociation set attaining `G.dissocNum`. -/
theorem exists_isNDissociationSet_dissocNum [Finite V] (G : SimpleGraph V) :
    ∃ s : Finset V, G.IsNDissociationSet G.dissocNum s :=
  Nat.sSup_mem G.nonempty_isNDissociationSet G.bddAbove_isNDissociationSet

/-- On a finite vertex type, `(G.dissocNum : ℕ∞)` coincides with `G.dissocNumENat`. -/
theorem coe_dissocNum_eq_dissocNumENat [Finite V] (G : SimpleGraph V) :
    (G.dissocNum : ℕ∞) = G.dissocNumENat := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hcard⟩ := G.exists_isNDissociationSet_dissocNum
    rw [← hcard, ← Set.encard_coe_eq_coe_finsetCard, dissocNumENat_def]
    exact le_iSup₂_of_le (s : Set V) hs le_rfl
  · rw [dissocNumENat_def]
    refine iSup₂_le fun s hs ↦ ?_
    let t : Finset V := s.toFinite.toFinset
    have ht : (t : Set V) = s := s.toFinite.coe_toFinset
    rw [← ht, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact (ht.symm ▸ hs).card_le_dissocNum

/-- Upper-bound characterization of `G.dissocNum` on finite vertex types. -/
theorem dissocNum_le_iff [Finite V] {G : SimpleGraph V} {n : ℕ} :
    G.dissocNum ≤ n ↔ ∀ s : Finset V, G.IsDissociationSet (s : Set V) → #s ≤ n := by
  constructor
  · exact fun h s hs ↦ hs.card_le_dissocNum.trans h
  · intro h
    obtain ⟨s, hs, hcard⟩ := G.exists_isNDissociationSet_dissocNum
    rw [← hcard]
    exact h s hs

/-- Lower-bound characterization of `G.dissocNum` on finite vertex types. -/
theorem le_dissocNum_iff [Finite V] {G : SimpleGraph V} {n : ℕ} :
    n ≤ G.dissocNum ↔ ∃ s : Finset V, G.IsDissociationSet (s : Set V) ∧ n ≤ #s := by
  constructor
  · intro h
    obtain ⟨s, hs, hcard⟩ := G.exists_isNDissociationSet_dissocNum
    exact ⟨s, hs, h.trans_eq hcard.symm⟩
  · rintro ⟨s, hs, hn⟩
    exact hn.trans hs.card_le_dissocNum

/-- The dissociation number of a finite graph is at most `Fintype.card V`. -/
theorem dissocNum_le_card [Fintype V] (G : SimpleGraph V) : G.dissocNum ≤ Fintype.card V :=
  G.dissocNum_le_iff.mpr fun s _ ↦ s.card_le_univ

/-- The dissociation number of a finite graph equals `Fintype.card V` if and only if `Set.univ` is
a dissociation set of `G`. -/
theorem dissocNum_eq_card_iff_univ [Fintype V] {G : SimpleGraph V} :
    G.dissocNum = Fintype.card V ↔ G.IsDissociationSet Set.univ := by
  constructor
  · intro h
    obtain ⟨s, hs, hcard⟩ := G.exists_isNDissociationSet_dissocNum
    have hsu : s = Finset.univ := Finset.eq_univ_of_card s (hcard.trans h)
    simpa [hsu] using hs
  · intro h
    refine le_antisymm G.dissocNum_le_card ?_
    have huniv : G.IsDissociationSet ((Finset.univ : Finset V) : Set V) := by simpa using h
    simpa using huniv.card_le_dissocNum

/-- The dissociation number on an empty vertex type is `0`. -/
@[simp]
theorem dissocNum_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.dissocNum = 0 :=
  Nat.le_zero.mp (G.dissocNum_le_iff.mpr fun s _ ↦ by simp [Finset.eq_empty_of_isEmpty s])

/-- The dissociation number of the edgeless graph `⊥` on a finite type `V` equals `Nat.card V`. -/
@[simp]
theorem dissocNum_bot (V : Type*) [Finite V] : (⊥ : SimpleGraph V).dissocNum = Nat.card V := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact dissocNum_eq_card_iff_univ.mpr (isDissociationSet_bot Set.univ)

/-- The dissociation number of the complete graph `⊤` on a nontrivial finite type is `2`. -/
theorem dissocNum_top_of_nontrivial [Nontrivial V] [Finite V] :
    (⊤ : SimpleGraph V).dissocNum = 2 := by
  classical
  refine le_antisymm ?_ ?_
  · refine dissocNum_le_iff.mpr fun s hs ↦ ?_
    by_contra! hgt
    obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := Finset.two_lt_card.mp hgt
    exact hvw (hs hu hv hw huv huw)
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    have hp := (isDissociationSet_coe_pair (⊤ : SimpleGraph V) x y).card_le_dissocNum
    rwa [Finset.card_pair hxy] at hp

/-- The dissociation number of the complete graph `⊤` on a singleton type is `1`. -/
theorem dissocNum_top_of_unique [Unique V] : (⊤ : SimpleGraph V).dissocNum = 1 := by
  have h : (⊤ : SimpleGraph V).dissocNum = Fintype.card V :=
    dissocNum_eq_card_iff_univ.mpr (by simp [Set.univ_unique])
  simpa using h

/-- Graph isomorphisms preserve the dissociation number. -/
theorem dissocNum_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.dissocNum = H.dissocNum := by
  rw [dissocNum_def, dissocNum_def]
  congr 1
  ext n
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.map e.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    simpa [Finset.coe_map, isDissociationSet_image_iso] using hs
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.map e.symm.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
    simpa [Finset.coe_map, isDissociationSet_image_iso] using hs

/-- Adding edges cannot increase the dissociation number on a finite vertex type. -/
theorem dissocNum_anti [Finite V] {G H : SimpleGraph V} (h : G ≤ H) :
    H.dissocNum ≤ G.dissocNum :=
  H.dissocNum_le_iff.mpr fun _ hs ↦ (hs.anti h).card_le_dissocNum

/-- Graph embeddings preserve upper bounds on the dissociation number when the target is finite. -/
theorem dissocNum_mono_embedding [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) : H.dissocNum ≤ G.dissocNum := by
  have : Finite W := Finite.of_injective f f.injective
  refine H.dissocNum_le_iff.mpr fun s hs ↦ ?_
  have himg : G.IsDissociationSet ((s.map f.toEmbedding : Finset V) : Set V) := by
    rw [Finset.coe_map]
    exact (isDissociationSet_image_embedding_iff f).mpr hs
  simpa using himg.card_le_dissocNum

/-- Every induced subgraph of a finite graph has dissociation number at most `G.dissocNum`. -/
theorem dissocNum_induce_le [Finite V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).dissocNum ≤ G.dissocNum :=
  dissocNum_mono_embedding (Embedding.induce s)

private lemma isDissociationSet_sum_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set (V ⊕ W)} :
    (G ⊕g H).IsDissociationSet S ↔
      G.IsDissociationSet (Sum.inl ⁻¹' S) ∧ H.IsDissociationSet (Sum.inr ⁻¹' S) := by
  constructor
  · exact fun hS ↦
      ⟨hS.preimage_embedding Embedding.sumInl, hS.preimage_embedding Embedding.sumInr⟩
  · rintro ⟨hG, hH⟩ (u | u) (v | v) (w | w) hu hv hw huv huw
    · exact congrArg Sum.inl (hG hu hv hw huv huw)
    · simp at huw
    · simp at huv
    · simp at huv
    · simp at huv
    · simp at huv
    · simp at huw
    · exact congrArg Sum.inr (hH hu hv hw huv huw)

/-- The dissociation number is additive over disjoint sums `G ⊕g H` of finite graphs. -/
theorem dissocNum_sum_eq_add [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).dissocNum = G.dissocNum + H.dissocNum := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ ?_
  · refine (G ⊕g H).dissocNum_le_iff.mpr fun S hS ↦ ?_
    obtain ⟨hL, hR⟩ := isDissociationSet_sum_iff.mp hS
    have hL' : G.IsDissociationSet (S.toLeft : Set V) := by
      convert hL using 1
      ext x
      simp
    have hR' : H.IsDissociationSet (S.toRight : Set W) := by
      convert hR using 1
      ext y
      simp
    rw [← S.card_toLeft_add_card_toRight]
    exact Nat.add_le_add hL'.card_le_dissocNum hR'.card_le_dissocNum
  · obtain ⟨sG, hsG, hcardG⟩ := G.exists_isNDissociationSet_dissocNum
    obtain ⟨sH, hsH, hcardH⟩ := H.exists_isNDissociationSet_dissocNum
    have hGH : (G ⊕g H).IsDissociationSet ((sG.disjSum sH : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isDissociationSet_sum_iff]
      refine ⟨?_, ?_⟩
      · convert hsG using 1
        ext x
        simp
      · convert hsH using 1
        ext y
        simp
    have hle := hGH.card_le_dissocNum
    rwa [Finset.card_disjSum, hcardG, hcardH] at hle

end DissocNum

/-! ### 3. Independence Number Bounds and Equality Criterion -/

section IndepBounds

variable {V : Type*}

/-- The independence number of a finite graph is at most its dissociation number:
`G.indepNum ≤ G.dissocNum`. -/
theorem indepNum_le_dissocNum [Finite V] (G : SimpleGraph V) :
    G.indepNum ≤ G.dissocNum := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact hs.isIndepSet.isDissociationSet.card_le_dissocNum

/-- The dissociation number of a finite graph is at most twice its independence number:
`G.dissocNum ≤ 2 * G.indepNum`. -/
theorem dissocNum_le_two_mul_indepNum [Finite V] (G : SimpleGraph V) :
    G.dissocNum ≤ 2 * G.indepNum := by
  classical
  obtain ⟨S, hS, hScard⟩ := G.exists_isNDissociationSet_dissocNum
  obtain ⟨I, hI⟩ := (G.induce (S : Set V)).maximumIndepSet_exists
  let A : Finset V := I.map (Function.Embedding.subtype _)
  have hAS : A ⊆ S := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
    exact y.2
  have hA_indep : G.IsIndepSet (A : Set V) := by
    rintro x hx y hy hxy hadj
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨x', hx'I, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨y', hy'I, rfl⟩
    exact hI.isIndepSet hx'I hy'I (ne_of_apply_ne Subtype.val hxy) hadj
  have h_has_nbr : ∀ x ∈ S \ A, ∃ y ∈ A, G.Adj x y := by
    intro x hx
    obtain ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp hx
    by_contra! hno
    let x' : (S : Set V) := ⟨x, hxS⟩
    have hx'I : x' ∉ I := by
      intro hmem
      exact hxA (Finset.mem_map.mpr ⟨x', hmem, rfl⟩)
    have hins : (G.induce (S : Set V)).IsIndepSet ((insert x' I : Finset _) : Set _) := by
      rw [Finset.coe_insert]
      rintro a (rfl | ha) b (rfl | hb) hab hadj
      · exact hab rfl
      · exact hno b.1 (Finset.mem_map.mpr ⟨b, hb, rfl⟩) hadj
      · exact hno a.1 (Finset.mem_map.mpr ⟨a, ha, rfl⟩) hadj.symm
      · exact hI.isIndepSet ha hb hab hadj
    have hmax := hI.maximum (insert x' I) hins
    rw [Finset.card_insert_of_notMem hx'I] at hmax
    omega
  let φ : {x // x ∈ S \ A} → {y // y ∈ A} := fun x ↦
    ⟨(h_has_nbr x.1 x.2).choose, (h_has_nbr x.1 x.2).choose_spec.1⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hφ
    have h₁ : G.Adj x₁.1 (φ x₁).1 := (h_has_nbr x₁.1 x₁.2).choose_spec.2
    have h₂ : G.Adj x₂.1 (φ x₂).1 := (h_has_nbr x₂.1 x₂.2).choose_spec.2
    have heq : (φ x₁).1 = (φ x₂).1 := congrArg Subtype.val hφ
    rw [heq] at h₁
    exact Subtype.ext (hS (hAS (φ x₂).2) (Finset.mem_sdiff.mp x₁.2).1
      (Finset.mem_sdiff.mp x₂.2).1 h₁.symm h₂.symm)
  have hcard_sdiff : #(S \ A) ≤ #A := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective φ hφ_inj
  have hcard_A : #A ≤ G.indepNum := hA_indep.card_le_indepNum
  have hsplit : #(S \ A) + #A = #S := Finset.card_sdiff_add_card_eq_card hAS
  omega

/-- The dissociation number equals the independence number on a finite graph if and only if every
dissociation set that is not an independent set has cardinality at most `G.indepNum`. -/
theorem dissocNum_eq_indepNum_iff [Finite V] {G : SimpleGraph V} :
    G.dissocNum = G.indepNum ↔
      ∀ s : Finset V, G.IsDissociationSet (s : Set V) → ¬ G.IsIndepSet (s : Set V) →
        #s ≤ G.indepNum := by
  constructor
  · exact fun h s hs _ ↦ h ▸ hs.card_le_dissocNum
  · intro h
    refine le_antisymm (G.dissocNum_le_iff.mpr fun s hs ↦ ?_) G.indepNum_le_dissocNum
    by_cases hind : G.IsIndepSet (s : Set V)
    · exact hind.card_le_indepNum
    · exact h s hs hind

end IndepBounds

/-! ### 4. `m`-Path Vertex Covers and `ψ₃(G)` Complement Duality -/

section PathVertexCover

variable {V : Type*}

/-- A subset `S` of vertices of `G` is an **`m`-path vertex cover** if every path in the induced
subgraph `G.induce Sᶜ` on the complement `Sᶜ` has fewer than `m` vertices in its support. -/
@[expose]
def IsPathVertexCover (G : SimpleGraph V) (m : ℕ) (S : Set V) : Prop :=
  ∀ ⦃u v : (Sᶜ : Set V)⦄ (p : (G.induce Sᶜ).Walk u v), p.IsPath → p.support.length < m

/-- Definitional expansion of `SimpleGraph.IsPathVertexCover`. -/
theorem isPathVertexCover_def (G : SimpleGraph V) (m : ℕ) (S : Set V) :
    G.IsPathVertexCover m S =
      (∀ ⦃u v : (Sᶜ : Set V)⦄ (p : (G.induce Sᶜ).Walk u v), p.IsPath → p.support.length < m) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsPathVertexCover`. -/
theorem isPathVertexCover_iff {G : SimpleGraph V} {m : ℕ} {S : Set V} :
    G.IsPathVertexCover m S ↔
      ∀ ⦃u v : (Sᶜ : Set V)⦄ (p : (G.induce Sᶜ).Walk u v), p.IsPath → p.support.length < m :=
  Iff.rfl

/-- The full vertex set `Set.univ` is an `m`-path vertex cover for every `m : ℕ`. -/
@[simp]
theorem isPathVertexCover_univ (G : SimpleGraph V) (m : ℕ) :
    G.IsPathVertexCover m Set.univ := by
  rintro ⟨u, hu⟩
  exact (hu (Set.mem_univ u)).elim

/-- A subset `S` is a `2`-path vertex cover of `G` if and only if `S` is an ordinary vertex cover
of `G`. -/
theorem isPathVertexCover_two_iff_isVertexCover {G : SimpleGraph V} {S : Set V} :
    G.IsPathVertexCover 2 S ↔ G.IsVertexCover S := by
  constructor
  · intro h u v huv
    by_contra! hmem
    have huv' : (G.induce Sᶜ).Adj ⟨u, hmem.1⟩ ⟨v, hmem.2⟩ := huv
    have hlt := h huv'.toWalk huv'.isPath_toWalk
    simp at hlt
  · intro h u v p _
    cases p with
    | nil => simp
    | @cons _ w _ hadj _ =>
      rcases h hadj with hu | hw
      · exact (u.2 hu).elim
      · exact (w.2 hw).elim

/-- A subset `S` is a `3`-path vertex cover of `G` if and only if its complement `Sᶜ` is a
dissociation set of `G`. -/
theorem isPathVertexCover_three_iff_isDissociationSet_compl {G : SimpleGraph V} {S : Set V} :
    G.IsPathVertexCover 3 S ↔ G.IsDissociationSet Sᶜ := by
  constructor
  · intro h u v w hu hv hw huv huw
    by_contra hvw
    let u' : (Sᶜ : Set V) := ⟨u, hu⟩
    let v' : (Sᶜ : Set V) := ⟨v, hv⟩
    let w' : (Sᶜ : Set V) := ⟨w, hw⟩
    have hvu' : (G.induce Sᶜ).Adj v' u' := huv.symm
    have huw' : (G.induce Sᶜ).Adj u' w' := huw
    let p : (G.induce Sᶜ).Walk v' w' := Walk.cons hvu' (Walk.cons huw' Walk.nil)
    have hvw' : v' ≠ w' := fun heq ↦ hvw (congrArg Subtype.val heq)
    have hp : p.IsPath := Walk.IsPath.mk' (by simp [p, hvu'.ne, huw'.ne, hvw'])
    have hlt := h p hp
    simp [p] at hlt
  · intro h u v p hp
    cases p with
    | nil => simp
    | @cons _ b' _ h₁ q =>
      cases q with
      | nil => simp
      | @cons _ c' _ h₂ r =>
        have huc : u = c' := Subtype.ext (h b'.2 u.2 c'.2 h₁.symm h₂)
        rw [Walk.cons_isPath_iff] at hp
        refine (hp.2 ?_).elim
        rw [huc, Walk.support_cons]
        exact List.mem_cons_of_mem b' r.start_mem_support

/-- A subset `D` is a dissociation set of `G` if and only if its complement `Dᶜ` is a `3`-path
vertex cover of `G`. -/
theorem isDissociationSet_iff_isPathVertexCover_three_compl {G : SimpleGraph V} {D : Set V} :
    G.IsDissociationSet D ↔ G.IsPathVertexCover 3 Dᶜ := by
  rw [isPathVertexCover_three_iff_isDissociationSet_compl, compl_compl]

/-- The **`m`-path vertex cover number** `ψₘ(G)`: the minimum cardinality of a finite `m`-path
vertex cover of `G`. -/
@[expose]
noncomputable def pathVertexCoverNum (G : SimpleGraph V) (m : ℕ) : ℕ :=
  sInf {n | ∃ S : Finset V, G.IsPathVertexCover m (S : Set V) ∧ #S = n}

/-- Definitional expansion of `SimpleGraph.pathVertexCoverNum`. -/
theorem pathVertexCoverNum_def (G : SimpleGraph V) (m : ℕ) :
    G.pathVertexCoverNum m =
      sInf {n | ∃ S : Finset V, G.IsPathVertexCover m (S : Set V) ∧ #S = n} :=
  rfl

/-- **Gallai-type duality for dissociation sets and `3`-path vertex covers**: on any finite simple
graph `G`, `G.dissocNum + G.pathVertexCoverNum 3 = Fintype.card V`. -/
theorem dissocNum_add_pathVertexCoverNum_three [Fintype V] (G : SimpleGraph V) :
    G.dissocNum + G.pathVertexCoverNum 3 = Fintype.card V := by
  classical
  let C : Set ℕ := {n | ∃ S : Finset V, G.IsPathVertexCover 3 (S : Set V) ∧ #S = n}
  have hC_ne : C.Nonempty := ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hD, hDcard⟩ := G.exists_isNDissociationSet_dissocNum
    have hcompl : G.IsPathVertexCover 3 ((Dᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl]
      exact isDissociationSet_iff_isPathVertexCover_three_compl.mp hD
    have hpsi_le : G.pathVertexCoverNum 3 ≤ #(Dᶜ : Finset V) :=
      Nat.sInf_le ⟨Dᶜ, hcompl, rfl⟩
    have hsum : #(Dᶜ : Finset V) + #D = Fintype.card V := Finset.card_compl_add_card D
    omega
  · obtain ⟨S, hS, hScard⟩ := Nat.sInf_mem hC_ne
    have hcompl : G.IsDissociationSet ((Sᶜ : Finset V) : Set V) := by
      rw [Finset.coe_compl]
      exact isPathVertexCover_three_iff_isDissociationSet_compl.mp hS
    have hdiss_ge : #(Sᶜ : Finset V) ≤ G.dissocNum := hcompl.card_le_dissocNum
    have hsum : #(Sᶜ : Finset V) + #S = Fintype.card V := Finset.card_compl_add_card S
    have hScard' : #S = G.pathVertexCoverNum 3 := hScard
    omega

/-- Expressing the dissociation number of a finite graph in terms of its `3`-path vertex cover
number: `G.dissocNum = Fintype.card V - G.pathVertexCoverNum 3`. -/
theorem dissocNum_eq_card_sub_pathVertexCoverNum_three [Fintype V] (G : SimpleGraph V) :
    G.dissocNum = Fintype.card V - G.pathVertexCoverNum 3 :=
  Nat.eq_sub_of_add_eq (G.dissocNum_add_pathVertexCoverNum_three)

end PathVertexCover

/-! ### 5. Bipartite Hall's Marriage Theorem (`↔` Equivalence) -/

section HallEquiv

variable {V : Type*} {G : SimpleGraph V}

/-- **Hall's marriage theorem (`↔` form for locally finite graphs)**: in a locally finite simple
graph `G` that is bipartite with parts `(p₁, p₂)` where `p₁` is finite, there exists a matching
subgraph `M` saturating `p₁` (`p₁ ⊆ M.verts`) if and only if every subset `s ⊆ p₁` satisfies
`s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard`. -/
theorem exists_isMatching_iff_forall_ncard_le [G.LocallyFinite] {p₁ p₂ : Set V}
    (h₁ : G.IsBipartiteWith p₁ p₂) (hp₁ : p₁.Finite) :
    (∃ M : Subgraph G, p₁ ⊆ M.verts ∧ M.IsMatching) ↔
      ∀ s ⊆ p₁, s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard := by
  refine ⟨?_, exists_isMatching_of_forall_ncard_le h₁⟩
  rintro ⟨M, hp₁M, hM⟩ s hs
  classical
  have hs_fin : s.Finite := hp₁.subset hs
  have hU_fin : (⋃ x ∈ s, G.neighborSet x).Finite :=
    hs_fin.biUnion fun x _ ↦ Set.toFinite (G.neighborSet x)
  let μ : V → V := fun x ↦ if hx : x ∈ M.verts then (hM hx).choose else x
  refine Set.ncard_le_ncard_of_injOn μ ?_ ?_ hU_fin
  · intro x hx
    have hxM : x ∈ M.verts := hp₁M (hs hx)
    have hadj : M.Adj x (μ x) := by
      simpa only [μ, dite_eq_left hxM] using (hM hxM).choose_spec.1
    exact Set.mem_biUnion hx (M.adj_sub hadj)
  · intro x hx y hy hxy
    have hxM : x ∈ M.verts := hp₁M (hs hx)
    have hyM : y ∈ M.verts := hp₁M (hs hy)
    have hx_adj : M.Adj x (μ x) := by
      simpa only [μ, dite_eq_left hxM] using (hM hxM).choose_spec.1
    have hy_adj : M.Adj y (μ y) := by
      simpa only [μ, dite_eq_left hyM] using (hM hyM).choose_spec.1
    rw [hxy] at hx_adj
    exact hM.eq_of_adj_left hx_adj.symm hy_adj.symm

/-- **Hall's marriage theorem (`↔` form for finite vertex types)**: in a simple graph `G` on a
finite vertex type `V` that is bipartite with parts `(p₁, p₂)`, there exists a matching subgraph
`M` saturating `p₁` (`p₁ ⊆ M.verts`) if and only if every subset `s ⊆ p₁` satisfies
`s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard`. -/
theorem exists_isMatching_iff_forall_ncard_le_of_finite [Finite V] {p₁ p₂ : Set V}
    (h₁ : G.IsBipartiteWith p₁ p₂) :
    (∃ M : Subgraph G, p₁ ⊆ M.verts ∧ M.IsMatching) ↔
      ∀ s ⊆ p₁, s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact exists_isMatching_iff_forall_ncard_le h₁ p₁.toFinite

end HallEquiv

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section SharpnessWitnesses

/-- The `6`-cycle `cycleGraph 6` has independence number `3`. -/
theorem indepNum_cycleGraph_six : (cycleGraph 6).indepNum = 3 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := (cycleGraph 6).exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    exact (by decide : ∀ t : Finset (Fin 6), (cycleGraph 6).IsIndepSet t → #t ≤ 3) s hs.isIndepSet
  · have h : (cycleGraph 6).IsIndepSet (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) := by decide
    simpa using h.card_le_indepNum

/-- The `6`-cycle `cycleGraph 6` has dissociation number `4`. -/
theorem dissocNum_cycleGraph_six : (cycleGraph 6).dissocNum = 4 := by
  refine le_antisymm ?_ ?_
  · refine dissocNum_le_iff.mpr fun s hs ↦ ?_
    rw [isDissociationSet_coe_iff_card_filter_adj_le_one] at hs
    exact (by decide :
      ∀ t : Finset (Fin 6), (∀ u ∈ t, #(t.filter ((cycleGraph 6).Adj u)) ≤ 1) → #t ≤ 4) s hs
  · have h : (cycleGraph 6).IsDissociationSet (({0, 1, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
      rw [isDissociationSet_coe_iff_card_filter_adj_le_one]
      decide
    simpa using h.card_le_dissocNum

/-- The `6`-cycle `cycleGraph 6` has `3`-path vertex cover number `2`. -/
theorem pathVertexCoverNum_three_cycleGraph_six : (cycleGraph 6).pathVertexCoverNum 3 = 2 := by
  have h := dissocNum_add_pathVertexCoverNum_three (cycleGraph 6)
  rw [dissocNum_cycleGraph_six, Fintype.card_fin] at h
  omega

/-- On `cycleGraph 6`, both inequalities `indepNum < dissocNum < 2 * indepNum` are strict. -/
theorem indepNum_lt_dissocNum_lt_two_mul_indepNum_cycleGraph_six :
    (cycleGraph 6).indepNum < (cycleGraph 6).dissocNum ∧
      (cycleGraph 6).dissocNum < 2 * (cycleGraph 6).indepNum := by
  rw [indepNum_cycleGraph_six, dissocNum_cycleGraph_six]
  omega

private lemma three_le_indepNum_completeBipartiteGraph_one_three :
    3 ≤ (completeBipartiteGraph (Fin 1) (Fin 3)).indepNum := by
  let leaves : Finset (Fin 1 ⊕ Fin 3) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hleaves : (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndepSet (leaves : Set _) := by
    intro u hu v hv _ hadj
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨a, -, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨b, -, rfl⟩
    simp [completeBipartiteGraph] at hadj
  have hcard : #leaves = 3 := by simp [leaves]
  exact hcard ▸ hleaves.card_le_indepNum

/-- The star graph `K₁,₃` (`completeBipartiteGraph (Fin 1) (Fin 3)`) has dissociation number `3`,
attaining the lower bound `dissocNum = indepNum` on a connected graph with edges. -/
theorem dissocNum_completeBipartiteGraph_one_three :
    (completeBipartiteGraph (Fin 1) (Fin 3)).dissocNum = 3 := by
  refine le_antisymm ?_ ?_
  · have hle : (completeBipartiteGraph (Fin 1) (Fin 3)).dissocNum ≤ 4 := by
      simpa using dissocNum_le_card (completeBipartiteGraph (Fin 1) (Fin 3))
    have hne : (completeBipartiteGraph (Fin 1) (Fin 3)).dissocNum ≠ 4 := by
      intro heq
      have huniv : (completeBipartiteGraph (Fin 1) (Fin 3)).IsDissociationSet Set.univ :=
        dissocNum_eq_card_iff_univ.mp (by simpa using heq)
      have h01 : (Sum.inr (0 : Fin 3) : Fin 1 ⊕ Fin 3) = Sum.inr 1 :=
        huniv (Set.mem_univ (Sum.inl 0)) (Set.mem_univ _) (Set.mem_univ _) (by simp) (by simp)
      cases h01
    omega
  · exact three_le_indepNum_completeBipartiteGraph_one_three.trans
      (indepNum_le_dissocNum (completeBipartiteGraph (Fin 1) (Fin 3)))

/-- The star graph `K₁,₃` (`completeBipartiteGraph (Fin 1) (Fin 3)`) has independence number `3`. -/
theorem indepNum_completeBipartiteGraph_one_three :
    (completeBipartiteGraph (Fin 1) (Fin 3)).indepNum = 3 :=
  le_antisymm
    ((indepNum_le_dissocNum _).trans_eq dissocNum_completeBipartiteGraph_one_three)
    three_le_indepNum_completeBipartiteGraph_one_three

/-- The complete graph `K₄` (`⊤ : SimpleGraph (Fin 4)`) has dissociation number `2`, attaining
`dissocNum = 2 * indepNum`. -/
theorem dissocNum_top_fin_four : (⊤ : SimpleGraph (Fin 4)).dissocNum = 2 :=
  dissocNum_top_of_nontrivial

private lemma indepNum_top_fin_four : (⊤ : SimpleGraph (Fin 4)).indepNum = 1 := by
  rw [← cliqueNum_compl, compl_top, cliqueNum_bot]

/-- On `K₄` (`⊤ : SimpleGraph (Fin 4)`), the upper bound `dissocNum = 2 * indepNum` is attained
with equality. -/
theorem dissocNum_eq_two_mul_indepNum_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).dissocNum = 2 * (⊤ : SimpleGraph (Fin 4)).indepNum := by
  rw [dissocNum_top_fin_four, indepNum_top_fin_four]

end SharpnessWitnesses

end SimpleGraph
