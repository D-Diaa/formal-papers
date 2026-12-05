module

public import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Prod

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Maximal Independent Sets in Triangle-Free Graphs and Vertex-Disjoint $P_3$ Packings

This module develops the extremal theory of maximal independent sets in finite triangle-free graphs
containing vertex-disjoint copies of the $3$-vertex path $P_3$, together with Cartesian-product
$P_3$-packing amplification and pentagon sharpness barriers:

1. **Vertex-disjoint $P_3$ packings (`IsP3Triple`, `IsP3Finset`, `IsDisjointP3Packing`,
   `HasDisjointP3Packing`, `maxDisjointP3`)**:
   - A $P_3$ triple `(a, b, c)` satisfies `a ≠ c ∧ G.Adj a b ∧ G.Adj b c`, and `G.IsP3Finset T`
     asserts `T = {a, b, c}` for some $P_3$ triple.
   - `G.IsDisjointP3Packing P` asserts that `P : Finset (Finset V)` consists of pairwise disjoint
     $P_3$ finsets; `G.HasDisjointP3Packing k` asserts the existence of such a packing of size `k`;
     `G.maxDisjointP3` is the maximum packing size computed via `Finset.sup`.
   - Deletion losses: deleting a single vertex decreases a $P_3$ packing by at most `1`, and
     deleting a closed neighborhood `N[v]` decreases a $P_3$ packing by at most `G.degree v`
     (since every $P_3$ containing `v` also contains a neighbor of `v`).
   - Characterization: `G.maxDisjointP3 = 0 ↔ ∀ v, G.degree v ≤ 1`.
2. **Cartesian-product $P_3$ amplification (`G □ H`)**:
   - A $P_3$ packing of size `k` in `G` lifts to `k * |W|` vertex-disjoint $P_3$'s in `G □ H`
     (and symmetrically `|V| * k` from `H`).
   - Combined amplification: a $P_3$ packing of size `s` and matching `M₁` in `G`, together with a
     matching `M₂` of size `t` in `H`, yield `s * (|W| - 2 * t) + |E(M₁)| * t` vertex-disjoint
     $P_3$'s in `G □ H` (and in particular `|E(M₁)| * |E(M₂)|` from two matchings).
3. **Branching inequality and path/cycle $P_3$-deficit bounds**:
   - The branching factor `misBranchingSum x = 2 ^ (-1/2 + 1/25) + 2 ^ (-(x+1)/2 + x/25)` is
     strictly decreasing and satisfies `misBranchingSum x < 1` for all `x ≥ 3`.
   - Path and cycle bounds: `(pathGraph n).misCount ≤ 2 ^ (n / 2 - k / 25)` for all `n`, and
     `(cycleGraph n).misCount ≤ 2 ^ (n / 2 - k / 25)` for all `n ≥ 4`.
4. **Balogh–Liu–Petříčková–Sharifzadeh $P_3$-deficit bound and Hujter–Tuza corollary**:
   - For every finite triangle-free graph `G` with `k` vertex-disjoint $P_3$'s,
     `(G.misCount : ℝ) ≤ 2 ^ (|V| / 2 - k / 25)`
     (`SimpleGraph.misCount_le_two_rpow_half_card_sub_div_twentyFive`).
   - Corollaries for `G.maxDisjointP3` and the Hujter–Tuza bound `(G.misCount : ℝ) ≤ 2 ^ (|V| / 2)`.
5. **Pentagon sharpness barrier (`c > 5.6`)**:
   - `cycleGraph 5`, `cycleGraph 5 ⊕g pathGraph 2`, and the general family
     `pentagonMatchingGraph m r` (disjoint union of `m ≥ 1` copies of $C_5$ and `r` edges $P_2$)
     are triangle-free graphs witnessing that no constant `c ≤ 56 / 10` can replace `25`.

## Main declarations

* `SimpleGraph.IsP3Triple`, `SimpleGraph.isP3Triple_iff`,
  `SimpleGraph.IsP3Finset`, `SimpleGraph.isP3Finset_iff`,
  `SimpleGraph.IsDisjointP3Packing`, `SimpleGraph.isDisjointP3Packing_iff`,
  `SimpleGraph.HasDisjointP3Packing`, `SimpleGraph.hasDisjointP3Packing_iff`,
  `SimpleGraph.maxDisjointP3`, `SimpleGraph.maxDisjointP3_def`,
  `SimpleGraph.hasDisjointP3Packing_maxDisjointP3`,
  `SimpleGraph.HasDisjointP3Packing.le_maxDisjointP3`,
  `SimpleGraph.maxDisjointP3_le_iff`, `SimpleGraph.three_mul_maxDisjointP3_le_card`,
  `SimpleGraph.maxDisjointP3_mono`, `SimpleGraph.maxDisjointP3_congr`,
  `SimpleGraph.maxDisjointP3_eq_zero_iff_forall_degree_le_one`.
* `SimpleGraph.HasDisjointP3Packing.induce_compl_singleton`,
  `SimpleGraph.HasDisjointP3Packing.induce_compl_closedNeighborSet`,
  `SimpleGraph.maxDisjointP3_le_induce_compl_singleton_add_one`,
  `SimpleGraph.maxDisjointP3_le_induce_compl_closedNeighborSet_add_degree`,
  `SimpleGraph.maxDisjointP3_le_induce_compl_closedNeighborSet_add_degree_add_one`.
* `SimpleGraph.HasDisjointP3Packing.boxProd_left`,
  `SimpleGraph.HasDisjointP3Packing.boxProd_right`,
  `SimpleGraph.hasDisjointP3Packing_boxProd_of_isMatching`,
  `SimpleGraph.HasDisjointP3Packing.boxProd_add_mul_matching`.
* `SimpleGraph.misBranchingSum`, `SimpleGraph.strictAnti_misBranchingSum`,
  `SimpleGraph.misBranchingSum_three_lt_one`, `SimpleGraph.misBranchingSum_lt_one_of_three_le`,
  `SimpleGraph.misCount_pathGraph_le_two_rpow`, `SimpleGraph.misCount_cycleGraph_le_two_rpow`.
* `SimpleGraph.misCount_le_two_rpow_half_card_sub_div_twentyFive`,
  `SimpleGraph.misCount_le_two_rpow_maxDisjointP3_of_cliqueFree_three`,
  `SimpleGraph.misCount_le_two_rpow_half_card_of_cliqueFree_three`.
* `SimpleGraph.CliqueFree.sum_three`,
  `SimpleGraph.two_rpow_lt_misCount_cycleGraph_five_of_le_five_point_six`,
  `SimpleGraph.five_point_six_lt_of_misCount_cycleGraph_five_bound`,
  `SimpleGraph.two_rpow_lt_misCount_cycleGraph_five_sum_pathGraph_two_of_le_five_point_six`,
  `SimpleGraph.five_point_six_lt_of_misCount_cycleGraph_five_sum_pathGraph_two_bound`,
  `SimpleGraph.pentagonMatchingGraph`,
  `SimpleGraph.two_rpow_lt_misCount_pentagonMatchingGraph_of_le_five_point_six`,
  `SimpleGraph.five_point_six_lt_of_misCount_pentagonMatchingGraph_bound`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Vertex-Disjoint $P_3$ Packings and Deletion Losses -/

section P3Packings

variable {V W : Type*}

/-- An ordered triple `(a, b, c)` of vertices in `G` forming a $3$-vertex path $a - b - c$. -/
def IsP3Triple (G : SimpleGraph V) (a b c : V) : Prop :=
  a ≠ c ∧ G.Adj a b ∧ G.Adj b c

@[simp, grind =]
lemma isP3Triple_iff (G : SimpleGraph V) (a b c : V) :
    G.IsP3Triple a b c ↔ a ≠ c ∧ G.Adj a b ∧ G.Adj b c :=
  Iff.rfl

lemma IsP3Triple.ne_ends {G : SimpleGraph V} {a b c : V} (h : G.IsP3Triple a b c) : a ≠ c := h.1

lemma IsP3Triple.adj_left {G : SimpleGraph V} {a b c : V} (h : G.IsP3Triple a b c) : G.Adj a b :=
  h.2.1

lemma IsP3Triple.adj_right {G : SimpleGraph V} {a b c : V} (h : G.IsP3Triple a b c) : G.Adj b c :=
  h.2.2

lemma IsP3Triple.ne_left {G : SimpleGraph V} {a b c : V} (h : G.IsP3Triple a b c) : a ≠ b :=
  h.2.1.ne

lemma IsP3Triple.ne_right {G : SimpleGraph V} {a b c : V} (h : G.IsP3Triple a b c) : b ≠ c :=
  h.2.2.ne

lemma IsP3Triple.card_triple_eq_three [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (h : G.IsP3Triple a b c) : ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair h.ne_right]
  simp [h.ne_left, h.ne_ends]

lemma IsP3Triple.mono {G H : SimpleGraph V} (hGH : G ≤ H) {a b c : V} (h : G.IsP3Triple a b c) :
    H.IsP3Triple a b c :=
  ⟨h.1, hGH h.2.1, hGH h.2.2⟩

lemma IsP3Triple.map_embedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {a b c : V}
    (h : G.IsP3Triple a b c) : H.IsP3Triple (f a) (f b) (f c) :=
  ⟨f.injective.ne h.1, f.map_rel_iff.mpr h.2.1, f.map_rel_iff.mpr h.2.2⟩

lemma IsP3Triple.sum_inl {G : SimpleGraph V} (H : SimpleGraph W) {a b c : V}
    (h : G.IsP3Triple a b c) : (G ⊕g H).IsP3Triple (Sum.inl a) (Sum.inl b) (Sum.inl c) :=
  ⟨Sum.inl_injective.ne h.1, h.2.1, h.2.2⟩

lemma IsP3Triple.sum_inr (G : SimpleGraph V) {H : SimpleGraph W} {a b c : W}
    (h : H.IsP3Triple a b c) : (G ⊕g H).IsP3Triple (Sum.inr a) (Sum.inr b) (Sum.inr c) :=
  ⟨Sum.inr_injective.ne h.1, h.2.1, h.2.2⟩

/-- A finset `T : Finset V` is a $P_3$ finset in `G` if `T = {a, b, c}` for some $P_3$ triple. -/
def IsP3Finset (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∃ a b c : V, G.IsP3Triple a b c ∧ (T : Set V) = {a, b, c}

lemma isP3Finset_iff (G : SimpleGraph V) (T : Finset V) :
    G.IsP3Finset T ↔ ∃ a b c : V, G.IsP3Triple a b c ∧ (T : Set V) = {a, b, c} :=
  Iff.rfl

lemma isP3Finset_triple [DecidableEq V] {G : SimpleGraph V} {a b c : V} (h : G.IsP3Triple a b c) :
    G.IsP3Finset {a, b, c} :=
  ⟨a, b, c, h, by simp⟩

lemma IsP3Finset.card_eq_three {G : SimpleGraph V} {T : Finset V} (h : G.IsP3Finset T) :
    T.card = 3 := by
  classical
  rcases h with ⟨a, b, c, h3, hset⟩
  have hT : T = {a, b, c} := by
    ext x; simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using Set.ext_iff.mp hset x
  exact hT ▸ h3.card_triple_eq_three

lemma IsP3Finset.nonempty {G : SimpleGraph V} {T : Finset V} (h : G.IsP3Finset T) : T.Nonempty :=
  Finset.card_pos.mp (by rw [h.card_eq_three]; omega)

lemma IsP3Finset.mono {G H : SimpleGraph V} (hGH : G ≤ H) {T : Finset V} (h : G.IsP3Finset T) :
    H.IsP3Finset T := by
  rcases h with ⟨a, b, c, h3, hset⟩
  exact ⟨a, b, c, h3.mono hGH, hset⟩

lemma IsP3Finset.map_embedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) {T : Finset V}
    (h : G.IsP3Finset T) : H.IsP3Finset (T.map f.toEmbedding) := by
  rcases h with ⟨a, b, c, h3, hset⟩
  refine ⟨f a, f b, f c, h3.map_embedding f, ?_⟩
  ext w
  simp only [Finset.coe_map, Set.mem_image, hset, Set.mem_insert_iff, Set.mem_singleton_iff,
    RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ hv.elim (fun h ↦ Or.inl (congrArg f h))
      (fun h ↦ Or.inr (h.elim (fun h ↦ Or.inl (congrArg f h)) (fun h ↦ Or.inr (congrArg f h)))),
    fun hw ↦ hw.elim (fun h ↦ ⟨a, Or.inl rfl, h.symm⟩)
      (fun h ↦ h.elim (fun h ↦ ⟨b, Or.inr (Or.inl rfl), h.symm⟩)
        (fun h ↦ ⟨c, Or.inr (Or.inr rfl), h.symm⟩))⟩

/-- A finset `P` of vertex finsets is a vertex-disjoint $P_3$ packing in `G` if every member is a
$P_3$ finset and distinct members are pairwise disjoint. -/
def IsDisjointP3Packing (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, G.IsP3Finset T) ∧ (P : Set (Finset V)).PairwiseDisjoint id

@[simp, grind =]
lemma isDisjointP3Packing_iff (G : SimpleGraph V) (P : Finset (Finset V)) :
    G.IsDisjointP3Packing P ↔
      (∀ T ∈ P, G.IsP3Finset T) ∧ (P : Set (Finset V)).PairwiseDisjoint id :=
  Iff.rfl

lemma isDisjointP3Packing_empty (G : SimpleGraph V) : G.IsDisjointP3Packing ∅ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩

lemma IsDisjointP3Packing.subset {G : SimpleGraph V} {P Q : Finset (Finset V)}
    (hP : G.IsDisjointP3Packing P) (hQP : Q ⊆ P) : G.IsDisjointP3Packing Q :=
  ⟨fun T hT ↦ hP.1 T (hQP hT), hP.2.subset (Finset.coe_subset.mpr hQP)⟩

lemma IsDisjointP3Packing.mono {G H : SimpleGraph V} (hGH : G ≤ H) {P : Finset (Finset V)}
    (hP : G.IsDisjointP3Packing P) : H.IsDisjointP3Packing P :=
  ⟨fun T hT ↦ (hP.1 T hT).mono hGH, hP.2⟩

lemma IsDisjointP3Packing.three_mul_card_le_card [Fintype V] {G : SimpleGraph V}
    {P : Finset (Finset V)} (hP : G.IsDisjointP3Packing P) : 3 * P.card ≤ Fintype.card V := by
  classical
  have hbi : (P.biUnion id).card = 3 * P.card := by
    rw [Finset.card_biUnion hP.2]
    calc
      ∑ u ∈ P, (id u).card = ∑ _u ∈ P, 3 :=
        Finset.sum_congr rfl fun T hT ↦ (hP.1 T hT).card_eq_three
      _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hbi]
  exact Finset.card_le_univ _

lemma IsDisjointP3Packing.map_embedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {P : Finset (Finset V)} (hP : G.IsDisjointP3Packing P) :
    H.IsDisjointP3Packing (P.map (Finset.mapEmbedding f.toEmbedding).toEmbedding) := by
  refine ⟨fun S hS ↦ ?_, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩
  · rcases Finset.mem_map.mp hS with ⟨T, hT, rfl⟩
    exact (hP.1 T hT).map_embedding f
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp hS₁) with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hS₂) with ⟨T₂, hT₂, rfl⟩
    have hdisj := hP.2 hT₁ hT₂ (fun h ↦ hne (congrArg _ h))
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_map.mp hw₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_map.mp hw₂ with ⟨v₂, hv₂, hfeq⟩
    exact Finset.disjoint_left.mp hdisj hv₁ (f.injective hfeq.symm ▸ hv₂)

/-- `G.HasDisjointP3Packing k` holds if `G` contains `k` pairwise vertex-disjoint copies of
$P_3$. -/
def HasDisjointP3Packing (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ P : Finset (Finset V), G.IsDisjointP3Packing P ∧ P.card = k

lemma hasDisjointP3Packing_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasDisjointP3Packing k ↔ ∃ P : Finset (Finset V), G.IsDisjointP3Packing P ∧ P.card = k :=
  Iff.rfl

@[simp]
lemma hasDisjointP3Packing_zero (G : SimpleGraph V) : G.HasDisjointP3Packing 0 :=
  ⟨∅, G.isDisjointP3Packing_empty, Finset.card_empty⟩

lemma HasDisjointP3Packing.of_le {G : SimpleGraph V} {k m : ℕ} (hk : G.HasDisjointP3Packing k)
    (hmk : m ≤ k) : G.HasDisjointP3Packing m := by
  rcases hk with ⟨P, hP, rfl⟩
  obtain ⟨Q, hQP, hQcard⟩ := Finset.exists_subset_card_eq hmk
  exact ⟨Q, hP.subset hQP, hQcard⟩

lemma HasDisjointP3Packing.mono {G H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ}
    (hk : G.HasDisjointP3Packing k) : H.HasDisjointP3Packing k := by
  rcases hk with ⟨P, hP, hcard⟩; exact ⟨P, hP.mono hGH, hcard⟩

lemma HasDisjointP3Packing.map_embedding {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    {k : ℕ} (hk : G.HasDisjointP3Packing k) : H.HasDisjointP3Packing k := by
  rcases hk with ⟨P, hP, hcard⟩
  exact ⟨_, hP.map_embedding f, by rw [Finset.card_map, hcard]⟩

lemma HasDisjointP3Packing.congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasDisjointP3Packing k ↔ H.HasDisjointP3Packing k :=
  ⟨fun h ↦ h.map_embedding e.toEmbedding, fun h ↦ h.map_embedding e.symm.toEmbedding⟩

lemma HasDisjointP3Packing.three_mul_le_card [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.HasDisjointP3Packing k) : 3 * k ≤ Fintype.card V := by
  rcases hk with ⟨P, hP, rfl⟩; exact hP.three_mul_card_le_card

lemma HasDisjointP3Packing.sum_left {G : SimpleGraph V} (H : SimpleGraph W) {k : ℕ}
    (hk : G.HasDisjointP3Packing k) : (G ⊕g H).HasDisjointP3Packing k :=
  hk.map_embedding ⟨Function.Embedding.inl, by intro _ _; rfl⟩

lemma HasDisjointP3Packing.sum_right (G : SimpleGraph V) {H : SimpleGraph W} {k : ℕ}
    (hk : H.HasDisjointP3Packing k) : (G ⊕g H).HasDisjointP3Packing k :=
  hk.map_embedding ⟨Function.Embedding.inr, by intro _ _; rfl⟩

private lemma isDisjointP3Packing_union {G : SimpleGraph V} {Q₁ Q₂ : Finset (Finset V)}
    [DecidableEq V] (h₁ : G.IsDisjointP3Packing Q₁) (h₂ : G.IsDisjointP3Packing Q₂)
    (hdisj : ∀ S₁ ∈ Q₁, ∀ S₂ ∈ Q₂, Disjoint S₁ S₂) :
    G.IsDisjointP3Packing (Q₁ ∪ Q₂) ∧ (Q₁ ∪ Q₂).card = Q₁.card + Q₂.card := by
  have hQ : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ by
    obtain ⟨v, hv⟩ := (h₁.1 S hS₁).nonempty
    exact Finset.disjoint_left.mp (hdisj S hS₁ S hS₂) hv hv
  refine ⟨⟨fun S hS ↦ (Finset.mem_union.mp hS).elim (h₁.1 S) (h₂.1 S), fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩,
    Finset.card_union_of_disjoint hQ⟩
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hS₁) with a | a <;>
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hS₂) with b | b
  · exact h₁.2 a b hne
  · exact hdisj S₁ a S₂ b
  · exact (hdisj S₂ b S₁ a).symm
  · exact h₂.2 a b hne

lemma HasDisjointP3Packing.sum_add {G : SimpleGraph V} {H : SimpleGraph W} {k₁ k₂ : ℕ}
    (h₁ : G.HasDisjointP3Packing k₁) (h₂ : H.HasDisjointP3Packing k₂) :
    (G ⊕g H).HasDisjointP3Packing (k₁ + k₂) := by
  classical
  let fl : G ↪g G ⊕g H := ⟨Function.Embedding.inl, by intro _ _; rfl⟩
  let fr : H ↪g G ⊕g H := ⟨Function.Embedding.inr, by intro _ _; rfl⟩
  rcases h₁ with ⟨P₁, hP₁, rfl⟩
  rcases h₂ with ⟨P₂, hP₂, rfl⟩
  obtain ⟨hU, hcard⟩ := isDisjointP3Packing_union (hP₁.map_embedding fl) (hP₂.map_embedding fr)
    fun S₁ hS₁ S₂ hS₂ ↦ by
      rcases Finset.mem_map.mp hS₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hS₂ with ⟨_, _, rfl⟩
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨_, _, h⟩
      cases h
  exact ⟨_, hU, by rw [hcard, Finset.card_map, Finset.card_map]⟩

/-- The maximum number of pairwise vertex-disjoint $3$-vertex paths $P_3$ in a finite graph `G`,
defined via `Finset.sup` over `Finset.range (Fintype.card V / 3 + 1)`. -/
noncomputable def maxDisjointP3 [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.range (Fintype.card V / 3 + 1)).sup fun k ↦
    if G.HasDisjointP3Packing k then k else 0

/-- Definitional expansion of `SimpleGraph.maxDisjointP3`. -/
lemma maxDisjointP3_def [Fintype V] (G : SimpleGraph V)
    [DecidablePred G.HasDisjointP3Packing] :
    G.maxDisjointP3 =
      (Finset.range (Fintype.card V / 3 + 1)).sup fun k ↦
        if G.HasDisjointP3Packing k then k else 0 := by
  classical
  simp only [maxDisjointP3]
  exact Finset.sup_congr rfl fun k _ ↦ by split_ifs <;> rfl

/-- Every finite graph admits a vertex-disjoint $P_3$ packing achieving `G.maxDisjointP3`. -/
theorem hasDisjointP3Packing_maxDisjointP3 [Fintype V] (G : SimpleGraph V) :
    G.HasDisjointP3Packing G.maxDisjointP3 := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (Finset.range (Fintype.card V / 3 + 1))
    ⟨0, by simp⟩ (fun k ↦ if G.HasDisjointP3Packing k then k else 0)
  rw [G.maxDisjointP3_def, hk]
  split_ifs with h
  · exact h
  · exact G.hasDisjointP3Packing_zero

/-- Any vertex-disjoint $P_3$ packing in a finite graph has size at most `G.maxDisjointP3`. -/
theorem HasDisjointP3Packing.le_maxDisjointP3 [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.HasDisjointP3Packing k) : k ≤ G.maxDisjointP3 := by
  classical
  rw [G.maxDisjointP3_def]
  have hklt : k ∈ Finset.range (Fintype.card V / 3 + 1) := by
    rw [Finset.mem_range]; have := hk.three_mul_le_card; omega
  simpa [hk] using Finset.le_sup (f := fun m ↦ if G.HasDisjointP3Packing m then m else 0) hklt

@[simp, grind =]
lemma hasDisjointP3Packing_iff_le_maxDisjointP3 [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.HasDisjointP3Packing k ↔ k ≤ G.maxDisjointP3 :=
  ⟨HasDisjointP3Packing.le_maxDisjointP3, G.hasDisjointP3Packing_maxDisjointP3.of_le⟩

lemma maxDisjointP3_le_iff [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    G.maxDisjointP3 ≤ m ↔ ∀ k, G.HasDisjointP3Packing k → k ≤ m :=
  ⟨fun h _ hk ↦ hk.le_maxDisjointP3.trans h, fun h ↦ h _ G.hasDisjointP3Packing_maxDisjointP3⟩

theorem three_mul_maxDisjointP3_le_card [Fintype V] (G : SimpleGraph V) :
    3 * G.maxDisjointP3 ≤ Fintype.card V :=
  G.hasDisjointP3Packing_maxDisjointP3.three_mul_le_card

theorem maxDisjointP3_mono [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.maxDisjointP3 ≤ H.maxDisjointP3 :=
  (G.hasDisjointP3Packing_maxDisjointP3.mono hGH).le_maxDisjointP3

theorem maxDisjointP3_congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.maxDisjointP3 = H.maxDisjointP3 :=
  le_antisymm
    (((HasDisjointP3Packing.congr e).mp G.hasDisjointP3Packing_maxDisjointP3).le_maxDisjointP3)
    (((HasDisjointP3Packing.congr e).mpr H.hasDisjointP3Packing_maxDisjointP3).le_maxDisjointP3)

/-- A finite graph has `maxDisjointP3 = 0` if and only if every vertex has degree at most `1`. -/
theorem maxDisjointP3_eq_zero_iff_forall_degree_le_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxDisjointP3 = 0 ↔ ∀ v : V, G.degree v ≤ 1 := by
  classical
  constructor
  · intro h0 v
    by_contra hlt
    have hgt : 1 < (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; omega
    obtain ⟨a, c, ha, hc, hac⟩ := Finset.one_lt_card_iff.mp hgt
    have h3 : G.IsP3Triple a v c :=
      ⟨hac, ((G.mem_neighborFinset v a).mp ha).symm, (G.mem_neighborFinset v c).mp hc⟩
    have hpack : G.HasDisjointP3Packing 1 :=
      ⟨{{a, v, c}}, ⟨fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ isP3Finset_triple h3, by simp⟩,
        Finset.card_singleton _⟩
    have := hpack.le_maxDisjointP3; omega
  · intro hdeg
    by_contra hne
    obtain ⟨P, hP, hPcard⟩ := G.hasDisjointP3Packing_maxDisjointP3.of_le (by omega : 1 ≤ _)
    obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    rcases hP.1 T hT with ⟨a, b, c, h3, -⟩
    have hsub : ({a, c} : Finset V) ⊆ G.neighborFinset b := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (G.mem_neighborFinset b x).mpr h3.adj_left.symm
      · rw [Finset.mem_singleton.mp hx]
        exact (G.mem_neighborFinset b c).mpr h3.adj_right
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair h3.ne_ends, G.card_neighborFinset_eq_degree] at hle
    have := hdeg b; omega

/-! #### Deletion losses for $P_3$ packings -/

private lemma hasDisjointP3Packing_induce_of_subset {G : SimpleGraph V} {U : Set V}
    {P : Finset (Finset V)} (hP : G.IsDisjointP3Packing P)
    (hU : ∀ T ∈ P, ∀ x ∈ T, x ∈ U) :
    (G.induce U).HasDisjointP3Packing P.card := by
  classical
  let lift : Finset V → Finset U := fun T ↦
    T.preimage (Subtype.val : U → V) Subtype.val_injective.injOn
  have hinj : Set.InjOn lift (P : Set (Finset V)) := by
    intro T₁ hT₁ T₂ hT₂ heq
    ext x
    by_cases hx : x ∈ U
    · simpa [lift] using Finset.ext_iff.mp heq ⟨x, hx⟩
    · exact ⟨fun h ↦ (hx (hU T₁ (Finset.mem_coe.mp hT₁) x h)).elim,
        fun h ↦ (hx (hU T₂ (Finset.mem_coe.mp hT₂) x h)).elim⟩
  refine ⟨P.image lift, ⟨fun S hS ↦ ?_, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩,
    Finset.card_image_of_injOn hinj⟩
  · rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    rcases hP.1 T hT with ⟨a, b, c, h3, hset⟩
    have hmem : ∀ v, v ∈ ({a, b, c} : Set V) → v ∈ U := fun v hv ↦
      hU T hT v (Finset.mem_coe.mp (hset.symm ▸ hv))
    refine ⟨⟨a, hmem a (by simp)⟩, ⟨b, hmem b (by simp)⟩, ⟨c, hmem c (by simp)⟩,
      ⟨fun h ↦ h3.ne_ends (congrArg Subtype.val h), h3.adj_left, h3.adj_right⟩, ?_⟩
    ext ⟨x, hx⟩
    simp only [lift, Finset.coe_preimage, Set.mem_preimage, hset, Set.mem_insert_iff,
      Set.mem_singleton_iff, Subtype.mk.injEq]
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₁) with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₂) with ⟨T₂, hT₂, rfl⟩
    have hdisj := hP.2 hT₁ hT₂ (fun h ↦ hne (congrArg lift h))
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Finset.disjoint_left.mp hdisj (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂)

private lemma card_filter_exists_mem_le_of_pairwiseDisjoint [DecidableEq V]
    {P : Finset (Finset V)} (hdisj : (P : Set (Finset V)).PairwiseDisjoint id) (A : Finset V) :
    (P.filter fun T ↦ ∃ x ∈ A, x ∈ T).card ≤ A.card := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨a₀, _⟩ := hA
    let hit := P.filter fun T ↦ ∃ x ∈ A, x ∈ T
    have hpick : ∀ T ∈ hit, ∃ x ∈ A, x ∈ T := fun T hT ↦ (Finset.mem_filter.mp hT).2
    let f : Finset V → V := fun T ↦ if h : T ∈ hit then (hpick T h).choose else a₀
    refine Finset.card_le_card_of_injOn f (fun T hT ↦ ?_) ?_
    · have hT' : T ∈ hit := Finset.mem_coe.mp hT
      have hf : f T = (hpick T hT').choose := by simp [f, hT']
      rw [Finset.mem_coe, hf]
      exact (hpick T hT').choose_spec.1
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : T₁ ∈ hit := Finset.mem_coe.mp hT₁
      have h2 : T₂ ∈ hit := Finset.mem_coe.mp hT₂
      by_contra hne
      have hd := hdisj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne
      have hm1 : f T₁ ∈ T₁ := by
        have hf : f T₁ = (hpick T₁ h1).choose := by simp [f, h1]
        rw [hf]; exact (hpick T₁ h1).choose_spec.2
      have hm2 : f T₂ ∈ T₂ := by
        have hf : f T₂ = (hpick T₂ h2).choose := by simp [f, h2]
        rw [hf]; exact (hpick T₂ h2).choose_spec.2
      exact Finset.disjoint_left.mp hd hm1 (heq ▸ hm2)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

/-- Deleting a vertex subset `A` removes at most `A.card` disjoint $P_3$'s from any packing. -/
theorem HasDisjointP3Packing.induce_compl_finset {G : SimpleGraph V} {k : ℕ}
    (hk : G.HasDisjointP3Packing k) (A : Finset V) :
    (G.induce (A : Set V)ᶜ).HasDisjointP3Packing (k - A.card) := by
  classical
  rcases hk with ⟨P, hP, rfl⟩
  let Q := P.filter fun T ↦ ∀ x ∈ T, x ∉ (A : Set V)
  have hQ : (G.induce (A : Set V)ᶜ).HasDisjointP3Packing Q.card :=
    hasDisjointP3Packing_induce_of_subset (hP.subset (Finset.filter_subset _ _))
      fun T hT x hx ↦ (Finset.mem_filter.mp hT).2 x hx
  have hhit := card_filter_exists_mem_le_of_pairwiseDisjoint hP.2 A
  have hcomp : (P.filter fun T ↦ ∃ x ∈ A, x ∈ T) =
      P.filter fun T ↦ ¬ (∀ x ∈ T, x ∉ (A : Set V)) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_coe, not_forall, not_not]
    exact ⟨fun ⟨hT, x, hxA, hxT⟩ ↦ ⟨hT, x, hxT, hxA⟩,
      fun ⟨hT, x, hxT, hxA⟩ ↦ ⟨hT, x, hxA, hxT⟩⟩
  have hsplit : Q.card + (P.filter fun T ↦ ∃ x ∈ A, x ∈ T).card = P.card := by
    rw [hcomp]; exact Finset.card_filter_add_card_filter_not _
  exact hQ.of_le (by omega)

/-- Deleting a single vertex `v` decreases a $P_3$ packing by at most `1`. -/
theorem HasDisjointP3Packing.induce_compl_singleton {G : SimpleGraph V} {k : ℕ}
    (hk : G.HasDisjointP3Packing k) (v : V) :
    (G.induce ({v}ᶜ : Set V)).HasDisjointP3Packing (k - 1) := by
  have h := hk.induce_compl_finset {v}
  rw [Finset.coe_singleton, Finset.card_singleton] at h
  exact h

/-- Deleting the closed neighborhood `N[v]` decreases a $P_3$ packing by at most `G.degree v`,
because every $P_3$ containing `v` must also contain a neighbor of `v`. -/
theorem HasDisjointP3Packing.induce_compl_closedNeighborSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : G.HasDisjointP3Packing k) (v : V) :
    (G.induce (G.closedNeighborSet v)ᶜ).HasDisjointP3Packing (k - G.degree v) := by
  classical
  rcases hk with ⟨P, hP, rfl⟩
  let Q := P.filter fun T ↦ ∀ x ∈ T, x ∉ G.closedNeighborSet v
  have hQ : (G.induce (G.closedNeighborSet v)ᶜ).HasDisjointP3Packing Q.card :=
    hasDisjointP3Packing_induce_of_subset (hP.subset (Finset.filter_subset _ _))
      fun T hT x hx ↦ (Finset.mem_filter.mp hT).2 x hx
  have hsub : (P.filter fun T ↦ ∃ x ∈ G.closedNeighborFinset v, x ∈ T) ⊆
      P.filter fun T ↦ ∃ x ∈ G.neighborFinset v, x ∈ T := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTP, x, hxcl, hxT⟩
    refine Finset.mem_filter.mpr ⟨hTP, ?_⟩
    rw [G.closedNeighborFinset_def v, Finset.mem_insert] at hxcl
    rcases hxcl with rfl | hxn
    · rcases hP.1 T hTP with ⟨a, b, c, h3, hset⟩
      have hv_mem : x ∈ ({a, b, c} : Set V) := hset ▸ Finset.mem_coe.mpr hxT
      rcases hv_mem with rfl | rfl | rfl
      · exact ⟨b, (G.mem_neighborFinset x b).mpr h3.adj_left,
          Finset.mem_coe.mp (hset.symm ▸ by simp)⟩
      · exact ⟨a, (G.mem_neighborFinset x a).mpr h3.adj_left.symm,
          Finset.mem_coe.mp (hset.symm ▸ by simp)⟩
      · exact ⟨b, (G.mem_neighborFinset x b).mpr h3.adj_right.symm,
          Finset.mem_coe.mp (hset.symm ▸ by simp)⟩
    · exact ⟨x, hxn, hxT⟩
  have hhit : (P.filter fun T ↦ ∃ x ∈ G.closedNeighborFinset v, x ∈ T).card ≤ G.degree v :=
    (Finset.card_le_card hsub).trans
      ((card_filter_exists_mem_le_of_pairwiseDisjoint hP.2 (G.neighborFinset v)).trans
        (G.card_neighborFinset_eq_degree v).le)
  have hcomp : (P.filter fun T ↦ ∃ x ∈ G.closedNeighborFinset v, x ∈ T) =
      P.filter fun T ↦ ¬ (∀ x ∈ T, x ∉ G.closedNeighborSet v) := by
    ext T
    simp only [Finset.mem_filter, not_forall, not_not, ← G.coe_closedNeighborFinset v,
      Finset.mem_coe]
    exact ⟨fun ⟨hT, x, hx1, hx2⟩ ↦ ⟨hT, x, hx2, hx1⟩,
      fun ⟨hT, x, hx2, hx1⟩ ↦ ⟨hT, x, hx1, hx2⟩⟩
  have hsplit :
      Q.card + (P.filter fun T ↦ ∃ x ∈ G.closedNeighborFinset v, x ∈ T).card = P.card := by
    rw [hcomp]; exact Finset.card_filter_add_card_filter_not _
  exact hQ.of_le (by omega)

/-- Deleting a single vertex decreases `maxDisjointP3` by at most `1`. -/
theorem maxDisjointP3_le_induce_compl_singleton_add_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    G.maxDisjointP3 ≤ (G.induce ({v}ᶜ : Set V)).maxDisjointP3 + 1 := by
  have h := (G.hasDisjointP3Packing_maxDisjointP3.induce_compl_singleton v).le_maxDisjointP3
  omega

/-- Deleting a closed neighborhood `N[v]` decreases `maxDisjointP3` by at most `G.degree v`. -/
theorem maxDisjointP3_le_induce_compl_closedNeighborSet_add_degree [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    [Fintype ((G.closedNeighborSet v)ᶜ : Set V)] :
    G.maxDisjointP3 ≤ (G.induce (G.closedNeighborSet v)ᶜ).maxDisjointP3 + G.degree v := by
  have h := (G.hasDisjointP3Packing_maxDisjointP3.induce_compl_closedNeighborSet v).le_maxDisjointP3
  omega

/-- Deleting a closed neighborhood `N[v]` decreases `maxDisjointP3` by at most `G.degree v + 1`. -/
theorem maxDisjointP3_le_induce_compl_closedNeighborSet_add_degree_add_one [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    [Fintype ((G.closedNeighborSet v)ᶜ : Set V)] :
    G.maxDisjointP3 ≤ (G.induce (G.closedNeighborSet v)ᶜ).maxDisjointP3 + (G.degree v + 1) :=
  (G.maxDisjointP3_le_induce_compl_closedNeighborSet_add_degree v).trans (by omega)

end P3Packings

/-! ### 2. Cartesian-Product $P_3$ Packing Amplification -/

section BoxProdPacking

variable {V W : Type*}

private lemma isDisjointP3Packing_boxProd_horizontal [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} (H : SimpleGraph W) {P : Finset (Finset V)}
    (hP : G.IsDisjointP3Packing P) (W₀ : Finset W) :
    let fH : Finset V × W → Finset (V × W) :=
      fun p ↦ p.1.map (boxProdLeft G H p.2).toEmbedding
    (G □ H).IsDisjointP3Packing ((P ×ˢ W₀).image fH) ∧
      ((P ×ˢ W₀).image fH).card = P.card * W₀.card := by
  intro fH
  have hinj : Set.InjOn fH ((P ×ˢ W₀ : Finset (Finset V × W)) : Set (Finset V × W)) := by
    rintro ⟨T₁, w₁⟩ h₁ ⟨T₂, w₂⟩ h₂ heq
    obtain ⟨v₀, hv₀⟩ := (hP.1 T₁ (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).1).nonempty
    have hmem : (v₀, w₁) ∈ fH (T₂, w₂) := heq ▸ Finset.mem_map.mpr ⟨v₀, hv₀, rfl⟩
    rcases Finset.mem_map.mp hmem with ⟨_, _, hpair⟩
    have hw : w₁ = w₂ := (Prod.mk.inj hpair).2.symm
    subst hw
    exact Prod.ext (Finset.map_injective (boxProdLeft G H w₁).toEmbedding heq) rfl
  refine ⟨⟨fun S hS ↦ ?_, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp hS with ⟨⟨T, w⟩, hTw, rfl⟩
    exact (hP.1 T (Finset.mem_product.mp hTw).1).map_embedding (boxProdLeft G H w)
  · rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₁) with ⟨⟨T₁, w₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₂) with ⟨⟨T₂, w₂⟩, h₂, rfl⟩
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro ⟨v, w⟩ hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨a₁, ha₁, hpair₁⟩
    rcases Finset.mem_map.mp hx₂ with ⟨a₂, ha₂, hpair₂⟩
    rcases Prod.mk.inj hpair₁ with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hpair₂ with ⟨rfl, hw⟩
    have hw' : w₁ = w₂ := hw.symm
    subst hw'
    have hTne : T₁ ≠ T₂ := fun h ↦ hne (congrArg (fun T ↦ fH (T, w₁)) h)
    exact Finset.disjoint_left.mp
      (hP.2 (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 hTne) ha₁ ha₂
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product]

/-- Every $P_3$ packing of size `k` in `G` lifts across `W` to a $P_3$ packing of size
`k * Fintype.card W` in the Cartesian product `G □ H`. -/
theorem HasDisjointP3Packing.boxProd_left [Fintype W] {G : SimpleGraph V} (H : SimpleGraph W)
    {k : ℕ} (hk : G.HasDisjointP3Packing k) :
    (G □ H).HasDisjointP3Packing (k * Fintype.card W) := by
  classical
  rcases hk with ⟨P, hP, rfl⟩
  obtain ⟨hpack, hcard⟩ := isDisjointP3Packing_boxProd_horizontal H hP (Finset.univ : Finset W)
  exact ⟨_, hpack, by rw [hcard, Finset.card_univ]⟩

/-- Symmetrically, every $P_3$ packing of size `k` in `H` lifts across `V` to a $P_3$ packing of
size `Fintype.card V * k` in `G □ H`. -/
theorem HasDisjointP3Packing.boxProd_right [Fintype V] (G : SimpleGraph V) {H : SimpleGraph W}
    {k : ℕ} (hk : H.HasDisjointP3Packing k) :
    (G □ H).HasDisjointP3Packing (Fintype.card V * k) := by
  rw [mul_comm]
  exact (HasDisjointP3Packing.congr (boxProdComm G H)).mpr (hk.boxProd_left G)

private lemma exists_edge_endpoints {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ u v : V, e = s(u, v) ∧ G.Adj u v := by
  induction e with | h u v => exact ⟨u, v, rfl, he⟩

private lemma subgraph_mem_verts_of_mem_edgeSet {G : SimpleGraph V} {M : G.Subgraph}
    {e : Sym2 V} (he : e ∈ M.edgeSet) {v : V} (hv : v ∈ e) : v ∈ M.verts := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
  exact M.edge_vert he

private lemma matching_edge_unique {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching)
    {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ M.edgeSet) (h₂ : e₂ ∈ M.edgeSet)
    {v : V} (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
  exact congrArg (s(v, ·)) (hM.eq_of_adj_left h₁ h₂)

private lemma card_verts_eq_two_mul_ncard_edgeSet [Finite W] {H : SimpleGraph W}
    {M : H.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let E : Finset (Sym2 W) := M.edgeSet.toFinset
  have hbij : (E.biUnion fun e ↦ e.toFinset) = M.verts.toFinset := by
    ext w
    simp only [Finset.mem_biUnion, E, Set.mem_toFinset, Sym2.mem_toFinset]
    exact ⟨fun ⟨e, he, hwe⟩ ↦ subgraph_mem_verts_of_mem_edgeSet he hwe,
      fun hw ↦ let ⟨w', hww', _⟩ := hM hw; ⟨s(w, w'), hww', Sym2.mem_mk_left w w'⟩⟩
  have hdisj : (E : Set (Sym2 W)).PairwiseDisjoint fun e ↦ e.toFinset := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    exact hne (matching_edge_unique hM (Set.mem_toFinset.mp (Finset.mem_coe.mp he₁))
      (Set.mem_toFinset.mp (Finset.mem_coe.mp he₂))
      (Sym2.mem_toFinset.mp hw₁) (Sym2.mem_toFinset.mp hw₂))
  rw [Set.ncard_eq_toFinset_card' M.verts, ← hbij, Finset.card_biUnion hdisj,
    Set.ncard_eq_toFinset_card' M.edgeSet]
  calc
    ∑ e ∈ E, e.toFinset.card = ∑ _e ∈ E, 2 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      obtain ⟨u, v, rfl, huv⟩ := exists_edge_endpoints (M.edgeSet_subset (Set.mem_toFinset.mp he))
      have hset : s(u, v).toFinset = {u, v} := by ext x; simp
      rw [hset, Finset.card_pair huv.ne]
    _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Combined Cartesian-product $P_3$ amplification: if `G` has a $P_3$ packing of size `s` and a
matching `M₁`, and `H` has a matching `M₂` of size `t = M₂.edgeSet.ncard`, then `G □ H` contains
at least `s * (Fintype.card W - 2 * t) + M₁.edgeSet.ncard * t` pairwise vertex-disjoint $P_3$'s. -/
theorem HasDisjointP3Packing.boxProd_add_mul_matching [Finite V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {s : ℕ}
    (hs : G.HasDisjointP3Packing s)
    {M₁ : G.Subgraph} (hM₁ : M₁.IsMatching)
    {M₂ : H.Subgraph} (hM₂ : M₂.IsMatching) :
    (G □ H).HasDisjointP3Packing
      (s * (Fintype.card W - 2 * M₂.edgeSet.ncard) + M₁.edgeSet.ncard * M₂.edgeSet.ncard) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases hs with ⟨P, hP, rfl⟩
  let W₀ : Finset W := Finset.univ \ M₂.verts.toFinset
  have hW₀_card : W₀.card = Fintype.card W - 2 * M₂.edgeSet.ncard := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      ← Set.ncard_eq_toFinset_card' M₂.verts, card_verts_eq_two_mul_ncard_edgeSet hM₂]
  obtain ⟨hQ₁_pack, hQ₁_card⟩ := isDisjointP3Packing_boxProd_horizontal H hP W₀
  rw [hW₀_card] at hQ₁_card
  let E₁ : Finset (Sym2 V) := M₁.edgeSet.toFinset
  let E₂ : Finset (Sym2 W) := M₂.edgeSet.toFinset
  by_cases hE : (E₁ ×ˢ E₂).Nonempty
  · obtain ⟨⟨e₁₀, e₂₀⟩, he₀⟩ := hE
    obtain ⟨v₀, _, _, _⟩ :=
      exists_edge_endpoints (M₁.edgeSet_subset (Set.mem_toFinset.mp (Finset.mem_product.mp he₀).1))
    obtain ⟨w₀, _, _, _⟩ :=
      exists_edge_endpoints (M₂.edgeSet_subset (Set.mem_toFinset.mp (Finset.mem_product.mp he₀).2))
    let end₁ : Sym2 V → V × V := fun e ↦
      if h : e ∈ M₁.edgeSet then
        let h' := exists_edge_endpoints (M₁.edgeSet_subset h)
        (h'.choose, h'.choose_spec.choose)
      else (v₀, v₀)
    let end₂ : Sym2 W → W × W := fun e ↦
      if h : e ∈ M₂.edgeSet then
        let h' := exists_edge_endpoints (M₂.edgeSet_subset h)
        (h'.choose, h'.choose_spec.choose)
      else (w₀, w₀)
    have hEnd₁ : ∀ {e} (he : e ∈ M₁.edgeSet),
        e = s((end₁ e).1, (end₁ e).2) ∧ G.Adj (end₁ e).1 (end₁ e).2 := by
      intro e he
      have hspec := (exists_edge_endpoints (M₁.edgeSet_subset he)).choose_spec.choose_spec
      simpa [end₁, he] using hspec
    have hEnd₂ : ∀ {e} (he : e ∈ M₂.edgeSet),
        e = s((end₂ e).1, (end₂ e).2) ∧ H.Adj (end₂ e).1 (end₂ e).2 := by
      intro e he
      have hspec := (exists_edge_endpoints (M₂.edgeSet_subset he)).choose_spec.choose_spec
      simpa [end₂, he] using hspec
    let fM : Sym2 V × Sym2 W → Finset (V × W) := fun p ↦
      {((end₁ p.1).2, (end₂ p.2).1), ((end₁ p.1).1, (end₂ p.2).1), ((end₁ p.1).1, (end₂ p.2).2)}
    have hfM_mem : ∀ {e₁ e₂} (he₁ : e₁ ∈ M₁.edgeSet) (he₂ : e₂ ∈ M₂.edgeSet) {x : V × W},
        x ∈ fM (e₁, e₂) → x.1 ∈ e₁ ∧ x.2 ∈ e₂ := by
      intro e₁ e₂ he₁ he₂ ⟨a, b⟩ hx
      have h1 : e₁ = s((end₁ e₁).1, (end₁ e₁).2) := (hEnd₁ he₁).1
      have h2 : e₂ = s((end₂ e₂).1, (end₂ e₂).2) := (hEnd₂ he₂).1
      simp only [fM, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simpa [← h1] using Sym2.mem_mk_right (end₁ e₁).1 (end₁ e₁).2,
          by simpa [← h2] using Sym2.mem_mk_left (end₂ e₂).1 (end₂ e₂).2⟩
      · exact ⟨by simpa [← h1] using Sym2.mem_mk_left (end₁ e₁).1 (end₁ e₁).2,
          by simpa [← h2] using Sym2.mem_mk_left (end₂ e₂).1 (end₂ e₂).2⟩
      · exact ⟨by simpa [← h1] using Sym2.mem_mk_left (end₁ e₁).1 (end₁ e₁).2,
          by simpa [← h2] using Sym2.mem_mk_right (end₂ e₂).1 (end₂ e₂).2⟩
    have hinjM : Set.InjOn fM ((E₁ ×ˢ E₂ : Finset (Sym2 V × Sym2 W)) : Set (Sym2 V × Sym2 W)) := by
      rintro ⟨e₁, e₂⟩ h₁ ⟨e₁', e₂'⟩ h₂ heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₁) with ⟨he₁, he₂⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h₂) with ⟨he₁', he₂'⟩
      dsimp at he₁ he₂ he₁' he₂'
      have hm := hfM_mem (Set.mem_toFinset.mp he₁') (Set.mem_toFinset.mp he₂')
        (heq ▸ (by simp [fM] : ((end₁ e₁).1, (end₂ e₂).1) ∈ fM (e₁, e₂)))
      have hv1 : (end₁ e₁).1 ∈ e₁ := by
        simpa [← (hEnd₁ (Set.mem_toFinset.mp he₁)).1] using Sym2.mem_mk_left (end₁ e₁).1 (end₁ e₁).2
      have hw1 : (end₂ e₂).1 ∈ e₂ := by
        simpa [← (hEnd₂ (Set.mem_toFinset.mp he₂)).1] using Sym2.mem_mk_left (end₂ e₂).1 (end₂ e₂).2
      exact Prod.ext
        (matching_edge_unique hM₁ (Set.mem_toFinset.mp he₁) (Set.mem_toFinset.mp he₁') hv1 hm.1)
        (matching_edge_unique hM₂ (Set.mem_toFinset.mp he₂) (Set.mem_toFinset.mp he₂') hw1 hm.2)
    have hQ₂_pack : (G □ H).IsDisjointP3Packing ((E₁ ×ˢ E₂).image fM) := by
      refine ⟨fun S hS ↦ ?_, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩
      · rcases Finset.mem_image.mp hS with ⟨⟨e₁, e₂⟩, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨he₁, he₂⟩
        dsimp at he₁ he₂
        have h1 := (hEnd₁ (Set.mem_toFinset.mp he₁)).2
        have h2 := (hEnd₂ (Set.mem_toFinset.mp he₂)).2
        exact isP3Finset_triple ⟨fun h ↦ h1.ne (Prod.mk.inj h).1.symm,
          boxProd_adj_left.mpr h1.symm, boxProd_adj_right.mpr h2⟩
      · rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₁) with ⟨⟨e₁, e₂⟩, h₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hS₂) with ⟨⟨e₁', e₂'⟩, h₂, rfl⟩
        rcases Finset.mem_product.mp h₁ with ⟨he₁, he₂⟩
        rcases Finset.mem_product.mp h₂ with ⟨he₁', he₂'⟩
        dsimp at he₁ he₂ he₁' he₂'
        rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
        intro x hx₁ hx₂
        have hm₁ := hfM_mem (Set.mem_toFinset.mp he₁) (Set.mem_toFinset.mp he₂) hx₁
        have hm₂ := hfM_mem (Set.mem_toFinset.mp he₁') (Set.mem_toFinset.mp he₂') hx₂
        have eq1 := matching_edge_unique hM₁ (Set.mem_toFinset.mp he₁) (Set.mem_toFinset.mp he₁')
          hm₁.1 hm₂.1
        have eq2 := matching_edge_unique hM₂ (Set.mem_toFinset.mp he₂) (Set.mem_toFinset.mp he₂')
          hm₁.2 hm₂.2
        exact hne (congrArg fM (Prod.ext eq1 eq2))
    obtain ⟨hU, hUcard⟩ := isDisjointP3Packing_union hQ₁_pack hQ₂_pack fun S₁ hS₁ S₂ hS₂ ↦ by
      rcases Finset.mem_image.mp hS₁ with ⟨⟨T, w⟩, hTw, rfl⟩
      rcases Finset.mem_image.mp hS₂ with ⟨⟨e₁, e₂⟩, hp, rfl⟩
      have hw_not : w ∉ M₂.verts := by simpa [W₀] using (Finset.mem_product.mp hTw).2
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
      have he₂ := Set.mem_toFinset.mp (Finset.mem_product.mp hp).2
      have hm := hfM_mem (Set.mem_toFinset.mp (Finset.mem_product.mp hp).1) he₂ hx₂
      exact hw_not (subgraph_mem_verts_of_mem_edgeSet he₂ hm.2)
    refine ⟨_, hU, ?_⟩
    rw [hUcard, hQ₁_card, Finset.card_image_of_injOn hinjM, Finset.card_product,
      Set.ncard_eq_toFinset_card' M₁.edgeSet, Set.ncard_eq_toFinset_card' M₂.edgeSet]
  · have hzero : M₁.edgeSet.ncard * M₂.edgeSet.ncard = 0 := by
      have hempty := Finset.not_nonempty_iff_eq_empty.mp hE
      have hcard0 : E₁.card * E₂.card = 0 := by
        rw [← Finset.card_product, hempty, Finset.card_empty]
      rwa [Set.ncard_eq_toFinset_card' M₁.edgeSet, Set.ncard_eq_toFinset_card' M₂.edgeSet]
    rw [hzero, add_zero]
    exact ⟨_, hQ₁_pack, hQ₁_card⟩

/-- Matchings `M₁` in `G` and `M₂` in `H` produce `M₁.edgeSet.ncard * M₂.edgeSet.ncard`
pairwise vertex-disjoint $P_3$'s in `G □ H` (one from each $C_4$ product of matching edges). -/
theorem hasDisjointP3Packing_boxProd_of_isMatching [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {M₁ : G.Subgraph} (hM₁ : M₁.IsMatching)
    {M₂ : H.Subgraph} (hM₂ : M₂.IsMatching) :
    (G □ H).HasDisjointP3Packing (M₁.edgeSet.ncard * M₂.edgeSet.ncard) := by
  have : Fintype W := Fintype.ofFinite W
  simpa using (G.hasDisjointP3Packing_zero).boxProd_add_mul_matching hM₁ hM₂

end BoxProdPacking

/-! ### 3. Branching Inequality and Path/Cycle $P_3$-Deficit Bounds -/

section BranchingAndPathsCycles

/-- The branching factor $f(x) = 2^{-1/2 + 1/25} + 2^{-(x+1)/2 + x/25}$ appearing in the
inductive step of the triangle-free maximal independent set bound. -/
noncomputable def misBranchingSum (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 25) + (2 : ℝ) ^ (-(x + 1) / 2 + x / 25)

/-- Definitional expansion of `SimpleGraph.misBranchingSum`. -/
lemma misBranchingSum_def (x : ℝ) :
    misBranchingSum x =
      (2 : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 25) + (2 : ℝ) ^ (-(x + 1) / 2 + x / 25) :=
  rfl

/-- The branching factor `misBranchingSum` is strictly decreasing on `ℝ`. -/
theorem strictAnti_misBranchingSum : StrictAnti misBranchingSum := by
  intro x y hxy
  rw [misBranchingSum_def, misBranchingSum_def]
  have hlt : (2 : ℝ) ^ (-(y + 1) / 2 + y / 25) < (2 : ℝ) ^ (-(x + 1) / 2 + x / 25) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  linarith

private lemma two_rpow_neg_div_lt_div {a b : ℝ} {n q : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) (hpow : b ^ n < a ^ n * (2 : ℝ) ^ q) :
    (2 : ℝ) ^ (-(q : ℝ) / (n : ℝ)) < a / b := by
  have hpos_lhs : 0 < (2 : ℝ) ^ (-(q : ℝ) / (n : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hpos_rhs : 0 < a / b := div_pos ha hb
  rw [← Real.rpow_lt_rpow_iff hpos_lhs.le hpos_rhs.le (Nat.cast_pos.mpr hn : (0 : ℝ) < n),
    ← Real.rpow_mul two_pos.le, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    Real.rpow_neg two_pos.le, Real.rpow_natCast, Real.rpow_natCast, div_pow,
    inv_lt_iff_one_lt_mul₀ (by positivity)]
  rw [div_mul_eq_mul_div, one_lt_div (pow_pos hb n)]
  linarith

/-- At `x = 3`, the branching factor satisfies `misBranchingSum 3 < 1` (numerically `≈ 0.9987`). -/
theorem misBranchingSum_three_lt_one : misBranchingSum 3 < 1 := by
  rw [misBranchingSum_def]
  have h1 : (2 : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 25) < 8 / 11 := by
    have heq : -(1 : ℝ) / 2 + 1 / 25 = -((23 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by norm_num
    rw [heq]
    exact two_rpow_neg_div_lt_div (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (-((3 : ℝ) + 1) / 2 + 3 / 25) < 3 / 11 := by
    have heq : -((3 : ℝ) + 1) / 2 + 3 / 25 = -((47 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) := by norm_num
    rw [heq]
    exact two_rpow_neg_div_lt_div (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- For every `x ≥ 3`, the branching factor satisfies `misBranchingSum x < 1`. -/
theorem misBranchingSum_lt_one_of_three_le {x : ℝ} (hx : 3 ≤ x) : misBranchingSum x < 1 :=
  (strictAnti_misBranchingSum.antitone hx).trans_lt misBranchingSum_three_lt_one

private lemma furedi_step_factor_le_one :
    (2 : ℝ) ^ (-(1 : ℝ) + 1 / 25) + (2 : ℝ) ^ (-(3 : ℝ) / 2 + 1 / 25) ≤ 1 := by
  have h1 : (2 : ℝ) ^ (-(1 : ℝ) + 1 / 25) < 3 / 5 := by
    have heq : -(1 : ℝ) + 1 / 25 = -((24 : ℕ) : ℝ) / ((25 : ℕ) : ℝ) := by norm_num
    rw [heq]
    exact two_rpow_neg_div_lt_div (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (-(3 : ℝ) / 2 + 1 / 25) < 2 / 5 := by
    have heq : -(3 : ℝ) / 2 + 1 / 25 = -((73 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) := by norm_num
    rw [heq]
    exact two_rpow_neg_div_lt_div (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma furedi_step_combine {a b : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (ha : a ≤ (2 : ℝ) ^ (((n - 2 : ℕ) : ℝ) / 2 - (((n - 2) / 3 : ℕ) : ℝ) / 25))
    (hb : b ≤ (2 : ℝ) ^ (((n - 3 : ℕ) : ℝ) / 2 - (((n - 3) / 3 : ℕ) : ℝ) / 25)) :
    a + b ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - ((n / 3 : ℕ) : ℝ) / 25) := by
  have hdiv2 : (n / 3 : ℕ) ≤ (n - 2) / 3 + 1 := by omega
  have hdiv3 : (n / 3 : ℕ) = (n - 3) / 3 + 1 := by omega
  have hcast2 : ((n / 3 : ℕ) : ℝ) ≤ (((n - 2) / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv2
  have hcast3 : ((n / 3 : ℕ) : ℝ) = (((n - 3) / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv3
  let E : ℝ := (n : ℝ) / 2 - ((n / 3 : ℕ) : ℝ) / 25
  have hexp2 : ((n - 2 : ℕ) : ℝ) / 2 - (((n - 2) / 3 : ℕ) : ℝ) / 25 ≤ E + (-(1 : ℝ) + 1 / 25) := by
    rw [Nat.cast_sub (by omega)]; dsimp [E]; linarith
  have hexp3 :
      ((n - 3 : ℕ) : ℝ) / 2 - (((n - 3) / 3 : ℕ) : ℝ) / 25 ≤ E + (-(3 : ℝ) / 2 + 1 / 25) := by
    rw [Nat.cast_sub (by omega)]; dsimp [E]; linarith
  calc
    a + b ≤ (2 : ℝ) ^ (E + (-(1 : ℝ) + 1 / 25)) + (2 : ℝ) ^ (E + (-(3 : ℝ) / 2 + 1 / 25)) :=
        add_le_add (ha.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp2))
          (hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp3))
    _ = (2 : ℝ) ^ E * (2 : ℝ) ^ (-(1 : ℝ) + 1 / 25) +
          (2 : ℝ) ^ E * (2 : ℝ) ^ (-(3 : ℝ) / 2 + 1 / 25) := by
        rw [Real.rpow_add two_pos E (-(1 : ℝ) + 1 / 25),
          Real.rpow_add two_pos E (-(3 : ℝ) / 2 + 1 / 25)]
    _ = (2 : ℝ) ^ E * ((2 : ℝ) ^ (-(1 : ℝ) + 1 / 25) + (2 : ℝ) ^ (-(3 : ℝ) / 2 + 1 / 25)) :=
        (mul_add _ _ _).symm
    _ ≤ (2 : ℝ) ^ E * 1 :=
        mul_le_mul_of_nonneg_left furedi_step_factor_le_one (Real.rpow_pos_of_pos two_pos _).le
    _ = (2 : ℝ) ^ E := mul_one _

private lemma pathGraph_misCount_le_two_rpow_div_three (n : ℕ) :
    ((pathGraph n).misCount : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - ((n / 3 : ℕ) : ℝ) / 25) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [misCount_pathGraph_zero]; norm_num
    | 1 =>
      rw [misCount_pathGraph_one, Nat.cast_one]
      exact Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    | 2 => rw [misCount_pathGraph_two]; norm_num
    | 3 =>
      rw [misCount_pathGraph_three]
      calc
        ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2 - ((3 / 3 : ℕ) : ℝ) / 25) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    | m + 4 =>
      rw [misCount_pathGraph_eq_add (by omega), Nat.cast_add]
      exact furedi_step_combine (by omega) (ih _ (by omega)) (ih _ (by omega))

/-- For every `n` and every vertex-disjoint $P_3$ packing of size `k` in `pathGraph n`,
`(pathGraph n).misCount ≤ 2 ^ (n / 2 - k / 25)`. -/
theorem misCount_pathGraph_le_two_rpow {n k : ℕ} (hk : (pathGraph n).HasDisjointP3Packing k) :
    ((pathGraph n).misCount : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - (k : ℝ) / 25) := by
  have h3 : 3 * k ≤ n := by simpa using hk.three_mul_le_card
  have hle : (k : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ n / 3)
  exact (pathGraph_misCount_le_two_rpow_div_three n).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

private lemma five_le_two_rpow_cycle5 : (5 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2 - 1 / 25) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((5 : ℝ) / 2 - 1 / 25) := Real.rpow_pos_of_pos two_pos _
  rw [← Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ 5) hpos.le (by norm_num : (0 : ℝ) < 50),
    ← Real.rpow_mul two_pos.le]
  have heq : ((5 : ℝ) / 2 - 1 / 25) * 50 = (123 : ℕ) := by norm_num
  rw [heq, Real.rpow_natCast, show (5 : ℝ) ^ (50 : ℝ) = (5 : ℝ) ^ (50 : ℕ) from
    Real.rpow_natCast 5 50]
  norm_num

private lemma cycleGraph_misCount_le_two_rpow_div_three (n : ℕ) (hn : 4 ≤ n) :
    ((cycleGraph n).misCount : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - ((n / 3 : ℕ) : ℝ) / 25) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 => omega
    | 4 =>
      rw [misCount_cycleGraph_four]
      calc
        ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((4 : ℝ) / 2 - ((4 / 3 : ℕ) : ℝ) / 25) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    | 5 => rw [misCount_cycleGraph_five]; simpa using five_le_two_rpow_cycle5
    | 6 =>
      have h6 : (cycleGraph 6).misCount = 5 := by
        rw [misCount_cycleGraph_eq_add (le_refl 6), misCount_cycleGraph_four,
          misCount_cycleGraph_three]
      rw [h6]
      exact five_le_two_rpow_cycle5.trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    | m + 7 =>
      rw [misCount_cycleGraph_eq_add (by omega), Nat.cast_add]
      exact furedi_step_combine (by omega) (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))

/-- For every `n ≥ 4` and every vertex-disjoint $P_3$ packing of size `k` in `cycleGraph n`,
`(cycleGraph n).misCount ≤ 2 ^ (n / 2 - k / 25)`. -/
theorem misCount_cycleGraph_le_two_rpow {n k : ℕ} (hn : 4 ≤ n)
    (hk : (cycleGraph n).HasDisjointP3Packing k) :
    ((cycleGraph n).misCount : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 - (k : ℝ) / 25) := by
  have h3 : 3 * k ≤ n := by simpa using hk.three_mul_le_card
  have hle : (k : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ n / 3)
  exact (cycleGraph_misCount_le_two_rpow_div_three n hn).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

end BranchingAndPathsCycles

/-! ### 4. The Balogh–Liu–Petříčková–Sharifzadeh $P_3$-Deficit Bound and Hujter–Tuza Corollary -/

section MainBound

variable {V : Type*}

private lemma cliqueFree_comap_embedding {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {r : ℕ} (hcf : G.CliqueFree r) : H.CliqueFree r :=
  hcf.comap ⟨f.toHom, f.injective⟩

private lemma misCount_le_two_rpow_of_connected_degree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hconn : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) {k : ℕ} (hk : G.HasDisjointP3Packing k) :
    (G.misCount : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2 - (k : ℝ) / 25) := by
  rcases hconn.nonempty_iso_pathGraph_or_cycleGraph_of_degree_le_two hdeg with
    hpath | ⟨h3, hcyc⟩
  · obtain ⟨e⟩ := hpath
    rw [misCount_congr e]
    exact misCount_pathGraph_le_two_rpow ((HasDisjointP3Packing.congr e).mp hk)
  · obtain ⟨e⟩ := hcyc
    have h4 : 4 ≤ Fintype.card V := by
      by_contra hlt
      have hcard3 : Fintype.card V = 3 := by omega
      have hcf_cyc : (cycleGraph (Fintype.card V)).CliqueFree 3 :=
        cliqueFree_comap_embedding e.symm.toEmbedding hcf
      have hcf3 : (cycleGraph 3).CliqueFree 3 := hcard3 ▸ hcf_cyc
      refine hcf3 Finset.univ ⟨fun a _ b _ hab ↦ by rw [cycleGraph_three_eq_top]; exact hab, ?_⟩
      rw [Finset.card_univ, Fintype.card_fin]
    rw [misCount_congr e]
    exact misCount_cycleGraph_le_two_rpow h4 ((HasDisjointP3Packing.congr e).mp hk)

private lemma sum_maxDisjointP3_connectedComponent [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp]
    {k : ℕ} (hk : G.HasDisjointP3Packing k) :
    k ≤ ∑ c : G.ConnectedComponent, (G.induce c.supp).maxDisjointP3 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases hk with ⟨P, hP, rfl⟩
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have hcomp_exists : ∀ T ∈ P, ∃ c : G.ConnectedComponent, ∀ v ∈ T, v ∈ c.supp := by
      intro T hT
      rcases hP.1 T hT with ⟨a, b, c, h3, hset⟩
      refine ⟨G.connectedComponentMk b, fun v hv ↦ ?_⟩
      have hv' : v ∈ ({a, b, c} : Set V) := hset ▸ Finset.mem_coe.mpr hv
      rw [ConnectedComponent.mem_supp_iff]
      rcases hv' with rfl | rfl | rfl
      · exact ConnectedComponent.sound h3.adj_left.reachable
      · rfl
      · exact ConnectedComponent.sound h3.adj_right.symm.reachable
    let compOf : Finset V → G.ConnectedComponent := fun T ↦
      if h : T ∈ P then (hcomp_exists T h).choose else G.connectedComponentMk v₀
    have hcompOf_mem : ∀ {T} (hT : T ∈ P), ∀ v ∈ T, v ∈ (compOf T).supp := by
      intro T hT
      simpa [compOf, hT] using (hcomp_exists T hT).choose_spec
    have hcard_part : P.card =
        ∑ c : G.ConnectedComponent, (P.filter fun T ↦ compOf T = c).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext T
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨compOf T, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
    rw [hcard_part]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    let Pc := P.filter fun T ↦ compOf T = c
    have hpack_c : (G.induce c.supp).HasDisjointP3Packing Pc.card :=
      hasDisjointP3Packing_induce_of_subset (hP.subset (Finset.filter_subset _ _))
        fun T hT v hv ↦ by
          have h1 := Finset.mem_filter.mp hT
          rw [← h1.2]
          exact hcompOf_mem h1.1 v hv
    exact hpack_c.le_maxDisjointP3
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hP0 : P.card = 0 := by have := hP.three_mul_card_le_card; omega
    rw [hP0]; exact Nat.zero_le _

private lemma card_eq_sum_connectedComponent [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
  classical
  have heq : (Finset.univ : Finset V) =
      Finset.univ.biUnion fun c : G.ConnectedComponent ↦ c.supp.toFinset := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, Set.mem_toFinset,
      ConnectedComponent.mem_supp_iff, true_iff]
    exact ⟨G.connectedComponentMk v, rfl⟩
  have hdisj :
      ((Finset.univ : Finset G.ConnectedComponent) : Set G.ConnectedComponent).PairwiseDisjoint
        fun c ↦ c.supp.toFinset := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 := (c₁.mem_supp_iff v).mp (Set.mem_toFinset.mp hv₁)
    have h2 := (c₂.mem_supp_iff v).mp (Set.mem_toFinset.mp hv₂)
    exact hne (h1.symm.trans h2)
  rw [← Finset.card_univ, heq, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun c _ ↦ Set.toFinset_card c.supp

private lemma misCount_le_two_rpow_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 → ∀ {k : ℕ}, G.HasDisjointP3Packing k →
        (G.misCount : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2 - (k : ℝ) / 25) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard G hcf k hk
    classical
    by_cases hdeg3 : ∃ v : V, 3 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hdeg3
      let Sv : Set V := ({v} : Set V)ᶜ
      let Scl : Set V := (G.closedNeighborSet v)ᶜ
      have hcard_v : Fintype.card Sv = Fintype.card V - 1 := by
        rw [Fintype.card_of_subtype (s := Finset.univ.erase v) (fun _ ↦ by simp [Sv]),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have hcard_cl : Fintype.card Scl = Fintype.card V - (G.degree v + 1) := by
        rw [Fintype.card_of_subtype (s := Finset.univ \ G.closedNeighborFinset v)
            (fun x ↦ by simp [Scl, G.mem_closedNeighborFinset v x]),
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, G.card_closedNeighborFinset v]
      have hv_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      have hcl_le : G.degree v + 1 ≤ Fintype.card V := by
        rw [← G.card_closedNeighborFinset v]; exact Finset.card_le_univ _
      have ih_v := ih (Fintype.card V - 1) (by omega) hcard_v (G.induce Sv)
        (cliqueFree_comap_embedding (Embedding.induce Sv) hcf) (hk.induce_compl_singleton v)
      have ih_cl := ih (Fintype.card V - (G.degree v + 1)) (by omega) hcard_cl
        (G.induce Scl) (cliqueFree_comap_embedding (Embedding.induce Scl) hcf)
        (hk.induce_compl_closedNeighborSet v)
      have hbranch : (G.misCount : ℝ) ≤
          ((G.induce Sv).misCount : ℝ) + ((G.induce Scl).misCount : ℝ) := by
        exact_mod_cast G.misCount_le_add_induce_compl v
      have hk1 : (k : ℝ) - 1 ≤ ((k - 1 : ℕ) : ℝ) := by
        rcases le_or_gt 1 k with h | h
        · rw [Nat.cast_sub h]; simp
        · have : k = 0 := by omega
          subst this; norm_num
      have hkd : (k : ℝ) - (G.degree v : ℝ) ≤ ((k - G.degree v : ℕ) : ℝ) := by
        rcases le_or_gt (G.degree v) k with h | h
        · rw [Nat.cast_sub h]
        · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
          have : (k : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast h.le
          linarith
      let E : ℝ := (Fintype.card V : ℝ) / 2 - (k : ℝ) / 25
      have hexp_v : (Fintype.card Sv : ℝ) / 2 - ((k - 1 : ℕ) : ℝ) / 25 ≤
          E + (-(1 : ℝ) / 2 + 1 / 25) := by
        rw [hcard_v, Nat.cast_sub hv_pos, Nat.cast_one]; dsimp [E]; linarith
      have hexp_cl : (Fintype.card Scl : ℝ) / 2 - ((k - G.degree v : ℕ) : ℝ) / 25 ≤
          E + (-((G.degree v : ℝ) + 1) / 2 + (G.degree v : ℝ) / 25) := by
        rw [hcard_cl, Nat.cast_sub hcl_le, Nat.cast_add, Nat.cast_one]; dsimp [E]; linarith
      have hdeg_real : (3 : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hv
      have hsum_lt := misBranchingSum_lt_one_of_three_le hdeg_real
      calc
        (G.misCount : ℝ)
          ≤ ((G.induce Sv).misCount : ℝ) + ((G.induce Scl).misCount : ℝ) := hbranch
        _ ≤ (2 : ℝ) ^ (E + (-(1 : ℝ) / 2 + 1 / 25)) +
              (2 : ℝ) ^ (E + (-((G.degree v : ℝ) + 1) / 2 + (G.degree v : ℝ) / 25)) :=
            add_le_add (ih_v.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_v))
              (ih_cl.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_cl))
        _ = (2 : ℝ) ^ E * (2 : ℝ) ^ (-(1 : ℝ) / 2 + 1 / 25) +
              (2 : ℝ) ^ E * (2 : ℝ) ^ (-((G.degree v : ℝ) + 1) / 2 + (G.degree v : ℝ) / 25) := by
            rw [Real.rpow_add two_pos E (-(1 : ℝ) / 2 + 1 / 25),
              Real.rpow_add two_pos E (-((G.degree v : ℝ) + 1) / 2 + (G.degree v : ℝ) / 25)]
        _ = (2 : ℝ) ^ E * misBranchingSum (G.degree v : ℝ) := by
            rw [← mul_add, misBranchingSum_def]
        _ ≤ (2 : ℝ) ^ E * 1 :=
            mul_le_mul_of_nonneg_left hsum_lt.le (Real.rpow_pos_of_pos two_pos _).le
        _ = (2 : ℝ) ^ E := mul_one _
    · push Not at hdeg3
      have hdeg2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by have := hdeg3 v; omega
      have hcomp_bound : ∀ c : G.ConnectedComponent,
          ((G.induce c.supp).misCount : ℝ) ≤
            (2 : ℝ) ^ ((Fintype.card c.supp : ℝ) / 2 -
              ((G.induce c.supp).maxDisjointP3 : ℝ) / 25) := by
        intro c
        have hdeg_c : ∀ v : c.supp, (G.induce c.supp).degree v ≤ 2 := by
          intro v
          have hsub : ((G.induce c.supp).neighborFinset v).map
              (Function.Embedding.subtype _) ⊆ G.neighborFinset v.1 := by
            intro w hw
            rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
            exact (G.mem_neighborFinset v.1 u.1).mpr
              (((G.induce c.supp).mem_neighborFinset v u).mp hu)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_map, (G.induce c.supp).card_neighborFinset_eq_degree v,
            G.card_neighborFinset_eq_degree v.1] at hle
          exact hle.trans (hdeg2 v.1)
        exact misCount_le_two_rpow_of_connected_degree_le_two
          (cliqueFree_comap_embedding (Embedding.induce c.supp) hcf) c.connected_toSimpleGraph
          hdeg_c (G.induce c.supp).hasDisjointP3Packing_maxDisjointP3
      have hsum_k : (k : ℝ) ≤
          ∑ c : G.ConnectedComponent, ((G.induce c.supp).maxDisjointP3 : ℝ) := by
        exact_mod_cast sum_maxDisjointP3_connectedComponent G hk
      have hsum_n : (Fintype.card V : ℝ) =
          ∑ c : G.ConnectedComponent, (Fintype.card c.supp : ℝ) := by
        exact_mod_cast card_eq_sum_connectedComponent G
      calc
        (G.misCount : ℝ)
          = ∏ c : G.ConnectedComponent, ((G.induce c.supp).misCount : ℝ) := by
            rw [G.misCount_eq_prod_connectedComponent, Nat.cast_prod]
        _ ≤ ∏ c : G.ConnectedComponent,
              (2 : ℝ) ^ ((Fintype.card c.supp : ℝ) / 2 -
                ((G.induce c.supp).maxDisjointP3 : ℝ) / 25) := by
            gcongr with c
            exact hcomp_bound c
        _ = (2 : ℝ) ^ ∑ c : G.ConnectedComponent,
              ((Fintype.card c.supp : ℝ) / 2 - ((G.induce c.supp).maxDisjointP3 : ℝ) / 25) := by
            rw [Real.rpow_sum_of_pos two_pos]
        _ ≤ (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2 - (k : ℝ) / 25) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have h1 : (∑ c : G.ConnectedComponent, (Fintype.card c.supp : ℝ) / 2) =
                (∑ c : G.ConnectedComponent, (Fintype.card c.supp : ℝ)) / 2 := by
              simp [div_eq_mul_inv, ← Finset.sum_mul]
            have h2 : (∑ c : G.ConnectedComponent,
                ((G.induce c.supp).maxDisjointP3 : ℝ) / 25) =
                (∑ c : G.ConnectedComponent, ((G.induce c.supp).maxDisjointP3 : ℝ)) / 25 := by
              simp [div_eq_mul_inv, ← Finset.sum_mul]
            rw [Finset.sum_sub_distrib, h1, h2, ← hsum_n]
            linarith

/-- **Balogh–Liu–Petříčková–Sharifzadeh $P_3$-deficit bound**: every finite $n$-vertex
triangle-free graph containing `k` pairwise vertex-disjoint copies of $P_3$ has at most
$2^{n/2 - k/25}$ maximal independent sets. -/
theorem misCount_le_two_rpow_half_card_sub_div_twentyFive [Fintype V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) {k : ℕ} (hk : G.HasDisjointP3Packing k) :
    (G.misCount : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2 - (k : ℝ) / 25) :=
  misCount_le_two_rpow_aux (Fintype.card V) rfl G hcf hk

/-- Every finite triangle-free graph satisfies
`(G.misCount : ℝ) ≤ 2 ^ (Fintype.card V / 2 - G.maxDisjointP3 / 25)`. -/
theorem misCount_le_two_rpow_maxDisjointP3_of_cliqueFree_three [Fintype V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) :
    (G.misCount : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2 - (G.maxDisjointP3 : ℝ) / 25) :=
  misCount_le_two_rpow_half_card_sub_div_twentyFive hcf G.hasDisjointP3Packing_maxDisjointP3

/-- **Hujter–Tuza theorem**: every finite $n$-vertex triangle-free graph has at most $2^{n/2}$
maximal independent sets. -/
theorem misCount_le_two_rpow_half_card_of_cliqueFree_three [Fintype V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) :
    (G.misCount : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card V : ℝ) / 2) := by
  simpa using misCount_le_two_rpow_half_card_sub_div_twentyFive hcf G.hasDisjointP3Packing_zero

end MainBound

/-! ### 5. Pentagon Sharpness Barrier (`c > 5.6`) and Non-Vacuity Witnesses -/

section PentagonSharpness

/-- The disjoint union of two triangle-free graphs is triangle-free. -/
theorem CliqueFree.sum_three {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.CliqueFree 3) (hH : H.CliqueFree 3) : (G ⊕g H).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hs.2]; omega)
  rcases x with a | b
  · have hall : ∀ z ∈ s, ∃ u : V, z = Sum.inl u := by
      intro z hz
      rcases z with u | w
      · exact ⟨u, rfl⟩
      · exact absurd (hs.1 hx hz Sum.inl_ne_inr) (by simp)
    let t : Finset V := s.preimage Sum.inl Sum.inl_injective.injOn
    refine hG t ⟨fun u hu v hv huv ↦ hs.1 (Finset.mem_preimage.mp hu)
      (Finset.mem_preimage.mp hv) (Sum.inl_injective.ne huv), ?_⟩
    have hmap : t.map Function.Embedding.inl = s := by
      ext z; simp only [t, Finset.mem_map, Finset.mem_preimage, Function.Embedding.inl_apply]
      exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hz ↦ let ⟨u, hu⟩ := hall z hz; ⟨u, hu ▸ hz, hu.symm⟩⟩
    have := congrArg Finset.card hmap
    rwa [Finset.card_map, hs.2] at this
  · have hall : ∀ z ∈ s, ∃ w : W, z = Sum.inr w := by
      intro z hz
      rcases z with u | w
      · exact absurd (hs.1 hx hz Sum.inr_ne_inl) (by simp)
      · exact ⟨w, rfl⟩
    let t : Finset W := s.preimage Sum.inr Sum.inr_injective.injOn
    refine hH t ⟨fun u hu v hv huv ↦ hs.1 (Finset.mem_preimage.mp hu)
      (Finset.mem_preimage.mp hv) (Sum.inr_injective.ne huv), ?_⟩
    have hmap : t.map Function.Embedding.inr = s := by
      ext z; simp only [t, Finset.mem_map, Finset.mem_preimage, Function.Embedding.inr_apply]
      exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hz ↦ let ⟨w, hw⟩ := hall z hz; ⟨w, hw ▸ hz, hw.symm⟩⟩
    have := congrArg Finset.card hmap
    rwa [Finset.card_map, hs.2] at this

private lemma cliqueFree_three_pathGraph_two : (pathGraph 2).CliqueFree 3 := by
  intro s hs
  have hle : s.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ s
  rw [hs.2, Fintype.card_fin] at hle; omega

private lemma cliqueFree_three_cycleGraph_five_aux : (cycleGraph 5).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
  have h1 : (cycleGraph 5).Adj a b := hs.1 (by simp) (by simp) hab
  have h2 : (cycleGraph 5).Adj a c := hs.1 (by simp) (by simp) hac
  have h3 : (cycleGraph 5).Adj b c := hs.1 (by simp) (by simp) hbc
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd h1 (by decide) | exact absurd h2 (by decide) | exact absurd h3 (by decide)

/-- The $5$-cycle `cycleGraph 5` contains a vertex-disjoint $P_3$ packing of size `1`. -/
theorem hasDisjointP3Packing_one_cycleGraph_five : (cycleGraph 5).HasDisjointP3Packing 1 := by
  have h3 : (cycleGraph 5).IsP3Triple (0 : Fin 5) 1 2 := ⟨by decide, by decide, by decide⟩
  exact ⟨{{(0 : Fin 5), 1, 2}}, ⟨fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ isP3Finset_triple h3,
    by simp⟩, Finset.card_singleton _⟩

/-- The $5$-cycle `cycleGraph 5` has `maxDisjointP3 = 1`. -/
theorem maxDisjointP3_cycleGraph_five : (cycleGraph 5).maxDisjointP3 = 1 := by
  have hlo := hasDisjointP3Packing_one_cycleGraph_five.le_maxDisjointP3
  have hhi := (cycleGraph 5).three_mul_maxDisjointP3_le_card
  rw [Fintype.card_fin] at hhi
  omega

/-- Numerical pentagon barrier: any `c > 0` satisfying `5 ≤ 2 ^ (5 / 2 - 1 / c)` must satisfy
`56 / 10 < c` (since `2 ^ 65 < 5 ^ 28`). -/
theorem five_point_six_lt_of_five_le_two_rpow {c : ℝ} (hc0 : 0 < c)
    (h : (5 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2 - 1 / c)) : (56 : ℝ) / 10 < c := by
  by_contra hle
  push Not at hle
  have hinv : (10 : ℝ) / 56 ≤ 1 / c := by rw [div_le_div_iff₀ (by norm_num) hc0]; linarith
  have hexp : (5 : ℝ) / 2 - 1 / c ≤ (65 : ℕ) / (28 : ℕ) := by push_cast; linarith
  have h5le : (5 : ℝ) ≤ (2 : ℝ) ^ ((65 : ℕ) / (28 : ℕ) : ℝ) :=
    h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  have hpow := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 5) h5le (by norm_num : (0 : ℝ) ≤ 28)
  rw [← Real.rpow_mul two_pos.le,
    show ((65 : ℕ) / (28 : ℕ) : ℝ) * 28 = (65 : ℕ) by norm_num, Real.rpow_natCast,
    show (5 : ℝ) ^ (28 : ℝ) = (5 : ℝ) ^ (28 : ℕ) from Real.rpow_natCast 5 28] at hpow
  norm_num at hpow

/-- For every `0 < c ≤ 5.6`, `2 ^ (5 / 2 - 1 / c) < (cycleGraph 5).misCount`. -/
theorem two_rpow_lt_misCount_cycleGraph_five_of_le_five_point_six {c : ℝ}
    (hc0 : 0 < c) (hc : c ≤ 56 / 10) :
    (2 : ℝ) ^ ((Fintype.card (Fin 5) : ℝ) / 2 - ((1 : ℕ) : ℝ) / c) <
      ((cycleGraph 5).misCount : ℝ) := by
  rw [Fintype.card_fin, misCount_cycleGraph_five]
  by_contra hle
  push Not at hle
  linarith [five_point_six_lt_of_five_le_two_rpow hc0 (by simpa using hle)]

/-- Any `c > 0` satisfying the $P_3$-deficit bound on `cycleGraph 5` must satisfy `5.6 < c`. -/
theorem five_point_six_lt_of_misCount_cycleGraph_five_bound {c : ℝ} (hc0 : 0 < c)
    (h : ((cycleGraph 5).misCount : ℝ) ≤
      (2 : ℝ) ^ ((Fintype.card (Fin 5) : ℝ) / 2 - ((1 : ℕ) : ℝ) / c)) :
    (56 : ℝ) / 10 < c := by
  by_contra hle
  push Not at hle
  linarith [two_rpow_lt_misCount_cycleGraph_five_of_le_five_point_six hc0 hle]

/-- For every `0 < c ≤ 5.6`, `C_5 ⊕g P_2` satisfies
`2 ^ (7 / 2 - 1 / c) < (cycleGraph 5 ⊕g pathGraph 2).misCount`. -/
theorem two_rpow_lt_misCount_cycleGraph_five_sum_pathGraph_two_of_le_five_point_six {c : ℝ}
    (hc0 : 0 < c) (hc : c ≤ 56 / 10) :
    (2 : ℝ) ^ ((Fintype.card (Fin 5 ⊕ Fin 2) : ℝ) / 2 - ((1 : ℕ) : ℝ) / c) <
      ((cycleGraph 5 ⊕g pathGraph 2).misCount : ℝ) := by
  have h5 := two_rpow_lt_misCount_cycleGraph_five_of_le_five_point_six hc0 hc
  rw [Fintype.card_fin, misCount_cycleGraph_five] at h5
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, misCount_sum,
    misCount_cycleGraph_five, misCount_pathGraph_two]
  have heq : ((5 + 2 : ℕ) : ℝ) / 2 - ((1 : ℕ) : ℝ) / c =
      1 + (((5 : ℕ) : ℝ) / 2 - ((1 : ℕ) : ℝ) / c) := by push_cast; ring
  rw [heq, Real.rpow_add two_pos, Real.rpow_one]
  push_cast at h5 ⊢
  linarith

/-- Any `c > 0` satisfying the $P_3$-deficit bound on `C_5 ⊕g P_2` must satisfy `5.6 < c`. -/
theorem five_point_six_lt_of_misCount_cycleGraph_five_sum_pathGraph_two_bound {c : ℝ}
    (hc0 : 0 < c)
    (h : ((cycleGraph 5 ⊕g pathGraph 2).misCount : ℝ) ≤
      (2 : ℝ) ^ ((Fintype.card (Fin 5 ⊕ Fin 2) : ℝ) / 2 - ((1 : ℕ) : ℝ) / c)) :
    (56 : ℝ) / 10 < c := by
  by_contra hle
  push Not at hle
  linarith [two_rpow_lt_misCount_cycleGraph_five_sum_pathGraph_two_of_le_five_point_six hc0 hle]

/-- Arbitrarily large sharpness family: the disjoint union of `m` copies of the $5$-cycle $C_5$
and `r` disjoint matching edges $P_2$, on `(Fin m × Fin 5) ⊕ (Fin r × Fin 2)`. -/
def pentagonMatchingGraph (m r : ℕ) : SimpleGraph ((Fin m × Fin 5) ⊕ (Fin r × Fin 2)) :=
  ((⊥ : SimpleGraph (Fin m)) □ cycleGraph 5) ⊕g ((⊥ : SimpleGraph (Fin r)) □ pathGraph 2)

/-- Definitional expansion of `SimpleGraph.pentagonMatchingGraph`. -/
lemma pentagonMatchingGraph_def (m r : ℕ) :
    pentagonMatchingGraph m r =
      ((⊥ : SimpleGraph (Fin m)) □ cycleGraph 5) ⊕g ((⊥ : SimpleGraph (Fin r)) □ pathGraph 2) :=
  rfl

private lemma misCount_bot_boxProd_fin {W : Type*} [Finite W] (H : SimpleGraph W) (n : ℕ) :
    ((⊥ : SimpleGraph (Fin n)) □ H).misCount = H.misCount ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact ((⊥ : SimpleGraph (Fin 0)) □ H).misCount_of_isEmpty
  | succ k ih =>
    let e : (⊥ : SimpleGraph (Fin (k + 1))) □ H ≃g ((⊥ : SimpleGraph (Fin k)) □ H) ⊕g H :=
      { toFun := fun ⟨i, w⟩ ↦ Fin.cases (Sum.inr w) (fun j ↦ Sum.inl (j, w)) i
        invFun := fun s ↦ Sum.elim (fun p ↦ (p.1.succ, p.2)) (fun w ↦ (0, w)) s
        left_inv := fun ⟨i, _⟩ ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun s ↦ Sum.casesOn s (fun _ ↦ rfl) (fun _ ↦ rfl)
        map_rel_iff' := by
          rintro ⟨i, u⟩ ⟨j, v⟩
          refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
            simp [boxProd_adj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm] }
    rw [misCount_congr e, misCount_sum, ih, pow_succ]

/-- The sharpness graph `pentagonMatchingGraph m r` is triangle-free for all `m, r : ℕ`. -/
theorem cliqueFree_three_pentagonMatchingGraph (m r : ℕ) :
    (pentagonMatchingGraph m r).CliqueFree 3 :=
  ((cliqueFree_bot (by omega)).boxProd_three cliqueFree_three_cycleGraph_five_aux).sum_three
    ((cliqueFree_bot (by omega)).boxProd_three cliqueFree_three_pathGraph_two)

/-- `pentagonMatchingGraph m r` contains `m` pairwise vertex-disjoint copies of $P_3$. -/
theorem hasDisjointP3Packing_pentagonMatchingGraph (m r : ℕ) :
    (pentagonMatchingGraph m r).HasDisjointP3Packing m := by
  have h1 : ((⊥ : SimpleGraph (Fin m)) □ cycleGraph 5).HasDisjointP3Packing m := by
    simpa using hasDisjointP3Packing_one_cycleGraph_five.boxProd_right (⊥ : SimpleGraph (Fin m))
  exact h1.sum_left _

/-- The maximal independent set count of `pentagonMatchingGraph m r` is `5 ^ m * 2 ^ r`. -/
theorem misCount_pentagonMatchingGraph (m r : ℕ) :
    (pentagonMatchingGraph m r).misCount = 5 ^ m * 2 ^ r := by
  rw [pentagonMatchingGraph_def, misCount_sum, misCount_bot_boxProd_fin, misCount_bot_boxProd_fin,
    misCount_cycleGraph_five, misCount_pathGraph_two]

/-- For every `m ≥ 1`, every `r : ℕ`, and every `0 < c ≤ 5.6`, the `(5m + 2r)`-vertex
triangle-free graph `pentagonMatchingGraph m r` (with `m` vertex-disjoint $P_3$'s) satisfies
`2 ^ ((5m + 2r) / 2 - m / c) < mis(pentagonMatchingGraph m r)`. -/
theorem two_rpow_lt_misCount_pentagonMatchingGraph_of_le_five_point_six {m r : ℕ} (hm : 0 < m)
    {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 56 / 10) :
    (2 : ℝ) ^ ((Fintype.card ((Fin m × Fin 5) ⊕ (Fin r × Fin 2)) : ℝ) / 2 - (m : ℝ) / c) <
      ((pentagonMatchingGraph m r).misCount : ℝ) := by
  have h5 := two_rpow_lt_misCount_cycleGraph_five_of_le_five_point_six hc0 hc
  rw [Fintype.card_fin, misCount_cycleGraph_five] at h5
  simp only [Nat.cast_one, Nat.cast_ofNat] at h5
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, misCount_pentagonMatchingGraph, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_ofNat]
  have hexp : (((m * 5 + r * 2 : ℕ) : ℝ) / 2 - (m : ℝ) / c) =
      (m : ℝ) * ((5 : ℝ) / 2 - 1 / c) + (r : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_add two_pos, Real.rpow_natCast, mul_comm (m : ℝ),
    Real.rpow_mul two_pos.le, Real.rpow_natCast]
  have hpow_lt : ((2 : ℝ) ^ ((5 : ℝ) / 2 - 1 / c)) ^ m < (5 : ℝ) ^ m :=
    pow_lt_pow_left₀ h5 (Real.rpow_pos_of_pos two_pos _).le hm.ne'
  exact mul_lt_mul_of_pos_right hpow_lt (by positivity)

/-- Any `c > 0` satisfying the $P_3$-deficit bound on `pentagonMatchingGraph m r` (with `m ≥ 1`)
must satisfy `5.6 < c`. -/
theorem five_point_six_lt_of_misCount_pentagonMatchingGraph_bound {m r : ℕ} (hm : 0 < m)
    {c : ℝ} (hc0 : 0 < c)
    (h : ((pentagonMatchingGraph m r).misCount : ℝ) ≤
      (2 : ℝ) ^ ((Fintype.card ((Fin m × Fin 5) ⊕ (Fin r × Fin 2)) : ℝ) / 2 - (m : ℝ) / c)) :
    (56 : ℝ) / 10 < c := by
  by_contra hle
  push Not at hle
  linarith [two_rpow_lt_misCount_pentagonMatchingGraph_of_le_five_point_six (r := r) hm hc0 hle]

/-! #### Non-vacuity and non-tautology witnesses -/

/-- Non-vacuity witness: `pathGraph 3` has `maxDisjointP3 = 1` and `misCount = 2`. -/
theorem exists_nontrivial_hasDisjointP3Packing :
    ∃ G : SimpleGraph (Fin 3), G.HasDisjointP3Packing 1 ∧ G.maxDisjointP3 = 1 ∧ G.misCount = 2 := by
  have h3 : (pathGraph 3).IsP3Triple (0 : Fin 3) 1 2 := ⟨by decide, by decide, by decide⟩
  have h1 : (pathGraph 3).HasDisjointP3Packing 1 :=
    ⟨{{(0 : Fin 3), 1, 2}}, ⟨fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ isP3Finset_triple h3,
      by simp⟩, Finset.card_singleton _⟩
  have hmax : (pathGraph 3).maxDisjointP3 = 1 := by
    have hlo := h1.le_maxDisjointP3
    have hhi := (pathGraph 3).three_mul_maxDisjointP3_le_card
    rw [Fintype.card_fin] at hhi; omega
  exact ⟨pathGraph 3, h1, hmax, misCount_pathGraph_three⟩

/-- Non-tautology witness: the edge `pathGraph 2` on `Fin 2` has `maxDisjointP3 = 0`. -/
theorem exists_nontrivial_not_hasDisjointP3Packing :
    ∃ G : SimpleGraph (Fin 2), ¬ G.HasDisjointP3Packing 1 ∧ G.maxDisjointP3 = 0 := by
  refine ⟨pathGraph 2, fun h ↦ ?_, ?_⟩
  · have h3 := h.three_mul_le_card; rw [Fintype.card_fin] at h3; omega
  · by_contra hne
    have h3 := (pathGraph 2).three_mul_maxDisjointP3_le_card
    rw [Fintype.card_fin] at h3; omega

end PentagonSharpness

end SimpleGraph
