module

public import PaperLib.Combinatorics.Digraph.Saturation
public import PaperLib.Combinatorics.Polytope.NeighborlyBox.GrahamPollak
public import PaperLib.Combinatorics.SimpleGraph.CliqueCover

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Positivity

/-!
# Biclique Partitions, Alon–Saks–Seymour Function, and Oriented In-Degree Bounds

This module develops the theory of bipartite clique edge-partitions (biclique partitions) of simple
graphs, elementary oriented-digraph degree bounds, and the Alon–Saks–Seymour extremal function and
conjecture under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Biclique edge-partition characterization** (`PaperLib.SimpleGraph.bicliqueEdgeSet`,
   `PaperLib.SimpleGraph.IsBipartiteKCover.pairwiseDisjoint_edgeSet`,
   `PaperLib.SimpleGraph.isBipartiteKCover_one_iff_edgeSet_partition`,
   `PaperLib.SimpleGraph.isBipartiteKCover_one_iff_unique`,
   `PaperLib.SimpleGraph.bipartiteKCoverNumber_one_le_iff_exists_fin_edgeSet_partition`):
   characterization of `IsBipartiteKCover G 1 X Y` and `bipartiteKCoverNumber G 1 ≤ k` as
   pairwise-disjoint partitions of `G.edgeSet` into complete bipartite subgraphs.
2. **Graph-union coloring and complement partitions** (`PaperLib.SimpleGraph.colorable_sup_mul`,
   `PaperLib.SimpleGraph.chromaticNumber_sup_le_mul`,
   `PaperLib.SimpleGraph.chromaticNumber_le_add_induce_compl`,
   `PaperLib.SimpleGraph.IsBipartiteKCover.colorable_two_pow`,
   `PaperLib.SimpleGraph.chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le`): product coloring
   of graph suprema, complement-split chromatic additivity, and the universal `2 ^ k` coloring
   bound.
3. **Induced-subgraph biclique restriction**
   (`PaperLib.SimpleGraph.IsBipartiteKCover.not_both_inter_parts`,
   `PaperLib.SimpleGraph.IsBipartiteKCover.not_both_edges_in_parts`,
   `PaperLib.SimpleGraph.IsBipartiteKCover.induce`,
   `PaperLib.SimpleGraph.IsBipartiteKCover.bipartiteKCoverNumber_induce_le_card_active`): no
   biclique in a partition can meet both parts of another biclique with internal edges, and
   restricting to any vertex subset retains only active bicliques.
4. **Oriented digraph minimum-indegree bound**
   (`PaperLib.Digraph.IsOriented.exists_inDegree_le_half_pred`,
   `PaperLib.Digraph.IsOriented.exists_outDegree_le_half_pred`): every finite nonempty oriented
   digraph on $m$ vertices contains a vertex of in-degree (and one of out-degree) at most
   $\lfloor (m - 1) / 2 \rfloor$, with sharpness witnessed by the directed $3$-cycle.
5. **Alon–Saks–Seymour extremal function and conjecture**
   (`PaperLib.SimpleGraph.exists_fin_bipartiteKCoverNumber_le_chromaticNumber_eq`,
   `PaperLib.SimpleGraph.alonSaksSeymourNumber`,
   `PaperLib.SimpleGraph.chromaticNumber_le_alonSaksSeymourNumber`,
   `PaperLib.SimpleGraph.add_one_le_alonSaksSeymourNumber`,
   `PaperLib.SimpleGraph.alonSaksSeymourNumber_zero`,
   `PaperLib.SimpleGraph.alonSaksSeymourNumber_one`,
   `PaperLib.SimpleGraph.alonSaksSeymourNumber_two`,
   `PaperLib.SimpleGraph.alonSaksSeymourNumber_le_two_pow`,
   `PaperLib.SimpleGraph.AlonSaksSeymourConjecture`): universe-independent extremal chromatic
   number $f(k)$ for graphs with biclique partition number at most $k$, Graham–Pollak lower bound
   $k + 1 \le f(k)$, exact base values $f(k) = k + 1$ for $0 \le k \le 2$, exponential upper bound
   $f(k) \le 2^k$, and nontrivial witnesses on $C_5$ and $K_3$.

## Main definitions

- `PaperLib.SimpleGraph.bicliqueEdgeSet`: set of unordered vertex pairs joining two vertex subsets.
- `PaperLib.SimpleGraph.alonSaksSeymourNumber`: extremal chromatic number $f(k)$ among simple
  graphs admitting a biclique partition of size at most $k$.
- `PaperLib.SimpleGraph.AlonSaksSeymourConjecture`: the statement that
  `alonSaksSeymourNumber k = k + 1` for all `k : ℕ`.

## Main results

- `PaperLib.SimpleGraph.IsBipartiteKCover.pairwiseDisjoint_edgeSet`,
  `PaperLib.SimpleGraph.isBipartiteKCover_one_iff_edgeSet_partition`,
  `PaperLib.SimpleGraph.isBipartiteKCover_one_iff_unique`,
  `PaperLib.SimpleGraph.bipartiteKCoverNumber_one_le_iff_exists_fin_edgeSet_partition`:
  edge-partition characterizations of biclique partitions.
- `PaperLib.SimpleGraph.colorable_sup_mul`, `PaperLib.SimpleGraph.chromaticNumber_sup_le_mul`,
  `PaperLib.SimpleGraph.chromaticNumber_le_add_of_union_eq_univ`,
  `PaperLib.SimpleGraph.chromaticNumber_le_add_induce_compl`,
  `PaperLib.SimpleGraph.IsBipartiteKCover.colorable_two_pow`,
  `PaperLib.SimpleGraph.colorable_two_pow_of_bipartiteKCoverNumber_le`,
  `PaperLib.SimpleGraph.chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le`: product coloring,
  complement splitting, and the $2^k$ chromatic bound.
- `PaperLib.SimpleGraph.IsBipartiteKCover.not_both_inter_parts`,
  `PaperLib.SimpleGraph.IsBipartiteKCover.not_both_edges_in_parts`,
  `PaperLib.SimpleGraph.IsBipartiteKCover.induce`,
  `PaperLib.SimpleGraph.IsBipartiteKCover.bipartiteKCoverNumber_induce_le_card_active`,
  `PaperLib.SimpleGraph.IsBipartiteKCover.bipartiteKCoverNumber_induce_compl_left_le`,
  `PaperLib.SimpleGraph.IsBipartiteKCover.bipartiteKCoverNumber_induce_compl_right_le`,
  `PaperLib.SimpleGraph.IsBipartiteKCover.induce_left_add_right_le`,
  `PaperLib.SimpleGraph.IsBipartiteKCover.bipartiteKCoverNumber_induce_left_or_right_le_half`:
  induced-subgraph biclique restrictions and active-index bounds.
- `PaperLib.Digraph.IsOriented.exists_inDegree_le_half_pred`,
  `PaperLib.Digraph.IsOriented.exists_outDegree_le_half_pred`,
  `PaperLib.Digraph.exists_fin_three_isOriented_forall_inDegree_eq_one`: oriented-digraph
  minimum in-degree and out-degree bounds with $C_3$ sharpness witness.
- `PaperLib.SimpleGraph.exists_fin_bipartiteKCoverNumber_le_chromaticNumber_eq`,
  `PaperLib.SimpleGraph.isGreatest_alonSaksSeymourNumber`,
  `PaperLib.SimpleGraph.chromaticNumber_le_alonSaksSeymourNumber`,
  `PaperLib.SimpleGraph.le_alonSaksSeymourNumber_of_isBipartiteKCover`,
  `PaperLib.SimpleGraph.alonSaksSeymourNumber_mono`,
  `PaperLib.SimpleGraph.add_one_le_alonSaksSeymourNumber`,
  `PaperLib.SimpleGraph.alonSaksSeymourNumber_zero`,
  `PaperLib.SimpleGraph.alonSaksSeymourNumber_one`,
  `PaperLib.SimpleGraph.alonSaksSeymourNumber_two`,
  `PaperLib.SimpleGraph.alonSaksSeymourNumber_le_two_pow`: finite-graph reduction, Graham–Pollak
  lower bound, small exact values, and exponential upper bound for `alonSaksSeymourNumber`.
- `PaperLib.SimpleGraph.bipartiteKCoverNumber_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_isBipartiteKCover_top_fin3_fin1`: explicit witnesses on $C_5$ and $K_3$.

## References

- Z. Tuza, *Covering of graphs by complete bipartite subgraphs; Complexity of 0-1 matrices*,
  Combinatorica 4 (1984), no. 1, 111–116. DOI: 10.1007/bf02579163.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, John Wiley & Sons, 2000.
  DOI: 10.1002/0471722154.
- H. Huang and B. Sudakov, *A counterexample to the Alon-Saks-Seymour conjecture and related
  problems*, Combinatorica 32 (2012), no. 2, 205–219. DOI: 10.1007/s00493-012-2746-4.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

/-! ### 1. Biclique Edge-Partition Characterization -/

section EdgePartition

variable {V ι : Type*}

/-- The set of unordered vertex pairs joining a vertex of `A` to a vertex of `B`. -/
def bicliqueEdgeSet (A B : Set V) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ u ∈ A, ∃ v ∈ B, e = s(u, v)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.bicliqueEdgeSet`. -/
lemma bicliqueEdgeSet_def (A B : Set V) :
    bicliqueEdgeSet A B = {e : Sym2 V | ∃ u ∈ A, ∃ v ∈ B, e = s(u, v)} := by rfl

/-- Membership characterization for `PaperLib.SimpleGraph.bicliqueEdgeSet`. -/
@[grind =]
theorem mem_bicliqueEdgeSet_iff {A B : Set V} {e : Sym2 V} :
    e ∈ bicliqueEdgeSet A B ↔ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v) := Iff.rfl

/-- An unordered pair `s(u, v)` belongs to `bicliqueEdgeSet A B` iff one endpoint lies in `A`
and the other lies in `B`. -/
@[simp]
theorem sym2_mk_mem_bicliqueEdgeSet_iff {A B : Set V} {u v : V} :
    s(u, v) ∈ bicliqueEdgeSet A B ↔ (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) := by
  constructor
  · rintro ⟨a, ha, b, hb, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
  · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

/-- `bicliqueEdgeSet` is empty when its left part is empty. -/
@[simp]
theorem bicliqueEdgeSet_empty_left (B : Set V) : bicliqueEdgeSet ∅ B = ∅ := by
  ext e
  simp [mem_bicliqueEdgeSet_iff]

/-- `bicliqueEdgeSet` is empty when its right part is empty. -/
@[simp]
theorem bicliqueEdgeSet_empty_right (A : Set V) : bicliqueEdgeSet A ∅ = ∅ := by
  ext e
  simp [mem_bicliqueEdgeSet_iff]

/-- Symmetry of `PaperLib.SimpleGraph.bicliqueEdgeSet` in its two vertex-subset arguments. -/
theorem bicliqueEdgeSet_comm (A B : Set V) : bicliqueEdgeSet A B = bicliqueEdgeSet B A := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [sym2_mk_mem_bicliqueEdgeSet_iff]
    tauto

/-- If `G` is complete between `A` and `B`, then every pair in `bicliqueEdgeSet A B` is an edge
of `G`. -/
theorem bicliqueEdgeSet_subset_edgeSet_of_isCompleteBetween {G : SimpleGraph V} {A B : Set V}
    (h : G.IsCompleteBetween A B) : bicliqueEdgeSet A B ⊆ G.edgeSet := by
  rintro e ⟨u, hu, v, hv, rfl⟩
  exact h hu hv

/-- In a bipartite clique `1`-covering (`IsBipartiteKCover G 1 X Y`), the edge sets
`bicliqueEdgeSet (X i) (Y i)` are pairwise disjoint. -/
theorem IsBipartiteKCover.pairwiseDisjoint_bicliqueEdgeSet {G : SimpleGraph V} {X Y : ι → Set V}
    (h : IsBipartiteKCover G 1 X Y) :
    (Set.univ : Set ι).PairwiseDisjoint (fun i ↦ bicliqueEdgeSet (X i) (Y i)) := by
  intro i _ j _ hij
  rw [Function.onFun, Set.disjoint_left]
  rintro e hei hej
  obtain ⟨u, huX, v, hvY, rfl⟩ := (mem_bicliqueEdgeSet_iff).mp hei
  have huv : G.Adj u v := h.isCompleteBetween i huX hvY
  have hle1 : ({k : ι | (u ∈ X k ∧ v ∈ Y k) ∨ (v ∈ X k ∧ u ∈ Y k)} : Set ι).encard ≤ 1 := by
    simpa using (((isBipartiteKCover_iff G 1 X Y).mp h).2 huv).2
  rw [Set.encard_le_one_iff] at hle1
  have hiS : i ∈ {k : ι | (u ∈ X k ∧ v ∈ Y k) ∨ (v ∈ X k ∧ u ∈ Y k)} := Or.inl ⟨huX, hvY⟩
  have hjS : j ∈ {k : ι | (u ∈ X k ∧ v ∈ Y k) ∨ (v ∈ X k ∧ u ∈ Y k)} :=
    sym2_mk_mem_bicliqueEdgeSet_iff.mp hej
  exact hij (hle1 i j hiS hjS)

/-- In any bipartite clique `k`-covering (`IsBipartiteKCover G k X Y`), the union of
`bicliqueEdgeSet (X i) (Y i)` equals `G.edgeSet`. -/
theorem IsBipartiteKCover.iUnion_bicliqueEdgeSet {G : SimpleGraph V} {k : ℕ} {X Y : ι → Set V}
    (h : IsBipartiteKCover G k X Y) :
    (⋃ i : ι, bicliqueEdgeSet (X i) (Y i)) = G.edgeSet := by
  ext e
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact bicliqueEdgeSet_subset_edgeSet_of_isCompleteBetween (h.isCompleteBetween i) hi
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := (G.mem_edgeSet).mp he
      have h1 : 1 ≤ ({i : ι | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)} : Set ι).encard :=
        (((isBipartiteKCover_iff G k X Y).mp h).2 huv).1
      obtain ⟨i, hi⟩ := Set.nonempty_of_encard_ne_zero (by
        intro h0
        rw [h0] at h1
        exact absurd h1 (by decide))
      exact ⟨i, sym2_mk_mem_bicliqueEdgeSet_iff.mpr hi⟩

/-- In a bipartite clique `1`-covering, the biclique edge sets `bicliqueEdgeSet (X i) (Y i)`
are pairwise disjoint and cover `G.edgeSet`. -/
theorem IsBipartiteKCover.pairwiseDisjoint_edgeSet {G : SimpleGraph V} {X Y : ι → Set V}
    (h : IsBipartiteKCover G 1 X Y) :
    (Set.univ : Set ι).PairwiseDisjoint (fun i ↦ bicliqueEdgeSet (X i) (Y i)) ∧
      (⋃ i : ι, bicliqueEdgeSet (X i) (Y i)) = G.edgeSet :=
  ⟨h.pairwiseDisjoint_bicliqueEdgeSet, h.iUnion_bicliqueEdgeSet⟩

/-- Exact edge-partition characterization of `IsBipartiteKCover G 1 X Y`: `(X, Y)` consists of
nonempty complete bipartite subgraphs whose edge sets are pairwise disjoint and have union
`G.edgeSet`. -/
theorem isBipartiteKCover_one_iff_edgeSet_partition {G : SimpleGraph V} {X Y : ι → Set V} :
    IsBipartiteKCover G 1 X Y ↔
      (∀ i, (X i).Nonempty ∧ (Y i).Nonempty ∧ G.IsCompleteBetween (X i) (Y i)) ∧
        (Set.univ : Set ι).PairwiseDisjoint (fun i ↦ bicliqueEdgeSet (X i) (Y i)) ∧
        (⋃ i : ι, bicliqueEdgeSet (X i) (Y i)) = G.edgeSet := by
  constructor
  · intro h
    exact ⟨((isBipartiteKCover_iff G 1 X Y).mp h).1, h.pairwiseDisjoint_edgeSet⟩
  · rintro ⟨hparts, hdisj, hunion⟩
    rw [isBipartiteKCover_iff]
    refine ⟨hparts, fun u v huv ↦ ?_⟩
    have he : s(u, v) ∈ ⋃ i : ι, bicliqueEdgeSet (X i) (Y i) := by
      rw [hunion]
      exact (G.mem_edgeSet).mpr huv
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp he
    let S : Set ι := {i | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)}
    have hi₀S : i₀ ∈ S := sym2_mk_mem_bicliqueEdgeSet_iff.mp hi₀
    have h1 : 1 ≤ S.encard := Set.one_le_encard_iff_nonempty.mpr ⟨i₀, hi₀S⟩
    have hle1 : S.encard ≤ 1 := by
      rw [Set.encard_le_one_iff]
      intro i j hi hj
      by_contra hij
      have hdis := hdisj (Set.mem_univ i) (Set.mem_univ j) hij
      exact Set.disjoint_left.mp hdis
        (sym2_mk_mem_bicliqueEdgeSet_iff.mpr hi) (sym2_mk_mem_bicliqueEdgeSet_iff.mpr hj)
    exact ⟨h1, by simpa using hle1⟩

/-- Unique-covering characterization of `IsBipartiteKCover G 1 X Y`: every edge of `G` belongs
to a unique part `(X i, Y i)`. -/
theorem isBipartiteKCover_one_iff_unique {G : SimpleGraph V} {X Y : ι → Set V} :
    IsBipartiteKCover G 1 X Y ↔
      (∀ i, (X i).Nonempty ∧ (Y i).Nonempty ∧ G.IsCompleteBetween (X i) (Y i)) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → ∃! i : ι, (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i) := by
  rw [isBipartiteKCover_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun u v _ ↦ ?_
  let S : Set ι := {i | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)}
  change 1 ≤ S.encard ∧ S.encard ≤ (1 : ℕ) ↔ ∃! i : ι, i ∈ S
  rw [Nat.cast_one, Set.one_le_encard_iff_nonempty, Set.encard_le_one_iff]
  exact ⟨fun ⟨⟨i, hi⟩, huniq⟩ ↦ ⟨i, hi, fun j hj ↦ huniq j i hj hi⟩,
    fun ⟨i, hi, huniq⟩ ↦ ⟨⟨i, hi⟩, fun a b ha hb ↦ (huniq a ha).trans (huniq b hb).symm⟩⟩

/-- Finite edge-partition characterization of `bipartiteKCoverNumber G 1 ≤ k`: `G` has biclique
partition number at most `k` if and only if `G.edgeSet` decomposes into `k` pairwise-disjoint
(possibly empty) complete bipartite edge sets `bicliqueEdgeSet (X i) (Y i)`. -/
theorem bipartiteKCoverNumber_one_le_iff_exists_fin_edgeSet_partition {G : SimpleGraph V}
    {k : ℕ} :
    bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) ↔
      ∃ X Y : Fin k → Set V,
        (∀ i, G.IsCompleteBetween (X i) (Y i)) ∧
        (Set.univ : Set (Fin k)).PairwiseDisjoint (fun i ↦ bicliqueEdgeSet (X i) (Y i)) ∧
        (⋃ i : Fin k, bicliqueEdgeSet (X i) (Y i)) = G.edgeSet := by
  constructor
  · intro hbp
    obtain ⟨m, hm, X₀, Y₀, hcov⟩ := exists_isBipartiteKCover_of_bipartiteKCoverNumber_le hbp
    let X : Fin k → Set V := fun i ↦ if hi : i.1 < m then X₀ ⟨i.1, hi⟩ else ∅
    let Y : Fin k → Set V := fun i ↦ if hi : i.1 < m then Y₀ ⟨i.1, hi⟩ else ∅
    have hE : ∀ i : Fin k, bicliqueEdgeSet (X i) (Y i) =
        if hi : i.1 < m then bicliqueEdgeSet (X₀ ⟨i.1, hi⟩) (Y₀ ⟨i.1, hi⟩) else ∅ := by
      intro i
      split_ifs with hi
      · simp [X, Y, hi]
      · simp [X, Y, hi]
    refine ⟨X, Y, fun i ↦ ?_, fun i _ j _ hij ↦ ?_, ?_⟩
    · dsimp only [X, Y]
      split_ifs with hi
      · exact hcov.isCompleteBetween ⟨i.1, hi⟩
      · exact fun _ h _ _ ↦ False.elim h
    · change Disjoint (bicliqueEdgeSet (X i) (Y i)) (bicliqueEdgeSet (X j) (Y j))
      rw [hE i, hE j]
      split_ifs with hi hj
      · exact hcov.pairwiseDisjoint_bicliqueEdgeSet (Set.mem_univ _) (Set.mem_univ _)
          (fun heq ↦ hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)))
      · exact disjoint_bot_right
      · exact disjoint_bot_left
      · exact disjoint_bot_left
    · ext e
      rw [← hcov.iUnion_bicliqueEdgeSet]
      simp only [Set.mem_iUnion, hE]
      constructor
      · rintro ⟨i, hi_mem⟩
        split_ifs at hi_mem with hi
        · exact ⟨⟨i.1, hi⟩, hi_mem⟩
        · exact False.elim hi_mem
      · rintro ⟨j, hj⟩
        refine ⟨⟨j.1, j.2.trans_le hm⟩, ?_⟩
        simpa [j.2] using hj
  · rintro ⟨X, Y, hcomp, hdisj, hunion⟩
    classical
    let I := {i : Fin k // (X i).Nonempty ∧ (Y i).Nonempty}
    have hcov : IsBipartiteKCover G 1 (fun i : I ↦ X i.1) (fun i : I ↦ Y i.1) := by
      rw [isBipartiteKCover_one_iff_edgeSet_partition]
      refine ⟨fun i ↦ ⟨i.2.1, i.2.2, hcomp i.1⟩, fun i _ j _ hij ↦
        hdisj (Set.mem_univ _) (Set.mem_univ _) (Subtype.coe_ne_coe.mpr hij), ?_⟩
      rw [← hunion]
      ext e
      simp only [Set.mem_iUnion]
      constructor
      · exact fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩
      · rintro ⟨j, u, hu, v, hv, rfl⟩
        exact ⟨⟨j, ⟨u, hu⟩, ⟨v, hv⟩⟩, u, hu, v, hv, rfl⟩
    exact (bipartiteKCoverNumber_le_card hcov).trans
      (Nat.cast_le.mpr ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin k)))

end EdgePartition

/-! ### 2. Graph-Union Coloring, Complement Partitions, and Exponential Coloring -/

section ColoringBounds

variable {V ι : Type*}

/-- Product coloring of graph suprema: if `G₁` is `c₁`-colorable and `G₂` is `c₂`-colorable, then
`G₁ ⊔ G₂` is `(c₁ * c₂)`-colorable. -/
theorem colorable_sup_mul {G₁ G₂ : SimpleGraph V} {c₁ c₂ : ℕ}
    (h₁ : G₁.Colorable c₁) (h₂ : G₂.Colorable c₂) :
    (G₁ ⊔ G₂).Colorable (c₁ * c₂) := by
  obtain ⟨C₁⟩ := h₁
  obtain ⟨C₂⟩ := h₂
  let C : (G₁ ⊔ G₂).Coloring (Fin c₁ × Fin c₂) :=
    _root_.SimpleGraph.Coloring.mk (fun v ↦ (C₁ v, C₂ v)) fun {u v} huv heq ↦ by
      rcases huv with h1 | h2
      · exact C₁.valid h1 (congrArg Prod.fst heq)
      · exact C₂.valid h2 (congrArg Prod.snd heq)
  simpa [Fintype.card_prod, Fintype.card_fin] using C.colorable

/-- Submultiplicativity of the chromatic number under graph union `G₁ ⊔ G₂`. -/
theorem chromaticNumber_sup_le_mul (G₁ G₂ : SimpleGraph V) :
    (G₁ ⊔ G₂).chromaticNumber ≤ G₁.chromaticNumber * G₂.chromaticNumber := by
  by_cases h₁ : G₁.chromaticNumber = ⊤
  · have h₂_ne : G₂.chromaticNumber ≠ 0 := by
      intro h₂0
      have : IsEmpty V := _root_.SimpleGraph.chromaticNumber_eq_zero_iff.mp h₂0
      simp [_root_.SimpleGraph.chromaticNumber_eq_zero_of_isEmpty] at h₁
    rw [h₁, ENat.top_mul h₂_ne]
    exact le_top
  · by_cases h₂ : G₂.chromaticNumber = ⊤
    · have h₁_ne : G₁.chromaticNumber ≠ 0 := by
        intro h₁0
        have : IsEmpty V := _root_.SimpleGraph.chromaticNumber_eq_zero_iff.mp h₁0
        simp [_root_.SimpleGraph.chromaticNumber_eq_zero_of_isEmpty] at h₂
      rw [h₂, ENat.mul_top h₁_ne]
      exact le_top
    · obtain ⟨c₁, hc₁⟩ := ENat.ne_top_iff_exists.mp h₁
      obtain ⟨c₂, hc₂⟩ := ENat.ne_top_iff_exists.mp h₂
      rw [← hc₁, ← hc₂, ← Nat.cast_mul, _root_.SimpleGraph.chromaticNumber_le_iff_colorable]
      exact colorable_sup_mul
        (_root_.SimpleGraph.chromaticNumber_le_iff_colorable.mp hc₁.symm.le)
        (_root_.SimpleGraph.chromaticNumber_le_iff_colorable.mp hc₂.symm.le)

/-- Chromatic number subadditivity across any cover `A ∪ B = Set.univ`. -/
theorem chromaticNumber_le_add_of_union_eq_univ {G : SimpleGraph V} {A B : Set V}
    (huniv : A ∪ B = Set.univ) :
    G.chromaticNumber ≤ (G.induce A).chromaticNumber + (G.induce B).chromaticNumber := by
  by_cases hA : (G.induce A).chromaticNumber = ⊤
  · simp [hA]
  · by_cases hB : (G.induce B).chromaticNumber = ⊤
    · simp [hB]
    · obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp hA
      obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp hB
      rw [← hk₁, ← hk₂, ← Nat.cast_add, _root_.SimpleGraph.chromaticNumber_le_iff_colorable]
      exact colorable_add_of_union_eq_univ huniv
        (_root_.SimpleGraph.chromaticNumber_le_iff_colorable.mp hk₁.symm.le)
        (_root_.SimpleGraph.chromaticNumber_le_iff_colorable.mp hk₂.symm.le)

/-- For any vertex subset `A : Set V`, `G.chromaticNumber ≤ (G.induce A).chromaticNumber +
(G.induce Aᶜ).chromaticNumber`. -/
theorem chromaticNumber_le_add_induce_compl (G : SimpleGraph V) (A : Set V) :
    G.chromaticNumber ≤ (G.induce A).chromaticNumber + (G.induce Aᶜ).chromaticNumber :=
  chromaticNumber_le_add_of_union_eq_univ (Set.union_compl_self A)

/-- Every graph with a finite bipartite clique `k`-covering indexed by `ι` is
`(2 ^ Fintype.card ι)`-colorable via Boolean membership signatures in the left parts `X i`. -/
theorem IsBipartiteKCover.colorable_two_pow [Fintype ι] {G : SimpleGraph V} {k : ℕ}
    {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) :
    G.Colorable (2 ^ Fintype.card ι) := by
  classical
  let C : G.Coloring (ι → Bool) :=
    _root_.SimpleGraph.Coloring.mk (fun v i ↦ decide (v ∈ X i)) fun {u v} huv heq ↦ by
      have h1 : 1 ≤ ({i : ι | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)} : Set ι).encard :=
        (((isBipartiteKCover_iff G k X Y).mp h).2 huv).1
      obtain ⟨i, hi⟩ := Set.nonempty_of_encard_ne_zero (by
        intro h0
        rw [h0] at h1
        exact absurd h1 (by decide))
      have hi_eq := congrFun heq i
      have hdisj := Set.disjoint_left.mp (h.disjoint i)
      rcases hi with ⟨huX, hvY⟩ | ⟨hvX, huY⟩
      · have hvX : v ∉ X i := fun hv ↦ hdisj hv hvY
        simp [huX, hvX] at hi_eq
      · have huX : u ∉ X i := fun hu ↦ hdisj hu huY
        simp [huX, hvX] at hi_eq
  simpa [Fintype.card_fun, Fintype.card_bool] using C.colorable

/-- If `bipartiteKCoverNumber G k ≤ d`, then `G` is `(2 ^ d)`-colorable. -/
theorem colorable_two_pow_of_bipartiteKCoverNumber_le {G : SimpleGraph V} {k d : ℕ}
    (h : bipartiteKCoverNumber G k ≤ (d : ℕ∞)) : G.Colorable (2 ^ d) := by
  obtain ⟨m, hm, X, Y, hcov⟩ := exists_isBipartiteKCover_of_bipartiteKCoverNumber_le h
  have hpow : 2 ^ m ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hm
  have hc := hcov.colorable_two_pow
  rw [Fintype.card_fin] at hc
  exact hc.mono hpow

/-- If `bipartiteKCoverNumber G k ≤ d`, then `G.chromaticNumber ≤ 2 ^ d`. -/
theorem chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le {G : SimpleGraph V} {k d : ℕ}
    (h : bipartiteKCoverNumber G k ≤ (d : ℕ∞)) :
    G.chromaticNumber ≤ ((2 ^ d : ℕ) : ℕ∞) :=
  _root_.SimpleGraph.chromaticNumber_le_iff_colorable.mpr
    (colorable_two_pow_of_bipartiteKCoverNumber_le h)

/-- Any graph with finite bipartite clique `k`-covering number has finite chromatic number. -/
theorem chromaticNumber_ne_top_of_bipartiteKCoverNumber_ne_top {G : SimpleGraph V} {k : ℕ}
    (h : bipartiteKCoverNumber G k ≠ ⊤) : G.chromaticNumber ≠ ⊤ := by
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp h
  exact ((chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le hd.symm.le).trans_lt
    (ENat.natCast_lt_top (2 ^ d))).ne

end ColoringBounds

/-! ### 3. Induced-Subgraph Biclique Restriction and Active-Index Bounds -/

section InducedRestriction

variable {V ι : Type*}

/-- In a biclique partition (`IsBipartiteKCover G 1 X Y`), no biclique `i` can meet both parts
`X j` and `Y j` of biclique `j` with both intersections nonempty on both sides of `i`. -/
theorem IsBipartiteKCover.not_both_inter_parts {G : SimpleGraph V} {X Y : ι → Set V}
    (h : IsBipartiteKCover G 1 X Y) (i j : ι) :
    ¬ (((X i ∩ X j).Nonempty ∧ (Y i ∩ X j).Nonempty) ∧
      ((X i ∩ Y j).Nonempty ∧ (Y i ∩ Y j).Nonempty)) := by
  rintro ⟨⟨⟨a, haXi, haXj⟩, ⟨b, hbYi, hbXj⟩⟩, ⟨_, ⟨d, hdYi, hdYj⟩⟩⟩
  have had : G.Adj a d := h.isCompleteBetween i haXi hdYi
  have hle1 : ({k : ι | (a ∈ X k ∧ d ∈ Y k) ∨ (d ∈ X k ∧ a ∈ Y k)} : Set ι).encard ≤ 1 := by
    simpa using (((isBipartiteKCover_iff G 1 X Y).mp h).2 had).2
  rw [Set.encard_le_one_iff] at hle1
  have hij : i = j := hle1 i j (Or.inl ⟨haXi, hdYi⟩) (Or.inl ⟨haXj, hdYj⟩)
  subst hij
  exact Set.disjoint_left.mp (h.disjoint i) hbXj hbYi

/-- Edge form of `not_both_inter_parts`: in a biclique partition (`IsBipartiteKCover G 1 X Y`),
biclique `i` cannot have an edge with both endpoints in `X j` and an edge with both endpoints in
`Y j`. -/
theorem IsBipartiteKCover.not_both_edges_in_parts {G : SimpleGraph V} {X Y : ι → Set V}
    (h : IsBipartiteKCover G 1 X Y) (i j : ι) :
    ¬ ((∃ u ∈ X j, ∃ v ∈ X j, (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)) ∧
      (∃ u' ∈ Y j, ∃ v' ∈ Y j, (u' ∈ X i ∧ v' ∈ Y i) ∨ (v' ∈ X i ∧ u' ∈ Y i))) := by
  rintro ⟨⟨u, huXj, v, hvXj, huv⟩, ⟨u', huYj, v', hvYj, huv'⟩⟩
  have hL : (X i ∩ X j).Nonempty ∧ (Y i ∩ X j).Nonempty := by
    rcases huv with ⟨huXi, hvYi⟩ | ⟨hvXi, huYi⟩
    · exact ⟨⟨u, huXi, huXj⟩, ⟨v, hvYi, hvXj⟩⟩
    · exact ⟨⟨v, hvXi, hvXj⟩, ⟨u, huYi, huXj⟩⟩
  have hR : (X i ∩ Y j).Nonempty ∧ (Y i ∩ Y j).Nonempty := by
    rcases huv' with ⟨huXi, hvYi⟩ | ⟨hvXi, huYi⟩
    · exact ⟨⟨u', huXi, huYj⟩, ⟨v', hvYi, hvYj⟩⟩
    · exact ⟨⟨v', hvXi, hvYj⟩, ⟨u', huYi, huYj⟩⟩
  exact h.not_both_inter_parts i j ⟨hL, hR⟩

/-- Restricting a bipartite clique `k`-covering `(X, Y)` of `G` to `S : Set V` yields a valid
bipartite clique `k`-covering of `G.induce S` indexed only by the active bicliques meeting `S` on
both sides. -/
theorem IsBipartiteKCover.induce {G : SimpleGraph V} {k : ℕ} {X Y : ι → Set V}
    (h : IsBipartiteKCover G k X Y) (S : Set V) :
    IsBipartiteKCover (G.induce S) k
      (fun i : {i : ι // (X i ∩ S).Nonempty ∧ (Y i ∩ S).Nonempty} ↦
        (Subtype.val : S → V) ⁻¹' X i.1)
      (fun i : {i : ι // (X i ∩ S).Nonempty ∧ (Y i ∩ S).Nonempty} ↦
        (Subtype.val : S → V) ⁻¹' Y i.1) := by
  rw [isBipartiteKCover_iff]
  refine ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨x, hxX, hxS⟩ := i.2.1
    obtain ⟨y, hyY, hyS⟩ := i.2.2
    exact ⟨⟨⟨x, hxS⟩, hxX⟩, ⟨⟨y, hyS⟩, hyY⟩, fun _ ha _ hb ↦ h.isCompleteBetween i.1 ha hb⟩
  · have huvG : G.Adj u.1 v.1 := huv
    let I := {i : ι // (X i ∩ S).Nonempty ∧ (Y i ∩ S).Nonempty}
    let T' : Set I :=
      {i : I | (u ∈ (Subtype.val ⁻¹' X i.1) ∧ v ∈ (Subtype.val ⁻¹' Y i.1)) ∨
        (v ∈ (Subtype.val ⁻¹' X i.1) ∧ u ∈ (Subtype.val ⁻¹' Y i.1))}
    let T : Set ι :=
      {i : ι | (u.1 ∈ X i ∧ v.1 ∈ Y i) ∨ (v.1 ∈ X i ∧ u.1 ∈ Y i)}
    have hsub : T ⊆ Set.range (Subtype.val : I → ι) := by
      intro i hi
      rcases hi with ⟨huX, hvY⟩ | ⟨hvX, huY⟩
      · exact ⟨⟨i, ⟨u.1, huX, u.2⟩, ⟨v.1, hvY, v.2⟩⟩, rfl⟩
      · exact ⟨⟨i, ⟨v.1, hvX, v.2⟩, ⟨u.1, huY, u.2⟩⟩, rfl⟩
    have hpre : (Subtype.val : I → ι) ⁻¹' T = T' := by
      ext i
      rfl
    change 1 ≤ T'.encard ∧ T'.encard ≤ k
    rw [← hpre, Set.encard_preimage_of_injective_subset_range Subtype.val_injective hsub]
    exact ((isBipartiteKCover_iff G k X Y).mp h).2 huvG

/-- The bipartite clique `k`-covering number of `G.induce S` is bounded above by the number of
active bicliques in `(X, Y)` that meet `S` on both sides. -/
theorem IsBipartiteKCover.bipartiteKCoverNumber_induce_le_card_active [Finite ι]
    {G : SimpleGraph V} {k : ℕ} {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) (S : Set V) :
    bipartiteKCoverNumber (G.induce S) k ≤
      (({i : ι | (X i ∩ S).Nonempty ∧ (Y i ∩ S).Nonempty} : Set ι).ncard : ℕ∞) := by
  calc bipartiteKCoverNumber (G.induce S) k
      ≤ (Nat.card {i : ι // (X i ∩ S).Nonempty ∧ (Y i ∩ S).Nonempty} : ℕ∞) :=
        bipartiteKCoverNumber_le_natCard (h.induce S)
    _ = (({i : ι | (X i ∩ S).Nonempty ∧ (Y i ∩ S).Nonempty} : Set ι).ncard : ℕ∞) := by
        rw [← Nat.card_coe_set_eq]
        rfl

private lemma ncard_le_natCard_sub_one_of_subset_compl {ι : Type*} [Finite ι]
    {s : Set ι} {j : ι} (hsub : s ⊆ ({j}ᶜ : Set ι)) :
    s.ncard ≤ Nat.card ι - 1 := by
  calc s.ncard
      ≤ ({j}ᶜ : Set ι).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = Nat.card ι - 1 := by
        classical
        let _ : Fintype ι := Fintype.ofFinite ι
        have hcoe : (({j}ᶜ : Finset ι) : Set ι) = ({j}ᶜ : Set ι) := by simp
        rw [← hcoe, Set.ncard_coe_finset, Finset.card_compl, Finset.card_singleton,
          Nat.card_eq_fintype_card]

/-- Deleting the left part `X j` removes biclique `j`, leaving at most `Nat.card ι - 1` active
bicliques in `G.induce (X j)ᶜ`. -/
theorem IsBipartiteKCover.bipartiteKCoverNumber_induce_compl_left_le [Finite ι]
    {G : SimpleGraph V} {k : ℕ} {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) (j : ι) :
    bipartiteKCoverNumber (G.induce (X j)ᶜ) k ≤ ((Nat.card ι - 1 : ℕ) : ℕ∞) := by
  refine (h.bipartiteKCoverNumber_induce_le_card_active (X j)ᶜ).trans (Nat.cast_le.mpr ?_)
  refine ncard_le_natCard_sub_one_of_subset_compl (j := j) ?_
  rintro _ ⟨⟨_, hxXi, hxXc⟩, _⟩ rfl
  exact hxXc hxXi

/-- Deleting the right part `Y j` removes biclique `j`, leaving at most `Nat.card ι - 1` active
bicliques in `G.induce (Y j)ᶜ`. -/
theorem IsBipartiteKCover.bipartiteKCoverNumber_induce_compl_right_le [Finite ι]
    {G : SimpleGraph V} {k : ℕ} {X Y : ι → Set V} (h : IsBipartiteKCover G k X Y) (j : ι) :
    bipartiteKCoverNumber (G.induce (Y j)ᶜ) k ≤ ((Nat.card ι - 1 : ℕ) : ℕ∞) := by
  refine (h.bipartiteKCoverNumber_induce_le_card_active (Y j)ᶜ).trans (Nat.cast_le.mpr ?_)
  refine ncard_le_natCard_sub_one_of_subset_compl (j := j) ?_
  rintro _ ⟨_, ⟨_, hyYi, hyYc⟩⟩ rfl
  exact hyYc hyYi

/-- For any biclique `j` in a biclique partition (`IsBipartiteKCover G 1 X Y`), the numbers of
other bicliques active inside `X j` and inside `Y j` sum to at most `Nat.card ι - 1`. -/
theorem IsBipartiteKCover.induce_left_add_right_le [Finite ι] {G : SimpleGraph V}
    {X Y : ι → Set V} (h : IsBipartiteKCover G 1 X Y) (j : ι) :
    ({i : ι | (X i ∩ X j).Nonempty ∧ (Y i ∩ X j).Nonempty} : Set ι).ncard +
      ({i : ι | (X i ∩ Y j).Nonempty ∧ (Y i ∩ Y j).Nonempty} : Set ι).ncard ≤
        Nat.card ι - 1 := by
  let ActL : Set ι := {i : ι | (X i ∩ X j).Nonempty ∧ (Y i ∩ X j).Nonempty}
  let ActR : Set ι := {i : ι | (X i ∩ Y j).Nonempty ∧ (Y i ∩ Y j).Nonempty}
  have hdisj : Disjoint ActL ActR := Set.disjoint_left.mpr fun i hiL hiR ↦
    h.not_both_inter_parts i j ⟨hiL, hiR⟩
  have hsub : ActL ∪ ActR ⊆ ({j}ᶜ : Set ι) := by
    rintro i (⟨_, ⟨y, hyYj, hyXj⟩⟩ | ⟨⟨x, hxXj, hxYj⟩, _⟩) rfl
    · exact Set.disjoint_left.mp (h.disjoint i) hyXj hyYj
    · exact Set.disjoint_left.mp (h.disjoint i) hxXj hxYj
  rw [← Set.ncard_union_eq hdisj (Set.toFinite ActL) (Set.toFinite ActR)]
  exact ncard_le_natCard_sub_one_of_subset_compl hsub

/-- For every biclique `j` in a finite biclique partition, either `G.induce (X j)` or
`G.induce (Y j)` admits a biclique partition of size at most `(Nat.card ι - 1) / 2`. -/
theorem IsBipartiteKCover.bipartiteKCoverNumber_induce_left_or_right_le_half [Finite ι]
    {G : SimpleGraph V} {X Y : ι → Set V} (h : IsBipartiteKCover G 1 X Y) (j : ι) :
    bipartiteKCoverNumber (G.induce (X j)) 1 ≤ (((Nat.card ι - 1) / 2 : ℕ) : ℕ∞) ∨
      bipartiteKCoverNumber (G.induce (Y j)) 1 ≤ (((Nat.card ι - 1) / 2 : ℕ) : ℕ∞) := by
  have hsum := h.induce_left_add_right_le j
  by_cases hL : ({i : ι | (X i ∩ X j).Nonempty ∧ (Y i ∩ X j).Nonempty} : Set ι).ncard ≤
      (Nat.card ι - 1) / 2
  · exact Or.inl ((h.bipartiteKCoverNumber_induce_le_card_active (X j)).trans
      (Nat.cast_le.mpr hL))
  · have hR : ({i : ι | (X i ∩ Y j).Nonempty ∧ (Y i ∩ Y j).Nonempty} : Set ι).ncard ≤
        (Nat.card ι - 1) / 2 := by
      omega
    exact Or.inr ((h.bipartiteKCoverNumber_induce_le_card_active (Y j)).trans
      (Nat.cast_le.mpr hR))

end InducedRestriction

end PaperLib.SimpleGraph

namespace PaperLib.Digraph

/-! ### 4. Oriented Digraph Minimum-Indegree Bound -/

section OrientedInDegree

/-- Every finite nonempty oriented digraph `D` on `V` has a vertex of in-degree at most
`(Fintype.card V - 1) / 2`. -/
theorem IsOriented.exists_inDegree_le_half_pred {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsOriented) :
    ∃ v : V, D.inDegree v ≤ (Fintype.card V - 1) / 2 := by
  by_contra hnone
  push Not at hnone
  set n : ℕ := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hsum_ge : n * ((n - 1) / 2 + 1) ≤ D.arcCount := by
    rw [← D.sum_inDegree_eq_arcCount]
    calc n * ((n - 1) / 2 + 1)
        = ∑ _v : V, ((n - 1) / 2 + 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ v : V, D.inDegree v := Finset.sum_le_sum fun v _ ↦ hnone v
  have harc_le : D.arcCount ≤ n.choose 2 := hD.arcCount_le_choose_two
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hlt : n * (n - 1) < n * (2 * ((n - 1) / 2 + 1)) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hn_pos
  have hge : 2 * (n * ((n - 1) / 2 + 1)) ≤ n * (n - 1) := by
    calc 2 * (n * ((n - 1) / 2 + 1))
        ≤ 2 * D.arcCount := Nat.mul_le_mul_left 2 hsum_ge
      _ ≤ 2 * n.choose 2 := Nat.mul_le_mul_left 2 harc_le
      _ = n * (n - 1) := hchoose
  exact (hlt.trans_le (Nat.mul_left_comm n 2 ((n - 1) / 2 + 1) ▸ hge)).false

/-- Dual out-degree bound: every finite nonempty oriented digraph `D` on `V` has a vertex of
out-degree at most `(Fintype.card V - 1) / 2`. -/
theorem IsOriented.exists_outDegree_le_half_pred {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsOriented) :
    ∃ v : V, D.outDegree v ≤ (Fintype.card V - 1) / 2 := by
  simpa using IsOriented.exists_inDegree_le_half_pred
    (_root_.Digraph.isOriented_reverse_iff.mpr hD)

/-- Sharpness witness for `exists_inDegree_le_half_pred`: on the directed `3`-cycle on `Fin 3`,
every vertex has in-degree equal to `(3 - 1) / 2 = 1`. -/
theorem exists_fin_three_isOriented_forall_inDegree_eq_one :
    ∃ D : Digraph (Fin 3), D.IsOriented ∧ ∀ v : Fin 3, D.inDegree v = 1 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  have hD : D.IsOriented := by
    intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp [D] at huv hvu
  refine ⟨D, hD, fun v ↦ ?_⟩
  rw [D.inDegree_eq_card_filter]
  fin_cases v <;> decide

end OrientedInDegree

end PaperLib.Digraph

namespace PaperLib.SimpleGraph

/-! ### 5. Alon–Saks–Seymour Extremal Function and Conjecture -/

section AlonSaksSeymour

variable {V ι : Type*}

/-- Any simple graph `G : SimpleGraph V` (on an arbitrary, possibly infinite, vertex type `V`)
with `bipartiteKCoverNumber G r ≤ k` reduces by identifying vertices with identical biclique
incidences to a finite graph `H : SimpleGraph (Fin n)` (`n ≤ 3 ^ k`) with
`bipartiteKCoverNumber H r ≤ bipartiteKCoverNumber G r` and
`H.chromaticNumber = G.chromaticNumber`. -/
theorem exists_fin_bipartiteKCoverNumber_le_chromaticNumber_eq {G : SimpleGraph V}
    {r k : ℕ} (hbp : bipartiteKCoverNumber G r ≤ (k : ℕ∞)) :
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)), n ≤ 3 ^ k ∧
      bipartiteKCoverNumber H r ≤ bipartiteKCoverNumber G r ∧
      H.chromaticNumber = G.chromaticNumber := by
  classical
  obtain ⟨m, hm, X, Y, hcov⟩ := exists_isBipartiteKCover_of_bipartiteKCoverNumber_le hbp
  let q : V → (Fin m → Fin 3) := fun v i ↦
    if v ∈ X i then 0 else if v ∈ Y i then 1 else 2
  have hq_mem : ∀ {v : V} {i : Fin m},
      (q v i = 0 ↔ v ∈ X i) ∧ (q v i = 1 ↔ v ∈ Y i) := by
    intro v i
    have hdisj := Set.disjoint_left.mp (hcov.disjoint i)
    refine ⟨?_, ?_⟩
    · by_cases hvX : v ∈ X i <;> by_cases hvY : v ∈ Y i <;> simp [q, hvX, hvY]
    · by_cases hvX : v ∈ X i <;> by_cases hvY : v ∈ Y i
      · exact False.elim (hdisj hvX hvY)
      · simp [q, hvX, hvY]
      · simp [q, hvX, hvY]
      · simp [q, hvX, hvY]
  let Q : SimpleGraph (Set.range q) :=
    { Adj := fun a b ↦ ∃ u v : V, q u = a.1 ∧ q v = b.1 ∧ G.Adj u v
      symm := ⟨fun _ _ ⟨u, v, hu, hv, huv⟩ ↦ ⟨v, u, hv, hu, huv.symm⟩⟩
      loopless := ⟨by
        intro a ⟨u, v, hu, hv, huv⟩
        have h1 : 1 ≤ ({i : Fin m | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)} : Set _).encard :=
          (((isBipartiteKCover_iff G r X Y).mp hcov).2 huv).1
        obtain ⟨i, hi⟩ := Set.nonempty_of_encard_ne_zero (by
          intro h0
          rw [h0] at h1
          exact absurd h1 (by decide))
        have hquv := congrFun (hu.trans hv.symm) i
        rcases hi with ⟨huX, hvY⟩ | ⟨hvX, huY⟩
        · have h0 : q u i = 0 := (hq_mem).1.mpr huX
          have h1' : q v i = 1 := (hq_mem).2.mpr hvY
          rw [h0, h1'] at hquv
          exact absurd hquv (by decide)
        · have h0 : q v i = 0 := (hq_mem).1.mpr hvX
          have h1' : q u i = 1 := (hq_mem).2.mpr huY
          rw [h0, h1'] at hquv
          exact absurd hquv (by decide)⟩ }
  let qHom : G →g Q :=
    { toFun := fun v ↦ ⟨q v, Set.mem_range_self v⟩
      map_rel' := fun {u v} huv ↦ ⟨u, v, rfl, rfl, huv⟩ }
  let rep : Set.range q → V := fun a ↦ a.2.choose
  have hrep_spec : ∀ a : Set.range q, q (rep a) = a.1 := fun a ↦ a.2.choose_spec
  let repEmb : Q ↪g G :=
    { toFun := rep
      inj' := fun a b hab ↦ Subtype.ext (by rw [← hrep_spec a, ← hrep_spec b, hab])
      map_rel_iff' := by
        intro a b
        constructor
        · intro hadj
          exact ⟨rep a, rep b, hrep_spec a, hrep_spec b, hadj⟩
        · rintro ⟨u, v, hu, hv, huv⟩
          have h1 :
              1 ≤ ({i : Fin m | (u ∈ X i ∧ v ∈ Y i) ∨ (v ∈ X i ∧ u ∈ Y i)} : Set _).encard :=
            (((isBipartiteKCover_iff G r X Y).mp hcov).2 huv).1
          obtain ⟨i, hi⟩ := Set.nonempty_of_encard_ne_zero (by
            intro h0
            rw [h0] at h1
            exact absurd h1 (by decide))
          have ha : q (rep a) i = q u i := congrFun ((hrep_spec a).trans hu.symm) i
          have hb : q (rep b) i = q v i := congrFun ((hrep_spec b).trans hv.symm) i
          rcases hi with ⟨huX, hvY⟩ | ⟨hvX, huY⟩
          · have ha' : rep a ∈ X i := (hq_mem).1.mp (ha.trans ((hq_mem).1.mpr huX))
            have hb' : rep b ∈ Y i := (hq_mem).2.mp (hb.trans ((hq_mem).2.mpr hvY))
            exact hcov.isCompleteBetween i ha' hb'
          · have hb' : rep b ∈ X i := (hq_mem).1.mp (hb.trans ((hq_mem).1.mpr hvX))
            have ha' : rep a ∈ Y i := (hq_mem).2.mp (ha.trans ((hq_mem).2.mpr huY))
            exact (hcov.isCompleteBetween i hb' ha').symm }
  let n : ℕ := Fintype.card (Set.range q)
  let e : Set.range q ≃ Fin n := Fintype.equivFin (Set.range q)
  let H : SimpleGraph (Fin n) := Q.comap e.symm
  let iso : Q ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by simp [H] }
  have hn_le : n ≤ 3 ^ k := by
    calc n ≤ Fintype.card (Fin m → Fin 3) := Fintype.card_subtype_le _
      _ = 3 ^ m := by simp [Fintype.card_fin]
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) hm
  have hbpH : bipartiteKCoverNumber H r ≤ bipartiteKCoverNumber G r := by
    rw [← Iso.bipartiteKCoverNumber_eq iso r]
    exact Embedding.bipartiteKCoverNumber_le repEmb r
  have hchH : H.chromaticNumber = G.chromaticNumber := by
    rw [← _root_.SimpleGraph.chromaticNumber_congr iso]
    exact le_antisymm (_root_.SimpleGraph.chromaticNumber_mono_of_hom repEmb.toHom)
      (_root_.SimpleGraph.chromaticNumber_mono_of_hom qHom)
  exact ⟨n, H, hn_le, hbpH, hchH⟩

/-- The **Alon–Saks–Seymour extremal number** `alonSaksSeymourNumber k`: the maximum chromatic
number of a simple graph whose edge set admits a partition into at most `k` complete bipartite
subgraphs. -/
noncomputable def alonSaksSeymourNumber (k : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) ∧ G.chromaticNumber = (c : ℕ∞)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.alonSaksSeymourNumber`. -/
lemma alonSaksSeymourNumber_def (k : ℕ) :
    alonSaksSeymourNumber k =
      sSup {c : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) ∧ G.chromaticNumber = (c : ℕ∞)} := by rfl

private lemma nonempty_alonSaksSeymourSet (k : ℕ) :
    {c : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) ∧ G.chromaticNumber = (c : ℕ∞)}.Nonempty :=
  ⟨1, 1, ⊥, by simp, by simp [_root_.SimpleGraph.chromaticNumber_bot]⟩

private lemma bddAbove_alonSaksSeymourSet (k : ℕ) :
    BddAbove {c : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) ∧ G.chromaticNumber = (c : ℕ∞)} := by
  refine ⟨2 ^ k, ?_⟩
  rintro c ⟨n, G, hbp, hc⟩
  have hle := chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le hbp
  rw [hc] at hle
  exact Nat.cast_le.mp hle

/-- For every `k : ℕ`, the supremum `alonSaksSeymourNumber k` is attained by a finite graph
`G : SimpleGraph (Fin n)` with `bipartiteKCoverNumber G 1 ≤ k`. -/
theorem exists_bipartiteKCoverNumber_le_chromaticNumber_eq (k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) ∧
      G.chromaticNumber = (alonSaksSeymourNumber k : ℕ∞) := by
  rw [alonSaksSeymourNumber_def]
  exact Nat.sSup_mem (nonempty_alonSaksSeymourSet k) (bddAbove_alonSaksSeymourSet k)

/-- `alonSaksSeymourNumber k` is the greatest chromatic number among finite graphs with biclique
partition number at most `k`. -/
theorem isGreatest_alonSaksSeymourNumber (k : ℕ) :
    IsGreatest
      {c : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) ∧ G.chromaticNumber = (c : ℕ∞)}
      (alonSaksSeymourNumber k) :=
  ⟨exists_bipartiteKCoverNumber_le_chromaticNumber_eq k,
    fun _ hc ↦ le_csSup (bddAbove_alonSaksSeymourSet k) hc⟩

/-- **Universal Alon–Saks–Seymour chromatic bound**: for every vertex type `V : Type*` (finite or
infinite) and every `G : SimpleGraph V` with `bipartiteKCoverNumber G 1 ≤ k`,
`G.chromaticNumber ≤ alonSaksSeymourNumber k`. -/
theorem chromaticNumber_le_alonSaksSeymourNumber {G : SimpleGraph V} {k : ℕ}
    (hbp : bipartiteKCoverNumber G 1 ≤ (k : ℕ∞)) :
    G.chromaticNumber ≤ (alonSaksSeymourNumber k : ℕ∞) := by
  obtain ⟨n, H, _, hbpH, hchH⟩ := exists_fin_bipartiteKCoverNumber_le_chromaticNumber_eq hbp
  have hfin : H.chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_of_bipartiteKCoverNumber_ne_top
      ((hbpH.trans hbp).trans_lt (ENat.natCast_lt_top k)).ne
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hfin
  have hc_le : c ≤ alonSaksSeymourNumber k :=
    (isGreatest_alonSaksSeymourNumber k).2 ⟨n, H, hbpH.trans hbp, hc.symm⟩
  calc G.chromaticNumber = H.chromaticNumber := hchH.symm
    _ = (c : ℕ∞) := hc.symm
    _ ≤ (alonSaksSeymourNumber k : ℕ∞) := Nat.cast_le.mpr hc_le

/-- Every graph `G : SimpleGraph V` with `bipartiteKCoverNumber G 1 ≤ k` is
`(alonSaksSeymourNumber k)`-colorable. -/
theorem colorable_alonSaksSeymourNumber {G : SimpleGraph V} {k : ℕ}
    (hbp : bipartiteKCoverNumber G 1 ≤ (k : ℕ∞)) :
    G.Colorable (alonSaksSeymourNumber k) :=
  _root_.SimpleGraph.chromaticNumber_le_iff_colorable.mp
    (chromaticNumber_le_alonSaksSeymourNumber hbp)

/-- If `G : SimpleGraph V` admits a finite bipartite clique `1`-covering indexed by `[Fintype ι]`
with `Fintype.card ι ≤ k`, then `G.chromaticNumber ≤ alonSaksSeymourNumber k`. -/
theorem le_alonSaksSeymourNumber_of_isBipartiteKCover [Fintype ι]
    {G : SimpleGraph V} {k : ℕ} {X Y : ι → Set V}
    (h : IsBipartiteKCover G 1 X Y) (hk : Fintype.card ι ≤ k) :
    G.chromaticNumber ≤ (alonSaksSeymourNumber k : ℕ∞) :=
  chromaticNumber_le_alonSaksSeymourNumber
    ((bipartiteKCoverNumber_le_card h).trans (Nat.cast_le.mpr hk))

/-- Any graph `G : SimpleGraph V` with `bipartiteKCoverNumber G 1 ≤ k` and
`G.chromaticNumber = c` witnesses `c ≤ alonSaksSeymourNumber k`. -/
theorem le_alonSaksSeymourNumber_of_chromaticNumber_eq {G : SimpleGraph V}
    {k c : ℕ} (hbp : bipartiteKCoverNumber G 1 ≤ (k : ℕ∞))
    (hc : G.chromaticNumber = (c : ℕ∞)) : c ≤ alonSaksSeymourNumber k :=
  Nat.cast_le.mp (hc ▸ chromaticNumber_le_alonSaksSeymourNumber hbp)

/-- Upper-bound characterization of `alonSaksSeymourNumber k`. -/
theorem alonSaksSeymourNumber_le_iff {k c : ℕ} :
    alonSaksSeymourNumber k ≤ c ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) → G.chromaticNumber ≤ (c : ℕ∞) := by
  constructor
  · intro hle n G hbp
    exact (chromaticNumber_le_alonSaksSeymourNumber hbp).trans (Nat.cast_le.mpr hle)
  · intro hall
    obtain ⟨n, G, hbp, hc⟩ := exists_bipartiteKCoverNumber_le_chromaticNumber_eq k
    exact Nat.cast_le.mp (hc ▸ hall n G hbp)

/-- Universe independence of `alonSaksSeymourNumber`: in every universe `Type u`, the supremum of
chromatic numbers of graphs with biclique partition number at most `k` equals
`alonSaksSeymourNumber k`. -/
theorem sSup_chromaticNumber_eq_alonSaksSeymourNumber.{u} (k : ℕ) :
    sSup {c : ℕ | ∃ (V : Type u) (G : SimpleGraph V),
      bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) ∧ G.chromaticNumber = (c : ℕ∞)} =
      alonSaksSeymourNumber k := by
  let S : Set ℕ := {c : ℕ | ∃ (V : Type u) (G : SimpleGraph V),
    bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) ∧ G.chromaticNumber = (c : ℕ∞)}
  obtain ⟨n, G, hbp, hc⟩ := exists_bipartiteKCoverNumber_le_chromaticNumber_eq k
  let Gu : SimpleGraph (ULift.{u} (Fin n)) := G.comap ULift.down
  let e : G ≃g Gu :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := Iff.rfl }
  have hmem : alonSaksSeymourNumber k ∈ S :=
    ⟨ULift.{u} (Fin n), Gu, Iso.bipartiteKCoverNumber_eq e 1 ▸ hbp,
      (_root_.SimpleGraph.chromaticNumber_congr e).symm.trans hc⟩
  have hbdd : BddAbove S := by
    refine ⟨alonSaksSeymourNumber k, ?_⟩
    rintro c ⟨V, H, hbpH, hcH⟩
    exact le_alonSaksSeymourNumber_of_chromaticNumber_eq hbpH hcH
  exact le_antisymm
    (csSup_le ⟨_, hmem⟩ fun _ ⟨_, _, hbpH, hcH⟩ ↦
      le_alonSaksSeymourNumber_of_chromaticNumber_eq hbpH hcH)
    (le_csSup hbdd hmem)

/-- Monotonicity of `PaperLib.SimpleGraph.alonSaksSeymourNumber`. -/
theorem alonSaksSeymourNumber_mono : Monotone alonSaksSeymourNumber := by
  intro k₁ k₂ hk
  rw [alonSaksSeymourNumber_le_iff]
  intro n G hbp
  exact chromaticNumber_le_alonSaksSeymourNumber (hbp.trans (Nat.cast_le.mpr hk))

/-- Every `alonSaksSeymourNumber k` is at least `1` (witnessed by a single-vertex graph). -/
theorem one_le_alonSaksSeymourNumber (k : ℕ) : 1 ≤ alonSaksSeymourNumber k :=
  le_alonSaksSeymourNumber_of_chromaticNumber_eq (G := (⊥ : SimpleGraph (Fin 1)))
    (by simp) (by simp [_root_.SimpleGraph.chromaticNumber_bot])

/-- **Graham–Pollak lower bound**: `k + 1 ≤ alonSaksSeymourNumber k` for every `k : ℕ`, realized
by the complete graph `K_{k+1}`. -/
theorem add_one_le_alonSaksSeymourNumber (k : ℕ) : k + 1 ≤ alonSaksSeymourNumber k := by
  refine le_alonSaksSeymourNumber_of_chromaticNumber_eq
    (G := (⊤ : SimpleGraph (Fin (k + 1)))) ?_ ?_
  · rw [bipartiteKCoverNumber_top_fin_one (by omega)]
    simp
  · simp [_root_.SimpleGraph.chromaticNumber_top]

/-- Exact base value `alonSaksSeymourNumber 0 = 1`. -/
@[simp]
theorem alonSaksSeymourNumber_zero : alonSaksSeymourNumber 0 = 1 := by
  refine le_antisymm ?_ (one_le_alonSaksSeymourNumber 0)
  rw [alonSaksSeymourNumber_le_iff]
  intro n G hbp
  simpa using chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le hbp

/-- Exact base value `alonSaksSeymourNumber 1 = 2`. -/
@[simp]
theorem alonSaksSeymourNumber_one : alonSaksSeymourNumber 1 = 2 := by
  refine le_antisymm ?_ (add_one_le_alonSaksSeymourNumber 1)
  rw [alonSaksSeymourNumber_le_iff]
  intro n G hbp
  simpa using chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le hbp

/-- Exact base value `alonSaksSeymourNumber 2 = 3`. -/
@[simp]
theorem alonSaksSeymourNumber_two : alonSaksSeymourNumber 2 = 3 := by
  refine le_antisymm ?_ (add_one_le_alonSaksSeymourNumber 2)
  rw [alonSaksSeymourNumber_le_iff]
  intro n G hbp
  obtain ⟨m, hm, X, Y, hcov⟩ := exists_isBipartiteKCover_of_bipartiteKCoverNumber_le hbp
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hm0 : bipartiteKCoverNumber G 1 ≤ (0 : ℕ∞) := by
      simpa using bipartiteKCoverNumber_le_coe hcov
    exact (chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le hm0).trans (by norm_num)
  · let j₀ : Fin m := ⟨0, hm_pos⟩
    have hm1 : Nat.card (Fin m) - 1 ≤ 1 := by rw [Nat.card_fin]; omega
    have hm0 : (Nat.card (Fin m) - 1) / 2 = 0 := by rw [Nat.card_fin]; omega
    obtain ⟨S, hS0, hS1⟩ : ∃ S : Set (Fin n),
        bipartiteKCoverNumber (G.induce S) 1 ≤ (0 : ℕ∞) ∧
        bipartiteKCoverNumber (G.induce Sᶜ) 1 ≤ (1 : ℕ∞) := by
      rcases hcov.bipartiteKCoverNumber_induce_left_or_right_le_half j₀ with hL | hR
      · rw [hm0, Nat.cast_zero] at hL
        exact ⟨X j₀, hL,
          (hcov.bipartiteKCoverNumber_induce_compl_left_le j₀).trans (Nat.cast_le.mpr hm1)⟩
      · rw [hm0, Nat.cast_zero] at hR
        exact ⟨Y j₀, hR,
          (hcov.bipartiteKCoverNumber_induce_compl_right_le j₀).trans (Nat.cast_le.mpr hm1)⟩
    calc G.chromaticNumber
        ≤ (G.induce S).chromaticNumber + (G.induce Sᶜ).chromaticNumber :=
          chromaticNumber_le_add_induce_compl G S
      _ ≤ ((2 ^ 0 : ℕ) : ℕ∞) + ((2 ^ 1 : ℕ) : ℕ∞) :=
          add_le_add (chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le hS0)
            (chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le hS1)
      _ = (3 : ℕ∞) := by norm_num

/-- Exponential upper bound: `alonSaksSeymourNumber k ≤ 2 ^ k` for every `k : ℕ`. -/
theorem alonSaksSeymourNumber_le_two_pow (k : ℕ) :
    alonSaksSeymourNumber k ≤ 2 ^ k := by
  rw [alonSaksSeymourNumber_le_iff]
  intro n G hbp
  exact chromaticNumber_le_two_pow_of_bipartiteKCoverNumber_le hbp

/-- The **Alon–Saks–Seymour Conjecture**: every graph whose edges partition into `k` complete
bipartite subgraphs has chromatic number at most `k + 1`, i.e., `alonSaksSeymourNumber k = k + 1`
for all `k : ℕ`. -/
def AlonSaksSeymourConjecture : Prop :=
  ∀ k : ℕ, alonSaksSeymourNumber k = k + 1

/-- Definitional unfolding of `PaperLib.SimpleGraph.AlonSaksSeymourConjecture`. -/
lemma alonSaksSeymourConjecture_def :
    AlonSaksSeymourConjecture = (∀ k : ℕ, alonSaksSeymourNumber k = k + 1) := by rfl

/-- Logical characterization of `PaperLib.SimpleGraph.AlonSaksSeymourConjecture`. -/
@[grind =]
theorem alonSaksSeymourConjecture_iff :
    AlonSaksSeymourConjecture ↔ ∀ k : ℕ, alonSaksSeymourNumber k = k + 1 := Iff.rfl

/-- Finite-graph chromatic characterization of `PaperLib.SimpleGraph.AlonSaksSeymourConjecture`. -/
theorem alonSaksSeymourConjecture_iff_chromaticNumber_le :
    AlonSaksSeymourConjecture ↔
      ∀ (k n : ℕ) (G : SimpleGraph (Fin n)),
        bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) → G.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞) := by
  rw [alonSaksSeymourConjecture_iff]
  constructor
  · intro hconj k n G hbp
    exact (chromaticNumber_le_alonSaksSeymourNumber hbp).trans (by rw [hconj k])
  · intro hle k
    refine le_antisymm ?_ (add_one_le_alonSaksSeymourNumber k)
    rw [alonSaksSeymourNumber_le_iff]
    exact fun n G hbp ↦ hle k n G hbp

/-- Arbitrary-universe characterization of `PaperLib.SimpleGraph.AlonSaksSeymourConjecture`. -/
theorem alonSaksSeymourConjecture_iff_forall_universe.{u} :
    AlonSaksSeymourConjecture ↔
      ∀ (k : ℕ) {V : Type u} (G : SimpleGraph V),
        bipartiteKCoverNumber G 1 ≤ (k : ℕ∞) → G.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞) := by
  rw [alonSaksSeymourConjecture_iff]
  constructor
  · intro hconj k V G hbp
    exact (chromaticNumber_le_alonSaksSeymourNumber hbp).trans (by rw [hconj k])
  · intro hle k
    refine le_antisymm ?_ (add_one_le_alonSaksSeymourNumber k)
    obtain ⟨n, G, hbp, hc⟩ := exists_bipartiteKCoverNumber_le_chromaticNumber_eq k
    let Gu : SimpleGraph (ULift.{u} (Fin n)) := G.comap ULift.down
    let e : G ≃g Gu :=
      { toEquiv := Equiv.ulift.symm
        map_rel_iff' := Iff.rfl }
    have hch := hle k Gu (Iso.bipartiteKCoverNumber_eq e 1 ▸ hbp)
    rw [← _root_.SimpleGraph.chromaticNumber_congr e, hc] at hch
    exact Nat.cast_le.mp hch

end AlonSaksSeymour

/-! ### 6. Nontrivial Witnesses on `C₅` and `K₃` -/

section Witnesses

/-- Explicit `3`-biclique edge-partition of the `5`-cycle `C₅`, witnessing
`bipartiteKCoverNumber (_root_.SimpleGraph.cycleGraph 5) 1 ≤ 3`. -/
theorem exists_isBipartiteKCover_cycleGraph_five :
    ∃ X Y : Fin 3 → Set (Fin 5),
      IsBipartiteKCover (_root_.SimpleGraph.cycleGraph 5) 1 X Y := by
  let X : Fin 3 → Set (Fin 5)
    | 0 => {0}
    | 1 => {2}
    | 2 => {3}
  let Y : Fin 3 → Set (Fin 5)
    | 0 => {1, 4}
    | 1 => {1, 3}
    | 2 => {4}
  refine ⟨X, Y, ?_⟩
  rw [isBipartiteKCover_iff]
  refine ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩
  · fin_cases i
    · refine ⟨⟨0, rfl⟩, ⟨1, Or.inl rfl⟩, fun a ha b hb ↦ ?_⟩
      simp only [X, Set.mem_singleton_iff] at ha
      simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases ha with rfl
      rcases hb with rfl | rfl <;> decide
    · refine ⟨⟨2, rfl⟩, ⟨1, Or.inl rfl⟩, fun a ha b hb ↦ ?_⟩
      simp only [X, Set.mem_singleton_iff] at ha
      simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
      rcases ha with rfl
      rcases hb with rfl | rfl <;> decide
    · refine ⟨⟨3, rfl⟩, ⟨4, rfl⟩, fun a ha b hb ↦ ?_⟩
      simp only [X, Set.mem_singleton_iff] at ha
      simp only [Y, Set.mem_singleton_iff] at hb
      subst ha; subst hb; decide
  · have hS : ∀ a b : Fin 5, (_root_.SimpleGraph.cycleGraph 5).Adj a b →
        ({i : Fin 3 | (a ∈ X i ∧ b ∈ Y i) ∨ (b ∈ X i ∧ a ∈ Y i)} : Set (Fin 3)) =
          {if a = 0 ∨ b = 0 then 0 else if a = 2 ∨ b = 2 then 1 else 2} := by
      intro a b hab
      ext i
      simp only [X, Y, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      fin_cases a <;> fin_cases b <;> first
        | exact absurd hab (by decide)
        | (fin_cases i <;> decide)
    change 1 ≤ _ ∧ _ ≤ (1 : ℕ∞)
    rw [hS u v huv, Set.encard_singleton]
    exact ⟨le_rfl, le_rfl⟩

/-- Exact biclique partition number of the `5`-cycle:
`bipartiteKCoverNumber (_root_.SimpleGraph.cycleGraph 5) 1 = 3`
(with `(_root_.SimpleGraph.cycleGraph 5).chromaticNumber = 3`). -/
theorem bipartiteKCoverNumber_cycleGraph_five :
    bipartiteKCoverNumber (_root_.SimpleGraph.cycleGraph 5) 1 = 3 ∧
      (_root_.SimpleGraph.cycleGraph 5).chromaticNumber = 3 := by
  have hch : (_root_.SimpleGraph.cycleGraph 5).chromaticNumber = 3 :=
    _root_.SimpleGraph.chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
  refine ⟨le_antisymm ?_ ?_, hch⟩
  · obtain ⟨X, Y, hcov⟩ := exists_isBipartiteKCover_cycleGraph_five
    simpa using bipartiteKCoverNumber_le_card hcov
  · rw [bipartiteKCoverNumber_def]
    refine le_iInf₂ fun d ⟨X, Y, hcov⟩ ↦ ?_
    have hno_k22 : ∀ u₁ u₂ v₁ v₂ : Fin 5, u₁ ≠ u₂ → v₁ ≠ v₂ →
        (_root_.SimpleGraph.cycleGraph 5).Adj u₁ v₁ →
        (_root_.SimpleGraph.cycleGraph 5).Adj u₁ v₂ →
        (_root_.SimpleGraph.cycleGraph 5).Adj u₂ v₁ →
        (_root_.SimpleGraph.cycleGraph 5).Adj u₂ v₂ → False := by decide
    have hcenter : ∀ i : Fin d, ∃ c : Fin 5,
        ∀ u ∈ X i, ∀ v ∈ Y i,
          s(u, v) ∈ (_root_.SimpleGraph.cycleGraph 5).incidenceFinset c := by
      intro i
      by_cases hX : (X i).Subsingleton
      · obtain ⟨c, hc⟩ := hcov.nonempty_left i
        refine ⟨c, fun u hu v hv ↦ ?_⟩
        rw [hX hu hc]
        exact (_root_.SimpleGraph.cycleGraph 5).mem_incidenceFinset.mpr
          ⟨(_root_.SimpleGraph.cycleGraph 5).mem_edgeSet.mpr
            (hcov.isCompleteBetween i hc hv), Sym2.mem_mk_left c v⟩
      · have hY : (Y i).Subsingleton := by
          intro v₁ hv₁ v₂ hv₂
          by_contra hvne
          rw [Set.not_subsingleton_iff] at hX
          obtain ⟨u₁, hu₁, u₂, hu₂, hune⟩ := hX
          exact hno_k22 u₁ u₂ v₁ v₂ hune hvne
            (hcov.isCompleteBetween i hu₁ hv₁) (hcov.isCompleteBetween i hu₁ hv₂)
            (hcov.isCompleteBetween i hu₂ hv₁) (hcov.isCompleteBetween i hu₂ hv₂)
        obtain ⟨c, hc⟩ := hcov.nonempty_right i
        refine ⟨c, fun u hu v hv ↦ ?_⟩
        rw [hY hv hc, Sym2.eq_swap]
        exact (_root_.SimpleGraph.cycleGraph 5).mem_incidenceFinset.mpr
          ⟨(_root_.SimpleGraph.cycleGraph 5).mem_edgeSet.mpr
            (hcov.isCompleteBetween i hu hc).symm, Sym2.mem_mk_left c u⟩
    choose c hc using hcenter
    have hsub : (_root_.SimpleGraph.cycleGraph 5).edgeFinset ⊆
        Finset.univ.biUnion (fun i : Fin d ↦
          (_root_.SimpleGraph.cycleGraph 5).incidenceFinset (c i)) := by
      intro e he
      rw [_root_.SimpleGraph.mem_edgeFinset] at he
      have he' : e ∈ (_root_.SimpleGraph.cycleGraph 5).edgeSet := he
      rw [← hcov.iUnion_bicliqueEdgeSet, Set.mem_iUnion] at he'
      obtain ⟨i, u, hu, v, hv, rfl⟩ := he'
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hc i u hu v hv⟩
    have hdeg : ∀ x : Fin 5, #((_root_.SimpleGraph.cycleGraph 5).incidenceFinset x) = 2 := by
      intro x
      rw [_root_.SimpleGraph.card_incidenceFinset_eq_degree]
      fin_cases x <;> decide
    have hcard_edge : #(_root_.SimpleGraph.cycleGraph 5).edgeFinset = 5 := by decide
    have hle : 5 ≤ 2 * d := by
      calc 5 = #(_root_.SimpleGraph.cycleGraph 5).edgeFinset := hcard_edge.symm
        _ ≤ #(Finset.univ.biUnion fun i : Fin d ↦
            (_root_.SimpleGraph.cycleGraph 5).incidenceFinset (c i)) :=
          Finset.card_le_card hsub
        _ ≤ ∑ i : Fin d, #((_root_.SimpleGraph.cycleGraph 5).incidenceFinset (c i)) :=
          Finset.card_biUnion_le
        _ = ∑ _i : Fin d, 2 := Finset.sum_congr rfl fun i _ ↦ hdeg (c i)
        _ = 2 * d := by simp [mul_comm]
    exact Nat.cast_le.mpr (show 3 ≤ d by omega)

/-- Negative witness on `K₃`: no single biclique covers `⊤ : SimpleGraph (Fin 3)`. -/
theorem not_isBipartiteKCover_top_fin3_fin1 (X Y : Fin 1 → Set (Fin 3)) :
    ¬ IsBipartiteKCover (⊤ : SimpleGraph (Fin 3)) 1 X Y := by
  intro hcov
  have hle := le_card_of_isBipartiteKCover_top_one hcov
  simp at hle

end Witnesses

end PaperLib.SimpleGraph
