module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Gluing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Clique Polynomials, Deletion–Neighborhood Recurrence, and Clique Pasting

This module develops the foundational theory of the clique family, clique counts, and the clique
polynomial $C(G, x) = \sum_{U} x^{|U|} \in \mathbb{Z}[x]$ on canonical Mathlib `SimpleGraph`
carriers without requiring decidability of vertex equality or adjacency in public signatures,
proved under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.cliqueFinsets`: the finset of all cliques of a finite simple graph `G`.
- `PaperLib.SimpleGraph.Iso.cliqueFinsetsEquiv`: equivalence of clique finset families induced by
  a graph isomorphism.
- `PaperLib.SimpleGraph.cliqueCount`: the number $c_k(G)$ of cliques of cardinality `k` in `G`.
- `PaperLib.SimpleGraph.cliquePolynomial`: the clique polynomial
  $C(G, x) = \sum_{U} x^{|U|} \in \mathbb{Z}[x]$.
- `PaperLib.SimpleGraph.IsCliquePasting`: internal clique-separator decomposition of `G` into two
  covering vertex sets `V₁` and `V₂` intersecting in a clique `S = V₁ ∩ V₂`.

## Main results

- **Clique family and counts**:
  `PaperLib.SimpleGraph.Embedding.isClique_coe_map_iff`,
  `PaperLib.SimpleGraph.cliqueFinsets_def`, `PaperLib.SimpleGraph.mem_cliqueFinsets`,
  `PaperLib.SimpleGraph.cliqueFinsets_eq_indepFinsets_compl`,
  `PaperLib.SimpleGraph.cliqueCount_def`,
  `PaperLib.SimpleGraph.cliqueCount_eq_card_cliqueFinset`, `PaperLib.SimpleGraph.cliqueCount_zero`,
  `PaperLib.SimpleGraph.cliqueCount_one`, `PaperLib.SimpleGraph.cliqueCount_two`,
  `PaperLib.SimpleGraph.cliqueCount_two_eq_ncard_edgeSet`,
  `PaperLib.SimpleGraph.cliqueCount_eq_zero_of_cliqueFree`,
  `PaperLib.SimpleGraph.cliqueCount_eq_zero_of_cliqueNum_lt`,
  `PaperLib.SimpleGraph.cliqueCount_eq_zero_of_card_lt`,
  `PaperLib.SimpleGraph.cliqueCount_cliqueNum_pos`, `PaperLib.SimpleGraph.Iso.cliqueCount_eq`.
- **Clique polynomial expansions and basic identities**:
  `PaperLib.SimpleGraph.cliquePolynomial_def`,
  `PaperLib.SimpleGraph.cliquePolynomial_congr_fintype`,
  `PaperLib.SimpleGraph.cliquePolynomial_eq_one_add_sum_nonempty`,
  `PaperLib.SimpleGraph.cliquePolynomial_eq_one_add_sum_filter_ne_empty`,
  `PaperLib.SimpleGraph.cliquePolynomial_eq_sum_cliqueCount`,
  `PaperLib.SimpleGraph.cliquePolynomial_eq_sum_cliqueNum`,
  `PaperLib.SimpleGraph.cliquePolynomial_eq_one_add_sum_Icc_cliqueNum`,
  `PaperLib.SimpleGraph.cliquePolynomial_eq_independencePolynomial_compl`,
  `PaperLib.SimpleGraph.coeff_cliquePolynomial`,
  `PaperLib.SimpleGraph.coeff_cliquePolynomial_zero`,
  `PaperLib.SimpleGraph.coeff_cliquePolynomial_one`,
  `PaperLib.SimpleGraph.coeff_cliquePolynomial_two`,
  `PaperLib.SimpleGraph.eval_zero_cliquePolynomial`,
  `PaperLib.SimpleGraph.aeval_zero_cliquePolynomial`,
  `PaperLib.SimpleGraph.eval_one_cliquePolynomial`,
  `PaperLib.SimpleGraph.cliquePolynomial_ne_zero`,
  `PaperLib.SimpleGraph.map_cliquePolynomial_ne_zero`,
  `PaperLib.SimpleGraph.natDegree_cliquePolynomial`,
  `PaperLib.SimpleGraph.one_le_aeval_cliquePolynomial`,
  `PaperLib.SimpleGraph.Iso.cliquePolynomial_eq`.
- **Special graphs and disjoint unions**:
  `PaperLib.SimpleGraph.cliquePolynomial_of_isEmpty`,
  `PaperLib.SimpleGraph.cliquePolynomial_bot`, `PaperLib.SimpleGraph.cliquePolynomial_top`,
  `PaperLib.SimpleGraph.CliqueFree.cliquePolynomial_eq_sum_range`,
  `PaperLib.SimpleGraph.CliqueFree.cliquePolynomial_of_three`,
  `PaperLib.SimpleGraph.CliqueFree.cliquePolynomial_of_three_edgeFinset`,
  `PaperLib.SimpleGraph.CliqueFree.cliquePolynomial_of_four`,
  `PaperLib.SimpleGraph.CliqueFree.cliquePolynomial_of_four_cliqueFinset`,
  `PaperLib.SimpleGraph.cliquePolynomial_sum`, `PaperLib.SimpleGraph.cliqueCount_sum_of_pos`.
- **Vertex-deletion recurrence and clique-pasting inclusion–exclusion**:
  `PaperLib.SimpleGraph.cliquePolynomial_induce_eq_sum_filter_subset`,
  `PaperLib.SimpleGraph.cliquePolynomial_eq_induce_compl_add_X_mul_neighborSet`,
  `PaperLib.SimpleGraph.cliqueCount_succ_eq_induce_compl_add_neighborSet`,
  `PaperLib.SimpleGraph.isCliquePasting_def`, `PaperLib.SimpleGraph.isCliquePasting_iff`,
  `PaperLib.SimpleGraph.IsCliquePasting.symm`,
  `PaperLib.SimpleGraph.IsCliquePasting.not_adj_of_notMem`,
  `PaperLib.SimpleGraph.IsCliquePasting.not_adj_of_mem_sdiff`,
  `PaperLib.SimpleGraph.IsCliquePasting.subset_or_subset_of_isClique`,
  `PaperLib.SimpleGraph.IsCliquePasting.subset_and_subset_iff_subset`,
  `PaperLib.SimpleGraph.IsCliquePasting.isClique_of_subset`,
  `PaperLib.SimpleGraph.IsCliquePasting.cliquePolynomial_eq`,
  `PaperLib.SimpleGraph.isCliquePasting_glue`, `PaperLib.SimpleGraph.cliquePolynomial_glue`.
- **Concrete benchmarks**:
  `PaperLib.SimpleGraph.cliquePolynomial_top_fin_three`,
  `PaperLib.SimpleGraph.cliquePolynomial_k2_sum_k1`,
  `PaperLib.SimpleGraph.isCliquePasting_top_sdiff_edge_fin_four`,
  `PaperLib.SimpleGraph.cliquePolynomial_top_sdiff_edge_fin_four`,
  `PaperLib.SimpleGraph.not_isCliquePasting_top_fin_four`.

## References

- D. C. Fisher and A. E. Solow, *Dependence polynomials*, Discrete Math. (1990),
  doi:10.1016/0012-365x(90)90202-s.
- C. Hoede and X. Li, *Clique polynomials and independent set polynomials of graphs*, Discrete
  Math. (1994), doi:10.1016/0012-365x(94)90163-5.
- H. Hajiabolhassan and M. L. Mehrabadi, *On clique polynomials*, Australas. J. Combin. (1998).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Clique Family, Clique Counts, and the Clique Polynomial -/

section CliquePolynomialDefs

variable {V W : Type*}

/-- Mapping a vertex finset along a graph embedding preserves the `IsClique` predicate. -/
lemma Embedding.isClique_coe_map_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (U : Finset V) :
    H.IsClique ((U.map f.toEmbedding : Finset W) : Set W) ↔ G.IsClique (U : Set V) := by
  simp only [Finset.coe_map, Set.Pairwise, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, RelEmbedding.coe_toEmbedding, f.injective.ne_iff, f.map_adj_iff]

/-- The finset of all cliques (as vertex finsets) of a finite simple graph `G`. -/
noncomputable def cliqueFinsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun U : Finset V ↦ G.IsClique (U : Set V)

/-- Explicit filter presentation of `PaperLib.SimpleGraph.cliqueFinsets`. -/
lemma cliqueFinsets_def [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun U : Finset V ↦ G.IsClique (U : Set V)] :
    cliqueFinsets G = Finset.univ.filter fun U : Finset V ↦ G.IsClique (U : Set V) := by
  ext U; classical simp [cliqueFinsets]

/-- `PaperLib.SimpleGraph.cliqueFinsets` is independent of the `Fintype` instance on `V`. -/
lemma cliqueFinsets_congr_fintype (G : SimpleGraph V) (inst₁ inst₂ : Fintype V) :
    @cliqueFinsets V inst₁ G = @cliqueFinsets V inst₂ G := by
  cases Subsingleton.elim inst₁ inst₂; rfl

@[simp, grind =]
lemma mem_cliqueFinsets [Fintype V] (G : SimpleGraph V) (U : Finset V) :
    U ∈ cliqueFinsets G ↔ G.IsClique (U : Set V) := by
  classical simp [cliqueFinsets]

/-- The empty vertex subset belongs to `cliqueFinsets G`. -/
lemma empty_mem_cliqueFinsets [Fintype V] (G : SimpleGraph V) : ∅ ∈ cliqueFinsets G := by
  simp

/-- Every singleton vertex subset belongs to `cliqueFinsets G`. -/
lemma singleton_mem_cliqueFinsets [Fintype V] (G : SimpleGraph V) (v : V) :
    {v} ∈ cliqueFinsets G := by
  simp

/-- A vertex pair `{u, v}` belongs to `cliqueFinsets G` if and only if `u = v` or `G.Adj u v`. -/
lemma pair_mem_cliqueFinsets_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    {u, v} ∈ cliqueFinsets G ↔ u = v ∨ G.Adj u v := by
  by_cases h : u = v <;> simp [h]

/-- Cliques of `G` coincide with independent sets of the complement graph `Gᶜ`. -/
theorem cliqueFinsets_eq_indepFinsets_compl [Fintype V] (G : SimpleGraph V) :
    cliqueFinsets G = Gᶜ.indepFinsets := by
  ext U; simp

/-- Graph isomorphism induces an equivalence of clique finset families. -/
@[expose, simps!]
def Iso.cliqueFinsetsEquiv [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : cliqueFinsets G ≃ cliqueFinsets H where
  toFun U := ⟨U.1.map e.toEquiv.toEmbedding, by
    rw [mem_cliqueFinsets H]
    exact (Embedding.isClique_coe_map_iff e.toEmbedding U.1).mpr
      ((mem_cliqueFinsets G U.1).mp U.2)⟩
  invFun T := ⟨T.1.map e.symm.toEquiv.toEmbedding, by
    rw [mem_cliqueFinsets G]
    exact (Embedding.isClique_coe_map_iff e.symm.toEmbedding T.1).mpr
      ((mem_cliqueFinsets H T.1).mp T.2)⟩
  left_inv U := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv T := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp

/-- The number $c_k(G)$ of cliques of cardinality `k` in a finite simple graph `G`. -/
noncomputable def cliqueCount [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  ((cliqueFinsets G).filter fun U ↦ U.card = k).card

lemma cliqueCount_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    cliqueCount G k = ((cliqueFinsets G).filter fun U ↦ U.card = k).card := by rfl

lemma cliqueCount_congr_fintype (G : SimpleGraph V) (k : ℕ) (inst₁ inst₂ : Fintype V) :
    @cliqueCount V inst₁ G k = @cliqueCount V inst₂ G k := by
  cases Subsingleton.elim inst₁ inst₂; rfl

/-- On a finite graph with decidable vertex equality and adjacency, `cliqueCount G k` agrees with
`(G.cliqueFinset k).card`. -/
theorem cliqueCount_eq_card_cliqueFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : cliqueCount G k = (G.cliqueFinset k).card := by
  rw [cliqueCount_def]
  congr 1; ext U
  simp [mem_cliqueFinset_iff, isNClique_iff]

/-- Every finite graph has a unique `0`-clique (`∅`). -/
@[simp]
theorem cliqueCount_zero [Fintype V] (G : SimpleGraph V) : cliqueCount G 0 = 1 := by
  rw [cliqueCount_def, Finset.card_eq_one]
  refine ⟨∅, Finset.ext fun U ↦ ?_⟩
  simp only [Finset.mem_filter, mem_cliqueFinsets, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, by rintro rfl; simp⟩

/-- The number of `1`-cliques of `G` equals the number of vertices `Fintype.card V`. -/
@[simp]
theorem cliqueCount_one [Fintype V] (G : SimpleGraph V) : cliqueCount G 1 = Fintype.card V := by
  classical
  rw [cliqueCount_eq_card_cliqueFinset]
  have heq : G.cliqueFinset 1 =
      (Finset.univ : Finset V).map ⟨singleton, Finset.singleton_injective⟩ := by
    ext U; simp [mem_cliqueFinset_iff, eq_comm]
  rw [heq, Finset.card_map, Finset.card_univ]

/-- The number of `2`-cliques of a finite graph `G` with decidable adjacency equals the number of
edges `G.edgeFinset.card`. -/
theorem cliqueCount_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueCount G 2 = G.edgeFinset.card := by
  classical
  rw [cliqueCount_eq_card_cliqueFinset]
  refine (Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_).symm
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      rw [mem_cliqueFinset_iff, isNClique_iff, Sym2.toFinset_mk_eq]
      refine ⟨?_, Finset.card_pair hadj.ne⟩
      rw [Finset.coe_pair, isClique_pair]
      exact fun _ ↦ hadj
  · intro e₁ _ e₂ _ heq
    exact Sym2.ext fun x ↦ by simp only [← Sym2.mem_toFinset, heq]
  · intro U hU
    rw [mem_cliqueFinset_iff, isNClique_iff] at hU
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hU.2
    have hadj : G.Adj u v := by
      rw [Finset.coe_pair, isClique_pair] at hU
      exact hU.1 huv
    exact ⟨s(u, v), mem_edgeFinset.mpr hadj, Sym2.toFinset_mk_eq⟩

/-- The number of `2`-cliques of a finite graph `G` equals `G.edgeSet.ncard`. -/
theorem cliqueCount_two_eq_ncard_edgeSet [Fintype V] (G : SimpleGraph V) :
    cliqueCount G 2 = G.edgeSet.ncard := by
  classical
  rw [cliqueCount_two, ← Set.ncard_coe_finset, coe_edgeFinset]

/-- If `G` is `k`-clique-free, then `cliqueCount G k = 0`. -/
theorem cliqueCount_eq_zero_of_cliqueFree [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.CliqueFree k) : cliqueCount G k = 0 := by
  classical
  rw [cliqueCount_eq_card_cliqueFinset, Finset.card_eq_zero, cliqueFinset_eq_empty_iff]
  exact h

/-- For `k > G.cliqueNum`, there are no `k`-cliques in `G`. -/
theorem cliqueCount_eq_zero_of_cliqueNum_lt [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (h : G.cliqueNum < k) : cliqueCount G k = 0 := by
  refine cliqueCount_eq_zero_of_cliqueFree fun U hU ↦ ?_
  exact Nat.not_lt_of_ge (hU.card_eq ▸ hU.isClique.card_le_cliqueNum) h

/-- For `k > Fintype.card V`, there are no `k`-cliques in `G`. -/
theorem cliqueCount_eq_zero_of_card_lt [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (h : Fintype.card V < k) : cliqueCount G k = 0 :=
  cliqueCount_eq_zero_of_cliqueFree (G.cliqueFree_of_card_lt h)

/-- Every finite simple graph has at least one clique of cardinality `G.cliqueNum`. -/
theorem cliqueCount_cliqueNum_pos [Fintype V] (G : SimpleGraph V) :
    0 < cliqueCount G G.cliqueNum := by
  rw [cliqueCount_def, Finset.card_pos]
  obtain ⟨U, hU⟩ := G.exists_isNClique_cliqueNum
  exact ⟨U, Finset.mem_filter.mpr ⟨(mem_cliqueFinsets G U).mpr hU.isClique, hU.card_eq⟩⟩

/-- Graph isomorphisms preserve clique counts in every size `k`. -/
theorem Iso.cliqueCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : cliqueCount G k = cliqueCount H k := by
  rw [cliqueCount_def, cliqueCount_def]
  refine Finset.card_bij
    (fun U hU ↦ (Iso.cliqueFinsetsEquiv e ⟨U, (Finset.mem_filter.mp hU).1⟩).1)
    (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ heq ↦ ?_) (fun T hT ↦ ?_)
  · refine Finset.mem_filter.mpr
      ⟨(Iso.cliqueFinsetsEquiv e ⟨U, (Finset.mem_filter.mp hU).1⟩).2, ?_⟩
    simpa [Iso.cliqueFinsetsEquiv] using (Finset.mem_filter.mp hU).2
  · have hsub := (Iso.cliqueFinsetsEquiv e).injective (Subtype.ext heq)
    exact congrArg Subtype.val hsub
  · obtain ⟨⟨U, hU⟩, hUT⟩ :=
      (Iso.cliqueFinsetsEquiv e).surjective ⟨T, (Finset.mem_filter.mp hT).1⟩
    have hval : U.map e.toEquiv.toEmbedding = T := congrArg Subtype.val hUT
    refine ⟨U, Finset.mem_filter.mpr ⟨hU, ?_⟩, hval⟩
    have hcard : (U.map e.toEquiv.toEmbedding).card = k := by
      rw [hval]; exact (Finset.mem_filter.mp hT).2
    simpa using hcard

/-- The **clique polynomial** $C(G, x) = \sum_{U \in \mathcal{C}(G)} x^{|U|} \in \mathbb{Z}[x]$ of
a finite simple graph `G`, where the empty clique contributes the constant term `1`. -/
noncomputable def cliquePolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ U ∈ cliqueFinsets G, Polynomial.X ^ U.card

lemma cliquePolynomial_def [Fintype V] (G : SimpleGraph V) :
    cliquePolynomial G = ∑ U ∈ cliqueFinsets G, Polynomial.X ^ U.card := by rfl

/-- `PaperLib.SimpleGraph.cliquePolynomial` is independent of the `Fintype` instance on `V`. -/
theorem cliquePolynomial_congr_fintype (G : SimpleGraph V) (inst₁ inst₂ : Fintype V) :
    @cliquePolynomial V inst₁ G = @cliquePolynomial V inst₂ G := by
  cases Subsingleton.elim inst₁ inst₂; rfl

/-- Separating the empty clique writes `cliquePolynomial G` as `1` plus the sum over nonempty
cliques. -/
theorem cliquePolynomial_eq_one_add_sum_nonempty [Fintype V] (G : SimpleGraph V) :
    cliquePolynomial G =
      1 + ∑ U ∈ (cliqueFinsets G).filter Finset.Nonempty, Polynomial.X ^ U.card := by
  rw [cliquePolynomial_def,
    ← Finset.sum_filter_add_sum_filter_not (cliqueFinsets G) Finset.Nonempty]
  have hempty : (cliqueFinsets G).filter (fun U ↦ ¬ U.Nonempty) = {∅} := by
    ext U
    simp only [Finset.mem_filter, mem_cliqueFinsets, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    exact ⟨And.right, by rintro rfl; simp⟩
  rw [hempty, Finset.sum_singleton, Finset.card_empty, pow_zero, add_comm]

/-- Separating `∅` via `filter (· ≠ ∅)` writes `cliquePolynomial G` as `1` plus the sum over
nonempty cliques. -/
theorem cliquePolynomial_eq_one_add_sum_filter_ne_empty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    cliquePolynomial G = 1 + ∑ U ∈ (cliqueFinsets G).filter (· ≠ ∅), Polynomial.X ^ U.card := by
  rw [cliquePolynomial_eq_one_add_sum_nonempty]
  congr 2; ext U; simp [Finset.nonempty_iff_ne_empty]

/-- Expansion of `cliquePolynomial G` by clique size over `0, ..., |V|`. -/
theorem cliquePolynomial_eq_sum_cliqueCount [Fintype V] (G : SimpleGraph V) :
    cliquePolynomial G = ∑ k ∈ Finset.range (Fintype.card V + 1),
      Polynomial.C (cliqueCount G k : ℤ) * Polynomial.X ^ k := by
  rw [cliquePolynomial_def, ← Finset.sum_fiberwise_of_maps_to fun U (_ : U ∈ cliqueFinsets G) ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le U.card_le_univ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun U hU ↦ by rw [(Finset.mem_filter.mp hU).2],
    Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast, cliqueCount_def]

/-- Expansion of `cliquePolynomial G` up to the clique number `G.cliqueNum`. -/
theorem cliquePolynomial_eq_sum_cliqueNum [Fintype V] (G : SimpleGraph V) :
    cliquePolynomial G = ∑ k ∈ Finset.range (G.cliqueNum + 1),
      Polynomial.C (cliqueCount G k : ℤ) * Polynomial.X ^ k := by
  rw [cliquePolynomial_eq_sum_cliqueCount]
  have hle : G.cliqueNum ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using G.cliqueNum_le_natCard
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun k _ hk ↦ ?_).symm
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
  simp [cliqueCount_eq_zero_of_cliqueNum_lt hk]

/-- Expansion of `cliquePolynomial G` separating the constant term `1` and summing over
`1 ≤ k ≤ G.cliqueNum`. -/
theorem cliquePolynomial_eq_one_add_sum_Icc_cliqueNum [Fintype V] (G : SimpleGraph V) :
    cliquePolynomial G = 1 + ∑ k ∈ Finset.Icc 1 G.cliqueNum,
      Polynomial.C (cliqueCount G k : ℤ) * Polynomial.X ^ k := by
  rw [cliquePolynomial_eq_sum_cliqueNum]
  have hrange : Finset.range (G.cliqueNum + 1) = insert 0 (Finset.Icc 1 G.cliqueNum) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp

end CliquePolynomialDefs

/-! ### 2. Basic Identities and Special Graphs -/

section BasicIdentities

variable {V W : Type*}

/-- **Complement Duality**: the clique polynomial of `G` equals the independence polynomial of its
complement `Gᶜ`. -/
theorem cliquePolynomial_eq_independencePolynomial_compl [Fintype V] (G : SimpleGraph V) :
    cliquePolynomial G = Gᶜ.independencePolynomial := by
  rw [cliquePolynomial_def, independencePolynomial_def, cliqueFinsets_eq_indepFinsets_compl]

/-- The degree-`k` coefficient of `cliquePolynomial G` is `(cliqueCount G k : ℤ)`. -/
@[simp]
theorem coeff_cliquePolynomial [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (cliquePolynomial G).coeff k = (cliqueCount G k : ℤ) := by
  rw [cliquePolynomial_eq_sum_cliqueCount, Polynomial.finsetSum_coeff]
  by_cases hk : k < Fintype.card V + 1
  · simp [Finset.mem_range.mpr hk]
  · rw [cliqueCount_eq_zero_of_card_lt G (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
      exact fun hkj ↦ absurd (hkj ▸ Finset.mem_range.mp hj) (by omega)

/-- The constant coefficient of `cliquePolynomial G` is `1`. -/
theorem coeff_cliquePolynomial_zero [Fintype V] (G : SimpleGraph V) :
    (cliquePolynomial G).coeff 0 = 1 := by
  simp

/-- The linear coefficient of `cliquePolynomial G` equals `Fintype.card V`. -/
theorem coeff_cliquePolynomial_one [Fintype V] (G : SimpleGraph V) :
    (cliquePolynomial G).coeff 1 = (Fintype.card V : ℤ) := by
  simp

/-- The quadratic coefficient of `cliquePolynomial G` equals the number of edges of `G`. -/
theorem coeff_cliquePolynomial_two [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (cliquePolynomial G).coeff 2 = (G.edgeFinset.card : ℤ) := by
  rw [coeff_cliquePolynomial, cliqueCount_two]

/-- Decidability-free quadratic coefficient formula in terms of `G.edgeSet.ncard`. -/
theorem coeff_cliquePolynomial_two_eq_ncard_edgeSet [Fintype V] (G : SimpleGraph V) :
    (cliquePolynomial G).coeff 2 = (G.edgeSet.ncard : ℤ) := by
  rw [coeff_cliquePolynomial, cliqueCount_two_eq_ncard_edgeSet]

/-- Evaluating `cliquePolynomial G` at `0 : ℤ` yields `1`. -/
@[simp]
theorem eval_zero_cliquePolynomial [Fintype V] (G : SimpleGraph V) :
    (cliquePolynomial G).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_cliquePolynomial_zero]

/-- Algebra-evaluating `cliquePolynomial G` at `0` in any `ℤ`-algebra `R` yields `1`. -/
@[simp]
theorem aeval_zero_cliquePolynomial {R : Type*} [Semiring R] [Algebra ℤ R] [Fintype V]
    (G : SimpleGraph V) : Polynomial.aeval (0 : R) (cliquePolynomial G) = 1 := by
  rw [cliquePolynomial_eq_one_add_sum_nonempty, map_add, map_one, map_sum]
  suffices ∑ x ∈ (cliqueFinsets G).filter Finset.Nonempty, (0 : R) ^ x.card = 0 by simp [this]
  refine Finset.sum_eq_zero fun U hU ↦ zero_pow ?_
  exact (Finset.mem_filter.mp hU).2.card_pos.ne'

/-- Evaluating `cliquePolynomial G` at `1` counts all cliques of `G` (including `∅`). -/
theorem eval_one_cliquePolynomial [Fintype V] (G : SimpleGraph V) :
    (cliquePolynomial G).eval 1 = ((cliqueFinsets G).card : ℤ) := by
  rw [cliquePolynomial_def, Polynomial.eval_finsetSum]; simp

/-- The clique polynomial of any finite graph is nonzero. -/
theorem cliquePolynomial_ne_zero [Fintype V] (G : SimpleGraph V) : cliquePolynomial G ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h
  simp at h0

/-- Mapping `cliquePolynomial G` into any nontrivial semiring yields a nonzero polynomial. -/
theorem map_cliquePolynomial_ne_zero {R : Type*} [Semiring R] [Nontrivial R] [Fintype V]
    (G : SimpleGraph V) (f : ℤ →+* R) : (cliquePolynomial G).map f ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Polynomial R ↦ p.coeff 0) h
  simp at h0

/-- The degree `natDegree` of `cliquePolynomial G` equals the clique number `G.cliqueNum`. -/
theorem natDegree_cliquePolynomial [Fintype V] (G : SimpleGraph V) :
    (cliquePolynomial G).natDegree = G.cliqueNum := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_cliquePolynomial, cliqueCount_eq_zero_of_cliqueNum_lt hk, Nat.cast_zero]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_cliquePolynomial, Nat.cast_ne_zero]
    exact (cliqueCount_cliqueNum_pos G).ne'

/-- On any nonnegative input `0 ≤ r` in an ordered `ℤ`-algebra (such as `ℝ`), the clique polynomial
takes values at least `1` (so `cliquePolynomial G` has no nonnegative real roots). -/
theorem one_le_aeval_cliquePolynomial {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Algebra ℤ R] [Fintype V] (G : SimpleGraph V) {r : R} (hr : 0 ≤ r) :
    1 ≤ Polynomial.aeval r (cliquePolynomial G) := by
  rw [cliquePolynomial_eq_one_add_sum_nonempty, map_add, map_one, map_sum]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun U _ ↦ ?_)
  rw [map_pow, Polynomial.aeval_X]
  exact pow_nonneg hr U.card

/-- Graph isomorphism preserves the clique polynomial. -/
theorem Iso.cliquePolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : cliquePolynomial G = cliquePolynomial H := by
  rw [cliquePolynomial_eq_sum_cliqueCount, cliquePolynomial_eq_sum_cliqueCount, e.card_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Iso.cliqueCount_eq e k]

/-- On an empty vertex type, `cliquePolynomial G` equals `1`. -/
@[simp]
theorem cliquePolynomial_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    cliquePolynomial G = 1 := by
  rw [cliquePolynomial_eq_sum_cliqueNum, G.cliqueNum_of_isEmpty]; simp

/-- Closed form of the clique polynomial of the edgeless graph `⊥`: $1 + |V| x$. -/
@[simp]
theorem cliquePolynomial_bot [Fintype V] :
    cliquePolynomial (⊥ : SimpleGraph V) =
      1 + Polynomial.C (Fintype.card V : ℤ) * Polynomial.X := by
  cases isEmpty_or_nonempty V
  · simp [Fintype.card_eq_zero]
  · rw [cliquePolynomial_eq_sum_cliqueNum, cliqueNum_bot, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp

/-- Closed form of the clique polynomial of the complete graph `⊤`: $(x + 1)^{|V|}$. -/
@[simp]
theorem cliquePolynomial_top [Fintype V] :
    cliquePolynomial (⊤ : SimpleGraph V) = (Polynomial.X + 1) ^ Fintype.card V := by
  classical
  rw [cliquePolynomial_eq_sum_cliqueCount, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcount : cliqueCount (⊤ : SimpleGraph V) k = (Fintype.card V).choose k := by
    rw [cliqueCount_def]
    have hfilt : ((cliqueFinsets (⊤ : SimpleGraph V)).filter fun U ↦ U.card = k) =
        (Finset.univ : Finset V).powersetCard k := by
      ext U; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ]
  rw [hcount, one_pow, mul_one, mul_comm, Polynomial.C_eq_natCast]

/-- If `G` is `m`-clique-free, `cliquePolynomial G` truncates to sizes `< m`. -/
theorem CliqueFree.cliquePolynomial_eq_sum_range [Fintype V] {G : SimpleGraph V} {m : ℕ}
    (h : G.CliqueFree m) :
    cliquePolynomial G = ∑ k ∈ Finset.range m,
      Polynomial.C (cliqueCount G k : ℤ) * Polynomial.X ^ k := by
  have hlt : G.cliqueNum < m := by
    by_contra! hle
    obtain ⟨U, hU⟩ := G.exists_isNClique_cliqueNum
    exact (h.mono hle) U hU
  rw [cliquePolynomial_eq_sum_cliqueNum]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hlt)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
  simp [cliqueCount_eq_zero_of_cliqueNum_lt hk]

/-- Closed form of the clique polynomial of a triangle-free (`CliqueFree 3`) graph. -/
theorem CliqueFree.cliquePolynomial_of_three [Fintype V] {G : SimpleGraph V}
    (h : G.CliqueFree 3) :
    cliquePolynomial G =
      1 + Polynomial.C (Fintype.card V : ℤ) * Polynomial.X +
        Polynomial.C (cliqueCount G 2 : ℤ) * Polynomial.X ^ 2 := by
  rw [CliqueFree.cliquePolynomial_eq_sum_range h, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [pow_one]

/-- Edge-count closed form of the clique polynomial of a triangle-free graph. -/
theorem CliqueFree.cliquePolynomial_of_three_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.CliqueFree 3) :
    cliquePolynomial G =
      1 + Polynomial.C (Fintype.card V : ℤ) * Polynomial.X +
        Polynomial.C (G.edgeFinset.card : ℤ) * Polynomial.X ^ 2 := by
  rw [CliqueFree.cliquePolynomial_of_three h, cliqueCount_two]

/-- Closed form of the clique polynomial of a $K_4$-free (`CliqueFree 4`) graph. -/
theorem CliqueFree.cliquePolynomial_of_four [Fintype V] {G : SimpleGraph V}
    (h : G.CliqueFree 4) :
    cliquePolynomial G =
      1 + Polynomial.C (Fintype.card V : ℤ) * Polynomial.X +
        Polynomial.C (cliqueCount G 2 : ℤ) * Polynomial.X ^ 2 +
        Polynomial.C (cliqueCount G 3 : ℤ) * Polynomial.X ^ 3 := by
  rw [CliqueFree.cliquePolynomial_eq_sum_range h, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_one]

/-- Edge- and triangle-finset closed form of the clique polynomial of a $K_4$-free graph. -/
theorem CliqueFree.cliquePolynomial_of_four_cliqueFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.CliqueFree 4) :
    cliquePolynomial G =
      1 + Polynomial.C (Fintype.card V : ℤ) * Polynomial.X +
        Polynomial.C (G.edgeFinset.card : ℤ) * Polynomial.X ^ 2 +
        Polynomial.C ((G.cliqueFinset 3).card : ℤ) * Polynomial.X ^ 3 := by
  rw [CliqueFree.cliquePolynomial_of_four h, cliqueCount_two, cliqueCount_eq_card_cliqueFinset]

/-- Clique polynomial of the disjoint union `G ⊕g H`: nonempty cliques live entirely in `G` or
entirely in `H`, so `cliquePolynomial (G ⊕g H) = cliquePolynomial G + cliquePolynomial H - 1`. -/
theorem cliquePolynomial_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    cliquePolynomial (G ⊕g H) = cliquePolynomial G + cliquePolynomial H - 1 := by
  classical
  let eL : Finset V ↪ Finset (V ⊕ W) :=
    ⟨Finset.map Function.Embedding.inl, Finset.map_injective Function.Embedding.inl⟩
  let eR : Finset W ↪ Finset (V ⊕ W) :=
    ⟨Finset.map Function.Embedding.inr, Finset.map_injective Function.Embedding.inr⟩
  have hdisj : Disjoint (((cliqueFinsets G).filter Finset.Nonempty).map eL)
      (((cliqueFinsets H).filter Finset.Nonempty).map eR) := by
    rw [Finset.disjoint_left]
    intro U hUL hUR
    obtain ⟨U₁, hU₁, rfl⟩ := Finset.mem_map.mp hUL
    obtain ⟨U₂, _, hEq⟩ := Finset.mem_map.mp hUR
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hU₁).2
    change U₂.map Function.Embedding.inr = U₁.map Function.Embedding.inl at hEq
    have hmem : Sum.inl v ∈ U₂.map Function.Embedding.inr := by
      rw [hEq]; exact Finset.mem_map_of_mem Function.Embedding.inl hv
    simp at hmem
  have hunion : (cliqueFinsets (G ⊕g H)).filter Finset.Nonempty =
      (((cliqueFinsets G).filter Finset.Nonempty).map eL) ∪
        (((cliqueFinsets H).filter Finset.Nonempty).map eR) := by
    ext U
    simp only [Finset.mem_filter, mem_cliqueFinsets, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨hcl, x, hx⟩
      rcases x with v₀ | w₀
      · left
        have hsub : ∀ z ∈ U, ∃ v : V, Sum.inl v = z := fun z hz ↦ by
          rcases z with v | w
          · exact ⟨v, rfl⟩
          · exact False.elim (not_adj_sum_inl_inr v₀ w (hcl hx hz (by simp)))
        let U₁ : Finset V := U.preimage Sum.inl Sum.inl_injective.injOn
        have hmap : U₁.map Function.Embedding.inl = U := by
          ext z; simp only [U₁, Finset.mem_map, Finset.mem_preimage, Function.Embedding.inl_apply]
          exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hz ↦
            let ⟨v, hv⟩ := hsub z hz; ⟨v, hv ▸ hz, hv⟩⟩
        refine ⟨U₁, ⟨?_, ⟨v₀, by simp [U₁, hx]⟩⟩, hmap⟩
        have hcl' : (G ⊕g H).IsClique
            ((U₁.map (_root_.SimpleGraph.Embedding.sumInl (G := G) (H := H)).toEmbedding :
              Finset (V ⊕ W)) : Set (V ⊕ W)) := by
          change (G ⊕g H).IsClique
            ((U₁.map Function.Embedding.inl : Finset (V ⊕ W)) : Set (V ⊕ W))
          rwa [hmap]
        exact (Embedding.isClique_coe_map_iff
          (_root_.SimpleGraph.Embedding.sumInl (G := G) (H := H)) U₁).mp hcl'
      · right
        have hsub : ∀ z ∈ U, ∃ w : W, Sum.inr w = z := fun z hz ↦ by
          rcases z with v | w
          · exact False.elim (not_adj_sum_inl_inr v w₀ (hcl hz hx (by simp)))
          · exact ⟨w, rfl⟩
        let U₂ : Finset W := U.preimage Sum.inr Sum.inr_injective.injOn
        have hmap : U₂.map Function.Embedding.inr = U := by
          ext z; simp only [U₂, Finset.mem_map, Finset.mem_preimage, Function.Embedding.inr_apply]
          exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz ↦
            let ⟨w, hw⟩ := hsub z hz; ⟨w, hw ▸ hz, hw⟩⟩
        refine ⟨U₂, ⟨?_, ⟨w₀, by simp [U₂, hx]⟩⟩, hmap⟩
        have hcl' : (G ⊕g H).IsClique
            ((U₂.map (_root_.SimpleGraph.Embedding.sumInr (G := G) (H := H)).toEmbedding :
              Finset (V ⊕ W)) : Set (V ⊕ W)) := by
          change (G ⊕g H).IsClique
            ((U₂.map Function.Embedding.inr : Finset (V ⊕ W)) : Set (V ⊕ W))
          rwa [hmap]
        exact (Embedding.isClique_coe_map_iff
          (_root_.SimpleGraph.Embedding.sumInr (G := G) (H := H)) U₂).mp hcl'
    · rintro (⟨U₁, ⟨hcl, hne⟩, rfl⟩ | ⟨U₂, ⟨hcl, hne⟩, rfl⟩)
      · exact ⟨(Embedding.isClique_coe_map_iff
          (_root_.SimpleGraph.Embedding.sumInl (G := G) (H := H)) U₁).mpr hcl, hne.map⟩
      · exact ⟨(Embedding.isClique_coe_map_iff
          (_root_.SimpleGraph.Embedding.sumInr (G := G) (H := H)) U₂).mpr hcl, hne.map⟩
  rw [cliquePolynomial_eq_one_add_sum_nonempty (G ⊕g H),
    cliquePolynomial_eq_one_add_sum_nonempty G,
    cliquePolynomial_eq_one_add_sum_nonempty H, hunion, Finset.sum_union hdisj,
    Finset.sum_map, Finset.sum_map]
  simp only [eL, eR, Function.Embedding.coeFn_mk, Finset.card_map]
  ring

/-- For `k ≥ 1`, clique counts add across a disjoint union `G ⊕g H`. -/
theorem cliqueCount_sum_of_pos [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    {k : ℕ} (hk : 0 < k) : cliqueCount (G ⊕g H) k = cliqueCount G k + cliqueCount H k := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) (cliquePolynomial_sum G H)
  simp only [coeff_cliquePolynomial, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_one, hk.ne', ↓reduceIte, sub_zero] at h
  exact_mod_cast h

end BasicIdentities

/-! ### 3. Deletion–Neighborhood Recurrence and Clique-Pasting Inclusion–Exclusion -/

section DeletionAndPasting

variable {V : Type*}

/-- The clique polynomial of an induced subgraph `G.induce S` equals the sum of `X ^ U.card` over
cliques `U` of `G` contained in `S`. -/
theorem cliquePolynomial_induce_eq_sum_filter_subset [Fintype V] (G : SimpleGraph V)
    (S : Set V) [Fintype S] [DecidablePred fun U : Finset V ↦ (U : Set V) ⊆ S] :
    cliquePolynomial (G.induce S) =
      ∑ U ∈ (cliqueFinsets G).filter (fun U : Finset V ↦ (U : Set V) ⊆ S),
        Polynomial.X ^ U.card := by
  classical
  let emb : Finset S ↪ Finset V :=
    ⟨Finset.map (Function.Embedding.subtype (· ∈ S)),
      Finset.map_injective (Function.Embedding.subtype (· ∈ S))⟩
  have hmap : (cliqueFinsets (G.induce S)).map emb =
      (cliqueFinsets G).filter (fun U : Finset V ↦ (U : Set V) ⊆ S) := by
    ext U
    simp only [Finset.mem_map, mem_cliqueFinsets, Finset.mem_filter, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨T, hT, rfl⟩
      rw [isClique_induce_iff] at hT
      refine ⟨by simpa [Finset.coe_map] using hT, fun x hx ↦ ?_⟩
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact y.2
    · rintro ⟨hU, hsub⟩
      refine ⟨U.subtype (· ∈ S), ?_, ?_⟩
      · rw [isClique_induce_iff]
        have himg : Subtype.val '' ((U.subtype (· ∈ S) : Finset S) : Set S) = (U : Set V) := by
          ext x
          simp only [Set.mem_image, Subtype.exists, Finset.mem_coe, Finset.mem_subtype,
            exists_and_left, exists_prop, exists_eq_right_right, and_iff_left_iff_imp]
          exact fun hx ↦ hsub hx
        rwa [himg]
      · rw [Finset.subtype_map]
        exact Finset.filter_eq_self.mpr fun x hx ↦ hsub hx
  rw [← hmap, Finset.sum_map, cliquePolynomial_def]
  exact Finset.sum_congr rfl fun T _ ↦ by simp [emb]

/-- **Vertex-Deletion Recurrence**: for any vertex `v` of a finite graph `G`, partitioning cliques
by whether they omit or contain `v` yields
$C(G, x) = C(G - v, x) + x \cdot C(G[N(v)], x)$. -/
theorem cliquePolynomial_eq_induce_compl_add_X_mul_neighborSet [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype ↑({v}ᶜ : Set V)] [Fintype ↑(G.neighborSet v)] :
    cliquePolynomial G =
      cliquePolynomial (G.induce {v}ᶜ) +
        Polynomial.X * cliquePolynomial (G.induce (G.neighborSet v)) := by
  classical
  rw [cliquePolynomial_def,
    ← Finset.sum_filter_add_sum_filter_not (cliqueFinsets G) (fun U ↦ v ∉ U)]
  simp only [not_not]
  congr 1
  · rw [cliquePolynomial_induce_eq_sum_filter_subset]
    have hfilt : (cliqueFinsets G).filter (fun U ↦ v ∉ U) =
        (cliqueFinsets G).filter (fun U : Finset V ↦ (U : Set V) ⊆ ({v}ᶜ : Set V)) := by
      ext U; simp [Set.subset_compl_singleton_iff]
    rw [hfilt]
  · rw [cliquePolynomial_induce_eq_sum_filter_subset, Finset.mul_sum]
    refine (Finset.sum_bij (fun W _ ↦ insert v W) ?_ ?_ ?_ ?_).symm
    · intro W hW
      obtain ⟨hcl, hsub⟩ := Finset.mem_filter.mp hW
      rw [mem_cliqueFinsets] at hcl
      refine Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self v W⟩
      rw [mem_cliqueFinsets, Finset.coe_insert]
      exact hcl.insert fun w hw _ ↦ hsub hw
    · intro W₁ hW₁ W₂ hW₂ heq
      have hv₁ : v ∉ W₁ := fun hv ↦ G.loopless.irrefl v ((Finset.mem_filter.mp hW₁).2 hv)
      have hv₂ : v ∉ W₂ := fun hv ↦ G.loopless.irrefl v ((Finset.mem_filter.mp hW₂).2 hv)
      have herase := congrArg (fun S : Finset V ↦ S.erase v) heq
      simpa [Finset.erase_insert hv₁, Finset.erase_insert hv₂] using herase
    · intro U hU
      obtain ⟨hcl, hv⟩ := Finset.mem_filter.mp hU
      rw [mem_cliqueFinsets] at hcl
      refine ⟨U.erase v, Finset.mem_filter.mpr ⟨?_, ?_⟩, Finset.insert_erase hv⟩
      · rw [mem_cliqueFinsets]
        exact hcl.subset (by simp)
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_erase] at hw
        exact hcl hv hw.2 hw.1.symm
    · intro W hW
      have hv : v ∉ W := fun hv ↦ G.loopless.irrefl v ((Finset.mem_filter.mp hW).2 hv)
      rw [Finset.card_insert_of_notMem hv, pow_succ']

/-- Clique-count form of the vertex-deletion recurrence. -/
theorem cliqueCount_succ_eq_induce_compl_add_neighborSet [Fintype V]
    (G : SimpleGraph V) (v : V) (k : ℕ) [Fintype ↑({v}ᶜ : Set V)] [Fintype ↑(G.neighborSet v)] :
    cliqueCount G (k + 1) =
      cliqueCount (G.induce {v}ᶜ) (k + 1) + cliqueCount (G.induce (G.neighborSet v)) k := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff (k + 1))
    (cliquePolynomial_eq_induce_compl_add_X_mul_neighborSet G v)
  simp only [coeff_cliquePolynomial, Polynomial.coeff_add, Polynomial.coeff_X_mul] at h
  exact_mod_cast h

/-- `IsCliquePasting G V₁ V₂ S` states that `G` is covered by vertex subsets `V₁` and `V₂` whose
intersection `S = V₁ ∩ V₂` is a clique in `G`, and every edge of `G` has both endpoints in `V₁` or
both endpoints in `V₂` (equivalently, no edge crosses between `V₁ \ S` and `V₂ \ S`). -/
@[expose] def IsCliquePasting (G : SimpleGraph V) (V₁ V₂ S : Set V) : Prop :=
  V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = S ∧ G.IsClique S ∧
    ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂)

lemma isCliquePasting_def (G : SimpleGraph V) (V₁ V₂ S : Set V) :
    IsCliquePasting G V₁ V₂ S =
      (V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = S ∧ G.IsClique S ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂)) := rfl

@[grind =]
lemma isCliquePasting_iff (G : SimpleGraph V) (V₁ V₂ S : Set V) :
    IsCliquePasting G V₁ V₂ S ↔
      V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = S ∧ G.IsClique S ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂) := Iff.rfl

/-- Symmetry of `PaperLib.SimpleGraph.IsCliquePasting` in the two covering parts `V₁` and `V₂`. -/
theorem IsCliquePasting.symm {G : SimpleGraph V} {V₁ V₂ S : Set V}
    (h : IsCliquePasting G V₁ V₂ S) : IsCliquePasting G V₂ V₁ S :=
  ⟨by rw [Set.union_comm, h.1], by rw [Set.inter_comm, h.2.1], h.2.2.1,
    fun _ _ hadj ↦ (h.2.2.2 hadj).symm⟩

/-- Under `IsCliquePasting G V₁ V₂ S`, a vertex outside `V₂` cannot be adjacent to a vertex
outside `V₁`. -/
theorem IsCliquePasting.not_adj_of_notMem {G : SimpleGraph V} {V₁ V₂ S : Set V}
    (h : IsCliquePasting G V₁ V₂ S) {u v : V} (hu : u ∉ V₂) (hv : v ∉ V₁) :
    ¬ G.Adj u v := fun hadj ↦ by
  rcases h.2.2.2 hadj with ⟨_, hv₁⟩ | ⟨hu₂, _⟩
  · exact hv hv₁
  · exact hu hu₂

/-- Under `IsCliquePasting G V₁ V₂ S`, there are no edges between `V₁ \ S` and `V₂ \ S`. -/
theorem IsCliquePasting.not_adj_of_mem_sdiff {G : SimpleGraph V} {V₁ V₂ S : Set V}
    (h : IsCliquePasting G V₁ V₂ S) {u v : V} (hu : u ∈ V₁ \ S) (hv : v ∈ V₂ \ S) :
    ¬ G.Adj u v := by
  refine h.not_adj_of_notMem (fun hu₂ ↦ hu.2 ?_) (fun hv₁ ↦ hv.2 ?_)
  · rw [← h.2.1]; exact ⟨hu.1, hu₂⟩
  · rw [← h.2.1]; exact ⟨hv₁, hv.1⟩

/-- Every clique of `G` in a clique pasting `IsCliquePasting G V₁ V₂ S` is contained entirely in
`V₁` or entirely in `V₂`. -/
theorem IsCliquePasting.subset_or_subset_of_isClique {G : SimpleGraph V} {V₁ V₂ S T : Set V}
    (h : IsCliquePasting G V₁ V₂ S) (hT : G.IsClique T) : T ⊆ V₁ ∨ T ⊆ V₂ := by
  by_contra hnot
  rw [not_or, Set.not_subset, Set.not_subset] at hnot
  obtain ⟨⟨u, huT, hu₁⟩, ⟨v, hvT, hv₂⟩⟩ := hnot
  have huv : v ≠ u := fun hvu ↦ by
    subst hvu
    have hmem : v ∈ V₁ ∪ V₂ := h.1.symm ▸ Set.mem_univ v
    exact hmem.elim hu₁ hv₂
  exact h.not_adj_of_notMem hv₂ hu₁ (hT hvT huT huv)

/-- A vertex set is contained in both `V₁` and `V₂` if and only if it is contained in `S`. -/
theorem IsCliquePasting.subset_and_subset_iff_subset {G : SimpleGraph V} {V₁ V₂ S T : Set V}
    (h : IsCliquePasting G V₁ V₂ S) : T ⊆ V₁ ∧ T ⊆ V₂ ↔ T ⊆ S := by
  rw [← Set.subset_inter_iff, h.2.1]

/-- Every subset of the separator `S` in `IsCliquePasting G V₁ V₂ S` is a clique in `G`. -/
theorem IsCliquePasting.isClique_of_subset {G : SimpleGraph V} {V₁ V₂ S T : Set V}
    (h : IsCliquePasting G V₁ V₂ S) (hTS : T ⊆ S) : G.IsClique T :=
  h.2.2.1.subset hTS

/-- **Internal Clique-Pasting Theorem**: if `G` is obtained by pasting induced subgraphs on `V₁`
and `V₂` along a common clique `S`, then
$C(G, x) = C(G[V_1], x) + C(G[V_2], x) - (x + 1)^{|S|}$. -/
theorem IsCliquePasting.cliquePolynomial_eq [Fintype V] {G : SimpleGraph V}
    {V₁ V₂ S : Set V} [Fintype V₁] [Fintype V₂] (h : IsCliquePasting G V₁ V₂ S) :
    cliquePolynomial G =
      cliquePolynomial (G.induce V₁) + cliquePolynomial (G.induce V₂) -
        (Polynomial.X + 1) ^ S.ncard := by
  classical
  let F₁ : Finset (Finset V) := (cliqueFinsets G).filter fun U : Finset V ↦ (U : Set V) ⊆ V₁
  let F₂ : Finset (Finset V) := (cliqueFinsets G).filter fun U : Finset V ↦ (U : Set V) ⊆ V₂
  let FS : Finset (Finset V) := (cliqueFinsets G).filter fun U : Finset V ↦ (U : Set V) ⊆ S
  have hunion : F₁ ∪ F₂ = cliqueFinsets G := by
    ext U
    simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter, mem_cliqueFinsets]
    exact ⟨fun hU ↦ hU.elim And.left And.left,
      fun hU ↦ (h.subset_or_subset_of_isClique hU).imp (And.intro hU) (And.intro hU)⟩
  have hinter : F₁ ∩ F₂ = FS := by
    ext U
    simp only [F₁, F₂, FS, Finset.mem_inter, Finset.mem_filter]
    rw [and_and_and_comm, and_self, h.subset_and_subset_iff_subset]
  have hsum := Finset.sum_union_inter (s₁ := F₁) (s₂ := F₂)
    (f := fun U : Finset V ↦ (Polynomial.X : Polynomial ℤ) ^ U.card)
  rw [hunion, hinter, ← cliquePolynomial_def] at hsum
  have hS_poly : ∑ U ∈ FS, (Polynomial.X : Polynomial ℤ) ^ U.card =
      (Polynomial.X + 1) ^ S.ncard := by
    have : Fintype S := Fintype.ofFinite S
    dsimp only [FS]
    rw [← cliquePolynomial_induce_eq_sum_filter_subset G S,
      induce_eq_top.mpr h.2.2.1, cliquePolynomial_top,
      Set.ncard_eq_toFinset_card', Set.toFinset_card]
  dsimp only [F₁, F₂] at hsum
  rw [← cliquePolynomial_induce_eq_sum_filter_subset G V₁,
    ← cliquePolynomial_induce_eq_sum_filter_subset G V₂, hS_poly] at hsum
  exact eq_sub_of_add_eq hsum

/-- Gluing two simple graphs `A` and `B` along an isomorphism `φ : A.induce S₁ ≃g B.induce S₂`
where `S₁` is a clique of `A` yields an internal clique pasting of `glue φ`. -/
theorem isCliquePasting_glue {V₁ V₂ : Type*} {A : SimpleGraph V₁} {B : SimpleGraph V₂}
    {S₁ : Set V₁} {S₂ : Set V₂} (hS₁ : A.IsClique S₁) (φ : A.induce S₁ ≃g B.induce S₂) :
    IsCliquePasting (glue φ) (Set.range (gluingInl φ)) (Set.range (gluingInr φ))
      (gluingInl φ '' S₁) := by
  refine ⟨range_gluingInl_union_range_gluingInr φ, range_gluingInl_inter_range_gluingInr φ,
    ?_, ?_⟩
  · rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ hne
    exact (glue_adj_inl_inl φ a₁ a₂).mpr (hS₁ ha₁ ha₂ fun h ↦ hne (congrArg (gluingInl φ) h))
  · intro u v hadj
    rcases (glue_adj_def φ u v).mp hadj with ⟨a₁, a₂, h₁, h₂, _⟩ | ⟨b₁, b₂, h₁, h₂, _⟩
    · exact Or.inl ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩⟩
    · exact Or.inr ⟨⟨b₁, h₁⟩, ⟨b₂, h₂⟩⟩

/-- **External Clique-Gluing Formula**: when `A` and `B` are glued along an isomorphism
`φ : A.induce S₁ ≃g B.induce S₂` of induced clique subgraphs (`A.IsClique S₁`),
`cliquePolynomial (glue φ) = cliquePolynomial A + cliquePolynomial B - (X + 1) ^ S₁.ncard`. -/
theorem cliquePolynomial_glue {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {A : SimpleGraph V₁} {B : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
    (hS₁ : A.IsClique S₁) (φ : A.induce S₁ ≃g B.induce S₂) [Fintype (GluingVertex φ)] :
    cliquePolynomial (glue φ) =
      cliquePolynomial A + cliquePolynomial B - (Polynomial.X + 1) ^ S₁.ncard := by
  classical
  have hpast := isCliquePasting_glue hS₁ φ
  rw [hpast.cliquePolynomial_eq]
  have hrangeL : Set.range (gluingInl φ) = Set.range (gluingInlEmb φ) :=
    congrArg Set.range (funext fun a ↦ (gluingInlEmb_apply φ a).symm)
  have hrangeR : Set.range (gluingInr φ) = Set.range (gluingInrEmb φ) :=
    congrArg Set.range (funext fun b ↦ (gluingInrEmb_apply φ b).symm)
  have hA : cliquePolynomial ((glue φ).induce (Set.range (gluingInl φ))) =
      cliquePolynomial A := by
    let eEq : (glue φ).induce (Set.range (gluingInl φ)) ≃g
        (glue φ).induce (Set.range (gluingInlEmb φ)) :=
      { toFun := fun x ↦ ⟨x.1, by rw [← hrangeL]; exact x.2⟩
        invFun := fun x ↦ ⟨x.1, by rw [hrangeL]; exact x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact Iso.cliquePolynomial_eq (eEq.trans (gluingInlEmb φ).isoInduceRange.symm)
  have hB : cliquePolynomial ((glue φ).induce (Set.range (gluingInr φ))) =
      cliquePolynomial B := by
    let eEq : (glue φ).induce (Set.range (gluingInr φ)) ≃g
        (glue φ).induce (Set.range (gluingInrEmb φ)) :=
      { toFun := fun x ↦ ⟨x.1, by rw [← hrangeR]; exact x.2⟩
        invFun := fun x ↦ ⟨x.1, by rw [hrangeR]; exact x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    exact Iso.cliquePolynomial_eq (eEq.trans (gluingInrEmb φ).isoInduceRange.symm)
  rw [hA, hB, Set.ncard_image_of_injective S₁ (gluingInl_injective φ)]

end DeletionAndPasting

/-! ### 4. Concrete Benchmarks -/

section Benchmarks

/-- The clique polynomial of $K_3$ is $1 + 3X + 3X^2 + X^3$. -/
theorem cliquePolynomial_top_fin_three :
    cliquePolynomial (⊤ : SimpleGraph (Fin 3)) =
      1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [cliquePolynomial_top, Fintype.card_fin]; ring

/-- The clique polynomial of $K_2 \sqcup K_1$ is $1 + 3X + X^2$. -/
theorem cliquePolynomial_k2_sum_k1 :
    cliquePolynomial ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))) =
      1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [cliquePolynomial_sum, cliquePolynomial_top, cliquePolynomial_top, Fintype.card_fin,
    Fintype.card_fin]
  ring

/-- The diamond graph $K_4 - e$ on `Fin 4` is the clique pasting of triangles `{0, 1, 2}` and
`{1, 2, 3}` along their shared edge `{1, 2}`. -/
theorem isCliquePasting_top_sdiff_edge_fin_four :
    IsCliquePasting ((⊤ : SimpleGraph (Fin 4)) \ edge 0 3)
      ({0, 1, 2} : Set (Fin 4)) ({1, 2, 3} : Set (Fin 4)) ({1, 2} : Set (Fin 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; fin_cases x <;> simp
  · ext x; fin_cases x <;> simp
  · intro u hu v hv hne
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp_all [edge_adj]
  · intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [edge_adj]

/-- Evaluating the clique polynomial of the diamond graph $K_4 - e$ via
`IsCliquePasting.cliquePolynomial_eq` gives $1 + 4X + 5X^2 + 2X^3$. -/
theorem cliquePolynomial_top_sdiff_edge_fin_four :
    cliquePolynomial ((⊤ : SimpleGraph (Fin 4)) \ edge 0 3) =
      1 + 4 * Polynomial.X + 5 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 := by
  let G : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)) \ edge 0 3
  let V₁ : Set (Fin 4) := {0, 1, 2}
  let V₂ : Set (Fin 4) := {1, 2, 3}
  let S : Set (Fin 4) := {1, 2}
  have hpast : IsCliquePasting G V₁ V₂ S := isCliquePasting_top_sdiff_edge_fin_four
  rw [show ((⊤ : SimpleGraph (Fin 4)) \ edge 0 3) = G from rfl, hpast.cliquePolynomial_eq]
  have hcl₁ : G.IsClique V₁ := by
    intro u hu v hv hne
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all [G, V₁, edge_adj]
  have hcl₂ : G.IsClique V₂ := by
    intro u hu v hv hne
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all [G, V₂, edge_adj]
  have hcard₁ : Fintype.card V₁ = 3 := by decide
  have hcard₂ : Fintype.card V₂ = 3 := by decide
  have hcardS : S.ncard = 2 := by
    rw [show S = ↑({1, 2} : Finset (Fin 4)) by ext x; simp [S], Set.ncard_coe_finset]
    decide
  rw [induce_eq_top.mpr hcl₁, induce_eq_top.mpr hcl₂, cliquePolynomial_top, cliquePolynomial_top,
    hcard₁, hcard₂, hcardS]
  ring

/-- On the complete graph $K_4$, the cover `{0, 1, 2}`, `{1, 2, 3}` with intersection `{1, 2}`
fails `IsCliquePasting` because the edge `0–3` crosses outside `{1, 2}`. -/
theorem not_isCliquePasting_top_fin_four :
    ¬ IsCliquePasting (⊤ : SimpleGraph (Fin 4))
      ({0, 1, 2} : Set (Fin 4)) ({1, 2, 3} : Set (Fin 4)) ({1, 2} : Set (Fin 4)) := fun h ↦
  h.not_adj_of_notMem (u := 0) (v := 3) (by simp) (by simp) (by decide)

end Benchmarks

end PaperLib.SimpleGraph
