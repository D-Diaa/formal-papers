module

public import PaperLib.Combinatorics.Enumerative.MaxPartProduct
public import PaperLib.Combinatorics.ExtremalGraphTheory.MaximalIndepCount
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import PaperLib.Combinatorics.StructuralDecomposition.SplitFactorGraph.CycleBound
public import PaperLib.Order.UpperLower.Antichain

/-!
# Moon--Moser Maximal-Set Bounds and Poset Comparability Chains

This module establishes the Moon--Moser upper bound on the number of maximal independent sets
(and maximal cliques) of a finite simple graph, the exponential bound
`⌊3 ^ (n / 3)⌋`, and the translation via comparability and incomparability graphs to maximal
chains of finite partial orders:

1. **Maximal cliques and complement duality**: For `SimpleGraph.maximalCliquesFinset` (from
   `PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree`), maximal cliques match
   `Gᶜ.maximalIndepFinsets`, giving `G.maximalCliquesFinset.card = Gᶜ.misCount` via
   `SimpleGraph.isMaximalClique_compl`.
2. **Closed-neighborhood branching and Moon--Moser product bound**: Every maximal independent set
   intersects `G.closedNeighborFinset v`, yielding
   `SimpleGraph.misCount_le_sum_closedNeighborFinset`. Strong induction on vertex cardinality
   picking a minimum-degree vertex then proves
   `SimpleGraph.misCount ≤ Combinatorics.maxPartProduct (Nat.card V)` (plus a `Fintype.card V`
   form).
3. **Exponential floor bound**: Using the mod-`3` formulas for `Combinatorics.maxPartProduct` and
   `4 ^ 3 ≤ 3 ^ 4`, `2 ^ 3 ≤ 3 ^ 2`, we prove
   `Combinatorics.maxPartProduct n ≤ Nat.floor ((3 : ℝ) ^ ((n : ℝ) / 3))`, giving the Moon--Moser
   bound `⌊3 ^ (|V| / 3)⌋` for both maximal independent sets and maximal cliques.
4. **Poset comparability graphs and maximal chains**: Using `Order.comparabilityGraph` from
   `PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation`, `Order.incomparabilityGraph`
   (matching `SimpleGraph.incomparabilityGraph (· ≤ ·)`) relates chains to cliques and independent
   sets, and maximal chains to maximal cliques and maximal independent sets. The finsets
   `Order.chainFinsets` and `Order.maximalChainFinsets` inherit comparability-graph invariance and
   the Moon--Moser upper bounds `maxPartProduct (Nat.card P)` and `⌊3 ^ (Nat.card P / 3)⌋`.
5. **Sharpness and benchmark witnesses**: `K_3` attains `misCount = 3 = maxPartProduct 3`,
   finite linear orders (such as `Fin 3`) have a unique maximal chain, and `Fin 2` vs
   `Order.Antichain.DiscreteTwo` witness the separation `(4 vs 3)` for `chainFinsets` and
   `(1 vs 2)` for `maximalChainFinsets`.

## Main declarations

* `SimpleGraph.maximalCliquesFinset_eq_maximalIndepFinsets_compl`,
  `SimpleGraph.card_maximalCliquesFinset_eq_misCount_compl`,
  `SimpleGraph.card_maximalCliquesFinset_congr`.
* `SimpleGraph.misCount_le_sum_closedNeighborFinset`,
  `SimpleGraph.misCount_le_maxPartProduct_of_fintype`,
  `SimpleGraph.misCount_le_maxPartProduct`.
* `Combinatorics.maxPartProduct_le_three_rpow`,
  `Combinatorics.maxPartProduct_le_floor_three_pow`.
* `SimpleGraph.misCount_le_floor_three_pow`,
  `SimpleGraph.misCount_le_floor_three_pow_of_fintype`,
  `SimpleGraph.card_maximalCliquesFinset_le_maxPartProduct`,
  `SimpleGraph.card_maximalCliquesFinset_le_floor_three_pow`,
  `SimpleGraph.moonMoser_sharpness_top_fin_three`.
* `Order.comparabilityGraphIso`,
  `Order.incomparabilityGraph`, `Order.incomparabilityGraph_def`,
  `Order.incomparabilityGraph_eq`, `Order.incomparabilityGraph_adj`,
  `Order.isClique_comparabilityGraph_iff`, `Order.isIndepSet_incomparabilityGraph_iff`,
  `Order.isMaxChain_iff_maximal_isClique_comparabilityGraph`,
  `Order.isMaxChain_iff_maximal_isIndepSet_incomparabilityGraph`.
* `Order.chainFinsets`, `Order.chainFinsets_def`, `Order.mem_chainFinsets_iff`,
  `Order.card_chainFinsets_le_two_pow`, `Order.maximalChainFinsets`,
  `Order.maximalChainFinsets_def`, `Order.mem_maximalChainFinsets_iff`,
  `Order.maximalChainFinsets_subset_chainFinsets`,
  `Order.maximalChainFinsets_eq_maximalCliquesFinset`,
  `Order.card_maximalChainFinsets_eq_misCount_incomparabilityGraph`,
  `Order.card_maximalChainFinsets_congr_comparabilityGraph`,
  `Order.card_maximalChainFinsets_congr`,
  `Order.card_maximalChainFinsets_le_maxPartProduct`,
  `Order.card_maximalChainFinsets_le_floor_three_pow`,
  `Order.chainFinsets_of_linearOrder`, `Order.card_chainFinsets_of_linearOrder`,
  `Order.maximalChainFinsets_of_linearOrder`, `Order.card_maximalChainFinsets_of_linearOrder`,
  `Order.card_maximalChainFinsets_fin_three`, `Order.chainFinsets_vs_discreteTwo_witness`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Maximal Cliques Complement Duality -/

section MaximalCliques

variable {V W : Type*}

/-- The maximal cliques of `G` coincide with the maximal independent sets of `Gᶜ`. -/
theorem maximalCliquesFinset_eq_maximalIndepFinsets_compl [Fintype V] (G : SimpleGraph V) :
    G.maximalCliquesFinset = Gᶜ.maximalIndepFinsets := by
  ext S
  rw [mem_maximalCliquesFinset_iff, mem_maximalIndepFinsets_iff,
    ← Gᶜ.isMaximalClique_compl S, compl_compl]

/-- The number of maximal cliques of `G` equals the maximal independent set count of `Gᶜ`. -/
theorem card_maximalCliquesFinset_eq_misCount_compl [Fintype V] (G : SimpleGraph V) :
    G.maximalCliquesFinset.card = Gᶜ.misCount := by
  rw [maximalCliquesFinset_eq_maximalIndepFinsets_compl, misCount_def]

/-- Isomorphic finite graphs have the same number of maximal cliques. -/
theorem card_maximalCliquesFinset_congr [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.maximalCliquesFinset.card = H.maximalCliquesFinset.card := by
  rw [← e.maximalCliquesFinset_map, Finset.card_map]

end MaximalCliques

/-! ### 2. Closed-Neighborhood Branching and Moon--Moser Product Bound -/

section MoonMoserProduct

variable {V : Type*}

private lemma exists_adj_of_maximal_isIndepSet_notMem {G : SimpleGraph V}
    {S : Finset V} (hS : Maximal G.IsIndepSet (S : Set V)) {v : V} (hv : v ∉ S) :
    ∃ u ∈ S, G.Adj u v := by
  by_contra hno
  push Not at hno
  have hins : G.IsIndepSet (insert v (S : Set V)) := by
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact (hab rfl).elim
    · exact fun hvb ↦ hno b hb hvb.symm
    · exact hno a ha
    · exact hS.1 ha hb hab
  exact hv (hS.le_of_ge hins (Set.subset_insert v _) (Set.mem_insert v _))

/-- Neighborhood branching inequality: for any vertex `v` in a finite graph `G`,
`G.misCount ≤ ∑ u ∈ G.closedNeighborFinset v, (G.induce (G.closedNeighborSet u)ᶜ).misCount`. -/
theorem misCount_le_sum_closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    G.misCount ≤
      ∑ u ∈ G.closedNeighborFinset v, (G.induce (G.closedNeighborSet u)ᶜ).misCount := by
  classical
  have hsub : G.maximalIndepFinsets ⊆
      (G.closedNeighborFinset v).biUnion fun u ↦ G.maximalIndepFinsets.filter fun S ↦ u ∈ S := by
    intro S hS
    have hmax : Maximal G.IsIndepSet (S : Set V) := (G.mem_maximalIndepFinsets_iff S).mp hS
    by_cases hv : v ∈ S
    · exact Finset.mem_biUnion.mpr
        ⟨v, G.self_mem_closedNeighborFinset v, Finset.mem_filter.mpr ⟨hS, hv⟩⟩
    · obtain ⟨u, huS, huv⟩ := exists_adj_of_maximal_isIndepSet_notMem hmax hv
      refine Finset.mem_biUnion.mpr ⟨u, ?_, Finset.mem_filter.mpr ⟨hS, huS⟩⟩
      exact (G.mem_closedNeighborFinset v u).mpr (Or.inr huv.symm)
  calc
    G.misCount = G.maximalIndepFinsets.card := G.misCount_def
    _ ≤ ((G.closedNeighborFinset v).biUnion
          fun u ↦ G.maximalIndepFinsets.filter fun S ↦ u ∈ S).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ G.closedNeighborFinset v,
          (G.maximalIndepFinsets.filter fun S ↦ u ∈ S).card := Finset.card_biUnion_le
    _ = ∑ u ∈ G.closedNeighborFinset v,
          (G.induce (G.closedNeighborSet u)ᶜ).misCount :=
      Finset.sum_congr rfl fun u _ ↦ G.card_filter_mem_maximalIndepFinsets u

private lemma misCount_le_maxPartProduct_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V), G.misCount ≤ Combinatorics.maxPartProduct n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard G
    classical
    rcases isEmpty_or_nonempty V with hEmpty | hNonempty
    · have hn0 : n = 0 := by rw [← hcard, Fintype.card_eq_zero]
      subst hn0
      rw [G.misCount_of_isEmpty, Combinatorics.maxPartProduct_zero]
    · obtain ⟨v, _, hvmin⟩ :=
        (Finset.univ : Finset V).exists_min_image (fun u : V ↦ G.degree u) Finset.univ_nonempty
      have hcard_cl : ∀ u : V,
          Fintype.card ((G.closedNeighborSet u)ᶜ : Set V) = n - (G.degree u + 1) := by
        intro u
        rw [Fintype.card_of_subtype (s := Finset.univ \ G.closedNeighborFinset u)
            (fun x ↦ by simp [G.mem_closedNeighborFinset u x]),
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard,
          G.card_closedNeighborFinset u]
      have hv_pos : 1 ≤ G.degree v + 1 := Nat.succ_pos _
      have hv_le : G.degree v + 1 ≤ n := by
        rw [← hcard, ← G.card_closedNeighborFinset v]
        exact Finset.card_le_univ _
      have hterm : ∀ u ∈ G.closedNeighborFinset v,
          (G.induce (G.closedNeighborSet u)ᶜ).misCount ≤
            Combinatorics.maxPartProduct (n - (G.degree v + 1)) := by
        intro u _
        have hu_pos : 1 ≤ G.degree u + 1 := Nat.succ_pos _
        have hsub_lt : n - (G.degree u + 1) < n := by
          have hn_pos : 0 < n := by omega
          omega
        have hih := ih (n - (G.degree u + 1)) hsub_lt (hcard_cl u)
          (G.induce (G.closedNeighborSet u)ᶜ)
        have hle_deg : G.degree v ≤ G.degree u := hvmin u (Finset.mem_univ u)
        exact hih.trans (Combinatorics.maxPartProduct_mono (by omega))
      calc
        G.misCount ≤ ∑ u ∈ G.closedNeighborFinset v,
            (G.induce (G.closedNeighborSet u)ᶜ).misCount :=
          G.misCount_le_sum_closedNeighborFinset v
        _ ≤ ∑ _u ∈ G.closedNeighborFinset v,
            Combinatorics.maxPartProduct (n - (G.degree v + 1)) :=
          Finset.sum_le_sum hterm
        _ = (G.degree v + 1) * Combinatorics.maxPartProduct (n - (G.degree v + 1)) := by
          rw [Finset.sum_const, smul_eq_mul, G.card_closedNeighborFinset v]
        _ ≤ Combinatorics.maxPartProduct (G.degree v + 1) *
            Combinatorics.maxPartProduct (n - (G.degree v + 1)) :=
          Nat.mul_le_mul_right _ (Combinatorics.le_maxPartProduct (G.degree v + 1))
        _ ≤ Combinatorics.maxPartProduct ((G.degree v + 1) + (n - (G.degree v + 1))) :=
          Combinatorics.maxPartProduct_mul_le _ _
        _ = Combinatorics.maxPartProduct n := by
          rw [Nat.add_sub_of_le hv_le]

/-- **Moon--Moser theorem (`Fintype.card` form)**: every finite simple graph on `V` has at most
`Combinatorics.maxPartProduct (Fintype.card V)` inclusion-maximal independent sets. -/
theorem misCount_le_maxPartProduct_of_fintype {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.misCount ≤ Combinatorics.maxPartProduct (Fintype.card V) :=
  misCount_le_maxPartProduct_aux (Fintype.card V) rfl G

/-- **Moon--Moser theorem**: every finite simple graph on `V` has at most
`Combinatorics.maxPartProduct (Nat.card V)` inclusion-maximal independent sets. -/
theorem misCount_le_maxPartProduct {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.misCount ≤ Combinatorics.maxPartProduct (Nat.card V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact G.misCount_le_maxPartProduct_of_fintype

end MoonMoserProduct

end SimpleGraph

/-! ### 3. Exponential Floor Upper Bound for `maxPartProduct` -/

namespace Combinatorics

private lemma four_le_three_rpow_four_div_three :
    (4 : ℝ) ≤ (3 : ℝ) ^ ((4 : ℝ) / 3) := by
  have hpow : ((4 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) ≤ ((3 : ℝ) ^ 4) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by norm_num : (4 : ℝ) ^ 3 ≤ (3 : ℝ) ^ 4) (by norm_num)
  have hlhs : ((4 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrhs : ((3 : ℝ) ^ 4) ^ ((1 : ℝ) / 3) = (3 : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

private lemma two_le_three_rpow_two_div_three :
    (2 : ℝ) ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) := by
  have hpow : ((2 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) ≤ ((3 : ℝ) ^ 2) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by norm_num : (2 : ℝ) ^ 3 ≤ (3 : ℝ) ^ 2) (by norm_num)
  have hlhs : ((2 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrhs : ((3 : ℝ) ^ 2) ^ ((1 : ℝ) / 3) = (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

/-- Real exponential upper bound `maxPartProduct n ≤ 3 ^ (n / 3)` for all `n : ℕ`. -/
theorem maxPartProduct_le_three_rpow (n : ℕ) :
    (maxPartProduct n : ℝ) ≤ (3 : ℝ) ^ ((n : ℝ) / 3) := by
  by_cases hn : n ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · simp [maxPartProduct_zero]
    · simp only [maxPartProduct_one, Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by positivity)
  · have hn2 : 2 ≤ n := by omega
    have hmod3 := Nat.mod_lt n (by decide : 0 < 3)
    rcases hrem : n % 3 with _ | _ | _
    · have hk : n = 3 * (n / 3) := by omega
      conv_lhs => rw [hk, maxPartProduct_three_mul]
      conv_rhs => rw [hk]
      push_cast
      rw [show (3 : ℝ) * ((n / 3 : ℕ) : ℝ) / 3 = ((n / 3 : ℕ) : ℝ) by ring, Real.rpow_natCast]
    · have hk : n = 3 * ((n - 4) / 3) + 4 := by omega
      conv_lhs => rw [hk, maxPartProduct_three_mul_add_four]
      conv_rhs => rw [hk]
      push_cast
      rw [show (3 * ((n - 4) / 3 : ℕ) + (4 : ℝ)) / 3 =
            (((n - 4) / 3 : ℕ) : ℝ) + (4 : ℝ) / 3 by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_left four_le_three_rpow_four_div_three
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
    · have hk : n = 3 * ((n - 2) / 3) + 2 := by omega
      conv_lhs => rw [hk, maxPartProduct_three_mul_add_two]
      conv_rhs => rw [hk]
      push_cast
      rw [show (3 * ((n - 2) / 3 : ℕ) + (2 : ℝ)) / 3 =
            (((n - 2) / 3 : ℕ) : ℝ) + (2 : ℝ) / 3 by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_left two_le_three_rpow_two_div_three
        (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)

/-- Floor exponential bound `maxPartProduct n ≤ ⌊3 ^ (n / 3)⌋₊` for all `n : ℕ`. -/
theorem maxPartProduct_le_floor_three_pow (n : ℕ) :
    maxPartProduct n ≤ Nat.floor ((3 : ℝ) ^ ((n : ℝ) / 3)) :=
  Nat.le_floor (maxPartProduct_le_three_rpow n)

end Combinatorics

/-! ### 4. Moon--Moser Floor Bounds, Maximal Cliques, and `K_3` Witness -/

namespace SimpleGraph

section FloorBounds

variable {V : Type*}

/-- Exponential Moon--Moser bound (`Fintype.card` form): every finite simple graph on `V` has at
most `⌊3 ^ (Fintype.card V / 3)⌋₊` maximal independent sets. -/
theorem misCount_le_floor_three_pow_of_fintype [Fintype V] (G : SimpleGraph V) :
    G.misCount ≤ Nat.floor ((3 : ℝ) ^ ((Fintype.card V : ℝ) / 3)) :=
  G.misCount_le_maxPartProduct_of_fintype.trans (Combinatorics.maxPartProduct_le_floor_three_pow _)

/-- Exponential Moon--Moser bound: every finite simple graph on `V` has at most
`⌊3 ^ (Nat.card V / 3)⌋₊` maximal independent sets. -/
theorem misCount_le_floor_three_pow [Finite V] (G : SimpleGraph V) :
    G.misCount ≤ Nat.floor ((3 : ℝ) ^ ((Nat.card V : ℝ) / 3)) :=
  G.misCount_le_maxPartProduct.trans (Combinatorics.maxPartProduct_le_floor_three_pow _)

/-- Moon--Moser bound for maximal cliques: every finite simple graph on `V` has at most
`Combinatorics.maxPartProduct (Nat.card V)` inclusion-maximal cliques. -/
theorem card_maximalCliquesFinset_le_maxPartProduct [Fintype V] (G : SimpleGraph V) :
    G.maximalCliquesFinset.card ≤ Combinatorics.maxPartProduct (Nat.card V) := by
  rw [G.card_maximalCliquesFinset_eq_misCount_compl]
  exact Gᶜ.misCount_le_maxPartProduct

/-- Exponential Moon--Moser bound for maximal cliques: every finite simple graph on `V` has at
most `⌊3 ^ (Nat.card V / 3)⌋₊` inclusion-maximal cliques. -/
theorem card_maximalCliquesFinset_le_floor_three_pow [Fintype V] (G : SimpleGraph V) :
    G.maximalCliquesFinset.card ≤ Nat.floor ((3 : ℝ) ^ ((Nat.card V : ℝ) / 3)) :=
  G.card_maximalCliquesFinset_le_maxPartProduct.trans
    (Combinatorics.maxPartProduct_le_floor_three_pow _)

end FloorBounds

section GraphWitnesses

/-- Concrete `[Nontrivial]` Moon--Moser sharpness witness at `n = 3`: the complete graph `K_3`
has `misCount = 3`, attaining equality in `maxPartProduct 3` and `⌊3 ^ (3 / 3)⌋₊`, while the
edgeless graph on `Fin 3` has `3` maximal cliques. -/
theorem moonMoser_sharpness_top_fin_three :
    Nontrivial (Fin 3) ∧
      (⊤ : SimpleGraph (Fin 3)).misCount = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).misCount = Combinatorics.maxPartProduct (Nat.card (Fin 3)) ∧
      (⊤ : SimpleGraph (Fin 3)).misCount =
        Nat.floor ((3 : ℝ) ^ ((Nat.card (Fin 3) : ℝ) / 3)) ∧
      (⊥ : SimpleGraph (Fin 3)).maximalCliquesFinset.card = 3 := by
  have hmis : (⊤ : SimpleGraph (Fin 3)).misCount = 3 := by
    rw [misCount_top, Fintype.card_fin]
  have hcard : Nat.card (Fin 3) = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  refine ⟨inferInstance, hmis, ?_, ?_, ?_⟩
  · rw [hmis, hcard, show (3 : ℕ) = 3 * 1 by omega, Combinatorics.maxPartProduct_three_mul,
      pow_one]
  · rw [hmis, hcard]
    norm_num
  · rw [card_maximalCliquesFinset_eq_misCount_compl, compl_bot, hmis]

end GraphWitnesses

end SimpleGraph

/-! ### 5. Poset Comparability Graphs, Chain Finsets, and Moon--Moser Bounds -/

namespace Order

section ComparabilityGraph

private lemma lt_or_lt_iff_ne_and_le_or_le {P : Type*} [PartialOrder P] {x y : P} :
    (x < y ∨ y < x) ↔ x ≠ y ∧ (x ≤ y ∨ y ≤ x) := by
  simp only [lt_iff_le_and_ne]
  tauto

/-- Decidable adjacency for `Order.comparabilityGraph` when equality and `≤` are decidable. -/
scoped instance instDecidableRelComparabilityGraphAdj {P : Type*} [PartialOrder P]
    [DecidableEq P] [DecidableLE P] :
    DecidableRel (comparabilityGraph P).Adj := fun x y ↦
  decidable_of_iff (x ≠ y ∧ (x ≤ y ∨ y ≤ x))
    (by simp only [comparabilityGraph_adj, lt_iff_le_and_ne]; tauto)

/-- An order isomorphism `P ≃o Q` induces a graph isomorphism between comparability graphs. -/
def comparabilityGraphIso {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    comparabilityGraph P ≃g comparabilityGraph Q where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {x y} ↦ by
    simp only [comparabilityGraph_adj, RelIso.coe_fn_toEquiv, e.lt_iff_lt]

@[simp]
lemma comparabilityGraphIso_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (x : P) :
    comparabilityGraphIso e x = e x := rfl

@[simp]
lemma comparabilityGraphIso_symm_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (y : Q) :
    (comparabilityGraphIso e).symm y = e.symm y := rfl

/-- The incomparability graph `(comparabilityGraph P)ᶜ` of a poset `P`: distinct
elements are adjacent iff they are incomparable under `≤`. -/
def incomparabilityGraph (P : Type*) [PartialOrder P] : SimpleGraph P :=
  (comparabilityGraph P)ᶜ

/-- Definitional expansion of `Order.incomparabilityGraph`. -/
lemma incomparabilityGraph_def (P : Type*) [PartialOrder P] :
    incomparabilityGraph P = (comparabilityGraph P)ᶜ := rfl

/-- Bridge identifying `Order.incomparabilityGraph P` with
`SimpleGraph.incomparabilityGraph (· ≤ ·)`. -/
theorem incomparabilityGraph_eq (P : Type*) [PartialOrder P] :
    incomparabilityGraph P = SimpleGraph.incomparabilityGraph (· ≤ · : P → P → Prop) := by
  ext x y
  simp only [incomparabilityGraph_def, SimpleGraph.compl_adj, comparabilityGraph_adj,
    lt_or_lt_iff_ne_and_le_or_le, SimpleGraph.incomparabilityGraph_adj]
  tauto

variable {P : Type*} [PartialOrder P]

@[simp, grind =]
lemma incomparabilityGraph_adj {x y : P} :
    (incomparabilityGraph P).Adj x y ↔ x ≠ y ∧ ¬ x ≤ y ∧ ¬ y ≤ x := by
  rw [incomparabilityGraph_def, SimpleGraph.compl_adj, comparabilityGraph_adj,
    lt_or_lt_iff_ne_and_le_or_le]
  tauto

/-- Decidable adjacency for `Order.incomparabilityGraph` when equality and `≤` are decidable. -/
instance instDecidableRelIncomparabilityGraphAdj [DecidableEq P] [DecidableLE P] :
    DecidableRel (incomparabilityGraph P).Adj := fun x y ↦
  decidable_of_iff' (x ≠ y ∧ ¬ x ≤ y ∧ ¬ y ≤ x) incomparabilityGraph_adj

/-- Cliques of `Order.comparabilityGraph P` are precisely chains of `P`. -/
theorem isClique_comparabilityGraph_iff (s : Set P) :
    (comparabilityGraph P).IsClique s ↔ IsChain (· ≤ ·) s := by
  simp only [SimpleGraph.isClique_iff, IsChain, Set.Pairwise, comparabilityGraph_adj,
    lt_or_lt_iff_ne_and_le_or_le]
  exact ⟨fun h x hx y hy hxy ↦ (h hx hy hxy).2, fun h x hx y hy hxy ↦ ⟨hxy, h hx hy hxy⟩⟩

/-- Independent sets of `Order.incomparabilityGraph P` are precisely chains of `P`. -/
theorem isIndepSet_incomparabilityGraph_iff (s : Set P) :
    (incomparabilityGraph P).IsIndepSet s ↔ IsChain (· ≤ ·) s := by
  rw [incomparabilityGraph_def, SimpleGraph.isIndepSet_compl, isClique_comparabilityGraph_iff]

/-- Maximal chains of `P` are precisely inclusion-maximal cliques of `comparabilityGraph P`. -/
theorem isMaxChain_iff_maximal_isClique_comparabilityGraph (s : Set P) :
    IsMaxChain (· ≤ ·) s ↔ Maximal (comparabilityGraph P).IsClique s := by
  rw [← maximal_isChain_iff]
  simp only [Maximal, isClique_comparabilityGraph_iff]

/-- Maximal chains of `P` are precisely inclusion-maximal independent sets of
`incomparabilityGraph P`. -/
theorem isMaxChain_iff_maximal_isIndepSet_incomparabilityGraph (s : Set P) :
    IsMaxChain (· ≤ ·) s ↔ Maximal (incomparabilityGraph P).IsIndepSet s := by
  rw [← maximal_isChain_iff]
  simp only [Maximal, isIndepSet_incomparabilityGraph_iff]

end ComparabilityGraph

section ChainFinsets

variable {P Q : Type*}

/-- The finset of all chains (as vertex finsets) in a finite ordered type `P`. -/
noncomputable def chainFinsets (P : Type*) [Finite P] [LE P] : Finset (Finset P) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  exact Finset.univ.filter fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P)

/-- Definitional expansion of `Order.chainFinsets`. -/
lemma chainFinsets_def (P : Type*) [Fintype P] [LE P]
    [DecidablePred fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P)] :
    chainFinsets P = Finset.univ.filter fun C : Finset P ↦ IsChain (· ≤ ·) (C : Set P) := by
  classical
  ext C
  simp [chainFinsets]

@[simp, grind =]
lemma mem_chainFinsets_iff [Finite P] [LE P] (C : Finset P) :
    C ∈ chainFinsets P ↔ IsChain (· ≤ ·) (C : Set P) := by
  classical
  simp [chainFinsets]

/-- A finite ordered type `P` has at most `2 ^ Nat.card P` chains. -/
theorem card_chainFinsets_le_two_pow (P : Type*) [Finite P] [LE P] :
    (chainFinsets P).card ≤ 2 ^ Nat.card P := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card]
  calc
    (chainFinsets P).card ≤ (Finset.univ : Finset (Finset P)).card := Finset.card_le_univ _
    _ = 2 ^ Fintype.card P := by rw [Finset.card_univ, Fintype.card_finset]

/-- The finset of all inclusion-maximal chains in a finite ordered type `P`. -/
noncomputable def maximalChainFinsets (P : Type*) [Finite P] [LE P] : Finset (Finset P) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  exact Finset.univ.filter fun C : Finset P ↦ IsMaxChain (· ≤ ·) (C : Set P)

/-- Definitional expansion of `Order.maximalChainFinsets`. -/
lemma maximalChainFinsets_def (P : Type*) [Fintype P] [LE P]
    [DecidablePred fun C : Finset P ↦ IsMaxChain (· ≤ ·) (C : Set P)] :
    maximalChainFinsets P =
      Finset.univ.filter fun C : Finset P ↦ IsMaxChain (· ≤ ·) (C : Set P) := by
  classical
  ext C
  simp [maximalChainFinsets]

@[simp, grind =]
lemma mem_maximalChainFinsets_iff [Finite P] [LE P] (C : Finset P) :
    C ∈ maximalChainFinsets P ↔ IsMaxChain (· ≤ ·) (C : Set P) := by
  classical
  simp [maximalChainFinsets]

/-- Every maximal chain finset belongs to `Order.chainFinsets P`. -/
theorem maximalChainFinsets_subset_chainFinsets (P : Type*) [Finite P] [LE P] :
    maximalChainFinsets P ⊆ chainFinsets P := by
  intro C hC
  exact (mem_chainFinsets_iff C).mpr ((mem_maximalChainFinsets_iff C).mp hC).isChain

/-- The maximal chains of `P` coincide as finsets with the maximal cliques of
`Order.comparabilityGraph P`. -/
theorem maximalChainFinsets_eq_maximalCliquesFinset (P : Type*) [Fintype P] [PartialOrder P] :
    maximalChainFinsets P = (comparabilityGraph P).maximalCliquesFinset := by
  ext C
  rw [mem_maximalChainFinsets_iff, SimpleGraph.mem_maximalCliquesFinset_iff,
    isMaxChain_iff_maximal_isClique_comparabilityGraph]

/-- The number of maximal chains of `P` equals `(Order.incomparabilityGraph P).misCount`. -/
theorem card_maximalChainFinsets_eq_misCount_incomparabilityGraph
    (P : Type*) [Finite P] [PartialOrder P] :
    (maximalChainFinsets P).card = (incomparabilityGraph P).misCount := by
  have : Fintype P := Fintype.ofFinite P
  rw [maximalChainFinsets_eq_maximalCliquesFinset,
    SimpleGraph.card_maximalCliquesFinset_eq_misCount_compl, incomparabilityGraph_def]

/-- Any comparability-graph isomorphism `comparabilityGraph P ≃g comparabilityGraph Q` preserves
the number of maximal chains. -/
theorem card_maximalChainFinsets_congr_comparabilityGraph [Finite P] [Finite Q]
    [PartialOrder P] [PartialOrder Q]
    (e : comparabilityGraph P ≃g comparabilityGraph Q) :
    (maximalChainFinsets P).card = (maximalChainFinsets Q).card := by
  have : Fintype P := Fintype.ofFinite P
  have : Fintype Q := Fintype.ofFinite Q
  rw [maximalChainFinsets_eq_maximalCliquesFinset, maximalChainFinsets_eq_maximalCliquesFinset]
  exact SimpleGraph.card_maximalCliquesFinset_congr e

/-- Order-isomorphic finite partial orders have the same number of maximal chains. -/
theorem card_maximalChainFinsets_congr [Finite P] [Finite Q] [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) :
    (maximalChainFinsets P).card = (maximalChainFinsets Q).card :=
  card_maximalChainFinsets_congr_comparabilityGraph (comparabilityGraphIso e)

/-- **Moon--Moser bound for poset chains (product form)**: a finite partial order `P` has at most
`Combinatorics.maxPartProduct (Nat.card P)` inclusion-maximal chains. -/
theorem card_maximalChainFinsets_le_maxPartProduct (P : Type*) [Finite P] [PartialOrder P] :
    (maximalChainFinsets P).card ≤ Combinatorics.maxPartProduct (Nat.card P) := by
  have : Fintype P := Fintype.ofFinite P
  rw [maximalChainFinsets_eq_maximalCliquesFinset]
  exact (comparabilityGraph P).card_maximalCliquesFinset_le_maxPartProduct

/-- **Moon--Moser bound for poset chains (exponential floor form)**: a finite partial order `P` has
at most `⌊3 ^ (Nat.card P / 3)⌋₊` inclusion-maximal chains. -/
theorem card_maximalChainFinsets_le_floor_three_pow (P : Type*) [Finite P] [PartialOrder P] :
    (maximalChainFinsets P).card ≤ Nat.floor ((3 : ℝ) ^ ((Nat.card P : ℝ) / 3)) :=
  (card_maximalChainFinsets_le_maxPartProduct P).trans
    (Combinatorics.maxPartProduct_le_floor_three_pow _)

end ChainFinsets

section LinearOrderAndWitnesses

/-- Every subset of a finite linear order is a chain, so `chainFinsets P = Finset.univ`. -/
theorem chainFinsets_of_linearOrder (P : Type*) [Fintype P] [LinearOrder P] :
    chainFinsets P = Finset.univ := by
  ext C
  simp only [mem_chainFinsets_iff, Finset.mem_univ, iff_true]
  exact fun x _ y _ _ ↦ le_total x y

/-- A finite linear order `P` has `2 ^ Nat.card P` chains. -/
theorem card_chainFinsets_of_linearOrder (P : Type*) [Finite P] [LinearOrder P] :
    (chainFinsets P).card = 2 ^ Nat.card P := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rw [chainFinsets_of_linearOrder, Finset.card_univ, Fintype.card_finset,
    Nat.card_eq_fintype_card]

/-- A finite linear order has a unique maximal chain, namely `Finset.univ`. -/
theorem maximalChainFinsets_of_linearOrder (P : Type*) [Fintype P] [LinearOrder P] :
    maximalChainFinsets P = {Finset.univ} := by
  ext C
  simp only [mem_maximalChainFinsets_iff, Finset.mem_singleton]
  refine ⟨fun hC ↦ ?_, fun hC ↦ ?_⟩
  · have hsub : (C : Set P) = Set.univ :=
      hC.2 (fun x _ y _ _ ↦ le_total x y) (Set.subset_univ _)
    exact Finset.coe_inj.mp (by simpa using hsub)
  · subst hC
    refine ⟨fun x _ y _ _ ↦ le_total x y, fun t _ ht ↦ ?_⟩
    exact Set.Subset.antisymm (by simpa using ht) (by simp)

/-- Every finite linear order has exactly one maximal chain. -/
theorem card_maximalChainFinsets_of_linearOrder (P : Type*) [Finite P] [LinearOrder P] :
    (maximalChainFinsets P).card = 1 := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rw [maximalChainFinsets_of_linearOrder, Finset.card_singleton]

/-- Concrete `[Nontrivial]` witness: the linear order `Fin 3` has `1` maximal chain. -/
theorem card_maximalChainFinsets_fin_three :
    Nontrivial (Fin 3) ∧ (maximalChainFinsets (Fin 3)).card = 1 :=
  ⟨inferInstance, card_maximalChainFinsets_of_linearOrder (Fin 3)⟩

private lemma chainFinsets_discreteTwo :
    chainFinsets Antichain.DiscreteTwo =
      {∅, {Antichain.DiscreteTwo.t0}, {Antichain.DiscreteTwo.t1}} := by
  ext C
  simp only [mem_chainFinsets_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hC
    by_cases h0 : Antichain.DiscreteTwo.t0 ∈ C <;>
      by_cases h1 : Antichain.DiscreteTwo.t1 ∈ C
    · exact absurd (hC h0 h1 (by decide)) (by simp [Antichain.DiscreteTwo.le_iff])
    · right; left
      ext x; cases x <;> simp [h0, h1]
    · right; right
      ext x; cases x <;> simp [h0, h1]
    · left
      ext x; cases x <;> simp [h0, h1]
  · rintro (rfl | rfl | rfl) <;> simp

private lemma maximalChainFinsets_discreteTwo :
    maximalChainFinsets Antichain.DiscreteTwo =
      {{Antichain.DiscreteTwo.t0}, {Antichain.DiscreteTwo.t1}} := by
  ext C
  simp only [mem_maximalChainFinsets_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hC
    have hmem : C ∈ chainFinsets Antichain.DiscreteTwo :=
      (mem_chainFinsets_iff C).mpr hC.isChain
    rw [chainFinsets_discreteTwo] at hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exfalso
      have heq := hC.2 (by simp : IsChain (· ≤ ·) ({Antichain.DiscreteTwo.t0} : Set _))
        (by simp)
      rw [Finset.coe_empty] at heq
      exact (Set.mem_empty_iff_false _).mp (heq ▸ Set.mem_singleton _)
    · simpa using hmem
  · rintro (rfl | rfl)
    · refine ⟨by simp, fun t ht hsub ↦ Set.Subset.antisymm hsub fun x hx ↦ ?_⟩
      cases x
      · exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
      · have h0 : Antichain.DiscreteTwo.t0 ∈ t := hsub (by simp)
        exact absurd (ht h0 hx (by decide)) (by simp [Antichain.DiscreteTwo.le_iff])
    · refine ⟨by simp, fun t ht hsub ↦ Set.Subset.antisymm hsub fun x hx ↦ ?_⟩
      cases x
      · have h1 : Antichain.DiscreteTwo.t1 ∈ t := hsub (by simp)
        exact absurd (ht hx h1 (by decide)) (by simp [Antichain.DiscreteTwo.le_iff])
      · exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)

/-- Benchmark separation witness on `2`-element `[Nontrivial]` partial orders: the linear order
`Fin 2` has `4` chains and `1` maximal chain, whereas the discrete antichain
`Order.Antichain.DiscreteTwo` has `3` chains and `2` maximal chains (attaining
`maxPartProduct 2 = 2`). -/
theorem chainFinsets_vs_discreteTwo_witness :
    Nontrivial (Fin 2) ∧ Nontrivial Antichain.DiscreteTwo ∧
      Nat.card (Fin 2) = 2 ∧ Nat.card Antichain.DiscreteTwo = 2 ∧
      (chainFinsets (Fin 2)).card = 4 ∧
      (chainFinsets Antichain.DiscreteTwo).card = 3 ∧
      (maximalChainFinsets (Fin 2)).card = 1 ∧
      (maximalChainFinsets Antichain.DiscreteTwo).card = 2 := by
  have hcard2 : Nat.card (Fin 2) = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcardD : Nat.card Antichain.DiscreteTwo = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  refine ⟨inferInstance, inferInstance, hcard2, hcardD, ?_, ?_,
    card_maximalChainFinsets_of_linearOrder (Fin 2), ?_⟩
  · rw [card_chainFinsets_of_linearOrder, hcard2]
    norm_num
  · rw [chainFinsets_discreteTwo, Finset.card_insert_of_notMem (by decide),
      Finset.card_pair (by decide)]
  · rw [maximalChainFinsets_discreteTwo, Finset.card_pair (by decide)]

end LinearOrderAndWitnesses

end Order
