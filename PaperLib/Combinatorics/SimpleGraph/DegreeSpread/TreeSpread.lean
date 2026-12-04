/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PlanarExtremal.Outerplanar
public import PaperLib.Combinatorics.SimpleGraph.DegreeSpread.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Degree Spread and Repetition Number Bounds for Trees and Outerplanar Graphs

Theory (under standard Lean axioms) establishing degree-sum identities, minimum-degree lower
bounds, and explicit degree-spread and repetition-number lower bounds for finite trees and finite
outerplanar graphs:

1. **Trees**: For every finite tree `T : SimpleGraph V`, the degree-sum identity
   `∑ v : V, T.degree v + 2 = 2 * |V|` (`IsTree.sum_degrees_add_two`), minimum-degree lower bound
   `1 ≤ T.minDegree` for `|V| ≥ 2` (`IsTree.one_le_minDegree`), the leaf and degree-2 inequality
   `|V| + 2 ≤ 2 * n₁(T) + n₂(T)`
   (`IsTree.card_add_two_le_two_mul_degreeCount_one_add_degreeCount_two`),
   the repetition-number lower bounds `|V| + 2 ≤ 3 * rep(T)` and `⌈|V| / 3⌉₊ ≤ rep(T)`
   (`IsTree.card_add_two_le_three_mul_repetitionNumber`,
   `IsTree.ceil_div_three_le_repetitionNumber`), the window lower bound
   `k * |V| + 2 ≤ (k + 1) * W(T; 1, k)` (`IsTree.mul_degreeWindowCount_one_ge`), the two-leaf
   corollary `2 ≤ n₁(T)` (`IsTree.two_le_degreeCount_one`), and the general `k`-spread lower bounds
   `k * |V| + 2 ≤ (k + 1) * sp(T, k)` (`IsTree.mul_degreeSpreadNum_ge`) and
   `(k * |V| + 2) / (k + 1) ≤ sp(T, k)` (`IsTree.degreeSpreadNum_ge`).
2. **Outerplanar graphs**: For every finite outerplanar graph `G : SimpleGraph V` on `|V| ≥ 2`
   vertices, the degree-sum bound `∑ v : V, G.degree v + 6 ≤ 4 * |V|`
   (`IsOuterplanar.sum_degrees_add_six_le`). Under the minimum-degree condition `2 ≤ G.minDegree`
   (which holds in particular for every maximal outerplanar graph on at least `3` vertices),
   explicit degree-window weighting yields:
   - `|V| + 3 ≤ 5 * rep(G)` and `|V| / 5 < rep(G)`
     (`IsOuterplanar.card_add_three_le_five_mul_repetitionNumber`,
     `IsOuterplanar.card_div_five_lt_repetitionNumber`),
   - `|V| + 3 ≤ 3 * sp(G, 1)` and `|V| / 3 + 1 ≤ sp(G, 1)`
     (`IsOuterplanar.card_add_three_le_three_mul_degreeSpreadNum_one`,
     `IsOuterplanar.card_div_three_add_one_le_degreeSpreadNum_one`),
   - `4 * |V| + 6 ≤ 9 * sp(G, 2)` and `4 * |V| / 9 < sp(G, 2)`
     (`IsOuterplanar.four_mul_card_add_six_le_nine_mul_degreeSpreadNum_two`,
     `IsOuterplanar.four_mul_card_div_nine_lt_degreeSpreadNum_two`),
   - single-window bounds `(k - 1) * |V| + 6 ≤ (k + 1) * W(G; 2, k)` and
     `(k - 1) * |V| + 6 ≤ (k + 1) * sp(G, k)` for `1 ≤ k`
     (`IsOuterplanar.mul_degreeWindowCount_two_ge`,
     `IsOuterplanar.mul_degreeSpreadNum_ge_of_one_le`), together with the `k = 3` specialization
     `|V| + 3 ≤ 2 * sp(G, 3)` (`IsOuterplanar.card_add_three_le_two_mul_degreeSpreadNum_three`).
3. **Sharpness and non-vacuity witnesses**: Exact tightness evaluations on the four-vertex path
   `pathGraph 4` (`rep = 2`, `4 + 2 = 3 * 2`), the four-vertex star
   `completeBipartiteGraph (Fin 1) (Fin 3)` (`sp(K₁,₃, 1) = 3`, `1 * 4 + 2 = 2 * 3`), the triangle
   `completeGraph (Fin 3)` (`∑ deg + 6 = 4 * 3`), and the four-cycle `cycleGraph 4`.

## Main declarations

- `SimpleGraph.IsTree.sum_degrees_add_two`, `SimpleGraph.IsTree.one_le_minDegree`,
  `SimpleGraph.IsTree.card_add_two_le_two_mul_degreeCount_one_add_degreeCount_two`,
  `SimpleGraph.IsTree.card_add_two_le_three_mul_repetitionNumber`,
  `SimpleGraph.IsTree.ceil_div_three_le_repetitionNumber`,
  `SimpleGraph.IsTree.mul_degreeWindowCount_one_ge`, `SimpleGraph.IsTree.two_le_degreeCount_one`,
  `SimpleGraph.IsTree.mul_degreeSpreadNum_ge`, `SimpleGraph.IsTree.degreeSpreadNum_ge`.
- `SimpleGraph.IsOuterplanar.sum_degrees_add_six_le`,
  `SimpleGraph.IsOuterplanar.card_add_three_le_five_mul_repetitionNumber`,
  `SimpleGraph.IsOuterplanar.card_div_five_lt_repetitionNumber`,
  `SimpleGraph.IsOuterplanar.card_add_three_le_three_mul_degreeSpreadNum_one`,
  `SimpleGraph.IsOuterplanar.card_div_three_add_one_le_degreeSpreadNum_one`,
  `SimpleGraph.IsOuterplanar.four_mul_card_add_six_le_nine_mul_degreeSpreadNum_two`,
  `SimpleGraph.IsOuterplanar.four_mul_card_div_nine_lt_degreeSpreadNum_two`,
  `SimpleGraph.IsOuterplanar.mul_degreeWindowCount_two_ge`,
  `SimpleGraph.IsOuterplanar.mul_degreeSpreadNum_ge_of_one_le`,
  `SimpleGraph.IsOuterplanar.card_add_three_le_two_mul_degreeSpreadNum_three`.
- `SimpleGraph.treeSpread_witness_pathGraph_four`,
  `SimpleGraph.treeSpread_witness_star_one_three`,
  `SimpleGraph.outerplanarSpread_witness_completeGraph_fin_three`,
  `SimpleGraph.outerplanarSpread_witness_cycleGraph_four`.
-/

namespace SimpleGraph

public section

/-! ### Private Counting Helpers -/

private lemma sum_ite_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r c : ℕ) :
    (∑ v : V, if G.degree v = r then c else 0) = c * G.degreeCount r := by
  rw [G.degreeCount_def r, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    smul_eq_mul, mul_comm]

private lemma sum_ite_degree_window {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p k c : ℕ) :
    (∑ v : V, if p ≤ G.degree v ∧ G.degree v ≤ p + k then c else 0) =
      c * G.degreeWindowCount p k := by
  rw [G.degreeWindowCount_eq_card_filter p k, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_comm]

private lemma three_le_card_of_two_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree) : 3 ≤ Fintype.card V := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hzero : G.minDegree = 0 := by
      simp [SimpleGraph.minDegree]
    omega
  obtain ⟨v⟩ := hne
  have h1 : 2 ≤ G.degree v := le_trans hδ (G.minDegree_le_degree v)
  have h2 : G.degree v < Fintype.card V := G.degree_lt_card_verts v
  omega

/-! ### 1. Tree Degree-Sum, Minimum Degree, and Repetition Number Bounds -/

section TreeBounds

variable {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- The sum of vertex degrees in a finite tree on `n` vertices equals `2 * n - 2`, written
without natural-number subtraction as `∑ v, T.degree v + 2 = 2 * Fintype.card V`. -/
theorem IsTree.sum_degrees_add_two (hT : T.IsTree) :
    ∑ v : V, T.degree v + 2 = 2 * Fintype.card V := by
  have hsum : ∑ v : V, T.degree v = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  have hedge : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  omega

/-- Every finite tree on at least two vertices has minimum degree at least `1`. -/
theorem IsTree.one_le_minDegree (hV : 2 ≤ Fintype.card V) (hT : T.IsTree) :
    1 ≤ T.minDegree := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v, hv⟩ := T.exists_minimal_degree_vertex
  rw [hv]
  exact hT.connected.one_le_degree_of_nontrivial v

/-- In any finite tree on `n ≥ 2` vertices, the leaf count `n₁(T)` and degree-2 count `n₂(T)`
satisfy `n + 2 ≤ 2 * n₁(T) + n₂(T)`. -/
theorem IsTree.card_add_two_le_two_mul_degreeCount_one_add_degreeCount_two
    (hV : 2 ≤ Fintype.card V) (hT : T.IsTree) :
    Fintype.card V + 2 ≤ 2 * T.degreeCount 1 + T.degreeCount 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpt : ∀ v : V,
      3 ≤ T.degree v + (if T.degree v = 1 then 2 else 0) + (if T.degree v = 2 then 1 else 0) := by
    intro v
    have hv : 1 ≤ T.degree v := hT.connected.one_le_degree_of_nontrivial v
    split_ifs <;> omega
  have hsum : ∑ _v : V, (3 : ℕ) ≤
      ∑ v : V, (T.degree v + (if T.degree v = 1 then 2 else 0) +
        (if T.degree v = 2 then 1 else 0)) :=
    Finset.sum_le_sum fun v _ ↦ hpt v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    sum_ite_degree_eq, one_mul] at hsum
  have hdeg := hT.sum_degrees_add_two
  omega

/-- Every finite tree on `n` vertices satisfies `n + 2 ≤ 3 * T.repetitionNumber`. -/
theorem IsTree.card_add_two_le_three_mul_repetitionNumber (hT : T.IsTree) :
    Fintype.card V + 2 ≤ 3 * T.repetitionNumber := by
  by_cases hV : 2 ≤ Fintype.card V
  · have h12 := hT.card_add_two_le_two_mul_degreeCount_one_add_degreeCount_two hV
    have hr1 : T.degreeCount 1 ≤ T.repetitionNumber := T.degreeCount_le_repetitionNumber 1
    have hr2 : T.degreeCount 2 ≤ T.repetitionNumber := T.degreeCount_le_repetitionNumber 2
    omega
  · have : Nonempty V := hT.connected.nonempty
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hcard : Fintype.card V = 1 := by omega
    obtain ⟨v⟩ := ‹Nonempty V›
    have hvdeg : T.degree v = 0 := by
      have hlt := T.degree_lt_card_verts v
      omega
    have hcnt0 : 1 ≤ T.degreeCount 0 := by
      rw [T.degreeCount_def 0]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvdeg⟩⟩
    have hr0 : T.degreeCount 0 ≤ T.repetitionNumber := T.degreeCount_le_repetitionNumber 0
    omega

/-- Every finite tree on `n` vertices has repetition number at least `⌈n / 3⌉₊`. -/
theorem IsTree.ceil_div_three_le_repetitionNumber (hT : T.IsTree) :
    ⌈(Fintype.card V : ℝ) / 3⌉₊ ≤ T.repetitionNumber := by
  rw [Nat.ceil_le]
  have hnat : Fintype.card V + 2 ≤ 3 * T.repetitionNumber :=
    hT.card_add_two_le_three_mul_repetitionNumber
  have hreal : (Fintype.card V : ℝ) + 2 ≤ 3 * (T.repetitionNumber : ℝ) := by
    exact_mod_cast hnat
  linarith

/-! ### 2. Tree Degree-Window and General `k`-Spread Lower Bounds -/

/-- In any finite tree on `n ≥ 2` vertices, the degree window `[1, k + 1]` satisfies
`k * n + 2 ≤ (k + 1) * T.degreeWindowCount 1 k` for every `k : ℕ`. -/
theorem IsTree.mul_degreeWindowCount_one_ge (hV : 2 ≤ Fintype.card V) (hT : T.IsTree) (k : ℕ) :
    k * Fintype.card V + 2 ≤ (k + 1) * T.degreeWindowCount 1 k := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpt : ∀ v : V,
      k + 2 ≤ T.degree v +
        (if 1 ≤ T.degree v ∧ T.degree v ≤ 1 + k then k + 1 else 0) := by
    intro v
    have hv : 1 ≤ T.degree v := hT.connected.one_le_degree_of_nontrivial v
    split_ifs <;> omega
  have hsum : ∑ _v : V, (k + 2) ≤
      ∑ v : V, (T.degree v +
        (if 1 ≤ T.degree v ∧ T.degree v ≤ 1 + k then k + 1 else 0)) :=
    Finset.sum_le_sum fun v _ ↦ hpt v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    sum_ite_degree_window] at hsum
  have hdeg := hT.sum_degrees_add_two
  have hmul : Fintype.card V * (k + 2) = k * Fintype.card V + 2 * Fintype.card V := by ring
  omega

/-- Every finite tree on at least two vertices has at least two leaves (vertices of degree `1`). -/
theorem IsTree.two_le_degreeCount_one (hV : 2 ≤ Fintype.card V) (hT : T.IsTree) :
    2 ≤ T.degreeCount 1 := by
  have h := hT.mul_degreeWindowCount_one_ge hV 0
  rw [T.degreeWindowCount_zero_right 1] at h
  omega

/-- Every finite tree on `n ≥ 2` vertices satisfies `k * n + 2 ≤ (k + 1) * T.degreeSpreadNum k`
for every `k : ℕ`. -/
theorem IsTree.mul_degreeSpreadNum_ge (hV : 2 ≤ Fintype.card V) (hT : T.IsTree) (k : ℕ) :
    k * Fintype.card V + 2 ≤ (k + 1) * T.degreeSpreadNum k :=
  le_trans (hT.mul_degreeWindowCount_one_ge hV k)
    (Nat.mul_le_mul_left (k + 1) (T.degreeWindowCount_le_degreeSpreadNum 1 k))

/-- Real-valued degree-spread lower bound for finite trees on `n ≥ 2` vertices:
`(k * n + 2) / (k + 1) ≤ sp(T, k)` for every `k : ℕ`. -/
theorem IsTree.degreeSpreadNum_ge (hV : 2 ≤ Fintype.card V) (hT : T.IsTree) (k : ℕ) :
    ((k * Fintype.card V + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (T.degreeSpreadNum k : ℝ) := by
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hnat : k * Fintype.card V + 2 ≤ (k + 1) * T.degreeSpreadNum k :=
    hT.mul_degreeSpreadNum_ge hV k
  have hreal : ((k * Fintype.card V + 2 : ℕ) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * (T.degreeSpreadNum k : ℝ) := by
    exact_mod_cast hnat
  linarith

end TreeBounds

/-! ### 3. Outerplanar Degree-Sum and Minimum-Degree Spread Bounds -/

section OuterplanarBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every finite outerplanar graph on `n ≥ 2` vertices satisfies `∑ v, G.degree v + 6 ≤ 4 * n`. -/
theorem IsOuterplanar.sum_degrees_add_six_le (hV : 2 ≤ Fintype.card V) (hG : G.IsOuterplanar) :
    ∑ v : V, G.degree v + 6 ≤ 4 * Fintype.card V := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hedge : G.edgeFinset.card + 3 ≤ 2 * Fintype.card V := hG.card_edgeFinset_add_three_le hV
  omega

/-- Every finite outerplanar graph with minimum degree at least `2` satisfies
`|V| + 3 ≤ 5 * G.repetitionNumber`. -/
theorem IsOuterplanar.card_add_three_le_five_mul_repetitionNumber (hG : G.IsOuterplanar)
    (hδ : 2 ≤ G.minDegree) : Fintype.card V + 3 ≤ 5 * G.repetitionNumber := by
  have hV : 2 ≤ Fintype.card V := le_trans (by decide : 2 ≤ 3)
    (three_le_card_of_two_le_minDegree hδ)
  have hpt : ∀ v : V,
      6 ≤ G.degree v + (if G.degree v = 2 then 4 else 0) + (if G.degree v = 3 then 3 else 0) +
        (if G.degree v = 4 then 2 else 0) + (if G.degree v = 5 then 1 else 0) := by
    intro v
    have hv : 2 ≤ G.degree v := le_trans hδ (G.minDegree_le_degree v)
    split_ifs <;> omega
  have hsum : ∑ _v : V, (6 : ℕ) ≤
      ∑ v : V, (G.degree v + (if G.degree v = 2 then 4 else 0) +
        (if G.degree v = 3 then 3 else 0) + (if G.degree v = 4 then 2 else 0) +
        (if G.degree v = 5 then 1 else 0)) :=
    Finset.sum_le_sum fun v _ ↦ hpt v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    sum_ite_degree_eq, one_mul] at hsum
  have hdeg := hG.sum_degrees_add_six_le hV
  have hr2 := G.degreeCount_le_repetitionNumber 2
  have hr3 := G.degreeCount_le_repetitionNumber 3
  have hr4 := G.degreeCount_le_repetitionNumber 4
  have hr5 := G.degreeCount_le_repetitionNumber 5
  omega

/-- Every finite outerplanar graph with minimum degree at least `2` satisfies
`|V| / 5 < G.repetitionNumber`. -/
theorem IsOuterplanar.card_div_five_lt_repetitionNumber (hG : G.IsOuterplanar)
    (hδ : 2 ≤ G.minDegree) : (Fintype.card V : ℝ) / 5 < (G.repetitionNumber : ℝ) := by
  have hnat : Fintype.card V + 3 ≤ 5 * G.repetitionNumber :=
    hG.card_add_three_le_five_mul_repetitionNumber hδ
  have hreal : (Fintype.card V : ℝ) + 3 ≤ 5 * (G.repetitionNumber : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Every finite outerplanar graph with minimum degree at least `2` satisfies
`|V| + 3 ≤ 3 * G.degreeSpreadNum 1`. -/
theorem IsOuterplanar.card_add_three_le_three_mul_degreeSpreadNum_one (hG : G.IsOuterplanar)
    (hδ : 2 ≤ G.minDegree) : Fintype.card V + 3 ≤ 3 * G.degreeSpreadNum 1 := by
  have hV : 2 ≤ Fintype.card V := le_trans (by decide : 2 ≤ 3)
    (three_le_card_of_two_le_minDegree hδ)
  have hpt : ∀ v : V,
      6 ≤ G.degree v +
        (if 2 ≤ G.degree v ∧ G.degree v ≤ 2 + 1 then 4 else 0) +
        (if 4 ≤ G.degree v ∧ G.degree v ≤ 4 + 1 then 2 else 0) := by
    intro v
    have hv : 2 ≤ G.degree v := le_trans hδ (G.minDegree_le_degree v)
    split_ifs <;> omega
  have hsum : ∑ _v : V, (6 : ℕ) ≤
      ∑ v : V, (G.degree v +
        (if 2 ≤ G.degree v ∧ G.degree v ≤ 2 + 1 then 4 else 0) +
        (if 4 ≤ G.degree v ∧ G.degree v ≤ 4 + 1 then 2 else 0)) :=
    Finset.sum_le_sum fun v _ ↦ hpt v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    sum_ite_degree_window] at hsum
  have hdeg := hG.sum_degrees_add_six_le hV
  have hw0 := G.degreeWindowCount_le_degreeSpreadNum 2 1
  have hw1 := G.degreeWindowCount_le_degreeSpreadNum 4 1
  omega

/-- Every finite outerplanar graph with minimum degree at least `2` satisfies
`|V| / 3 + 1 ≤ G.degreeSpreadNum 1`. -/
theorem IsOuterplanar.card_div_three_add_one_le_degreeSpreadNum_one (hG : G.IsOuterplanar)
    (hδ : 2 ≤ G.minDegree) : (Fintype.card V : ℝ) / 3 + 1 ≤ (G.degreeSpreadNum 1 : ℝ) := by
  have hnat : Fintype.card V + 3 ≤ 3 * G.degreeSpreadNum 1 :=
    hG.card_add_three_le_three_mul_degreeSpreadNum_one hδ
  have hreal : (Fintype.card V : ℝ) + 3 ≤ 3 * (G.degreeSpreadNum 1 : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Every finite outerplanar graph with minimum degree at least `2` satisfies
`4 * |V| + 6 ≤ 9 * G.degreeSpreadNum 2`. -/
theorem IsOuterplanar.four_mul_card_add_six_le_nine_mul_degreeSpreadNum_two (hG : G.IsOuterplanar)
    (hδ : 2 ≤ G.minDegree) : 4 * Fintype.card V + 6 ≤ 9 * G.degreeSpreadNum 2 := by
  have hV : 2 ≤ Fintype.card V := le_trans (by decide : 2 ≤ 3)
    (three_le_card_of_two_le_minDegree hδ)
  have hpt : ∀ v : V,
      8 ≤ G.degree v +
        (if 2 ≤ G.degree v ∧ G.degree v ≤ 2 + 2 then 6 else 0) +
        (if 5 ≤ G.degree v ∧ G.degree v ≤ 5 + 2 then 3 else 0) := by
    intro v
    have hv : 2 ≤ G.degree v := le_trans hδ (G.minDegree_le_degree v)
    split_ifs <;> omega
  have hsum : ∑ _v : V, (8 : ℕ) ≤
      ∑ v : V, (G.degree v +
        (if 2 ≤ G.degree v ∧ G.degree v ≤ 2 + 2 then 6 else 0) +
        (if 5 ≤ G.degree v ∧ G.degree v ≤ 5 + 2 then 3 else 0)) :=
    Finset.sum_le_sum fun v _ ↦ hpt v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    sum_ite_degree_window] at hsum
  have hdeg := hG.sum_degrees_add_six_le hV
  have hw0 := G.degreeWindowCount_le_degreeSpreadNum 2 2
  have hw1 := G.degreeWindowCount_le_degreeSpreadNum 5 2
  omega

/-- Every finite outerplanar graph with minimum degree at least `2` satisfies
`4 * |V| / 9 < G.degreeSpreadNum 2`. -/
theorem IsOuterplanar.four_mul_card_div_nine_lt_degreeSpreadNum_two (hG : G.IsOuterplanar)
    (hδ : 2 ≤ G.minDegree) : 4 * (Fintype.card V : ℝ) / 9 < (G.degreeSpreadNum 2 : ℝ) := by
  have hnat : 4 * Fintype.card V + 6 ≤ 9 * G.degreeSpreadNum 2 :=
    hG.four_mul_card_add_six_le_nine_mul_degreeSpreadNum_two hδ
  have hreal : 4 * (Fintype.card V : ℝ) + 6 ≤ 9 * (G.degreeSpreadNum 2 : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- For every `k ≥ 1`, any finite outerplanar graph with minimum degree at least `2` satisfies
`(k - 1) * |V| + 6 ≤ (k + 1) * G.degreeWindowCount 2 k`. -/
theorem IsOuterplanar.mul_degreeWindowCount_two_ge (hG : G.IsOuterplanar) (hδ : 2 ≤ G.minDegree)
    {k : ℕ} (hk : 1 ≤ k) :
    (k - 1) * Fintype.card V + 6 ≤ (k + 1) * G.degreeWindowCount 2 k := by
  have hV : 2 ≤ Fintype.card V := le_trans (by decide : 2 ≤ 3)
    (three_le_card_of_two_le_minDegree hδ)
  have hpt : ∀ v : V,
      k + 3 ≤ G.degree v +
        (if 2 ≤ G.degree v ∧ G.degree v ≤ 2 + k then k + 1 else 0) := by
    intro v
    have hv : 2 ≤ G.degree v := le_trans hδ (G.minDegree_le_degree v)
    split_ifs <;> omega
  have hsum : ∑ _v : V, (k + 3) ≤
      ∑ v : V, (G.degree v +
        (if 2 ≤ G.degree v ∧ G.degree v ≤ 2 + k then k + 1 else 0)) :=
    Finset.sum_le_sum fun v _ ↦ hpt v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    sum_ite_degree_window] at hsum
  have hdeg := hG.sum_degrees_add_six_le hV
  cases k with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel] at hsum ⊢
    have hmul : Fintype.card V * (m + 1 + 3) = m * Fintype.card V + 4 * Fintype.card V := by ring
    omega

/-- For every `k ≥ 1`, any finite outerplanar graph with minimum degree at least `2` satisfies
`(k - 1) * |V| + 6 ≤ (k + 1) * G.degreeSpreadNum k`. -/
theorem IsOuterplanar.mul_degreeSpreadNum_ge_of_one_le (hG : G.IsOuterplanar)
    (hδ : 2 ≤ G.minDegree) {k : ℕ} (hk : 1 ≤ k) :
    (k - 1) * Fintype.card V + 6 ≤ (k + 1) * G.degreeSpreadNum k :=
  le_trans (hG.mul_degreeWindowCount_two_ge hδ hk)
    (Nat.mul_le_mul_left (k + 1) (G.degreeWindowCount_le_degreeSpreadNum 2 k))

/-- Every finite outerplanar graph with minimum degree at least `2` satisfies
`|V| + 3 ≤ 2 * G.degreeSpreadNum 3`. -/
theorem IsOuterplanar.card_add_three_le_two_mul_degreeSpreadNum_three (hG : G.IsOuterplanar)
    (hδ : 2 ≤ G.minDegree) : Fintype.card V + 3 ≤ 2 * G.degreeSpreadNum 3 := by
  have h := hG.mul_degreeSpreadNum_ge_of_one_le hδ (k := 3) (by decide)
  omega

end OuterplanarBounds

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- On the four-vertex path `P₄`, `P₄` is a tree achieving exact equality in
`IsTree.card_add_two_le_three_mul_repetitionNumber`: `4 + 2 = 3 * rep(P₄)`. -/
theorem treeSpread_witness_pathGraph_four :
    (pathGraph 4).IsTree ∧
      Fintype.card (Fin 4) + 2 = 3 * (pathGraph 4).repetitionNumber := by
  refine ⟨isTree_pathGraph_add_one 3, ?_⟩
  rw [repetitionNumber_pathGraph_four]
  decide

/-- The four-vertex star `K_{1, 3}` is a tree achieving exact equality in
`IsTree.mul_degreeSpreadNum_ge` for `k = 1`: `1 * 4 + 2 = (1 + 1) * sp(K_{1, 3}, 1)`. -/
theorem treeSpread_witness_star_one_three
    (inst : DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj) :
    (completeBipartiteGraph (Fin 1) (Fin 3)).IsTree ∧
      1 * Fintype.card (Fin 1 ⊕ Fin 3) + 2 =
        (1 + 1) * (completeBipartiteGraph (Fin 1) (Fin 3)).degreeSpreadNum 1 := by
  have hconn : (completeBipartiteGraph (Fin 1) (Fin 3)).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach : ∀ x : Fin 1 ⊕ Fin 3,
        (completeBipartiteGraph (Fin 1) (Fin 3)).Reachable x (Sum.inl 0) := by
      intro x
      cases x with
      | inl a =>
        rw [Subsingleton.elim a 0]
      | inr b =>
        exact SimpleGraph.Adj.reachable (Or.inr ⟨rfl, rfl⟩)
    exact (hreach u).trans (hreach v).symm
  have htree : (completeBipartiteGraph (Fin 1) (Fin 3)).IsTree := by
    refine ⟨hconn, ?_⟩
    intro v p hp
    have hnot_even_ge :
        ∀ (w : Fin 1 ⊕ Fin 3) (q : (completeBipartiteGraph (Fin 1) (Fin 3)).Walk w w),
          ¬ q.IsCycle := by
      intro w q hq
      have hlen : 3 ≤ q.length := hq.three_le_length
      have hsup : q.support.tail.Nodup := hq.support_nodup
      cases q with
      | nil => simp at hlen
      | cons h₁ q₁ =>
        cases q₁ with
        | nil => simp at hlen
        | cons h₂ q₂ =>
          cases q₂ with
          | nil => simp at hlen
          | cons h₃ q₃ =>
            rename_i u₁ u₂ u₃
            have htail : (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ q₃))).support.tail =
                u₁ :: u₂ :: q₃.support := by
              simp [Walk.support]
            rw [htail] at hsup
            cases u₁ with
            | inl a₁ =>
              cases u₂ with
              | inl a₂ => exact absurd h₂ (by simp [completeBipartiteGraph])
              | inr b₂ =>
                cases u₃ with
                | inl a₃ =>
                  have ha : a₁ = a₃ := Subsingleton.elim a₁ a₃
                  subst ha
                  have hmem : Sum.inl a₁ ∈ q₃.support := Walk.start_mem_support q₃
                  exact (List.nodup_cons.mp hsup).1 (List.mem_cons_of_mem _ hmem)
                | inr b₃ => exact absurd h₃ (by simp [completeBipartiteGraph])
            | inr b₁ =>
              cases u₂ with
              | inr b₂ => exact absurd h₂ (by simp [completeBipartiteGraph])
              | inl a₂ =>
                cases u₃ with
                | inl a₃ => exact absurd h₃ (by simp [completeBipartiteGraph])
                | inr b₃ =>
                  cases w with
                  | inr b₀ => exact absurd h₁ (by simp [completeBipartiteGraph])
                  | inl a₀ =>
                    have ha : a₀ = a₂ := Subsingleton.elim a₀ a₂
                    subst ha
                    have hmem : Sum.inl a₀ ∈ q₃.support := Walk.end_mem_support q₃
                    exact (List.nodup_cons.mp (List.nodup_cons.mp hsup).2).1 hmem
    exact hnot_even_ge v p hp
  refine ⟨htree, ?_⟩
  rw [degreeSpreadNum_one_completeBipartiteGraph_one_three inst]
  decide

/-- The triangle `K₃` is an outerplanar graph with minimum degree `2` achieving exact equality in
`IsOuterplanar.sum_degrees_add_six_le` and `IsOuterplanar.mul_degreeSpreadNum_ge_of_one_le`. -/
theorem outerplanarSpread_witness_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsOuterplanar ∧
      2 ≤ (completeGraph (Fin 3)).minDegree ∧
      ∑ v : Fin 3, (completeGraph (Fin 3)).degree v + 6 = 4 * Fintype.card (Fin 3) := by
  refine ⟨isOuterplanar_completeGraph_fin_three, ?_, ?_⟩
  · decide
  · decide

/-- The four-cycle `C₄` is a non-complete outerplanar graph with minimum degree `2`, witnessing
joint satisfiability of the outerplanar minimum-degree spread bounds. -/
theorem outerplanarSpread_witness_cycleGraph_four :
    (cycleGraph 4).IsOuterplanar ∧ 2 ≤ (cycleGraph 4).minDegree := by
  refine ⟨isOuterplanar_cycleGraph_four, ?_⟩
  decide

end Witnesses

end

end SimpleGraph
