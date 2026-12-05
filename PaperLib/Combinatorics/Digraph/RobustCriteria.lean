module

public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sufficient Degree Criteria for Robust Outexpansion in Digraphs

Sufficient minimum-degree and degree-sequence criteria guaranteeing robust outexpansion for finite
directed graphs (`Digraph V`), building on `PaperLib.Combinatorics.Digraph.RobustExpander`:

- Cut-count additivity and oriented total-degree bounds (`arcCountBetween_union_left`,
  `arcCountBetween_union_right`, `IsOriented.totalDegree_le_card_sub_one`).
- Kelly–Kühn–Osthus oriented-graph criterion: `δ^+(D) + δ^-(D) + δ(D) ≥ (3 / 2 + ε) * |V|` implies
  robust `(ν, τ)`-outexpansion (`IsOriented.isRobustOutExpander_of_degree_sum`) and its
  `δ^0(D) ≥ (3 / 8 + ε) * |V|` minimum-semidegree corollaries.
- Sorted outdegree/indegree sequences (`sortedOutDegreeSeq`, `sortedInDegreeSeq`) via `Tuple.sort`,
  with monotonicity, reversal duality, isomorphism invariance, and sublevel characterizations.
- Kühn–Osthus–Treglown degree-sequence criteria (`HasKOTDegreeSeqCondition` and
  `HasSortedKOTDegreeSeqCondition`), their equivalence for `0 ≤ γ`, minimum-semidegree bound, and
  robust outexpansion (`HasKOTDegreeSeqCondition.isRobustOutExpander`), plus witnesses on `Fin 3`
  and `Fin 5`.

## Main declarations

- `Digraph.IsOriented.isRobustOutExpander_of_degree_sum`,
  `Digraph.IsOriented.isRobustOutExpander_of_minSemidegree`,
  `Digraph.IsOriented.isRobustOutExpander_of_minSemidegree_sq`
- `Digraph.sortedOutDegreeSeq`, `Digraph.sortedInDegreeSeq`,
  `Digraph.le_sortedOutDegreeSeq_iff`, `Digraph.real_le_sortedOutDegreeSeq_iff`,
  `Digraph.sortedOutDegreeSeq_zero_eq_minOutDegree`, `Digraph.Iso.sortedOutDegreeSeq_eq`
- `Digraph.HasKOTDegreeSeqCondition`, `Digraph.HasSortedKOTDegreeSeqCondition`,
  `Digraph.hasSortedKOTDegreeSeqCondition_iff_hasKOTDegreeSeqCondition`,
  `Digraph.HasKOTDegreeSeqCondition.mul_card_le_minSemidegree`,
  `Digraph.HasKOTDegreeSeqCondition.isRobustOutExpander`,
  `Digraph.HasSortedKOTDegreeSeqCondition.isRobustOutExpander`
-/

public section

open Finset

namespace Digraph

/-! ### Section 1: Directed Cut Decomposition and Oriented Degree Bounds -/

section CutAndDegreeHelpers

variable {V : Type*}

/-- Directed cut counts are additive in the first argument on disjoint vertex subsets. -/
theorem arcCountBetween_union_left [DecidableEq V] (D : Digraph V) {A₁ A₂ : Finset V}
    (h : Disjoint A₁ A₂) (B : Finset V) :
    D.arcCountBetween (A₁ ∪ A₂) B = D.arcCountBetween A₁ B + D.arcCountBetween A₂ B := by
  simp only [arcCountBetween_eq_sum_outNeighbor, sum_union h]

/-- Directed cut counts are additive in the second argument on disjoint vertex subsets. -/
theorem arcCountBetween_union_right [DecidableEq V] (D : Digraph V) (A : Finset V)
    {B₁ B₂ : Finset V} (h : Disjoint B₁ B₂) :
    D.arcCountBetween A (B₁ ∪ B₂) = D.arcCountBetween A B₁ + D.arcCountBetween A B₂ := by
  simp only [arcCountBetween_eq_sum_inNeighbor, sum_union h]

/-- The number of arcs from `A` to `B` is at most `#A * #B`. -/
theorem arcCountBetween_le_mul (D : Digraph V) (A B : Finset V) :
    D.arcCountBetween A B ≤ #A * #B := by
  classical
  rw [arcCountBetween_eq_card_filter]; exact (card_filter_le _ _).trans_eq (card_product A B)

private lemma arcCountBetween_le_mul_real (D : Digraph V) (A B : Finset V) :
    (D.arcCountBetween A B : ℝ) ≤ (#A : ℝ) * (#B : ℝ) := by
  exact_mod_cast arcCountBetween_le_mul D A B

private lemma arcCountBetween_self_le_sq_half {D : Digraph V} (hD : D.IsOriented) (A : Finset V) :
    (D.arcCountBetween A A : ℝ) ≤ (#A : ℝ) ^ 2 / 2 := by
  have hreal : (2 : ℝ) * (D.arcCountBetween A A : ℝ) ≤ (#A : ℝ) * (#A : ℝ) := by
    exact_mod_cast (two_mul_arcCountBetween_self_le hD A).trans
      (Nat.mul_le_mul_left #A (Nat.sub_le #A 1))
  nlinarith

variable [Fintype V]

/-- The sum of the minimum outdegree and minimum indegree is at most the minimum total degree. -/
theorem minOutDegree_add_minInDegree_le_minTotalDegree (D : Digraph V) :
    D.minOutDegree + D.minInDegree ≤ D.minTotalDegree := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [minOutDegree_def, minInDegree_def, Set.range_eq_empty_iff.mpr hV,
      Set.range_eq_empty_iff.mpr hV, Nat.sInf_empty]; simp
  · rw [le_minTotalDegree_iff]; intro v; rw [totalDegree_def]
    exact Nat.add_le_add (D.minOutDegree_le v) (D.minInDegree_le v)

/-- Four times the minimum semidegree is at most `δ^+(D) + δ^-(D) + δ(D)`. -/
theorem four_mul_minSemidegree_le_degree_sum (D : Digraph V) :
    4 * D.minSemidegree ≤ D.minOutDegree + D.minInDegree + D.minTotalDegree := by
  have h1 : D.minSemidegree ≤ D.minOutDegree := by rw [minSemidegree_def]; exact min_le_left _ _
  have h2 : D.minSemidegree ≤ D.minInDegree := by rw [minSemidegree_def]; exact min_le_right _ _
  have h3 := D.minOutDegree_add_minInDegree_le_minTotalDegree; omega

/-- In an oriented (asymmetric) finite digraph, every vertex has total degree at most `|V| - 1`. -/
theorem IsOriented.totalDegree_le_card_sub_one {D : Digraph V} (hD : D.IsOriented) (v : V) :
    D.totalDegree v ≤ Fintype.card V - 1 := by
  rw [totalDegree_def, outDegree_def, inDegree_def,
    ← Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h1 h2 ↦ hD.not_adj_symm h1 h2)
      (Set.toFinite _) (Set.toFinite _)]
  have hsub : D.outNeighborSet v ∪ D.inNeighborSet v ⊆ (Set.univ : Set V) \ {v} := fun w hw ↦
    ⟨Set.mem_univ w, fun h ↦ hw.elim (fun h1 ↦ hD.isLoopless.not_adj_self w (h ▸ h1))
      (fun h2 ↦ hD.isLoopless.not_adj_self w (h ▸ h2))⟩
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq ?_
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ v)) (Set.toFinite _),
    Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton]

/-- In an oriented (asymmetric) finite digraph, the minimum total degree is at most `|V| - 1`. -/
theorem IsOriented.minTotalDegree_le_card_sub_one {D : Digraph V} (hD : D.IsOriented) :
    D.minTotalDegree ≤ Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [minTotalDegree_def, Set.range_eq_empty_iff.mpr hV, Nat.sInf_empty]; exact Nat.zero_le _
  · exact (D.minTotalDegree_le (Classical.arbitrary V)).trans
      (hD.totalDegree_le_card_sub_one (Classical.arbitrary V))

end CutAndDegreeHelpers

/-! ### Section 2: Kelly–Kühn–Osthus Oriented-Graph Robust Outexpansion Criterion -/

section OrientedCriterion

variable {V : Type*} [Fintype V]

private lemma mul_le_arcCountBetween_univ_right {D : Digraph V} {A : Finset V} {c : ℝ}
    (h : ∀ u ∈ A, c ≤ (D.outDegree u : ℝ)) : (#A : ℝ) * c ≤ (D.arcCountBetween A univ : ℝ) := by
  rw [arcCountBetween_univ_right, Nat.cast_sum]
  exact (by rw [sum_const, nsmul_eq_mul] : (#A : ℝ) * c = ∑ _u ∈ A, c).trans_le (sum_le_sum h)

private lemma mul_minInDegree_le_arcCountBetween (D : Digraph V) (B : Finset V) :
    (#B : ℝ) * (D.minInDegree : ℝ) ≤ (D.arcCountBetween univ B : ℝ) := by
  simpa [arcCountBetween_reverse, minOutDegree_reverse] using
    mul_le_arcCountBetween_univ_right (D := D.reverse) (A := B) (c := (D.reverse.minOutDegree : ℝ))
      fun u _ ↦ Nat.cast_le.mpr (D.reverse.minOutDegree_le u)

private lemma arcCountBetween_le_mul_card_of_disjoint_robustOut {D : Digraph V} {ν : ℝ}
    {S T : Finset V} (hT : Disjoint T (D.robustOutNeighborhood ν S)) :
    (D.arcCountBetween S T : ℝ) ≤ ν * (Fintype.card V : ℝ) * (#T : ℝ) := by
  rw [arcCountBetween_eq_sum_inNeighbor, Nat.cast_sum]
  calc ∑ v ∈ T, ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ)
      ≤ ∑ _v ∈ T, (ν * (Fintype.card V : ℝ)) := sum_le_sum fun v hv ↦
          (not_le.mp (mem_robustOutNeighborhood_iff.not.mp (Finset.disjoint_left.mp hT hv))).le
    _ = ν * (Fintype.card V : ℝ) * (#T : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring

private lemma robustOutNeighborhood_eq_univ_of_nonpos {D : Digraph V} {ν : ℝ} (hν : ν ≤ 0)
    (S : Finset V) : D.robustOutNeighborhood ν S = univ := by
  ext v; simp only [mem_robustOutNeighborhood_iff, mem_univ, iff_true]
  exact (mul_nonpos_of_nonpos_of_nonneg hν (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)

private lemma card_sdiff_add_card_eq_card_univ_real [DecidableEq V] (R : Finset V) :
    (#(univ \ R) : ℝ) + (#R : ℝ) = (Fintype.card V : ℝ) := by
  exact_mod_cast (by
    rw [card_sdiff_of_subset (subset_univ R), card_univ]
    exact Nat.sub_add_cancel (card_le_univ R) : #(univ \ R) + #R = Fintype.card V)

private lemma arcCountBetween_univ_right_three [DecidableEq V] (D : Digraph V) (A S R : Finset V) :
    (D.arcCountBetween A univ : ℝ) = (D.arcCountBetween A (S ∩ R) : ℝ) +
      (D.arcCountBetween A (R \ S) : ℝ) + (D.arcCountBetween A (univ \ R) : ℝ) := by
  have hd : Disjoint (S ∩ R) (R \ S) :=
    disjoint_left.mpr fun _ h1 h2 ↦ (mem_sdiff.mp h2).2 (mem_inter.mp h1).1
  exact_mod_cast (show D.arcCountBetween A univ = D.arcCountBetween A (S ∩ R) +
      D.arcCountBetween A (R \ S) + D.arcCountBetween A (univ \ R) by
    conv_lhs => rw [← union_sdiff_of_subset (subset_univ R)]
    rw [arcCountBetween_union_right D A disjoint_sdiff]
    conv_lhs => lhs; rw [← sdiff_union_inter R S, union_comm (R \ S), inter_comm R S]
    rw [arcCountBetween_union_right D A hd])

private lemma arcCountBetween_univ_left_three [DecidableEq V] (D : Digraph V) (B S R : Finset V) :
    (D.arcCountBetween univ B : ℝ) = (D.arcCountBetween S B : ℝ) +
      (D.arcCountBetween (R \ S) B : ℝ) + (D.arcCountBetween (univ \ (S ∪ R)) B : ℝ) := by
  exact_mod_cast (show D.arcCountBetween univ B = D.arcCountBetween S B +
      D.arcCountBetween (R \ S) B + D.arcCountBetween (univ \ (S ∪ R)) B by
    conv_lhs => rw [← union_sdiff_of_subset (subset_univ (S ∪ R))]
    rw [arcCountBetween_union_left D disjoint_sdiff B]
    conv_lhs => lhs; rw [← union_sdiff_self_eq_union (s := S) (t := R)]
    rw [arcCountBetween_union_left D disjoint_sdiff B])

private lemma oriented_partition_sum [DecidableEq V] (S R : Finset V) :
    (#(S \ R) : ℝ) + (#(S ∩ R) : ℝ) + (#(R \ S) : ℝ) + (#(univ \ (S ∪ R)) : ℝ) =
      (Fintype.card V : ℝ) := by
  have h1 := card_sdiff_add_card_inter S R
  have h2 : #S + #(R \ S) = #(S ∪ R) := by
    rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
  linarith [card_sdiff_add_card_eq_card_univ_real (S ∪ R),
    (by exact_mod_cast (show #(S \ R) + #(S ∩ R) + #(R \ S) = #(S ∪ R) by omega) :
      (#(S \ R) : ℝ) + (#(S ∩ R) : ℝ) + (#(R \ S) : ℝ) = (#(S ∪ R) : ℝ))]

private lemma arcCountBetween_subset_compl_le [DecidableEq V] {D : Digraph V} {ν : ℝ}
    (hν0 : 0 < ν) {S R A : Finset V} (hAS : A ⊆ S)
    (hR : ∀ T, Disjoint T R → (D.arcCountBetween S T : ℝ) ≤ ν * (Fintype.card V : ℝ) * (#T : ℝ)) :
    (D.arcCountBetween A (univ \ R) : ℝ) ≤ ν * (Fintype.card V : ℝ) ^ 2 := by
  have h1 : (D.arcCountBetween A (univ \ R) : ℝ) ≤ (D.arcCountBetween S (univ \ R) : ℝ) :=
    Nat.cast_le.mpr (arcCountBetween_mono_left D hAS _)
  have hC : (#(univ \ R) : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr ((card_le_univ _).trans_eq card_univ)
  linarith [hR (univ \ R) disjoint_sdiff_self_left,
    mul_le_mul_of_nonneg_left hC (show 0 ≤ ν * (Fintype.card V : ℝ) by positivity),
    show ν * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) = ν * (Fintype.card V : ℝ) ^ 2 by ring]

private lemma nu_sq_le_two_nu_div_tau_mul {ν τ x : ℝ} (hν0 : 0 < ν) (hτ0 : 0 < τ)
    (hx : τ * (Fintype.card V : ℝ) / 2 ≤ x) :
    ν * (Fintype.card V : ℝ) ^ 2 ≤ (2 * ν * (Fintype.card V : ℝ) / τ) * x :=
  (show (2 * ν * (Fintype.card V : ℝ) / τ) * (τ * (Fintype.card V : ℝ) / 2) =
    ν * (Fintype.card V : ℝ) ^ 2 by field_simp [hτ0.ne']) ▸
    mul_le_mul_of_nonneg_left hx (by positivity)

private lemma minOutDegree_le_of_oriented_partition [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) {ν τ : ℝ} (hν0 : 0 < ν) (hτ0 : 0 < τ)
    (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ)) {S R : Finset V}
    (hS_low : τ * (Fintype.card V : ℝ) ≤ (#S : ℝ))
    (hR : ∀ T, Disjoint T R → (D.arcCountBetween S T : ℝ) ≤ ν * (Fintype.card V : ℝ) * (#T : ℝ)) :
    (D.minOutDegree : ℝ) ≤ (#(S ∩ R) : ℝ) / 2 + (#(R \ S) : ℝ) +
      τ * (Fintype.card V : ℝ) / 4 + 2 * ν * (Fintype.card V : ℝ) / τ := by
  by_cases hY : τ * (Fintype.card V : ℝ) / 2 ≤ (#(S ∩ R) : ℝ)
  · have hmul : (#(S ∩ R) : ℝ) * (D.minOutDegree : ℝ) ≤ (#(S ∩ R) : ℝ) *
        ((#(S ∩ R) : ℝ) / 2 + (#(R \ S) : ℝ) + 2 * ν * (Fintype.card V : ℝ) / τ) := by
      linarith [mul_le_arcCountBetween_univ_right (D := D) (A := S ∩ R)
        (c := (D.minOutDegree : ℝ)) (fun u _ ↦ Nat.cast_le.mpr (D.minOutDegree_le u)),
        arcCountBetween_univ_right_three D (S ∩ R) S R, arcCountBetween_self_le_sq_half hD (S ∩ R),
        arcCountBetween_le_mul_real D (S ∩ R) (R \ S),
        arcCountBetween_subset_compl_le hν0 (A := S ∩ R) inter_subset_left hR,
        nu_sq_le_two_nu_div_tau_mul (V := V) hν0 hτ0 hY]
    linarith [le_of_mul_le_mul_left hmul (lt_of_lt_of_le (by positivity) hY),
      show 0 ≤ τ * (Fintype.card V : ℝ) / 4 by positivity]
  · push Not at hY
    have hmul : (#S : ℝ) * (D.minOutDegree : ℝ) ≤ (#S : ℝ) *
        ((#(S ∩ R) : ℝ) + (#(R \ S) : ℝ) + 2 * ν * (Fintype.card V : ℝ) / τ) := by
      linarith [mul_le_arcCountBetween_univ_right (D := D) (A := S) (c := (D.minOutDegree : ℝ))
        (fun u _ ↦ Nat.cast_le.mpr (D.minOutDegree_le u)),
        arcCountBetween_univ_right_three D S S R, arcCountBetween_le_mul_real D S (S ∩ R),
        arcCountBetween_le_mul_real D S (R \ S),
        arcCountBetween_subset_compl_le hν0 (A := S) Subset.rfl hR,
        nu_sq_le_two_nu_div_tau_mul (V := V) (x := (#S : ℝ)) hν0 hτ0 (by linarith)]
    linarith [le_of_mul_le_mul_left hmul (lt_of_lt_of_le (by positivity) hS_low)]

private lemma minInDegree_le_of_oriented_partition [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) {ν τ : ℝ} (hτ0 : 0 < τ) (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ))
    {S R : Finset V} (hcompl_pos : (0 : ℝ) < (#(univ \ R) : ℝ))
    (hR : ∀ T, Disjoint T R → (D.arcCountBetween S T : ℝ) ≤ ν * (Fintype.card V : ℝ) * (#T : ℝ)) :
    (D.minInDegree : ℝ) ≤ (#(univ \ (S ∪ R)) : ℝ) / 2 + (#(R \ S) : ℝ) +
      τ * (Fintype.card V : ℝ) / 4 + ν * (Fintype.card V : ℝ) := by
  by_cases hW : τ * (Fintype.card V : ℝ) / 2 ≤ (#(univ \ (S ∪ R)) : ℝ)
  · have hmul : (#(univ \ (S ∪ R)) : ℝ) * (D.minInDegree : ℝ) ≤ (#(univ \ (S ∪ R)) : ℝ) *
        ((#(univ \ (S ∪ R)) : ℝ) / 2 + (#(R \ S) : ℝ) + ν * (Fintype.card V : ℝ)) := by
      linarith [mul_minInDegree_le_arcCountBetween D (univ \ (S ∪ R)),
        arcCountBetween_univ_left_three D (univ \ (S ∪ R)) S R,
        hR (univ \ (S ∪ R))
          (disjoint_left.mpr fun _ hW' hR' ↦ (mem_sdiff.mp hW').2 (mem_union_right S hR')),
        arcCountBetween_le_mul_real D (R \ S) (univ \ (S ∪ R)),
        arcCountBetween_self_le_sq_half hD (univ \ (S ∪ R))]
    linarith [le_of_mul_le_mul_left hmul (lt_of_lt_of_le (by positivity) hW),
      show 0 ≤ τ * (Fintype.card V : ℝ) / 4 by positivity]
  · push Not at hW
    have hmul : (#(univ \ R) : ℝ) * (D.minInDegree : ℝ) ≤ (#(univ \ R) : ℝ) *
        ((#(univ \ (S ∪ R)) : ℝ) + (#(R \ S) : ℝ) + ν * (Fintype.card V : ℝ)) := by
      linarith [mul_minInDegree_le_arcCountBetween D (univ \ R),
        arcCountBetween_univ_left_three D (univ \ R) S R, hR (univ \ R) disjoint_sdiff_self_left,
        arcCountBetween_le_mul_real D (R \ S) (univ \ R),
        arcCountBetween_le_mul_real D (univ \ (S ∪ R)) (univ \ R)]
    linarith [le_of_mul_le_mul_left hmul hcompl_pos]

private lemma minTotalDegree_le_of_oriented_partition [DecidableEq V] {D : Digraph V}
    (hD : D.IsOriented) {ν τ : ℝ} (hν0 : 0 < ν) (hτ0 : 0 < τ)
    (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ)) (S R : Finset V)
    (hR : ∀ T, Disjoint T R → (D.arcCountBetween S T : ℝ) ≤ ν * (Fintype.card V : ℝ) * (#T : ℝ)) :
    (D.minTotalDegree : ℝ) ≤ (Fintype.card V : ℝ) - (#(S \ R) : ℝ) +
      τ * (Fintype.card V : ℝ) / 2 + ν * (Fintype.card V : ℝ) +
      2 * ν * (Fintype.card V : ℝ) / τ := by
  by_cases hX : τ * (Fintype.card V : ℝ) / 2 ≤ (#(S \ R) : ℝ)
  · have hlb : (#(S \ R) : ℝ) * (D.minTotalDegree : ℝ) ≤
        (D.arcCountBetween (S \ R) univ : ℝ) + (D.arcCountBetween univ (S \ R) : ℝ) := by
      rw [arcCountBetween_univ_right, arcCountBetween_univ_left, Nat.cast_sum, Nat.cast_sum,
        ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v _ ↦ by
        exact_mod_cast (by simpa [totalDegree_def] using D.minTotalDegree_le v :
          D.minTotalDegree ≤ D.outDegree v + D.inDegree v)
    have hXZ : (D.arcCountBetween (S \ R) (R \ S) : ℝ) + (D.arcCountBetween (R \ S) (S \ R) : ℝ) ≤
        (#(S \ R) : ℝ) * (#(R \ S) : ℝ) := by exact_mod_cast arcCountBetween_add_symm_le_mul hD _ _
    have hsum : (#(S ∩ R) : ℝ) + (#(R \ S) : ℝ) + (#(univ \ (S ∪ R)) : ℝ) =
        (Fintype.card V : ℝ) - (#(S \ R) : ℝ) := by linarith [oriented_partition_sum S R]
    have hmul : (#(S \ R) : ℝ) * (D.minTotalDegree : ℝ) ≤ (#(S \ R) : ℝ) *
        ((Fintype.card V : ℝ) - (#(S \ R) : ℝ) + ν * (Fintype.card V : ℝ) +
          2 * ν * (Fintype.card V : ℝ) / τ) := by
      linarith [arcCountBetween_univ_right_three D (S \ R) S R,
        arcCountBetween_univ_left_three D (S \ R) S R,
        arcCountBetween_le_mul_real D (S \ R) (S ∩ R),
        arcCountBetween_le_mul_real D (univ \ (S ∪ R)) (S \ R),
        hR (S \ R) disjoint_sdiff_self_left,
        arcCountBetween_subset_compl_le hν0 (A := S \ R) sdiff_subset hR,
        nu_sq_le_two_nu_div_tau_mul (V := V) hν0 hτ0 hX,
        show (#(S \ R) : ℝ) * (#(S ∩ R) : ℝ) + (#(S \ R) : ℝ) * (#(R \ S) : ℝ) +
          (#(univ \ (S ∪ R)) : ℝ) * (#(S \ R) : ℝ) =
          (#(S \ R) : ℝ) * ((Fintype.card V : ℝ) - (#(S \ R) : ℝ)) by rw [← hsum]; ring]
    linarith [le_of_mul_le_mul_left hmul (lt_of_lt_of_le (by positivity) hX),
      show 0 ≤ τ * (Fintype.card V : ℝ) / 2 by positivity]
  · push Not at hX
    have hle : (D.minTotalDegree : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hD.minTotalDegree_le_card_sub_one.trans (Nat.sub_le _ 1)
    linarith [show 0 ≤ ν * (Fintype.card V : ℝ) by positivity,
      show 0 ≤ 2 * ν * (Fintype.card V : ℝ) / τ by positivity]

/-- **Kelly–Kühn–Osthus oriented-graph robust outexpansion criterion**: if `D` is a finite oriented
graph with `δ^+(D) + δ^-(D) + δ(D) ≥ (3 / 2 + ε) * |V|`, and `0 < τ ≤ ε / 2` and `ν ≤ τ ^ 2 / 8`,
then `D` is a robust `(ν, τ)`-out-expander. -/
theorem IsOriented.isRobustOutExpander_of_degree_sum {D : Digraph V} (hD : D.IsOriented)
    {ν τ ε : ℝ} (hτ0 : 0 < τ) (hντ : ν ≤ τ ^ 2 / 8) (hτε : τ ≤ ε / 2)
    (hdeg : 3 * (Fintype.card V : ℝ) / 2 + ε * (Fintype.card V : ℝ) ≤
      (D.minOutDegree : ℝ) + (D.minInDegree : ℝ) + (D.minTotalDegree : ℝ)) :
    D.IsRobustOutExpander ν τ := by
  classical
  rw [isRobustOutExpander_iff]; intro S hS_low hS_high
  rcases isEmpty_or_nonempty V with hV | hV
  · have hS0 : #S = 0 := Nat.eq_zero_of_le_zero ((card_le_univ S).trans_eq (by simp)); simp [hS0]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hτ_half : τ ≤ 1 / 2 := by nlinarith
  by_cases hν0 : ν ≤ 0
  · rw [robustOutNeighborhood_eq_univ_of_nonpos hν0 S, card_univ]; nlinarith
  push Not at hν0; by_contra hlt; push Not at hlt
  set R : Finset V := D.robustOutNeighborhood ν S
  have hR : ∀ T, Disjoint T R → (D.arcCountBetween S T : ℝ) ≤ ν * (Fintype.card V : ℝ) * (#T : ℝ) :=
    fun _ hT ↦ arcCountBetween_le_mul_card_of_disjoint_robustOut hT
  have hS_eq : (#S : ℝ) = (#(S \ R) : ℝ) + (#(S ∩ R) : ℝ) := by
    exact_mod_cast (card_sdiff_add_card_inter S R).symm
  have hR_eq : (#R : ℝ) = (#(S ∩ R) : ℝ) + (#(R \ S) : ℝ) := by
    have h := card_sdiff_add_card_inter R S; rw [inter_comm] at h
    exact_mod_cast (show #R = #(S ∩ R) + #(R \ S) by omega)
  have hcompl_pos : (0 : ℝ) < (#(univ \ R) : ℝ) := by
    have := card_sdiff_add_card_eq_card_univ_real R; have : ν < τ := by nlinarith
    nlinarith
  linarith [minOutDegree_le_of_oriented_partition hD hν0 hτ0 hn_pos hS_low hR,
    minInDegree_le_of_oriented_partition hD hτ0 hn_pos hcompl_pos hR,
    minTotalDegree_le_of_oriented_partition hD hν0 hτ0 hn_pos S R hR,
    oriented_partition_sum S R,
    (div_le_iff₀ hτ0).mpr (by nlinarith :
      2 * ν * (Fintype.card V : ℝ) ≤ (τ / 4) * (Fintype.card V : ℝ) * τ),
    mul_lt_mul_of_pos_right (by nlinarith : (7 / 2) * ν < τ / 2) hn_pos,
    mul_le_mul_of_nonneg_right (by linarith : 2 * τ ≤ ε) hn_pos.le]

/-- **Minimum-semidegree oriented-graph robust outexpansion criterion**: if `D` is a finite
oriented graph with `δ^0(D) ≥ (3 / 8 + ε) * |V|`, and `0 < τ ≤ 2 * ε` and `ν ≤ τ ^ 2 / 8`, then
`D` is a robust `(ν, τ)`-out-expander. -/
theorem IsOriented.isRobustOutExpander_of_minSemidegree {D : Digraph V} (hD : D.IsOriented)
    {ν τ ε : ℝ} (hτ0 : 0 < τ) (hντ : ν ≤ τ ^ 2 / 8) (hτε : τ ≤ 2 * ε)
    (hdeg : (3 / 8 + ε) * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ)) :
    D.IsRobustOutExpander ν τ := by
  have h4 : (4 : ℝ) * (D.minSemidegree : ℝ) ≤
      (D.minOutDegree : ℝ) + (D.minInDegree : ℝ) + (D.minTotalDegree : ℝ) := by
    exact_mod_cast D.four_mul_minSemidegree_le_degree_sum
  exact hD.isRobustOutExpander_of_degree_sum (ε := 4 * ε) hτ0 hντ (by linarith) (by linarith)

/-- Direct `(ε ^ 2 / 2, 2 * ε)` specialization of `IsOriented.isRobustOutExpander_of_minSemidegree`
for oriented graphs with `δ^0(D) ≥ (3 / 8 + ε) * |V|` and `0 < ε`. -/
theorem IsOriented.isRobustOutExpander_of_minSemidegree_sq {D : Digraph V} (hD : D.IsOriented)
    {ε : ℝ} (hε0 : 0 < ε) (hdeg : (3 / 8 + ε) * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ)) :
    D.IsRobustOutExpander (ε ^ 2 / 2) (2 * ε) :=
  hD.isRobustOutExpander_of_minSemidegree (by linarith) (by nlinarith) le_rfl hdeg

end OrientedCriterion

/-! ### Section 3: Sorted Outdegree and Indegree Sequences -/

section SortedDegreeSequences

variable {V : Type*} [Fintype V]

/-- The nondecreasing outdegree sequence `d_0^+ ≤ d_1^+ ≤ ⋯ ≤ d_{n-1}^+` of a finite digraph `D`
indexed by `Fin (Fintype.card V)`. -/
noncomputable def sortedOutDegreeSeq (D : Digraph V) : Fin (Fintype.card V) → ℕ :=
  (D.outDegree ∘ (Fintype.equivFin V).symm) ∘ Tuple.sort (D.outDegree ∘ (Fintype.equivFin V).symm)

lemma sortedOutDegreeSeq_def (D : Digraph V) :
    D.sortedOutDegreeSeq = (D.outDegree ∘ (Fintype.equivFin V).symm) ∘
      Tuple.sort (D.outDegree ∘ (Fintype.equivFin V).symm) := by rfl

/-- The nondecreasing indegree sequence `d_0^- ≤ d_1^- ≤ ⋯ ≤ d_{n-1}^-` of a finite digraph `D`,
defined as the sorted outdegree sequence of `D.reverse`. -/
noncomputable def sortedInDegreeSeq (D : Digraph V) : Fin (Fintype.card V) → ℕ :=
  D.reverse.sortedOutDegreeSeq

lemma sortedInDegreeSeq_def (D : Digraph V) :
    D.sortedInDegreeSeq = D.reverse.sortedOutDegreeSeq := by rfl

@[simp] theorem sortedOutDegreeSeq_reverse (D : Digraph V) :
    D.reverse.sortedOutDegreeSeq = D.sortedInDegreeSeq := by rfl

@[simp] theorem sortedInDegreeSeq_reverse (D : Digraph V) :
    D.reverse.sortedInDegreeSeq = D.sortedOutDegreeSeq := by
  rw [sortedInDegreeSeq_def, reverse_reverse]

/-- `D.sortedOutDegreeSeq` is independent of the enumeration `e : V ≃ Fin (Fintype.card V)`. -/
theorem sortedOutDegreeSeq_eq_comp_sort (D : Digraph V) (e : V ≃ Fin (Fintype.card V)) :
    D.sortedOutDegreeSeq = (D.outDegree ∘ e.symm) ∘ Tuple.sort (D.outDegree ∘ e.symm) := by
  rw [sortedOutDegreeSeq_def, show D.outDegree ∘ e.symm =
      (D.outDegree ∘ (Fintype.equivFin V).symm) ∘ (e.symm.trans (Fintype.equivFin V)) by ext; simp,
    Tuple.comp_perm_comp_sort_eq_comp_sort]

/-- `D.sortedInDegreeSeq` is independent of the enumeration `e : V ≃ Fin (Fintype.card V)`. -/
theorem sortedInDegreeSeq_eq_comp_sort (D : Digraph V) (e : V ≃ Fin (Fintype.card V)) :
    D.sortedInDegreeSeq = (D.inDegree ∘ e.symm) ∘ Tuple.sort (D.inDegree ∘ e.symm) := by
  rw [sortedInDegreeSeq_def, sortedOutDegreeSeq_eq_comp_sort D.reverse e,
    show D.reverse.outDegree ∘ e.symm = D.inDegree ∘ e.symm from
      funext fun i ↦ outDegree_reverse D (e.symm i)]

/-- The sorted outdegree sequence of a finite digraph is nondecreasing. -/
theorem monotone_sortedOutDegreeSeq (D : Digraph V) : Monotone D.sortedOutDegreeSeq := by
  rw [sortedOutDegreeSeq_def]; exact Tuple.monotone_sort _

/-- The sorted indegree sequence of a finite digraph is nondecreasing. -/
theorem monotone_sortedInDegreeSeq (D : Digraph V) : Monotone D.sortedInDegreeSeq := by
  rw [sortedInDegreeSeq_def]; exact monotone_sortedOutDegreeSeq D.reverse

/-- Strict upper-bound characterization of `sortedOutDegreeSeq` via the sublevel vertex count. -/
theorem sortedOutDegreeSeq_lt_iff {D : Digraph V} {i : Fin (Fintype.card V)} {k : ℕ} :
    D.sortedOutDegreeSeq i < k ↔ i.val < #{v : V | D.outDegree v < k} := by
  rw [← Tuple.lt_card_lt_iff_apply_lt_of_monotone D.monotone_sortedOutDegreeSeq]
  suffices #{j : Fin (Fintype.card V) | D.sortedOutDegreeSeq j < k} =
      #{v : V | D.outDegree v < k} by rw [this]
  let e := Fintype.equivFin V; let σ := Tuple.sort (D.outDegree ∘ e.symm)
  exact Finset.card_equiv (σ.trans e.symm) fun _ ↦ by simp [sortedOutDegreeSeq_def, e, σ]

/-- Lower-bound characterization of `sortedOutDegreeSeq` via the sublevel vertex count. -/
theorem le_sortedOutDegreeSeq_iff {D : Digraph V} {i : Fin (Fintype.card V)} {k : ℕ} :
    k ≤ D.sortedOutDegreeSeq i ↔ #{v : V | D.outDegree v < k} ≤ i.val := by
  rw [← not_lt, sortedOutDegreeSeq_lt_iff, not_lt]

/-- Real lower-bound characterization of `sortedOutDegreeSeq` via `Set.ncard`. -/
theorem real_le_sortedOutDegreeSeq_iff {D : Digraph V} {i : Fin (Fintype.card V)} {r : ℝ} :
    r ≤ (D.sortedOutDegreeSeq i : ℝ) ↔ ({v : V | (D.outDegree v : ℝ) < r}).ncard ≤ i.val := by
  have hnc : ({v : V | (D.outDegree v : ℝ) < r}).ncard = #{v : V | D.outDegree v < ⌈r⌉₊} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [Nat.lt_ceil]
  rw [← Nat.ceil_le, le_sortedOutDegreeSeq_iff, hnc]

/-- Strict upper-bound characterization of `sortedInDegreeSeq` via the sublevel vertex count. -/
theorem sortedInDegreeSeq_lt_iff {D : Digraph V} {i : Fin (Fintype.card V)} {k : ℕ} :
    D.sortedInDegreeSeq i < k ↔ i.val < #{v : V | D.inDegree v < k} := by
  rw [sortedInDegreeSeq_def, sortedOutDegreeSeq_lt_iff]; simp only [outDegree_reverse]

/-- Lower-bound characterization of `sortedInDegreeSeq` via the sublevel vertex count. -/
theorem le_sortedInDegreeSeq_iff {D : Digraph V} {i : Fin (Fintype.card V)} {k : ℕ} :
    k ≤ D.sortedInDegreeSeq i ↔ #{v : V | D.inDegree v < k} ≤ i.val := by
  rw [← not_lt, sortedInDegreeSeq_lt_iff, not_lt]

/-- Real lower-bound characterization of `sortedInDegreeSeq` via `Set.ncard`. -/
theorem real_le_sortedInDegreeSeq_iff {D : Digraph V} {i : Fin (Fintype.card V)} {r : ℝ} :
    r ≤ (D.sortedInDegreeSeq i : ℝ) ↔ ({v : V | (D.inDegree v : ℝ) < r}).ncard ≤ i.val := by
  rw [sortedInDegreeSeq_def, real_le_sortedOutDegreeSeq_iff]; simp only [outDegree_reverse]

/-- The `0`-th entry of `D.sortedOutDegreeSeq` equals `D.minOutDegree` on nonempty vertex types. -/
theorem sortedOutDegreeSeq_zero_eq_minOutDegree [Nonempty V] (D : Digraph V) :
    D.sortedOutDegreeSeq ⟨0, Fintype.card_pos⟩ = D.minOutDegree := by
  refine le_antisymm (Nat.le_of_not_lt fun h ↦ ?_)
    (by rw [sortedOutDegreeSeq_def]; exact D.minOutDegree_le _)
  have hcard : #{v : V | D.outDegree v < D.sortedOutDegreeSeq ⟨0, Fintype.card_pos⟩} = 0 :=
    Nat.eq_zero_of_le_zero (le_sortedOutDegreeSeq_iff.mp le_rfl)
  obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.outDegree)
  exact (card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, by rwa [hv, ← minOutDegree_def]⟩⟩).ne' hcard

/-- The `0`-th entry of `D.sortedInDegreeSeq` equals `D.minInDegree` on nonempty vertex types. -/
theorem sortedInDegreeSeq_zero_eq_minInDegree [Nonempty V] (D : Digraph V) :
    D.sortedInDegreeSeq ⟨0, Fintype.card_pos⟩ = D.minInDegree := by
  rw [sortedInDegreeSeq_def, sortedOutDegreeSeq_zero_eq_minOutDegree, minOutDegree_reverse]

@[simp] theorem sortedOutDegreeSeq_bot (i : Fin (Fintype.card V)) :
    (⊥ : Digraph V).sortedOutDegreeSeq i = 0 := by rw [sortedOutDegreeSeq_def]; simp

@[simp] theorem sortedInDegreeSeq_bot (i : Fin (Fintype.card V)) :
    (⊥ : Digraph V).sortedInDegreeSeq i = 0 := by
  rw [sortedInDegreeSeq_def, reverse_bot, sortedOutDegreeSeq_bot]

/-- Digraph isomorphisms preserve the sorted outdegree sequence. -/
theorem Iso.sortedOutDegreeSeq_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (i : Fin (Fintype.card V)) :
    D.sortedOutDegreeSeq i = E.sortedOutDegreeSeq (i.cast (Fintype.card_congr φ.toEquiv)) := by
  have hcard : ∀ k, #{v : V | D.outDegree v < k} = #{w : W | E.outDegree w < k} := fun k ↦
    Finset.card_equiv φ.toEquiv fun v ↦ by simp [φ.outDegree_eq v]
  exact le_antisymm
    (le_sortedOutDegreeSeq_iff.mpr <| by
      rw [Fin.val_cast, ← hcard]; exact le_sortedOutDegreeSeq_iff.mp le_rfl)
    (le_sortedOutDegreeSeq_iff.mpr <| by
      rw [hcard]; exact le_sortedOutDegreeSeq_iff.mp (le_refl (E.sortedOutDegreeSeq (i.cast _))))

/-- Digraph isomorphisms preserve the sorted indegree sequence. -/
theorem Iso.sortedInDegreeSeq_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (i : Fin (Fintype.card V)) :
    D.sortedInDegreeSeq i = E.sortedInDegreeSeq (i.cast (Fintype.card_congr φ.toEquiv)) :=
  Iso.sortedOutDegreeSeq_eq (⟨φ.toEquiv, φ.map_rel_iff'⟩ : D.reverse.Iso E.reverse) i

end SortedDegreeSequences

/-! ### Section 4: Kühn–Osthus–Treglown Degree-Sequence Criterion -/

section KOTDegreeSequence

variable {V : Type*} [Fintype V]

/-- The Kühn–Osthus–Treglown approximate Nash–Williams degree-sequence condition with parameter
`γ` (cardinality form): for every integer `1 ≤ i < |V| / 2`, either fewer than `i` vertices have
outdegree `< i + γ * |V|` or fewer than `|V| - i - γ * |V|` vertices have indegree `< |V| - i`,
and symmetrically with outdegree and indegree interchanged. -/
def HasKOTDegreeSeqCondition (D : Digraph V) (γ : ℝ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → (i : ℝ) < (Fintype.card V : ℝ) / 2 →
    ((({v : V | (D.outDegree v : ℝ) < (i : ℝ) + γ * (Fintype.card V : ℝ)}).ncard < i ∨
      (({v : V | D.inDegree v < Fintype.card V - i}).ncard : ℝ) <
        (Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ)) ∧
     (({v : V | (D.inDegree v : ℝ) < (i : ℝ) + γ * (Fintype.card V : ℝ)}).ncard < i ∨
      (({v : V | D.outDegree v < Fintype.card V - i}).ncard : ℝ) <
        (Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ)))

theorem hasKOTDegreeSeqCondition_def {D : Digraph V} {γ : ℝ} :
    D.HasKOTDegreeSeqCondition γ =
      ∀ i : ℕ, 1 ≤ i → (i : ℝ) < (Fintype.card V : ℝ) / 2 →
        ((({v : V | (D.outDegree v : ℝ) < (i : ℝ) + γ * (Fintype.card V : ℝ)}).ncard < i ∨
          (({v : V | D.inDegree v < Fintype.card V - i}).ncard : ℝ) <
            (Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ)) ∧
         (({v : V | (D.inDegree v : ℝ) < (i : ℝ) + γ * (Fintype.card V : ℝ)}).ncard < i ∨
          (({v : V | D.outDegree v < Fintype.card V - i}).ncard : ℝ) <
            (Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ))) := by rfl

@[grind =] theorem hasKOTDegreeSeqCondition_iff {D : Digraph V} {γ : ℝ} :
    D.HasKOTDegreeSeqCondition γ ↔
      ∀ i : ℕ, 1 ≤ i → (i : ℝ) < (Fintype.card V : ℝ) / 2 →
        ((({v : V | (D.outDegree v : ℝ) < (i : ℝ) + γ * (Fintype.card V : ℝ)}).ncard < i ∨
          (({v : V | D.inDegree v < Fintype.card V - i}).ncard : ℝ) <
            (Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ)) ∧
         (({v : V | (D.inDegree v : ℝ) < (i : ℝ) + γ * (Fintype.card V : ℝ)}).ncard < i ∨
          (({v : V | D.outDegree v < Fintype.card V - i}).ncard : ℝ) <
            (Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ))) := Iff.rfl

/-- The Kühn–Osthus–Treglown approximate Nash–Williams degree-sequence condition stated directly
via the sorted outdegree and indegree sequences `D.sortedOutDegreeSeq` and
`D.sortedInDegreeSeq`. -/
def HasSortedKOTDegreeSeqCondition (D : Digraph V) (γ : ℝ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → (hi : (i : ℝ) < (Fintype.card V : ℝ) / 2) →
    let hi' : i - 1 < Fintype.card V := Nat.sub_lt_of_lt (Nat.cast_lt.mp
      (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)] : (i : ℝ) < (Fintype.card V : ℝ)))
    let k : ℕ := ⌈(Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ)⌉₊
    (((i : ℝ) + γ * (Fintype.card V : ℝ) ≤ (D.sortedOutDegreeSeq ⟨i - 1, hi'⟩ : ℝ) ∨
      ∃ (hk : 0 < k) (hkn : k ≤ Fintype.card V),
        Fintype.card V - i ≤ D.sortedInDegreeSeq ⟨k - 1, by omega⟩) ∧
     ((i : ℝ) + γ * (Fintype.card V : ℝ) ≤ (D.sortedInDegreeSeq ⟨i - 1, hi'⟩ : ℝ) ∨
      ∃ (hk : 0 < k) (hkn : k ≤ Fintype.card V),
        Fintype.card V - i ≤ D.sortedOutDegreeSeq ⟨k - 1, by omega⟩))

theorem hasSortedKOTDegreeSeqCondition_def {D : Digraph V} {γ : ℝ} :
    D.HasSortedKOTDegreeSeqCondition γ =
      ∀ i : ℕ, 1 ≤ i → (hi : (i : ℝ) < (Fintype.card V : ℝ) / 2) →
        let hi' : i - 1 < Fintype.card V := Nat.sub_lt_of_lt (Nat.cast_lt.mp (by
          linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)] : (i : ℝ) < (Fintype.card V : ℝ)))
        let k : ℕ := ⌈(Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ)⌉₊
        (((i : ℝ) + γ * (Fintype.card V : ℝ) ≤ (D.sortedOutDegreeSeq ⟨i - 1, hi'⟩ : ℝ) ∨
          ∃ (hk : 0 < k) (hkn : k ≤ Fintype.card V),
            Fintype.card V - i ≤ D.sortedInDegreeSeq ⟨k - 1, by omega⟩) ∧
         ((i : ℝ) + γ * (Fintype.card V : ℝ) ≤ (D.sortedInDegreeSeq ⟨i - 1, hi'⟩ : ℝ) ∨
          ∃ (hk : 0 < k) (hkn : k ≤ Fintype.card V),
            Fintype.card V - i ≤ D.sortedOutDegreeSeq ⟨k - 1, by omega⟩)) := by rfl

@[grind =] theorem hasSortedKOTDegreeSeqCondition_iff {D : Digraph V} {γ : ℝ} :
    D.HasSortedKOTDegreeSeqCondition γ ↔
      ∀ i : ℕ, 1 ≤ i → (hi : (i : ℝ) < (Fintype.card V : ℝ) / 2) →
        let hi' : i - 1 < Fintype.card V := Nat.sub_lt_of_lt (Nat.cast_lt.mp (by
          linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)] : (i : ℝ) < (Fintype.card V : ℝ)))
        let k : ℕ := ⌈(Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ)⌉₊
        (((i : ℝ) + γ * (Fintype.card V : ℝ) ≤ (D.sortedOutDegreeSeq ⟨i - 1, hi'⟩ : ℝ) ∨
          ∃ (hk : 0 < k) (hkn : k ≤ Fintype.card V),
            Fintype.card V - i ≤ D.sortedInDegreeSeq ⟨k - 1, by omega⟩) ∧
         ((i : ℝ) + γ * (Fintype.card V : ℝ) ≤ (D.sortedInDegreeSeq ⟨i - 1, hi'⟩ : ℝ) ∨
          ∃ (hk : 0 < k) (hkn : k ≤ Fintype.card V),
            Fintype.card V - i ≤ D.sortedOutDegreeSeq ⟨k - 1, by omega⟩)) := Iff.rfl

private lemma exists_sorted_ge_iff_ncard_lt (D : Digraph V) {i : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    let k : ℕ := ⌈(Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ)⌉₊
    (∃ (hk : 0 < k) (hkn : k ≤ Fintype.card V),
      Fintype.card V - i ≤ D.sortedOutDegreeSeq ⟨k - 1, by omega⟩) ↔
    (({v : V | D.outDegree v < Fintype.card V - i}).ncard : ℝ) <
      (Fintype.card V : ℝ) - (i : ℝ) - γ * (Fintype.card V : ℝ) := by
  intro k
  have hnc : ({v : V | D.outDegree v < Fintype.card V - i}).ncard =
      #{v : V | D.outDegree v < Fintype.card V - i} := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  have hkn : k ≤ Fintype.card V := Nat.ceil_le.mpr (by
    linarith [Nat.cast_nonneg (α := ℝ) i,
      mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (Fintype.card V))])
  rw [hnc, ← Nat.lt_ceil]
  exact ⟨fun ⟨hk, _, hseq⟩ ↦ by have hle := le_sortedOutDegreeSeq_iff.mp hseq; dsimp at hle; omega,
    fun hlt ↦ ⟨Nat.zero_lt_of_lt hlt, hkn, le_sortedOutDegreeSeq_iff.mpr (by dsimp; omega)⟩⟩

/-- For `0 ≤ γ`, `HasSortedKOTDegreeSeqCondition` and `HasKOTDegreeSeqCondition` are equivalent. -/
theorem hasSortedKOTDegreeSeqCondition_iff_hasKOTDegreeSeqCondition {D : Digraph V} {γ : ℝ}
    (hγ : 0 ≤ γ) : D.HasSortedKOTDegreeSeqCondition γ ↔ D.HasKOTDegreeSeqCondition γ := by
  rw [hasSortedKOTDegreeSeqCondition_iff, hasKOTDegreeSeqCondition_iff]
  refine forall_congr' fun i ↦ forall_congr' fun hi1 ↦ forall_congr' fun _ ↦ ?_
  have h3 := exists_sorted_ge_iff_ncard_lt D.reverse (i := i) hγ
  simp only [sortedOutDegreeSeq_reverse, outDegree_reverse] at h3
  exact and_congr
    (or_congr (by rw [real_le_sortedOutDegreeSeq_iff]; dsimp only; omega) h3)
    (or_congr (by rw [real_le_sortedInDegreeSeq_iff]; dsimp only; omega)
      (exists_sorted_ge_iff_ncard_lt D (i := i) hγ))

@[simp] theorem hasKOTDegreeSeqCondition_reverse_iff {D : Digraph V} {γ : ℝ} :
    D.reverse.HasKOTDegreeSeqCondition γ ↔ D.HasKOTDegreeSeqCondition γ := by
  rw [hasKOTDegreeSeqCondition_iff, hasKOTDegreeSeqCondition_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ by
    simp only [outDegree_reverse, inDegree_reverse, and_comm]

@[simp] theorem hasSortedKOTDegreeSeqCondition_reverse_iff {D : Digraph V} {γ : ℝ} :
    D.reverse.HasSortedKOTDegreeSeqCondition γ ↔ D.HasSortedKOTDegreeSeqCondition γ := by
  rw [hasSortedKOTDegreeSeqCondition_iff, hasSortedKOTDegreeSeqCondition_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ by
    dsimp only; rw [sortedOutDegreeSeq_reverse, sortedInDegreeSeq_reverse, and_comm]

private lemma kot_half_mono {D₁ D₂ : Digraph V} {γ₁ γ₂ : ℝ} {i : ℕ} (hD : D₁ ≤ D₂) (hγ : γ₂ ≤ γ₁)
    (h1 : ({v : V | (D₁.outDegree v : ℝ) < (i : ℝ) + γ₁ * (Fintype.card V : ℝ)}).ncard < i ∨
      (({v : V | D₁.inDegree v < Fintype.card V - i}).ncard : ℝ) <
        (Fintype.card V : ℝ) - (i : ℝ) - γ₁ * (Fintype.card V : ℝ)) :
    ({v : V | (D₂.outDegree v : ℝ) < (i : ℝ) + γ₂ * (Fintype.card V : ℝ)}).ncard < i ∨
      (({v : V | D₂.inDegree v < Fintype.card V - i}).ncard : ℝ) <
        (Fintype.card V : ℝ) - (i : ℝ) - γ₂ * (Fintype.card V : ℝ) := by
  have hγn := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  rcases h1 with h1a | h1b
  · left; refine (Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite _)).trans_lt h1a
    have hlt : (D₂.outDegree v : ℝ) < (i : ℝ) + γ₂ * (Fintype.card V : ℝ) := hv
    have hle : (D₁.outDegree v : ℝ) ≤ (D₂.outDegree v : ℝ) := Nat.cast_le.mpr (outDegree_mono hD v)
    change (D₁.outDegree v : ℝ) < (i : ℝ) + γ₁ * (Fintype.card V : ℝ); linarith
  · right
    have hnc : (({v : V | D₂.inDegree v < Fintype.card V - i}).ncard : ℝ) ≤
        (({v : V | D₁.inDegree v < Fintype.card V - i}).ncard : ℝ) := Nat.cast_le.mpr
      (Set.ncard_le_ncard (fun v hv ↦ (inDegree_mono hD v).trans_lt hv) (Set.toFinite _))
    linarith

/-- `HasKOTDegreeSeqCondition` is monotone in `D` and antitone in `γ`. -/
theorem HasKOTDegreeSeqCondition.mono {D₁ D₂ : Digraph V} {γ₁ γ₂ : ℝ}
    (h : D₁.HasKOTDegreeSeqCondition γ₁) (hD : D₁ ≤ D₂) (hγ : γ₂ ≤ γ₁) :
    D₂.HasKOTDegreeSeqCondition γ₂ := fun i hi1 hi2 ↦
  ⟨kot_half_mono hD hγ (h i hi1 hi2).1, by
    simpa [outDegree_reverse, inDegree_reverse] using kot_half_mono (reverse_mono hD) hγ
      (by simpa [outDegree_reverse, inDegree_reverse] using (h i hi1 hi2).2)⟩

private lemma hasKOTDegreeSeqCondition_of_iso {W : Type*} [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) {γ : ℝ} (hD : D.HasKOTDegreeSeqCondition γ) :
    E.HasKOTDegreeSeqCondition γ := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have hnc : ∀ (f : V → ℕ) (g : W → ℕ) (_ : ∀ v, g (φ v) = f v) (t : ℝ),
      ({w : W | (g w : ℝ) < t}).ncard = ({v : V | (f v : ℝ) < t}).ncard := fun f g hfg t ↦ by
    rw [← Set.ncard_image_of_injective _ φ.injective]; congr 1; ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun hw ↦ ⟨φ.symm w, by rwa [← hfg (φ.symm w), φ.apply_symm_apply], φ.apply_symm_apply w⟩,
      fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (by rwa [hfg v])⟩
  have hno := hnc D.outDegree E.outDegree fun v ↦ φ.outDegree_eq v
  have hni := hnc D.inDegree E.inDegree fun v ↦ φ.inDegree_eq v
  intro i hi1 hi2; rcases hD i hi1 (by rwa [hcard]) with ⟨h1, h2⟩
  rw [hno, hni, show ({w : W | E.outDegree w < Fintype.card W - i}).ncard =
      ({v : V | D.outDegree v < Fintype.card W - i}).ncard from by
    simpa only [Nat.cast_lt] using hno ((Fintype.card W - i : ℕ) : ℝ),
    show ({w : W | E.inDegree w < Fintype.card W - i}).ncard =
      ({v : V | D.inDegree v < Fintype.card W - i}).ncard from by
    simpa only [Nat.cast_lt] using hni ((Fintype.card W - i : ℕ) : ℝ), ← hcard]
  exact ⟨h1, h2⟩

/-- Digraph isomorphisms preserve and reflect `HasKOTDegreeSeqCondition`. -/
theorem Iso.hasKOTDegreeSeqCondition_iff {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {γ : ℝ} : D.HasKOTDegreeSeqCondition γ ↔ E.HasKOTDegreeSeqCondition γ :=
  ⟨hasKOTDegreeSeqCondition_of_iso φ, hasKOTDegreeSeqCondition_of_iso φ.symm⟩

private lemma hasSortedKOTDegreeSeqCondition_of_iso {W : Type*} [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) {γ : ℝ} (hD : D.HasSortedKOTDegreeSeqCondition γ) :
    E.HasSortedKOTDegreeSeqCondition γ := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  intro i hi1 hi2; have h := hD i hi1 (by rwa [hcard]); dsimp only at h ⊢
  refine ⟨h.1.imp (fun ha ↦ by rw [φ.sortedOutDegreeSeq_eq] at ha; simpa [hcard] using ha)
    (fun ⟨hk, hkn, hb⟩ ↦ ⟨by rwa [← hcard], by rwa [← hcard], by
      rw [φ.sortedInDegreeSeq_eq] at hb; simpa [hcard] using hb⟩),
    h.2.imp (fun ha ↦ by rw [φ.sortedInDegreeSeq_eq] at ha; simpa [hcard] using ha)
    (fun ⟨hk, hkn, hb⟩ ↦ ⟨by rwa [← hcard], by rwa [← hcard], by
      rw [φ.sortedOutDegreeSeq_eq] at hb; simpa [hcard] using hb⟩)⟩

/-- Digraph isomorphisms preserve and reflect `HasSortedKOTDegreeSeqCondition`. -/
theorem Iso.hasSortedKOTDegreeSeqCondition_iff {W : Type*} [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) {γ : ℝ} :
    D.HasSortedKOTDegreeSeqCondition γ ↔ E.HasSortedKOTDegreeSeqCondition γ :=
  ⟨hasSortedKOTDegreeSeqCondition_of_iso φ, hasSortedKOTDegreeSeqCondition_of_iso φ.symm⟩

private lemma card_filter_ge_add_ncard_lt (f : V → ℕ) (k : ℕ) :
    (#(univ.filter fun v ↦ k ≤ f v) : ℝ) + (({v : V | f v < k}).ncard : ℝ) =
      (Fintype.card V : ℝ) := by
  classical
  rw [show ({v : V | f v < k}).ncard = #(univ.filter fun v ↦ f v < k) by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp]
  exact_mod_cast (by
    rw [← card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2),
      show (univ.filter fun v ↦ k ≤ f v) ∪ (univ.filter fun v ↦ f v < k) = univ by
        ext v; simp [le_or_gt], card_univ] :
    #(univ.filter fun v ↦ k ≤ f v) + #(univ.filter fun v ↦ f v < k) = Fintype.card V)

private lemma mul_card_le_outDegree_of_kot {D : Digraph V} {γ : ℝ}
    (hD : D.HasKOTDegreeSeqCondition γ) (hloop : D.IsLoopless) (hn : 3 ≤ Fintype.card V)
    (v : V) : γ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) := by
  classical
  have h1lt : ((1 : ℕ) : ℝ) < (Fintype.card V : ℝ) / 2 := by
    have : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    norm_num; linarith
  rcases (hD 1 le_rfl h1lt).1 with hlt1 | hlt2
  · have hemp : ({u : V | (D.outDegree u : ℝ) < ((1 : ℕ) : ℝ) + γ * (Fintype.card V : ℝ)}) = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.lt_one_iff.mp hlt1)
    have hv_ge : ((1 : ℕ) : ℝ) + γ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) :=
      not_lt.mp fun hv ↦ (hemp ▸ hv : v ∈ (∅ : Set V))
    norm_num at hv_ge; linarith
  · let A : Finset V := univ.filter fun w ↦ Fintype.card V - 1 ≤ D.inDegree w
    have hA_sub : ((A.erase v : Finset V) : Set V) ⊆ D.outNeighborSet v := by
      intro w hw; simp only [mem_coe, mem_erase, A, mem_filter, mem_univ, true_and] at hw
      have heq : D.inNeighborSet w = (Set.univ : Set V) \ {w} :=
        Set.eq_of_subset_of_ncard_le
          (fun u hu ↦ ⟨Set.mem_univ u, fun huw ↦ hloop.not_adj_self w (huw ▸ hu)⟩)
          (by rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ w)) (Set.toFinite _),
            Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_singleton, ← inDegree_def]
              exact hw.2) (Set.toFinite _)
      exact show v ∈ D.inNeighborSet w by rw [heq]; exact ⟨Set.mem_univ v, fun hvw ↦ hw.1 hvw.symm⟩
    have hout_r : (#A : ℝ) ≤ (D.outDegree v : ℝ) + 1 := by
      have h1 : #(A.erase v) ≤ D.outDegree v := by
        rw [outDegree_def, ← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hA_sub (Set.toFinite _)
      have h2 := card_erase_le (s := A) (a := v)
      have h3 : #A - 1 ≤ #(A.erase v) := by
        by_cases hvA : v ∈ A
        · rw [card_erase_of_mem hvA]
        · rw [erase_eq_of_notMem hvA]; omega
      exact_mod_cast (show #A ≤ D.outDegree v + 1 by omega)
    simp only [Nat.cast_one] at hlt2
    linarith [card_filter_ge_add_ncard_lt D.inDegree (Fintype.card V - 1)]

/-- **Minimum-semidegree consequence of the Kühn–Osthus–Treglown condition**: every loopless
digraph on at least `3` vertices satisfying `HasKOTDegreeSeqCondition γ` has minimum semidegree at
least `γ * |V|`. -/
theorem HasKOTDegreeSeqCondition.mul_card_le_minSemidegree {D : Digraph V} {γ : ℝ}
    (hD : D.HasKOTDegreeSeqCondition γ) (hloop : D.IsLoopless) (hn : 3 ≤ Fintype.card V) :
    γ * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [real_le_minSemidegree_iff]; intro v
  refine ⟨mul_card_le_outDegree_of_kot hD hloop hn v, ?_⟩
  simpa [outDegree_reverse] using mul_card_le_outDegree_of_kot
    (hasKOTDegreeSeqCondition_reverse_iff.mpr hD) (isLoopless_reverse_iff.mpr hloop) hn v

private lemma robustOut_contra_of_high_outDegree_subset {D : Digraph V} {ν a b c : ℝ}
    {S A : Finset V} (hν0 : 0 < ν) (hAS : A ⊆ S) (ha0 : 0 < a) (hb0 : 0 < b)
    (hA : a ≤ (#A : ℝ)) (hdeg : ∀ u ∈ A, c ≤ (D.outDegree u : ℝ))
    (hmargin : b < c - (#(D.robustOutNeighborhood ν S) : ℝ))
    (hν_ub : ν * (Fintype.card V : ℝ) ^ 2 ≤ a * b) : False := by
  classical
  have hsp : (D.arcCountBetween A univ : ℝ) =
      (D.arcCountBetween A (D.robustOutNeighborhood ν S) : ℝ) +
        (D.arcCountBetween A (univ \ D.robustOutNeighborhood ν S) : ℝ) := by
    exact_mod_cast (by
      rw [← arcCountBetween_union_right D A disjoint_sdiff, union_sdiff_of_subset (subset_univ _)] :
      D.arcCountBetween A univ = D.arcCountBetween A (D.robustOutNeighborhood ν S) +
        D.arcCountBetween A (univ \ D.robustOutNeighborhood ν S))
  linarith [mul_le_arcCountBetween_univ_right hdeg,
    arcCountBetween_le_mul_real D A (D.robustOutNeighborhood ν S),
    arcCountBetween_subset_compl_le (D := D) hν0 (R := D.robustOutNeighborhood ν S) hAS
      (fun _ hT ↦ arcCountBetween_le_mul_card_of_disjoint_robustOut hT),
    mul_lt_mul' hA hmargin hb0.le (lt_of_lt_of_le ha0 hA)]

private lemma ncard_inNeighborSet_inter_ge (D : Digraph V) (S : Finset V) (v : V) :
    (D.inDegree v : ℝ) + (#S : ℝ) - (Fintype.card V : ℝ) ≤
      ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ) := by
  have hunion := Set.ncard_union_add_ncard_inter (D.inNeighborSet v) (S : Set V)
    (Set.toFinite _) (Set.toFinite _)
  have hle : (D.inNeighborSet v ∪ (S : Set V)).ncard ≤ Fintype.card V :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
  linarith [(by exact_mod_cast (show D.inDegree v + #S ≤ Fintype.card V +
      (D.inNeighborSet v ∩ S).ncard by rw [inDegree_def, ← Set.ncard_coe_finset S]; omega) :
    (D.inDegree v : ℝ) + (#S : ℝ) ≤
      (Fintype.card V : ℝ) + ((D.inNeighborSet v ∩ (S : Set V)).ncard : ℝ))]

private lemma floor_quarter_gt_sixth {x : ℝ} (hx : 8 ≤ x) : x / 6 < (Nat.floor (x / 4) : ℝ) := by
  by_cases h12 : x < 12
  · linarith [(by exact_mod_cast Nat.le_floor (by norm_num; linarith) :
      (2 : ℝ) ≤ (Nat.floor (x / 4) : ℝ))]
  · push Not at h12; linarith [Nat.lt_floor_add_one (x / 4)]

private lemma kot_mid_low_contra {D : Digraph V} {γ τ ν : ℝ}
    (hD : D.HasKOTDegreeSeqCondition γ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hτ0 : 0 < τ)
    (hτγ : τ ≤ γ / 4) (hν0 : 0 < ν) (hντ : ν ≤ τ ^ 2) (hn : 8 ≤ γ * (Fintype.card V : ℝ))
    {S : Finset V} (hS_gt : γ * (Fintype.card V : ℝ) / 2 < (#S : ℝ))
    (hS_lt : (#S : ℝ) < (Fintype.card V : ℝ) / 2)
    (hlt : (#(D.robustOutNeighborhood ν S) : ℝ) < (#S : ℝ) + ν * (Fintype.card V : ℝ)) : False := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by nlinarith
  have hν_γ2 : ν ≤ γ ^ 2 / 16 := by nlinarith
  have hν_γ : ν ≤ γ / 16 := by nlinarith
  set q : ℕ := Nat.floor (γ * (Fintype.card V : ℝ) / 4)
  have hq_le : (q : ℝ) ≤ γ * (Fintype.card V : ℝ) / 4 := Nat.floor_le (by positivity)
  have hq_gt : γ * (Fintype.card V : ℝ) / 6 < (q : ℝ) := floor_quarter_gt_sixth hn
  have hq_lt_S : q < #S := Nat.cast_lt.mp (by linarith : (q : ℝ) < (#S : ℝ))
  set i : ℕ := #S - q
  have hi_eq : (i : ℝ) = (#S : ℝ) - (q : ℝ) := by exact_mod_cast Nat.cast_sub hq_lt_S.le
  rcases (hD i (by omega) (by linarith)).1 with h1 | h2
  · let A : Finset V := S.filter fun v ↦ (i : ℝ) + γ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ)
    have hSdiff_le : #(S \ A) ≤
        ({v : V | (D.outDegree v : ℝ) < (i : ℝ) + γ * (Fintype.card V : ℝ)}).ncard := by
      rw [← Set.ncard_coe_finset]; refine Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite _)
      simp only [mem_coe, mem_sdiff, A, mem_filter, not_and, not_le] at hv; exact hv.2 hv.1
    have hA_card : q ≤ #A := by
      have h := card_sdiff_add_card_inter S A
      rw [inter_eq_right.mpr (show A ⊆ S from filter_subset _ S)] at h; omega
    exact robustOut_contra_of_high_outDegree_subset (D := D) (S := S) (A := A)
      (a := γ * (Fintype.card V : ℝ) / 6) (b := (11 / 16) * γ * (Fintype.card V : ℝ))
      (c := (#S : ℝ) + (3 / 4) * γ * (Fintype.card V : ℝ)) hν0 (filter_subset _ S) (by positivity)
      (by positivity) (hq_gt.le.trans (Nat.cast_le.mpr hA_card))
      (fun u hu ↦ by have := (mem_filter.mp hu).2; linarith) (by nlinarith)
      (by have : ν ≤ (11 / 96) * γ ^ 2 := by nlinarith
          nlinarith [sq_nonneg (Fintype.card V : ℝ)])
  · let C : Finset V := univ.filter fun v ↦ Fintype.card V - i ≤ D.inDegree v
    have hC_sub : C ⊆ D.robustOutNeighborhood ν S := fun v hv ↦ by
      rw [mem_robustOutNeighborhood_iff]
      have hdeg_r : (Fintype.card V : ℝ) - (i : ℝ) ≤ (D.inDegree v : ℝ) := by
        have h1' : ((Fintype.card V - i : ℕ) : ℝ) ≤ (D.inDegree v : ℝ) :=
          Nat.cast_le.mpr (mem_filter.mp hv).2
        rwa [Nat.cast_sub (Nat.cast_lt.mp (by linarith : (i : ℝ) < (Fintype.card V : ℝ))).le] at h1'
      nlinarith [ncard_inNeighborSet_inter_ge D S v]
    have hC_le_R : (#C : ℝ) ≤ (#(D.robustOutNeighborhood ν S) : ℝ) :=
      Nat.cast_le.mpr (card_le_card hC_sub)
    nlinarith [card_filter_ge_add_ncard_lt D.inDegree (Fintype.card V - i)]

private lemma kot_mid_high_contra {D : Digraph V} {γ τ ν : ℝ}
    (hD : D.HasKOTDegreeSeqCondition γ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hτ0 : 0 < τ)
    (hτγ : τ ≤ γ / 4) (hν0 : 0 < ν) (hντ : ν ≤ τ ^ 2) (hn : 8 ≤ γ * (Fintype.card V : ℝ))
    {S : Finset V} (hS_ge : (Fintype.card V : ℝ) / 2 ≤ (#S : ℝ))
    (hS_lt : (#S : ℝ) < (1 - γ / 2) * (Fintype.card V : ℝ))
    (hlt : (#(D.robustOutNeighborhood ν S) : ℝ) < (#S : ℝ) + ν * (Fintype.card V : ℝ)) : False := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by nlinarith
  have hν_γ2 : ν ≤ γ ^ 2 / 16 := by nlinarith
  have hν_γ : ν ≤ γ / 16 := by nlinarith
  set q : ℕ := Nat.floor (γ * (Fintype.card V : ℝ) / 4)
  have hq_le : (q : ℝ) ≤ γ * (Fintype.card V : ℝ) / 4 := Nat.floor_le (by positivity)
  have hq_gt : γ * (Fintype.card V : ℝ) / 6 < (q : ℝ) := floor_quarter_gt_sixth hn
  have hSq_lt : #S + q < Fintype.card V :=
    Nat.cast_lt.mp (by push_cast; nlinarith : ((#S + q : ℕ) : ℝ) < (Fintype.card V : ℝ))
  set i : ℕ := Fintype.card V - #S - q
  have hi_eq : (i : ℝ) = (Fintype.card V : ℝ) - (#S : ℝ) - (q : ℝ) := by
    linarith [(by exact_mod_cast (show i + #S + q = Fintype.card V by omega) :
      (i : ℝ) + (#S : ℝ) + (q : ℝ) = (Fintype.card V : ℝ))]
  rcases (hD i (by omega) (by linarith)).2 with h1 | h2
  · let T : Finset V := univ \ D.robustOutNeighborhood ν S
    have hi_lt_T : i < #T := Nat.cast_lt.mp (by
      have := card_sdiff_add_card_eq_card_univ_real (D.robustOutNeighborhood ν S)
      nlinarith : (i : ℝ) < (#T : ℝ))
    have hnot_sub : ¬ (T : Set V) ⊆
        {v : V | (D.inDegree v : ℝ) < (i : ℝ) + γ * (Fintype.card V : ℝ)} := fun hsub ↦ by
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _); rw [Set.ncard_coe_finset] at hle; omega
    obtain ⟨v, hvT, hv_not⟩ := Set.not_subset.mp hnot_sub
    have hv_deg : (i : ℝ) + γ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ) := not_lt.mp hv_not
    exact (mem_sdiff.mp hvT).2 (mem_robustOutNeighborhood_iff.mpr (by
      nlinarith [ncard_inNeighborSet_inter_ge D S v]))
  · let C : Finset V := univ.filter fun v ↦ Fintype.card V - i ≤ D.outDegree v
    let A : Finset V := C ∩ S
    have hA_ge : (#C : ℝ) + (#S : ℝ) - (Fintype.card V : ℝ) ≤ (#A : ℝ) := by
      have h1' : #C + #S = #(C ∪ S) + #A := (card_union_add_card_inter C S).symm
      have h2' : #(C ∪ S) ≤ Fintype.card V := (card_le_univ _).trans_eq card_univ
      linarith [(by exact_mod_cast (show #C + #S ≤ Fintype.card V + #A by omega) :
        (#C : ℝ) + (#S : ℝ) ≤ (Fintype.card V : ℝ) + (#A : ℝ))]
    exact robustOut_contra_of_high_outDegree_subset (D := D) (S := S) (A := A)
      (a := (3 / 4) * γ * (Fintype.card V : ℝ)) (b := (5 / 48) * γ * (Fintype.card V : ℝ))
      (c := (#S : ℝ) + (q : ℝ)) hν0 inter_subset_right (by positivity) (by positivity)
      (by linarith [card_filter_ge_add_ncard_lt D.outDegree (Fintype.card V - i)])
      (fun u hu ↦ by
        have h1' : ((Fintype.card V - i : ℕ) : ℝ) ≤ (D.outDegree u : ℝ) :=
          Nat.cast_le.mpr (mem_filter.mp (mem_inter.mp hu).1).2
        rw [Nat.cast_sub (by omega)] at h1'; linarith)
      (by nlinarith)
      (by have : ν ≤ (5 / 64) * γ ^ 2 := by nlinarith
          nlinarith [sq_nonneg (Fintype.card V : ℝ)])

/-- **Kühn–Osthus–Treglown degree-sequence robust outexpansion criterion**: every loopless finite
digraph satisfying `HasKOTDegreeSeqCondition γ` with `0 < γ ≤ 1`, `0 < τ ≤ γ / 4`, `ν ≤ τ ^ 2`, and
`8 ≤ γ * |V|` is a robust `(ν, τ)`-out-expander. -/
theorem HasKOTDegreeSeqCondition.isRobustOutExpander {D : Digraph V} {γ τ ν : ℝ}
    (hD : D.HasKOTDegreeSeqCondition γ) (hloop : D.IsLoopless)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hτ0 : 0 < τ) (hτγ : τ ≤ γ / 4) (hντ : ν ≤ τ ^ 2)
    (hn : 8 ≤ γ * (Fintype.card V : ℝ)) : D.IsRobustOutExpander ν τ := by
  classical
  have hn8 : 8 ≤ Fintype.card V := by
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)] :
      (8 : ℝ) ≤ (Fintype.card V : ℝ))
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg := real_le_minSemidegree_iff.mp (hD.mul_card_le_minSemidegree hloop (by omega))
  rw [isRobustOutExpander_iff]; intro S hS_low hS_high
  by_cases hν0 : ν ≤ 0
  · rw [robustOutNeighborhood_eq_univ_of_nonpos hν0 S, card_univ]; nlinarith
  push Not at hν0; by_contra hlt; push Not at hlt
  by_cases hsmall : (#S : ℝ) ≤ γ * (Fintype.card V : ℝ) / 2
  · have hν_γ : ν ≤ γ / 16 := by nlinarith
    exact robustOut_contra_of_high_outDegree_subset (D := D) (S := S) (A := S)
      (a := τ * (Fintype.card V : ℝ)) (b := (7 / 16) * γ * (Fintype.card V : ℝ))
      (c := γ * (Fintype.card V : ℝ)) hν0 Subset.rfl (by positivity) (by positivity) hS_low
      (fun u _ ↦ (hdeg u).1) (by nlinarith)
      (by have : ν ≤ (7 / 16) * τ * γ := by nlinarith
          nlinarith [sq_nonneg (Fintype.card V : ℝ)])
  push Not at hsmall
  by_cases hhalf : (#S : ℝ) < (Fintype.card V : ℝ) / 2
  · exact kot_mid_low_contra hD hγ0 hγ1 hτ0 hτγ hν0 hντ hn hsmall hhalf hlt
  push Not at hhalf
  by_cases hlarge : (1 - γ / 2) * (Fintype.card V : ℝ) ≤ (#S : ℝ)
  · have hRN : D.robustOutNeighborhood ν S = univ := by
      ext v; simp only [mem_robustOutNeighborhood_iff, mem_univ, iff_true]
      have hν_γ : ν ≤ γ / 16 := by nlinarith
      nlinarith [ncard_inNeighborSet_inter_ge D S v, (hdeg v).2]
    rw [hRN, card_univ] at hlt
    have : ν < τ := by nlinarith
    nlinarith
  push Not at hlarge
  exact kot_mid_high_contra hD hγ0 hγ1 hτ0 hτγ hν0 hντ hn hhalf hlarge hlt

/-- Minimum-semidegree consequence of `HasSortedKOTDegreeSeqCondition` for `0 ≤ γ`. -/
theorem HasSortedKOTDegreeSeqCondition.mul_card_le_minSemidegree {D : Digraph V} {γ : ℝ}
    (hD : D.HasSortedKOTDegreeSeqCondition γ) (hloop : D.IsLoopless) (hγ : 0 ≤ γ)
    (hn : 3 ≤ Fintype.card V) : γ * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) :=
  ((hasSortedKOTDegreeSeqCondition_iff_hasKOTDegreeSeqCondition hγ).mp hD).mul_card_le_minSemidegree
    hloop hn

/-- Sorted-sequence form of the Kühn–Osthus–Treglown robust outexpansion criterion. -/
theorem HasSortedKOTDegreeSeqCondition.isRobustOutExpander {D : Digraph V} {γ τ ν : ℝ}
    (hD : D.HasSortedKOTDegreeSeqCondition γ) (hloop : D.IsLoopless) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hτ0 : 0 < τ) (hτγ : τ ≤ γ / 4) (hντ : ν ≤ τ ^ 2) (hn : 8 ≤ γ * (Fintype.card V : ℝ)) :
    D.IsRobustOutExpander ν τ :=
  ((hasSortedKOTDegreeSeqCondition_iff_hasKOTDegreeSeqCondition hγ0.le).mp hD).isRobustOutExpander
    hloop hγ0 hγ1 hτ0 hτγ hντ hn

end KOTDegreeSequence

/-! ### Section 5: Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness on `Fin 3` for `HasKOTDegreeSeqCondition (1 / 3)`. -/
theorem hasKOTDegreeSeqCondition_top_loopless_fin3 :
    (⊤ : Digraph (Fin 3)).loopless.HasKOTDegreeSeqCondition (1 / 3) := by
  classical
  have hout : ∀ v : Fin 3, (⊤ : Digraph (Fin 3)).loopless.outDegree v = 2 := fun v ↦ by
    rw [outDegree_eq_card_filter, show (univ.filter fun w : Fin 3 ↦
      (⊤ : Digraph (Fin 3)).loopless.Adj v w) = univ.erase v by ext; simp [eq_comm],
      card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hin : ∀ v : Fin 3, (⊤ : Digraph (Fin 3)).loopless.inDegree v = 2 := fun v ↦ by
    rw [← outDegree_reverse, reverse_loopless, reverse_top, hout v]
  intro i hi1 hi2
  have hi_eq : i = 1 := by
    simp only [Fintype.card_fin] at hi2
    have : i < 2 := by exact_mod_cast (by linarith : (i : ℝ) < (2 : ℝ))
    omega
  subst hi_eq
  have hemp : ∀ f : Fin 3 → ℕ, (∀ v, f v = 2) → ({v : Fin 3 | (f v : ℝ) <
      ((1 : ℕ) : ℝ) + (1 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ)}).ncard < 1 := fun f hf ↦ by
    rw [show ({v : Fin 3 | (f v : ℝ) <
        ((1 : ℕ) : ℝ) + (1 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ)}) = ∅ by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hf,
        Fintype.card_fin]; norm_num, Set.ncard_empty]; norm_num
  exact ⟨.inl (hemp _ hout), .inl (hemp _ hin)⟩

/-- Positive witness on `Fin 3` for `HasSortedKOTDegreeSeqCondition (1 / 3)`. -/
theorem hasSortedKOTDegreeSeqCondition_top_loopless_fin3 :
    (⊤ : Digraph (Fin 3)).loopless.HasSortedKOTDegreeSeqCondition (1 / 3) :=
  (hasSortedKOTDegreeSeqCondition_iff_hasKOTDegreeSeqCondition (by norm_num)).mpr
    hasKOTDegreeSeqCondition_top_loopless_fin3

/-- Negative witness on `Fin 3` for `HasKOTDegreeSeqCondition (1 / 3)`. -/
theorem not_hasKOTDegreeSeqCondition_bot_fin3 :
    ¬ (⊥ : Digraph (Fin 3)).HasKOTDegreeSeqCondition (1 / 3) := fun h ↦ by
  rcases (h 1 le_rfl (by simp only [Fintype.card_fin]; norm_num)).1 with h1 | h2
  · rw [show ({v : Fin 3 | ((⊥ : Digraph (Fin 3)).outDegree v : ℝ) <
        ((1 : ℕ) : ℝ) + (1 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ)}) = Set.univ by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, outDegree_bot, Fintype.card_fin]
      norm_num, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1; omega
  · rw [show ({v : Fin 3 | (⊥ : Digraph (Fin 3)).inDegree v < Fintype.card (Fin 3) - 1}) =
        Set.univ by ext v; simp [inDegree_bot],
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h2; norm_num at h2

/-- Negative witness on `Fin 3` for `HasSortedKOTDegreeSeqCondition (1 / 3)`. -/
theorem not_hasSortedKOTDegreeSeqCondition_bot_fin3 :
    ¬ (⊥ : Digraph (Fin 3)).HasSortedKOTDegreeSeqCondition (1 / 3) := by
  rw [hasSortedKOTDegreeSeqCondition_iff_hasKOTDegreeSeqCondition (by norm_num)]
  exact not_hasKOTDegreeSeqCondition_bot_fin3

private def regularTournamentFin5 : Digraph (Fin 5) where
  Adj u v := (v - u).val = 1 ∨ (v - u).val = 2

private instance : DecidableRel regularTournamentFin5.Adj :=
  fun u v ↦ show Decidable ((v - u).val = 1 ∨ (v - u).val = 2) from inferInstance

/-- Active witness on `Fin 5`: the `2`-regular circulant tournament on `Fin 5` is oriented, has
minimum semidegree `2 ≥ (3 / 8 + 1 / 40) * 5`, and is a robust `(1 / 3200, 1 / 20)`-out-expander.
-/
theorem exists_fin5_isOriented_isRobustOutExpander :
    ∃ D : Digraph (Fin 5), D.IsOriented ∧
      (3 / 8 + (1 / 40 : ℝ)) * (Fintype.card (Fin 5) : ℝ) ≤ (D.minSemidegree : ℝ) ∧
      D.IsRobustOutExpander ((1 / 40 : ℝ) ^ 2 / 2) (2 * (1 / 40 : ℝ)) := by
  have hor : regularTournamentFin5.IsOriented := by intro u v; revert u v; decide
  have hout : ∀ v : Fin 5, regularTournamentFin5.outDegree v = 2 := fun v ↦ by
    rw [outDegree_eq_card_filter]; revert v; decide
  have hin : ∀ v : Fin 5, regularTournamentFin5.inDegree v = 2 := fun v ↦ by
    rw [inDegree_eq_card_filter]; revert v; decide
  have hdeg : (3 / 8 + (1 / 40 : ℝ)) * (Fintype.card (Fin 5) : ℝ) ≤
      (regularTournamentFin5.minSemidegree : ℝ) := by
    have h2r : (2 : ℝ) ≤ (regularTournamentFin5.minSemidegree : ℝ) := by
      exact_mod_cast le_minSemidegree_iff.mpr fun v ↦ by rw [hout v, hin v]; exact ⟨le_rfl, le_rfl⟩
    simp only [Fintype.card_fin, Nat.cast_ofNat]; linarith
  exact ⟨regularTournamentFin5, hor, hdeg,
    hor.isRobustOutExpander_of_minSemidegree_sq (by norm_num) hdeg⟩

end Witnesses

end Digraph
