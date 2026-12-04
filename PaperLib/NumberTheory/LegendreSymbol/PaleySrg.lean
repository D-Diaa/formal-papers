module

public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular

import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.SrgFourVertex
import PaperLib.NumberTheory.LegendreSymbol.PaleySeidel
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Strongly Regular Parameters, Edge Count, and Triangle Count of Paley Graphs

This module establishes the strongly regular graph parameters, exact edge count, and exact
triangle count of `FiniteField.paleyGraph F hF` for any finite field `F` with `|F| ≡ 1 (mod 4)`:

1. **Arithmetic and character preliminaries**: `FiniteField.card_ge_five_of_card_mod_four_eq_one`,
   `FiniteField.quadraticChar_neg_one_of_card_mod_four_eq_one`, and
   `FiniteField.sum_quadraticChar_sub_eq_zero`.
2. **Strongly regular parameters**: `FiniteField.isSRGWith_paleyGraph` showing that
   `paleyGraph F hF` is strongly regular with parameters
   `(|F|, (|F| - 1)/2, (|F| - 5)/4, (|F| - 1)/4)`.
3. **Edge and triangle counts**: `FiniteField.four_mul_card_edgeFinset_paleyGraph` and
   `FiniteField.fortyEight_mul_card_cliqueFinset_three_paleyGraph`.

## Main declarations

- `FiniteField.card_ge_five_of_card_mod_four_eq_one`,
  `FiniteField.quadraticChar_neg_one_of_card_mod_four_eq_one`,
  `FiniteField.sum_quadraticChar_sub_eq_zero`.
- `FiniteField.isSRGWith_paleyGraph`.
- `FiniteField.four_mul_card_edgeFinset_paleyGraph`.
- `FiniteField.fortyEight_mul_card_cliqueFinset_three_paleyGraph`,
  `FiniteField.card_cliqueFinset_three_paleyGraph_zmod_five`,
  `FiniteField.card_cliqueFinset_three_paleyGraph_zmod_thirteen`.
-/

@[expose] public section

open scoped Finset

namespace FiniteField

section PaleySRG

variable {F : Type*} [Field F] [Fintype F]

/-- Every finite field `F` with `|F| ≡ 1 (mod 4)` has at least `5` elements. -/
theorem card_ge_five_of_card_mod_four_eq_one (hF : Fintype.card F % 4 = 1) :
    5 ≤ Fintype.card F := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  omega

/-- Over any finite field `F` with `|F| ≡ 1 (mod 4)`, `quadraticChar F (-1) = 1`. -/
theorem quadraticChar_neg_one_of_card_mod_four_eq_one [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) :
    quadraticChar F (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (isSquare_neg_one_iff.mpr (by omega))

/-- Over a finite field `F` of odd characteristic, `∑ z : F, quadraticChar F (a - z) = 0`. -/
theorem sum_quadraticChar_sub_eq_zero [DecidableEq F] (hodd : ringChar F ≠ 2) (a : F) :
    ∑ z : F, quadraticChar F (a - z) = 0 := by
  simpa only [Equiv.subLeft_apply] using
    (Equiv.subLeft a).sum_comp (quadraticChar F) |>.trans (quadraticChar_sum_zero hodd)

private lemma four_mul_card_commonNeighbors_paleyGraph (hF : Fintype.card F % 4 = 1)
    [DecidableRel (paleyGraph F hF).Adj] {v w : F} (hvw : v ≠ w) :
    (Fintype.card F : ℤ) - 1 =
      2 * (1 + by classical exact quadraticChar F (v - w)) +
        4 * (Fintype.card ((paleyGraph F hF).commonNeighbors v w) : ℤ) := by
  classical
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  have hneg : quadraticChar F (-1) = 1 := quadraticChar_neg_one_of_card_mod_four_eq_one hF
  have hcorr : ∑ z : F, quadraticChar F (v - z) * quadraticChar F (w - z) = -1 := by
    exact_mod_cast sum_quadraticChar_sub_mul_sub hodd hvw
  have hLHS : ∑ z : F, (1 + quadraticChar F (v - z)) * (1 + quadraticChar F (w - z)) =
      (Fintype.card F : ℤ) - 1 := by
    simp_rw [fun z ↦ show (1 + quadraticChar F (v - z)) * (1 + quadraticChar F (w - z)) =
        1 + quadraticChar F (v - z) + quadraticChar F (w - z) +
          quadraticChar F (v - z) * quadraticChar F (w - z) by ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sum_quadraticChar_sub_eq_zero hodd, hcorr]; ring
  have hRHS : ∑ z : F, (1 + quadraticChar F (v - z)) * (1 + quadraticChar F (w - z)) =
      2 * (1 + quadraticChar F (v - w)) +
        4 * (Fintype.card ((paleyGraph F hF).commonNeighbors v w) : ℤ) := by
    have hpt : ∀ z : F, (1 + quadraticChar F (v - z)) * (1 + quadraticChar F (w - z)) =
        (if z = v then 1 + quadraticChar F (w - v) else 0) +
          (if z = w then 1 + quadraticChar F (v - w) else 0) +
          (if z ∈ ((paleyGraph F hF).commonNeighbors v w).toFinset then
            (4 : ℤ) else 0) := fun z ↦ by
      by_cases hzv : z = v
      · have hnot : z ∉ ((paleyGraph F hF).commonNeighbors v w).toFinset := by
          rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, hzv]
          exact fun h ↦ (paleyGraph F hF).loopless.irrefl v h.1
        rw [ite_eq_left hzv, ite_eq_right (hzv ▸ hvw), ite_eq_right hnot, hzv, sub_self,
          quadraticChar_zero]; ring
      · by_cases hzw : z = w
        · have hnot : z ∉ ((paleyGraph F hF).commonNeighbors v w).toFinset := by
            rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, hzw]
            exact fun h ↦ (paleyGraph F hF).loopless.irrefl w h.2
          rw [ite_eq_right hzv, ite_eq_left hzw, ite_eq_right hnot, hzw, sub_self,
            quadraticChar_zero]; ring
        · simp only [hzv, hzw, ite_false, zero_add, Set.mem_toFinset,
            SimpleGraph.mem_commonNeighbors, paleyGraph_adj_iff_quadraticChar_eq_one hF]
          rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm hzv)) with hv1 | hv1 <;>
            rcases quadraticChar_dichotomy (sub_ne_zero.mpr (Ne.symm hzw)) with hw1 | hw1 <;>
            (rw [hv1, hw1]; norm_num)
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [Set.toFinset_card]
    have hsym : quadraticChar F (w - v) = quadraticChar F (v - w) := by
      rw [show w - v = (-1 : F) * (v - w) by ring, map_mul, hneg, one_mul]
    rw [hsym]; ring
  exact hLHS.symm.trans hRHS

/-- **Strongly regular parameters of the Paley graph**: for any finite field `F` with
`|F| ≡ 1 (mod 4)`, `paleyGraph F hF` is strongly regular with parameters
`(|F|, (|F| - 1) / 2, (|F| - 5) / 4, (|F| - 1) / 4)`. -/
theorem isSRGWith_paleyGraph (hF : Fintype.card F % 4 = 1) [DecidableRel (paleyGraph F hF).Adj] :
    (paleyGraph F hF).IsSRGWith (Fintype.card F) ((Fintype.card F - 1) / 2)
      ((Fintype.card F - 5) / 4) ((Fintype.card F - 1) / 4) where
  card := rfl
  regular := by
    classical
    intro x
    have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
    have hsum : ∑ w : F, (quadraticChar F (x - w) + 1) = (Fintype.card F : ℤ) := by
      rw [Finset.sum_add_distrib, sum_quadraticChar_sub_eq_zero hodd, zero_add, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpt : ∀ w : F, quadraticChar F (x - w) + 1 =
        (if w = x then 1 else 0) + (if (paleyGraph F hF).Adj x w then 2 else 0) := fun w ↦ by
      by_cases hwx : w = x
      · subst hwx; simp
      · by_cases hadj : (paleyGraph F hF).Adj x w
        · rw [ite_eq_right hwx, ite_eq_left hadj,
            (paleyGraph_adj_iff_quadraticChar_eq_one hF).mp hadj]; ring
        · have hq : quadraticChar F (x - w) = -1 := by
            rw [quadraticChar_eq_neg_one_iff_not_one (sub_ne_zero.mpr (Ne.symm hwx))]
            exact fun h1 ↦ hadj ((paleyGraph_adj_iff_quadraticChar_eq_one hF).mpr h1)
          rw [ite_eq_right hwx, ite_eq_right hadj, hq]; ring
    have hrhs : ∑ w : F, (quadraticChar F (x - w) + 1) =
        1 + 2 * ((paleyGraph F hF).degree x : ℤ) := by
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree,
        mul_comm _ (2 : ℤ)]
    rw [hsum] at hrhs; omega
  of_adj := by
    intro v w hadj; classical
    have h5 : 5 ≤ Fintype.card F := card_ge_five_of_card_mod_four_eq_one hF
    have hcn := four_mul_card_commonNeighbors_paleyGraph hF hadj.ne
    rw [(paleyGraph_adj_iff_quadraticChar_eq_one hF).mp hadj] at hcn; omega
  of_not_adj := by
    intro v w hne hnadj; classical
    have hcn := four_mul_card_commonNeighbors_paleyGraph hF hne
    have hq : quadraticChar F (v - w) = -1 := by
      rw [quadraticChar_eq_neg_one_iff_not_one (sub_ne_zero.mpr hne)]
      exact fun h1 ↦ hnadj ((paleyGraph_adj_iff_quadraticChar_eq_one hF).mpr h1)
    rw [hq] at hcn; omega

/-- Exact edge count of `FiniteField.paleyGraph`: `4 * #E = |F| * (|F| - 1)`. -/
theorem four_mul_card_edgeFinset_paleyGraph (hF : Fintype.card F % 4 = 1)
    [DecidableRel (paleyGraph F hF).Adj] :
    4 * #(paleyGraph F hF).edgeFinset = Fintype.card F * (Fintype.card F - 1) := by
  have hsrg := isSRGWith_paleyGraph hF
  have hdeg : 2 * #(paleyGraph F hF).edgeFinset = Fintype.card F * ((Fintype.card F - 1) / 2) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp_rw [hsrg.regular.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h2 : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 := by omega
  calc 4 * #(paleyGraph F hF).edgeFinset = 2 * (2 * #(paleyGraph F hF).edgeFinset) := by ring
    _ = Fintype.card F * (2 * ((Fintype.card F - 1) / 2)) := by rw [hdeg]; ring
    _ = Fintype.card F * (Fintype.card F - 1) := by rw [h2]

/-- Exact triangle count of `FiniteField.paleyGraph`:
`48 * #(G.cliqueFinset 3) = |F| * (|F| - 1) * (|F| - 5)`. -/
theorem fortyEight_mul_card_cliqueFinset_three_paleyGraph [DecidableEq F]
    (hF : Fintype.card F % 4 = 1) [DecidableRel (paleyGraph F hF).Adj] :
    48 * #((paleyGraph F hF).cliqueFinset 3) =
      Fintype.card F * (Fintype.card F - 1) * (Fintype.card F - 5) := by
  have h5 : 5 ≤ Fintype.card F := card_ge_five_of_card_mod_four_eq_one hF
  have h6 := (isSRGWith_paleyGraph hF).six_mul_card_cliqueFinset_three
  have h2 : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 := by omega
  have h4 : 4 * ((Fintype.card F - 5) / 4) = Fintype.card F - 5 := by omega
  calc 48 * #((paleyGraph F hF).cliqueFinset 3) = 8 * (6 * #((paleyGraph F hF).cliqueFinset 3)) :=
        by ring
    _ = Fintype.card F * (2 * ((Fintype.card F - 1) / 2)) * (4 * ((Fintype.card F - 5) / 4)) := by
        rw [h6]; ring
    _ = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F - 5) := by rw [h2, h4]

/-- The Paley graph on `ZMod 5` (`C₅`) is triangle-free. -/
theorem card_cliqueFinset_three_paleyGraph_zmod_five
    (h5 : Fintype.card (ZMod 5) % 4 = 1) :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∀ [DecidableRel (paleyGraph (ZMod 5) h5).Adj],
      #((paleyGraph (ZMod 5) h5).cliqueFinset 3) = 0 := by
  intro _ inst
  have h48 := @fortyEight_mul_card_cliqueFinset_three_paleyGraph (ZMod 5) _ _ _ h5 inst
  rw [ZMod.card] at h48
  omega

/-- The Paley graph on `ZMod 13` contains exactly `26` triangles. -/
theorem card_cliqueFinset_three_paleyGraph_zmod_thirteen
    (h13 : Fintype.card (ZMod 13) % 4 = 1) :
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    ∀ [DecidableRel (paleyGraph (ZMod 13) h13).Adj],
      #((paleyGraph (ZMod 13) h13).cliqueFinset 3) = 26 := by
  intro _ inst
  have h48 := @fortyEight_mul_card_cliqueFinset_three_paleyGraph (ZMod 13) _ _ _ h13 inst
  rw [ZMod.card] at h48
  omega

end PaleySRG

end FiniteField
