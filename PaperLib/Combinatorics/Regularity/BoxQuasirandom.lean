module

public import PaperLib.Combinatorics.HypergraphRegularity.EquitableWeakRegularity
public import PaperLib.Combinatorics.HypergraphRegularity.Octahedral
public import PaperLib.Combinatorics.HypergraphRegularity.SparseRegularityKlr

/-!
# Box Regularity, Equitable Frieze–Kannan Weak Regularity, and Octahedral Quasirandomness

This module unifies hypergraph box regularity, cut discrepancy, equitable Frieze–Kannan weak
regularity, Gowers octahedral quasirandomness, and `r = 2` simple-graph regularity under standard
Lean axioms:

1. **Box regularity vs. cut discrepancy (`UniformHypergraph`)**: cell-subset evaluation
   (`steppedBoxCount_of_subset`), deduction of box regularity from small cut discrepancy
   (`isBoxRegular_univ_of_cutDiscrepancy_top_le`, `isBoxRegular_of_cutDiscrepancy_le`,
   `irregularBoxes_eq_empty_of_cutDiscrepancy_le`), upper bounds on `cutDiscrepancy` from
   `irregularBoxes` (`cutDiscrepancy_le_sum_irregularBoxes`, `cutDiscrepancy_le_of_irregularBoxes`),
   the equitable Frieze–Kannan weak regularity lemma
   (`Combinatorics.Regularity.exists_equitable_frieze_kannan`), and octahedral control of
   `cutDiscrepancy ⊤` and `IsBoxRegular`
   (`IsOctahedralQuasirandom.cutDiscrepancy_top_le_of_density`, `.cutDiscrepancy_top_le`,
   `.isBoxRegular_univ_of_density`, `.isBoxRegular_univ`).
2. **Graph correspondence at uniformity `r = 2` (`SimpleGraph`)**: exact equivalence between
   `G.IsSparseRegular ε 1 A B` and `G.toUniformHypergraph.IsBoxRegular ε ![A, B]`
   (`isSparseRegular_one_iff_isBoxRegular_toUniformHypergraph`), irregular-pair domination
   (`card_irregularSparsePairs_one_le_card_irregularBoxes`), and strict diagonal separation on
   `Fin 4` (`exists_irregularSparsePairs_lt_irregularBoxes_fin4`).
3. **Non-degenerate `Fin 4` hypergraph witnesses (`Combinatorics.Regularity`)**: the single-edge
   `3`-uniform hypergraph `singleEdge3Fin4` separating box regularity on `univ` from octahedral
   quasirandomness and small `cutDiscrepancy ⊤` (`singleEdge3Fin4_boxDensity_univ`,
   `singleEdge3Fin4_isBoxRegular`, `singleEdge3Fin4_not_isOctahedralQuasirandom`,
   `le_cutDiscrepancy_singleEdge3Fin4_top`), together with `complete_fin4` and `empty_fin4`
   separation witnesses (`complete_fin4_cutDiscrepancy_bot_and_not_isBoxRegular`,
   `empty_fin4_isOctahedralQuasirandom_and_isBoxRegular`).
-/

public section

open Finset Finpartition

/-! ### Section 1: Box Regularity, Equitable Frieze–Kannan, and Octahedral Unification -/

namespace UniformHypergraph

open TauCeti
open TauCeti.UniformHypergraph

section BoxCutBridge

variable {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma boxDensity_mul_prod_card (H : UniformHypergraph r V) (B : Fin r → Finset V) :
    (H.boxDensity B : ℝ) * ∏ i, (#(B i) : ℝ) = (#(H.boxEdges B) : ℝ) := by
  rw [boxDensity_def]; push_cast
  rcases eq_or_ne (∏ i, (#(B i) : ℝ)) 0 with h0 | h0
  · have hnat : ∏ i, #(B i) = 0 := by exact_mod_cast h0
    have hle : #(H.boxEdges B) ≤ 0 :=
      (card_le_card (H.boxEdges_subset B)).trans_eq ((Fintype.card_piFinset B).trans hnat)
    rw [h0, mul_zero, Nat.eq_zero_of_le_zero hle, Nat.cast_zero]
  · exact div_mul_cancel₀ _ h0

omit [Fintype V] in
private lemma isBoxRegular_of_stepped_bound (H : UniformHypergraph r V) {ε : ℝ} (hε : 0 < ε)
    {A : Fin r → Finset V}
    (hbd : ∀ B : Fin r → Finset V, (∀ i, B i ⊆ A i) →
      |(#(H.boxEdges B) : ℝ) - (H.boxDensity A : ℝ) * ∏ i, (#(B i) : ℝ)| ≤
        ε ^ (r + 1) * ∏ i, (#(A i) : ℝ)) :
    H.IsBoxRegular ε A := by
  rw [isBoxRegular_iff]
  intro B hB
  by_cases hAne : ∀ i, (A i).Nonempty
  · have hApos : 0 < ∏ i, (#(A i) : ℝ) :=
      prod_pos fun i _ ↦ Nat.cast_pos.mpr (hAne i).card_pos
    have hB_ge : ε ^ r * ∏ i, (#(A i) : ℝ) ≤ ∏ i, (#(B i) : ℝ) := by
      calc ε ^ r * ∏ i, (#(A i) : ℝ)
          = (∏ _i : Fin r, ε) * ∏ i, (#(A i) : ℝ) := by simp
        _ = ∏ i, (ε * (#(A i) : ℝ)) := by rw [← prod_mul_distrib]
        _ ≤ ∏ i, (#(B i) : ℝ) :=
            prod_le_prod₀ (fun i _ ↦ mul_nonneg hε.le (Nat.cast_nonneg _)) fun i _ ↦ (hB i).2
    have hBpos : 0 < ∏ i, (#(B i) : ℝ) := lt_of_lt_of_le (mul_pos (pow_pos hε r) hApos) hB_ge
    have hmul : |(H.boxDensity B : ℝ) - (H.boxDensity A : ℝ)| * ∏ i, (#(B i) : ℝ) =
        |(#(H.boxEdges B) : ℝ) - (H.boxDensity A : ℝ) * ∏ i, (#(B i) : ℝ)| := by
      calc |(H.boxDensity B : ℝ) - (H.boxDensity A : ℝ)| * ∏ i, (#(B i) : ℝ)
          = |(H.boxDensity B : ℝ) - (H.boxDensity A : ℝ)| * |∏ i, (#(B i) : ℝ)| := by
              rw [abs_of_pos hBpos]
        _ = |((H.boxDensity B : ℝ) - (H.boxDensity A : ℝ)) * ∏ i, (#(B i) : ℝ)| :=
              (abs_mul _ _).symm
        _ = |(#(H.boxEdges B) : ℝ) - (H.boxDensity A : ℝ) * ∏ i, (#(B i) : ℝ)| := by
              rw [sub_mul, boxDensity_mul_prod_card]
    have hrhs : ε ^ (r + 1) * ∏ i, (#(A i) : ℝ) ≤ ε * ∏ i, (#(B i) : ℝ) := by
      calc ε ^ (r + 1) * ∏ i, (#(A i) : ℝ)
          = ε * (ε ^ r * ∏ i, (#(A i) : ℝ)) := by ring
        _ ≤ ε * ∏ i, (#(B i) : ℝ) := mul_le_mul_of_nonneg_left hB_ge hε.le
    exact le_of_mul_le_mul_right ((hmul ▸ hbd B fun i ↦ (hB i).1).trans hrhs) hBpos
  · push Not at hAne
    rcases hAne with ⟨j, hj⟩
    have hBj : B j = ∅ := subset_empty.mp ((hB j).1.trans_eq hj)
    have hbox_eq_empty : ∀ (D : Fin r → Finset V), D j = ∅ → H.boxEdges D = ∅ := fun D hDj ↦
      eq_empty_iff_forall_notMem.mpr fun x hx ↦
        (notMem_empty (x j)) (hDj ▸ (mem_boxEdges.mp hx).1 j)
    rw [boxDensity_def, hbox_eq_empty B hBj, boxDensity_def, hbox_eq_empty A hj]
    simpa using hε.le

/-- On any `r`-box `A` contained in a cell `C : Fin r → P.parts`, `H.steppedBoxCount P A`
simplifies to the cell box density `H.boxDensity (C ·)` times `∏ i, #(A i)`. -/
theorem steppedBoxCount_of_subset (H : UniformHypergraph r V) (P : Finpartition (univ : Finset V))
    (C : Fin r → P.parts) {A : Fin r → Finset V} (hA : ∀ i, A i ⊆ (C i : Finset V)) :
    H.steppedBoxCount P A = (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ) * ∏ i, (#(A i) : ℝ) := by
  rw [steppedBoxCount_eq_sum_part]
  have hpart : ∀ x ∈ Fintype.piFinset A, P.part ∘ x = fun i ↦ (C i : Finset V) := fun x hx ↦
    funext fun i ↦ P.part_eq_of_mem (C i).2 (hA i (Fintype.mem_piFinset.mp hx i))
  rw [sum_congr rfl fun x hx ↦ by rw [hpart x hx], sum_const, Fintype.card_piFinset,
    nsmul_eq_mul, mul_comm, Nat.cast_prod]

/-- Small cut discrepancy at the indiscrete partition `⊤` implies global box regularity on
`fun _ ↦ univ`. -/
theorem isBoxRegular_univ_of_cutDiscrepancy_top_le (H : UniformHypergraph r V) {ε : ℝ}
    (hε : 0 < ε) (hdisc : H.cutDiscrepancy ⊤ ≤ ε ^ (r + 1) * (Fintype.card V : ℝ) ^ r) :
    H.IsBoxRegular ε (fun _ ↦ univ) :=
  isBoxRegular_of_stepped_bound H hε fun B _ ↦ by
    rw [← steppedBoxCount_top]
    refine (H.abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy ⊤ B).trans ?_
    simpa [card_univ] using hdisc

/-- Small cut discrepancy relative to a partition `P` implies `ε`-box-regularity on every cell
box `(C 0, ..., C (r - 1))` whose volume exceeds `H.cutDiscrepancy P / ε ^ (r + 1)`. -/
theorem isBoxRegular_of_cutDiscrepancy_le (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) (C : Fin r → P.parts) {ε : ℝ} (hε : 0 < ε)
    (hdisc : H.cutDiscrepancy P ≤ ε ^ (r + 1) * ∏ i, (#(C i : Finset V) : ℝ)) :
    H.IsBoxRegular ε (fun i ↦ (C i : Finset V)) :=
  isBoxRegular_of_stepped_bound H hε fun B hB ↦ by
    rw [← steppedBoxCount_of_subset H P C hB]
    exact (H.abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy P B).trans hdisc

/-- For an equitable partition `P` whose cut discrepancy is at most
`ε ^ (r + 1) * (|V| / #P.parts) ^ r` (`ε > 0`), no cell box is `ε`-irregular. -/
theorem irregularBoxes_eq_empty_of_cutDiscrepancy_le (H : UniformHypergraph r V)
    {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition) {ε : ℝ} (hε : 0 < ε)
    (hdisc : H.cutDiscrepancy P ≤
      ε ^ (r + 1) * ((Fintype.card V / #P.parts : ℕ) : ℝ) ^ r) :
    H.irregularBoxes ε P = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun C hC ↦ ?_
  rw [mem_irregularBoxes_iff] at hC
  refine hC (isBoxRegular_of_cutDiscrepancy_le H P C hε (hdisc.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ((Fintype.card V / #P.parts : ℕ) : ℝ) ^ r
      = ∏ _i : Fin r, ((Fintype.card V / #P.parts : ℕ) : ℝ) := by simp
    _ ≤ ∏ i, (#(C i : Finset V) : ℝ) :=
        prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ by
          exact_mod_cast (by simpa only [card_univ] using hP.average_le_card_part (C i).2)

/-- **Box-regularity to cut-discrepancy bound**: for any partition `P` and `ε ≥ 0`,
`H.cutDiscrepancy P` is bounded by `ε * |V| ^ r` plus the total volume of `ε`-irregular
cell boxes of `P`. -/
theorem cutDiscrepancy_le_sum_irregularBoxes (H : UniformHypergraph r V)
    (P : Finpartition (univ : Finset V)) {ε : ℝ} (hε : 0 ≤ ε) :
    H.cutDiscrepancy P ≤ ε * (Fintype.card V : ℝ) ^ r +
      ∑ C ∈ H.irregularBoxes ε P, ∏ i, (#(C i : Finset V) : ℝ) := by
  rw [cutDiscrepancy_le_iff]
  intro A
  have hpart : H.boxEdges A = (univ : Finset (Fin r → P.parts)).biUnion
      fun C ↦ H.boxEdges fun i ↦ A i ∩ (C i : Finset V) := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, mem_boxEdges, mem_inter]
    exact ⟨fun ⟨hx, he⟩ ↦ ⟨fun i ↦ ⟨P.part (x i), P.part_mem.2 (mem_univ _)⟩,
        fun i ↦ ⟨hx i, P.mem_part (mem_univ _)⟩, he⟩,
      fun ⟨_, hx, he⟩ ↦ ⟨fun i ↦ (hx i).1, he⟩⟩
  have hdisj : ((univ : Finset (Fin r → P.parts)) : Set (Fin r → P.parts)).PairwiseDisjoint
      fun C ↦ H.boxEdges fun i ↦ A i ∩ (C i : Finset V) := fun C _ D _ hCD ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hCD
    have hdisj_i : Disjoint (A i ∩ (C i : Finset V)) (A i ∩ (D i : Finset V)) :=
      Disjoint.mono inter_subset_right inter_subset_right
        (P.disjoint (C i).2 (D i).2 (Subtype.coe_ne_coe.2 hi))
    exact (Fintype.piFinset_disjoint_of_disjoint
      (fun j ↦ A j ∩ (C j : Finset V)) (fun j ↦ A j ∩ (D j : Finset V)) hdisj_i).mono
      (H.boxEdges_subset _) (H.boxEdges_subset _)
  rw [hpart, card_biUnion hdisj, Nat.cast_sum, steppedBoxCount_def, ← sum_sub_distrib]
  have hcell : ∀ C : Fin r → P.parts,
      |(#(H.boxEdges fun i ↦ A i ∩ (C i : Finset V)) : ℝ) -
        (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ) *
          ∏ i, (#(A i ∩ (C i : Finset V)) : ℝ)| ≤
      if C ∈ H.irregularBoxes ε P then ∏ i, (#(C i : Finset V) : ℝ)
      else ε * ∏ i, (#(C i : Finset V) : ℝ) := fun C ↦ by
    let B : Fin r → Finset V := fun i ↦ A i ∩ (C i : Finset V)
    have htriv : |(#(H.boxEdges B) : ℝ) -
        (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ) * ∏ i, (#(B i) : ℝ)| ≤
        ∏ i, (#(B i) : ℝ) := by
      have h1 : (#(H.boxEdges B) : ℝ) ≤ ∏ i, (#(B i) : ℝ) := by
        exact_mod_cast (card_le_card (H.boxEdges_subset B)).trans_eq (Fintype.card_piFinset B)
      have h2 : 0 ≤ (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ) * ∏ i, (#(B i) : ℝ) :=
        mul_nonneg (Rat.cast_nonneg.mpr (H.boxDensity_nonneg _))
          (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      have h3 : (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ) * ∏ i, (#(B i) : ℝ) ≤
          ∏ i, (#(B i) : ℝ) :=
        mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (by exact_mod_cast H.boxDensity_le_one _)
      rw [abs_sub_le_iff]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) #(H.boxEdges B)]
    have hBC : ∏ i, (#(B i) : ℝ) ≤ ∏ i, (#(C i : Finset V) : ℝ) :=
      prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦
        Nat.cast_le.mpr (card_le_card inter_subset_right)
    split_ifs with hC
    · exact htriv.trans hBC
    · have hreg : H.IsBoxRegular ε (fun i ↦ (C i : Finset V)) := by
        rwa [mem_irregularBoxes_iff, not_not] at hC
      by_cases hbig : ∀ i, ε * (#(C i : Finset V) : ℝ) ≤ (#(B i) : ℝ)
      · have hd := (isBoxRegular_iff.mp hreg) B fun i ↦ ⟨inter_subset_right, hbig i⟩
        have hBnn : 0 ≤ ∏ i, (#(B i) : ℝ) := prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
        calc |(#(H.boxEdges B) : ℝ) -
              (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ) * ∏ i, (#(B i) : ℝ)|
            = |((H.boxDensity B : ℝ) - (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ)) *
                ∏ i, (#(B i) : ℝ)| := by rw [sub_mul, boxDensity_mul_prod_card]
          _ = |(H.boxDensity B : ℝ) - (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ)| *
                |∏ i, (#(B i) : ℝ)| := abs_mul _ _
          _ = |(H.boxDensity B : ℝ) - (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ)| *
                ∏ i, (#(B i) : ℝ) := by rw [abs_of_nonneg hBnn]
          _ ≤ ε * ∏ i, (#(B i) : ℝ) := mul_le_mul_of_nonneg_right hd hBnn
          _ ≤ ε * ∏ i, (#(C i : Finset V) : ℝ) := mul_le_mul_of_nonneg_left hBC hε
      · push Not at hbig
        rcases hbig with ⟨j, hj⟩
        have hprod_small : ∏ i, (#(B i) : ℝ) ≤ ε * ∏ i, (#(C i : Finset V) : ℝ) := by
          calc ∏ i, (#(B i) : ℝ)
              = (#(B j) : ℝ) * ∏ i ∈ univ.erase j, (#(B i) : ℝ) := by
                rw [← mul_prod_erase univ (fun i ↦ (#(B i) : ℝ)) (mem_univ j)]
            _ ≤ (ε * (#(C j : Finset V) : ℝ)) * ∏ i ∈ univ.erase j, (#(C i : Finset V) : ℝ) :=
                mul_le_mul hj.le (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦
                  Nat.cast_le.mpr (card_le_card inter_subset_right))
                  (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) (mul_nonneg hε (Nat.cast_nonneg _))
            _ = ε * ∏ i, (#(C i : Finset V) : ℝ) := by
                rw [mul_assoc, mul_prod_erase univ (fun i ↦ (#(C i : Finset V) : ℝ)) (mem_univ j)]
        exact htriv.trans hprod_small
  have hsum_all : ∑ C : Fin r → P.parts, ∏ i, (#(C i : Finset V) : ℝ) =
      (Fintype.card V : ℝ) ^ r := by
    have hparts : ∑ c : P.parts, (#(c : Finset V) : ℝ) = (Fintype.card V : ℝ) := by
      rw [Finset.sum_coe_sort P.parts (fun c ↦ (#c : ℝ))]
      exact_mod_cast P.sum_card_parts.trans card_univ
    calc ∑ C : Fin r → P.parts, ∏ i, (#(C i : Finset V) : ℝ)
        = ∏ _i : Fin r, ∑ c : P.parts, (#(c : Finset V) : ℝ) :=
          (Fintype.prod_sum fun (_ : Fin r) (c : P.parts) ↦ (#(c : Finset V) : ℝ)).symm
      _ = (Fintype.card V : ℝ) ^ r := by rw [hparts, prod_const, card_fin]
  calc |∑ C : Fin r → P.parts, ((#(H.boxEdges fun i ↦ A i ∩ (C i : Finset V)) : ℝ) -
          (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ) *
            ∏ i, (#(A i ∩ (C i : Finset V)) : ℝ))|
      ≤ ∑ C : Fin r → P.parts, |(#(H.boxEdges fun i ↦ A i ∩ (C i : Finset V)) : ℝ) -
          (H.boxDensity (fun i ↦ (C i : Finset V)) : ℝ) *
            ∏ i, (#(A i ∩ (C i : Finset V)) : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ C : Fin r → P.parts,
          (if C ∈ H.irregularBoxes ε P then ∏ i, (#(C i : Finset V) : ℝ)
           else ε * ∏ i, (#(C i : Finset V) : ℝ)) := sum_le_sum fun C _ ↦ hcell C
    _ ≤ ∑ C : Fin r → P.parts,
          ((if C ∈ H.irregularBoxes ε P then ∏ i, (#(C i : Finset V) : ℝ) else 0) +
           ε * ∏ i, (#(C i : Finset V) : ℝ)) := by
        refine sum_le_sum fun C _ ↦ ?_
        split_ifs
        · exact le_add_of_nonneg_right (mul_nonneg hε (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
        · rw [zero_add]
    _ = (∑ C ∈ H.irregularBoxes ε P, ∏ i, (#(C i : Finset V) : ℝ)) +
          ε * (Fintype.card V : ℝ) ^ r := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum, hsum_all]
    _ = ε * (Fintype.card V : ℝ) ^ r +
          ∑ C ∈ H.irregularBoxes ε P, ∏ i, (#(C i : Finset V) : ℝ) := add_comm _ _

/-- For an equitable partition `P` with at most `δ * (#P.parts) ^ r` irregular cell boxes,
`H.cutDiscrepancy P ≤ (ε + 2 ^ r * δ) * |V| ^ r`. -/
theorem cutDiscrepancy_le_of_irregularBoxes (H : UniformHypergraph r V)
    {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hirr : (#(H.irregularBoxes ε P) : ℝ) ≤ δ * (#P.parts : ℝ) ^ r) :
    H.cutDiscrepancy P ≤ (ε + (2 : ℝ) ^ r * δ) * (Fintype.card V : ℝ) ^ r := by
  by_cases hV : IsEmpty V
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hdisc0 : H.cutDiscrepancy P ≤ 0 := by
        rw [cutDiscrepancy_le_iff]
        intro A
        rw [steppedBoxCount_eq_sum_part]
        have hpi : Fintype.piFinset A = {Fin.elim0} := by
          ext x; simp only [Fintype.mem_piFinset, mem_singleton]
          exact ⟨fun _ ↦ Subsingleton.elim _ _, fun h i ↦ Fin.elim0 i⟩
        have hsub : (P.part ∘ (Fin.elim0 : Fin 0 → V)) = A := Subsingleton.elim _ _
        rw [hpi, sum_singleton, hsub, boxDensity_def]
        simp
      exact hdisc0.trans (by positivity)
    · have hdisc0 : H.cutDiscrepancy P = 0 := le_antisymm
        (by simpa [Fintype.card_eq_zero, zero_pow hr.ne'] using H.cutDiscrepancy_le_card_pow P)
        (H.cutDiscrepancy_nonneg P)
      rw [hdisc0, Fintype.card_eq_zero, Nat.cast_zero, zero_pow hr.ne', mul_zero]
  · rw [not_isEmpty_iff] at hV
    have hVpos : 0 < Fintype.card V := Fintype.card_pos
    have hPne : P.parts.Nonempty := by
      obtain ⟨v⟩ := hV
      exact ⟨P.part v, P.part_mem.mpr (mem_univ v)⟩
    have ht_pos : 0 < #P.parts := hPne.card_pos
    have ht_le : #P.parts ≤ Fintype.card V := by
      have h1 : ∑ _c ∈ P.parts, 1 ≤ ∑ c ∈ P.parts, #c :=
        sum_le_sum fun c hc ↦ (P.nonempty_of_mem_parts hc).card_pos
      simpa [P.sum_card_parts] using h1
    have havg1 : 1 ≤ Fintype.card V / #P.parts := (Nat.le_div_iff_mul_le ht_pos).mpr (by omega)
    have hpart_le : ∀ c ∈ P.parts, (#c : ℝ) ≤ 2 * ((Fintype.card V : ℝ) / (#P.parts : ℝ)) :=
      fun c hc ↦ by
        have h1 : #c ≤ Fintype.card V / #P.parts + 1 := by
          simpa only [card_univ] using hP.card_part_le_average_add_one hc
        have h2 : ((Fintype.card V / #P.parts : ℕ) : ℝ) ≤
            (Fintype.card V : ℝ) / (#P.parts : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr ht_pos)]
          exact_mod_cast Nat.div_mul_le_self (Fintype.card V) #P.parts
        have h3 : (1 : ℝ) ≤ (Fintype.card V : ℝ) / (#P.parts : ℝ) :=
          (one_le_div (Nat.cast_pos.mpr ht_pos)).mpr (by exact_mod_cast ht_le)
        have h1r : (#c : ℝ) ≤ ((Fintype.card V / #P.parts : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith
    have hirr_sum : ∑ C ∈ H.irregularBoxes ε P, ∏ i, (#(C i : Finset V) : ℝ) ≤
        (2 : ℝ) ^ r * δ * (Fintype.card V : ℝ) ^ r := by
      have ht0 : (#P.parts : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
      calc ∑ C ∈ H.irregularBoxes ε P, ∏ i, (#(C i : Finset V) : ℝ)
          ≤ ∑ _C ∈ H.irregularBoxes ε P,
              (2 * ((Fintype.card V : ℝ) / (#P.parts : ℝ))) ^ r := by
            refine sum_le_sum fun C _ ↦ ?_
            calc ∏ i, (#(C i : Finset V) : ℝ)
                ≤ ∏ _i : Fin r, (2 * ((Fintype.card V : ℝ) / (#P.parts : ℝ))) :=
                  prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ hpart_le _ (C i).2
              _ = (2 * ((Fintype.card V : ℝ) / (#P.parts : ℝ))) ^ r := by simp
        _ = (#(H.irregularBoxes ε P) : ℝ) *
              (2 * ((Fintype.card V : ℝ) / (#P.parts : ℝ))) ^ r := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (δ * (#P.parts : ℝ) ^ r) *
              (2 * ((Fintype.card V : ℝ) / (#P.parts : ℝ))) ^ r :=
            mul_le_mul_of_nonneg_right hirr (by positivity)
        _ = (2 : ℝ) ^ r * δ * (Fintype.card V : ℝ) ^ r := by
            rw [mul_pow, div_pow]; field_simp [ht0]
    calc H.cutDiscrepancy P
        ≤ ε * (Fintype.card V : ℝ) ^ r +
            ∑ C ∈ H.irregularBoxes ε P, ∏ i, (#(C i : Finset V) : ℝ) :=
          cutDiscrepancy_le_sum_irregularBoxes H P hε
      _ ≤ ε * (Fintype.card V : ℝ) ^ r + (2 : ℝ) ^ r * δ * (Fintype.card V : ℝ) ^ r := by
          linarith
      _ = (ε + (2 : ℝ) ^ r * δ) * (Fintype.card V : ℝ) ^ r := by ring

end BoxCutBridge

end UniformHypergraph

namespace Combinatorics.Regularity

section EquitableFriezeKannan

open TauCeti.UniformHypergraph

/-- **Equitable Frieze–Kannan weak hypergraph regularity**: for `r ≥ 1`, `ε > 0`, and `t₀ ≥ 1`,
there exists `T ≥ t₀` such that every `r`-uniform hypergraph on `|V| ≥ T` vertices admits an
equipartition `P` with `t₀ ≤ #P.parts ≤ T` and `H.cutDiscrepancy P ≤ ε * |V| ^ r`. -/
theorem exists_equitable_frieze_kannan.{u} {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} (hε : 0 < ε)
    (t₀ : ℕ) (ht₀ : 1 ≤ t₀) :
    ∃ T : ℕ, t₀ ≤ T ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph r V),
        T ≤ Fintype.card V →
        ∃ P : Finpartition (univ : Finset V),
          P.IsEquipartition ∧ t₀ ≤ #P.parts ∧ #P.parts ≤ T ∧
          H.cutDiscrepancy P ≤ ε * (Fintype.card V : ℝ) ^ r := by
  let ε' : ℝ := ε / ((2 : ℝ) ^ r + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨T, hT, hreg⟩ := exists_equitable_weak_regular_partition.{u} hr hε' t₀ ht₀
  refine ⟨T, hT, fun H hV ↦ ?_⟩
  obtain ⟨P, hP, hlo, hhi, hirr⟩ := hreg H hV
  refine ⟨P, hP, hlo, hhi,
    (UniformHypergraph.cutDiscrepancy_le_of_irregularBoxes H hP hε'.le hε'.le hirr).trans_eq ?_⟩
  have hne : (2 : ℝ) ^ r + 1 ≠ 0 := by positivity
  dsimp [ε']; field_simp [hne]; ring

end EquitableFriezeKannan

end Combinatorics.Regularity

namespace UniformHypergraph

open TauCeti
open TauCeti.UniformHypergraph

section OctahedralBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `(H.boxDensity (fun _ ↦ univ), ε ^ 8)`-octahedral quasirandomness implies
`H.cutDiscrepancy ⊤ ≤ ε * |V| ^ 3` (`0 ≤ ε`). -/
theorem IsOctahedralQuasirandom.cutDiscrepancy_top_le_of_density {H : UniformHypergraph 3 V}
    {ε : ℝ} (hH : H.IsOctahedralQuasirandom (H.boxDensity fun _ ↦ univ) (ε ^ 8)) (hε : 0 ≤ ε) :
    H.cutDiscrepancy ⊤ ≤ ε * (Fintype.card V : ℝ) ^ 3 := by
  rw [cutDiscrepancy_le_iff]
  intro A
  rw [steppedBoxCount_top]
  exact hH.abs_card_boxEdges_sub_boxDensity_univ_le hε A

/-- Arbitrary-density `(p, ε ^ 8)`-octahedral quasirandomness implies
`H.cutDiscrepancy ⊤ ≤ (2 * ε) * |V| ^ 3` (`0 ≤ ε`). -/
theorem IsOctahedralQuasirandom.cutDiscrepancy_top_le {H : UniformHypergraph 3 V} {p ε : ℝ}
    (hH : H.IsOctahedralQuasirandom p (ε ^ 8)) (hε : 0 ≤ ε) :
    H.cutDiscrepancy ⊤ ≤ (2 * ε) * (Fintype.card V : ℝ) ^ 3 := by
  by_cases hV : IsEmpty V
  · have hdisc0 : H.cutDiscrepancy ⊤ = 0 := by
      refine le_antisymm ?_ (H.cutDiscrepancy_nonneg ⊤)
      simpa using H.cutDiscrepancy_le_card_pow ⊤
    rw [hdisc0, Fintype.card_eq_zero]; simp
  · rw [not_isEmpty_iff] at hV
    have hV3pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 3 :=
      pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 3
    have huniv := hH.abs_card_boxEdges_sub_le hε (fun _ ↦ univ)
    have hbox_u : (#(H.boxEdges fun _ ↦ univ) : ℝ) =
        (H.boxDensity (fun _ ↦ univ) : ℝ) * (Fintype.card V : ℝ) ^ 3 := by
      rw [← boxDensity_mul_prod_card H (fun _ ↦ univ)]
      simp [pow_succ]
    rw [hbox_u] at huniv
    have hprod_u : (∏ _i : Fin 3, (#(univ : Finset V) : ℝ)) = (Fintype.card V : ℝ) ^ 3 := by
      simp [pow_succ]
    rw [hprod_u, ← sub_mul, abs_mul, abs_of_pos hV3pos] at huniv
    have hdp : |p - (H.boxDensity (fun _ ↦ univ) : ℝ)| ≤ ε := by
      rw [abs_sub_comm]
      exact le_of_mul_le_mul_right huniv hV3pos
    rw [cutDiscrepancy_le_iff]
    intro A
    rw [steppedBoxCount_top]
    have hA_le : ∏ i : Fin 3, (#(A i) : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
      calc ∏ i : Fin 3, (#(A i) : ℝ)
          ≤ ∏ _i : Fin 3, (Fintype.card V : ℝ) :=
            prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ Nat.cast_le.mpr (card_le_univ _)
        _ = (Fintype.card V : ℝ) ^ 3 := by simp
    have htri := abs_sub_le (#(H.boxEdges A) : ℝ) (p * ∏ i, (#(A i) : ℝ))
      ((H.boxDensity (fun _ ↦ univ) : ℝ) * ∏ i, (#(A i) : ℝ))
    have hstep1 := hH.abs_card_boxEdges_sub_le hε A
    have hAnn : 0 ≤ ∏ i : Fin 3, (#(A i) : ℝ) := prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hstep2 : |p * ∏ i, (#(A i) : ℝ) -
        (H.boxDensity (fun _ ↦ univ) : ℝ) * ∏ i, (#(A i) : ℝ)| ≤
        ε * (Fintype.card V : ℝ) ^ 3 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hAnn]
      exact mul_le_mul hdp hA_le hAnn hε
    linarith

/-- `(H.boxDensity (fun _ ↦ univ), ε ^ 32)`-octahedral quasirandomness implies global
`ε`-box-regularity on `fun _ ↦ univ` (`0 < ε`). -/
theorem IsOctahedralQuasirandom.isBoxRegular_univ_of_density {H : UniformHypergraph 3 V}
    {ε : ℝ} (hε : 0 < ε) (hH : H.IsOctahedralQuasirandom (H.boxDensity fun _ ↦ univ) (ε ^ 32)) :
    H.IsBoxRegular ε (fun _ ↦ univ) := by
  have hpow : ε ^ (32 : ℕ) = (ε ^ 4) ^ 8 := by ring
  rw [hpow] at hH
  exact isBoxRegular_univ_of_cutDiscrepancy_top_le H hε
    (IsOctahedralQuasirandom.cutDiscrepancy_top_le_of_density hH (by positivity))

/-- Arbitrary-density `(p, ε ^ 32 / 256)`-octahedral quasirandomness implies global
`ε`-box-regularity on `fun _ ↦ univ` (`0 < ε`). -/
theorem IsOctahedralQuasirandom.isBoxRegular_univ {H : UniformHypergraph 3 V} {p ε : ℝ}
    (hε : 0 < ε) (hH : H.IsOctahedralQuasirandom p (ε ^ 32 / 256)) :
    H.IsBoxRegular ε (fun _ ↦ univ) := by
  have hpow : ε ^ 32 / 256 = (ε ^ 4 / 2) ^ 8 := by ring
  rw [hpow] at hH
  have hdisc := IsOctahedralQuasirandom.cutDiscrepancy_top_le hH (by positivity)
  rw [show 2 * (ε ^ 4 / 2) = ε ^ (3 + 1) by ring] at hdisc
  exact isBoxRegular_univ_of_cutDiscrepancy_top_le H hε hdisc

end OctahedralBridge

end UniformHypergraph

/-! ### Section 2: `r = 2` Graph Regularity Correspondence -/

namespace SimpleGraph

section GraphCorrespondence

variable {V : Type*}

/-- At density `p = 1`, `(ε, 1)`-sparse-regularity of `(A, B)` in a simple graph `G` coincides
with `ε`-box-regularity of `![A, B]` in `G.toUniformHypergraph`. -/
theorem isSparseRegular_one_iff_isBoxRegular_toUniformHypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} {A B : Finset V} :
    G.IsSparseRegular ε 1 A B ↔ G.toUniformHypergraph.IsBoxRegular ε ![A, B] := by
  rw [isSparseRegular_iff, TauCeti.UniformHypergraph.isBoxRegular_iff]
  constructor
  · intro h C hC
    rw [G.boxDensity_toUniformHypergraph C, G.boxDensity_toUniformHypergraph ![A, B]]
    simpa [G.sparseDensity_one] using h (C 0) (hC 0).1 (C 1) (hC 1).1 (hC 0).2 (hC 1).2
  · intro h X hX Y hY hcX hcY
    have hbox := h ![X, Y] fun i ↦ by fin_cases i <;> exact ⟨‹_›, ‹_›⟩
    rw [G.boxDensity_toUniformHypergraph ![X, Y],
      G.boxDensity_toUniformHypergraph ![A, B]] at hbox
    simpa [G.sparseDensity_one] using hbox

/-- Every `(ε, 1)`-irregular off-diagonal pair of `P` in `G` yields an `ε`-irregular box in
`G.toUniformHypergraph`, so
`#(G.irregularSparsePairs ε 1 P) ≤ #(G.toUniformHypergraph.irregularBoxes ε P)`. -/
theorem card_irregularSparsePairs_one_le_card_irregularBoxes [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (P : Finpartition (univ : Finset V)) :
    #(G.irregularSparsePairs ε 1 P) ≤ #(G.toUniformHypergraph.irregularBoxes ε P) := by
  have hsub : G.irregularSparsePairs ε 1 P ⊆
      (G.toUniformHypergraph.irregularBoxes ε P).image
        (fun C ↦ ((C 0 : Finset V), (C 1 : Finset V))) := fun x hx ↦ by
    rw [mem_irregularSparsePairs_iff] at hx
    have hmem := mem_offDiag.mp hx.1
    let C : Fin 2 → P.parts := ![⟨x.1, hmem.1⟩, ⟨x.2, hmem.2.1⟩]
    refine mem_image.mpr ⟨C, ?_, rfl⟩
    rw [TauCeti.UniformHypergraph.mem_irregularBoxes_iff,
      show (fun i ↦ (C i : Finset V)) = ![x.1, x.2] by ext i; fin_cases i <;> rfl,
      ← G.isSparseRegular_one_iff_isBoxRegular_toUniformHypergraph]
    exact hx.2
  exact (card_le_card hsub).trans card_image_le

/-- Strict inequality witness on `Fin 4`: diagonal boxes can be irregular even when no
off-diagonal pair exists, as witnessed by `⊤` at the indiscrete partition `⊤` with `ε = 1 / 4`. -/
theorem exists_irregularSparsePairs_lt_irregularBoxes_fin4 :
    ∃ (G : SimpleGraph (Fin 4)) (P : Finpartition (univ : Finset (Fin 4))) (ε : ℝ),
      0 < ε ∧ ∀ [DecidableRel G.Adj],
        #(G.irregularSparsePairs ε 1 P) < #(G.toUniformHypergraph.irregularBoxes ε P) := by
  classical
  have hcardU : #((univ ×ˢ univ).filter fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2) = 12 := by decide
  refine ⟨⊤, ⊤, 1 / 4, by norm_num, fun {_} ↦ ?_⟩
  have hsp : #((⊤ : SimpleGraph (Fin 4)).irregularSparsePairs (1 / 4) 1 ⊤) = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_irregularSparsePairs_iff, mem_offDiag] at hx
    exact hx.1.2.2 (parts_top_subsingleton (univ : Finset (Fin 4)) hx.1.1 hx.1.2.1)
  have hpart : (univ : Finset (Fin 4)) ∈ (⊤ : Finpartition (univ : Finset (Fin 4))).parts :=
    Finpartition.parts_top (by decide : (univ : Finset (Fin 4)) ≠ ⊥) ▸ mem_singleton_self _
  let C : Fin 2 → (⊤ : Finpartition (univ : Finset (Fin 4))).parts := fun _ ↦ ⟨univ, hpart⟩
  have hC : C ∈ (⊤ : SimpleGraph (Fin 4)).toUniformHypergraph.irregularBoxes (1 / 4) ⊤ := by
    rw [TauCeti.UniformHypergraph.mem_irregularBoxes_iff,
      show (fun i ↦ (C i : Finset (Fin 4))) = ![univ, univ] by ext i; fin_cases i <;> rfl,
      ← (⊤ : SimpleGraph (Fin 4)).isSparseRegular_one_iff_isBoxRegular_toUniformHypergraph,
      isSparseRegular_iff]
    push Not
    refine ⟨{0}, subset_univ _, {0}, subset_univ _, by norm_num, by norm_num, ?_⟩
    rw [sparseDensity_one, sparseDensity_one]
    have hinter0 : (⊤ : SimpleGraph (Fin 4)).interedges {0} {0} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun ⟨u, v⟩ h ↦ by
        rcases ((⊤ : SimpleGraph (Fin 4)).mem_interedges_iff).mp h with ⟨hu, hv, huv⟩
        rw [mem_singleton.mp hu, mem_singleton.mp hv] at huv; exact huv rfl
    have hinterU : (⊤ : SimpleGraph (Fin 4)).interedges univ univ =
        (univ ×ˢ univ).filter fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2 := by
      ext ⟨u, v⟩; simp only [SimpleGraph.mem_interedges_iff, mem_univ, true_and, mem_filter,
        mem_product, top_adj, ne_eq]
    rw [edgeDensity_def, edgeDensity_def, hinter0, hinterU]
    rw [show #((univ ×ˢ univ).filter fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2) = 12 by convert hcardU]
    norm_num
  rw [hsp]
  exact card_pos.mpr ⟨C, hC⟩

end GraphCorrespondence

end SimpleGraph

/-! ### Section 3: Non-Degenerate `Fin 4` Hypergraph Witnesses -/

namespace Combinatorics.Regularity

section Fin4Witnesses

/-- Non-degenerate single-edge `3`-uniform hypergraph on `Fin 4` with edge set `{{0, 1, 2}}`. -/
def singleEdge3Fin4 : TauCeti.UniformHypergraph 3 (Fin 4) where
  edges := {({0, 1, 2} : Finset (Fin 4))}
  edge_card e he := by rw [mem_singleton.mp he]; decide

/-- Definitional edge set of `singleEdge3Fin4`. -/
@[simp]
theorem singleEdge3Fin4_edges : singleEdge3Fin4.edges = {({0, 1, 2} : Finset (Fin 4))} := by rfl

/-- The global ordered box density of `singleEdge3Fin4` on `fun _ ↦ univ` equals `3 / 32`. -/
theorem singleEdge3Fin4_boxDensity_univ :
    singleEdge3Fin4.boxDensity (fun _ ↦ univ) = 3 / 32 := by
  have huniv : #(singleEdge3Fin4.boxEdges fun _ ↦ univ) = 6 := by
    have heq : singleEdge3Fin4.boxEdges (fun _ ↦ univ) =
        (univ : Finset (Fin 3 → Fin 4)).filter
          fun x ↦ univ.image x = ({0, 1, 2} : Finset (Fin 4)) := by
      ext x; simp [TauCeti.UniformHypergraph.mem_boxEdges, singleEdge3Fin4_edges]
    rw [heq]; decide
  rw [TauCeti.UniformHypergraph.boxDensity_def, huniv, Fin.prod_univ_three]
  norm_num

private lemma card_singleEdge3Fin4_boxEdges_le_of_card_two (B : Fin 3 → Finset (Fin 4))
    (j : Fin 3) (hj : #(B j) ≤ 2) : #(singleEdge3Fin4.boxEdges B) ≤ 4 := by
  have hcov : singleEdge3Fin4.boxEdges B ⊆
      (B j).biUnion fun v ↦ (singleEdge3Fin4.boxEdges fun _ ↦ univ).filter fun x ↦ x j = v :=
    fun x hx ↦ mem_biUnion.mpr ⟨x j, (TauCeti.UniformHypergraph.mem_boxEdges.mp hx).1 j,
      mem_filter.mpr ⟨TauCeti.UniformHypergraph.mem_boxEdges.mpr ⟨fun _ ↦ mem_univ _,
        (TauCeti.UniformHypergraph.mem_boxEdges.mp hx).2⟩, rfl⟩⟩
  have hfiber : ∀ v : Fin 4,
      #((singleEdge3Fin4.boxEdges fun _ ↦ univ).filter fun x ↦ x j = v) ≤ 2 := by
    have hall : ∀ (k : Fin 3) (v : Fin 4),
        #(((univ : Finset (Fin 3 → Fin 4)).filter
            fun x ↦ univ.image x = ({0, 1, 2} : Finset (Fin 4))).filter fun x ↦ x k = v) ≤ 2 := by
      decide
    intro v
    have heq : singleEdge3Fin4.boxEdges (fun _ ↦ univ) =
        (univ : Finset (Fin 3 → Fin 4)).filter
          fun x ↦ univ.image x = ({0, 1, 2} : Finset (Fin 4)) := by
      ext x; simp [TauCeti.UniformHypergraph.mem_boxEdges, singleEdge3Fin4_edges]
    rw [heq]
    exact hall j v
  calc #(singleEdge3Fin4.boxEdges B)
      ≤ ∑ v ∈ B j, #((singleEdge3Fin4.boxEdges fun _ ↦ univ).filter fun x ↦ x j = v) :=
        (card_le_card hcov).trans card_biUnion_le
    _ ≤ ∑ _v ∈ B j, 2 := sum_le_sum fun v _ ↦ hfiber v
    _ = #(B j) * 2 := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 hj
    _ = 4 := by norm_num

/-- `singleEdge3Fin4` is `(1 / 2)`-box-regular on `fun _ ↦ univ`. -/
theorem singleEdge3Fin4_isBoxRegular :
    singleEdge3Fin4.IsBoxRegular (1 / 2) (fun _ ↦ univ) := by
  rw [TauCeti.UniformHypergraph.isBoxRegular_iff]
  intro B hB
  have hB2 : ∀ i : Fin 3, 2 ≤ #(B i) := fun i ↦ by
    have h1 : (2 : ℝ) ≤ (#(B i) : ℝ) := by
      linarith [(hB i).2, show (#(univ : Finset (Fin 4)) : ℝ) = 4 by norm_num]
    exact_mod_cast h1
  have hdens_le : (singleEdge3Fin4.boxDensity B : ℝ) ≤ 1 / 2 := by
    by_cases h3 : ∀ i : Fin 3, 3 ≤ #(B i)
    · have hcard : #(singleEdge3Fin4.boxEdges B) ≤ 6 := by
        have h6 : #(singleEdge3Fin4.boxEdges fun _ ↦ univ) = 6 := by
          have heq : singleEdge3Fin4.boxEdges (fun _ ↦ univ) =
              (univ : Finset (Fin 3 → Fin 4)).filter
                fun x ↦ univ.image x = ({0, 1, 2} : Finset (Fin 4)) := by
            ext x; simp [TauCeti.UniformHypergraph.mem_boxEdges, singleEdge3Fin4_edges]
          rw [heq]; decide
        exact (card_le_card fun x hx ↦ TauCeti.UniformHypergraph.mem_boxEdges.mpr
          ⟨fun _ ↦ mem_univ _, (TauCeti.UniformHypergraph.mem_boxEdges.mp hx).2⟩).trans_eq h6
      have hprod : 27 ≤ ∏ i : Fin 3, #(B i) := by
        rw [Fin.prod_univ_three]
        exact Nat.mul_le_mul (Nat.mul_le_mul (h3 0) (h3 1)) (h3 2)
      rw [TauCeti.UniformHypergraph.boxDensity_def, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_natCast, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < ∏ i, #(B i)))]
      have hcr : (#(singleEdge3Fin4.boxEdges B) : ℝ) ≤ 6 := by exact_mod_cast hcard
      have hpr : (27 : ℝ) ≤ ((∏ i : Fin 3, #(B i) : ℕ) : ℝ) := by exact_mod_cast hprod
      linarith
    · push Not at h3
      rcases h3 with ⟨j, hj⟩
      have hcard := card_singleEdge3Fin4_boxEdges_le_of_card_two B j (by omega)
      have hprod : 8 ≤ ∏ i : Fin 3, #(B i) := by
        rw [Fin.prod_univ_three]
        exact Nat.mul_le_mul (Nat.mul_le_mul (hB2 0) (hB2 1)) (hB2 2)
      rw [TauCeti.UniformHypergraph.boxDensity_def, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_natCast, div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < ∏ i, #(B i)))]
      have hcr : (#(singleEdge3Fin4.boxEdges B) : ℝ) ≤ 4 := by exact_mod_cast hcard
      have hpr : (8 : ℝ) ≤ ((∏ i : Fin 3, #(B i) : ℕ) : ℝ) := by exact_mod_cast hprod
      linarith
  have hdens_nn : 0 ≤ (singleEdge3Fin4.boxDensity B : ℝ) :=
    Rat.cast_nonneg.mpr (singleEdge3Fin4.boxDensity_nonneg B)
  rw [singleEdge3Fin4_boxDensity_univ, abs_sub_le_iff]
  constructor <;> linarith

/-- `singleEdge3Fin4` is not `(p, 0)`-octahedrally quasirandom for any `p : ℝ`. -/
theorem singleEdge3Fin4_not_isOctahedralQuasirandom (p : ℝ) :
    ¬ singleEdge3Fin4.IsOctahedralQuasirandom p 0 := by
  intro hq
  rw [TauCeti.UniformHypergraph.isOctahedralQuasirandom_iff] at hq
  have hzero := TauCeti.octahedralNormPow8_eq_zero_iff.mp
    (le_antisymm hq (TauCeti.octahedralNormPow8_nonneg _))
  have hdiag := hzero 0 0 0
  rw [TauCeti.UniformHypergraph.centeredTensor3_self_left] at hdiag
  have hedge := hzero 0 1 2
  have hmem : ({0, 1, 2} : Finset (Fin 4)) ∈ singleEdge3Fin4.edges := by
    simp [singleEdge3Fin4_edges]
  rw [TauCeti.UniformHypergraph.centeredTensor3_of_mem hmem] at hedge
  linarith

/-- Separation from `IsBoxRegular (1 / 2) (fun _ ↦ univ)`: `singleEdge3Fin4` has cut discrepancy
at least `29 / 32` (strictly exceeding `1 / 2`) at the indiscrete partition `⊤`, witnessed by
`![{0}, {1}, {2}]`. -/
theorem le_cutDiscrepancy_singleEdge3Fin4_top :
    (29 / 32 : ℝ) ≤ singleEdge3Fin4.cutDiscrepancy ⊤ := by
  let A : Fin 3 → Finset (Fin 4) := ![{0}, {1}, {2}]
  have hle := singleEdge3Fin4.abs_card_boxEdges_sub_steppedBoxCount_le_cutDiscrepancy ⊤ A
  have hbox : singleEdge3Fin4.boxEdges A = {![0, 1, 2]} := by
    ext x
    rw [TauCeti.UniformHypergraph.mem_boxEdges, mem_singleton]
    constructor
    · rintro ⟨hx, _⟩
      funext i; fin_cases i
      · exact mem_singleton.mp (hx 0)
      · exact mem_singleton.mp (hx 1)
      · exact mem_singleton.mp (hx 2)
    · rintro rfl
      refine ⟨fun i ↦ by fin_cases i <;> simp [A], ?_⟩
      have himg : univ.image (![0, 1, 2] : Fin 3 → Fin 4) = {0, 1, 2} := by decide
      rw [himg, singleEdge3Fin4_edges]; exact mem_singleton_self _
  have hstep : singleEdge3Fin4.steppedBoxCount ⊤ A = 3 / 32 := by
    rw [TauCeti.UniformHypergraph.steppedBoxCount_top, singleEdge3Fin4_boxDensity_univ]
    simp [A, Fin.prod_univ_three]
  rw [hbox, card_singleton, hstep] at hle
  norm_num at hle
  linarith

/-- On `Fin 4`, `complete 3 (Fin 4)` achieves cut discrepancy `0` at `⊥` yet fails
`(1 / 4)`-box-regularity on `fun _ ↦ univ`. -/
theorem complete_fin4_cutDiscrepancy_bot_and_not_isBoxRegular :
    (TauCeti.UniformHypergraph.complete 3 (Fin 4)).cutDiscrepancy ⊥ = 0 ∧
      ¬ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).IsBoxRegular (1 / 4) (fun _ ↦ univ) := by
  refine ⟨TauCeti.UniformHypergraph.cutDiscrepancy_bot _, fun hreg ↦ ?_⟩
  let B : Fin 3 → Finset (Fin 4) := ![{0}, {1}, {2}]
  have hB : ∀ i : Fin 3, B i ⊆ univ ∧ (1 / 4 : ℝ) * (#(univ : Finset (Fin 4)) : ℝ) ≤ (#(B i) : ℝ) :=
    fun i ↦ ⟨subset_univ _, by fin_cases i <;> simp [B]⟩
  have hdev := (TauCeti.UniformHypergraph.isBoxRegular_iff.mp hreg) B hB
  have hboxB :
      #(TauCeti.UniformHypergraph.boxEdges (TauCeti.UniformHypergraph.complete 3 (Fin 4)) B) =
        1 := by
    have heq : (TauCeti.UniformHypergraph.complete 3 (Fin 4)).boxEdges B = {![0, 1, 2]} := by
      ext x; rw [TauCeti.UniformHypergraph.mem_boxEdges, mem_singleton]
      constructor
      · rintro ⟨hx, _⟩
        funext i; fin_cases i
        · exact mem_singleton.mp (hx 0)
        · exact mem_singleton.mp (hx 1)
        · exact mem_singleton.mp (hx 2)
      · rintro rfl; refine ⟨fun i ↦ by fin_cases i <;> simp [B], ?_⟩
        rw [TauCeti.UniformHypergraph.mem_edges_complete]; decide
    rw [heq, card_singleton]
  have hboxU : #(TauCeti.UniformHypergraph.boxEdges
      (TauCeti.UniformHypergraph.complete 3 (Fin 4)) fun _ ↦ univ) = 24 := by
    have huniv : ((TauCeti.UniformHypergraph.complete 3 (Fin 4)).boxEdges fun _ ↦ univ) =
        (univ : Finset (Fin 3 → Fin 4)).filter fun x ↦ #(univ.image x) = 3 := by
      ext x; simp [TauCeti.UniformHypergraph.mem_boxEdges,
        TauCeti.UniformHypergraph.mem_edges_complete]
    rw [huniv]; decide
  rw [TauCeti.UniformHypergraph.boxDensity_def, TauCeti.UniformHypergraph.boxDensity_def,
    hboxB, hboxU] at hdev
  simp [B, Fin.prod_univ_three] at hdev
  norm_num at hdev

/-- On `Fin 4`, `empty 3 (Fin 4)` is `(0, 0)`-octahedrally quasirandom, has `cutDiscrepancy ⊤ = 0`,
and is `ε`-box-regular on `fun _ ↦ univ` for every `ε ≥ 0`. -/
theorem empty_fin4_isOctahedralQuasirandom_and_isBoxRegular :
    (TauCeti.UniformHypergraph.empty 3 (Fin 4)).IsOctahedralQuasirandom 0 0 ∧
      (TauCeti.UniformHypergraph.empty 3 (Fin 4)).cutDiscrepancy ⊤ = 0 ∧
      ∀ {ε : ℝ}, 0 ≤ ε →
        (TauCeti.UniformHypergraph.empty 3 (Fin 4)).IsBoxRegular ε (fun _ ↦ univ) :=
  ⟨TauCeti.UniformHypergraph.isOctahedralQuasirandom_empty_zero,
   TauCeti.UniformHypergraph.cutDiscrepancy_empty ⊤,
   fun {ε} hε ↦ by
     rw [TauCeti.UniformHypergraph.isBoxRegular_iff]
     intro B _
     have hempty : ∀ A : Fin 3 → Finset (Fin 4),
         (TauCeti.UniformHypergraph.empty 3 (Fin 4)).boxDensity A = 0 := fun A ↦ by
       have hb : (TauCeti.UniformHypergraph.empty 3 (Fin 4)).boxEdges A = ∅ := by
         ext x; simp [TauCeti.UniformHypergraph.mem_boxEdges,
           TauCeti.UniformHypergraph.edges_empty]
       simp [TauCeti.UniformHypergraph.boxDensity_def, hb]
     simpa [hempty] using hε⟩

end Fin4Witnesses

end Combinatorics.Regularity
