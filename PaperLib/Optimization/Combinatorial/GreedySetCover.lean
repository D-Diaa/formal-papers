module

public import PaperLib.Computability.Complexity.SetCover
public import Mathlib.NumberTheory.Harmonic.Bounds

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Approximation Algorithm for Finite Set Cover

This module develops the canonical greedy approximation algorithm for finite Set Cover over
`Computability.SetCoverInstance` (`PaperLib.Computability.Complexity.SetCover`), together with
Johnson's (1974) and Chvátal's (1979) harmonic approximation guarantees proved under standard
Lean axioms:

1. **Uncovered elements, marginal cover gain, and maximum set size**:
   `PaperLib.Optimization.GreedySetCover.uncovered`,
   `PaperLib.Optimization.GreedySetCover.marginalCoverGain`, and
   `PaperLib.Optimization.GreedySetCover.maxSetCard`, with definitional, membership, empty,
   insert, cover-characterization (`uncovered_eq_empty_iff_isCover`), exact drop
   (`card_uncovered_insert_add_marginalCoverGain`), and cover-gain lower bound
   (`sum_marginalCoverGain_ge_card_uncovered`) lemmas.
2. **Greedy selection step and termination**:
   `PaperLib.Optimization.GreedySetCover.greedyStep` (selecting the smallest-index unselected set
   with maximum positive marginal cover gain while uncovered elements remain) and
   `PaperLib.Optimization.GreedySetCover.greedySetCover` (`(greedyStep H)^[H.numSets] ∅`), step
   stability once covered, cardinality bounds `card_greedySetCover_le_numSets` and
   `card_greedySetCover_le_numElems`, and completeness `isCover_greedySetCover`.
3. **Chvátal (1979) and Johnson (1974) harmonic approximation bounds**:
   dual pricing over newly covered elements giving
   `card_greedySetCover_le_harmonic_maxSetCard_mul_minCoverSize`,
   `card_greedySetCover_le_harmonic_mul_minCoverSize`, and
   `card_greedySetCover_le_one_add_log_mul_minCoverSize` via `harmonic_le_one_add_log`.
4. **Base-case and sharpness witnesses**:
   `PaperLib.Optimization.GreedySetCover.singletonCover`,
   `PaperLib.Optimization.GreedySetCover.greedySuboptimalWitness` (`2 < 3`), and
   `PaperLib.Optimization.GreedySetCover.partialUncoverableWitness` (`IsCoverable` sharpness).

## Main declarations

- `PaperLib.Optimization.GreedySetCover.uncovered`,
  `PaperLib.Optimization.GreedySetCover.marginalCoverGain`,
  `PaperLib.Optimization.GreedySetCover.maxSetCard`,
  `PaperLib.Optimization.GreedySetCover.uncovered_eq_empty_iff_isCover`,
  `PaperLib.Optimization.GreedySetCover.card_uncovered_insert_add_marginalCoverGain`,
  `PaperLib.Optimization.GreedySetCover.sum_marginalCoverGain_ge_card_uncovered`.
- `PaperLib.Optimization.GreedySetCover.greedyStep`,
  `PaperLib.Optimization.GreedySetCover.greedySetCover`,
  `PaperLib.Optimization.GreedySetCover.greedyStep_iterate_stable`,
  `PaperLib.Optimization.GreedySetCover.card_greedySetCover_le_numSets`,
  `PaperLib.Optimization.GreedySetCover.card_greedySetCover_le_numElems`,
  `PaperLib.Optimization.GreedySetCover.isCover_greedySetCover`.
- `PaperLib.Optimization.GreedySetCover.card_greedySetCover_le_harmonic_maxSetCard_mul_minCoverSize`
  `PaperLib.Optimization.GreedySetCover.card_greedySetCover_le_harmonic_mul_minCoverSize`,
  `PaperLib.Optimization.GreedySetCover.card_greedySetCover_le_one_add_log_mul_minCoverSize`.
- `PaperLib.Optimization.GreedySetCover.singletonCover`,
  `PaperLib.Optimization.GreedySetCover.isCover_iff_eq_univ_singletonCover`,
  `PaperLib.Optimization.GreedySetCover.isCoverable_singletonCover`,
  `PaperLib.Optimization.GreedySetCover.minCoverSize_singletonCover`,
  `PaperLib.Optimization.GreedySetCover.greedySetCover_singletonCover`,
  `PaperLib.Optimization.GreedySetCover.greedySuboptimalWitness`,
  `PaperLib.Optimization.GreedySetCover.exists_minCoverSize_lt_card_greedySetCover`,
  `PaperLib.Optimization.GreedySetCover.partialUncoverableWitness`,
  `PaperLib.Optimization.GreedySetCover.exists_not_isCover_greedySetCover`.
-/

public section

open Computability (SetCoverInstance)

namespace PaperLib.Optimization.GreedySetCover

/-! ### Section 1: Uncovered Elements, Marginal Cover Gain, and Maximum Set Size -/

section MarginalGain

/-- Ground elements in `Fin H.numElems` not covered by any candidate set in `C`. -/
def uncovered (H : SetCoverInstance) (C : Finset (Fin H.numSets)) :
    Finset (Fin H.numElems) :=
  Finset.univ.filter fun v ↦ ∀ j ∈ C, v ∉ H.sets j

/-- Definitional unfolding of `uncovered`. -/
lemma uncovered_def (H : SetCoverInstance) (C : Finset (Fin H.numSets)) :
    uncovered H C = Finset.univ.filter fun v ↦ ∀ j ∈ C, v ∉ H.sets j := by rfl

/-- Membership characterization for `uncovered`. -/
@[grind =]
lemma mem_uncovered_iff {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    {v : Fin H.numElems} :
    v ∈ uncovered H C ↔ ∀ j ∈ C, v ∉ H.sets j := by
  simp [uncovered_def]

/-- When `C = ∅`, every ground element is uncovered. -/
@[simp, grind =]
lemma uncovered_empty (H : SetCoverInstance) : uncovered H ∅ = Finset.univ := by
  ext v
  simp [mem_uncovered_iff]

/-- Inserting a candidate set `j` removes `H.sets j` from the uncovered ground elements. -/
@[simp, grind =]
lemma uncovered_insert (H : SetCoverInstance) (C : Finset (Fin H.numSets))
    (j : Fin H.numSets) :
    uncovered H (insert j C) = uncovered H C \ H.sets j := by
  ext v
  simp only [mem_uncovered_iff, Finset.mem_insert, Finset.mem_sdiff, forall_eq_or_imp]
  tauto

/-- `uncovered` is antitone with respect to subset inclusion on `C`. -/
lemma uncovered_subset_of_subset {H : SetCoverInstance} {C₁ C₂ : Finset (Fin H.numSets)}
    (hsub : C₁ ⊆ C₂) : uncovered H C₂ ⊆ uncovered H C₁ := by
  intro v hv
  simp only [mem_uncovered_iff] at hv ⊢
  exact fun j hj ↦ hv j (hsub hj)

/-- `uncovered H C` is empty if and only if `C` is a valid set cover of `H`. -/
theorem uncovered_eq_empty_iff_isCover (H : SetCoverInstance) (C : Finset (Fin H.numSets)) :
    uncovered H C = ∅ ↔ H.IsCover C := by
  simp [Finset.eq_empty_iff_forall_notMem, SetCoverInstance.isCover_iff, mem_uncovered_iff]

/-- `uncovered H C` is nonempty if and only if `C` is not a set cover of `H`. -/
theorem uncovered_nonempty_iff_not_isCover (H : SetCoverInstance)
    (C : Finset (Fin H.numSets)) :
    (uncovered H C).Nonempty ↔ ¬ H.IsCover C := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, uncovered_eq_empty_iff_isCover]

/-- Marginal number of currently uncovered ground elements covered by candidate set `j`. -/
def marginalCoverGain (H : SetCoverInstance) (C : Finset (Fin H.numSets))
    (j : Fin H.numSets) : ℕ :=
  (H.sets j ∩ uncovered H C).card

/-- Definitional unfolding of `marginalCoverGain`. -/
lemma marginalCoverGain_def (H : SetCoverInstance) (C : Finset (Fin H.numSets))
    (j : Fin H.numSets) :
    marginalCoverGain H C j = (H.sets j ∩ uncovered H C).card := by rfl

/-- Initially, with `C = ∅`, the marginal cover gain of set `j` equals `(H.sets j).card`. -/
@[simp, grind =]
lemma marginalCoverGain_empty (H : SetCoverInstance) (j : Fin H.numSets) :
    marginalCoverGain H ∅ j = (H.sets j).card := by
  simp [marginalCoverGain_def]

/-- Any candidate set `j` already selected in `C` has zero marginal cover gain. -/
lemma marginalCoverGain_eq_zero_of_mem {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    {j : Fin H.numSets} (hj : j ∈ C) :
    marginalCoverGain H C j = 0 := by
  rw [marginalCoverGain_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  have hv' := Finset.mem_inter.mp hv
  exact (mem_uncovered_iff.mp hv'.2 j hj) hv'.1

/-- Inserting `j` into `C` makes the marginal cover gain of `j` equal to `0`. -/
@[simp, grind =]
lemma marginalCoverGain_insert_self (H : SetCoverInstance) (C : Finset (Fin H.numSets))
    (j : Fin H.numSets) :
    marginalCoverGain H (insert j C) j = 0 :=
  marginalCoverGain_eq_zero_of_mem (Finset.mem_insert_self j C)

/-- When `C` already covers `H`, every candidate set has marginal cover gain `0`. -/
lemma marginalCoverGain_eq_zero_of_isCover {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    (hC : H.IsCover C) (j : Fin H.numSets) :
    marginalCoverGain H C j = 0 := by
  rw [marginalCoverGain_def, (uncovered_eq_empty_iff_isCover H C).mpr hC,
    Finset.inter_empty, Finset.card_empty]

/-- Marginal cover gain of `j` is bounded above by `(H.sets j).card`. -/
lemma marginalCoverGain_le_card_sets (H : SetCoverInstance) (C : Finset (Fin H.numSets))
    (j : Fin H.numSets) :
    marginalCoverGain H C j ≤ (H.sets j).card :=
  Finset.card_le_card Finset.inter_subset_left

/-- Marginal cover gain of `j` is bounded above by `(uncovered H C).card`. -/
lemma marginalCoverGain_le_card_uncovered (H : SetCoverInstance) (C : Finset (Fin H.numSets))
    (j : Fin H.numSets) :
    marginalCoverGain H C j ≤ (uncovered H C).card :=
  Finset.card_le_card Finset.inter_subset_right

/-- Marginal cover gain is antitone in the selected family `C`. -/
lemma marginalCoverGain_le_of_subset {H : SetCoverInstance} {C₁ C₂ : Finset (Fin H.numSets)}
    (hsub : C₁ ⊆ C₂) (j : Fin H.numSets) :
    marginalCoverGain H C₂ j ≤ marginalCoverGain H C₁ j :=
  Finset.card_le_card (Finset.inter_subset_inter_left (uncovered_subset_of_subset hsub))

/-- Exact drop identity for uncovered cardinality upon inserting `j` into `C`. -/
theorem card_uncovered_insert_add_marginalCoverGain (H : SetCoverInstance)
    (C : Finset (Fin H.numSets)) (j : Fin H.numSets) :
    (uncovered H (insert j C)).card + marginalCoverGain H C j = (uncovered H C).card := by
  rw [uncovered_insert, marginalCoverGain_def, Finset.inter_comm (H.sets j)]
  exact Finset.card_sdiff_add_card_inter (uncovered H C) (H.sets j)

/-- Any set cover `D` of `H` has marginal cover gains over `C` summing to at least
`(uncovered H C).card`. -/
theorem sum_marginalCoverGain_ge_card_uncovered {H : SetCoverInstance}
    {C D : Finset (Fin H.numSets)} (hD : H.IsCover D) :
    (uncovered H C).card ≤ ∑ j ∈ D, marginalCoverGain H C j := by
  have hsub : uncovered H C ⊆ D.biUnion fun j ↦ H.sets j ∩ uncovered H C := by
    intro v hv
    obtain ⟨j, hjD, hvj⟩ := hD v
    exact Finset.mem_biUnion.mpr ⟨j, hjD, Finset.mem_inter.mpr ⟨hvj, hv⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Restricted version of `sum_marginalCoverGain_ge_card_uncovered` summing over `D \ C`. -/
theorem sum_sdiff_marginalCoverGain_ge_card_uncovered {H : SetCoverInstance}
    {C D : Finset (Fin H.numSets)} (hD : H.IsCover D) :
    (uncovered H C).card ≤ ∑ j ∈ D \ C, marginalCoverGain H C j := by
  have hsub : uncovered H C ⊆ (D \ C).biUnion fun j ↦ H.sets j ∩ uncovered H C := by
    intro v hv
    obtain ⟨j, hjD, hvj⟩ := hD v
    have hjnotC : j ∉ C := fun hjC ↦ (mem_uncovered_iff.mp hv j hjC) hvj
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_sdiff.mpr ⟨hjD, hjnotC⟩, Finset.mem_inter.mpr ⟨hvj, hv⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- On a coverable instance, every non-cover `C` admits an unselected set `j ∉ C` with strictly
positive marginal cover gain. -/
theorem exists_notMem_pos_marginalCoverGain {H : SetCoverInstance} (hcov : H.IsCoverable)
    {C : Finset (Fin H.numSets)} (hncov : ¬ H.IsCover C) :
    ∃ j ∉ C, 0 < marginalCoverGain H C j := by
  obtain ⟨D, hD⟩ := hcov
  have hpos : 0 < (uncovered H C).card :=
    Finset.card_pos.mpr ((uncovered_nonempty_iff_not_isCover H C).mpr hncov)
  have hsum : 0 < ∑ j ∈ D \ C, marginalCoverGain H C j :=
    hpos.trans_le (sum_sdiff_marginalCoverGain_ge_card_uncovered hD)
  by_contra! hall
  have hzero : ∑ j ∈ D \ C, marginalCoverGain H C j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Nat.eq_zero_of_le_zero (hall j (Finset.mem_sdiff.mp hj).2)
  omega

/-- Maximum cardinality of a candidate set in `H`, taking value `0` when `H.numSets = 0`. -/
def maxSetCard (H : SetCoverInstance) : ℕ :=
  (Finset.univ : Finset (Fin H.numSets)).sup fun j ↦ (H.sets j).card

/-- Definitional unfolding of `maxSetCard`. -/
lemma maxSetCard_def (H : SetCoverInstance) :
    maxSetCard H = (Finset.univ : Finset (Fin H.numSets)).sup fun j ↦ (H.sets j).card := by
  rfl

/-- Every candidate set `H.sets j` has cardinality at most `(maxSetCard H)`. -/
lemma card_sets_le_maxSetCard (H : SetCoverInstance) (j : Fin H.numSets) :
    (H.sets j).card ≤ (maxSetCard H) :=
  Finset.le_sup (f := fun k ↦ (H.sets k).card) (Finset.mem_univ j)

/-- Universal upper bound characterization for `maxSetCard`. -/
lemma maxSetCard_le_iff {H : SetCoverInstance} {k : ℕ} :
    (maxSetCard H) ≤ k ↔ ∀ j : Fin H.numSets, (H.sets j).card ≤ k := by
  simp [maxSetCard_def]

/-- `(maxSetCard H)` never exceeds `H.numElems`. -/
lemma maxSetCard_le_numElems (H : SetCoverInstance) : (maxSetCard H) ≤ H.numElems :=
  maxSetCard_le_iff.mpr fun j ↦
    (Finset.card_le_univ (H.sets j)).trans_eq (Fintype.card_fin H.numElems)

/-- When `H.numSets = 0`, `(maxSetCard H) = 0`. -/
lemma maxSetCard_eq_zero_of_numSets_eq_zero {H : SetCoverInstance} (h : H.numSets = 0) :
    (maxSetCard H) = 0 :=
  Nat.eq_zero_of_le_zero (maxSetCard_le_iff.mpr fun j ↦ Fin.elim0 (h ▸ j))

/-- Whenever `0 < H.numSets`, some candidate set attains `(maxSetCard H)`. -/
lemma exists_card_sets_eq_maxSetCard {H : SetCoverInstance} (hpos : 0 < H.numSets) :
    ∃ j : Fin H.numSets, (H.sets j).card = (maxSetCard H) := by
  have hne : (Finset.univ : Finset (Fin H.numSets)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k ↦ (H.sets k).card) hne
  exact ⟨j, le_antisymm (card_sets_le_maxSetCard H j)
    (maxSetCard_le_iff.mpr fun k ↦ hj k (by simp))⟩

/-- Volume lower bound: on any coverable instance,
`H.numElems ≤ H.minCoverSize * maxSetCard H`. -/
theorem numElems_le_minCoverSize_mul_maxSetCard {H : SetCoverInstance} (hcov : H.IsCoverable) :
    H.numElems ≤ H.minCoverSize * (maxSetCard H) := by
  obtain ⟨C, hC, hcard⟩ := H.exists_isCover_card_eq_minCoverSize hcov
  have hsub : (Finset.univ : Finset (Fin H.numElems)) ⊆ C.biUnion H.sets := by
    intro v _
    obtain ⟨j, hj, hv⟩ := hC v
    exact Finset.mem_biUnion.mpr ⟨j, hj, hv⟩
  calc
    H.numElems = (Finset.univ : Finset (Fin H.numElems)).card := (Fintype.card_fin _).symm
    _ ≤ (C.biUnion H.sets).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ C, (H.sets j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ C, (maxSetCard H) := Finset.sum_le_sum fun j _ ↦ card_sets_le_maxSetCard H j
    _ = H.minCoverSize * (maxSetCard H) := by rw [Finset.sum_const, smul_eq_mul, hcard]

end MarginalGain

/-! ### Section 2: Greedy Selection Step, Stability, and Termination -/

section GreedyAlgorithm

/-- One step of the greedy Set Cover algorithm on `H`: if `¬ H.IsCover C` and some unselected set
`j ∉ C` has positive marginal cover gain, inserts the smallest-index `j ∉ C` maximizing
`marginalCoverGain H C j`; otherwise returns `C`. -/
def greedyStep (H : SetCoverInstance) (C : Finset (Fin H.numSets)) :
    Finset (Fin H.numSets) :=
  let cand : Finset (Fin H.numSets) :=
    Finset.univ.filter fun j ↦ j ∉ C ∧ 0 < marginalCoverGain H C j
  if h : ¬ H.IsCover C ∧ cand.Nonempty then
    let best : Finset (Fin H.numSets) :=
      cand.filter fun j ↦ ∀ j' ∈ cand, marginalCoverGain H C j' ≤ marginalCoverGain H C j
    have hbest : best.Nonempty := by
      obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image cand (marginalCoverGain H C) h.2
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax⟩⟩
    insert (best.min' hbest) C
  else
    C

/-- Definitional unfolding of `greedyStep`. -/
lemma greedyStep_def (H : SetCoverInstance) (C : Finset (Fin H.numSets)) :
    greedyStep H C =
      let cand : Finset (Fin H.numSets) :=
        Finset.univ.filter fun j ↦ j ∉ C ∧ 0 < marginalCoverGain H C j
      if h : ¬ H.IsCover C ∧ cand.Nonempty then
        let best : Finset (Fin H.numSets) :=
          cand.filter fun j ↦ ∀ j' ∈ cand, marginalCoverGain H C j' ≤ marginalCoverGain H C j
        have hbest : best.Nonempty := by
          obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image cand (marginalCoverGain H C) h.2
          exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax⟩⟩
        insert (best.min' hbest) C
      else
        C := by rfl

/-- Once `C` is a valid cover, `greedyStep H` acts as the identity on `C`. -/
theorem greedyStep_eq_self_of_isCover {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    (hC : H.IsCover C) :
    greedyStep H C = C := by
  rw [greedyStep_def]
  dsimp only
  split_ifs with h
  · exact absurd hC h.1
  · rfl

/-- If no unselected candidate set has positive marginal gain over `C`, `greedyStep H` acts as the
identity on `C`. -/
theorem greedyStep_eq_self_of_forall_marginalCoverGain_eq_zero {H : SetCoverInstance}
    {C : Finset (Fin H.numSets)} (h : ∀ j ∉ C, marginalCoverGain H C j = 0) :
    greedyStep H C = C := by
  rw [greedyStep_def]
  dsimp only
  split_ifs with hcond
  · obtain ⟨j, hj⟩ := hcond.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact absurd (h j hj.1) (Nat.ne_of_gt hj.2)
  · rfl

/-- Explicit specification characterization of a nontrivial greedy step. -/
theorem greedyStep_eq_insert_of_spec {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    {jstar : Fin H.numSets} (hncov : ¬ H.IsCover C) (hjstar : jstar ∉ C)
    (hpos : 0 < marginalCoverGain H C jstar)
    (hmax : ∀ j ∉ C, marginalCoverGain H C j ≤ marginalCoverGain H C jstar)
    (hmin : ∀ j ∉ C, marginalCoverGain H C j = marginalCoverGain H C jstar → jstar ≤ j) :
    greedyStep H C = insert jstar C := by
  rw [greedyStep_def]
  dsimp only
  set cand : Finset (Fin H.numSets) :=
    Finset.univ.filter fun j ↦ j ∉ C ∧ 0 < marginalCoverGain H C j
  have hjcand : jstar ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ jstar, hjstar, hpos⟩
  split_ifs with hcond
  · congr 1
    set best : Finset (Fin H.numSets) :=
      cand.filter fun j ↦ ∀ j' ∈ cand, marginalCoverGain H C j' ≤ marginalCoverGain H C j
    have hbest_mem : ∀ hbest : best.Nonempty, best.min' hbest = jstar := by
      intro hbest
      have hj_best : best.min' hbest ∈ best := Finset.min'_mem best hbest
      have hj_cand : best.min' hbest ∈ cand := (Finset.mem_filter.mp hj_best).1
      have hj_not : best.min' hbest ∉ C := (Finset.mem_filter.mp hj_cand).2.1
      have hle1 : marginalCoverGain H C (best.min' hbest) ≤ marginalCoverGain H C jstar :=
        hmax _ hj_not
      have hle2 : marginalCoverGain H C jstar ≤ marginalCoverGain H C (best.min' hbest) :=
        (Finset.mem_filter.mp hj_best).2 jstar hjcand
      have heq : marginalCoverGain H C (best.min' hbest) = marginalCoverGain H C jstar :=
        le_antisymm hle1 hle2
      have hle_idx : jstar ≤ best.min' hbest := hmin _ hj_not heq
      have hjstar_best : jstar ∈ best := by
        refine Finset.mem_filter.mpr ⟨hjcand, fun j' hj' ↦ ?_⟩
        exact hmax j' (Finset.mem_filter.mp hj').2.1
      have hge_idx : best.min' hbest ≤ jstar := Finset.min'_le best jstar hjstar_best
      exact le_antisymm hge_idx hle_idx
    exact hbest_mem _
  · exact False.elim (hcond ⟨hncov, ⟨jstar, hjcand⟩⟩)

/-- Existence and optimality properties of the inserted set in a nontrivial `greedyStep`. -/
theorem exists_greedyStep_eq_insert_of_not_isCover {H : SetCoverInstance}
    {C : Finset (Fin H.numSets)} (hncov : ¬ H.IsCover C)
    (hpos : ∃ j ∉ C, 0 < marginalCoverGain H C j) :
    ∃ jstar : Fin H.numSets,
      jstar ∉ C ∧ 0 < marginalCoverGain H C jstar ∧
        (∀ j : Fin H.numSets, marginalCoverGain H C j ≤ marginalCoverGain H C jstar) ∧
        (∀ j ∉ C, marginalCoverGain H C j = marginalCoverGain H C jstar → jstar ≤ j) ∧
        greedyStep H C = insert jstar C := by
  let cand : Finset (Fin H.numSets) :=
    Finset.univ.filter fun j ↦ j ∉ C ∧ 0 < marginalCoverGain H C j
  have hcand : cand.Nonempty := by
    obtain ⟨j, hjC, hjpos⟩ := hpos
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjC, hjpos⟩⟩
  let best : Finset (Fin H.numSets) :=
    cand.filter fun j ↦ ∀ j' ∈ cand, marginalCoverGain H C j' ≤ marginalCoverGain H C j
  have hbest : best.Nonempty := by
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image cand (marginalCoverGain H C) hcand
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hmax⟩⟩
  let jstar := best.min' hbest
  have hjstar_best : jstar ∈ best := Finset.min'_mem best hbest
  have hjstar_cand : jstar ∈ cand := (Finset.mem_filter.mp hjstar_best).1
  have hjstar_not : jstar ∉ C := (Finset.mem_filter.mp hjstar_cand).2.1
  have hjstar_pos : 0 < marginalCoverGain H C jstar := (Finset.mem_filter.mp hjstar_cand).2.2
  have hmax_all : ∀ j : Fin H.numSets, marginalCoverGain H C j ≤ marginalCoverGain H C jstar := by
    intro j
    by_cases hjC : j ∈ C
    · rw [marginalCoverGain_eq_zero_of_mem hjC]
      exact Nat.zero_le _
    · by_cases hjpos : 0 < marginalCoverGain H C j
      · exact (Finset.mem_filter.mp hjstar_best).2 j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjC, hjpos⟩)
      · have hj0 : marginalCoverGain H C j = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hjpos)
        rw [hj0]
        exact Nat.zero_le _
  have hmin : ∀ j ∉ C, marginalCoverGain H C j = marginalCoverGain H C jstar → jstar ≤ j := by
    intro j hjC heq
    have hj_cand : j ∈ cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjC, heq ▸ hjstar_pos⟩
    have hj_best : j ∈ best :=
      Finset.mem_filter.mpr ⟨hj_cand, fun j' _ ↦ heq ▸ hmax_all j'⟩
    exact Finset.min'_le best j hj_best
  refine ⟨jstar, hjstar_not, hjstar_pos, hmax_all, hmin, ?_⟩
  exact greedyStep_eq_insert_of_spec hncov hjstar_not hjstar_pos
    (fun j _ ↦ hmax_all j) hmin

/-- `C` is always a subset of `greedyStep H C`. -/
lemma subset_greedyStep (H : SetCoverInstance) (C : Finset (Fin H.numSets)) :
    C ⊆ greedyStep H C := by
  rw [greedyStep_def]
  dsimp only
  split_ifs with h
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

/-- Iterates of `greedyStep H` are monotone under `≤`. -/
lemma greedyStep_iterate_subset (H : SetCoverInstance) (C : Finset (Fin H.numSets))
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    (greedyStep H)^[t₁] C ⊆ (greedyStep H)^[t₂] C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  rw [add_comm, Function.iterate_add_apply]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_greedyStep H _)

/-- Iterating `greedyStep H` stabilizes once a cover is reached. -/
theorem greedyStep_iterate_eq_self_of_isCover {H : SetCoverInstance}
    {C : Finset (Fin H.numSets)} (hC : H.IsCover C) (t : ℕ) :
    (greedyStep H)^[t] C = C := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, greedyStep_eq_self_of_isCover hC, ih]

/-- For `t₁ ≤ t₂`, if `(greedyStep H)^[t₁] C` is already a cover, then all later iterates equal
`(greedyStep H)^[t₁] C`. -/
theorem greedyStep_iterate_stable {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (hC : H.IsCover ((greedyStep H)^[t₁] C)) :
    (greedyStep H)^[t₂] C = (greedyStep H)^[t₁] C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply, greedyStep_iterate_eq_self_of_isCover hC]

/-- Each greedy step increases cardinality by at most `1`. -/
lemma card_greedyStep_le (H : SetCoverInstance) (C : Finset (Fin H.numSets)) :
    (greedyStep H C).card ≤ C.card + 1 := by
  rw [greedyStep_def]
  dsimp only
  split_ifs
  · exact Finset.card_insert_le _ _
  · exact Nat.le_succ _

/-- Potential invariant: `(greedyStep H C).card + (uncovered H (greedyStep H C)).card` never
exceeds `C.card + (uncovered H C).card`. -/
lemma card_greedyStep_add_card_uncovered_le (H : SetCoverInstance)
    (C : Finset (Fin H.numSets)) :
    (greedyStep H C).card + (uncovered H (greedyStep H C)).card ≤
      C.card + (uncovered H C).card := by
  by_cases hcond : ¬ H.IsCover C ∧ ∃ j ∉ C, 0 < marginalCoverGain H C j
  · obtain ⟨jstar, hjnot, hjpos, _, _, hstep⟩ :=
      exists_greedyStep_eq_insert_of_not_isCover hcond.1 hcond.2
    rw [hstep, Finset.card_insert_of_notMem hjnot]
    have hdrop := card_uncovered_insert_add_marginalCoverGain H C jstar
    omega
  · rw [greedyStep_def]
    dsimp only
    split_ifs with h
    · obtain ⟨j, hj⟩ := h.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact False.elim (hcond ⟨h.1, j, hj⟩)
    · exact le_rfl

/-- After `t` greedy steps from `∅`, at most `t` sets have been selected. -/
lemma card_greedyStep_iterate_le (H : SetCoverInstance) (t : ℕ) :
    ((greedyStep H)^[t] ∅).card ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (card_greedyStep_le H _).trans (Nat.succ_le_succ ih)

/-- After `t` greedy steps from `∅`, selected plus uncovered cardinalities total at most
`H.numElems`. -/
lemma card_greedyStep_iterate_add_card_uncovered_le (H : SetCoverInstance) (t : ℕ) :
    ((greedyStep H)^[t] ∅).card + (uncovered H ((greedyStep H)^[t] ∅)).card ≤ H.numElems := by
  induction t with
  | zero =>
    simp [Fintype.card_fin]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (card_greedyStep_add_card_uncovered_le H _).trans ih

/-- Canonical greedy Set Cover output formed by iterating `greedyStep H` for `H.numSets` steps
starting from `∅`. -/
def greedySetCover (H : SetCoverInstance) : Finset (Fin H.numSets) :=
  (greedyStep H)^[H.numSets] ∅

/-- Definitional unfolding of `greedySetCover`. -/
lemma greedySetCover_def (H : SetCoverInstance) :
    greedySetCover H = (greedyStep H)^[H.numSets] ∅ := by rfl

/-- `(greedySetCover H)` selects at most `H.numSets` candidate sets. -/
theorem card_greedySetCover_le_numSets (H : SetCoverInstance) :
    (greedySetCover H).card ≤ H.numSets :=
  (Finset.card_le_univ (greedySetCover H)).trans_eq (Fintype.card_fin H.numSets)

/-- `(greedySetCover H)` selects at most `H.numElems` candidate sets. -/
theorem card_greedySetCover_le_numElems (H : SetCoverInstance) :
    (greedySetCover H).card ≤ H.numElems :=
  Nat.le_trans (Nat.le_add_right _ _)
    (card_greedyStep_iterate_add_card_uncovered_le H H.numSets)

private lemma greedyStep_iterate_card_or_isCover {H : SetCoverInstance} (hcov : H.IsCoverable)
    (t : ℕ) :
    ((greedyStep H)^[t] ∅).card = t ∨ H.IsCover ((greedyStep H)^[t] ∅) := by
  induction t with
  | zero => left; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    by_cases hC : H.IsCover ((greedyStep H)^[t] ∅)
    · right
      rwa [greedyStep_eq_self_of_isCover hC]
    · obtain hcard | hcov_t := ih
      · obtain ⟨jstar, hjnot, _, _, _, hstep⟩ :=
          exists_greedyStep_eq_insert_of_not_isCover hC
            (exists_notMem_pos_marginalCoverGain hcov hC)
        left
        rw [hstep, Finset.card_insert_of_notMem hjnot, hcard]
      · exact False.elim (hC hcov_t)

/-- Whenever `H` is coverable, `(greedySetCover H)` is a valid set cover of `H`. -/
theorem isCover_greedySetCover {H : SetCoverInstance} (hcov : H.IsCoverable) :
    H.IsCover (greedySetCover H) := by
  obtain hcard | hC := greedyStep_iterate_card_or_isCover hcov H.numSets
  · have huniv : greedySetCover H = Finset.univ :=
      Finset.eq_univ_of_card (greedySetCover H)
        (by rw [greedySetCover_def, hcard, Fintype.card_fin])
    rw [huniv]
    exact H.isCoverable_iff_isCover_univ.mp hcov
  · exact hC

/-- On any coverable instance, `H.minCoverSize ≤ (greedySetCover H).card`. -/
theorem minCoverSize_le_card_greedySetCover {H : SetCoverInstance} (hcov : H.IsCoverable) :
    H.minCoverSize ≤ (greedySetCover H).card :=
  H.minCoverSize_le_card (isCover_greedySetCover hcov)

end GreedyAlgorithm

/-! ### Section 3: Chvátal (1979) and Johnson (1974) Harmonic Approximation Bounds -/

section HarmonicApproximation

private lemma greedy_stop_properties {H : SetCoverInstance} (hcov : H.IsCoverable) :
    let T := (greedySetCover H).card
    (∀ t < T, ¬ H.IsCover ((greedyStep H)^[t] ∅)) ∧
      H.IsCover ((greedyStep H)^[T] ∅) ∧
      (greedyStep H)^[T] ∅ = (greedySetCover H) := by
  intro T
  have hT_le : T ≤ H.numSets := (card_greedySetCover_le_numSets H)
  have hnot : ∀ t < T, ¬ H.IsCover ((greedyStep H)^[t] ∅) := by
    intro t ht hC
    have hstab : (greedySetCover H) = (greedyStep H)^[t] ∅ :=
      greedyStep_iterate_stable (ht.le.trans hT_le) hC
    have hcard : T ≤ t := by
      change (greedySetCover H).card ≤ t
      rw [hstab]
      exact card_greedyStep_iterate_le H t
    omega
  have hcard_T : ((greedyStep H)^[T] ∅).card = T := by
    by_cases hT0 : T = 0
    · simp [hT0]
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hT0
      have ht_lt : t < T := by omega
      have hnt : ¬ H.IsCover ((greedyStep H)^[t] ∅) := hnot t ht_lt
      have hct : ((greedyStep H)^[t] ∅).card = t :=
        (greedyStep_iterate_card_or_isCover hcov t).resolve_right hnt
      obtain ⟨jstar, hjnot, _, _, _, hstep⟩ :=
        exists_greedyStep_eq_insert_of_not_isCover hnt
          (exists_notMem_pos_marginalCoverGain hcov hnt)
      rw [ht, Function.iterate_succ_apply', hstep, Finset.card_insert_of_notMem hjnot, hct]
  have hcov_T : H.IsCover ((greedyStep H)^[T] ∅) := by
    by_cases hEq : T = H.numSets
    · rw [hEq]
      exact isCover_greedySetCover hcov
    · have hT_lt : T < H.numSets := lt_of_le_of_ne hT_le hEq
      by_contra hncov
      obtain ⟨jstar, hjnot, _, _, _, hstep⟩ :=
        exists_greedyStep_eq_insert_of_not_isCover hncov
          (exists_notMem_pos_marginalCoverGain hcov hncov)
      have hsucc : ((greedyStep H)^[T + 1] ∅).card = T + 1 := by
        rw [Function.iterate_succ_apply', hstep, Finset.card_insert_of_notMem hjnot, hcard_T]
      have hsub : (greedyStep H)^[T + 1] ∅ ⊆ (greedySetCover H) :=
        greedyStep_iterate_subset H ∅ hT_lt
      have hle : T + 1 ≤ T := hsucc ▸ Finset.card_le_card hsub
      omega
  exact ⟨hnot, hcov_T, (greedyStep_iterate_stable hT_le hcov_T).symm⟩

private lemma harmonic_mono_real {a b : ℕ} (h : a ≤ b) :
    (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  have hq : harmonic a ≤ harmonic b := by
    rw [harmonic, harmonic]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ ↦ by positivity
  exact_mod_cast hq

private lemma sub_mul_one_div_le_harmonic_sub {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d)
    (hd : 0 < d) :
    ((b - a : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) ≤ (harmonic b : ℝ) - (harmonic a : ℝ) := by
  have hharm : (harmonic b : ℝ) - (harmonic a : ℝ) =
      ∑ k ∈ Finset.Ico a b, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    have hq : harmonic a + ∑ k ∈ Finset.Ico a b, ((k + 1 : ℕ) : ℚ)⁻¹ = harmonic b := by
      simpa [harmonic] using Finset.sum_range_add_sum_Ico (fun k : ℕ ↦ ((k + 1 : ℕ) : ℚ)⁻¹) hab
    have hr : (harmonic a : ℝ) + ∑ k ∈ Finset.Ico a b, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
        (harmonic b : ℝ) := by
      have hcast := congrArg (Rat.cast : ℚ → ℝ) hq
      simpa [Rat.cast_add, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using hcast
    linarith
  have hlhs : ((b - a : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) =
      ∑ _k ∈ Finset.Ico a b, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hharm, hlhs]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hklt : k < b := (Finset.mem_Ico.mp hk).2
  have hkd : k + 1 ≤ d := le_trans hklt hbd
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hkd_real : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
  exact one_div_le_one_div_of_le hkpos hkd_real

/-- **Chvátal's theorem (1979)**: on any coverable Set Cover instance `H`, the greedy cover has
cardinality at most `harmonic (maxSetCard H) * H.minCoverSize`. -/
theorem card_greedySetCover_le_harmonic_maxSetCard_mul_minCoverSize {H : SetCoverInstance}
    (hcov : H.IsCoverable) :
    ((greedySetCover H).card : ℝ) ≤ (harmonic (maxSetCard H) : ℝ) * (H.minCoverSize : ℝ) := by
  obtain ⟨hnot, hcov_T, hEq_T⟩ := greedy_stop_properties hcov
  set T : ℕ := (greedySetCover H).card
  let C : ℕ → Finset (Fin H.numSets) := fun t ↦ (greedyStep H)^[t] ∅
  let N : ℕ → Finset (Fin H.numElems) := fun t ↦ uncovered H (C t) \ uncovered H (C (t + 1))
  let d : ℕ → ℕ := fun t ↦ (N t).card
  have hstep_prop : ∀ t < T, 0 < d t ∧
      ∀ j : Fin H.numSets, marginalCoverGain H (C t) j ≤ d t := by
    intro t ht
    obtain ⟨jstar, _, hjpos, hmax, _, hstep⟩ :=
      exists_greedyStep_eq_insert_of_not_isCover (hnot t ht)
        (exists_notMem_pos_marginalCoverGain hcov (hnot t ht))
    have hN_eq : N t = H.sets jstar ∩ uncovered H (C t) := by
      dsimp only [N, C]
      rw [Function.iterate_succ_apply', hstep, uncovered_insert H]
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hd_eq : d t = marginalCoverGain H (C t) jstar := by
      rw [marginalCoverGain_def]
      exact congrArg Finset.card hN_eq
    exact ⟨hd_eq ▸ hjpos, fun j ↦ hd_eq ▸ hmax j⟩
  let price : Fin H.numElems → ℝ :=
    fun v ↦ ∑ t ∈ Finset.range T, if v ∈ N t then (1 : ℝ) / (d t : ℝ) else 0
  have hprice_nonneg : ∀ v : Fin H.numElems, 0 ≤ price v := by
    intro v
    refine Finset.sum_nonneg fun t _ ↦ ?_
    split_ifs <;> positivity
  have hsum_price : ∑ v : Fin H.numElems, price v = (T : ℝ) := by
    calc
      ∑ v : Fin H.numElems, price v
        = ∑ t ∈ Finset.range T,
            ∑ v : Fin H.numElems, (if v ∈ N t then (1 : ℝ) / (d t : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ t ∈ Finset.range T, ∑ _v ∈ N t, (1 : ℝ) / (d t : ℝ) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ t ∈ Finset.range T, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hd_pos : 0 < d t := (hstep_prop t (Finset.mem_range.mp ht)).1
          have hd_ne : (d t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hd_ne]
      _ = (T : ℝ) := by simp
  have hset_price : ∀ j : Fin H.numSets,
      ∑ v ∈ H.sets j, price v ≤ (harmonic (H.sets j).card : ℝ) := by
    intro j
    let u : ℕ → ℕ := fun t ↦ marginalCoverGain H (C t) j
    have hu_drop : ∀ t : ℕ,
        u (t + 1) ≤ u t ∧ (H.sets j ∩ N t).card = u t - u (t + 1) := by
      intro t
      have hC_sub : C t ⊆ C (t + 1) := by
        dsimp only [C]
        rw [Function.iterate_succ_apply']
        exact subset_greedyStep H _
      have hle := marginalCoverGain_le_of_subset hC_sub j
      have hunc_sub : uncovered H (C (t + 1)) ⊆ uncovered H (C t) :=
        uncovered_subset_of_subset hC_sub
      have hinter_eq : H.sets j ∩ N t =
          (H.sets j ∩ uncovered H (C t)) \ (H.sets j ∩ uncovered H (C (t + 1))) := by
        dsimp only [N]
        ext v
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        tauto
      have hsub_inter : H.sets j ∩ uncovered H (C (t + 1)) ⊆ H.sets j ∩ uncovered H (C t) :=
        Finset.inter_subset_inter_left hunc_sub
      refine ⟨hle, ?_⟩
      rw [hinter_eq, Finset.card_sdiff_of_subset hsub_inter]
      rfl
    have hsum_j : ∑ v ∈ H.sets j, price v =
        ∑ t ∈ Finset.range T, ((u t - u (t + 1) : ℕ) : ℝ) * ((1 : ℝ) / (d t : ℝ)) := by
      calc
        ∑ v ∈ H.sets j, price v
          = ∑ t ∈ Finset.range T,
              ∑ v ∈ H.sets j, (if v ∈ N t then (1 : ℝ) / (d t : ℝ) else 0) :=
            Finset.sum_comm
        _ = ∑ t ∈ Finset.range T, ∑ _v ∈ H.sets j ∩ N t, (1 : ℝ) / (d t : ℝ) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        _ = ∑ t ∈ Finset.range T, ((u t - u (t + 1) : ℕ) : ℝ) * ((1 : ℝ) / (d t : ℝ)) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul, (hu_drop t).2]
    rw [hsum_j]
    have hstep_le :
        ∑ t ∈ Finset.range T, ((u t - u (t + 1) : ℕ) : ℝ) * ((1 : ℝ) / (d t : ℝ)) ≤
          ∑ t ∈ Finset.range T, ((harmonic (u t) : ℝ) - (harmonic (u (t + 1)) : ℝ)) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have htT : t < T := Finset.mem_range.mp ht
      have hp := hstep_prop t htT
      exact sub_mul_one_div_le_harmonic_sub (hu_drop t).1 (hp.2 j) hp.1
    refine hstep_le.trans ?_
    rw [Finset.sum_range_sub' (fun t ↦ (harmonic (u t) : ℝ)) T]
    have hu0 : u 0 = (H.sets j).card := by simp [u, C]
    have huT_nonneg : 0 ≤ (harmonic (u T) : ℝ) := by
      simpa using harmonic_mono_real (Nat.zero_le (u T))
    rw [hu0]
    linarith
  obtain ⟨Copt, hCopt, hcard_opt⟩ := H.exists_isCover_card_eq_minCoverSize hcov
  have hcov_ineq : ∑ v : Fin H.numElems, price v ≤
      ∑ j ∈ Copt, ∑ v ∈ H.sets j, price v := by
    calc
      ∑ v : Fin H.numElems, price v
        ≤ ∑ v : Fin H.numElems, ∑ j ∈ Copt, (if v ∈ H.sets j then price v else 0) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          obtain ⟨j, hj, hv⟩ := hCopt v
          have hle := Finset.single_le_sum
            (f := fun j' ↦ if v ∈ H.sets j' then price v else 0)
            (fun j' _ ↦ by by_cases hv' : v ∈ H.sets j' <;> simp [hv', hprice_nonneg v]) hj
          simpa [hv] using hle
      _ = ∑ j ∈ Copt, ∑ v : Fin H.numElems, (if v ∈ H.sets j then price v else 0) :=
          Finset.sum_comm
      _ = ∑ j ∈ Copt, ∑ v ∈ H.sets j, price v := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    ((greedySetCover H).card : ℝ)
      = ∑ v : Fin H.numElems, price v := hsum_price.symm
    _ ≤ ∑ j ∈ Copt, ∑ v ∈ H.sets j, price v := hcov_ineq
    _ ≤ ∑ _j ∈ Copt, (harmonic (maxSetCard H) : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact (hset_price j).trans (harmonic_mono_real (card_sets_le_maxSetCard H j))
    _ = (harmonic (maxSetCard H) : ℝ) * (H.minCoverSize : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_opt, mul_comm]

/-- **Harmonic ground-cardinality bound (Johnson 1974 / Chvátal 1979)**: on any coverable Set
Cover instance `H`,
`((greedySetCover H).card : ℝ) ≤ (harmonic H.numElems : ℝ) * H.minCoverSize`. -/
theorem card_greedySetCover_le_harmonic_mul_minCoverSize {H : SetCoverInstance}
    (hcov : H.IsCoverable) :
    ((greedySetCover H).card : ℝ) ≤ (harmonic H.numElems : ℝ) * (H.minCoverSize : ℝ) := by
  refine (card_greedySetCover_le_harmonic_maxSetCard_mul_minCoverSize hcov).trans ?_
  exact mul_le_mul_of_nonneg_right (harmonic_mono_real (maxSetCard_le_numElems H))
    (Nat.cast_nonneg _)

/-- **Logarithmic approximation bound (Johnson 1974)**: on any coverable Set Cover instance `H`
with `1 ≤ H.numElems`,
`((greedySetCover H).card : ℝ) ≤ (1 + Real.log H.numElems) * H.minCoverSize`.
-/
theorem card_greedySetCover_le_one_add_log_mul_minCoverSize {H : SetCoverInstance}
    (hcov : H.IsCoverable) (hne : 1 ≤ H.numElems) :
    ((greedySetCover H).card : ℝ) ≤ (1 + Real.log H.numElems) * (H.minCoverSize : ℝ) := by
  refine (card_greedySetCover_le_harmonic_mul_minCoverSize hcov).trans ?_
  have hlog : (harmonic H.numElems : ℝ) ≤ 1 + Real.log H.numElems := by
    have hy : (1 : ℝ) ≤ (H.numElems : ℝ) := by exact_mod_cast hne
    simpa [Nat.floor_natCast] using harmonic_floor_le_one_add_log (H.numElems : ℝ) hy
  exact mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg _)

end HarmonicApproximation

/-! ### Section 4: Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Base-case Set Cover family of `n` disjoint singleton sets on `Fin n`. -/
@[expose]
def singletonCover (n : ℕ) : SetCoverInstance :=
  ⟨n, n, fun j ↦ {j}⟩

/-- Definitional unfolding of `PaperLib.Optimization.GreedySetCover.singletonCover`. -/
lemma singletonCover_def (n : ℕ) :
    singletonCover n = ⟨n, n, fun j ↦ {j}⟩ := rfl

@[simp, grind =]
lemma numElems_singletonCover (n : ℕ) : (singletonCover n).numElems = n := rfl

@[simp, grind =]
lemma numSets_singletonCover (n : ℕ) : (singletonCover n).numSets = n := rfl

@[simp, grind =]
lemma sets_singletonCover (n : ℕ) (j : Fin n) : (singletonCover n).sets j = {j} := rfl

/-- On `singletonCover n`, the full index set `Finset.univ` is the unique set cover. -/
theorem isCover_iff_eq_univ_singletonCover (n : ℕ) (C : Finset (Fin n)) :
    (singletonCover n).IsCover C ↔ C = Finset.univ := by
  constructor
  · intro hC
    ext v
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨j, hj, hv⟩ := hC v
    have hv' : (⟨v.1, v.2⟩ : Fin n) ∈ ({(⟨j.1, j.2⟩ : Fin n)} : Finset (Fin n)) := hv
    have heq : v.1 = j.1 := congrArg Fin.val (Finset.mem_singleton.mp hv')
    exact Fin.ext heq ▸ hj
  · rintro rfl v
    exact ⟨v, Finset.mem_univ v, Finset.mem_singleton_self v⟩

/-- `singletonCover n` is coverable for every `n : ℕ`. -/
theorem isCoverable_singletonCover (n : ℕ) : (singletonCover n).IsCoverable :=
  ⟨Finset.univ, (isCover_iff_eq_univ_singletonCover n Finset.univ).mpr rfl⟩

/-- `singletonCover n` has minimum cover size `n`. -/
theorem minCoverSize_singletonCover (n : ℕ) : (singletonCover n).minCoverSize = n := by
  obtain ⟨C, hC, hcard⟩ :=
    (singletonCover n).exists_isCover_card_eq_minCoverSize (isCoverable_singletonCover n)
  have hC_univ : C = Finset.univ := (isCover_iff_eq_univ_singletonCover n C).mp hC
  rw [← hcard, hC_univ, Finset.card_univ, Fintype.card_fin, numSets_singletonCover]

/-- The greedy Set Cover algorithm selects `Finset.univ` on `singletonCover n`. -/
theorem greedySetCover_singletonCover (n : ℕ) :
    greedySetCover (singletonCover n) = Finset.univ :=
  (isCover_iff_eq_univ_singletonCover n _).mp
    (isCover_greedySetCover (isCoverable_singletonCover n))

/-- Concrete Set Cover witness with `6` ground elements and `3` sets (`{0,1,2,3}`, `{0,1,4}`,
`{2,3,5}`) where the greedy algorithm strictly exceeds `minCoverSize` (`2 < 3`). -/
def greedySuboptimalWitness : SetCoverInstance :=
  ⟨6, 3, fun j ↦ if j.1 = 0 then {0, 1, 2, 3} else if j.1 = 1 then {0, 1, 4} else {2, 3, 5}⟩

lemma greedySuboptimalWitness_def :
    greedySuboptimalWitness =
      ⟨6, 3, fun j ↦ if j.1 = 0 then {0, 1, 2, 3} else if j.1 = 1 then {0, 1, 4} else {2, 3, 5}⟩ :=
  by rfl

/-- `greedySuboptimalWitness` is coverable (via sets `1` and `2`). -/
theorem isCoverable_greedySuboptimalWitness : greedySuboptimalWitness.IsCoverable := by
  rw [greedySuboptimalWitness_def]
  refine ⟨{1, 2}, fun v ↦ ?_⟩
  fin_cases v <;> decide

/-- `greedySuboptimalWitness` has `minCoverSize = 2`. -/
theorem minCoverSize_greedySuboptimalWitness : greedySuboptimalWitness.minCoverSize = 2 := by
  have hcov2 : greedySuboptimalWitness.IsCover ({1, 2} : Finset (Fin 3)) := by
    dsimp only [greedySuboptimalWitness]
    intro v
    fin_cases v <;> decide
  have hle : greedySuboptimalWitness.minCoverSize ≤ 2 :=
    (greedySuboptimalWitness.minCoverSize_le_card hcov2).trans_eq (by decide)
  have hmax : (maxSetCard greedySuboptimalWitness) ≤ 4 := by
    rw [greedySuboptimalWitness_def]
    exact maxSetCard_le_iff.mpr fun j ↦ by fin_cases j <;> decide
  have hvol := numElems_le_minCoverSize_mul_maxSetCard
    isCoverable_greedySuboptimalWitness
  have hge : 2 ≤ greedySuboptimalWitness.minCoverSize := by
    have hnum : greedySuboptimalWitness.numElems = 6 := rfl
    rw [hnum] at hvol
    nlinarith
  exact le_antisymm hle hge

/-- On `greedySuboptimalWitness`, `greedySetCover` selects all `3` sets (`Finset.univ`). -/
theorem greedySetCover_greedySuboptimalWitness :
    (greedySetCover greedySuboptimalWitness) = Finset.univ := by
  rw [greedySuboptimalWitness_def, greedySetCover_def]
  set H₀ : SetCoverInstance :=
    ⟨6, 3, fun j ↦ if j.1 = 0 then {0, 1, 2, 3} else if j.1 = 1 then {0, 1, 4} else {2, 3, 5}⟩
  have hs0 : greedyStep H₀ ∅ = ({0} : Finset (Fin 3)) :=
    greedyStep_eq_insert_of_spec
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 : greedyStep H₀ {0} = insert 1 ({0} : Finset (Fin 3)) :=
    greedyStep_eq_insert_of_spec
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs2 : greedyStep H₀ (insert 1 ({0} : Finset (Fin 3))) =
      insert 2 (insert 1 ({0} : Finset (Fin 3))) :=
    greedyStep_eq_insert_of_spec
      (by decide) (by decide) (by decide) (by decide) (by decide)
  change (greedyStep H₀)^[3] ∅ = Finset.univ
  rw [Function.iterate_succ_apply, hs0, Function.iterate_succ_apply, hs1,
    Function.iterate_one, hs2]
  decide

/-- Non-optimality witness: `greedySetCover` can strictly exceed `minCoverSize` on a coverable
instance (`2 < 3`). -/
theorem exists_minCoverSize_lt_card_greedySetCover :
    ∃ H : SetCoverInstance, H.IsCoverable ∧ H.minCoverSize < (greedySetCover H).card := by
  refine ⟨greedySuboptimalWitness, isCoverable_greedySuboptimalWitness, ?_⟩
  rw [minCoverSize_greedySuboptimalWitness, greedySetCover_greedySuboptimalWitness]
  decide

/-- Sharpness witness for `H.IsCoverable`: an instance on `2` elements with a single set `{0}`
has `greedySetCover = {0}` (card `1`) and `minCoverSize = 0`, yet `greedySetCover` is not a cover
and violates the harmonic bound `1 ≤ harmonic 2 * 0`. -/
def partialUncoverableWitness : SetCoverInstance :=
  ⟨2, 1, fun _ ↦ {0}⟩

lemma partialUncoverableWitness_def :
    partialUncoverableWitness = ⟨2, 1, fun _ ↦ {0}⟩ := by rfl

/-- Without `H.IsCoverable`, `greedySetCover` need not be a cover and may exceed
`harmonic H.numElems * H.minCoverSize`. -/
theorem exists_not_isCover_greedySetCover :
    ∃ H : SetCoverInstance,
      ¬ H.IsCoverable ∧
      ¬ H.IsCover (greedySetCover H) ∧
      (harmonic H.numElems : ℝ) * (H.minCoverSize : ℝ) < ((greedySetCover H).card : ℝ) := by
  have hncov : ¬ partialUncoverableWitness.IsCoverable := by
    rw [partialUncoverableWitness_def]
    rintro ⟨C, hC⟩
    obtain ⟨j, _, hj⟩ := hC 1
    dsimp only at hj
    exact absurd hj (by decide)
  have hstep : (greedySetCover partialUncoverableWitness) = Finset.univ := by
    rw [partialUncoverableWitness_def, greedySetCover_def]
    set H₁ : SetCoverInstance := ⟨2, 1, fun _ ↦ {0}⟩
    change (greedyStep H₁)^[1] ∅ = Finset.univ
    rw [Function.iterate_one]
    have h0 : greedyStep H₁ ∅ = ({0} : Finset (Fin 1)) :=
      greedyStep_eq_insert_of_spec
        (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h0.trans (by decide)
  have hmin0 : partialUncoverableWitness.minCoverSize = 0 :=
    SetCoverInstance.minCoverSize_eq_zero_of_not_isCoverable hncov
  refine ⟨partialUncoverableWitness, hncov, fun hc ↦ hncov ⟨_, hc⟩, ?_⟩
  rw [hstep, hmin0, Finset.card_univ, Fintype.card_fin]
  change (harmonic 2 : ℝ) * ((0 : ℕ) : ℝ) < ((1 : ℕ) : ℝ)
  norm_num

end Witnesses

end PaperLib.Optimization.GreedySetCover
