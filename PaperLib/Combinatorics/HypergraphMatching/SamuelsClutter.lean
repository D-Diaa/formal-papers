/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.HypergraphMatching.SamuelsReduction
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Topology.Compactness.Compact

/-!
# Downward-Closed Clutter Engine and Boundary Reductions for Samuels' Functional

This module develops the finite-dimensional variational reduction of zero-atom survival
probabilities `ProbabilityTheory.zeroAtomSurvival` to reduced loci on downward-closed threshold
clutters, corresponding.

Given an interior zero-atom law `(q, v)` on `Fin l` (`0 < μ i < v i < 1` with `μ i = q i * v i`),
fixing the downward-closed threshold clutter `C = {S : ∑ i ∈ S, v i < 1}` turns
`zeroAtomSurvival q v` into the explicit rational functional `clutterProb C μ v`. On the compact
polytope `K_C(μ) = {w : (∀ i, μ i ≤ w i ≤ 1) ∧ ∀ B ∉ C, 1 ≤ ∑ i ∈ B, w i}`, `clutterProb C μ`
is coordinatewise monotone and concave along every pair-sum direction `e_i - e_j` via the exact
partial-fraction identity
`(1 - a / t) * (1 - b / (S - t)) = 1 - a * (S - b) / S / t - b * (S - a) / S / (S - t)`.
Selecting a lexicographic minimizer on `K_C(μ)` (`\label{thm:hm_clutter_reduction}`) eliminates all
free coordinates and twin-coordinate degrees of freedom, immediately proving Samuels' conjecture for
`1 ≤ l ≤ 2` (`samuelsConjectureFor_of_le_two`).

## Main declarations

* `ProbabilityTheory.clutterProb`
* `ProbabilityTheory.exists_reduced_clutter_minimizer`
* `ProbabilityTheory.samuelsConjectureFor_of_le_two`
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### Permutation Equivariance and Boundary Dimension Drops -/

section BoundaryReduction

/-- `samuelsQSubset` is equivariant under coordinate permutations `σ : Equiv.Perm (Fin l)`. -/
theorem samuelsQSubset_comp_perm {l : ℕ} (μ : Fin l → ℝ) (σ : Equiv.Perm (Fin l))
    (T : Finset (Fin l)) :
    samuelsQSubset (μ ∘ σ) T = samuelsQSubset μ (T.map σ.toEmbedding) := by
  rw [samuelsQSubset_def, samuelsQSubset_def]
  have hsum : ∑ j ∈ T.map σ.toEmbedding, μ j = ∑ j ∈ T, μ (σ j) := sum_map T σ.toEmbedding μ
  have hcompl : (univ \ T).map σ.toEmbedding = univ \ T.map σ.toEmbedding := by
    ext x
    simp only [mem_map, Equiv.coe_toEmbedding, mem_sdiff, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hyT, rfl⟩ ⟨z, hzT, hEq⟩
      exact hyT (σ.injective hEq ▸ hzT)
    · intro hx
      exact ⟨σ.symm x, fun hyT ↦ hx ⟨σ.symm x, hyT, σ.apply_symm_apply x⟩, σ.apply_symm_apply x⟩
  rw [hsum, ← hcompl, prod_map]
  rfl

/-- `zeroAtomSurvival` is invariant under simultaneous coordinate permutation of `q` and `v`. -/
theorem zeroAtomSurvival_comp_perm {l : ℕ} (q v : Fin l → ℝ) (σ : Equiv.Perm (Fin l)) :
    zeroAtomSurvival (q ∘ σ) (v ∘ σ) = zeroAtomSurvival q v := by
  classical
  rw [zeroAtomSurvival_eq_sum, zeroAtomSurvival_eq_sum]
  refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ fun S ↦ ?_
  have hmap : Equiv.finsetCongr σ S = S.map σ.toEmbedding := by
    ext x; simp [Equiv.finsetCongr]
  have hcompl : univ \ S.map σ.toEmbedding = (univ \ S).map σ.toEmbedding := by
    ext x
    simp only [mem_map, Equiv.coe_toEmbedding, mem_sdiff, mem_univ, true_and]
    refine ⟨fun hx ↦ ⟨σ.symm x, fun hy ↦ hx ⟨σ.symm x, hy, σ.apply_symm_apply x⟩,
      σ.apply_symm_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ ⟨z, hz, hEq⟩
    exact hy (σ.injective hEq ▸ hz)
  have hsv : ∑ i ∈ S, v (σ i) = ∑ i ∈ S.map σ.toEmbedding, v i :=
    (sum_map S σ.toEmbedding v).symm
  have hpq : ∏ i ∈ S, q (σ i) = ∏ i ∈ S.map σ.toEmbedding, q i :=
    (prod_map S σ.toEmbedding q).symm
  have hpoq : ∏ i ∈ univ \ S, (1 - q (σ i)) =
      ∏ i ∈ univ \ S.map σ.toEmbedding, (1 - q i) := by
    rw [hcompl, prod_map]; rfl
  simp only [Function.comp_apply, hmap, hsv, hpq, hpoq]

/-- Base case `l = 1`: `T = ∅` achieves `samuelsQSubset (q * v) ∅ ≤ zeroAtomSurvival q v`. -/
theorem exists_samuelsQSubset_le_zeroAtomSurvival_one (q v : Fin 1 → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ i, 0 ≤ v i) :
    ∃ T : Finset (Fin 1), #T < 1 ∧
      samuelsQSubset (fun i ↦ q i * v i) T ≤ zeroAtomSurvival q v := by
  classical
  refine ⟨∅, by simp, ?_⟩
  have hQ0 : samuelsQSubset (fun i ↦ q i * v i) ∅ = 1 - q 0 * v 0 := by
    simp [samuelsQSubset_def]
  rw [hQ0, zeroAtomSurvival_eq_sum]
  have huniv : (univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
    ext S; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ S
    · right; ext x; fin_cases x; simpa using h0
    · left; ext x; fin_cases x; simpa using h0
  have hne : (∅ : Finset (Fin 1)) ≠ {0} := by decide
  rw [huniv, sum_pair hne]
  have h1 : univ \ (∅ : Finset (Fin 1)) = {0} := by ext x; fin_cases x; simp
  have h2 : univ \ ({0} : Finset (Fin 1)) = ∅ := by ext x; fin_cases x; simp
  simp only [sum_empty, zero_lt_one, ↓reduceIte, prod_empty, h1, prod_singleton, one_mul,
    sum_singleton, h2, mul_one]
  by_cases hv1 : v 0 < 1
  · simp only [hv1, ↓reduceIte]
    have : 0 ≤ q 0 * v 0 := mul_nonneg (hq 0).1 (hv 0)
    linarith
  · simp only [hv1, ↓reduceIte, add_zero]
    have hv_ge : 1 ≤ v 0 := le_of_not_gt hv1
    have : q 0 ≤ q 0 * v 0 := le_mul_of_one_le_right (hq 0).1 hv_ge
    linarith

/-- Splitting `Finset (Fin (n + 1))` sums along membership of `r : Fin (n + 1)`. -/
theorem sum_finset_succAbove {n : ℕ} (r : Fin (n + 1)) (F : Finset (Fin (n + 1)) → ℝ) :
    (∑ S : Finset (Fin (n + 1)), F S) =
      ∑ R : Finset (Fin n),
        (F (R.map r.succAboveEmb) + F (insert r (R.map r.succAboveEmb))) := by
  have hpart : (univ : Finset (Finset (Fin (n + 1)))) =
      (univ.filter fun S ↦ r ∉ S) ∪ (univ.filter fun S ↦ r ∈ S) := by
    ext S; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; exact em (r ∈ S) |>.symm
  have hdisj : Disjoint (univ.filter fun S : Finset (Fin (n + 1)) ↦ r ∉ S)
      (univ.filter fun S : Finset (Fin (n + 1)) ↦ r ∈ S) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  change ∑ S ∈ univ, F S = _
  rw [hpart, sum_union hdisj, sum_add_distrib]
  have hemb_notMem : ∀ R : Finset (Fin n), r ∉ R.map r.succAboveEmb := by
    intro R hmem
    rcases mem_map.mp hmem with ⟨j, _, hj⟩
    exact Fin.succAbove_ne r j hj
  have h1 : (∑ S ∈ univ.filter (fun S ↦ r ∉ S), F S) =
      ∑ R ∈ (univ : Finset (Finset (Fin n))), F (R.map r.succAboveEmb) := by
    refine (sum_nbij (fun R : Finset (Fin n) ↦ R.map r.succAboveEmb)
      (fun R _ ↦ mem_filter.mpr ⟨mem_univ _, hemb_notMem R⟩) ?_ ?_ fun _ _ ↦ rfl).symm
    · intro R₁ _ R₂ _ hEq
      ext j; simpa using (Finset.ext_iff.mp hEq (r.succAbove j))
    · intro S hS
      have hrS : r ∉ S := (mem_filter.mp hS).2
      let R : Finset (Fin n) := univ.filter fun j ↦ r.succAbove j ∈ S
      refine ⟨R, mem_univ _, ?_⟩
      ext x
      simp only [R, mem_map, mem_filter, mem_univ, true_and, Fin.succAboveEmb_apply]
      refine ⟨fun ⟨j, hj, hEq⟩ ↦ hEq ▸ hj, fun hxS ↦ ?_⟩
      have hxr : x ≠ r := fun h ↦ hrS (h ▸ hxS)
      rcases Fin.exists_succAbove_eq hxr with ⟨j, rfl⟩
      exact ⟨j, hxS, rfl⟩
  have h2 : (∑ S ∈ univ.filter (fun S ↦ r ∈ S), F S) =
      ∑ R ∈ (univ : Finset (Finset (Fin n))), F (insert r (R.map r.succAboveEmb)) := by
    refine (sum_nbij (fun R : Finset (Fin n) ↦ insert r (R.map r.succAboveEmb))
      (fun R _ ↦ mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩) ?_ ?_ fun _ _ ↦ rfl).symm
    · intro R₁ _ R₂ _ hEq
      have hEq1 : (insert r (R₁.map r.succAboveEmb)).erase r = R₁.map r.succAboveEmb :=
        erase_insert (hemb_notMem R₁)
      have hEq2 : (insert r (R₂.map r.succAboveEmb)).erase r = R₂.map r.succAboveEmb :=
        erase_insert (hemb_notMem R₂)
      have hEq' : R₁.map r.succAboveEmb = R₂.map r.succAboveEmb := by
        rw [← hEq1, ← hEq2]; exact congrArg (fun T ↦ T.erase r) hEq
      ext j; simpa using (Finset.ext_iff.mp hEq' (r.succAbove j))
    · intro S hS
      have hrS : r ∈ S := (mem_filter.mp hS).2
      let R : Finset (Fin n) := univ.filter fun j ↦ r.succAbove j ∈ S
      refine ⟨R, mem_univ _, ?_⟩
      ext x
      simp only [R, mem_insert, mem_map, mem_filter, mem_univ, true_and, Fin.succAboveEmb_apply]
      by_cases hxr : x = r
      · subst hxr; simp [hrS]
      · simp only [hxr, false_or]
        refine ⟨fun ⟨j, hj, hEq⟩ ↦ hEq ▸ hj, fun hxS ↦ ?_⟩
        rcases Fin.exists_succAbove_eq hxr with ⟨j, rfl⟩
        exact ⟨j, hxS, rfl⟩
  rw [h1, h2]

private lemma compl_map_succAboveEmb {n : ℕ} (r : Fin (n + 1)) (R : Finset (Fin n)) :
    univ \ R.map r.succAboveEmb = insert r ((univ \ R).map r.succAboveEmb) ∧
      univ \ insert r (R.map r.succAboveEmb) = (univ \ R).map r.succAboveEmb := by
  constructor <;> ext x <;>
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_map, Fin.succAboveEmb_apply]
  · by_cases hxr : x = r
    · subst hxr; simp [Fin.succAbove_ne]
    · simp only [hxr, false_or]
      rcases Fin.exists_succAbove_eq hxr with ⟨j, rfl⟩
      simp [Fin.succAbove_right_injective.eq_iff]
  · by_cases hxr : x = r
    · subst hxr; simp [Fin.succAbove_ne]
    · simp only [hxr, false_or]
      rcases Fin.exists_succAbove_eq hxr with ⟨j, rfl⟩
      simp [Fin.succAbove_right_injective.eq_iff]

private lemma boundary_step_q_zero_or_v_zero {n : ℕ}
    (ih : ∀ (q' v' : Fin n → ℝ),
      (∀ j, q' j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, 0 ≤ v' j) → ∑ j, q' j * v' j < 1 →
      ∃ T' : Finset (Fin n), #T' < n ∧
        samuelsQSubset (fun j ↦ q' j * v' j) T' ≤ zeroAtomSurvival q' v')
    (q v : Fin (n + 1) → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, q i * v i < 1) (r : Fin (n + 1)) (h0 : q r = 0 ∨ v r = 0) :
    ∃ T : Finset (Fin (n + 1)), #T < n + 1 ∧
      samuelsQSubset (fun i ↦ q i * v i) T ≤ zeroAtomSurvival q v := by
  classical
  let q' : Fin n → ℝ := fun j ↦ q (r.succAbove j)
  let v' : Fin n → ℝ := fun j ↦ v (r.succAbove j)
  have hr_not : ∀ R : Finset (Fin n), r ∉ R.map r.succAboveEmb := by
    intro R hm; rcases mem_map.mp hm with ⟨j, _, hj⟩; exact Fin.succAbove_ne r j hj
  have hrv0 : q r * v r = 0 := by rcases h0 with h | h <;> simp [h]
  have hsum' : ∑ j, q' j * v' j < 1 := by
    have hs := Fin.sum_univ_succAbove (fun i ↦ q i * v i) r
    rw [hs, hrv0, zero_add] at hsum; exact hsum
  rcases ih q' v' (fun j ↦ hq _) (fun j ↦ hv _) hsum' with ⟨T', hT', hle'⟩
  refine ⟨T'.map r.succAboveEmb, by rw [card_map]; omega, ?_⟩
  have hQ : samuelsQSubset (fun i ↦ q i * v i) (T'.map r.succAboveEmb) =
      samuelsQSubset (fun j ↦ q' j * v' j) T' := by
    rw [samuelsQSubset_def, samuelsQSubset_def, (compl_map_succAboveEmb r T').1,
      prod_insert (hr_not _), hrv0, zero_div, sub_zero, one_mul, sum_map, prod_map]
    rfl
  have hsurv : zeroAtomSurvival q' v' = zeroAtomSurvival q v := by
    rw [zeroAtomSurvival_eq_sum, zeroAtomSurvival_eq_sum, sum_finset_succAbove r]
    refine sum_congr rfl fun R _ ↦ ?_
    rcases compl_map_succAboveEmb r R with ⟨hc1, hc2⟩
    rcases h0 with hqr0 | hvr0
    · rw [hc1, hc2, prod_insert (hr_not R), prod_insert (hr_not _), hqr0]
      simp only [zero_mul, ite_self, add_zero, sub_zero, one_mul]
      rw [sum_map, prod_map, prod_map]
      simp only [Fin.succAboveEmb_apply]; rfl
    · rw [hc1, hc2, sum_insert (hr_not R), hvr0, zero_add, prod_insert (hr_not R),
        prod_insert (hr_not _), sum_map, prod_map, prod_map]
      simp only [Fin.succAboveEmb_apply]
      change (if ∑ j ∈ R, v' j < 1 then (∏ j ∈ R, q' j) * ∏ j ∈ univ \ R, (1 - q' j) else 0) =
        (if ∑ j ∈ R, v' j < 1 then (∏ j ∈ R, q' j) * ((1 - q r) * ∏ j ∈ univ \ R, (1 - q' j))
          else 0) +
        (if ∑ j ∈ R, v' j < 1 then (q r * ∏ j ∈ R, q' j) * ∏ j ∈ univ \ R, (1 - q' j) else 0)
      split_ifs <;> ring
  rw [hQ, ← hsurv]; exact hle'

/-- Boundary reduction: if some coordinate `r` satisfies `q r = 0`, `v r = 0`, `1 ≤ v r`, or
`q r = 1`, then the zero-atom inequality on `Fin (n + 1)` reduces directly to `Fin n`. -/
theorem exists_samuelsQSubset_le_of_boundary {n : ℕ}
    (ih : ∀ (q' v' : Fin n → ℝ),
      (∀ j, q' j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, 0 ≤ v' j) → ∑ j, q' j * v' j < 1 →
      ∃ T' : Finset (Fin n), #T' < n ∧
        samuelsQSubset (fun j ↦ q' j * v' j) T' ≤ zeroAtomSurvival q' v')
    (q v : Fin (n + 1) → ℝ) (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, q i * v i < 1) (r : Fin (n + 1))
    (hbd : q r = 0 ∨ v r = 0 ∨ 1 ≤ v r ∨ q r = 1) :
    ∃ T : Finset (Fin (n + 1)), #T < n + 1 ∧
      samuelsQSubset (fun i ↦ q i * v i) T ≤ zeroAtomSurvival q v := by
  classical
  rcases hbd with hqr0 | hvr0 | hvr1 | hqr1
  · exact boundary_step_q_zero_or_v_zero ih q v hq hv hsum r (Or.inl hqr0)
  · exact boundary_step_q_zero_or_v_zero ih q v hq hv hsum r (Or.inr hvr0)
  · let q' : Fin n → ℝ := fun j ↦ q (r.succAbove j)
    let v' : Fin n → ℝ := fun j ↦ v (r.succAbove j)
    have hq' : ∀ j, q' j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hq (r.succAbove j)
    have hv' : ∀ j, 0 ≤ v' j := fun j ↦ hv (r.succAbove j)
    have hr_not : ∀ R : Finset (Fin n), r ∉ R.map r.succAboveEmb := by
      intro R hm; rcases mem_map.mp hm with ⟨j, _, hj⟩; exact Fin.succAbove_ne r j hj
    have hsum_split := Fin.sum_univ_succAbove (fun i ↦ q i * v i) r
    have hsum' : ∑ j, q' j * v' j < 1 := by
      have := mul_nonneg (hq r).1 (hv r); linarith
    rcases ih q' v' hq' hv' hsum' with ⟨T', hT', hle'⟩
    refine ⟨T'.map r.succAboveEmb, by rw [card_map]; omega, ?_⟩
    have hsurv : zeroAtomSurvival q v = (1 - q r) * zeroAtomSurvival q' v' := by
      rw [zeroAtomSurvival_eq_sum, zeroAtomSurvival_eq_sum, sum_finset_succAbove r, mul_sum]
      refine sum_congr rfl fun R _ ↦ ?_
      rcases compl_map_succAboveEmb r R with ⟨hc1, _⟩
      have hnot_lt : ¬ (∑ x ∈ insert r (R.map r.succAboveEmb), v x < 1) := by
        rw [sum_insert (hr_not R)]
        have : 0 ≤ ∑ x ∈ R.map r.succAboveEmb, v x := sum_nonneg fun x _ ↦ hv x
        linarith
      simp only [hnot_lt, ↓reduceIte, add_zero]
      rw [hc1, prod_insert (hr_not _), sum_map, prod_map, prod_map]
      simp only [Fin.succAboveEmb_apply]
      change (if ∑ j ∈ R, v' j < 1 then
          (∏ j ∈ R, q' j) * ((1 - q r) * ∏ j ∈ univ \ R, (1 - q' j)) else 0) =
        (1 - q r) * (if ∑ j ∈ R, v' j < 1 then
          (∏ j ∈ R, q' j) * ∏ j ∈ univ \ R, (1 - q' j) else 0)
      split_ifs <;> ring
    have hden_pos : 0 < 1 - ∑ x ∈ T'.map r.succAboveEmb, q x * v x := by
      have := sum_le_univ_sum_of_nonneg (s := T'.map r.succAboveEmb)
        fun i ↦ mul_nonneg (hq i).1 (hv i)
      linarith
    have hden_le1 : 1 - ∑ x ∈ T'.map r.succAboveEmb, q x * v x ≤ 1 := by
      have : 0 ≤ ∑ x ∈ T'.map r.succAboveEmb, q x * v x :=
        sum_nonneg fun i _ ↦ mul_nonneg (hq i).1 (hv i)
      linarith
    have hfac_le : 1 - q r * v r / (1 - ∑ x ∈ T'.map r.succAboveEmb, q x * v x) ≤ 1 - q r := by
      have h1 : q r ≤ q r * v r := le_mul_of_one_le_right (hq r).1 hvr1
      have h2 := le_div_self (mul_nonneg (hq r).1 (hv r)) hden_pos hden_le1
      linarith
    have hQ'_nn : 0 ≤ samuelsQSubset (fun j ↦ q' j * v' j) T' := by
      rw [samuelsQSubset_def]
      refine prod_nonneg fun j hj ↦ ?_
      have h1 := sum_le_univ_sum_of_nonneg (s := insert j T')
        fun k ↦ mul_nonneg (hq' k).1 (hv' k)
      rw [sum_insert (mem_sdiff.mp hj).2] at h1
      have hd : 0 < 1 - ∑ k ∈ T', q' k * v' k := by
        have := sum_le_univ_sum_of_nonneg (s := T') fun k ↦ mul_nonneg (hq' k).1 (hv' k)
        linarith
      exact sub_nonneg.mpr ((div_le_one hd).mpr (by linarith))
    have hQ_eq : samuelsQSubset (fun i ↦ q i * v i) (T'.map r.succAboveEmb) =
        (1 - q r * v r / (1 - ∑ x ∈ T'.map r.succAboveEmb, q x * v x)) *
          samuelsQSubset (fun j ↦ q' j * v' j) T' := by
      rw [samuelsQSubset_def, samuelsQSubset_def, (compl_map_succAboveEmb r T').1,
        prod_insert (hr_not _), sum_map, prod_map]
      rfl
    rw [hQ_eq, hsurv]
    exact mul_le_mul hfac_le hle' hQ'_nn (sub_nonneg.mpr (hq r).2)
  · let q' : Fin n → ℝ := fun j ↦ q (r.succAbove j)
    let v' : Fin n → ℝ := fun j ↦ v (r.succAbove j)
    have hq' : ∀ j, q' j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hq (r.succAbove j)
    have hv' : ∀ j, 0 ≤ v' j := fun j ↦ hv (r.succAbove j)
    have hr_not : ∀ R : Finset (Fin n), r ∉ R.map r.succAboveEmb := by
      intro R hm; rcases mem_map.mp hm with ⟨j, _, hj⟩; exact Fin.succAbove_ne r j hj
    have hsum_split := Fin.sum_univ_succAbove (fun i ↦ q i * v i) r
    have hvr_lt1 : v r < 1 := by
      have : 0 ≤ ∑ j, q' j * v' j := sum_nonneg fun j _ ↦ mul_nonneg (hq' j).1 (hv' j)
      rw [hsum_split, hqr1, one_mul] at hsum; linarith
    have h1vr_pos : 0 < 1 - v r := sub_pos.mpr hvr_lt1
    let v'' : Fin n → ℝ := fun j ↦ v' j / (1 - v r)
    have hv'' : ∀ j, 0 ≤ v'' j := fun j ↦ div_nonneg (hv' j) h1vr_pos.le
    have hsum'' : ∑ j, q' j * v'' j < 1 := by
      have heq : ∑ j, q' j * v'' j = (∑ j, q' j * v' j) / (1 - v r) := by
        dsimp only [v'']; rw [Finset.sum_div]
        exact sum_congr rfl fun j _ ↦ (mul_div_assoc _ _ _).symm
      rw [heq, div_lt_one h1vr_pos]; rw [hsum_split, hqr1, one_mul] at hsum; linarith
    rcases ih q' v'' hq' hv'' hsum'' with ⟨T', hT', hle'⟩
    let T := insert r (T'.map r.succAboveEmb)
    refine ⟨T, by dsimp only [T]; rw [card_insert_of_notMem (hr_not T'), card_map]; omega, ?_⟩
    have hsurv : zeroAtomSurvival q v = zeroAtomSurvival q' v'' := by
      rw [zeroAtomSurvival_eq_sum, zeroAtomSurvival_eq_sum, sum_finset_succAbove r]
      refine sum_congr rfl fun R _ ↦ ?_
      rcases compl_map_succAboveEmb r R with ⟨hc1, hc2⟩
      rw [hc1, hc2, prod_insert (hr_not _), prod_insert (hr_not R), hqr1, sub_self, zero_mul,
        mul_zero, ite_self, zero_add, one_mul, sum_insert (hr_not R), sum_map, prod_map, prod_map]
      have hiff : v r + ∑ j ∈ R, v' j < 1 ↔ ∑ j ∈ R, v'' j < 1 := by
        have hdiv : ∑ j ∈ R, v'' j = (∑ j ∈ R, v' j) / (1 - v r) := (Finset.sum_div _ _ _).symm
        rw [hdiv, div_lt_one h1vr_pos]; constructor <;> intro h <;> linarith
      simp only [Fin.succAboveEmb_apply]
      change (if v r + ∑ j ∈ R, v' j < 1 then
          (∏ j ∈ R, q' j) * ∏ j ∈ univ \ R, (1 - q' j) else 0) =
        if ∑ j ∈ R, v'' j < 1 then (∏ j ∈ R, q' j) * ∏ j ∈ univ \ R, (1 - q' j) else 0
      by_cases hlt : ∑ j ∈ R, v'' j < 1
      · have hlt' : v r + ∑ j ∈ R, v' j < 1 := hiff.mpr hlt
        simp only [hlt', hlt, ↓reduceIte]
      · have hlt' : ¬ (v r + ∑ j ∈ R, v' j < 1) := fun h ↦ hlt (hiff.mp h)
        simp only [hlt', hlt, ↓reduceIte]
    have hQ_eq : samuelsQSubset (fun i ↦ q i * v i) T =
        samuelsQSubset (fun j ↦ q' j * v'' j) T' := by
      rw [samuelsQSubset_def, samuelsQSubset_def]
      dsimp only [T]
      rw [(compl_map_succAboveEmb r T').2, sum_insert (hr_not T'), hqr1, one_mul, prod_map, sum_map]
      refine prod_congr rfl fun j _ ↦ ?_
      have hden_eq : 1 - ∑ k ∈ T', q' k * v'' k =
          (1 - (v r + ∑ k ∈ T', q' k * v' k)) / (1 - v r) := by
        have hdiv : ∑ k ∈ T', q' k * v'' k = (∑ k ∈ T', q' k * v' k) / (1 - v r) := by
          dsimp only [v'']; rw [Finset.sum_div]
          exact sum_congr rfl fun k _ ↦ (mul_div_assoc _ _ _).symm
        rw [hdiv]; field_simp; ring
      change 1 - q' j * v' j / (1 - (v r + ∑ k ∈ T', q' k * v' k)) = _
      rw [hden_eq]; dsimp only [v'']
      rw [← mul_div_assoc, div_div_div_cancel_right₀ h1vr_pos.ne']
    rw [hQ_eq, hsurv]; exact hle'

end BoundaryReduction

/-! ### Downward-Closed Clutter Survival Functional and Pair-Sum Concavity -/

section ClutterEngine

/-- Survival functional of a set family `C` at fixed means `μ` and atom positions `w`. -/
noncomputable def clutterProb {l : ℕ} (C : Finset (Finset (Fin l))) (μ w : Fin l → ℝ) : ℝ :=
  ∑ S ∈ C, (∏ i ∈ S, (μ i / w i)) * (∏ i ∈ univ \ S, (1 - μ i / w i))

lemma clutterProb_def {l : ℕ} (C : Finset (Finset (Fin l))) (μ w : Fin l → ℝ) :
    clutterProb C μ w =
      ∑ S ∈ C, (∏ i ∈ S, (μ i / w i)) * (∏ i ∈ univ \ S, (1 - μ i / w i)) := by rfl

/-- A family `C` of subsets of `Fin l` is downward-closed (an abstract simplicial complex). -/
def IsDownwardClosed {l : ℕ} (C : Finset (Finset (Fin l))) : Prop :=
  ∀ ⦃S T : Finset (Fin l)⦄, T ∈ C → S ⊆ T → S ∈ C

/-- Subset monotonicity of `clutterProb` when `0 ≤ μ i ≤ w i` and `0 < w i`. -/
theorem clutterProb_mono_subset {l : ℕ} {C₁ C₂ : Finset (Finset (Fin l))} (hsub : C₁ ⊆ C₂)
    {μ w : Fin l → ℝ} (hw : ∀ i, 0 < w i) (hμ0 : ∀ i, 0 ≤ μ i) (hμw : ∀ i, μ i ≤ w i) :
    clutterProb C₁ μ w ≤ clutterProb C₂ μ w :=
  sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
    mul_nonneg (prod_nonneg fun i _ ↦ div_nonneg (hμ0 i) (hw i).le)
      (prod_nonneg fun i _ ↦ sub_nonneg.mpr ((div_le_one (hw i)).mpr (hμw i)))

/-- `clutterProb` is equivariant under simultaneous coordinate permutations `σ` on `Fin l`. -/
theorem clutterProb_comp_perm {l : ℕ} (C : Finset (Finset (Fin l))) (μ w : Fin l → ℝ)
    (σ : Equiv.Perm (Fin l)) :
    clutterProb (C.map (Equiv.finsetCongr σ.symm).toEmbedding) (μ ∘ σ) (w ∘ σ) =
      clutterProb C μ w := by
  rw [clutterProb_def, clutterProb_def, sum_map]
  refine sum_congr rfl fun S _ ↦ ?_
  have hmap : (Equiv.finsetCongr σ.symm S).map σ.toEmbedding = S := by
    ext x; simp [Equiv.finsetCongr]
  have hcompl : (univ \ Equiv.finsetCongr σ.symm S).map σ.toEmbedding = univ \ S := by
    ext x
    simp only [mem_map, Equiv.coe_toEmbedding, mem_sdiff, mem_univ, true_and, Equiv.finsetCongr,
      Equiv.coe_fn_mk]
    refine ⟨?_, fun hxS ↦ ⟨σ.symm x, fun h ↦ hxS ?_, σ.apply_symm_apply x⟩⟩
    · rintro ⟨y, hy, rfl⟩ hxS
      exact hy ⟨σ y, hxS, σ.symm_apply_apply y⟩
    · rcases h with ⟨z, hz, hEq⟩
      exact (σ.symm.injective hEq) ▸ hz
  congr 1
  · conv_rhs => rw [← hmap]
    rw [prod_map]; rfl
  · conv_rhs => rw [← hcompl]
    rw [prod_map]; rfl

/-- If every `B ∉ C` has `1 ≤ ∑ i ∈ B, w i`, then `zeroAtomSurvival (μ / w) w ≤ clutterProb C μ w`.
-/
theorem zeroAtomSurvival_le_clutterProb {l : ℕ} (C : Finset (Finset (Fin l)))
    {μ w : Fin l → ℝ} (hw : ∀ i, 0 < w i) (hμ0 : ∀ i, 0 ≤ μ i) (hμw : ∀ i, μ i ≤ w i)
    (hforb : ∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ i ∈ B, w i) :
    zeroAtomSurvival (fun i ↦ μ i / w i) w ≤ clutterProb C μ w := by
  classical
  rw [zeroAtomSurvival_eq_sum, ← sum_filter]
  exact clutterProb_mono_subset
    (fun S hS ↦ by by_contra hnot; exact not_le_of_gt (mem_filter.mp hS).2 (hforb S hnot))
    hw hμ0 hμw

/-- Exact identity `zeroAtomSurvival q v = clutterProb C (q * v) v` on the threshold clutter of `v`
whenever `0 < v i` for all `i`. -/
theorem zeroAtomSurvival_eq_clutterProb {l : ℕ} (q v : Fin l → ℝ) (hv : ∀ i, 0 < v i) :
    zeroAtomSurvival q v =
      clutterProb (univ.filter fun S : Finset (Fin l) ↦ ∑ i ∈ S, v i < 1)
        (fun i ↦ q i * v i) v := by
  classical
  rw [zeroAtomSurvival_eq_sum, clutterProb_def, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  have hdiv : ∀ i, q i * v i / v i = q i := fun i ↦ mul_div_cancel_right₀ (q i) (hv i).ne'
  simp [hdiv]

/-- If-then-else expansion of `clutterProb C μ v_arg` over all subsets `S : Finset (Fin l)`. -/
theorem clutterProb_eq_sum_univ_ite {l : ℕ} (C : Finset (Finset (Fin l)))
    (μ v_arg : Fin l → ℝ) [DecidablePred (· ∈ C)] :
    clutterProb C μ v_arg =
      ∑ S : Finset (Fin l),
        if S ∈ C then (∏ i ∈ S, (μ i / v_arg i)) * (∏ i ∈ univ \ S, (1 - μ i / v_arg i))
        else 0 := by
  rw [clutterProb_def, ← sum_filter]
  congr 1; ext S; simp

/-- Coordinate downward monotonicity: decreasing `w r` to `t ∈ [μ r, w r]` (with `0 < t`)
decreases `clutterProb C μ` for every downward-closed family `C`. -/
theorem clutterProb_update_le_of_le {l : ℕ} {C : Finset (Finset (Fin l))}
    (hdc : IsDownwardClosed C) {μ w : Fin l → ℝ} (hw : ∀ i, 0 < w i)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμw : ∀ i, μ i ≤ w i) (r : Fin l) {t : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ w r) :
    clutterProb C μ (Function.update w r t) ≤ clutterProb C μ w := by
  classical
  let w' := Function.update w r t
  have hsplit : ∀ v_arg : Fin l → ℝ, clutterProb C μ v_arg =
      ∑ R ∈ univ.filter (fun R : Finset (Fin l) ↦ r ∉ R),
        ((∏ k ∈ R, (μ k / v_arg k)) * (∏ k ∈ (univ \ R).erase r, (1 - μ k / v_arg k))) *
          ((if R ∈ C then 1 - μ r / v_arg r else 0) +
            (if insert r R ∈ C then μ r / v_arg r else 0)) := by
    intro v_arg
    rw [clutterProb_eq_sum_univ_ite]
    have hpart : (univ : Finset (Finset (Fin l))) =
        (univ.filter fun S ↦ r ∉ S) ∪ (univ.filter fun S ↦ r ∈ S) := by
      ext S; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
      exact (em (r ∈ S)).symm
    have hdisj : Disjoint (univ.filter fun S : Finset (Fin l) ↦ r ∉ S)
        (univ.filter fun S : Finset (Fin l) ↦ r ∈ S) :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    conv_lhs => rw [hpart, sum_union hdisj]
    have h2 : (∑ S ∈ univ.filter (fun S ↦ r ∈ S),
        if S ∈ C then (∏ i ∈ S, (μ i / v_arg i)) * (∏ i ∈ univ \ S, (1 - μ i / v_arg i)) else 0) =
        ∑ R ∈ univ.filter (fun R ↦ r ∉ R),
          if insert r R ∈ C then
            (∏ i ∈ insert r R, (μ i / v_arg i)) *
              (∏ i ∈ univ \ insert r R, (1 - μ i / v_arg i))
          else 0 := by
      refine (sum_nbij (fun R ↦ insert r R)
        (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, mem_insert_self _ _⟩) ?_ ?_ fun _ _ ↦ rfl).symm
      · intro R₁ hR₁ R₂ hR₂ hEq
        have h1' := erase_insert (mem_filter.mp hR₁).2
        have h2' := erase_insert (mem_filter.mp hR₂).2
        rw [← h1', ← h2']; exact congrArg (fun T ↦ T.erase r) hEq
      · intro S hS
        exact ⟨S.erase r, mem_filter.mpr ⟨mem_univ _, notMem_erase r S⟩,
          insert_erase (mem_filter.mp hS).2⟩
    rw [h2, ← sum_add_distrib]
    refine sum_congr rfl fun R hR ↦ ?_
    have hrR : r ∉ R := (mem_filter.mp hR).2
    have hr_compl : r ∈ univ \ R := mem_sdiff.mpr ⟨mem_univ r, hrR⟩
    have hc_eq : univ \ R = insert r ((univ \ R).erase r) := (insert_erase hr_compl).symm
    have hc_ins : univ \ insert r R = (univ \ R).erase r := by
      ext x; simp [mem_sdiff, mem_erase, mem_insert]
    conv_lhs => rw [hc_eq, prod_insert (notMem_erase r _), hc_ins, prod_insert hrR]
    split_ifs <;> ring
  rw [hsplit w', hsplit w]
  refine sum_le_sum fun R hR ↦ ?_
  have hrR : r ∉ R := (mem_filter.mp hR).2
  have hbase_eq : (∏ k ∈ R, (μ k / w' k)) * (∏ k ∈ (univ \ R).erase r, (1 - μ k / w' k)) =
      (∏ k ∈ R, (μ k / w k)) * (∏ k ∈ (univ \ R).erase r, (1 - μ k / w k)) := by
    congr 1
    · refine prod_congr rfl fun k hk ↦ ?_
      have hkr : k ≠ r := fun h ↦ hrR (h ▸ hk); simp [w', hkr]
    · refine prod_congr rfl fun k hk ↦ ?_
      simp [w', (mem_erase.mp hk).1]
  rw [hbase_eq]
  have hbase_nn : 0 ≤ (∏ k ∈ R, (μ k / w k)) * (∏ k ∈ (univ \ R).erase r, (1 - μ k / w k)) :=
    mul_nonneg (prod_nonneg fun k _ ↦ div_nonneg (hμ0 k) (hw k).le)
      (prod_nonneg fun k _ ↦ sub_nonneg.mpr ((div_le_one (hw k)).mpr (hμw k)))
  refine mul_le_mul_of_nonneg_left ?_ hbase_nn
  by_cases hins : insert r R ∈ C
  · have hRC : R ∈ C := hdc hins (subset_insert r R)
    simp only [hRC, hins, ↓reduceIte]; linarith
  · simp only [hins, ↓reduceIte, add_zero]
    by_cases hRC : R ∈ C
    · simp only [hRC, ↓reduceIte, w', Function.update_self]
      have hdiv_le : μ r / w r ≤ μ r / t := div_le_div_of_nonneg_left (hμ0 r) ht_pos ht_le
      linarith
    · simp [hRC]

/-- Midpoint concavity of `-α / t - β / (S - t)` for `α, β ≥ 0` on `0 < t - δ < t + δ < S`. -/
private lemma midpoint_concave_inv_pair {α β S t δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hδ : 0 < δ) (ht_lo : 0 < t - δ) (hs_lo : 0 < S - (t + δ)) :
    (-α / (t - δ) - β / (S - (t - δ))) + (-α / (t + δ) - β / (S - (t + δ))) ≤
      2 * (-α / t - β / (S - t)) := by
  have ht_pos : 0 < t := by linarith
  have ht_hi : 0 < t + δ := by linarith
  have hs_pos : 0 < S - t := by linarith
  have hs_hi : 0 < S - (t - δ) := by linarith
  have hc1 : 0 ≤ 1 / (t - δ) + 1 / (t + δ) - 2 / t := by
    have hmul : (1 / (t - δ) + 1 / (t + δ) - 2 / t) * ((t - δ) * (t + δ) * t) = 2 * δ ^ 2 := by
      field_simp; ring
    exact nonneg_of_mul_nonneg_left (by rw [hmul]; positivity) (by positivity)
  have hc2 : 0 ≤ 1 / (S - (t - δ)) + 1 / (S - (t + δ)) - 2 / (S - t) := by
    have hmul : (1 / (S - (t - δ)) + 1 / (S - (t + δ)) - 2 / (S - t)) *
        ((S - (t - δ)) * (S - (t + δ)) * (S - t)) = 2 * δ ^ 2 := by
      field_simp; ring
    exact nonneg_of_mul_nonneg_left (by rw [hmul]; positivity) (by positivity)
  have hcomb : 2 * (-α / t - β / (S - t)) -
      ((-α / (t - δ) - β / (S - (t - δ))) + (-α / (t + δ) - β / (S - (t + δ)))) =
      α * (1 / (t - δ) + 1 / (t + δ) - 2 / t) +
        β * (1 / (S - (t - δ)) + 1 / (S - (t + δ)) - 2 / (S - t)) := by ring
  linarith [mul_nonneg hα hc1, mul_nonneg hβ hc2]

/-- Exact partial-fraction representation of a downward-closed `{i, j}`-fiber along
`(w_i, w_j) = (t, S - t)`. -/
private lemma downward_fiber_eq_inv_pair {l : ℕ} {C : Finset (Finset (Fin l))}
    (hdc : IsDownwardClosed C) (R : Finset (Fin l)) (i j : Fin l) {a b S : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ S) (hS : 0 < S) :
    ∃ c₀ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ∀ t : ℝ, 0 < t → t < S →
      (if R ∈ C then (1 - a / t) * (1 - b / (S - t)) else 0) +
      (if insert i R ∈ C then (a / t) * (1 - b / (S - t)) else 0) +
      (if insert j R ∈ C then (1 - a / t) * (b / (S - t)) else 0) +
      (if insert i (insert j R) ∈ C then (a / t) * (b / (S - t)) else 0) =
        c₀ - α / t - β / (S - t) := by
  by_cases hij : insert i (insert j R) ∈ C
  · have hi : insert i R ∈ C := hdc hij (insert_subset_insert i (subset_insert j R))
    have hj : insert j R ∈ C := hdc hij (subset_insert i (insert j R))
    have hR : R ∈ C := hdc hi (subset_insert i R)
    refine ⟨1, 0, 0, le_rfl, le_rfl, fun t _ _ ↦ ?_⟩
    simp only [hR, hi, hj, hij, ↓reduceIte]; ring
  · by_cases hi : insert i R ∈ C
    · have hR : R ∈ C := hdc hi (subset_insert i R)
      by_cases hj : insert j R ∈ C
      · refine ⟨1, a * b / S, a * b / S, by positivity, by positivity, fun t ht0 htS ↦ ?_⟩
        simp only [hR, hi, hj, hij, ↓reduceIte]
        have hst : S - t ≠ 0 := (sub_pos.mpr htS).ne'
        have ht0' : t ≠ 0 := ht0.ne'
        have hS' : S ≠ 0 := hS.ne'
        field_simp; ring
      · refine ⟨1, 0, b, le_rfl, hb, fun t _ _ ↦ ?_⟩
        simp only [hR, hi, hj, hij, ↓reduceIte]; ring
    · by_cases hj : insert j R ∈ C
      · have hR : R ∈ C := hdc hj (subset_insert j R)
        refine ⟨1, a, 0, ha, le_rfl, fun t _ _ ↦ ?_⟩
        simp only [hR, hi, hj, hij, ↓reduceIte]; ring
      · by_cases hR : R ∈ C
        · refine ⟨1, a * (S - b) / S, b * (S - a) / S,
            div_nonneg (mul_nonneg ha (by linarith)) hS.le,
            div_nonneg (mul_nonneg hb (by linarith)) hS.le, fun t ht0 htS ↦ ?_⟩
          simp only [hR, hi, hj, hij, ↓reduceIte]
          have hst : S - t ≠ 0 := (sub_pos.mpr htS).ne'
          have ht0' : t ≠ 0 := ht0.ne'
          have hS' : S ≠ 0 := hS.ne'
          field_simp; ring
        · refine ⟨0, 0, 0, le_rfl, le_rfl, fun t _ _ ↦ ?_⟩
          simp [hR, hi, hj, hij]

/-- Decomposition of `clutterProb C μ v_arg` over `{i, j}`-fibers `R ⊆ univ \ {i, j}`. -/
private lemma clutterProb_pair_fiber_sum {l : ℕ} (C : Finset (Finset (Fin l)))
    (μ v_arg : Fin l → ℝ) {i j : Fin l} (hij : i ≠ j) :
    clutterProb C μ v_arg =
      ∑ R ∈ univ.filter (fun R : Finset (Fin l) ↦ i ∉ R ∧ j ∉ R),
        ((∏ k ∈ R, (μ k / v_arg k)) *
          (∏ k ∈ ((univ \ R).erase i).erase j, (1 - μ k / v_arg k))) *
        ((if R ∈ C then (1 - μ i / v_arg i) * (1 - μ j / v_arg j) else 0) +
          (if insert i R ∈ C then (μ i / v_arg i) * (1 - μ j / v_arg j) else 0) +
          (if insert j R ∈ C then (1 - μ i / v_arg i) * (μ j / v_arg j) else 0) +
          (if insert i (insert j R) ∈ C then (μ i / v_arg i) * (μ j / v_arg j) else 0)) := by
  classical
  let term (S : Finset (Fin l)) : ℝ :=
    if S ∈ C then (∏ k ∈ S, (μ k / v_arg k)) * (∏ k ∈ univ \ S, (1 - μ k / v_arg k)) else 0
  have h1 : clutterProb C μ v_arg = ∑ S ∈ univ, term S := clutterProb_eq_sum_univ_ite C μ v_arg
  rw [h1]
  have hmap : ∑ S ∈ univ, term S =
      ∑ R ∈ univ.filter (fun R : Finset (Fin l) ↦ i ∉ R ∧ j ∉ R),
        (term R + term (insert i R) + term (insert j R) + term (insert i (insert j R))) := by
    have hfib : ∀ S ∈ (univ : Finset (Finset (Fin l))), (S.erase i).erase j ∈
        univ.filter (fun R : Finset (Fin l) ↦ i ∉ R ∧ j ∉ R) := fun S _ ↦
      mem_filter.mpr ⟨mem_univ _, fun hi ↦ notMem_erase i S (mem_of_mem_erase hi),
        notMem_erase j _⟩
    rw [← sum_fiberwise_of_maps_to hfib term]
    refine sum_congr rfl fun R hR ↦ ?_
    rcases (mem_filter.mp hR).2 with ⟨hiR, hjR⟩
    have hfset : univ.filter (fun S ↦ (S.erase i).erase j = R) =
        {R, insert i R, insert j R, insert i (insert j R)} := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun hEq ↦ ?_, ?_⟩
      · subst hEq
        by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S
        · right; right; right
          ext x; simp only [mem_insert, mem_erase]
          by_cases hxi : x = i
          · subst hxi; simp [hiS]
          · by_cases hxj : x = j
            · subst hxj; simp [hjS]
            · simp [hxi, hxj]
        · right; left
          ext x; simp only [mem_insert, mem_erase]
          by_cases hxi : x = i
          · subst hxi; simp [hiS]
          · by_cases hxj : x = j
            · subst hxj; simp [hxi, hjS]
            · simp [hxi, hxj]
        · right; right; left
          ext x; simp only [mem_insert, mem_erase]
          by_cases hxj : x = j
          · subst hxj; simp [hjS]
          · by_cases hxi : x = i
            · subst hxi; simp [hxj, hiS]
            · simp [hxi, hxj]
        · left
          ext x; simp only [mem_erase]
          exact ⟨fun hxS ↦ ⟨fun hxj ↦ hjS (hxj ▸ hxS), fun hxi ↦ hiS (hxi ▸ hxS), hxS⟩,
            fun h ↦ h.2.2⟩
      · rintro (rfl | rfl | rfl | rfl)
        · rw [erase_eq_of_notMem hiR, erase_eq_of_notMem hjR]
        · rw [erase_insert hiR, erase_eq_of_notMem hjR]
        · have hi_ins : i ∉ insert j R := by simp [hij, hiR]
          rw [erase_eq_of_notMem hi_ins, erase_insert hjR]
        · have hi_ins : i ∉ insert j R := by simp [hij, hiR]
          rw [erase_insert hi_ins, erase_insert hjR]
    rw [hfset]
    have hne1 : R ∉ ({insert i R, insert j R, insert i (insert j R)} : Finset _) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h ↦ hiR (h ▸ mem_insert_self i R), fun h ↦ hjR (h ▸ mem_insert_self j R),
        fun h ↦ hiR (h ▸ mem_insert_self i _)⟩
    have hne2 : insert i R ∉ ({insert j R, insert i (insert j R)} : Finset _) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := h ▸ mem_insert_self i R; simp [hij, hiR] at this
      · have := h ▸ mem_insert_of_mem (mem_insert_self j R); simp [hij.symm, hjR] at this
    have hne3 : insert j R ≠ insert i (insert j R) := fun h ↦ by
      have hm : i ∈ insert j R := h.symm ▸ mem_insert_self i (insert j R)
      rcases mem_insert.mp hm with rfl | hi'
      · exact hij rfl
      · exact hiR hi'
    rw [sum_insert hne1, sum_insert hne2, sum_pair hne3]; ring
  rw [hmap]
  refine sum_congr rfl fun R hR ↦ ?_
  rcases (mem_filter.mp hR).2 with ⟨hiR, hjR⟩
  let Rest := ((univ \ R).erase i).erase j
  have hiRest : i ∉ Rest := fun h ↦ notMem_erase i _ (mem_of_mem_erase h)
  have hjRest : j ∉ Rest := notMem_erase j _
  have hc0 : univ \ R = insert i (insert j Rest) := by
    ext x; simp only [Rest, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]
    by_cases hxi : x = i
    · subst hxi; simp [hiR]
    · by_cases hxj : x = j
      · subst hxj; simp [hjR]
      · simp [hxi, hxj]
  have hc_i : univ \ insert i R = insert j Rest := by
    ext x; simp only [Rest, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]
    by_cases hxj : x = j
    · subst hxj; simp [hij.symm, hjR]
    · by_cases hxi : x = i
      · subst hxi; simp [hij]
      · simp [hxi, hxj]
  have hc_j : univ \ insert j R = insert i Rest := by
    ext x; simp only [Rest, mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]
    by_cases hxi : x = i
    · subst hxi; simp [hij, hiR]
    · by_cases hxj : x = j
      · subst hxj; simp [hij.symm]
      · simp [hxi, hxj]
  have hc_ij : univ \ insert i (insert j R) = Rest := by
    ext x; simp [Rest, mem_sdiff, mem_insert, mem_erase]; tauto
  have hi_insj : i ∉ insert j R := by simp [hij, hiR]
  have hi_jRest : i ∉ insert j Rest := by simp [hij, hiRest]
  change term R + term (insert i R) + term (insert j R) + term (insert i (insert j R)) =
    ((∏ k ∈ R, (μ k / v_arg k)) * (∏ k ∈ Rest, (1 - μ k / v_arg k))) * _
  dsimp only [term]
  rw [hc0, hc_i, hc_j, hc_ij, prod_insert hiR, prod_insert hjR, prod_insert hi_insj,
    prod_insert hjR, prod_insert hi_jRest, prod_insert hjRest, prod_insert hiRest]
  split_ifs <;> ring

/-- Symmetric midpoint pair-sum concavity: perturbing `(w i, w j)` to `(w i - δ, w j + δ)` and
`(w i + δ, w j - δ)` satisfies
`clutterProb C μ w_- + clutterProb C μ w_+ ≤ 2 * clutterProb C μ w`. -/
theorem clutterProb_pair_sum_midpoint_concave {l : ℕ} {C : Finset (Finset (Fin l))}
    (hdc : IsDownwardClosed C) {μ w : Fin l → ℝ} (hw : ∀ k, 0 < w k)
    (hμ0 : ∀ k, 0 ≤ μ k) (hμw : ∀ k, μ k ≤ w k) {i j : Fin l} (hij : i ≠ j)
    {δ : ℝ} (hδ : 0 < δ) (hpos_i : 0 < w i - δ) (hpos_j : 0 < w j - δ) :
    let w_minus := Function.update (Function.update w i (w i - δ)) j (w j + δ)
    let w_plus := Function.update (Function.update w i (w i + δ)) j (w j - δ)
    clutterProb C μ w_minus + clutterProb C μ w_plus ≤ 2 * clutterProb C μ w := by
  classical
  intro w_minus w_plus
  rw [clutterProb_pair_fiber_sum C μ w_minus hij, clutterProb_pair_fiber_sum C μ w_plus hij,
    clutterProb_pair_fiber_sum C μ w hij, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun R hR ↦ ?_
  rcases (mem_filter.mp hR).2 with ⟨hiR, hjR⟩
  let Rest := ((univ \ R).erase i).erase j
  let base := (∏ k ∈ R, (μ k / w k)) * (∏ k ∈ Rest, (1 - μ k / w k))
  have hbase_nn : 0 ≤ base :=
    mul_nonneg (prod_nonneg fun k _ ↦ div_nonneg (hμ0 k) (hw k).le)
      (prod_nonneg fun k _ ↦ sub_nonneg.mpr ((div_le_one (hw k)).mpr (hμw k)))
  have hbm : (∏ k ∈ R, (μ k / w_minus k)) * (∏ k ∈ Rest, (1 - μ k / w_minus k)) = base := by
    congr 1
    · refine prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := fun h ↦ hiR (h ▸ hk)
      have hkj : k ≠ j := fun h ↦ hjR (h ▸ hk)
      simp [w_minus, hki, hkj]
    · refine prod_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_of_mem_erase hk)).1
      simp [w_minus, hki, hkj]
  have hbp : (∏ k ∈ R, (μ k / w_plus k)) * (∏ k ∈ Rest, (1 - μ k / w_plus k)) = base := by
    congr 1
    · refine prod_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := fun h ↦ hiR (h ▸ hk)
      have hkj : k ≠ j := fun h ↦ hjR (h ▸ hk)
      simp [w_plus, hki, hkj]
    · refine prod_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_of_mem_erase hk)).1
      simp [w_plus, hki, hkj]
  rw [hbm, hbp]
  have hmi : w_minus i = w i - δ := by simp [w_minus, hij]
  have hmj : w_minus j = w i + w j - (w i - δ) := by
    simp only [w_minus, Function.update_self]; ring
  have hpi : w_plus i = w i + δ := by simp [w_plus, hij]
  have hpj : w_plus j = w i + w j - (w i + δ) := by
    simp only [w_plus, Function.update_self]; ring
  rcases downward_fiber_eq_inv_pair hdc R i j (hμ0 i) (hμ0 j)
    (add_le_add (hμw i) (hμw j)) (add_pos (hw i) (hw j)) with ⟨c₀, α, β, hα, hβ, hfib⟩
  have hf_m := hfib (w i - δ) hpos_i (by linarith [hw j, hδ])
  have hf_p := hfib (w i + δ) (by linarith [hw i, hδ]) (by linarith [hpos_j])
  have hf_0 := hfib (w i) (hw i) (by linarith [hw j])
  have hwj_sub : w i + w j - w i = w j := by ring
  rw [hwj_sub] at hf_0
  change _ ≤ 2 * (base * _)
  rw [hmi, hmj, hf_m, hpi, hpj, hf_p, hf_0]
  have hconc := midpoint_concave_inv_pair (S := w i + w j) hα hβ hδ hpos_i (by linarith [hpos_j])
  have hdiff : 2 * (base * (c₀ - α / w i - β / w j)) -
      (base * (c₀ - α / (w i - δ) - β / (w i + w j - (w i - δ))) +
        base * (c₀ - α / (w i + δ) - β / (w i + w j - (w i + δ)))) =
      base * (2 * (-α / w i - β / (w i + w j - w i)) -
        ((-α / (w i - δ) - β / (w i + w j - (w i - δ))) +
          (-α / (w i + δ) - β / (w i + w j - (w i + δ))))) := by
    rw [hwj_sub]; ring
  have hnn_rhs : 0 ≤ 2 * (-α / w i - β / (w i + w j - w i)) -
      ((-α / (w i - δ) - β / (w i + w j - (w i - δ))) +
        (-α / (w i + δ) - β / (w i + w j - (w i + δ)))) := by linarith
  linarith [mul_nonneg hbase_nn hnn_rhs]

end ClutterEngine

/-! ### Compact Lexicographic Minimizer Theorem, 1D Concavity, and `1 ≤ l ≤ 2` -/

section ReducedMinimizer

private lemma exists_pos_le_forall_finset {α : Type*} (F : Finset α) {g : α → ℝ}
    (hg : ∀ x ∈ F, 0 < g x) : ∃ δ > 0, ∀ x ∈ F, δ ≤ g x := by
  classical
  by_cases hne : F.Nonempty
  · refine ⟨(F.image g).min' (hne.image g), ?_, fun x hx ↦ min'_le _ _ (mem_image_of_mem g hx)⟩
    rcases mem_image.mp (min'_mem (F.image g) (hne.image g)) with ⟨x, hx, hEq⟩
    exact hEq ▸ hg x hx
  · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [sum_insert ha]
      exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {t : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact sum_insert ha
      rw [heq]
      exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuousOn_prod_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {t : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      have heq : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
        ext x; exact prod_insert ha
      rw [heq]
      exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma isCompact_clutterPolytope {l : ℕ} (C : Finset (Finset (Fin l))) (μ : Fin l → ℝ) :
    IsCompact {w : Fin l → ℝ |
      (∀ k, μ k ≤ w k ∧ w k ≤ 1) ∧ ∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ k ∈ B, w k} := by
  classical
  have hbox : IsCompact (Set.pi Set.univ fun k : Fin l ↦ Set.Icc (μ k) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed_forb : IsClosed
      {w : Fin l → ℝ | ∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ k ∈ B, w k} := by
    have heq : {w : Fin l → ℝ | ∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ k ∈ B, w k} =
        ⋂ B ∈ (univ \ C : Finset (Finset (Fin l))), {w : Fin l → ℝ | 1 ≤ ∑ k ∈ B, w k} := by
      ext w; simp
    rw [heq]
    exact isClosed_biInter fun B _ ↦
      isClosed_le continuous_const (continuous_sum_finset B fun k _ ↦ continuous_apply k)
  have hset_eq : {w : Fin l → ℝ |
      (∀ k, μ k ≤ w k ∧ w k ≤ 1) ∧ ∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ k ∈ B, w k} =
      (Set.pi Set.univ fun k : Fin l ↦ Set.Icc (μ k) 1) ∩
        {w : Fin l → ℝ | ∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ k ∈ B, w k} := by
    ext w
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun k _ ↦ h1 k, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun k ↦ h1 k trivial, h2⟩⟩
  rw [hset_eq]
  exact hbox.inter_right hclosed_forb

private lemma continuousOn_clutterProb {l : ℕ} (C : Finset (Finset (Fin l))) {μ : Fin l → ℝ}
    (hμ : ∀ k, 0 < μ k) (K : Set (Fin l → ℝ)) (hK : ∀ w ∈ K, ∀ k, μ k ≤ w k) :
    ContinuousOn (clutterProb C μ) K := by
  unfold clutterProb
  refine continuousOn_sum_finset C fun S _ ↦ ContinuousOn.mul ?_ ?_
  · refine continuousOn_prod_finset S fun i _ ↦ ?_
    exact continuousOn_const.div (continuous_apply i).continuousOn fun w hw ↦
      ((hμ i).trans_le (hK w hw i)).ne'
  · refine continuousOn_prod_finset (univ \ S) fun i _ ↦ ?_
    exact continuousOn_const.sub <|
      continuousOn_const.div (continuous_apply i).continuousOn fun w hw ↦
        ((hμ i).trans_le (hK w hw i)).ne'

/-- Helper proving `w r < 1` and `(P1)` (every `r` lies in a tight `B ∉ C`) at a sum-minimal
minimizer of `clutterProb C μ` when `∀ k, μ k < w k`. -/
private lemma minimizer_tight_and_lt_one {l : ℕ} {μ v w : Fin l → ℝ}
    (hμ_pos : ∀ k, 0 < μ k) (hv_nn : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k < 1)
    (hlt_μ : ∀ k, μ k < w k)
    (hw_box : ∀ k, μ k ≤ w k ∧ w k ≤ 1)
    (hw_forb : ∀ B : Finset (Fin l),
      B ∉ univ.filter (fun S : Finset (Fin l) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w k)
    (hsum_min : ∀ w' : Fin l → ℝ,
      (∀ k, μ k ≤ w' k ∧ w' k ≤ 1) →
      (∀ B : Finset (Fin l),
        B ∉ univ.filter (fun S : Finset (Fin l) ↦ ∑ k ∈ S, v k < 1) → 1 ≤ ∑ k ∈ B, w' k) →
      clutterProb (univ.filter fun S : Finset (Fin l) ↦ ∑ k ∈ S, v k < 1) μ w' ≤
        clutterProb (univ.filter fun S : Finset (Fin l) ↦ ∑ k ∈ S, v k < 1) μ w →
      ∑ k, w k ≤ ∑ k, w' k) :
    let C := univ.filter fun S : Finset (Fin l) ↦ ∑ k ∈ S, v k < 1
    (∀ k, μ k < w k ∧ w k < 1) ∧
      ∀ r : Fin l, ∃ B : Finset (Fin l), B ∉ C ∧ r ∈ B ∧ ∑ k ∈ B, w k = 1 := by
  classical
  intro C
  have hdc : IsDownwardClosed C := fun S T hT hST ↦
    mem_filter.mpr ⟨mem_univ S,
      (sum_le_sum_of_subset_of_nonneg hST fun k _ _ ↦ hv_nn k).trans_lt (mem_filter.mp hT).2⟩
  have hw_pos : ∀ k, 0 < w k := fun k ↦ (hμ_pos k).trans (hlt_μ k)
  have hP1 : ∀ r : Fin l, ∃ B : Finset (Fin l), B ∉ C ∧ r ∈ B ∧ ∑ k ∈ B, w k = 1 := by
    intro r
    by_contra hno
    push Not at hno
    let F_r := (univ \ C).filter fun B : Finset (Fin l) ↦ r ∈ B
    have hg_pos : ∀ B ∈ F_r, 0 < ∑ k ∈ B, w k - 1 := fun B hB ↦ by
      rcases mem_filter.mp hB with ⟨hBC, hrB⟩
      have hnotC : B ∉ C := (mem_sdiff.mp hBC).2
      exact sub_pos.mpr (lt_of_le_of_ne (hw_forb B hnotC) (hno B hnotC hrB).symm)
    rcases exists_pos_le_forall_finset F_r hg_pos with ⟨δ₁, hδ₁, hle₁⟩
    let δ := min (w r - μ r) δ₁
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr (hlt_μ r)) hδ₁
    let w' := Function.update w r (w r - δ)
    have hw'_box : ∀ k, μ k ≤ w' k ∧ w' k ≤ 1 := fun k ↦ by
      by_cases hkr : k = r
      · subst hkr; simp only [w', Function.update_self]
        exact ⟨by dsimp only [δ]; linarith [min_le_left (w k - μ k) δ₁],
          by linarith [(hw_box k).2]⟩
      · simpa [w', hkr] using hw_box k
    have hw'_forb : ∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ k ∈ B, w' k := fun B hnotC ↦ by
      by_cases hrB : r ∈ B
      · have hBF : B ∈ F_r := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hnotC⟩, hrB⟩
        have hsum_eq : ∑ k ∈ B, w' k = ∑ k ∈ B, w k - δ := by
          rw [← insert_erase hrB, sum_insert (notMem_erase r B), sum_insert (notMem_erase r B)]
          have hrest : ∑ k ∈ B.erase r, w' k = ∑ k ∈ B.erase r, w k :=
            sum_congr rfl fun k hk ↦ by simp [w', (mem_erase.mp hk).1]
          simp only [w', Function.update_self, hrest]; ring
        have h1 := hle₁ B hBF
        have h2 : δ ≤ δ₁ := min_le_right (w r - μ r) δ₁
        linarith
      · have hrest : ∑ k ∈ B, w' k = ∑ k ∈ B, w k :=
          sum_congr rfl fun k hk ↦ by
            have hkr : k ≠ r := fun h ↦ hrB (h ▸ hk); simp [w', hkr]
        rw [hrest]; exact hw_forb B hnotC
    have hcl_le : clutterProb C μ w' ≤ clutterProb C μ w :=
      clutterProb_update_le_of_le hdc hw_pos (fun k ↦ (hμ_pos k).le)
        (fun k ↦ (hw_box k).1) r
        (by dsimp only [δ]; linarith [hμ_pos r, min_le_left (w r - μ r) δ₁]) (by linarith)
    have hsum_lt : ∑ k, w' k < ∑ k, w k := by
      rw [← insert_erase (mem_univ r), sum_insert (notMem_erase r univ),
        sum_insert (notMem_erase r univ)]
      have hrest : ∑ k ∈ univ.erase r, w' k = ∑ k ∈ univ.erase r, w k :=
        sum_congr rfl fun k hk ↦ by simp [w', (mem_erase.mp hk).1]
      simp only [w', Function.update_self, hrest]; linarith
    exact not_lt_of_ge (hsum_min w' hw'_box hw'_forb hcl_le) hsum_lt
  have hlt_1 : ∀ r, w r < 1 := fun r ↦ by
    rcases hP1 r with ⟨B, hnotC, hrB, hB1⟩
    have hsing : {r} ∈ C := mem_filter.mpr ⟨mem_univ _, by simpa using hv1 r⟩
    have hne_sing : B ≠ {r} := fun h ↦ hnotC (h ▸ hsing)
    have hex_other : ∃ k, k ∈ B.erase r := by
      by_contra hemp
      push Not at hemp
      apply hne_sing; ext x; simp only [mem_singleton]
      exact ⟨fun hxB ↦ by by_contra hxr; exact hemp x (mem_erase.mpr ⟨hxr, hxB⟩),
        fun h ↦ h ▸ hrB⟩
    rcases hex_other with ⟨k, hkB⟩
    have hsub : {r, k} ⊆ B := by
      intro x hx; rcases mem_insert.mp hx with rfl | hxk
      · exact hrB
      · exact mem_of_mem_erase ((mem_singleton.mp hxk) ▸ hkB)
    have h2 := sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ (hw_pos m).le
    rw [sum_pair (mem_erase.mp hkB).1.symm, hB1] at h2
    linarith [hw_pos k]
  exact ⟨fun k ↦ ⟨hlt_μ k, hlt_1 k⟩, hP1⟩

private lemma pair_perturb_feasible {l : ℕ} {C : Finset (Finset (Fin l))}
    {μ w : Fin l → ℝ} {i j : Fin l} {δ δ_B : ℝ} (hij : i ≠ j) (hδ_pos : 0 < δ)
    (hw_bnd : ∀ k, μ k ≤ w k ∧ w k ≤ 1)
    (hw_forb : ∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ k ∈ B, w k)
    (hno_sep : ∀ B : Finset (Fin l), B ∉ C → ∑ k ∈ B, w k = 1 → (i ∈ B ↔ j ∈ B))
    (hδ_wi : δ ≤ (w i - μ i) / 2 ∧ δ ≤ (1 - w i) / 2)
    (hδ_wj : δ ≤ (w j - μ j) / 2 ∧ δ ≤ (1 - w j) / 2)
    (hδ_le_B : δ ≤ δ_B)
    (hle_B : ∀ B ∈ (univ \ C).filter (fun B : Finset (Fin l) ↦ 1 < ∑ k ∈ B, w k),
      δ_B ≤ (∑ k ∈ B, w k - 1) / 2)
    {sgn : ℝ} (hsgn : sgn = -1 ∨ sgn = 1) :
    let ws := Function.update (Function.update w i (w i + sgn * δ)) j (w j - sgn * δ)
    (∀ k, μ k ≤ ws k ∧ ws k ≤ 1) ∧ ∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ k ∈ B, ws k := by
  classical
  intro ws
  refine ⟨fun k ↦ ?_, fun B hnotC ↦ ?_⟩
  · by_cases hkj : k = j
    · subst hkj
      simp only [ws, Function.update_self]
      rcases hsgn with rfl | rfl <;> constructor <;> linarith [hδ_wj.1, hδ_wj.2]
    · by_cases hki : k = i
      · subst hki
        simp only [ws, Function.update_of_ne hkj, Function.update_self]
        rcases hsgn with rfl | rfl <;> constructor <;> linarith [hδ_wi.1, hδ_wi.2]
      · simpa [ws, hkj, hki] using hw_bnd k
  · by_cases htight : ∑ k ∈ B, w k = 1
    · have hiff := hno_sep B hnotC htight
      by_cases hiB : i ∈ B
      · have hjB : j ∈ B := hiff.mp hiB
        have hsub_ij : {i, j} ⊆ B := by
          intro x hx; rcases mem_insert.mp hx with rfl | hxj
          · exact hiB
          · exact (mem_singleton.mp hxj) ▸ hjB
        have hs1 := (sum_sdiff hsub_ij (f := ws)).symm
        have hs2 := (sum_sdiff hsub_ij (f := w)).symm
        have hrest : ∑ k ∈ B \ {i, j}, ws k = ∑ k ∈ B \ {i, j}, w k :=
          sum_congr rfl fun k hk ↦ by
            have hk' := (mem_sdiff.mp hk).2
            have hkj : k ≠ j := fun h ↦ hk' (by simp [h])
            have hki : k ≠ i := fun h ↦ hk' (by simp [h])
            simp [ws, hkj, hki]
        rw [sum_pair hij] at hs1 hs2
        have hpair : ws i + ws j = w i + w j := by
          simp only [ws, Function.update_self, Function.update_of_ne hij]; ring
        linarith
      · have hjB : j ∉ B := fun hj ↦ hiB (hiff.mpr hj)
        have hrest : ∑ k ∈ B, ws k = ∑ k ∈ B, w k :=
          sum_congr rfl fun k hk ↦ by
            have hkj : k ≠ j := fun h ↦ hjB (h ▸ hk)
            have hki : k ≠ i := fun h ↦ hiB (h ▸ hk)
            simp [ws, hkj, hki]
        linarith
    · have hgt : 1 < ∑ k ∈ B, w k := lt_of_le_of_ne (hw_forb B hnotC) (Ne.symm htight)
      have hBF : B ∈ (univ \ C).filter (fun B : Finset (Fin l) ↦ 1 < ∑ k ∈ B, w k) :=
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hnotC⟩, hgt⟩
      have hdiff : ∑ k ∈ B, w k - ∑ k ∈ B, ws k ≤ 2 * δ := by
        rw [← sum_sub_distrib]
        have hpart_B : B = (B ∩ {i, j}) ∪ (B \ {i, j}) := by
          ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
        have hdisj_B : Disjoint (B ∩ {i, j}) (B \ {i, j}) := disjoint_inf_sdiff
        have hzero : ∑ k ∈ B \ {i, j}, (w k - ws k) = 0 :=
          sum_eq_zero fun k hk ↦ by
            have hk' := (mem_sdiff.mp hk).2
            have hkj : k ≠ j := fun h ↦ hk' (by simp [h])
            have hki : k ≠ i := fun h ↦ hk' (by simp [h])
            simp [ws, hkj, hki]
        have hle_each : ∑ k ∈ B ∩ {i, j}, (w k - ws k) ≤
            ∑ k ∈ ({i, j} : Finset (Fin l)), δ := by
          refine (sum_le_sum fun k _ ↦ ?_).trans
            (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ hδ_pos.le)
          by_cases hkj : k = j
          · subst hkj; change w k - ws k ≤ δ
            simp only [ws, Function.update_self]
            rcases hsgn with rfl | rfl <;> linarith
          · by_cases hki : k = i
            · subst hki; change w k - ws k ≤ δ
              simp only [ws, Function.update_of_ne hkj, Function.update_self]
              rcases hsgn with rfl | rfl <;> linarith
            · simp [ws, hkj, hki, hδ_pos.le]
        conv_lhs => rw [hpart_B]
        rw [sum_union hdisj_B, hzero, add_zero]
        rw [sum_pair hij] at hle_each; linarith
      linarith [hle_B B hBF]

/-- **Reduced Clutter Minimizer Theorem**: for any interior
zero-atom law `(μ, v)` (`0 < μ k < v k < 1`), let `C = univ.filter (fun S ↦ ∑ k ∈ S, v k < 1)`.
Then on `K_C(μ)` there exists `w` with `clutterProb C μ w ≤ clutterProb C μ v` such that EITHER:
1. some coordinate hits the lower boundary `w r = μ r`, OR
2. `∀ k, μ k < w k ∧ w k < 1`, every coordinate `r` belongs to a tight forbidden set
   `B ∉ C` (`∑ k ∈ B, w k = 1`), and every pair `i ≠ j` is separated by a tight forbidden set
   `B ∉ C` (`∑ k ∈ B, w k = 1` and `¬ (i ∈ B ↔ j ∈ B)`). -/
theorem exists_reduced_clutter_minimizer {l : ℕ} {μ v : Fin l → ℝ}
    (hμ_pos : ∀ k, 0 < μ k) (hμv : ∀ k, μ k < v k) (hv1 : ∀ k, v k < 1) :
    let C := univ.filter fun S : Finset (Fin l) ↦ ∑ k ∈ S, v k < 1
    ∃ w : Fin l → ℝ,
      (∀ k, μ k ≤ w k ∧ w k ≤ 1) ∧
      (∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ k ∈ B, w k) ∧
      clutterProb C μ w ≤ clutterProb C μ v ∧
      ((∃ r : Fin l, w r = μ r) ∨
        ((∀ k, μ k < w k ∧ w k < 1) ∧
          (∀ r : Fin l, ∃ B : Finset (Fin l), B ∉ C ∧ r ∈ B ∧ ∑ k ∈ B, w k = 1) ∧
          (∀ i j : Fin l, i ≠ j →
            ∃ B : Finset (Fin l), B ∉ C ∧ ∑ k ∈ B, w k = 1 ∧ ¬ (i ∈ B ↔ j ∈ B)))) := by
  classical
  intro C
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ (hμ_pos k).le.trans (hμv k).le
  have hdc : IsDownwardClosed C := fun S T hT hST ↦
    mem_filter.mpr ⟨mem_univ S,
      (sum_le_sum_of_subset_of_nonneg hST fun k _ _ ↦ hv_nn k).trans_lt (mem_filter.mp hT).2⟩
  let K : Set (Fin l → ℝ) :=
    {w | (∀ k, μ k ≤ w k ∧ w k ≤ 1) ∧ ∀ B : Finset (Fin l), B ∉ C → 1 ≤ ∑ k ∈ B, w k}
  have hvK : v ∈ K := ⟨fun k ↦ ⟨(hμv k).le, (hv1 k).le⟩, fun B hB ↦ by
    by_contra hlt; exact hB (mem_filter.mpr ⟨mem_univ B, not_le.mp hlt⟩)⟩
  have hK_comp : IsCompact K := isCompact_clutterPolytope C μ
  have hcont_F : ContinuousOn (clutterProb C μ) K :=
    continuousOn_clutterProb C hμ_pos K fun w hw k ↦ (hw.1 k).1
  rcases hK_comp.exists_isMinOn ⟨v, hvK⟩ hcont_F with ⟨w₁, hw₁K, hw₁_min⟩
  let M₁ : Set (Fin l → ℝ) := K ∩ (clutterProb C μ) ⁻¹' Set.Iic (clutterProb C μ w₁)
  have hM₁_closed : IsClosed M₁ :=
    hcont_F.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_Iic
  have hM₁_comp : IsCompact M₁ := hK_comp.of_isClosed_subset hM₁_closed Set.inter_subset_left
  have hcont_sum : Continuous (fun w : Fin l → ℝ ↦ ∑ k, w k) :=
    continuous_sum_finset univ fun k _ ↦ continuous_apply k
  rcases hM₁_comp.exists_isMinOn ⟨w₁, hw₁K, le_rfl⟩ hcont_sum.continuousOn with
    ⟨w₂, hw₂M₁, hw₂_min⟩
  let M₂ : Set (Fin l → ℝ) := M₁ ∩ (fun w : Fin l → ℝ ↦ ∑ k, w k) ⁻¹' Set.Iic (∑ k, w₂ k)
  have hM₂_comp : IsCompact M₂ :=
    hM₁_comp.inter_right (isClosed_Iic.preimage hcont_sum)
  have hcont_sq : Continuous (fun w : Fin l → ℝ ↦ ∑ k, w k ^ 2) :=
    continuous_sum_finset univ fun k _ ↦ (continuous_apply k).pow 2
  rcases hM₂_comp.exists_isMaxOn ⟨w₂, hw₂M₁, le_rfl⟩ hcont_sq.continuousOn with
    ⟨w, hwM₂, hw_max⟩
  have hwK : w ∈ K := hwM₂.1.1
  have hw_le_v : clutterProb C μ w ≤ clutterProb C μ v :=
    hwM₂.1.2.trans (isMinOn_iff.mp hw₁_min v hvK)
  refine ⟨w, hwK.1, hwK.2, hw_le_v, ?_⟩
  by_cases hbd : ∃ r : Fin l, w r = μ r
  · exact Or.inl hbd
  · right
    push Not at hbd
    have hlt_μ : ∀ k, μ k < w k := fun k ↦ lt_of_le_of_ne (hwK.1 k).1 (hbd k).symm
    have hw_pos : ∀ k, 0 < w k := fun k ↦ (hμ_pos k).trans (hlt_μ k)
    rcases minimizer_tight_and_lt_one hμ_pos hv_nn hv1 hlt_μ hwK.1 hwK.2
      (fun w' hb' hf' hcl' ↦ hwM₂.2.trans (isMinOn_iff.mp hw₂_min w' ⟨⟨hb', hf'⟩,
        hcl'.trans hwM₂.1.2⟩)) with ⟨hbnd, hP1⟩
    refine ⟨hbnd, hP1, fun i j hij ↦ ?_⟩
    by_contra hno_sep
    push Not at hno_sep
    let F_slack := (univ \ C).filter fun B : Finset (Fin l) ↦ 1 < ∑ k ∈ B, w k
    rcases exists_pos_le_forall_finset F_slack
      (fun B hB ↦ div_pos (sub_pos.mpr (mem_filter.mp hB).2) two_pos) with ⟨δ_B, hδ_B, hle_B⟩
    let b_i := min (w i - μ i) (1 - w i)
    let b_j := min (w j - μ j) (1 - w j)
    let δ := (1 / 2) * min b_i (min b_j δ_B)
    have hbi_pos : 0 < b_i := lt_min (sub_pos.mpr (hbnd i).1) (sub_pos.mpr (hbnd i).2)
    have hbj_pos : 0 < b_j := lt_min (sub_pos.mpr (hbnd j).1) (sub_pos.mpr (hbnd j).2)
    have hδ_pos : 0 < δ := mul_pos (by norm_num) (lt_min hbi_pos (lt_min hbj_pos hδ_B))
    have hδ_bi : 2 * δ ≤ b_i := by
      have := min_le_left b_i (min b_j δ_B); dsimp only [δ]; linarith
    have hδ_bj : 2 * δ ≤ b_j := by
      have h1 := min_le_right b_i (min b_j δ_B)
      have h2 := min_le_left b_j δ_B; dsimp only [δ]; linarith
    have hδ_wi : δ ≤ (w i - μ i) / 2 ∧ δ ≤ (1 - w i) / 2 :=
      ⟨by linarith [min_le_left (w i - μ i) (1 - w i)],
        by linarith [min_le_right (w i - μ i) (1 - w i)]⟩
    have hδ_wj : δ ≤ (w j - μ j) / 2 ∧ δ ≤ (1 - w j) / 2 :=
      ⟨by linarith [min_le_left (w j - μ j) (1 - w j)],
        by linarith [min_le_right (w j - μ j) (1 - w j)]⟩
    have hδ_le_B : δ ≤ δ_B := by
      have h1 := min_le_right b_i (min b_j δ_B)
      have h2 := min_le_right b_j δ_B; dsimp only [δ]; linarith
    have hmem_K : ∀ sgn : ℝ, sgn = -1 ∨ sgn = 1 →
        Function.update (Function.update w i (w i + sgn * δ)) j (w j - sgn * δ) ∈ K :=
      fun _ hsgn ↦ pair_perturb_feasible hij hδ_pos hwK.1 hwK.2 hno_sep
        hδ_wi hδ_wj hδ_le_B hle_B hsgn
    let w_m := Function.update (Function.update w i (w i - δ)) j (w j + δ)
    let w_p := Function.update (Function.update w i (w i + δ)) j (w j - δ)
    have hwmK : w_m ∈ K := by simpa [w_m, sub_eq_add_neg] using hmem_K (-1) (Or.inl rfl)
    have hwpK : w_p ∈ K := by simpa [w_p, sub_eq_add_neg] using hmem_K 1 (Or.inr rfl)
    have hconc := clutterProb_pair_sum_midpoint_concave hdc hw_pos (fun k ↦ (hμ_pos k).le)
      (fun k ↦ (hwK.1 k).1) hij hδ_pos (by linarith [hμ_pos i, hδ_wi.1])
      (by linarith [hμ_pos j, hδ_wj.1])
    change clutterProb C μ w_m + clutterProb C μ w_p ≤ 2 * clutterProb C μ w at hconc
    have hmin_m : clutterProb C μ w₁ ≤ clutterProb C μ w_m := isMinOn_iff.mp hw₁_min w_m hwmK
    have hmin_p : clutterProb C μ w₁ ≤ clutterProb C μ w_p := isMinOn_iff.mp hw₁_min w_p hwpK
    have hw_le_1 : clutterProb C μ w ≤ clutterProb C μ w₁ := hwM₂.1.2
    have hwmM₁ : w_m ∈ M₁ := ⟨hwmK, Set.mem_Iic.mpr (by linarith)⟩
    have hwpM₁ : w_p ∈ M₁ := ⟨hwpK, Set.mem_Iic.mpr (by linarith)⟩
    have hsum_eq : ∀ ws : Fin l → ℝ,
        ws i + ws j = w i + w j → (∀ k, k ≠ i → k ≠ j → ws k = w k) →
        ∑ k, ws k = ∑ k, w k := fun ws hij_s hrest ↦ by
      have hsub_ij : ({i, j} : Finset (Fin l)) ⊆ univ := subset_univ _
      rw [← sum_sdiff hsub_ij (f := ws), ← sum_sdiff hsub_ij (f := w),
        sum_pair hij, sum_pair hij, hij_s]
      congr 1
      exact sum_congr rfl fun k hk ↦ hrest k (fun h ↦ (mem_sdiff.mp hk).2 (by simp [h]))
        (fun h ↦ (mem_sdiff.mp hk).2 (by simp [h]))
    have hwm_pair : w_m i + w_m j = w i + w j := by
      simp only [w_m, Function.update_self, Function.update_of_ne hij]; ring
    have hwp_pair : w_p i + w_p j = w i + w j := by
      simp only [w_p, Function.update_self, Function.update_of_ne hij]; ring
    have hwmM₂ : w_m ∈ M₂ := ⟨hwmM₁, Set.mem_Iic.mpr ((hsum_eq w_m hwm_pair
      fun k hki hkj ↦ by simp [w_m, hki, hkj]).le.trans hwM₂.2)⟩
    have hwpM₂ : w_p ∈ M₂ := ⟨hwpM₁, Set.mem_Iic.mpr ((hsum_eq w_p hwp_pair
      fun k hki hkj ↦ by simp [w_p, hki, hkj]).le.trans hwM₂.2)⟩
    have hsq_sum : (∑ k, w_m k ^ 2) + ∑ k, w_p k ^ 2 = 2 * ∑ k, w k ^ 2 + 4 * δ ^ 2 := by
      have hsub_ij : ({i, j} : Finset (Fin l)) ⊆ univ := subset_univ _
      rw [← sum_sdiff hsub_ij (f := fun k ↦ w_m k ^ 2),
        ← sum_sdiff hsub_ij (f := fun k ↦ w_p k ^ 2),
        ← sum_sdiff hsub_ij (f := fun k ↦ w k ^ 2),
        sum_pair hij, sum_pair hij, sum_pair hij]
      have hm_rest : ∑ k ∈ univ \ {i, j}, w_m k ^ 2 = ∑ k ∈ univ \ {i, j}, w k ^ 2 :=
        sum_congr rfl fun k hk ↦ by
          have hk' := (mem_sdiff.mp hk).2
          have hkj : k ≠ j := fun h ↦ hk' (by simp [h])
          have hki : k ≠ i := fun h ↦ hk' (by simp [h])
          simp [w_m, hkj, hki]
      have hp_rest : ∑ k ∈ univ \ {i, j}, w_p k ^ 2 = ∑ k ∈ univ \ {i, j}, w k ^ 2 :=
        sum_congr rfl fun k hk ↦ by
          have hk' := (mem_sdiff.mp hk).2
          have hkj : k ≠ j := fun h ↦ hk' (by simp [h])
          have hki : k ≠ i := fun h ↦ hk' (by simp [h])
          simp [w_p, hkj, hki]
      rw [hm_rest, hp_rest]
      simp only [w_m, w_p, Function.update_self, Function.update_of_ne hij]
      ring
    linarith [isMaxOn_iff.mp hw_max w_m hwmM₂, isMaxOn_iff.mp hw_max w_p hwpM₂,
      sq_pos_of_pos hδ_pos]

/-- 1D second-derivative concavity bound: if `f'' ≤ 0` on `[t₁, t₂]`, then
`min (f t₁) (f t₂) ≤ f t` for every `t ∈ [t₁, t₂]`. -/
theorem min_le_of_hasDerivAt2_nonpos {f f' f'' : ℝ → ℝ} {t₁ t t₂ : ℝ}
    (h1 : t₁ ≤ t) (h2 : t ≤ t₂)
    (hf' : ∀ x ∈ Set.Icc t₁ t₂, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Icc t₁ t₂, HasDerivAt f' (f'' x) x)
    (hneg : ∀ x ∈ Set.Icc t₁ t₂, f'' x ≤ 0) :
    min (f t₁) (f t₂) ≤ f t := by
  by_cases hEq : t₁ = t₂
  · have ht : t = t₁ := by linarith
    subst hEq ht; exact min_le_left _ _
  · have hlt : t₁ < t₂ := lt_of_le_of_ne (h1.trans h2) hEq
    have hconc : ConcaveOn ℝ (Set.Icc t₁ t₂) f :=
      concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc t₁ t₂)
        (fun x hx ↦ (hf' x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hf' x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx ↦ (hf'' x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx ↦ hneg x (interior_subset hx))
    let a := (t₂ - t) / (t₂ - t₁)
    let b := (t - t₁) / (t₂ - t₁)
    have hdt : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h2) hdt.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h1) hdt.le
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp; ring
    have hcomb : a • t₁ + b • t₂ = t := by
      dsimp only [a, b]; simp only [smul_eq_mul]; field_simp; ring
    have hle := hconc.2 (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) ha hb hab
    simp only [smul_eq_mul] at hcomb hle
    rw [hcomb] at hle
    have hm1 : a * min (f t₁) (f t₂) ≤ a * f t₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) ha
    have hm2 : b * min (f t₁) (f t₂) ≤ b * f t₂ := mul_le_mul_of_nonneg_left (min_le_right _ _) hb
    have hm_sum : (a + b) * min (f t₁) (f t₂) = min (f t₁) (f t₂) := by rw [hab, one_mul]
    linarith

/-- Zero-atom survival bound for `l = 2`: immediate corollary of `exists_reduced_clutter_minimizer`
since no subset of `Fin 2` of size `≥ 2` can separate `0` and `1`. -/
theorem exists_samuelsQSubset_le_zeroAtomSurvival_two (q v : Fin 2 → ℝ)
    (hq : ∀ i, q i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ i, 0 ≤ v i)
    (hsum : ∑ i, q i * v i < 1) :
    ∃ T : Finset (Fin 2), #T < 2 ∧
      samuelsQSubset (fun i ↦ q i * v i) T ≤ zeroAtomSurvival q v := by
  by_cases hbd : ∃ r : Fin 2, q r = 0 ∨ v r = 0 ∨ 1 ≤ v r ∨ q r = 1
  · rcases hbd with ⟨r, hr⟩
    exact exists_samuelsQSubset_le_of_boundary
      (fun q' v' hq' hv' _ ↦ exists_samuelsQSubset_le_zeroAtomSurvival_one q' v' hq' hv')
      q v hq hv hsum r hr
  · push Not at hbd
    let μ : Fin 2 → ℝ := fun i ↦ q i * v i
    have hq_pos : ∀ i, 0 < q i := fun i ↦ lt_of_le_of_ne (hq i).1 (hbd i).1.symm
    have hv_pos : ∀ i, 0 < v i := fun i ↦ lt_of_le_of_ne (hv i) (hbd i).2.1.symm
    have hv_lt1 : ∀ i, v i < 1 := fun i ↦ (hbd i).2.2.1
    have hq_lt1 : ∀ i, q i < 1 := fun i ↦ lt_of_le_of_ne (hq i).2 (hbd i).2.2.2
    have hμ_pos : ∀ i, 0 < μ i := fun i ↦ mul_pos (hq_pos i) (hv_pos i)
    have hμv : ∀ i, μ i < v i := fun i ↦ mul_lt_of_lt_one_left (hv_pos i) (hq_lt1 i)
    rcases exists_reduced_clutter_minimizer hμ_pos hμv hv_lt1 with
      ⟨w, hw_box, hw_forb, hw_prob, ⟨r, hwr⟩ | ⟨_, _, hP2⟩⟩
    · have hw_pos : ∀ i, 0 < w i := fun i ↦ (hμ_pos i).trans_le (hw_box i).1
      let q_w : Fin 2 → ℝ := fun i ↦ μ i / w i
      have hqw_mem : ∀ i, q_w i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
        ⟨div_nonneg (hμ_pos i).le (hw_pos i).le, (div_le_one (hw_pos i)).mpr (hw_box i).1⟩
      have hqw_v : (fun i ↦ q_w i * w i) = μ := by
        ext i; exact div_mul_cancel₀ (μ i) (hw_pos i).ne'
      have hsum_w : ∑ i, q_w i * w i < 1 := by rw [hqw_v]; exact hsum
      have hqr1 : q_w r = 1 := by dsimp only [q_w]; rw [hwr, div_self (hμ_pos r).ne']
      rcases exists_samuelsQSubset_le_of_boundary
        (fun q' v' hq' hv' _ ↦ exists_samuelsQSubset_le_zeroAtomSurvival_one q' v' hq' hv')
        q_w w hqw_mem (fun i ↦ (hw_pos i).le) hsum_w r (Or.inr (Or.inr (Or.inr hqr1))) with
        ⟨T, hT, hle⟩
      rw [hqw_v] at hle
      refine ⟨T, hT, hle.trans ((zeroAtomSurvival_le_clutterProb _ hw_pos
        (fun i ↦ (hμ_pos i).le) (fun i ↦ (hw_box i).1) hw_forb).trans ?_)⟩
      rw [← zeroAtomSurvival_eq_clutterProb q v hv_pos] at hw_prob
      exact hw_prob
    · exfalso
      rcases hP2 0 1 (by decide) with ⟨B, hnotC, _, hsep⟩
      have h0B : (0 : Fin 2) ∈ B := by
        by_contra h0
        have h1 : (1 : Fin 2) ∈ B := by tauto
        have hB_eq : B = {1} := by ext x; fin_cases x <;> simp [h0, h1]
        exact hnotC (mem_filter.mpr ⟨mem_univ _, by rw [hB_eq, sum_singleton]; exact hv_lt1 1⟩)
      have h1B : (1 : Fin 2) ∈ B := by
        by_contra h1
        have hB_eq : B = {0} := by ext x; fin_cases x <;> simp [h0B, h1]
        exact hnotC (mem_filter.mpr ⟨mem_univ _, by rw [hB_eq, sum_singleton]; exact hv_lt1 0⟩)
      exact hsep ⟨fun _ ↦ h1B, fun _ ↦ h0B⟩

/-- Samuels' Conjecture holds unconditionally for `1 ≤ l ≤ 2`. -/
theorem samuelsConjectureFor_of_le_two {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2) {μ : Fin l → ℝ}
    (hnn : ∀ i, 0 ≤ μ i) (hmono : Monotone μ) (hsum : ∑ i, μ i < 1) :
    SamuelsConjectureFor μ := by
  rw [samuelsConjectureFor_def]
  refine le_antisymm (samuelsInf_le_samuelsMinQ hl1 hnn hsum)
    (samuelsMinQ_le_samuelsInf_of_zeroAtom hnn hmono hsum fun q v hq hv hqv ↦ ?_)
  interval_cases l
  · exact exists_samuelsQSubset_le_zeroAtomSurvival_one q v hq hv
  · exact exists_samuelsQSubset_le_zeroAtomSurvival_two q v hq hv hqv

end ReducedMinimizer

end ProbabilityTheory
