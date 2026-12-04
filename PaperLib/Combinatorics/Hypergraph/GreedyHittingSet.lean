/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Greedy Hitting Sets for Uniformly Large Set Families

Under standard Lean axioms, this module formalizes the deterministic greedy hitting-set
construction for finite set families whose members have a uniform lower bound on their intersection
size with a finite ground set.

Given a finite ground set `U : Finset α` of cardinality `M = U.card` and a family `X : ι → Finset α`
indexed by `I : Finset ι` of cardinality `N = I.card` such that `r ≤ (X i ∩ U).card` (`0 < r`) for
every `i ∈ I`, repeatedly selecting an element `x ∈ U` maximizing the number of remaining unhit sets
produces a hitting set `H = greedyHittingSet U I X ⊆ U` in at most `N` steps satisfying:

1. `H ⊆ U`, `∀ i ∈ I, (X i ∩ H).Nonempty`, and `H.card ≤ I.card`.
2. For every nonempty `I` (`1 ≤ N`), `(H.card : ℝ) ≤ (U.card : ℝ) / r * Real.log I.card + 1`.
3. Whenever `2 ≤ I.card` (`2 ≤ N`),
   `(H.card : ℝ) ≤ (U.card : ℝ) / r * Real.log ((I.card : ℝ) / 2) + 2`.

## Main definitions

* `PaperLib.Hypergraph.IsHittingSetOn`: predicate that `H ⊆ U` meets `X i` for every `i ∈ I`.
* `PaperLib.Hypergraph.hitCount`: number of indices in `rem` whose set contains `x`.
* `PaperLib.Hypergraph.greedyHittingList`: fuel-bounded greedy sequence of chosen elements.
* `PaperLib.Hypergraph.greedyHittingSet`: finite hitting set produced by `I.card` greedy rounds.

## Main results

* `PaperLib.Hypergraph.isHittingSetOn_greedyHittingSet`: `greedyHittingSet U I X` is a valid
  hitting set contained in `U` whenever every `X i` (`i ∈ I`) meets `U`.
* `PaperLib.Hypergraph.card_greedyHittingSet_le_card`: `(greedyHittingSet U I X).card ≤ I.card`.
* `PaperLib.Hypergraph.card_greedyHittingSet_le_add_one`: sharp uniform logarithmic bound
  `((greedyHittingSet U I X).card : ℝ) ≤ (U.card : ℝ) / r * Real.log I.card + 1` for `I.Nonempty`.
* `PaperLib.Hypergraph.card_greedyHittingSet_le_log_div_two_add_two`: refined two-step stopping
  bound `((greedyHittingSet U I X).card : ℝ) ≤ (U.card : ℝ) / r * Real.log (I.card / 2) + 2` for
  `2 ≤ I.card`.

## References

* D. S. Johnson, *Approximation algorithms for combinatorial problems*, Journal of Computer and
  System Sciences **9** (1974), 256–278, doi:10.1016/S0022-0000(74)80044-9.
* L. Lovász, *On the ratio of optimal integral and fractional covers*, Discrete Mathematics **13**
  (1975), 383–390, doi:10.1016/0012-365X(75)90058-8.
* T. M. Chan, E. Grant, J. Könemann, and M. Sharpe, *Weighted capacitated, priority, and geometric
  set cover via improved quasi-uniform sampling*, SODA 2012, 1576–1585.

## Tags

hitting set, greedy algorithm, set cover, hypergraph transversal, logarithmic approximation
-/

public section

namespace PaperLib.Hypergraph

section Greedy

variable {α ι : Type*}

/-- `H` is a hitting set on ground set `U` for the family `(X i)_{i ∈ I}` if `H ⊆ U` and `H`
intersects `X i` for every `i ∈ I`. -/
def IsHittingSetOn [DecidableEq α] (U : Finset α) (I : Finset ι) (X : ι → Finset α)
    (H : Finset α) : Prop :=
  H ⊆ U ∧ ∀ i ∈ I, (X i ∩ H).Nonempty

theorem isHittingSetOn_iff [DecidableEq α] {U : Finset α} {I : Finset ι} {X : ι → Finset α}
    {H : Finset α} :
    IsHittingSetOn U I X H ↔ H ⊆ U ∧ ∀ i ∈ I, (X i ∩ H).Nonempty := Iff.rfl

/-- Number of remaining indices `i ∈ rem` whose set `X i` contains `x`. -/
def hitCount [DecidableEq α] (X : ι → Finset α) (rem : Finset ι) (x : α) : ℕ :=
  (rem.filter fun i ↦ x ∈ X i).card

@[simp]
theorem hitCount_empty [DecidableEq α] (X : ι → Finset α) (x : α) :
    hitCount X ∅ x = 0 := by
  simp [hitCount]

private noncomputable def nextMaxElem [DecidableEq α] (U : Finset α) (X : ι → Finset α)
    (rem : Finset ι) : Option α :=
  let cand := U.filter fun u ↦ 0 < hitCount X rem u
  if h : cand.Nonempty then
    some (Classical.choose (cand.exists_max_image (hitCount X rem) h))
  else
    none

private lemma nextMaxElem_eq_some_spec [DecidableEq α] {U : Finset α} {X : ι → Finset α}
    {rem : Finset ι} {x : α} (h : nextMaxElem U X rem = some x) :
    x ∈ U ∧ 0 < hitCount X rem x ∧ ∀ u ∈ U, hitCount X rem u ≤ hitCount X rem x := by
  dsimp only [nextMaxElem] at h
  by_cases hcand : (U.filter fun u ↦ 0 < hitCount X rem u).Nonempty
  · rw [dite_eq_left hcand] at h
    injection h with hxeq
    subst hxeq
    obtain ⟨hmem, hmax⟩ :=
      Classical.choose_spec
        ((U.filter fun u ↦ 0 < hitCount X rem u).exists_max_image (hitCount X rem) hcand)
    obtain ⟨hxU, hxpos⟩ := Finset.mem_filter.mp hmem
    refine ⟨hxU, hxpos, fun u hu ↦ ?_⟩
    by_cases hupos : 0 < hitCount X rem u
    · exact hmax u (Finset.mem_filter.mpr ⟨hu, hupos⟩)
    · omega
  · rw [dite_eq_right hcand] at h
    simp at h

private lemma nextMaxElem_eq_none_empty [DecidableEq α] (U : Finset α) (X : ι → Finset α) :
    nextMaxElem U X (∅ : Finset ι) = none := by
  dsimp only [nextMaxElem]
  exact dite_eq_right (by simp)

private lemma nextMaxElem_isSome_of_exists [DecidableEq α] {U : Finset α} {X : ι → Finset α}
    {rem : Finset ι} {u₀ : α} (hu₀ : u₀ ∈ U) (hpos : 0 < hitCount X rem u₀) :
    ∃ x : α, nextMaxElem U X rem = some x := by
  have hcand : (U.filter fun u ↦ 0 < hitCount X rem u).Nonempty :=
    ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, hpos⟩⟩
  refine ⟨Classical.choose ((U.filter fun u ↦ 0 < hitCount X rem u).exists_max_image
    (hitCount X rem) hcand), ?_⟩
  dsimp only [nextMaxElem]
  exact dite_eq_left hcand

/-- Deterministic greedy hitting-set sequence with explicit fuel `k` on uncovered indices `rem`:
at each round, selects an element of `U` maximizing `hitCount X rem` (if positive) and removes all
newly hit indices from `rem`. -/
noncomputable def greedyHittingList [DecidableEq α] (U : Finset α) (X : ι → Finset α) :
    ℕ → Finset ι → List α
  | 0, _ => []
  | k + 1, rem =>
    match nextMaxElem U X rem with
    | none => []
    | some x => x :: greedyHittingList U X k (rem.filter fun i ↦ x ∉ X i)

/-- Finite hitting set obtained by running `greedyHittingList` for `I.card` rounds on `I`. -/
noncomputable def greedyHittingSet [DecidableEq α] (U : Finset α) (I : Finset ι)
    (X : ι → Finset α) : Finset α :=
  (greedyHittingList U X I.card I).toFinset

private lemma sum_hitCount_eq_sum_card_inter [DecidableEq α] (U : Finset α) (rem : Finset ι)
    (X : ι → Finset α) :
    ∑ u ∈ U, hitCount X rem u = ∑ i ∈ rem, (X i ∩ U).card := by
  simp only [hitCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]

private lemma greedyHittingList_subset [DecidableEq α] {U : Finset α} {X : ι → Finset α} :
    ∀ {k : ℕ} {rem : Finset ι} {y : α}, y ∈ greedyHittingList U X k rem → y ∈ U
  | 0, _, _, hy => by simp [greedyHittingList] at hy
  | k + 1, rem, y, hy => by
    unfold greedyHittingList at hy
    rcases h : nextMaxElem U X rem with _ | x
    · simp [h] at hy
    · rw [h] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact (nextMaxElem_eq_some_spec h).1
      · exact greedyHittingList_subset hy'

private lemma greedyHittingList_hits_some [DecidableEq α] {U : Finset α} {X : ι → Finset α} :
    ∀ {k : ℕ} {rem : Finset ι} {y : α}, y ∈ greedyHittingList U X k rem → ∃ i ∈ rem, y ∈ X i
  | 0, _, _, hy => by simp [greedyHittingList] at hy
  | k + 1, rem, y, hy => by
    unfold greedyHittingList at hy
    rcases h : nextMaxElem U X rem with _ | x
    · simp [h] at hy
    · rw [h] at hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (nextMaxElem_eq_some_spec h).2.1
        exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
      · obtain ⟨i, hi, hyi⟩ := greedyHittingList_hits_some hy'
        exact ⟨i, (Finset.mem_filter.mp hi).1, hyi⟩

private lemma nodup_greedyHittingList [DecidableEq α] {U : Finset α} {X : ι → Finset α} :
    ∀ (k : ℕ) (rem : Finset ι), (greedyHittingList U X k rem).Nodup
  | 0, _ => List.nodup_nil
  | k + 1, rem => by
    unfold greedyHittingList
    rcases h : nextMaxElem U X rem with _ | x
    · exact List.nodup_nil
    · refine List.nodup_cons.mpr ⟨fun hx ↦ ?_, nodup_greedyHittingList k _⟩
      obtain ⟨i, hi, hxi⟩ := greedyHittingList_hits_some hx
      exact (Finset.mem_filter.mp hi).2 hxi

private lemma length_greedyHittingList_le [DecidableEq α] {U : Finset α} {X : ι → Finset α} :
    ∀ (k : ℕ) (rem : Finset ι), (greedyHittingList U X k rem).length ≤ k
  | 0, _ => by simp [greedyHittingList]
  | k + 1, rem => by
    unfold greedyHittingList
    rcases nextMaxElem U X rem with _ | x
    · simp
    · exact Nat.succ_le_succ (length_greedyHittingList_le k _)

private lemma greedyHittingList_covers [DecidableEq α] {U : Finset α} {X : ι → Finset α} :
    ∀ {k : ℕ} {rem : Finset ι}, rem.card ≤ k → (∀ i ∈ rem, (X i ∩ U).Nonempty) →
      ∀ i ∈ rem, ∃ x ∈ greedyHittingList U X k rem, x ∈ X i
  | 0, rem, hk, _ => by
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hk)]
    simp
  | k + 1, rem, hk, hcov => by
    rcases rem.eq_empty_or_nonempty with rfl | hrem
    · simp
    · obtain ⟨i₀, hi₀⟩ := hrem
      obtain ⟨u₀, hu₀⟩ := hcov i₀ hi₀
      have hu₀_pos : 0 < hitCount X rem u₀ :=
        Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, (Finset.mem_inter.mp hu₀).1⟩⟩
      obtain ⟨x, hx⟩ := nextMaxElem_isSome_of_exists (Finset.mem_inter.mp hu₀).2 hu₀_pos
      obtain ⟨_, hx_pos, _⟩ := nextMaxElem_eq_some_spec hx
      let rem' := rem.filter fun i ↦ x ∉ X i
      have hcard_split : hitCount X rem x + rem'.card = rem.card :=
        Finset.card_filter_add_card_filter_not (s := rem) (p := fun i ↦ x ∈ X i)
      have hk' : rem'.card ≤ k := by omega
      have hcov' : ∀ i ∈ rem', (X i ∩ U).Nonempty :=
        fun i hi ↦ hcov i (Finset.mem_filter.mp hi).1
      intro i hi
      unfold greedyHittingList
      rw [hx]
      by_cases hxi : x ∈ X i
      · exact ⟨x, List.mem_cons_self, hxi⟩
      · obtain ⟨y, hy, hyi⟩ :=
          greedyHittingList_covers hk' hcov' i (Finset.mem_filter.mpr ⟨hi, hxi⟩)
        exact ⟨y, List.mem_cons_of_mem x hy, hyi⟩

/-- Every element of `greedyHittingSet U I X` belongs to the ground set `U`. -/
theorem greedyHittingSet_subset [DecidableEq α] (U : Finset α) (I : Finset ι)
    (X : ι → Finset α) :
    greedyHittingSet U I X ⊆ U := by
  intro x hx
  exact greedyHittingList_subset (List.mem_toFinset.mp hx)

/-- `greedyHittingSet U I X` hits every set `X i` (`i ∈ I`) whenever each `X i` meets `U`. -/
theorem isHittingSetOn_greedyHittingSet [DecidableEq α] {U : Finset α} {I : Finset ι}
    {X : ι → Finset α} (hcov : ∀ i ∈ I, (X i ∩ U).Nonempty) :
    IsHittingSetOn U I X (greedyHittingSet U I X) := by
  refine ⟨greedyHittingSet_subset U I X, fun i hi ↦ ?_⟩
  obtain ⟨x, hx, hxi⟩ := greedyHittingList_covers le_rfl hcov i hi
  exact ⟨x, Finset.mem_inter.mpr ⟨hxi, List.mem_toFinset.mpr hx⟩⟩

/-- The greedy hitting set contains at most `I.card` elements. -/
theorem card_greedyHittingSet_le_card [DecidableEq α] (U : Finset α) (I : Finset ι)
    (X : ι → Finset α) :
    (greedyHittingSet U I X).card ≤ I.card := by
  rw [greedyHittingSet, List.toFinset_card_of_nodup (nodup_greedyHittingList I.card I)]
  exact length_greedyHittingList_le I.card I

@[simp]
theorem greedyHittingSet_empty_index [DecidableEq α] (U : Finset α) (X : ι → Finset α) :
    greedyHittingSet U (∅ : Finset ι) X = ∅ := by
  simp [greedyHittingSet, greedyHittingList]

private lemma step_card_le_exp [DecidableEq α] {U : Finset α} {rem : Finset ι}
    {X : ι → Finset α} {r : ℝ} (hrem : rem.Nonempty) (hr : 0 < r)
    (hcard : ∀ i ∈ rem, r ≤ ((X i ∩ U).card : ℝ)) :
    ∃ x : α,
      nextMaxElem U X rem = some x ∧
      0 < (U.card : ℝ) ∧
      ((rem.filter fun i ↦ x ∉ X i).card : ℝ) ≤
        (rem.card : ℝ) * Real.exp (-(r / (U.card : ℝ))) := by
  have hrem_pos : (0 : ℝ) < rem.card := by exact_mod_cast hrem.card_pos
  obtain ⟨i₀, hi₀⟩ := hrem
  have hpos_i₀ : 0 < ((X i₀ ∩ U).card : ℝ) := lt_of_lt_of_le hr (hcard i₀ hi₀)
  have hc_i₀ : 0 < (X i₀ ∩ U).card := by exact_mod_cast hpos_i₀
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hc_i₀
  have hu₀_pos : 0 < hitCount X rem u₀ :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, (Finset.mem_inter.mp hu₀).1⟩⟩
  obtain ⟨x, hx⟩ := nextMaxElem_isSome_of_exists (Finset.mem_inter.mp hu₀).2 hu₀_pos
  obtain ⟨hxU, _, hxmax⟩ := nextMaxElem_eq_some_spec hx
  have hU : U.Nonempty := ⟨x, hxU⟩
  have hU_pos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hsum_ge : (rem.card : ℝ) * r ≤ ∑ u ∈ U, (hitCount X rem u : ℝ) := by
    have h1 : ∑ u ∈ U, (hitCount X rem u : ℝ) = ∑ i ∈ rem, ((X i ∩ U).card : ℝ) := by
      exact_mod_cast sum_hitCount_eq_sum_card_inter U rem X
    rw [h1]
    calc
      (rem.card : ℝ) * r = ∑ _i ∈ rem, r := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ rem, ((X i ∩ U).card : ℝ) := Finset.sum_le_sum hcard
  have hsum_le : ∑ u ∈ U, (hitCount X rem u : ℝ) ≤ (U.card : ℝ) * (hitCount X rem x : ℝ) := by
    calc
      ∑ u ∈ U, (hitCount X rem u : ℝ) ≤ ∑ _u ∈ U, (hitCount X rem x : ℝ) :=
        Finset.sum_le_sum fun u hu ↦ by exact_mod_cast hxmax u hu
      _ = (U.card : ℝ) * (hitCount X rem x : ℝ) := by simp [nsmul_eq_mul]
  let rem' := rem.filter fun i ↦ x ∉ X i
  have hsplit : (hitCount X rem x : ℝ) + (rem'.card : ℝ) = (rem.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := rem) (p := fun i ↦ x ∈ X i)
  have hx_lb : (rem.card : ℝ) * (r / (U.card : ℝ)) ≤ (hitCount X rem x : ℝ) := by
    have hmul : (rem.card : ℝ) * r ≤ (hitCount X rem x : ℝ) * (U.card : ℝ) := by linarith
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hU_pos).mpr hmul
  have hexp : 1 - r / (U.card : ℝ) ≤ Real.exp (-(r / (U.card : ℝ))) := by
    have h := Real.add_one_le_exp (-(r / (U.card : ℝ)))
    linarith
  refine ⟨x, hx, hU_pos, ?_⟩
  calc
    (rem'.card : ℝ) = (rem.card : ℝ) - (hitCount X rem x : ℝ) := by linarith
    _ ≤ (rem.card : ℝ) - (rem.card : ℝ) * (r / (U.card : ℝ)) := by linarith
    _ = (rem.card : ℝ) * (1 - r / (U.card : ℝ)) := by ring
    _ ≤ (rem.card : ℝ) * Real.exp (-(r / (U.card : ℝ))) :=
      mul_le_mul_of_nonneg_left hexp hrem_pos.le

private lemma length_greedyHittingList_le_add_one [DecidableEq α] {U : Finset α}
    {X : ι → Finset α} {r : ℝ} (hr : 0 < r) :
    ∀ {k : ℕ} {rem : Finset ι}, rem.Nonempty →
      (∀ i ∈ rem, r ≤ ((X i ∩ U).card : ℝ)) →
      ((greedyHittingList U X k rem).length : ℝ) ≤
        (U.card : ℝ) / r * Real.log (rem.card : ℝ) + 1
  | 0, rem, hrem, _ => by
    simp only [greedyHittingList, List.length_nil, Nat.cast_zero]
    have hlog : 0 ≤ Real.log (rem.card : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hrem.card_pos)
    have hmul : 0 ≤ (U.card : ℝ) / r * Real.log (rem.card : ℝ) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hr.le) hlog
    linarith
  | k + 1, rem, hrem, hcard => by
    have hrem_pos : (0 : ℝ) < rem.card := by exact_mod_cast hrem.card_pos
    obtain ⟨x, hx, hU_pos, hstep⟩ := step_card_le_exp hrem hr hcard
    let rem' := rem.filter fun i ↦ x ∉ X i
    unfold greedyHittingList
    rw [hx, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases rem'.eq_empty_or_nonempty with hrem'_empty | hrem'_ne
    · have hnil : greedyHittingList U X k rem' = [] := by
        rw [hrem'_empty]
        cases k with
        | zero => rfl
        | succ k' => simp [greedyHittingList, nextMaxElem_eq_none_empty]
      rw [hnil, List.length_nil, Nat.cast_zero, zero_add]
      have hlog : 0 ≤ Real.log (rem.card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hrem.card_pos)
      have hmul : 0 ≤ (U.card : ℝ) / r * Real.log (rem.card : ℝ) :=
        mul_nonneg (div_nonneg hU_pos.le hr.le) hlog
      linarith
    · have hcard' : ∀ i ∈ rem', r ≤ ((X i ∩ U).card : ℝ) :=
        fun i hi ↦ hcard i (Finset.mem_filter.mp hi).1
      have ih := length_greedyHittingList_le_add_one hr (k := k) hrem'_ne hcard'
      have hrem'_pos : (0 : ℝ) < rem'.card := by exact_mod_cast hrem'_ne.card_pos
      have hlog_step : Real.log (rem'.card : ℝ) ≤ Real.log (rem.card : ℝ) - r / (U.card : ℝ) := by
        have hle := Real.log_le_log hrem'_pos hstep
        rw [Real.log_mul hrem_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hle
        linarith
      have hmul_step :
          (U.card : ℝ) / r * Real.log (rem'.card : ℝ) ≤
            (U.card : ℝ) / r * Real.log (rem.card : ℝ) - 1 := by
        calc
          (U.card : ℝ) / r * Real.log (rem'.card : ℝ)
              ≤ (U.card : ℝ) / r * (Real.log (rem.card : ℝ) - r / (U.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_step (div_nonneg hU_pos.le hr.le)
          _ = (U.card : ℝ) / r * Real.log (rem.card : ℝ) -
                ((U.card : ℝ) / r) * (r / (U.card : ℝ)) := by ring
          _ = (U.card : ℝ) / r * Real.log (rem.card : ℝ) - 1 := by
            congr 1
            field_simp [hr.ne', hU_pos.ne']
      linarith

private lemma length_greedyHittingList_le_log_div_two_add_two [DecidableEq α] {U : Finset α}
    {X : ι → Finset α} {r : ℝ} (hr : 0 < r) :
    ∀ {k : ℕ} {rem : Finset ι}, 2 ≤ rem.card →
      (∀ i ∈ rem, r ≤ ((X i ∩ U).card : ℝ)) →
      ((greedyHittingList U X k rem).length : ℝ) ≤
        (U.card : ℝ) / r * Real.log ((rem.card : ℝ) / 2) + 2
  | 0, rem, hrem2, _ => by
    simp only [greedyHittingList, List.length_nil, Nat.cast_zero]
    have hdiv : (1 : ℝ) ≤ (rem.card : ℝ) / 2 := by
      have h2 : (2 : ℝ) ≤ rem.card := by exact_mod_cast hrem2
      linarith
    have hmul : 0 ≤ (U.card : ℝ) / r * Real.log ((rem.card : ℝ) / 2) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) hr.le) (Real.log_nonneg hdiv)
    linarith
  | k + 1, rem, hrem2, hcard => by
    have hrem : rem.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hU_pos, hstep⟩ := step_card_le_exp hrem hr hcard
    let rem' := rem.filter fun i ↦ x ∉ X i
    have hdiv : (1 : ℝ) ≤ (rem.card : ℝ) / 2 := by
      have h2 : (2 : ℝ) ≤ rem.card := by exact_mod_cast hrem2
      linarith
    unfold greedyHittingList
    rw [hx, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases hrem'2 : 2 ≤ rem'.card
    · have hcard' : ∀ i ∈ rem', r ≤ ((X i ∩ U).card : ℝ) :=
        fun i hi ↦ hcard i (Finset.mem_filter.mp hi).1
      have ih := length_greedyHittingList_le_log_div_two_add_two hr (k := k) hrem'2 hcard'
      have hrem'_div_pos : (0 : ℝ) < (rem'.card : ℝ) / 2 := by
        have h2 : (2 : ℝ) ≤ rem'.card := by exact_mod_cast hrem'2
        linarith
      have hrem_div_pos : (0 : ℝ) < (rem.card : ℝ) / 2 := by linarith
      have hstep_div : (rem'.card : ℝ) / 2 ≤
          ((rem.card : ℝ) / 2) * Real.exp (-(r / (U.card : ℝ))) := by
        linarith
      have hlog_step :
          Real.log ((rem'.card : ℝ) / 2) ≤
            Real.log ((rem.card : ℝ) / 2) - r / (U.card : ℝ) := by
        have hle := Real.log_le_log hrem'_div_pos hstep_div
        rw [Real.log_mul hrem_div_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hle
        linarith
      have hmul_step :
          (U.card : ℝ) / r * Real.log ((rem'.card : ℝ) / 2) ≤
            (U.card : ℝ) / r * Real.log ((rem.card : ℝ) / 2) - 1 := by
        calc
          (U.card : ℝ) / r * Real.log ((rem'.card : ℝ) / 2)
              ≤ (U.card : ℝ) / r * (Real.log ((rem.card : ℝ) / 2) - r / (U.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_step (div_nonneg hU_pos.le hr.le)
          _ = (U.card : ℝ) / r * Real.log ((rem.card : ℝ) / 2) -
                ((U.card : ℝ) / r) * (r / (U.card : ℝ)) := by ring
          _ = (U.card : ℝ) / r * Real.log ((rem.card : ℝ) / 2) - 1 := by
            congr 1
            field_simp [hr.ne', hU_pos.ne']
      linarith
    · have hrem'_le1 : rem'.card ≤ 1 := by omega
      have hlen_le1 : (greedyHittingList U X k rem').length ≤ 1 := by
        rcases Nat.eq_zero_or_pos rem'.card with hc0 | hc1
        · have hempty : rem' = ∅ := Finset.card_eq_zero.mp hc0
          rw [hempty]
          cases k with
          | zero => simp [greedyHittingList]
          | succ k' => simp [greedyHittingList, nextMaxElem_eq_none_empty]
        · have hc_eq1 : rem'.card = 1 := by omega
          rcases k with _ | k'
          · simp [greedyHittingList]
          · unfold greedyHittingList
            rcases h₁ : nextMaxElem U X rem' with _ | x₁
            · simp
            · dsimp only
              obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp hc_eq1
              obtain ⟨_, hp, _⟩ := nextMaxElem_eq_some_spec h₁
              obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
              have hjmem : j = i₁ := by
                have hm := (Finset.mem_filter.mp hj).1
                rwa [hi₁, Finset.mem_singleton] at hm
              have hx₁i₁ : x₁ ∈ X i₁ := hjmem ▸ (Finset.mem_filter.mp hj).2
              have hrem'' : (rem'.filter fun i ↦ x₁ ∉ X i) = ∅ := by
                ext z
                simp only [Finset.mem_filter, hi₁, Finset.mem_singleton, Finset.notMem_empty,
                  iff_false, not_and]
                rintro rfl
                exact not_not.mpr hx₁i₁
              rw [hrem'']
              cases k' with
              | zero => simp [greedyHittingList]
              | succ k'' => simp [greedyHittingList, nextMaxElem_eq_none_empty]
      have hlen_real : ((greedyHittingList U X k rem').length : ℝ) ≤ 1 := by
        exact_mod_cast hlen_le1
      have hmul : 0 ≤ (U.card : ℝ) / r * Real.log ((rem.card : ℝ) / 2) :=
        mul_nonneg (div_nonneg hU_pos.le hr.le) (Real.log_nonneg hdiv)
      linarith

/-- **Uniform Greedy Hitting-Set Bound (`N ≥ 1`)**: if every set `X i` (`i ∈ I`) meets `U` in at
least `r > 0` elements and `I` is nonempty, then
`((greedyHittingSet U I X).card : ℝ) ≤ (U.card : ℝ) / r * Real.log I.card + 1`. -/
theorem card_greedyHittingSet_le_add_one [DecidableEq α] {U : Finset α} {I : Finset ι}
    {X : ι → Finset α} {r : ℝ} (hI : I.Nonempty) (hr : 0 < r)
    (hcard : ∀ i ∈ I, r ≤ ((X i ∩ U).card : ℝ)) :
    ((greedyHittingSet U I X).card : ℝ) ≤ (U.card : ℝ) / r * Real.log (I.card : ℝ) + 1 := by
  rw [greedyHittingSet, List.toFinset_card_of_nodup (nodup_greedyHittingList I.card I)]
  exact length_greedyHittingList_le_add_one hr hI hcard

/-- **Refined Two-Step Greedy Hitting-Set Bound (`N ≥ 2`)**: if `2 ≤ I.card` and every `X i`
(`i ∈ I`) meets `U` in at least `r > 0` elements, then
`((greedyHittingSet U I X).card : ℝ) ≤ (U.card : ℝ) / r * Real.log (I.card / 2) + 2`. -/
theorem card_greedyHittingSet_le_log_div_two_add_two [DecidableEq α] {U : Finset α} {I : Finset ι}
    {X : ι → Finset α} {r : ℝ} (hI2 : 2 ≤ I.card) (hr : 0 < r)
    (hcard : ∀ i ∈ I, r ≤ ((X i ∩ U).card : ℝ)) :
    ((greedyHittingSet U I X).card : ℝ) ≤
      (U.card : ℝ) / r * Real.log ((I.card : ℝ) / 2) + 2 := by
  rw [greedyHittingSet, List.toFinset_card_of_nodup (nodup_greedyHittingList I.card I)]
  exact length_greedyHittingList_le_log_div_two_add_two hr hI2 hcard

/-- Concrete sharpness check on `N = 1`: a singleton family of a nonempty set requires at least
`1` hitting element even though `Real.log 1 = 0`. -/
private theorem singleton_family_requires_one :
    let U : Finset (Fin 2) := Finset.univ
    let I : Finset (Fin 1) := Finset.univ
    let X : Fin 1 → Finset (Fin 2) := fun _ ↦ {0}
    IsHittingSetOn U I X (greedyHittingSet U I X) ∧
      (greedyHittingSet U I X).card = 1 ∧
      Real.log (I.card : ℝ) = 0 := by
  refine ⟨isHittingSetOn_greedyHittingSet fun _ _ ↦ ⟨0, by simp⟩, ?_, by simp⟩
  have hle : (greedyHittingSet (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 1))
      (fun _ ↦ {0})).card ≤ 1 := by
    simpa using card_greedyHittingSet_le_card (Finset.univ : Finset (Fin 2))
      (Finset.univ : Finset (Fin 1)) (fun _ ↦ ({0} : Finset (Fin 2)))
  have hhit := (isHittingSetOn_greedyHittingSet (U := (Finset.univ : Finset (Fin 2)))
    (I := (Finset.univ : Finset (Fin 1))) (X := fun _ ↦ ({0} : Finset (Fin 2)))
    (fun _ _ ↦ ⟨0, by simp⟩)).2 0 (Finset.mem_univ 0)
  have hpos : 0 < (greedyHittingSet (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 1))
      (fun _ ↦ {0})).card :=
    Finset.card_pos.mpr ⟨hhit.choose, (Finset.mem_inter.mp hhit.choose_spec).2⟩
  omega

end Greedy

end PaperLib.Hypergraph
