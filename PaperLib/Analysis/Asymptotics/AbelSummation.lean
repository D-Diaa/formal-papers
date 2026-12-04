/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Real-Cutoff Abel Partial Summation

This module proves the general real-cutoff Abel partial summation identity for finite sums and
finitely supported infinite sums (`tsum`) over an arbitrary index type `ι : Type*`, an arbitrary
real threshold map `t : ι → ℝ`, arbitrary scalar weights `c : ι → 𝕜` (`[RCLike 𝕜]`), and any
interval `[T₁, T₂]`, together with a quantitative triangle-inequality upper bound. All results
hold under standard Lean axioms.

## Main results

* `PaperLib.Asymptotics.sum_Ioc_mul_eq_abel_of_hasDerivAt`: general real-cutoff Abel summation
  formula over a finite index set `S : Finset ι` for `A` with derivative `A'` on `Set.Icc T₁ T₂`
  and `IntervalIntegrable A' volume T₁ T₂`.
* `PaperLib.Asymptotics.sum_Ioc_mul_eq_abel`: specialization assuming
  `ContinuousOn A' (Set.Icc T₁ T₂)`.
* `PaperLib.Asymptotics.tsum_ite_Ioc_mul_eq_abel`: infinite-index `tsum` form under finiteness of
  `{j : ι | P j ∧ t j ≤ T₂}`.
* `PaperLib.Asymptotics.norm_sum_Ioc_mul_le_of_abel`: quantitative norm bound in terms of an
  upper envelope `B` for the partial sums `‖∑ j ∈ S, if t j ≤ u then c j else 0‖` on
  `Set.Icc T₁ T₂`.

## References

* T. M. Apostol, "An Elementary View of Euler's Summation Formula", *The American Mathematical
  Monthly* **106** (1999), no. 5, 409–418, DOI `10.1080/00029890.1999.12005063`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate
  Studies in Mathematics, Vol. 163, American Mathematical Society, Providence, RI, 2015, Ch. I.0,
  Theorem 0.3, DOI `10.1090/gsm/163`.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, New York, 1974, Ch. 8,
  DOI `10.1016/c2013-0-11254-8`.

## Tags

abel summation, partial summation, summation by parts, asymptotics
-/

open MeasureTheory Set intervalIntegral

namespace PaperLib.Asymptotics

public section

private lemma intervalIntegrable_ite_le_mul_const {𝕜 : Type*} [RCLike 𝕜] (τ : ℝ) (w : 𝕜)
    {T₁ T₂ : ℝ} {A' : ℝ → 𝕜} (hT₁₂ : T₁ ≤ T₂) (hA' : IntervalIntegrable A' volume T₁ T₂) :
    IntervalIntegrable (fun u ↦ if τ ≤ u then A' u * w else 0) volume T₁ T₂ := by
  by_cases h1 : τ ≤ T₁
  · refine (hA'.mul_const w).congr_ae ?_
    rw [uIoc_of_le hT₁₂]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u hu
    simp [h1.trans hu.1.le]
  · by_cases h2 : τ ≤ T₂
    · have hτ₁ : T₁ ≤ τ := le_of_not_ge h1
      have hsub : uIcc τ T₂ ⊆ uIcc T₁ T₂ :=
        uIcc_of_le h2 ▸ uIcc_of_le hT₁₂ ▸ Icc_subset_Icc_left hτ₁
      have hL : IntervalIntegrable (fun u ↦ if τ ≤ u then A' u * w else 0) volume T₁ τ := by
        refine IntervalIntegrable.zero.congr_ae ?_
        rw [uIoc_of_le hτ₁, ← restrict_Ioo_eq_restrict_Ioc]
        filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
        simp [not_le_of_gt hu.2]
      have hR : IntervalIntegrable (fun u ↦ if τ ≤ u then A' u * w else 0) volume τ T₂ := by
        refine ((hA'.mono_set hsub).mul_const w).congr_ae ?_
        rw [uIoc_of_le h2]
        filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u hu
        simp [hu.1.le]
      exact hL.trans hR
    · refine IntervalIntegrable.zero.congr_ae ?_
      rw [uIoc_of_le hT₁₂]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with u hu
      have hu2 : ¬τ ≤ u := fun h ↦ h2 (h.trans hu.2)
      simp [hu2]

private lemma integral_ite_le_mul_const {𝕜 : Type*} [RCLike 𝕜] (τ : ℝ) (w : 𝕜)
    {T₁ T₂ : ℝ} (hT₁₂ : T₁ ≤ T₂) {A A' : ℝ → 𝕜}
    (hA : ∀ u ∈ Icc T₁ T₂, HasDerivAt A (A' u) u) (hA' : IntervalIntegrable A' volume T₁ T₂) :
    (∫ u in T₁..T₂, if τ ≤ u then A' u * w else 0) =
      (if τ ≤ T₂ then A T₂ * w else 0) - (if τ ≤ T₁ then A T₁ * w else 0) -
        (if T₁ < τ ∧ τ ≤ T₂ then A τ * w else 0) := by
  by_cases h1 : τ ≤ T₁
  · have h2 : τ ≤ T₂ := h1.trans hT₁₂
    have hnot : ¬(T₁ < τ ∧ τ ≤ T₂) := fun h ↦ not_lt_of_ge h1 h.1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    have hcongr : (∫ u in T₁..T₂, if τ ≤ u then A' u * w else 0) =
        ∫ u in T₁..T₂, A' u * w := by
      refine integral_congr_ae ?_
      rw [uIoc_of_le hT₁₂]
      exact ae_of_all _ fun u hu ↦ by simp [h1.trans hu.1.le]
    rw [hcongr, intervalIntegral.integral_mul_const]
    have hftc : ∫ u in T₁..T₂, A' u = A T₂ - A T₁ := by
      refine integral_eq_sub_of_hasDerivAt ?_ hA'
      rw [uIcc_of_le hT₁₂]
      exact hA
    rw [hftc, sub_mul]
    ring
  · have hτ₁ : T₁ < τ := lt_of_not_ge h1
    by_cases h2 : τ ≤ T₂
    · have hL_int : IntervalIntegrable (fun u ↦ if τ ≤ u then A' u * w else 0) volume T₁ τ :=
        intervalIntegrable_ite_le_mul_const τ w hτ₁.le
          (hA'.mono_set (uIcc_of_le hτ₁.le ▸ uIcc_of_le hT₁₂ ▸ Icc_subset_Icc_right h2))
      have hR_int : IntervalIntegrable (fun u ↦ if τ ≤ u then A' u * w else 0) volume τ T₂ :=
        intervalIntegrable_ite_le_mul_const τ w h2
          (hA'.mono_set (uIcc_of_le h2 ▸ uIcc_of_le hT₁₂ ▸ Icc_subset_Icc_left hτ₁.le))
      have hL : (∫ u in T₁..τ, if τ ≤ u then A' u * w else 0) = 0 := by
        rw [← integral_zero (E := 𝕜) (a := T₁) (b := τ)]
        refine integral_congr_Ioo_of_le hτ₁.le ?_
        intro u hu
        simp [not_le_of_gt hu.2]
      have hR : (∫ u in τ..T₂, if τ ≤ u then A' u * w else 0) = (A T₂ - A τ) * w := by
        have hcongr : (∫ u in τ..T₂, if τ ≤ u then A' u * w else 0) =
            ∫ u in τ..T₂, A' u * w := by
          refine integral_congr_ae ?_
          rw [uIoc_of_le h2]
          exact ae_of_all _ fun u hu ↦ by simp [hu.1.le]
        rw [hcongr, intervalIntegral.integral_mul_const]
        have hftc : ∫ u in τ..T₂, A' u = A T₂ - A τ := by
          refine integral_eq_sub_of_hasDerivAt ?_ ?_
          · rw [uIcc_of_le h2]
            exact fun u hu ↦ hA u (Icc_subset_Icc_left hτ₁.le hu)
          · exact hA'.mono_set (uIcc_of_le h2 ▸ uIcc_of_le hT₁₂ ▸ Icc_subset_Icc_left hτ₁.le)
        rw [hftc]
      rw [← integral_add_adjacent_intervals hL_int hR_int, hL, zero_add, hR,
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hτ₁, h2⟩ h)]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h2)]
      simp only [sub_self]
      have hcongr : (∫ u in T₁..T₂, if τ ≤ u then A' u * w else 0) =
          ∫ _ in T₁..T₂, (0 : 𝕜) := by
        refine integral_congr_ae ?_
        rw [uIoc_of_le hT₁₂]
        exact ae_of_all _ fun u hu ↦ by
          have hu2 : ¬τ ≤ u := fun h ↦ h2 (h.trans hu.2)
          simp [hu2]
      rw [hcongr, intervalIntegral.integral_zero]

/-- **General real-cutoff Abel partial summation** over a finite index set `S : Finset ι` with
real threshold map `t : ι → ℝ` and scalar weights `c : ι → 𝕜` (`[RCLike 𝕜]`): if `T₁ ≤ T₂`, `A` has
derivative `A' u` at every `u ∈ Set.Icc T₁ T₂`, and `A'` is interval-integrable on `[T₁, T₂]`, then
`∑ j ∈ S, (if T₁ < t j ∧ t j ≤ T₂ then A (t j) * c j else 0)` equals
`A T₂ * (∑ j ∈ S, if t j ≤ T₂ then c j else 0) - A T₁ * (∑ j ∈ S, if t j ≤ T₁ then c j else 0) -
∫ u in T₁..T₂, A' u * (∑ j ∈ S, if t j ≤ u then c j else 0)`. -/
theorem sum_Ioc_mul_eq_abel_of_hasDerivAt {ι 𝕜 : Type*} [RCLike 𝕜] (S : Finset ι)
    (t : ι → ℝ) (c : ι → 𝕜) {T₁ T₂ : ℝ} (hT₁₂ : T₁ ≤ T₂) {A A' : ℝ → 𝕜}
    (hA : ∀ u ∈ Icc T₁ T₂, HasDerivAt A (A' u) u) (hA' : IntervalIntegrable A' volume T₁ T₂) :
    (∑ j ∈ S, if T₁ < t j ∧ t j ≤ T₂ then A (t j) * c j else 0) =
      A T₂ * (∑ j ∈ S, if t j ≤ T₂ then c j else 0) -
        A T₁ * (∑ j ∈ S, if t j ≤ T₁ then c j else 0) -
        ∫ u in T₁..T₂, A' u * (∑ j ∈ S, if t j ≤ u then c j else 0) := by
  have hsum : (fun u : ℝ ↦ A' u * (∑ j ∈ S, if t j ≤ u then c j else 0)) =
      fun u : ℝ ↦ ∑ j ∈ S, (if t j ≤ u then A' u * c j else 0) := by
    funext u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hint : ∀ j ∈ S,
      IntervalIntegrable (fun u ↦ if t j ≤ u then A' u * c j else 0) volume T₁ T₂ :=
    fun j _ ↦ intervalIntegrable_ite_le_mul_const (t j) (c j) hT₁₂ hA'
  have h_int : (∫ u in T₁..T₂, A' u * (∑ j ∈ S, if t j ≤ u then c j else 0)) =
      ∑ j ∈ S, ((if t j ≤ T₂ then A T₂ * c j else 0) - (if t j ≤ T₁ then A T₁ * c j else 0) -
        (if T₁ < t j ∧ t j ≤ T₂ then A (t j) * c j else 0)) := by
    rw [hsum, intervalIntegral.integral_finsetSum hint]
    exact Finset.sum_congr rfl fun j _ ↦ integral_ite_le_mul_const (t j) (c j) hT₁₂ hA hA'
  have h2 : A T₂ * (∑ j ∈ S, if t j ≤ T₂ then c j else 0) =
      ∑ j ∈ S, if t j ≤ T₂ then A T₂ * c j else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have h1 : A T₁ * (∑ j ∈ S, if t j ≤ T₁ then c j else 0) =
      ∑ j ∈ S, if t j ≤ T₁ then A T₁ * c j else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [h_int, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← h2, ← h1]
  abel

/-- **General real-cutoff Abel partial summation** for `A'` continuous on `Set.Icc T₁ T₂`. -/
theorem sum_Ioc_mul_eq_abel {ι 𝕜 : Type*} [RCLike 𝕜] (S : Finset ι) (t : ι → ℝ)
    (c : ι → 𝕜) {T₁ T₂ : ℝ} (hT₁₂ : T₁ ≤ T₂) {A A' : ℝ → 𝕜}
    (hA : ∀ u ∈ Icc T₁ T₂, HasDerivAt A (A' u) u) (hA' : ContinuousOn A' (Icc T₁ T₂)) :
    (∑ j ∈ S, if T₁ < t j ∧ t j ≤ T₂ then A (t j) * c j else 0) =
      A T₂ * (∑ j ∈ S, if t j ≤ T₂ then c j else 0) -
        A T₁ * (∑ j ∈ S, if t j ≤ T₁ then c j else 0) -
        ∫ u in T₁..T₂, A' u * (∑ j ∈ S, if t j ≤ u then c j else 0) :=
  sum_Ioc_mul_eq_abel_of_hasDerivAt S t c hT₁₂ hA (hA'.intervalIntegrable_of_Icc hT₁₂)

/-- **Infinite-index `tsum` Abel partial summation** under finiteness of
`{j : ι | P j ∧ t j ≤ T₂}`. -/
theorem tsum_ite_Ioc_mul_eq_abel {ι 𝕜 : Type*} [RCLike 𝕜] (P : ι → Prop) [DecidablePred P]
    (t : ι → ℝ) (c : ι → 𝕜) {T₁ T₂ : ℝ} (hT₁₂ : T₁ ≤ T₂)
    (hfin : {j : ι | P j ∧ t j ≤ T₂}.Finite) {A A' : ℝ → 𝕜}
    (hA : ∀ u ∈ Icc T₁ T₂, HasDerivAt A (A' u) u) (hA' : IntervalIntegrable A' volume T₁ T₂) :
    (∑' j : ι, if P j ∧ T₁ < t j ∧ t j ≤ T₂ then A (t j) * c j else 0) =
      A T₂ * (∑' j : ι, if P j ∧ t j ≤ T₂ then c j else 0) -
        A T₁ * (∑' j : ι, if P j ∧ t j ≤ T₁ then c j else 0) -
        ∫ u in T₁..T₂, A' u * (∑' j : ι, if P j ∧ t j ≤ u then c j else 0) := by
  let S : Finset ι := hfin.toFinset
  have hS_mem : ∀ j : ι, j ∈ S ↔ P j ∧ t j ≤ T₂ := fun j ↦ hfin.mem_toFinset
  have h_ioc : (∑' j : ι, if P j ∧ T₁ < t j ∧ t j ≤ T₂ then A (t j) * c j else 0) =
      ∑ j ∈ S, if T₁ < t j ∧ t j ≤ T₂ then A (t j) * c j else 0 := by
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hP : P j := ((hS_mem j).mp hj).1
      by_cases ht : T₁ < t j ∧ t j ≤ T₂ <;> simp [hP, ht]
    · intro j hj
      have hnot : ¬(P j ∧ t j ≤ T₂) := fun h ↦ hj ((hS_mem j).mpr h)
      have hnot' : ¬(P j ∧ T₁ < t j ∧ t j ≤ T₂) := fun h ↦ hnot ⟨h.1, h.2.2⟩
      simp [hnot']
  have h_le (u : ℝ) (hu : u ≤ T₂) :
      (∑' j : ι, if P j ∧ t j ≤ u then c j else 0) =
        ∑ j ∈ S, if t j ≤ u then c j else 0 := by
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hP : P j := ((hS_mem j).mp hj).1
      by_cases htu : t j ≤ u <;> simp [hP, htu]
    · intro j hj
      have hnot : ¬(P j ∧ t j ≤ T₂) := fun h ↦ hj ((hS_mem j).mpr h)
      have hnot' : ¬(P j ∧ t j ≤ u) := fun h ↦ hnot ⟨h.1, h.2.trans hu⟩
      simp [hnot']
  have h_int :
      (∫ u in T₁..T₂, A' u * (∑' j : ι, if P j ∧ t j ≤ u then c j else 0)) =
        ∫ u in T₁..T₂, A' u * (∑ j ∈ S, if t j ≤ u then c j else 0) := by
    refine integral_congr_ae ?_
    rw [uIoc_of_le hT₁₂]
    exact ae_of_all _ fun u hu ↦ by rw [h_le u hu.2]
  rw [h_ioc, h_le T₂ le_rfl, h_le T₁ hT₁₂, h_int]
  exact sum_Ioc_mul_eq_abel_of_hasDerivAt S t c hT₁₂ hA hA'

/-- **Quantitative triangle-inequality upper bound** for general real-cutoff Abel partial
summation on `[T₁, T₂]`, bounding the weighted sum in terms of an envelope `B u` for
`‖∑ j ∈ S, if t j ≤ u then c j else 0‖` on `Set.Icc T₁ T₂`. -/
theorem norm_sum_Ioc_mul_le_of_abel {ι 𝕜 : Type*} [RCLike 𝕜] (S : Finset ι) (t : ι → ℝ)
    (c : ι → 𝕜) {T₁ T₂ : ℝ} (hT₁₂ : T₁ ≤ T₂) {A A' : ℝ → 𝕜}
    (hA : ∀ u ∈ Icc T₁ T₂, HasDerivAt A (A' u) u) (hA' : IntervalIntegrable A' volume T₁ T₂)
    (B : ℝ → ℝ) (hB : ∀ u ∈ Icc T₁ T₂, ‖∑ j ∈ S, if t j ≤ u then c j else 0‖ ≤ B u)
    (hB_int : IntervalIntegrable (fun u ↦ ‖A' u‖ * B u) volume T₁ T₂) :
    ‖∑ j ∈ S, if T₁ < t j ∧ t j ≤ T₂ then A (t j) * c j else 0‖ ≤
      ‖A T₂‖ * B T₂ + ‖A T₁‖ * B T₁ + ∫ u in T₁..T₂, ‖A' u‖ * B u := by
  have h_id := sum_Ioc_mul_eq_abel_of_hasDerivAt S t c hT₁₂ hA hA'
  have h_int_le :
      ‖∫ u in T₁..T₂, A' u * (∑ j ∈ S, if t j ≤ u then c j else 0)‖ ≤
        ∫ u in T₁..T₂, ‖A' u‖ * B u := by
    refine intervalIntegral.norm_integral_le_of_norm_le hT₁₂ ?_ hB_int
    refine ae_of_all _ fun u hu ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB u ⟨hu.1.le, hu.2⟩) (norm_nonneg _)
  have h_t2 : ‖A T₂ * (∑ j ∈ S, if t j ≤ T₂ then c j else 0)‖ ≤ ‖A T₂‖ * B T₂ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB T₂ ⟨hT₁₂, le_rfl⟩) (norm_nonneg _)
  have h_t1 : ‖A T₁ * (∑ j ∈ S, if t j ≤ T₁ then c j else 0)‖ ≤ ‖A T₁‖ * B T₁ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB T₁ ⟨le_rfl, hT₁₂⟩) (norm_nonneg _)
  calc
    ‖∑ j ∈ S, if T₁ < t j ∧ t j ≤ T₂ then A (t j) * c j else 0‖
      = ‖A T₂ * (∑ j ∈ S, if t j ≤ T₂ then c j else 0) -
          A T₁ * (∑ j ∈ S, if t j ≤ T₁ then c j else 0) -
          ∫ u in T₁..T₂, A' u * (∑ j ∈ S, if t j ≤ u then c j else 0)‖ := by rw [h_id]
    _ ≤ ‖A T₂ * (∑ j ∈ S, if t j ≤ T₂ then c j else 0) -
          A T₁ * (∑ j ∈ S, if t j ≤ T₁ then c j else 0)‖ +
          ‖∫ u in T₁..T₂, A' u * (∑ j ∈ S, if t j ≤ u then c j else 0)‖ := norm_sub_le _ _
    _ ≤ (‖A T₂ * (∑ j ∈ S, if t j ≤ T₂ then c j else 0)‖ +
          ‖A T₁ * (∑ j ∈ S, if t j ≤ T₁ then c j else 0)‖) +
          ‖∫ u in T₁..T₂, A' u * (∑ j ∈ S, if t j ≤ u then c j else 0)‖ :=
        add_le_add_left (norm_sub_le _ _) _
    _ ≤ (‖A T₂‖ * B T₂ + ‖A T₁‖ * B T₁) + ∫ u in T₁..T₂, ‖A' u‖ * B u :=
        add_le_add (add_le_add h_t2 h_t1) h_int_le

example (c : ℕ → ℝ) :
    (∑ j ∈ ({0, 1} : Finset ℕ), if (0 : ℝ) < (j : ℝ) ∧ (j : ℝ) ≤ 1 then (j : ℝ) * c j else 0) =
      1 * (∑ j ∈ ({0, 1} : Finset ℕ), if (j : ℝ) ≤ 1 then c j else 0) -
        0 * (∑ j ∈ ({0, 1} : Finset ℕ), if (j : ℝ) ≤ 0 then c j else 0) -
        ∫ u in (0 : ℝ)..1, (1 : ℝ) * (∑ j ∈ ({0, 1} : Finset ℕ), if (j : ℝ) ≤ u then c j else 0) :=
  sum_Ioc_mul_eq_abel ({0, 1} : Finset ℕ) Nat.cast c (T₁ := 0) (T₂ := 1) (by norm_num)
    (fun u _ ↦ hasDerivAt_id u) continuousOn_const

end

end PaperLib.Asymptotics
