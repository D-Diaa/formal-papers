/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Combinatorics.PairPartition.Basic
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Chebyshev Concentration for Uniform Pair Partitions

This module proves the first-moment identity, `O(|S|)` variance upper bound, and Chebyshev
concentration inequality for the number of pairs `|(F ∩ X)|` shared between a fixed pair family
`F ⊆ pairFinset S` and a uniformly random pair partition `X` of a finite set `S` of even
cardinality.

## Main results

- `ProbabilityTheory.card_inter_add_card_sdiff_inter`: complementarity identity
  `(F ∩ X).card + ((pairFinset S \ F) ∩ X).card = S.card / 2` on `pairPartitionFinset S`.
- `ProbabilityTheory.integral_card_inter_uniformPairPartitionMeasure`: expected hit count
  `𝔼[|(F ∩ X)|] = F.card / (S.card - 1)` when `2 ≤ S.card` and `Even S.card`.
- `ProbabilityTheory.variance_card_inter_uniformPairPartitionMeasure_le`: linear variance bound
  `Var[|(F ∩ X)|] ≤ S.card` when `4 ≤ S.card`, `Even S.card`, and `F ⊆ pairFinset S`.
- `ProbabilityTheory.chebyshev_pairPartition` and
  `ProbabilityTheory.chebyshev_pairPartition_compl`: two-sided deviation and concentration bounds
  around `F.card / (S.card - 1)` with failure probability at most `S.card / lam ^ 2` for `lam > 0`.

## References

- N. Alon and J. H. Spencer, *The Probabilistic Method*, 2nd ed., John Wiley & Sons, 2000,
  `doi:10.1002/0471722154`.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
- S. Janson, T. Łuczak, and A. Ruciński, *Random Graphs*, John Wiley & Sons, 2000,
  `doi:10.1002/9781118032718`.
- N. C. Wormald, *Models of Random Regular Graphs*, in *Surveys in Combinatorics, 1999*,
  Cambridge University Press, 1999, `doi:10.1017/cbo9780511721335.010`.

## Tags

pair partition, random matching, Chebyshev inequality, second moment method, variance bound
-/

public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal Finset ProbabilityTheory

section ExpectationAndVariance

private noncomputable def pairIndicator {α : Type*} [DecidableEq α]
    (e : Finset α) (X : Finset (Finset α)) : ℝ :=
  if e ∈ X then 1 else 0

private lemma aestronglyMeasurable_uniformPairPartitionMeasure {α : Type*} [DecidableEq α]
    (S : Finset α) [MeasurableSpace (Finset (Finset α))]
    [MeasurableSingletonClass (Finset (Finset α))] (f : Finset (Finset α) → ℝ) :
    AEStronglyMeasurable f (uniformPairPartitionMeasure S) := by
  rw [uniformPairPartitionMeasure_def]
  exact (Finset.aemeasurable_uniformOn_finset _ _).aestronglyMeasurable

private lemma memLp_two_of_bound_uniformPairPartitionMeasure {α : Type*} [DecidableEq α]
    (S : Finset α) [MeasurableSpace (Finset (Finset α))]
    [MeasurableSingletonClass (Finset (Finset α))] (heven : Even S.card)
    {f : Finset (Finset α) → ℝ} (C : ℝ) (hC : ∀ X, |f X| ≤ C) :
    MemLp f 2 (uniformPairPartitionMeasure S) := by
  have _ := isProbabilityMeasure_uniformPairPartitionMeasure heven
  have hae : AEStronglyMeasurable f (uniformPairPartitionMeasure S) :=
    aestronglyMeasurable_uniformPairPartitionMeasure S f
  exact MemLp.of_bound hae C (Filter.Eventually.of_forall fun X ↦ by
    simpa [Real.norm_eq_abs] using hC X)

private lemma memLp_pairIndicator {α : Type*} [DecidableEq α] (S : Finset α)
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (heven : Even S.card) (e : Finset α) :
    MemLp (pairIndicator e) 2 (uniformPairPartitionMeasure S) :=
  memLp_two_of_bound_uniformPairPartitionMeasure S heven 1 fun X ↦ by
    dsimp only [pairIndicator]
    split_ifs <;> norm_num

private lemma integral_ite_uniformPairPartitionMeasure {α : Type*} [DecidableEq α] (S : Finset α)
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (P : Finset (Finset α) → Prop) [DecidablePred P] :
    ∫ X, (if P X then (1 : ℝ) else 0) ∂uniformPairPartitionMeasure S =
      (uniformPairPartitionMeasure S).real {X | P X} := by
  rw [uniformPairPartitionMeasure_real_setOf, uniformPairPartitionMeasure_def,
    Finset.integral_uniformOn_finset, smul_eq_mul, Finset.sum_boole, inv_mul_eq_div]

private lemma integral_pairIndicator {α : Type*} [DecidableEq α] {S : Finset α}
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (heven : Even S.card) {e : Finset α} (he : e ∈ pairFinset S) :
    ∫ X, pairIndicator e X ∂uniformPairPartitionMeasure S = 1 / ((S.card : ℝ) - 1) := by
  simpa [pairIndicator] using
    (integral_ite_uniformPairPartitionMeasure S (fun X ↦ e ∈ X)).trans
      (uniformPairPartitionMeasure_real_mem heven he)

private lemma integral_pairIndicator_mul {α : Type*} [DecidableEq α] (S : Finset α)
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (e f : Finset α) :
    ∫ X, (pairIndicator e * pairIndicator f) X ∂uniformPairPartitionMeasure S =
      (uniformPairPartitionMeasure S).real {X | e ∈ X ∧ f ∈ X} := by
  have hfun : (fun X ↦ (pairIndicator e * pairIndicator f) X) =
      fun X ↦ if e ∈ X ∧ f ∈ X then (1 : ℝ) else 0 := by
    ext X
    dsimp only [Pi.mul_apply, pairIndicator]
    by_cases he : e ∈ X <;> by_cases hf : f ∈ X <;> simp [he, hf]
  rw [hfun]
  exact integral_ite_uniformPairPartitionMeasure S (fun X ↦ e ∈ X ∧ f ∈ X)

private lemma card_inter_eq_sum_pairIndicator {α : Type*} [DecidableEq α]
    (F X : Finset (Finset α)) :
    ((F ∩ X).card : ℝ) = ∑ e ∈ F, pairIndicator e X := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only [pairIndicator]
  split_ifs <;> norm_num

/-- **Complementarity identity**: for any pair partition `X ∈ pairPartitionFinset S` and any pair
family `F ⊆ pairFinset S`, the hit counts in `F` and `pairFinset S \ F` sum to `S.card / 2`. -/
theorem card_inter_add_card_sdiff_inter {α : Type*} [DecidableEq α] {S : Finset α}
    {X F : Finset (Finset α)} (hX : X ∈ pairPartitionFinset S) (hF : F ⊆ pairFinset S) :
    (F ∩ X).card + ((pairFinset S \ F) ∩ X).card = S.card / 2 := by
  have hdisj : Disjoint (F ∩ X) ((pairFinset S \ F) ∩ X) := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp he2).1).2 (Finset.mem_inter.mp he1).1
  have hunion : (F ∩ X) ∪ ((pairFinset S \ F) ∩ X) = X := by
    rw [← Finset.union_inter_distrib_right, Finset.union_sdiff_of_subset hF,
      Finset.inter_eq_right.mpr (mem_pairPartitionFinset.mp hX).subset]
  rw [← Finset.card_union_of_disjoint hdisj, hunion,
    card_eq_div_two_of_mem_pairPartitionFinset hX]

/-- **Expected hit count**: for `2 ≤ S.card`, `Even S.card`, and `F ⊆ pairFinset S`, the
expected number of pairs of `F` appearing in a uniform pair partition of `S` equals
`F.card / (S.card - 1)`. -/
theorem integral_card_inter_uniformPairPartitionMeasure {α : Type*} [DecidableEq α]
    {S : Finset α} [MeasurableSpace (Finset (Finset α))]
    [MeasurableSingletonClass (Finset (Finset α))]
    (hcard : 2 ≤ S.card) (heven : Even S.card) {F : Finset (Finset α)}
    (hF : F ⊆ pairFinset S) :
    ∫ X, ((F ∩ X).card : ℝ) ∂uniformPairPartitionMeasure S =
      (F.card : ℝ) / ((S.card : ℝ) - 1) := by
  have hden : (S.card : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
    linarith
  refine (eq_div_iff hden).mpr ?_
  rw [uniformPairPartitionMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul]
  have hsum :
      ∑ X ∈ pairPartitionFinset S, ((F ∩ X).card : ℝ) =
        ∑ e ∈ F, ∑ X ∈ pairPartitionFinset S, pairIndicator e X := by
    simp_rw [card_inter_eq_sum_pairIndicator]
    exact Finset.sum_comm
  rw [hsum, Finset.mul_sum]
  have hterm : ∀ e ∈ F,
      (#(pairPartitionFinset S) : ℝ)⁻¹ * ∑ X ∈ pairPartitionFinset S, pairIndicator e X =
        1 / ((S.card : ℝ) - 1) := by
    intro e he
    have hint := integral_pairIndicator heven (hF he)
    rw [uniformPairPartitionMeasure_def, Finset.integral_uniformOn_finset, smul_eq_mul] at hint
    exact hint
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc,
    one_div_mul_cancel hden, mul_one]

private lemma cov_pairIndicator_diag_le {α : Type*} [DecidableEq α] {S : Finset α}
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (heven : Even S.card) {e : Finset α} (he : e ∈ pairFinset S) :
    cov[pairIndicator e, pairIndicator e; uniformPairPartitionMeasure S] ≤
      1 / ((S.card : ℝ) - 1) := by
  have _ := isProbabilityMeasure_uniformPairPartitionMeasure heven
  rw [ProbabilityTheory.covariance_eq_sub (memLp_pairIndicator S heven e)
    (memLp_pairIndicator S heven e)]
  have hsq : pairIndicator e * pairIndicator e = pairIndicator e := by
    ext X
    dsimp only [Pi.mul_apply, pairIndicator]
    split_ifs <;> norm_num
  rw [hsq, integral_pairIndicator heven he]
  exact sub_le_self _ (mul_self_nonneg _)

private lemma cov_pairIndicator_offdiag_le {α : Type*} [DecidableEq α] {S : Finset α}
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (hcard : 4 ≤ S.card) (heven : Even S.card) {e f : Finset α}
    (he : e ∈ pairFinset S) (hf : f ∈ pairFinset S) (hne : e ≠ f) :
    cov[pairIndicator e, pairIndicator f; uniformPairPartitionMeasure S] ≤
      2 / (((S.card : ℝ) - 1) ^ 2 * ((S.card : ℝ) - 3)) := by
  have _ := isProbabilityMeasure_uniformPairPartitionMeasure heven
  have h4 : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  have hn1 : (S.card : ℝ) - 1 ≠ 0 := by linarith
  have hn3 : (S.card : ℝ) - 3 ≠ 0 := by linarith
  have hpos_bound : 0 ≤ 2 / (((S.card : ℝ) - 1) ^ 2 * ((S.card : ℝ) - 3)) := by
    have h1 : 0 < (S.card : ℝ) - 1 := by linarith
    have h3 : 0 < (S.card : ℝ) - 3 := by linarith
    positivity
  rw [ProbabilityTheory.covariance_eq_sub (memLp_pairIndicator S heven e)
    (memLp_pairIndicator S heven f), integral_pairIndicator_mul,
    integral_pairIndicator heven he, integral_pairIndicator heven hf]
  by_cases hdisj : Disjoint e f
  · rw [uniformPairPartitionMeasure_real_mem_pair heven he hf hdisj]
    refine le_of_eq ?_
    field_simp
    ring
  · rw [uniformPairPartitionMeasure_real_mem_pair_of_not_disjoint hne hdisj]
    have hnonpos : 0 - 1 / ((S.card : ℝ) - 1) * (1 / ((S.card : ℝ) - 1)) ≤ 0 := by
      have hsq : 0 ≤ (1 / ((S.card : ℝ) - 1)) * (1 / ((S.card : ℝ) - 1)) := mul_self_nonneg _
      linarith
    exact hnonpos.trans hpos_bound

private lemma two_mul_card_pairFinset_le {α : Type*} (S : Finset α) :
    2 * #(pairFinset S) ≤ S.card * (S.card - 1) := by
  rw [card_pairFinset, Nat.choose_two_right, mul_comm]
  exact Nat.div_mul_le_self (S.card * (S.card - 1)) 2

private lemma four_mul_card_le_of_two_mul_le {α : Type*} {S : Finset α} {F : Finset (Finset α)}
    (hcard : 4 ≤ S.card) (hsmall : 2 * F.card ≤ #(pairFinset S)) :
    (F.card : ℝ) ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) / 4 := by
  have hnat : 4 * F.card ≤ S.card * (S.card - 1) := by
    have h2 := two_mul_card_pairFinset_le S
    omega
  have hreal : (4 : ℝ) * (F.card : ℝ) ≤ ((S.card * (S.card - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
  rw [Nat.cast_mul, hsub] at hreal
  linarith

private lemma variance_card_inter_le_of_two_mul_le {α : Type*} [DecidableEq α] {S : Finset α}
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (hcard : 4 ≤ S.card) (heven : Even S.card) {F : Finset (Finset α)}
    (hF : F ⊆ pairFinset S) (hsmall : 2 * F.card ≤ #(pairFinset S)) :
    Var[fun X ↦ ((F ∩ X).card : ℝ); uniformPairPartitionMeasure S] ≤ S.card := by
  have _ := isProbabilityMeasure_uniformPairPartitionMeasure heven
  have h4 : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard
  have hn1 : 0 < (S.card : ℝ) - 1 := by linarith
  have hn3 : 0 < (S.card : ℝ) - 3 := by linarith
  -- Step 1: Expand variance as the sum of indicator covariances.
  have hfun : (fun X ↦ ((F ∩ X).card : ℝ)) = fun X ↦ ∑ e ∈ F, pairIndicator e X :=
    funext fun X ↦ card_inter_eq_sum_pairIndicator F X
  rw [hfun, ProbabilityTheory.variance_fun_sum' (fun e _ ↦ memLp_pairIndicator S heven e)]
  set n : ℝ := (S.card : ℝ)
  set B : ℝ := 2 / ((n - 1) ^ 2 * (n - 3))
  have hB_nonneg : 0 ≤ B := by positivity
  -- Step 2: Bound each row sum using the diagonal and off-diagonal covariance bounds.
  have hrow : ∀ e ∈ F,
      ∑ f ∈ F, cov[pairIndicator e, pairIndicator f; uniformPairPartitionMeasure S] ≤
        1 / (n - 1) + (F.card : ℝ) * B := by
    intro e he
    rw [← Finset.add_sum_erase F _ he]
    have hdiag := cov_pairIndicator_diag_le heven (hF he)
    have hoff :
        ∑ f ∈ F.erase e, cov[pairIndicator e, pairIndicator f; uniformPairPartitionMeasure S] ≤
          ((F.erase e).card : ℝ) * B := by
      calc ∑ f ∈ F.erase e, cov[pairIndicator e, pairIndicator f; uniformPairPartitionMeasure S]
          ≤ ∑ _f ∈ F.erase e, B := by
            refine Finset.sum_le_sum fun f hf ↦ ?_
            have hne : e ≠ f := (Finset.mem_erase.mp hf).1.symm
            exact cov_pairIndicator_offdiag_le hcard heven (hF he)
              (hF (Finset.mem_of_mem_erase hf)) hne
        _ = ((F.erase e).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_erase : ((F.erase e).card : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast Finset.card_erase_le
    have hmul_le : ((F.erase e).card : ℝ) * B ≤ (F.card : ℝ) * B :=
      mul_le_mul_of_nonneg_right hcard_erase hB_nonneg
    linarith
  have hsum_le :
      ∑ e ∈ F, ∑ f ∈ F, cov[pairIndicator e, pairIndicator f; uniformPairPartitionMeasure S] ≤
        (F.card : ℝ) * (1 / (n - 1)) + (F.card : ℝ) ^ 2 * B := by
    calc ∑ e ∈ F, ∑ f ∈ F, cov[pairIndicator e, pairIndicator f; uniformPairPartitionMeasure S]
        ≤ ∑ _e ∈ F, (1 / (n - 1) + (F.card : ℝ) * B) := Finset.sum_le_sum hrow
      _ = (F.card : ℝ) * (1 / (n - 1) + (F.card : ℝ) * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (F.card : ℝ) * (1 / (n - 1)) + (F.card : ℝ) ^ 2 * B := by ring
  -- Step 3: Substitute `F.card ≤ n * (n - 1) / 4` and simplify to `n`.
  have hF_le := four_mul_card_le_of_two_mul_le hcard hsmall
  have hF_nonneg : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
  have h1_le : (F.card : ℝ) * (1 / (n - 1)) ≤ n / 4 := by
    have hinv_nn : 0 ≤ 1 / (n - 1) := by positivity
    calc (F.card : ℝ) * (1 / (n - 1))
        ≤ (n * (n - 1) / 4) * (1 / (n - 1)) := mul_le_mul_of_nonneg_right hF_le hinv_nn
      _ = n / 4 := by
          have hn1_ne : n - 1 ≠ 0 := hn1.ne'
          field_simp
  have h2_le : (F.card : ℝ) ^ 2 * B ≤ n ^ 2 / (8 * (n - 3)) := by
    have hsq_le : (F.card : ℝ) ^ 2 ≤ (n * (n - 1) / 4) ^ 2 :=
      pow_le_pow_left₀ hF_nonneg hF_le 2
    calc (F.card : ℝ) ^ 2 * B
        ≤ (n * (n - 1) / 4) ^ 2 * B := mul_le_mul_of_nonneg_right hsq_le hB_nonneg
      _ = n ^ 2 / (8 * (n - 3)) := by
          dsimp only [B]
          have hn1_ne : n - 1 ≠ 0 := hn1.ne'
          have hn3_ne : n - 3 ≠ 0 := hn3.ne'
          field_simp
          ring
  have hfinal : n / 4 + n ^ 2 / (8 * (n - 3)) ≤ n := by
    rw [← sub_nonneg]
    have hident : n - (n / 4 + n ^ 2 / (8 * (n - 3))) =
        n * (5 * n - 18) / (8 * (n - 3)) := by
      have hn3_ne : n - 3 ≠ 0 := hn3.ne'
      field_simp
      ring
    rw [hident]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

/-- **Linear variance bound**: for `4 ≤ S.card`, `Even S.card`, and `F ⊆ pairFinset S`,
the variance of `(F ∩ X).card` under `uniformPairPartitionMeasure S` is at most `S.card`. -/
theorem variance_card_inter_uniformPairPartitionMeasure_le {α : Type*} [DecidableEq α]
    {S : Finset α} [MeasurableSpace (Finset (Finset α))]
    [MeasurableSingletonClass (Finset (Finset α))]
    (hcard : 4 ≤ S.card) (heven : Even S.card) {F : Finset (Finset α)}
    (hF : F ⊆ pairFinset S) :
    Var[fun X ↦ ((F ∩ X).card : ℝ); uniformPairPartitionMeasure S] ≤ S.card := by
  by_cases hsmall : 2 * F.card ≤ #(pairFinset S)
  · exact variance_card_inter_le_of_two_mul_le hcard heven hF hsmall
  · let F' : Finset (Finset α) := pairFinset S \ F
    have hF' : F' ⊆ pairFinset S := Finset.sdiff_subset
    have hsmall' : 2 * F'.card ≤ #(pairFinset S) := by
      have hcard_sdiff : F'.card = #(pairFinset S) - F.card :=
        Finset.card_sdiff_of_subset hF
      have hF_le : F.card ≤ #(pairFinset S) := Finset.card_le_card hF
      omega
    have hae_eq : (fun X ↦ ((F ∩ X).card : ℝ)) =ᵐ[uniformPairPartitionMeasure S]
        fun X ↦ ((S.card / 2 : ℕ) : ℝ) - ((F' ∩ X).card : ℝ) := by
      filter_upwards [ae_mem_pairPartitionFinset S] with X hX
      have hsum : (F ∩ X).card + (F' ∩ X).card = S.card / 2 :=
        card_inter_add_card_sdiff_inter hX hF
      have hreal : ((F ∩ X).card : ℝ) + ((F' ∩ X).card : ℝ) = ((S.card / 2 : ℕ) : ℝ) := by
        exact_mod_cast hsum
      linarith
    have _ := isProbabilityMeasure_uniformPairPartitionMeasure heven
    have haes : AEStronglyMeasurable (fun X ↦ ((F' ∩ X).card : ℝ))
        (uniformPairPartitionMeasure S) :=
      aestronglyMeasurable_uniformPairPartitionMeasure S _
    rw [ProbabilityTheory.variance_congr hae_eq,
      ProbabilityTheory.variance_const_sub haes ((S.card / 2 : ℕ) : ℝ)]
    exact variance_card_inter_le_of_two_mul_le hcard heven hF' hsmall'

end ExpectationAndVariance

section ChebyshevConcentration

/-- **Chebyshev deviation bound**: for `4 ≤ S.card`, `Even S.card`, `F ⊆ pairFinset S`, and
`0 < lam`, the deviation probability
`ℙ(|(F ∩ X).card - F.card / (S.card - 1)| ≥ lam)` under `uniformPairPartitionMeasure S` is at
most `S.card / lam ^ 2`. -/
theorem chebyshev_pairPartition {α : Type*} [DecidableEq α] {S : Finset α}
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (hcard : 4 ≤ S.card) (heven : Even S.card) {F : Finset (Finset α)} (hF : F ⊆ pairFinset S)
    {lam : ℝ} (hlam : 0 < lam) :
    (uniformPairPartitionMeasure S).real
        {X | lam ≤ |((F ∩ X).card : ℝ) - (F.card : ℝ) / ((S.card : ℝ) - 1)|} ≤
      (S.card : ℝ) / lam ^ 2 := by
  have _ := isProbabilityMeasure_uniformPairPartitionMeasure heven
  let Z : Finset (Finset α) → ℝ := fun X ↦ ((F ∩ X).card : ℝ)
  have hZ_memLp : MemLp Z 2 (uniformPairPartitionMeasure S) :=
    memLp_two_of_bound_uniformPairPartitionMeasure S heven (F.card : ℝ) fun X ↦ by
      have hle : (F ∩ X).card ≤ F.card := Finset.card_le_card Finset.inter_subset_left
      have hreal : ((F ∩ X).card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hle
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact hreal
  have hmean : (uniformPairPartitionMeasure S)[Z] = (F.card : ℝ) / ((S.card : ℝ) - 1) :=
    integral_card_inter_uniformPairPartitionMeasure (by omega) heven hF
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hZ_memLp hlam
  rw [hmean] at hcheb
  have hreal_cheb : (uniformPairPartitionMeasure S).real
        {X | lam ≤ |Z X - (F.card : ℝ) / ((S.card : ℝ) - 1)|} ≤
      Var[Z; uniformPairPartitionMeasure S] / lam ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (variance_nonneg Z _) (sq_nonneg lam)) hcheb
  have hvar := variance_card_inter_uniformPairPartitionMeasure_le hcard heven hF
  exact hreal_cheb.trans (div_le_div_of_nonneg_right hvar (sq_nonneg lam))

/-- **Complementary Chebyshev concentration bound**: for `4 ≤ S.card`, `Even S.card`,
`F ⊆ pairFinset S`, and `0 < lam`, the probability that `X ∈ pairPartitionFinset S` and
`(F ∩ X).card` lies within `lam` of `F.card / (S.card - 1)` is at least
`1 - S.card / lam ^ 2`. -/
theorem chebyshev_pairPartition_compl {α : Type*} [DecidableEq α] {S : Finset α}
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (hcard : 4 ≤ S.card) (heven : Even S.card) {F : Finset (Finset α)} (hF : F ⊆ pairFinset S)
    {lam : ℝ} (hlam : 0 < lam) :
    1 - (S.card : ℝ) / lam ^ 2 ≤
      (uniformPairPartitionMeasure S).real
        {X | X ∈ pairPartitionFinset S ∧
          (F.card : ℝ) / ((S.card : ℝ) - 1) - lam ≤ ((F ∩ X).card : ℝ) ∧
          ((F ∩ X).card : ℝ) ≤ (F.card : ℝ) / ((S.card : ℝ) - 1) + lam} := by
  classical
  have _ := isProbabilityMeasure_uniformPairPartitionMeasure heven
  let m : ℝ := (F.card : ℝ) / ((S.card : ℝ) - 1)
  let G : Finset (Finset (Finset α)) :=
    (pairPartitionFinset S).filter fun X ↦ m - lam ≤ ((F ∩ X).card : ℝ) ∧
      ((F ∩ X).card : ℝ) ≤ m + lam
  have hG_coe : (G : Set (Finset (Finset α))) =
      {X | X ∈ pairPartitionFinset S ∧ m - lam ≤ ((F ∩ X).card : ℝ) ∧
        ((F ∩ X).card : ℝ) ≤ m + lam} := by
    ext X
    simp [G]
  have hcompl_sub :
      (pairPartitionFinset S : Set (Finset (Finset α))) ∩ (G : Set (Finset (Finset α)))ᶜ ⊆
        {X | lam ≤ |((F ∩ X).card : ℝ) - m|} := by
    intro X hX
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_compl_iff, G, Finset.mem_filter,
      not_and, Set.mem_ofPred_eq] at hX ⊢
    have hnot : ¬ (m - lam ≤ ((F ∩ X).card : ℝ) ∧ ((F ∩ X).card : ℝ) ≤ m + lam) :=
      fun h ↦ hX.2 hX.1 h.1 h.2
    have hlt : ((F ∩ X).card : ℝ) < m - lam ∨ m + lam < ((F ∩ X).card : ℝ) := by
      by_cases h1 : m - lam ≤ ((F ∩ X).card : ℝ)
      · exact Or.inr (lt_of_not_ge fun h2 ↦ hnot ⟨h1, h2⟩)
      · exact Or.inl (lt_of_not_ge h1)
    rcases hlt with h1 | h2
    · rw [abs_of_neg (by linarith)]
      linarith
    · rw [abs_of_pos (by linarith)]
      linarith
  have hcompl_meas : (uniformPairPartitionMeasure S).real (G : Set (Finset (Finset α)))ᶜ ≤
      (S.card : ℝ) / lam ^ 2 := by
    have heq : (uniformPairPartitionMeasure S) (G : Set (Finset (Finset α)))ᶜ =
        (uniformPairPartitionMeasure S)
          ((pairPartitionFinset S : Set (Finset (Finset α))) ∩
            (G : Set (Finset (Finset α)))ᶜ) := by
      rw [uniformPairPartitionMeasure_def,
        uniformOn_inter_self (pairPartitionFinset S).finite_toSet]
    rw [measureReal_def, heq, ← measureReal_def]
    exact (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans
      (chebyshev_pairPartition hcard heven hF hlam)
  rw [← hG_coe]
  have hprob : (uniformPairPartitionMeasure S).real (G : Set (Finset (Finset α)))ᶜ =
      1 - (uniformPairPartitionMeasure S).real (G : Set (Finset (Finset α))) :=
    probReal_compl_eq_one_sub G.measurableSet
  linarith

end ChebyshevConcentration

end ProbabilityTheory
