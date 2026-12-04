/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.FerniqueIntegral
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Bednorz Conditional Entropy Bounds, Minimax Duality, and Gaussian Lower Bounds

Develops Bednorz's conditional-entropy multiscale partition bounds, Hahn–Banach minimax duality
on normalized finite metric spaces, isometric Hilbert realization of centered Gaussian processes,
improved Sudakov minoration on separated ball families, Talagrand's majorizing measure lower
bound for general `IsGaussianProcess`, and concrete two-point / `Fin 2` witnesses.

## Main declarations

* **Bednorz partitions, conditional entropy & minimax**: `IsIncreasingMetricPartitionSeq`,
  `partitionCondEntropy`, `partitionCondCrossEntropy`,
  `ofReal_partitionCondEntropy_le_partitionCondCrossEntropy`,
  `ferniqueIntegral_le_tsum_partition_ratio`, `bednorzFunctional_le_tsum_partition_ratio`,
  `bednorzFunctional_self_le_tsum_condEntropy`,
  `iInf_iSup_ferniqueIntegral_le_two_mul_iSup_bednorzFunctional_self`.
* **Gaussian Hilbert realization, ball Sudakov & Talagrand lower bound**:
  `exists_isometric_inner_stdGaussian_of_isGaussianProcess`, `sudakovBallConst1`,
  `sudakovBallConst2`, `sudakov_minoration_balls_isGaussianProcess`, `ferniqueGaussianLowerConst`,
  `iInf_iSup_ferniqueIntegral_le_const_mul_integral_sup'_of_isGaussianProcess`.
* **Witnesses**: `ferniqueIntegral_uniform_two_point`, `ferniqueIntegral_dirac_two_point_eq_top`,
  `exists_fin_two_ferniqueIntegral_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Set Filter
open scoped BigOperators ENNReal MatrixOrder NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Bednorz Partition Bounds, Conditional Entropy, and Minimax Duality -/

section BednorzPartitions

/-- Nested sequence of partitions `(A_k)_{k ≥ 0}` of a pseudometric space `T` starting from
`A 0 = {Set.univ}` into nonempty pairwise-disjoint cells covering `T`, with `diam S ≤ (r ^ k)⁻¹`
for `k ≥ 1`. -/
structure IsIncreasingMetricPartitionSeq {T : Type*} [PseudoMetricSpace T] (r : ℝ)
    (A : ℕ → Finset (Set T)) : Prop where
  /-- Scale `0` consists of `Set.univ`. -/
  zero_eq : A 0 = {Set.univ}
  /-- Every cell at every scale is nonempty. -/
  nonempty_of_mem : ∀ k, ∀ S ∈ A k, S.Nonempty
  /-- Cells at the same scale are pairwise disjoint. -/
  pairwiseDisjoint : ∀ k, (A k : Set (Set T)).PairwiseDisjoint id
  /-- Cells at each scale cover `Set.univ`. -/
  biUnion_eq : ∀ k, (⋃ S ∈ A k, S) = Set.univ
  /-- Refinement: every cell of `A (k + 1)` lies in some cell of `A k`. -/
  nested : ∀ k, ∀ S ∈ A (k + 1), ∃ B ∈ A k, S ⊆ B
  /-- Metric diameter bound `diam S ≤ (r ^ k)⁻¹` for `k ≥ 1`. -/
  diam_le : ∀ k, 1 ≤ k → ∀ S ∈ A k, Metric.diam S ≤ (r ^ k)⁻¹

/-- Characterization of `IsIncreasingMetricPartitionSeq` as a conjunction of its six fields. -/
theorem isIncreasingMetricPartitionSeq_iff {T : Type*} [PseudoMetricSpace T] (r : ℝ)
    (A : ℕ → Finset (Set T)) :
    IsIncreasingMetricPartitionSeq r A ↔
      A 0 = {Set.univ} ∧ (∀ k, ∀ S ∈ A k, S.Nonempty) ∧
      (∀ k, (A k : Set (Set T)).PairwiseDisjoint id) ∧ (∀ k, (⋃ S ∈ A k, S) = Set.univ) ∧
      (∀ k, ∀ S ∈ A (k + 1), ∃ B ∈ A k, S ⊆ B) ∧
      (∀ k, 1 ≤ k → ∀ S ∈ A k, Metric.diam S ≤ (r ^ k)⁻¹) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨a, b, c, d, e, f⟩ ↦ ⟨a, b, c, d, e, f⟩⟩

namespace IsIncreasingMetricPartitionSeq
variable {T : Type*} [PseudoMetricSpace T] {r : ℝ} {A : ℕ → Finset (Set T)}

theorem existsUnique_mem (hA : IsIncreasingMetricPartitionSeq r A) (k : ℕ) (t : T) :
    ∃! S, S ∈ A k ∧ t ∈ S := by
  obtain ⟨S, hS, htS⟩ := Set.mem_iUnion₂.mp ((hA.biUnion_eq k).symm ▸ Set.mem_univ t)
  exact ⟨S, ⟨hS, htS⟩, fun S' ⟨hS', htS'⟩ ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hA.pairwiseDisjoint k hS' hS hne) htS' htS⟩

theorem cellOf_eq_of_mem (hA : IsIncreasingMetricPartitionSeq r A) {k : ℕ} {S : Set T}
    (hS : S ∈ A k) {t : T} (ht : t ∈ S) : cellOf A k t = S := by
  ext y; rw [mem_cellOf]
  exact ⟨fun ⟨S', hS', htS', hyS'⟩ ↦ by_cases (fun heq : S' = S ↦ heq ▸ hyS')
    fun hne ↦ (Set.disjoint_left.mp (hA.pairwiseDisjoint k hS' hS hne) htS' ht).elim,
    fun hy ↦ ⟨S, hS, ht, hy⟩⟩

theorem cellOf_mem (hA : IsIncreasingMetricPartitionSeq r A) (k : ℕ) (t : T) :
    cellOf A k t ∈ A k := by
  obtain ⟨S, ⟨hS, ht⟩, _⟩ := hA.existsUnique_mem k t; rwa [hA.cellOf_eq_of_mem hS ht]

theorem mem_cellOf_self (hA : IsIncreasingMetricPartitionSeq r A) (k : ℕ) (t : T) :
    t ∈ cellOf A k t := by
  obtain ⟨S, ⟨hS, ht⟩, _⟩ := hA.existsUnique_mem k t; rwa [hA.cellOf_eq_of_mem hS ht]

theorem cellOf_zero (hA : IsIncreasingMetricPartitionSeq r A) (t : T) :
    cellOf A 0 t = Set.univ :=
  hA.cellOf_eq_of_mem (hA.zero_eq ▸ Finset.mem_singleton_self _) trivial

theorem cellOf_succ_subset (hA : IsIncreasingMetricPartitionSeq r A) (k : ℕ) (t : T) :
    cellOf A (k + 1) t ⊆ cellOf A k t := by
  obtain ⟨B, hB, hsub⟩ := hA.nested k (cellOf A (k + 1) t) (hA.cellOf_mem (k + 1) t)
  rwa [hA.cellOf_eq_of_mem hB (hsub (hA.mem_cellOf_self (k + 1) t))]

theorem diam_cellOf_le (hA : IsIncreasingMetricPartitionSeq r A) {k : ℕ} (hk : 1 ≤ k) (t : T) :
    Metric.diam (cellOf A k t) ≤ (r ^ k)⁻¹ := hA.diam_le k hk _ (hA.cellOf_mem k t)

end IsIncreasingMetricPartitionSeq

section CondEntropy
variable {T : Type*} [MeasurableSpace T]

/-- Base-2 conditional Shannon entropy of a finite family `calA` given `B` under `μ`. -/
def partitionCondEntropy (μ : Measure T) (calA : Finset (Set T)) (B : Set T) : ℝ :=
  if μ B = 0 then 0
  else ∑ S ∈ calA, (μ.real (S ∩ B) / μ.real B) * Real.logb 2 (μ.real B / μ.real (S ∩ B))

lemma partitionCondEntropy_def (μ : Measure T) (calA : Finset (Set T)) (B : Set T) :
    partitionCondEntropy μ calA B = if μ B = 0 then 0
      else ∑ S ∈ calA, (μ.real (S ∩ B) / μ.real B) * Real.logb 2 (μ.real B / μ.real (S ∩ B)) := rfl

@[simp]
theorem partitionCondEntropy_of_measure_eq_zero {μ : Measure T} (calA : Finset (Set T)) {B : Set T}
    (hB : μ B = 0) : partitionCondEntropy μ calA B = 0 := by
  simp [partitionCondEntropy_def, hB]

@[simp]
theorem partitionCondEntropy_empty (μ : Measure T) (B : Set T) :
    partitionCondEntropy μ ∅ B = 0 := by
  simp [partitionCondEntropy_def]

/-- Nonnegativity of `partitionCondEntropy` for any measure `μ`. -/
theorem partitionCondEntropy_nonneg (μ : Measure T) (calA : Finset (Set T)) (B : Set T) :
    0 ≤ partitionCondEntropy μ calA B := by
  rw [partitionCondEntropy_def]; split_ifs with hB0; · exact le_rfl
  by_cases hBtop : μ B = ⊤; · simp [Measure.real, hBtop]
  refine Finset.sum_nonneg fun S _ ↦ ?_
  by_cases hS0 : μ (S ∩ B) = 0; · simp [Measure.real, hS0]
  have hStop : μ (S ∩ B) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hBtop)).ne
  have hSp : 0 < μ.real (S ∩ B) := ENNReal.toReal_pos hS0 hStop
  have hle : μ.real (S ∩ B) ≤ μ.real B :=
    ENNReal.toReal_mono hBtop (measure_mono Set.inter_subset_right)
  exact mul_nonneg (div_nonneg hSp.le (hSp.trans_le hle).le)
    (Real.logb_nonneg one_lt_two ((one_le_div hSp).mpr hle))

/-- Extended-real base-2 conditional cross-entropy of `calA` given `B` between `μ` and `ν`. -/
def partitionCondCrossEntropy (μ ν : Measure T) (calA : Finset (Set T)) (B : Set T) : ℝ≥0∞ :=
  if μ B = 0 then 0 else ∑ S ∈ calA, if μ (S ∩ B) = 0 then 0 else if ν (S ∩ B) = 0 then ⊤
    else ENNReal.ofReal ((μ.real (S ∩ B) / μ.real B) * Real.logb 2 (ν.real B / ν.real (S ∩ B)))

lemma partitionCondCrossEntropy_def (μ ν : Measure T) (calA : Finset (Set T)) (B : Set T) :
    partitionCondCrossEntropy μ ν calA B = if μ B = 0 then 0 else ∑ S ∈ calA,
      if μ (S ∩ B) = 0 then 0 else if ν (S ∩ B) = 0 then ⊤
      else ENNReal.ofReal ((μ.real (S ∩ B) / μ.real B) *
        Real.logb 2 (ν.real B / ν.real (S ∩ B))) := rfl

@[simp]
theorem partitionCondCrossEntropy_of_measure_eq_zero {μ ν : Measure T} (calA : Finset (Set T))
    {B : Set T} (hB : μ B = 0) : partitionCondCrossEntropy μ ν calA B = 0 := by
  simp [partitionCondCrossEntropy_def, hB]

@[simp]
theorem partitionCondCrossEntropy_empty (μ ν : Measure T) (B : Set T) :
    partitionCondCrossEntropy μ ν ∅ B = 0 := by
  simp [partitionCondCrossEntropy_def]

/-- **Gibbs' inequality** for conditional entropy and cross-entropy on a measurable partition. -/
theorem ofReal_partitionCondEntropy_le_partitionCondCrossEntropy {μ ν : Measure T}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {calA : Finset (Set T)} {B : Set T}
    (hdisj : (calA : Set (Set T)).PairwiseDisjoint id) (hcov : (⋃ S ∈ calA, S) = Set.univ)
    (hmeas : ∀ S ∈ calA, MeasurableSet S) (hB : MeasurableSet B) :
    ENNReal.ofReal (partitionCondEntropy μ calA B) ≤ partitionCondCrossEntropy μ ν calA B := by
  classical
  rw [partitionCondEntropy_def, partitionCondCrossEntropy_def]; split_ifs with hB0; · simp
  by_cases hex_top : ∃ S ∈ calA, μ (S ∩ B) ≠ 0 ∧ ν (S ∩ B) = 0
  · obtain ⟨S, hS, hμS, hνS⟩ := hex_top
    exact le_top.trans_eq (eq_top_iff.mpr ((by simp [hμS, hνS] : (⊤ : ℝ≥0∞) ≤ _).trans
      (Finset.single_le_sum (fun _ _ ↦ bot_le) hS))).symm
  push Not at hex_top
  have hB_union : (⋃ S ∈ calA, S ∩ B) = B := by rw [← Set.iUnion₂_inter, hcov, Set.univ_inter]
  have hdisj_B : (calA : Set (Set T)).PairwiseDisjoint (fun S ↦ S ∩ B) :=
    fun _ h₁ _ h₂ hne ↦ (hdisj h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hμB_pos : 0 < μ.real B := ENNReal.toReal_pos hB0 (measure_ne_top μ B)
  have hνB0 : ν B ≠ 0 := fun hν0 ↦ hB0 <| hB_union ▸
    (measure_biUnion_null_iff calA.countable_toSet).mpr fun S hS ↦
      by_contra fun hμS ↦ hex_top S hS hμS (measure_mono_null Set.inter_subset_right hν0)
  have hνB_pos : 0 < ν.real B := ENNReal.toReal_pos hνB0 (measure_ne_top ν B)
  let calA' : Finset (Set T) := calA.filter fun S ↦ μ (S ∩ B) ≠ 0
  have hrhs : (∑ S ∈ calA, if μ (S ∩ B) = 0 then (0 : ℝ≥0∞) else if ν (S ∩ B) = 0 then ⊤
        else ENNReal.ofReal ((μ.real (S ∩ B) / μ.real B) *
          Real.logb 2 (ν.real B / ν.real (S ∩ B)))) =
      ENNReal.ofReal (∑ S ∈ calA', (μ.real (S ∩ B) / μ.real B) *
        Real.logb 2 (ν.real B / ν.real (S ∩ B))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun S hS ↦ by
      have hνSp := ENNReal.toReal_pos (hex_top S (Finset.mem_filter.mp hS).1
        (Finset.mem_filter.mp hS).2) (measure_ne_top ν _)
      exact mul_nonneg (div_nonneg measureReal_nonneg hμB_pos.le) (Real.logb_nonneg one_lt_two
        ((one_le_div hνSp).mpr (measureReal_mono Set.inter_subset_right))), Finset.sum_filter]
    exact Finset.sum_congr rfl fun S hS ↦ by
      by_cases hμS : μ (S ∩ B) = 0 <;> simp [hμS, hex_top S hS]
  have hlhs : ∑ S ∈ calA, (μ.real (S ∩ B) / μ.real B) * Real.logb 2 (μ.real B / μ.real (S ∩ B)) =
      ∑ S ∈ calA', (μ.real (S ∩ B) / μ.real B) * Real.logb 2 (μ.real B / μ.real (S ∩ B)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ ↦ by
      by_cases hμS : μ (S ∩ B) = 0 <;> simp [Measure.real, hμS]
  rw [hrhs, hlhs]; refine ENNReal.ofReal_le_ofReal ?_
  have hp_sum : ∑ S ∈ calA', μ.real (S ∩ B) / μ.real B = 1 := by
    rw [← Finset.sum_div, show ∑ S ∈ calA', μ.real (S ∩ B) = ∑ S ∈ calA, μ.real (S ∩ B) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ ↦ by
        by_cases h : μ (S ∩ B) = 0 <;> simp [Measure.real, h],
      ← measureReal_biUnion_finset hdisj_B (fun S hS ↦ (hmeas S hS).inter hB), hB_union,
      div_self hμB_pos.ne']
  have hq_sum : ∑ S ∈ calA', ν.real (S ∩ B) / ν.real B ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
      positivity).trans_eq (by rw [← Finset.sum_div, ← measureReal_biUnion_finset hdisj_B
        (fun S hS ↦ (hmeas S hS).inter hB), hB_union, div_self hνB_pos.ne'])
  suffices ∑ S ∈ calA', (μ.real (S ∩ B) / μ.real B) * Real.log (μ.real B / μ.real (S ∩ B)) ≤
      ∑ S ∈ calA', (μ.real (S ∩ B) / μ.real B) * Real.log (ν.real B / ν.real (S ∩ B)) by
    simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right this (Real.log_nonneg one_le_two)
  have hdiff : ∑ S ∈ calA', ((μ.real (S ∩ B) / μ.real B) * Real.log (μ.real B / μ.real (S ∩ B)) -
        (μ.real (S ∩ B) / μ.real B) * Real.log (ν.real B / ν.real (S ∩ B))) ≤
      ∑ S ∈ calA', (ν.real (S ∩ B) / ν.real B - μ.real (S ∩ B) / μ.real B) :=
    Finset.sum_le_sum fun S hS ↦ by
      have hμS := (Finset.mem_filter.mp hS).2
      have hνS := hex_top S (Finset.mem_filter.mp hS).1 hμS
      set p := μ.real (S ∩ B) / μ.real B; set q := ν.real (S ∩ B) / ν.real B
      have hp_pos : 0 < p := div_pos (ENNReal.toReal_pos hμS (measure_ne_top μ _)) hμB_pos
      have hq_pos : 0 < q := div_pos (ENNReal.toReal_pos hνS (measure_ne_top ν _)) hνB_pos
      rw [show μ.real B / μ.real (S ∩ B) = p⁻¹ from (inv_div _ _).symm,
        show ν.real B / ν.real (S ∩ B) = q⁻¹ from (inv_div _ _).symm,
        Real.log_inv, Real.log_inv, ← mul_sub, sub_neg_eq_add, add_comm (-Real.log p),
        ← sub_eq_add_neg, ← Real.log_div hq_pos.ne' hp_pos.ne']
      exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos))
        hp_pos.le).trans_eq (by rw [mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one])
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hdiff; linarith

end CondEntropy

section NormalizedFiniteMetric

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]⟩

private lemma geom_telescoping_partial_sum {r : ℝ} (hr : 1 < r) {a d : ℕ → ℝ}
    (ha0 : a 0 = 0) (ha_nn : ∀ k, 0 ≤ a k) (hstep : ∀ k, a (k + 1) ≤ a k + d k) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 - r⁻¹) * (r ^ k)⁻¹ * a (k + 1) ≤
      ∑ k ∈ Finset.range N, (r ^ k)⁻¹ * d k := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  suffices ∑ k ∈ Finset.range N, (1 - r⁻¹) * (r ^ k)⁻¹ * a (k + 1) + (r ^ N)⁻¹ * a N ≤
      ∑ k ∈ Finset.range N, (r ^ k)⁻¹ * d k by
    linarith [mul_nonneg (inv_nonneg.mpr (pow_nonneg hr_pos.le N)) (ha_nn N)]
  induction N with
  | zero => simp [ha0]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hcomb : (1 - r⁻¹) * (r ^ m)⁻¹ * a (m + 1) + (r ^ (m + 1))⁻¹ * a (m + 1) =
        (r ^ m)⁻¹ * a (m + 1) := by rw [← add_mul, pow_succ, mul_inv]; ring
    have hle : (r ^ m)⁻¹ * a (m + 1) ≤ (r ^ m)⁻¹ * a m + (r ^ m)⁻¹ * d m := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hstep m) (by positivity)
    linarith

variable {T : Type*} [Finite T] [MetricSpace T] [MeasurableSpace T]

/-- Multiscale partition ratio upper bound on `ferniqueIntegral μ t` when `diam(T) = 1` and
`A` is an `IsIncreasingMetricPartitionSeq r A` (`r > 1`). -/
theorem ferniqueIntegral_le_tsum_partition_ratio {r : ℝ} {A : ℕ → Finset (Set T)}
    (hD : Metric.diam (Set.univ : Set T) = 1) (hr : 1 < r)
    (hA : IsIncreasingMetricPartitionSeq r A) (μ : Measure T) [IsProbabilityMeasure μ] (t : T) :
    ferniqueIntegral μ t ≤ ∑' k : ℕ, ENNReal.ofReal ((r ^ k)⁻¹) *
      (if μ (cellOf A (k + 1) t) = 0 then ⊤
       else ENNReal.ofReal √(Real.logb 2
         (μ.real (cellOf A k t) / μ.real (cellOf A (k + 1) t)))) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  by_cases hex0 : ∃ k : ℕ, μ (cellOf A (k + 1) t) = 0
  · obtain ⟨k, hk0⟩ := hex0
    refine le_top.trans_eq (eq_top_iff.mpr ?_).symm
    refine le_trans ?_ (le_tsum (fun m : ℕ ↦ ENNReal.ofReal ((r ^ m)⁻¹) *
      (if μ (cellOf A (m + 1) t) = 0 then ⊤ else ENNReal.ofReal √(Real.logb 2
        (μ.real (cellOf A m t) / μ.real (cellOf A (m + 1) t))))) k)
    simp [hk0, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < (r ^ k)⁻¹)).ne']
  push Not at hex0
  have hcell_ne0 : ∀ k : ℕ, μ (cellOf A k t) ≠ 0 := fun k ↦ by
    rcases k with _ | m; · rw [hA.cellOf_zero t, measure_univ]; exact one_ne_zero
    · exact hex0 m
  have hcov : Set.Ioc (0 : ℝ) 1 ⊆ ⋃ k : ℕ, Set.Ioc ((r ^ (k + 1))⁻¹) ((r ^ k)⁻¹) := by
    have hK : ∀ K : ℕ, Set.Ioc ((r ^ K)⁻¹) 1 ⊆
        ⋃ k : ℕ, Set.Ioc ((r ^ (k + 1))⁻¹) ((r ^ k)⁻¹) := fun K ↦ by
      induction K with
      | zero => simp
      | succ m ih =>
        intro ε hε; by_cases hgt : (r ^ m)⁻¹ < ε; · exact ih ⟨hgt, hε.2⟩
        exact Set.mem_iUnion.mpr ⟨m, hε.1, not_lt.mp hgt⟩
    intro ε hε; obtain ⟨K, hK_gt⟩ := pow_unbounded_of_one_lt (1 / ε) hr
    exact hK K ⟨(inv_lt_comm₀ (pow_pos hr_pos K) hε.1).mpr (one_div ε ▸ hK_gt), hε.2⟩
  let a : ℕ → ℝ := fun m ↦ √(Real.logb 2 (1 / μ.real (cellOf A m t)))
  let d : ℕ → ℝ := fun k ↦ √(Real.logb 2 (μ.real (cellOf A k t) / μ.real (cellOf A (k + 1) t)))
  have ha0 : a 0 = 0 := by dsimp only [a]; rw [hA.cellOf_zero t]; simp
  have hstep : ∀ k, a (k + 1) ≤ a k + d k := fun k ↦ by
    have hp0 : 0 < μ.real (cellOf A k t) := ENNReal.toReal_pos (hcell_ne0 k) (measure_ne_top μ _)
    have hp1 : 0 < μ.real (cellOf A (k + 1) t) :=
      ENNReal.toReal_pos (hcell_ne0 (k + 1)) (measure_ne_top μ _)
    have hprod : 1 / μ.real (cellOf A (k + 1) t) =
        (1 / μ.real (cellOf A k t)) * (μ.real (cellOf A k t) / μ.real (cellOf A (k + 1) t)) := by
      field_simp [hp0.ne', hp1.ne']
    have hx_nn := Real.logb_nonneg one_lt_two ((one_le_div hp0).mpr measureReal_le_one)
    have hy_nn := Real.logb_nonneg one_lt_two
      ((one_le_div hp1).mpr (measureReal_mono (hA.cellOf_succ_subset k t)))
    dsimp only [a, d]; rw [hprod, Real.logb_mul (one_div_pos.mpr hp0).ne' (div_pos hp0 hp1).ne']
    exact sqrt_add_le_add_sqrt hx_nn hy_nn
  have hint_J : ∀ k : ℕ, ∫⁻ ε in Set.Ioc ((r ^ (k + 1))⁻¹) ((r ^ k)⁻¹), ferniqueIntegrand μ t ε ≤
      ENNReal.ofReal ((1 - r⁻¹) * (r ^ k)⁻¹ * a (k + 1)) := fun k ↦ by
    have h1r : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.le)
    calc ∫⁻ ε in Set.Ioc ((r ^ (k + 1))⁻¹) ((r ^ k)⁻¹), ferniqueIntegrand μ t ε
        ≤ ∫⁻ _ε in Set.Ioc ((r ^ (k + 1))⁻¹) ((r ^ k)⁻¹), ENNReal.ofReal (a (k + 1)) :=
          setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ by
            have hsub : cellOf A (k + 1) t ⊆ Metric.closedBall t ε := fun s hs ↦
              Metric.mem_closedBall.mpr <|
                (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded hs
                  (hA.mem_cellOf_self (k + 1) t)).trans
                  ((hA.diam_cellOf_le (Nat.le_add_left 1 k) t).trans hε.1.le)
            have hpos1 : 0 < μ.real (cellOf A (k + 1) t) :=
              ENNReal.toReal_pos (hcell_ne0 (k + 1)) (measure_ne_top μ _)
            have hle_m := measureReal_mono (μ := μ) hsub
            have hne0 : μ (Metric.closedBall t ε) ≠ 0 :=
              ((pos_iff_ne_zero.mpr (hcell_ne0 (k + 1))).trans_le (measure_mono hsub)).ne'
            rw [ferniqueIntegrand_of_measure_ne_zero hne0]
            exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
              (Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr (hpos1.trans_le hle_m))
                (one_div_le_one_div_of_le hpos1 hle_m)))
      _ = ENNReal.ofReal ((1 - r⁻¹) * (r ^ k)⁻¹ * a (k + 1)) := by
          rw [setLIntegral_const, Real.volume_Ioc,
            show (r ^ k)⁻¹ - (r ^ (k + 1))⁻¹ = (1 - r⁻¹) * (r ^ k)⁻¹ by
              rw [pow_succ, mul_inv]; ring,
            ENNReal.ofReal_mul (mul_nonneg h1r (by positivity)), mul_comm]
  calc ferniqueIntegral μ t
      = ∫⁻ ε in Set.Ioc (0 : ℝ) 1, ferniqueIntegrand μ t ε := by rw [ferniqueIntegral_def, hD]
    _ ≤ ∑' k : ℕ, ∫⁻ ε in Set.Ioc ((r ^ (k + 1))⁻¹) ((r ^ k)⁻¹), ferniqueIntegrand μ t ε :=
        (lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 - r⁻¹) * (r ^ k)⁻¹ * a (k + 1)) := tsum_le_tsum hint_J
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((r ^ k)⁻¹) * ENNReal.ofReal (d k) := by
        rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
        have h1r : 0 ≤ 1 - r⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hr.le)
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
          mul_nonneg (mul_nonneg h1r (by positivity)) (Real.sqrt_nonneg _)]
        refine (ENNReal.ofReal_le_ofReal
          (geom_telescoping_partial_sum hr ha0 (fun _ ↦ Real.sqrt_nonneg _) hstep N)).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)]
        exact (Finset.sum_congr rfl fun k _ ↦ ENNReal.ofReal_mul (by positivity)).le.trans
          (sum_le_tsum (Finset.range N))
    _ = _ := tsum_congr fun k ↦ by simp [hex0 k, d]

/-- Bednorz functional multiscale partition ratio bound for a probability measure `μ` and any
measure `ν`. -/
theorem bednorzFunctional_le_tsum_partition_ratio [BorelSpace T] {r : ℝ} {A : ℕ → Finset (Set T)}
    (hD : Metric.diam (Set.univ : Set T) = 1) (hr : 1 < r)
    (hA : IsIncreasingMetricPartitionSeq r A)
    (μ : Measure T) [IsProbabilityMeasure μ] (ν : Measure T) :
    bednorzFunctional μ ν ≤ ∑' k : ℕ, ENNReal.ofReal ((r ^ k)⁻¹) *
      ∫⁻ t, (if μ (cellOf A (k + 1) t) = 0 then ⊤
        else ENNReal.ofReal √(Real.logb 2
          (μ.real (cellOf A k t) / μ.real (cellOf A (k + 1) t)))) ∂ν := by
  let _ : Fintype T := Fintype.ofFinite T
  exact (lintegral_mono (ferniqueIntegral_le_tsum_partition_ratio hD hr hA μ)).trans_eq <| by
    rw [lintegral_tsum fun _ ↦ (measurable_of_finite _).aemeasurable]
    exact tsum_congr fun k ↦ lintegral_const_mul _ (measurable_of_finite _)

/-- Self-averaged Bednorz conditional-entropy bound via concave Jensen (`Real.sqrt`). -/
theorem bednorzFunctional_self_le_tsum_condEntropy [BorelSpace T] {r : ℝ}
    {A : ℕ → Finset (Set T)} (hD : Metric.diam (Set.univ : Set T) = 1) (hr : 1 < r)
    (hA : IsIncreasingMetricPartitionSeq r A) (μ : Measure T) [IsProbabilityMeasure μ] :
    bednorzFunctional μ μ ≤ ∑' k : ℕ, ENNReal.ofReal
      ((r ^ k)⁻¹ * ∑ B ∈ A k, μ.real B * √(partitionCondEntropy μ (A (k + 1)) B)) := by
  let _ : Fintype T := Fintype.ofFinite T
  have hr_pos : 0 < r := zero_lt_one.trans hr
  refine (bednorzFunctional_le_tsum_partition_ratio hD hr hA μ μ).trans (tsum_le_tsum fun k ↦ ?_)
  rw [ENNReal.ofReal_mul (by positivity)]; gcongr
  set g : T → ℝ≥0∞ := fun t ↦ if μ (cellOf A (k + 1) t) = 0 then ⊤
    else ENNReal.ofReal √(Real.logb 2 (μ.real (cellOf A k t) / μ.real (cellOf A (k + 1) t)))
  have hm_set : ∀ S : Set T, MeasurableSet S := fun S ↦ S.toFinite.measurableSet
  have hdisj_k : (A k : Set (Set T)).PairwiseDisjoint (fun B ↦ B) := hA.pairwiseDisjoint k
  rw [← setLIntegral_univ, ← hA.biUnion_eq k,
    lintegral_biUnion_finset hdisj_k (fun B _ ↦ hm_set B) g,
    ENNReal.ofReal_sum_of_nonneg fun B _ ↦ mul_nonneg measureReal_nonneg (Real.sqrt_nonneg _)]
  refine Finset.sum_le_sum fun B hB ↦ ?_
  by_cases hB0 : μ B = 0; · simp [Measure.real, hB0, Measure.restrict_eq_zero.mpr hB0]
  have hBp : 0 < μ.real B := ENNReal.toReal_pos hB0 (measure_ne_top μ B)
  have hB_union : (⋃ S ∈ A (k + 1), S ∩ B) = B := by
    rw [← Set.iUnion₂_inter, hA.biUnion_eq (k + 1), Set.univ_inter]
  have hdisj_SB : (A (k + 1) : Set (Set T)).PairwiseDisjoint (fun S ↦ S ∩ B) :=
    fun _ h₁ _ h₂ hne ↦
      (hA.pairwiseDisjoint (k + 1) h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  conv_lhs => rw [← hB_union, lintegral_biUnion_finset hdisj_SB (fun S _ ↦ hm_set (S ∩ B)) g]
  have hS_term : ∀ S ∈ A (k + 1), ∫⁻ t in S ∩ B, g t ∂μ =
      ENNReal.ofReal (μ.real (S ∩ B) * √(Real.logb 2 (μ.real B / μ.real (S ∩ B)))) := fun S hS ↦ by
    by_cases hSB0 : μ (S ∩ B) = 0; · simp [Measure.real, hSB0, Measure.restrict_eq_zero.mpr hSB0]
    have hSB_ne : (S ∩ B).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ hSB0 (by simp [he])
    obtain ⟨t₀, ht₀S, ht₀B⟩ := hSB_ne
    have hsub_SB : S ⊆ B := by
      have := hA.cellOf_succ_subset k t₀
      rwa [hA.cellOf_eq_of_mem hS ht₀S, hA.cellOf_eq_of_mem hB ht₀B] at this
    have hinter_eq : S ∩ B = S := Set.inter_eq_self_of_subset_left hsub_SB
    have hS0 : μ S ≠ 0 := hinter_eq ▸ hSB0
    have hcongr : ∫⁻ t in S ∩ B, g t ∂μ =
        ∫⁻ _t in S ∩ B, ENNReal.ofReal √(Real.logb 2 (μ.real B / μ.real (S ∩ B))) ∂μ :=
      setLIntegral_congr_fun (hm_set (S ∩ B)) fun t ht ↦ by
        dsimp only [g]
        rw [hA.cellOf_eq_of_mem hS ht.1, hA.cellOf_eq_of_mem hB ht.2, hinter_eq]
        simp only [hS0, ↓reduceIte]
    rw [hcongr, setLIntegral_const, ← ENNReal.ofReal_toReal (measure_ne_top μ (S ∩ B)),
      ← Measure.real, mul_comm, ← ENNReal.ofReal_mul measureReal_nonneg]
  rw [Finset.sum_congr rfl hS_term,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  let u_fn : Set T → ℝ := fun S ↦ √(μ.real (S ∩ B) / μ.real B)
  let v_fn : Set T → ℝ :=
    fun S ↦ √(μ.real (S ∩ B) / μ.real B) * √(Real.logb 2 (μ.real B / μ.real (S ∩ B)))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (A (k + 1)) u_fn v_fn
  have hu2 : ∑ S ∈ A (k + 1), u_fn S ^ 2 = 1 := by
    rw [Finset.sum_congr rfl fun S _ ↦ Real.sq_sqrt (div_nonneg measureReal_nonneg hBp.le),
      ← Finset.sum_div, ← measureReal_biUnion_finset hdisj_SB (fun S _ ↦ hm_set (S ∩ B)),
      hB_union, div_self hBp.ne']
  have hv2 : ∑ S ∈ A (k + 1), v_fn S ^ 2 = partitionCondEntropy μ (A (k + 1)) B := by
    rw [partitionCondEntropy_def]; simp only [hB0, ↓reduceIte]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp only [v_fn]; rw [mul_pow, Real.sq_sqrt (div_nonneg measureReal_nonneg hBp.le)]
    by_cases hSB0 : μ (S ∩ B) = 0; · simp [Measure.real, hSB0]
    have hlog_nn : 0 ≤ Real.logb 2 (μ.real B / μ.real (S ∩ B)) := Real.logb_nonneg one_lt_two
      ((one_le_div (ENNReal.toReal_pos hSB0 (measure_ne_top μ _))).mpr
        (measureReal_mono Set.inter_subset_right))
    rw [Real.sq_sqrt hlog_nn]
  have huv : ∑ S ∈ A (k + 1), u_fn S * v_fn S =
      (∑ S ∈ A (k + 1), μ.real (S ∩ B) * √(Real.logb 2 (μ.real B / μ.real (S ∩ B)))) /
        μ.real B := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    dsimp only [u_fn, v_fn]
    rw [← mul_assoc, Real.mul_self_sqrt (div_nonneg measureReal_nonneg hBp.le), div_mul_eq_mul_div]
  rw [hu2, hv2, one_mul, huv] at hcs
  have hsqrt_le := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (div_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg measureReal_nonneg (Real.sqrt_nonneg _)) hBp.le), div_le_iff₀ hBp] at hsqrt_le
  linarith

private lemma convexOn_sqrt_one_sub_logb :
    ConvexOn ℝ (Set.Ioc (0 : ℝ) 1) (fun x ↦ √(1 - Real.logb 2 x)) := by
  let φ : ℝ → ℝ := fun x ↦ √(1 - Real.logb 2 x)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2log2 : 1 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hφ_pos : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < 1 - Real.logb 2 x := fun x hx ↦ by
    linarith [Real.logb_nonpos one_lt_two hx.1.le hx.2]
  have hφ_cont : ContinuousOn φ (Set.Ioc (0 : ℝ) 1) :=
    ContinuousOn.sqrt <| continuousOn_const.sub <|
      Real.continuousOn_logb.mono fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦
        Set.mem_compl_singleton_iff.mpr hx.1.ne'
  have hφ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt φ (-(2 * Real.log 2 * x * φ x)⁻¹) x := fun x hx ↦ by
    have hd1 : HasDerivAt (fun y ↦ 1 - Real.logb 2 y) (-(x⁻¹ / Real.log 2)) x := by
      simpa [Real.logb] using ((Real.hasDerivAt_log hx.1.ne').div_const (Real.log 2)).const_sub 1
    have hpos : 0 < φ x := Real.sqrt_pos.mpr (hφ_pos x ⟨hx.1, hx.2.le⟩)
    refine (hd1.sqrt (hφ_pos x ⟨hx.1, hx.2.le⟩).ne').congr_deriv ?_
    dsimp only [φ] at hpos ⊢; field_simp [hx.1.ne', hlog2.ne', hpos.ne']
  let ψ : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - Real.logb 2 x)
  have hψ_mono : MonotoneOn ψ (Set.Ioo (0 : ℝ) 1) := by
    have hψ_d : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt ψ (2 * x * (1 - Real.logb 2 x) - x / Real.log 2) x := fun x hx ↦ by
      have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have hd2 : HasDerivAt (fun y ↦ 1 - Real.logb 2 y) (-(x⁻¹ / Real.log 2)) x := by
        simpa [Real.logb] using ((Real.hasDerivAt_log hx.1.ne').div_const (Real.log 2)).const_sub 1
      convert hd1.mul hd2 using 1; field_simp [hx.1.ne', hlog2.ne']; ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
      (fun x hx ↦ (hψ_d x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [isOpen_Ioo.interior_eq] at hx ⊢; exact (hψ_d x hx).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [isOpen_Ioo.interior_eq] at hx
    have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
    rw [show 2 * x * (1 - Real.logb 2 x) - x / Real.log 2 =
      (x / Real.log 2) * (2 * Real.log 2 - 1 - 2 * Real.log x) by
        rw [Real.logb]; field_simp [hlog2.ne']; ring]
    exact mul_nonneg (div_nonneg hx.1.le hlog2.le) (by linarith)
  refine MonotoneOn.convexOn_of_deriv (convex_Ioc 0 1) hφ_cont
    (by rw [interior_Ioc]; exact fun x hx ↦
      (hφ_deriv x hx).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ioc]; intro x hx y hy hxy
  rw [(hφ_deriv x hx).deriv, (hφ_deriv y hy).deriv, neg_le_neg_iff]
  have hxφ : x * φ x = √(ψ x) := by
    symm; dsimp only [φ, ψ]; rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.1.le]
  have hyφ : y * φ y = √(ψ y) := by
    symm; dsimp only [φ, ψ]; rw [Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.1.le]
  have hpos_x : 0 < 2 * Real.log 2 * x * φ x :=
    mul_pos (mul_pos (mul_pos zero_lt_two hlog2) hx.1)
      (Real.sqrt_pos.mpr (hφ_pos x ⟨hx.1, hx.2.le⟩))
  refine inv_anti₀ hpos_x ?_
  rw [mul_assoc (2 * Real.log 2), mul_assoc (2 * Real.log 2), hxφ, hyφ]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hψ_mono hx hy hxy)) (by positivity)

private lemma one_le_iSup_bednorzFunctional_self [BorelSpace T]
    (hD : Metric.diam (Set.univ : Set T) = 1) :
    (1 : ℝ≥0∞) ≤ ⨆ (μ : Measure T) (_ : IsProbabilityMeasure μ), bednorzFunctional μ μ := by
  have hTne : Nonempty T := by
    by_contra he; rw [not_nonempty_iff] at he
    simp [Set.eq_empty_of_isEmpty (Set.univ : Set T)] at hD
  let _ : Fintype T := Fintype.ofFinite T; classical
  obtain ⟨⟨t₁, t₂⟩, _, hmax⟩ := (Finset.univ ×ˢ Finset.univ).exists_max_image
    (fun p : T × T ↦ dist p.1 p.2) (Finset.univ_nonempty.product Finset.univ_nonempty)
  have hdist1 : dist t₁ t₂ = 1 := le_antisymm
    ((Metric.dist_le_diam_of_mem Set.finite_univ.isBounded trivial trivial).trans_eq hD)
    (hD ▸ Metric.diam_le_of_forall_dist_le dist_nonneg fun x _ y _ ↦
      hmax (x, y) (Finset.mem_product.mpr ⟨Finset.mem_univ x, Finset.mem_univ y⟩))
  let μ₀ : Measure T :=
    Measure.sum fun b : Bool ↦ (2 : ℝ≥0∞)⁻¹ • Measure.dirac (if b then t₁ else t₂)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, Measure.sum_apply_of_countable, smul_apply, measure_univ, smul_eq_mul, mul_one,
      tsum_fintype]
    rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two]⟩
  have hf_bool : ∀ b : Bool, ferniqueIntegral μ₀ (if b then t₁ else t₂) = 1 := fun b ↦ by
    rw [← ferniqueIntegral_Ioo_eq, hD]
    have hcongr : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ferniqueIntegrand μ₀ (if b then t₁ else t₂) ε = 1 := fun ε hε ↦ by
      let u := if b then t₁ else t₂; let v := if b then t₂ else t₁
      have huv : dist u v = 1 := by cases b <;> simpa [u, v, dist_comm] using hdist1
      have hu_in : u ∈ Metric.closedBall u ε := Metric.mem_closedBall_self hε.1.le
      have hv_out : v ∉ Metric.closedBall u ε := fun hv_in ↦ by
        have := Metric.mem_closedBall.mp hv_in; rw [dist_comm] at this; linarith [hε.2]
      have hm_half : μ₀ (Metric.closedBall u ε) = (2 : ℝ≥0∞)⁻¹ := by
        simp only [μ₀, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul, tsum_fintype,
          Fintype.sum_bool, Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet]
        cases b
        · have hv' : t₁ ∉ Metric.closedBall u ε := hv_out
          have hu' : t₂ ∈ Metric.closedBall u ε := hu_in
          have hf_eq : (if false = true then t₁ else t₂) = t₂ := rfl
          have ht_eq : (if true = true then t₁ else t₂) = t₁ := rfl
          change (2 : ℝ≥0∞)⁻¹ * (Metric.closedBall u ε).indicator 1
                (if true = true then t₁ else t₂) +
              (2 : ℝ≥0∞)⁻¹ * (Metric.closedBall u ε).indicator 1
                (if false = true then t₁ else t₂) = (2 : ℝ≥0∞)⁻¹
          rw [ht_eq, hf_eq, Set.indicator_of_notMem hv', Set.indicator_of_mem hu']; simp
        · have hv' : t₂ ∉ Metric.closedBall u ε := hv_out
          have hu' : t₁ ∈ Metric.closedBall u ε := hu_in
          have hf_eq : (if false = true then t₁ else t₂) = t₂ := rfl
          have ht_eq : (if true = true then t₁ else t₂) = t₁ := rfl
          change (2 : ℝ≥0∞)⁻¹ * (Metric.closedBall u ε).indicator 1
                (if true = true then t₁ else t₂) +
              (2 : ℝ≥0∞)⁻¹ * (Metric.closedBall u ε).indicator 1
                (if false = true then t₁ else t₂) = (2 : ℝ≥0∞)⁻¹
          rw [ht_eq, hf_eq, Set.indicator_of_mem hu', Set.indicator_of_notMem hv']; simp
      have hne0 : μ₀ (Metric.closedBall u ε) ≠ 0 := by rw [hm_half]; norm_num
      have hreal_half : μ₀.real (Metric.closedBall u ε) = 1 / 2 := by simp [Measure.real, hm_half]
      change ferniqueIntegrand μ₀ u ε = 1
      rw [ferniqueIntegrand_of_measure_ne_zero hne0, hreal_half, one_div_one_div,
        Real.logb_self_eq_one one_lt_two, Real.sqrt_one, ENNReal.ofReal_one]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const, Real.volume_Ioo]; simp
  have hbed1 : bednorzFunctional μ₀ μ₀ = 1 := by
    simp only [bednorzFunctional_def, μ₀, lintegral_sum_measure, lintegral_smul_measure,
      lintegral_dirac, tsum_fintype, Fintype.sum_bool, hf_bool]
    rw [smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]
  exact hbed1 ▸ le_iSup₂_of_le μ₀ hμ₀_prob le_rfl

/-- **Bednorz minimax inequality** on normalized finite metric spaces (`diam(T) = 1`):
`⨅ μ, ⨆ t, ferniqueIntegral μ t ≤ 2 * ⨆ μ, bednorzFunctional μ μ`. -/
theorem iInf_iSup_ferniqueIntegral_le_two_mul_iSup_bednorzFunctional_self [BorelSpace T]
    (hD : Metric.diam (Set.univ : Set T) = 1) :
    (⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t : T, ferniqueIntegral μ t) ≤
      2 * ⨆ (μ : Measure T) (_ : IsProbabilityMeasure μ), bednorzFunctional μ μ := by
  have hTne : Nonempty T := by
    by_contra he; rw [not_nonempty_iff] at he
    simp [Set.eq_empty_of_isEmpty (Set.univ : Set T)] at hD
  let _ : Fintype T := Fintype.ofFinite T; classical
  set M_enn : ℝ≥0∞ := ⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t : T, ferniqueIntegral μ t
  set B_enn : ℝ≥0∞ := ⨆ (μ : Measure T) (_ : IsProbabilityMeasure μ), bednorzFunctional μ μ
  by_cases hBtop : B_enn = ⊤; · rw [hBtop, ENNReal.mul_top (by norm_num)]; exact le_top
  have hMfin : M_enn ≠ ⊤ :=
    ((iInf_iSup_ferniqueIntegral_le_const_mul_ennrealGamma2 (T := T)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite Set.finite_univ))).ne
  set M_star : ℝ := M_enn.toReal; set B_star : ℝ := B_enn.toReal
  let φ : ℝ → ℝ := fun x ↦ √(1 - Real.logb 2 x)
  let Bsum : T → (T → ℝ) → ℝ → ℝ :=
    fun t w ε ↦ ∑ s ∈ Finset.univ.filter (· ∈ Metric.closedBall t ε), w s
  let openSimplex : Set (T → ℝ) := {w | (∀ s, 0 < w s) ∧ ∑ s : T, w s = 1}
  let f_conv : T → (T → ℝ) → ℝ := fun t w ↦ ∫ ε in Set.Ioc (0 : ℝ) 1, φ (Bsum t w ε)
  have hBsum_meas : ∀ t w, Measurable (Bsum t w) := fun t w ↦ by
    have hfun : Bsum t w = fun ε ↦ ∑ s : T, (Set.Ici (dist s t)).indicator (fun _ ↦ w s) ε := by
      ext ε; simp only [Bsum, Finset.sum_filter, Metric.mem_closedBall, Set.indicator, Set.mem_Ici]
    rw [hfun]; exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ici
  have hφ_meas : Measurable φ :=
    (measurable_const.sub (Real.measurable_log.div_const (Real.log 2))).sqrt
  have hBsum_bounds : ∀ {w : T → ℝ}, (∀ s, 0 ≤ w s) → ∑ s : T, w s = 1 →
      ∀ (t : T) {ε : ℝ}, 0 ≤ ε → w t ≤ Bsum t w ε ∧ Bsum t w ε ≤ 1 :=
    fun {w} hw0 hw1 t {ε} hε ↦ ⟨Finset.single_le_sum (fun s _ ↦ hw0 s)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ t, Metric.mem_closedBall_self hε⟩),
      (Finset.sum_le_univ_sum_of_nonneg hw0).trans_eq hw1⟩
  have hf_int : ∀ {w : T → ℝ}, w ∈ openSimplex → ∀ t : T,
      IntegrableOn (fun ε ↦ φ (Bsum t w ε)) (Set.Ioc (0 : ℝ) 1) := fun {w} hw t ↦
    Integrable.mono' (integrableOn_const (C := φ (w t)) (hs := by simp))
      (hφ_meas.comp (hBsum_meas t w)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun ε hε ↦ by
        have ⟨hlo, _⟩ := hBsum_bounds (fun s ↦ (hw.1 s).le) hw.2 t hε.1.le
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt
          (sub_le_sub_left (Real.logb_le_logb_of_le one_lt_two (hw.1 t) hlo) 1)))
  have h_simplex_conv : Convex ℝ openSimplex := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦
    ⟨fun s ↦ by
      rcases eq_or_lt_of_le ha with rfl | hap
      · simp only [zero_add] at hab; subst hab; simp [hw₂.1 s]
      · exact add_pos_of_pos_of_nonneg (mul_pos hap (hw₁.1 s)) (mul_nonneg hb (hw₂.1 s).le),
     by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw₁.2, hw₂.2, mul_one, hab]⟩
  have hf_conv : ∀ t : T, ConvexOn ℝ openSimplex (f_conv t) := fun t ↦
    ⟨h_simplex_conv, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
      dsimp only [f_conv]; simp only [smul_eq_mul]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hf_int hw₁ t).const_mul a) ((hf_int hw₂ t).const_mul b)]
      refine setIntegral_mono_on (hf_int (h_simplex_conv hw₁ hw₂ ha hb hab) t)
        (((hf_int hw₁ t).const_mul a).add ((hf_int hw₂ t).const_mul b)) measurableSet_Ioc
        fun ε hε ↦ ?_
      have hb1 := hBsum_bounds (fun s ↦ (hw₁.1 s).le) hw₁.2 t hε.1.le
      have hb2 := hBsum_bounds (fun s ↦ (hw₂.1 s).le) hw₂.2 t hε.1.le
      rw [show Bsum t (a • w₁ + b • w₂) ε = a * Bsum t w₁ ε + b * Bsum t w₂ ε by
        simp [Bsum, Finset.sum_add_distrib, Finset.mul_sum]]
      exact convexOn_sqrt_one_sub_logb.2 ⟨(hw₁.1 t).trans_le hb1.1, hb1.2⟩
        ⟨(hw₂.1 t).trans_le hb2.1, hb2.2⟩ ha hb hab⟩
  let μ_of : (T → ℝ) → Measure T := fun q ↦
    Measure.sum fun s : T ↦ ENNReal.ofReal (q s) • Measure.dirac s
  have hμ_prob : ∀ {q : T → ℝ}, (∀ s, 0 ≤ q s) → ∑ s : T, q s = 1 →
      IsProbabilityMeasure (μ_of q) := fun {q} hq0 hq1 ↦ ⟨by
    simp only [μ_of, Measure.sum_apply_of_countable, smul_apply, measure_univ, smul_eq_mul, mul_one,
      tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hq0 s, hq1, ENNReal.ofReal_one]⟩
  have hfern_eq : ∀ {q : T → ℝ}, (∀ s, 0 ≤ q s) → ∑ s : T, q s = 1 → ∀ {t : T}, 0 < q t →
      ferniqueIntegral (μ_of q) t =
        ENNReal.ofReal (∫ ε in Set.Ioc (0 : ℝ) 1, √(-Real.logb 2 (Bsum t q ε))) ∧
      IntegrableOn (fun ε ↦ √(-Real.logb 2 (Bsum t q ε))) (Set.Ioc (0 : ℝ) 1) :=
    fun {q} hq0 hq1 {t} hqt ↦ by
      have _ := hμ_prob hq0 hq1
      have hint0 : IntegrableOn (fun ε ↦ √(-Real.logb 2 (Bsum t q ε))) (Set.Ioc (0 : ℝ) 1) :=
        Integrable.mono' (integrableOn_const (C := √(-Real.logb 2 (q t))) (hs := by simp))
          (((Real.measurable_log.div_const (Real.log 2)).neg.sqrt).comp
            (hBsum_meas t q)).aestronglyMeasurable
          ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun ε hε ↦ by
            have ⟨hlo, _⟩ := hBsum_bounds hq0 hq1 t hε.1.le
            rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_sqrt (neg_le_neg (Real.logb_le_logb_of_le one_lt_two hqt hlo))))
      refine ⟨?_, hint0⟩
      rw [ferniqueIntegral_def, hD,
        ofReal_integral_eq_lintegral_ofReal hint0 (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun ε hε ↦ ?_
      have ⟨hlo, _⟩ := hBsum_bounds hq0 hq1 t hε.1.le
      have hm_eq : (μ_of q) (Metric.closedBall t ε) = ENNReal.ofReal (Bsum t q ε) := by
        simp only [μ_of, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul, tsum_fintype,
          Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet, Set.indicator,
          Pi.one_apply, mul_ite, mul_zero, ← Finset.sum_filter,
          ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hq0 s, Bsum]
        congr 1; ext s; simp [mul_one]
      have hreal_eq : (μ_of q).real (Metric.closedBall t ε) = Bsum t q ε := by
        rw [Measure.real, hm_eq, ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ ↦ hq0 s)]
      have hne0 : (μ_of q) (Metric.closedBall t ε) ≠ 0 := by
        rw [hm_eq]; exact (ENNReal.ofReal_pos.mpr (hqt.trans_le hlo)).ne'
      rw [ferniqueIntegrand_of_measure_ne_zero hne0, hreal_eq, one_div, Real.logb_inv]
  let U_open : Set (T → ℝ) := {v | ∀ t : T, v t < M_star}
  let V_epi : Set (T → ℝ) := {v | ∃ w ∈ openSimplex, ∀ t : T, f_conv t w ≤ v t}
  have hU_conv : Convex ℝ U_open := fun v₁ hv₁ v₂ hv₂ a b ha hb hab t ↦ by
    rcases eq_or_lt_of_le ha with rfl | hap
    · simp only [zero_add] at hab; subst hab; simpa using hv₂ t
    · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hv₁ t) hap)
        (mul_le_mul_of_nonneg_left (hv₂ t).le hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  have hU_isOpen : IsOpen U_open := by
    rw [show U_open = ⋂ t ∈ (Finset.univ : Finset T), (fun v : T → ℝ ↦ v t) ⁻¹' Set.Iio M_star by
      ext v; simp [U_open]]
    exact isOpen_biInter_finset fun t _ ↦ isOpen_Iio.preimage (continuous_apply t)
  have hV_conv : Convex ℝ V_epi := by
    rintro v₁ ⟨w₁, hw₁, hle₁⟩ v₂ ⟨w₂, hw₂, hle₂⟩ a b ha hb hab
    exact ⟨a • w₁ + b • w₂, h_simplex_conv hw₁ hw₂ ha hb hab, fun t ↦
      ((hf_conv t).2 hw₁ hw₂ ha hb hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hle₁ t) ha)
          (mul_le_mul_of_nonneg_left (hle₂ t) hb))⟩
  have hUV_disj : Disjoint U_open V_epi := Set.disjoint_left.mpr fun v hvU ⟨w, hw, hle⟩ ↦ by
    obtain ⟨t_max, _, ht_max⟩ := Finset.univ.exists_max_image (ferniqueIntegral (μ_of w))
      Finset.univ_nonempty
    have hsup_eq : (⨆ t : T, ferniqueIntegral (μ_of w) t) = ferniqueIntegral (μ_of w) t_max :=
      le_antisymm (iSup_le fun t ↦ ht_max t (Finset.mem_univ t)) (le_iSup _ t_max)
    obtain ⟨hfeq, hfint⟩ := hfern_eq (fun s ↦ (hw.1 s).le) hw.2 (hw.1 t_max)
    have hM_le_w : M_enn ≤ ferniqueIntegral (μ_of w) t_max :=
      (iInf₂_le (μ_of w) (hμ_prob (fun s ↦ (hw.1 s).le) hw.2)).trans_eq hsup_eq
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM_le_w.trans_eq hfeq)
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      fun _ _ ↦ Real.sqrt_nonneg _)] at h1
    have h2 := h1.trans (setIntegral_mono_on hfint (hf_int hw t_max) measurableSet_Ioc
      fun _ _ ↦ Real.sqrt_le_sqrt (by linarith))
    linarith [hvU t_max, hle t_max]
  obtain ⟨L, α, hL_lt, hL_ge⟩ := geometric_hahn_banach_open hU_conv hU_isOpen hV_conv hUV_disj
  let w_unif : T → ℝ := fun _ ↦ (Fintype.card T : ℝ)⁻¹
  have hw_unif : w_unif ∈ openSimplex := ⟨fun _ ↦ by positivity, by simp [w_unif]⟩
  let a_wt : T → ℝ := fun t ↦ L (Pi.single t 1)
  have hL_eval : ∀ v : T → ℝ, L v = ∑ t : T, a_wt t * v t := fun v ↦ by
    conv_lhs => rw [show v = ∑ t : T, v t • Pi.single t (1 : ℝ) by ext s; simp [Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, a_wt]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have ha_nn : ∀ t : T, 0 ≤ a_wt t := fun t₀ ↦ by
    by_contra hneg; push Not at hneg
    set c : ℝ := -a_wt t₀; have hc_pos : 0 < c := neg_pos.mpr hneg
    let base : ℝ := L (fun _ ↦ M_star - 1)
    let R : ℝ := (|α - base| + 1) / c
    have hR_pos : 0 < R := div_pos (by positivity) hc_pos
    let u_vec : T → ℝ := (fun _ ↦ M_star - 1) - R • Pi.single t₀ (1 : ℝ)
    have hlt := hL_lt u_vec fun t ↦ by
      simp only [u_vec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> linarith
    rw [map_sub, map_smul, smul_eq_mul] at hlt
    change base - R * a_wt t₀ < α at hlt
    have hprod : R * a_wt t₀ = -(|α - base| + 1) := by
      have : a_wt t₀ = -c := by dsimp only [c]; ring
      rw [this, mul_neg, div_mul_cancel₀ _ hc_pos.ne']
    rw [hprod] at hlt; linarith [le_abs_self (α - base)]
  have ha_sum_pos : 0 < ∑ t : T, a_wt t := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun t _ ↦ ha_nn t) fun hsum0 ↦ ?_
    have hall0 : ∀ t : T, a_wt t = 0 := fun t ↦ le_antisymm
      ((Finset.single_le_sum (fun s _ ↦ ha_nn s) (Finset.mem_univ t)).trans hsum0.symm.le) (ha_nn t)
    have h1 := hL_lt (fun _ ↦ M_star - 1) fun _ ↦ by linarith
    have h2 := hL_ge (fun t ↦ f_conv t w_unif) ⟨w_unif, hw_unif, fun _ ↦ le_rfl⟩
    simp [hL_eval, hall0] at h1 h2; linarith
  let p : T → ℝ := fun t ↦ a_wt t / ∑ s : T, a_wt s
  have hp0 : ∀ t : T, 0 ≤ p t := fun t ↦ div_nonneg (ha_nn t) ha_sum_pos.le
  have hp1 : ∑ t : T, p t = 1 := by rw [← Finset.sum_div, div_self ha_sum_pos.ne']
  have hminimax : ∀ w ∈ openSimplex, M_star ≤ ∑ t : T, p t * f_conv t w := fun w hw ↦ by
    have hα_ge : M_star * ∑ t : T, a_wt t ≤ α := le_of_forall_pos_le_add fun ε hε ↦ by
      have hlt := hL_lt (fun _ ↦ M_star - ε / ∑ t : T, a_wt t)
        fun _ ↦ sub_lt_self _ (div_pos hε ha_sum_pos)
      rw [hL_eval, ← Finset.sum_mul, mul_sub, mul_div_cancel₀ _ ha_sum_pos.ne'] at hlt; linarith
    have hα_le : α ≤ ∑ t : T, a_wt t * f_conv t w :=
      (hL_ge (fun t ↦ f_conv t w) ⟨w, hw, fun _ ↦ le_rfl⟩).trans_eq (hL_eval _)
    calc M_star = (M_star * ∑ t : T, a_wt t) / ∑ s : T, a_wt s :=
          (mul_div_cancel_right₀ M_star ha_sum_pos.ne').symm
      _ ≤ (∑ t : T, a_wt t * f_conv t w) / ∑ s : T, a_wt s :=
          div_le_div_of_nonneg_right (hα_ge.trans hα_le) ha_sum_pos.le
      _ = ∑ t : T, p t * f_conv t w := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ (div_mul_eq_mul_div _ _ _).symm
  have hB1 : 1 ≤ B_star := by
    simpa [B_star] using ENNReal.toReal_mono hBtop (one_le_iSup_bednorzFunctional_self hD)
  have hM_le_2B : M_star ≤ 2 * B_star := le_of_forall_pos_le_add fun η hη ↦ by
    let δ : ℝ := 1 - (2 : ℝ) ^ (-(η ^ 2))
    have hpow_lt1 : (2 : ℝ) ^ (-(η ^ 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (sq_pos_of_pos hη))
    have hpow_pos : 0 < (2 : ℝ) ^ (-(η ^ 2)) := Real.rpow_pos_of_pos zero_lt_two _
    have hδ0 : 0 < δ := sub_pos.mpr hpow_lt1
    have h1δ : 1 - δ = (2 : ℝ) ^ (-(η ^ 2)) := by dsimp only [δ]; ring
    let w_δ : T → ℝ := fun s ↦ (1 - δ) * p s + δ * w_unif s
    have hw_δ : w_δ ∈ openSimplex :=
      ⟨fun s ↦ add_pos_of_nonneg_of_pos (mul_nonneg (h1δ ▸ hpow_pos.le) (hp0 s))
        (mul_pos hδ0 (hw_unif.1 s)), by
        simp only [w_δ, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hw_unif.2, mul_one]; ring⟩
    have hft_le : ∀ t : T, 0 < p t →
        f_conv t w_δ ≤ (ferniqueIntegral (μ_of p) t).toReal + (1 + η) := fun t hpt ↦ by
      obtain ⟨hfeq, hfint⟩ := hfern_eq hp0 hp1 hpt
      rw [hfeq, ENNReal.toReal_ofReal
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _)]
      have hc : IntegrableOn (fun _ : ℝ ↦ 1 + η) (Set.Ioc (0 : ℝ) 1) :=
        integrableOn_const (hs := by simp)
      have hconst_eq : (∫ ε in Set.Ioc (0 : ℝ) 1, √(-Real.logb 2 (Bsum t p ε))) + (1 + η) =
          ∫ ε in Set.Ioc (0 : ℝ) 1, (√(-Real.logb 2 (Bsum t p ε)) + (1 + η)) := by
        have hadd := integral_add hfint hc
        have hce : ∫ _ε in Set.Ioc (0 : ℝ) 1, (1 + η) = 1 + η := by
          simp [Measure.real, Real.volume_Ioc]
        linarith
      rw [hconst_eq]
      refine setIntegral_mono_on (hf_int hw_δ t) (hfint.add hc) measurableSet_Ioc fun ε hε ↦ ?_
      have ⟨hlo_p, hhi_p⟩ := hBsum_bounds hp0 hp1 t hε.1.le
      have hBp_pos : 0 < Bsum t p ε := hpt.trans_le hlo_p
      have hB_cmp : (1 - δ) * Bsum t p ε ≤ Bsum t w_δ ε := by
        dsimp only [Bsum]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
        dsimp only [w_δ]; linarith [mul_pos hδ0 (hw_unif.1 s)]
      have h1 : φ (Bsum t w_δ ε) ≤ φ ((1 - δ) * Bsum t p ε) :=
        Real.sqrt_le_sqrt (sub_le_sub_left
          (Real.logb_le_logb_of_le one_lt_two (mul_pos (h1δ ▸ hpow_pos) hBp_pos) hB_cmp) 1)
      have hlog_split : 1 - Real.logb 2 ((1 - δ) * Bsum t p ε) =
          (1 + (-Real.logb 2 (Bsum t p ε))) + η ^ 2 := by
        rw [h1δ, Real.logb_mul hpow_pos.ne' hBp_pos.ne',
          Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]; ring
      have hneg_nn : 0 ≤ -Real.logb 2 (Bsum t p ε) :=
        neg_nonneg.mpr (Real.logb_nonpos one_lt_two hBp_pos.le hhi_p)
      have hsub1 := sqrt_add_le_add_sqrt zero_le_one hneg_nn; rw [Real.sqrt_one] at hsub1
      have hsub2 := sqrt_add_le_add_sqrt (by positivity : 0 ≤ 1 + (-Real.logb 2 (Bsum t p ε)))
        (sq_nonneg η); rw [Real.sqrt_sq hη.le] at hsub2
      dsimp only [φ] at h1 ⊢; rw [hlog_split] at h1; linarith
    have hbed_p : ∑ t : T, p t * (ferniqueIntegral (μ_of p) t).toReal ≤ B_star := by
      have hbed_eq : bednorzFunctional (μ_of p) (μ_of p) =
          ENNReal.ofReal (∑ t : T, p t * (ferniqueIntegral (μ_of p) t).toReal) := by
        simp only [bednorzFunctional_def, μ_of, lintegral_sum_measure, lintegral_smul_measure,
          lintegral_dirac, tsum_fintype,
          ENNReal.ofReal_sum_of_nonneg fun t _ ↦ mul_nonneg (hp0 t) ENNReal.toReal_nonneg]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rcases eq_or_lt_of_le (hp0 t) with hpt0 | hpt_pos; · simp [← hpt0]
        obtain ⟨hfeq, _⟩ := hfern_eq hp0 hp1 hpt_pos
        rw [smul_eq_mul, ENNReal.ofReal_mul (hp0 t),
          ENNReal.ofReal_toReal (hfeq ▸ ENNReal.ofReal_ne_top)]
      have hle_B : bednorzFunctional (μ_of p) (μ_of p) ≤ B_enn :=
        le_iSup₂_of_le (μ_of p) (hμ_prob hp0 hp1) le_rfl
      have hto := ENNReal.toReal_mono hBtop (hbed_eq ▸ hle_B)
      rwa [ENNReal.toReal_ofReal
        (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hp0 t) ENNReal.toReal_nonneg)] at hto
    have hsum_bound : ∑ t : T, p t * f_conv t w_δ ≤
        ∑ t : T, p t * ((ferniqueIntegral (μ_of p) t).toReal + (1 + η)) :=
      Finset.sum_le_sum fun t _ ↦ by
        rcases eq_or_lt_of_le (hp0 t) with hpt0 | hpt_pos; · simp [← hpt0]
        exact mul_le_mul_of_nonneg_left (hft_le t hpt_pos) (hp0 t)
    have hsum_eval : ∑ t : T, p t * ((ferniqueIntegral (μ_of p) t).toReal + (1 + η)) =
        (∑ t : T, p t * (ferniqueIntegral (μ_of p) t).toReal) + (1 + η) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]
    linarith [hminimax w_δ hw_δ]
  calc M_enn = ENNReal.ofReal M_star := (ENNReal.ofReal_toReal hMfin).symm
    _ ≤ ENNReal.ofReal (2 * B_star) := ENNReal.ofReal_le_ofReal hM_le_2B
    _ = 2 * B_enn := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hBtop]

end NormalizedFiniteMetric

end BednorzPartitions

/-! ### 2. Isometric Hilbert Realization, Ball Sudakov Minoration, and Gaussian Lower Bound -/

section GaussianProcessRealization

/-- Isometric realization of any centered `IsGaussianProcess` on a finite index set `T` inside
`EuclideanSpace ℝ T` under `stdGaussian (EuclideanSpace ℝ T)`. -/
theorem exists_isometric_inner_stdGaussian_of_isGaussianProcess
    {T Ω : Type*} [Fintype T] [MeasurableSpace Ω] {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hmean : ∀ t : T, ∫ ω, X t ω ∂P = 0) :
    ∃ v : T → EuclideanSpace ℝ T,
      (∀ s t : T, ‖v s - v t‖ = √(∫ ω, (X s ω - X t ω) ^ 2 ∂P)) ∧
      (∀ (H : Finset T) (hH : H.Nonempty),
        ∫ ω, H.sup' hH (fun t ↦ X t ω) ∂P =
          ∫ g, H.sup' hH (fun t ↦ ⟪v t, g⟫) ∂stdGaussian (EuclideanSpace ℝ T)) := by
  classical
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let e_lin : (↥(Finset.univ : Finset T) → ℝ) ≃ₗ[ℝ] (T → ℝ) :=
    { toFun := fun f t ↦ f ⟨t, Finset.mem_univ t⟩, invFun := fun g i ↦ g i.1,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let e : (↥(Finset.univ : Finset T) → ℝ) ≃L[ℝ] EuclideanSpace ℝ T :=
    e_lin.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : T ↦ ℝ)).symm
  let Z : Ω → EuclideanSpace ℝ T := fun ω ↦ WithLp.toLp 2 (fun t ↦ X t ω)
  have hZ : HasGaussianLaw Z P :=
    (show Z = (fun v ↦ e v) ∘ (fun ω ↦ Finset.univ.restrict (X · ω)) from rfl) ▸
      (hX.hasGaussianLaw Finset.univ).map_equiv e
  have : IsGaussian (P.map Z) := hZ.isGaussian_map
  let S : Matrix T T ℝ := Matrix.of fun s t : T ↦ cov[X s, X t; P]
  have hS : S.PosSemidef :=
    (isCovarianceKernel_covariance P (fun t ↦ (hX.hasGaussianLaw_eval t).memLp_two)
      Finset.univ).submatrix fun t : T ↦ ⟨t, Finset.mem_univ t⟩
  let A : EuclideanSpace ℝ T →L[ℝ] EuclideanSpace ℝ T :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hA_sa : IsSelfAdjoint A :=
    (CFC.sqrt_nonneg S).isSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℝ))
  have hmap_eq : P.map Z = (stdGaussian (EuclideanSpace ℝ T)).map A := by
    apply IsGaussian.ext
    · simp only [id_eq]
      have hlhs : ∫ x, x ∂(P.map Z) = ∫ ω, Z ω ∂P :=
        integral_map hZ.aemeasurable (f := fun x : EuclideanSpace ℝ T ↦ x) (by fun_prop)
      rw [hlhs, ContinuousLinearMap.integral_id_map IsGaussian.integrable_id A,
        integral_id_stdGaussian, map_zero]
      ext t
      have hproj := ((EuclideanSpace.proj t).integral_comp_comm hZ.integrable).symm
      simpa [Z, hmean t] using hproj
    · rw [← ContinuousLinearMap.toBilinForm_inj]
      refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun T ℝ).toBasis fun s t ↦ ?_
      rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
        covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop)) hZ.aemeasurable,
        covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
        innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left, hA_sa.adjoint_eq,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        CFC.sqrt_mul_sqrt_self _ hS.nonneg, Matrix.inner_toEuclideanCLM]
      have hc : ∀ r : T,
          (fun u : EuclideanSpace ℝ T ↦ ⟪(EuclideanSpace.basisFun T ℝ).toBasis r, u⟫) ∘ Z = X r :=
        fun r ↦ by ext ω; simp [Z, PiLp.inner_apply]
      rw [hc s, hc t]; simp [S]
  let v : T → EuclideanSpace ℝ T := fun t ↦ A (EuclideanSpace.single t 1)
  have hinner : ∀ (t : T) (g : EuclideanSpace ℝ T), ⟪v t, g⟫ = (A g) t := fun t g ↦ by
    dsimp only [v]; rw [← ContinuousLinearMap.adjoint_inner_right, hA_sa.adjoint_eq,
      EuclideanSpace.inner_single_left]
    simp
  refine ⟨v, fun s t ↦ ?_, fun H hH ↦ ?_⟩
  · let ψ : EuclideanSpace ℝ T → ℝ := fun z ↦ (z s - z t) ^ 2
    have hψ_cont : Continuous ψ :=
      ((EuclideanSpace.proj s).continuous.sub (EuclideanSpace.proj t).continuous).pow 2
    have hint_sq : ∫ ω, (X s ω - X t ω) ^ 2 ∂P = ‖v s - v t‖ ^ 2 :=
      calc ∫ ω, (X s ω - X t ω) ^ 2 ∂P
          = ∫ g, ψ (A g) ∂stdGaussian (EuclideanSpace ℝ T) := by
            rw [← integral_map hZ.aemeasurable hψ_cont.aestronglyMeasurable, hmap_eq,
              integral_map A.continuous.measurable.aemeasurable hψ_cont.aestronglyMeasurable]
        _ = ∫ g, (innerSL ℝ (v s - v t) g) ^ 2 ∂stdGaussian (EuclideanSpace ℝ T) :=
            integral_congr_ae (ae_of_all _ fun g ↦ by
              dsimp only [ψ]; rw [innerSL_apply_apply, inner_sub_left, hinner s g, hinner t g])
        _ = ‖v s - v t‖ ^ 2 := by
            rw [← innerSL_apply_norm (𝕜 := ℝ), ← variance_dual_stdGaussian,
              variance_eq_integral (innerSL ℝ (v s - v t)).continuous.measurable.aemeasurable,
              integral_strongDual_stdGaussian]; simp
    rw [hint_sq, Real.sqrt_sq (norm_nonneg _)]
  · let Φ : EuclideanSpace ℝ T → ℝ := fun z ↦ H.sup' hH (fun t ↦ z t)
    have hΦ_cont : Continuous Φ :=
      Continuous.finset_sup'_apply hH fun t _ ↦ (EuclideanSpace.proj t).continuous
    have hZ_int_fn : ∫ ω, H.sup' hH (fun t ↦ X t ω) ∂P = ∫ ω, Φ (Z ω) ∂P := rfl
    rw [hZ_int_fn, ← integral_map hZ.aemeasurable hΦ_cont.aestronglyMeasurable, hmap_eq,
      integral_map A.continuous.measurable.aemeasurable hΦ_cont.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun g ↦
      Finset.sup'_congr hH rfl fun t _ ↦ (hinner t g).symm)

/-- First universal constant `512` in Sudakov minoration on separated balls (`Prop. 2.4.9`). -/
def sudakovBallConst1 : ℝ := 512

lemma sudakovBallConst1_def : sudakovBallConst1 = 512 := rfl

lemma sudakovBallConst1_pos : 0 < sudakovBallConst1 := by unfold sudakovBallConst1; norm_num

/-- Second universal constant `4` in Sudakov minoration on separated balls (`Prop. 2.4.9`). -/
def sudakovBallConst2 : ℝ := 4

lemma sudakovBallConst2_def : sudakovBallConst2 = 4 := rfl

lemma sudakovBallConst2_pos : 0 < sudakovBallConst2 := by unfold sudakovBallConst2; norm_num

/-- **Improved Sudakov minoration on separated balls** for a general centered `IsGaussianProcess`.
-/
theorem sudakov_minoration_balls_isGaussianProcess
    {T Ω : Type*} [DecidableEq T] [Finite T] [MetricSpace T] [MeasurableSpace Ω]
    {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hmean : ∀ t : T, ∫ ω, X t ω ∂P = 0)
    (hmetric : ∀ s t : T, dist s t = √(∫ ω, (X s ω - X t ω) ^ 2 ∂P))
    {m : ℕ} (hm : 1 ≤ m) (t_pt : Fin m → T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hsep : ∀ ℓ ℓ' : Fin m, ℓ ≠ ℓ' → a ≤ dist (t_pt ℓ) (t_pt ℓ'))
    (H : Fin m → Finset T) (hH : ∀ ℓ, (H ℓ).Nonempty)
    (hball : ∀ ℓ, ∀ s ∈ H ℓ, s ∈ Metric.closedBall (t_pt ℓ) b)
    {h_univ : (Finset.univ : Finset (Fin m)).Nonempty}
    {hU : (Finset.univ.biUnion H).Nonempty} :
    ((a / sudakovBallConst1) * √(Real.logb 2 m) -
        sudakovBallConst2 * b * √(Real.logb 2 m) +
        Finset.univ.inf' h_univ (fun ℓ ↦ ∫ ω, (H ℓ).sup' (hH ℓ) (fun s ↦ X s ω) ∂P) ≤
      ∫ ω, (Finset.univ.biUnion H).sup' hU (fun s ↦ X s ω) ∂P) ∧
    (b ≤ a / (2 * sudakovBallConst1 * sudakovBallConst2) →
      (a / (2 * sudakovBallConst1)) * √(Real.logb 2 m) +
        Finset.univ.inf' h_univ (fun ℓ ↦ ∫ ω, (H ℓ).sup' (hH ℓ) (fun s ↦ X s ω) ∂P) ≤
      ∫ ω, (Finset.univ.biUnion H).sup' hU (fun s ↦ X s ω) ∂P) := by
  let _ : Fintype T := Fintype.ofFinite T; classical
  obtain ⟨v, hv_norm, hv_sup⟩ := exists_isometric_inner_stdGaussian_of_isGaussianProcess hX hmean
  have hv_dist : ∀ s t : T, ‖v s - v t‖ = dist s t :=
    fun s t ↦ (hv_norm s t).trans (hmetric s t).symm
  let A : Fin m → Finset (EuclideanSpace ℝ T) := fun ℓ ↦ (H ℓ).image v
  have hAne : ∀ ℓ, (A ℓ).Nonempty := fun ℓ ↦ (hH ℓ).image v
  have hwidth_eq : ∀ ℓ : Fin m,
      ∫ ω, (H ℓ).sup' (hH ℓ) (fun s ↦ X s ω) ∂P = gaussianWidthFinset (A ℓ) := fun ℓ ↦ by
    rw [hv_sup (H ℓ) (hH ℓ), gaussianWidthFinset_of_nonempty (hAne ℓ)]
    exact integral_congr_ae (ae_of_all _ fun g ↦
      (Finset.sup'_image (hAne ℓ) (g := fun u ↦ ⟪u, g⟫)).symm)
  have hU_width : ∫ ω, (Finset.univ.biUnion H).sup' hU (fun s ↦ X s ω) ∂P =
      gaussianWidthFinset (Finset.univ.biUnion A) := by
    have hUne : (Finset.univ.biUnion A).Nonempty :=
      (hAne ⟨0, by omega⟩).mono (Finset.subset_biUnion_of_mem A (Finset.mem_univ _))
    rw [hv_sup (Finset.univ.biUnion H) hU, gaussianWidthFinset_of_nonempty hUne]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    exact (Finset.sup'_image (hU.image v) (g := fun u ↦ ⟪u, g⟫)).symm.trans
      (by congr 1; exact Finset.biUnion_image)
  have hpart1 : (a / sudakovBallConst1) * √(Real.logb 2 m) -
      sudakovBallConst2 * b * √(Real.logb 2 m) +
      Finset.univ.inf' h_univ (fun ℓ ↦ gaussianWidthFinset (A ℓ)) ≤
      gaussianWidthFinset (Finset.univ.biUnion A) := by
    rcases eq_or_lt_of_le hm with hm1 | hm2
    · subst hm1
      simp only [Nat.cast_one, Real.logb_one, Real.sqrt_zero, mul_zero, sub_self, zero_add]
      let ℓ₀ : Fin 1 := ⟨0, by omega⟩
      exact (Finset.inf'_le (fun ℓ ↦ gaussianWidthFinset (A ℓ)) (Finset.mem_univ ℓ₀)).trans
        (gaussianWidthFinset_mono (Finset.subset_biUnion_of_mem A (Finset.mem_univ ℓ₀)))
    · let _ : NeZero m := ⟨by omega⟩
      let x : Fin m → EuclideanSpace ℝ T := fun ℓ ↦ v (t_pt ℓ)
      have hsud := sudakov_minoration_inner hm2 ha x fun i j hij ↦
        (hsep i j hij).trans_eq (hv_dist (t_pt i) (t_pt j)).symm
      have hconc := integral_sup'_gaussianWidthFinset_sub_le A hAne x hb.le fun i u hu ↦ by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
        rw [hv_dist]; exact Metric.mem_closedBall.mp (hball i s hs)
      let Z_dev : EuclideanSpace ℝ T → ℝ := fun g ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ gaussianWidthFinset (A i) - (A i).sup' (hAne i) (fun u ↦ ⟪u - x i, g⟫))
      have hx_int : Integrable (fun g ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫))
          (stdGaussian (EuclideanSpace ℝ T)) :=
        integrable_finset_sup' _ fun i _ ↦
          (TauCeti.Probability.memLp_inner_stdGaussian (x i) 1 (by simp)).integrable le_rfl
      have hZ_int : Integrable Z_dev (stdGaussian (EuclideanSpace ℝ T)) :=
        integrable_finset_sup' _ fun i _ ↦ (integrable_const _).sub <|
          integrable_finset_sup' _ fun u _ ↦
            (TauCeti.Probability.memLp_inner_stdGaussian (u - x i) 1 (by simp)).integrable le_rfl
      set w_min : ℝ := Finset.univ.inf' h_univ (fun ℓ ↦ gaussianWidthFinset (A ℓ))
      have hUne : (Finset.univ.biUnion A).Nonempty :=
        (hAne ⟨0, by omega⟩).mono (Finset.subset_biUnion_of_mem A (Finset.mem_univ _))
      have hcomb : (∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫)
            ∂stdGaussian (EuclideanSpace ℝ T)) + w_min -
          ∫ g, Z_dev g ∂stdGaussian (EuclideanSpace ℝ T) ≤
          gaussianWidthFinset (Finset.univ.biUnion A) := by
        rw [gaussianWidthFinset_of_nonempty hUne]
        have hadd_int := hx_int.add (integrable_const w_min)
        have hrew : ∫ g, ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫) + w_min) -
              Z_dev g) ∂stdGaussian (EuclideanSpace ℝ T) =
            (∫ g, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫)
              ∂stdGaussian (EuclideanSpace ℝ T)) + w_min -
            ∫ g, Z_dev g ∂stdGaussian (EuclideanSpace ℝ T) := by
          have hsub : Integrable (fun g ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫) +
              w_min) (stdGaussian (EuclideanSpace ℝ T)) := hadd_int
          rw [integral_sub hsub hZ_int, integral_add hx_int (integrable_const w_min),
            integral_const, probReal_univ, one_smul]
        rw [← hrew]
        refine integral_mono (hadd_int.sub hZ_int) (integrable_finset_sup' _ fun u _ ↦
          (TauCeti.Probability.memLp_inner_stdGaussian u 1 (by simp)).integrable le_rfl) fun g ↦ ?_
        obtain ⟨i₀, hi₀, hi₀_eq⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ ⟪x i, g⟫)
        obtain ⟨u₀, hu₀, hu₀_eq⟩ := Finset.exists_mem_eq_sup' (hAne i₀) (fun u ↦ ⟪u - x i₀, g⟫)
        have hshift : ⟪x i₀, g⟫ + (A i₀).sup' (hAne i₀) (fun u ↦ ⟪u - x i₀, g⟫) ≤
            (Finset.univ.biUnion A).sup' hUne (fun u ↦ ⟪u, g⟫) := by
          rw [hu₀_eq, inner_sub_left]
          linarith [Finset.le_sup' (fun u ↦ ⟪u, g⟫) (Finset.mem_biUnion.mpr ⟨i₀, hi₀, hu₀⟩)]
        linarith [Finset.inf'_le (fun ℓ ↦ gaussianWidthFinset (A ℓ)) hi₀,
          Finset.le_sup' (f := fun i ↦ gaussianWidthFinset (A i) -
            (A i).sup' (hAne i) (fun u ↦ ⟪u - x i, g⟫)) hi₀]
      have hlogm_eq : Real.log m = Real.log 2 * Real.logb 2 m := by
        rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
      have hsud' : (a / sudakovBallConst1) * √(Real.logb 2 m) ≤
          (1 / (256 * Real.sqrt 2)) * a * √(Real.log m) := by
        unfold sudakovBallConst1; rw [hlogm_eq, Real.sqrt_mul (Real.log_nonneg one_le_two)]
        have hsq_half : (Real.sqrt 2)⁻¹ ≤ √(Real.log 2) := by
          rw [← Real.sqrt_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
          exact Real.sqrt_le_sqrt (by linarith [Real.log_two_gt_d9])
        have h1 : (1 / 512 : ℝ) ≤ (1 / (256 * Real.sqrt 2)) * √(Real.log 2) := by
          have : (1 / (256 * Real.sqrt 2)) * (Real.sqrt 2)⁻¹ = 1 / 512 := by
            field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
            rw [Real.sq_sqrt zero_le_two]; norm_num
          nlinarith [show 0 ≤ 1 / (256 * Real.sqrt 2) by positivity]
        nlinarith [mul_nonneg ha (Real.sqrt_nonneg (Real.logb 2 m))]
      have hconc' : (Real.pi / Real.sqrt 2) * b * √(Real.log (2 * m)) ≤
          sudakovBallConst2 * b * √(Real.logb 2 m) := by
        unfold sudakovBallConst2
        have h2m_le : (2 * m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
          exact_mod_cast (by rwa [sq])
        have hlog_2m : Real.log (2 * m) ≤ 2 * Real.log 2 * Real.logb 2 m :=
          (Real.log_le_log (by positivity) h2m_le).trans_eq
            (by rw [Real.log_pow, hlogm_eq]; norm_num; ring)
        have h2log2_le : 2 * Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
        have hsq_le : √(Real.log (2 * m)) ≤ Real.sqrt 2 * √(Real.logb 2 m) :=
          (Real.sqrt_le_sqrt hlog_2m).trans <|
            (Real.sqrt_mul (by positivity) _).trans_le <|
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2log2_le) (Real.sqrt_nonneg _)
        have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
        calc (Real.pi / Real.sqrt 2) * b * √(Real.log (2 * m))
            ≤ (Real.pi / Real.sqrt 2) * b * (Real.sqrt 2 * √(Real.logb 2 m)) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
          _ = Real.pi * (b * √(Real.logb 2 m)) := by
              field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
          _ ≤ 4 * b * √(Real.logb 2 m) := by
              nlinarith [mul_nonneg hb.le (Real.sqrt_nonneg (Real.logb 2 m))]
      linarith
  rw [Finset.inf'_congr h_univ rfl fun ℓ _ ↦ hwidth_eq ℓ, hU_width]
  refine ⟨hpart1, fun hb_small ↦ ?_⟩
  have hc1 := sudakovBallConst1_pos; have hc2 := sudakovBallConst2_pos
  have hmul : sudakovBallConst2 * b ≤ a / (2 * sudakovBallConst1) := by
    have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * sudakovBallConst1 * sudakovBallConst2)).mp
      hb_small
    rw [le_div_iff₀ (by positivity)]; linarith
  have hhalf :
      a / sudakovBallConst1 - a / (2 * sudakovBallConst1) = a / (2 * sudakovBallConst1) := by
    field_simp [hc1.ne']; ring
  nlinarith [Real.sqrt_nonneg (Real.logb 2 m)]

/-- Universal constant `2 * ferniqueTalagrandUpperConst` in Talagrand's Gaussian lower bound. -/
def ferniqueGaussianLowerConst : ℝ := ferniqueGammaLowerConst * ferniqueTalagrandUpperConst

lemma ferniqueGaussianLowerConst_def :
    ferniqueGaussianLowerConst = ferniqueGammaLowerConst * ferniqueTalagrandUpperConst := rfl

lemma ferniqueGaussianLowerConst_pos : 0 < ferniqueGaussianLowerConst :=
  mul_pos ferniqueGammaLowerConst_pos ferniqueTalagrandUpperConst_pos

/-- **Talagrand's majorizing measure lower bound** for any centered `IsGaussianProcess` on a finite
nonempty metric space whose metric equals the `L²` increment distance. -/
theorem iInf_iSup_ferniqueIntegral_le_const_mul_integral_sup'_of_isGaussianProcess
    {T Ω : Type*} [Fintype T] [Nonempty T] [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hmean : ∀ t : T, ∫ ω, X t ω ∂P = 0)
    (hmetric : ∀ s t : T, dist s t = √(∫ ω, (X s ω - X t ω) ^ 2 ∂P)) :
    (⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t : T, ferniqueIntegral μ t).toReal ≤
      ferniqueGaussianLowerConst *
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun t ↦ X t ω) ∂P := by
  classical
  obtain ⟨v, hv_norm, hv_sup⟩ := exists_isometric_inner_stdGaussian_of_isGaussianProcess hX hmean
  have hv_dist : ∀ s t : T, dist (v s) (v t) = dist s t := fun s t ↦ by
    rw [dist_eq_norm, hv_norm, hmetric]
  have hv_inj : Function.Injective v := fun s t hst ↦
    eq_of_dist_eq_zero (by rw [← hv_dist, hst, dist_self])
  let t₀ : T := Classical.arbitrary T
  let g_inv : EuclideanSpace ℝ T → T := fun y ↦ if hy : y ∈ Set.range v then hy.choose else t₀
  have hgv : ∀ t : T, g_inv (v t) = t := fun t ↦ by
    have hm : v t ∈ Set.range v := ⟨t, rfl⟩
    simp only [g_inv, dite_eq_left hm]; exact hv_inj hm.choose_spec
  let A_fin : Finset (EuclideanSpace ℝ T) := Finset.univ.image v
  have hA_ne : A_fin.Nonempty := Finset.univ_nonempty.image v
  have himg_eq : g_inv '' (A_fin : Set (EuclideanSpace ℝ T)) = Set.univ := by
    ext t; simp only [A_fin, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image,
      Set.mem_range, Set.mem_univ, iff_true]; exact ⟨v t, ⟨t, rfl⟩, hgv t⟩
  have hgam_le :
      gamma2 (Set.univ : Set T) dist ≤ gamma2 (A_fin : Set (EuclideanSpace ℝ T)) dist := by
    rw [← himg_eq]
    simpa only [one_mul] using gamma2_le_of_lipschitz (L := 1) zero_le_one
      (fun y₁ hy₁ y₂ hy₂ ↦ by
        obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₁)
        obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₂)
        rw [hgv s₁, hgv s₂, ← hv_dist, one_mul])
      (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite A_fin.finite_toSet).ne
  have hwidth_eq : gaussianWidthFinset A_fin =
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun t ↦ X t ω) ∂P := by
    rw [gaussianWidthFinset_of_nonempty hA_ne, hv_sup Finset.univ Finset.univ_nonempty]
    exact integral_congr_ae (ae_of_all _ fun g ↦
      Finset.sup'_image hA_ne (g := fun u ↦ ⟪u, g⟫))
  have hlow := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (isPseudoQuasiMetric_dist.ennrealGamma2_lt_top_of_finite Set.finite_univ).ne)
    (iInf_iSup_ferniqueIntegral_le_const_mul_ennrealGamma2 (T := T))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ferniqueGammaLowerConst_pos.le,
    ← gamma2_def] at hlow
  unfold ferniqueGaussianLowerConst
  calc (⨅ (μ : Measure T) (_ : IsProbabilityMeasure μ), ⨆ t : T, ferniqueIntegral μ t).toReal
      ≤ ferniqueGammaLowerConst * gamma2 (Set.univ : Set T) dist := hlow
    _ ≤ ferniqueGammaLowerConst * (ferniqueTalagrandUpperConst * gaussianWidthFinset A_fin) :=
        mul_le_mul_of_nonneg_left (hgam_le.trans (gamma2_le_const_mul_gaussianWidthFinset A_fin))
          ferniqueGammaLowerConst_pos.le
    _ = _ := by rw [hwidth_eq, mul_assoc]

end GaussianProcessRealization

/-! ### 3. Base-Case and Zero-Measure Sharpness Witnesses on Two-Point Spaces (`Fin 2`) -/

section Witnesses

/-- On any `2`-point discrete `{0, 1}` metric space, the uniform probability measure
`(2⁻¹) • dirac t₀ + (2⁻¹) • dirac t₁` satisfies `ferniqueIntegral = 1` at every point. -/
theorem ferniqueIntegral_uniform_two_point {T : Type*} [DecidableEq T] [Finite T] [MetricSpace T]
    [MeasurableSpace T] [BorelSpace T] {t₀ t₁ : T} (hne : t₀ ≠ t₁)
    (htwo : ∀ x : T, x = t₀ ∨ x = t₁)
    (hdist : ∀ x y : T, dist x y = if x = y then 0 else 1) (x : T) :
    ferniqueIntegral
      (Measure.sum fun b : Bool ↦ (2 : ℝ≥0∞)⁻¹ • Measure.dirac (if b then t₀ else t₁)) x = 1 := by
  classical
  have hD : Metric.diam (Set.univ : Set T) = 1 := le_antisymm
    (Metric.diam_le_of_forall_dist_le zero_le_one fun u _ v _ ↦ by
      rw [hdist u v]; split_ifs <;> norm_num)
    (by
      have h01 : (1 : ℝ) = dist t₀ t₁ := by rw [hdist t₀ t₁]; simp [hne]
      rw [h01]; exact Metric.dist_le_diam_of_mem Set.finite_univ.isBounded trivial trivial)
  let μ : Measure T :=
    Measure.sum fun b : Bool ↦ (2 : ℝ≥0∞)⁻¹ • Measure.dirac (if b then t₀ else t₁)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.sum_apply_of_countable, smul_apply, measure_univ, smul_eq_mul, mul_one,
      tsum_fintype, Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two⟩
  rw [← ferniqueIntegral_Ioo_eq, hD]
  have hcongr : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ferniqueIntegrand μ x ε = 1 := fun ε hε ↦ by
    have hball : Metric.closedBall x ε = {x} := by
      ext y; simp only [Metric.mem_closedBall, Set.mem_singleton_iff, hdist y x]
      by_cases hxy : y = x
      · simp [hxy, hε.1.le]
      · simp [hxy, not_le.mpr hε.2]
    have hm : μ (Metric.closedBall x ε) = (2 : ℝ≥0∞)⁻¹ := by
      rw [hball]; simp only [μ, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
        tsum_fintype, Fintype.sum_bool, Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
      rcases htwo x with rfl | rfl <;> simp [hne, hne.symm]
    have hne0 : μ (Metric.closedBall x ε) ≠ 0 := by rw [hm]; norm_num
    have hreal : μ.real (Metric.closedBall x ε) = 1 / 2 := by simp [Measure.real, hm]
    rw [ferniqueIntegrand_of_measure_ne_zero hne0, hreal, one_div_one_div,
      Real.logb_self_eq_one one_lt_two, Real.sqrt_one, ENNReal.ofReal_one]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const, Real.volume_Ioo]; simp

/-- Zero-measure ball sharpness on a `2`-point discrete `{0, 1}` metric space:
`ferniqueIntegral (Measure.dirac t₀) t₁ = ⊤`. -/
theorem ferniqueIntegral_dirac_two_point_eq_top {T : Type*} [DecidableEq T] [Finite T]
    [MetricSpace T] [MeasurableSpace T] [BorelSpace T] {t₀ t₁ : T} (hne : t₀ ≠ t₁)
    (hdist : ∀ x y : T, dist x y = if x = y then 0 else 1) :
    ferniqueIntegral (Measure.dirac t₀) t₁ = ⊤ := by
  classical
  have hD : Metric.diam (Set.univ : Set T) = 1 := le_antisymm
    (Metric.diam_le_of_forall_dist_le zero_le_one fun u _ v _ ↦ by
      rw [hdist u v]; split_ifs <;> norm_num)
    (by
      have h01 : (1 : ℝ) = dist t₀ t₁ := by rw [hdist t₀ t₁]; simp [hne]
      rw [h01]; exact Metric.dist_le_diam_of_mem Set.finite_univ.isBounded trivial trivial)
  rw [← ferniqueIntegral_Ioo_eq, hD]
  have hcongr : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ferniqueIntegrand (Measure.dirac t₀) t₁ ε = ⊤ :=
    fun ε hε ↦ ferniqueIntegrand_of_measure_eq_zero <| by
      have h0_out : t₀ ∉ Metric.closedBall t₁ ε := by
        rw [Metric.mem_closedBall, hdist t₀ t₁]; simp [hne, not_le.mpr hε.2]
      simp [Measure.dirac_apply' _ (Set.toFinite _).measurableSet, h0_out]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const, Real.volume_Ioo]; simp

/-- Concrete witness under standard Lean axioms on `Fin 2` with the discrete `{0, 1}` metric:
  uniform probability
measure achieves `ferniqueIntegral = 1`, while `Measure.dirac 0` at `1` evaluates to `⊤`. -/
theorem exists_fin_two_ferniqueIntegral_witness :
    ∃ ms : MetricSpace (Fin 2),
      ms.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Fin 2)) ∧
      (∀ i j : Fin 2, @dist (Fin 2) ms.toDist i j = if i = j then 0 else 1) ∧
      (∀ i : Fin 2,
        @ferniqueIntegral (Fin 2) ms.toPseudoMetricSpace inferInstance
          (Measure.sum fun b : Bool ↦
            (2 : ℝ≥0∞)⁻¹ • Measure.dirac (if b then (0 : Fin 2) else 1)) i = 1) ∧
      @ferniqueIntegral (Fin 2) ms.toPseudoMetricSpace inferInstance
        (Measure.dirac (0 : Fin 2)) 1 = ⊤ := by
  let d : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
  let ms : MetricSpace (Fin 2) := MetricSpace.ofDistTopology d (fun x ↦ by simp [d])
    (fun x y ↦ by fin_cases x <;> fin_cases y <;> simp [d])
    (fun x y z ↦ by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [d])
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ by
        have : x = y := by by_contra hne; simp [d, hne] at hy; linarith
        rwa [← this]⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun x y h0 ↦ by by_contra hne; simp [d, hne] at h0)
  have hbs : @BorelSpace (Fin 2) ms.toUniformSpace.toTopologicalSpace inferInstance :=
    (inferInstance : BorelSpace (Fin 2))
  exact ⟨ms, rfl, fun _ _ ↦ rfl,
    fun i ↦ @ferniqueIntegral_uniform_two_point (Fin 2) inferInstance inferInstance ms
      inferInstance hbs 0 1 (by decide) (fun x ↦ by fin_cases x <;> simp) (fun _ _ ↦ rfl) i,
    @ferniqueIntegral_dirac_two_point_eq_top (Fin 2) inferInstance inferInstance ms
      inferInstance hbs 0 1 (by decide) (fun _ _ ↦ rfl)⟩

end Witnesses

end ProbabilityTheory
