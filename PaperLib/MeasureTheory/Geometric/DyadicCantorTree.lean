/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.CantorGap

import PaperLib.MeasureTheory.Geometric.PointwiseFrostman

/-!
# Dyadic and Multi-Scale Cantor Trees

This module builds a multi-scale nested closed-interval Cantor-tree API allowing arbitrary
positive branching counts `hm : ∀ k, 0 < m k` (so degenerate steps `m k = 1` are permitted
alongside branching steps), establishes `MeasureTheory.prefixCylinder` covering bounds and
sibling-disjointness ball-counting estimates, proves the multi-scale Cantor-tree Mass Distribution
Theorem via `MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul`, and provides
positive and negative witnesses. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.prefixExtend`: canonical extension of a finite prefix to an infinite
  branching path.
- `PaperLib.MeasureTheory.cantorTreeMeasure`: pushforward probability measure on `ℝ` associated
  with a variable-branching Cantor tree.
- `PaperLib.MeasureTheory.dyadicUnitNum`, `PaperLib.MeasureTheory.dyadicUnitLeft`,
  `PaperLib.MeasureTheory.dyadicUnitRight`: integer index and endpoints for level-`k` binary
  dyadic intervals in `[0, 1]`.

## Main results

- `PaperLib.MeasureTheory.cantorTreeMeasure_range_eq_one`,
  `PaperLib.MeasureTheory.cantorTreeMeasure_iInter_iUnion_Icc_eq_one`,
  `PaperLib.MeasureTheory.cantorTreeMeasure_support_subset`: pushforward concentration on the limit
  range and Cantor intersection.
- `PaperLib.MeasureTheory.cantorTreeMeasure_le_of_prefixCover`,
  `PaperLib.MeasureTheory.cantorTreeMeasure_ball_le_of_prefixCover`,
  `PaperLib.MeasureTheory.cantorTreeMeasure_le_of_subset_iUnion_Icc`,
  `PaperLib.MeasureTheory.card_prefix_inter_ball_le_of_disjoint_Ioo`,
  `PaperLib.MeasureTheory.cantorTreeMeasure_ball_le_of_disjoint_Ioo`: prefix-cylinder covering
  bounds and sibling-disjoint ball-counting estimates.
- `PaperLib.MeasureTheory.ofReal_le_dimH_of_cantorTree_ball_count_pointwise`,
  `PaperLib.MeasureTheory.ofReal_le_dimH_of_cantorTree_ball_count`,
  `PaperLib.MeasureTheory.ofReal_le_dimH_of_cantorTree_disjoint_Ioo`,
  `PaperLib.MeasureTheory.ofReal_le_dimH_of_cantorTree_disjoint_Icc`: multi-scale Cantor-tree Mass
  Distribution Theorems.
- `PaperLib.MeasureTheory.one_le_dimH_Icc_of_dyadicCantorTree`,
  `PaperLib.MeasureTheory.cantorTreeMeasure_singlePath_eq_dirac`,
  `PaperLib.MeasureTheory.not_cantorTree_ball_count_singlePath`,
  `PaperLib.MeasureTheory.not_ofReal_le_dimH_singlePath`: binary dyadic `[0, 1]` and single-path
  `m k = 1` witnesses.

## References

- K. J. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 2nd ed., Wiley,
  2003, Chapter 4. DOI: `10.1002/0470013850`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, 1995. DOI: `10.1017/CBO9780511623813`,
  ISBN `0-521-46576-1`.
-/

public section

open Filter Set
open _root_.MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

section PrefixExtension

/-- Canonical extension of a length-`k` path prefix `p : ∀ j : Fin k, Fin (m j)` to an infinite
path in `∀ j : ℕ, Fin (m j)`, padding coordinates `j ≥ k` with `⟨0, hm j⟩`. -/
@[expose] def prefixExtend {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) {k : ℕ}
    (p : ∀ j : Fin k, Fin (m j)) (j : ℕ) : Fin (m j) :=
  if hj : j < k then p ⟨j, hj⟩ else ⟨0, hm j⟩

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.prefixExtend`. -/
lemma prefixExtend_def {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) {k : ℕ}
    (p : ∀ j : Fin k, Fin (m j)) (j : ℕ) :
    prefixExtend hm p j = if hj : j < k then p ⟨j, hj⟩ else ⟨0, hm j⟩ := rfl

/-- Evaluation of `PaperLib.MeasureTheory.prefixExtend` strictly before the prefix length `k`. -/
@[simp, grind =]
lemma prefixExtend_apply_lt {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) {k : ℕ}
    (p : ∀ j : Fin k, Fin (m j)) {j : ℕ} (hj : j < k) :
    prefixExtend hm p j = p ⟨j, hj⟩ := by
  simp [prefixExtend_def, hj]

/-- Evaluation of `PaperLib.MeasureTheory.prefixExtend` at or beyond the prefix length `k`. -/
@[simp]
lemma prefixExtend_apply_ge {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) {k : ℕ}
    (p : ∀ j : Fin k, Fin (m j)) {j : ℕ} (hj : k ≤ j) :
    prefixExtend hm p j = ⟨0, hm j⟩ := by
  simp [prefixExtend_def, not_lt.mpr hj]

/-- Restricting `PaperLib.MeasureTheory.prefixExtend hm p` back to `Fin k` recovers `p`. -/
lemma prefixExtend_restrict {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) {k : ℕ}
    (p : ∀ j : Fin k, Fin (m j)) :
    (fun j : Fin k ↦ prefixExtend hm p j.1) = p := by
  ext j; simp

/-- Membership in the prefix cylinder of `PaperLib.MeasureTheory.prefixExtend hm p` holds if and
only if the length-`k` restriction equals `p`. -/
lemma mem_prefixCylinder_prefixExtend_iff {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) {k : ℕ}
    {p : ∀ j : Fin k, Fin (m j)} {ω : ∀ j : ℕ, Fin (m j)} :
    ω ∈ prefixCylinder k (prefixExtend hm p) ↔ (fun j : Fin k ↦ ω j.1) = p := by
  simp only [mem_prefixCylinder_iff]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j hj ↦ ?_⟩
  · simpa [prefixExtend_apply_lt hm p j.2] using h j.1 j.2
  · rw [prefixExtend_apply_lt hm p hj, ← h]

/-- Distinct length-`k` prefixes have extensions differing strictly before `k`. -/
lemma prefixExtend_ne_of_ne {m : ℕ → ℕ} (hm : ∀ j, 0 < m j) {k : ℕ}
    {p q : ∀ j : Fin k, Fin (m j)} (hpq : p ≠ q) :
    ∃ j < k, prefixExtend hm p j ≠ prefixExtend hm q j := by
  have hex : ∃ j : Fin k, p j ≠ q j := by
    by_contra h
    push Not at h
    exact hpq (funext h)
  obtain ⟨j, hj⟩ := hex
  refine ⟨j.1, j.2, ?_⟩
  simpa [prefixExtend_apply_lt hm p j.2, prefixExtend_apply_lt hm q j.2] using hj

end PrefixExtension

section CantorTreeMeasure

variable {m : ℕ → ℕ} {a b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ}

/-- The pushforward measure `(uniformBranchMeasure m hm).map (cantorTreeLimit a)` on `ℝ`
associated with a variable-branching Cantor tree (`hm : ∀ k, 0 < m k`). -/
@[expose] noncomputable def cantorTreeMeasure (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
    (a : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ) : Measure ℝ :=
  (uniformBranchMeasure m hm).map (cantorTreeLimit a)

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.cantorTreeMeasure`. -/
lemma cantorTreeMeasure_def (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
    (a : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ) :
    cantorTreeMeasure m hm a = (uniformBranchMeasure m hm).map (cantorTreeLimit a) := rfl

/-- The Cantor-tree pushforward measure `PaperLib.MeasureTheory.cantorTreeMeasure` is a
probability measure on `ℝ` for every positive branching sequence `hm : ∀ k, 0 < m k`. -/
instance instIsProbabilityMeasureCantorTreeMeasure (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
    (a : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ) :
    IsProbabilityMeasure (cantorTreeMeasure m hm a) := by
  rw [cantorTreeMeasure_def]; infer_instance

/-- Evaluation of `PaperLib.MeasureTheory.cantorTreeMeasure` on measurable subsets of `ℝ` under the
nested-interval and prefix-dependence hypotheses. -/
lemma cantorTreeMeasure_apply (hm : ∀ k, 0 < m k) (hle : ∀ k ω, a k ω ≤ b k ω)
    (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω) (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {S : Set ℝ} (hS : MeasurableSet S) :
    cantorTreeMeasure m hm a S = uniformBranchMeasure m hm (cantorTreeLimit a ⁻¹' S) := by
  rw [cantorTreeMeasure_def,
    Measure.map_apply (measurable_cantorTreeLimit hm hle ha_mono hb_anti ha_dep) hS]

/-- Under nested-interval and prefix-dependence hypotheses with `hm : ∀ k, 0 < m k`,
`PaperLib.MeasureTheory.cantorTreeMeasure` assigns mass `1` to
`Set.range (cantorTreeLimit a)`. -/
theorem cantorTreeMeasure_range_eq_one (hm : ∀ k, 0 < m k) (hle : ∀ k ω, a k ω ≤ b k ω)
    (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω) (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω') :
    cantorTreeMeasure m hm a (Set.range (cantorTreeLimit a)) = 1 := by
  have hf_meas := measurable_cantorTreeLimit hm hle ha_mono hb_anti ha_dep
  refine le_antisymm prob_le_one ?_
  calc
    (1 : ℝ≥0∞) = uniformBranchMeasure m hm Set.univ := measure_univ.symm
    _ = uniformBranchMeasure m hm (cantorTreeLimit a ⁻¹' Set.range (cantorTreeLimit a)) := by
        rw [Set.preimage_range]
    _ ≤ cantorTreeMeasure m hm a (Set.range (cantorTreeLimit a)) :=
        Measure.le_map_apply hf_meas.aemeasurable _

/-- Any subset `S ⊆ ℝ` (not necessarily measurable) containing `Set.range (cantorTreeLimit a)` has
`PaperLib.MeasureTheory.cantorTreeMeasure` mass `1`. -/
theorem cantorTreeMeasure_eq_one_of_range_subset (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {S : Set ℝ} (hrange : Set.range (cantorTreeLimit a) ⊆ S) :
    cantorTreeMeasure m hm a S = 1 :=
  le_antisymm prob_le_one
    ((cantorTreeMeasure_range_eq_one hm hle ha_mono hb_anti ha_dep).symm.trans_le
      (measure_mono hrange))

/-- Under nested-interval and prefix-dependence hypotheses with `hm : ∀ k, 0 < m k`,
`PaperLib.MeasureTheory.cantorTreeMeasure` assigns mass `1` to the Cantor intersection
`⋂ k, ⋃ ω, Set.Icc (a k ω) (b k ω)`. -/
theorem cantorTreeMeasure_iInter_iUnion_Icc_eq_one (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω') :
    cantorTreeMeasure m hm a
      (⋂ k : ℕ, ⋃ ω : ∀ j : ℕ, Fin (m j), Set.Icc (a k ω) (b k ω)) = 1 :=
  cantorTreeMeasure_eq_one_of_range_subset hm hle ha_mono hb_anti ha_dep (by
    rintro x ⟨ω, rfl⟩
    exact Set.mem_iInter.mpr fun k ↦
      Set.mem_iUnion.mpr ⟨ω, cantorTreeLimit_mem_Icc hle ha_mono hb_anti ω k⟩)

/-- Any superset `S ⊆ ℝ` of the Cantor intersection `⋂ k, ⋃ ω, Set.Icc (a k ω) (b k ω)` has
`PaperLib.MeasureTheory.cantorTreeMeasure` mass `1`. -/
theorem cantorTreeMeasure_support_subset (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {S : Set ℝ}
    (hsub : (⋂ k : ℕ, ⋃ ω : ∀ j : ℕ, Fin (m j), Set.Icc (a k ω) (b k ω)) ⊆ S) :
    cantorTreeMeasure m hm a S = 1 :=
  le_antisymm prob_le_one
    ((cantorTreeMeasure_iInter_iUnion_Icc_eq_one hm hle ha_mono hb_anti ha_dep).symm.trans_le
      (measure_mono hsub))

/-- Any superset `S ⊆ ℝ` of the Cantor intersection `⋂ k, ⋃ ω, Set.Icc (a k ω) (b k ω)` has
nonzero `PaperLib.MeasureTheory.cantorTreeMeasure` mass. -/
theorem cantorTreeMeasure_support_subset_ne_zero (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {S : Set ℝ}
    (hsub : (⋂ k : ℕ, ⋃ ω : ∀ j : ℕ, Fin (m j), Set.Icc (a k ω) (b k ω)) ⊆ S) :
    cantorTreeMeasure m hm a S ≠ 0 := by
  rw [cantorTreeMeasure_support_subset hm hle ha_mono hb_anti ha_dep hsub]
  exact one_ne_zero

end CantorTreeMeasure

section PrefixCoverBounds

variable {m : ℕ → ℕ} {a b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ}

private lemma mul_prod_range_inv_eq_ofReal_div (hm : ∀ k, 0 < m k) (n k : ℕ) :
    (n : ℝ≥0∞) * (∏ j ∈ Finset.range k, (m j : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal ((n : ℝ) / (∏ j ∈ Finset.range k, (m j : ℝ))) := by
  let P : ℝ := ∏ j ∈ Finset.range k, (m j : ℝ)
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hm j)
  have hprod_eq : (∏ j ∈ Finset.range k, (m j : ℝ≥0∞)) = ENNReal.ofReal P := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  rw [hprod_eq, ← ENNReal.ofReal_inv_of_pos hP_pos, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← div_eq_mul_inv]

private lemma cantorTreeLimit_mem_Icc_prefixExtend (hm : ∀ j, 0 < m j)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω) {k : ℕ}
    (ha_dep_k : ∀ ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    (hb_dep_k : ∀ ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω')
    (ω : ∀ j : ℕ, Fin (m j)) :
    cantorTreeLimit a ω ∈
      Set.Icc (a k (prefixExtend hm fun i : Fin k ↦ ω i.1))
        (b k (prefixExtend hm fun i : Fin k ↦ ω i.1)) := by
  have hmem := cantorTreeLimit_mem_Icc hle ha_mono hb_anti ω k
  have hpre : ∀ j < k, ω j = prefixExtend hm (fun i : Fin k ↦ ω i.1) j :=
    fun j hj ↦ (prefixExtend_apply_lt hm (fun i : Fin k ↦ ω i.1) hj).symm
  rwa [ha_dep_k ω _ hpre, hb_dep_k ω _ hpre] at hmem

/-- Prefix-cylinder covering upper bound for `PaperLib.MeasureTheory.cantorTreeMeasure` on a
measurable set `U ⊆ ℝ`, assuming `Measurable (cantorTreeLimit a)`. -/
theorem cantorTreeMeasure_le_of_measurable_prefixCover (hm : ∀ k, 0 < m k)
    (hf : Measurable (cantorTreeLimit a)) {U : Set ℝ} (hU : MeasurableSet U)
    {k : ℕ} (F : Finset (∀ j : Fin k, Fin (m j)))
    (hcov : ∀ ω : ∀ j : ℕ, Fin (m j),
      cantorTreeLimit a ω ∈ U → (fun j : Fin k ↦ ω j.1) ∈ F) :
    cantorTreeMeasure m hm a U ≤
      (F.card : ℝ≥0∞) * (∏ j ∈ Finset.range k, (m j : ℝ≥0∞))⁻¹ := by
  have hsub : cantorTreeLimit a ⁻¹' U ⊆ ⋃ p ∈ F, prefixCylinder k (prefixExtend hm p) := by
    intro ω hω
    exact Set.mem_biUnion (hcov ω hω)
      ((mem_prefixCylinder_prefixExtend_iff hm).mpr rfl)
  calc
    cantorTreeMeasure m hm a U
        = uniformBranchMeasure m hm (cantorTreeLimit a ⁻¹' U) := by
          rw [cantorTreeMeasure_def, Measure.map_apply hf hU]
    _ ≤ uniformBranchMeasure m hm (⋃ p ∈ F, prefixCylinder k (prefixExtend hm p)) :=
        measure_mono hsub
    _ ≤ ∑ p ∈ F, uniformBranchMeasure m hm (prefixCylinder k (prefixExtend hm p)) :=
        measure_biUnion_finset_le F _
    _ = ∑ _p ∈ F, (∏ j ∈ Finset.range k, (m j : ℝ≥0∞))⁻¹ :=
        Finset.sum_congr rfl fun p _ ↦
          uniformBranchMeasure_prefixCylinder hm k (prefixExtend hm p)
    _ = (F.card : ℝ≥0∞) * (∏ j ∈ Finset.range k, (m j : ℝ≥0∞))⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Prefix-cylinder covering upper bound for `PaperLib.MeasureTheory.cantorTreeMeasure` on a
measurable set `U ⊆ ℝ` under nested-interval and prefix-dependence hypotheses. -/
theorem cantorTreeMeasure_le_of_prefixCover (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {U : Set ℝ} (hU : MeasurableSet U)
    {k : ℕ} (F : Finset (∀ j : Fin k, Fin (m j)))
    (hcov : ∀ ω : ∀ j : ℕ, Fin (m j),
      cantorTreeLimit a ω ∈ U → (fun j : Fin k ↦ ω j.1) ∈ F) :
    cantorTreeMeasure m hm a U ≤
      (F.card : ℝ≥0∞) * (∏ j ∈ Finset.range k, (m j : ℝ≥0∞))⁻¹ :=
  cantorTreeMeasure_le_of_measurable_prefixCover hm
    (measurable_cantorTreeLimit hm hle ha_mono hb_anti ha_dep) hU F hcov

/-- Prefix-cylinder covering upper bound for `PaperLib.MeasureTheory.cantorTreeMeasure` on an open
metric ball `Metric.ball x r`. -/
theorem cantorTreeMeasure_ball_le_of_prefixCover (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {x r : ℝ} {k : ℕ} (F : Finset (∀ j : Fin k, Fin (m j)))
    (hcov : ∀ ω : ∀ j : ℕ, Fin (m j),
      cantorTreeLimit a ω ∈ Metric.ball x r → (fun j : Fin k ↦ ω j.1) ∈ F) :
    cantorTreeMeasure m hm a (Metric.ball x r) ≤
      (F.card : ℝ≥0∞) * (∏ j ∈ Finset.range k, (m j : ℝ≥0∞))⁻¹ :=
  cantorTreeMeasure_le_of_prefixCover hm hle ha_mono hb_anti ha_dep
    Metric.isOpen_ball.measurableSet F hcov

/-- Prefix-cylinder covering upper bound for `PaperLib.MeasureTheory.cantorTreeMeasure` on a
closed metric ball `Metric.closedBall x r`. -/
theorem cantorTreeMeasure_closedBall_le_of_prefixCover (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {x r : ℝ} {k : ℕ} (F : Finset (∀ j : Fin k, Fin (m j)))
    (hcov : ∀ ω : ∀ j : ℕ, Fin (m j),
      cantorTreeLimit a ω ∈ Metric.closedBall x r → (fun j : Fin k ↦ ω j.1) ∈ F) :
    cantorTreeMeasure m hm a (Metric.closedBall x r) ≤
      (F.card : ℝ≥0∞) * (∏ j ∈ Finset.range k, (m j : ℝ≥0∞))⁻¹ :=
  cantorTreeMeasure_le_of_prefixCover hm hle ha_mono hb_anti ha_dep
    Metric.isClosed_closedBall.measurableSet F hcov

/-- Measure upper bound for an arbitrary (not necessarily measurable) set `U ⊆ ℝ` contained in a
finite union of level-`k` disjoint closed intervals indexed by `F`. -/
theorem cantorTreeMeasure_le_of_subset_iUnion_Icc (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {k : ℕ} (hdisj : ∀ ω ω', (∃ j < k, ω j ≠ ω' j) →
      Disjoint (Set.Icc (a k ω) (b k ω)) (Set.Icc (a k ω') (b k ω')))
    {U : Set ℝ} (F : Finset (∀ j : Fin k, Fin (m j)))
    (hU : U ⊆ ⋃ p ∈ F, Set.Icc (a k (prefixExtend hm p)) (b k (prefixExtend hm p))) :
    cantorTreeMeasure m hm a U ≤
      (F.card : ℝ≥0∞) * (∏ j ∈ Finset.range k, (m j : ℝ≥0∞))⁻¹ := by
  let T : Set ℝ := ⋃ p ∈ F, Set.Icc (a k (prefixExtend hm p)) (b k (prefixExtend hm p))
  have hT_meas : MeasurableSet T :=
    MeasurableSet.biUnion F.countable_toSet fun _ _ ↦ measurableSet_Icc
  have hcov : ∀ ω : ∀ j : ℕ, Fin (m j),
      cantorTreeLimit a ω ∈ T → (fun j : Fin k ↦ ω j.1) ∈ F := by
    intro ω hω
    rcases Set.mem_iUnion₂.mp hω with ⟨p, hpF, hmem_p⟩
    have hmem_ω := cantorTreeLimit_mem_Icc hle ha_mono hb_anti ω k
    have heq : (fun j : Fin k ↦ ω j.1) = p := by
      by_contra hne
      have hdiff : ∃ j < k, ω j ≠ prefixExtend hm p j := by
        have hex : ∃ j : Fin k, ω j.1 ≠ p j := by
          by_contra h; push Not at h; exact hne (funext h)
        obtain ⟨j, hj⟩ := hex
        exact ⟨j.1, j.2, by simpa [prefixExtend_apply_lt hm p j.2] using hj⟩
      exact Set.disjoint_left.mp (hdisj ω (prefixExtend hm p) hdiff) hmem_ω hmem_p
    rwa [heq]
  exact (measure_mono hU).trans
    (cantorTreeMeasure_le_of_prefixCover hm hle ha_mono hb_anti ha_dep hT_meas F hcov)

private lemma nested_Icc_of_first_ne {m : ℕ → ℕ} {a b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ}
    (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω) (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    {k : ℕ} {ω ω' : ∀ j : ℕ, Fin (m j)} (hdiff : ∃ j < k, ω j ≠ ω' j) :
    ∃ j < k, (∀ i < j, ω i = ω' i) ∧ ω j ≠ ω' j ∧
      a (j + 1) ω ≤ a k ω ∧ b k ω ≤ b (j + 1) ω ∧
      a (j + 1) ω' ≤ a k ω' ∧ b k ω' ≤ b (j + 1) ω' := by
  classical
  let j := Nat.find hdiff
  have hj : j < k ∧ ω j ≠ ω' j := Nat.find_spec hdiff
  have hpre : ∀ i < j, ω i = ω' i := fun i hi ↦ by
    by_contra hne; exact Nat.find_min hdiff hi ⟨hi.trans hj.1, hne⟩
  have hjk : j + 1 ≤ k := hj.1
  have hmono_a : ∀ η, a (j + 1) η ≤ a k η := fun η ↦
    (monotone_nat_of_le_succ (f := fun n ↦ a n η) (fun n ↦ ha_mono n η)) hjk
  have hanti_b : ∀ η, b k η ≤ b (j + 1) η := fun η ↦
    (antitone_nat_of_succ_le (f := fun n ↦ b n η) (fun n ↦ hb_anti n η)) hjk
  exact ⟨j, hj.1, hpre, hj.2, hmono_a ω, hanti_b ω, hmono_a ω', hanti_b ω'⟩

/-- Sibling open-interval disjointness at every level `< k` together with nesting implies pairwise
open-interval disjointness at level `k` for paths differing before `k`. -/
lemma disjoint_Ioo_of_sibling_disjoint (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (hsib : ∀ j ω ω', (∀ i < j, ω i = ω' i) → ω j ≠ ω' j →
      Disjoint (Set.Ioo (a (j + 1) ω) (b (j + 1) ω))
        (Set.Ioo (a (j + 1) ω') (b (j + 1) ω')))
    {k : ℕ} {ω ω' : ∀ j : ℕ, Fin (m j)} (hdiff : ∃ j < k, ω j ≠ ω' j) :
    Disjoint (Set.Ioo (a k ω) (b k ω)) (Set.Ioo (a k ω') (b k ω')) := by
  obtain ⟨j, _, hpre, hne, ha1, hb1, ha2, hb2⟩ :=
    nested_Icc_of_first_ne ha_mono hb_anti hdiff
  exact (hsib j ω ω' hpre hne).mono (Set.Ioo_subset_Ioo ha1 hb1) (Set.Ioo_subset_Ioo ha2 hb2)

/-- Sibling closed-interval disjointness at every level `< k` together with nesting implies
pairwise closed-interval disjointness at level `k` for paths differing before `k`. -/
lemma disjoint_Icc_of_sibling_disjoint (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (hsib : ∀ j ω ω', (∀ i < j, ω i = ω' i) → ω j ≠ ω' j →
      Disjoint (Set.Icc (a (j + 1) ω) (b (j + 1) ω))
        (Set.Icc (a (j + 1) ω') (b (j + 1) ω')))
    {k : ℕ} {ω ω' : ∀ j : ℕ, Fin (m j)} (hdiff : ∃ j < k, ω j ≠ ω' j) :
    Disjoint (Set.Icc (a k ω) (b k ω)) (Set.Icc (a k ω') (b k ω')) := by
  obtain ⟨j, _, hpre, hne, ha1, hb1, ha2, hb2⟩ :=
    nested_Icc_of_first_ne ha_mono hb_anti hdiff
  exact (hsib j ω ω' hpre hne).mono (Set.Icc_subset_Icc ha1 hb1) (Set.Icc_subset_Icc ha2 hb2)

private lemma card_finset_inter_ball_le_of_disjoint_Ioo {ι : Type*} (s : Finset ι)
    (lo hi : ι → ℝ) {x r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hlen : ∀ i ∈ s, δ ≤ hi i - lo i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Set.Ioo (lo i) (hi i)) (Set.Ioo (lo j) (hi j)))
    (hinter : ∀ i ∈ s, (Set.Icc (lo i) (hi i) ∩ Metric.ball x r).Nonempty) :
    (s.card : ℝ) ≤ 2 + 2 * r / δ := by
  classical
  -- Step 1: partition `s` into left-straddling `sL`, right-straddling `sR`, and interior `sM`.
  have hbounds : ∀ i ∈ s, lo i < x + r ∧ x - r < hi i := fun i hi_s ↦ by
    obtain ⟨y, hyIcc, hyB⟩ := hinter i hi_s
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hyB
    exact ⟨hyIcc.1.trans_lt (by linarith), (by linarith : x - r < y).trans_le hyIcc.2⟩
  let sL := s.filter fun i ↦ lo i ≤ x - r
  let sR := s.filter fun i ↦ x + r ≤ hi i
  let sM := s.filter fun i ↦ x - r < lo i ∧ hi i < x + r
  -- Step 2: open-interior disjointness forces at most one left-straddling and one right-straddling
  -- interval.
  have hsL_card : sL.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi_m j hj_m ↦ ?_
    by_contra hne
    have hi_s := (Finset.mem_filter.mp hi_m).1
    have hj_s := (Finset.mem_filter.mp hj_m).1
    have hiL := (Finset.mem_filter.mp hi_m).2
    have hjL := (Finset.mem_filter.mp hj_m).2
    have hlt_min : x - r < min (hi i) (hi j) := lt_min (hbounds i hi_s).2 (hbounds j hj_s).2
    let z := (x - r + min (hi i) (hi j)) / 2
    have hzx : x - r < z := by dsimp only [z]; linarith
    have hzm : z < min (hi i) (hi j) := by dsimp only [z]; linarith
    have hz1 : z ∈ Set.Ioo (lo i) (hi i) :=
      ⟨hiL.trans_lt hzx, hzm.trans_le (min_le_left _ _)⟩
    have hz2 : z ∈ Set.Ioo (lo j) (hi j) :=
      ⟨hjL.trans_lt hzx, hzm.trans_le (min_le_right _ _)⟩
    exact Set.disjoint_left.mp (hdisj i hi_s j hj_s hne) hz1 hz2
  have hsR_card : sR.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi_m j hj_m ↦ ?_
    by_contra hne
    have hi_s := (Finset.mem_filter.mp hi_m).1
    have hj_s := (Finset.mem_filter.mp hj_m).1
    have hiR := (Finset.mem_filter.mp hi_m).2
    have hjR := (Finset.mem_filter.mp hj_m).2
    have hmax_lt : max (lo i) (lo j) < x + r := max_lt (hbounds i hi_s).1 (hbounds j hj_s).1
    let z := (max (lo i) (lo j) + (x + r)) / 2
    have hzm : max (lo i) (lo j) < z := by dsimp only [z]; linarith
    have hzx : z < x + r := by dsimp only [z]; linarith
    have hz1 : z ∈ Set.Ioo (lo i) (hi i) :=
      ⟨(le_max_left _ _).trans_lt hzm, hzx.trans_le hiR⟩
    have hz2 : z ∈ Set.Ioo (lo j) (hi j) :=
      ⟨(le_max_right _ _).trans_lt hzm, hzx.trans_le hjR⟩
    exact Set.disjoint_left.mp (hdisj i hi_s j hj_s hne) hz1 hz2
  have hs_sub : s ⊆ sM ∪ (sL ∪ sR) := fun i hi_s ↦ by
    by_cases hL : lo i ≤ x - r
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi_s, hL⟩))
    · by_cases hR : x + r ≤ hi i
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hi_s, hR⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hi_s, not_le.mp hL, not_le.mp hR⟩)
  have hcard_le : s.card ≤ sM.card + 2 := by
    have h1 := Finset.card_le_card hs_sub
    have h2 := Finset.card_union_le sM (sL ∪ sR)
    have h3 := Finset.card_union_le sL sR
    omega
  -- Step 3: bound `sM.card` by Lebesgue measure packing inside `(x - r, x + r)`.
  have hvol : ENNReal.ofReal ((sM.card : ℝ) * δ) ≤ ENNReal.ofReal (2 * r) := by
    calc
      ENNReal.ofReal ((sM.card : ℝ) * δ)
          = (sM.card : ℝ≥0∞) * ENNReal.ofReal δ := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = ∑ _i ∈ sM, ENNReal.ofReal δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ sM, volume (Set.Ioo (lo i) (hi i)) := by
          refine Finset.sum_le_sum fun i hi_M ↦ ?_
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_le_ofReal (hlen i (Finset.mem_filter.mp hi_M).1)
      _ = volume (⋃ i ∈ sM, Set.Ioo (lo i) (hi i)) := by
          refine (measure_biUnion_finset ?_ fun _ _ ↦ measurableSet_Ioo).symm
          intro i hi_M j hj_M hne
          exact hdisj i (Finset.mem_filter.mp hi_M).1 j (Finset.mem_filter.mp hj_M).1 hne
      _ ≤ volume (Set.Ioo (x - r) (x + r)) := by
          refine measure_mono (Set.iUnion₂_subset fun i hi_M ↦ ?_)
          have hM := (Finset.mem_filter.mp hi_M).2
          exact Set.Ioo_subset_Ioo hM.1.le hM.2.le
      _ = ENNReal.ofReal (2 * r) := by rw [Real.volume_Ioo]; ring_nf
  have hmul : (sM.card : ℝ) * δ ≤ 2 * r :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
  have hM_div : (sM.card : ℝ) ≤ 2 * r / δ := (le_div_iff₀ hδ).mpr hmul
  have hcard_real : (s.card : ℝ) ≤ (sM.card : ℝ) + 2 := by exact_mod_cast hcard_le
  linarith

/-- **Interior-disjoint ball-counting lemma**: if distinct level-`k` prefixes determine disjoint
open intervals `Set.Ioo (a k ω) (b k ω)` and every interval indexed by `p ∈ F` has length at least
`δ > 0` and meets `Metric.ball x r` (`r ≥ 0`), then `(F.card : ℝ) ≤ 2 + 2 * r / δ`. -/
theorem card_prefix_inter_ball_le_of_disjoint_Ioo (hm : ∀ j, 0 < m j) (k : ℕ)
    {x r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hdisj : ∀ ω ω' : ∀ j : ℕ, Fin (m j), (∃ j < k, ω j ≠ ω' j) →
      Disjoint (Set.Ioo (a k ω) (b k ω)) (Set.Ioo (a k ω') (b k ω')))
    (F : Finset (∀ j : Fin k, Fin (m j)))
    (hlen : ∀ p ∈ F, δ ≤ b k (prefixExtend hm p) - a k (prefixExtend hm p))
    (hinter : ∀ p ∈ F,
      (Set.Icc (a k (prefixExtend hm p)) (b k (prefixExtend hm p)) ∩ Metric.ball x r).Nonempty) :
    (F.card : ℝ) ≤ 2 + 2 * r / δ :=
  card_finset_inter_ball_le_of_disjoint_Ioo F
    (fun p ↦ a k (prefixExtend hm p)) (fun p ↦ b k (prefixExtend hm p))
    hr hδ hlen (fun _ _ _ _ hpq ↦ hdisj _ _ (prefixExtend_ne_of_ne hm hpq)) hinter

/-- **Sibling-disjoint ball-counting lemma**: closed-interval version of
`PaperLib.MeasureTheory.card_prefix_inter_ball_le_of_disjoint_Ioo`. -/
theorem card_prefix_inter_ball_le_of_disjoint_Icc (hm : ∀ j, 0 < m j) (k : ℕ)
    {x r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hdisj : ∀ ω ω' : ∀ j : ℕ, Fin (m j), (∃ j < k, ω j ≠ ω' j) →
      Disjoint (Set.Icc (a k ω) (b k ω)) (Set.Icc (a k ω') (b k ω')))
    (F : Finset (∀ j : Fin k, Fin (m j)))
    (hlen : ∀ p ∈ F, δ ≤ b k (prefixExtend hm p) - a k (prefixExtend hm p))
    (hinter : ∀ p ∈ F,
      (Set.Icc (a k (prefixExtend hm p)) (b k (prefixExtend hm p)) ∩ Metric.ball x r).Nonempty) :
    (F.card : ℝ) ≤ 2 + 2 * r / δ :=
  card_prefix_inter_ball_le_of_disjoint_Ioo hm k hr hδ
    (fun ω ω' hdiff ↦ (hdisj ω ω' hdiff).mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    F hlen hinter

/-- Measure bound on `Metric.ball x r` under level-`k` open-interior disjointness and interval
length lower bound `δ > 0`. -/
theorem cantorTreeMeasure_ball_le_of_disjoint_Ioo (hm : ∀ j, 0 < m j)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {k : ℕ} (hb_dep_k : ∀ ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω')
    {x r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hlen : ∀ p : ∀ j : Fin k, Fin (m j),
      δ ≤ b k (prefixExtend hm p) - a k (prefixExtend hm p))
    (hdisj : ∀ ω ω' : ∀ j : ℕ, Fin (m j), (∃ j < k, ω j ≠ ω' j) →
      Disjoint (Set.Ioo (a k ω) (b k ω)) (Set.Ioo (a k ω') (b k ω'))) :
    cantorTreeMeasure m hm a (Metric.ball x r) ≤
      ENNReal.ofReal ((2 + 2 * r / δ) / (∏ j ∈ Finset.range k, (m j : ℝ))) := by
  classical
  let F : Finset (∀ j : Fin k, Fin (m j)) := Finset.univ.filter fun p ↦
    (Set.Icc (a k (prefixExtend hm p)) (b k (prefixExtend hm p)) ∩ Metric.ball x r).Nonempty
  have hcov : ∀ ω : ∀ j : ℕ, Fin (m j),
      cantorTreeLimit a ω ∈ Metric.ball x r → (fun j : Fin k ↦ ω j.1) ∈ F := fun ω hω ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, cantorTreeLimit a ω,
      cantorTreeLimit_mem_Icc_prefixExtend hm hle ha_mono hb_anti (ha_dep k) hb_dep_k ω, hω⟩
  have hmeas := cantorTreeMeasure_ball_le_of_prefixCover hm hle ha_mono hb_anti ha_dep F hcov
  have hcard := card_prefix_inter_ball_le_of_disjoint_Ioo hm k hr hδ hdisj F
    (fun p _ ↦ hlen p) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hP_pos : 0 < ∏ j ∈ Finset.range k, (m j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hm j)
  refine hmeas.trans ?_
  rw [mul_prod_range_inv_eq_ofReal_div hm F.card k]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hcard hP_pos.le)

/-- Measure bound on `Metric.ball x r` under level-`k` closed-interval disjointness and interval
length lower bound `δ > 0`. -/
theorem cantorTreeMeasure_ball_le_of_disjoint_Icc (hm : ∀ j, 0 < m j)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {k : ℕ} (hb_dep_k : ∀ ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω')
    {x r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hlen : ∀ p : ∀ j : Fin k, Fin (m j),
      δ ≤ b k (prefixExtend hm p) - a k (prefixExtend hm p))
    (hdisj : ∀ ω ω' : ∀ j : ℕ, Fin (m j), (∃ j < k, ω j ≠ ω' j) →
      Disjoint (Set.Icc (a k ω) (b k ω)) (Set.Icc (a k ω') (b k ω'))) :
    cantorTreeMeasure m hm a (Metric.ball x r) ≤
      ENNReal.ofReal ((2 + 2 * r / δ) / (∏ j ∈ Finset.range k, (m j : ℝ))) :=
  cantorTreeMeasure_ball_le_of_disjoint_Ioo hm hle ha_mono hb_anti ha_dep hb_dep_k hr hδ hlen
    (fun ω ω' hdiff ↦ (hdisj ω ω' hdiff).mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)

end PrefixCoverBounds

section CantorTreeMassDistribution

variable {m : ℕ → ℕ} {a b : ℕ → (∀ j : ℕ, Fin (m j)) → ℝ}

/-- **Pointwise Multi-Scale Cantor-Tree Mass Distribution Theorem**: for a nested closed-interval
Cantor tree with arbitrary positive branching `hm : ∀ k, 0 < m k` and prefix-dependent left
endpoints `a_k`, if `S ⊆ ℝ` contains `Set.range (cantorTreeLimit a)` and for each
`x ∈ Set.range (cantorTreeLimit a)` there exist `C > 0` and `r₀ > 0` such that every ball
`Metric.ball x r` (`0 < r < r₀`) admits a level-`k` prefix cover `F` with
`F.card / ∏_{j < k} m_j ≤ C * r ^ s`, then `ENNReal.ofReal s ≤ dimH S`. -/
theorem ofReal_le_dimH_of_cantorTree_ball_count_pointwise (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {S : Set ℝ} {s : ℝ} (hrange : Set.range (cantorTreeLimit a) ⊆ S)
    (hcount : ∀ x ∈ Set.range (cantorTreeLimit a), ∃ C > 0, ∃ r₀ > 0,
      ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ (k : ℕ) (F : Finset (∀ j : Fin k, Fin (m j))),
          (∀ ω, cantorTreeLimit a ω ∈ Metric.ball x r → (fun j : Fin k ↦ ω j.1) ∈ F) ∧
          (F.card : ℝ) / (∏ j ∈ Finset.range k, (m j : ℝ)) ≤ C * r ^ s) :
    ENNReal.ofReal s ≤ dimH S := by
  let μ := cantorTreeMeasure m hm a
  have hμE : μ (Set.range (cantorTreeLimit a)) ≠ 0 := by
    rw [cantorTreeMeasure_range_eq_one hm hle ha_mono hb_anti ha_dep]
    exact one_ne_zero
  have hdim_range : ENNReal.ofReal s ≤ dimH (Set.range (cantorTreeLimit a)) := by
    refine ofReal_le_dimH_of_eventually_measure_ball_le_mul hμE fun x hx ↦ ?_
    obtain ⟨C, hC, r₀, hr₀, hx_count⟩ := hcount x hx
    refine ⟨C, hC, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hr_pos, hr_lt⟩
    obtain ⟨k, F, hcov, hbound⟩ := hx_count r hr_pos hr_lt
    refine (cantorTreeMeasure_ball_le_of_prefixCover hm hle ha_mono hb_anti ha_dep F hcov).trans ?_
    rw [mul_prod_range_inv_eq_ofReal_div hm F.card k]
    exact ENNReal.ofReal_le_ofReal hbound
  exact hdim_range.trans (dimH_mono hrange)

/-- **Multi-Scale Cantor-Tree Mass Distribution Theorem**: uniform `(C, r₀)` version of
`PaperLib.MeasureTheory.ofReal_le_dimH_of_cantorTree_ball_count_pointwise`. -/
theorem ofReal_le_dimH_of_cantorTree_ball_count (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {S : Set ℝ} {s C r₀ : ℝ} (hrange : Set.range (cantorTreeLimit a) ⊆ S)
    (hC : 0 < C) (hr₀ : 0 < r₀)
    (hcount : ∀ x ∈ Set.range (cantorTreeLimit a), ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ (k : ℕ) (F : Finset (∀ j : Fin k, Fin (m j))),
        (∀ ω, cantorTreeLimit a ω ∈ Metric.ball x r → (fun j : Fin k ↦ ω j.1) ∈ F) ∧
        (F.card : ℝ) / (∏ j ∈ Finset.range k, (m j : ℝ)) ≤ C * r ^ s) :
    ENNReal.ofReal s ≤ dimH S :=
  ofReal_le_dimH_of_cantorTree_ball_count_pointwise hm hle ha_mono hb_anti ha_dep hrange
    fun x hx ↦ ⟨C, hC, r₀, hr₀, hcount x hx⟩

/-- Nested-interval variant of `PaperLib.MeasureTheory.ofReal_le_dimH_of_cantorTree_ball_count`
when `S` contains every nested intersection `⋂ k, Set.Icc (a k ω) (b k ω)`. -/
theorem ofReal_le_dimH_of_nested_cantorTree_ball_count (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {S : Set ℝ} {s C r₀ : ℝ}
    (hmem : ∀ ω x, (∀ k, x ∈ Set.Icc (a k ω) (b k ω)) → x ∈ S)
    (hC : 0 < C) (hr₀ : 0 < r₀)
    (hcount : ∀ x ∈ Set.range (cantorTreeLimit a), ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ (k : ℕ) (F : Finset (∀ j : Fin k, Fin (m j))),
        (∀ ω, cantorTreeLimit a ω ∈ Metric.ball x r → (fun j : Fin k ↦ ω j.1) ∈ F) ∧
        (F.card : ℝ) / (∏ j ∈ Finset.range k, (m j : ℝ)) ≤ C * r ^ s) :
    ENNReal.ofReal s ≤ dimH S :=
  ofReal_le_dimH_of_cantorTree_ball_count hm hle ha_mono hb_anti ha_dep
    (by rintro x ⟨ω, rfl⟩; exact hmem ω _ (cantorTreeLimit_mem_Icc hle ha_mono hb_anti ω))
    hC hr₀ hcount

/-- Countable-intersection variant of
`PaperLib.MeasureTheory.ofReal_le_dimH_of_cantorTree_ball_count` for `⋂ k, E k` where
`Set.Icc (a k ω) (b k ω) ⊆ E k` for all `k, ω`. -/
theorem ofReal_le_dimH_iInter_of_cantorTree_ball_count (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    {E : ℕ → Set ℝ} {s C r₀ : ℝ} (hsub : ∀ k ω, Set.Icc (a k ω) (b k ω) ⊆ E k)
    (hC : 0 < C) (hr₀ : 0 < r₀)
    (hcount : ∀ x ∈ Set.range (cantorTreeLimit a), ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ (k : ℕ) (F : Finset (∀ j : Fin k, Fin (m j))),
        (∀ ω, cantorTreeLimit a ω ∈ Metric.ball x r → (fun j : Fin k ↦ ω j.1) ∈ F) ∧
        (F.card : ℝ) / (∏ j ∈ Finset.range k, (m j : ℝ)) ≤ C * r ^ s) :
    ENNReal.ofReal s ≤ dimH (⋂ k : ℕ, E k) :=
  ofReal_le_dimH_of_nested_cantorTree_ball_count hm hle ha_mono hb_anti ha_dep
    (fun ω _ hx ↦ Set.mem_iInter.mpr fun k ↦ hsub k ω (hx k)) hC hr₀ hcount

/-- **Disjoint-interior multi-scale Cantor-tree Mass Distribution Theorem**: if intervals at each
level `k` have prefix-dependent endpoints, disjoint interiors `Set.Ioo (a k ω) (b k ω)`, lengths
at least `δ k > 0`, and `(2 + 2 * r / δ k) / ∏_{j < k} m_j ≤ C * r ^ s` at some level `k` for
each `x ∈ Set.range (cantorTreeLimit a)` and `0 < r < r₀`, then `ENNReal.ofReal s ≤ dimH S`. -/
theorem ofReal_le_dimH_of_cantorTree_disjoint_Ioo (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    (hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω')
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k)
    (hlen : ∀ k ω, δ k ≤ b k ω - a k ω)
    (hdisj : ∀ k ω ω', (∃ j < k, ω j ≠ ω' j) →
      Disjoint (Set.Ioo (a k ω) (b k ω)) (Set.Ioo (a k ω') (b k ω')))
    {S : Set ℝ} {s C r₀ : ℝ} (hrange : Set.range (cantorTreeLimit a) ⊆ S)
    (hC : 0 < C) (hr₀ : 0 < r₀)
    (hscale : ∀ x ∈ Set.range (cantorTreeLimit a), ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ k : ℕ, (2 + 2 * r / δ k) / (∏ j ∈ Finset.range k, (m j : ℝ)) ≤ C * r ^ s) :
    ENNReal.ofReal s ≤ dimH S := by
  classical
  refine ofReal_le_dimH_of_cantorTree_ball_count hm hle ha_mono hb_anti ha_dep hrange hC hr₀
    fun x hx r hr_pos hr_lt ↦ ?_
  obtain ⟨k, hk⟩ := hscale x hx r hr_pos hr_lt
  let F : Finset (∀ j : Fin k, Fin (m j)) := Finset.univ.filter fun p ↦
    (Set.Icc (a k (prefixExtend hm p)) (b k (prefixExtend hm p)) ∩ Metric.ball x r).Nonempty
  refine ⟨k, F, fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, cantorTreeLimit a ω,
    cantorTreeLimit_mem_Icc_prefixExtend hm hle ha_mono hb_anti (ha_dep k) (hb_dep k) ω, hω⟩, ?_⟩
  have hcard := card_prefix_inter_ball_le_of_disjoint_Ioo hm k hr_pos.le (hδ k) (hdisj k) F
    (fun p _ ↦ hlen k (prefixExtend hm p)) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hP_pos : 0 < ∏ j ∈ Finset.range k, (m j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (hm j)
  exact (div_le_div_of_nonneg_right hcard hP_pos.le).trans hk

/-- Closed-interval disjointness version of
`PaperLib.MeasureTheory.ofReal_le_dimH_of_cantorTree_disjoint_Ioo`. -/
theorem ofReal_le_dimH_of_cantorTree_disjoint_Icc (hm : ∀ k, 0 < m k)
    (hle : ∀ k ω, a k ω ≤ b k ω) (ha_mono : ∀ k ω, a k ω ≤ a (k + 1) ω)
    (hb_anti : ∀ k ω, b (k + 1) ω ≤ b k ω)
    (ha_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → a k ω = a k ω')
    (hb_dep : ∀ k ω ω', (∀ j < k, ω j = ω' j) → b k ω = b k ω')
    {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k)
    (hlen : ∀ k ω, δ k ≤ b k ω - a k ω)
    (hdisj : ∀ k ω ω', (∃ j < k, ω j ≠ ω' j) →
      Disjoint (Set.Icc (a k ω) (b k ω)) (Set.Icc (a k ω') (b k ω')))
    {S : Set ℝ} {s C r₀ : ℝ} (hrange : Set.range (cantorTreeLimit a) ⊆ S)
    (hC : 0 < C) (hr₀ : 0 < r₀)
    (hscale : ∀ x ∈ Set.range (cantorTreeLimit a), ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ k : ℕ, (2 + 2 * r / δ k) / (∏ j ∈ Finset.range k, (m j : ℝ)) ≤ C * r ^ s) :
    ENNReal.ofReal s ≤ dimH S :=
  ofReal_le_dimH_of_cantorTree_disjoint_Ioo hm hle ha_mono hb_anti ha_dep hb_dep hδ hlen
    (fun k ω ω' hdiff ↦ (hdisj k ω ω' hdiff).mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
    hrange hC hr₀ hscale

end CantorTreeMassDistribution

section Witnesses

/-- Integer dyadic prefix index in `{0, ..., 2^k - 1}` for a binary sequence
`ω : ℕ → Fin 2`. -/
@[expose] def dyadicUnitNum : ℕ → (ℕ → Fin 2) → ℕ
  | 0, _ => 0
  | k + 1, ω => 2 * dyadicUnitNum k ω + (ω k : ℕ)

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.dyadicUnitNum`. -/
lemma dyadicUnitNum_def (k : ℕ) (ω : ℕ → Fin 2) :
    dyadicUnitNum k ω = Nat.rec 0 (fun j prev ↦ 2 * prev + (ω j : ℕ)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dyadicUnitNum, ih]

/-- Base value of `PaperLib.MeasureTheory.dyadicUnitNum` at level `0`. -/
@[simp, grind =]
lemma dyadicUnitNum_zero (ω : ℕ → Fin 2) : dyadicUnitNum 0 ω = 0 := rfl

/-- Recursive step equation for `PaperLib.MeasureTheory.dyadicUnitNum`. -/
@[simp, grind =]
lemma dyadicUnitNum_succ (k : ℕ) (ω : ℕ → Fin 2) :
    dyadicUnitNum (k + 1) ω = 2 * dyadicUnitNum k ω + (ω k : ℕ) := rfl

/-- Upper bound `dyadicUnitNum k ω < 2 ^ k`. -/
lemma dyadicUnitNum_lt (k : ℕ) (ω : ℕ → Fin 2) : dyadicUnitNum k ω < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hω : (ω k : ℕ) < 2 := (ω k).isLt
    rw [dyadicUnitNum_succ, pow_succ']
    omega

/-- Equality of `dyadicUnitNum k ω` and `dyadicUnitNum k ω'` is equivalent to prefix agreement
before `k`. -/
lemma dyadicUnitNum_eq_iff (k : ℕ) (ω ω' : ℕ → Fin 2) :
    dyadicUnitNum k ω = dyadicUnitNum k ω' ↔ ∀ j < k, ω j = ω' j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dyadicUnitNum_succ, dyadicUnitNum_succ]
    have h1 : (ω k : ℕ) < 2 := (ω k).isLt
    have h2 : (ω' k : ℕ) < 2 := (ω' k).isLt
    constructor
    · intro h j hj
      have hdiv : dyadicUnitNum k ω = dyadicUnitNum k ω' := by omega
      have hmod : (ω k : ℕ) = (ω' k : ℕ) := by omega
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
      · exact (ih.mp hdiv) j hlt
      · exact Fin.ext hmod
    · intro h
      have hpre := ih.mpr fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
      have hk := congrArg Fin.val (h k (Nat.lt_succ_self k))
      rw [hpre, hk]

/-- Left endpoint `dyadicUnitNum k ω * 2^(-k)` of the level-`k` binary dyadic interval in
`[0, 1]`. -/
@[expose] noncomputable def dyadicUnitLeft (k : ℕ) (ω : ℕ → Fin 2) : ℝ :=
  (dyadicUnitNum k ω : ℝ) * (2 : ℝ)⁻¹ ^ k

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.dyadicUnitLeft`. -/
lemma dyadicUnitLeft_def (k : ℕ) (ω : ℕ → Fin 2) :
    dyadicUnitLeft k ω = (dyadicUnitNum k ω : ℝ) * (2 : ℝ)⁻¹ ^ k := rfl

/-- At level `0`, `PaperLib.MeasureTheory.dyadicUnitLeft` equals `0`. -/
@[simp, grind =]
lemma dyadicUnitLeft_zero (ω : ℕ → Fin 2) : dyadicUnitLeft 0 ω = 0 := by
  simp [dyadicUnitLeft_def]

/-- Recursive step equation for `PaperLib.MeasureTheory.dyadicUnitLeft`. -/
lemma dyadicUnitLeft_succ (k : ℕ) (ω : ℕ → Fin 2) :
    dyadicUnitLeft (k + 1) ω = dyadicUnitLeft k ω + ((ω k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
  rw [dyadicUnitLeft_def, dyadicUnitLeft_def, dyadicUnitNum_succ]
  push_cast
  rw [pow_succ']
  ring

/-- Prefix dependence of `PaperLib.MeasureTheory.dyadicUnitLeft`. -/
lemma dyadicUnitLeft_congr {k : ℕ} {ω ω' : ℕ → Fin 2} (h : ∀ j < k, ω j = ω' j) :
    dyadicUnitLeft k ω = dyadicUnitLeft k ω' := by
  rw [dyadicUnitLeft_def, dyadicUnitLeft_def, (dyadicUnitNum_eq_iff k ω ω').mpr h]

/-- Right endpoint `(dyadicUnitNum k ω + 1) * 2^(-k)` of the level-`k` binary dyadic interval in
`[0, 1]`. -/
@[expose] noncomputable def dyadicUnitRight (k : ℕ) (ω : ℕ → Fin 2) : ℝ :=
  ((dyadicUnitNum k ω + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k

/-- Explicit unfolding equation for `PaperLib.MeasureTheory.dyadicUnitRight`. -/
lemma dyadicUnitRight_def (k : ℕ) (ω : ℕ → Fin 2) :
    dyadicUnitRight k ω = ((dyadicUnitNum k ω + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k := rfl

/-- At level `0`, `PaperLib.MeasureTheory.dyadicUnitRight` equals `1`. -/
@[simp, grind =]
lemma dyadicUnitRight_zero (ω : ℕ → Fin 2) : dyadicUnitRight 0 ω = 1 := by
  simp [dyadicUnitRight_def]

/-- Prefix dependence of `PaperLib.MeasureTheory.dyadicUnitRight`. -/
lemma dyadicUnitRight_congr {k : ℕ} {ω ω' : ℕ → Fin 2} (h : ∀ j < k, ω j = ω' j) :
    dyadicUnitRight k ω = dyadicUnitRight k ω' := by
  rw [dyadicUnitRight_def, dyadicUnitRight_def, (dyadicUnitNum_eq_iff k ω ω').mpr h]

/-- Exact width formula `dyadicUnitRight k ω - dyadicUnitLeft k ω = (2 : ℝ)⁻¹ ^ k`. -/
@[simp]
lemma dyadicUnitRight_sub_left (k : ℕ) (ω : ℕ → Fin 2) :
    dyadicUnitRight k ω - dyadicUnitLeft k ω = (2 : ℝ)⁻¹ ^ k := by
  rw [dyadicUnitRight_def, dyadicUnitLeft_def]
  push_cast
  ring

/-- **Positive witness (binary `[0, 1]` dyadic Cantor tree)**: applying
`PaperLib.MeasureTheory.ofReal_le_dimH_of_cantorTree_disjoint_Ioo` with `m k = 2` on `[0, 1]`
proves `(1 : ℝ≥0∞) ≤ dimH (Set.Icc (0 : ℝ) 1)`. -/
theorem one_le_dimH_Icc_of_dyadicCantorTree : (1 : ℝ≥0∞) ≤ dimH (Set.Icc (0 : ℝ) 1) := by
  -- Step 1: verify nested-interval monotonicity for the binary dyadic tree on `[0, 1]`.
  let m : ℕ → ℕ := fun _ ↦ 2
  have hm : ∀ k, 0 < m k := fun _ ↦ by norm_num
  have hle : ∀ k ω, dyadicUnitLeft k ω ≤ dyadicUnitRight k ω := fun k ω ↦ by
    have := dyadicUnitRight_sub_left k ω
    linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k by positivity]
  have ha_mono : ∀ k ω, dyadicUnitLeft k ω ≤ dyadicUnitLeft (k + 1) ω := fun k ω ↦ by
    rw [dyadicUnitLeft_succ]
    have hnn : 0 ≤ ((ω k : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    linarith
  have hb_anti : ∀ k ω, dyadicUnitRight (k + 1) ω ≤ dyadicUnitRight k ω := fun k ω ↦ by
    rw [dyadicUnitRight_def, dyadicUnitRight_def, dyadicUnitNum_succ]
    have hω : ((ω k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (ω k).isLt
    push_cast
    rw [pow_succ]
    calc
      (2 * (dyadicUnitNum k ω : ℝ) + ((ω k : ℕ) : ℝ) + 1) * ((2 : ℝ)⁻¹ ^ k * 2⁻¹)
          ≤ (2 * (dyadicUnitNum k ω : ℝ) + 2) * ((2 : ℝ)⁻¹ ^ k * 2⁻¹) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((dyadicUnitNum k ω : ℝ) + 1) * (2 : ℝ)⁻¹ ^ k := by ring
  have hrange : Set.range (cantorTreeLimit dyadicUnitLeft) ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro x ⟨ω, rfl⟩
    have h0 := cantorTreeLimit_mem_Icc hle ha_mono hb_anti ω 0
    simpa only [dyadicUnitLeft_zero, dyadicUnitRight_zero] using h0
  -- Step 2: distinct prefixes at level `k` yield disjoint open intervals.
  have hdisj : ∀ k ω ω', (∃ j < k, ω j ≠ ω' j) →
      Disjoint (Set.Ioo (dyadicUnitLeft k ω) (dyadicUnitRight k ω))
        (Set.Ioo (dyadicUnitLeft k ω') (dyadicUnitRight k ω')) := by
    intro k ω ω' ⟨j, hj, hne⟩
    have hneq : dyadicUnitNum k ω ≠ dyadicUnitNum k ω' :=
      mt (dyadicUnitNum_eq_iff k ω ω').mp (fun hall ↦ hne (hall j hj))
    have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      have hle_end : dyadicUnitRight k ω ≤ dyadicUnitLeft k ω' := by
        rw [dyadicUnitRight_def, dyadicUnitLeft_def]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hpow.le
      linarith [hy1.2, hy2.1]
    · refine Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
      have hle_end : dyadicUnitRight k ω' ≤ dyadicUnitLeft k ω := by
        rw [dyadicUnitRight_def, dyadicUnitLeft_def]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hpow.le
      linarith [hy1.1, hy2.2]
  -- Step 3: apply `ofReal_le_dimH_of_cantorTree_disjoint_Ioo` at scale `2^(-(k + 1)) ≤ r < 2^(-k)`.
  have hdim := ofReal_le_dimH_of_cantorTree_disjoint_Ioo (m := m) hm hle ha_mono hb_anti
    (fun _ _ _ ↦ dyadicUnitLeft_congr) (fun _ _ _ ↦ dyadicUnitRight_congr)
    (δ := fun k ↦ (2 : ℝ)⁻¹ ^ k) (fun _ ↦ by positivity)
    (fun k ω ↦ (dyadicUnitRight_sub_left k ω).ge) hdisj hrange (C := 8) (r₀ := 1)
    (by norm_num) one_pos (s := 1) fun _ _ r hr_pos hr_lt ↦ by
      obtain ⟨k, hk_le, hk_lt⟩ :=
        Dynamics.exists_pow_le_and_lt_pow (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1) hr_pos hr_lt
      refine ⟨k, ?_⟩
      have hprod : ∏ _j ∈ Finset.range k, (m _j : ℝ) = (2 : ℝ) ^ k := by
        simp [m]
      have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
      have hdiv_lt : r / ((2 : ℝ)⁻¹ ^ k) < 1 := (div_lt_one hpow_pos).mpr hk_lt
      have hnum_le : 2 + 2 * r / ((2 : ℝ)⁻¹ ^ k) ≤ 4 := by rw [mul_div_assoc]; linarith
      rw [hprod, div_eq_mul_inv, ← inv_pow, Real.rpow_one]
      calc
        (2 + 2 * r / (2 : ℝ)⁻¹ ^ k) * (2 : ℝ)⁻¹ ^ k
            ≤ 4 * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right hnum_le hpow_pos.le
        _ = 8 * (2 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ 8 * r := by linarith
  simpa using hdim

/-- **Negative witness (single-path `m k = 1` Cantor tree, pushforward identity)**: when
`m k = 1` and `a k _ = x₀`, `cantorTreeMeasure` equals the Dirac measure `Measure.dirac x₀`. -/
theorem cantorTreeMeasure_singlePath_eq_dirac (x₀ : ℝ) :
    cantorTreeMeasure (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (fun (_ : ℕ) _ ↦ x₀) =
      Measure.dirac x₀ := by
  have hlim : cantorTreeLimit (fun (_ : ℕ) (_ : ∀ _ : ℕ, Fin 1) ↦ x₀) = fun _ ↦ x₀ := by
    ext ω
    rw [cantorTreeLimit_def, ciSup_const]
  rw [cantorTreeMeasure_def, hlim, Measure.map_const, measure_univ, one_smul]

/-- **Negative witness (single-path `m k = 1` Cantor tree, singleton atom)**: unlike
`MeasureTheory.uniformBranchMeasure_singleton` for `m k ≥ 2`, the `m k = 1` pushforward assigns
mass `1` to `{x₀}`. -/
theorem cantorTreeMeasure_singlePath_singleton (x₀ : ℝ) :
    cantorTreeMeasure (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (fun (_ : ℕ) _ ↦ x₀) {x₀} = 1 := by
  rw [cantorTreeMeasure_singlePath_eq_dirac, Measure.dirac_apply_of_mem (Set.mem_singleton x₀)]

/-- **Negative witness (failure of ball-counting bound for `m k = 1`)**: for the single-path
Cantor tree at `x₀`, the multi-scale ball-counting hypothesis of
`PaperLib.MeasureTheory.ofReal_le_dimH_of_cantorTree_ball_count` fails for every `s > 0`. -/
theorem not_cantorTree_ball_count_singlePath (x₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    ¬ ∃ C > 0, ∃ r₀ > 0,
      ∀ x ∈ Set.range (cantorTreeLimit (fun (_ : ℕ) (_ : ∀ _ : ℕ, Fin 1) ↦ x₀)),
      ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ (k : ℕ) (F : Finset (Fin k → Fin 1)),
          (∀ ω : ∀ _ : ℕ, Fin 1,
            cantorTreeLimit (fun (_ : ℕ) _ ↦ x₀) ω ∈ Metric.ball x r →
              (fun j : Fin k ↦ ω j.1) ∈ F) ∧
          (F.card : ℝ) / (∏ _j ∈ Finset.range k, ((1 : ℕ) : ℝ)) ≤ C * r ^ s := by
  rintro ⟨C, _hC, r₀, hr₀, hcount⟩
  have htend : Tendsto (fun r : ℝ ↦ C * r ^ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ r ^ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow hs.ne'] using
        ((Real.continuous_rpow_const hs.le).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
    simpa [mul_zero] using h0.const_mul C
  obtain ⟨r, hr_lt1, hr_pos, hr_lt_r₀⟩ :=
    ((htend.eventually (gt_mem_nhds one_pos)).and (Ioo_mem_nhdsGT hr₀)).exists
  let ω₀ : ∀ _ : ℕ, Fin 1 := fun _ ↦ 0
  have hx₀ : x₀ ∈ Set.range (cantorTreeLimit (fun (_ : ℕ) (_ : ∀ _ : ℕ, Fin 1) ↦ x₀)) :=
    ⟨ω₀, by rw [cantorTreeLimit_def, ciSup_const]⟩
  obtain ⟨k, F, hcov, hbound⟩ := hcount x₀ hx₀ r hr_pos hr_lt_r₀
  have hmemF : (fun j : Fin k ↦ ω₀ j.1) ∈ F := hcov ω₀ (by
    rw [cantorTreeLimit_def, ciSup_const]
    exact Metric.mem_ball_self hr_pos)
  have hcard : (1 : ℝ) ≤ (F.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmemF⟩
  have hprod : ∏ _j ∈ Finset.range k, ((1 : ℕ) : ℝ) = 1 := by simp
  rw [hprod, div_one] at hbound
  linarith

/-- **Negative witness (sharpness of `s > 0` for `m k = 1`)**: the single-path Cantor tree
`⋂ k, ⋃ ω, Set.Icc x₀ (x₀ + 2^(-k))` equals `{x₀}` and therefore fails `ENNReal.ofReal s ≤ dimH`
for every `s > 0`. -/
theorem not_ofReal_le_dimH_singlePath (x₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    ¬ (ENNReal.ofReal s ≤
      dimH (⋂ k : ℕ, ⋃ _ω : ∀ _ : ℕ, Fin 1, Set.Icc x₀ (x₀ + (2 : ℝ)⁻¹ ^ k))) := by
  have hsub :
      (⋂ k : ℕ, ⋃ _ω : ∀ _ : ℕ, Fin 1, Set.Icc x₀ (x₀ + (2 : ℝ)⁻¹ ^ k)) ⊆ {x₀} := by
    intro y hy
    rw [Set.mem_singleton_iff]
    have hy_k : ∀ k : ℕ, x₀ ≤ y ∧ y ≤ x₀ + (2 : ℝ)⁻¹ ^ k := fun k ↦ by
      rcases Set.mem_iUnion.mp (Set.mem_iInter.mp hy k) with ⟨_, hk⟩
      exact hk
    have hy_le : y ≤ x₀ := by
      have htend : Tendsto (fun k : ℕ ↦ x₀ + (2 : ℝ)⁻¹ ^ k) atTop (𝓝 x₀) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_add x₀
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ (hy_k k).2
    exact le_antisymm hy_le (hy_k 0).1
  have hdim0 :
      dimH (⋂ k : ℕ, ⋃ _ω : ∀ _ : ℕ, Fin 1, Set.Icc x₀ (x₀ + (2 : ℝ)⁻¹ ^ k)) = 0 :=
    le_antisymm ((dimH_mono hsub).trans (by simp)) zero_le
  rw [hdim0]
  exact not_le.mpr (ENNReal.ofReal_pos.mpr hs)

end Witnesses

end PaperLib.MeasureTheory
