/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.Dyson.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Canonical $\mathbb{Z}$-Labeling, Partial Unlabeling, Density Boxes, and Scaled Sine$_2$ Fields

This module develops, under standard Lean axioms, the measurable configuration-to-sequence labeling
equivalence and determinantal sine$_2$ point-field machinery for Dyson Brownian motion on
$\mathbb{R}$:

1. **Two-sided infinite configurations & locally finite sequences**:
   `PaperLib.ProbabilityTheory.twoSidedInfiniteConfig`,
   `PaperLib.ProbabilityTheory.IsLocallyFiniteOrderedSeq`, and the measurable unlabeling map
   `PaperLib.ProbabilityTheory.unlabelConfig`.
2. **Canonical $\mathbb{Z}$-labeling map**:
   `PaperLib.ProbabilityTheory.canonicalLabel` ordering `ω.pts ∩ [0, ∞)` at nonnegative indices
   (starting at `l^0(ω) = min { s ∈ ω | s ≥ 0 }`) and `ω.pts ∩ (-∞, 0)` at negative indices,
   proved measurable, locally finite, and right-inverse to `unlabelConfig` on
   `twoSidedInfiniteConfig`.
3. **Partial unlabeling & ergodic density boxes**:
   `PaperLib.ProbabilityTheory.unlabelOuterConfig`,
   `PaperLib.ProbabilityTheory.partialUnlabel`,
   `PaperLib.ProbabilityTheory.partialUnlabelPath`, and
   `PaperLib.ProbabilityTheory.configDensityBox`.
4. **$\theta$-scaled sine kernel & determinantal point fields**:
   `PaperLib.ProbabilityTheory.sineKernelScaled` (specializing to `sineKernel` at `θ = π / √2`),
   positive semidefiniteness of `PaperLib.ProbabilityTheory.sineKernelScaledMatrix` for `0 ≤ θ`,
   `PaperLib.ProbabilityTheory.sineKernelScaledCorrelation`,
   `PaperLib.ProbabilityTheory.shiftPointConfigReal`, and
   `PaperLib.ProbabilityTheory.IsSine2PointField`.

## Main declarations

* `PaperLib.ProbabilityTheory.twoSidedInfiniteConfig`,
  `PaperLib.ProbabilityTheory.measurableSet_twoSidedInfiniteConfig`,
  `PaperLib.ProbabilityTheory.IsLocallyFiniteOrderedSeq`,
  `PaperLib.ProbabilityTheory.measurableSet_isLocallyFiniteOrderedSeq`,
  `PaperLib.ProbabilityTheory.unlabelConfig`,
  `PaperLib.ProbabilityTheory.measurable_unlabelConfig`.
* `PaperLib.ProbabilityTheory.canonicalLabel`,
  `PaperLib.ProbabilityTheory.canonicalLabel_zero_eq_sInf`,
  `PaperLib.ProbabilityTheory.range_canonicalLabel_of_mem`,
  `PaperLib.ProbabilityTheory.isLocallyFiniteOrderedSeq_canonicalLabel`,
  `PaperLib.ProbabilityTheory.unlabelConfig_canonicalLabel`,
  `PaperLib.ProbabilityTheory.measurable_canonicalLabel`.
* `PaperLib.ProbabilityTheory.unlabelOuterConfig`,
  `PaperLib.ProbabilityTheory.partialUnlabel`,
  `PaperLib.ProbabilityTheory.partialUnlabelPath`,
  `PaperLib.ProbabilityTheory.configDensityBox`,
  `PaperLib.ProbabilityTheory.measurableSet_configDensityBox`.
* `PaperLib.ProbabilityTheory.sineKernelScaled`,
  `PaperLib.ProbabilityTheory.sineKernelScaled_eq_sineKernel`,
  `PaperLib.ProbabilityTheory.sineKernelScaledMatrix`,
  `PaperLib.ProbabilityTheory.posSemidef_sineKernelScaledMatrix`,
  `PaperLib.ProbabilityTheory.sineKernelScaledCorrelation`,
  `PaperLib.ProbabilityTheory.sineKernelScaledCorrelation_nonneg`,
  `PaperLib.ProbabilityTheory.shiftPointConfigReal`,
  `PaperLib.ProbabilityTheory.IsSine2PointField`.

## References

* G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2009), DOI: `10.1017/cbo9780511801334`.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Springer
  (2007), DOI: `10.1007/978-0-387-49835-5`.
* H. Osada, *Infinite-dimensional stochastic differential equations related to random matrices*,
  Probab. Theory Relat. Fields **153** (2012), 471–509, DOI: `10.1007/s00440-011-0352-9`.
* H. Osada, *Interacting Brownian motions in infinite dimensions with logarithmic interaction
  potentials*, Ann. Probab. **41** (2013), 1–49, DOI: `10.1214/11-aop736`.
* A. Soshnikov, *Determinantal random point fields*, Russian Math. Surveys **55** (2000),
  923–975, DOI: `10.1070/rm2000v055n05abeh000321`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti.PDE
  TopologicalSpace Topology
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Two-Sided Infinite Configurations, Locally Finite Sequences, and Unlabeling -/

section ConfigurationsAndUnlabeling

/-- Two-sided infinite simple point configurations `ω ∈ PointConfig ℝ` having infinitely many
points in both `[0, ∞)` and `(-∞, 0)`. -/
@[expose] def twoSidedInfiniteConfig : Set (PointConfig ℝ) :=
  { ω | (ω.pts ∩ Ici 0).Infinite ∧ (ω.pts ∩ Iio 0).Infinite }

/-- Definitional unfolding of `twoSidedInfiniteConfig`. -/
theorem twoSidedInfiniteConfig_def :
    twoSidedInfiniteConfig =
      { ω : PointConfig ℝ | (ω.pts ∩ Ici 0).Infinite ∧ (ω.pts ∩ Iio 0).Infinite } := rfl

/-- Membership characterization for `twoSidedInfiniteConfig`. -/
@[grind =]
theorem mem_twoSidedInfiniteConfig_iff {ω : PointConfig ℝ} :
    ω ∈ twoSidedInfiniteConfig ↔ (ω.pts ∩ Ici 0).Infinite ∧ (ω.pts ∩ Iio 0).Infinite :=
  Iff.rfl

private lemma infinite_inter_Ici_iff (ω : PointConfig ℝ) :
    (ω.pts ∩ Ici 0).Infinite ↔ ∀ N : ℕ, ∃ R : ℕ, N ≤ (ω.pts ∩ Icc (0 : ℝ) R).ncard := by
  constructor
  · intro hinf N
    obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq N
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · refine ⟨0, ?_⟩
      simp only [Finset.card_empty] at hFcard
      omega
    · obtain ⟨R, hR⟩ := exists_nat_ge (F.max' hFne)
      refine ⟨R, ?_⟩
      have hsub : (F : Set ℝ) ⊆ ω.pts ∩ Icc (0 : ℝ) R := fun x hx ↦
        ⟨(hFsub hx).1, (hFsub hx).2, (F.le_max' x hx).trans hR⟩
      have hfin : (ω.pts ∩ Icc (0 : ℝ) R).Finite :=
        ω.finite_inter (Metric.isBounded_Icc (0 : ℝ) R)
      rw [← hFcard, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfin
  · intro hforall hfin
    obtain ⟨R, hR⟩ := hforall ((ω.pts ∩ Ici 0).ncard + 1)
    have hsub : ω.pts ∩ Icc (0 : ℝ) R ⊆ ω.pts ∩ Ici 0 :=
      inter_subset_inter_right _ Icc_subset_Ici_self
    have hle := Set.ncard_le_ncard hsub hfin
    omega

private lemma infinite_inter_Iio_iff (ω : PointConfig ℝ) :
    (ω.pts ∩ Iio 0).Infinite ↔ ∀ N : ℕ, ∃ R : ℕ, N ≤ (ω.pts ∩ Ico (-(R : ℝ)) 0).ncard := by
  constructor
  · intro hinf N
    obtain ⟨F, hFsub, hFcard⟩ := hinf.exists_subset_card_eq N
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · refine ⟨0, ?_⟩
      simp only [Finset.card_empty] at hFcard
      omega
    · obtain ⟨R, hR⟩ := exists_nat_ge (-F.min' hFne)
      refine ⟨R, ?_⟩
      have hsub : (F : Set ℝ) ⊆ ω.pts ∩ Ico (-(R : ℝ)) 0 := fun x hx ↦
        ⟨(hFsub hx).1, by linarith [F.min'_le x hx], (hFsub hx).2⟩
      have hfin : (ω.pts ∩ Ico (-(R : ℝ)) 0).Finite :=
        ω.finite_inter (Metric.isBounded_Ico (-(R : ℝ)) 0)
      rw [← hFcard, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub hfin
  · intro hforall hfin
    obtain ⟨R, hR⟩ := hforall ((ω.pts ∩ Iio 0).ncard + 1)
    have hsub : ω.pts ∩ Ico (-(R : ℝ)) 0 ⊆ ω.pts ∩ Iio 0 :=
      inter_subset_inter_right _ Ico_subset_Iio_self
    have hle := Set.ncard_le_ncard hsub hfin
    omega

/-- `twoSidedInfiniteConfig` is Borel measurable in `PointConfig ℝ`. -/
theorem measurableSet_twoSidedInfiniteConfig :
    MeasurableSet twoSidedInfiniteConfig := by
  have heq : twoSidedInfiniteConfig =
      (⋂ N : ℕ, ⋃ R : ℕ, { ω : PointConfig ℝ | N ≤ (ω.pts ∩ Icc (0 : ℝ) R).ncard }) ∩
      (⋂ N : ℕ, ⋃ R : ℕ, { ω : PointConfig ℝ | N ≤ (ω.pts ∩ Ico (-(R : ℝ)) 0).ncard }) := by
    ext ω
    simp only [mem_twoSidedInfiniteConfig_iff, mem_inter_iff, mem_iInter, mem_iUnion,
      mem_ofPred_eq, infinite_inter_Ici_iff, infinite_inter_Iio_iff]
  rw [heq]
  refine (MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun R ↦ ?_).inter
    (MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun R ↦ ?_)
  · exact measurableSet_le measurable_const
      (measurable_ncard_inter_of_isBounded (Metric.isBounded_Icc (0 : ℝ) R) measurableSet_Icc)
  · exact measurableSet_le measurable_const
      (measurable_ncard_inter_of_isBounded (Metric.isBounded_Ico (-(R : ℝ)) 0) measurableSet_Ico)

/-- Locally finite ordered $\mathbb{Z}$-sequences: `s^i → +∞` as `i → +∞` and `s^i → -∞` as
`i → -∞`. -/
@[expose] def IsLocallyFiniteOrderedSeq (s : OrderedZSeq) : Prop :=
  Tendsto s.1 atTop atTop ∧ Tendsto s.1 atBot atBot

/-- Definitional unfolding of `IsLocallyFiniteOrderedSeq`. -/
theorem isLocallyFiniteOrderedSeq_def (s : OrderedZSeq) :
    IsLocallyFiniteOrderedSeq s ↔ Tendsto s.1 atTop atTop ∧ Tendsto s.1 atBot atBot := Iff.rfl

/-- Characterization of `IsLocallyFiniteOrderedSeq`. -/
@[grind =]
theorem isLocallyFiniteOrderedSeq_iff {s : OrderedZSeq} :
    IsLocallyFiniteOrderedSeq s ↔ Tendsto s.1 atTop atTop ∧ Tendsto s.1 atBot atBot := Iff.rfl

/-- Local finiteness of `Set.range s.1` whenever `s` is locally finite. -/
theorem isLocallyFiniteSet_range_of_isLocallyFiniteOrderedSeq {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) : IsLocallyFiniteSet (Set.range s.1) := by
  rw [isLocallyFiniteSet_iff]
  intro Λ hΛ
  obtain ⟨R, hR⟩ := hΛ.subset_closedBall (0 : ℝ)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hs.1 (R + 1))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp hs.2 (-(R + 1)))
  have hsub : Set.range s.1 ∩ Λ ⊆ s.1 '' Icc M₂ M₁ := by
    rintro x ⟨⟨i, rfl⟩, hxΛ⟩
    have hdist : |s.1 i| ≤ R := by
      have hb := hR hxΛ
      simpa [Real.dist_eq] using hb
    have hlo : M₂ ≤ i := by
      by_contra hlt
      have hlt' : i ≤ M₂ := le_of_not_ge hlt
      have hle := hM₂ i hlt'
      linarith [(abs_le.mp hdist).1]
    have hhi : i ≤ M₁ := by
      by_contra hlt
      have hlt' : M₁ ≤ i := le_of_not_ge hlt
      have hle := hM₁ i hlt'
      linarith [(abs_le.mp hdist).2]
    exact ⟨i, ⟨hlo, hhi⟩, rfl⟩
  exact ((Set.finite_Icc M₂ M₁).image s.1).subset hsub

/-- For any `s : OrderedZSeq`, `Set.range s.1` is locally finite if and only if
`IsLocallyFiniteOrderedSeq s`. -/
theorem isLocallyFiniteOrderedSeq_iff_isLocallyFiniteSet {s : OrderedZSeq} :
    IsLocallyFiniteOrderedSeq s ↔ IsLocallyFiniteSet (Set.range s.1) := by
  refine ⟨isLocallyFiniteSet_range_of_isLocallyFiniteOrderedSeq, fun hlf ↦ ⟨?_, ?_⟩⟩
  · rw [tendsto_atTop_atTop]
    intro b
    by_contra hnot
    push Not at hnot
    have hfin : (Set.range s.1 ∩ Icc (s.1 0) b).Finite :=
      (isLocallyFiniteSet_iff.mp hlf) (Metric.isBounded_Icc (s.1 0) b)
    have himg : (Set.range (fun n : ℕ ↦ s.1 (n : ℤ))) ⊆ Set.range s.1 ∩ Icc (s.1 0) b := by
      rintro _ ⟨n, rfl⟩
      refine ⟨⟨n, rfl⟩, s.2.monotone (by positivity), ?_⟩
      by_contra hb
      push Not at hb
      obtain ⟨i, hi_le, hi_lt⟩ := hnot (n : ℤ)
      exact lt_asymm (hb.trans_le (s.2.monotone hi_le)) hi_lt
    have hinf : (Set.range (fun n : ℕ ↦ s.1 (n : ℤ))).Infinite :=
      Set.infinite_range_of_injective fun m n hmn ↦ by
        exact_mod_cast s.2.injective hmn
    exact hinf (hfin.subset himg)
  · rw [tendsto_atBot_atBot]
    intro b
    by_contra hnot
    push Not at hnot
    have hfin : (Set.range s.1 ∩ Icc b (s.1 0)).Finite :=
      (isLocallyFiniteSet_iff.mp hlf) (Metric.isBounded_Icc b (s.1 0))
    have himg : (Set.range (fun n : ℕ ↦ s.1 (-(n : ℤ)))) ⊆ Set.range s.1 ∩ Icc b (s.1 0) := by
      rintro _ ⟨n, rfl⟩
      refine ⟨⟨-(n : ℤ), rfl⟩, ?_, s.2.monotone (by omega)⟩
      by_contra hb
      push Not at hb
      obtain ⟨i, hi_le, hi_lt⟩ := hnot (-(n : ℤ))
      exact lt_asymm ((s.2.monotone hi_le).trans_lt hb) hi_lt
    have hinf : (Set.range (fun n : ℕ ↦ s.1 (-(n : ℤ)))).Infinite :=
      Set.infinite_range_of_injective fun m n hmn ↦ by
        have := s.2.injective hmn
        omega
    exact hinf (hfin.subset himg)

private lemma tendsto_atTop_ordered_iff (s : OrderedZSeq) :
    Tendsto s.1 atTop atTop ↔ ∀ N : ℕ, ∃ k : ℕ, (N : ℝ) ≤ s.1 (k : ℤ) := by
  constructor
  · intro h N
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp h (N : ℝ))
    obtain ⟨k, hk⟩ := exists_nat_ge M
    exact ⟨k, hM k hk⟩
  · intro h
    rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    obtain ⟨k, hk⟩ := h N
    exact Filter.eventually_atTop.mpr ⟨(k : ℤ), fun i hi ↦ hN.trans (hk.trans (s.2.monotone hi))⟩

private lemma tendsto_atBot_ordered_iff (s : OrderedZSeq) :
    Tendsto s.1 atBot atBot ↔ ∀ N : ℕ, ∃ k : ℕ, s.1 (-(k : ℤ)) ≤ -(N : ℝ) := by
  constructor
  · intro h N
    obtain ⟨M, hM⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp h (-(N : ℝ)))
    obtain ⟨k, hk⟩ := exists_nat_ge (-M)
    refine ⟨k, hM (-(k : ℤ)) ?_⟩
    omega
  · intro h
    rw [Filter.tendsto_atBot]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge (-b)
    obtain ⟨k, hk⟩ := h N
    refine Filter.eventually_atBot.mpr ⟨-(k : ℤ), fun i hi ↦ ?_⟩
    exact ((s.2.monotone hi).trans hk).trans (by linarith)

/-- `{ s : OrderedZSeq | IsLocallyFiniteOrderedSeq s }` is Borel measurable. -/
theorem measurableSet_isLocallyFiniteOrderedSeq :
    MeasurableSet { s : OrderedZSeq | IsLocallyFiniteOrderedSeq s } := by
  have heq : { s : OrderedZSeq | IsLocallyFiniteOrderedSeq s } =
      (⋂ N : ℕ, ⋃ k : ℕ, { s : OrderedZSeq | (N : ℝ) ≤ s.1 (k : ℤ) }) ∩
      (⋂ N : ℕ, ⋃ k : ℕ, { s : OrderedZSeq | s.1 (-(k : ℤ)) ≤ -(N : ℝ) }) := by
    ext s
    simp only [mem_ofPred_eq, isLocallyFiniteOrderedSeq_iff, tendsto_atTop_ordered_iff,
      tendsto_atBot_ordered_iff, mem_inter_iff, mem_iInter, mem_iUnion]
  rw [heq]
  have heval : ∀ i : ℤ, Measurable (fun s : OrderedZSeq ↦ s.1 i) := fun i ↦
    (continuous_apply i).measurable.comp continuous_subtype_val.measurable
  refine (MeasurableSet.iInter fun N : ℕ ↦ MeasurableSet.iUnion fun k : ℕ ↦
    measurableSet_le measurable_const (heval (k : ℤ))).inter
    (MeasurableSet.iInter fun N : ℕ ↦ MeasurableSet.iUnion fun k : ℕ ↦
      measurableSet_le (heval (-(k : ℤ))) measurable_const)

/-- Unlabeling map `\mathfrak{u} : \mathbb{R}_<^{\mathbb{Z}} \to \mathfrak{S}`, returning
`⟨Set.range s.1, _⟩` when `s` is locally finite and `PointConfig.empty` otherwise. -/
@[expose] def unlabelConfig (s : OrderedZSeq) : PointConfig ℝ := by
  classical
  exact if hs : IsLocallyFiniteOrderedSeq s then
    ⟨Set.range s.1, isLocallyFiniteSet_range_of_isLocallyFiniteOrderedSeq hs⟩
  else PointConfig.empty

/-- Definitional unfolding of `unlabelConfig`. -/
theorem unlabelConfig_def (s : OrderedZSeq) :
    unlabelConfig s = by
      classical
      exact if hs : IsLocallyFiniteOrderedSeq s then
        ⟨Set.range s.1, isLocallyFiniteSet_range_of_isLocallyFiniteOrderedSeq hs⟩
      else PointConfig.empty := rfl

/-- On locally finite sequences `s`, `(unlabelConfig s).pts = Set.range s.1`. -/
@[simp, grind =]
theorem pts_unlabelConfig_of_isLocallyFinite {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) :
    (unlabelConfig s).pts = Set.range s.1 := by
  rw [unlabelConfig_def]
  split_ifs
  rfl

/-- On non-locally-finite sequences `s`, `unlabelConfig s = PointConfig.empty`. -/
@[simp]
theorem unlabelConfig_of_not_isLocallyFinite {s : OrderedZSeq}
    (hs : ¬ IsLocallyFiniteOrderedSeq s) :
    unlabelConfig s = PointConfig.empty := by
  rw [unlabelConfig_def]
  split_ifs
  rfl

/-- For every locally finite sequence `s`, `unlabelConfig s` belongs to `twoSidedInfiniteConfig`. -/
theorem unlabelConfig_mem_twoSidedInfiniteConfig {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) :
    unlabelConfig s ∈ twoSidedInfiniteConfig := by
  rw [mem_twoSidedInfiniteConfig_iff, pts_unlabelConfig_of_isLocallyFinite hs]
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hs.1 (0 : ℝ))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atBot.mp (Filter.tendsto_atBot.mp hs.2 (-1 : ℝ))
  refine ⟨?_, ?_⟩
  · have himg : Set.range (fun n : ℕ ↦ s.1 (M₁ + n)) ⊆ Set.range s.1 ∩ Ici 0 := by
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨M₁ + n, rfl⟩, hM₁ (M₁ + n) (by omega)⟩
    exact (Set.infinite_range_of_injective fun m n hmn ↦ by
      have := s.2.injective hmn; omega).mono himg
  · have himg : Set.range (fun n : ℕ ↦ s.1 (M₂ - n)) ⊆ Set.range s.1 ∩ Iio 0 := by
      rintro _ ⟨n, rfl⟩
      exact ⟨⟨M₂ - n, rfl⟩, lt_of_le_of_lt (hM₂ (M₂ - n) (by omega)) (by norm_num)⟩
    exact (Set.infinite_range_of_injective fun m n hmn ↦ by
      have := s.2.injective hmn; omega).mono himg

/-- Counting measure of `unlabelConfig s` for locally finite `s`. -/
theorem toMeasure_unlabelConfig_of_isLocallyFinite {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) :
    (unlabelConfig s).toMeasure = Measure.sum fun i : ℤ ↦ Measure.dirac (s.1 i) := by
  ext A hA
  rw [PointConfig.toMeasure_apply _ hA, pts_unlabelConfig_of_isLocallyFinite hs,
    Measure.sum_apply _ hA]
  simp_rw [Measure.dirac_apply' _ hA]
  let g : { i : ℤ // s.1 i ∈ A } → ↑(Set.range s.1 ∩ A) :=
    fun i ↦ ⟨s.1 i.1, ⟨i.1, rfl⟩, i.2⟩
  have hg_bij : Function.Bijective g := by
    refine ⟨fun i j hij ↦ ?_, fun x ↦ ?_⟩
    · exact Subtype.ext (s.2.injective (congrArg Subtype.val hij))
    · obtain ⟨i, hi⟩ := x.2.1
      exact ⟨⟨i, hi.symm ▸ x.2.2⟩, Subtype.ext hi⟩
  let e := Equiv.ofBijective g hg_bij
  have hind : (fun i : ℤ ↦ A.indicator (1 : ℝ → ℝ≥0∞) (s.1 i)) =
      { i : ℤ | s.1 i ∈ A }.indicator fun _ ↦ (1 : ℝ≥0∞) := by
    ext i; by_cases hi : s.1 i ∈ A <;> simp [hi]
  rw [hind, ← tsum_subtype { i : ℤ | s.1 i ∈ A } (fun _ ↦ (1 : ℝ≥0∞))]
  change ((Set.range s.1 ∩ A).encard : ℝ≥0∞) = ∑' i : { i : ℤ // s.1 i ∈ A }, (1 : ℝ≥0∞)
  rw [← ENNReal.tsum_set_one]
  exact (Equiv.tsum_eq e (fun _ ↦ (1 : ℝ≥0∞))).symm

/-- Measurability of `unlabelConfig : OrderedZSeq → PointConfig ℝ`. -/
@[fun_prop]
theorem measurable_unlabelConfig : Measurable unlabelConfig := by
  rw [measurable_iff_comap_le, eq_comap_toMeasure_instMeasurableSpacePointConfig,
    MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  change Measurable (fun s : OrderedZSeq ↦ (unlabelConfig s).toMeasure)
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  let f : OrderedZSeq → ℝ≥0∞ := fun s ↦ ∑' i : ℤ, A.indicator (1 : ℝ → ℝ≥0∞) (s.1 i)
  have hf : Measurable f := by
    refine Measurable.tsum fun i ↦ ?_
    have hev : Measurable (fun s : OrderedZSeq ↦ s.1 i) :=
      (continuous_apply i).measurable.comp continuous_subtype_val.measurable
    exact (measurable_const.indicator hA).comp hev
  have heq : (fun s : OrderedZSeq ↦ (unlabelConfig s).toMeasure A) =
      { s : OrderedZSeq | IsLocallyFiniteOrderedSeq s }.indicator f := by
    ext s
    by_cases hs : IsLocallyFiniteOrderedSeq s
    · rw [indicator_of_mem hs, toMeasure_unlabelConfig_of_isLocallyFinite hs,
        Measure.sum_apply _ hA]
      simp [f, Measure.dirac_apply' _ hA]
    · rw [indicator_of_notMem hs, unlabelConfig_of_not_isLocallyFinite hs,
        PointConfig.toMeasure_empty, FunLike.coe_zero, Pi.zero_apply]
  rw [heq]
  exact hf.indicator measurableSet_isLocallyFiniteOrderedSeq

end ConfigurationsAndUnlabeling

/-! ### 2. Canonical $\mathbb{Z}$-Labeling Equivalence -/

section CanonicalLabeling

private lemma exists_min_inter_Ici (ω : PointConfig ℝ) (hinf : (ω.pts ∩ Ici 0).Infinite) :
    ∃ m ∈ ω.pts ∩ Ici 0, ∀ x ∈ ω.pts ∩ Ici 0, m ≤ x := by
  obtain ⟨y, hy⟩ := hinf.nonempty
  let F : Set ℝ := ω.pts ∩ Icc (0 : ℝ) y
  have hF_fin : F.Finite := ω.finite_inter (Metric.isBounded_Icc (0 : ℝ) y)
  have hF_ne : F.Nonempty := ⟨y, hy.1, hy.2, le_rfl⟩
  let m : ℝ := hF_fin.toFinset.min' ((Set.Finite.toFinset_nonempty hF_fin).mpr hF_ne)
  have hm_mem : m ∈ F := (hF_fin.mem_toFinset).mp (Finset.min'_mem _ _)
  refine ⟨m, ⟨hm_mem.1, hm_mem.2.1⟩, fun x hx ↦ ?_⟩
  rcases le_or_gt x y with hxy | hyx
  · exact Finset.min'_le _ _ ((hF_fin.mem_toFinset).mpr ⟨hx.1, hx.2, hxy⟩)
  · exact (hm_mem.2.2).trans hyx.le

private lemma exists_min_inter_Ioi (ω : PointConfig ℝ) (hinf : (ω.pts ∩ Ici 0).Infinite)
    (a : ℝ) : ∃ m ∈ ω.pts ∩ Ici 0 ∩ Ioi a, ∀ x ∈ ω.pts ∩ Ici 0 ∩ Ioi a, m ≤ x := by
  have hne : (ω.pts ∩ Ici 0 ∩ Ioi a).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : ω.pts ∩ Ici 0 ⊆ ω.pts ∩ Icc (0 : ℝ) (max a 0) := fun x hx ↦ by
      refine ⟨hx.1, hx.2, ?_⟩
      by_contra hgt
      have hgt' : a < x := lt_of_le_of_lt (le_max_left a 0) (lt_of_not_ge hgt)
      have hmem : x ∈ ω.pts ∩ Ici 0 ∩ Ioi a := ⟨hx, hgt'⟩
      rw [hemp] at hmem
      exact hmem
    exact hinf ((ω.finite_inter (Metric.isBounded_Icc (0 : ℝ) (max a 0))).subset hsub)
  obtain ⟨y, hy⟩ := hne
  let F : Set ℝ := ω.pts ∩ Icc (0 : ℝ) y ∩ Ioi a
  have hF_fin : F.Finite :=
    (ω.finite_inter (Metric.isBounded_Icc (0 : ℝ) y)).subset inter_subset_left
  have hF_ne : F.Nonempty := ⟨y, ⟨hy.1.1, hy.1.2, le_rfl⟩, hy.2⟩
  let m : ℝ := hF_fin.toFinset.min' ((Set.Finite.toFinset_nonempty hF_fin).mpr hF_ne)
  have hm_mem : m ∈ F := (hF_fin.mem_toFinset).mp (Finset.min'_mem _ _)
  refine ⟨m, ⟨⟨hm_mem.1.1, hm_mem.1.2.1⟩, hm_mem.2⟩, fun x hx ↦ ?_⟩
  rcases le_or_gt x y with hxy | hyx
  · exact Finset.min'_le _ _ ((hF_fin.mem_toFinset).mpr ⟨⟨hx.1.1, hx.1.2, hxy⟩, hx.2⟩)
  · exact hm_mem.1.2.2.trans hyx.le

private lemma exists_max_inter_Iio (ω : PointConfig ℝ) (hinf : (ω.pts ∩ Iio 0).Infinite) :
    ∃ M ∈ ω.pts ∩ Iio 0, ∀ x ∈ ω.pts ∩ Iio 0, x ≤ M := by
  obtain ⟨y, hy⟩ := hinf.nonempty
  let F : Set ℝ := ω.pts ∩ Ico y 0
  have hF_fin : F.Finite := ω.finite_inter (Metric.isBounded_Ico y 0)
  have hF_ne : F.Nonempty := ⟨y, hy.1, le_rfl, hy.2⟩
  let M : ℝ := hF_fin.toFinset.max' ((Set.Finite.toFinset_nonempty hF_fin).mpr hF_ne)
  have hM_mem : M ∈ F := (hF_fin.mem_toFinset).mp (Finset.max'_mem _ _)
  refine ⟨M, ⟨hM_mem.1, hM_mem.2.2⟩, fun x hx ↦ ?_⟩
  rcases le_or_gt y x with hyx | hxy
  · exact Finset.le_max' _ _ ((hF_fin.mem_toFinset).mpr ⟨hx.1, hyx, hx.2⟩)
  · exact hxy.le.trans hM_mem.2.1

private lemma exists_max_inter_Iio_lt (ω : PointConfig ℝ) (hinf : (ω.pts ∩ Iio 0).Infinite)
    (a : ℝ) : ∃ M ∈ ω.pts ∩ Iio 0 ∩ Iio a, ∀ x ∈ ω.pts ∩ Iio 0 ∩ Iio a, x ≤ M := by
  have hne : (ω.pts ∩ Iio 0 ∩ Iio a).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : ω.pts ∩ Iio 0 ⊆ ω.pts ∩ Ico (min a 0) 0 := fun x hx ↦ by
      refine ⟨hx.1, ?_, hx.2⟩
      by_contra hlt
      have hlt' : x < a := (lt_of_not_ge hlt).trans_le (min_le_left a 0)
      have hmem : x ∈ ω.pts ∩ Iio 0 ∩ Iio a := ⟨hx, hlt'⟩
      rw [hemp] at hmem
      exact hmem
    exact hinf ((ω.finite_inter (Metric.isBounded_Ico (min a 0) 0)).subset hsub)
  obtain ⟨y, hy⟩ := hne
  let F : Set ℝ := ω.pts ∩ Ico y 0 ∩ Iio a
  have hF_fin : F.Finite :=
    (ω.finite_inter (Metric.isBounded_Ico y 0)).subset inter_subset_left
  have hF_ne : F.Nonempty := ⟨y, ⟨hy.1.1, le_rfl, hy.1.2⟩, hy.2⟩
  let M : ℝ := hF_fin.toFinset.max' ((Set.Finite.toFinset_nonempty hF_fin).mpr hF_ne)
  have hM_mem : M ∈ F := (hF_fin.mem_toFinset).mp (Finset.max'_mem _ _)
  refine ⟨M, ⟨⟨hM_mem.1.1, hM_mem.1.2.2⟩, hM_mem.2⟩, fun x hx ↦ ?_⟩
  rcases le_or_gt y x with hyx | hxy
  · exact Finset.le_max' _ _ ((hF_fin.mem_toFinset).mpr ⟨⟨hx.1.1, hyx, hx.1.2⟩, hx.2⟩)
  · exact hxy.le.trans hM_mem.1.2.1

/-- Nonnegative-index enumerator `l⁰(ω) < l¹(ω) < ...` of `ω.pts ∩ [0, ∞)`. -/
@[expose] def posSeq (ω : PointConfig ℝ) : ℕ → ℝ
  | 0 => sInf (ω.pts ∩ Ici 0)
  | n + 1 => sInf (ω.pts ∩ Ici 0 ∩ Ioi (posSeq ω n))

/-- Negative-index enumerator `l⁻¹(ω) > l⁻²(ω) > ...` of `ω.pts ∩ (-∞, 0)`. -/
@[expose] def negSeq (ω : PointConfig ℝ) : ℕ → ℝ
  | 0 => sSup (ω.pts ∩ Iio 0)
  | n + 1 => sSup (ω.pts ∩ Iio 0 ∩ Iio (negSeq ω n))

private lemma posSeq_mem_and_le {ω : PointConfig ℝ} (hinf : (ω.pts ∩ Ici 0).Infinite) :
    ∀ n : ℕ, posSeq ω n ∈ ω.pts ∩ Ici 0 ∧
      (∀ x ∈ ω.pts ∩ Ici 0, x < posSeq ω n → ∃ k < n, posSeq ω k = x) ∧
      (∀ k < n, posSeq ω k < posSeq ω n) := by
  intro n
  induction n with
  | zero =>
      obtain ⟨m, hm, hm_le⟩ := exists_min_inter_Ici ω hinf
      have hsInf : sInf (ω.pts ∩ Ici 0) = m :=
        le_antisymm (csInf_le ⟨m, fun _ hx ↦ hm_le _ hx⟩ hm) (le_csInf ⟨m, hm⟩ hm_le)
      refine ⟨?_, ?_, ?_⟩
      · simpa [posSeq, hsInf] using hm
      · intro x hx hlt
        rw [posSeq, hsInf] at hlt
        exact absurd (hm_le x hx) (not_le_of_gt hlt)
      · intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      obtain ⟨m, hm, hm_le⟩ := exists_min_inter_Ioi ω hinf (posSeq ω n)
      have hsInf : sInf (ω.pts ∩ Ici 0 ∩ Ioi (posSeq ω n)) = m :=
        le_antisymm (csInf_le ⟨m, fun _ hx ↦ hm_le _ hx⟩ hm) (le_csInf ⟨m, hm⟩ hm_le)
      have hsucc : posSeq ω (n + 1) = m := by simp [posSeq, hsInf]
      have hlt_n : posSeq ω n < posSeq ω (n + 1) := hsucc ▸ hm.2
      refine ⟨hsucc ▸ hm.1, fun x hx hlt ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases hx_gt : posSeq ω n < x
        · exact absurd (hm_le x ⟨hx, hx_gt⟩) (not_le_of_gt (hsucc ▸ hlt))
        · rcases eq_or_lt_of_le (le_of_not_gt hx_gt) with rfl | hlt'
          · exact ⟨n, Nat.lt_succ_self n, rfl⟩
          · obtain ⟨k, hk_lt, hk_eq⟩ := ih.2.1 x hx hlt'
            exact ⟨k, hk_lt.trans (Nat.lt_succ_self n), hk_eq⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | rfl
        · exact (ih.2.2 k hlt').trans hlt_n
        · exact hlt_n

private lemma negSeq_mem_and_ge {ω : PointConfig ℝ} (hinf : (ω.pts ∩ Iio 0).Infinite) :
    ∀ n : ℕ, negSeq ω n ∈ ω.pts ∩ Iio 0 ∧
      (∀ x ∈ ω.pts ∩ Iio 0, negSeq ω n < x → ∃ k < n, negSeq ω k = x) ∧
      (∀ k < n, negSeq ω n < negSeq ω k) := by
  intro n
  induction n with
  | zero =>
      obtain ⟨M, hM, hM_ge⟩ := exists_max_inter_Iio ω hinf
      have hsSup : sSup (ω.pts ∩ Iio 0) = M :=
        le_antisymm (csSup_le ⟨M, hM⟩ hM_ge) (le_csSup ⟨M, fun _ hx ↦ hM_ge _ hx⟩ hM)
      refine ⟨?_, ?_, ?_⟩
      · simpa [negSeq, hsSup] using hM
      · intro x hx hgt
        rw [negSeq, hsSup] at hgt
        exact absurd (hM_ge x hx) (not_le_of_gt hgt)
      · intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
      obtain ⟨M, hM, hM_ge⟩ := exists_max_inter_Iio_lt ω hinf (negSeq ω n)
      have hsSup : sSup (ω.pts ∩ Iio 0 ∩ Iio (negSeq ω n)) = M :=
        le_antisymm (csSup_le ⟨M, hM⟩ hM_ge) (le_csSup ⟨M, fun _ hx ↦ hM_ge _ hx⟩ hM)
      have hsucc : negSeq ω (n + 1) = M := by simp [negSeq, hsSup]
      have hgt_n : negSeq ω (n + 1) < negSeq ω n := hsucc ▸ hM.2
      refine ⟨hsucc ▸ hM.1, fun x hx hgt ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases hx_lt : x < negSeq ω n
        · exact absurd (hM_ge x ⟨hx, hx_lt⟩) (not_le_of_gt (hsucc ▸ hgt))
        · rcases eq_or_lt_of_le (le_of_not_gt hx_lt) with rfl | hgt'
          · exact ⟨n, Nat.lt_succ_self n, rfl⟩
          · obtain ⟨k, hk_lt, hk_eq⟩ := ih.2.1 x hx hgt'
            exact ⟨k, hk_lt.trans (Nat.lt_succ_self n), hk_eq⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt' | rfl
        · exact hgt_n.trans (ih.2.2 k hlt')
        · exact hgt_n

private lemma ncard_range_fin_le {α : Type*} {n : ℕ} (g : Fin n → α) :
    (Set.range g).ncard ≤ n := by
  have heq : Set.range g = g '' Set.univ := (Set.image_univ).symm
  rw [heq]
  exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans_eq (by simp [Nat.card_eq_fintype_card])

private lemma ncard_range_fin_eq_of_injective {α : Type*} {n : ℕ} {g : Fin n → α}
    (hg : Function.Injective g) : (Set.range g).ncard = n := by
  rw [Set.ncard_range_of_injective hg, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma posSeq_le_iff_ncard {ω : PointConfig ℝ} (hinf : (ω.pts ∩ Ici 0).Infinite)
    (n : ℕ) (r : ℝ) :
    posSeq ω n ≤ r ↔ n + 1 ≤ (ω.pts ∩ Icc (0 : ℝ) r).ncard := by
  have hfin : (ω.pts ∩ Icc (0 : ℝ) r).Finite := ω.finite_inter (Metric.isBounded_Icc (0 : ℝ) r)
  have hinj : Function.Injective (posSeq ω) := fun a b hab ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab ((posSeq_mem_and_le hinf b).2.2 a h).ne
    · rfl
    · exact absurd hab.symm ((posSeq_mem_and_le hinf a).2.2 b h).ne
  constructor
  · intro hle
    let f : Fin (n + 1) → ℝ := fun k ↦ posSeq ω k.1
    have hfin_f : Function.Injective f := fun a b hab ↦ Fin.ext (hinj hab)
    have hsub : Set.range f ⊆ ω.pts ∩ Icc (0 : ℝ) r := by
      rintro _ ⟨k, rfl⟩
      have hk_mem := (posSeq_mem_and_le hinf k.1).1
      have hk_le : posSeq ω k.1 ≤ posSeq ω n := by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp k.2) with h_eq | h_lt
        · rw [h_eq]
        · exact ((posSeq_mem_and_le hinf n).2.2 k.1 h_lt).le
      exact ⟨hk_mem.1, hk_mem.2, hk_le.trans hle⟩
    exact (ncard_range_fin_eq_of_injective hfin_f) ▸ Set.ncard_le_ncard hsub hfin
  · intro hcard
    by_contra hgt
    have hr_lt : r < posSeq ω n := lt_of_not_ge hgt
    let g : Fin n → ℝ := fun k ↦ posSeq ω k.1
    have hsub : ω.pts ∩ Icc (0 : ℝ) r ⊆ Set.range g := fun x hx ↦ by
      obtain ⟨k, hk, hkeq⟩ :=
        (posSeq_mem_and_le hinf n).2.1 x ⟨hx.1, hx.2.1⟩ (hx.2.2.trans_lt hr_lt)
      exact ⟨⟨k, hk⟩, hkeq⟩
    have hg_fin : (Set.range g).Finite := Set.finite_range g
    have hle_n : (ω.pts ∩ Icc (0 : ℝ) r).ncard ≤ n :=
      (Set.ncard_le_ncard hsub hg_fin).trans (ncard_range_fin_le g)
    omega

private lemma negSeq_ge_iff_ncard {ω : PointConfig ℝ} (hinf : (ω.pts ∩ Iio 0).Infinite)
    (n : ℕ) (r : ℝ) :
    r ≤ negSeq ω n ↔ n + 1 ≤ (ω.pts ∩ Ico r 0).ncard := by
  have hfin : (ω.pts ∩ Ico r 0).Finite := ω.finite_inter (Metric.isBounded_Ico r 0)
  have hinj : Function.Injective (negSeq ω) := fun a b hab ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab ((negSeq_mem_and_ge hinf b).2.2 a h).ne'
    · rfl
    · exact absurd hab.symm ((negSeq_mem_and_ge hinf a).2.2 b h).ne'
  constructor
  · intro hge
    let f : Fin (n + 1) → ℝ := fun k ↦ negSeq ω k.1
    have hfin_f : Function.Injective f := fun a b hab ↦ Fin.ext (hinj hab)
    have hsub : Set.range f ⊆ ω.pts ∩ Ico r 0 := by
      rintro _ ⟨k, rfl⟩
      have hk_mem := (negSeq_mem_and_ge hinf k.1).1
      have hk_ge : negSeq ω n ≤ negSeq ω k.1 := by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp k.2) with h_eq | h_lt
        · rw [h_eq]
        · exact ((negSeq_mem_and_ge hinf n).2.2 k.1 h_lt).le
      exact ⟨hk_mem.1, hge.trans hk_ge, hk_mem.2⟩
    exact (ncard_range_fin_eq_of_injective hfin_f) ▸ Set.ncard_le_ncard hsub hfin
  · intro hcard
    by_contra hlt
    have hr_gt : negSeq ω n < r := lt_of_not_ge hlt
    let g : Fin n → ℝ := fun k ↦ negSeq ω k.1
    have hsub : ω.pts ∩ Ico r 0 ⊆ Set.range g := fun x hx ↦ by
      obtain ⟨k, hk, hkeq⟩ :=
        (negSeq_mem_and_ge hinf n).2.1 x ⟨hx.1, hx.2.2⟩ (hr_gt.trans_le hx.2.1)
      exact ⟨⟨k, hk⟩, hkeq⟩
    have hg_fin : (Set.range g).Finite := Set.finite_range g
    have hle_n : (ω.pts ∩ Ico r 0).ncard ≤ n :=
      (Set.ncard_le_ncard hsub hg_fin).trans (ncard_range_fin_le g)
    omega

/-- Coordinate-wise canonical $\mathbb{Z}$-labeling function on `PointConfig ℝ`. -/
@[expose] def canonicalLabelFun (ω : PointConfig ℝ) (i : ℤ) : ℝ :=
  if 0 ≤ i then posSeq ω i.toNat else negSeq ω (-i - 1).toNat

/-- Strict monotonicity of `canonicalLabelFun ω` on `twoSidedInfiniteConfig`. -/
theorem strictMono_canonicalLabelFun {ω : PointConfig ℝ} (hω : ω ∈ twoSidedInfiniteConfig) :
    StrictMono (canonicalLabelFun ω) := by
  intro i j hij
  rcases le_or_gt 0 i with hi | hi <;> rcases le_or_gt 0 j with hj | hj
  · simp only [canonicalLabelFun, hi, hj, ite_true]
    have hnat : i.toNat < j.toNat := by omega
    exact (posSeq_mem_and_le hω.1 j.toNat).2.2 i.toNat hnat
  · omega
  · simp only [canonicalLabelFun, not_le.mpr hi, hj, ite_false, ite_true]
    have hn : negSeq ω (-i - 1).toNat < 0 := (negSeq_mem_and_ge hω.2 _).1.2
    have hp : 0 ≤ posSeq ω j.toNat := (posSeq_mem_and_le hω.1 _).1.2
    exact hn.trans_le hp
  · simp only [canonicalLabelFun, not_le.mpr hi, not_le.mpr hj, ite_false]
    have hnat : (-j - 1).toNat < (-i - 1).toNat := by omega
    exact (negSeq_mem_and_ge hω.2 (-i - 1).toNat).2.2 (-j - 1).toNat hnat

/-- Canonical measurable $\mathbb{Z}$-labeling map
`\mathfrak{l} : \mathfrak{S} \to \mathbb{R}_<^{\mathbb{Z}}`, ordering `ω.pts ∩ [0, ∞)` at
nonnegative indices (`\mathfrak{l}^0(ω) = \min\{s \in \omega : s \ge 0\}`) and
`ω.pts ∩ (-∞, 0)` at negative indices on `twoSidedInfiniteConfig` (defaulting to `(i)_{i ∈ ℤ}`
off `twoSidedInfiniteConfig`). -/
@[expose] def canonicalLabel (ω : PointConfig ℝ) : OrderedZSeq := by
  classical
  exact if hω : ω ∈ twoSidedInfiniteConfig then
    ⟨canonicalLabelFun ω, strictMono_canonicalLabelFun hω⟩
  else ⟨fun i : ℤ ↦ (i : ℝ), fun _ _ h ↦ Int.cast_lt.mpr h⟩

/-- Off `twoSidedInfiniteConfig`, `canonicalLabel ω` defaults to the integer sequence `(i)`. -/
theorem canonicalLabel_of_not_mem {ω : PointConfig ℝ} (hω : ω ∉ twoSidedInfiniteConfig) (i : ℤ) :
    (canonicalLabel ω).1 i = (i : ℝ) := by
  classical
  simp [canonicalLabel, hω]

/-- On `twoSidedInfiniteConfig`, `(canonicalLabel ω).1 i = canonicalLabelFun ω i`. -/
@[simp, grind =]
theorem canonicalLabel_apply_of_mem {ω : PointConfig ℝ} (hω : ω ∈ twoSidedInfiniteConfig) (i : ℤ) :
    (canonicalLabel ω).1 i = canonicalLabelFun ω i := by
  classical
  simp [canonicalLabel, hω]

/-- On `twoSidedInfiniteConfig`, `(canonicalLabel ω).1 0 = sInf (ω.pts ∩ Ici 0)`. -/
theorem canonicalLabel_zero_eq_sInf {ω : PointConfig ℝ} (hω : ω ∈ twoSidedInfiniteConfig) :
    (canonicalLabel ω).1 0 = sInf (ω.pts ∩ Ici 0) := by
  simp [canonicalLabel_apply_of_mem hω, canonicalLabelFun, posSeq]

/-- On `twoSidedInfiniteConfig`, every coordinate `(canonicalLabel ω).1 i` belongs to `ω.pts`. -/
theorem canonicalLabel_mem_pts_of_mem {ω : PointConfig ℝ} (hω : ω ∈ twoSidedInfiniteConfig)
    (i : ℤ) : (canonicalLabel ω).1 i ∈ ω.pts := by
  rw [canonicalLabel_apply_of_mem hω, canonicalLabelFun]
  split_ifs
  · exact (posSeq_mem_and_le hω.1 i.toNat).1.1
  · exact (negSeq_mem_and_ge hω.2 (-i - 1).toNat).1.1

/-- On `twoSidedInfiniteConfig`, `Set.range (canonicalLabel ω).1 = ω.pts`. -/
theorem range_canonicalLabel_of_mem {ω : PointConfig ℝ} (hω : ω ∈ twoSidedInfiniteConfig) :
    Set.range (canonicalLabel ω).1 = ω.pts := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    exact canonicalLabel_mem_pts_of_mem hω i
  · by_cases hx0 : 0 ≤ x
    · let n : ℕ := (ω.pts ∩ Ico (0 : ℝ) x).ncard
      have hfin_lt : (ω.pts ∩ Ico (0 : ℝ) x).Finite :=
        ω.finite_inter (Metric.isBounded_Ico (0 : ℝ) x)
      have hcc_eq : ω.pts ∩ Icc (0 : ℝ) x = insert x (ω.pts ∩ Ico (0 : ℝ) x) := by
        ext y
        simp only [mem_inter_iff, mem_Icc, mem_Ico, mem_insert_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨hy, hy0, hyx⟩
          rcases eq_or_lt_of_le hyx with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hy0, hlt⟩
        · rintro (rfl | ⟨hy, hy0, hlt⟩)
          · exact ⟨hx, hx0, le_rfl⟩
          · exact ⟨hy, hy0, hlt.le⟩
      have hx_not_mem : x ∉ ω.pts ∩ Ico (0 : ℝ) x := fun h ↦ lt_irrefl x h.2.2
      have hcard_cc : (ω.pts ∩ Icc (0 : ℝ) x).ncard = n + 1 := by
        rw [hcc_eq, Set.ncard_insert_of_notMem hx_not_mem hfin_lt]
      have hle : posSeq ω n ≤ x :=
        (posSeq_le_iff_ncard hω.1 n x).mpr (le_of_eq hcard_cc.symm)
      have hge : x ≤ posSeq ω n := by
        by_contra hlt
        have hlt' : posSeq ω n < x := lt_of_not_ge hlt
        let f : Fin (n + 1) → ℝ := fun k ↦ posSeq ω k.1
        have hinj : Function.Injective f := fun a b hab ↦ Fin.ext <| by
          rcases lt_trichotomy a.1 b.1 with h | heq | h
          · exact absurd hab ((posSeq_mem_and_le hω.1 b.1).2.2 a.1 h).ne
          · exact heq
          · exact absurd hab.symm ((posSeq_mem_and_le hω.1 a.1).2.2 b.1 h).ne
        have hsub : Set.range f ⊆ ω.pts ∩ Ico (0 : ℝ) x := by
          rintro _ ⟨k, rfl⟩
          have hk_mem := (posSeq_mem_and_le hω.1 k.1).1
          have hk_le : posSeq ω k.1 ≤ posSeq ω n := by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp k.2) with heq | hlt_k
            · rw [heq]
            · exact ((posSeq_mem_and_le hω.1 n).2.2 k.1 hlt_k).le
          exact ⟨hk_mem.1, hk_mem.2, hk_le.trans_lt hlt'⟩
        have hcard : (Set.range f).ncard = n + 1 := ncard_range_fin_eq_of_injective hinj
        have hle_n := Set.ncard_le_ncard hsub hfin_lt
        omega
      refine ⟨(n : ℤ), ?_⟩
      rw [canonicalLabel_apply_of_mem hω, canonicalLabelFun]
      simp [le_antisymm hle hge]
    · have hx_lt : x < 0 := lt_of_not_ge hx0
      let n : ℕ := (ω.pts ∩ Ioo x 0).ncard
      have hfin_gt : (ω.pts ∩ Ioo x 0).Finite :=
        ω.finite_inter (Metric.isBounded_Ioo x 0)
      have hco_eq : ω.pts ∩ Ico x 0 = insert x (ω.pts ∩ Ioo x 0) := by
        ext y
        simp only [mem_inter_iff, mem_Ico, mem_Ioo, mem_insert_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨hy, hyx, hy0⟩
          rcases eq_or_lt_of_le hyx with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨hy, hgt, hy0⟩
        · rintro (rfl | ⟨hy, hgt, hy0⟩)
          · exact ⟨hx, le_rfl, hx_lt⟩
          · exact ⟨hy, hgt.le, hy0⟩
      have hx_not_mem : x ∉ ω.pts ∩ Ioo x 0 := fun h ↦ lt_irrefl x h.2.1
      have hcard_co : (ω.pts ∩ Ico x 0).ncard = n + 1 := by
        rw [hco_eq, Set.ncard_insert_of_notMem hx_not_mem hfin_gt]
      have hge : x ≤ negSeq ω n :=
        (negSeq_ge_iff_ncard hω.2 n x).mpr (le_of_eq hcard_co.symm)
      have hle : negSeq ω n ≤ x := by
        by_contra hlt
        have hlt' : x < negSeq ω n := lt_of_not_ge hlt
        let f : Fin (n + 1) → ℝ := fun k ↦ negSeq ω k.1
        have hinj : Function.Injective f := fun a b hab ↦ Fin.ext <| by
          rcases lt_trichotomy a.1 b.1 with h | heq | h
          · exact absurd hab ((negSeq_mem_and_ge hω.2 b.1).2.2 a.1 h).ne'
          · exact heq
          · exact absurd hab.symm ((negSeq_mem_and_ge hω.2 a.1).2.2 b.1 h).ne'
        have hsub : Set.range f ⊆ ω.pts ∩ Ioo x 0 := by
          rintro _ ⟨k, rfl⟩
          have hk_mem := (negSeq_mem_and_ge hω.2 k.1).1
          have hk_ge : negSeq ω n ≤ negSeq ω k.1 := by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp k.2) with heq | hlt_k
            · rw [heq]
            · exact ((negSeq_mem_and_ge hω.2 n).2.2 k.1 hlt_k).le
          exact ⟨hk_mem.1, hlt'.trans_le hk_ge, hk_mem.2⟩
        have hcard : (Set.range f).ncard = n + 1 := ncard_range_fin_eq_of_injective hinj
        have hle_n := Set.ncard_le_ncard hsub hfin_gt
        omega
      refine ⟨-((n : ℤ) + 1), ?_⟩
      have hneg : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
      have hto : (-(-((n : ℤ) + 1)) - 1).toNat = n := by omega
      rw [canonicalLabel_apply_of_mem hω, canonicalLabelFun]
      simp only [hneg, ite_false, hto]
      exact le_antisymm hle hge

/-- `canonicalLabel ω` is always locally finite (`IsLocallyFiniteOrderedSeq`). -/
theorem isLocallyFiniteOrderedSeq_canonicalLabel (ω : PointConfig ℝ) :
    IsLocallyFiniteOrderedSeq (canonicalLabel ω) := by
  classical
  by_cases hω : ω ∈ twoSidedInfiniteConfig
  · rw [isLocallyFiniteOrderedSeq_iff, tendsto_atTop_ordered_iff, tendsto_atBot_ordered_iff]
    refine ⟨fun N ↦ ?_, fun N ↦ ?_⟩
    · let k : ℕ := (ω.pts ∩ Icc (0 : ℝ) N).ncard
      refine ⟨k, ?_⟩
      have hlt : (N : ℝ) < posSeq ω k := by
        by_contra hle
        have hk_le : posSeq ω k ≤ (N : ℝ) := le_of_not_gt hle
        have hcard := (posSeq_le_iff_ncard hω.1 k N).mp hk_le
        omega
      have hpos : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      rw [canonicalLabel_apply_of_mem hω, canonicalLabelFun]
      simp only [hpos, ite_true, Int.toNat_natCast]
      exact hlt.le
    · let k : ℕ := (ω.pts ∩ Ico (-(N : ℝ)) 0).ncard
      refine ⟨k + 1, ?_⟩
      have hgt : negSeq ω k < -(N : ℝ) := by
        by_contra hle
        have hk_ge : -(N : ℝ) ≤ negSeq ω k := le_of_not_gt hle
        have hcard := (negSeq_ge_iff_ncard hω.2 k (-(N : ℝ))).mp hk_ge
        omega
      have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
      have hto : (-(-((k + 1 : ℕ) : ℤ)) - 1).toNat = k := by omega
      rw [canonicalLabel_apply_of_mem hω, canonicalLabelFun]
      simp only [hneg, ite_false, hto]
      exact hgt.le
  · rw [isLocallyFiniteOrderedSeq_iff, tendsto_atTop_ordered_iff, tendsto_atBot_ordered_iff]
    refine ⟨fun N ↦ ⟨N, ?_⟩, fun N ↦ ⟨N, ?_⟩⟩
    · rw [canonicalLabel_of_not_mem hω]; norm_num
    · rw [canonicalLabel_of_not_mem hω]; simp

/-- Right-inverse identity `\mathfrak{u} \circ \mathfrak{l} = \mathrm{id}` on
`twoSidedInfiniteConfig`. -/
@[simp]
theorem unlabelConfig_canonicalLabel {ω : PointConfig ℝ} (hω : ω ∈ twoSidedInfiniteConfig) :
    unlabelConfig (canonicalLabel ω) = ω := by
  ext x
  rw [pts_unlabelConfig_of_isLocallyFinite (isLocallyFiniteOrderedSeq_canonicalLabel ω),
    range_canonicalLabel_of_mem hω]

/-- On `twoSidedInfiniteConfig`, `(canonicalLabel ω).1 (-1) < 0` and `0 ≤ (canonicalLabel ω).1 0`,
so `innerRestrict m (canonicalLabel ω).1` always lies in `labelZeroChamber m`. -/
theorem innerRestrict_canonicalLabel_mem_labelZeroChamber (m : ℕ) {ω : PointConfig ℝ}
    (hω : ω ∈ twoSidedInfiniteConfig) :
    innerRestrict m (canonicalLabel ω).1 ∈ labelZeroChamber m := by
  rw [mem_labelZeroChamber_iff]
  refine ⟨fun _hm ↦ ?_, fun _hm ↦ ?_⟩
  · rw [innerRestrict_apply, canonicalLabel_apply_of_mem hω, canonicalLabelFun]
    exact (posSeq_mem_and_le hω.1 0).1.2
  · rw [innerRestrict_apply, canonicalLabel_apply_of_mem hω, canonicalLabelFun]
    exact (negSeq_mem_and_ge hω.2 0).1.2

/-- Measurability of `canonicalLabel : PointConfig ℝ → OrderedZSeq`. -/
@[fun_prop]
theorem measurable_canonicalLabel : Measurable canonicalLabel := by
  rw [measurable_iff_comap_le, Subtype.instMeasurableSpace, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : 0 ≤ i
  · refine measurable_of_Iic fun r ↦ ?_
    have hpre : (fun ω : PointConfig ℝ ↦ (canonicalLabel ω).1 i) ⁻¹' Iic r =
        (twoSidedInfiniteConfig ∩
          { ω : PointConfig ℝ | i.toNat + 1 ≤ (ω.pts ∩ Icc (0 : ℝ) r).ncard }) ∪
          (twoSidedInfiniteConfigᶜ ∩ { _ω | (i : ℝ) ≤ r }) := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      by_cases hω : ω ∈ twoSidedInfiniteConfig
      · simp only [hω, true_and, not_true_eq_false, false_and, or_false]
        rw [canonicalLabel_apply_of_mem hω, canonicalLabelFun]
        simp only [hi, ite_true]
        exact posSeq_le_iff_ncard hω.1 i.toNat r
      · simp [hω, canonicalLabel_of_not_mem hω i]
    change MeasurableSet ((fun ω : PointConfig ℝ ↦ (canonicalLabel ω).1 i) ⁻¹' Iic r)
    rw [hpre]
    refine (measurableSet_twoSidedInfiniteConfig.inter
      (measurableSet_le measurable_const
        (measurable_ncard_inter_of_isBounded (Metric.isBounded_Icc (0 : ℝ) r)
          measurableSet_Icc))).union
      (measurableSet_twoSidedInfiniteConfig.compl.inter ?_)
    by_cases hir : (i : ℝ) ≤ r
    · simp [hir]
    · simp [hir]
  · refine measurable_of_Ici fun r ↦ ?_
    have hpre : (fun ω : PointConfig ℝ ↦ (canonicalLabel ω).1 i) ⁻¹' Ici r =
        (twoSidedInfiniteConfig ∩
          { ω : PointConfig ℝ | (-i - 1).toNat + 1 ≤ (ω.pts ∩ Ico r 0).ncard }) ∪
          (twoSidedInfiniteConfigᶜ ∩ { _ω | r ≤ (i : ℝ) }) := by
      ext ω
      simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      by_cases hω : ω ∈ twoSidedInfiniteConfig
      · simp only [hω, true_and, not_true_eq_false, false_and, or_false]
        rw [canonicalLabel_apply_of_mem hω, canonicalLabelFun]
        simp only [hi, ite_false]
        exact negSeq_ge_iff_ncard hω.2 (-i - 1).toNat r
      · simp [hω, canonicalLabel_of_not_mem hω i]
    change MeasurableSet ((fun ω : PointConfig ℝ ↦ (canonicalLabel ω).1 i) ⁻¹' Ici r)
    rw [hpre]
    refine (measurableSet_twoSidedInfiniteConfig.inter
      (measurableSet_le measurable_const
        (measurable_ncard_inter_of_isBounded (Metric.isBounded_Ico r 0)
          measurableSet_Ico))).union
      (measurableSet_twoSidedInfiniteConfig.compl.inter ?_)
    by_cases hri : r ≤ (i : ℝ)
    · simp [hri]
    · simp [hri]

end CanonicalLabeling

/-! ### 3. Partial Unlabeling and Ergodic Density Boxes -/

section PartialUnlabelingAndDensityBoxes

/-- Unlabeling map on outer configurations `OuterIdx m → ℝ`, returning `⟨Set.range y, _⟩` when
`Set.range y` is locally finite and `PointConfig.empty` otherwise. -/
@[expose] def unlabelOuterConfig (m : ℕ) (y : OuterIdx m → ℝ) : PointConfig ℝ := by
  classical
  exact if hy : IsLocallyFiniteSet (Set.range y) then ⟨Set.range y, hy⟩ else PointConfig.empty

/-- Definitional unfolding of `unlabelOuterConfig`. -/
theorem unlabelOuterConfig_def (m : ℕ) (y : OuterIdx m → ℝ) :
    unlabelOuterConfig m y = by
      classical
      exact if hy : IsLocallyFiniteSet (Set.range y) then
        ⟨Set.range y, hy⟩
      else PointConfig.empty := rfl

/-- For locally finite `s : OrderedZSeq`, `Set.range (outerRestrict m s.1)` is locally finite. -/
theorem isLocallyFiniteSet_outerRestrict_of_isLocallyFiniteOrderedSeq (m : ℕ) {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) :
    IsLocallyFiniteSet (Set.range (outerRestrict m s.1)) := by
  refine (isLocallyFiniteSet_range_of_isLocallyFiniteOrderedSeq hs).subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.1, rfl⟩

/-- On locally finite `s : OrderedZSeq`, `(unlabelOuterConfig m (outerRestrict m s.1)).pts` equals
`Set.range (outerRestrict m s.1)`. -/
@[simp, grind =]
theorem pts_unlabelOuterConfig_outerRestrict (m : ℕ) {s : OrderedZSeq}
    (hs : IsLocallyFiniteOrderedSeq s) :
    (unlabelOuterConfig m (outerRestrict m s.1)).pts = Set.range (outerRestrict m s.1) := by
  rw [unlabelOuterConfig_def]
  have hy := isLocallyFiniteSet_outerRestrict_of_isLocallyFiniteOrderedSeq m hs
  split_ifs
  rfl

/-- If `s : OrderedZSeq` has locally finite outer range `Set.range (outerRestrict m s.1)`, then
`IsLocallyFiniteOrderedSeq s`. -/
theorem isLocallyFiniteOrderedSeq_of_isLocallyFiniteSet_outerRestrict (m : ℕ) {s : OrderedZSeq}
    (hlf : IsLocallyFiniteSet (Set.range (outerRestrict m s.1))) :
    IsLocallyFiniteOrderedSeq s := by
  rw [isLocallyFiniteOrderedSeq_iff, tendsto_atTop_atTop, tendsto_atBot_atBot]
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hfin : (Set.range (outerRestrict m s.1) ∩ Icc (s.1 (m : ℤ)) b).Finite :=
      (isLocallyFiniteSet_iff.mp hlf) (Metric.isBounded_Icc (s.1 (m : ℤ)) b)
    let g : ℕ → ℝ := fun n ↦ s.1 ((m + n : ℕ) : ℤ)
    have himg : Set.range g ⊆ Set.range (outerRestrict m s.1) ∩ Icc (s.1 (m : ℤ)) b := by
      rintro _ ⟨n, rfl⟩
      have hidx : (m : ℤ) ≤ |((m + n : ℕ) : ℤ)| :=
        le_abs.mpr (Or.inl (by exact_mod_cast Nat.le_add_right m n))
      refine ⟨⟨⟨((m + n : ℕ) : ℤ), hidx⟩, rfl⟩, s.2.monotone (by omega), ?_⟩
      by_contra hb
      push Not at hb
      obtain ⟨i, hi_le, hi_lt⟩ := hnot (((m + n : ℕ) : ℤ))
      exact lt_asymm (hb.trans_le (s.2.monotone hi_le)) hi_lt
    have hinf : (Set.range g).Infinite :=
      Set.infinite_range_of_injective fun a c hac ↦ by
        have := s.2.injective hac
        omega
    exact hinf (hfin.subset himg)
  · by_contra hnot
    push Not at hnot
    have hfin : (Set.range (outerRestrict m s.1) ∩ Icc b (s.1 (-(m : ℤ)))).Finite :=
      (isLocallyFiniteSet_iff.mp hlf) (Metric.isBounded_Icc b (s.1 (-(m : ℤ))))
    let g : ℕ → ℝ := fun n ↦ s.1 (-((m + n : ℕ) : ℤ))
    have himg : Set.range g ⊆ Set.range (outerRestrict m s.1) ∩ Icc b (s.1 (-(m : ℤ))) := by
      rintro _ ⟨n, rfl⟩
      have hidx : (m : ℤ) ≤ |-((m + n : ℕ) : ℤ)| := by
        rw [abs_neg]
        exact le_abs.mpr (Or.inl (by exact_mod_cast Nat.le_add_right m n))
      have hle_m : -((m + n : ℕ) : ℤ) ≤ -(m : ℤ) := by omega
      refine ⟨⟨⟨-((m + n : ℕ) : ℤ), hidx⟩, rfl⟩, ?_, s.2.monotone hle_m⟩
      by_contra hb
      push Not at hb
      obtain ⟨i, hi_le, hi_lt⟩ := hnot (-((m + n : ℕ) : ℤ))
      exact lt_asymm ((s.2.monotone hi_le).trans_lt hb) hi_lt
    have hinf : (Set.range g).Infinite :=
      Set.infinite_range_of_injective fun a c hac ↦ by
        have := s.2.injective hac
        omega
    exact hinf (hfin.subset himg)

/-- Measurability of `s ↦ unlabelOuterConfig m (outerRestrict m s.1)` on `OrderedZSeq`. -/
@[fun_prop]
theorem measurable_unlabelOuterConfig_comp_outerRestrict (m : ℕ) :
    Measurable (fun s : OrderedZSeq ↦ unlabelOuterConfig m (outerRestrict m s.1)) := by
  classical
  rw [measurable_iff_comap_le, eq_comap_toMeasure_instMeasurableSpacePointConfig,
    MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  change Measurable (fun s : OrderedZSeq ↦ (unlabelOuterConfig m (outerRestrict m s.1)).toMeasure)
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  let f : OrderedZSeq → ℝ≥0∞ :=
    fun s ↦ ∑' i : OuterIdx m, A.indicator (1 : ℝ → ℝ≥0∞) (s.1 i.1)
  have hf : Measurable f := by
    refine Measurable.tsum fun i ↦ ?_
    have hev : Measurable (fun s : OrderedZSeq ↦ s.1 i.1) :=
      (continuous_apply i.1).measurable.comp continuous_subtype_val.measurable
    exact (measurable_const.indicator hA).comp hev
  have heq : (fun s : OrderedZSeq ↦ (unlabelOuterConfig m (outerRestrict m s.1)).toMeasure A) =
      { s : OrderedZSeq | IsLocallyFiniteOrderedSeq s }.indicator f := by
    ext s
    by_cases hs : IsLocallyFiniteOrderedSeq s
    · rw [indicator_of_mem hs, PointConfig.toMeasure_apply _ hA,
        pts_unlabelOuterConfig_outerRestrict m hs]
      let g : { i : OuterIdx m // s.1 i.1 ∈ A } → ↑(Set.range (outerRestrict m s.1) ∩ A) :=
        fun i ↦ ⟨s.1 i.1.1, ⟨i.1, rfl⟩, i.2⟩
      have hg_bij : Function.Bijective g := by
        refine ⟨fun i j hij ↦ ?_, fun x ↦ ?_⟩
        · exact Subtype.ext (Subtype.ext (s.2.injective (congrArg Subtype.val hij)))
        · obtain ⟨i, hi⟩ := x.2.1
          rw [outerRestrict_apply] at hi
          exact ⟨⟨i, hi.symm ▸ x.2.2⟩, Subtype.ext hi⟩
      let e := Equiv.ofBijective g hg_bij
      have hind : (fun i : OuterIdx m ↦ A.indicator (1 : ℝ → ℝ≥0∞) (s.1 i.1)) =
          { i : OuterIdx m | s.1 i.1 ∈ A }.indicator fun _ ↦ (1 : ℝ≥0∞) := by
        ext i; by_cases hi : s.1 i.1 ∈ A <;> simp [hi]
      change ((Set.range (outerRestrict m s.1) ∩ A).encard : ℝ≥0∞) = f s
      simp only [f, hind, ← tsum_subtype { i : OuterIdx m | s.1 i.1 ∈ A } (fun _ ↦ (1 : ℝ≥0∞))]
      rw [← ENNReal.tsum_set_one]
      exact (Equiv.tsum_eq e (fun _ ↦ (1 : ℝ≥0∞))).symm
    · have hnlf : ¬ IsLocallyFiniteSet (Set.range (outerRestrict m s.1)) := fun h ↦
        hs (isLocallyFiniteOrderedSeq_of_isLocallyFiniteSet_outerRestrict m h)
      have hm_not : s ∉ { s : OrderedZSeq | IsLocallyFiniteOrderedSeq s } := hs
      rw [indicator_of_notMem hm_not, unlabelOuterConfig_def]
      simp [hnlf]
  rw [heq]
  exact hf.indicator measurableSet_isLocallyFiniteOrderedSeq

/-- Partial `m`-unlabeling `\mathfrak{u}^{[m]}(x) = (x^m, \sum_{|j| \ge m} \delta_{x^j})` on
`OrderedZSeq`. -/
@[expose] def partialUnlabel (m : ℕ) (x : OrderedZSeq) :
    EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ :=
  (innerRestrict m x.1, unlabelOuterConfig m (outerRestrict m x.1))

/-- Definitional unfolding of `partialUnlabel`. -/
theorem partialUnlabel_def (m : ℕ) (x : OrderedZSeq) :
    partialUnlabel m x = (innerRestrict m x.1, unlabelOuterConfig m (outerRestrict m x.1)) := rfl

/-- Measurability of `partialUnlabel m`. -/
@[fun_prop]
theorem measurable_partialUnlabel (m : ℕ) : Measurable (partialUnlabel m) :=
  ((continuous_innerRestrict m).measurable.comp continuous_subtype_val.measurable).prodMk
    (measurable_unlabelOuterConfig_comp_outerRestrict m)

/-- Recombination of inner coordinates and unlabeled outer points recovers `(unlabelConfig x).pts`
whenever `IsLocallyFiniteOrderedSeq x`. -/
theorem union_pts_partialUnlabel_of_isLocallyFinite (m : ℕ) {x : OrderedZSeq}
    (hx : IsLocallyFiniteOrderedSeq x) :
    Set.range (partialUnlabel m x).1 ∪ (partialUnlabel m x).2.pts = (unlabelConfig x).pts := by
  rw [partialUnlabel_def, pts_unlabelOuterConfig_outerRestrict m hx,
    pts_unlabelConfig_of_isLocallyFinite hx]
  ext z
  simp only [mem_union, mem_range, innerRestrict_apply, outerRestrict_apply]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨i.1, rfl⟩
    · exact ⟨i.1, rfl⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : |i| < (m : ℤ)
    · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
    · exact Or.inr ⟨⟨i, le_of_not_gt hi⟩, rfl⟩

/-- Partial `m`-unlabeling path map `\mathfrak{u}_{\mathrm{path}}^{[m]}(w)_t`. -/
@[expose] def partialUnlabelPath (m : ℕ) (w : OrderedZPath) (t : ℝ≥0) :
    EuclideanSpace ℝ (InnerIdx m) × PointConfig ℝ :=
  partialUnlabel m (w t)

/-- Definitional unfolding of `partialUnlabelPath`. -/
theorem partialUnlabelPath_def (m : ℕ) (w : OrderedZPath) (t : ℝ≥0) :
    partialUnlabelPath m w t = partialUnlabel m (w t) := rfl

/-- Time-`t` evaluation of `partialUnlabelPath m w`. -/
@[simp, grind =]
theorem partialUnlabelPath_apply (m : ℕ) (w : OrderedZPath) (t : ℝ≥0) :
    partialUnlabelPath m w t = partialUnlabel m (w t) := rfl

/-- Measurability of `w ↦ partialUnlabelPath m w t` on `OrderedZPath`. -/
@[fun_prop]
theorem measurable_partialUnlabelPath_eval (m : ℕ) (t : ℝ≥0) :
    Measurable (fun w : OrderedZPath ↦ partialUnlabelPath m w t) :=
  (measurable_partialUnlabel m).comp (continuous_eval_const t).measurable

/-- Ergodic density box `\mathfrak{S}_n` (`n ≥ 1`): configurations whose particle count ratio in
`[-R, R]` is at most `n` for all `R ≥ 1` and at least `1 / n` for all `R ≥ n` (`∅` for `n = 0`). -/
@[expose] def configDensityBox (n : ℕ) : Set (PointConfig ℝ) :=
  { ω | 1 ≤ n ∧
    (∀ R : ℕ, 1 ≤ R →
      ((ω.pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) / (R : ℝ) ≤ (n : ℝ)) ∧
    (∀ R : ℕ, n ≤ R →
      (1 / (n : ℝ)) ≤ ((ω.pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) / (R : ℝ)) }

/-- Definitional unfolding of `configDensityBox`. -/
theorem configDensityBox_def (n : ℕ) :
    configDensityBox n =
      { ω | 1 ≤ n ∧
        (∀ R : ℕ, 1 ≤ R →
          ((ω.pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) / (R : ℝ) ≤ (n : ℝ)) ∧
        (∀ R : ℕ, n ≤ R →
          (1 / (n : ℝ)) ≤ ((ω.pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) / (R : ℝ)) } := rfl

/-- Membership characterization for `configDensityBox n`. -/
@[grind =]
theorem mem_configDensityBox_iff {n : ℕ} {ω : PointConfig ℝ} :
    ω ∈ configDensityBox n ↔ 1 ≤ n ∧
      (∀ R : ℕ, 1 ≤ R →
        ((ω.pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) / (R : ℝ) ≤ (n : ℝ)) ∧
      (∀ R : ℕ, n ≤ R →
        (1 / (n : ℝ)) ≤ ((ω.pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) / (R : ℝ)) := Iff.rfl

/-- At `n = 0`, `configDensityBox 0 = ∅`. -/
@[simp]
theorem configDensityBox_zero : configDensityBox 0 = ∅ := by
  ext ω; simp [mem_configDensityBox_iff]

/-- Every `configDensityBox n` is Borel measurable in `PointConfig ℝ`. -/
theorem measurableSet_configDensityBox (n : ℕ) :
    MeasurableSet (configDensityBox n) := by
  by_cases hn : 1 ≤ n
  · have heq : configDensityBox n =
        (⋂ (R : ℕ) (_ : 1 ≤ R),
          { ω : PointConfig ℝ |
            ((ω.pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) / (R : ℝ) ≤ (n : ℝ) }) ∩
        (⋂ (R : ℕ) (_ : n ≤ R),
          { ω : PointConfig ℝ |
            (1 / (n : ℝ)) ≤ ((ω.pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) / (R : ℝ) }) := by
      ext ω
      simp [mem_configDensityBox_iff, hn]
    rw [heq]
    have hm : ∀ R : ℕ, Measurable
        (fun ω : PointConfig ℝ ↦ ((ω.pts ∩ Icc (-(R : ℝ)) (R : ℝ)).ncard : ℝ) / (R : ℝ)) :=
      fun R ↦ ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
        (measurable_ncard_inter_of_isBounded
          (Metric.isBounded_Icc (-(R : ℝ)) (R : ℝ)) measurableSet_Icc)).div_const (R : ℝ)
    refine (MeasurableSet.iInter fun R ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (hm R) measurable_const).inter
      (MeasurableSet.iInter fun R ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le measurable_const (hm R))
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [configDensityBox_zero]
    exact MeasurableSet.empty

end PartialUnlabelingAndDensityBoxes

/-! ### 4. Scaled Sine Kernel and Determinantal Sine$_2$ Point Fields -/

section SineKernelAndPointField

/-- $\theta$-scaled sine kernel
`K_{\theta}(x, y) = \mathrm{sinc}(\theta \sqrt{2} (x - y)) \cdot (\theta \sqrt{2} / \pi)`,
equal to `\sin(\theta \sqrt{2} (x - y)) / (\pi (x - y))` off the diagonal whenever `θ ≠ 0`. -/
@[expose] def sineKernelScaled (θ x y : ℝ) : ℝ :=
  Real.sinc (θ * Real.sqrt 2 * (x - y)) * (θ * Real.sqrt 2 / Real.pi)

/-- Definitional unfolding of `sineKernelScaled`. -/
theorem sineKernelScaled_def (θ x y : ℝ) :
    sineKernelScaled θ x y =
      Real.sinc (θ * Real.sqrt 2 * (x - y)) * (θ * Real.sqrt 2 / Real.pi) := rfl

/-- On the diagonal `x = y`, `sineKernelScaled θ x x = θ * √2 / π`. -/
@[simp, grind =]
theorem sineKernelScaled_self (θ x : ℝ) :
    sineKernelScaled θ x x = θ * Real.sqrt 2 / Real.pi := by
  simp [sineKernelScaled_def]

/-- Off-diagonal ratio formula `sin (θ * √2 * (x - y)) / (π * (x - y))` when `θ ≠ 0` and
`x ≠ y`. -/
theorem sineKernelScaled_of_ne {θ x y : ℝ} (hθ : θ ≠ 0) (hxy : x ≠ y) :
    sineKernelScaled θ x y =
      Real.sin (θ * Real.sqrt 2 * (x - y)) / (Real.pi * (x - y)) := by
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hu : θ * Real.sqrt 2 * (x - y) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hθ hsqrt) (sub_ne_zero.mpr hxy)
  rw [sineKernelScaled_def, Real.sinc_of_ne_zero hu]
  field_simp [Real.pi_ne_zero, hθ, hsqrt, sub_ne_zero.mpr hxy]

/-- Symmetry of `sineKernelScaled θ`. -/
theorem sineKernelScaled_symm (θ x y : ℝ) :
    sineKernelScaled θ x y = sineKernelScaled θ y x := by
  rw [sineKernelScaled_def, sineKernelScaled_def, ← Real.sinc_neg]
  congr 2
  ring

/-- Translation invariance of `sineKernelScaled θ`. -/
theorem sineKernelScaled_translate (θ x y h : ℝ) :
    sineKernelScaled θ (x + h) (y + h) = sineKernelScaled θ x y := by
  simp [sineKernelScaled_def]

/-- Scaling equivalence with `sineKernel`: at `θ = π / √2`,
`sineKernelScaled (π / √2) x y = sineKernel x y`. -/
@[simp]
theorem sineKernelScaled_eq_sineKernel (x y : ℝ) :
    sineKernelScaled (Real.pi / Real.sqrt 2) x y = sineKernel x y := by
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  rw [sineKernelScaled_def, sineKernel_def, div_mul_cancel₀ _ hsqrt, div_self Real.pi_ne_zero,
    mul_one]

/-- Joint continuity of `sineKernelScaled θ` on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_sineKernelScaled (θ : ℝ) :
    Continuous (Function.uncurry (sineKernelScaled θ)) := by
  have heq : Function.uncurry (sineKernelScaled θ) =
      fun p : ℝ × ℝ ↦ Real.sinc (θ * Real.sqrt 2 * (p.1 - p.2)) * (θ * Real.sqrt 2 / Real.pi) :=
    funext fun _ ↦ sineKernelScaled_def _ _ _
  rw [heq]
  exact (Real.continuous_sinc.comp
    (continuous_const.mul (continuous_fst.sub continuous_snd))).mul continuous_const

/-- The `k × k` $\theta$-scaled sine-kernel matrix `(K_θ(x_i, x_j))_{i, j}`. -/
@[expose] def sineKernelScaledMatrix (θ : ℝ) (k : ℕ) (x : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ sineKernelScaled θ (x i) (x j)

/-- Definitional unfolding of `sineKernelScaledMatrix`. -/
theorem sineKernelScaledMatrix_def (θ : ℝ) (k : ℕ) (x : Fin k → ℝ) :
    sineKernelScaledMatrix θ k x = Matrix.of fun i j ↦ sineKernelScaled θ (x i) (x j) := rfl

/-- Entrywise evaluation of `sineKernelScaledMatrix`. -/
@[simp, grind =]
theorem sineKernelScaledMatrix_apply (θ : ℝ) (k : ℕ) (x : Fin k → ℝ) (i j : Fin k) :
    sineKernelScaledMatrix θ k x i j = sineKernelScaled θ (x i) (x j) := rfl

/-- `sineKernelScaledMatrix θ k x` is real symmetric (`IsHermitian`). -/
theorem isHermitian_sineKernelScaledMatrix (θ : ℝ) (k : ℕ) (x : Fin k → ℝ) :
    (sineKernelScaledMatrix θ k x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, sineKernelScaledMatrix_apply]
  exact sineKernelScaled_symm θ (x j) (x i)

/-- **Positive semidefiniteness** of `sineKernelScaledMatrix θ k x` for all `0 ≤ θ`. -/
theorem posSemidef_sineKernelScaledMatrix {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) (x : Fin k → ℝ) :
    (sineKernelScaledMatrix θ k x).PosSemidef := by
  let c : ℝ := θ * Real.sqrt 2 / Real.pi
  have hc : 0 ≤ c := by positivity
  have hmat : sineKernelScaledMatrix θ k x = c • sineKernelMatrix k (fun i ↦ c * x i) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, sineKernelScaledMatrix_apply, sineKernelMatrix_apply,
      sineKernelScaled_def, sineKernel_def]
    have harg : θ * Real.sqrt 2 * (x i - x j) = Real.pi * (c * x i - c * x j) := by
      dsimp only [c]
      field_simp [Real.pi_ne_zero]
    rw [harg]
    ring
  rw [hmat]
  exact (posSemidef_sineKernelMatrix k (fun i ↦ c * x i)).smul hc

/-- The `k`-point $\theta$-scaled sine$_2$ determinantal correlation function
`ρ^{(k)}(x) = det (K_θ(x_i, x_j))_{i, j}`. -/
@[expose] def sineKernelScaledCorrelation (θ : ℝ) (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  (sineKernelScaledMatrix θ k x).det

/-- Definitional unfolding of `sineKernelScaledCorrelation`. -/
theorem sineKernelScaledCorrelation_def (θ : ℝ) (k : ℕ) (x : Fin k → ℝ) :
    sineKernelScaledCorrelation θ k x = (sineKernelScaledMatrix θ k x).det := rfl

/-- Nonnegativity of `sineKernelScaledCorrelation θ k x` whenever `0 ≤ θ`. -/
theorem sineKernelScaledCorrelation_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) (x : Fin k → ℝ) :
    0 ≤ sineKernelScaledCorrelation θ k x :=
  (posSemidef_sineKernelScaledMatrix hθ k x).det_nonneg

/-- Continuity of `sineKernelScaledCorrelation θ k`. -/
@[fun_prop]
theorem continuous_sineKernelScaledCorrelation (θ : ℝ) (k : ℕ) :
    Continuous (sineKernelScaledCorrelation θ k) := by
  have hmat : Continuous (sineKernelScaledMatrix θ k) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      have heq : (fun a : Fin k → ℝ ↦ sineKernelScaledMatrix θ k a i j) =
          Function.uncurry (sineKernelScaled θ) ∘ fun a : Fin k → ℝ ↦ (a i, a j) :=
        funext fun _ ↦ rfl
      rw [heq]
      exact (continuous_sineKernelScaled θ).comp ((continuous_apply i).prodMk (continuous_apply j))
  exact hmat.matrix_det

/-- Spatial translation `ω ↦ ω + h` of a point configuration on `ℝ`. -/
@[expose] def shiftPointConfigReal (h : ℝ) (ω : PointConfig ℝ) : PointConfig ℝ :=
  ⟨(· + h) '' ω.pts, by
    rw [isLocallyFiniteSet_iff]
    intro Λ hΛ
    have himg : ((· + h) '' ω.pts) ∩ Λ = (· + h) '' (ω.pts ∩ (· + h) ⁻¹' Λ) := by
      ext y; simp [mem_inter_iff]
    rw [himg]
    have hb : Bornology.IsBounded ((· + h) ⁻¹' Λ) := by
      obtain ⟨R, hR⟩ := hΛ.subset_closedBall (0 : ℝ)
      refine (Metric.isBounded_closedBall (x := -h) (r := R)).subset fun x hx ↦ ?_
      simpa [Real.dist_eq, sub_neg_eq_add] using hR hx
    exact (ω.finite_inter hb).image _⟩

/-- Underlying point set of `shiftPointConfigReal h ω`. -/
@[simp, grind =]
theorem pts_shiftPointConfigReal (h : ℝ) (ω : PointConfig ℝ) :
    (shiftPointConfigReal h ω).pts = (· + h) '' ω.pts := rfl

/-- `IsSine2PointField θ μ` asserts that `0 < θ` and `μ` is a translation-invariant probability
measure on `PointConfig ℝ`, concentrated on `twoSidedInfiniteConfig ∩ ⋃ n, configDensityBox n`,
whose `k`-point factorial correlation functions against Lebesgue measure coincide with
`sineKernelScaledCorrelation θ k`. -/
@[expose] def IsSine2PointField (θ : ℝ) (μ : Measure (PointConfig ℝ)) : Prop :=
  0 < θ ∧
  IsProbabilityMeasure μ ∧
  μ twoSidedInfiniteConfig = 1 ∧
  μ (⋃ n : ℕ, configDensityBox n) = 1 ∧
  (∀ h : ℝ, ∀ A : Set (PointConfig ℝ), MeasurableSet A →
    μ (shiftPointConfigReal h ⁻¹' A) = μ A) ∧
  (∀ (k : ℕ) {f : (Fin k → ℝ) → ℝ≥0∞}, Measurable f →
    ∫⁻ ω, (∑' x : distinctTuples k ω.pts, f x.1) ∂μ =
      ∫⁻ x : Fin k → ℝ, f x * ENNReal.ofReal (sineKernelScaledCorrelation θ k x))

/-- Definitional unfolding of `IsSine2PointField`. -/
theorem isSine2PointField_def (θ : ℝ) (μ : Measure (PointConfig ℝ)) :
    IsSine2PointField θ μ ↔
      0 < θ ∧
      IsProbabilityMeasure μ ∧
      μ twoSidedInfiniteConfig = 1 ∧
      μ (⋃ n : ℕ, configDensityBox n) = 1 ∧
      (∀ h : ℝ, ∀ A : Set (PointConfig ℝ), MeasurableSet A →
        μ (shiftPointConfigReal h ⁻¹' A) = μ A) ∧
      (∀ (k : ℕ) {f : (Fin k → ℝ) → ℝ≥0∞}, Measurable f →
        ∫⁻ ω, (∑' x : distinctTuples k ω.pts, f x.1) ∂μ =
          ∫⁻ x : Fin k → ℝ, f x * ENNReal.ofReal (sineKernelScaledCorrelation θ k x)) :=
  Iff.rfl

/-- Parameter positivity projection from `IsSine2PointField`. -/
theorem IsSine2PointField.theta_pos {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    (h : IsSine2PointField θ μ) : 0 < θ := h.1

/-- Probability measure projection from `IsSine2PointField`. -/
theorem IsSine2PointField.isProbabilityMeasure {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    (h : IsSine2PointField θ μ) : IsProbabilityMeasure μ := h.2.1

/-- Full measure on `twoSidedInfiniteConfig` from `IsSine2PointField`. -/
theorem IsSine2PointField.measure_twoSidedInfiniteConfig {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    (h : IsSine2PointField θ μ) : μ twoSidedInfiniteConfig = 1 := h.2.2.1

/-- Full measure on `⋃ n, configDensityBox n` from `IsSine2PointField`. -/
theorem IsSine2PointField.measure_iUnion_configDensityBox {θ : ℝ} {μ : Measure (PointConfig ℝ)}
    (h : IsSine2PointField θ μ) : μ (⋃ n : ℕ, configDensityBox n) = 1 := h.2.2.2.1

end SineKernelAndPointField

end PaperLib.ProbabilityTheory
