/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.FunctionalLimit.RandomAnalytic.Convergence
public import PaperLib.Probability.RandomMeasure.VagueConvergence

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Zero Point Processes of Random Holomorphic Functions and Shirai's Convergence Theorem

This module constructs the canonical zero Radon measure of a holomorphic function on an open
complex disk `PaperLib.ProbabilityTheory.openDisk r` inside the vague-topology space
`MeasureTheory.LocallyFiniteMeasure (PaperLib.ProbabilityTheory.openDisk r)` and establishes
Shirai's weak convergence theorem for zero point processes without any boundary-circle assumption:

1. **Zero Radon measure**: `PaperLib.ProbabilityTheory.zeroMeasureRaw`,
   `PaperLib.ProbabilityTheory.isLocallyFiniteMeasure_zeroMeasureRaw`, and
   `PaperLib.ProbabilityTheory.zeroMeasure`, together with evaluation API (`zeroMeasure_def`,
   `zeroMeasure_zero`, `toMeasure_zeroMeasure`, `zeroMeasure_apply`, `zeroMeasure_singleton`,
   `zeroMeasure_singleton_pos_iff`, `zeroMeasure_apply_eq_zero_iff`,
   `integral_zeroMeasure_eq_sum`, and `zeroMeasure_ball_eq_zeroCountBall`).
2. **Deterministic Hurwitz vague continuity and Borel measurability**:
   `PaperLib.ProbabilityTheory.continuousAt_zeroMeasure` shows that `zeroMeasure` is vaguely
   continuous at every nonzero holomorphic function `f ≠ 0`, and
   `PaperLib.ProbabilityTheory.measurable_zeroMeasure` establishes global Borel measurability into
   `MeasureTheory.LocallyFiniteMeasure (openDisk r)`.
3. **Shirai's zero point-process convergence theorem**:
   `PaperLib.ProbabilityTheory.tendstoInDistribution_zeroMeasure` upgrades convergence in
   distribution of random holomorphic functions `F n → G` with `G ≠ 0` almost surely to convergence
   in distribution of the zero Radon measures `zeroMeasure (F n) → zeroMeasure G`, with linear
   statistics corollaries `PaperLib.ProbabilityTheory.tendstoInDistribution_integral_zeroMeasure`
   and `PaperLib.ProbabilityTheory.tendstoInDistribution_pi_integral_zeroMeasure`.
4. **Sharpness at zero and boundary-zero stability**:
   `PaperLib.ProbabilityTheory.not_continuousAt_zeroMeasure_zero` shows that continuity fails at
   `0` (so the almost-sure non-vanishing hypothesis cannot be omitted), complemented by a private
   non-vacuity witness on `openDisk 2` whose limit has a zero on the unit circle where
   `zeroCountBall` fails yet `zeroMeasure` converges in distribution.

## Main declarations

* `PaperLib.ProbabilityTheory.zeroMeasureRaw`,
  `PaperLib.ProbabilityTheory.zeroMeasureRaw_def`,
  `PaperLib.ProbabilityTheory.zeroMeasureRaw_zero`,
  `PaperLib.ProbabilityTheory.isLocallyFiniteMeasure_zeroMeasureRaw`,
  `PaperLib.ProbabilityTheory.zeroMeasure`, `PaperLib.ProbabilityTheory.zeroMeasure_def`,
  `PaperLib.ProbabilityTheory.zeroMeasure_zero`,
  `PaperLib.ProbabilityTheory.toMeasure_zeroMeasure`,
  `PaperLib.ProbabilityTheory.zeroMeasure_apply`,
  `PaperLib.ProbabilityTheory.zeroMeasure_singleton`,
  `PaperLib.ProbabilityTheory.zeroMeasure_singleton_pos_iff`,
  `PaperLib.ProbabilityTheory.zeroMeasure_apply_eq_zero_iff`,
  `PaperLib.ProbabilityTheory.integral_zeroMeasure_eq_sum`,
  `PaperLib.ProbabilityTheory.zeroMeasure_ball_eq_zeroCountBall`
* `PaperLib.ProbabilityTheory.continuousAt_zeroMeasure`,
  `PaperLib.ProbabilityTheory.measurable_zeroMeasure`
* `PaperLib.ProbabilityTheory.tendstoInDistribution_zeroMeasure`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_integral_zeroMeasure`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_pi_integral_zeroMeasure`
* `PaperLib.ProbabilityTheory.not_continuousAt_zeroMeasure_zero`

## References

* J. B. Hough, M. Krishnapur, Y. Peres, and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS, 2009, DOI `10.1090/ulect/051`.
* O. Kallenberg, *Foundations of Modern Probability*, Springer, 2021,
  DOI `10.1007/978-3-030-61871-1`.
* M. Krishnapur, *From random matrices to random analytic functions*, Ann. Probab. 37 (2009),
  314–346, DOI `10.1214/08-aop404`.
* Z. Kabluchko and D. Zaporozhets, *Asymptotic distribution of complex zeros of random analytic
  functions*, Ann. Probab. 42 (2014), 1374–1395, DOI `10.1214/13-aop847`.
* Y. Peres and B. Virág, *Zeros of the i.i.d. Gaussian power series: a conformally invariant
  determinantal process*, Acta Math. 194 (2005), 1–35, DOI `10.1007/bf02392515`.
* M. Sodin and B. Tsirelson, *Random complex zeroes, I. Asymptotic normality*, Israel J. Math.
  144 (2004), 125–149, DOI `10.1007/bf02984409`.
-/

public section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped CompactlySupported ENNReal NNReal PaperLib.ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Zero Radon measure on `openDisk r` -/

section ZeroMeasure

variable {r : ℝ}

private lemma exists_extend_ne_zero_of_ne_zero
    {f : TauCeti.holomorphicFunctions (openDisk r)} (hf : f ≠ 0) :
    ∃ w : openDisk r, TauCeti.HolomorphicFunctions.extend f w.1 ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  apply Subtype.ext
  ext w
  simpa [HolomorphicFunctions.extend_apply] using h w

private lemma analyticOrderNatAt_extend_zero (z : openDisk r) :
    analyticOrderNatAt
      (TauCeti.HolomorphicFunctions.extend (0 : TauCeti.holomorphicFunctions (openDisk r)))
      z.1 = 0 := by
  have hev : TauCeti.HolomorphicFunctions.extend
      (0 : TauCeti.holomorphicFunctions (openDisk r)) =ᶠ[𝓝 z.1] 0 := by
    filter_upwards [(openDisk r).isOpen.mem_nhds z.2] with w hw
    simp [HolomorphicFunctions.extend_apply _ ⟨w, hw⟩]
  have htop : analyticOrderAt
      (TauCeti.HolomorphicFunctions.extend (0 : TauCeti.holomorphicFunctions (openDisk r)))
      z.1 = ⊤ :=
    analyticOrderAt_eq_top.mpr hev
  simp [analyticOrderNatAt, htop]

private lemma analyticOrderNatAt_extend_ne_zero_iff
    {f : TauCeti.holomorphicFunctions (openDisk r)} (hf : f ≠ 0) (z : openDisk r) :
    analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 ≠ 0 ↔
      TauCeti.HolomorphicFunctions.extend f z.1 = 0 := by
  refine ⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero, fun hz ↦ ?_⟩
  obtain ⟨w₀, hw₀⟩ := exists_extend_ne_zero_of_ne_zero hf
  have hana : AnalyticOnNhd ℂ (TauCeti.HolomorphicFunctions.extend f) (openDisk r) :=
    HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f
  have hne_top : analyticOrderAt (TauCeti.HolomorphicFunctions.extend f) z.1 ≠ ⊤ :=
    hana.analyticOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) r).isPreconnected
      w₀.2 z.2 (by simp [(hana w₀.1 w₀.2).analyticOrderAt_eq_zero.2 hw₀])
  simp [analyticOrderNatAt, ENat.toNat_eq_zero, hne_top,
    (hana z.1 z.2).analyticOrderAt_eq_zero, hz]

private lemma isCompact_preimage_closedBall {c : ℂ} {δ : ℝ}
    (hsub : Metric.closedBall c δ ⊆ openDisk r) :
    IsCompact ((Subtype.val : openDisk r → ℂ) ⁻¹' Metric.closedBall c δ) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  convert isCompact_closedBall c δ using 1
  ext w
  simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hsub hw, hw⟩⟩

private lemma finite_zeros_on_isCompact {f : TauCeti.holomorphicFunctions (openDisk r)}
    (hf : f ≠ 0) {K : Set (openDisk r)} (hK : IsCompact K) :
    {z : openDisk r | z ∈ K ∧ TauCeti.HolomorphicFunctions.extend f z.1 = 0}.Finite := by
  obtain ⟨w₀, hw₀⟩ := exists_extend_ne_zero_of_ne_zero hf
  have hana : AnalyticOnNhd ℂ (TauCeti.HolomorphicFunctions.extend f) (openDisk r) :=
    HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f
  have hK' : IsCompact ((Subtype.val : openDisk r → ℂ) '' K) :=
    hK.image continuous_subtype_val
  have hK'_sub : ((Subtype.val : openDisk r → ℂ) '' K) ⊆ openDisk r := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hfin_C := hana.finite_setOf_mem_and_eq_zero_of_isCompact
    (convex_ball (0 : ℂ) r).isPreconnected w₀.2 hw₀ hK' hK'_sub
  exact (hfin_C.preimage Subtype.val_injective.injOn).subset fun z ⟨hzK, hfz⟩ ↦
    ⟨⟨z, hzK, rfl⟩, hfz⟩

/-- The raw zero counting measure (with multiplicity) of a holomorphic function
`f : TauCeti.holomorphicFunctions (openDisk r)` on `openDisk r`. When `f = 0`, every point has
infinite analytic order and hence `analyticOrderNatAt = 0`, so the measure vanishes identically. -/
noncomputable def zeroMeasureRaw (f : TauCeti.holomorphicFunctions (openDisk r)) :
    Measure (openDisk r) :=
  Measure.sum fun z : openDisk r ↦
    (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ≥0∞) •
      Measure.dirac z

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.zeroMeasureRaw`. -/
theorem zeroMeasureRaw_def (f : TauCeti.holomorphicFunctions (openDisk r)) :
    zeroMeasureRaw f =
      Measure.sum fun z : openDisk r ↦
        (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ≥0∞) •
          Measure.dirac z := by
  rfl

/-- The raw zero counting measure of `0` is the zero measure. -/
@[simp]
theorem zeroMeasureRaw_zero :
    zeroMeasureRaw (0 : TauCeti.holomorphicFunctions (openDisk r)) = 0 := by
  rw [zeroMeasureRaw, Measure.sum_eq_zero]
  intro z
  simp [analyticOrderNatAt_extend_zero z]

/-- For every holomorphic function `f` on `openDisk r`,
`PaperLib.ProbabilityTheory.zeroMeasureRaw f` is locally finite. -/
theorem isLocallyFiniteMeasure_zeroMeasureRaw (f : TauCeti.holomorphicFunctions (openDisk r)) :
    IsLocallyFiniteMeasure (zeroMeasureRaw f) := by
  by_cases hf : f = 0
  · subst hf
    rw [zeroMeasureRaw_zero]
    infer_instance
  · refine ⟨fun x ↦ ?_⟩
    obtain ⟨δ, hδ, hsub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp ((openDisk r).isOpen.mem_nhds x.2)
    let U : Set (openDisk r) := Subtype.val ⁻¹' Metric.closedBall x.1 δ
    have hU_nhds : U ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds x.1 hδ)
    have hU_meas : MeasurableSet U :=
      (Metric.isClosed_closedBall.preimage continuous_subtype_val).measurableSet
    have hfin := finite_zeros_on_isCompact hf (isCompact_preimage_closedBall hsub)
    refine ⟨U, hU_nhds, ?_⟩
    rw [zeroMeasureRaw, Measure.sum_apply _ hU_meas]
    have htsum : (∑' z : openDisk r,
        ((analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ≥0∞) •
          Measure.dirac z) U) =
        ∑ z ∈ hfin.toFinset,
          ((analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ≥0∞) •
            Measure.dirac z) U := by
      refine tsum_eq_sum fun z hz ↦ ?_
      rw [Set.Finite.mem_toFinset] at hz
      by_cases hzU : z ∈ U
      · have hfz : TauCeti.HolomorphicFunctions.extend f z.1 ≠ 0 := fun h0 ↦ hz ⟨hzU, h0⟩
        have hord : analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 = 0 := by
          simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr hfz)]
        simp [hord]
      · simp [Measure.dirac_apply' z hU_meas, hzU]
    rw [htsum]
    refine ENNReal.sum_lt_top.mpr fun z _ ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      ((prob_le_one (μ := Measure.dirac z)).trans_lt ENNReal.one_lt_top)

/-- The canonical zero Radon measure (multiset point process) of a holomorphic function
`f : TauCeti.holomorphicFunctions (openDisk r)`, valued in
`MeasureTheory.LocallyFiniteMeasure (openDisk r)` with the vague topology. -/
noncomputable def zeroMeasure (f : TauCeti.holomorphicFunctions (openDisk r)) :
    LocallyFiniteMeasure (openDisk r) :=
  ⟨zeroMeasureRaw f, isLocallyFiniteMeasure_zeroMeasureRaw f⟩

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.zeroMeasure`. -/
theorem zeroMeasure_def (f : TauCeti.holomorphicFunctions (openDisk r)) :
    zeroMeasure f = ⟨zeroMeasureRaw f, isLocallyFiniteMeasure_zeroMeasureRaw f⟩ := by
  rfl

/-- Coercion of `PaperLib.ProbabilityTheory.zeroMeasure f` to `Measure (openDisk r)`. -/
theorem toMeasure_zeroMeasure (f : TauCeti.holomorphicFunctions (openDisk r)) :
    (zeroMeasure f : Measure (openDisk r)) =
      Measure.sum fun z : openDisk r ↦
        (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ≥0∞) •
          Measure.dirac z := by
  rfl

/-- The zero holomorphic function has zero Radon measure `0`. -/
@[simp]
theorem zeroMeasure_zero :
    zeroMeasure (0 : TauCeti.holomorphicFunctions (openDisk r)) = 0 :=
  LocallyFiniteMeasure.toMeasure_injective zeroMeasureRaw_zero

/-- Evaluation of `PaperLib.ProbabilityTheory.zeroMeasure f` on a measurable subset
`s ⊆ openDisk r`. -/
theorem zeroMeasure_apply (f : TauCeti.holomorphicFunctions (openDisk r))
    {s : Set (openDisk r)} (hs : MeasurableSet s) :
    (zeroMeasure f : Measure (openDisk r)) s =
      ∑' z : openDisk r,
        s.indicator (fun z ↦ (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 :
          ℝ≥0∞)) z := by
  rw [toMeasure_zeroMeasure, Measure.sum_apply _ hs]
  refine tsum_congr fun z ↦ ?_
  by_cases hz : z ∈ s <;> simp [Measure.dirac_apply' z hs, hz]

/-- Evaluation of `PaperLib.ProbabilityTheory.zeroMeasure f` on a singleton `{z}`. -/
@[simp]
theorem zeroMeasure_singleton (f : TauCeti.holomorphicFunctions (openDisk r)) (z : openDisk r) :
    (zeroMeasure f : Measure (openDisk r)) {z} =
      (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ≥0∞) := by
  rw [zeroMeasure_apply f (measurableSet_singleton z), tsum_eq_single z]
  · simp
  · intro w hw
    simp [hw]

/-- For a nonzero holomorphic function `f ≠ 0`, `zeroMeasure f` charges `{z}` if and only if
`f` vanishes at `z`. -/
theorem zeroMeasure_singleton_pos_iff {f : TauCeti.holomorphicFunctions (openDisk r)}
    (hf : f ≠ 0) (z : openDisk r) :
    0 < (zeroMeasure f : Measure (openDisk r)) {z} ↔
      TauCeti.HolomorphicFunctions.extend f z.1 = 0 := by
  rw [zeroMeasure_singleton, pos_iff_ne_zero, Nat.cast_ne_zero]
  exact analyticOrderNatAt_extend_ne_zero_iff hf z

/-- For a nonzero holomorphic function `f ≠ 0` and a measurable set `s ⊆ openDisk r`,
`zeroMeasure f s = 0` if and only if `f` has no zeros in `s`. -/
theorem zeroMeasure_apply_eq_zero_iff {f : TauCeti.holomorphicFunctions (openDisk r)}
    (hf : f ≠ 0) {s : Set (openDisk r)} (hs : MeasurableSet s) :
    (zeroMeasure f : Measure (openDisk r)) s = 0 ↔
      ∀ z ∈ s, TauCeti.HolomorphicFunctions.extend f z.1 ≠ 0 := by
  rw [zeroMeasure_apply f hs, tsum_eq_zero_iff]
  constructor
  · intro h z hz h0
    have hz0 := h z
    rw [Set.indicator_of_mem hz, Nat.cast_eq_zero] at hz0
    exact (analyticOrderNatAt_extend_ne_zero_iff hf z).mpr h0 hz0
  · intro h z
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz, Nat.cast_eq_zero]
      exact not_not.mp fun hne ↦ h z hz ((analyticOrderNatAt_extend_ne_zero_iff hf z).mp hne)
    · simp [hz]

/-- Integration of a compactly supported continuous real test function `φ : C_c(openDisk r, ℝ)`
against `PaperLib.ProbabilityTheory.zeroMeasure f` reduces to a finite weighted sum over any
`Finset` `S` containing all zeros of `f` in `tsupport φ`. -/
theorem integral_zeroMeasure_eq_sum (f : TauCeti.holomorphicFunctions (openDisk r))
    (φ : C_c(openDisk r, ℝ)) {S : Finset (openDisk r)}
    (hS : ∀ z ∈ tsupport φ, TauCeti.HolomorphicFunctions.extend f z.1 = 0 → z ∈ S) :
    ∫ z, φ z ∂(zeroMeasure f : Measure (openDisk r)) =
      ∑ z ∈ S,
        (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ) * φ z := by
  have hint : Integrable φ (zeroMeasure f : Measure (openDisk r)) := φ.integrable
  rw [toMeasure_zeroMeasure] at hint ⊢
  rw [integral_sum_measure hint]
  have hterm (z : openDisk r) :
      ∫ w, φ w ∂((analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 :
        ℝ≥0∞) • Measure.dirac z) =
      (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ) * φ z := by
    rw [integral_smul_measure, integral_dirac' (φ : openDisk r → ℝ) z
      φ.continuous.stronglyMeasurable, ENNReal.toReal_natCast, smul_eq_mul]
  simp_rw [hterm]
  refine tsum_eq_sum fun z hz ↦ ?_
  by_cases hsupp : z ∈ tsupport φ
  · have hfz : TauCeti.HolomorphicFunctions.extend f z.1 ≠ 0 := fun h0 ↦ hz (hS z hsupp h0)
    have hord : analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 = 0 := by
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr hfz)]
    simp [hord]
  · simp [image_eq_zero_of_notMem_tsupport hsupp]

/-- On every open subdisk `Metric.ball 0 s` with `s < r`, evaluating
`PaperLib.ProbabilityTheory.zeroMeasure f` recovers
`PaperLib.ProbabilityTheory.zeroCountBall s f`. -/
theorem zeroMeasure_ball_eq_zeroCountBall {s : ℝ} (hsr : s < r)
    (f : TauCeti.holomorphicFunctions (openDisk r)) :
    (zeroMeasure f : Measure (openDisk r)) (Subtype.val ⁻¹' Metric.ball (0 : ℂ) s) =
      (zeroCountBall s f : ℝ≥0∞) := by
  rcases le_or_gt s 0 with hs0 | hs0
  · simp [Metric.ball_eq_empty.mpr hs0, zeroCountBall_def]
  · by_cases hf : f = 0
    · subst hf
      have hzc : zeroCountBall s (0 : TauCeti.holomorphicFunctions (openDisk r)) = 0 := by
        rw [zeroCountBall_def]
        refine finsum_mem_of_eqOn_zero fun z hz ↦ ?_
        have hzr : z ∈ openDisk r := Metric.ball_subset_ball hsr.le hz
        exact analyticOrderNatAt_extend_zero ⟨z, hzr⟩
      simp [hzc]
    · have hmeas :
          MeasurableSet ((Subtype.val : openDisk r → ℂ) ⁻¹' Metric.ball (0 : ℂ) s) :=
        (Metric.isOpen_ball.preimage continuous_subtype_val).measurableSet
      have hfin : {z : openDisk r | z.1 ∈ Metric.ball (0 : ℂ) s ∧
          TauCeti.HolomorphicFunctions.extend f z.1 = 0}.Finite :=
        (finite_zeros_on_isCompact hf
          (isCompact_preimage_closedBall (Metric.closedBall_subset_ball hsr))).subset
          fun z ⟨hzb, hfz⟩ ↦ ⟨Metric.ball_subset_closedBall hzb, hfz⟩
      let S : Finset (openDisk r) := hfin.toFinset
      have hS_mem (z : openDisk r) :
          z ∈ S ↔ z.1 ∈ Metric.ball (0 : ℂ) s ∧
            TauCeti.HolomorphicFunctions.extend f z.1 = 0 := by
        simp [S]
      have hlhs : (zeroMeasure f : Measure (openDisk r))
          (Subtype.val ⁻¹' Metric.ball (0 : ℂ) s) =
          ∑ z ∈ S,
            (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ≥0∞) := by
        rw [zeroMeasure_apply f hmeas, tsum_eq_sum (s := S)]
        · refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [Set.indicator_of_mem
            (show z ∈ Subtype.val ⁻¹' Metric.ball (0 : ℂ) s from ((hS_mem z).mp hz).1)]
        · intro z hz
          by_cases hzb : z.1 ∈ Metric.ball (0 : ℂ) s
          · have hfz : TauCeti.HolomorphicFunctions.extend f z.1 ≠ 0 :=
              fun h0 ↦ hz ((hS_mem z).mpr ⟨hzb, h0⟩)
            have hord :
                analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 = 0 := by
              simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr hfz)]
            simp [hzb, hord]
          · simp [Set.indicator_of_notMem
              (show z ∉ Subtype.val ⁻¹' Metric.ball (0 : ℂ) s from hzb)]
      let S_C : Finset ℂ := S.map ⟨Subtype.val, Subtype.val_injective⟩
      have hrhs : zeroCountBall s f =
          ∑ z ∈ S, analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 := by
        rw [zeroCountBall_def, finsum_mem_eq_sum_of_subset _ (t := S_C)]
        · rw [Finset.sum_map]
          rfl
        · intro w ⟨hwb, hw_supp⟩
          have hwr : w ∈ openDisk r := Metric.ball_subset_ball hsr.le hwb
          have hfw : TauCeti.HolomorphicFunctions.extend f w = 0 :=
            apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hw_supp)
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨⟨w, hwr⟩, (hS_mem ⟨w, hwr⟩).mpr ⟨hwb, hfw⟩, rfl⟩)
        · intro w hw
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
          exact ((hS_mem z).mp hz).1
      rw [hlhs, hrhs, Nat.cast_sum]

end ZeroMeasure

/-! ### 2. Deterministic Hurwitz vague continuity and Borel measurability -/

section VagueContinuity

variable {r : ℝ}

private lemma finsum_ball_eq_single_of_isolated
    {f : TauCeti.holomorphicFunctions (openDisk r)}
    {z : openDisk r} {δ : ℝ} (hδ : 0 < δ)
    (hiso : ∀ w ∈ Metric.ball z.1 δ, w ≠ z.1 →
      TauCeti.HolomorphicFunctions.extend f w ≠ 0) :
    (∑ᶠ w ∈ Metric.ball z.1 δ,
      analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) w) =
      analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 := by
  rw [finsum_mem_eq_sum_of_subset _ (t := ({z.1} : Finset ℂ))]
  · simp
  · intro w ⟨hwb, hw_supp⟩
    by_contra hne
    have hfw : TauCeti.HolomorphicFunctions.extend f w = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hw_supp)
    exact hiso w hwb (by simpa using hne) hfw
  · intro w hw
    simpa [Finset.mem_singleton.mp hw] using Metric.mem_ball_self (x := z.1) hδ

private lemma exists_isolating_radius {f : TauCeti.holomorphicFunctions (openDisk r)}
    (hf : f ≠ 0) (φ : C_c(openDisk r, ℝ)) {η : ℝ} (hη : 0 < η) (z : openDisk r) :
    ∃ δ : ℝ, 0 < δ ∧
      Metric.closedBall z.1 (2 * δ) ⊆ openDisk r ∧
      (∀ w ∈ Metric.closedBall z.1 (2 * δ), w ≠ z.1 →
        TauCeti.HolomorphicFunctions.extend f w ≠ 0) ∧
      (∀ w : openDisk r, w.1 ∈ Metric.ball z.1 δ → |φ w - φ z| < η) := by
  obtain ⟨w₀, hw₀⟩ := exists_extend_ne_zero_of_ne_zero hf
  have hana_f : AnalyticOnNhd ℂ (TauCeti.HolomorphicFunctions.extend f) (openDisk r) :=
    HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f
  have hpunct : ∀ᶠ w in 𝓝[≠] z.1, TauCeti.HolomorphicFunctions.extend f w ≠ 0 := by
    refine not_frequently.mp fun hfreq ↦ hw₀ ?_
    exact hana_f.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball (0 : ℂ) r).isPreconnected z.2 hfreq w₀.2
  have hφ_nhds : {w : openDisk r | |φ w - φ z| < η} ∈ 𝓝 z := by
    have hcont := Metric.tendsto_nhds.mp (φ.continuous.continuousAt (x := z)).tendsto η hη
    exact hcont.mono fun w hw ↦ by rwa [Real.dist_eq] at hw
  rw [nhds_subtype_eq_comap] at hφ_nhds
  obtain ⟨V, hV_nhds, hV_sub⟩ := Filter.mem_comap.mp hφ_nhds
  have hcomb : ∀ᶠ w in 𝓝 z.1, w ∈ (openDisk r : Set ℂ) ∧
      (w ≠ z.1 → TauCeti.HolomorphicFunctions.extend f w ≠ 0) ∧ w ∈ V :=
    Filter.Eventually.and ((openDisk r).isOpen.eventually_mem z.2)
      (Filter.Eventually.and (eventually_nhdsWithin_iff.mp hpunct) hV_nhds)
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hcomb
  refine ⟨ρ / 2, half_pos hρ_pos, ?_, ?_, ?_⟩
  · intro w hw
    rw [mul_div_cancel₀ ρ two_ne_zero] at hw
    exact (hρ hw).1
  · intro w hw hne
    rw [mul_div_cancel₀ ρ two_ne_zero] at hw
    exact (hρ hw).2.1 hne
  · intro w hw
    have hw_cb : w.1 ∈ Metric.closedBall z.1 ρ := by
      rw [Metric.mem_closedBall]
      exact (Metric.mem_ball.mp hw).le.trans (half_le_self hρ_pos.le)
    exact hV_sub (hρ hw_cb).2.2

/-- **Deterministic Hurwitz vague continuity**: for every nonzero holomorphic function
`f : TauCeti.holomorphicFunctions (openDisk r)` (`f ≠ 0`), the zero Radon measure map
`PaperLib.ProbabilityTheory.zeroMeasure` is continuous at `f` with respect to the compact-open
topology on `TauCeti.holomorphicFunctions (openDisk r)` and the vague topology on
`MeasureTheory.LocallyFiniteMeasure (openDisk r)`. -/
theorem continuousAt_zeroMeasure {f : TauCeti.holomorphicFunctions (openDisk r)} (hf : f ≠ 0) :
    ContinuousAt (zeroMeasure (r := r)) f := by
  rw [ContinuousAt, LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hana_f : AnalyticOnNhd ℂ (TauCeti.HolomorphicFunctions.extend f) (openDisk r) :=
    HolomorphicFunctions.analyticOnNhd_extend (Subset.refl _) f
  let K : Set (openDisk r) := tsupport φ
  have hK_comp : IsCompact K := φ.hasCompactSupport
  let K' : Set ℂ := Subtype.val '' K
  have hK'_comp : IsCompact K' := hK_comp.image continuous_subtype_val
  have hK'_sub : K' ⊆ openDisk r := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have hZ_fin : {z : openDisk r | z ∈ K ∧
      TauCeti.HolomorphicFunctions.extend f z.1 = 0}.Finite :=
    finite_zeros_on_isCompact hf hK_comp
  let Z : Finset (openDisk r) := hZ_fin.toFinset
  have hZ_mem (z : openDisk r) :
      z ∈ Z ↔ z ∈ K ∧ TauCeti.HolomorphicFunctions.extend f z.1 = 0 := by
    simp [Z]
  have hf_int : ∫ z, φ z ∂(zeroMeasure f : Measure (openDisk r)) =
      ∑ z ∈ Z, (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ) * φ z :=
    integral_zeroMeasure_eq_sum f φ fun z hzK hfz ↦ (hZ_mem z).mpr ⟨hzK, hfz⟩
  let M : ℝ :=
    1 + ∑ u ∈ Z, (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) u.1 : ℝ)
  have hM_pos : 0 < M := by
    have hsum_nn :
        0 ≤ ∑ u ∈ Z, (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) u.1 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    dsimp only [M]
    linarith
  have hη_pos : 0 < ε / (2 * M) := by positivity
  choose δ hδ_pos hδ_sub hδ_iso hδ_osc using
    fun z : openDisk r ↦ exists_isolating_radius hf φ hη_pos z
  have hball_sub (z : openDisk r) : Metric.closedBall z.1 (δ z) ⊆ openDisk r :=
    (Metric.closedBall_subset_closedBall (by linarith [hδ_pos z])).trans (hδ_sub z)
  have hsphere_ne (z : openDisk r) :
      ∀ w ∈ Metric.sphere z.1 (δ z), TauCeti.HolomorphicFunctions.extend f w ≠ 0 :=
    fun w hw ↦
      hδ_iso z w
        ((Metric.sphere_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [hδ_pos z]))) hw)
        (Metric.ne_of_mem_sphere hw (hδ_pos z).ne')
  have hdisj : Set.Pairwise (Z : Set (openDisk r)) fun z₁ z₂ ↦
      Disjoint (Metric.ball z₁.1 (δ z₁)) (Metric.ball z₂.1 (δ z₂)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    have hdist : dist z₁.1 z₂.1 < δ z₁ + δ z₂ :=
      (dist_triangle z₁.1 w z₂.1).trans_lt
        (add_lt_add (by simpa [dist_comm] using Metric.mem_ball.mp hw₁)
          (Metric.mem_ball.mp hw₂))
    have hne_val : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
    rcases le_total (δ z₂) (δ z₁) with hle | hle
    · exact hδ_iso z₁ z₂.1 (by rw [Metric.mem_closedBall, dist_comm]; linarith)
        hne_val.symm ((hZ_mem z₂).mp hz₂).2
    · exact hδ_iso z₂ z₁.1 (by rw [Metric.mem_closedBall]; linarith)
        hne_val ((hZ_mem z₁).mp hz₁).2
  let K_rem : Set ℂ := K' \ ⋃ z ∈ Z, Metric.ball z.1 (δ z)
  have hK_rem_comp : IsCompact K_rem :=
    hK'_comp.diff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
  have hK_rem_sub : K_rem ⊆ openDisk r := sdiff_subset.trans hK'_sub
  have hK_rem_ne : ∀ w ∈ K_rem, TauCeti.HolomorphicFunctions.extend f w ≠ 0 := by
    rintro w ⟨⟨z, hzK, rfl⟩, hnot⟩ hfz
    exact hnot (mem_biUnion ((hZ_mem z).mpr ⟨hzK, hfz⟩) (Metric.mem_ball_self (hδ_pos z)))
  have hloc : TendstoLocallyUniformlyOn (fun g ↦ TauCeti.HolomorphicFunctions.extend g)
      (TauCeti.HolomorphicFunctions.extend f) (𝓝 f) (openDisk r) :=
    HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn.mp tendsto_id
  have hev_ne : ∀ᶠ g in 𝓝 f, g ≠ 0 := isOpen_compl_singleton.mem_nhds hf
  have hev_rem :
      ∀ᶠ g in 𝓝 f, ∀ w ∈ K_rem, TauCeti.HolomorphicFunctions.extend g w ≠ 0 := by
    obtain ⟨c, hc_pos, hc_le⟩ := hK_rem_comp.exists_forall_le'
      ((hana_f.continuousOn.mono hK_rem_sub).norm)
      fun w hw ↦ norm_pos_iff.mpr (hK_rem_ne w hw)
    have hunif_rem : TendstoUniformlyOn (fun g ↦ TauCeti.HolomorphicFunctions.extend g)
        (TauCeti.HolomorphicFunctions.extend f) (𝓝 f) K_rem :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK_rem_comp).mp
        (hloc.mono hK_rem_sub)
    refine (Metric.tendstoUniformlyOn_iff.mp hunif_rem c hc_pos).mono fun g hg w hw hgw ↦ ?_
    have hlt := hg w hw
    rw [hgw, dist_zero_right] at hlt
    exact (hc_le w hw).not_gt hlt
  have hev_rouche : ∀ᶠ g in 𝓝 f, ∀ z ∈ Z,
      (∑ᶠ w ∈ Metric.ball z.1 (δ z),
        analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend g) w) =
      analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 := by
    refine (eventually_all_finset Z).mpr fun z _ ↦ ?_
    have hunif_sph : TendstoUniformlyOn (fun g ↦ TauCeti.HolomorphicFunctions.extend g)
        (TauCeti.HolomorphicFunctions.extend f) (𝓝 f) (Metric.sphere z.1 (δ z)) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_sphere z.1 (δ z))).mp
        (hloc.mono (Metric.sphere_subset_closedBall.trans (hball_sub z)))
    have heq_f := finsum_ball_eq_single_of_isolated (hδ_pos z) fun w hwb hne ↦
      hδ_iso z w
        ((Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by linarith [hδ_pos z]))) hwb) hne
    filter_upwards [TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
      (HolomorphicFunctions.analyticOnNhd_extend (hball_sub z) f)
      (Eventually.of_forall fun g ↦ HolomorphicFunctions.analyticOnNhd_extend (hball_sub z) g)
      hunif_sph (hsphere_ne z)] with g hg
    exact hg.trans heq_f
  filter_upwards [hev_ne, hev_rem, hev_rouche] with g hg_ne hg_rem hg_rouche
  have hSg_fin (z : openDisk r) :
      {w : openDisk r | w.1 ∈ Metric.ball z.1 (δ z) ∧
        TauCeti.HolomorphicFunctions.extend g w.1 = 0}.Finite :=
    (finite_zeros_on_isCompact hg_ne
      (isCompact_preimage_closedBall (hball_sub z))).subset
      fun w ⟨hwb, hgw⟩ ↦ ⟨Metric.ball_subset_closedBall hwb, hgw⟩
  let S_g (z : openDisk r) : Finset (openDisk r) := (hSg_fin z).toFinset
  have hSg_mem (z w : openDisk r) :
      w ∈ S_g z ↔
        w.1 ∈ Metric.ball z.1 (δ z) ∧ TauCeti.HolomorphicFunctions.extend g w.1 = 0 := by
    simp [S_g]
  have hSg_disj : Set.PairwiseDisjoint (Z : Set (openDisk r)) S_g := by
    intro z₁ hz₁ z₂ hz₂ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    exact Set.disjoint_left.mp (hdisj hz₁ hz₂ hne) ((hSg_mem z₁ w).mp hw₁).1
      ((hSg_mem z₂ w).mp hw₂).1
  have hSg_cover : ∀ w ∈ tsupport φ, TauCeti.HolomorphicFunctions.extend g w.1 = 0 →
      w ∈ Z.biUnion S_g := by
    intro w hwK hgw
    have hw_not_rem : w.1 ∉ K_rem := fun hmem ↦ hg_rem w.1 hmem hgw
    have hw_union : w.1 ∈ ⋃ z ∈ Z, Metric.ball z.1 (δ z) := by
      by_contra hnot
      exact hw_not_rem ⟨⟨w, hwK, rfl⟩, hnot⟩
    obtain ⟨z, hzZ, hwb⟩ := mem_iUnion₂.mp hw_union
    exact Finset.mem_biUnion.mpr ⟨z, hzZ, (hSg_mem z w).mpr ⟨hwb, hgw⟩⟩
  have hg_int : ∫ w, φ w ∂(zeroMeasure g : Measure (openDisk r)) =
      ∑ z ∈ Z, ∑ w ∈ S_g z,
        (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend g) w.1 : ℝ) * φ w := by
    rw [integral_zeroMeasure_eq_sum g φ hSg_cover, Finset.sum_biUnion hSg_disj]
  have hSg_ord (z : openDisk r) (hz : z ∈ Z) :
      (∑ w ∈ S_g z, (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend g) w.1 : ℝ)) =
        (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ) := by
    suffices hnat :
        (∑ w ∈ S_g z, analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend g) w.1) =
          analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 by
      exact_mod_cast hnat
    rw [← hg_rouche z hz]
    let S_C : Finset ℂ := (S_g z).map ⟨Subtype.val, Subtype.val_injective⟩
    rw [finsum_mem_eq_sum_of_subset _ (t := S_C)]
    · rw [Finset.sum_map]
      rfl
    · intro u ⟨hub, hu_supp⟩
      have hur : u ∈ openDisk r := hball_sub z (Metric.ball_subset_closedBall hub)
      have hgu : TauCeti.HolomorphicFunctions.extend g u = 0 :=
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.mp hu_supp)
      exact Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨⟨u, hur⟩, (hSg_mem z ⟨u, hur⟩).mpr ⟨hub, hgu⟩, rfl⟩)
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      exact ((hSg_mem z w).mp hw).1
  have hdiff : ∫ w, φ w ∂(zeroMeasure g : Measure (openDisk r)) -
      ∫ w, φ w ∂(zeroMeasure f : Measure (openDisk r)) =
      ∑ z ∈ Z, ∑ w ∈ S_g z,
        (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend g) w.1 : ℝ) * (φ w - φ z) := by
    rw [hg_int, hf_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [← hSg_ord z hz, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [Real.dist_eq, hdiff]
  calc
    |∑ z ∈ Z, ∑ w ∈ S_g z,
        (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend g) w.1 : ℝ) * (φ w - φ z)|
        ≤ ∑ z ∈ Z, |∑ w ∈ S_g z,
            (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend g) w.1 : ℝ) *
              (φ w - φ z)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ Z, ∑ w ∈ S_g z,
          |(analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend g) w.1 : ℝ) *
            (φ w - φ z)| :=
          Finset.sum_le_sum fun z _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ Z, ∑ w ∈ S_g z,
          (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend g) w.1 : ℝ) *
            (ε / (2 * M)) := by
          refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w hw ↦ ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hδ_osc z w ((hSg_mem z w).mp hw).1).le
            (Nat.cast_nonneg _)
    _ = (∑ z ∈ Z, (analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 : ℝ)) *
          (ε / (2 * M)) := by
          simp_rw [← Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun z hz ↦ hSg_ord z hz
    _ < M * (ε / (2 * M)) := by
          refine mul_lt_mul_of_pos_right ?_ hη_pos
          dsimp only [M]
          linarith
    _ = ε / 2 := by field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

/-- **Global Borel measurability of `PaperLib.ProbabilityTheory.zeroMeasure`**: for every `r : ℝ`,
`zeroMeasure : TauCeti.holomorphicFunctions (openDisk r) → LocallyFiniteMeasure (openDisk r)` is
Borel measurable. -/
@[fun_prop]
theorem measurable_zeroMeasure :
    Measurable (zeroMeasure (r := r)) := by
  change @Measurable _ _ _ (borel (LocallyFiniteMeasure (openDisk r))) (zeroMeasure (r := r))
  refine measurable_generateFrom fun U hU ↦ ?_
  have hsplit : zeroMeasure (r := r) ⁻¹' U =
      (zeroMeasure (r := r) ⁻¹' U ∩ ({0}ᶜ)) ∪ (zeroMeasure (r := r) ⁻¹' U ∩ {0}) := by
    ext f
    by_cases hf : f = 0 <;> simp [hf]
  rw [hsplit]
  have hopen : IsOpen (zeroMeasure (r := r) ⁻¹' U ∩ ({0}ᶜ)) := by
    rw [isOpen_iff_mem_nhds]
    rintro f ⟨hfU, hf0⟩
    exact Filter.inter_mem
      ((continuousAt_zeroMeasure hf0).preimage_mem_nhds (hU.mem_nhds hfU))
      (isOpen_compl_singleton.mem_nhds hf0)
  have hzero_meas : MeasurableSet (zeroMeasure (r := r) ⁻¹' U ∩ {0}) := by
    by_cases h0 : (0 : TauCeti.holomorphicFunctions (openDisk r)) ∈ zeroMeasure (r := r) ⁻¹' U
    · rw [show zeroMeasure (r := r) ⁻¹' U ∩ {0} = {0} by ext f; simp [h0]]
      exact measurableSet_singleton 0
    · rw [show zeroMeasure (r := r) ⁻¹' U ∩ {0} = ∅ by
        ext f; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
          not_and]; rintro hf rfl; exact h0 hf]
      exact MeasurableSet.empty
  exact hopen.measurableSet.union hzero_meas

end VagueContinuity

/-! ### 3. Shirai's zero point-process convergence theorem -/

section ShiraiConvergence

variable {r : ℝ}

/-- **Shirai's zero point-process convergence theorem**: if random holomorphic functions
`F n : Ω n → TauCeti.holomorphicFunctions (openDisk r)` converge in distribution to `G` and
`G ≠ 0` almost surely, then the zero Radon measures `zeroMeasure (F n ·)` converge in
distribution to `zeroMeasure (G ·)` in `MeasureTheory.LocallyFiniteMeasure (openDisk r)` with the
vague topology. No boundary-circle non-vanishing hypothesis is needed. -/
theorem tendstoInDistribution_zeroMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {F : (n : ℕ) → Ω n → TauCeti.holomorphicFunctions (openDisk r)}
    {G : Ω' → TauCeti.holomorphicFunctions (openDisk r)}
    (hconv : TendstoInDistribution F atTop G μ μ')
    (hG_ne : ∀ᵐ ω ∂μ', G ω ≠ 0) :
    TendstoInDistribution (fun n ω ↦ zeroMeasure (F n ω)) atTop
      (fun ω ↦ zeroMeasure (G ω)) μ μ' := by
  have : LocallyCompactSpace (openDisk r) := (openDisk r).isOpen.locallyCompactSpace
  exact hconv.comp_of_ae_continuousAt_eval (measurable_zeroMeasure (r := r))
    (hG_ne.mono fun _ hω ↦ continuousAt_zeroMeasure hω)

/-- **Linear-statistics corollary of Shirai's zero point-process convergence theorem**: under
`F n → G` in distribution with `G ≠ 0` almost surely, for every compactly supported continuous
test function `φ : C_c(openDisk r, ℝ)`, the linear statistic
`∫ z, φ z ∂(zeroMeasure (F n ω))` converges in distribution to
`∫ z, φ z ∂(zeroMeasure (G ω))`. -/
theorem tendstoInDistribution_integral_zeroMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {F : (n : ℕ) → Ω n → TauCeti.holomorphicFunctions (openDisk r)}
    {G : Ω' → TauCeti.holomorphicFunctions (openDisk r)}
    (hconv : TendstoInDistribution F atTop G μ μ')
    (hG_ne : ∀ᵐ ω ∂μ', G ω ≠ 0) (φ : C_c(openDisk r, ℝ)) :
    TendstoInDistribution
      (fun n ω ↦ ∫ z, φ z ∂(zeroMeasure (F n ω) : Measure (openDisk r))) atTop
      (fun ω ↦ ∫ z, φ z ∂(zeroMeasure (G ω) : Measure (openDisk r))) μ μ' :=
  (tendstoInDistribution_zeroMeasure hconv hG_ne).continuous_comp
    (LocallyFiniteMeasure.continuous_integral φ)

/-- **Finite-dimensional linear-statistics corollary of Shirai's zero point-process convergence
theorem**: for every finite tuple `φ : Fin m → C_c(openDisk r, ℝ)`, the vector of linear
statistics `(∫ φ_j d(zeroMeasure (F n)))_{j : Fin m}` converges in distribution to that of
`zeroMeasure G`. -/
theorem tendstoInDistribution_pi_integral_zeroMeasure {m : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {F : (n : ℕ) → Ω n → TauCeti.holomorphicFunctions (openDisk r)}
    {G : Ω' → TauCeti.holomorphicFunctions (openDisk r)}
    (hconv : TendstoInDistribution F atTop G μ μ')
    (hG_ne : ∀ᵐ ω ∂μ', G ω ≠ 0) (φ : Fin m → C_c(openDisk r, ℝ)) :
    TendstoInDistribution
      (fun n ω (j : Fin m) ↦
        ∫ z, φ j z ∂(zeroMeasure (F n ω) : Measure (openDisk r))) atTop
      (fun ω (j : Fin m) ↦
        ∫ z, φ j z ∂(zeroMeasure (G ω) : Measure (openDisk r))) μ μ' :=
  (tendstoInDistribution_zeroMeasure hconv hG_ne).continuous_comp
    (continuous_pi fun j ↦ LocallyFiniteMeasure.continuous_integral (φ j))

end ShiraiConvergence

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma zeroMeasure_of_linear_eq_dirac {r : ℝ} {c : ℂ} (hc : c ∈ openDisk r)
    {a : ℂ} (ha : a ≠ 0) :
    zeroMeasure (TauCeti.HolomorphicFunctions.of (openDisk r)
      (fun z : ℂ ↦ a * (z - c)) (Differentiable.differentiableOn <| by fun_prop)) =
      LocallyFiniteMeasure.dirac ⟨c, hc⟩ := by
  let f : TauCeti.holomorphicFunctions (openDisk r) :=
    TauCeti.HolomorphicFunctions.of (openDisk r)
      (fun z : ℂ ↦ a * (z - c)) (Differentiable.differentiableOn <| by fun_prop)
  have hev : TauCeti.HolomorphicFunctions.extend f =ᶠ[𝓝 c] fun z : ℂ ↦ a * (z - c) := by
    filter_upwards [(openDisk r).isOpen.mem_nhds hc] with z hz
    simp [f, HolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
  have hord_c : analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) c = 1 := by
    have hderiv : deriv (fun z : ℂ ↦ a * (z - c)) c = a := by
      have hhd : HasDerivAt (fun z : ℂ ↦ a * (z - c)) a c := by
        simpa using ((hasDerivAt_id c).sub_const c).const_mul a
      exact hhd.deriv
    have hord : analyticOrderAt (fun z : ℂ ↦ a * (z - c)) c = 1 :=
      AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop) (by simp)
        (hderiv.symm ▸ ha)
    simp [analyticOrderNatAt, (analyticOrderAt_congr hev).trans hord]
  refine LocallyFiniteMeasure.ext fun s hs ↦ ?_
  rw [zeroMeasure_apply f hs, LocallyFiniteMeasure.toMeasure_dirac,
    Measure.dirac_apply' ⟨c, hc⟩ hs, tsum_eq_single (⟨c, hc⟩ : openDisk r)]
  · by_cases hcs : (⟨c, hc⟩ : openDisk r) ∈ s <;> simp [hcs, hord_c]
  · intro z hz
    have hzc : z.1 ≠ c := fun h ↦ hz (Subtype.ext h)
    have hfz : TauCeti.HolomorphicFunctions.extend f z.1 ≠ 0 := by
      simp [f, HolomorphicFunctions.extend_apply, ha, sub_ne_zero.mpr hzc]
    have hord : analyticOrderNatAt (TauCeti.HolomorphicFunctions.extend f) z.1 = 0 := by
      simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr hfz)]
    by_cases hzs : z ∈ s <;> simp [hzs, hord]

/-- **Sharpness witness at `0`**: for every `r > 0`, `PaperLib.ProbabilityTheory.zeroMeasure` is
not continuous at the identically zero holomorphic function `0`, because `f_n(z) = z / (n + 1)`
tends locally uniformly to `0` while `zeroMeasure (f_n) = dirac 0 ≠ 0 = zeroMeasure 0`. -/
theorem not_continuousAt_zeroMeasure_zero {r : ℝ} (hr : 0 < r) :
    ¬ ContinuousAt (zeroMeasure (r := r)) (0 : TauCeti.holomorphicFunctions (openDisk r)) := by
  intro hcont
  have h0 : (0 : ℂ) ∈ openDisk r := by simpa using hr
  let fn (n : ℕ) : TauCeti.holomorphicFunctions (openDisk r) :=
    TauCeti.HolomorphicFunctions.of (openDisk r)
      (fun z : ℂ ↦ (1 / (n + 1 : ℂ)) * (z - 0))
      (Differentiable.differentiableOn <| by fun_prop)
  have hfn_tend : Tendsto fn atTop (𝓝 (0 : TauCeti.holomorphicFunctions (openDisk r))) := by
    rw [HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn,
      tendstoLocallyUniformlyOn_iff_forall_isCompact (openDisk r).isOpen]
    intro K hK_sub _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < ε / r by positivity)
    refine eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
    have hzr : ‖z‖ < r := mem_openDisk.mp (hK_sub hz)
    have h0_ext : HolomorphicFunctions.extend
        (0 : TauCeti.holomorphicFunctions (openDisk r)) z = 0 := by
      simp [HolomorphicFunctions.extend_apply _ ⟨z, hK_sub hz⟩]
    have hfn_ext : HolomorphicFunctions.extend (fn n) z = (1 / (n + 1 : ℂ)) * z := by
      simp [fn, HolomorphicFunctions.extend_apply _ ⟨z, hK_sub hz⟩]
    rw [h0_ext, hfn_ext, Complex.dist_eq, zero_sub, norm_neg, norm_mul, norm_div, norm_one,
      show ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) by simpa using Complex.norm_natCast (n + 1)]
    have hle_N : 1 / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    calc
      1 / (n + 1 : ℝ) * ‖z‖ ≤ 1 / (N + 1 : ℝ) * r :=
        mul_le_mul hle_N hzr.le (norm_nonneg z) (by positivity)
      _ < (ε / r) * r := mul_lt_mul_of_pos_right hN hr
      _ = ε := div_mul_cancel₀ ε hr.ne'
  have hzm_fn (n : ℕ) : zeroMeasure (fn n) = LocallyFiniteMeasure.dirac ⟨0, h0⟩ :=
    zeroMeasure_of_linear_eq_dirac h0 (one_div_ne_zero (by exact_mod_cast Nat.succ_ne_zero n))
  have hlim_zm : Tendsto (fun n ↦ zeroMeasure (fn n)) atTop
      (𝓝 (0 : LocallyFiniteMeasure (openDisk r))) := by
    simpa only [Function.comp_def, zeroMeasure_zero] using hcont.tendsto.comp hfn_tend
  have : LocallyCompactSpace (openDisk r) := (openDisk r).isOpen.locallyCompactSpace
  obtain ⟨g, hg1, hgcomp, -, -⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := (⟨0, h0⟩ : openDisk r))) isOpen_univ (subset_univ _)
  let φ : C_c(openDisk r, ℝ) := ⟨g, hgcomp⟩
  have hφ0 : φ ⟨0, h0⟩ = 1 := hg1 (Set.mem_singleton _)
  have hint := (LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim_zm) φ
  have hlhs (n : ℕ) : ∫ z, φ z ∂(zeroMeasure (fn n) : Measure (openDisk r)) = 1 := by
    rw [hzm_fn n, LocallyFiniteMeasure.toMeasure_dirac,
      integral_dirac' (φ : openDisk r → ℝ) ⟨0, h0⟩ φ.continuous.stronglyMeasurable, hφ0]
  simp_rw [hlhs, LocallyFiniteMeasure.toMeasure_zero, integral_zero_measure] at hint
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hint)

/-- **Non-vacuity witness for Shirai's zero point-process convergence theorem**: on
`(ℝ, Measure.dirac 0)` and `openDisk 2`, `F n _ z := z - (1 - 1 / (n + 2))` converges in
distribution to `G _ z := z - 1`. Although `G` vanishes on the unit circle `Metric.sphere 0 1`
(where `zeroCountBall 1` fails to converge), `G ≠ 0` everywhere, the laws of
`zeroMeasure (F n ·)` are all distinct from that of `zeroMeasure (G ·)`, and
`zeroMeasure (F n ·) → zeroMeasure (G ·)` in distribution in
`LocallyFiniteMeasure (openDisk 2)`. -/
private theorem exists_tendstoInDistribution_zeroMeasure_witness :
    ∃ (F : ℕ → ℝ → TauCeti.holomorphicFunctions (openDisk 2))
      (G : ℝ → TauCeti.holomorphicFunctions (openDisk 2)),
      (∀ n, (Measure.dirac (0 : ℝ)).map (fun ω ↦ zeroMeasure (F n ω)) ≠
        (Measure.dirac (0 : ℝ)).map (fun ω ↦ zeroMeasure (G ω))) ∧
      TendstoInDistribution F atTop G (fun _ ↦ Measure.dirac 0) (Measure.dirac 0) ∧
      TendstoInDistribution (fun n ω ↦ zeroMeasure (F n ω)) atTop
        (fun ω ↦ zeroMeasure (G ω)) (fun _ ↦ Measure.dirac 0) (Measure.dirac 0) := by
  let fn (n : ℕ) : TauCeti.holomorphicFunctions (openDisk 2) :=
    TauCeti.HolomorphicFunctions.of (openDisk 2)
      (fun z : ℂ ↦ (1 : ℂ) * (z - (1 - 1 / (n + 2 : ℂ))))
      (Differentiable.differentiableOn <| by fun_prop)
  let g0 : TauCeti.holomorphicFunctions (openDisk 2) :=
    TauCeti.HolomorphicFunctions.of (openDisk 2)
      (fun z : ℂ ↦ (1 : ℂ) * (z - 1))
      (Differentiable.differentiableOn <| by fun_prop)
  let F : ℕ → ℝ → TauCeti.holomorphicFunctions (openDisk 2) := fun n _ ↦ fn n
  let G : ℝ → TauCeti.holomorphicFunctions (openDisk 2) := fun _ ↦ g0
  have hfn_tend : Tendsto fn atTop (𝓝 g0) := by
    rw [HolomorphicFunctions.tendsto_iff_tendstoLocallyUniformlyOn,
      tendstoLocallyUniformlyOn_iff_forall_isCompact (openDisk 2).isOpen]
    intro K hK_sub _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
    simp only [fn, g0, HolomorphicFunctions.extend_apply _ ⟨z, hK_sub hz⟩,
      HolomorphicFunctions.of_apply, one_mul, Complex.dist_eq]
    rw [show (z - 1) - (z - (1 - 1 / (n + 2 : ℂ))) = -(1 / (n + 2 : ℂ)) by ring,
      norm_neg, norm_div, norm_one,
      show ‖(n + 2 : ℂ)‖ = (n + 2 : ℝ) by simpa using Complex.norm_natCast (n + 2)]
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (by omega : N + 1 ≤ n + 2))).trans_lt hN
  have hconv : TendstoInDistribution F atTop G (fun _ ↦ Measure.dirac 0) (Measure.dirac 0) :=
    tendstoInDistribution_of_ae_tendsto (fun _ ↦ aemeasurable_const) aemeasurable_const
      (ae_of_all _ fun _ ↦ hfn_tend)
  have h1_mem : (1 : ℂ) ∈ openDisk 2 := by rw [mem_openDisk, norm_one]; norm_num
  have hzn_mem (n : ℕ) : (1 - 1 / (n + 2 : ℂ)) ∈ openDisk 2 := by
    have hreal : (1 - 1 / (n + 2 : ℂ)) = ((1 - 1 / (n + 2 : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [mem_openDisk, hreal, Complex.norm_real, Real.norm_of_nonneg]
    · linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity]
    · linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ n + 2) (by positivity)]
  have hG_ne : ∀ᵐ ω ∂(Measure.dirac (0 : ℝ)), G ω ≠ 0 := ae_of_all _ fun _ h0 ↦ by
    have h0_mem : (0 : ℂ) ∈ openDisk 2 := by simp
    have hval :=
      congrArg (fun h : TauCeti.holomorphicFunctions (openDisk 2) ↦ h.val ⟨0, h0_mem⟩) h0
    simp [G, g0] at hval
  have hzm_conv : TendstoInDistribution (fun n ω ↦ zeroMeasure (F n ω)) atTop
      (fun ω ↦ zeroMeasure (G ω)) (fun _ ↦ Measure.dirac 0) (Measure.dirac 0) :=
    tendstoInDistribution_zeroMeasure hconv hG_ne
  have hne_law (n : ℕ) :
      (Measure.dirac (0 : ℝ)).map (fun ω ↦ zeroMeasure (F n ω)) ≠
        (Measure.dirac (0 : ℝ)).map (fun ω ↦ zeroMeasure (G ω)) := by
    intro heq
    have : LocallyCompactSpace (openDisk 2) := (openDisk 2).isOpen.locallyCompactSpace
    have hdiff : zeroMeasure (fn n) ≠ zeroMeasure g0 := by
      rw [zeroMeasure_of_linear_eq_dirac (hzn_mem n) one_ne_zero,
        zeroMeasure_of_linear_eq_dirac h1_mem one_ne_zero]
      intro hdir
      have heval := congrArg (fun ν : LocallyFiniteMeasure (openDisk 2) ↦
        (ν : Measure (openDisk 2)) {⟨1, h1_mem⟩}) hdir
      have hne_pt : (⟨1 - 1 / (n + 2 : ℂ), hzn_mem n⟩ : openDisk 2) ≠ ⟨1, h1_mem⟩ := by
        intro hpt
        have hsub : 1 - 1 / (n + 2 : ℂ) = 1 := congrArg Subtype.val hpt
        have hinv : (1 / (n + 2 : ℂ)) = 0 := by linear_combination -hsub
        exact one_div_ne_zero (by exact_mod_cast (by omega : n + 2 ≠ 0)) hinv
      rw [LocallyFiniteMeasure.toMeasure_dirac, LocallyFiniteMeasure.toMeasure_dirac,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne_pt),
        Set.indicator_of_mem (Set.mem_singleton _)] at heval
      exact zero_ne_one heval
    have h1 := congrArg (fun ν : Measure (LocallyFiniteMeasure (openDisk 2)) ↦
      ν {zeroMeasure (fn n)}) heq
    rw [show (fun ω : ℝ ↦ zeroMeasure (F n ω)) = fun _ ↦ zeroMeasure (fn n) from rfl,
      show (fun ω : ℝ ↦ zeroMeasure (G ω)) = fun _ ↦ zeroMeasure g0 from rfl,
      Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul,
      Measure.dirac_apply_of_mem (Set.mem_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hdiff.symm)] at h1
    exact one_ne_zero h1
  exact ⟨F, G, hne_law, hconv, hzm_conv⟩

end Witnesses

end PaperLib.ProbabilityTheory
