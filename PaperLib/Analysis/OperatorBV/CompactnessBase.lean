/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Basic
public import PaperLib.Analysis.OperatorBV.Hypersurface
public import PaperLib.Analysis.OperatorBV.Symbol
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Analysis.BoundedVariation.Real
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# One-Dimensional $\mathrm{BV}^{\mathbb{A}}$ Compactness and $\bar{\partial}$ Sharpness

This module proves under standard Lean axioms the one-dimensional bounded-interval compactness
base cases for `BV` and `BV^A` (`totalVariationOn_top_indicator_Ioo_le`,
`isCompactOperator_bvToL1CLM_Ioo`, `isCompactOperator_bvaToLpCLM_finOne_ball`) together with the
planar $\bar{\partial}$ non-compactness sharpness obstruction
(`not_isCompactOperator_bvaToLpCLM_dbarSymbol_unitBall`).

## Main declarations

* `OperatorBV.totalVariationOn_top_indicator_Ioo_le`,
  `OperatorBV.isCompactOperator_bvToL1CLM_Ioo`,
  `OperatorBV.isCompactOperator_bvaToLpCLM_finOne_ball`:
  proved under standard Lean axioms: one-dimensional extension-by-zero variation estimate and
  compactness of `BV.toL1CLM` on $(-R, R)$ and `BVA.toLpCLM` on $B(0, R) \subset \mathbb{R}^1$.
* `OperatorBV.not_isCompactOperator_bvaToLpCLM_dbarSymbol_unitBall`:
  proved under standard Lean axioms: sharpness counterexample showing `dbarSymbol` on
  $B(0, 1) \subset \mathbb{R}^2$ fails compact embedding into $L^1$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace OperatorBV

/-! ### Section 1: One-Dimensional Base Cases (Under Standard Lean Axioms) -/

section OneDimBase

private lemma tendsto_closedBall_indicator_Ioo {R : ℝ} {w : ℝ → ℝ}
    {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    (Tendsto (fun r ↦ ⨍ y in closedBall x r, ‖(Ioo (-R) R).indicator w y - w x‖)
      (𝓝[>] 0) (𝓝 0)) ↔
    Tendsto (fun r ↦ ⨍ y in closedBall x r, ‖w y - w x‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  refine setAverage_congr_fun measurableSet_closedBall (.of_forall fun y hy ↦ ?_)
  have hyI : y ∈ Ioo (-R) R := hεsub (mem_ball_iff_norm.mpr
    ((mem_closedBall_iff_norm.mp hy).trans_lt hr.2))
  simp [indicator_of_mem hyI]

private lemma exists_lebesgue_point_le_avg {R : ℝ} (hR : 0 < R) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo (-R) R)) :
    ∃ x₀ ∈ Ioo (-R) R,
      Tendsto (fun r ↦ ⨍ y in closedBall x₀ r, ‖w y - w x₀‖) (𝓝[>] 0) (𝓝 0) ∧
      |w x₀| ≤ (2 * R)⁻¹ * (∫ x in Ioo (-R) R, |w x|) := by
  let avg : ℝ := (2 * R)⁻¹ * (∫ x in Ioo (-R) R, |w x|)
  let S : Set ℝ := {x ∈ Ioo (-R) R | |w x| ≤ avg}
  have hS_ne : volume S ≠ 0 := by
    intro hS0
    have hae : ∀ᵐ x ∂volume.restrict (Ioo (-R) R), x ∉ S := by
      rw [ae_iff]; simp only [not_not]
      rw [Measure.restrict_apply₀' measurableSet_Ioo.nullMeasurableSet]
      exact measure_mono_null inter_subset_left hS0
    have hgt : ∀ᵐ x ∂volume.restrict (Ioo (-R) R), 0 < |w x| - avg := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hxS hxI
      exact sub_pos.mpr (lt_of_not_ge fun h ↦ hxS ⟨hxI, h⟩)
    have havg_int : IntegrableOn (fun _ ↦ avg) (Ioo (-R) R) :=
      integrableOn_const (Real.volume_Ioo ▸ ENNReal.ofReal_ne_top)
    have hw_abs : IntegrableOn (fun x ↦ |w x|) (Ioo (-R) R) := hw.norm
    have hpos : 0 < ∫ x in Ioo (-R) R, (|w x| - avg) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (hgt.mono fun _ hx ↦ hx.le)
        (hw_abs.sub havg_int)]
      have hsub : Ioo (-R) R ⊆ Function.support (fun x ↦ |w x| - avg) ∩ Ioo (-R) R ∪ S :=
        fun x hxI ↦ by
          by_cases h0 : |w x| - avg = 0
          · exact Or.inr ⟨hxI, by linarith⟩
          · exact Or.inl ⟨h0, hxI⟩
      have hvol_pos : (0 : ℝ≥0∞) < volume (Ioo (-R) R) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      by_contra h0
      have h0' : volume (Function.support (fun x ↦ |w x| - avg) ∩ Ioo (-R) R) = 0 :=
        le_antisymm (not_lt.mp h0) zero_le
      exact hvol_pos.not_ge
        ((measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [h0', hS0])))
    have hzero : ∫ x in Ioo (-R) R, (|w x| - avg) = 0 := by
      rw [integral_sub hw_abs havg_int]
      simp only [integral_const, measureReal_restrict_apply_univ,
        Real.volume_real_Ioo_of_le (by linarith : -R ≤ R), sub_neg_eq_add, two_mul,
        smul_eq_mul, avg]
      have h2R : 2 * R ≠ 0 := by positivity
      field_simp; ring
    linarith
  have hLP : ∀ᵐ x, Tendsto (fun r ↦ ⨍ y in closedBall x r,
      ‖(Ioo (-R) R).indicator w y - (Ioo (-R) R).indicator w x‖) (𝓝[>] 0) (𝓝 0) :=
    IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
      (hw.integrable_indicator measurableSet_Ioo).locallyIntegrable
  obtain ⟨x₀, hx₀S, hx₀LP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS_ne
    (ae_restrict_of_ae hLP)
  rw [indicator_of_mem hx₀S.1, tendsto_closedBall_indicator_Ioo hx₀S.1] at hx₀LP
  exact ⟨x₀, hx₀S.1, hx₀LP, hx₀S.2⟩

private lemma ae_norm_le_of_integrableOn_Ioo {R : ℝ} (hR : 0 < R) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo (-R) R))
    (htv : totalVariationOn volume ⟨Ioo (-R) R, isOpen_Ioo⟩ w < ⊤) :
    ∀ᵐ y ∂volume.restrict (Ioo (-R) R),
      |w y| ≤ (2 * R)⁻¹ * (∫ x in Ioo (-R) R, |w x|) +
        (totalVariationOn volume ⟨Ioo (-R) R, isOpen_Ioo⟩ w).toReal := by
  obtain ⟨x₀, hx₀, hx₀LP, hx₀_avg⟩ := exists_lebesgue_point_le_avg hR hw
  have hLP : ∀ᵐ y, Tendsto (fun r ↦ ⨍ z in closedBall y r,
      ‖(Ioo (-R) R).indicator w z - (Ioo (-R) R).indicator w y‖) (𝓝[>] 0) (𝓝 0) :=
    IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume
      (hw.integrable_indicator measurableSet_Ioo).locallyIntegrable
  filter_upwards [ae_restrict_of_ae hLP, ae_restrict_mem measurableSet_Ioo] with y hyLP hyI
  rw [indicator_of_mem hyI, tendsto_closedBall_indicator_Ioo hyI] at hyLP
  let Ω₀ : Opens ℝ := ⟨Ioo (-R) R, isOpen_Ioo⟩
  have hdiff : |w y - w x₀| ≤ (totalVariationOn volume Ω₀ w).toReal := by
    rcases le_total x₀ y with hxy | hyx
    · have hle := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn (Ω := Ω₀)
        hw.locallyIntegrableOn (x := ![x₀, y]) (v := ![w x₀, w y])
        (Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; simpa using hxy)
        (Icc_subset_Ioo hx₀.1 hyI.2) fun i ↦ by fin_cases i <;> simpa using ‹_›
      simpa [Fin.sum_univ_one] using ENNReal.toReal_mono htv.ne hle
    · have hle := TauCeti.Real.ofReal_sum_abs_sub_le_totalVariationOn (Ω := Ω₀)
        hw.locallyIntegrableOn (x := ![y, x₀]) (v := ![w y, w x₀])
        (Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; simpa using hyx)
        (Icc_subset_Ioo hyI.1 hx₀.2) fun i ↦ by fin_cases i <;> simpa using ‹_›
      rw [abs_sub_comm]
      simpa [Fin.sum_univ_one] using ENNReal.toReal_mono htv.ne hle
  calc |w y| = |(w y - w x₀) + w x₀| := by ring_nf
    _ ≤ |w y - w x₀| + |w x₀| := abs_add_le _ _
    _ ≤ (totalVariationOn volume Ω₀ w).toReal +
          (2 * R)⁻¹ * (∫ x in Ioo (-R) R, |w x|) := add_le_add hdiff hx₀_avg
    _ = _ := add_comm _ _

private def smoothIooCutoff (R δ : ℝ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (-R + δ)) / δ) *
    Real.smoothTransition (((R - δ) - x) / δ)

private lemma smoothIooCutoff_contDiff (R δ : ℝ) : ContDiff ℝ ∞ (smoothIooCutoff R δ) :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma smoothIooCutoff_bounds (R δ x : ℝ) :
    0 ≤ smoothIooCutoff R δ x ∧ smoothIooCutoff R δ x ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

private lemma smoothIooCutoff_eq_zero_of_notMem {R δ : ℝ} (hδ : 0 < δ) {x : ℝ}
    (hx : x ∉ Icc (-R + δ) (R - δ)) : smoothIooCutoff R δ x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · have h : (x - (-R + δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [smoothIooCutoff, Real.smoothTransition.zero_of_nonpos h]
  · have h : ((R - δ) - x) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [smoothIooCutoff, Real.smoothTransition.zero_of_nonpos h]

private lemma tsupport_smoothIooCutoff_subset {R δ : ℝ} (hδ : 0 < δ) :
    tsupport (smoothIooCutoff R δ) ⊆ Ioo (-R) R :=
  (isClosed_Icc.closure_subset_iff.mpr (Function.support_subset_iff'.mpr fun _ hx ↦
    smoothIooCutoff_eq_zero_of_notMem hδ hx)).trans (Icc_subset_Ioo (by linarith) (by linarith))

private lemma smoothIooCutoff_eq_one {R δ x : ℝ} (hδ : 0 < δ)
    (hx1 : -R + 2 * δ ≤ x) (hx2 : x ≤ R - 2 * δ) : smoothIooCutoff R δ x = 1 := by
  have h1 : 1 ≤ (x - (-R + δ)) / δ := (one_le_div hδ).mpr (by linarith)
  have h2 : 1 ≤ ((R - δ) - x) / δ := (one_le_div hδ).mpr (by linarith)
  simp [smoothIooCutoff, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

private lemma smoothIooCutoff_eq_left {R δ : ℝ} (hδ : 0 < δ) (h3δ : 3 * δ ≤ R) :
    EqOn (smoothIooCutoff R δ) (fun x ↦ Real.smoothTransition ((x - (-R + δ)) / δ)) (Iic 0) :=
  fun x hx ↦ by
    have h2 : 1 ≤ ((R - δ) - x) / δ := (one_le_div hδ).mpr (by linarith [mem_Iic.mp hx, h3δ])
    simp [smoothIooCutoff, Real.smoothTransition.one_of_one_le h2]

private lemma smoothIooCutoff_eq_right {R δ : ℝ} (hδ : 0 < δ) (h3δ : 3 * δ ≤ R) :
    EqOn (smoothIooCutoff R δ) (fun x ↦ Real.smoothTransition (((R - δ) - x) / δ)) (Ici 0) :=
  fun x hx ↦ by
    have h1 : 1 ≤ (x - (-R + δ)) / δ := (one_le_div hδ).mpr (by linarith [mem_Ici.mp hx, h3δ])
    simp [smoothIooCutoff, Real.smoothTransition.one_of_one_le h1]

private lemma setIntegral_abs_deriv_smoothIooCutoff {R δ : ℝ} (hδ : 0 < δ) (h3δ : 3 * δ ≤ R) :
    ∫ x in Ioo (-R) R, |deriv (smoothIooCutoff R δ) x| = 2 := by
  have hR : 0 < R := by linarith
  let χ := smoothIooCutoff R δ
  have hcd : ContDiff ℝ 1 χ := (smoothIooCutoff_contDiff R δ).of_le (by simp)
  have hdiff : Differentiable ℝ χ := hcd.differentiable one_ne_zero
  have hd_cont : Continuous (deriv χ) := hcd.continuous_deriv le_rfl
  have h_left : ∀ x < 0, 0 ≤ deriv χ x := fun x hx ↦ by
    have hev : χ =ᶠ[𝓝 x] fun y ↦ Real.smoothTransition ((y - (-R + δ)) / δ) :=
      eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ smoothIooCutoff_eq_left hδ h3δ hy.le
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun y ↦ Real.smoothTransition ((y - (-R + δ)) / δ))
        (deriv Real.smoothTransition ((x - (-R + δ)) / δ) * δ⁻¹) x := by
      simpa using ((((hasDerivAt_id x).sub_const (-R + δ)).div_const δ).smoothTransition)
    rw [hd.deriv]
    exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (inv_nonneg.mpr hδ.le)
  have h_right : ∀ x > 0, deriv χ x ≤ 0 := fun x hx ↦ by
    have hev : χ =ᶠ[𝓝 x] fun y ↦ Real.smoothTransition (((R - δ) - y) / δ) :=
      eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ smoothIooCutoff_eq_right hδ h3δ hy.le
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun y ↦ Real.smoothTransition (((R - δ) - y) / δ))
        (deriv Real.smoothTransition (((R - δ) - x) / δ) * (-δ⁻¹)) x := by
      have hg : HasDerivAt (fun y : ℝ ↦ ((R - δ) - y) / δ) (-δ⁻¹) x := by
        simpa [div_eq_mul_inv] using
          ((hasDerivAt_const x (R - δ)).sub (hasDerivAt_id x)).div_const δ
      exact hg.smoothTransition
    rw [hd.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr hδ.le))
  have hχ0 : χ 0 = 1 := smoothIooCutoff_eq_one hδ (by linarith) (by linarith)
  have hχL : χ (-R) = 0 := smoothIooCutoff_eq_zero_of_notMem hδ (by simp [hδ])
  have hχR : χ R = 0 := smoothIooCutoff_eq_zero_of_notMem hδ (by simp [hδ])
  have hI1 : ∫ x in (-R)..0, |deriv χ x| = 1 := by
    have hcongr : ∫ x in (-R)..0, |deriv χ x| = ∫ x in (-R)..0, deriv χ x := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ abs_of_nonneg (h_left x hx.2)
    rw [hcongr, intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hdiff x)
      (hd_cont.intervalIntegrable _ _), hχ0, hχL, sub_zero]
  have hI2 : ∫ x in 0..R, |deriv χ x| = 1 := by
    have hcongr : ∫ x in 0..R, |deriv χ x| = ∫ x in 0..R, (-deriv χ x) := by
      rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ abs_of_nonpos (h_right x hx.1)
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ hdiff x) (hd_cont.intervalIntegrable _ _), hχ0, hχR, zero_sub, neg_neg]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hd_cont.abs.intervalIntegrable (-R) 0) (hd_cont.abs.intervalIntegrable 0 R),
    hI1, hI2]
  norm_num

/-- **1D extension-by-zero variation bound**: extending an integrable function `u` on `(-R, R)`
by `0` outside `(-R, R)` increases its total variation by at most
`R⁻¹ ‖u‖_{L¹} + 2 |Du|((-R, R))`, yielding
`totalVariationOn volume ⊤ ((Ioo (-R) R).indicator u) ≤ R⁻¹ ‖u‖_{L¹} + 3 |Du|((-R, R))`. -/
theorem totalVariationOn_top_indicator_Ioo_le {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Ioo (-R) R)) :
    totalVariationOn volume ⊤ ((Ioo (-R) R).indicator u) ≤
      ENNReal.ofReal R⁻¹ * (∫⁻ x in Ioo (-R) R, ‖u x‖ₑ) +
        3 * totalVariationOn volume ⟨Ioo (-R) R, isOpen_Ioo⟩ u := by
  let Ω₀ : Opens ℝ := ⟨Ioo (-R) R, isOpen_Ioo⟩
  rcases eq_or_ne (totalVariationOn volume Ω₀ u) ⊤ with htop | hfin
  · simp only [Ω₀] at htop; simp only [htop, ENNReal.mul_top (by norm_num : (3 : ℝ≥0∞) ≠ 0),
      add_top, le_top]
  have htv : totalVariationOn volume Ω₀ u < ⊤ := hfin.lt_top
  let w : ℝ → ℝ := hu.aestronglyMeasurable.mk u
  have hwu : w =ᵐ[volume.restrict (Ioo (-R) R)] u := hu.aestronglyMeasurable.ae_eq_mk.symm
  have hw : IntegrableOn w (Ioo (-R) R) := hu.congr_fun_ae hwu.symm
  have htv_w : totalVariationOn volume Ω₀ w = totalVariationOn volume Ω₀ u :=
    totalVariationOn_congr_ae hwu
  have htv_w_lt : totalVariationOn volume Ω₀ w < ⊤ := htv_w ▸ htv
  let B : ℝ := (2 * R)⁻¹ * (∫ x in Ioo (-R) R, |w x|) + (totalVariationOn volume Ω₀ w).toReal
  have hB_ae : ∀ᵐ y ∂volume.restrict (Ioo (-R) R), |w y| ≤ B :=
    ae_norm_le_of_integrableOn_Ioo hR hw htv_w_lt
  have hind_ae : (Ioo (-R) R).indicator w =ᵐ[volume] (Ioo (-R) R).indicator u := by
    rw [EventuallyEq, ae_iff]
    have hsub : {x | (Ioo (-R) R).indicator w x ≠ (Ioo (-R) R).indicator u x} ⊆
        {x | w x ≠ u x} ∩ Ioo (-R) R := fun x hx ↦ by
      by_cases hxI : x ∈ Ioo (-R) R
      · exact ⟨by simpa [indicator_of_mem hxI] using hx, hxI⟩
      · exact False.elim (hx (by simp [indicator_of_notMem hxI]))
    refine measure_mono_null hsub ?_
    rw [← Measure.restrict_apply' measurableSet_Ioo]
    exact ae_iff.1 hwu
  rw [totalVariationOn_congr_ae (ae_restrict_of_ae hind_ae.symm), totalVariationOn_le_iff]
  intro φ hφ
  have hφ_abs (x : ℝ) : |φ x| ≤ 1 := by simpa [Real.norm_eq_abs] using hφ x
  have hφ_cd : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hdφ_cont : Continuous (deriv (φ : ℝ → ℝ)) := hφ_cd.continuous_deriv le_rfl
  obtain ⟨Mφ, hMφ⟩ := hdφ_cont.bounded_above_of_compact_support φ.hasCompactSupport.deriv
  have hpair_eq : ∫ x, TestFunction.divergenceCLM φ x * (Ioo (-R) R).indicator w x =
      ∫ x in Ioo (-R) R, deriv φ x * w x := by
    simp_rw [TestFunction.divergenceCLM_apply_eq_deriv, ← indicator_mul_right,
      integral_indicator measurableSet_Ioo]
  let δ : ℕ → ℝ := fun n ↦ R / (3 * (n + 1 : ℝ))
  have hδ_pos (n : ℕ) : 0 < δ n := div_pos hR (by positivity)
  have h3δ (n : ℕ) : 3 * δ n ≤ R := by
    rw [show 3 * δ n = R / (n + 1 : ℝ) by dsimp only [δ]; field_simp]
    exact div_le_self hR.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    rw [show δ = fun n : ℕ ↦ (R / 3) * (1 / (n + 1 : ℝ)) from funext fun n ↦ by
      dsimp only [δ]; field_simp]
    simpa using (tendsto_const_nhds (x := R / 3)).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound (n : ℕ) :
      |∫ x in Ioo (-R) R, deriv φ x * smoothIooCutoff R (δ n) x * w x| ≤
        (totalVariationOn volume Ω₀ w).toReal + 2 * B := by
    let χ := smoothIooCutoff R (δ n)
    have hχ_cd := smoothIooCutoff_contDiff R (δ n)
    have hχ_ts := tsupport_smoothIooCutoff_subset (hδ_pos n) (R := R)
    let ψ : 𝓓(Ω₀, ℝ) := ⟨fun x ↦ χ x * φ x, hχ_cd.mul φ.contDiff, φ.hasCompactSupport.mul_left,
      (tsupport_mul_subset_left (f := χ) (g := φ)).trans hχ_ts⟩
    have hψ_norm (x : ℝ) : ‖ψ x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, TestFunction.coe_mk, abs_mul]
      exact (mul_le_mul ((abs_of_nonneg (smoothIooCutoff_bounds R (δ n) x).1).trans_le
        (smoothIooCutoff_bounds R (δ n) x).2) (hφ_abs x) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    have hψ_tv : |∫ x, TestFunction.divergenceCLM ψ x * w x| ≤
        (totalVariationOn volume Ω₀ w).toReal := by
      have hle := ENNReal.toReal_mono htv_w_lt.ne
        (ofReal_abs_integral_le_totalVariationOn ψ hψ_norm)
      rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at hle
    have hderiv_ψ (x : ℝ) : TestFunction.divergenceCLM ψ x =
        deriv χ x * φ x + χ x * deriv φ x := by
      rw [TestFunction.divergenceCLM_apply_eq_deriv]
      exact (((hχ_cd.of_le (by simp)).differentiable one_ne_zero x).hasDerivAt.mul
        (hφ_cd.differentiable one_ne_zero x).hasDerivAt).deriv
    have hχ_zero_compl : ∀ x ∉ Ioo (-R) R, deriv χ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hχ_ts (tsupport_deriv_subset hm))
    have hdχ_cont : Continuous (deriv χ) := (hχ_cd.of_le (by simp)).continuous_deriv le_rfl
    have hχ_cpt : HasCompactSupport χ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) (hχ_ts.trans Ioo_subset_Icc_self)
    obtain ⟨Mχ, hMχ⟩ := hdχ_cont.bounded_above_of_compact_support hχ_cpt.deriv
    have hint1 : Integrable (fun x ↦ deriv χ x * φ x * w x) := by
      refine (integrableOn_iff_integrable_of_support_subset (s := Ioo (-R) R) fun x hx ↦ ?_).mp ?_
      · by_contra hxI; exact hx (by simp [hχ_zero_compl x hxI])
      · refine hw.bdd_mul ((hdχ_cont.mul φ.continuous).aestronglyMeasurable.restrict)
          (.of_forall (p := fun x ↦ ‖deriv χ x * φ x‖ ≤ Mχ * 1) fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hMχ x) (hφ_abs x) (abs_nonneg _)
          (norm_nonneg _ |>.trans (hMχ x))
    have hint2 : Integrable (fun x ↦ χ x * deriv φ x * w x) := by
      refine (integrableOn_iff_integrable_of_support_subset (s := Ioo (-R) R) fun x hx ↦ ?_).mp ?_
      · by_contra hxI
        have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxI (hχ_ts hm)
        exact hx (by simp [hχ0])
      · refine hw.bdd_mul (((hχ_cd.continuous.mul hdφ_cont).aestronglyMeasurable).restrict)
          (.of_forall (p := fun x ↦ ‖χ x * deriv φ x‖ ≤ 1 * Mφ) fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((abs_of_nonneg (smoothIooCutoff_bounds R (δ n) x).1).trans_le
          (smoothIooCutoff_bounds R (δ n) x).2) (hMφ x) (abs_nonneg _) zero_le_one
    have hsplit : ∫ x, TestFunction.divergenceCLM ψ x * w x =
        (∫ x in Ioo (-R) R, deriv χ x * φ x * w x) +
        (∫ x in Ioo (-R) R, deriv φ x * χ x * w x) := by
      have h1 : ∫ x, deriv χ x * φ x * w x = ∫ x in Ioo (-R) R, deriv χ x * φ x * w x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          simp [hχ_zero_compl x hx]).symm
      have h2 : ∫ x, χ x * deriv φ x * w x = ∫ x in Ioo (-R) R, deriv φ x * χ x * w x := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
        · exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring
        · have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hχ_ts hm)
          simp [hχ0]
      rw [← h1, ← h2, ← integral_add hint1 hint2]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [hderiv_ψ x]; ring
    have hbd1 : |∫ x in Ioo (-R) R, deriv χ x * φ x * w x| ≤ 2 * B := by
      have hint_d : IntegrableOn (fun x ↦ |deriv χ x| * B) (Ioo (-R) R) :=
        (hdχ_cont.abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const B
      calc |∫ x in Ioo (-R) R, deriv χ x * φ x * w x|
          = ‖∫ x in Ioo (-R) R, deriv χ x * φ x * w x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in Ioo (-R) R, |deriv χ x| * B := by
            refine norm_integral_le_of_norm_le hint_d ?_
            filter_upwards [hB_ae] with x hxB
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hφ_abs x)) hxB
              (abs_nonneg _) (abs_nonneg _)
        _ = (∫ x in Ioo (-R) R, |deriv χ x|) * B := integral_mul_const _ _
        _ = 2 * B := by rw [setIntegral_abs_deriv_smoothIooCutoff (hδ_pos n) (h3δ n)]
    rw [hsplit] at hψ_tv
    have hdiff : ∫ x in Ioo (-R) R, deriv φ x * χ x * w x =
        ((∫ x in Ioo (-R) R, deriv χ x * φ x * w x) +
          ∫ x in Ioo (-R) R, deriv φ x * χ x * w x) -
          ∫ x in Ioo (-R) R, deriv χ x * φ x * w x := by ring
    rw [hdiff]
    exact (abs_sub _ _).trans (add_le_add hψ_tv hbd1)
  have hlim_int :
      Tendsto (fun n ↦ ∫ x in Ioo (-R) R, deriv φ x * smoothIooCutoff R (δ n) x * w x)
        atTop (𝓝 (∫ x in Ioo (-R) R, deriv φ x * w x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Mφ * |w x|)
      (fun n ↦ ((hdφ_cont.mul (smoothIooCutoff_contDiff R
        (δ n)).continuous).aestronglyMeasurable.restrict).mul hw.aestronglyMeasurable)
      (hw.norm.const_mul Mφ) (fun n ↦ .of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := mul_le_of_le_one_right (a := |deriv φ x|) (abs_nonneg _)
        ((abs_of_nonneg (smoothIooCutoff_bounds R (δ n) x).1).trans_le
          (smoothIooCutoff_bounds R (δ n) x).2)
      exact mul_le_mul (h1.trans (hMφ x)) le_rfl (abs_nonneg _) ((abs_nonneg _).trans (hMφ x))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hev : ∀ᶠ n in atTop, smoothIooCutoff R (δ n) x = 1 := by
        have hmin : 0 < min (x - (-R)) (R - x) / 2 := by
          have : 0 < min (x - (-R)) (R - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
          positivity
        filter_upwards [hδ_lim.eventually (gt_mem_nhds hmin)] with n hn
        have hlt1 : 2 * δ n ≤ x - (-R) := by
          linarith [hn.trans_le
            (div_le_div_of_nonneg_right (min_le_left (x - (-R)) (R - x)) zero_le_two)]
        have hlt2 : 2 * δ n ≤ R - x := by
          linarith [hn.trans_le
            (div_le_div_of_nonneg_right (min_le_right (x - (-R)) (R - x)) zero_le_two)]
        exact smoothIooCutoff_eq_one (hδ_pos n) (by linarith) (by linarith)
      exact Tendsto.congr' (hev.mono fun n hn ↦ by simp [hn]) tendsto_const_nhds
  have hmain_abs : |∫ x, TestFunction.divergenceCLM φ x * (Ioo (-R) R).indicator w x| ≤
      (totalVariationOn volume Ω₀ w).toReal + 2 * B :=
    hpair_eq ▸ le_of_tendsto hlim_int.abs (Eventually.of_forall hbound)
  have hRHS : (totalVariationOn volume Ω₀ w).toReal + 2 * B =
      R⁻¹ * (∫⁻ x in Ioo (-R) R, ‖u x‖ₑ).toReal + 3 * (totalVariationOn volume Ω₀ u).toReal := by
    have hint_eq : ∫ x in Ioo (-R) R, |w x| = (∫⁻ x in Ioo (-R) R, ‖u x‖ₑ).toReal := by
      simp_rw [← Real.norm_eq_abs]
      rw [integral_norm_eq_lintegral_eNorm hw.aestronglyMeasurable]
      exact congrArg ENNReal.toReal
        (lintegral_congr_ae (hwu.mono fun x hx ↦ by dsimp only; rw [hx]))
    have h2B : 2 * ((2 * R)⁻¹ * ∫ x in Ioo (-R) R, |w x|) = R⁻¹ * ∫ x in Ioo (-R) R, |w x| := by
      have hR0 : R ≠ 0 := hR.ne'
      field_simp
    dsimp only [B]; rw [mul_add, h2B, hint_eq, htv_w]; ring
  rw [hRHS] at hmain_abs
  calc ENNReal.ofReal (∫ x, TestFunction.divergenceCLM φ x * (Ioo (-R) R).indicator w x)
      ≤ ENNReal.ofReal |∫ x, TestFunction.divergenceCLM φ x * (Ioo (-R) R).indicator w x| :=
        ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ENNReal.ofReal (R⁻¹ * (∫⁻ x in Ioo (-R) R, ‖u x‖ₑ).toReal +
          3 * (totalVariationOn volume Ω₀ u).toReal) := ENNReal.ofReal_le_ofReal hmain_abs
    _ ≤ ENNReal.ofReal (R⁻¹ * (∫⁻ x in Ioo (-R) R, ‖u x‖ₑ).toReal) +
          ENNReal.ofReal (3 * (totalVariationOn volume Ω₀ u).toReal) := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal R⁻¹ * (∫⁻ x in Ioo (-R) R, ‖u x‖ₑ) +
          3 * totalVariationOn volume Ω₀ u := by
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), ENNReal.ofReal_toReal hu.2.ne,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal htv.ne, ENNReal.ofReal_ofNat]

/-- **Unconditional 1D BV compact embedding on bounded open intervals**:
for every `R > 0`, `BV.toL1CLM` from `BV volume ⟨Ioo (-R) R, isOpen_Ioo⟩` to
`L¹((-R, R))` is a compact operator (proved under standard Lean axioms). -/
theorem isCompactOperator_bvToL1CLM_Ioo {R : ℝ} (hR : 0 < R) :
    IsCompactOperator (BV.toL1CLM (μ := volume) (Ω := ⟨Ioo (-R) R, isOpen_Ioo⟩)) := by
  let Ω₀ : Opens ℝ := ⟨Ioo (-R) R, isOpen_Ioo⟩
  change IsCompactOperator (BV.toL1CLM (μ := volume) (Ω := Ω₀)).toLinearMap
  rw [isCompactOperator_iff_totallyBounded_image_closedBall _ one_pos]
  let S : Set (ℝ → ℝ) := {u | ∃ v ∈ Metric.closedBall (0 : BV volume Ω₀) 1, u = (v : ℝ → ℝ)}
  have hint_ext : ∀ u ∈ S, Integrable ((Ioo (-R) R).indicator u) volume := by
    rintro _ ⟨v, _, rfl⟩; exact v.integrableOn.integrable_indicator measurableSet_Ioo
  have hL1_ball : ∀ v ∈ Metric.closedBall (0 : BV volume Ω₀) 1,
      ∫⁻ x in Ioo (-R) R, ‖(v : ℝ → ℝ) x‖ₑ ≤ 1 := fun v hv ↦ by
    change ∫⁻ x in Ω₀, ‖(v : ℝ → ℝ) x‖ₑ ≤ 1
    rw [← eLpNorm_one_eq_lintegral_eNorm v.integrableOn.aestronglyMeasurable, ← Lp.eNorm_def,
      ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ((BV.norm_toL1_le v).trans
      (mem_closedBall_zero_iff.mp hv))).trans_eq ENNReal.ofReal_one
  have hnorm_ext : ∀ u ∈ S, ∫⁻ x, ‖(Ioo (-R) R).indicator u x‖ₑ ≤ 1 := by
    rintro _ ⟨v, hv, rfl⟩
    have hind : (fun x ↦ ‖(Ioo (-R) R).indicator (v : ℝ → ℝ) x‖ₑ) =
        (Ioo (-R) R).indicator (fun x ↦ ‖(v : ℝ → ℝ) x‖ₑ) := funext fun x ↦ by
      by_cases hx : x ∈ Ioo (-R) R <;> simp [hx]
    rw [hind, lintegral_indicator measurableSet_Ioo]
    exact hL1_ball v hv
  let B : ℝ≥0∞ := ENNReal.ofReal R⁻¹ + 3
  have hB : B ≠ ⊤ := by finiteness
  have hvar_ext : ∀ u ∈ S, totalVariationOn volume ⊤ ((Ioo (-R) R).indicator u) ≤ B := by
    rintro _ ⟨v, hv, rfl⟩
    have hv_le : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have htv_le : totalVariationOn volume Ω₀ (v : ℝ → ℝ) ≤ 1 := by
      calc totalVariationOn volume Ω₀ (v : ℝ → ℝ)
          = ENNReal.ofReal (totalVariationOn volume Ω₀ v).toReal :=
            (ENNReal.ofReal_toReal v.totalVariationOn_lt_top.ne).symm
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal
            (((le_add_of_nonneg_left (norm_nonneg _)).trans_eq (BV.norm_def v).symm).trans hv_le)
        _ = 1 := ENNReal.ofReal_one
    calc totalVariationOn volume ⊤ ((Ioo (-R) R).indicator (v : ℝ → ℝ))
        ≤ ENNReal.ofReal R⁻¹ * (∫⁻ x in Ioo (-R) R, ‖(v : ℝ → ℝ) x‖ₑ) +
            3 * totalVariationOn volume Ω₀ (v : ℝ → ℝ) :=
          totalVariationOn_top_indicator_Ioo_le hR v.integrableOn
      _ ≤ ENNReal.ofReal R⁻¹ * 1 + 3 * 1 :=
          add_le_add (mul_le_mul_right (hL1_ball v hv) (ENNReal.ofReal R⁻¹))
            (mul_le_mul_right htv_le 3)
      _ = B := by simp [B]
  have hTB_ext : TotallyBounded
      {f : Lp ℝ 1 volume | ∃ u ∈ S, f =ᵐ[volume] (Ioo (-R) R).indicator u} :=
    totallyBounded_of_lintegral_le_of_totalVariationOn_le
      (Metric.isBounded_Ioo (-R) R) ENNReal.one_ne_top hB
      (fun f ⟨u, _, hf⟩ ↦ hf.mono fun x hx hxL ↦ hx.trans (indicator_of_notMem hxL u))
      (fun f ⟨u, hu, hf⟩ ↦ (lintegral_congr_ae (hf.mono fun x hx ↦ by rw [hx])).le.trans
        (hnorm_ext u hu))
      (fun f ⟨u, hu, hf⟩ ↦ (totalVariationOn_congr_ae (ae_restrict_of_ae hf)).le.trans
        (hvar_ext u hu))
  have hTB_res := totallyBounded_restrict_of_forall_eqOn (p := 1) measurableSet_Ioo
    (fun u hu ↦ memLp_one_iff_integrable.mpr (hint_ext u hu))
    (fun u _ x hx ↦ indicator_of_mem hx u) hTB_ext
  refine hTB_res.subset ?_
  rintro f ⟨v, hv, rfl⟩
  refine ⟨(v : ℝ → ℝ), ⟨v, hv, rfl⟩, EventuallyEq.of_eq ?_⟩
  exact congrArg (fun g : Lp ℝ 1 (volume.restrict Ω₀) ↦ (g : ℝ → ℝ)) (BV.toL1CLM_apply v)

private def finOneToReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    rfl

private lemma finOneToReal_preimage_Ioo (R : ℝ) :
    finOneToReal ⁻¹' Ioo (-R) R = Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R := by
  ext x; simp only [mem_preimage, mem_Ioo, mem_ball_zero_iff]
  rw [← finOneToReal.norm_map x, Real.norm_eq_abs]; exact abs_lt.symm

private lemma exists_bvaFinOneCoordL {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin 1) →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {R : ℝ} (_hR : 0 < R) (v₀ : V) :
    ∃ T : BVA A volume ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ →L[ℝ]
        BV volume ⟨Ioo (-R) R, isOpen_Ioo⟩,
      ∀ u, (T u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-R) R)]
        fun t ↦ ⟪u (finOneToReal.symm t), v₀⟫_ℝ := by
  classical
  let E := EuclideanSpace ℝ (Fin 1)
  let Ω : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let Ω₀ : Opens ℝ := ⟨Ioo (-R) R, isOpen_Ioo⟩
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : E ↦ x 0) h0; simp [e₀] at this
  obtain ⟨L₀, hL₀⟩ := (A e₀).toLinearMap.exists_leftInverse_of_injective
    ((A e₀).toLinearMap.ker_eq_bot_of_injective ((isEllipticSymbol_iff A).1 hA e₀ he₀))
  let L : W →L[ℝ] V := L₀.toContinuousLinearMap
  have hLA : L.comp (A e₀) = ContinuousLinearMap.id ℝ V := by
    ext v; exact congrArg (fun T : V →ₗ[ℝ] V ↦ T v) hL₀
  have hpre : finOneToReal ⁻¹' (Ω₀ : Set ℝ) = (Ω : Set E) := finOneToReal_preimage_Ioo R
  have hpre_symm : finOneToReal.symm ⁻¹' (Ω : Set E) = (Ω₀ : Set ℝ) := by
    ext t; simp [← hpre, finOneToReal.apply_symm_apply]
  have hmp_symm : MeasurePreserving finOneToReal.symm
      (volume.restrict (Ω₀ : Set ℝ)) (volume.restrict (Ω : Set E)) :=
    hpre_symm ▸ finOneToReal.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  let coordFun : BVA A volume Ω → ℝ → ℝ := fun u t ↦ ⟪u (finOneToReal.symm t), v₀⟫_ℝ
  have htv_bound (u : BVA A volume Ω) :
      totalVariationOn volume Ω₀ (coordFun u) ≤
        ‖L.adjoint v₀‖ₑ * aTotalVariationOn A volume Ω u := by
    refine totalVariationOn_le_iff.mpr fun ψ hψ ↦ ?_
    have hψ_ts : tsupport (fun x ↦ ψ (finOneToReal x)) ⊆ (Ω : Set E) := by
      have hsub : Function.support (fun x ↦ ψ (finOneToReal x)) ⊆ finOneToReal ⁻¹' tsupport ψ :=
        fun _ hx ↦ subset_tsupport _ hx
      calc tsupport (fun x ↦ ψ (finOneToReal x))
          ⊆ finOneToReal ⁻¹' tsupport ψ :=
            closure_minimal hsub ((isClosed_tsupport ψ).preimage finOneToReal.continuous)
        _ ⊆ finOneToReal ⁻¹' (Ω₀ : Set ℝ) := preimage_mono ψ.tsupport_subset
        _ = (Ω : Set E) := hpre
    let φ : 𝓓^{1}(Ω, W) :=
      ⟨fun x ↦ ψ (finOneToReal x) • L.adjoint v₀,
        ((ψ.contDiff.comp finOneToReal.contDiff).smul contDiff_const).of_le (by simp),
        (ψ.hasCompactSupport.comp_homeomorph finOneToReal.toHomeomorph).smul_right,
        (tsupport_smul_subset_left _ _).trans hψ_ts⟩
    have hφ_norm (x : E) : ‖φ x‖ ≤ ‖L.adjoint v₀‖ := by
      change ‖ψ (finOneToReal x) • L.adjoint v₀‖ ≤ ‖L.adjoint v₀‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by simpa [Real.norm_eq_abs] using hψ (finOneToReal x))
    have hfo (x : E) : firstOrderApply (adjointSymbolCLM A) φ x =
        deriv ψ (finOneToReal x) • v₀ := by
      let bE : OrthonormalBasis (Fin 1) ℝ E := EuclideanSpace.basisFun (Fin 1) ℝ
      rw [firstOrderApply_eq_sum bE, Fin.sum_univ_one]
      have hbe : bE 0 = e₀ := EuclideanSpace.basisFun_apply (Fin 1) ℝ 0
      rw [hbe, adjointSymbolCLM_apply]
      have hd_base : HasDerivAt (ψ : ℝ → ℝ) (deriv ψ (finOneToReal x)) (finOneToReal x) :=
        (ψ.contDiff.differentiable (by simp) (finOneToReal x)).hasDerivAt
      have hfd : HasFDerivAt (φ : E → W)
          ((deriv ψ (finOneToReal x) • (finOneToReal : E →L[ℝ] ℝ)).smulRight (L.adjoint v₀)) x :=
        (hd_base.comp_hasFDerivAt x
          (finOneToReal : E →L[ℝ] ℝ).hasFDerivAt).smul_const (L.adjoint v₀)
      have hfde : fderiv ℝ (φ : E → W) x e₀ = deriv ψ (finOneToReal x) • L.adjoint v₀ := by
        rw [hfd.fderiv]; change (deriv ψ (finOneToReal x) * finOneToReal e₀) • L.adjoint v₀ = _
        rw [show finOneToReal e₀ = 1 from rfl, mul_one]
      rw [hfde, map_smul]; congr 1
      apply ext_inner_left ℝ; intro v
      rw [adjointSymbol_def, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right]
      exact congrArg (fun z : V ↦ ⟪z, v₀⟫_ℝ) (congrArg (fun T : V →L[ℝ] V ↦ T v) hLA)
    have hint_eq : ∫ t, TestFunction.divergenceCLM ψ t * coordFun u t =
        ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ := by
      have hcomp : ∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ =
          ∫ x, deriv ψ (finOneToReal x) * ⟪u x, v₀⟫_ℝ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        change ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ = _
        rw [hfo x, real_inner_smul_right]
      rw [hcomp, ← finOneToReal.symm.measurePreserving.integral_comp
        finOneToReal.symm.toHomeomorph.measurableEmbedding
        (fun x ↦ deriv ψ (finOneToReal x) * ⟪u x, v₀⟫_ℝ)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [TestFunction.divergenceCLM_apply_eq_deriv, finOneToReal.apply_symm_apply]
    rw [hint_eq]
    calc ENNReal.ofReal (∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ)
        ≤ ENNReal.ofReal |∫ x, ⟪u x, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ| :=
          ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ ENNReal.ofReal ‖L.adjoint v₀‖ * aTotalVariationOn A volume Ω u :=
          ofReal_abs_integral_le_ofReal_mul_aTotalVariationOn φ hφ_norm
      _ = ‖L.adjoint v₀‖ₑ * aTotalVariationOn A volume Ω u := by rw [ofReal_norm]
  have hmem (u : BVA A volume Ω) : MemBV volume Ω₀ (coordFun u) :=
    memBV_iff.mpr ⟨(innerSLFlip ℝ v₀).integrable_comp
      (hmp_symm.integrable_comp_emb finOneToReal.symm.toHomeomorph.measurableEmbedding |>.mpr
        u.integrableOn),
      (htv_bound u).trans_lt (ENNReal.mul_lt_top eNorm_lt_top u.aTotalVariationOn_lt_top)⟩
  let Tlin : BVA A volume Ω →ₗ[ℝ] BV volume Ω₀ :=
    { toFun := fun u ↦ BV.ofFunction (coordFun u) (hmem u)
      map_add' := fun u v ↦ by
        apply BV.ext
        filter_upwards [BV.coeFn_ofFunction (coordFun (u + v)) (hmem (u + v)),
          BV.coeFn_add (BV.ofFunction (coordFun u) (hmem u))
            (BV.ofFunction (coordFun v) (hmem v)),
          BV.coeFn_ofFunction (coordFun u) (hmem u), BV.coeFn_ofFunction (coordFun v) (hmem v),
          hmp_symm.quasiMeasurePreserving.ae (Lp.coeFn_add u.toLp v.toLp)] with t h1 h2 h3 h4 h5
        simp only [h1, h2, Pi.add_apply, h3, h4, coordFun]
        rw [BVA.toLp_add, h5, Pi.add_apply, inner_add_left]
      map_smul' := fun c u ↦ by
        apply BV.ext
        filter_upwards [BV.coeFn_ofFunction (coordFun (c • u)) (hmem (c • u)),
          BV.coeFn_smul c (BV.ofFunction (coordFun u) (hmem u)),
          BV.coeFn_ofFunction (coordFun u) (hmem u),
          hmp_symm.quasiMeasurePreserving.ae (Lp.coeFn_smul c u.toLp)] with t h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, coordFun]
        rw [BVA.toLp_smul, h4, Pi.smul_apply, real_inner_smul_left] }
  let C : ℝ := max (max 1 ‖v₀‖) ‖L.adjoint v₀‖
  refine ⟨Tlin.mkContinuous C fun u ↦ ?_, fun u ↦ BV.coeFn_ofFunction (coordFun u) (hmem u)⟩
  dsimp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [BV.norm_def, BVA.norm_def]
  have hL1 : ‖(BV.ofFunction (coordFun u) (hmem u)).toL1‖ ≤ ‖v₀‖ * ‖u.toLp‖ := by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal (norm_nonneg v₀),
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) ?_
    rw [eLpNorm_congr_ae (BV.coeFn_ofFunction (coordFun u) (hmem u))]
    have hcoord_aesm : AEStronglyMeasurable (coordFun u) (volume.restrict Ω₀) :=
      (innerSLFlip ℝ v₀).continuous.comp_aestronglyMeasurable
        (u.integrableOn.aestronglyMeasurable.comp_quasiMeasurePreserving
          hmp_symm.quasiMeasurePreserving)
    have hle_pt : ∀ t, ‖coordFun u t‖ ≤ ‖‖v₀‖ • (u.toLp : E → V) (finOneToReal.symm t)‖ :=
      fun t ↦ by
        rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
        exact abs_real_inner_le_norm _ _
    have hsmul : eLpNorm (‖v₀‖ • fun t ↦ (u.toLp : E → V) (finOneToReal.symm t)) 1
          (volume.restrict Ω₀) =
        ENNReal.ofReal ‖v₀‖ *
          eLpNorm (fun t ↦ (u.toLp : E → V) (finOneToReal.symm t)) 1 (volume.restrict Ω₀) := by
      rw [← Real.eNorm_of_nonneg (norm_nonneg v₀)]
      exact eLpNorm_const_smul ‖v₀‖ (fun t ↦ (u.toLp : E → V) (finOneToReal.symm t)) 1
        (volume.restrict Ω₀)
    calc eLpNorm (coordFun u) 1 (volume.restrict Ω₀)
        ≤ eLpNorm (‖v₀‖ • fun t ↦ (u.toLp : E → V) (finOneToReal.symm t)) 1
            (volume.restrict Ω₀) := eLpNorm_mono hcoord_aesm hle_pt
      _ = ENNReal.ofReal ‖v₀‖ *
            eLpNorm ((u.toLp : E → V) ∘ finOneToReal.symm) 1 (volume.restrict Ω₀) := hsmul
      _ = ENNReal.ofReal ‖v₀‖ * eLpNorm (u.toLp : E → V) 1 (volume.restrict Ω) := by
          congr 1
          rw [eLpNorm_one_eq_lintegral_eNorm
              (u.integrableOn.aestronglyMeasurable.comp_quasiMeasurePreserving
                hmp_symm.quasiMeasurePreserving),
            eLpNorm_one_eq_lintegral_eNorm u.integrableOn.aestronglyMeasurable]
          exact hmp_symm.lintegral_comp_emb finOneToReal.symm.toHomeomorph.measurableEmbedding
            (fun x ↦ ‖(u.toLp : E → V) x‖ₑ)
  have htv_real : (totalVariationOn volume Ω₀ (BV.ofFunction (coordFun u) (hmem u))).toReal ≤
      ‖L.adjoint v₀‖ * (aTotalVariationOn A volume Ω u).toReal := by
    rw [BV.totalVariationOn_ofFunction]
    have hmul := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top u.aTotalVariationOn_lt_top.ne)
      (htv_bound u)
    simpa [ENNReal.toReal_mul] using hmul
  have h1 : ‖v₀‖ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h2 : ‖L.adjoint v₀‖ ≤ C := le_max_right _ _
  nlinarith [norm_nonneg u.toLp, ENNReal.toReal_nonneg (a := aTotalVariationOn A volume Ω u)]

/-- **Unconditional 1D `BVA` compact embedding on open intervals `B(0, R) ⊂ ℝ¹`**:
for any finite-dimensional real inner product spaces `V, W`, any elliptic symbol
`A : EuclideanSpace ℝ (Fin 1) →L[ℝ] (V →L[ℝ] W)` (in particular any $\mathbb{C}$-elliptic symbol),
and any `R > 0`, `BVA.toLpCLM` on `ball 0 R` is a compact operator
(proved under standard Lean axioms). -/
theorem isCompactOperator_bvaToLpCLM_finOne_ball {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin 1) →L[ℝ] (V →L[ℝ] W)} (hA : IsEllipticSymbol A)
    {R : ℝ} (hR : 0 < R) :
    IsCompactOperator
      (BVA.toLpCLM (A := A) (μ := volume) (Ω := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩)) := by
  let E := EuclideanSpace ℝ (Fin 1)
  let Ω : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let Ω₀ : Opens ℝ := ⟨Ioo (-R) R, isOpen_Ioo⟩
  have hpre : finOneToReal ⁻¹' (Ω₀ : Set ℝ) = (Ω : Set E) := finOneToReal_preimage_Ioo R
  have hmp : MeasurePreserving finOneToReal (volume.restrict (Ω : Set E))
      (volume.restrict (Ω₀ : Set ℝ)) :=
    hpre ▸ finOneToReal.measurePreserving.restrict_preimage measurableSet_Ioo
  let bV := stdOrthonormalBasis ℝ V
  choose T hT using fun j ↦ exists_bvaFinOneCoordL hA hR (bV j)
  let compBack : Lp ℝ 1 (volume.restrict (Ω₀ : Set ℝ)) →L[ℝ]
      Lp ℝ 1 (volume.restrict (Ω : Set E)) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ finOneToReal hmp).toContinuousLinearMap
  let embed : Fin (Module.finrank ℝ V) →
      Lp ℝ 1 (volume.restrict (Ω : Set E)) →L[ℝ] (E →₁[volume.restrict (Ω : Set E)] V) :=
    fun j ↦ (ContinuousLinearMap.toSpanSingleton ℝ (bV j)).compLpL 1 (volume.restrict (Ω : Set E))
  let term : Fin (Module.finrank ℝ V) → BVA A volume Ω →L[ℝ] (E →₁[volume.restrict Ω] V) :=
    fun j ↦ (embed j).comp (compBack.comp ((BV.toL1CLM (μ := volume) (Ω := Ω₀)).comp (T j)))
  have heq_op : BVA.toLpCLM (A := A) (μ := volume) (Ω := Ω) = ∑ j, term j := by
    ext1 u; apply Lp.ext
    have hsum_lp : (⇑((∑ j, term j) u) : E → V) =ᵐ[volume.restrict Ω] ∑ j, ⇑(term j u) := by
      simpa only [sum_apply] using Lp.coeFn_finsetSum Finset.univ (fun j ↦ term j u)
    have hterm_ae (j : Fin (Module.finrank ℝ V)) :
        (⇑(term j u) : E → V) =ᵐ[volume.restrict Ω] fun x ↦ ⟪bV j, u x⟫_ℝ • bV j := by
      have h1 := (ContinuousLinearMap.toSpanSingleton ℝ (bV j)).coeFn_compLpL
        (compBack (BV.toL1CLM (T j u)))
      have h2 := Lp.coeFn_compMeasurePreserving (BV.toL1CLM (T j u)) hmp
      have h3 := hmp.quasiMeasurePreserving.ae (hT j u)
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      change (embed j (compBack (BV.toL1CLM (T j u))) : E → V) x = ⟪bV j, u x⟫_ℝ • bV j
      dsimp only [embed]
      rw [hx1, ContinuousLinearMap.toSpanSingleton_apply]
      have hcomp_eq : (compBack (BV.toL1CLM (T j u)) : E → ℝ) =
          Lp.compMeasurePreserving finOneToReal hmp (BV.toL1CLM (T j u)) := rfl
      rw [hcomp_eq, hx2, Function.comp_apply, BV.toL1CLM_apply]
      change ((T j u : ℝ → ℝ) (finOneToReal x)) • bV j = _
      rw [hx3, finOneToReal.symm_apply_apply, real_inner_comm]
    filter_upwards [hsum_lp, ae_all_iff.mpr hterm_ae] with x hx htx
    rw [BVA.toLpCLM_apply, hx, Finset.sum_apply]; simp_rw [htx]; exact (bV.sum_repr' (u x)).symm
  rw [heq_op]
  have hsum_cpt : ∀ s : Finset (Fin (Module.finrank ℝ V)),
      IsCompactOperator (∑ j ∈ s, term j : BVA A volume Ω →L[ℝ] _) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using isCompactOperator_zero
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((((isCompactOperator_bvToL1CLM_Ioo hR).comp_clm (T a)).clm_comp compBack).clm_comp
        (embed a)).add ih
  exact hsum_cpt Finset.univ

end OneDimBase

/-! ### Section 2: Sharpness Counterexample via $\bar{\partial}$ on the Unit Disk -/

section DbarSharpness

private def eC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  map_add' _ _ := rfl
  map_smul' r x := Complex.ext (by simp) (by simp)
  invFun z := !₂[z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change x 0 * x 0 + x 1 * x 1 = x 0 ^ 2 + x 1 ^ 2; ring

private lemma eC_re (x : EuclideanSpace ℝ (Fin 2)) : (eC x).re = x 0 := rfl

private lemma eC_im (x : EuclideanSpace ℝ (Fin 2)) : (eC x).im = x 1 := rfl

private lemma dbarSymbol_eC (ξ v : EuclideanSpace ℝ (Fin 2)) :
    eC (dbarSymbol ξ v) = eC ξ * eC v := by
  apply Complex.ext
  · simp [eC_re, eC_im, dbarSymbol_apply]
  · simp [eC_re, eC_im, dbarSymbol_apply]

private lemma firstOrderApply_dbar_holo_pow (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    firstOrderApply dbarSymbol (fun y ↦ eC.symm ((eC y) ^ n)) x = 0 := by
  let eCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := eC.toLinearIsometry.toContinuousLinearMap
  let eSymmCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    eC.symm.toLinearIsometry.toContinuousLinearMap
  let Dpow : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * eC x ^ (n - 1))).restrictScalars ℝ
  have hpow_base : HasFDerivAt (fun z : ℂ ↦ z ^ n) Dpow (eC x) :=
    (hasDerivAt_pow n (eC x)).hasFDerivAt.restrictScalars ℝ
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (eC y) ^ n) (Dpow.comp eCLM) x :=
    hpow_base.comp x eCLM.hasFDerivAt
  have hderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ eC.symm ((eC y) ^ n))
      (eSymmCLM.comp (Dpow.comp eCLM)) x :=
    eSymmCLM.hasFDerivAt.comp x h1
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [firstOrderApply_eq_sum b, Fin.sum_univ_two]
  apply eC.injective
  rw [eC.map_add, eC.map_zero, dbarSymbol_eC, dbarSymbol_eC, hderiv.fderiv]
  have hcomp_eval (v : EuclideanSpace ℝ (Fin 2)) :
      eC ((eSymmCLM.comp (Dpow.comp eCLM)) v) = Dpow (eC v) := by
    change eC (eC.symm (Dpow (eC v))) = Dpow (eC v)
    exact eC.apply_symm_apply _
  rw [hcomp_eval, hcomp_eval]
  have hb0 : eC (b 0) = 1 := Complex.ext
    (by simp [eC_re, b, EuclideanSpace.basisFun_apply, EuclideanSpace.single])
    (by simp [eC_im, b, EuclideanSpace.basisFun_apply, EuclideanSpace.single])
  have hb1 : eC (b 1) = Complex.I := Complex.ext
    (by simp [eC_re, b, EuclideanSpace.basisFun_apply, EuclideanSpace.single])
    (by simp [eC_im, b, EuclideanSpace.basisFun_apply, EuclideanSpace.single])
  have hDpow (z : ℂ) : Dpow z = ((n : ℂ) * eC x ^ (n - 1)) * z := by simp [Dpow, mul_comm]
  rw [hb0, hb1, hDpow 1, hDpow Complex.I]
  calc 1 * (((n : ℂ) * eC x ^ (n - 1)) * 1) +
        Complex.I * (((n : ℂ) * eC x ^ (n - 1)) * Complex.I)
      = (n : ℂ) * eC x ^ (n - 1) * (1 + Complex.I ^ 2) := by ring
    _ = 0 := by rw [Complex.I_sq]; ring

private lemma setIntegral_norm_pow_ball2D (n : ℕ) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖x‖ ^ n =
      (2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) / (n + 2 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  set cV : ℝ := volume.real (Metric.ball (0 : E) 1)
  have hint_ball : IntegrableOn (fun x : E ↦ ‖x‖ ^ n) (Metric.ball 0 1) volume :=
    ((continuous_norm.pow n).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  rw [setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin]
  have hsph (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      s ^ (2 - 1) • ∫ θ : Metric.sphere (0 : E) 1, ‖s • (θ : E)‖ ^ n ∂volume.toSphere =
        (volume : Measure E).toSphere.real univ * s ^ (n + 1) := by
    have hconst : ∫ θ : Metric.sphere (0 : E) 1, ‖s • (θ : E)‖ ^ n ∂volume.toSphere =
        s ^ n * (volume : Measure E).toSphere.real univ := by
      simp_rw [norm_smul, Real.norm_of_nonneg hs.1.le]
      have h1 : (fun θ : Metric.sphere (0 : E) 1 ↦ (s * ‖(θ : E)‖) ^ n) =
          fun _ ↦ s ^ n := funext fun θ ↦ by simp [norm_eq_of_mem_sphere θ]
      rw [h1, integral_const, smul_eq_mul, mul_comm]
    rw [hconst, smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsph, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow, zero_pow (Nat.succ_ne_zero _), one_pow, sub_zero, Nat.cast_add, Nat.cast_one]
  have hvol := integral_Ioo_pow_mul_toSphere_real_univ (E := E) (μ := volume) (R := 1)
  have hpow1 : (2 - 1 : ℕ) = 1 := rfl
  rw [finrank_euclideanSpace_fin, hpow1, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one] at hvol
  simp only [pow_one, integral_id, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hvol
  have hc₀ : (volume : Measure E).toSphere.real univ = 2 * cV := by linarith
  rw [hc₀]; ring

private lemma tendsto_dbar_radial_zero {c₀ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1) :
    Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ) / c₀) • eC.symm ((eC x) ^ n)) atTop (𝓝 0) := by
  have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
  have hpow0 : Tendsto (fun n : ℕ ↦ ‖x‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hx_nn hx
  have hnpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖x‖ ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hx_nn hx
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hfn : (fun n : ℕ ↦ ‖((n + 2 : ℝ) / c₀) • eC.symm ((eC x) ^ n)‖) =
      fun n : ℕ ↦ |c₀|⁻¹ * ((n : ℝ) * ‖x‖ ^ n + 2 * ‖x‖ ^ n) := funext fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 2),
      eC.symm.norm_map, norm_pow, eC.norm_map]
    ring
  rw [hfn]
  simpa using (hnpow0.add (hpow0.const_mul 2)).const_mul |c₀|⁻¹

private lemma exists_dbarDisk_unitBVA_seq :
    ∃ V : ℕ → BVA dbarSymbol volume
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩,
      (∀ n, ‖V n‖ = 1) ∧
      (∀ n, ‖(V n).toLp‖ = 1) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
        Tendsto (fun n ↦ (V n).toLp x) atTop (𝓝 0)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  obtain ⟨c₀, hc₀_eq⟩ : ∃ c₀ : ℝ, c₀ = 2 * volume.real (Metric.ball (0 : E) 1) := ⟨_, rfl⟩
  have hc₀_pos : 0 < c₀ := by
    rw [hc₀_eq]
    have hpos : 0 < volume (Metric.ball (0 : E) 1) := Metric.measure_ball_pos volume 0 one_pos
    exact mul_pos two_pos (ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne)
  obtain ⟨v, hv_eq⟩ : ∃ v : ℕ → E → E,
      v = fun (n : ℕ) (x : E) ↦ ((n + 2 : ℝ) / c₀) • eC.symm ((eC x) ^ n) := ⟨_, rfl⟩
  have hpow_cd (n : ℕ) : ContDiff ℝ ∞ (fun y : E ↦ eC.symm ((eC y) ^ n)) :=
    eC.symm.contDiff.comp (eC.contDiff.pow n)
  have hv_cd (n : ℕ) : ContDiff ℝ 1 (v n) := by
    rw [hv_eq]
    exact ((contDiff_const (c := ((n + 2 : ℝ) / c₀))).smul (hpow_cd n)).of_le (by simp)
  have hv_dbar (n : ℕ) (x : E) : firstOrderApply dbarSymbol (v n) x = 0 := by
    rw [hv_eq]
    have hdiff : DifferentiableAt ℝ (fun y ↦ eC.symm ((eC y) ^ n)) x :=
      (hpow_cd n).differentiable (by simp) x
    change firstOrderApply dbarSymbol (((n + 2 : ℝ) / c₀) • fun y ↦ eC.symm ((eC y) ^ n)) x = 0
    rw [firstOrderApply_smul dbarSymbol _ hdiff, firstOrderApply_dbar_holo_pow n x, smul_zero]
  have hv_tv (n : ℕ) : aTotalVariationOn dbarSymbol volume Ω (v n) = 0 :=
    aTotalVariationOn_eq_zero_of_contDiffOn (hv_cd n).contDiffOn fun x _ ↦ hv_dbar n x
  have hv_int (n : ℕ) : IntegrableOn (v n) Ω volume :=
    ((hv_cd n).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hv_mem (n : ℕ) : MemBVA dbarSymbol volume Ω (v n) :=
    memBVA_iff.mpr ⟨hv_int n, by rw [hv_tv n]; exact ENNReal.zero_lt_top⟩
  let V : ℕ → BVA dbarSymbol volume Ω := fun n ↦ BVA.ofFunction (v n) (hv_mem n)
  have hV_L1 (n : ℕ) : ‖(V n).toLp‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (BVA.coeFn_ofFunction (v n) (hv_mem n)),
      eLpNorm_one_eq_lintegral_eNorm (hv_int n).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm (hv_int n).aestronglyMeasurable]
    have hnorm_v (x : E) : ‖v n x‖ = ((n + 2 : ℝ) / c₀) * ‖x‖ ^ n := by
      rw [hv_eq, norm_smul, Real.norm_of_nonneg (by positivity), eC.symm.norm_map, norm_pow,
        eC.norm_map]
    simp_rw [hnorm_v]
    rw [integral_const_mul]
    change ((n + 2 : ℝ) / c₀) * ∫ x in Metric.ball (0 : E) 1, ‖x‖ ^ n = 1
    rw [setIntegral_norm_pow_ball2D n, ← hc₀_eq]
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hc₀_pos.ne', hn2]
  have hV_norm (n : ℕ) : ‖V n‖ = 1 := by
    rw [BVA.norm_def, BVA.aTotalVariationOn_ofFunction, hv_tv n, ENNReal.toReal_zero, add_zero,
      hV_L1 n]
  refine ⟨V, hV_norm, hV_L1, ?_⟩
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set E), ∀ n, (V n).toLp x = v n x :=
    ae_all_iff.mpr fun n ↦ BVA.coeFn_ofFunction (v n) (hv_mem n)
  filter_upwards [hae, ae_restrict_mem Ω.isOpen.measurableSet] with x hxv hxΩ
  have hv0 : Tendsto (fun n ↦ v n x) atTop (𝓝 0) := by
    rw [hv_eq]; exact tendsto_dbar_radial_zero (mem_ball_zero_iff.mp hxΩ)
  exact hv0.congr fun n ↦ (hxv n).symm

/-- **Sharpness of $\mathbb{C}$-ellipticity for `BV^A` compactness**:
on the unit disk $B(0, 1) \subset \mathbb{R}^2$, the real-elliptic but
non-$\mathbb{C}$-elliptic operator `dbarSymbol` fails the compact embedding
$\mathrm{BV}^{\bar{\partial}}(B(0, 1)) \hookrightarrow L^1(B(0, 1))$
(proved under standard Lean axioms). -/
theorem not_isCompactOperator_bvaToLpCLM_dbarSymbol_unitBall :
    ¬ IsCompactOperator
      (BVA.toLpCLM (A := dbarSymbol) (μ := volume)
        (Ω := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩)) := by
  intro hK
  obtain ⟨V, hV_norm, hV_L1, hae_pt⟩ := exists_dbarDisk_unitBVA_seq
  obtain ⟨w, φ, hφ, hlim⟩ := hK.exists_subseq_tendsto (R := 1) (u := V) fun n ↦ (hV_norm n).le
  have hlim' : Tendsto (fun k ↦ (V (φ k)).toLp) atTop (𝓝 w) :=
    hlim.congr fun k ↦ BVA.toLpCLM_apply (V (φ k))
  obtain ⟨ψ, hψ, hae_w⟩ := (tendstoInMeasure_of_tendsto_Lp hlim').exists_seq_tendsto_ae
  have hw0_ae : (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[
      volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] 0 := by
    filter_upwards [hae_w, hae_pt] with x hxw hx0
    exact tendsto_nhds_unique hxw (hx0.comp (hφ.comp hψ).tendsto_atTop)
  have hw0 : w = 0 :=
    Lp.ext (hw0_ae.trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 1 _).symm)
  have hnorm_one : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    have hlim_norm : Tendsto (fun k ↦ ‖(V (φ k)).toLp‖) atTop (𝓝 ‖w‖) := hlim'.norm
    simp_rw [hV_L1] at hlim_norm
    rw [hw0, norm_zero] at hlim_norm
    exact hlim_norm
  exact zero_ne_one (tendsto_nhds_unique hnorm_one (tendsto_const_nhds (x := (1 : ℝ))))

end DbarSharpness

end OperatorBV

end
