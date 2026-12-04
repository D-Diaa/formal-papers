/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.StripCauchy

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.Instances.Rat
import TauCeti.MeasureTheory.Function.Holder

/-!
# `L^p` bounds, Cauchy kernel pairings, and bracketing sequences on vertical strips

This module provides the measure-theoretic and analytic estimates connecting uniform weighted strip
sup-norms, vertical-line `L^p` norms (`1 ≤ p < ∞`), and vertical-line Schwartz seminorms on
vertical strips `verticalStripSet S = {s : ℂ | s.re ∈ S}`, proved under standard Lean axioms.

## Main declarations

* `Complex.memLp_inv_vertical_sub` and `Complex.exists_eLpNorm_inv_vertical_sub_le`: uniform
  `L^q` bounds for the shifted Cauchy kernel `y ↦ (σ + i y - z)⁻¹` at any Hölder conjugate
  exponent `q` of `p` (`1 ≤ p < ∞`).
* `Complex.integrable_inv_vertical_sub_mul_of_memLp` and
  `Complex.exists_norm_integral_inv_vertical_sub_mul_le`: uniform Hölder pairing of the vertical
  Cauchy kernel against `L^p` functions on `ℝ`.
* `Complex.memLp_pow_mul_vertical_of_bounds`: pointwise-to-`L^p` estimates converting uniform
  `s^N` and `s^(N + 2)` bounds along a vertical line into `L^p` integrability and norm bounds for
  `1 ≤ p < ∞`.
* `Complex.exists_eLpNorm_verticalPow_mul_schwartz_le`: continuous `L^p` domination of
  `y ↦ (σ + i y)^N * f y` by Schwartz seminorms of `f : 𝓢(ℝ, ℂ)`.
* `Complex.IsBracketingSeq`, `Complex.isBracketingSeq_of_subset_closure`, and
  `Complex.exists_rational_bracketingSeq`: bracketing sequences for open subsets of `ℝ`.
* `Complex.exists_bound_pow_mul_norm_exp_sq`: uniform strip decay for the Gaussian `s ↦ exp(s^2)`.
-/

@[expose] public section

open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal Real SchwartzMap

namespace Complex

/-! ### Hölder conjugate exponent and Cauchy kernel `L^q` bounds -/

private noncomputable def conjExp (p : ℝ≥0∞) : ℝ≥0∞ :=
  (1 - p⁻¹)⁻¹

private theorem holderConjugate_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) :
    p.HolderConjugate (conjExp p) := by
  rw [ENNReal.holderConjugate_iff, conjExp, inv_inv]
  have hle : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
  exact add_tsub_cancel_of_le hle

private theorem conjExp_one : conjExp 1 = ∞ := by
  simp [conjExp]

private theorem one_lt_conjExp_toReal {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    1 < (conjExp p).toReal := by
  have hinv_lt : p⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.mpr hp1
  have hinv_pos : 0 < p⁻¹ := ENNReal.inv_pos.mpr hp_top
  have hsub_pos : 0 < 1 - p⁻¹ := tsub_pos_of_lt hinv_lt
  have hsub_lt : 1 - p⁻¹ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hinv_pos.ne'
  have hq_ne_top : conjExp p ≠ ∞ := by
    rw [conjExp]
    exact ENNReal.inv_ne_top.mpr hsub_pos.ne'
  have hq_gt_one : 1 < conjExp p := by
    rw [conjExp]
    simpa using ENNReal.inv_lt_inv.mpr hsub_lt
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_ne_top).mpr hq_gt_one |>.trans_eq'
    ENNReal.toReal_one.symm

private theorem conjExp_ne_zero {p : ℝ≥0∞} (hp1 : 1 ≤ p) : conjExp p ≠ 0 :=
  (holderConjugate_conjExp hp1).symm.ne_zero

private theorem conjExp_ne_top {p : ℝ≥0∞} (hp1 : 1 < p) : conjExp p ≠ ∞ := by
  have hinv_lt : p⁻¹ < 1 := by simpa using ENNReal.inv_lt_inv.mpr hp1
  rw [conjExp]
  exact ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hinv_lt).ne'

/-- Pointwise bound for the shifted Cauchy kernel `y ↦ (σ + i y - z)⁻¹` in terms of
`δ ≤ |σ - z.re|` and the Japanese-bracket factor `(1 + (y - z.im)^2)^(-1/2)`. -/
theorem norm_inv_vertical_sub_le {σ δ : ℝ} {z : ℂ} (hδ : 0 < δ) (hσ : δ ≤ |σ - z.re|) (y : ℝ) :
    ‖((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹‖ ≤
      (min 1 δ)⁻¹ * (1 + (y - z.im) ^ 2) ^ (-(1 : ℝ) / 2) := by
  set c₀ := min 1 δ
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one hδ
  have hc₀_le_one : c₀ ≤ 1 := min_le_left 1 δ
  have hc₀_le_δ : c₀ ≤ δ := min_le_right 1 δ
  have hre : ((σ : ℂ) + (y : ℂ) * Complex.I - z).re = σ - z.re := by simp
  have him : ((σ : ℂ) + (y : ℂ) * Complex.I - z).im = y - z.im := by simp
  have hnorm_sq : ‖(σ : ℂ) + (y : ℂ) * Complex.I - z‖ ^ 2 =
      (σ - z.re) ^ 2 + (y - z.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sq, sq]
  have hlow : c₀ ^ 2 * (1 + (y - z.im) ^ 2) ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I - z‖ ^ 2 := by
    rw [hnorm_sq, mul_add, mul_one]
    have h1 : c₀ ^ 2 ≤ (σ - z.re) ^ 2 := by
      rw [← sq_abs (σ - z.re)]
      exact pow_le_pow_left₀ hc₀_pos.le (hc₀_le_δ.trans hσ) 2
    have h2 : c₀ ^ 2 * (y - z.im) ^ 2 ≤ (y - z.im) ^ 2 := by
      have hc1 : c₀ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (y - z.im)]
    linarith
  have hpos_lhs : 0 < 1 + (y - z.im) ^ 2 := by positivity
  have hsqrt : c₀ * Real.sqrt (1 + (y - z.im) ^ 2) ≤
      ‖(σ : ℂ) + (y : ℂ) * Complex.I - z‖ := by
    rw [← Real.sqrt_sq hc₀_pos.le, ← Real.sqrt_mul (sq_nonneg c₀),
      ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hlow
  have hpos_prod : 0 < c₀ * Real.sqrt (1 + (y - z.im) ^ 2) :=
    mul_pos hc₀_pos (Real.sqrt_pos.mpr hpos_lhs)
  rw [norm_inv, neg_div, Real.rpow_neg hpos_lhs.le, ← Real.sqrt_eq_rpow, ← mul_inv]
  exact inv_anti₀ hpos_prod hsqrt

/-- Uniform pointwise `L^∞` bound for the shifted Cauchy kernel `y ↦ (σ + i y - z)⁻¹`. -/
theorem norm_inv_vertical_sub_le_inv {σ δ : ℝ} {z : ℂ} (hδ : 0 < δ) (hσ : δ ≤ |σ - z.re|)
    (y : ℝ) : ‖((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹‖ ≤ δ⁻¹ := by
  have hre : |((σ : ℂ) + (y : ℂ) * Complex.I - z).re| = |σ - z.re| := by simp
  have hle : δ ≤ ‖(σ : ℂ) + (y : ℂ) * Complex.I - z‖ :=
    hσ.trans (hre ▸ Complex.abs_re_le_norm _)
  rw [norm_inv]
  exact inv_anti₀ hδ hle

private theorem memLp_one_add_sq_neg_half {q : ℝ≥0∞} (hq1 : 1 < q.toReal) (hq_top : q ≠ ∞) :
    MemLp (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(1 : ℝ) / 2)) q volume := by
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq1
    norm_num at hq1
  have hcont : Continuous (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(1 : ℝ) / 2)) :=
    Continuous.rpow_const (by fun_prop) (fun u ↦ Or.inl (by positivity))
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(1 : ℝ) / 2)) volume :=
    hcont.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas hq0 hq_top]
  have hint : Integrable (fun u : ℝ ↦ ((1 : ℝ) + ‖u‖ ^ 2) ^ (-q.toReal / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa [Module.finrank_self] using hq1)
  refine hint.congr (Eventually.of_forall fun u ↦ ?_)
  have hbase : 0 ≤ 1 + u ^ 2 := by positivity
  have hval : 0 ≤ (1 + u ^ 2) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hbase _
  dsimp only
  rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, abs_of_nonneg hval, ← Real.rpow_mul hbase]
  ring_nf

/-- For any Hölder conjugate pair `(p, q)` with `p ≠ ∞` and `δ > 0`, the shifted Cauchy kernel
`y ↦ (σ + i y - z)⁻¹` belongs to `L^q(ℝ)` with an `L^q`-norm bound depending only on `p`, `q`,
and `δ`, uniform over all `σ : ℝ` and `z : ℂ` with `δ ≤ |σ - z.re|`. -/
theorem exists_eLpNorm_inv_vertical_sub_le {p q : ℝ≥0∞} [p.HolderConjugate q] (hp_top : p ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : ℝ) (z : ℂ), δ ≤ |σ - z.re| →
        MemLp (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) q volume ∧
        eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) q volume ≤
          ENNReal.ofReal C := by
  have hp1 : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  by_cases hp_eq : p = 1
  · have hq_eq : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q p).mpr hp_eq
    subst hq_eq
    refine ⟨δ⁻¹, inv_nonneg.mpr hδ.le, fun σ z hσ ↦ ?_⟩
    have hcont : Continuous (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun y ↦ ?_)
      intro hzero
      have hre := congrArg Complex.re hzero
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, zero_re] at hre
      have : |σ - z.re| = 0 := by simp [hre]
      linarith
    have hbdd : ∀ᵐ (y : ℝ) ∂volume, ‖((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹‖ ≤ δ⁻¹ :=
      Eventually.of_forall (norm_inv_vertical_sub_le_inv hδ hσ)
    refine ⟨memLp_top_of_bound hcont.aestronglyMeasurable δ⁻¹ hbdd, ?_⟩
    rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hbdd
  · have hp_gt : 1 < p := lt_of_le_of_ne hp1 (Ne.symm hp_eq)
    have hq_gt : 1 < q :=
      (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp (lt_top_iff_ne_top.mpr hp_top)
    have hq_top : q ≠ ∞ := (ENNReal.HolderConjugate.ne_top_iff_ne_one q p).mpr hp_eq
    have hq1 : 1 < q.toReal :=
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq_gt |>.trans_eq'
        ENNReal.toReal_one.symm
    set g : ℝ → ℝ := fun u ↦ (1 + u ^ 2) ^ (-(1 : ℝ) / 2)
    have hg_mem : MemLp g q volume := memLp_one_add_sq_neg_half hq1 hq_top
    set c₀ := min 1 δ
    have hc₀_pos : 0 < c₀ := lt_min zero_lt_one hδ
    set C : ℝ := c₀⁻¹ * (eLpNorm g q volume).toReal
    have hC_nonneg : 0 ≤ C := mul_nonneg (inv_nonneg.mpr hc₀_pos.le) ENNReal.toReal_nonneg
    refine ⟨C, hC_nonneg, fun σ z hσ ↦ ?_⟩
    have hcont : Continuous (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun y ↦ ?_)
      intro hzero
      have hre := congrArg Complex.re hzero
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, zero_re] at hre
      have : |σ - z.re| = 0 := by simp [hre]
      linarith
    have hshift : eLpNorm (fun y : ℝ ↦ g (y - z.im)) q volume = eLpNorm g q volume := by
      have hmp : MeasurePreserving (fun y : ℝ ↦ y - z.im) volume volume :=
        measurePreserving_sub_right volume z.im
      exact eLpNorm_comp_measurePreserving hg_mem.aestronglyMeasurable hmp
    have hbound_eLp :
        eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) q volume ≤
          ENNReal.ofReal C := by
      have hpt : ∀ᵐ (y : ℝ) ∂volume,
          ‖((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹‖ ≤ ‖(c₀⁻¹ • fun u : ℝ ↦ g (u - z.im)) y‖ := by
        refine Eventually.of_forall fun y ↦ ?_
        have hg_nn : 0 ≤ g (y - z.im) := Real.rpow_nonneg (by positivity) _
        rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hc₀_pos.le) hg_nn)]
        exact norm_inv_vertical_sub_le hδ hσ y
      calc eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) q volume
          ≤ eLpNorm (c₀⁻¹ • fun y : ℝ ↦ g (y - z.im)) q volume :=
            eLpNorm_mono_ae hcont.aestronglyMeasurable hpt
        _ = ‖c₀⁻¹‖ₑ * eLpNorm (fun y : ℝ ↦ g (y - z.im)) q volume :=
            eLpNorm_const_smul c₀⁻¹ (fun y : ℝ ↦ g (y - z.im)) q volume
        _ = ENNReal.ofReal c₀⁻¹ * eLpNorm g q volume := by
            rw [hshift, Real.eNorm_eq_ofReal (inv_nonneg.mpr hc₀_pos.le)]
        _ = ENNReal.ofReal C := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc₀_pos.le),
              ENNReal.ofReal_toReal hg_mem.eLpNorm_ne_top]
    exact ⟨lt_of_le_of_lt hbound_eLp ENNReal.ofReal_lt_top, hbound_eLp⟩

/-- The shifted Cauchy kernel `y ↦ (σ + i y - z)⁻¹` lies in `L^q(ℝ)` whenever
`σ ≠ z.re` and `(p, q)` are Hölder conjugate with `p ≠ ∞`. -/
theorem memLp_inv_vertical_sub {p q : ℝ≥0∞} [p.HolderConjugate q] (hp_top : p ≠ ∞)
    {σ : ℝ} {z : ℂ} (hσ : σ ≠ z.re) :
    MemLp (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) q volume := by
  have hδ : 0 < |σ - z.re| := abs_pos.mpr (sub_ne_zero.mpr hσ)
  obtain ⟨_, _, hC⟩ := exists_eLpNorm_inv_vertical_sub_le (p := p) (q := q) hp_top hδ
  exact (hC σ z le_rfl).1

/-- Pairing the shifted Cauchy kernel against an `L^p(ℝ)` function is integrable for `1 ≤ p < ∞`. -/
theorem integrable_inv_vertical_sub_mul_of_memLp {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {σ : ℝ} {z : ℂ} (hσ : σ ≠ z.re) {f : ℝ → ℂ} (hf : MemLp f p volume) :
    Integrable (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ * f y) volume := by
  have : p.HolderConjugate (conjExp p) := holderConjugate_conjExp hp1
  have : (conjExp p).HolderConjugate p := inferInstance
  have hker := memLp_inv_vertical_sub (p := p) (q := conjExp p) hp_top hσ
  exact memLp_one_iff_integrable.1 <|
    (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1 hker hf

/-- Uniform Hölder bound for pairing the shifted Cauchy kernel against an `L^p(ℝ)` function. -/
theorem exists_norm_integral_inv_vertical_sub_mul_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (σ : ℝ) (z : ℂ), δ ≤ |σ - z.re| → ∀ {f : ℝ → ℂ}, MemLp f p volume →
        ‖∫ y : ℝ, ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ * f y‖ ≤
          C * (eLpNorm f p volume).toReal := by
  have : p.HolderConjugate (conjExp p) := holderConjugate_conjExp hp1
  have : (conjExp p).HolderConjugate p := inferInstance
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_inv_vertical_sub_le (p := p) (q := conjExp p) hp_top hδ
  refine ⟨C, hC0, fun σ z hσ f hf ↦ ?_⟩
  have hker := (hC σ z hσ).2
  have hen : ‖∫ y : ℝ, ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ * f y‖ₑ ≤
      ENNReal.ofReal C * eLpNorm f p volume := by
    calc ‖∫ y : ℝ, ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ * f y‖ₑ
        ≤ eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) (conjExp p) volume *
            eLpNorm f p volume := by
          simpa only [smul_eq_mul] using
            (TauCeti.enorm_integral_smul_le (p := conjExp p) (q := p)
              (a := fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I - z)⁻¹) (f := f))
      _ ≤ ENNReal.ofReal C * eLpNorm f p volume :=
          mul_le_mul_left hker _
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hC0, ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ofReal_norm]
  exact hen

/-! ### Pointwise-to-`L^p` bounds along vertical lines -/

/-- The Cauchy density `y ↦ (1 + y^2)⁻¹` belongs to `L^p(ℝ)` for every `1 ≤ p < ∞`. -/
theorem memLp_inv_one_add_sq {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞) :
    MemLp (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hp_real : 1 ≤ p.toReal := by
    have := (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp1
    simpa using this
  have hcont : Continuous (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun y ↦ by positivity)
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) volume :=
    hcont.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas hp0 hp_top]
  refine integrable_inv_one_add_sq.mono' (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
  have hpos : 0 < 1 + y ^ 2 := by positivity
  have hnn : 0 ≤ (1 + y ^ 2)⁻¹ := inv_nonneg.mpr hpos.le
  have hle1 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (Real.rpow_le_rpow_of_exponent_ge' hnn hle1 zero_le_one hp_real).trans_eq
    (Real.rpow_one _)

/-- Any measurable function on `ℝ` bounded by `M * (1 + y^2)⁻¹` belongs to `L^p(ℝ)` for
`1 ≤ p < ∞`, with explicit `eLpNorm` bound. -/
theorem memLp_of_norm_le_mul_inv_one_add_sq {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ y : ℝ, ‖f y‖ ≤ M * (1 + y ^ 2)⁻¹) :
    MemLp f p volume ∧
      eLpNorm f p volume ≤ ENNReal.ofReal M * eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume := by
  have hbase := memLp_inv_one_add_sq hp1 hp_top
  have hle : eLpNorm f p volume ≤
      ENNReal.ofReal M * eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume := by
    have hpt : ∀ᵐ (y : ℝ) ∂volume, ‖f y‖ ≤ ‖(M • fun u : ℝ ↦ (1 + u ^ 2)⁻¹) y‖ := by
      refine Eventually.of_forall fun y ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hM (inv_nonneg.mpr (by positivity)))]
      exact hbound y
    calc eLpNorm f p volume
        ≤ eLpNorm (M • fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume := eLpNorm_mono_ae hf hpt
      _ = ‖M‖ₑ * eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume :=
          eLpNorm_const_smul M (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume
      _ = ENNReal.ofReal M * eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume := by
          rw [Real.eNorm_eq_ofReal hM]
  exact ⟨lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbase.eLpNorm_lt_top), hle⟩

/-- Pointwise bound of `‖(σ + i y)^N * ϕ (σ + i y)‖` by `(M₁ + M₂) * (1 + y^2)⁻¹` from uniform
bounds on degrees `N` and `N + 2` along the vertical line `Re(s) = σ`. -/
theorem norm_pow_mul_vertical_le_inv_one_add_sq {ϕ : ℂ → ℂ} {σ M₁ M₂ : ℝ} {N : ℕ}
    (h1 : ∀ y : ℝ, ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      M₁)
    (h2 : ∀ y : ℝ,
      ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ (N + 2) * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₂)
    (y : ℝ) :
    ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (M₁ + M₂) * (1 + y ^ 2)⁻¹ := by
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hpos : 0 < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have hy_le : y ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : s.re = σ := by simp [s]
    have him : s.im = y := by simp [s]
    rw [hre, him]
    nlinarith [sq_nonneg σ]
  have hmul : ‖s ^ N * ϕ s‖ * (1 + y ^ 2) ≤ ‖s ^ N * ϕ s‖ * (1 + ‖s‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have heq : ‖s ^ N * ϕ s‖ * (1 + ‖s‖ ^ 2) = ‖s ^ N * ϕ s‖ + ‖s ^ (N + 2) * ϕ s‖ := by
    rw [mul_add, mul_one, pow_add, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    ring
  linarith [hmul, h1 y, h2 y]

/-- Uniform weighted bounds in degrees `N` and `N + 2` along `Re(s) = σ` imply `L^p` membership
and an explicit `eLpNorm` bound for `y ↦ (σ + i y)^N * ϕ (σ + i y)` when `1 ≤ p < ∞`. -/
theorem memLp_pow_mul_vertical_of_bounds {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {ϕ : ℂ → ℂ} {σ M₁ M₂ : ℝ} {N : ℕ}
    (hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I))
      volume)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h1 : ∀ y : ℝ, ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      M₁)
    (h2 : ∀ y : ℝ,
      ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ (N + 2) * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₂) :
    MemLp (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I))
        p volume ∧
      eLpNorm
          (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I))
          p volume ≤
        ENNReal.ofReal (M₁ + M₂) * eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume :=
  memLp_of_norm_le_mul_inv_one_add_sq hp1 hp_top hmeas (add_nonneg hM₁ hM₂)
    (norm_pow_mul_vertical_le_inv_one_add_sq h1 h2)

/-! ### Schwartz-to-`L^p` bounds along vertical lines -/

/-- Pointwise bound of `‖(σ + i y)^N * f y‖` for `f : 𝓢(ℝ, ℂ)` by a Schwartz seminorm times
`(1 + y^2)⁻¹`. -/
theorem norm_verticalPow_mul_schwartz_le (σ : ℝ) (N : ℕ) (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * f y‖ ≤
      ((1 + |σ|) ^ N * 2 ^ (N + 2) *
        (Finset.Iic (N + 2, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f) *
        (1 + y ^ 2)⁻¹ := by
  have hpos : 0 < 1 + y ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have hs_le : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ≤ (1 + |σ|) * (1 + ‖y‖) := by
    have htri : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ≤ |σ| + |y| := by
      calc ‖(σ : ℂ) + (y : ℂ) * Complex.I‖
          ≤ ‖(σ : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |σ| + |y| := by simp
    have hnorm : ‖y‖ = |y| := Real.norm_eq_abs y
    rw [hnorm]
    nlinarith [abs_nonneg σ, abs_nonneg y]
  have hy2 : 1 + y ^ 2 ≤ (1 + ‖y‖) ^ 2 := by
    rw [Real.norm_eq_abs, ← sq_abs y]
    nlinarith [abs_nonneg y]
  have hsch := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (N + 2, 0)) (k := N + 2) (n := 0) le_rfl le_rfl f y
  rw [norm_iteratedFDeriv_zero] at hsch
  calc ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * f y‖ * (1 + y ^ 2)
      = ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ N * ‖f y‖ * (1 + y ^ 2) := by
        rw [norm_mul, norm_pow]
    _ ≤ ((1 + |σ|) * (1 + ‖y‖)) ^ N * ‖f y‖ * (1 + ‖y‖) ^ 2 := by
        have h1 : ‖(σ : ℂ) + (y : ℂ) * Complex.I‖ ^ N ≤ ((1 + |σ|) * (1 + ‖y‖)) ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) hs_le N
        gcongr
    _ = (1 + |σ|) ^ N * ((1 + ‖y‖) ^ (N + 2) * ‖f y‖) := by
        rw [mul_pow, pow_add]
        ring
    _ ≤ (1 + |σ|) ^ N *
          (2 ^ (N + 2) * (Finset.Iic (N + 2, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f) :=
        mul_le_mul_of_nonneg_left hsch (by positivity)
    _ = (1 + |σ|) ^ N * 2 ^ (N + 2) *
          (Finset.Iic (N + 2, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f := by
        ring

/-- For any `f : 𝓢(ℝ, ℂ)`, `σ : ℝ`, `N : ℕ`, and `1 ≤ p < ∞`, the weighted function
`y ↦ (σ + i y)^N * f y` belongs to `L^p(ℝ)` and its `L^p` norm is bounded by a constant times a
finite supremum of Schwartz seminorms. -/
theorem exists_eLpNorm_verticalPow_mul_schwartz_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (σ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : 𝓢(ℝ, ℂ),
        MemLp (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * f y) p volume ∧
        (eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * f y) p volume).toReal ≤
          C * (Finset.Iic (N + 2, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f := by
  have hbase := memLp_inv_one_add_sq hp1 hp_top
  set B : ℝ := (eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume).toReal
  set C : ℝ := (1 + |σ|) ^ N * 2 ^ (N + 2) * B
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun f ↦ ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * f y) volume :=
    ((by fun_prop : Continuous fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N).mul
      f.continuous).aestronglyMeasurable
  set Sval : ℝ := (Finset.Iic (N + 2, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hSval : 0 ≤ Sval := apply_nonneg _ f
  have hM : 0 ≤ (1 + |σ|) ^ N * 2 ^ (N + 2) * Sval := by positivity
  have ⟨hmem, hle⟩ := memLp_of_norm_le_mul_inv_one_add_sq hp1 hp_top hmeas hM
    (norm_verticalPow_mul_schwartz_le σ N f)
  refine ⟨hmem, ?_⟩
  have htoReal : (eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * f y) p volume).toReal ≤
      (ENNReal.ofReal ((1 + |σ|) ^ N * 2 ^ (N + 2) * Sval) *
        eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase.eLpNorm_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at htoReal
  calc (eLpNorm (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * f y) p volume).toReal
      ≤ (1 + |σ|) ^ N * 2 ^ (N + 2) * Sval * B := htoReal
    _ = C * Sval := by simp only [C]; ring

/-! ### Bracketing sequences for open subsets of `ℝ` -/

/-- A sequence `a : ℕ → ℝ` brackets `S : Set ℝ` if every term lies in `S` and every compact
subinterval `[c, d] ⊆ S` is strictly contained in `(a m₁, a m₂)` for some indices `m₁, m₂ : ℕ`. -/
def IsBracketingSeq (S : Set ℝ) (a : ℕ → ℝ) : Prop :=
  (∀ m, a m ∈ S) ∧
    ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∃ m₁ m₂, a m₁ < c ∧ d < a m₂

/-- Definitional unfolding of `Complex.IsBracketingSeq`. -/
theorem isBracketingSeq_def (S : Set ℝ) (a : ℕ → ℝ) :
    IsBracketingSeq S a =
      ((∀ m, a m ∈ S) ∧
        ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∃ m₁ m₂, a m₁ < c ∧ d < a m₂) := rfl

/-- Characterization of `Complex.IsBracketingSeq`. -/
theorem isBracketingSeq_iff {S : Set ℝ} {a : ℕ → ℝ} :
    IsBracketingSeq S a ↔
      (∀ m, a m ∈ S) ∧
        ∀ ⦃c d : ℝ⦄, c ≤ d → Icc c d ⊆ S → ∃ m₁ m₂, a m₁ < c ∧ d < a m₂ := Iff.rfl

/-- Every term of a bracketing sequence `a` for `S` lies in `S`. -/
theorem IsBracketingSeq.mem {S : Set ℝ} {a : ℕ → ℝ} (ha : IsBracketingSeq S a) (m : ℕ) :
    a m ∈ S :=
  ha.1 m

/-- Every compact subinterval `[c, d] ⊆ S` is strictly bracketed by `(a m₁, a m₂)` for any
bracketing sequence `a` for `S`. -/
theorem IsBracketingSeq.bracket {S : Set ℝ} {a : ℕ → ℝ} (ha : IsBracketingSeq S a)
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ S) :
    ∃ m₁ m₂, a m₁ < c ∧ d < a m₂ :=
  ha.2 hcd hsub

/-- Any sequence lying in an open set `S ⊆ ℝ` whose closure contains `S` is a bracketing sequence
for `S`. -/
theorem isBracketingSeq_of_subset_closure {S : Set ℝ} (hS : IsOpen S) {a : ℕ → ℝ}
    (ha_mem : ∀ m, a m ∈ S) (hdense : S ⊆ closure (Set.range a)) :
    IsBracketingSeq S a := by
  refine ⟨ha_mem, fun c d hcd hsub ↦ ?_⟩
  have hc : c ∈ S := hsub (left_mem_Icc.mpr hcd)
  have hd : d ∈ S := hsub (right_mem_Icc.mpr hcd)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hS c hc
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hS d hd
  have hleft_mem : c - ε₁ / 2 ∈ S := by
    apply hball₁
    rw [Metric.mem_ball, Real.dist_eq]
    have : c - ε₁ / 2 - c = -(ε₁ / 2) := by ring
    rw [this, abs_neg, abs_of_pos (half_pos hε₁)]
    linarith
  have hright_mem : d + ε₂ / 2 ∈ S := by
    apply hball₂
    rw [Metric.mem_ball, Real.dist_eq]
    have : d + ε₂ / 2 - d = ε₂ / 2 := by ring
    rw [this, abs_of_pos (half_pos hε₂)]
    linarith
  have hleft_open : IsOpen (Ioo (c - ε₁) c) := isOpen_Ioo
  have hright_open : IsOpen (Ioo d (d + ε₂)) := isOpen_Ioo
  have hleft_in : c - ε₁ / 2 ∈ Ioo (c - ε₁) c := ⟨by linarith, by linarith⟩
  have hright_in : d + ε₂ / 2 ∈ Ioo d (d + ε₂) := ⟨by linarith, by linarith⟩
  obtain ⟨_, hm₁, m₁, rfl⟩ :=
    (mem_closure_iff.mp (hdense hleft_mem)) _ hleft_open hleft_in
  obtain ⟨_, hm₂, m₂, rfl⟩ :=
    (mem_closure_iff.mp (hdense hright_mem)) _ hright_open hright_in
  exact ⟨m₁, m₂, hm₁.2, hm₂.1⟩

/-- Every nonempty open subset `S ⊆ ℝ` admits a bracketing sequence consisting of rational
numbers. -/
theorem exists_rational_bracketingSeq {S : Set ℝ} (hS : IsOpen S) (hne : S.Nonempty) :
    ∃ a : ℕ → ℝ, IsBracketingSeq S a ∧ ∀ m, ∃ q : ℚ, a m = q := by
  set D : Set ℝ := Set.range ((↑) : ℚ → ℝ) ∩ S
  have hD_ne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hyS, hyQ⟩ := (mem_closure_iff.mp (Rat.denseRange_cast x)) S hS hx
    exact ⟨y, hyQ, hyS⟩
  have hD_cnt : D.Countable := (Set.countable_range _).mono Set.inter_subset_left
  obtain ⟨a, ha_range⟩ := hD_cnt.exists_eq_range hD_ne
  refine ⟨a, ?_, ?_⟩
  · refine isBracketingSeq_of_subset_closure hS ?_ ?_
    · intro m
      have hm : a m ∈ D := ha_range ▸ mem_range_self m
      exact hm.2
    · intro x hx
      rw [← ha_range, mem_closure_iff]
      intro U hU hxU
      obtain ⟨y, hyUS, hyQ⟩ :=
        (mem_closure_iff.mp (Rat.denseRange_cast x)) (U ∩ S) (hU.inter hS) ⟨hxU, hx⟩
      exact ⟨y, hyUS.1, hyQ, hyUS.2⟩
  · intro m
    have hm : a m ∈ D := ha_range ▸ mem_range_self m
    obtain ⟨q, hq⟩ := hm.1
    exact ⟨q, hq.symm⟩

/-- Every nonempty open subset `S ⊆ ℝ` admits a bracketing sequence. -/
theorem exists_bracketingSeq {S : Set ℝ} (hS : IsOpen S) (hne : S.Nonempty) :
    ∃ a : ℕ → ℝ, IsBracketingSeq S a :=
  let ⟨a, ha, _⟩ := exists_rational_bracketingSeq hS hne
  ⟨a, ha⟩

/-- Given a nonempty open interval `S` (i.e. open and order-connected) and `a < b` in `S`, there
exist `α < a` and `b < β` such that `Ioo α β ⊆ S`. -/
theorem exists_Ioo_subset_of_isOpen_ordConnected {S : Set ℝ} (hS : IsOpen S)
    (hord : S.OrdConnected) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ α β : ℝ, α < a ∧ b < β ∧ Ioo α β ⊆ S := by
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hS a ha
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hS b hb
  refine ⟨a - ε₁ / 2, b + ε₂ / 2, by linarith, by linarith, fun x hx ↦ ?_⟩
  have h1 : a - ε₁ / 2 ∈ S := by
    apply hball₁
    rw [Metric.mem_ball, Real.dist_eq]
    have : a - ε₁ / 2 - a = -(ε₁ / 2) := by ring
    rw [this, abs_neg, abs_of_pos (half_pos hε₁)]
    linarith
  have h2 : b + ε₂ / 2 ∈ S := by
    apply hball₂
    rw [Metric.mem_ball, Real.dist_eq]
    have : b + ε₂ / 2 - b = ε₂ / 2 := by ring
    rw [this, abs_of_pos (half_pos hε₂)]
    linarith
  exact hord.out h1 h2 ⟨hx.1.le, hx.2.le⟩

/-! ### Gaussian uniform strip decay -/

/-- Explicit uniform strip bound for the Gaussian `s ↦ exp(s^2)` on any bounded vertical strip
`verticalStripSet (Icc c d)`. -/
theorem exists_bound_pow_mul_norm_exp_sq (c d : ℝ) (N : ℕ) :
    ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * Complex.exp (s ^ 2)‖ ≤ M := by
  set R : ℝ := max |c| |d|
  have hR0 : 0 ≤ R := le_trans (abs_nonneg c) (le_max_left _ _)
  refine ⟨(1 + R) ^ N * Real.exp (R ^ 2) * (2 ^ N * (2 + (N.factorial : ℝ))), fun s hs ↦ ?_⟩
  have hre_abs : |s.re| ≤ R := by
    rw [abs_le]
    have h1 : -R ≤ c := by linarith [neg_abs_le c, le_max_left |c| |d|]
    have h2 : d ≤ R := le_trans (le_abs_self d) (le_max_right |c| |d|)
    exact ⟨h1.trans hs.1, hs.2.trans h2⟩
  have hs_norm : ‖s‖ ≤ (1 + R) * (1 + |s.im|) := by
    have htri : ‖s‖ ≤ |s.re| + |s.im| := by
      have hdecomp : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
      calc ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * Complex.I‖ := by rw [← hdecomp]
        _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |s.re| + |s.im| := by simp
    nlinarith [abs_nonneg s.im]
  have hexp_norm : ‖Complex.exp (s ^ 2)‖ = Real.exp (s.re ^ 2) * Real.exp (-(s.im ^ 2)) := by
    rw [Complex.norm_exp, sq, Complex.mul_re, ← sq, ← sq, sub_eq_add_neg, Real.exp_add]
  have hexp_re : Real.exp (s.re ^ 2) ≤ Real.exp (R ^ 2) := by
    apply Real.exp_le_exp.mpr
    rw [← sq_abs s.re]
    exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
  have him_pow : (1 + |s.im|) ^ N * Real.exp (-(s.im ^ 2)) ≤ 2 ^ N * (2 + (N.factorial : ℝ)) := by
    have hmax : 1 + |s.im| ≤ 2 * max 1 |s.im| := by
      rcases le_total 1 |s.im| with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    have hpow_max : (1 + |s.im|) ^ N ≤ 2 ^ N * (1 + |s.im| ^ N) := by
      calc (1 + |s.im|) ^ N
          ≤ (2 * max 1 |s.im|) ^ N := pow_le_pow_left₀ (by positivity) hmax N
        _ = 2 ^ N * (max 1 |s.im|) ^ N := mul_pow _ _ _
        _ ≤ 2 ^ N * (1 + |s.im| ^ N) := by
            gcongr
            rcases le_total 1 |s.im| with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg s.im) N]
            · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg s.im) N]
    have hsq_dom : |s.im| ^ N ≤ 1 + (s.im ^ 2) ^ N := by
      rcases le_total |s.im| 1 with h | h
      · have : |s.im| ^ N ≤ 1 := pow_le_one₀ (abs_nonneg _) h
        linarith [pow_nonneg (sq_nonneg s.im) N]
      · have h2 : |s.im| ^ N ≤ |s.im| ^ (2 * N) :=
          pow_le_pow_right₀ h (by omega)
        rw [pow_mul, sq_abs] at h2
        linarith
    have hfact : (s.im ^ 2) ^ N ≤ (N.factorial : ℝ) * Real.exp (s.im ^ 2) := by
      have h := Real.pow_div_factorial_le_exp (s.im ^ 2) (sq_nonneg s.im) N
      have hpos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
      exact (div_le_iff₀ hpos).mp h |>.trans_eq (mul_comm _ _)
    have hone : (1 : ℝ) ≤ Real.exp (s.im ^ 2) := Real.one_le_exp (sq_nonneg s.im)
    have hcomb : (1 + |s.im|) ^ N ≤ 2 ^ N * (2 + (N.factorial : ℝ)) * Real.exp (s.im ^ 2) := by
      calc (1 + |s.im|) ^ N
          ≤ 2 ^ N * (1 + |s.im| ^ N) := hpow_max
        _ ≤ 2 ^ N * (2 + (s.im ^ 2) ^ N) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ 2 ^ N * (2 * Real.exp (s.im ^ 2) + (N.factorial : ℝ) * Real.exp (s.im ^ 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 ^ N * (2 + (N.factorial : ℝ)) * Real.exp (s.im ^ 2) := by ring
    calc (1 + |s.im|) ^ N * Real.exp (-(s.im ^ 2))
        ≤ (2 ^ N * (2 + (N.factorial : ℝ)) * Real.exp (s.im ^ 2)) * Real.exp (-(s.im ^ 2)) :=
          mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
      _ = 2 ^ N * (2 + (N.factorial : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  calc ‖s ^ N * Complex.exp (s ^ 2)‖
      = ‖s‖ ^ N * (Real.exp (s.re ^ 2) * Real.exp (-(s.im ^ 2))) := by
        rw [norm_mul, norm_pow, hexp_norm]
    _ ≤ ((1 + R) * (1 + |s.im|)) ^ N * (Real.exp (R ^ 2) * Real.exp (-(s.im ^ 2))) := by
        have h1 : ‖s‖ ^ N ≤ ((1 + R) * (1 + |s.im|)) ^ N :=
          pow_le_pow_left₀ (norm_nonneg _) hs_norm N
        have h2 : Real.exp (s.re ^ 2) * Real.exp (-(s.im ^ 2)) ≤
            Real.exp (R ^ 2) * Real.exp (-(s.im ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp_re (Real.exp_pos _).le
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (1 + R) ^ N * Real.exp (R ^ 2) * ((1 + |s.im|) ^ N * Real.exp (-(s.im ^ 2))) := by
        rw [mul_pow]; ring
    _ ≤ (1 + R) ^ N * Real.exp (R ^ 2) * (2 ^ N * (2 + (N.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left him_pow (by positivity)

end Complex
