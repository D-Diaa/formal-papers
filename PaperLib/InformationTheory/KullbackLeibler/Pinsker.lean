/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Pinsker's Inequality and Bounded-Observable Concentration

This module develops Pinsker's inequality in extended total-variation distance
(`MeasureTheory.etvDist`), bounded-observable expectation bounds on `[0, 1]` and general closed
intervals `[a, b]` derived from Hoeffding's sub-Gaussian moment-generating-function bound and the
Donsker–Varadhan variational formula, and a concrete two-point counterexample on `ℝ` demonstrating
sharpness of the factor `2` in the `[0, 2]`-normalized extended total-variation Pinsker bound.

All results are proved under standard Lean axioms.

## Main results

* `PaperLib.InformationTheory.KullbackLeibler.pinsker_etvDist_le`: extended total-variation
  Pinsker inequality `etvDist μ ν ≤ (2 * klDiv ν μ) ^ ((2 : ℝ)⁻¹)` for probability measures
  `μ` and `ν`.
* `PaperLib.InformationTheory.KullbackLeibler.pinsker_integral_unitInterval_le`:
  expectation concentration bound
  `|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ Real.sqrt ((klDiv ν μ).toReal / 2)` for `[0, 1]`-valued
  measurable observables.
* `PaperLib.InformationTheory.KullbackLeibler.pinsker_integral_Icc_le`: expectation concentration
  bound `|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (b - a) * Real.sqrt ((klDiv ν μ).toReal / 2)` for
  `[a, b]`-valued measurable observables.
* `PaperLib.InformationTheory.KullbackLeibler.pinsker_norm_factor_counterexample`:
  concrete two-point witness on `ℝ` showing
  `Real.sqrt ((klDiv ν μ).toReal / 2) < (etvDist μ ν).toReal`.

## References

* S. Kullback, "A lower bound for discrimination information in terms of variation",
  *IEEE Transactions on Information Theory* **13** (1967), no. 1, 126–127,
  `doi:10.1109/tit.1967.1053968`.
* M. D. Donsker and S. R. S. Varadhan, "Asymptotic evaluation of certain Markov process
  expectations for large time, II", *Communications on Pure and Applied Mathematics* **28** (1975),
  279–301, `doi:10.1002/cpa.3160280206`.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, `ISBN 978-0-471-24195-9`, `doi:10.1002/047174882x`.
* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer, 2008,
  `doi:10.1007/b13794`.

## Tags

Pinsker inequality, Kullback-Leibler divergence, total variation, Donsker-Varadhan, Hoeffding lemma
-/

public section

open MeasureTheory ProbabilityTheory Real Set _root_.InformationTheory
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory.KullbackLeibler

section Pinsker

variable {α : Type*} [MeasurableSpace α]

/-- **Pinsker's inequality** in extended total-variation distance: for any probability measures
`μ` and `ν` on a measurable space `α`, `etvDist μ ν ≤ (2 * klDiv ν μ) ^ ((2 : ℝ)⁻¹)`. -/
theorem pinsker_etvDist_le (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    etvDist μ ν ≤ (2 * klDiv ν μ) ^ ((2 : ℝ)⁻¹) := by
  have hsq : etvDist μ ν ^ (2 : ℝ) ≤ 2 * klDiv ν μ := by
    rw [etvDist_comm, ENNReal.rpow_two]
    exact TauCeti.etvDist_sq_le_two_mul_klDiv (μ := ν) (ν := μ)
  have hrpow := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one] at hrpow

/-- **Bounded-observable Pinsker inequality on `[0, 1]`**: for probability measures `μ` and `ν`
with `klDiv ν μ ≠ ∞` and any measurable `f : α → ℝ` taking values in `[0, 1]`,
`|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ Real.sqrt ((klDiv ν μ).toReal / 2)`. -/
theorem pinsker_integral_unitInterval_le (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (hkl : klDiv ν μ ≠ (∞ : ℝ≥0∞)) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ Real.sqrt ((klDiv ν μ).toReal / 2) := by
  have hIcc : ∀ x, f x ∈ Icc (0 : ℝ) 1 := fun x ↦ ⟨hf0 x, hf1 x⟩
  have hfν : Integrable f ν :=
    Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all ν hIcc)
  let g : α → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
  let Δ : ℝ := ∫ x, f x ∂ν - ∫ x, f x ∂μ
  have hgν : Integrable g ν := hfν.sub (integrable_const _)
  have hint_g : ∫ x, g x ∂ν = Δ := by
    rw [integral_sub hfν (integrable_const _)]
    simp [Δ]
  have hsub : HasSubgaussianMGF g ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ :=
    ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hf.aemeasurable (ae_of_all μ hIcc)
  have hdv (t : ℝ) : t * Δ - t ^ 2 / 8 ≤ (klDiv ν μ).toReal := by
    have htg : Integrable (fun x ↦ t * g x) ν := hgν.const_mul t
    have hexp : Integrable (fun x ↦ Real.exp (t * g x)) μ := hsub.integrable_exp_mul t
    have hbound := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
      (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ν) (ν := μ) htg hexp)
    have hcgf : Real.log (∫ x, Real.exp (t * g x) ∂μ) ≤
        ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) * t ^ 2 / 2 :=
      hsub.cgf_le t
    have hcoef : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2 = t ^ 2 / 8 := by
      simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      ring
    have hint_tg : ∫ x, t * g x ∂ν = t * Δ := by
      rw [integral_const_mul, hint_g]
    linarith
  have hsq : Δ ^ 2 ≤ (klDiv ν μ).toReal / 2 := by
    have h4 := hdv (4 * Δ)
    linarith
  calc
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| = |Δ| := abs_sub_comm _ _
    _ = Real.sqrt (Δ ^ 2) := (Real.sqrt_sq_eq_abs Δ).symm
    _ ≤ Real.sqrt ((klDiv ν μ).toReal / 2) := Real.sqrt_le_sqrt hsq

/-- **Bounded-observable Pinsker inequality on `[a, b]`**: for probability measures `μ` and `ν`
with `klDiv ν μ ≠ ∞` and any measurable `f : α → ℝ` satisfying `a ≤ f x ≤ b` for all `x`,
`|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (b - a) * Real.sqrt ((klDiv ν μ).toReal / 2)`. -/
theorem pinsker_integral_Icc_le (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Measurable f) {a b : ℝ}
    (hfa : ∀ x, a ≤ f x) (hfb : ∀ x, f x ≤ b) (hkl : klDiv ν μ ≠ (∞ : ℝ≥0∞)) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (b - a) * Real.sqrt ((klDiv ν μ).toReal / 2) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hab : a ≤ b := (hfa x₀).trans (hfb x₀)
  rcases hab.eq_or_lt with rfl | hlt
  · have hfeq : f = fun _ ↦ a := funext fun x ↦ le_antisymm (hfb x) (hfa x)
    simp [hfeq]
  · have hcpos : 0 < b - a := sub_pos.mpr hlt
    let g : α → ℝ := fun x ↦ (f x - a) / (b - a)
    have hg_meas : Measurable g := (hf.sub_const a).div_const (b - a)
    have hg0 : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (sub_nonneg.mpr (hfa x)) hcpos.le
    have hg1 : ∀ x, g x ≤ 1 := fun x ↦
      (div_le_one hcpos).mpr (sub_le_sub_right (hfb x) a)
    have hunit := pinsker_integral_unitInterval_le μ ν hg_meas hg0 hg1 hkl
    have hfμ : Integrable f μ :=
      Integrable.of_mem_Icc a b hf.aemeasurable (ae_of_all μ fun x ↦ ⟨hfa x, hfb x⟩)
    have hfν : Integrable f ν :=
      Integrable.of_mem_Icc a b hf.aemeasurable (ae_of_all ν fun x ↦ ⟨hfa x, hfb x⟩)
    have hint_eq (P : Measure α) [IsProbabilityMeasure P] (hfP : Integrable f P) :
        ∫ x, g x ∂P = (∫ x, f x ∂P - a) / (b - a) := by
      simp only [g]
      rw [integral_div, integral_sub hfP (integrable_const a), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [hint_eq μ hfμ, hint_eq ν hfν] at hunit
    have hdiff : (∫ x, f x ∂μ - a) / (b - a) - (∫ x, f x ∂ν - a) / (b - a) =
        (∫ x, f x ∂μ - ∫ x, f x ∂ν) / (b - a) := by ring
    rw [hdiff, abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos, mul_comm] at hunit
    exact hunit

end Pinsker

section Counterexample

private lemma probMeasure_twoDirac {p q : ℝ≥0} (hpq : p + q = 1) (x y : ℝ) :
    IsProbabilityMeasure ((p : ℝ≥0∞) • Measure.dirac x + (q : ℝ≥0∞) • Measure.dirac y) :=
  ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.coe_add, hpq, ENNReal.coe_one]⟩

/-- **Sharpness of the `2` normalization factor in `etvDist` Pinsker**: on `ℝ`, the two-point
measures `μ = (3/4) δ_0 + (1/4) δ_1` and `ν = (1/2) δ_0 + (1/2) δ_1` satisfy `klDiv ν μ ≠ ∞`
and `Real.sqrt ((klDiv ν μ).toReal / 2) < (etvDist μ ν).toReal`. -/
theorem pinsker_norm_factor_counterexample :
    ∃ (μ ν : Measure ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      klDiv ν μ ≠ (∞ : ℝ≥0∞) ∧ Real.sqrt ((klDiv ν μ).toReal / 2) < (etvDist μ ν).toReal := by
  let μ : Measure ℝ :=
    ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1
  let ν : Measure ℝ :=
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1
  have hμprob : IsProbabilityMeasure μ := probMeasure_twoDirac (by norm_num) 0 1
  have hνprob : IsProbabilityMeasure ν := probMeasure_twoDirac (by norm_num) 0 1
  let r : ℝ → ℝ≥0∞ := fun x ↦ if x = 0 then ((2 / 3 : ℝ≥0) : ℝ≥0∞) else ((2 : ℝ≥0) : ℝ≥0∞)
  have hr_meas : Measurable r :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hr0 : r 0 = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by simp [r]
  have hr1 : r 1 = ((2 : ℝ≥0) : ℝ≥0∞) := by simp [r]
  have hm0 : ((3 / 4 : ℝ≥0) : ℝ≥0∞) * r 0 = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [hr0, ← ENNReal.coe_mul]
    congr 1
    ext
    norm_num
  have hm1 : ((1 / 4 : ℝ≥0) : ℝ≥0∞) * r 1 = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [hr1, ← ENNReal.coe_mul]
    congr 1
    ext
    norm_num
  have hwith : μ.withDensity r = ν := by
    ext s hs
    rw [withDensity_apply r hs, ← lintegral_indicator hs]
    have hsum : ∫⁻ x, s.indicator r x ∂μ =
        ((3 / 4 : ℝ≥0) : ℝ≥0∞) * s.indicator r 0 +
          ((1 / 4 : ℝ≥0) : ℝ≥0∞) * s.indicator r 1 := by
      simp [μ, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac' _ (hr_meas.indicator hs)]
    rw [hsum]
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : ℝ) ∈ s <;> by_cases h1 : (1 : ℝ) ∈ s
    · simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h1, Pi.one_apply, hm0, hm1,
        mul_one]
    · simp only [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, Pi.one_apply, hm0,
        mul_one, mul_zero]
    · simp only [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, Pi.one_apply, hm1,
        mul_one, mul_zero]
    · simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, mul_zero]
  have hνμ : ν ≪ μ := by
    rw [← hwith]
    exact withDensity_absolutelyContinuous μ r
  have hrn : ν.rnDeriv μ =ᵐ[μ] r := by
    rw [← hwith]
    exact Measure.rnDeriv_withDensity μ hr_meas
  have hrn_ν : ν.rnDeriv μ =ᵐ[ν] r := hνμ.ae_eq hrn
  have hllr_eq : llr ν μ =ᵐ[ν] fun x ↦ Real.log ((r x).toReal) := by
    filter_upwards [hrn_ν] with x hx
    simp only [llr_def, hx]
  have hr0_real : (r 0).toReal = 2 / 3 := by
    rw [hr0, ENNReal.coe_toReal]
    norm_num
  have hr1_real : (r 1).toReal = 2 := by
    rw [hr1, ENNReal.coe_toReal]
    norm_num
  have hlogr_int : Integrable (fun x ↦ Real.log ((r x).toReal)) ν := by
    refine Integrable.of_mem_Icc (Real.log (2 / 3)) (Real.log 2)
      (hr_meas.ennreal_toReal.log.aemeasurable) (ae_of_all ν fun x ↦ ?_)
    by_cases hx : x = 0
    · rw [hx, hr0_real]
      exact ⟨le_rfl, Real.log_le_log (by norm_num) (by norm_num)⟩
    · have hrx : (r x).toReal = 2 := by
        simp [r, hx]
      rw [hrx]
      exact ⟨Real.log_le_log (by norm_num) (by norm_num), le_rfl⟩
  have hllr_int : Integrable (llr ν μ) ν := hlogr_int.congr hllr_eq.symm
  have hkl_ne_top : klDiv ν μ ≠ ∞ := klDiv_ne_top hνμ hllr_int
  have hkl_real : (klDiv ν μ).toReal = (1 / 2 : ℝ) * Real.log (4 / 3) := by
    rw [toReal_klDiv_of_measure_eq hνμ (by simp), integral_congr_ae hllr_eq]
    obtain ⟨h0_int, h1_int⟩ := integrable_add_measure.mp hlogr_int
    dsimp only [ν]
    rw [integral_add_measure h0_int h1_int, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, hr0_real, hr1_real]
    have hlog_eq : Real.log (2 / 3) + Real.log 2 = Real.log (4 / 3) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    simp only [smul_eq_mul, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith [hlog_eq]
  have hsqrt_lt : Real.sqrt ((klDiv ν μ).toReal / 2) < 1 / 2 := by
    rw [hkl_real]
    have hlog_le : Real.log (4 / 3) ≤ 1 / 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have hdiv_lt : ((1 / 2 : ℝ) * Real.log (4 / 3)) / 2 < (1 / 2 : ℝ) ^ 2 := by linarith
    calc
      Real.sqrt (((1 / 2 : ℝ) * Real.log (4 / 3)) / 2) < Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hdiv_lt
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hetv_ge : (1 / 2 : ℝ) ≤ (etvDist μ ν).toReal := by
    have htv_event : μ {0} ≤ ν {0} + etvDist μ ν / 2 := by
      refine (etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp ?_ {0}
        (measurableSet_singleton 0)
      rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]
    have hdiv_ne : etvDist μ ν / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top μ ν) (by norm_num)
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν {0}, hdiv_ne⟩)
      htv_event
    rw [ENNReal.toReal_add (measure_ne_top ν {0}) hdiv_ne, ENNReal.toReal_div,
      ENNReal.toReal_ofNat] at hr
    have hμ0 : μ.real {0} = 3 / 4 := by simp [μ, Measure.real]
    have hν0 : ν.real {0} = 1 / 2 := by simp [ν, Measure.real]
    change μ.real {0} ≤ ν.real {0} + (etvDist μ ν).toReal / 2 at hr
    linarith [hμ0, hν0]
  exact ⟨μ, ν, hμprob, hνprob, hkl_ne_top, hsqrt_lt.trans_le hetv_ge⟩

end Counterexample

end PaperLib.InformationTheory.KullbackLeibler
