/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Finite-Sample Hoeffding Inequalities and Maximal Sub-Gaussian Bounds

This module develops finite-sample concentration inequalities for bounded independent random
variables, single-variable bounded-oscillation Hoeffding tail bounds, and maximal expectation
bounds for finite families of sub-Gaussian random variables, proved under standard Lean axioms on
top of Mathlib's `ProbabilityTheory.HasSubgaussianMGF` and
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`.

## Main results

- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_lemma_mgf`: Hoeffding's lemma in MGF form.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_lemma_cgf`: Hoeffding's lemma in CGF form.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_sum_ge`: upper-tail Hoeffding bound for sums of
  independent bounded random variables with heterogeneous ranges.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_sum_le`: lower-tail Hoeffding bound for sums.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_abs_sum_ge`: two-sided Hoeffding bound for sums.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_avg_abs_ge`: two-sided Hoeffding bound for sample
  averages with heterogeneous ranges.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_avg_abs_ge_const`: two-sided Hoeffding bound for
  sample averages with a common range `[a, b]`.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_sum_confidence_le`: one-sided
  confidence-delta inversion form for sums.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_abs_sum_confidence_le`: two-sided
  confidence-delta inversion form for sums.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_avg_abs_confidence_le`: two-sided
  confidence-delta inversion form for sample averages with heterogeneous ranges.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_avg_abs_confidence_le_const`: two-sided
  confidence-delta inversion form for sample averages with a common range `[a, b]`.
- `PaperLib.ProbabilityTheory.FiniteConc.subgaussian_max_exp_le`: maximal expectation bound for a
  nonempty finite family of sub-Gaussian random variables without independence assumptions.
- `PaperLib.ProbabilityTheory.FiniteConc.subgaussian_fin_max_exp_le`: `Fin M` specialization of the
  maximal sub-Gaussian expectation bound.
- `PaperLib.ProbabilityTheory.FiniteConc.subgaussian_max_abs_exp_le`: two-sided maximal absolute
  value expectation bound for a nonempty finite family of sub-Gaussian random variables.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_single_var_le`: lower-tail Hoeffding bound for a
  single bounded observable.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_single_var_ge`: upper-tail Hoeffding bound for a
  single bounded observable.
- `PaperLib.ProbabilityTheory.FiniteConc.hoeffding_single_var_abs_ge`: two-sided Hoeffding bound for
  a single bounded observable.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables* (1963), Journal of
  the American Statistical Association 58(301), 13–30, Sections 2–4,
  doi:10.1080/01621459.1963.10500830.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence* (2013), Oxford University Press, Ch. 2, §§2.2–2.6, ISBN 978-0-19-953525-5.
* [R. Vershynin, *High-dimensional probability: An introduction with applications in data
  science*][vershynin2018high] (2018), Cambridge Series in Statistical and Probabilistic Mathematics
  47, §§2.5–2.6, ISBN 9781108415194.

## Tags

Hoeffding inequality, concentration inequality, sub-Gaussian, finite sample, maximal inequality
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory.FiniteConc

/-! ### Private Algebraic and Measure-Theoretic Helpers -/

private lemma coe_nnnorm_half_sq (a b : ℝ) :
    ((((‖b - a‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) = (b - a) ^ 2 / 4 := by
  push_cast
  rw [Real.norm_eq_abs, div_pow, sq_abs]
  norm_num

private lemma neg_sq_div_two_coe_nnnorm_half_sq (m M ε : ℝ) (hosc : 0 < M - m) :
    -ε ^ 2 / (2 * ((((‖M - m‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ))) = -2 * ε ^ 2 / (M - m) ^ 2 := by
  rw [coe_nnnorm_half_sq]
  have hne : M - m ≠ 0 := hosc.ne'
  field_simp [hne]
  ring

private lemma ae_sum_centered_eq_zero_of_sum_sq_eq_zero {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι}
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (hV : ∑ i ∈ s, (b i - a i) ^ 2 = 0) :
    ∀ᵐ ω ∂μ, ∑ i ∈ s, (X i ω - μ[X i]) = 0 := by
  have hzero : ∀ i ∈ s, (b i - a i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (b i - a i))).mp hV
  have hae : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω - μ[X i] = 0 := by
    intro i hi
    have hba : b i - a i = 0 := sq_eq_zero_iff.mp (hzero i hi)
    have hsubG := hasSubgaussianMGF_of_mem_Icc (h_meas i hi) (h_mem i hi)
    have hc0 : ((‖b i - a i‖₊ / 2 : ℝ≥0) ^ 2) = 0 := by simp [hba]
    rw [hc0] at hsubG
    exact hsubG.ae_eq_zero_of_hasSubgaussianMGF_zero
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr hae] with ω hω
  exact Finset.sum_eq_zero fun i hi ↦ hω i hi

private lemma confidence_le_of_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {V c δ : ℝ}
    (hY_meas : AEMeasurable Y μ) (hV_nonneg : 0 ≤ V) (hc : 1 ≤ c)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hzero : V = 0 → ∀ᵐ ω ∂μ, Y ω = 0)
    (htail : ∀ t, 0 ≤ t → μ.real {ω | t ≤ Y ω} ≤ c * Real.exp (-2 * t ^ 2 / V)) :
    1 - δ ≤ μ.real {ω | Y ω ≤ √(V * Real.log (c / δ) / 2)} := by
  set ε : ℝ := √(V * Real.log (c / δ) / 2)
  -- Step 1: Express the complement probability via null-measurability.
  have hA_null : NullMeasurableSet {ω | Y ω ≤ ε} μ :=
    hY_meas.nullMeasurableSet_preimage measurableSet_Iic
  have hcompl : μ.real {ω | Y ω ≤ ε}ᶜ = 1 - μ.real {ω | Y ω ≤ ε} := by
    rw [measureReal_compl₀ hA_null, probReal_univ]
  -- Step 2: Handle the degenerate zero-variance case `V = 0`.
  by_cases hV : V = 0
  · have hae := hzero hV
    have hε0 : ε = 0 := by simp [ε, hV]
    have hnull : μ {ω | Y ω ≤ ε}ᶜ = 0 := by
      rw [ae_iff] at hae
      refine measure_mono_null (fun ω hω ↦ ?_) hae
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hε0] at hω
      exact hω.ne'
    have hreal0 : μ.real {ω | Y ω ≤ ε}ᶜ = 0 := by simp [Measure.real, hnull]
    linarith
  -- Step 3: For `V > 0`, invert the exponential tail bound at threshold `ε`.
  · have hc_pos : 0 < c := zero_lt_one.trans_le hc
    have hcδ : 1 ≤ c / δ := (one_le_div hδ).mpr (hδ1.trans hc)
    have hlog_nonneg : 0 ≤ Real.log (c / δ) := Real.log_nonneg hcδ
    have hε_sq : ε ^ 2 = V * Real.log (c / δ) / 2 := Real.sq_sqrt (by positivity)
    have hsub : {ω | Y ω ≤ ε}ᶜ ⊆ {ω | ε ≤ Y ω} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      exact hω.le
    have hbound : μ.real {ω | Y ω ≤ ε}ᶜ ≤ c * Real.exp (-2 * ε ^ 2 / V) :=
      (measureReal_mono hsub).trans (htail ε (Real.sqrt_nonneg _))
    have hexp_eq : c * Real.exp (-2 * ε ^ 2 / V) = δ := by
      rw [hε_sq]
      have hfrac : -2 * (V * Real.log (c / δ) / 2) / V = Real.log (δ / c) := by
        have h1 : -2 * (V * Real.log (c / δ) / 2) / V = -Real.log (c / δ) := by
          field_simp [hV]
        rw [h1, ← Real.log_inv, inv_div]
      rw [hfrac, Real.exp_log (by positivity)]
      field_simp [hc_pos.ne']
    rw [hexp_eq] at hbound
    linarith

/-! ### 1. Hoeffding's Lemma -/

/-- **Hoeffding's lemma (MGF form).** For a random variable `X` taking values in `[a, b]` almost
surely under a probability measure `μ`, the moment generating function of `X - μ[X]` satisfies
`mgf (X - μ[X]) μ lam ≤ exp (lam ^ 2 * (b - a) ^ 2 / 8)` for every `lam : ℝ`. -/
theorem hoeffding_lemma_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ}
    (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (lam : ℝ) :
    mgf (fun ω ↦ X ω - μ[X]) μ lam ≤ Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := by
  have h := (hasSubgaussianMGF_of_mem_Icc hm hb).mgf_le lam
  rw [coe_nnnorm_half_sq] at h
  have hring : (b - a) ^ 2 / 4 * lam ^ 2 / 2 = lam ^ 2 * (b - a) ^ 2 / 8 := by ring
  rwa [hring] at h

/-- **Hoeffding's lemma (CGF form).** For a random variable `X` taking values in `[a, b]` almost
surely under a probability measure `μ`, the cumulant generating function of `X - μ[X]` satisfies
`cgf (X - μ[X]) μ lam ≤ lam ^ 2 * (b - a) ^ 2 / 8` for every `lam : ℝ`. -/
theorem hoeffding_lemma_cgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ}
    (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (lam : ℝ) :
    cgf (fun ω ↦ X ω - μ[X]) μ lam ≤ lam ^ 2 * (b - a) ^ 2 / 8 := by
  have h := (hasSubgaussianMGF_of_mem_Icc hm hb).cgf_le lam
  rw [coe_nnnorm_half_sq] at h
  have hring : (b - a) ^ 2 / 4 * lam ^ 2 / 2 = lam ^ 2 * (b - a) ^ 2 / 8 := by ring
  rwa [hring] at h

/-! ### 2. Heterogeneous Finite-Sum Hoeffding Bounds -/

/-- **Upper-tail Hoeffding inequality for sums.** For mutually independent random variables `X i`
bounded almost surely in `[a i, b i]` for `i ∈ s`, and any `t ≥ 0`,
`μ.real {ω | t ≤ ∑ i ∈ s, (X i ω - μ[X i])} ≤ exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)`. -/
theorem hoeffding_sum_ge {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {t : ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, (X i ω - μ[X i])} ≤
      Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have h_indep' := h_indep.comp (fun i x ↦ x - μ[X i]) (fun i ↦ measurable_id.sub_const (μ[X i]))
  have h_subG : ∀ i ∈ s,
      HasSubgaussianMGF (fun ω ↦ X i ω - μ[X i]) ((‖b i - a i‖₊ / 2) ^ 2) μ :=
    fun i hi ↦ hasSubgaussianMGF_of_mem_Icc (h_meas i hi) (h_mem i hi)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep' h_subG ht
  have hsum : (2 : ℝ) * ∑ i ∈ s, (((‖b i - a i‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) =
      (∑ i ∈ s, (b i - a i) ^ 2) / 2 := by
    calc (2 : ℝ) * ∑ i ∈ s, (((‖b i - a i‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)
        = (2 : ℝ) * ∑ i ∈ s, (b i - a i) ^ 2 / 4 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ coe_nnnorm_half_sq (a i) (b i)
      _ = (∑ i ∈ s, (b i - a i) ^ 2) / 2 := by rw [← Finset.sum_div]; ring
  have hexp : -t ^ 2 / (2 * ∑ i ∈ s, (((‖b i - a i‖₊ / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) =
      -2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2 := by
    rw [hsum]
    by_cases hV : ∑ i ∈ s, (b i - a i) ^ 2 = 0
    · simp [hV]
    · field_simp [hV]
  rw [NNReal.coe_sum, hexp] at h
  exact h

/-- **Lower-tail Hoeffding inequality for sums.** Under the hypotheses of `hoeffding_sum_ge`,
`μ.real {ω | ∑ i ∈ s, (X i ω - μ[X i]) ≤ -t} ≤ exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)`. -/
theorem hoeffding_sum_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {t : ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    μ.real {ω | ∑ i ∈ s, (X i ω - μ[X i]) ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have h_indep_neg := h_indep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have h_meas_neg : ∀ i ∈ s, AEMeasurable (fun ω ↦ -X i ω) μ := fun i hi ↦ (h_meas i hi).neg
  have h_mem_neg : ∀ i ∈ s, ∀ᵐ ω ∂μ, -X i ω ∈ Set.Icc (-b i) (-a i) := by
    intro i hi
    filter_upwards [h_mem i hi] with ω hω
    exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have h := hoeffding_sum_ge (X := fun i ω ↦ -X i ω) h_indep_neg h_meas_neg h_mem_neg ht
  have hset : {ω | t ≤ ∑ i ∈ s, (-X i ω - μ[fun ω ↦ -X i ω])} =
      {ω | ∑ i ∈ s, (X i ω - μ[X i]) ≤ -t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, integral_neg]
    have hsum_eq : ∑ i ∈ s, (-X i ω - -μ[X i]) = -(∑ i ∈ s, (X i ω - μ[X i])) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
    constructor <;> intro hle <;> linarith
  have hden : ∑ i ∈ s, (-a i - -b i) ^ 2 = ∑ i ∈ s, (b i - a i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hset, hden] at h
  exact h

/-- **Two-sided Hoeffding inequality for sums.** Under the hypotheses of `hoeffding_sum_ge`,
`μ.real {ω | t ≤ |∑ i ∈ s, (X i ω - μ[X i])|} ≤ 2 * exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)`.
-/
theorem hoeffding_abs_sum_ge {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {t : ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, (X i ω - μ[X i])|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have hsub : {ω | t ≤ |∑ i ∈ s, (X i ω - μ[X i])|} ⊆
      {ω | t ≤ ∑ i ∈ s, (X i ω - μ[X i])} ∪ {ω | ∑ i ∈ s, (X i ω - μ[X i]) ≤ -t} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have h1 := hoeffding_sum_ge h_indep h_meas h_mem ht
  have h2 := hoeffding_sum_le h_indep h_meas h_mem ht
  calc μ.real {ω | t ≤ |∑ i ∈ s, (X i ω - μ[X i])|}
      ≤ μ.real ({ω | t ≤ ∑ i ∈ s, (X i ω - μ[X i])} ∪
          {ω | ∑ i ∈ s, (X i ω - μ[X i]) ≤ -t}) := measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ ∑ i ∈ s, (X i ω - μ[X i])} +
          μ.real {ω | ∑ i ∈ s, (X i ω - μ[X i]) ≤ -t} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) +
          Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := add_le_add h1 h2
    _ = 2 * Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by ring

/-! ### 3. Sample-Average Hoeffding Bounds -/

/-- **Two-sided Hoeffding inequality for sample averages (heterogeneous ranges).** For a nonempty
finite sample `s` of mutually independent random variables bounded almost surely in `[a i, b i]`,
and any `t ≥ 0`, the sample average deviates from its expectation by at least `t` with probability
at most `2 * exp (-2 * (s.card : ℝ) ^ 2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2)`. -/
theorem hoeffding_avg_abs_ge {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {t : ℝ}
    (hs : s.Nonempty) (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ i ∈ s, X i ω) / (s.card : ℝ) - (∑ i ∈ s, μ[X i]) / (s.card : ℝ)|} ≤
      2 * Real.exp (-2 * (s.card : ℝ) ^ 2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hset :
      {ω | t ≤ |(∑ i ∈ s, X i ω) / (s.card : ℝ) - (∑ i ∈ s, μ[X i]) / (s.card : ℝ)|} =
        {ω | (s.card : ℝ) * t ≤ |∑ i ∈ s, (X i ω - μ[X i])|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos,
      mul_comm]
  rw [hset]
  have h := hoeffding_abs_sum_ge h_indep h_meas h_mem (mul_nonneg hn_pos.le ht)
  have hring : -2 * ((s.card : ℝ) * t) ^ 2 = -2 * (s.card : ℝ) ^ 2 * t ^ 2 := by ring
  rwa [hring] at h

/-- **Two-sided Hoeffding inequality for sample averages (common range).** Specialization of
`hoeffding_avg_abs_ge` when every variable takes values in the same interval `[a, b]`. -/
theorem hoeffding_avg_abs_ge_const {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ℝ} {s : Finset ι} {t : ℝ}
    (hs : s.Nonempty) (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ i ∈ s, X i ω) / (s.card : ℝ) - (∑ i ∈ s, μ[X i]) / (s.card : ℝ)|} ≤
      2 * Real.exp (-2 * (s.card : ℝ) * t ^ 2 / (b - a) ^ 2) := by
  have hn_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have h := hoeffding_avg_abs_ge (a := fun _ ↦ a) (b := fun _ ↦ b) hs h_indep h_meas h_mem ht
  have hden : ∑ _i ∈ s, (b - a) ^ 2 = (s.card : ℝ) * (b - a) ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hden] at h
  have hexp : -2 * (s.card : ℝ) ^ 2 * t ^ 2 / ((s.card : ℝ) * (b - a) ^ 2) =
      -2 * (s.card : ℝ) * t ^ 2 / (b - a) ^ 2 := by
    by_cases hba : (b - a) ^ 2 = 0
    · simp [hba]
    · field_simp [hn_ne, hba]
  rw [hexp] at h
  exact h

/-! ### 4. Confidence-Delta Inversion Forms -/

/-- **One-sided confidence bound for sums.** For `0 < δ ≤ 1`, with probability at least `1 - δ`,
`∑ i ∈ s, (X i ω - μ[X i]) ≤ √((∑ i ∈ s, (b i - a i) ^ 2) * Real.log (1 / δ) / 2)`. -/
theorem hoeffding_sum_confidence_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {δ : ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ∑ i ∈ s, (X i ω - μ[X i]) ≤
      √((∑ i ∈ s, (b i - a i) ^ 2) * Real.log (1 / δ) / 2)} := by
  refine confidence_le_of_tail_bound (Y := fun ω ↦ ∑ i ∈ s, (X i ω - μ[X i]))
    (Finset.aemeasurable_fun_sum s fun i hi ↦ (h_meas i hi).sub_const _)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i - a i)) le_rfl hδ hδ1
    (fun hV ↦ ae_sum_centered_eq_zero_of_sum_sq_eq_zero h_meas h_mem hV)
    fun t ht ↦ ?_
  simpa only [one_mul] using hoeffding_sum_ge h_indep h_meas h_mem ht

/-- **Two-sided confidence bound for sums.** For `0 < δ ≤ 1`, with probability at least `1 - δ`,
`|∑ i ∈ s, (X i ω - μ[X i])| ≤ √((∑ i ∈ s, (b i - a i) ^ 2) * Real.log (2 / δ) / 2)`. -/
theorem hoeffding_abs_sum_confidence_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {δ : ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | |∑ i ∈ s, (X i ω - μ[X i])| ≤
      √((∑ i ∈ s, (b i - a i) ^ 2) * Real.log (2 / δ) / 2)} := by
  refine confidence_le_of_tail_bound (Y := fun ω ↦ |∑ i ∈ s, (X i ω - μ[X i])|)
    (V := ∑ i ∈ s, (b i - a i) ^ 2) (c := 2)
    (Finset.aemeasurable_fun_sum s fun i hi ↦ (h_meas i hi).sub_const _).norm
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg (b i - a i)) (by norm_num) hδ hδ1
    (fun hV ↦ (ae_sum_centered_eq_zero_of_sum_sq_eq_zero h_meas h_mem hV).mono
      fun _ hω ↦ abs_eq_zero.mpr hω)
    fun _ ht ↦ hoeffding_abs_sum_ge h_indep h_meas h_mem ht

/-- **Two-sided confidence bound for sample averages (heterogeneous ranges).** For a nonempty
finite sample `s` and `0 < δ ≤ 1`, with probability at least `1 - δ`, the sample average stays
within `√((∑ i ∈ s, (b i - a i) ^ 2) * Real.log (2 / δ) / 2) / (s.card : ℝ)` of its mean. -/
theorem hoeffding_avg_abs_confidence_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {δ : ℝ}
    (hs : s.Nonempty) (h_indep : iIndepFun X μ) (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | |(∑ i ∈ s, X i ω) / (s.card : ℝ) - (∑ i ∈ s, μ[X i]) / (s.card : ℝ)| ≤
      √((∑ i ∈ s, (b i - a i) ^ 2) * Real.log (2 / δ) / 2) / (s.card : ℝ)} := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hset :
      {ω | |(∑ i ∈ s, X i ω) / (s.card : ℝ) - (∑ i ∈ s, μ[X i]) / (s.card : ℝ)| ≤
          √((∑ i ∈ s, (b i - a i) ^ 2) * Real.log (2 / δ) / 2) / (s.card : ℝ)} =
        {ω | |∑ i ∈ s, (X i ω - μ[X i])| ≤
          √((∑ i ∈ s, (b i - a i) ^ 2) * Real.log (2 / δ) / 2)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn_pos,
      div_le_div_iff_of_pos_right hn_pos]
  rw [hset]
  exact hoeffding_abs_sum_confidence_le h_indep h_meas h_mem hδ hδ1

/-- **Two-sided confidence bound for sample averages (common range).** For a nonempty finite
sample `s` of independent random variables in `[a, b]` with `a ≤ b` and `0 < δ ≤ 1`, with
probability at least `1 - δ`, the sample average stays within
`(b - a) * √(Real.log (2 / δ) / (2 * s.card))` of its expectation. -/
theorem hoeffding_avg_abs_confidence_le_const {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {a b : ℝ} {s : Finset ι} {δ : ℝ}
    (hs : s.Nonempty) (hab : a ≤ b) (h_indep : iIndepFun X μ)
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ) (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | |(∑ i ∈ s, X i ω) / (s.card : ℝ) - (∑ i ∈ s, μ[X i]) / (s.card : ℝ)| ≤
      (b - a) * √(Real.log (2 / δ) / (2 * (s.card : ℝ)))} := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h2δ : (1 : ℝ) ≤ 2 / δ := by rw [one_le_div hδ]; linarith
  have hlog_nonneg : 0 ≤ Real.log (2 / δ) := Real.log_nonneg h2δ
  have h := hoeffding_avg_abs_confidence_le (a := fun _ ↦ a) (b := fun _ ↦ b)
    hs h_indep h_meas h_mem hδ hδ1
  have hrad : √((∑ _i ∈ s, (b - a) ^ 2) * Real.log (2 / δ) / 2) / (s.card : ℝ) =
      (b - a) * √(Real.log (2 / δ) / (2 * (s.card : ℝ))) := by
    have hsum : ∑ _i ∈ s, (b - a) ^ 2 = (s.card : ℝ) * (b - a) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    have hlhs : 0 ≤ √((s.card : ℝ) * (b - a) ^ 2 * Real.log (2 / δ) / 2) / (s.card : ℝ) := by
      positivity
    have hrhs : 0 ≤ (b - a) * √(Real.log (2 / δ) / (2 * (s.card : ℝ))) := by positivity
    rw [← sq_eq_sq₀ hlhs hrhs, div_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne']
  rw [hrad] at h
  exact h

/-! ### 5. Maximal-of-`M` Sub-Gaussian Inequalities -/

/-- **Maximal sub-Gaussian expectation inequality.** For any nonempty finite family `Z` of
(not necessarily independent) sub-Gaussian random variables with common variance proxy `c`,
`∫ ω, s.sup' hs (fun j ↦ Z j ω) ∂μ ≤ √(2 * (c : ℝ) * Real.log (s.card : ℝ))`. -/
theorem subgaussian_max_exp_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ} {c : ℝ≥0} {s : Finset ι}
    (hs : s.Nonempty) (hZ : ∀ j ∈ s, HasSubgaussianMGF (Z j) c μ) :
    ∫ ω, s.sup' hs (fun j ↦ Z j ω) ∂μ ≤ √(2 * (c : ℝ) * Real.log (s.card : ℝ)) := by
  by_cases hc : c = 0
  · subst hc
    have hae : ∀ j ∈ s, ∀ᵐ ω ∂μ, Z j ω = 0 :=
      fun j hj ↦ (hZ j hj).ae_eq_zero_of_hasSubgaussianMGF_zero
    have hsup_ae : (fun ω ↦ s.sup' hs (fun j ↦ Z j ω)) =ᵐ[μ] 0 := by
      filter_upwards [(ae_ball_iff s.countable_toSet).mpr hae] with ω hω
      simp only [Pi.zero_apply]
      apply le_antisymm
      · exact Finset.sup'_le hs _ fun j hj ↦ (hω j hj).le
      · have ⟨j₀, hj₀⟩ := hs
        calc (0 : ℝ) = Z j₀ ω := (hω j₀ hj₀).symm
          _ ≤ s.sup' hs (fun j ↦ Z j ω) := Finset.le_sup' (fun j ↦ Z j ω) hj₀
    rw [integral_congr_ae hsup_ae]
    simp
  · by_cases hcard : s.card = 1
    · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hcard
      have hint0 : ∫ ω, Z j₀ ω ∂μ = 0 :=
        (hZ j₀ (Finset.mem_singleton_self j₀)).integral_eq_zero
      simp [hint0]
    · have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
      have hcard_ge : 2 ≤ s.card := by have hpos := hs.card_pos; omega
      have hcard_gt_one : (1 : ℝ) < (s.card : ℝ) := by exact_mod_cast (by omega : 1 < s.card)
      have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (s.card : ℝ) := Real.log_pos hcard_gt_one
      set lam : ℝ := √(2 * Real.log (s.card : ℝ) / (c : ℝ))
      have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
      set M : Ω → ℝ := fun ω ↦ s.sup' hs (fun j ↦ Z j ω)
      -- Step 1: Establish integrability and apply Jensen's inequality to `exp (lam * M)`.
      have hM_int : Integrable M μ :=
        integrable_finset_sup' hs fun j hj ↦ (hZ j hj).integrable
      have hmono : Monotone (fun x : ℝ ↦ Real.exp (lam * x)) := fun x y hxy ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hlam_pos.le)
      have hExp_eq : (fun ω ↦ Real.exp (lam * M ω)) =
          fun ω ↦ s.sup' hs (fun j ↦ Real.exp (lam * Z j ω)) := by
        ext ω
        exact Finset.apply_sup'_eq_sup'_comp hs (fun x : ℝ ↦ Real.exp (lam * x))
          (fun x y ↦ hmono.map_sup x y)
      have hExp_int : Integrable (fun ω ↦ Real.exp (lam * M ω)) μ := by
        rw [hExp_eq]
        exact integrable_finset_sup' hs fun j hj ↦ (hZ j hj).integrable_exp_mul lam
      have hjensen : Real.exp (∫ ω, lam * M ω ∂μ) ≤ ∫ ω, Real.exp (lam * M ω) ∂μ :=
        convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
          (Filter.Eventually.of_forall fun _ ↦ trivial) (hM_int.const_mul lam) hExp_int
      -- Step 2: Bound `∫ exp (lam * M)` by the sum of individual MGFs.
      have hsum_int : Integrable (fun ω ↦ ∑ j ∈ s, Real.exp (lam * Z j ω)) μ :=
        integrable_finsetSum s fun j hj ↦ (hZ j hj).integrable_exp_mul lam
      have hpointwise : ∀ ω, Real.exp (lam * M ω) ≤ ∑ j ∈ s, Real.exp (lam * Z j ω) := by
        intro ω
        rw [Finset.apply_sup'_eq_sup'_comp hs (fun x : ℝ ↦ Real.exp (lam * x))
          (fun x y ↦ hmono.map_sup x y)]
        refine Finset.sup'_le hs _ fun j hj ↦ ?_
        exact Finset.single_le_sum (f := fun k ↦ Real.exp (lam * Z k ω))
          (fun k _ ↦ (Real.exp_pos _).le) hj
      have hupper : ∫ ω, Real.exp (lam * M ω) ∂μ ≤
          (s.card : ℝ) * Real.exp ((c : ℝ) * lam ^ 2 / 2) := by
        calc ∫ ω, Real.exp (lam * M ω) ∂μ
            ≤ ∫ ω, ∑ j ∈ s, Real.exp (lam * Z j ω) ∂μ :=
              integral_mono hExp_int hsum_int hpointwise
          _ = ∑ j ∈ s, ∫ ω, Real.exp (lam * Z j ω) ∂μ :=
              integral_finsetSum s fun j hj ↦ (hZ j hj).integrable_exp_mul lam
          _ = ∑ j ∈ s, mgf (Z j) μ lam := rfl
          _ ≤ ∑ _j ∈ s, Real.exp ((c : ℝ) * lam ^ 2 / 2) :=
              Finset.sum_le_sum fun j hj ↦ (hZ j hj).mgf_le lam
          _ = (s.card : ℝ) * Real.exp ((c : ℝ) * lam ^ 2 / 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      -- Step 3: Take logarithms and divide by `lam = √(2 * log |s| / c)`.
      have hlog_bound : lam * ∫ ω, M ω ∂μ ≤ Real.log (s.card : ℝ) + (c : ℝ) * lam ^ 2 / 2 := by
        have h1 : Real.exp (lam * ∫ ω, M ω ∂μ) ≤
            Real.exp (Real.log (s.card : ℝ) + (c : ℝ) * lam ^ 2 / 2) := by
          rw [← integral_const_mul, Real.exp_add, Real.exp_log hcard_pos]
          exact hjensen.trans hupper
        exact Real.exp_le_exp.mp h1
      have hlam_sq : lam ^ 2 = 2 * Real.log (s.card : ℝ) / (c : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hrhs_eq : Real.log (s.card : ℝ) + (c : ℝ) * lam ^ 2 / 2 =
          lam * √(2 * (c : ℝ) * Real.log (s.card : ℝ)) := by
        have hleft : Real.log (s.card : ℝ) + (c : ℝ) * lam ^ 2 / 2 =
            2 * Real.log (s.card : ℝ) := by
          rw [hlam_sq]; field_simp [hc_pos.ne']; ring
        have hright : lam * √(2 * (c : ℝ) * Real.log (s.card : ℝ)) =
            2 * Real.log (s.card : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]
          have hprod : 2 * Real.log (s.card : ℝ) / (c : ℝ) *
              (2 * (c : ℝ) * Real.log (s.card : ℝ)) = (2 * Real.log (s.card : ℝ)) ^ 2 := by
            field_simp [hc_pos.ne']
          rw [hprod, Real.sqrt_sq (by positivity)]
        rw [hleft, hright]
      rw [hrhs_eq] at hlog_bound
      exact le_of_mul_le_mul_left hlog_bound hlam_pos

/-- **Maximal sub-Gaussian expectation inequality on `Fin M`.** Specialization of
`subgaussian_max_exp_le` to a family indexed by `Fin M` with `1 ≤ M`. -/
theorem subgaussian_fin_max_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℕ} (hM : 1 ≤ M) {Z : Fin M → Ω → ℝ} {c : ℝ≥0}
    (hZ : ∀ j, HasSubgaussianMGF (Z j) c μ) :
    ∫ ω, Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j ↦ Z j ω) ∂μ ≤
      √(2 * (c : ℝ) * Real.log (M : ℝ)) := by
  have h := subgaussian_max_exp_le (s := (Finset.univ : Finset (Fin M)))
    ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j _ ↦ hZ j)
  simpa only [Finset.card_univ, Fintype.card_fin] using h

/-- **Two-sided maximal sub-Gaussian expectation inequality.** For any nonempty finite family `Z`
of sub-Gaussian random variables with common variance proxy `c`,
`∫ ω, s.sup' hs (fun j ↦ |Z j ω|) ∂μ ≤ √(2 * (c : ℝ) * Real.log (2 * (s.card : ℝ)))`. -/
theorem subgaussian_max_abs_exp_le {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ι → Ω → ℝ} {c : ℝ≥0} {s : Finset ι}
    (hs : s.Nonempty) (hZ : ∀ j ∈ s, HasSubgaussianMGF (Z j) c μ) :
    ∫ ω, s.sup' hs (fun j ↦ |Z j ω|) ∂μ ≤ √(2 * (c : ℝ) * Real.log (2 * (s.card : ℝ))) := by
  let s' : Finset (Bool × ι) := (Finset.univ : Finset Bool) ×ˢ s
  have hs' : s'.Nonempty := Finset.Nonempty.product Finset.univ_nonempty hs
  let W : Bool × ι → Ω → ℝ := fun p ↦ if p.1 then Z p.2 else -Z p.2
  have hW : ∀ p ∈ s', HasSubgaussianMGF (W p) c μ := by
    intro p hp
    have hp2 : p.2 ∈ s := (Finset.mem_product.mp hp).2
    cases hb : p.1
    · simpa [W, hb] using (hZ p.2 hp2).neg
    · simpa [W, hb] using hZ p.2 hp2
  have hsup_eq : ∀ ω, s.sup' hs (fun j ↦ |Z j ω|) = s'.sup' hs' (fun p ↦ W p ω) := by
    intro ω
    apply le_antisymm
    · refine Finset.sup'_le hs _ fun j hj ↦ ?_
      rw [abs_le]
      have htrue : (true, j) ∈ s' := Finset.mem_product.mpr ⟨Finset.mem_univ true, hj⟩
      have hfalse : (false, j) ∈ s' := Finset.mem_product.mpr ⟨Finset.mem_univ false, hj⟩
      constructor
      · have hf : -Z j ω ≤ s'.sup' hs' (fun p ↦ W p ω) :=
          Finset.le_sup' (fun p ↦ W p ω) hfalse
        linarith
      · exact Finset.le_sup' (fun p ↦ W p ω) htrue
    · refine Finset.sup'_le hs' _ fun p hp ↦ ?_
      have hp2 : p.2 ∈ s := (Finset.mem_product.mp hp).2
      have hle : W p ω ≤ |Z p.2 ω| := by
        cases hb : p.1
        · simpa [W, hb] using neg_le_abs (Z p.2 ω)
        · simpa [W, hb] using le_abs_self (Z p.2 ω)
      exact hle.trans (Finset.le_sup' (fun j ↦ |Z j ω|) hp2)
  have hcard : (s'.card : ℝ) = 2 * (s.card : ℝ) := by simp [s', Finset.card_product]
  have h := subgaussian_max_exp_le hs' hW
  simpa only [hsup_eq, hcard] using h

/-! ### 6. Single-Variable Bounded-Oscillation Hoeffding Bounds -/

/-- **Lower-tail single-variable Hoeffding inequality.** For an almost everywhere measurable
observable `f` taking values in `[m, M]` almost surely under a probability measure `μ` with
`0 < M - m`, and any `ε ≥ 0`,
`μ.real {x | ε ≤ (∫ y, f y ∂μ) - f x} ≤ exp (-2 * ε ^ 2 / (M - m) ^ 2)`. -/
theorem hoeffding_single_var_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {m M ε : ℝ}
    (hf : AEMeasurable f μ) (hb : ∀ᵐ x ∂μ, f x ∈ Set.Icc m M)
    (hosc : 0 < M - m) (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ (∫ y, f y ∂μ) - f x} ≤ Real.exp (-2 * ε ^ 2 / (M - m) ^ 2) := by
  have hsub := (hasSubgaussianMGF_of_mem_Icc hf hb).neg
  have h := hsub.measure_ge_le hε
  have hset : {x | ε ≤ (-(fun x ↦ f x - ∫ y, f y ∂μ)) x} =
      {x | ε ≤ (∫ y, f y ∂μ) - f x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_sub]
  rw [hset, neg_sq_div_two_coe_nnnorm_half_sq m M ε hosc] at h
  exact h

/-- **Upper-tail single-variable Hoeffding inequality.** Under the hypotheses of
`hoeffding_single_var_le`,
`μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} ≤ exp (-2 * ε ^ 2 / (M - m) ^ 2)`. -/
theorem hoeffding_single_var_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {m M ε : ℝ}
    (hf : AEMeasurable f μ) (hb : ∀ᵐ x ∂μ, f x ∈ Set.Icc m M)
    (hosc : 0 < M - m) (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} ≤ Real.exp (-2 * ε ^ 2 / (M - m) ^ 2) := by
  have hsub := hasSubgaussianMGF_of_mem_Icc hf hb
  have h := hsub.measure_ge_le hε
  rw [neg_sq_div_two_coe_nnnorm_half_sq m M ε hosc] at h
  exact h

/-- **Two-sided single-variable Hoeffding inequality.** Under the hypotheses of
`hoeffding_single_var_le`,
`μ.real {x | ε ≤ |f x - ∫ y, f y ∂μ|} ≤ 2 * exp (-2 * ε ^ 2 / (M - m) ^ 2)`. -/
theorem hoeffding_single_var_abs_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {m M ε : ℝ}
    (hf : AEMeasurable f μ) (hb : ∀ᵐ x ∂μ, f x ∈ Set.Icc m M)
    (hosc : 0 < M - m) (hε : 0 ≤ ε) :
    μ.real {x | ε ≤ |f x - ∫ y, f y ∂μ|} ≤ 2 * Real.exp (-2 * ε ^ 2 / (M - m) ^ 2) := by
  have hsub : {x | ε ≤ |f x - ∫ y, f y ∂μ|} ⊆
      {x | ε ≤ f x - ∫ y, f y ∂μ} ∪ {x | ε ≤ (∫ y, f y ∂μ) - f x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_abs.mp hx with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hge := hoeffding_single_var_ge hf hb hosc hε
  have hle := hoeffding_single_var_le hf hb hosc hε
  calc μ.real {x | ε ≤ |f x - ∫ y, f y ∂μ|}
      ≤ μ.real ({x | ε ≤ f x - ∫ y, f y ∂μ} ∪
          {x | ε ≤ (∫ y, f y ∂μ) - f x}) := measureReal_mono hsub
    _ ≤ μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} +
          μ.real {x | ε ≤ (∫ y, f y ∂μ) - f x} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * ε ^ 2 / (M - m) ^ 2) +
          Real.exp (-2 * ε ^ 2 / (M - m) ^ 2) := add_le_add hge hle
    _ = 2 * Real.exp (-2 * ε ^ 2 / (M - m) ^ 2) := by ring

/-! ### 7. Sanity Check on Independent Fair Coin Flips -/

private noncomputable def fairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp [fairCoinMeasure, ENNReal.inv_two_add_inv_two]

-- Non-vacuity check on `Fin 2 → Bool` under two independent fair coin flips with ranges
-- `[0, 1]` and `[0, 2]`, verifying positive variance sum, nontrivial tail bound, confidence
-- bound, and maximal sub-Gaussian expectation bound jointly.
example :
    ∃ (μ : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure μ)
      (X : Fin 2 → (Fin 2 → Bool) → ℝ) (a b : Fin 2 → ℝ),
      μ = Measure.pi (fun _ : Fin 2 ↦
        (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) ∧
      a 0 = 0 ∧ b 0 = 1 ∧ a 1 = 0 ∧ b 1 = 2 ∧
      Nontrivial (Fin 2 → Bool) ∧
      iIndepFun X μ ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), AEMeasurable (X i) μ) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) ∧
      (∀ i : Fin 2, ¬ (X i =ᵐ[μ] fun _ ↦ μ[X i])) ∧
      0 < μ.real {ω | (1 : ℝ) ≤ ∑ i ∈ (Finset.univ : Finset (Fin 2)), (X i ω - μ[X i])} ∧
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (b i - a i) ^ 2 = 5 ∧
      0 < ∑ i ∈ (Finset.univ : Finset (Fin 2)), (b i - a i) ^ 2 ∧
      Real.exp (-2 * (1 : ℝ) ^ 2 /
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), (b i - a i) ^ 2) < 1 ∧
      μ.real {ω | (1 : ℝ) ≤ ∑ i ∈ (Finset.univ : Finset (Fin 2)), (X i ω - μ[X i])} ≤
        Real.exp (-2 * (1 : ℝ) ^ 2 /
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), (b i - a i) ^ 2) ∧
      1 - (1 / 2 : ℝ) ≤
        μ.real {ω | |∑ i ∈ (Finset.univ : Finset (Fin 2)), (X i ω - μ[X i])| ≤
          √((∑ i ∈ (Finset.univ : Finset (Fin 2)), (b i - a i) ^ 2) *
            Real.log (2 / (1 / 2 : ℝ)) / 2)} ∧
      ∫ ω, (Finset.univ : Finset (Fin 2)).sup'
        ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ (fun i ↦ X i ω - μ[X i]) ∂μ ≤
        √(2 * ((1 : ℝ≥0) : ℝ) * Real.log (2 : ℝ)) := by
  have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ fairCoinMeasure)
  let f : Fin 2 → Bool → ℝ :=
    fun i c ↦ if i = 0 then (if c then 1 else 0) else (if c then 2 else 0)
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ f i (ω i)
  let a : Fin 2 → ℝ := fun _ ↦ 0
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  have h_indep : iIndepFun X μ :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ fairCoinMeasure) (X := f)
      (fun i ↦ (measurable_of_countable (f i)).aemeasurable)
  have h_meas : ∀ i ∈ (Finset.univ : Finset (Fin 2)), AEMeasurable (X i) μ := by
    intro i _
    exact ((measurable_of_countable (f i)).comp (measurable_pi_apply i)).aemeasurable
  have h_mem : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i) := by
    intro i _
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    fin_cases i
    · simp only [X, f, a, b, Fin.zero_eta, Fin.isValue, ↓reduceIte, Set.mem_Icc]
      split_ifs <;> norm_num
    · simp only [X, f, a, b, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_Icc]
      split_ifs <;> norm_num
  have h_int_fc : ∀ g : Bool → ℝ,
      ∫ c, g c ∂fairCoinMeasure = (2⁻¹ : ℝ) * g true + (2⁻¹ : ℝ) * g false := by
    intro g
    have hint1 : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hint2 : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [fairCoinMeasure, integral_add_measure hint1 hint2, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  have h_mean : ∀ i : Fin 2, μ[X i] = if i = 0 then (1 / 2 : ℝ) else 1 := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinMeasure) i
    have h1 : ∫ ω, X i ω ∂μ = ∫ c, f i c ∂fairCoinMeasure := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_countable (f i)).aestronglyMeasurable]
    rw [h1, h_int_fc]
    fin_cases i <;> simp [f]
  let ω₀ : Fin 2 → Bool := fun _ ↦ true
  have h_atom : μ {ω₀} = (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) := by
    rw [Measure.pi_singleton]
    have hfc_true : fairCoinMeasure {true} = (2⁻¹ : ℝ≥0∞) := by
      simp [fairCoinMeasure]
    simp [ω₀, hfc_true, sq]
  have h_atom_ne : μ {ω₀} ≠ 0 := by
    rw [h_atom]
    exact mul_ne_zero (by simp) (by simp)
  have h_nonconst : ∀ i : Fin 2, ¬ (X i =ᵐ[μ] fun _ ↦ μ[X i]) := by
    intro i h_ae
    have hnull : μ {ω | X i ω ≠ μ[X i]} = 0 := by
      simpa [Filter.EventuallyEq, ae_iff] using h_ae
    have hsub : ({ω₀} : Set (Fin 2 → Bool)) ⊆ {ω | X i ω ≠ μ[X i]} := by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      subst hω
      simp only [Set.mem_ofPred_eq, h_mean]
      fin_cases i <;> simp [X, f, ω₀]
    exact h_atom_ne (measure_mono_null hsub hnull)
  have h_tail_pos :
      0 < μ.real {ω | (1 : ℝ) ≤ ∑ i ∈ (Finset.univ : Finset (Fin 2)), (X i ω - μ[X i])} := by
    have hsub : ({ω₀} : Set (Fin 2 → Bool)) ⊆
        {ω | (1 : ℝ) ≤ ∑ i ∈ (Finset.univ : Finset (Fin 2)), (X i ω - μ[X i])} := by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      subst hω
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, h_mean, X, f, ω₀,
        Fin.isValue, ↓reduceIte, one_ne_zero]
      norm_num
    have hmono : μ.real {ω₀} ≤
        μ.real {ω | (1 : ℝ) ≤ ∑ i ∈ (Finset.univ : Finset (Fin 2)), (X i ω - μ[X i])} :=
      measureReal_mono hsub
    have hpos : 0 < μ.real {ω₀} := by
      rw [Measure.real, h_atom, ENNReal.toReal_mul, ENNReal.toReal_inv]
      norm_num
    exact lt_of_lt_of_le hpos hmono
  have hV : ∑ i ∈ (Finset.univ : Finset (Fin 2)), (b i - a i) ^ 2 = 5 := by
    simp only [Fin.sum_univ_two, Fin.isValue, a, b, ↓reduceIte, sub_zero, one_pow,
      Fin.one_eq_zero_iff]
    norm_num
  have hV_pos : 0 < ∑ i ∈ (Finset.univ : Finset (Fin 2)), (b i - a i) ^ 2 := by
    rw [hV]; norm_num
  have hlt1 : Real.exp (-2 * (1 : ℝ) ^ 2 /
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (b i - a i) ^ 2) < 1 := by
    rw [hV, Real.exp_lt_one_iff]; norm_num
  have htail := hoeffding_sum_ge h_indep h_meas h_mem (show (0 : ℝ) ≤ 1 by norm_num)
  have hconf := hoeffding_abs_sum_confidence_le h_indep h_meas h_mem
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have hsubG : ∀ i : Fin 2, HasSubgaussianMGF (fun ω ↦ X i ω - μ[X i]) 1 μ := by
    intro i
    have h0 := hasSubgaussianMGF_of_mem_Icc (h_meas i (Finset.mem_univ i))
      (h_mem i (Finset.mem_univ i))
    refine h0.mono ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm_half_sq]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, a, b, ↓reduceIte, sub_zero, one_pow, NNReal.coe_one]
      norm_num
    · simp only [Fin.mk_one, Fin.isValue, a, b, Fin.one_eq_zero_iff,
        sub_zero, NNReal.coe_one]
      norm_num
  have hmax := subgaussian_fin_max_exp_le (M := 2) (by decide) hsubG
  exact ⟨μ, inferInstance, X, a, b, rfl, rfl, rfl, rfl, rfl, inferInstance, h_indep, h_meas,
    h_mem, h_nonconst, h_tail_pos, hV, hV_pos, hlt1, htail, hconf, hmax⟩

-- Non-vacuity check on `Bool` under `fairCoinMeasure` with observable `f b = if b then 2 else 0`
-- in `[0, 2]`, verifying positive oscillation, nontrivial lower/upper tails, and all three
-- single-variable Hoeffding bounds jointly.
example :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (f : Bool → ℝ) (m M ε : ℝ),
      m = 0 ∧ M = 2 ∧ ε = 1 / 2 ∧
      0 < M - m ∧ 0 ≤ ε ∧
      AEMeasurable f μ ∧
      (∀ᵐ x ∂μ, f x ∈ Set.Icc m M) ∧
      0 < μ.real {x | ε ≤ (∫ y, f y ∂μ) - f x} ∧
      0 < μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} ∧
      Real.exp (-2 * ε ^ 2 / (M - m) ^ 2) < 1 ∧
      μ.real {x | ε ≤ (∫ y, f y ∂μ) - f x} ≤ Real.exp (-2 * ε ^ 2 / (M - m) ^ 2) ∧
      μ.real {x | ε ≤ f x - ∫ y, f y ∂μ} ≤ Real.exp (-2 * ε ^ 2 / (M - m) ^ 2) ∧
      μ.real {x | ε ≤ |f x - ∫ y, f y ∂μ|} ≤ 2 * Real.exp (-2 * ε ^ 2 / (M - m) ^ 2) := by
  have : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let f : Bool → ℝ := fun b ↦ if b then 2 else 0
  have hf : AEMeasurable f fairCoinMeasure := (measurable_of_countable f).aemeasurable
  have hb : ∀ᵐ x ∂fairCoinMeasure, f x ∈ Set.Icc (0 : ℝ) 2 := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    cases x <;> simp [f]
  have hint : ∫ y, f y ∂fairCoinMeasure = 1 := by
    have hint1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hint2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [fairCoinMeasure, integral_add_measure hint1 hint2, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp only [f, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ↓reduceIte]
    norm_num
  have hle_pos :
      0 < fairCoinMeasure.real {x | (1 / 2 : ℝ) ≤ (∫ y, f y ∂fairCoinMeasure) - f x} := by
    have hsub :
        ({false} : Set Bool) ⊆ {x | (1 / 2 : ℝ) ≤ (∫ y, f y ∂fairCoinMeasure) - f x} := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      simp only [Set.mem_ofPred_eq, hint, f, Bool.false_eq_true, ↓reduceIte]
      norm_num
    have hpos : 0 < fairCoinMeasure.real {false} := by
      have hff : fairCoinMeasure {false} = (2⁻¹ : ℝ≥0∞) := by simp [fairCoinMeasure]
      rw [Measure.real, hff, ENNReal.toReal_inv]
      norm_num
    exact lt_of_lt_of_le hpos (measureReal_mono hsub)
  have hge_pos :
      0 < fairCoinMeasure.real {x | (1 / 2 : ℝ) ≤ f x - ∫ y, f y ∂fairCoinMeasure} := by
    have hsub :
        ({true} : Set Bool) ⊆ {x | (1 / 2 : ℝ) ≤ f x - ∫ y, f y ∂fairCoinMeasure} := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      simp only [Set.mem_ofPred_eq, hint, f, ↓reduceIte]
      norm_num
    have hpos : 0 < fairCoinMeasure.real {true} := by
      have hft : fairCoinMeasure {true} = (2⁻¹ : ℝ≥0∞) := by simp [fairCoinMeasure]
      rw [Measure.real, hft, ENNReal.toReal_inv]
      norm_num
    exact lt_of_lt_of_le hpos (measureReal_mono hsub)
  have hosc : (0 : ℝ) < 2 - 0 := by norm_num
  have hε : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hlt1 : Real.exp (-2 * (1 / 2 : ℝ) ^ 2 / (2 - 0) ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  exact ⟨fairCoinMeasure, inferInstance, f, 0, 2, 1 / 2, rfl, rfl, rfl, hosc, hε, hf, hb,
    hle_pos, hge_pos, hlt1, hoeffding_single_var_le hf hb hosc hε,
    hoeffding_single_var_ge hf hb hosc hε, hoeffding_single_var_abs_ge hf hb hosc hε⟩

end PaperLib.ProbabilityTheory.FiniteConc
