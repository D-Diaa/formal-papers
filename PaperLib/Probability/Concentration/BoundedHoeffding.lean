module

public import PaperLib.Probability.Concentration.Hoeffding

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Chernoff–Hoeffding and Bounded Multiplicative Hoeffding Inequalities

This module develops additive Chernoff–Hoeffding tail bounds for independent identically
distributed `[0, 1]`-valued and `{0, 1}`-valued random variables, together with
multiplicative-deviation Hoeffding tail bounds for independent identically distributed bounded
random variables in `[a, b]` under nonnegative or nonpositive expectation.

## Main results

- `ProbabilityTheory.additive_chernoff_bound_le`, `ProbabilityTheory.additive_chernoff_bound_ge`:
  lower- and upper-tail additive Chernoff–Hoeffding bounds for i.i.d. `[0, 1]` variables.
- `ProbabilityTheory.additive_chernoff_bernoulli_le`,
  `ProbabilityTheory.additive_chernoff_bernoulli_ge`: specialization to `{0, 1}` Bernoulli
  random variables.
- `ProbabilityTheory.hoeffding_bounded_nonneg_expectation`: multiplicative-deviation Hoeffding
  bounds around `(1 ± δ) * μ` when `μ ≥ 0`.
- `ProbabilityTheory.hoeffding_bounded_nonpos_expectation`: multiplicative-deviation Hoeffding
  bounds around `(1 ± δ) * μ` when `μ ≤ 0`.
- `ProbabilityTheory.exists_hoeffding_bounded_negative_mean_counterexample`: counterexample
  showing that the `μ ≥ 0` assumption is necessary for the `(1 ± δ) * μ` tail direction.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

private lemma integrable_of_ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) {a b : ℝ}
    (hmem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc a b) : Integrable Y P := by
  refine Integrable.of_bound hY.aestronglyMeasurable (max |a| |b|) ?_
  filter_upwards [hmem] with ω hω
  rw [Real.norm_eq_abs, abs_le]
  have ha : -max |a| |b| ≤ a := by linarith [le_max_left |a| |b|, neg_abs_le a]
  have hb : b ≤ max |a| |b| := by linarith [le_max_right |a| |b|, le_abs_self b]
  exact ⟨ha.trans hω.1, hω.2.trans hb⟩

private lemma integral_eq_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y Y₀ : Ω → ℝ} (hY : AEMeasurable Y P) (hY₀ : AEMeasurable Y₀ P)
    (hmap : Measure.map Y P = Measure.map Y₀ P) {a b : ℝ}
    (hmem : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc a b) :
    ∫ ω, Y ω ∂P = ∫ ω, Y₀ ω ∂P := by
  have hintY : Integrable Y P := integrable_of_ae_mem_Icc hY hmem
  have hint_id : Integrable (fun x : ℝ ↦ x) (Measure.map Y P) :=
    (integrable_map_measure aestronglyMeasurable_id hY).mpr hintY
  have hintY₀ : Integrable Y₀ P :=
    (integrable_map_measure aestronglyMeasurable_id hY₀).mp (hmap ▸ hint_id)
  calc
    ∫ ω, Y ω ∂P = ∫ x : ℝ, x ∂(Measure.map Y P) :=
      (integral_map hY aestronglyMeasurable_id).symm
    _ = ∫ x : ℝ, x ∂(Measure.map Y₀ P) := by rw [hmap]
    _ = ∫ ω, Y₀ ω ∂P := integral_map hY₀ aestronglyMeasurable_id

private lemma empiricalMean_sub_eq {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 0 < k)
    (X : Fin k → Ω → ℝ) (P : Measure Ω) (μ : ℝ)
    (hmean : ∀ i : Fin k, ∫ ω', X i ω' ∂P = μ) (ω : Ω) :
    (k : ℝ)⁻¹ * ∑ i : Fin k, (X i ω - ∫ ω', X i ω' ∂P) =
      (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω - μ := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp_rw [hmean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hk_ne]

/-- Lower-tail additive Chernoff–Hoeffding bound for independent identically distributed random
variables taking values almost surely in `[0, 1]`. -/
theorem additive_chernoff_bound_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k) {X : Fin k → Ω → ℝ} {X₀ : Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    (h_meas₀ : AEMeasurable X₀ P) (h_dist : ∀ i, Measure.map (X i) P = Measure.map X₀ P)
    (h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω ≤ ∫ ω', X₀ ω' ∂P - δ} ≤
      Real.exp (-2 * δ ^ 2 * (k : ℝ)) := by
  have hmean : ∀ i : Fin k, ∫ ω', X i ω' ∂P = ∫ ω', X₀ ω' ∂P := fun i ↦
    integral_eq_of_map_eq (h_meas i) h_meas₀ (h_dist i) (h_mem i)
  have h_set :
      {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω ≤ ∫ ω', X₀ ω' ∂P - δ} =
        {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, (X i ω - ∫ ω', X i ω' ∂P) ≤ -δ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empiricalMean_sub_eq hk X P _ hmean ω]
    constructor <;> intro h <;> linarith
  have h_tail := hoeffding_empiricalMean_le_neg_le
    h_indep h_meas h_mem (by norm_num : (0 : ℝ) ≤ 1) hδ
  have h_exp : -2 * (k : ℝ) * δ ^ 2 / (1 - 0 : ℝ) ^ 2 = -2 * δ ^ 2 * (k : ℝ) := by ring
  rw [h_exp] at h_tail
  rwa [h_set]

/-- Upper-tail additive Chernoff–Hoeffding bound for independent identically distributed random
variables taking values almost surely in `[0, 1]`. -/
theorem additive_chernoff_bound_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k) {X : Fin k → Ω → ℝ} {X₀ : Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    (h_meas₀ : AEMeasurable X₀ P) (h_dist : ∀ i, Measure.map (X i) P = Measure.map X₀ P)
    (h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | ∫ ω', X₀ ω' ∂P + δ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} ≤
      Real.exp (-2 * δ ^ 2 * (k : ℝ)) := by
  have hmean : ∀ i : Fin k, ∫ ω', X i ω' ∂P = ∫ ω', X₀ ω' ∂P := fun i ↦
    integral_eq_of_map_eq (h_meas i) h_meas₀ (h_dist i) (h_mem i)
  have h_set :
      {ω | ∫ ω', X₀ ω' ∂P + δ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} =
        {ω | δ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, (X i ω - ∫ ω', X i ω' ∂P)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empiricalMean_sub_eq hk X P _ hmean ω]
    constructor <;> intro h <;> linarith
  have h_tail := hoeffding_empiricalMean_ge_le
    h_indep h_meas h_mem (by norm_num : (0 : ℝ) ≤ 1) hδ
  have h_exp : -2 * (k : ℝ) * δ ^ 2 / (1 - 0 : ℝ) ^ 2 = -2 * δ ^ 2 * (k : ℝ) := by ring
  rw [h_exp] at h_tail
  rwa [h_set]

/-- Lower-tail additive Chernoff–Hoeffding specialization for Bernoulli `{0, 1}` variables and
`δ ∈ [0, 1]`. -/
theorem additive_chernoff_bernoulli_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k) {X : Fin k → Ω → ℝ} {X₀ : Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    (h_meas₀ : AEMeasurable X₀ P) (h_dist : ∀ i, Measure.map (X i) P = Measure.map X₀ P)
    (h_bern : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ ({0, 1} : Set ℝ)) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω ≤ ∫ ω', X₀ ω' ∂P - δ} ≤
      Real.exp (-2 * δ ^ 2 * (k : ℝ)) := by
  have h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    (h_bern i).mono fun ω hω ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
      rcases hω with h0 | h1 <;> [rw [h0]; rw [h1]] <;> exact ⟨by norm_num, by norm_num⟩
  exact additive_chernoff_bound_le hk h_indep h_meas h_meas₀ h_dist h_mem hδ.1

/-- Upper-tail additive Chernoff–Hoeffding specialization for Bernoulli `{0, 1}` variables and
`δ ∈ [0, 1]`. -/
theorem additive_chernoff_bernoulli_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k) {X : Fin k → Ω → ℝ} {X₀ : Ω → ℝ}
    (h_indep : iIndepFun X P) (h_meas : ∀ i, AEMeasurable (X i) P)
    (h_meas₀ : AEMeasurable X₀ P) (h_dist : ∀ i, Measure.map (X i) P = Measure.map X₀ P)
    (h_bern : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ ({0, 1} : Set ℝ)) {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | ∫ ω', X₀ ω' ∂P + δ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} ≤
      Real.exp (-2 * δ ^ 2 * (k : ℝ)) := by
  have h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    (h_bern i).mono fun ω hω ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
      rcases hω with h0 | h1 <;> [rw [h0]; rw [h1]] <;> exact ⟨by norm_num, by norm_num⟩
  exact additive_chernoff_bound_ge hk h_indep h_meas h_meas₀ h_dist h_mem hδ.1

/-- Multiplicative-deviation Hoeffding tail bounds for independent identically distributed
`[a, b]`-valued random variables with nonnegative expectation `0 ≤ μ`: both the `(1 - δ) * μ`
lower tail and the `(1 + δ) * μ` upper tail are at most `exp (-((δ * μ) / (b - a)) ^ 2 * k)`. -/
theorem hoeffding_bounded_nonneg_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k) {X : Fin k → Ω → ℝ} {X₀ : Ω → ℝ}
    {a b μ δ : ℝ} (hab : a < b) (h_indep : iIndepFun X P)
    (h_meas : ∀ i, AEMeasurable (X i) P) (h_meas₀ : AEMeasurable X₀ P)
    (h_dist : ∀ i, Measure.map (X i) P = Measure.map X₀ P)
    (h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b) (h_mean : ∫ ω, X₀ ω ∂P = μ)
    (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) :
    P.real {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω ≤ (1 - δ) * μ} ≤
        Real.exp (-((δ * μ) / (b - a)) ^ 2 * (k : ℝ)) ∧
      P.real {ω | (1 + δ) * μ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} ≤
        Real.exp (-((δ * μ) / (b - a)) ^ 2 * (k : ℝ)) := by
  have hmean_i : ∀ i : Fin k, ∫ ω', X i ω' ∂P = μ := fun i ↦
    (integral_eq_of_map_eq (h_meas i) h_meas₀ (h_dist i) (h_mem i)).trans h_mean
  have ht : 0 ≤ δ * μ := mul_nonneg hδ hμ
  have h_exp_le :
      -2 * (k : ℝ) * (δ * μ) ^ 2 / (b - a) ^ 2 ≤ -((δ * μ) / (b - a)) ^ 2 * (k : ℝ) := by
    have hnn : 0 ≤ (k : ℝ) * (δ * μ) ^ 2 / (b - a) ^ 2 := by positivity
    have h1 : -2 * (k : ℝ) * (δ * μ) ^ 2 / (b - a) ^ 2 =
        -2 * ((k : ℝ) * (δ * μ) ^ 2 / (b - a) ^ 2) := by ring
    have h2 : -((δ * μ) / (b - a)) ^ 2 * (k : ℝ) =
        -((k : ℝ) * (δ * μ) ^ 2 / (b - a) ^ 2) := by
      rw [div_pow]
      ring
    linarith
  have h_exp :
      Real.exp (-2 * (k : ℝ) * (δ * μ) ^ 2 / (b - a) ^ 2) ≤
        Real.exp (-((δ * μ) / (b - a)) ^ 2 * (k : ℝ)) :=
    Real.exp_le_exp.mpr h_exp_le
  refine ⟨?_, ?_⟩
  · have h_set :
        {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω ≤ (1 - δ) * μ} =
          {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, (X i ω - ∫ ω', X i ω' ∂P) ≤ -(δ * μ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, empiricalMean_sub_eq hk X P μ hmean_i ω]
      constructor <;> intro h <;> linarith
    rw [h_set]
    exact (hoeffding_empiricalMean_le_neg_le
      h_indep h_meas h_mem hab.le ht).trans h_exp
  · have h_set :
        {ω | (1 + δ) * μ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} =
          {ω | δ * μ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, (X i ω - ∫ ω', X i ω' ∂P)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, empiricalMean_sub_eq hk X P μ hmean_i ω]
      constructor <;> intro h <;> linarith
    rw [h_set]
    exact (hoeffding_empiricalMean_ge_le
      h_indep h_meas h_mem hab.le ht).trans h_exp

/-- Multiplicative-deviation Hoeffding tail bounds for independent identically distributed
`[a, b]`-valued random variables with nonpositive expectation `μ ≤ 0`: when `μ ≤ 0`, the tail
directions reverse, so both the `(1 - δ) * μ` upper tail and the `(1 + δ) * μ` lower tail are at
most `exp (-((δ * μ) / (b - a)) ^ 2 * k)`. -/
theorem hoeffding_bounded_nonpos_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k) {X : Fin k → Ω → ℝ} {X₀ : Ω → ℝ}
    {a b μ δ : ℝ} (hab : a < b) (h_indep : iIndepFun X P)
    (h_meas : ∀ i, AEMeasurable (X i) P) (h_meas₀ : AEMeasurable X₀ P)
    (h_dist : ∀ i, Measure.map (X i) P = Measure.map X₀ P)
    (h_mem : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b) (h_mean : ∫ ω, X₀ ω ∂P = μ)
    (hμ : μ ≤ 0) (hδ : 0 ≤ δ) :
    P.real {ω | (1 - δ) * μ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} ≤
        Real.exp (-((δ * μ) / (b - a)) ^ 2 * (k : ℝ)) ∧
      P.real {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω ≤ (1 + δ) * μ} ≤
        Real.exp (-((δ * μ) / (b - a)) ^ 2 * (k : ℝ)) := by
  have hmean_i : ∀ i : Fin k, ∫ ω', X i ω' ∂P = μ := fun i ↦
    (integral_eq_of_map_eq (h_meas i) h_meas₀ (h_dist i) (h_mem i)).trans h_mean
  have ht : 0 ≤ δ * (-μ) := mul_nonneg hδ (neg_nonneg.mpr hμ)
  have h_sq : (δ * (-μ)) ^ 2 = (δ * μ) ^ 2 := by ring
  have h_exp_le :
      -2 * (k : ℝ) * (δ * (-μ)) ^ 2 / (b - a) ^ 2 ≤ -((δ * μ) / (b - a)) ^ 2 * (k : ℝ) := by
    rw [h_sq]
    have hnn : 0 ≤ (k : ℝ) * (δ * μ) ^ 2 / (b - a) ^ 2 := by positivity
    have h1 : -2 * (k : ℝ) * (δ * μ) ^ 2 / (b - a) ^ 2 =
        -2 * ((k : ℝ) * (δ * μ) ^ 2 / (b - a) ^ 2) := by ring
    have h2 : -((δ * μ) / (b - a)) ^ 2 * (k : ℝ) =
        -((k : ℝ) * (δ * μ) ^ 2 / (b - a) ^ 2) := by
      rw [div_pow]
      ring
    linarith
  have h_exp :
      Real.exp (-2 * (k : ℝ) * (δ * (-μ)) ^ 2 / (b - a) ^ 2) ≤
        Real.exp (-((δ * μ) / (b - a)) ^ 2 * (k : ℝ)) :=
    Real.exp_le_exp.mpr h_exp_le
  refine ⟨?_, ?_⟩
  · have h_set :
        {ω | (1 - δ) * μ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} =
          {ω | δ * (-μ) ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, (X i ω - ∫ ω', X i ω' ∂P)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, empiricalMean_sub_eq hk X P μ hmean_i ω]
      constructor <;> intro h <;> linarith
    rw [h_set]
    exact (hoeffding_empiricalMean_ge_le
      h_indep h_meas h_mem hab.le ht).trans h_exp
  · have h_set :
        {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω ≤ (1 + δ) * μ} =
          {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, (X i ω - ∫ ω', X i ω' ∂P) ≤ -(δ * (-μ))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, empiricalMean_sub_eq hk X P μ hmean_i ω]
      constructor <;> intro h <;> linarith
    rw [h_set]
    exact (hoeffding_empiricalMean_le_neg_le
      h_indep h_meas h_mem hab.le ht).trans h_exp

private def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_fairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := by
  refine ⟨?_⟩
  simp [fairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_fairCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [fairCoinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

private lemma fairCoinMeasure_singleton_ne_zero (b : Bool) : fairCoinMeasure {b} ≠ 0 := by
  cases b <;> simp [fairCoinMeasure]

/-- Counterexample showing that the nonnegative-expectation hypothesis in
`hoeffding_bounded_nonneg_expectation` cannot be omitted: on `Ω := Fin 2 → Bool` with product fair
coin measure, `k = 2`, `X i ω := if ω i then -1 else -1 / 2` (non-constant with mean `-3 / 4`),
`a = -1`, `b = 1`, and `δ = 1 / 2`, both `(1 ± δ) * μ` tail probabilities equal `1` while
`exp (-((δ * μ) / (b - a)) ^ 2 * k) < 1`. -/
theorem exists_hoeffding_bounded_negative_mean_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (k : ℕ)
      (X : Fin k → Ω → ℝ) (X₀ : Ω → ℝ) (a b δ : ℝ),
      Nontrivial Ω ∧ 0 < k ∧ Nontrivial (Fin k) ∧ a < b ∧ iIndepFun X P ∧
      (∀ i, AEMeasurable (X i) P) ∧ AEMeasurable X₀ P ∧
      (∀ i, Measure.map (X i) P = Measure.map X₀ P) ∧
      (∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b) ∧ δ ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ i, ∃ ω₁ ω₂, X i ω₁ ≠ X i ω₂) ∧
      (∀ i (c : ℝ), ¬ ∀ᵐ ω ∂P, X i ω = c) ∧
      Real.exp (-((δ * ∫ ω', X₀ ω' ∂P) / (b - a)) ^ 2 * (k : ℝ)) <
        P.real {ω | (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω ≤ (1 - δ) * ∫ ω', X₀ ω' ∂P} ∧
      Real.exp (-((δ * ∫ ω', X₀ ω' ∂P) / (b - a)) ^ 2 * (k : ℝ)) <
        P.real {ω | (1 + δ) * ∫ ω', X₀ ω' ∂P ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, X i ω} := by
  have h_coin : IsProbabilityMeasure fairCoinMeasure := isProbabilityMeasure_fairCoinMeasure
  let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ fairCoinMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  let f : Bool → ℝ := fun b ↦ if b then (-1 : ℝ) else (-1 / 2 : ℝ)
  have hf_meas : Measurable f := measurable_of_finite f
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ f (ω i)
  let X₀ : (Fin 2 → Bool) → ℝ := fun ω ↦ f (ω 0)
  have h_indep : iIndepFun X P :=
    iIndepFun_pi (X := fun _ ↦ f) fun _ ↦ hf_meas.aemeasurable
  have h_meas : ∀ i : Fin 2, AEMeasurable (X i) P :=
    fun i ↦ (hf_meas.comp (measurable_pi_apply i)).aemeasurable
  have h_meas₀ : AEMeasurable X₀ P :=
    (hf_meas.comp (measurable_pi_apply 0)).aemeasurable
  have h_dist : ∀ i : Fin 2, Measure.map (X i) P = Measure.map X₀ P := by
    intro i
    have hmp_i := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinMeasure) i
    have hmp_0 := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinMeasure) 0
    have hmap_i : Measure.map (X i) P = Measure.map f fairCoinMeasure := by
      change Measure.map (f ∘ fun ω : Fin 2 → Bool ↦ ω i) P = Measure.map f fairCoinMeasure
      rw [← Measure.map_map hf_meas (measurable_pi_apply i), hmp_i.map_eq]
    have hmap_0 : Measure.map X₀ P = Measure.map f fairCoinMeasure := by
      change Measure.map (f ∘ fun ω : Fin 2 → Bool ↦ ω 0) P = Measure.map f fairCoinMeasure
      rw [← Measure.map_map hf_meas (measurable_pi_apply 0), hmp_0.map_eq]
    rw [hmap_i, hmap_0]
  have h_mem : ∀ i : Fin 2, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [X, f]
      split_ifs <;> norm_num
  have h_nonconst : ∀ i : Fin 2, ∃ ω₁ ω₂ : Fin 2 → Bool, X i ω₁ ≠ X i ω₂ := fun i ↦ by
    refine ⟨fun _ ↦ true, fun _ ↦ false, ?_⟩
    norm_num [X, f]
  have h_not_ae_const : ∀ (i : Fin 2) (c : ℝ), ¬ ∀ᵐ ω ∂P, X i ω = c := by
    intro i c h_ae
    have hnull : P {ω | X i ω ≠ c} = 0 := ae_iff.mp h_ae
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinMeasure) i
    have h_pos_bool : ∀ b : Bool, P {ω : Fin 2 → Bool | ω i = b} ≠ 0 := by
      intro b
      have hpre : {ω : Fin 2 → Bool | ω i = b} = (fun ω : Fin 2 → Bool ↦ ω i) ⁻¹' {b} := rfl
      rw [hpre, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b),
        hmp.map_eq]
      exact fairCoinMeasure_singleton_ne_zero b
    by_cases hc : c = -1
    · have hsub : {ω : Fin 2 → Bool | ω i = false} ⊆ {ω | X i ω ≠ c} := by
        intro ω hω
        have hfalse : ω i = false := hω
        simp only [Set.mem_ofPred_eq, X, f, hfalse, Bool.false_eq_true, ↓reduceIte, hc, ne_eq]
        norm_num
      exact h_pos_bool false (measure_mono_null hsub hnull)
    · have hsub : {ω : Fin 2 → Bool | ω i = true} ⊆ {ω | X i ω ≠ c} := by
        intro ω hω
        have htrue : ω i = true := hω
        simp only [Set.mem_ofPred_eq, X, f, htrue, ↓reduceIte, ne_eq]
        exact Ne.symm hc
      exact h_pos_bool true (measure_mono_null hsub hnull)
  have h_int : ∫ ω', X₀ ω' ∂P = (-3 / 4 : ℝ) := by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ fairCoinMeasure) 0
    change ∫ ω', f (ω' 0) ∂P = -3 / 4
    rw [← integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable, hmp.map_eq,
      integral_fairCoinMeasure]
    norm_num [f]
  have h_rhs :
      Real.exp (-(((1 / 2 : ℝ) * ∫ ω', X₀ ω' ∂P) / (1 - -1 : ℝ)) ^ 2 * (2 : ℕ)) =
        Real.exp (-9 / 128 : ℝ) := by
    rw [h_int]
    congr 1
    norm_num
  have h_exp_lt : Real.exp (-9 / 128 : ℝ) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have h_lhs₁ :
      P.real {ω | ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, X i ω ≤ (1 - 1 / 2) * ∫ ω', X₀ ω' ∂P} = 1 := by
    have hset :
        {ω : Fin 2 → Bool |
            ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, X i ω ≤ (1 - 1 / 2) * ∫ ω', X₀ ω' ∂P} =
          Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.sum_univ_two, X, f, h_int]
      cases ω 0 <;> cases ω 1 <;> norm_num
    rw [hset, probReal_univ]
  have h_lhs₂ :
      P.real {ω | (1 + 1 / 2) * ∫ ω', X₀ ω' ∂P ≤ ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, X i ω} = 1 := by
    have hset :
        {ω : Fin 2 → Bool |
            (1 + 1 / 2) * ∫ ω', X₀ ω' ∂P ≤ ((2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 2, X i ω} =
          Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.sum_univ_two, X, f, h_int]
      cases ω 0 <;> cases ω 1 <;> norm_num
    rw [hset, probReal_univ]
  refine ⟨Fin 2 → Bool, inferInstance, P, hP, 2, X, X₀, -1, 1, 1 / 2, inferInstance,
    by norm_num, inferInstance, by norm_num, h_indep, h_meas, h_meas₀, h_dist, h_mem,
    ⟨by norm_num, by norm_num⟩, h_nonconst, h_not_ae_const, ?_, ?_⟩
  · rw [h_rhs, h_lhs₁]; exact h_exp_lt
  · rw [h_rhs, h_lhs₂]; exact h_exp_lt

end ProbabilityTheory

end
