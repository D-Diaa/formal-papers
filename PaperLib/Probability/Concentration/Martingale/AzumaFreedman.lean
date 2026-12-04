module

public import PaperLib.Probability.Concentration.Bennett
public import PaperLib.Probability.Martingale.Transform.Basic
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.Concentration
import PaperLib.Probability.Martingale.Transform.Isometry
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Probability.Moments.Azuma

/-!
# Azuma–Hoeffding and Sharp Bennett-Rate Freedman Inequalities

This module develops two foundational concentration inequalities for discrete-time real-valued
martingales and supermartingales on an arbitrary probability space `(Ω, m0, μ)` equipped with a
filtration `ℱ : Filtration ℕ m0`, without requiring regular conditional distributions or standard
Borel assumptions:

- **Conditional Hoeffding CGF bound for predictable asymmetric intervals**: for an integrable
  increment `D` with `μ[D | m] ≤ᵐ[μ] 0` trapped almost surely inside a predictable interval
  `[A, B]` of width `B - A ≤ c`, the conditional exponential moment satisfies
  `μ[fun ω ↦ Real.exp (lam * D ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (lam ^ 2 * c ^ 2 / 8)` for all
  `0 ≤ lam` (and for all `lam : ℝ` when `μ[D | m] =ᵐ[μ] 0`).
- **Azuma–Hoeffding inequalities**: inductive MGF domination for supermartingales with
  predictable asymmetric increment bounds, one-sided supermartingale tail decay
  `exp (-2 * t ^ 2 / ∑ k < n, c k ^ 2)`, two-sided martingale tail decay, and the classical
  symmetric-increment specialization `|M (k + 1) - M k| ≤ d k`.
- **Sharp Bennett-rate Freedman supermartingale and maximal inequalities**: using the Bennett
  exponential remainder `freedmanPsi b lam = bennettPhi (lam * b) / b ^ 2` across all `lam ≥ 0`
  (removing the Bernstein restriction `lam * b < 3` and the centering assumption `M 0 = 0`), we
  establish the exponential supermartingale `freedmanExpProcess`, finite-horizon and anytime-valid
  Bennett-rate Freedman inequalities, and the Bernstein-rate corollary.
- **Non-vacuity witness**: a concrete nontrivial martingale on `Bool` simultaneously witnessing
  the Azuma–Hoeffding and Bennett-rate Freedman hypotheses with strictly positive exceedance
  probabilities.

## Main declarations

- `ProbabilityTheory.MartingaleConc.condExp_exp_mul_le_of_predictable_Icc`,
  `ProbabilityTheory.MartingaleConc.condExp_exp_mul_le_of_predictable_Icc_martingale`: conditional
  Hoeffding CGF bounds for predictable asymmetric intervals.
- `ProbabilityTheory.MartingaleConc.integral_exp_mul_sub_zero_le_of_predictable_Icc`,
  `ProbabilityTheory.MartingaleConc.azuma_hoeffding_ge`,
  `ProbabilityTheory.MartingaleConc.azuma_hoeffding_abs_ge`,
  `ProbabilityTheory.MartingaleConc.azuma_hoeffding_abs_ge_of_abs_le`: Azuma–Hoeffding MGF and
  tail bounds.
- `ProbabilityTheory.MartingaleConc.freedmanPsi`,
  `ProbabilityTheory.MartingaleConc.freedmanExpProcess`,
  `ProbabilityTheory.MartingaleConc.freedman_supermartingale`,
  `ProbabilityTheory.MartingaleConc.freedman_inequality`,
  `ProbabilityTheory.MartingaleConc.freedman_inequality_bernstein`,
  `ProbabilityTheory.MartingaleConc.freedman_inequality_anytime`: Bennett-rate Freedman
  supermartingale, finite-horizon and anytime-valid tail bounds, and Bernstein corollary.
- `ProbabilityTheory.MartingaleConc.exists_nontrivial_azuma_freedman_witness`: non-degenerate
  witness on `Bool`.
-/

public section

noncomputable section

namespace ProbabilityTheory.MartingaleConc

open MeasureTheory Filter Finset

/-! ### Conditional Hoeffding CGF bound for predictable asymmetric intervals -/

section ConditionalHoeffding

private lemma exp_slope_nonneg {a b lam : ℝ} (hab : a < b) (hlam : 0 ≤ lam) :
    0 ≤ (Real.exp (lam * b) - Real.exp (lam * a)) / (b - a) :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab.le hlam)))
    (sub_pos.mpr hab).le

private lemma exp_slope_le {a b c lam : ℝ} (hab : a < b) (hbc : b ≤ c) (hlam : 0 ≤ lam) :
    (Real.exp (lam * b) - Real.exp (lam * a)) / (b - a) ≤ lam * Real.exp (lam * c) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 1 - Real.exp (-lam * (b - a)) ≤ lam * (b - a) := by
    have hexp := Real.add_one_le_exp (-lam * (b - a))
    linarith
  have h2 : Real.exp (lam * b) - Real.exp (lam * a) ≤ Real.exp (lam * b) * (lam * (b - a)) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (lam * b)).le
    have hEq : Real.exp (lam * b) * (1 - Real.exp (-lam * (b - a))) =
        Real.exp (lam * b) - Real.exp (lam * a) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    linarith
  have h3 : (Real.exp (lam * b) - Real.exp (lam * a)) / (b - a) ≤ lam * Real.exp (lam * b) := by
    rw [div_le_iff₀ hba]
    linarith
  exact h3.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbc hlam)) hlam)

private lemma ae_lower_nonpos_and_upper_le_width {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {D A B : Ω → ℝ}
    (hD_int : Integrable D μ) (hD_mean : μ[D | m] ≤ᵐ[μ] 0)
    (hA_meas : StronglyMeasurable[m] A) (hAB : ∀ᵐ ω ∂μ, A ω ≤ D ω ∧ D ω ≤ B ω)
    {c : ℝ} (hc0 : 0 ≤ c) (hwidth : ∀ᵐ ω ∂μ, B ω - A ω ≤ c) :
    (∀ᵐ ω ∂μ, A ω ≤ 0) ∧ (∀ᵐ ω ∂μ, D ω ≤ c) := by
  have hA_dom : ∀ᵐ ω ∂μ, ‖A ω‖ ≤ ‖D ω‖ + c := by
    filter_upwards [hAB, hwidth] with ω ⟨hAD, hDB⟩ hBA
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    have hD_abs := neg_abs_le (D ω)
    have hD_le := le_abs_self (D ω)
    constructor <;> linarith
  have hA_int : Integrable A μ :=
    Integrable.mono' (hD_int.norm.add (integrable_const c))
      (hA_meas.mono hm).aestronglyMeasurable hA_dom
  have hA_le_D : A ≤ᵐ[μ] D := by
    filter_upwards [hAB] with ω hω
    exact hω.1
  have hA_cond : μ[A | m] = A := condExp_of_stronglyMeasurable hm hA_meas hA_int
  have hA_nonpos : ∀ᵐ ω ∂μ, A ω ≤ 0 := by
    filter_upwards [condExp_mono hA_int hD_int hA_le_D, hD_mean] with ω h1 h2
    rw [hA_cond] at h1
    exact h1.trans h2
  have hD_le_c : ∀ᵐ ω ∂μ, D ω ≤ c := by
    filter_upwards [hA_nonpos, hAB, hwidth] with ω hA0 ⟨_, hDB⟩ hBA
    linarith
  exact ⟨hA_nonpos, hD_le_c⟩

/-- **Conditional Hoeffding CGF bound for predictable asymmetric intervals**: on a probability
space, if an integrable random variable `D` has nonpositive conditional expectation `μ[D | m] ≤ 0`
and lies almost surely inside a predictable (`m`-measurable) interval `[A, B]` of width at most
`c ≥ 0`, then for every `0 ≤ lam`,
`μ[fun ω ↦ Real.exp (lam * D ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (lam ^ 2 * c ^ 2 / 8)`. -/
theorem condExp_exp_mul_le_of_predictable_Icc {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {D A B : Ω → ℝ}
    (hD_int : Integrable D μ) (hD_mean : μ[D | m] ≤ᵐ[μ] 0)
    (hA_meas : StronglyMeasurable[m] A) (hB_meas : StronglyMeasurable[m] B)
    (hAB : ∀ᵐ ω ∂μ, A ω ≤ D ω ∧ D ω ≤ B ω)
    {c : ℝ} (hc0 : 0 ≤ c) (hwidth : ∀ᵐ ω ∂μ, B ω - A ω ≤ c)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ[fun ω ↦ Real.exp (lam * D ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  classical
  obtain ⟨hA_nonpos, hD_le_c⟩ :=
    ae_lower_nonpos_and_upper_le_width hm hD_int hD_mean hA_meas hAB hc0 hwidth
  let S : Set Ω := {ω | A ω ≤ 0 ∧ 0 < B ω ∧ -c ≤ A ω ∧ B ω ≤ c ∧ B ω - A ω ≤ c}
  have hS_meas : MeasurableSet[m] S := by
    have hAm : Measurable[m] A := hA_meas.measurable
    have hBm : Measurable[m] B := hB_meas.measurable
    have h1 : MeasurableSet[m] {ω | A ω ≤ 0} := measurableSet_le hAm measurable_const
    have h2 : MeasurableSet[m] {ω | 0 < B ω} := measurableSet_lt measurable_const hBm
    have h3 : MeasurableSet[m] {ω | -c ≤ A ω} := measurableSet_le measurable_const hAm
    have h4 : MeasurableSet[m] {ω | B ω ≤ c} := measurableSet_le hBm measurable_const
    have h5 : MeasurableSet[m] {ω | B ω - A ω ≤ c} :=
      measurableSet_le (hBm.sub hAm) measurable_const
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  let slopeRaw : Ω → ℝ := fun ω ↦ (Real.exp (lam * B ω) - Real.exp (lam * A ω)) / (B ω - A ω)
  let intRaw : Ω → ℝ :=
    fun ω ↦ (B ω * Real.exp (lam * A ω) - A ω * Real.exp (lam * B ω)) / (B ω - A ω)
  let slope : Ω → ℝ := fun ω ↦ if ω ∈ S then slopeRaw ω else 0
  let intercept : Ω → ℝ := fun ω ↦ if ω ∈ S then intRaw ω else 1
  have hExpA : StronglyMeasurable[m] (fun ω ↦ Real.exp (lam * A ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable (hA_meas.const_mul lam)
  have hExpB : StronglyMeasurable[m] (fun ω ↦ Real.exp (lam * B ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable (hB_meas.const_mul lam)
  have hslope_meas : StronglyMeasurable[m] slope :=
    StronglyMeasurable.ite hS_meas ((hExpB.sub hExpA).div (hB_meas.sub hA_meas))
      stronglyMeasurable_const
  have hint_meas : StronglyMeasurable[m] intercept :=
    StronglyMeasurable.ite hS_meas
      (((hB_meas.mul hExpA).sub (hA_meas.mul hExpB)).div (hB_meas.sub hA_meas))
      stronglyMeasurable_const
  have hslope_nonneg : ∀ ω, 0 ≤ slope ω := fun ω ↦ by
    dsimp only [slope]
    split_ifs with hω
    · exact exp_slope_nonneg (hω.1.trans_lt hω.2.1) hlam
    · exact le_rfl
  have hslope_le : ∀ ω, slope ω ≤ lam * Real.exp (lam * c) := fun ω ↦ by
    dsimp only [slope]
    split_ifs with hω
    · exact exp_slope_le (hω.1.trans_lt hω.2.1) hω.2.2.2.1 hlam
    · positivity
  have hint_nonneg : ∀ ω, 0 ≤ intercept ω := fun ω ↦ by
    dsimp only [intercept]
    split_ifs with hω
    · have hba : 0 < B ω - A ω := sub_pos.mpr (hω.1.trans_lt hω.2.1)
      have h1 : 0 ≤ B ω * Real.exp (lam * A ω) := mul_nonneg hω.2.1.le (Real.exp_pos _).le
      have h2 : 0 ≤ -A ω * Real.exp (lam * B ω) :=
        mul_nonneg (neg_nonneg.mpr hω.1) (Real.exp_pos _).le
      dsimp only [intRaw]
      exact div_nonneg (by linarith) hba.le
    · exact zero_le_one
  have hint_le : ∀ ω, intercept ω ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := fun ω ↦ by
    dsimp only [intercept]
    split_ifs with hω
    · have hab : A ω < B ω := hω.1.trans_lt hω.2.1
      have hchord := TauCeti.Probability.chord_le_exp hω.1 hω.2.1.le hab lam
      refine hchord.trans (Real.exp_le_exp.mpr ?_)
      have hnn : ((‖B ω - A ω‖₊ : ℝ)) = B ω - A ω := by
        rw [coe_nnNorm, Real.norm_of_nonneg (sub_pos.mpr hab).le]
      rw [hnn]
      have hsq : (B ω - A ω) ^ 2 ≤ c ^ 2 := by
        have hba0 : 0 ≤ B ω - A ω := (sub_pos.mpr hab).le
        nlinarith [hω.2.2.2.2]
      have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
      nlinarith
    · rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
  have hExpD_int : Integrable (fun ω ↦ Real.exp (lam * D ω)) μ := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * D ω)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable (hD_int.aestronglyMeasurable.const_mul lam)
    refine Integrable.of_bound hmeas (Real.exp (lam * c)) ?_
    filter_upwards [hD_le_c] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hω hlam
  have hint_int : Integrable intercept μ := by
    refine Integrable.of_bound (hint_meas.mono hm).aestronglyMeasurable
      (Real.exp (lam ^ 2 * c ^ 2 / 8)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hint_nonneg ω)]
    exact hint_le ω
  have hslopeD_int : Integrable (fun ω ↦ slope ω * D ω) μ := by
    refine hD_int.bdd_mul (c := lam * Real.exp (lam * c))
      (hslope_meas.mono hm).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hslope_nonneg ω)]
    exact hslope_le ω
  have hbound : (fun ω ↦ Real.exp (lam * D ω)) ≤ᵐ[μ] fun ω ↦ intercept ω + slope ω * D ω := by
    filter_upwards [hA_nonpos, hAB, hwidth] with ω hA0 ⟨hAD, hDB⟩ hBA
    by_cases hBpos : 0 < B ω
    · have hmem : ω ∈ S := ⟨hA0, hBpos, by linarith, by linarith, hBA⟩
      have hab : A ω < B ω := hA0.trans_lt hBpos
      simpa only [intercept, slope, hmem, ite_true] using
        Real.exp_mul_le_add_mul hab ⟨hAD, hDB⟩ lam
    · have hnot : ω ∉ S := fun hmem ↦ hBpos hmem.2.1
      have hB0 : B ω ≤ 0 := not_lt.mp hBpos
      have hD0 : D ω ≤ 0 := hDB.trans hB0
      simp only [intercept, slope, hnot, ite_false, zero_mul, add_zero]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hlam hD0)
  have hmono := condExp_mono (m := m) hExpD_int (hint_int.add hslopeD_int) hbound
  have hadd := condExp_add hint_int hslopeD_int m
  have hint_ce : μ[intercept | m] = intercept :=
    condExp_of_stronglyMeasurable hm hint_meas hint_int
  have hmul_ce : μ[fun ω ↦ slope ω * D ω | m] =ᵐ[μ] fun ω ↦ slope ω * μ[D | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hslope_meas hslopeD_int hD_int
  filter_upwards [hmono, hadd, hmul_ce, hD_mean] with ω h1 h2 h3 h4
  rw [h2, Pi.add_apply, hint_ce, h3] at h1
  have hprod_nonpos : slope ω * μ[D | m] ω ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hslope_nonneg ω) h4
  exact (h1.trans (by linarith)).trans (hint_le ω)

/-- **Two-sided conditional Hoeffding CGF bound for conditionally centered increments**: when
`μ[D | m] =ᵐ[μ] 0`, the conditional Hoeffding bound for predictable asymmetric intervals `[A, B]`
of width `B - A ≤ c` holds for every real parameter `lam : ℝ`. -/
theorem condExp_exp_mul_le_of_predictable_Icc_martingale {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {D A B : Ω → ℝ}
    (hD_int : Integrable D μ) (hD_mean : μ[D | m] =ᵐ[μ] 0)
    (hA_meas : StronglyMeasurable[m] A) (hB_meas : StronglyMeasurable[m] B)
    (hAB : ∀ᵐ ω ∂μ, A ω ≤ D ω ∧ D ω ≤ B ω)
    {c : ℝ} (hc0 : 0 ≤ c) (hwidth : ∀ᵐ ω ∂μ, B ω - A ω ≤ c) (lam : ℝ) :
    μ[fun ω ↦ Real.exp (lam * D ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  rcases le_total 0 lam with hlam | hlam
  · exact condExp_exp_mul_le_of_predictable_Icc hm hD_int hD_mean.le hA_meas hB_meas hAB hc0
      hwidth hlam
  · have hneg_mean : μ[-D | m] ≤ᵐ[μ] 0 := by
      filter_upwards [condExp_neg D m, hD_mean] with ω h1 h2
      rw [h1, Pi.neg_apply, h2, Pi.zero_apply, neg_zero]
    have hneg_AB : ∀ᵐ ω ∂μ, (-B) ω ≤ (-D) ω ∧ (-D) ω ≤ (-A) ω := by
      filter_upwards [hAB] with ω ⟨h1, h2⟩
      exact ⟨neg_le_neg h2, neg_le_neg h1⟩
    have hneg_width : ∀ᵐ ω ∂μ, (-A) ω - (-B) ω ≤ c := by
      filter_upwards [hwidth] with ω hω
      simpa only [Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub] using hω
    have hres := condExp_exp_mul_le_of_predictable_Icc hm hD_int.neg hneg_mean hB_meas.neg
      hA_meas.neg hneg_AB hc0 hneg_width (neg_nonneg.mpr hlam)
    have hfun : (fun ω ↦ Real.exp ((-lam) * (-D) ω)) = fun ω ↦ Real.exp (lam * D ω) := by
      ext ω
      simp only [Pi.neg_apply, mul_neg, neg_mul, neg_neg]
    rw [hfun, neg_sq] at hres
    exact hres

end ConditionalHoeffding

/-! ### Azuma–Hoeffding inequalities -/

section AzumaHoeffding

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma condExp_increment_le_zero [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) (k : ℕ) :
    μ[fun ω ↦ M (k + 1) ω - M k ω | ℱ k] ≤ᵐ[μ] 0 := by
  have hsub := condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k)
  have hMk : μ[M k | ℱ k] = M k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k) (hM.integrable k)
  filter_upwards [hsub, hM.condExp_ae_le (Nat.le_succ k)] with ω hs hle
  change μ[M (k + 1) - M k | ℱ k] ω ≤ 0
  rw [hs, Pi.sub_apply, hMk]
  linarith

private lemma ae_sub_zero_le_sum_width [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) {A B : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hAB_meas : ∀ k < n, StronglyMeasurable[ℱ k] (A k) ∧ StronglyMeasurable[ℱ k] (B k))
    (hAB : ∀ k < n, ∀ᵐ ω ∂μ, A k ω ≤ M (k + 1) ω - M k ω ∧ M (k + 1) ω - M k ω ≤ B k ω)
    (hc0 : ∀ k < n, 0 ≤ c k) (hwidth : ∀ k < n, ∀ᵐ ω ∂μ, B k ω - A k ω ≤ c k) :
    ∀ᵐ ω ∂μ, M n ω - M 0 ω ≤ ∑ k ∈ Finset.range n, c k := by
  induction n with
  | zero =>
    exact ae_of_all _ fun ω ↦ by simp
  | succ m ih =>
    have ihm := ih (fun k hk ↦ hAB_meas k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hAB k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hc0 k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hwidth k (Nat.lt_succ_of_lt hk))
    have hstep := (ae_lower_nonpos_and_upper_le_width (ℱ.le m)
      ((hM.integrable (m + 1)).sub (hM.integrable m)) (condExp_increment_le_zero hM m)
      (hAB_meas m (Nat.lt_succ_self m)).1 (hAB m (Nat.lt_succ_self m))
      (hc0 m (Nat.lt_succ_self m)) (hwidth m (Nat.lt_succ_self m))).2
    filter_upwards [ihm, hstep] with ω h1 h2
    simp only [Pi.sub_apply] at h2
    rw [Finset.sum_range_succ]
    linarith

private lemma integrable_exp_mul_sub_zero [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) {A B : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hAB_meas : ∀ k < n, StronglyMeasurable[ℱ k] (A k) ∧ StronglyMeasurable[ℱ k] (B k))
    (hAB : ∀ k < n, ∀ᵐ ω ∂μ, A k ω ≤ M (k + 1) ω - M k ω ∧ M (k + 1) ω - M k ω ≤ B k ω)
    (hc0 : ∀ k < n, 0 ≤ c k) (hwidth : ∀ k < n, ∀ᵐ ω ∂μ, B k ω - A k ω ≤ c k)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun ω ↦ Real.exp (lam * (M n ω - M 0 ω))) μ := by
  have hmeas : StronglyMeasurable (fun ω ↦ Real.exp (lam * (M n ω - M 0 ω))) :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((((hM.stronglyMeasurable n).mono (ℱ.le n)).sub
        ((hM.stronglyMeasurable 0).mono (ℱ.le 0))).const_mul lam)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.exp (lam * ∑ k ∈ Finset.range n, c k)) ?_
  filter_upwards [ae_sub_zero_le_sum_width hM n hAB_meas hAB hc0 hwidth] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left hω hlam

/-- **Azuma–Hoeffding exponential moment bound**: for a supermartingale `M` whose increments
`M (k + 1) - M k` lie almost surely in predictable intervals `[A k, B k]` of widths `≤ c k`,
the exponential moment at time `n` is bounded by `exp (lam ^ 2 * (∑ k < n, c k ^ 2) / 8)` for
every `0 ≤ lam`. -/
theorem integral_exp_mul_sub_zero_le_of_predictable_Icc [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) {A B : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hAB_meas : ∀ k < n, StronglyMeasurable[ℱ k] (A k) ∧ StronglyMeasurable[ℱ k] (B k))
    (hAB : ∀ k < n, ∀ᵐ ω ∂μ, A k ω ≤ M (k + 1) ω - M k ω ∧ M (k + 1) ω - M k ω ≤ B k ω)
    (hc0 : ∀ k < n, 0 ≤ c k) (hwidth : ∀ k < n, ∀ᵐ ω ∂μ, B k ω - A k ω ≤ c k)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (lam * (M n ω - M 0 ω)) ∂μ ≤
      Real.exp (lam ^ 2 * (∑ k ∈ Finset.range n, c k ^ 2) / 8) := by
  induction n with
  | zero =>
    simp [probReal_univ]
  | succ m ih =>
    have hAB_meas' := fun k hk ↦ hAB_meas k (Nat.lt_succ_of_lt hk)
    have hAB' := fun k hk ↦ hAB k (Nat.lt_succ_of_lt hk)
    have hc0' := fun k hk ↦ hc0 k (Nat.lt_succ_of_lt hk)
    have hwidth' := fun k hk ↦ hwidth k (Nat.lt_succ_of_lt hk)
    let W : Ω → ℝ := fun ω ↦ Real.exp (lam * (M m ω - M 0 ω))
    let G : Ω → ℝ := fun ω ↦ Real.exp (lam * (M (m + 1) ω - M m ω))
    have hfact : (fun ω ↦ Real.exp (lam * (M (m + 1) ω - M 0 ω))) = W * G := by
      ext ω
      simp only [W, G, Pi.mul_apply, ← Real.exp_add]
      congr 1
      ring
    have hW_meas : StronglyMeasurable[ℱ m] W :=
      Real.continuous_exp.comp_stronglyMeasurable
        (((hM.stronglyMeasurable m).sub
          ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le m)))).const_mul lam)
    have hW_int : Integrable W μ :=
      integrable_exp_mul_sub_zero hM m hAB_meas' hAB' hc0' hwidth' hlam
    have hWG_int : Integrable (W * G) μ := by
      rw [← hfact]
      exact integrable_exp_mul_sub_zero hM (m + 1) hAB_meas hAB hc0 hwidth hlam
    have hG_le : ∀ᵐ ω ∂μ, M (m + 1) ω - M m ω ≤ c m :=
      (ae_lower_nonpos_and_upper_le_width (ℱ.le m)
        ((hM.integrable (m + 1)).sub (hM.integrable m)) (condExp_increment_le_zero hM m)
        (hAB_meas m (Nat.lt_succ_self m)).1 (hAB m (Nat.lt_succ_self m))
        (hc0 m (Nat.lt_succ_self m)) (hwidth m (Nat.lt_succ_self m))).2
    have hG_int : Integrable G μ := by
      have hGm : StronglyMeasurable G :=
        Real.continuous_exp.comp_stronglyMeasurable
          ((((hM.stronglyMeasurable (m + 1)).mono (ℱ.le (m + 1))).sub
            ((hM.stronglyMeasurable m).mono (ℱ.le m))).const_mul lam)
      refine Integrable.of_bound hGm.aestronglyMeasurable (Real.exp (lam * c m)) ?_
      filter_upwards [hG_le] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hω hlam
    have hpull : μ[W * G | ℱ m] =ᵐ[μ] W * μ[G | ℱ m] :=
      condExp_mul_of_stronglyMeasurable_left hW_meas hWG_int hG_int
    have hcond : μ[G | ℱ m] ≤ᵐ[μ] fun _ ↦ Real.exp (lam ^ 2 * c m ^ 2 / 8) :=
      condExp_exp_mul_le_of_predictable_Icc (ℱ.le m)
        ((hM.integrable (m + 1)).sub (hM.integrable m)) (condExp_increment_le_zero hM m)
        (hAB_meas m (Nat.lt_succ_self m)).1 (hAB_meas m (Nat.lt_succ_self m)).2
        (hAB m (Nat.lt_succ_self m)) (hc0 m (Nat.lt_succ_self m))
        (hwidth m (Nat.lt_succ_self m)) hlam
    have hae : μ[W * G | ℱ m] ≤ᵐ[μ] fun ω ↦ W ω * Real.exp (lam ^ 2 * c m ^ 2 / 8) := by
      filter_upwards [hpull, hcond] with ω hp hc
      rw [hp, Pi.mul_apply]
      exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    have hstep : ∫ ω, (W * G) ω ∂μ ≤
        (∫ ω, W ω ∂μ) * Real.exp (lam ^ 2 * c m ^ 2 / 8) := by
      rw [← integral_condExp (ℱ.le m)]
      calc ∫ ω, μ[W * G | ℱ m] ω ∂μ
          ≤ ∫ ω, W ω * Real.exp (lam ^ 2 * c m ^ 2 / 8) ∂μ :=
            integral_mono_ae integrable_condExp (hW_int.mul_const _) hae
        _ = (∫ ω, W ω ∂μ) * Real.exp (lam ^ 2 * c m ^ 2 / 8) :=
            integral_mul_const _ _
    have hih := ih hAB_meas' hAB' hc0' hwidth'
    rw [hfact]
    calc ∫ ω, (W * G) ω ∂μ
        ≤ (∫ ω, W ω ∂μ) * Real.exp (lam ^ 2 * c m ^ 2 / 8) := hstep
      _ ≤ Real.exp (lam ^ 2 * (∑ k ∈ Finset.range m, c k ^ 2) / 8) *
            Real.exp (lam ^ 2 * c m ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hih (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * (∑ k ∈ Finset.range (m + 1), c k ^ 2) / 8) := by
          rw [← Real.exp_add, Finset.sum_range_succ]
          congr 1
          ring

/-- **One-sided Azuma–Hoeffding inequality for supermartingales** with predictable asymmetric
increment bounds `[A k, B k]` of width at most `c k`. -/
theorem azuma_hoeffding_ge [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) {A B : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hAB_meas : ∀ k < n, StronglyMeasurable[ℱ k] (A k) ∧ StronglyMeasurable[ℱ k] (B k))
    (hAB : ∀ k < n, ∀ᵐ ω ∂μ, A k ω ≤ M (k + 1) ω - M k ω ∧ M (k + 1) ω - M k ω ≤ B k ω)
    (hc0 : ∀ k < n, 0 ≤ c k) (hwidth : ∀ k < n, ∀ᵐ ω ∂μ, B k ω - A k ω ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ M n ω - M 0 ω} ≤ Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by
  let S : ℝ := ∑ k ∈ Finset.range n, c k ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ sq_nonneg (c k)
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hzero : -2 * t ^ 2 / S = 0 := by rw [← hS0, div_zero]
    rw [show ∑ k ∈ Finset.range n, c k ^ 2 = S from rfl, hzero, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · let lam : ℝ := 4 * t / S
    have hlam : 0 ≤ lam := div_nonneg (by linarith) hSpos.le
    let E : Set Ω := {ω | t ≤ M n ω - M 0 ω}
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const
        (((hM.stronglyMeasurable n).mono (ℱ.le n)).measurable.sub
          ((hM.stronglyMeasurable 0).mono (ℱ.le 0)).measurable)
    have hint : Integrable (fun ω ↦ Real.exp (lam * (M n ω - M 0 ω))) μ :=
      integrable_exp_mul_sub_zero hM n hAB_meas hAB hc0 hwidth hlam
    have hmgf : ∫ ω, Real.exp (lam * (M n ω - M 0 ω)) ∂μ ≤ Real.exp (lam ^ 2 * S / 8) :=
      integral_exp_mul_sub_zero_le_of_predictable_Icc hM n hAB_meas hAB hc0 hwidth hlam
    have hmarkov : Real.exp (lam * t) * μ.real E ≤
        ∫ ω, Real.exp (lam * (M n ω - M 0 ω)) ∂μ := by
      calc Real.exp (lam * t) * μ.real E
          = ∫ _ in E, Real.exp (lam * t) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in E, Real.exp (lam * (M n ω - M 0 ω)) ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hE_meas ?_
            intro ω hω
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
        _ ≤ ∫ ω, Real.exp (lam * (M n ω - M 0 ω)) ∂μ :=
            setIntegral_le_integral hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    have hdiv : μ.real E ≤ Real.exp (lam ^ 2 * S / 8) / Real.exp (lam * t) :=
      (le_div_iff₀' (Real.exp_pos (lam * t))).mpr (hmarkov.trans hmgf)
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    change lam ^ 2 * S / 8 - lam * t = -2 * t ^ 2 / S
    dsimp only [lam]
    have hSne : S ≠ 0 := hSpos.ne'
    field_simp [hSne]
    ring

/-- **Two-sided Azuma–Hoeffding inequality for martingales** with predictable asymmetric increment
bounds `[A k, B k]` of width at most `c k`. -/
theorem azuma_hoeffding_abs_ge [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {A B : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hAB_meas : ∀ k < n, StronglyMeasurable[ℱ k] (A k) ∧ StronglyMeasurable[ℱ k] (B k))
    (hAB : ∀ k < n, ∀ᵐ ω ∂μ, A k ω ≤ M (k + 1) ω - M k ω ∧ M (k + 1) ω - M k ω ≤ B k ω)
    (hc0 : ∀ k < n, 0 ≤ c k) (hwidth : ∀ k < n, ∀ᵐ ω ∂μ, B k ω - A k ω ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |M n ω - M 0 ω|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by
  have hpos := azuma_hoeffding_ge hM.supermartingale n hAB_meas hAB hc0 hwidth ht
  have hneg := azuma_hoeffding_ge hM.neg.supermartingale (A := fun k ω ↦ -B k ω)
    (B := fun k ω ↦ -A k ω) n (fun k hk ↦ ⟨(hAB_meas k hk).2.neg, (hAB_meas k hk).1.neg⟩)
    (fun k hk ↦ by
      filter_upwards [hAB k hk] with ω ⟨h1, h2⟩
      simp only [Pi.neg_apply]
      constructor <;> linarith)
    hc0 (fun k hk ↦ by
      filter_upwards [hwidth k hk] with ω hω
      linarith) ht
  have hsub : {ω | t ≤ |M n ω - M 0 ω|} ⊆
      {ω | t ≤ M n ω - M 0 ω} ∪ {ω | t ≤ (-M) n ω - (-M) 0 ω} := by
    intro ω hω
    change t ≤ |M n ω - M 0 ω| at hω
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by
        change t ≤ (-M) n ω - (-M) 0 ω
        simp only [Pi.neg_apply]
        linarith)
  calc μ.real {ω | t ≤ |M n ω - M 0 ω|}
      ≤ μ.real ({ω | t ≤ M n ω - M 0 ω} ∪ {ω | t ≤ (-M) n ω - (-M) 0 ω}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ M n ω - M 0 ω} + μ.real {ω | t ≤ (-M) n ω - (-M) 0 ω} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) +
          Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := add_le_add hpos hneg
    _ = 2 * Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by ring

/-- **Symmetric Azuma–Hoeffding inequality for martingales**: if `|M (k + 1) - M k| ≤ d k` almost
surely for all `k < n`, then
`μ.real {ω | t ≤ |M n ω - M 0 ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * ∑ k ∈ Finset.range n, d k ^ 2))`.
-/
theorem azuma_hoeffding_abs_ge_of_abs_le [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) {d : ℕ → ℝ} (n : ℕ) (hd0 : ∀ k < n, 0 ≤ d k)
    (hd : ∀ k < n, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ d k) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |M n ω - M 0 ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ k ∈ Finset.range n, d k ^ 2)) := by
  have h := azuma_hoeffding_abs_ge hM (A := fun k _ ↦ -d k) (B := fun k _ ↦ d k)
    (c := fun k ↦ 2 * d k) n
    (fun _ _ ↦ ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩)
    (fun k hk ↦ by
      filter_upwards [hd k hk] with ω hω
      exact abs_le.mp hω)
    (fun k hk ↦ by linarith [hd0 k hk])
    (fun k _ ↦ ae_of_all _ fun _ ↦ by linarith) ht
  refine h.trans_eq ?_
  have hsum : ∑ k ∈ Finset.range n, (2 * d k) ^ 2 = 4 * ∑ k ∈ Finset.range n, d k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  congr 2
  by_cases hS : ∑ k ∈ Finset.range n, d k ^ 2 = 0
  · simp [hS]
  · field_simp [hS]
    ring

end AzumaHoeffding

/-! ### Sharp Bennett-rate Freedman supermartingale and maximal inequalities -/

section Freedman

/-- Bennett-rate Freedman cumulant factor `ψ_b(λ) = (exp (λ b) - λ b - 1) / b ^ 2`. -/
def freedmanPsi (b lam : ℝ) : ℝ :=
  ProbabilityTheory.bennettPhi (lam * b) / b ^ 2

/-- Definitional unfolding of `freedmanPsi`. -/
theorem freedmanPsi_def (b lam : ℝ) :
    freedmanPsi b lam = ProbabilityTheory.bennettPhi (lam * b) / b ^ 2 := by
  rfl

/-- At `lam = 0`, the Bennett-rate Freedman cumulant factor vanishes. -/
@[simp, grind =]
theorem freedmanPsi_zero_right (b : ℝ) : freedmanPsi b 0 = 0 := by
  simp [freedmanPsi_def]

/-- Nonnegativity of the Bennett-rate Freedman cumulant factor for all real `b` and `lam`. -/
theorem freedmanPsi_nonneg (b lam : ℝ) : 0 ≤ freedmanPsi b lam := by
  rw [freedmanPsi_def]
  exact div_nonneg (ProbabilityTheory.bennettPhi_nonneg _) (sq_nonneg b)

/-- Bennett-rate Freedman exponential process
`Z_n(ω) = exp (lam * (M n ω - M 0 ω) - freedmanPsi b lam * ⟨M⟩_n(ω))`. -/
def freedmanExpProcess {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b lam : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (lam * (M n ω - M 0 ω) - freedmanPsi b lam * predictableQuadVariation M ℱ μ n ω)

/-- Definitional unfolding of `freedmanExpProcess`. -/
theorem freedmanExpProcess_def {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b lam : ℝ) (n : ℕ) (ω : Ω) :
    freedmanExpProcess M ℱ μ b lam n ω =
      Real.exp (lam * (M n ω - M 0 ω) -
        freedmanPsi b lam * predictableQuadVariation M ℱ μ n ω) := by
  rfl

/-- At time `0`, `freedmanExpProcess` equals `1` identically (without requiring `M 0 = 0`). -/
@[simp, grind =]
theorem freedmanExpProcess_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b lam : ℝ) (ω : Ω) :
    freedmanExpProcess M ℱ μ b lam 0 ω = 1 := by
  simp [freedmanExpProcess_def]

/-- At parameter `lam = 0`, `freedmanExpProcess` equals `1` identically. -/
@[simp, grind =]
theorem freedmanExpProcess_zero_right {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b : ℝ) (n : ℕ) (ω : Ω) :
    freedmanExpProcess M ℱ μ b 0 n ω = 1 := by
  simp [freedmanExpProcess_def]

/-- Strict positivity of `freedmanExpProcess`. -/
theorem freedmanExpProcess_pos {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b lam : ℝ) (n : ℕ) (ω : Ω) :
    0 < freedmanExpProcess M ℱ μ b lam n ω := by
  rw [freedmanExpProcess_def]
  exact Real.exp_pos _

/-- Nonnegativity of `freedmanExpProcess`. -/
theorem freedmanExpProcess_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (b lam : ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ freedmanExpProcess M ℱ μ b lam n ω :=
  (freedmanExpProcess_pos M ℱ μ b lam n ω).le

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

private lemma ae_sub_zero_le_nat_mul {M : ℕ → Ω → ℝ} {b : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b) (n : ℕ) :
    ∀ᵐ ω ∂μ, M n ω - M 0 ω ≤ n * b := by
  induction n with
  | zero =>
    exact ae_of_all _ fun ω ↦ by simp
  | succ k ih =>
    filter_upwards [ih, hb k] with ω h1 h2
    push_cast
    linarith

private lemma stronglyAdapted_freedmanExpProcess {M : ℕ → Ω → ℝ}
    (hM : StronglyAdapted ℱ M) (b lam : ℝ) :
    StronglyAdapted ℱ (freedmanExpProcess M ℱ μ b lam) := fun n ↦ by
  have hM0n : StronglyMeasurable[ℱ n] (M 0) := (hM 0).mono (ℱ.mono (Nat.zero_le n))
  have hexp : StronglyMeasurable[ℱ n]
      (fun ω ↦ lam * (M n ω - M 0 ω) - freedmanPsi b lam * predictableQuadVariation M ℱ μ n ω) :=
    (((hM n).sub hM0n).const_mul lam).sub
      ((stronglyAdapted_predictableQuadVariation M ℱ μ n).const_mul (freedmanPsi b lam))
  exact Real.continuous_exp.comp_stronglyMeasurable hexp

private lemma ae_freedmanExpProcess_le_exp {M : ℕ → Ω → ℝ} {b lam : ℝ}
    (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b) (hlam : 0 ≤ lam) (n : ℕ) :
    ∀ᵐ ω ∂μ, freedmanExpProcess M ℱ μ b lam n ω ≤ Real.exp (n * (lam * b)) := by
  have hψ : 0 ≤ freedmanPsi b lam := freedmanPsi_nonneg b lam
  filter_upwards [ae_sub_zero_le_nat_mul hb n,
    ae_nonneg_predictableQuadVariation M ℱ μ] with ω hMn hVn
  rw [freedmanExpProcess_def, Real.exp_le_exp]
  have h1 : lam * (M n ω - M 0 ω) ≤ lam * (n * b) := mul_le_mul_of_nonneg_left hMn hlam
  have h2 : 0 ≤ freedmanPsi b lam * predictableQuadVariation M ℱ μ n ω := mul_nonneg hψ (hVn n)
  linarith

/-- **Sharp Bennett-rate Freedman supermartingale**: on a probability space, if `M` is a
square-integrable supermartingale with one-step increments `M (k + 1) - M k ≤ b` almost surely
(`0 < b`), then for every `0 ≤ lam`, `freedmanExpProcess M ℱ μ b lam` is a supermartingale with
respect to `(ℱ, μ)`. -/
theorem freedman_supermartingale [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) {b lam : ℝ} (hb0 : 0 < b)
    (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b) (hlam : 0 ≤ lam) :
    Supermartingale (freedmanExpProcess M ℱ μ b lam) ℱ μ := by
  let Z := freedmanExpProcess M ℱ μ b lam
  have hadp : StronglyAdapted ℱ Z := stronglyAdapted_freedmanExpProcess hM.stronglyAdapted b lam
  have hintZ : ∀ n, Integrable (Z n) μ := fun n ↦ by
    refine Integrable.of_bound ((hadp n).mono (ℱ.le n)).aestronglyMeasurable
      (Real.exp (n * (lam * b))) ?_
    filter_upwards [ae_freedmanExpProcess_le_exp hb hlam n] with ω hω
    rw [Real.norm_of_nonneg (freedmanExpProcess_nonneg M ℱ μ b lam n ω)]
    exact hω
  refine supermartingale_nat hadp hintZ fun k ↦ ?_
  let v : Ω → ℝ := μ[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k]
  let W : Ω → ℝ := fun ω ↦ Z k ω * Real.exp (-freedmanPsi b lam * v ω)
  let G : Ω → ℝ := fun ω ↦ Real.exp (lam * (M (k + 1) ω - M k ω))
  have hv_meas : StronglyMeasurable[ℱ k] v := stronglyMeasurable_condExp
  have hW_meas : StronglyMeasurable[ℱ k] W :=
    (hadp k).mul (Real.continuous_exp.comp_stronglyMeasurable (hv_meas.const_mul _))
  have hfact : Z (k + 1) = W * G := by
    ext ω
    simp only [Z, W, G, v, Pi.mul_apply, freedmanExpProcess_def, predictableQuadVariation_succ]
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hG_meas : StronglyMeasurable G :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((((hM.stronglyMeasurable (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hM.stronglyMeasurable k).mono (ℱ.le k))).const_mul lam)
  have hG_bdd : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ Real.exp (lam * b) := by
    filter_upwards [hb k] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hω hlam
  have hG_int : Integrable G μ := Integrable.of_bound hG_meas.aestronglyMeasurable _ hG_bdd
  have hWG_int : Integrable (W * G) μ := by
    rw [← hfact]
    exact hintZ (k + 1)
  have hpull : μ[Z (k + 1) | ℱ k] =ᵐ[μ] W * μ[G | ℱ k] := by
    rw [hfact]
    exact condExp_mul_of_stronglyMeasurable_left hW_meas hWG_int hG_int
  let Δ : Ω → ℝ := fun ω ↦ M (k + 1) ω - M k ω
  have hΔ_int : Integrable Δ μ := (hM.integrable (k + 1)).sub (hM.integrable k)
  have hΔ2_int : Integrable (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) μ :=
    ((hL2 (k + 1)).sub (hL2 k)).integrable_norm_pow (by norm_num)
  let Q : Ω → ℝ := fun ω ↦ 1 + lam * Δ ω + freedmanPsi b lam * ‖M (k + 1) ω - M k ω‖ ^ 2
  have hQ_int : Integrable Q μ :=
    ((integrable_const 1).add (hΔ_int.const_mul lam)).add (hΔ2_int.const_mul (freedmanPsi b lam))
  have hbennett : G ≤ᵐ[μ] Q := by
    filter_upwards [hb k] with ω hω
    have hexp := ProbabilityTheory.exp_mul_le_one_add_mul_add_bennettPhi hb0 hlam hω
    have hsq : ‖M (k + 1) ω - M k ω‖ ^ 2 = (M (k + 1) ω - M k ω) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
    simpa only [G, Q, Δ, freedmanPsi_def, hsq] using hexp
  have hcond_le : μ[G | ℱ k] ≤ᵐ[μ] μ[Q | ℱ k] := condExp_mono hG_int hQ_int hbennett
  have hcond_Q : μ[Q | ℱ k] =ᵐ[μ] fun ω ↦ 1 + lam * μ[Δ | ℱ k] ω + freedmanPsi b lam * v ω := by
    have h12 : Integrable (fun ω ↦ 1 + lam * Δ ω) μ :=
      (integrable_const 1).add (hΔ_int.const_mul lam)
    have h3 : Integrable (fun ω ↦ freedmanPsi b lam * ‖M (k + 1) ω - M k ω‖ ^ 2) μ :=
      hΔ2_int.const_mul (freedmanPsi b lam)
    have ha1 := condExp_add h12 h3 (ℱ k)
    have ha2 := condExp_add (integrable_const (1 : ℝ)) (hΔ_int.const_mul lam) (ℱ k)
    have hc1 : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ k] = fun _ ↦ 1 := condExp_const (ℱ.le k) 1
    have hsΔ : μ[fun ω ↦ lam * Δ ω | ℱ k] =ᵐ[μ] lam • μ[Δ | ℱ k] := condExp_smul lam Δ (ℱ k)
    have hsv : μ[fun ω ↦ freedmanPsi b lam * ‖M (k + 1) ω - M k ω‖ ^ 2 | ℱ k] =ᵐ[μ]
        freedmanPsi b lam • v :=
      condExp_smul (freedmanPsi b lam) (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) (ℱ k)
    filter_upwards [ha1, ha2, hsΔ, hsv] with ω h_a1 h_a2 h_sΔ h_sv
    have h_a1' : μ[Q | ℱ k] ω = μ[(fun _ ↦ (1 : ℝ)) + fun ω ↦ lam * Δ ω | ℱ k] ω +
        μ[fun ω ↦ freedmanPsi b lam * ‖M (k + 1) ω - M k ω‖ ^ 2 | ℱ k] ω := h_a1
    have h_a2' : μ[(fun _ ↦ (1 : ℝ)) + fun ω ↦ lam * Δ ω | ℱ k] ω =
        1 + μ[fun ω ↦ lam * Δ ω | ℱ k] ω := by
      rw [h_a2, Pi.add_apply, hc1]
    simp only [Pi.smul_apply, smul_eq_mul] at h_sΔ h_sv
    rw [h_a1', h_a2', h_sΔ, h_sv]
  have hcond_Δ : μ[Δ | ℱ k] ≤ᵐ[μ] 0 := condExp_increment_le_zero hM k
  filter_upwards [hpull, hcond_le, hcond_Q, hcond_Δ] with ω hp hle hq hδ
  rw [hp, Pi.mul_apply]
  have hG_bound : μ[G | ℱ k] ω ≤ Real.exp (freedmanPsi b lam * v ω) := by
    have hlamδ : lam * μ[Δ | ℱ k] ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hδ
    have hlin : μ[G | ℱ k] ω ≤ freedmanPsi b lam * v ω + 1 := by linarith
    exact hlin.trans (Real.add_one_le_exp _)
  have hW_nonneg : 0 ≤ W ω :=
    mul_nonneg (freedmanExpProcess_nonneg M ℱ μ b lam k ω) (Real.exp_pos _).le
  calc W ω * μ[G | ℱ k] ω
      ≤ W ω * Real.exp (freedmanPsi b lam * v ω) :=
        mul_le_mul_of_nonneg_left hG_bound hW_nonneg
    _ = Z k ω * (Real.exp (-freedmanPsi b lam * v ω) * Real.exp (freedmanPsi b lam * v ω)) := by
        simp only [W, mul_assoc]
    _ = Z k ω := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

private lemma freedman_exponent_identity {b t σ2 : ℝ} (hb0 : 0 < b) (ht : 0 ≤ t) (hσ : 0 < σ2) :
    let lam : ℝ := Real.log (1 + b * t / σ2) / b
    0 ≤ lam ∧
      lam * t - freedmanPsi b lam * σ2 =
        (σ2 / b ^ 2) * ProbabilityTheory.bennettRate (b * t / σ2) := by
  intro lam
  have hu : 0 ≤ b * t / σ2 := div_nonneg (mul_nonneg hb0.le ht) hσ.le
  have hlam : 0 ≤ lam := div_nonneg (Real.log_nonneg (by linarith)) hb0.le
  refine ⟨hlam, ?_⟩
  have hlb : lam * b = Real.log (1 + b * t / σ2) := div_mul_cancel₀ _ hb0.ne'
  rw [freedmanPsi_def, hlb]
  have hduality := ProbabilityTheory.mul_sub_bennettPhi_log_one_add (u := b * t / σ2) (by linarith)
  rw [← hduality]
  dsimp only [lam]
  have hbne : b ≠ 0 := hb0.ne'
  have hσne : σ2 ≠ 0 := hσ.ne'
  field_simp [hbne, hσne]

/-- **Sharp finite-horizon Bennett-rate Freedman inequality**: for a square-integrable
supermartingale `M` with `M (k + 1) - M k ≤ b` almost surely (`0 < b`), for every horizon `n`,
threshold `0 ≤ t`, and variance proxy `0 < σ2`,
`μ.real {ω | ∃ k ≤ n, t ≤ M k ω - M 0 ω ∧ predictableQuadVariation M ℱ μ k ω ≤ σ2} ≤
Real.exp (-(σ2 / b ^ 2) * ProbabilityTheory.bennettRate (b * t / σ2))`. -/
theorem freedman_inequality [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b) (n : ℕ) {t σ2 : ℝ}
    (ht : 0 ≤ t) (hσ : 0 < σ2) :
    μ.real {ω | ∃ k ≤ n, t ≤ M k ω - M 0 ω ∧ predictableQuadVariation M ℱ μ k ω ≤ σ2} ≤
      Real.exp (-(σ2 / b ^ 2) * ProbabilityTheory.bennettRate (b * t / σ2)) := by
  let lam : ℝ := Real.log (1 + b * t / σ2) / b
  obtain ⟨hlam, hident⟩ := freedman_exponent_identity hb0 ht hσ
  have hZ := freedman_supermartingale hM hL2 hb0 hb hlam
  let l : ℝ := Real.exp ((σ2 / b ^ 2) * ProbabilityTheory.bennettRate (b * t / σ2))
  have hl : 0 < l := Real.exp_pos _
  have hsub :
      {ω | ∃ k ≤ n, t ≤ M k ω - M 0 ω ∧ predictableQuadVariation M ℱ μ k ω ≤ σ2} ⊆
        {ω | l ≤ partialSups (freedmanExpProcess M ℱ μ b lam) n ω} := by
    rintro ω ⟨k, hkn, hMk, hVk⟩
    have hk_le : l ≤ freedmanExpProcess M ℱ μ b lam k ω := by
      dsimp only [l]
      rw [freedmanExpProcess_def, Real.exp_le_exp, ← hident]
      have h1 : lam * t ≤ lam * (M k ω - M 0 ω) := mul_le_mul_of_nonneg_left hMk hlam
      have h2 : freedmanPsi b lam * predictableQuadVariation M ℱ μ k ω ≤
          freedmanPsi b lam * σ2 := mul_le_mul_of_nonneg_left hVk (freedmanPsi_nonneg b lam)
      linarith
    exact hk_le.trans (le_partialSups_of_le (freedmanExpProcess M ℱ μ b lam) hkn ω)
  have hZ0 : ∫ ω, freedmanExpProcess M ℱ μ b lam 0 ω ∂μ = 1 := by
    simp [probReal_univ]
  calc μ.real {ω | ∃ k ≤ n, t ≤ M k ω - M 0 ω ∧ predictableQuadVariation M ℱ μ k ω ≤ σ2}
      ≤ μ.real {ω | l ≤ partialSups (freedmanExpProcess M ℱ μ b lam) n ω} :=
        measureReal_mono hsub
    _ ≤ (∫ ω, freedmanExpProcess M ℱ μ b lam 0 ω ∂μ) / l :=
        hZ.measureReal_partialSups_ge_le
          (fun k ↦ ae_of_all _ (freedmanExpProcess_nonneg M ℱ μ b lam k)) n hl
    _ = Real.exp (-(σ2 / b ^ 2) * ProbabilityTheory.bennettRate (b * t / σ2)) := by
        rw [hZ0, one_div]
        dsimp only [l]
        rw [← Real.exp_neg, neg_mul]

/-- **Bernstein-rate finite-horizon Freedman corollary**: obtained directly from
`freedman_inequality` via the rate comparison `exp_neg_bennettRate_le_exp_neg_bernstein`. -/
theorem freedman_inequality_bernstein [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b) (n : ℕ) {t σ2 : ℝ}
    (ht : 0 ≤ t) (hσ : 0 < σ2) :
    μ.real {ω | ∃ k ≤ n, t ≤ M k ω - M 0 ω ∧ predictableQuadVariation M ℱ μ k ω ≤ σ2} ≤
      Real.exp (-t ^ 2 / (2 * (σ2 + b * t / 3))) :=
  (freedman_inequality hM hL2 hb0 hb n ht hσ).trans
    (ProbabilityTheory.exp_neg_bennettRate_le_exp_neg_bernstein hb0 hσ ht)

/-- **Anytime-valid Bennett-rate Freedman inequality**: uniformly over all `k : ℕ`,
`μ.real {ω | ∃ k : ℕ, t ≤ M k ω - M 0 ω ∧ predictableQuadVariation M ℱ μ k ω ≤ σ2} ≤
Real.exp (-(σ2 / b ^ 2) * ProbabilityTheory.bennettRate (b * t / σ2))`. -/
theorem freedman_inequality_anytime [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b) {t σ2 : ℝ} (ht : 0 ≤ t) (hσ : 0 < σ2) :
    μ.real {ω | ∃ k : ℕ, t ≤ M k ω - M 0 ω ∧ predictableQuadVariation M ℱ μ k ω ≤ σ2} ≤
      Real.exp (-(σ2 / b ^ 2) * ProbabilityTheory.bennettRate (b * t / σ2)) := by
  let lam : ℝ := Real.log (1 + b * t / σ2) / b
  obtain ⟨hlam, hident⟩ := freedman_exponent_identity hb0 ht hσ
  have hZ := freedman_supermartingale hM hL2 hb0 hb hlam
  let l : ℝ := Real.exp ((σ2 / b ^ 2) * ProbabilityTheory.bennettRate (b * t / σ2))
  have hl : 0 < l := Real.exp_pos _
  have hsub :
      {ω | ∃ k : ℕ, t ≤ M k ω - M 0 ω ∧ predictableQuadVariation M ℱ μ k ω ≤ σ2} ⊆
        {ω | ∃ k : ℕ, l ≤ freedmanExpProcess M ℱ μ b lam k ω} := by
    rintro ω ⟨k, hMk, hVk⟩
    refine ⟨k, ?_⟩
    dsimp only [l]
    rw [freedmanExpProcess_def, Real.exp_le_exp, ← hident]
    have h1 : lam * t ≤ lam * (M k ω - M 0 ω) := mul_le_mul_of_nonneg_left hMk hlam
    have h2 : freedmanPsi b lam * predictableQuadVariation M ℱ μ k ω ≤
        freedmanPsi b lam * σ2 := mul_le_mul_of_nonneg_left hVk (freedmanPsi_nonneg b lam)
    linarith
  have hZ0 : ∫ ω, freedmanExpProcess M ℱ μ b lam 0 ω ∂μ = 1 := by
    simp [probReal_univ]
  calc μ.real {ω | ∃ k : ℕ, t ≤ M k ω - M 0 ω ∧ predictableQuadVariation M ℱ μ k ω ≤ σ2}
      ≤ μ.real {ω | ∃ k : ℕ, l ≤ freedmanExpProcess M ℱ μ b lam k ω} :=
        measureReal_mono hsub
    _ ≤ (∫ ω, freedmanExpProcess M ℱ μ b lam 0 ω ∂μ) / l :=
        hZ.measureReal_exists_ge_le
          (fun k ↦ ae_of_all _ (freedmanExpProcess_nonneg M ℱ μ b lam k)) hl
    _ = Real.exp (-(σ2 / b ^ 2) * ProbabilityTheory.bennettRate (b * t / σ2)) := by
        rw [hZ0, one_div]
        dsimp only [l]
        rw [← Real.exp_neg, neg_mul]

end Freedman

/-! ### Non-degenerate witness -/

section Witness

/-- Concrete non-degenerate probability space and martingale on `Bool` (`fairCoinWalk` with respect
to `fairCoinFiltration` and the fair Bernoulli measure) simultaneously satisfying the hypotheses
and conclusions of both the Azuma–Hoeffding and Bennett-rate Freedman inequalities, with
`M 1 true ≠ M 1 false` and strictly positive exceedance probabilities. -/
theorem exists_nontrivial_azuma_freedman_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧
      Martingale M ℱ μ ∧
      (∀ n, MemLp (M n) 2 μ) ∧
      M 1 true ≠ M 1 false ∧
      (∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ 1) ∧
      0 < μ.real {ω | 1 ≤ |M 1 ω - M 0 ω|} ∧
      μ.real {ω | 1 ≤ |M 1 ω - M 0 ω|} ≤
        2 * Real.exp (-1 ^ 2 / (2 * ∑ _ ∈ Finset.range 1, (1 : ℝ) ^ 2)) ∧
      0 < μ.real {ω | ∃ k ≤ 1, 1 ≤ M k ω - M 0 ω ∧
        predictableQuadVariation M ℱ μ k ω ≤ 1} ∧
      μ.real {ω | ∃ k ≤ 1, 1 ≤ M k ω - M 0 ω ∧
        predictableQuadVariation M ℱ μ k ω ≤ 1} ≤
        Real.exp (-(1 / 1 ^ 2) * ProbabilityTheory.bennettRate (1 * 1 / 1)) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  have hM : Martingale fairCoinWalk fairCoinFiltration μ := martingale_fairCoinWalk
  have hL2 : ∀ n, MemLp (fairCoinWalk n) 2 μ := fun n ↦ by
    refine MemLp.of_bound
      ((hM.stronglyMeasurable n).mono (fairCoinFiltration.le n)).aestronglyMeasurable
      1 (ae_of_all _ fun b ↦ ?_)
    cases n <;> cases b <;> simp
  have habs : ∀ k, ∀ᵐ ω ∂μ, |fairCoinWalk (k + 1) ω - fairCoinWalk k ω| ≤ 1 := fun k ↦
    ae_of_all _ fun b ↦ by cases k <;> cases b <;> simp
  have hinc : ∀ k, ∀ᵐ ω ∂μ, fairCoinWalk (k + 1) ω - fairCoinWalk k ω ≤ 1 := fun k ↦ by
    filter_upwards [habs k] with ω hω
    exact (le_abs_self _).trans hω
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, hM, hL2,
    by simp only [fairCoinWalk_succ]; norm_num, habs, ?_, ?_, ?_, ?_⟩
  · have huniv : {ω : Bool | 1 ≤ |fairCoinWalk 1 ω - fairCoinWalk 0 ω|} = Set.univ := by
      ext b
      cases b <;> simp
    rw [huniv, probReal_univ]
    exact zero_lt_one
  · exact azuma_hoeffding_abs_ge_of_abs_le hM 1 (fun _ _ ↦ zero_le_one) (fun k _ ↦ habs k)
      zero_le_one
  · have hV1 : ∀ b, predictableQuadVariation fairCoinWalk fairCoinFiltration μ 1 b = 1 :=
      fun b ↦ by
        rw [predictableQuadVariation_succ, predictableQuadVariation_zero, zero_add]
        have hsq : (fun ω' : Bool ↦ ‖fairCoinWalk 1 ω' - fairCoinWalk 0 ω'‖ ^ 2) =
            fun _ ↦ (1 : ℝ) := by
          ext ω'
          cases ω' <;> simp
        rw [hsq, condExp_const (fairCoinFiltration.le 0) (1 : ℝ)]
    have hset : {ω : Bool | ∃ k ≤ 1, 1 ≤ fairCoinWalk k ω - fairCoinWalk 0 ω ∧
        predictableQuadVariation fairCoinWalk fairCoinFiltration μ k ω ≤ 1} = {true} := by
      ext b
      cases b with
      | false =>
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false,
          not_exists, not_and]
        intro k hk h
        interval_cases k <;> (simp at h; norm_num at h)
      | true =>
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
        refine ⟨1, le_rfl, ?_, (hV1 true).le⟩
        simp
    have hμ_true : μ.real {true} = 1 / 2 := by
      rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton true) (by simp) (by simp)]
    rw [hset, hμ_true]
    norm_num
  · exact freedman_inequality hM.supermartingale hL2 zero_lt_one hinc 1 zero_le_one zero_lt_one

end Witness

end ProbabilityTheory.MartingaleConc

end
