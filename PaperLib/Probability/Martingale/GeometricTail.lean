module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Adaptive Geometric Tail Bounds and Conditional Indicator Chernoff Inequalities

This module develops lower-tail concentration inequalities for sums of adaptively conditioned
indicators and one-based geometric trial counts (`ϑ = F + 1 ≥ 1`, matching Mathlib's 0-based
`ProbabilityTheory.geometricMeasure p`):

1. **Single-variable geometric lower-tail bounds**: for `p : unitInterval` with `0 < (p : ℝ)`,
   `(geometricMeasure p).real {k : ℕ | (k + 1 : ℝ) ≤ c} ≤ c * (p : ℝ)` for every `0 ≤ c`,
   and in particular `(geometricMeasure p).real {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p : ℝ))} ≤ 1 / 4`
   and `3 / 4 ≤ (geometricMeasure p).real {k : ℕ | 1 / (4 * (p : ℝ)) < (k + 1 : ℝ)}`.
2. **Adaptive exponential Chernoff bound for conditionally bounded indicators**: for any filtered
   probability space `(Ω, ℱ, μ)` and events `A : ℕ → Set Ω` with `A k ∈ ℱ (k + 1)` and
   `(fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k]` for `k < T`,
   `∫ ω, exp ((T : ℝ) / 2 - ∑ k ∈ Finset.range T, 1_{A k} ω) ∂μ ≤ 1`, yielding the exponential
   tail bound `μ.real {ω | ∑ k ∈ Finset.range T, 1_{A k} ω ≤ (T : ℝ) / 2 - t} ≤ exp (-t)` and
   quantile form `μ.real {ω | ∑ k ∈ Finset.range T, 1_{A k} ω ≤ (T : ℝ) / 2 + log δ} ≤ δ`.
3. **Adaptive geometric tail bound**: for adapted 1-based counts `ϑ : ℕ → Ω → ℕ` and predictable
   parameters `π : ℕ → Ω → unitInterval` (`0 < (π k ω : ℝ)` a.s.) satisfying the conditional
   geometric CDF bound `μ[1_{ϑ k ≤ n} | ℱ k] ≤ᵐ[μ] fun ω ↦ 1 - (1 - (π k ω : ℝ)) ^ n`,
   partitioning by the predictable floor `Nat.floor (1 / (4 * (π k ω : ℝ)))` reduces the adaptive
   threshold event `{1 / (4 * (π k ω : ℝ)) < (ϑ k ω : ℝ)}` to the `3 / 4` indicator Chernoff bound,
   along with 0-based `F` and conditional-PMF variants.
4. **Independent and i.i.d. geometric corollaries**: specialization to mutually independent
   `F : Fin T → Ω → ℕ` with `HasLaw (F k) (geometricMeasure q) μ` (and varying `q k`).
5. **Non-vacuity and sharpness witnesses**: concrete interior and boundary-equality witnesses on
   `geometricMeasure` and `Bool` products, sharpness of replacing `3 / 4` by any `p ∈ [0, 1 / 2)`
   for large `T`, and necessity of the `1 / 4` factor inside `1 / (4 * q)`.

## Main declarations

* `ProbabilityTheory.geometricMeasure_real_succ_le_nat_le_mul`,
  `ProbabilityTheory.geometricMeasure_real_succ_le_le_mul`,
  `ProbabilityTheory.geometricMeasure_real_succ_le_div_four_le`,
  `ProbabilityTheory.three_div_four_le_geometricMeasure_real_div_four_lt_succ`
* `ProbabilityTheory.integral_exp_half_sub_sum_indicator_le_one`,
  `ProbabilityTheory.measureReal_sum_indicator_le_sub_le_exp`,
  `ProbabilityTheory.measureReal_sum_indicator_le_add_log_le`
* `ProbabilityTheory.condExp_indicator_le_div_four_le`,
  `ProbabilityTheory.three_div_four_le_condExp_indicator_div_four_lt`,
  `ProbabilityTheory.condExp_indicator_le_ae_eq_of_condExp_singleton`,
  `ProbabilityTheory.measureReal_sum_gt_geometric_le_exp`,
  `ProbabilityTheory.measureReal_sum_gt_geometric_le`,
  `ProbabilityTheory.measureReal_sum_succ_gt_geometric_le`
* `ProbabilityTheory.iIndepFun.measureReal_sum_gt_geometric_le_of_varying`,
  `ProbabilityTheory.iIndepFun.measureReal_sum_gt_geometric_le`
* `ProbabilityTheory.exists_nontrivial_geometricMeasure_div_four_witness`,
  `ProbabilityTheory.exists_nontrivial_iIndepFun_geometric_tail_witness`,
  `ProbabilityTheory.exists_nontrivial_adaptive_indicator_witness`,
  `ProbabilityTheory.exists_bernoulli_lt_half_violating_chernoff_tail`,
  `ProbabilityTheory.exists_iid_geometric_larger_cutoff_violating_tail`
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Single-variable geometric trial lower-tail bounds -/

section SingleGeometric

private lemma one_sub_pow_le_nat_mul {p : ℝ} (hp1 : p ≤ 1) (N : ℕ) :
    1 - (1 - p) ^ N ≤ (N : ℝ) * p := by
  have hneg : -2 ≤ -p := by linarith
  have hbern := one_add_mul_le_pow hneg N
  have hsub : 1 + (N : ℝ) * (-p) ≤ (1 - p) ^ N := by
    simpa [sub_eq_add_neg] using hbern
  linarith

/-- For a nonzero success parameter `p : unitInterval` and natural cutoff `N`, the probability
that the one-based geometric trial count `k + 1` is at most `N` is bounded by `N * (p : ℝ)`. -/
theorem geometricMeasure_real_succ_le_nat_le_mul {p : unitInterval} (hp : 0 < (p : ℝ)) (N : ℕ) :
    (geometricMeasure p).real {k : ℕ | k + 1 ≤ N} ≤ (N : ℝ) * (p : ℝ) := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at hp
    exact lt_irrefl (0 : ℝ) hp
  cases N with
  | zero =>
    have hempty : {k : ℕ | k + 1 ≤ 0} = ∅ := by ext k; simp
    rw [hempty]
    simp
  | succ m =>
    have hset : {k : ℕ | k + 1 ≤ m + 1} = {k : ℕ | k ≤ m} := by
      ext k
      simp only [Set.mem_ofPred_eq, Nat.add_le_add_iff_right]
    rw [hset, TauCeti.Probability.geometricMeasure_real_Iic hp0 m]
    simpa only [Nat.cast_add, Nat.cast_one] using one_sub_pow_le_nat_mul p.2.2 (m + 1)

/-- For a nonzero success parameter `p : unitInterval` and any nonnegative real cutoff `c`,
the probability that the one-based geometric trial count `(k + 1 : ℝ)` is at most `c` is at most
`c * (p : ℝ)`. -/
theorem geometricMeasure_real_succ_le_le_mul {p : unitInterval} (hp : 0 < (p : ℝ))
    {c : ℝ} (hc : 0 ≤ c) :
    (geometricMeasure p).real {k : ℕ | (k + 1 : ℝ) ≤ c} ≤ c * (p : ℝ) := by
  have hset : {k : ℕ | (k + 1 : ℝ) ≤ c} = {k : ℕ | k + 1 ≤ Nat.floor c} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    have h := (Nat.le_floor_iff (a := c) (n := k + 1) hc).symm
    simpa only [Nat.cast_add, Nat.cast_one] using h
  rw [hset]
  refine (geometricMeasure_real_succ_le_nat_le_mul hp (Nat.floor c)).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.floor_le hc) hp.le

/-- **Single-variable geometric lower-tail bound**: for any `p : unitInterval` with
`0 < (p : ℝ)`, `(geometricMeasure p).real {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p : ℝ))} ≤ 1 / 4`. -/
theorem geometricMeasure_real_succ_le_div_four_le {p : unitInterval} (hp : 0 < (p : ℝ)) :
    (geometricMeasure p).real {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p : ℝ))} ≤ 1 / 4 := by
  have h := geometricMeasure_real_succ_le_le_mul hp (by positivity : 0 ≤ 1 / (4 * (p : ℝ)))
  refine h.trans_eq ?_
  field_simp [hp.ne']

/-- Complementary one-based geometric tail bound: for any `p : unitInterval` with `0 < (p : ℝ)`,
`3 / 4 ≤ (geometricMeasure p).real {k : ℕ | 1 / (4 * (p : ℝ)) < (k + 1 : ℝ)}`. -/
theorem three_div_four_le_geometricMeasure_real_div_four_lt_succ {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    3 / 4 ≤ (geometricMeasure p).real {k : ℕ | 1 / (4 * (p : ℝ)) < (k + 1 : ℝ)} := by
  have hcompl :
      {k : ℕ | 1 / (4 * (p : ℝ)) < (k + 1 : ℝ)} =
        {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p : ℝ))}ᶜ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  linarith [geometricMeasure_real_succ_le_div_four_le hp]

end SingleGeometric

/-! ### 2. Adaptive exponential Chernoff lower-tail bound for indicators -/

section AdaptiveIndicatorChernoff

private lemma quarter_add_three_quarters_exp_neg_one_le :
    1 / 4 + (3 / 4 : ℝ) * Real.exp (-1) ≤ Real.exp (-1 / 2) := by
  have he_lo : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_half_sq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hsq_lt : ((1 / 4 : ℝ) * Real.exp 1 + 3 / 4) ^ 2 < Real.exp (1 / 2) ^ 2 := by
    rw [he_half_sq]
    nlinarith
  have h_pos : 0 < Real.exp (1 / 2) := Real.exp_pos (1 / 2)
  have h_lhs_le : (1 / 4 : ℝ) * Real.exp 1 + 3 / 4 ≤ Real.exp (1 / 2) := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right h_lhs_le (Real.exp_pos (-1 : ℝ)).le
  calc
    1 / 4 + (3 / 4 : ℝ) * Real.exp (-1)
        = ((1 / 4 : ℝ) * Real.exp 1 + 3 / 4) * Real.exp (-1) := by
          rw [add_mul, mul_assoc, ← Real.exp_add]
          norm_num
    _ ≤ Real.exp (1 / 2) * Real.exp (-1) := hmul
    _ = Real.exp (-1 / 2) := by
          rw [← Real.exp_add]
          norm_num

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private def chernoffExpProcess (A : ℕ → Set Ω) (k : ℕ) (ω : Ω) : ℝ :=
  Real.exp ((k : ℝ) / 2 - ∑ j ∈ Finset.range k, Set.indicator (A j) (fun _ ↦ (1 : ℝ)) ω)

private lemma stronglyMeasurable_chernoffExpProcess {ℱ : Filtration ℕ mΩ} {A : ℕ → Set Ω}
    {T : ℕ} (hA_meas : ∀ k < T, MeasurableSet[ℱ (k + 1)] (A k)) {k : ℕ} (hk : k ≤ T) :
    StronglyMeasurable[ℱ k] (chernoffExpProcess A k) := by
  have hsum : StronglyMeasurable[ℱ k]
      (fun ω ↦ ∑ j ∈ Finset.range k, Set.indicator (A j) (fun _ ↦ (1 : ℝ)) ω) := by
    have hfn :
        (fun ω ↦ ∑ j ∈ Finset.range k, Set.indicator (A j) (fun _ ↦ (1 : ℝ)) ω) =
          ∑ j ∈ Finset.range k, Set.indicator (A j) (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp only [Finset.sum_apply]
    rw [hfn]
    refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
    have hjT : j < T := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    have hAj : MeasurableSet[ℱ k] (A j) :=
      ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) _ (hA_meas j hjT)
    exact stronglyMeasurable_const.indicator hAj
  exact Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.sub hsum)

private lemma integrable_chernoffExpProcess [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    {A : ℕ → Set Ω} {T : ℕ} (hA_meas : ∀ k < T, MeasurableSet[ℱ (k + 1)] (A k))
    {k : ℕ} (hk : k ≤ T) :
    Integrable (chernoffExpProcess A k) μ := by
  refine Integrable.of_bound
    ((stronglyMeasurable_chernoffExpProcess hA_meas hk).mono (ℱ.le k)).aestronglyMeasurable
    (Real.exp ((k : ℝ) / 2)) (ae_of_all _ fun ω ↦ ?_)
  rw [chernoffExpProcess, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hsum_nonneg :
      0 ≤ ∑ j ∈ Finset.range k, Set.indicator (A j) (fun _ ↦ (1 : ℝ)) ω :=
    Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  linarith

private lemma integral_chernoffExpProcess_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {A : ℕ → Set Ω} {T : ℕ} (hA_meas : ∀ k < T, MeasurableSet[ℱ (k + 1)] (A k))
    (hA_prob : ∀ k < T,
      (fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k]) :
    ∀ k ≤ T, ∫ ω, chernoffExpProcess A k ω ∂μ ≤ 1 := by
  intro k hk
  induction k with
  | zero =>
    simp [chernoffExpProcess]
  | succ k ih =>
    have hkT : k < T := hk
    have hk_le : k ≤ T := hkT.le
    have hprev := ih hk_le
    let I : Ω → ℝ := Set.indicator (A k) (fun _ ↦ (1 : ℝ))
    let c : Ω → ℝ := fun ω ↦ chernoffExpProcess A k ω * Real.exp (1 / 2)
    let g : Ω → ℝ := fun ω ↦ Real.exp (-I ω)
    have hc_sm : StronglyMeasurable[ℱ k] c :=
      (stronglyMeasurable_chernoffExpProcess hA_meas hk_le).mul stronglyMeasurable_const
    have hI_sm : StronglyMeasurable[ℱ (k + 1)] I :=
      stronglyMeasurable_const.indicator (hA_meas k hkT)
    have hI_int : Integrable I μ :=
      (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hA_meas k hkT))
    have hg_sm : StronglyMeasurable[ℱ (k + 1)] g :=
      Real.continuous_exp.comp_stronglyMeasurable hI_sm.neg
    have hg_int : Integrable g μ := by
      refine Integrable.of_bound (hg_sm.mono (ℱ.le (k + 1))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have hY_eq : chernoffExpProcess A (k + 1) = c * g := by
      ext ω
      simp only [chernoffExpProcess, c, g, I, Pi.mul_apply, ← Real.exp_add,
        Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      congr 1
      ring
    have hpull : μ[chernoffExpProcess A (k + 1) | ℱ k] =ᵐ[μ] c * μ[g | ℱ k] := by
      rw [hY_eq]
      refine condExp_mul_of_stronglyMeasurable_left hc_sm ?_ hg_int
      rw [← hY_eq]
      exact integrable_chernoffExpProcess hA_meas hk
    have hg_affine : g = fun ω ↦ 1 - (1 - Real.exp (-1)) * I ω := by
      ext ω
      by_cases hω : ω ∈ A k
      · simp [g, I, Set.indicator_of_mem hω]
      · simp [g, I, Set.indicator_of_notMem hω]
    have hce_g : μ[g | ℱ k] =ᵐ[μ] fun ω ↦ 1 - (1 - Real.exp (-1)) * μ[I | ℱ k] ω := by
      rw [hg_affine]
      have hsub := condExp_sub (integrable_const (1 : ℝ))
        (hI_int.const_mul (1 - Real.exp (-1))) (ℱ k)
      have hsmul :
          μ[(fun ω ↦ (1 - Real.exp (-1)) * I ω) | ℱ k] =ᵐ[μ]
            fun ω ↦ (1 - Real.exp (-1)) * μ[I | ℱ k] ω :=
        condExp_smul (1 - Real.exp (-1)) I (ℱ k)
      have hconst := condExp_const (μ := μ) (ℱ.le k) (1 : ℝ)
      filter_upwards [hsub, hsmul] with ω h1 h2
      have h1' :
          μ[(fun ω' ↦ 1 - (1 - Real.exp (-1)) * I ω') | ℱ k] ω =
            μ[(fun _ ↦ (1 : ℝ)) | ℱ k] ω - μ[(fun ω' ↦ (1 - Real.exp (-1)) * I ω') | ℱ k] ω :=
        h1
      rw [h1', hconst, h2]
    have hce_g_le : μ[g | ℱ k] ≤ᵐ[μ] fun _ ↦ Real.exp (-1 / 2) := by
      have hcoeff : 0 ≤ 1 - Real.exp (-1 : ℝ) := by
        linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
      filter_upwards [hce_g, hA_prob k hkT] with ω h1 h2
      have h2' : (3 / 4 : ℝ) ≤ μ[I | ℱ k] ω := h2
      have hmul : (1 - Real.exp (-1 : ℝ)) * (3 / 4) ≤ (1 - Real.exp (-1 : ℝ)) * μ[I | ℱ k] ω :=
        mul_le_mul_of_nonneg_left h2' hcoeff
      have halg : 1 - (1 - Real.exp (-1 : ℝ)) * (3 / 4) =
          1 / 4 + (3 / 4 : ℝ) * Real.exp (-1) := by ring
      linarith [quarter_add_three_quarters_exp_neg_one_le]
    have hce_Y_le : μ[chernoffExpProcess A (k + 1) | ℱ k] ≤ᵐ[μ] chernoffExpProcess A k := by
      filter_upwards [hpull, hce_g_le] with ω h1 h2
      have h1' : μ[chernoffExpProcess A (k + 1) | ℱ k] ω = c ω * μ[g | ℱ k] ω := h1
      have hc_nn : 0 ≤ c ω := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hmul : c ω * μ[g | ℱ k] ω ≤ c ω * Real.exp (-1 / 2) :=
        mul_le_mul_of_nonneg_left h2 hc_nn
      have hsimp : c ω * Real.exp (-1 / 2) = chernoffExpProcess A k ω := by
        dsimp only [c]
        rw [mul_assoc, ← Real.exp_add]
        norm_num
      linarith
    have hint_le :
        ∫ ω, μ[chernoffExpProcess A (k + 1) | ℱ k] ω ∂μ ≤
          ∫ ω, chernoffExpProcess A k ω ∂μ :=
      integral_mono_ae integrable_condExp (integrable_chernoffExpProcess hA_meas hk_le) hce_Y_le
    rw [integral_condExp (ℱ.le k)] at hint_le
    exact hint_le.trans hprev

/-- **Adaptive indicator exponential-moment bound**: if `(A k)` are `ℱ (k + 1)`-measurable events
for `k < T` with conditional probability at least `3 / 4` given `ℱ k`, then
`∫ ω, Real.exp ((T : ℝ) / 2 - ∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ∂μ
≤ 1`. -/
theorem integral_exp_half_sub_sum_indicator_le_one [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Set Ω} {T : ℕ}
    (hA_meas : ∀ k < T, MeasurableSet[ℱ (k + 1)] (A k))
    (hA_prob : ∀ k < T,
      (fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k]) :
    ∫ ω, Real.exp ((T : ℝ) / 2 -
        ∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ∂μ ≤ 1 :=
  integral_chernoffExpProcess_le hA_meas hA_prob T le_rfl

/-- **Adaptive indicator Chernoff lower-tail bound (exponential form)**: under the hypotheses of
`ProbabilityTheory.integral_exp_half_sub_sum_indicator_le_one`, for any `t : ℝ`,
`μ.real {ω | ∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω ≤ (T : ℝ) / 2 - t}
≤ Real.exp (-t)`. -/
theorem measureReal_sum_indicator_le_sub_le_exp [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Set Ω} (T : ℕ)
    (hA_meas : ∀ k < T, MeasurableSet[ℱ (k + 1)] (A k))
    (hA_prob : ∀ k < T,
      (fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k])
    (t : ℝ) :
    μ.real {ω | (∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
        (T : ℝ) / 2 - t} ≤ Real.exp (-t) := by
  have hint : Integrable (chernoffExpProcess A T) μ :=
    integrable_chernoffExpProcess hA_meas le_rfl
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ fun ω ↦ (Real.exp_pos _).le) hint (Real.exp t)
  have hsub :
      {ω | (∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
          (T : ℝ) / 2 - t} ⊆
        {ω | Real.exp t ≤ chernoffExpProcess A T ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, chernoffExpProcess] at hω ⊢
    exact Real.exp_le_exp.mpr (by linarith)
  have hmul :
      Real.exp t * μ.real {ω | (∑ k ∈ Finset.range T,
          Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤ (T : ℝ) / 2 - t} ≤ 1 := by
    calc
      Real.exp t * μ.real {ω | (∑ k ∈ Finset.range T,
          Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤ (T : ℝ) / 2 - t}
          ≤ Real.exp t * μ.real {ω | Real.exp t ≤ chernoffExpProcess A T ω} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos t).le
      _ ≤ ∫ ω, chernoffExpProcess A T ω ∂μ := hmarkov
      _ ≤ 1 := integral_chernoffExpProcess_le hA_meas hA_prob T le_rfl
  calc
    μ.real {ω | (∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
        (T : ℝ) / 2 - t}
        ≤ 1 / Real.exp t := (le_div_iff₀' (Real.exp_pos t)).mpr hmul
    _ = Real.exp (-t) := by rw [one_div, Real.exp_neg]

/-- **Adaptive indicator Chernoff lower-tail bound (quantile form)**: for any filtered probability
space `(Ω, ℱ, μ)`, events `A : ℕ → Set Ω` with `MeasurableSet[ℱ (k + 1)] (A k)` and
`(fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k]` for `k < T`,
and every `0 < δ`,
`μ.real {ω | (∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
(T : ℝ) / 2 + Real.log δ} ≤ δ`. -/
theorem measureReal_sum_indicator_le_add_log_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Set Ω} (T : ℕ)
    (hA_meas : ∀ k < T, MeasurableSet[ℱ (k + 1)] (A k))
    (hA_prob : ∀ k < T,
      (fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k])
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
        (T : ℝ) / 2 + Real.log δ} ≤ δ := by
  have h := measureReal_sum_indicator_le_sub_le_exp T hA_meas hA_prob (-Real.log δ)
  simpa only [sub_neg_eq_add, neg_neg, Real.exp_log hδ] using h

end AdaptiveIndicatorChernoff

/-! ### 3. Conditional geometric CDF reduction and adaptive geometric tail bound -/

section AdaptiveGeometricTail

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Single-step conditional geometric lower-tail upper bound**: if `m ≤ mΩ` on a probability
space `(Ω, μ)`, `ϑ : Ω → ℕ` is measurable, `π : Ω → unitInterval` is `m`-measurable with
`0 < (π ω : ℝ)` `μ`-a.e., and `μ[Set.indicator {ω | ϑ ω ≤ n} 1 | m] ≤ᵐ[μ] 1 - (1 - π)^n`
for every `n : ℕ`, then
`μ[Set.indicator {ω | (ϑ ω : ℝ) ≤ 1 / (4 * (π ω : ℝ))} (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[μ]
fun _ ↦ (1 / 4 : ℝ)`. -/
theorem condExp_indicator_le_div_four_le [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {ϑ : Ω → ℕ} {π : Ω → unitInterval} (hϑ : Measurable ϑ)
    (hπ : Measurable[m] (fun ω ↦ (π ω : ℝ)))
    (hπPos : ∀ᵐ ω ∂μ, 0 < (π ω : ℝ))
    (hcdf : ∀ n : ℕ,
      μ[Set.indicator {ω | ϑ ω ≤ n} (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[μ]
        fun ω ↦ 1 - (1 - (π ω : ℝ)) ^ n) :
    μ[Set.indicator {ω | (ϑ ω : ℝ) ≤ 1 / (4 * (π ω : ℝ))} (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[μ]
      fun _ ↦ (1 / 4 : ℝ) := by
  let S : Set Ω := {ω | (ϑ ω : ℝ) ≤ 1 / (4 * (π ω : ℝ))}
  let floorFun : Ω → ℕ := fun ω ↦ Nat.floor (1 / (4 * (π ω : ℝ)))
  let B : ℕ → Set Ω := fun n ↦ {ω | floorFun ω = n}
  have hinv_m : Measurable[m] (fun ω ↦ 1 / (4 * (π ω : ℝ))) :=
    measurable_const.div (measurable_const.mul hπ)
  have hfloor_m : Measurable[m] floorFun := Nat.measurable_floor.comp hinv_m
  have hB_m : ∀ n : ℕ, MeasurableSet[m] (B n) := fun n ↦
    hfloor_m (measurableSet_singleton n)
  have hS_meas : MeasurableSet S :=
    measurableSet_le (measurable_from_top.comp hϑ) (hinv_m.mono hm le_rfl)
  have hIS_int : Integrable (Set.indicator S (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, ω ∈ B n →
      μ[Set.indicator S (fun _ ↦ (1 : ℝ)) | m] ω ≤ 1 / 4 := by
    intro n
    have hTn_meas : MeasurableSet {ω | ϑ ω ≤ n} := hϑ (measurableSet_Iic)
    have hTn_int : Integrable (Set.indicator {ω | ϑ ω ≤ n} (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator hTn_meas
    have hind_ae :
        Set.indicator (B n) (Set.indicator S (fun _ ↦ (1 : ℝ))) =ᵐ[μ]
          Set.indicator (B n) (Set.indicator {ω | ϑ ω ≤ n} (fun _ ↦ (1 : ℝ))) := by
      filter_upwards [hπPos] with ω hω_pos
      by_cases hωB : ω ∈ B n
      · have hnn : 0 ≤ 1 / (4 * (π ω : ℝ)) := by positivity
        have hfl : floorFun ω = n := hωB
        have hiff : ω ∈ S ↔ ϑ ω ≤ n := by
          simp only [S, Set.mem_ofPred_eq]
          rw [← hfl]
          exact (Nat.le_floor_iff (a := 1 / (4 * (π ω : ℝ))) (n := ϑ ω) hnn).symm
        by_cases hωS : ω ∈ S
        · have hωn : ϑ ω ≤ n := hiff.mp hωS
          simp [Set.indicator_of_mem hωB, Set.indicator_of_mem hωS,
            Set.indicator_of_mem (show ω ∈ {ω' | ϑ ω' ≤ n} from hωn)]
        · have hωn : ¬ ϑ ω ≤ n := fun h ↦ hωS (hiff.mpr h)
          simp [Set.indicator_of_mem hωB, Set.indicator_of_notMem hωS,
            Set.indicator_of_notMem (show ω ∉ {ω' | ϑ ω' ≤ n} from hωn)]
      · simp [Set.indicator_of_notMem hωB]
    have hce_eq :
        Set.indicator (B n) (μ[Set.indicator S (fun _ ↦ (1 : ℝ)) | m]) =ᵐ[μ]
          Set.indicator (B n) (μ[Set.indicator {ω | ϑ ω ≤ n} (fun _ ↦ (1 : ℝ)) | m]) := by
      refine (condExp_indicator hIS_int (hB_m n)).symm.trans ?_
      refine (condExp_congr_ae hind_ae).trans ?_
      exact condExp_indicator hTn_int (hB_m n)
    filter_upwards [hce_eq, hcdf n, hπPos] with ω h1 h2 hpos hωB
    have h1' :
        μ[Set.indicator S (fun _ ↦ (1 : ℝ)) | m] ω =
          μ[Set.indicator {ω | ϑ ω ≤ n} (fun _ ↦ (1 : ℝ)) | m] ω := by
      simpa only [Set.indicator_of_mem hωB] using h1
    have h2' : μ[Set.indicator {ω | ϑ ω ≤ n} (fun _ ↦ (1 : ℝ)) | m] ω ≤
        1 - (1 - (π ω : ℝ)) ^ n := h2
    have hbern : 1 - (1 - (π ω : ℝ)) ^ n ≤ (n : ℝ) * (π ω : ℝ) :=
      one_sub_pow_le_nat_mul (π ω).2.2 n
    have hfl : (n : ℝ) ≤ 1 / (4 * (π ω : ℝ)) := by
      have hnn : 0 ≤ 1 / (4 * (π ω : ℝ)) := by positivity
      have hfl_eq : floorFun ω = n := hωB
      rw [← hfl_eq]
      exact Nat.floor_le hnn
    have hmul : (n : ℝ) * (π ω : ℝ) ≤ 1 / (4 * (π ω : ℝ)) * (π ω : ℝ) :=
      mul_le_mul_of_nonneg_right hfl hpos.le
    have hdiv : 1 / (4 * (π ω : ℝ)) * (π ω : ℝ) = 1 / 4 := by
      field_simp [hpos.ne']
    linarith
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  exact hω (floorFun ω) rfl

/-- Complementary single-step conditional geometric bound: under the hypotheses of
`ProbabilityTheory.condExp_indicator_le_div_four_le`,
`(fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator {ω | 1 / (4 * (π ω : ℝ)) < (ϑ ω : ℝ)}
(fun _ ↦ (1 : ℝ)) | m]`. -/
theorem three_div_four_le_condExp_indicator_div_four_lt [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {ϑ : Ω → ℕ} {π : Ω → unitInterval}
    (hϑ : Measurable ϑ) (hπ : Measurable[m] (fun ω ↦ (π ω : ℝ)))
    (hπPos : ∀ᵐ ω ∂μ, 0 < (π ω : ℝ))
    (hcdf : ∀ n : ℕ,
      μ[Set.indicator {ω | ϑ ω ≤ n} (fun _ ↦ (1 : ℝ)) | m] ≤ᵐ[μ]
        fun ω ↦ 1 - (1 - (π ω : ℝ)) ^ n) :
    (fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ]
      μ[Set.indicator {ω | 1 / (4 * (π ω : ℝ)) < (ϑ ω : ℝ)} (fun _ ↦ (1 : ℝ)) | m] := by
  let S : Set Ω := {ω | (ϑ ω : ℝ) ≤ 1 / (4 * (π ω : ℝ))}
  let Sc : Set Ω := {ω | 1 / (4 * (π ω : ℝ)) < (ϑ ω : ℝ)}
  have hinv_m : Measurable (fun ω ↦ 1 / (4 * (π ω : ℝ))) :=
    measurable_const.div (measurable_const.mul (hπ.mono hm le_rfl))
  have hS_meas : MeasurableSet S :=
    measurableSet_le (measurable_from_top.comp hϑ) hinv_m
  have hIS_int : Integrable (Set.indicator S (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have hSc_eq : Set.indicator Sc (fun _ ↦ (1 : ℝ)) =
      (fun _ ↦ (1 : ℝ)) - Set.indicator S (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ S
    · have hnot : ω ∉ Sc := by
        simp only [S, Sc, Set.mem_ofPred_eq, not_lt] at hω ⊢
        exact hω
      simp [Set.indicator_of_mem hω, Set.indicator_of_notMem hnot]
    · have hmem : ω ∈ Sc := by
        simp only [S, Sc, Set.mem_ofPred_eq, not_le] at hω ⊢
        exact hω
      simp [Set.indicator_of_notMem hω, Set.indicator_of_mem hmem]
  have hsub := condExp_sub (integrable_const (1 : ℝ)) hIS_int m
  have hconst := condExp_const (μ := μ) hm (1 : ℝ)
  have hle := condExp_indicator_le_div_four_le hm hϑ hπ hπPos hcdf
  rw [hSc_eq]
  filter_upwards [hsub, hle] with ω h1 h2
  have h1' :
      μ[(fun _ ↦ (1 : ℝ)) - Set.indicator S (fun _ ↦ (1 : ℝ)) | m] ω =
        μ[(fun _ ↦ (1 : ℝ)) | m] ω - μ[Set.indicator S (fun _ ↦ (1 : ℝ)) | m] ω := h1
  have h2' : μ[Set.indicator S (fun _ ↦ (1 : ℝ)) | m] ω ≤ 1 / 4 := h2
  rw [h1', hconst]
  linarith

/-- Bridge from a conditional geometric probability mass function on 0-based counts `F : Ω → ℕ`
to the conditional geometric cumulative distribution function `1 - (1 - (π ω : ℝ)) ^ (n + 1)`. -/
theorem condExp_indicator_le_ae_eq_of_condExp_singleton [IsProbabilityMeasure μ]
    {F : Ω → ℕ} {π : Ω → unitInterval} (hF : Measurable F)
    (hpmf : ∀ k : ℕ,
      μ[Set.indicator {ω | F ω = k} (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
        fun ω ↦ (1 - (π ω : ℝ)) ^ k * (π ω : ℝ)) (n : ℕ) :
    μ[Set.indicator {ω | F ω ≤ n} (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
      fun ω ↦ 1 - (1 - (π ω : ℝ)) ^ (n + 1) := by
  have hind_sum :
      Set.indicator {ω | F ω ≤ n} (fun _ ↦ (1 : ℝ)) =
        ∑ k ∈ Finset.range (n + 1), Set.indicator {ω | F ω = k} (fun _ ↦ (1 : ℝ)) := by
    ext ω
    simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hω : F ω ≤ n
    · simp only [hω, ↓reduceIte]
      have hmem : F ω ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hω)
      symm
      refine Finset.sum_eq_single_of_mem (F ω) hmem (fun k _ hk ↦ ?_) |>.trans (by simp)
      simp [hk.symm]
    · simp only [hω, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : F ω ≠ k := fun heq ↦ hω (Nat.lt_succ_iff.mp (heq ▸ Finset.mem_range.mp hk))
      simp [hne]
  have hint : ∀ k ∈ Finset.range (n + 1),
      Integrable (Set.indicator {ω | F ω = k} (fun _ ↦ (1 : ℝ))) μ := fun k _ ↦
    (integrable_const (1 : ℝ)).indicator (hF (measurableSet_singleton k))
  have hsum_ce := condExp_finsetSum hint m
  have hae : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range (n + 1),
      μ[Set.indicator {ω | F ω = k} (fun _ ↦ (1 : ℝ)) | m] ω =
        (1 - (π ω : ℝ)) ^ k * (π ω : ℝ) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hpmf k
  rw [hind_sum]
  filter_upwards [hsum_ce, hae] with ω h1 h2
  have h1' :
      μ[∑ k ∈ Finset.range (n + 1), Set.indicator {ω | F ω = k} (fun _ ↦ (1 : ℝ)) | m] ω =
        ∑ k ∈ Finset.range (n + 1),
          μ[Set.indicator {ω | F ω = k} (fun _ ↦ (1 : ℝ)) | m] ω := by
    simpa only [Finset.sum_apply] using h1
  rw [h1', Finset.sum_congr rfl h2, ← Finset.sum_mul]
  have hgeom := geom_sum_mul_of_le_one (sub_le_self 1 (π ω).2.1) (n + 1)
  linarith [show (∑ k ∈ Finset.range (n + 1), (1 - (π ω : ℝ)) ^ k) * (π ω : ℝ) =
      (∑ k ∈ Finset.range (n + 1), (1 - (π ω : ℝ)) ^ k) * (1 - (1 - (π ω : ℝ))) by ring]

/-- **Adaptive geometric lower-tail bound (exponential form)**: for adapted 1-based counts
`ϑ : ℕ → Ω → ℕ` and predictable parameters `π : ℕ → Ω → unitInterval` with `0 < (π k ω : ℝ)`
`μ`-a.e. satisfying `μ[Set.indicator {ω | ϑ k ω ≤ n} 1 | ℱ k] ≤ᵐ[μ] 1 - (1 - π k)^n` for
all `k < T` and `n : ℕ`, for every `t : ℝ`,
`μ.real {ω | (∑ k ∈ Finset.range T, if 1 / (4 * (π k ω : ℝ)) < (ϑ k ω : ℝ) then (1 : ℝ) else 0)
≤ (T : ℝ) / 2 - t} ≤ Real.exp (-t)`. -/
theorem measureReal_sum_gt_geometric_le_exp [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {ϑ : ℕ → Ω → ℕ} {π : ℕ → Ω → unitInterval} (T : ℕ)
    (hϑ : ∀ k < T, Measurable[ℱ (k + 1)] (ϑ k))
    (hπ : ∀ k < T, Measurable[ℱ k] (fun ω ↦ (π k ω : ℝ)))
    (hπPos : ∀ k < T, ∀ᵐ ω ∂μ, 0 < (π k ω : ℝ))
    (hcdf : ∀ k < T, ∀ n : ℕ,
      μ[Set.indicator {ω | ϑ k ω ≤ n} (fun _ ↦ (1 : ℝ)) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ 1 - (1 - (π k ω : ℝ)) ^ n)
    (t : ℝ) :
    μ.real {ω | (∑ k ∈ Finset.range T,
        if 1 / (4 * (π k ω : ℝ)) < (ϑ k ω : ℝ) then (1 : ℝ) else 0) ≤
        (T : ℝ) / 2 - t} ≤ Real.exp (-t) := by
  let A : ℕ → Set Ω := fun k ↦ {ω | 1 / (4 * (π k ω : ℝ)) < (ϑ k ω : ℝ)}
  have hA_meas : ∀ k < T, MeasurableSet[ℱ (k + 1)] (A k) := fun k hk ↦ by
    have hϑ_cast : Measurable[ℱ (k + 1)] (fun ω ↦ (ϑ k ω : ℝ)) :=
      measurable_from_top.comp (hϑ k hk)
    have hπ_succ : Measurable[ℱ (k + 1)] (fun ω ↦ 1 / (4 * (π k ω : ℝ))) :=
      measurable_const.div (measurable_const.mul ((hπ k hk).mono (ℱ.mono k.le_succ) le_rfl))
    exact measurableSet_lt hπ_succ hϑ_cast
  have hA_prob : ∀ k < T,
      (fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k] :=
    fun k hk ↦ three_div_four_le_condExp_indicator_div_four_lt (ℱ.le k)
      ((hϑ k hk).mono (ℱ.le (k + 1)) le_rfl) (hπ k hk) (hπPos k hk) (hcdf k hk)
  simpa only [A, Set.indicator_apply, Set.mem_ofPred_eq] using
    measureReal_sum_indicator_le_sub_le_exp T hA_meas hA_prob t

/-- **Adaptive geometric lower-tail bound (quantile form)**: for adapted 1-based counts
`ϑ : ℕ → Ω → ℕ` and predictable parameters `π : ℕ → Ω → unitInterval` with `0 < (π k ω : ℝ)`
`μ`-a.e. satisfying `μ[Set.indicator {ω | ϑ k ω ≤ n} 1 | ℱ k] ≤ᵐ[μ] 1 - (1 - π k)^n` for
all `k < T` and `n : ℕ`, and every `0 < δ`,
`μ.real {ω | (∑ k ∈ Finset.range T, if 1 / (4 * (π k ω : ℝ)) < (ϑ k ω : ℝ) then (1 : ℝ) else 0)
≤ (T : ℝ) / 2 + Real.log δ} ≤ δ`. -/
theorem measureReal_sum_gt_geometric_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {ϑ : ℕ → Ω → ℕ} {π : ℕ → Ω → unitInterval} (T : ℕ)
    (hϑ : ∀ k < T, Measurable[ℱ (k + 1)] (ϑ k))
    (hπ : ∀ k < T, Measurable[ℱ k] (fun ω ↦ (π k ω : ℝ)))
    (hπPos : ∀ k < T, ∀ᵐ ω ∂μ, 0 < (π k ω : ℝ))
    (hcdf : ∀ k < T, ∀ n : ℕ,
      μ[Set.indicator {ω | ϑ k ω ≤ n} (fun _ ↦ (1 : ℝ)) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ 1 - (1 - (π k ω : ℝ)) ^ n)
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (∑ k ∈ Finset.range T,
        if 1 / (4 * (π k ω : ℝ)) < (ϑ k ω : ℝ) then (1 : ℝ) else 0) ≤
        (T : ℝ) / 2 + Real.log δ} ≤ δ := by
  have h := measureReal_sum_gt_geometric_le_exp T hϑ hπ hπPos hcdf (-Real.log δ)
  simpa only [sub_neg_eq_add, neg_neg, Real.exp_log hδ] using h

/-- **Adaptive geometric lower-tail bound for 0-based failure counts**: for adapted 0-based
failure counts `F : ℕ → Ω → ℕ` (so total trials are `F k ω + 1`) and predictable parameters
`π : ℕ → Ω → unitInterval` satisfying
`μ[Set.indicator {ω | F k ω ≤ n} 1 | ℱ k] ≤ᵐ[μ] fun ω ↦ 1 - (1 - (π k ω : ℝ)) ^ (n + 1)`
for `k < T` and `n : ℕ`, and every `0 < δ`,
`μ.real {ω | (∑ k ∈ Finset.range T, if 1 / (4 * (π k ω : ℝ)) < ((F k ω + 1 : ℕ) : ℝ)
then (1 : ℝ) else 0) ≤ (T : ℝ) / 2 + Real.log δ} ≤ δ`. -/
theorem measureReal_sum_succ_gt_geometric_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {F : ℕ → Ω → ℕ} {π : ℕ → Ω → unitInterval} (T : ℕ)
    (hF : ∀ k < T, Measurable[ℱ (k + 1)] (F k))
    (hπ : ∀ k < T, Measurable[ℱ k] (fun ω ↦ (π k ω : ℝ)))
    (hπPos : ∀ k < T, ∀ᵐ ω ∂μ, 0 < (π k ω : ℝ))
    (hcdf : ∀ k < T, ∀ n : ℕ,
      μ[Set.indicator {ω | F k ω ≤ n} (fun _ ↦ (1 : ℝ)) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ 1 - (1 - (π k ω : ℝ)) ^ (n + 1))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (∑ k ∈ Finset.range T,
        if 1 / (4 * (π k ω : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
        (T : ℝ) / 2 + Real.log δ} ≤ δ := by
  let ϑ : ℕ → Ω → ℕ := fun k ω ↦ F k ω + 1
  have hϑ : ∀ k < T, Measurable[ℱ (k + 1)] (ϑ k) := fun k hk ↦
    (measurable_add_const 1).comp (hF k hk)
  have hcdf' : ∀ k < T, ∀ n : ℕ,
      μ[Set.indicator {ω | ϑ k ω ≤ n} (fun _ ↦ (1 : ℝ)) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ 1 - (1 - (π k ω : ℝ)) ^ n := by
    intro k hk n
    cases n with
    | zero =>
      have hempty : {ω | ϑ k ω ≤ 0} = ∅ := by ext ω; simp [ϑ]
      rw [hempty]
      simp only [Set.indicator_empty', condExp_zero, pow_zero, sub_self]
      exact EventuallyLE.rfl
    | succ m =>
      have hset : {ω | ϑ k ω ≤ m + 1} = {ω | F k ω ≤ m} := by
        ext ω
        simp [ϑ]
      rw [hset]
      exact hcdf k hk m
  exact measureReal_sum_gt_geometric_le T hϑ hπ hπPos hcdf' hδ

end AdaptiveGeometricTail

/-! ### 4. Independent and i.i.d. geometric corollaries -/

section IndepGeometric

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Independent geometric lower-tail bound (varying parameters)**: if `F : Fin T → Ω → ℕ` is a
mutually independent family with `HasLaw (F k) (geometricMeasure (q k)) μ` and `0 < (q k : ℝ)` for
every `k : Fin T`, then for every `0 < δ`,
`μ.real {ω | (∑ k : Fin T, if 1 / (4 * (q k : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0)
≤ (T : ℝ) / 2 + Real.log δ} ≤ δ`. -/
theorem iIndepFun.measureReal_sum_gt_geometric_le_of_varying {T : ℕ} {F : Fin T → Ω → ℕ}
    {q : Fin T → unitInterval} {δ : ℝ} (hF_indep : iIndepFun F μ)
    (hF_law : ∀ k : Fin T, HasLaw (F k) (geometricMeasure (q k)) μ)
    (hq : ∀ k : Fin T, 0 < (q k : ℝ)) (hδ : 0 < δ) :
    μ.real {ω | (∑ k : Fin T,
        if 1 / (4 * (q k : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
        (T : ℝ) / 2 + Real.log δ} ≤ δ := by
  have : IsProbabilityMeasure μ := hF_indep.isProbabilityMeasure
  let g : Fin T → Ω → ℕ := fun k ↦ (hF_law k).aemeasurable.mk (F k)
  have hg_meas : ∀ k : Fin T, Measurable (g k) := fun k ↦ (hF_law k).aemeasurable.measurable_mk
  have hg_ae : ∀ k : Fin T, F k =ᵐ[μ] g k := fun k ↦ (hF_law k).aemeasurable.ae_eq_mk
  have hg_indep : iIndepFun g μ := hF_indep.congr hg_ae
  have hg_law : ∀ k : Fin T, HasLaw (g k) (geometricMeasure (q k)) μ :=
    fun k ↦ (hF_law k).congr (hg_ae k).symm
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun n ↦
        ⨆ (k : ℕ) (_ : k < n),
          if hk : k < T then MeasurableSpace.comap (g ⟨k, hk⟩) inferInstance else ⊥
      mono' := fun m n hmn ↦ biSup_mono fun k hkm ↦ lt_of_lt_of_le hkm hmn
      le' := fun n ↦ iSup₂_le fun k _ ↦ by
        split_ifs with hk
        · exact (hg_meas ⟨k, hk⟩).comap_le
        · exact bot_le }
  let A : ℕ → Set Ω := fun k ↦
    if hk : k < T then {ω | 1 / (4 * (q ⟨k, hk⟩ : ℝ)) < (g ⟨k, hk⟩ ω + 1 : ℝ)} else Set.univ
  have hA_meas : ∀ k < T, MeasurableSet[ℱ (k + 1)] (A k) := fun k hk ↦ by
    have hset : MeasurableSet[MeasurableSpace.comap (g ⟨k, hk⟩) inferInstance]
        {ω | 1 / (4 * (q ⟨k, hk⟩ : ℝ)) < (g ⟨k, hk⟩ ω + 1 : ℝ)} :=
      ⟨{m : ℕ | 1 / (4 * (q ⟨k, hk⟩ : ℝ)) < (m + 1 : ℝ)}, MeasurableSet.of_discrete, rfl⟩
    have hle : MeasurableSpace.comap (g ⟨k, hk⟩) inferInstance ≤ ℱ (k + 1) := by
      refine le_iSup₂_of_le k (Nat.lt_succ_self k) ?_
      simp only [hk, ↓reduceDIte, le_rfl]
    simp only [A, hk, ↓reduceDIte]
    exact hle _ hset
  have hA_prob : ∀ k < T,
      (fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k] := by
    intro k hk
    have hA_comap : StronglyMeasurable[MeasurableSpace.comap (g ⟨k, hk⟩) inferInstance]
        (Set.indicator (A k) (fun _ ↦ (1 : ℝ))) := by
      have hset : MeasurableSet[MeasurableSpace.comap (g ⟨k, hk⟩) inferInstance] (A k) := by
        simp only [A, hk, ↓reduceDIte]
        exact ⟨{m : ℕ | 1 / (4 * (q ⟨k, hk⟩ : ℝ)) < (m + 1 : ℝ)},
          MeasurableSet.of_discrete, rfl⟩
      exact stronglyMeasurable_const.indicator hset
    have hdisj : Disjoint ({⟨k, hk⟩} : Set (Fin T)) {j : Fin T | (j : ℕ) < k} := by
      rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq]
      exact Nat.lt_irrefl k
    have hindep_sup :
        Indep (MeasurableSpace.comap (g ⟨k, hk⟩) inferInstance)
          (⨆ j ∈ {j : Fin T | (j : ℕ) < k}, MeasurableSpace.comap (g j) inferInstance) μ := by
      have h := indep_iSup_of_disjoint (fun j ↦ (hg_meas j).comap_le) hg_indep.iIndep hdisj
      rw [_root_.iSup_singleton] at h
      exact h
    have hFk_le : ℱ k ≤
        ⨆ j ∈ {j : Fin T | (j : ℕ) < k}, MeasurableSpace.comap (g j) inferInstance := by
      refine iSup₂_le fun m hm ↦ ?_
      split_ifs with hmT
      · exact le_iSup₂ (f := fun j (_ : j ∈ {j : Fin T | (j : ℕ) < k}) ↦
          MeasurableSpace.comap (g j) inferInstance) ⟨m, hmT⟩ hm
      · exact bot_le
    have hindep_k : Indep (MeasurableSpace.comap (g ⟨k, hk⟩) inferInstance) (ℱ k) μ :=
      indep_of_indep_of_le_right hindep_sup hFk_le
    have hce_eq := condExp_indep_eq (hg_meas ⟨k, hk⟩).comap_le (ℱ.le k) hA_comap hindep_k
    have hint_val : ∫ ω, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real (A k) := by
      rw [integral_indicator (ℱ.le (k + 1) _ (hA_meas k hk)), setIntegral_const, smul_eq_mul,
        mul_one]
    have hlaw_val :
        μ.real (A k) =
          (geometricMeasure (q ⟨k, hk⟩)).real
            {m : ℕ | 1 / (4 * (q ⟨k, hk⟩ : ℝ)) < (m + 1 : ℝ)} := by
      simp only [A, hk, ↓reduceDIte]
      exact (hg_law ⟨k, hk⟩).measureReal_eq
        (p := fun m ↦ 1 / (4 * (q ⟨k, hk⟩ : ℝ)) < (m + 1 : ℝ)) MeasurableSet.of_discrete
    have hge := three_div_four_le_geometricMeasure_real_div_four_lt_succ (hq ⟨k, hk⟩)
    rw [hint_val, hlaw_val] at hce_eq
    filter_upwards [hce_eq] with ω hω
    simpa only [hω] using hge
  have htail := measureReal_sum_indicator_le_add_log_le T hA_meas hA_prob hδ
  have hae_eq : ∀ᵐ ω ∂μ, ∀ k : Fin T, F k ω = g k ω := ae_all_iff.mpr hg_ae
  have hset_ae :
      {ω | (∑ k : Fin T,
          if 1 / (4 * (q k : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
          (T : ℝ) / 2 + Real.log δ} =ᵐ[μ]
        {ω | (∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
          (T : ℝ) / 2 + Real.log δ} := by
    filter_upwards [hae_eq] with ω hω
    have hsum_eq :
        (∑ k : Fin T, if 1 / (4 * (q k : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) =
          ∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω := by
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkT : k < T := Finset.mem_range.mp hk
      simp only [hkT, ↓reduceDIte, A, Set.indicator_apply, Set.mem_ofPred_eq, hω ⟨k, hkT⟩,
        Nat.cast_add, Nat.cast_one]
    simp only [hsum_eq]
  rw [measureReal_congr hset_ae]
  exact htail

/-- **I.i.d. geometric lower-tail bound**: if `F : Fin T → Ω → ℕ` is a mutually independent family
with `HasLaw (F k) (geometricMeasure q) μ` for `q : unitInterval` with `0 < (q : ℝ)`, then for
every `0 < δ`,
`μ.real {ω | (∑ k : Fin T, if 1 / (4 * (q : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
(T : ℝ) / 2 + Real.log δ} ≤ δ`. -/
theorem iIndepFun.measureReal_sum_gt_geometric_le {T : ℕ} {F : Fin T → Ω → ℕ}
    {q : unitInterval} {δ : ℝ} (hF_indep : iIndepFun F μ)
    (hF_law : ∀ k : Fin T, HasLaw (F k) (geometricMeasure q) μ)
    (hq : 0 < (q : ℝ)) (hδ : 0 < δ) :
    μ.real {ω | (∑ k : Fin T,
        if 1 / (4 * (q : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
        (T : ℝ) / 2 + Real.log δ} ≤ δ :=
  hF_indep.measureReal_sum_gt_geometric_le_of_varying hF_law (fun _ ↦ hq) hδ

end IndepGeometric

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma neg_one_lt_log_three_div_four : (-1 : ℝ) < Real.log (3 / 4) := by
  have h1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp (-1 : ℝ) < 3 / 4 := lt_trans h1 (by norm_num)
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2

private lemma log_half_gt_neg_one : (-1 : ℝ) < Real.log (1 / 2) := by
  have h1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1

private def boolProdCoinMeasure (T : ℕ) (p : unitInterval) : Measure (Fin T → Bool) :=
  Measure.pi fun _ : Fin T ↦ bernoulliMeasure true false p

private instance instIsProbabilityMeasureBoolProdCoinMeasure (T : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (boolProdCoinMeasure T p) := by
  dsimp only [boolProdCoinMeasure]
  infer_instance

private def boolCoordFiltration (T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin T → Bool)) where
  seq n :=
    ⨆ (k : ℕ) (_ : k < n),
      if hk : k < T then
        MeasurableSpace.comap (fun ω : Fin T → Bool ↦ ω ⟨k, hk⟩) inferInstance
      else ⊥
  mono' _ _ hmn := biSup_mono fun k hk ↦ lt_of_lt_of_le hk hmn
  le' n := iSup₂_le fun k _ ↦ by
    split_ifs with hk
    · exact (measurable_pi_apply (⟨k, hk⟩ : Fin T)).comap_le
    · exact bot_le

private lemma condExp_boolCoord_indicator (T : ℕ) (p : unitInterval) {k : ℕ} (hk : k < T) :
    (boolProdCoinMeasure T p)[Set.indicator {ω : Fin T → Bool | ω ⟨k, hk⟩ = true}
        (fun _ ↦ (1 : ℝ)) | boolCoordFiltration T k] =ᵐ[boolProdCoinMeasure T p]
      fun _ ↦ (p : ℝ) := by
  let X : Fin T → (Fin T → Bool) → Bool := fun j ω ↦ ω j
  have hX_meas : ∀ j, Measurable (X j) := fun j ↦ measurable_pi_apply j
  have hX_indep : iIndepFun X (boolProdCoinMeasure T p) := by
    simpa only [boolProdCoinMeasure, X] using
      (iIndepFun_pi (μ := fun _ : Fin T ↦ bernoulliMeasure true false p)
        (X := fun _ b ↦ b) fun _ ↦ measurable_id.aemeasurable)
  let A : Set (Fin T → Bool) := {ω | ω ⟨k, hk⟩ = true}
  have hA_comap_set : MeasurableSet[MeasurableSpace.comap (X ⟨k, hk⟩) inferInstance] A :=
    ⟨{true}, MeasurableSet.singleton true, rfl⟩
  have hA_comap : StronglyMeasurable[MeasurableSpace.comap (X ⟨k, hk⟩) inferInstance]
      (Set.indicator A (fun _ ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hA_comap_set
  have hdisj : Disjoint ({⟨k, hk⟩} : Set (Fin T)) {j : Fin T | (j : ℕ) < k} := by
    rw [Set.disjoint_singleton_left, Set.mem_ofPred_eq]
    exact Nat.lt_irrefl k
  have hindep_sup :
      Indep (MeasurableSpace.comap (X ⟨k, hk⟩) inferInstance)
        (⨆ j ∈ {j : Fin T | (j : ℕ) < k}, MeasurableSpace.comap (X j) inferInstance)
        (boolProdCoinMeasure T p) := by
    have h := indep_iSup_of_disjoint (fun j ↦ (hX_meas j).comap_le) hX_indep.iIndep hdisj
    rw [_root_.iSup_singleton] at h
    exact h
  have hFk_le : boolCoordFiltration T k ≤
      ⨆ j ∈ {j : Fin T | (j : ℕ) < k}, MeasurableSpace.comap (X j) inferInstance := by
    refine iSup₂_le fun m hm ↦ ?_
    split_ifs with hmT
    · exact le_iSup₂ (f := fun j (_ : j ∈ {j : Fin T | (j : ℕ) < k}) ↦
        MeasurableSpace.comap (X j) inferInstance) ⟨m, hmT⟩ hm
    · exact bot_le
  have hindep_k : Indep (MeasurableSpace.comap (X ⟨k, hk⟩) inferInstance)
      (boolCoordFiltration T k) (boolProdCoinMeasure T p) :=
    indep_of_indep_of_le_right hindep_sup hFk_le
  have hce := condExp_indep_eq (hX_meas ⟨k, hk⟩).comap_le ((boolCoordFiltration T).le k)
    hA_comap hindep_k
  have hA_meas : MeasurableSet A := (hX_meas ⟨k, hk⟩) (MeasurableSet.singleton true)
  have hint_val :
      ∫ ω, Set.indicator A (fun _ ↦ (1 : ℝ)) ω ∂boolProdCoinMeasure T p =
        (boolProdCoinMeasure T p).real A := by
    rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hlaw : HasLaw (X ⟨k, hk⟩) (bernoulliMeasure true false p) (boolProdCoinMeasure T p) := by
    dsimp only [boolProdCoinMeasure, X]
    exact (measurePreserving_eval (fun _ : Fin T ↦ bernoulliMeasure true false p) ⟨k, hk⟩).hasLaw
  have hprob_val : (boolProdCoinMeasure T p).real A = (p : ℝ) := by
    have heq : A = {ω | X ⟨k, hk⟩ ω = true} := rfl
    rw [heq, hlaw.measureReal_eq (p := fun b ↦ b = true) (MeasurableSet.singleton true)]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem p (MeasurableSet.singleton true)
      rfl (by simp)
  simpa only [hint_val, hprob_val] using hce

private lemma measurableSet_boolCoordFiltration_true (T : ℕ) {k : ℕ} (hk : k < T) :
    MeasurableSet[boolCoordFiltration T (k + 1)] {ω : Fin T → Bool | ω ⟨k, hk⟩ = true} := by
  have hset :
      MeasurableSet[MeasurableSpace.comap
          (fun ω : Fin T → Bool ↦ ω ⟨k, hk⟩) inferInstance]
        {ω : Fin T → Bool | ω ⟨k, hk⟩ = true} :=
    ⟨{true}, MeasurableSet.singleton true, rfl⟩
  have hle :
      MeasurableSpace.comap (fun ω : Fin T → Bool ↦ ω ⟨k, hk⟩) inferInstance ≤
        boolCoordFiltration T (k + 1) := by
    refine le_iSup₂_of_le k (Nat.lt_succ_self k) ?_
    simp only [hk, ↓reduceDIte, le_rfl]
  exact hle _ hset

/-- **Non-vacuity and sharpness witness for single-variable geometric trials**:
1. At `p = 1 / 4`, equality `(geometricMeasure p).real {k | (k + 1 : ℝ) ≤ 1 / (4 * p)} = 1 / 4`
   holds, showing `ProbabilityTheory.geometricMeasure_real_succ_le_div_four_le` is sharp.
2. At `p = 1 / 8`, strict interior `0 < 15 / 64 < 1 / 4` holds.
3. At `p = 1 / 2`, the lower-tail set `{k | (k + 1 : ℝ) ≤ 1 / (4 * p)}` is empty with mass `0`
   and complement mass `1`. -/
theorem exists_nontrivial_geometricMeasure_div_four_witness :
    ∃ (p₁ p₂ p₃ : unitInterval),
      0 < (p₁ : ℝ) ∧ 0 < (p₂ : ℝ) ∧ 0 < (p₃ : ℝ) ∧
      (geometricMeasure p₁).real {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p₁ : ℝ))} = 1 / 4 ∧
      0 < (geometricMeasure p₂).real {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p₂ : ℝ))} ∧
      (geometricMeasure p₂).real {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p₂ : ℝ))} < 1 / 4 ∧
      (geometricMeasure p₃).real {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p₃ : ℝ))} = 0 ∧
      (geometricMeasure p₃).real {k : ℕ | 1 / (4 * (p₃ : ℝ)) < (k + 1 : ℝ)} = 1 := by
  let p₁ : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let p₂ : unitInterval := ⟨1 / 8, by constructor <;> norm_num⟩
  let p₃ : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hp₁ : p₁ ≠ 0 := by intro h; simpa [p₁] using congrArg Subtype.val h
  have hp₂ : p₂ ≠ 0 := by intro h; simpa [p₂] using congrArg Subtype.val h
  have h1 : (geometricMeasure p₁).real {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p₁ : ℝ))} = 1 / 4 := by
    have hset : {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p₁ : ℝ))} = {k : ℕ | k ≤ 0} := by
      ext k
      simp only [Set.mem_ofPred_eq, p₁]
      norm_num
    rw [hset, TauCeti.Probability.geometricMeasure_real_Iic hp₁ 0]
    norm_num [p₁]
  have h2_val :
      (geometricMeasure p₂).real {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p₂ : ℝ))} = 15 / 64 := by
    have hset : {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p₂ : ℝ))} = {k : ℕ | k ≤ 1} := by
      ext k
      simp only [Set.mem_ofPred_eq, p₂]
      norm_num
      norm_cast
      omega
    rw [hset, TauCeti.Probability.geometricMeasure_real_Iic hp₂ 1]
    norm_num [p₂]
  have h3a : (geometricMeasure p₃).real {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p₃ : ℝ))} = 0 := by
    have hempty : {k : ℕ | (k + 1 : ℝ) ≤ 1 / (4 * (p₃ : ℝ))} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, p₃]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    rw [hempty, measureReal_empty]
  have h3b : (geometricMeasure p₃).real {k : ℕ | 1 / (4 * (p₃ : ℝ)) < (k + 1 : ℝ)} = 1 := by
    have huniv : {k : ℕ | 1 / (4 * (p₃ : ℝ)) < (k + 1 : ℝ)} = Set.univ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, p₃]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    rw [huniv, probReal_univ]
  exact ⟨p₁, p₂, p₃, by norm_num [p₁], by norm_num [p₂], by norm_num [p₃], h1,
    by rw [h2_val]; norm_num, by rw [h2_val]; norm_num, h3a, h3b⟩

/-- **Non-vacuity witness for `ProbabilityTheory.iIndepFun.measureReal_sum_gt_geometric_le`**:
on `Fin 2 → ℕ` equipped with the product of `geometricMeasure (1 / 8)` and `δ = 3 / 4`,
the tail event has exact probability `225 / 4096`, strictly between `0` and `δ`. -/
theorem exists_nontrivial_iIndepFun_geometric_tail_witness :
    ∃ (μ : Measure (Fin 2 → ℕ)) (F : Fin 2 → (Fin 2 → ℕ) → ℕ)
      (q : unitInterval) (δ : ℝ),
      0 < (q : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      iIndepFun F μ ∧
      (∀ k : Fin 2, HasLaw (F k) (geometricMeasure q) μ) ∧
      0 < μ.real {ω | (∑ k : Fin 2,
        if 1 / (4 * (q : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
        (2 : ℝ) / 2 + Real.log δ} ∧
      μ.real {ω | (∑ k : Fin 2,
        if 1 / (4 * (q : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
        (2 : ℝ) / 2 + Real.log δ} < δ := by
  let q : unitInterval := ⟨1 / 8, by constructor <;> norm_num⟩
  let μ : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ geometricMeasure q
  let F : Fin 2 → (Fin 2 → ℕ) → ℕ := fun k ω ↦ ω k
  have hq : 0 < (q : ℝ) := by norm_num [q]
  have hq0 : q ≠ 0 := by intro h; simpa [q] using congrArg Subtype.val h
  have hF_indep : iIndepFun F μ := by
    simpa only [μ, F] using
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ geometricMeasure q)
        (X := fun _ n ↦ n) fun _ ↦ measurable_id.aemeasurable)
  have hF_law : ∀ k : Fin 2, HasLaw (F k) (geometricMeasure q) μ := fun k ↦ by
    simpa only [μ, F] using (measurePreserving_eval (fun _ : Fin 2 ↦ geometricMeasure q) k).hasLaw
  have hlog_neg : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog_gt : (-1 : ℝ) < Real.log (3 / 4) := neg_one_lt_log_three_div_four
  have hset :
      {ω : Fin 2 → ℕ | (∑ k : Fin 2,
        if 1 / (4 * (q : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
        (2 : ℝ) / 2 + Real.log (3 / 4)} =
        Set.univ.pi (fun _ : Fin 2 ↦ {n : ℕ | n ≤ 1}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, F, Fin.sum_univ_two, q]
    have h4q : (1 / (4 * (1 / 8 : ℝ)) : ℝ) = 2 := by norm_num
    rw [h4q]
    constructor
    · intro hle k
      by_contra! hk
      fin_cases k
      · change 1 < ω 0 at hk
        have h0gt : (2 : ℝ) < ((ω 0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < ω 0 + 1)
        have h1nn : (0 : ℝ) ≤ if (2 : ℝ) < ((ω 1 + 1 : ℕ) : ℝ) then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        simp only [h0gt, ↓reduceIte] at hle
        linarith
      · change 1 < ω 1 at hk
        have h1gt : (2 : ℝ) < ((ω 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 < ω 1 + 1)
        have h0nn : (0 : ℝ) ≤ if (2 : ℝ) < ((ω 0 + 1 : ℕ) : ℝ) then (1 : ℝ) else 0 := by
          split_ifs <;> norm_num
        simp only [h1gt, ↓reduceIte] at hle
        linarith
    · intro hle
      have h0 : ¬ ((2 : ℝ) < ((ω 0 + 1 : ℕ) : ℝ)) := by
        exact_mod_cast (by have := hle 0; omega : ¬ 2 < ω 0 + 1)
      have h1 : ¬ ((2 : ℝ) < ((ω 1 + 1 : ℕ) : ℝ)) := by
        exact_mod_cast (by have := hle 1; omega : ¬ 2 < ω 1 + 1)
      simp only [h0, h1, ↓reduceIte]
      linarith
  have hprob :
      μ.real {ω | (∑ k : Fin 2,
        if 1 / (4 * (q : ℝ)) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
        (2 : ℝ) / 2 + Real.log (3 / 4)} = 225 / 4096 := by
    rw [hset, measureReal_def, Measure.pi_pi]
    simp only [Fin.prod_univ_two, ENNReal.toReal_mul, ← measureReal_def,
      TauCeti.Probability.geometricMeasure_real_Iic hq0 1]
    norm_num [q]
  refine ⟨μ, F, q, 3 / 4, hq, by norm_num, by norm_num, hF_indep, hF_law, ?_, ?_⟩
  · rw [hprob]; norm_num
  · rw [hprob]; norm_num

/-- **Non-vacuity witness for `ProbabilityTheory.measureReal_sum_indicator_le_add_log_le`**:
on `Fin 2 → Bool` with independent `Bernoulli(3 / 4)` coordinates and `δ = 3 / 4`, the bad
lower-tail event has exact probability `1 / 16`, strictly between `0` and `3 / 4`. -/
theorem exists_nontrivial_adaptive_indicator_witness :
    ∃ (μ : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (A : ℕ → Set (Fin 2 → Bool)) (δ : ℝ),
      IsProbabilityMeasure μ ∧
      0 < δ ∧ δ < 1 ∧
      (∀ k < 2, MeasurableSet[ℱ (k + 1)] (A k)) ∧
      (∀ k < 2, (fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k]) ∧
      0 < μ.real {ω | (∑ k ∈ Finset.range 2, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
        (2 : ℝ) / 2 + Real.log δ} ∧
      μ.real {ω | (∑ k ∈ Finset.range 2, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
        (2 : ℝ) / 2 + Real.log δ} < δ := by
  let p : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  let μ := boolProdCoinMeasure 2 p
  let ℱ := boolCoordFiltration 2
  let A : ℕ → Set (Fin 2 → Bool) := fun k ↦
    if hk : k < 2 then {ω | ω ⟨k, hk⟩ = true} else Set.univ
  have hA_meas : ∀ k < 2, MeasurableSet[ℱ (k + 1)] (A k) := fun k hk ↦ by
    simp only [A, hk, ↓reduceDIte]
    exact measurableSet_boolCoordFiltration_true 2 hk
  have hA_prob : ∀ k < 2,
      (fun _ ↦ (3 / 4 : ℝ)) ≤ᵐ[μ] μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k] :=
    fun k hk ↦ by
      have hce := condExp_boolCoord_indicator 2 p hk
      simp only [A, hk, ↓reduceDIte]
      simpa only [p] using hce.symm.le
  have hlog_neg : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hlog_gt : (-1 : ℝ) < Real.log (3 / 4) := neg_one_lt_log_three_div_four
  have hA0 : A 0 = {ω : Fin 2 → Bool | ω 0 = true} := by simp [A]
  have hA1 : A 1 = {ω : Fin 2 → Bool | ω 1 = true} := by simp [A]
  have hset :
      {ω : Fin 2 → Bool | (∑ k ∈ Finset.range 2, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
        (2 : ℝ) / 2 + Real.log (3 / 4)} =
        Set.univ.pi (fun _ : Fin 2 ↦ {false}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hA0, hA1, Set.indicator_apply, Set.mem_univ_pi, Set.mem_singleton_iff]
    constructor
    · intro hle k
      fin_cases k
      · by_cases h0 : ω 0 = true
        · have h1nn : (0 : ℝ) ≤ if ω 1 = true then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          simp only [h0, ↓reduceIte] at hle
          linarith
        · exact Bool.eq_false_iff.mpr h0
      · by_cases h1 : ω 1 = true
        · have h0nn : (0 : ℝ) ≤ if ω 0 = true then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          simp only [h1, ↓reduceIte] at hle
          linarith
        · exact Bool.eq_false_iff.mpr h1
    · intro hfalse
      simp [hfalse 0, hfalse 1]
      linarith
  have hprob :
      μ.real {ω | (∑ k ∈ Finset.range 2, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
        (2 : ℝ) / 2 + Real.log (3 / 4)} = 1 / 16 := by
    rw [hset, measureReal_def]
    dsimp only [μ, boolProdCoinMeasure]
    rw [Measure.pi_pi]
    simp only [Fin.prod_univ_two, ENNReal.toReal_mul, ← measureReal_def,
      bernoulliMeasure_real_apply_of_notMem_of_mem (x := true) (y := false) p
        (MeasurableSet.singleton false) (by decide) rfl]
    norm_num [p]
  refine ⟨μ, ℱ, A, 3 / 4, inferInstance, by norm_num, by norm_num, hA_meas, hA_prob, ?_, ?_⟩
  · rw [hprob]; norm_num
  · rw [hprob]; norm_num

/-- **Sharpness of the `3 / 4` conditional lower bound (`p ∈ [0, 1 / 2)`)**:
for every `p ∈ Set.Ico (0 : ℝ) (1 / 2)` and every `δ ∈ Set.Ioo (0 : ℝ) 1`, there exist a
horizon `T : ℕ`, a probability measure `μ` on `Fin T → Bool`, a filtration `ℱ`, and
`ℱ (k + 1)`-measurable events `A k` satisfying `μ[Set.indicator (A k) 1 | ℱ k] =ᵐ[μ] fun _ ↦ p`
whose lower-tail probability strictly exceeds `δ`. -/
theorem exists_bernoulli_lt_half_violating_chernoff_tail {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (T : ℕ) (μ : Measure (Fin T → Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin T → Bool)))
      (A : ℕ → Set (Fin T → Bool)),
      IsProbabilityMeasure μ ∧
      (∀ k < T, MeasurableSet[ℱ (k + 1)] (A k)) ∧
      (∀ k < T, μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ] fun _ ↦ p) ∧
      δ < μ.real {ω | (∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
        (T : ℝ) / 2 + Real.log δ} := by
  let p' : unitInterval := ⟨p, hp0, by linarith⟩
  let eps : ℝ := 1 / 2 - p
  have heps : 0 < eps := sub_pos.mpr hp1
  let L : ℝ := -Real.log δ
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hδ0 hδ1)
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * L / eps + 1 / ((1 - δ) * eps ^ 2) + 1)
  have hT_pos : 0 < (T : ℝ) := lt_trans (by positivity) hT
  let μ := boolProdCoinMeasure T p'
  let ℱ := boolCoordFiltration T
  let A : ℕ → Set (Fin T → Bool) := fun k ↦
    if hk : k < T then {ω | ω ⟨k, hk⟩ = true} else Set.univ
  have hA_meas : ∀ k < T, MeasurableSet[ℱ (k + 1)] (A k) := fun k hk ↦ by
    simp only [A, hk, ↓reduceDIte]
    exact measurableSet_boolCoordFiltration_true T hk
  have hA_prob : ∀ k < T, μ[Set.indicator (A k) (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ] fun _ ↦ p :=
    fun k hk ↦ by
      simp only [A, hk, ↓reduceDIte]
      simpa only [p'] using condExp_boolCoord_indicator T p' hk
  let X₁ : Bool → ℝ := fun b ↦ if b then 1 else 0
  let S : (Fin T → Bool) → ℝ := fun ω ↦ ∑ k : Fin T, X₁ (ω k)
  have hX₁_mem : MemLp X₁ 2 (bernoulliMeasure true false p') :=
    memLp_of_bounded (ae_of_all _ fun b ↦ by cases b <;> norm_num [X₁] :
      ∀ᵐ b ∂bernoulliMeasure true false p', X₁ b ∈ Set.Icc (0 : ℝ) 1)
      (Measurable.of_discrete).aestronglyMeasurable 2
  have hS_mem : MemLp S 2 μ := by
    have hS_eq : S = ∑ k : Fin T, fun ω ↦ X₁ (ω k) := by
      ext ω
      simp only [S, Finset.sum_apply]
    rw [hS_eq]
    exact memLp_finsetSum' _ fun k _ ↦
      hX₁_mem.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin T ↦ bernoulliMeasure true false p') k)
  have hS_mean : μ[S] = (T : ℝ) * p := by
    dsimp only [S]
    rw [integral_finsetSum]
    · have hterm : ∀ k : Fin T, ∫ ω, X₁ (ω k) ∂μ = p := fun k ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin T ↦ bernoulliMeasure true false p') k
        have hint_comp :=
          hmp.hasLaw.integral_comp (Measurable.of_discrete (f := X₁)).aestronglyMeasurable
        change (∫ x, (X₁ ∘ Function.eval k) x ∂μ) = ∫ x, X₁ x ∂bernoulliMeasure true false p'
          at hint_comp
        simp only [Function.comp_def, Function.eval] at hint_comp
        rw [hint_comp, integral_bernoulliMeasure]
        simp [X₁, p']
      simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    · intro k _
      exact (hX₁_mem.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin T ↦ bernoulliMeasure true false p') k)).integrable
        one_le_two
  have hS_var : variance S μ ≤ (T : ℝ) * (1 / 4) := by
    have hS_eq : S = ∑ k : Fin T, fun ω ↦ X₁ (ω k) := by
      ext ω
      simp only [S, Finset.sum_apply]
    rw [hS_eq]
    dsimp only [μ, boolProdCoinMeasure]
    rw [variance_sum_pi (fun _ ↦ hX₁_mem)]
    have hvar1 : variance X₁ (bernoulliMeasure true false p') ≤ 1 / 4 := by
      have hIcc : ∀ᵐ b ∂bernoulliMeasure true false p', X₁ b ∈ Set.Icc (0 : ℝ) 1 :=
        ae_of_all _ fun b ↦ by cases b <;> norm_num [X₁]
      have hle := variance_le_sub_mul_sub hIcc (Measurable.of_discrete).aemeasurable
      have hm : (bernoulliMeasure true false p')[X₁] = p := by
        rw [integral_bernoulliMeasure]
        simp [X₁, p']
      rw [hm] at hle
      have hquad : (1 - p) * (p - 0) ≤ 1 / 4 := by nlinarith
      exact hle.trans hquad
    calc
      ∑ _ : Fin T, variance X₁ (bernoulliMeasure true false p')
          ≤ ∑ _ : Fin T, (1 / 4 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hvar1
      _ = (T : ℝ) * (1 / 4) := by simp
  let c : ℝ := (T : ℝ) * eps / 2
  have hc_pos : 0 < c := by positivity
  have hcheb := meas_ge_le_variance_div_sq hS_mem hc_pos
  have hL_le : L ≤ (T : ℝ) * eps / 2 := by
    have hT1 : 2 * L / eps < (T : ℝ) := by
      have hpos1 : 0 ≤ 1 / ((1 - δ) * eps ^ 2) + 1 := by positivity
      linarith
    have hT2 := (div_lt_iff₀ heps).mp hT1
    linarith
  have hsum_eq_S : ∀ ω, ∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω = S ω := by
    intro ω
    symm
    dsimp only [S]
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkT : k < T := Finset.mem_range.mp hk
    simp only [hkT, ↓reduceDIte, A, Set.indicator_apply, Set.mem_ofPred_eq, X₁]
  have hcompl_sub :
      {ω : Fin T → Bool | (∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
          (T : ℝ) / 2 + Real.log δ}ᶜ ⊆
        {ω : Fin T → Bool | c ≤ |S ω - μ[S]|} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, hsum_eq_S] at hω
    simp only [Set.mem_ofPred_eq, hS_mean]
    have hdiff : c ≤ S ω - (T : ℝ) * p := by
      dsimp only [c, eps, L] at hL_le ⊢
      linarith
    exact hdiff.trans (le_abs_self _)
  have hcompl_lt :
      μ.real {ω | (∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
          (T : ℝ) / 2 + Real.log δ}ᶜ < 1 - δ := by
    have h1 : μ {ω | c ≤ |S ω - μ[S]|} ≤ ENNReal.ofReal ((T : ℝ) * (1 / 4) / c ^ 2) :=
      hcheb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hS_var (sq_nonneg c)))
    have h2 : (T : ℝ) * (1 / 4) / c ^ 2 < 1 - δ := by
      have hc_sq : c ^ 2 = (T : ℝ) ^ 2 * eps ^ 2 / 4 := by
        dsimp only [c]
        ring
      rw [hc_sq]
      have hdiv_eq : (T : ℝ) * (1 / 4) / ((T : ℝ) ^ 2 * eps ^ 2 / 4) = 1 / ((T : ℝ) * eps ^ 2) := by
        field_simp [hT_pos.ne', heps.ne']
      rw [hdiv_eq, div_lt_iff₀ (mul_pos hT_pos (sq_pos_of_ne_zero heps.ne'))]
      have hT3 : 1 / ((1 - δ) * eps ^ 2) < (T : ℝ) := by
        have hpos2 : 0 ≤ 2 * L / eps := by positivity
        linarith
      have hT4 := (div_lt_iff₀ (mul_pos h1mδ (sq_pos_of_ne_zero heps.ne'))).mp hT3
      linarith
    have h3 : μ.real {ω | c ≤ |S ω - μ[S]|} < 1 - δ := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_lt
        (by rw [ENNReal.toReal_ofReal (by positivity)]; exact h2)
    exact (measureReal_mono hcompl_sub).trans_lt h3
  have hmeas_E :
      MeasurableSet {ω : Fin T → Bool |
        (∑ k ∈ Finset.range T, Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤
          (T : ℝ) / 2 + Real.log δ} :=
    MeasurableSet.of_discrete
  have hmain : δ < μ.real {ω | (∑ k ∈ Finset.range T,
      Set.indicator (A k) (fun _ ↦ (1 : ℝ)) ω) ≤ (T : ℝ) / 2 + Real.log δ} := by
    have hcompl_eq := probReal_compl_eq_one_sub (μ := μ) hmeas_E
    linarith
  exact ⟨T, μ, ℱ, A, inferInstance, hA_meas, hA_prob, hmain⟩

/-- **Necessity of the `1 / 4` cutoff constant**: on `Fin 2 → ℕ` with independent
`geometricMeasure (1 / 2)` variables and `δ = 1 / 2`, replacing the threshold `1 / (4 * q)` by
`1 / q` violates the `(T : ℝ) / 2 + Real.log δ` tail bound since `(3 / 4) ^ 2 = 9 / 16 > 1 / 2`. -/
theorem exists_iid_geometric_larger_cutoff_violating_tail :
    ∃ (μ : Measure (Fin 2 → ℕ)) (F : Fin 2 → (Fin 2 → ℕ) → ℕ)
      (q : unitInterval) (δ : ℝ),
      0 < (q : ℝ) ∧ 0 < δ ∧ δ < 1 ∧
      iIndepFun F μ ∧
      (∀ k : Fin 2, HasLaw (F k) (geometricMeasure q) μ) ∧
      δ < μ.real {ω | (∑ k : Fin 2,
        if 1 / (q : ℝ) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
        (2 : ℝ) / 2 + Real.log δ} := by
  let q : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure (Fin 2 → ℕ) := Measure.pi fun _ : Fin 2 ↦ geometricMeasure q
  let F : Fin 2 → (Fin 2 → ℕ) → ℕ := fun k ω ↦ ω k
  have hq : 0 < (q : ℝ) := by norm_num [q]
  have hq0 : q ≠ 0 := by intro h; simpa [q] using congrArg Subtype.val h
  have hF_indep : iIndepFun F μ := by
    simpa only [μ, F] using
      (iIndepFun_pi (μ := fun _ : Fin 2 ↦ geometricMeasure q)
        (X := fun _ n ↦ n) fun _ ↦ measurable_id.aemeasurable)
  have hF_law : ∀ k : Fin 2, HasLaw (F k) (geometricMeasure q) μ := fun k ↦ by
    simpa only [μ, F] using (measurePreserving_eval (fun _ : Fin 2 ↦ geometricMeasure q) k).hasLaw
  have hlog_gt : (-1 : ℝ) < Real.log (1 / 2) := log_half_gt_neg_one
  have hsub :
      Set.univ.pi (fun _ : Fin 2 ↦ {n : ℕ | n ≤ 1}) ⊆
        {ω : Fin 2 → ℕ | (∑ k : Fin 2,
          if 1 / (q : ℝ) < ((F k ω + 1 : ℕ) : ℝ) then (1 : ℝ) else 0) ≤
          (2 : ℝ) / 2 + Real.log (1 / 2)} := by
    intro ω hω
    simp only [Set.mem_univ_pi, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq, F, Fin.sum_univ_two, q]
    have h1q : (1 / (1 / 2 : ℝ) : ℝ) = 2 := by norm_num
    rw [h1q]
    have h0 : ¬ ((2 : ℝ) < ((ω 0 + 1 : ℕ) : ℝ)) := by
      exact_mod_cast (by have := hω 0; omega : ¬ 2 < ω 0 + 1)
    have h1 : ¬ ((2 : ℝ) < ((ω 1 + 1 : ℕ) : ℝ)) := by
      exact_mod_cast (by have := hω 1; omega : ¬ 2 < ω 1 + 1)
    simp only [h0, h1, ↓reduceIte]
    linarith
  have hbox :
      μ.real (Set.univ.pi (fun _ : Fin 2 ↦ {n : ℕ | n ≤ 1})) = 9 / 16 := by
    rw [measureReal_def, Measure.pi_pi]
    simp only [Fin.prod_univ_two, ENNReal.toReal_mul, ← measureReal_def,
      TauCeti.Probability.geometricMeasure_real_Iic hq0 1]
    norm_num [q]
  refine ⟨μ, F, q, 1 / 2, hq, by norm_num, by norm_num, hF_indep, hF_law, ?_⟩
  refine lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 9 / 16) ?_
  rw [← hbox]
  exact measureReal_mono hsub

end Witnesses

end ProbabilityTheory

end
