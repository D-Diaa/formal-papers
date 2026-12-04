/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Moments.Basic

/-!
# Nagaev's Finite-Variance Truncation Inequality

This module establishes Nagaev's (1979, inequality (1.56)) exponential-truncation tail bound for
finite sums of centered i.i.d. finite-variance real random variables:

1. **Elementary scalar exponential inequalities**: for `p > 0` and `v ≤ p`,
   `Real.exp v - 1 - v ≤ ((Real.exp p - 1 - p) / p ^ 2) * v ^ 2 ≤ (Real.exp p / p ^ 2) * v ^ 2`,
   with the rescaled bound `Real.exp (t * s) ≤ 1 + t * s + (Real.exp (t * y) / y ^ 2) * s ^ 2`
   (`t > 0`, `y > 0`, `s ≤ y`).
2. **Nagaev truncation inequality**: for mutually independent, identically distributed, centered
   `L²` random variables `(X i)` and any finite index set `s` (or `Finset.range m`) and
   thresholds `u > 0`, `y > 0`,
   `P.real {ω | u ≤ ∑ i ∈ Finset.range m, X i ω} ≤`
   `m * P.real {ω | y ≤ X 0 ω} + (e * m * Var[X 0; P] / (u * y)) ^ (u / y)`,
   with strict-exceedance, lower-tail, and two-sided variants.
3. **Standard specializations**: half-threshold (`y = u / 2`), linear-scaling (`u = ε * m`,
   `y = ε * m / 2`), general quadratic-exponent (`0 < y`, `2 * y ≤ u`), and shifted-threshold
   (`u = ε * l + y'`, `y = ε * l / 3`) bounds.
4. **Convolution-power formulation**: specialization to `μ.convolutionPower m` for any centered
   finite-variance probability measure `μ` on `ℝ` via `hasLaw_sum_pi_convolutionPower`.
5. **Non-vacuity and sharpness witnesses**: an active Rademacher witness on `ℕ → ℝ`, a skewed
   two-point counterexample for necessity of `m * P(y ≤ X 0)`, and a positive-variance uncentered
   counterexample for necessity of `∫ X 0 = 0`.

## Main results

* `ProbabilityTheory.exp_sub_one_sub_le_div_sq_mul_sq`,
  `ProbabilityTheory.exp_sub_one_sub_le_exp_div_sq`,
  `ProbabilityTheory.exp_mul_le_one_add_mul_add_exp_div_sq`: scalar exponential majorants.
* `ProbabilityTheory.measureReal_finset_sum_ge_le_nagaev`,
  `ProbabilityTheory.measureReal_sum_ge_le_nagaev`,
  `ProbabilityTheory.measureReal_sum_gt_le_nagaev`,
  `ProbabilityTheory.measureReal_sum_le_neg_le_nagaev`,
  `ProbabilityTheory.measureReal_sum_lt_neg_le_nagaev`,
  `ProbabilityTheory.measureReal_abs_sum_ge_le_nagaev`: core finite-sum Nagaev tail bounds.
* `ProbabilityTheory.measureReal_sum_ge_le_nagaev_half`,
  `ProbabilityTheory.measureReal_sum_gt_le_nagaev_half`,
  `ProbabilityTheory.measureReal_sum_le_neg_le_nagaev_half`,
  `ProbabilityTheory.measureReal_sum_lt_neg_le_nagaev_half`,
  `ProbabilityTheory.measureReal_sum_ge_le_nagaev_linear`,
  `ProbabilityTheory.measureReal_sum_gt_le_nagaev_linear`,
  `ProbabilityTheory.measureReal_sum_le_neg_le_nagaev_linear`,
  `ProbabilityTheory.measureReal_sum_lt_neg_le_nagaev_linear`,
  `ProbabilityTheory.measureReal_sum_ge_le_nagaev_sq`,
  `ProbabilityTheory.measureReal_sum_le_neg_le_nagaev_sq`,
  `ProbabilityTheory.measureReal_sum_ge_le_nagaev_add`,
  `ProbabilityTheory.measureReal_sum_gt_le_nagaev_add`,
  `ProbabilityTheory.measureReal_sum_le_neg_le_nagaev_add`,
  `ProbabilityTheory.measureReal_sum_lt_neg_le_nagaev_add`,
  `ProbabilityTheory.measureReal_sum_ge_le_nagaev_add_uniform`,
  `ProbabilityTheory.measureReal_sum_gt_le_nagaev_add_uniform`,
  `ProbabilityTheory.measureReal_sum_le_neg_le_nagaev_add_uniform`,
  `ProbabilityTheory.measureReal_sum_lt_neg_le_nagaev_add_uniform`: half-threshold, linear-scaling,
  quadratic-exponent, and shifted-threshold specializations.
* `MeasureTheory.Measure.convolutionPower_real_Ici_le_nagaev`,
  `MeasureTheory.Measure.convolutionPower_real_Iic_neg_le_nagaev`: convolution-power forms on `ℝ`.
* `ProbabilityTheory.exists_nontrivial_nagaev_rademacher`,
  `ProbabilityTheory.exists_nagaev_without_truncation_tail_fails`,
  `ProbabilityTheory.exists_not_centered_nagaev_fails`: non-vacuity and sharpness witnesses.

## References

* S. V. Nagaev, *Large deviations of sums of independent random variables*, Annals of Probability
  **7** (1979), no. 5, 745–789, doi:10.1007/bf00972010.
* I. Pinelis, *Optimum bounds for the distributions of martingales in Banach spaces*, Annals of
  Probability **22** (1994), no. 4, 1679–1706, doi:10.1214/aop/1176988477.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, doi:10.1093/acprof:oso/9780199535255.001.0001,
  ISBN 978-0-19-953525-5.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **23**, Springer, Berlin, 1991, doi:10.1007/978-3-642-20212-4.

## Tags

probability, concentration inequalities, Nagaev inequality, truncation, heavy tails, finite variance
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Elementary scalar exponential inequalities -/

section ScalarExponential

private lemma hasSum_exp_sub_one_sub_div_sq {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ x ^ n / (Nat.factorial (n + 2) : ℝ))
      ((Real.exp x - 1 - x) / x ^ 2) := by
  have hexp : HasSum (fun n : ℕ ↦ x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h2 : HasSum (fun n : ℕ ↦ x ^ (n + 2) / (Nat.factorial (n + 2) : ℝ))
      (Real.exp x - 1 - x) := by
    simpa [Finset.sum_range_succ, sub_sub] using (hasSum_nat_add_iff' 2).2 hexp
  refine (h2.div_const (x ^ 2)).congr_fun fun n ↦ ?_
  rw [pow_add]
  field_simp [hx.ne']

/-- For every `p > 0` and `v ≤ p`,
`Real.exp v - 1 - v ≤ ((Real.exp p - 1 - p) / p ^ 2) * v ^ 2`. -/
theorem exp_sub_one_sub_le_div_sq_mul_sq {p v : ℝ} (hp : 0 < p) (hv : v ≤ p) :
    Real.exp v - 1 - v ≤ ((Real.exp p - 1 - p) / p ^ 2) * v ^ 2 := by
  have hK_ge : (1 / 2 : ℝ) ≤ (Real.exp p - 1 - p) / p ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hp)]
    linarith [Real.quadratic_le_exp_of_nonneg hp.le]
  rcases le_or_gt v 0 with hv0 | hv_pos
  · linarith [Real.exp_le_one_add_add_sq_div_two_of_nonpos hv0,
      mul_le_mul_of_nonneg_right hK_ge (sq_nonneg v)]
  · exact (div_le_iff₀ (sq_pos_of_pos hv_pos)).mp <| hasSum_le
      (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hv_pos.le hv n) (by positivity))
      (hasSum_exp_sub_one_sub_div_sq hv_pos) (hasSum_exp_sub_one_sub_div_sq hp)

/-- For every `p > 0` and `v ≤ p`, `Real.exp v - 1 - v ≤ (Real.exp p / p ^ 2) * v ^ 2`. -/
theorem exp_sub_one_sub_le_exp_div_sq {p v : ℝ} (hp : 0 < p) (hv : v ≤ p) :
    Real.exp v - 1 - v ≤ (Real.exp p / p ^ 2) * v ^ 2 := by
  have h1 : (Real.exp p - 1 - p) / p ^ 2 ≤ Real.exp p / p ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg p)
  exact (exp_sub_one_sub_le_div_sq_mul_sq hp hv).trans
    (mul_le_mul_of_nonneg_right h1 (sq_nonneg v))

/-- Rescaled exponential truncation bound: for `t > 0`, `y > 0`, and `s ≤ y`,
`Real.exp (t * s) ≤ 1 + t * s + (Real.exp (t * y) / y ^ 2) * s ^ 2`. -/
theorem exp_mul_le_one_add_mul_add_exp_div_sq {t y s : ℝ} (ht : 0 < t) (hy : 0 < y)
    (hs : s ≤ y) :
    Real.exp (t * s) ≤ 1 + t * s + (Real.exp (t * y) / y ^ 2) * s ^ 2 := by
  have h := exp_sub_one_sub_le_exp_div_sq (mul_pos ht hy) (mul_le_mul_of_nonneg_left hs ht.le)
  have heq : (Real.exp (t * y) / (t * y) ^ 2) * (t * s) ^ 2 =
      (Real.exp (t * y) / y ^ 2) * s ^ 2 := by field_simp [ht.ne', hy.ne']
  linarith

end ScalarExponential

/-! ### Nagaev's finite-variance truncation inequality -/

section NagaevCore

private def upperTrunc (y z : ℝ) : ℝ := if z < y then z else 0

private lemma measurable_upperTrunc (y : ℝ) : Measurable (upperTrunc y) :=
  measurable_id.ite measurableSet_Iio measurable_const

private lemma upperTrunc_le {y z : ℝ} (hy : 0 < y) : upperTrunc y z ≤ y := by
  dsimp only [upperTrunc]
  split_ifs with hz <;> [exact hz.le; exact hy.le]

private lemma upperTrunc_le_self {y z : ℝ} (hy : 0 < y) : upperTrunc y z ≤ z := by
  dsimp only [upperTrunc]
  split_ifs with hz <;> [exact le_rfl; exact hy.le.trans (not_lt.mp hz)]

private lemma abs_upperTrunc_le (y z : ℝ) : |upperTrunc y z| ≤ |z| := by
  dsimp only [upperTrunc]
  split_ifs <;> [exact le_rfl; exact abs_zero.trans_le (abs_nonneg z)]

private lemma sq_upperTrunc_le (y z : ℝ) : (upperTrunc y z) ^ 2 ≤ z ^ 2 := by
  rw [← sq_abs (upperTrunc y z), ← sq_abs z]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_upperTrunc_le y z) 2

private lemma upperTrunc_mgf_le {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hMem : MemLp Z 2 P') (hMean : ∫ ω, Z ω ∂P' = 0)
    (hvar_pos : 0 < variance Z P') {m : ℕ} (hm_pos : (0 : ℝ) < m) {u y : ℝ} (hy : 0 < y)
    {t : ℝ} (ht_pos : 0 < t) (hty_eq : Real.exp (t * y) = u * y / (m * variance Z P')) :
    mgf (upperTrunc y ∘ Z) P' t ≤ Real.exp (u / (m * y)) := by
  let Y₀ : Ω' → ℝ := upperTrunc y ∘ Z
  have hY₀_aem : AEMeasurable Y₀ P' :=
    (measurable_upperTrunc y).comp_aemeasurable hMem.aemeasurable
  have hY₀_int : Integrable Y₀ P' :=
    (hMem.integrable one_le_two).mono hY₀_aem.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [Y₀, Function.comp_apply]
        simpa only [Real.norm_eq_abs] using abs_upperTrunc_le y (Z ω))
  have hY₀_sq_int : Integrable (fun ω ↦ (Y₀ ω) ^ 2) P' :=
    hMem.integrable_sq.mono (hY₀_aem.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp only [Y₀, Function.comp_apply]
        simpa only [Real.norm_of_nonneg (sq_nonneg _)] using sq_upperTrunc_le y (Z ω))
  have hY₀_mean : ∫ ω, Y₀ ω ∂P' ≤ 0 :=
    (integral_mono hY₀_int (hMem.integrable one_le_two) fun ω ↦ upperTrunc_le_self hy).trans_eq
      hMean
  have hY₀_sq_mean : ∫ ω, (Y₀ ω) ^ 2 ∂P' ≤ variance Z P' :=
    (integral_mono hY₀_sq_int hMem.integrable_sq fun ω ↦ sq_upperTrunc_le y (Z ω)).trans_eq
      (variance_of_integral_eq_zero hMem.aemeasurable hMean).symm
  have hpt : ∀ ω, Real.exp (t * Y₀ ω) ≤
      1 + t * Y₀ ω + (Real.exp (t * y) / y ^ 2) * (Y₀ ω) ^ 2 :=
    fun ω ↦ exp_mul_le_one_add_mul_add_exp_div_sq ht_pos hy (upperTrunc_le hy)
  have hint_exp : Integrable (fun ω ↦ Real.exp (t * Y₀ ω)) P' :=
    integrable_exp_mul_of_le t y ht_pos.le hY₀_aem (ae_of_all _ fun ω ↦ upperTrunc_le hy)
  have hint1 : Integrable (fun ω ↦ 1 + t * Y₀ ω) P' :=
    (integrable_const 1).add (hY₀_int.const_mul t)
  have hint_ub : Integrable
      (fun ω ↦ 1 + t * Y₀ ω + (Real.exp (t * y) / y ^ 2) * (Y₀ ω) ^ 2) P' :=
    hint1.add (hY₀_sq_int.const_mul _)
  have hmgf_le : mgf Y₀ P' t ≤ 1 + (Real.exp (t * y) / y ^ 2) * variance Z P' := calc
    mgf Y₀ P' t
        ≤ ∫ ω, (1 + t * Y₀ ω + (Real.exp (t * y) / y ^ 2) * (Y₀ ω) ^ 2) ∂P' :=
          integral_mono hint_exp hint_ub hpt
    _ = 1 + t * ∫ ω, Y₀ ω ∂P' + (Real.exp (t * y) / y ^ 2) * ∫ ω, (Y₀ ω) ^ 2 ∂P' := by
          rw [integral_add hint1 (hY₀_sq_int.const_mul _),
            integral_add (integrable_const 1) (hY₀_int.const_mul t), integral_const_mul,
            integral_const_mul]
          simp
    _ ≤ 1 + 0 + (Real.exp (t * y) / y ^ 2) * variance Z P' := by
          gcongr
          exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le hY₀_mean
    _ = 1 + (Real.exp (t * y) / y ^ 2) * variance Z P' := by ring
  have hterm_eq : (Real.exp (t * y) / y ^ 2) * variance Z P' = u / (m * y) := by
    rw [hty_eq]
    field_simp [hm_pos.ne', hvar_pos.ne', hy.ne']
  rw [hterm_eq] at hmgf_le
  exact hmgf_le.trans (by linarith [Real.add_one_le_exp (u / (m * y))])

/-- **Nagaev's finite-variance truncation upper-tail inequality** for a finite index set `s`:
for mutually independent variables `(X i)` identically distributed as a centered `L²` variable `Z`
on `(Ω', P')` and any `u > 0`, `y > 0`,
`P.real {ω | u ≤ ∑ i ∈ s, X i ω} ≤`
`s.card * P'.real {ω | y ≤ Z ω} + (e * s.card * Var[Z; P'] / (u * y)) ^ (u / y)`. -/
theorem measureReal_finset_sum_ge_le_nagaev {ι Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ι → Ω → ℝ} {Z : Ω' → ℝ} (hInd : iIndepFun X P)
    (s : Finset ι) (hIdent : ∀ i ∈ s, IdentDistrib (X i) Z P P') (hMem : MemLp Z 2 P')
    (hMean : ∫ ω, Z ω ∂P' = 0) {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    P.real {ω | u ≤ ∑ i ∈ s, X i ω} ≤
      (s.card : ℝ) * P'.real {ω | y ≤ Z ω} +
        (Real.exp 1 * (s.card : ℝ) * variance Z P' / (u * y)) ^ (u / y) := by
  classical
  have huy_pos : 0 < u * y := mul_pos hu hy
  have hdiv_pos : 0 < u / y := div_pos hu hy
  -- Step 1: degenerate index set (`s = ∅`) or zero variance (`Z = 0` a.e.)
  by_cases hs0 : s.card = 0
  · rw [Finset.card_eq_zero.mp hs0]
    rw [show {ω : Ω | u ≤ ∑ i ∈ (∅ : Finset ι), X i ω} = ∅ by ext ω; simp [not_le.mpr hu]]
    simp [measureReal_empty, Real.zero_rpow hdiv_pos.ne']
  have hm_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
  let V : ℝ := (s.card : ℝ) * variance Z P'
  have hvar_nn : 0 ≤ variance Z P' := variance_nonneg Z P'
  rcases eq_or_lt_of_le hvar_nn with hvar0 | hvar_pos
  · have hZ0 : ∀ᵐ ω ∂P', Z ω = 0 := by
      simpa only [hMean] using ae_eq_integral_of_variance_eq_zero hMem hvar0.symm
    have hXi0 : ∀ i ∈ s, ∀ᵐ ω ∂P, X i ω = 0 := fun i hi ↦
      (hIdent i hi).symm.ae_snd (measurableSet_singleton (0 : ℝ)) hZ0
    have hsum0 : ∀ᵐ ω ∂P, ∑ i ∈ s, X i ω = 0 := by
      filter_upwards [(Filter.eventually_all_finset s).2 hXi0] with ω hω
      exact Finset.sum_eq_zero hω
    have hnull : P.real {ω | u ≤ ∑ i ∈ s, X i ω} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hsum0)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    rw [hnull]
    positivity
  -- Step 2: trivial regime `u * y ≤ V` (exponential term is at least `1`)
  have hV_pos : 0 < V := mul_pos hm_pos hvar_pos
  by_cases hV_ge : u * y ≤ V
  · have hprob : P.real {ω | u ≤ ∑ i ∈ s, X i ω} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
    have he1 : 1 ≤ Real.exp 1 := (Real.one_lt_exp_iff.mpr one_pos).le
    have hbase : 1 ≤ Real.exp 1 * V / (u * y) := by rw [one_le_div huy_pos]; nlinarith
    have hrpow : 1 ≤ (Real.exp 1 * V / (u * y)) ^ (u / y) := Real.one_le_rpow hbase hdiv_pos.le
    have hterm1 : 0 ≤ (s.card : ℝ) * P'.real {ω | y ≤ Z ω} :=
      mul_nonneg hm_pos.le measureReal_nonneg
    rw [show Real.exp 1 * (s.card : ℝ) * variance Z P' = Real.exp 1 * V from mul_assoc _ _ _]
    linarith
  push Not at hV_ge
  -- Step 3: truncate summands above at `y` and bound the truncated MGF at `t = y⁻¹ log(u * y / V)`
  let Y : ι → Ω → ℝ := fun i ↦ upperTrunc y ∘ X i
  let Y₀ : Ω' → ℝ := upperTrunc y ∘ Z
  have hY_ind : iIndepFun Y P := hInd.comp (fun _ ↦ upperTrunc y) (fun _ ↦ measurable_upperTrunc y)
  have hY_ident : ∀ i ∈ s, IdentDistrib (Y i) Y₀ P P' :=
    fun i hi ↦ (hIdent i hi).comp (measurable_upperTrunc y)
  let t : ℝ := y⁻¹ * Real.log (u * y / V)
  have ht_pos : 0 < t := mul_pos (inv_pos.mpr hy) (Real.log_pos ((one_lt_div hV_pos).mpr hV_ge))
  have hty_eq : Real.exp (t * y) = u * y / V := by
    rw [show t * y = Real.log (u * y / V) by dsimp only [t]; field_simp [hy.ne'],
      Real.exp_log (div_pos huy_pos hV_pos)]
  have hY₀_mgf : mgf Y₀ P' t ≤ Real.exp (u / ((s.card : ℝ) * y)) :=
    upperTrunc_mgf_le hMem hMean hvar_pos hm_pos hy ht_pos hty_eq
  -- Step 4: product MGF bound and Chernoff estimate for the truncated sum
  have hS_mgf : mgf (fun ω ↦ ∑ i ∈ s, Y i ω) P t ≤ Real.exp (u / y) := by
    have hprod : mgf (fun ω ↦ ∑ i ∈ s, Y i ω) P t = ∏ i ∈ s, mgf (Y i) P t :=
      hY_ind.mgf_sum_of_aemeasurable fun i hi ↦ (hY_ident i hi).aemeasurable_fst
    have hpow : ∏ i ∈ s, mgf (Y i) P t = mgf Y₀ P' t ^ s.card := by
      rw [← Finset.prod_const (mgf Y₀ P' t)]
      exact Finset.prod_congr rfl fun i hi ↦ mgf_congr_of_identDistrib (Y i) Y₀ (hY_ident i hi) t
    rw [hprod, hpow]
    calc mgf Y₀ P' t ^ s.card ≤ (Real.exp (u / ((s.card : ℝ) * y))) ^ s.card :=
          pow_le_pow_left₀ mgf_nonneg hY₀_mgf s.card
      _ = Real.exp ((s.card : ℝ) * (u / ((s.card : ℝ) * y))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (u / y) := by congr 1; field_simp [hm_pos.ne', hy.ne']
  have hS_tail : P.real {ω | u ≤ ∑ i ∈ s, Y i ω} ≤ (Real.exp 1 * V / (u * y)) ^ (u / y) := by
    have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, Y i ω) P :=
      Finset.aemeasurable_fun_sum s fun i hi ↦ (hY_ident i hi).aemeasurable_fst
    have hS_le : ∀ᵐ ω ∂P, ∑ i ∈ s, Y i ω ≤ (s.card : ℝ) * y := ae_of_all _ fun ω ↦ by
      simpa using Finset.sum_le_card_nsmul s (fun i ↦ Y i ω) y fun i _ ↦ upperTrunc_le hy
    have hchern := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω ↦ ∑ i ∈ s, Y i ω)
      u ht_pos.le (integrable_exp_mul_of_le t ((s.card : ℝ) * y) ht_pos.le hS_meas hS_le)
    have hexp_eq : Real.exp (-t * u) * Real.exp (u / y) =
        (Real.exp 1 * V / (u * y)) ^ (u / y) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos (div_pos (mul_pos (Real.exp_pos 1) hV_pos) huy_pos)]
      congr 1
      have hlog_eq : Real.log (Real.exp 1 * V / (u * y)) = 1 - Real.log (u * y / V) := by
        rw [show Real.exp 1 * V / (u * y) = Real.exp 1 / (u * y / V) by
            field_simp [hV_pos.ne', huy_pos.ne'],
          Real.log_div (Real.exp_pos 1).ne' (div_pos huy_pos hV_pos).ne', Real.log_exp]
      rw [hlog_eq]; dsimp only [t]; field_simp [hy.ne']; ring
    calc P.real {ω | u ≤ ∑ i ∈ s, Y i ω}
        ≤ Real.exp (-t * u) * mgf (fun ω ↦ ∑ i ∈ s, Y i ω) P t := hchern
      _ ≤ Real.exp (-t * u) * Real.exp (u / y) := by gcongr
      _ = (Real.exp 1 * V / (u * y)) ^ (u / y) := hexp_eq
  -- Step 5: split `{u ≤ ∑ X}` into a large-jump union bound and `{u ≤ ∑ Y}`
  have hsub : {ω | u ≤ ∑ i ∈ s, X i ω} ⊆
      (⋃ i ∈ s, {ω | y ≤ X i ω}) ∪ {ω | u ≤ ∑ i ∈ s, Y i ω} := by
    intro ω hω
    by_cases hbig : ∃ i ∈ s, y ≤ X i ω
    · rcases hbig with ⟨i, hi, hxi⟩; exact Or.inl (Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
    · push Not at hbig
      right
      have hsum_eq : ∑ i ∈ s, Y i ω = ∑ i ∈ s, X i ω := Finset.sum_congr rfl fun i hi ↦ by
        simp only [Y, Function.comp_apply, upperTrunc, hbig i hi, ↓reduceIte]
      change u ≤ ∑ i ∈ s, Y i ω; rwa [hsum_eq]
  have htrunc : P.real (⋃ i ∈ s, {ω | y ≤ X i ω}) ≤ (s.card : ℝ) * P'.real {ω | y ≤ Z ω} := calc
    P.real (⋃ i ∈ s, {ω | y ≤ X i ω})
        ≤ ∑ i ∈ s, P.real {ω | y ≤ X i ω} := measureReal_biUnion_finset_le _ _
    _ = ∑ _i ∈ s, P'.real {ω | y ≤ Z ω} := Finset.sum_congr rfl fun i hi ↦ by
        have h1 : {ω | y ≤ X i ω} = X i ⁻¹' Set.Ici y := rfl
        have h2 : {ω | y ≤ Z ω} = Z ⁻¹' Set.Ici y := rfl
        rw [h1, h2, measureReal_def, measureReal_def,
          (hIdent i hi).measure_mem_eq measurableSet_Ici]
    _ = (s.card : ℝ) * P'.real {ω | y ≤ Z ω} := by simp
  have huni := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  rw [show Real.exp 1 * (s.card : ℝ) * variance Z P' = Real.exp 1 * V from mul_assoc _ _ _]
  linarith

/-- **Nagaev's finite-variance truncation inequality** (upper tail): for a centered i.i.d. sequence
`X : ℕ → Ω → ℝ` with finite second moment (`MemLp (X 0) 2 P`) on a probability space `(Ω, P)`,
and any `m : ℕ`, `u > 0`, `y > 0`,
`P.real {ω | u ≤ ∑ i ∈ Finset.range m, X i ω} ≤`
`m * P.real {ω | y ≤ X 0 ω} + (e * m * Var[X 0; P] / (u * y)) ^ (u / y)`. -/
theorem measureReal_sum_ge_le_nagaev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hInd : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (hMem : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (m : ℕ) {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    P.real {ω | u ≤ ∑ i ∈ Finset.range m, X i ω} ≤
      (m : ℝ) * P.real {ω | y ≤ X 0 ω} +
        (Real.exp 1 * (m : ℝ) * variance (X 0) P / (u * y)) ^ (u / y) := by
  simpa only [Finset.card_range] using
    measureReal_finset_sum_ge_le_nagaev hInd (Finset.range m) (fun i _ ↦ hIdent i)
      hMem hMean hu hy

private lemma measureReal_ofPred_lt_le_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (f : Ω → ℝ) (u : ℝ) :
    P.real {ω | u < f ω} ≤ P.real {ω | u ≤ f ω} :=
  measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top P _)

private lemma measureReal_ofPred_lt_le_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (f : Ω → ℝ) (u : ℝ) :
    P.real {ω | f ω < u} ≤ P.real {ω | f ω ≤ u} :=
  measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top P _)

/-- Strict-exceedance form of Nagaev's finite-variance truncation upper-tail inequality. -/
theorem measureReal_sum_gt_le_nagaev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hInd : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (hMem : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (m : ℕ) {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    P.real {ω | u < ∑ i ∈ Finset.range m, X i ω} ≤
      (m : ℝ) * P.real {ω | y ≤ X 0 ω} +
        (Real.exp 1 * (m : ℝ) * variance (X 0) P / (u * y)) ^ (u / y) :=
  (measureReal_ofPred_lt_le_ge P _ u).trans
    (measureReal_sum_ge_le_nagaev hInd hIdent hMem hMean m hu hy)

/-- Symmetric lower-tail Nagaev truncation inequality via `-X`. -/
theorem measureReal_sum_le_neg_le_nagaev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hInd : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (hMem : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (m : ℕ) {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω ≤ -u} ≤
      (m : ℝ) * P.real {ω | X 0 ω ≤ -y} +
        (Real.exp 1 * (m : ℝ) * variance (X 0) P / (u * y)) ^ (u / y) := by
  have hneg := measureReal_sum_ge_le_nagaev
    (X := fun i ω ↦ -X i ω) (hInd.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg))
    (fun i ↦ (hIdent i).comp measurable_neg) hMem.neg
    (by simpa only [integral_neg, neg_zero] using congrArg Neg.neg hMean) m hu hy
  have hvar : variance (fun ω ↦ -X 0 ω) P = variance (X 0) P := variance_fun_neg
  have hset1 : {ω | u ≤ ∑ i ∈ Finset.range m, -X i ω} =
      {ω | ∑ i ∈ Finset.range m, X i ω ≤ -u} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, le_neg]
  have hset2 : {ω | y ≤ -X 0 ω} = {ω | X 0 ω ≤ -y} := by
    ext ω; simp only [Set.mem_ofPred_eq, le_neg]
  rwa [hvar, hset1, hset2] at hneg

/-- Strict lower-tail form of Nagaev's finite-variance truncation inequality. -/
theorem measureReal_sum_lt_neg_le_nagaev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hInd : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (hMem : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (m : ℕ) {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω < -u} ≤
      (m : ℝ) * P.real {ω | X 0 ω ≤ -y} +
        (Real.exp 1 * (m : ℝ) * variance (X 0) P / (u * y)) ^ (u / y) :=
  (measureReal_ofPred_lt_le_le P _ (-u)).trans
    (measureReal_sum_le_neg_le_nagaev hInd hIdent hMem hMean m hu hy)

/-- Two-sided Nagaev finite-variance truncation inequality for `|∑ i ∈ Finset.range m, X i ω|`. -/
theorem measureReal_abs_sum_ge_le_nagaev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hInd : iIndepFun X P)
    (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P) (hMem : MemLp (X 0) 2 P)
    (hMean : ∫ ω, X 0 ω ∂P = 0) (m : ℕ) {u y : ℝ} (hu : 0 < u) (hy : 0 < y) :
    P.real {ω | u ≤ |∑ i ∈ Finset.range m, X i ω|} ≤
      (m : ℝ) * (P.real {ω | y ≤ X 0 ω} + P.real {ω | X 0 ω ≤ -y}) +
        2 * (Real.exp 1 * (m : ℝ) * variance (X 0) P / (u * y)) ^ (u / y) := by
  have h1 := measureReal_sum_ge_le_nagaev hInd hIdent hMem hMean m hu hy
  have h2 := measureReal_sum_le_neg_le_nagaev hInd hIdent hMem hMean m hu hy
  have h_abs := TauCeti.measureReal_le_abs_le_add (μ := P)
    (f := fun ω ↦ ∑ i ∈ Finset.range m, X i ω) (ε := u)
  rw [show {ω | u ≤ -(∑ i ∈ Finset.range m, X i ω)} = {ω | ∑ i ∈ Finset.range m, X i ω ≤ -u} by
    ext ω; simp only [Set.mem_ofPred_eq, le_neg]] at h_abs
  linarith

end NagaevCore

/-! ### Standard threshold specializations -/

section Specializations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} (hInd : iIndepFun X P) (hIdent : ∀ i, IdentDistrib (X i) (X 0) P P)
  (hMem : MemLp (X 0) 2 P) (hMean : ∫ ω, X 0 ω ∂P = 0)

include hInd hIdent hMem hMean in
/-- Half-threshold specialization (`y = u / 2`) of Nagaev's upper-tail truncation inequality. -/
theorem measureReal_sum_ge_le_nagaev_half (m : ℕ) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u ≤ ∑ i ∈ Finset.range m, X i ω} ≤
      (m : ℝ) * P.real {ω | u / 2 ≤ X 0 ω} +
        (2 * Real.exp 1 * (m : ℝ) * variance (X 0) P / u ^ 2) ^ 2 := by
  have h := measureReal_sum_ge_le_nagaev hInd hIdent hMem hMean m hu (half_pos hu)
  have hexp : u / (u / 2) = 2 := by field_simp [hu.ne']
  have hbase : Real.exp 1 * (m : ℝ) * variance (X 0) P / (u * (u / 2)) =
      2 * Real.exp 1 * (m : ℝ) * variance (X 0) P / u ^ 2 := by field_simp [hu.ne']
  rwa [hexp, hbase, Real.rpow_two] at h

include hInd hIdent hMem hMean in
/-- Strict half-threshold specialization (`y = u / 2`) of Nagaev's upper-tail inequality. -/
theorem measureReal_sum_gt_le_nagaev_half (m : ℕ) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u < ∑ i ∈ Finset.range m, X i ω} ≤
      (m : ℝ) * P.real {ω | u / 2 ≤ X 0 ω} +
        (2 * Real.exp 1 * (m : ℝ) * variance (X 0) P / u ^ 2) ^ 2 :=
  (measureReal_ofPred_lt_le_ge P _ u).trans
    (measureReal_sum_ge_le_nagaev_half hInd hIdent hMem hMean m hu)

include hInd hIdent hMem hMean in
/-- Half-threshold specialization (`y = u / 2`) of Nagaev's lower-tail inequality. -/
theorem measureReal_sum_le_neg_le_nagaev_half (m : ℕ) {u : ℝ} (hu : 0 < u) :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω ≤ -u} ≤
      (m : ℝ) * P.real {ω | X 0 ω ≤ -(u / 2)} +
        (2 * Real.exp 1 * (m : ℝ) * variance (X 0) P / u ^ 2) ^ 2 := by
  have h := measureReal_sum_le_neg_le_nagaev hInd hIdent hMem hMean m hu (half_pos hu)
  have hexp : u / (u / 2) = 2 := by field_simp [hu.ne']
  have hbase : Real.exp 1 * (m : ℝ) * variance (X 0) P / (u * (u / 2)) =
      2 * Real.exp 1 * (m : ℝ) * variance (X 0) P / u ^ 2 := by field_simp [hu.ne']
  rwa [hexp, hbase, Real.rpow_two] at h

include hInd hIdent hMem hMean in
/-- Strict half-threshold specialization (`y = u / 2`) of Nagaev's lower-tail inequality. -/
theorem measureReal_sum_lt_neg_le_nagaev_half (m : ℕ) {u : ℝ} (hu : 0 < u) :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω < -u} ≤
      (m : ℝ) * P.real {ω | X 0 ω ≤ -(u / 2)} +
        (2 * Real.exp 1 * (m : ℝ) * variance (X 0) P / u ^ 2) ^ 2 :=
  (measureReal_ofPred_lt_le_le P _ (-u)).trans
    (measureReal_sum_le_neg_le_nagaev_half hInd hIdent hMem hMean m hu)

private lemma nagaev_linear_term_eq {m : ℕ} (hm : 1 ≤ m) {ε v : ℝ} (hε : 0 < ε) :
    (2 * Real.exp 1 * (m : ℝ) * v / (ε * (m : ℝ)) ^ 2) ^ 2 =
      (2 * Real.exp 1 * v) ^ 2 * ε ^ (-4 : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε.le, Real.rpow_natCast,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm_pos.le, Real.rpow_natCast]
  field_simp [hε.ne', hm_pos.ne']

include hInd hIdent hMem hMean in
/-- Linear-scaling specialization (`u = ε * m`, `y = ε * m / 2`) of Nagaev's upper-tail
inequality for `1 ≤ m` and `ε > 0`. -/
theorem measureReal_sum_ge_le_nagaev_linear {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε * (m : ℝ) ≤ ∑ i ∈ Finset.range m, X i ω} ≤
      (m : ℝ) * P.real {ω | ε * (m : ℝ) / 2 ≤ X 0 ω} +
        (2 * Real.exp 1 * variance (X 0) P) ^ 2 * ε ^ (-4 : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by
  have h := measureReal_sum_ge_le_nagaev_half hInd hIdent hMem hMean m
    (mul_pos hε (Nat.cast_pos.mpr hm))
  rwa [nagaev_linear_term_eq hm hε] at h

include hInd hIdent hMem hMean in
/-- Strict linear-scaling specialization (`u = ε * m`, `y = ε * m / 2`) of Nagaev's upper-tail
inequality for all `m : ℕ` and `ε > 0` (vacuous at `m = 0` via `(0 : ℝ) ^ (-2 : ℝ) = 0`). -/
theorem measureReal_sum_gt_le_nagaev_linear (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε * (m : ℝ) < ∑ i ∈ Finset.range m, X i ω} ≤
      (m : ℝ) * P.real {ω | ε * (m : ℝ) / 2 ≤ X 0 ω} +
        (2 * Real.exp 1 * variance (X 0) P) ^ 2 * ε ^ (-4 : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Set.ofPred_false, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
  · exact (measureReal_ofPred_lt_le_ge P _ (ε * (m : ℝ))).trans
      (measureReal_sum_ge_le_nagaev_linear hInd hIdent hMem hMean hm hε)

include hInd hIdent hMem hMean in
/-- Linear-scaling specialization (`u = ε * m`, `y = ε * m / 2`) of Nagaev's lower-tail
inequality for `1 ≤ m` and `ε > 0`. -/
theorem measureReal_sum_le_neg_le_nagaev_linear {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω ≤ -(ε * (m : ℝ))} ≤
      (m : ℝ) * P.real {ω | X 0 ω ≤ -(ε * (m : ℝ) / 2)} +
        (2 * Real.exp 1 * variance (X 0) P) ^ 2 * ε ^ (-4 : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by
  have h := measureReal_sum_le_neg_le_nagaev_half hInd hIdent hMem hMean m
    (mul_pos hε (Nat.cast_pos.mpr hm))
  rwa [nagaev_linear_term_eq hm hε] at h

include hInd hIdent hMem hMean in
/-- Strict linear-scaling specialization (`u = ε * m`, `y = ε * m / 2`) of Nagaev's lower-tail
inequality for all `m : ℕ` and `ε > 0`. -/
theorem measureReal_sum_lt_neg_le_nagaev_linear (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω < -(ε * (m : ℝ))} ≤
      (m : ℝ) * P.real {ω | X 0 ω ≤ -(ε * (m : ℝ) / 2)} +
        (2 * Real.exp 1 * variance (X 0) P) ^ 2 * ε ^ (-4 : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Set.ofPred_false, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
  · exact (measureReal_ofPred_lt_le_le P _ (-(ε * (m : ℝ)))).trans
      (measureReal_sum_le_neg_le_nagaev_linear hInd hIdent hMem hMean hm hε)

private lemma nagaev_add_rpow_to_sq {E : Set Ω} {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 2 ≤ r) (hP : P.real E ≤ a + b ^ r) :
    P.real E ≤ a + b ^ 2 := by
  rcases le_or_gt b 1 with hb1 | hb1
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simpa [Real.zero_rpow (by linarith : r ≠ 0)] using hP
    · refine hP.trans ?_
      gcongr
      calc b ^ r ≤ b ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hb_pos hb1 hr
        _ = b ^ 2 := Real.rpow_two b
  · have hprob : P.real E ≤ 1 :=
      (measureReal_mono (Set.subset_univ E) (measure_ne_top P _)).trans_eq probReal_univ
    have h1b : (1 : ℝ) ≤ b ^ 2 := by nlinarith
    linarith

private lemma nagaev_add_reduce {E : Set Ω} (m : ℕ) {v ε l y' a : ℝ} (hv : 0 ≤ v) (hε : 0 < ε)
    (hl : 0 < l) (hy' : -(ε * l) / 3 ≤ y') (ha : 0 ≤ a)
    (hbound : 0 < ε * l + y' → 0 < ε * l / 3 →
      P.real E ≤ a +
        (Real.exp 1 * (m : ℝ) * v / ((ε * l + y') * (ε * l / 3))) ^
          ((ε * l + y') / (ε * l / 3))) :
    P.real E ≤ a + (Real.exp 1 * (m : ℝ) * v / ((ε * l + y') * (ε * l / 3))) ^ 2 := by
  have hy_pos : 0 < ε * l / 3 := by positivity
  have hu_pos : 0 < ε * l + y' := by linarith
  have hr : 2 ≤ (ε * l + y') / (ε * l / 3) := by rw [le_div_iff₀ hy_pos]; linarith
  have hb : 0 ≤ Real.exp 1 * (m : ℝ) * v / ((ε * l + y') * (ε * l / 3)) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg m)) hv)
      (mul_pos hu_pos hy_pos).le
  exact nagaev_add_rpow_to_sq ha hb hr (hbound hu_pos hy_pos)

include hInd hIdent hMem hMean in
/-- Shifted-threshold specialization (`u = ε * l + y'`, `y = ε * l / 3`) of Nagaev's upper-tail
inequality with quadratic exponent reduction for `-(ε * l) / 3 ≤ y'`. -/
theorem measureReal_sum_ge_le_nagaev_add (m : ℕ) {ε l y' : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hy' : -(ε * l) / 3 ≤ y') :
    P.real {ω | ε * l + y' ≤ ∑ i ∈ Finset.range m, X i ω} ≤
      (m : ℝ) * P.real {ω | ε * l / 3 ≤ X 0 ω} +
        (Real.exp 1 * (m : ℝ) * variance (X 0) P / ((ε * l + y') * (ε * l / 3))) ^ 2 :=
  nagaev_add_reduce m (variance_nonneg _ _) hε hl hy'
    (mul_nonneg (Nat.cast_nonneg m) measureReal_nonneg)
    (measureReal_sum_ge_le_nagaev hInd hIdent hMem hMean m)

include hInd hIdent hMem hMean in
/-- Strict shifted-threshold specialization (`u = ε * l + y'`, `y = ε * l / 3`) of Nagaev's
upper-tail inequality for `-(ε * l) / 3 ≤ y'`. -/
theorem measureReal_sum_gt_le_nagaev_add (m : ℕ) {ε l y' : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hy' : -(ε * l) / 3 ≤ y') :
    P.real {ω | ε * l + y' < ∑ i ∈ Finset.range m, X i ω} ≤
      (m : ℝ) * P.real {ω | ε * l / 3 ≤ X 0 ω} +
        (Real.exp 1 * (m : ℝ) * variance (X 0) P / ((ε * l + y') * (ε * l / 3))) ^ 2 :=
  (measureReal_ofPred_lt_le_ge P _ (ε * l + y')).trans
    (measureReal_sum_ge_le_nagaev_add hInd hIdent hMem hMean m hε hl hy')

include hInd hIdent hMem hMean in
/-- Shifted-threshold specialization (`u = ε * l + y'`, `y = ε * l / 3`) of Nagaev's lower-tail
inequality with quadratic exponent reduction for `-(ε * l) / 3 ≤ y'`. -/
theorem measureReal_sum_le_neg_le_nagaev_add (m : ℕ) {ε l y' : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hy' : -(ε * l) / 3 ≤ y') :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω ≤ -(ε * l + y')} ≤
      (m : ℝ) * P.real {ω | X 0 ω ≤ -(ε * l / 3)} +
        (Real.exp 1 * (m : ℝ) * variance (X 0) P / ((ε * l + y') * (ε * l / 3))) ^ 2 :=
  nagaev_add_reduce m (variance_nonneg _ _) hε hl hy'
    (mul_nonneg (Nat.cast_nonneg m) measureReal_nonneg)
    (measureReal_sum_le_neg_le_nagaev hInd hIdent hMem hMean m)

include hInd hIdent hMem hMean in
/-- Strict shifted-threshold specialization (`u = ε * l + y'`, `y = ε * l / 3`) of Nagaev's
lower-tail inequality for `-(ε * l) / 3 ≤ y'`. -/
theorem measureReal_sum_lt_neg_le_nagaev_add (m : ℕ) {ε l y' : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hy' : -(ε * l) / 3 ≤ y') :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω < -(ε * l + y')} ≤
      (m : ℝ) * P.real {ω | X 0 ω ≤ -(ε * l / 3)} +
        (Real.exp 1 * (m : ℝ) * variance (X 0) P / ((ε * l + y') * (ε * l / 3))) ^ 2 :=
  (measureReal_ofPred_lt_le_le P _ (-(ε * l + y'))).trans
    (measureReal_sum_le_neg_le_nagaev_add hInd hIdent hMem hMean m hε hl hy')

private lemma nagaev_add_denom_sq_le {m : ℕ} {v ε l y' : ℝ} (hv : 0 ≤ v) (hε : 0 < ε)
    (hl : 0 < l) (hy' : -(ε * l) / 3 ≤ y') :
    (Real.exp 1 * (m : ℝ) * v / ((ε * l + y') * (ε * l / 3))) ^ 2 ≤
      (9 * Real.exp 1 * (m : ℝ) * v / (2 * (ε * l) ^ 2)) ^ 2 := by
  have hden1 : 0 < 2 * (ε * l) ^ 2 / 9 := by positivity
  have hden2 : 2 * (ε * l) ^ 2 / 9 ≤ (ε * l + y') * (ε * l / 3) := by
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 / 3 * (ε * l) ≤ ε * l + y')
      (by positivity : 0 ≤ ε * l / 3)]
  have hnum : 0 ≤ Real.exp 1 * (m : ℝ) * v :=
    mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg m)) hv
  have hq : Real.exp 1 * (m : ℝ) * v / ((ε * l + y') * (ε * l / 3)) ≤
      9 * Real.exp 1 * (m : ℝ) * v / (2 * (ε * l) ^ 2) := by
    calc Real.exp 1 * (m : ℝ) * v / ((ε * l + y') * (ε * l / 3))
        ≤ Real.exp 1 * (m : ℝ) * v / (2 * (ε * l) ^ 2 / 9) :=
          div_le_div_of_nonneg_left hnum hden1 hden2
      _ = 9 * Real.exp 1 * (m : ℝ) * v / (2 * (ε * l) ^ 2) := by ring
  exact pow_le_pow_left₀ (div_nonneg hnum (hden1.trans_le hden2).le) hq 2

include hInd hIdent hMem hMean in
/-- Uniform shifted-threshold Nagaev upper-tail bound eliminating `y'` from the quadratic term for
all `y' ≥ -(ε * l) / 3`. -/
theorem measureReal_sum_ge_le_nagaev_add_uniform (m : ℕ) {ε l y' : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hy' : -(ε * l) / 3 ≤ y') :
    P.real {ω | ε * l + y' ≤ ∑ i ∈ Finset.range m, X i ω} ≤
      (m : ℝ) * P.real {ω | ε * l / 3 ≤ X 0 ω} +
        (9 * Real.exp 1 * (m : ℝ) * variance (X 0) P / (2 * (ε * l) ^ 2)) ^ 2 :=
  (measureReal_sum_ge_le_nagaev_add hInd hIdent hMem hMean m hε hl hy').trans
    (add_le_add_right (nagaev_add_denom_sq_le (variance_nonneg _ _) hε hl hy') _)

include hInd hIdent hMem hMean in
/-- Uniform strict shifted-threshold Nagaev upper-tail bound eliminating `y'` from the quadratic
term for all `y' ≥ -(ε * l) / 3`. -/
theorem measureReal_sum_gt_le_nagaev_add_uniform (m : ℕ) {ε l y' : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hy' : -(ε * l) / 3 ≤ y') :
    P.real {ω | ε * l + y' < ∑ i ∈ Finset.range m, X i ω} ≤
      (m : ℝ) * P.real {ω | ε * l / 3 ≤ X 0 ω} +
        (9 * Real.exp 1 * (m : ℝ) * variance (X 0) P / (2 * (ε * l) ^ 2)) ^ 2 :=
  (measureReal_ofPred_lt_le_ge P _ (ε * l + y')).trans
    (measureReal_sum_ge_le_nagaev_add_uniform hInd hIdent hMem hMean m hε hl hy')

include hInd hIdent hMem hMean in
/-- Uniform shifted-threshold Nagaev lower-tail bound eliminating `y'` from the quadratic term for
all `y' ≥ -(ε * l) / 3`. -/
theorem measureReal_sum_le_neg_le_nagaev_add_uniform (m : ℕ) {ε l y' : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hy' : -(ε * l) / 3 ≤ y') :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω ≤ -(ε * l + y')} ≤
      (m : ℝ) * P.real {ω | X 0 ω ≤ -(ε * l / 3)} +
        (9 * Real.exp 1 * (m : ℝ) * variance (X 0) P / (2 * (ε * l) ^ 2)) ^ 2 :=
  (measureReal_sum_le_neg_le_nagaev_add hInd hIdent hMem hMean m hε hl hy').trans
    (add_le_add_right (nagaev_add_denom_sq_le (variance_nonneg _ _) hε hl hy') _)

include hInd hIdent hMem hMean in
/-- Uniform strict shifted-threshold Nagaev lower-tail bound eliminating `y'` from the quadratic
term for all `y' ≥ -(ε * l) / 3`. -/
theorem measureReal_sum_lt_neg_le_nagaev_add_uniform (m : ℕ) {ε l y' : ℝ} (hε : 0 < ε) (hl : 0 < l)
    (hy' : -(ε * l) / 3 ≤ y') :
    P.real {ω | ∑ i ∈ Finset.range m, X i ω < -(ε * l + y')} ≤
      (m : ℝ) * P.real {ω | X 0 ω ≤ -(ε * l / 3)} +
        (9 * Real.exp 1 * (m : ℝ) * variance (X 0) P / (2 * (ε * l) ^ 2)) ^ 2 :=
  (measureReal_ofPred_lt_le_le P _ (-(ε * l + y'))).trans
    (measureReal_sum_le_neg_le_nagaev_add_uniform hInd hIdent hMem hMean m hε hl hy')

end Specializations

end ProbabilityTheory

/-! ### Convolution-power formulation on `ℝ` -/

namespace MeasureTheory.Measure

open ProbabilityTheory

/-- **Nagaev's finite-variance truncation inequality for convolution powers** (upper tail):
for any centered probability measure `μ` on `ℝ` with finite second moment (`MemLp id 2 μ`),
`m : ℕ`, `u > 0`, and `y > 0`,
`(μ.convolutionPower m).real (Set.Ici u) ≤`
`m * μ.real (Set.Ici y) + (e * m * Var[id; μ] / (u * y)) ^ (u / y)`. -/
theorem convolutionPower_real_Ici_le_nagaev (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hMem : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (m : ℕ) {u y : ℝ} (hu : 0 < u)
    (hy : 0 < y) :
    (μ.convolutionPower m).real (Set.Ici u) ≤
      (m : ℝ) * μ.real (Set.Ici y) +
        (Real.exp 1 * (m : ℝ) * variance id μ / (u * y)) ^ (u / y) := by
  have hlaw := μ.hasLaw_sum_pi_convolutionPower m
  have hInd : iIndepFun (fun i (x : Fin m → ℝ) ↦ x i) (Measure.pi fun _ ↦ μ) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hIdent : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IdentDistrib (fun x : Fin m → ℝ ↦ x i) id (Measure.pi fun _ ↦ μ) μ := fun i _ ↦
    ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
      simpa only [Measure.map_id] using (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq⟩
  have hbound := measureReal_finset_sum_ge_le_nagaev hInd Finset.univ hIdent hMem hMean hu hy
  have hset_y : {x : ℝ | y ≤ id x} = Set.Ici y := rfl
  have heq : (μ.convolutionPower m).real (Set.Ici u) =
      (Measure.pi fun _ : Fin m ↦ μ).real {x : Fin m → ℝ | u ≤ ∑ i, x i} := by
    rw [← hlaw.map_eq, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ici]; rfl
  rw [heq]
  simpa only [Finset.card_univ, Fintype.card_fin, hset_y] using hbound

/-- **Nagaev's finite-variance truncation inequality for convolution powers** (lower tail):
for any centered probability measure `μ` on `ℝ` with finite second moment (`MemLp id 2 μ`),
`m : ℕ`, `u > 0`, and `y > 0`,
`(μ.convolutionPower m).real (Set.Iic (-u)) ≤`
`m * μ.real (Set.Iic (-y)) + (e * m * Var[id; μ] / (u * y)) ^ (u / y)`. -/
theorem convolutionPower_real_Iic_neg_le_nagaev (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hMem : MemLp id 2 μ) (hMean : ∫ x, x ∂μ = 0) (m : ℕ) {u y : ℝ} (hu : 0 < u)
    (hy : 0 < y) :
    (μ.convolutionPower m).real (Set.Iic (-u)) ≤
      (m : ℝ) * μ.real (Set.Iic (-y)) +
        (Real.exp 1 * (m : ℝ) * variance id μ / (u * y)) ^ (u / y) := by
  have hlaw := μ.hasLaw_sum_pi_convolutionPower m
  have hInd : iIndepFun (fun i (x : Fin m → ℝ) ↦ -x i) (Measure.pi fun _ ↦ μ) :=
    (iIndepFun_pi (μ := fun _ : Fin m ↦ μ) (X := fun _ (x : ℝ) ↦ x)
      fun _ ↦ aemeasurable_id).comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have hIdent₀ : ∀ i : Fin m,
      IdentDistrib (fun x : Fin m → ℝ ↦ x i) id (Measure.pi fun _ ↦ μ) μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
      simpa only [Measure.map_id] using (measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq⟩
  have hIdent : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      IdentDistrib (fun x : Fin m → ℝ ↦ -x i) (fun x : ℝ ↦ -x)
        (Measure.pi fun _ ↦ μ) μ := fun i _ ↦ (hIdent₀ i).comp measurable_neg
  have hmean_neg : ∫ x : ℝ, -x ∂μ = 0 := by rw [integral_neg, hMean, neg_zero]
  have hbound := measureReal_finset_sum_ge_le_nagaev hInd Finset.univ hIdent hMem.neg
    hmean_neg hu hy
  have hset_pre : (fun x : Fin m → ℝ ↦ ∑ i, x i) ⁻¹' Set.Iic (-u) =
      {x : Fin m → ℝ | u ≤ ∑ i, -x i} := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Finset.sum_neg_distrib,
      le_neg]
  have heq : (μ.convolutionPower m).real (Set.Iic (-u)) =
      (Measure.pi fun _ : Fin m ↦ μ).real {x : Fin m → ℝ | u ≤ ∑ i, -x i} := by
    rw [← hlaw.map_eq, measureReal_def,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iic, hset_pre]; rfl
  have hset_y : {x : ℝ | y ≤ -x} = Set.Iic (-y) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iic, le_neg]
  have hvar : variance (fun x : ℝ ↦ -x) μ = variance id μ := variance_fun_neg
  rw [heq]
  simpa only [Finset.card_univ, Fintype.card_fin, hset_y, hvar] using hbound

end MeasureTheory.Measure

/-! ### Non-vacuity and sharpness witnesses -/

namespace ProbabilityTheory

section Witness

private lemma infinitePi_eval_stats (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hMem_μ : MemLp id 2 μ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    iIndepFun X P ∧ (∀ i, HasLaw (X i) μ P) ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      MemLp (X 0) 2 P ∧ (∫ ω, X 0 ω ∂P = ∫ x, x ∂μ) ∧ (variance (X 0) P = variance id μ) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hInd : iIndepFun X P := iIndepFun_infinitePi fun _ ↦ measurable_id
  have hLaw : ∀ i, HasLaw (X i) μ P := fun i ↦
    (measurePreserving_eval_infinitePi (fun _ ↦ μ) i).hasLaw
  have hIdent : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦ (hLaw i).identDistrib (hLaw 0)
  have hMem : MemLp (X 0) 2 P :=
    ((hLaw 0).identDistrib ⟨aemeasurable_id, Measure.map_id⟩).memLp_iff.mpr hMem_μ
  exact ⟨hInd, hLaw, hIdent, hMem, (hLaw 0).integral_eq, (hLaw 0).variance_eq⟩

private lemma infinitePi_bernoulli_stats (a b : ℝ) (p : unitInterval) :
    let μ : Measure ℝ := ProbabilityTheory.bernoulliMeasure a b p
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    iIndepFun X P ∧ (∀ i, HasLaw (X i) μ P) ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      MemLp (X 0) 2 P ∧
      (∫ ω, X 0 ω ∂P = (p : ℝ) * a + (1 - (p : ℝ)) * b) ∧
      (variance (X 0) P = (p : ℝ) * (a - ((p : ℝ) * a + (1 - (p : ℝ)) * b)) ^ 2 +
        (1 - (p : ℝ)) * (b - ((p : ℝ) * a + (1 - (p : ℝ)) * b)) ^ 2) := by
  let μ : Measure ℝ := ProbabilityTheory.bernoulliMeasure a b p
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hMem_μ : MemLp id 2 μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _)
  obtain ⟨hInd, hLaw, hIdent, hMem, hMean_eq, hVar_eq⟩ := infinitePi_eval_stats μ hMem_μ
  have hMean_μ : ∫ x : ℝ, x ∂μ = (p : ℝ) * a + (1 - (p : ℝ)) * b := by
    dsimp [μ]
    rw [ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
  have hMean : ∫ ω, X 0 ω ∂P = (p : ℝ) * a + (1 - (p : ℝ)) * b := hMean_eq.trans hMean_μ
  have hVar : variance (X 0) P =
      (p : ℝ) * (a - ((p : ℝ) * a + (1 - (p : ℝ)) * b)) ^ 2 +
        (1 - (p : ℝ)) * (b - ((p : ℝ) * a + (1 - (p : ℝ)) * b)) ^ 2 := by
    rw [hVar_eq, variance_eq_integral measurable_id.aemeasurable, show ∫ x : ℝ, id x ∂μ =
      (p : ℝ) * a + (1 - (p : ℝ)) * b from hMean_μ]
    dsimp [μ]
    rw [ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
  exact ⟨hInd, hLaw, hIdent, hMem, hMean, hVar⟩

/-- Non-vacuity witness on an infinite product of Rademacher laws: an i.i.d. centered
sequence with `m = 3`, `u = 3`, `y = 3` satisfies `0 < P.real {ω | 3 ≤ ∑ i < 3, X i ω}` and the
Nagaev bound holds strictly below `1`. -/
theorem exists_nontrivial_nagaev_rademacher :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧ MemLp (X 0) 2 P ∧
      (∫ ω, X 0 ω ∂P = 0) ∧
      0 < P.real {ω | 3 ≤ ∑ i ∈ Finset.range 3, X i ω} ∧
      P.real {ω | 3 ≤ ∑ i ∈ Finset.range 3, X i ω} ≤
        3 * P.real {ω | 3 ≤ X 0 ω} +
          (Real.exp 1 * 3 * variance (X 0) P / (3 * 3)) ^ ((3 : ℝ) / 3) ∧
      3 * P.real {ω | 3 ≤ X 0 ω} +
        (Real.exp 1 * 3 * variance (X 0) P / (3 * 3)) ^ ((3 : ℝ) / 3) < 1 := by
  let μ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hMem_rad : MemLp id 2 μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (TauCeti.Probability.integrable_pow_rademacherMeasure 2)
  obtain ⟨hInd, hLaw, hIdent, hMem, hMean_eq, hVar_eq⟩ := infinitePi_eval_stats μ hMem_rad
  have hMean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [hMean_eq, TauCeti.Probability.integral_id_rademacherMeasure]
  have hVar : variance (X 0) P = 1 := by
    rw [hVar_eq, TauCeti.Probability.variance_id_rademacherMeasure]
  have hTrunc0 : P.real {ω | 3 ≤ X 0 ω} = 0 := by
    rw [show {ω | 3 ≤ X 0 ω} = X 0 ⁻¹' Set.Ici (3 : ℝ) from rfl, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (hLaw 0).aemeasurable measurableSet_Ici,
      (hLaw 0).map_eq]
    dsimp only [μ]
    rw [TauCeti.Probability.rademacherMeasure_eq]
    simp [Set.indicator]; norm_num
  have hSub : ((Finset.range 3 : Set ℕ).pi fun _ ↦ ({1} : Set ℝ)) ⊆
      {ω : ℕ → ℝ | 3 ≤ ∑ i ∈ Finset.range 3, X i ω} := fun ω hω ↦ by
    change (3 : ℝ) ≤ ∑ i ∈ Finset.range 3, ω i
    rw [Finset.sum_congr rfl fun i hi ↦ (hω i hi : ω i = 1)]
    norm_num
  have hCyl : 0 < P.real ((Finset.range 3 : Set ℕ).pi fun _ ↦ ({1} : Set ℝ)) := by
    rw [measureReal_def, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton 1]
    simp only [μ, TauCeti.Probability.rademacherMeasure_singleton, or_true, ↓reduceIte,
      Finset.prod_const, Finset.card_range]
    norm_num
  have hTail_pos : 0 < P.real {ω | 3 ≤ ∑ i ∈ Finset.range 3, X i ω} :=
    hCyl.trans_le (measureReal_mono hSub (measure_ne_top P _))
  have hBound := measureReal_sum_ge_le_nagaev hInd hIdent hMem hMean 3
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 3)
  have hRHS : 3 * P.real {ω | 3 ≤ X 0 ω} +
      (Real.exp 1 * 3 * variance (X 0) P / (3 * 3)) ^ ((3 : ℝ) / 3) < 1 := by
    rw [hTrunc0, hVar]; norm_num; linarith [Real.exp_one_lt_d9]
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hInd, hIdent, hMem, hMean,
    hTail_pos, by simpa using hBound, hRHS⟩

/-- Sharpness witness: omitting the truncation tail term `m * P(y ≤ X 0)` from Nagaev's
inequality fails for heavy-tailed centered i.i.d. sums (a centered two-point law taking `2` with
probability `1 / 100` and `-2 / 99` with probability `99 / 100` at `m = 1`, `u = 2`,
`y = 1`). -/
theorem exists_nagaev_without_truncation_tail_fails :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧ MemLp (X 0) 2 P ∧
      (∫ ω, X 0 ω ∂P = 0) ∧
      (Real.exp 1 * 1 * variance (X 0) P / (2 * 1)) ^ ((2 : ℝ) / 1) <
        P.real {ω | 2 ≤ ∑ i ∈ Finset.range 1, X i ω} := by
  let p : unitInterval := ⟨1 / 100, by constructor <;> norm_num⟩
  let μ : Measure ℝ := ProbabilityTheory.bernoulliMeasure (2 : ℝ) (-2 / 99 : ℝ) p
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  obtain ⟨hInd, hLaw, hIdent, hMem, hMean_raw, hVar_raw⟩ :=
    infinitePi_bernoulli_stats (2 : ℝ) (-2 / 99 : ℝ) p
  have hMean : ∫ ω, X 0 ω ∂P = 0 := by rw [hMean_raw]; dsimp [p]; norm_num
  have hVar : variance (X 0) P = 4 / 99 := by rw [hVar_raw]; dsimp [p]; norm_num
  have hTail : P.real {ω | 2 ≤ ∑ i ∈ Finset.range 1, X i ω} = 1 / 100 := by
    rw [show {ω | 2 ≤ ∑ i ∈ Finset.range 1, X i ω} = X 0 ⁻¹' Set.Ici (2 : ℝ) by ext ω; simp,
      measureReal_def, ← Measure.map_apply_of_aemeasurable (hLaw 0).aemeasurable measurableSet_Ici,
      (hLaw 0).map_eq]
    rw [← measureReal_def, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      measurableSet_Ici (by norm_num) (by norm_num)]
  have hlt : (Real.exp 1 * 1 * variance (X 0) P / (2 * 1)) ^ ((2 : ℝ) / 1) <
      P.real {ω | 2 ≤ ∑ i ∈ Finset.range 1, X i ω} := by
    rw [hVar, hTail, div_one, Real.rpow_two]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hbase : 0 ≤ Real.exp 1 * 1 * (4 / 99) / (2 * 1) := by positivity
    have hbase_lt : Real.exp 1 * 1 * (4 / 99) / (2 * 1) < 1 / 16 := by linarith
    exact lt_of_le_of_lt (pow_le_pow_left₀ hbase hbase_lt.le 2) (by norm_num)
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hInd, hIdent, hMem, hMean, hlt⟩

/-- Sharpness witness: dropping centering (`∫ X 0 = 0`) causes Nagaev's inequality to fail even
with positive variance (the symmetric `{1, 3}` law has mean `2` and variance `1`, so at `m = 6`,
`u = 6`, `y = 4` the Nagaev bound is `(e / 4) ^ (3 / 2) < 1`, while the tail probability is
`1`). -/
theorem exists_not_centered_nagaev_fails :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧ MemLp (X 0) 2 P ∧
      (∫ ω, X 0 ω ∂P ≠ 0) ∧
      6 * P.real {ω | 4 ≤ X 0 ω} +
        (Real.exp 1 * 6 * variance (X 0) P / (6 * 4)) ^ ((6 : ℝ) / 4) <
        P.real {ω | 6 ≤ ∑ i ∈ Finset.range 6, X i ω} := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure ℝ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 3 p
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  obtain ⟨hInd, hLaw, hIdent, hMem, hMean_raw, hVar_raw⟩ :=
    infinitePi_bernoulli_stats (1 : ℝ) 3 p
  have hMean : ∫ ω, X 0 ω ∂P ≠ 0 := by rw [hMean_raw]; dsimp [p]; norm_num
  have hVar : variance (X 0) P = 1 := by rw [hVar_raw]; dsimp [p]; norm_num
  have hTrunc : P.real {ω | 4 ≤ X 0 ω} = 0 := by
    rw [show {ω | 4 ≤ X 0 ω} = X 0 ⁻¹' Set.Ici (4 : ℝ) from rfl, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (hLaw 0).aemeasurable measurableSet_Ici,
      (hLaw 0).map_eq]
    rw [← measureReal_def, ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_notMem _
      measurableSet_Ici (by norm_num) (by norm_num)]
  have hGeOne : ∀ i, ∀ᵐ ω ∂P, 1 ≤ X i ω := fun i ↦ by
    have hnull : P {ω | ¬ 1 ≤ X i ω} = 0 := by
      rw [show {ω | ¬ 1 ≤ X i ω} = X i ⁻¹' (Set.Ici (1 : ℝ))ᶜ from rfl,
        ← Measure.map_apply_of_aemeasurable (hLaw i).aemeasurable measurableSet_Ici.compl,
        (hLaw i).map_eq]
      rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Ici.compl
        (by norm_num) (by norm_num)]
    exact ae_iff.mpr (by simpa using hnull)
  have hTail_ae : ∀ᵐ ω ∂P, 6 ≤ ∑ i ∈ Finset.range 6, X i ω := by
    filter_upwards [(Filter.eventually_all_finset (Finset.range 6)).2 fun i _ ↦ hGeOne i]
      with ω hω
    simpa using Finset.sum_le_sum hω
  have hTail : P.real {ω | 6 ≤ ∑ i ∈ Finset.range 6, X i ω} = 1 := by
    have hnull : P ({ω | 6 ≤ ∑ i ∈ Finset.range 6, X i ω}ᶜ) = 0 := by
      rw [ae_iff] at hTail_ae
      convert hTail_ae using 2
    have hmeas : MeasurableSet {ω : ℕ → ℝ | 6 ≤ ∑ i ∈ Finset.range 6, X i ω} :=
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurableSet_Ici
    have hcompl_real : P.real {ω | 6 ≤ ∑ i ∈ Finset.range 6, X i ω}ᶜ = 0 := by
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    linarith [probReal_compl_eq_one_sub (μ := P) hmeas]
  have hlt : 6 * P.real {ω | 4 ≤ X 0 ω} +
      (Real.exp 1 * 6 * variance (X 0) P / (6 * 4)) ^ ((6 : ℝ) / 4) <
      P.real {ω | 6 ≤ ∑ i ∈ Finset.range 6, X i ω} := by
    rw [hTrunc, hVar, hTail, mul_zero, zero_add]
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact Real.rpow_lt_one (by positivity) (by linarith) (by norm_num)
  exact ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, hInd, hIdent, hMem, hMean, hlt⟩

end Witness

end ProbabilityTheory
