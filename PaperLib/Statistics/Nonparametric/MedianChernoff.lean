/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Nonparametric.MedianOfMeans

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Multiplicative Chernoff Concentration for the Median-of-Means Estimator

This module complements `PaperLib.Statistics.Nonparametric.MedianOfMeans` by establishing
non-strict majority-deviation lemmas for `ProbabilityTheory.centralSampleMedian` and
`ProbabilityTheory.medianOfMeans`, multiplicative Chernoff exponential concentration bounds for
independent block means via
`ProbabilityTheory.iIndepFun.measureReal_sum_ge_one_add_mul_le_exp_bennettRate`,
their strict-deviation corollaries, and `[Nontrivial]` non-vacuity and threshold-boundary
checks, all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `PaperLib.ProbabilityTheory.half_succ_le_card_le_centralSampleMedian`,
  `PaperLib.ProbabilityTheory.half_succ_le_card_le_abs_of_le_abs_centralSampleMedian_sub`,
  `PaperLib.ProbabilityTheory.le_abs_centralSampleMedian_sub_imp_card_le`,
  `PaperLib.ProbabilityTheory.le_abs_medianOfMeans_sub_imp_card_le`: deterministic non-strict
  majority-deviation lemmas showing that `γ ≤ |medianOfMeans x - μ|` forces at least
  `(K + 1) / 2` (and hence `K / 2` in `ℝ`) block means to satisfy `γ ≤ |sampleMean (x j) - μ|`.
- `PaperLib.ProbabilityTheory.measureReal_le_abs_medianOfMeans_sub_le_rpow`,
  `PaperLib.ProbabilityTheory.measureReal_le_abs_medianOfMeans_sub_le_exp_div_two`,
  `PaperLib.ProbabilityTheory.measureReal_lt_abs_medianOfMeans_sub_le_rpow`,
  `PaperLib.ProbabilityTheory.measureReal_lt_abs_medianOfMeans_sub_le_exp_div_two`: multiplicative
  Chernoff concentration bounds `(2 * Real.exp 1 * p₀) ^ ((K : ℝ) / 2)` for `p₀ < 1 / 2`
  (including zero-expectation and `p₀ = 0` cases) and `Real.exp (-(K : ℝ) / 2)` for
  `p₀ ≤ 1 / (2 * Real.exp 1 ^ 2)`, together with strict-deviation corollaries by monotonicity.

## References

- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*, Oxford University Press, 2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`,
  `ISBN 978-0-19-953525-5`.
- M. J. Wainwright, *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*, Cambridge
  University Press, 2019, `doi:10.1017/9781108627771`.
- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions:
  a survey*, Found. Comput. Math. **19** (2019), 1145–1190, `doi:10.1007/s10208-019-09427-x`.
- L. Devroye, M. Lerasle, G. Lugosi, and R. I. Oliveira, *Sub-Gaussian mean estimators*,
  Ann. Statist. **44** (2016), no. 6, 2695–2725, `doi:10.1214/16-aos1440`.
- M. Lerasle and R. I. Oliveira, *Robust empirical mean estimators*, arXiv:1112.3914 (2011).

## Tags

median-of-means, multiplicative Chernoff bound, concentration inequality, heavy-tailed estimation
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Non-strict majority-deviation lemmas -/

section NonStrictMajority

/-- Non-strict majority lower bound for `ProbabilityTheory.centralSampleMedian`: if
`a ≤ centralSampleMedian y`, then at least `(K + 1) / 2` (i.e., `⌈K / 2⌉`) coordinates
`j : Fin K` satisfy `a ≤ y j`. -/
theorem half_succ_le_card_le_centralSampleMedian
    {K : ℕ} [NeZero K] (y : Fin K → ℝ) (a : ℝ) (h : a ≤ centralSampleMedian y) :
    (K + 1) / 2 ≤ (Finset.univ.filter fun j : Fin K ↦ a ≤ y j).card := by
  rw [centralSampleMedian_def] at h
  set k₁ : Fin K := ⟨(K - 1) / 2, by have := NeZero.pos K; omega⟩
  set k₂ : Fin K := ⟨K / 2, by have := NeZero.pos K; omega⟩
  have hk₁₂ : k₁ ≤ k₂ := by change (K - 1) / 2 ≤ K / 2; omega
  have hord : TauCeti.orderStatistic k₁ y ≤ TauCeti.orderStatistic k₂ y := by
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort y hk₁₂
  have hlt_count : (Finset.univ.filter fun j : Fin K ↦ y j < a).card ≤ K / 2 := by
    by_contra hgt
    push Not at hgt
    have hlt : TauCeti.orderStatistic k₂ y < a := (TauCeti.orderStatistic_lt_iff k₂ y a).mpr hgt
    linarith
  have hnot : (Finset.univ.filter fun j : Fin K ↦ a ≤ y j) =
      Finset.univ.filter fun j : Fin K ↦ ¬ y j < a := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin K))) (p := fun j : Fin K ↦ y j < a)
  rw [Finset.card_univ, Fintype.card_fin, ← hnot] at hsum
  omega

/-- Sharp natural-number non-strict majority lemma: if `γ ≤ |centralSampleMedian y - μ|`, then at
least `(K + 1) / 2` (i.e., `⌈K / 2⌉`) coordinates `j : Fin K` satisfy `γ ≤ |y j - μ|`. -/
theorem half_succ_le_card_le_abs_of_le_abs_centralSampleMedian_sub
    {K : ℕ} [NeZero K] (y : Fin K → ℝ) (μ γ : ℝ) (h : γ ≤ |centralSampleMedian y - μ|) :
    (K + 1) / 2 ≤ (Finset.univ.filter fun j : Fin K ↦ γ ≤ |y j - μ|).card := by
  rcases le_abs.mp h with hpos | hneg
  · refine (half_succ_le_card_le_centralSampleMedian y (μ + γ) (by linarith)).trans
      (Finset.card_le_card fun j hj ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (by linarith : γ ≤ y j - μ).trans (le_abs_self (y j - μ))
  · refine (half_succ_le_card_le_centralSampleMedian (-y) (-μ + γ) (by
        rw [centralSampleMedian_neg]; linarith)).trans (Finset.card_le_card fun j hj ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply] at hj ⊢
    exact (by linarith : γ ≤ -(y j - μ)).trans (neg_le_abs (y j - μ))

/-- Non-strict majority deviation bound for `ProbabilityTheory.centralSampleMedian`: if
`γ ≤ |centralSampleMedian y - μ|`, then at least `K / 2` (in `ℝ`) coordinates `j : Fin K`
satisfy `γ ≤ |y j - μ|`. -/
theorem le_abs_centralSampleMedian_sub_imp_card_le
    {K : ℕ} [NeZero K] (y : Fin K → ℝ) (μ γ : ℝ) (h : γ ≤ |centralSampleMedian y - μ|) :
    (K : ℝ) / 2 ≤ ((Finset.univ.filter fun j : Fin K ↦ γ ≤ |y j - μ|).card : ℝ) := by
  have hnat := half_succ_le_card_le_abs_of_le_abs_centralSampleMedian_sub y μ γ h
  have hK : K ≤ 2 * ((K + 1) / 2) := by omega
  have hKr : (K : ℝ) ≤ 2 * ((Finset.univ.filter fun j : Fin K ↦ γ ≤ |y j - μ|).card : ℝ) := by
    exact_mod_cast hK.trans (Nat.mul_le_mul_left 2 hnat)
  linarith

/-- Non-strict majority deviation bound for `ProbabilityTheory.medianOfMeans`: if
`γ ≤ |medianOfMeans x - μ|`, then at least `K / 2` (in `ℝ`) block means satisfy
`γ ≤ |sampleMean (x j) - μ|`. -/
theorem le_abs_medianOfMeans_sub_imp_card_le
    {K b : ℕ} [NeZero K] (x : Fin K → Fin b → ℝ) (μ γ : ℝ) (h : γ ≤ |medianOfMeans x - μ|) :
    (K : ℝ) / 2 ≤
      ((Finset.univ.filter fun j : Fin K ↦ γ ≤ |sampleMean (x j) - μ|).card : ℝ) := by
  rw [medianOfMeans_apply] at h
  exact le_abs_centralSampleMedian_sub_imp_card_le (fun j ↦ sampleMean (x j)) μ γ h

end NonStrictMajority

/-! ### Multiplicative Chernoff concentration bounds for Median-of-Means -/

section MultiplicativeChernoffMoM

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma measurableSet_abs_sub_ge (μ γ : ℝ) : MeasurableSet {y : ℝ | γ ≤ |y - μ|} :=
  measurableSet_Ici.preimage
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable

private lemma exp_one_sq_mul_two_lt_sixteen : 2 * Real.exp 1 ^ 2 < 16 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  nlinarith

private lemma two_mul_exp_one_mul_rpow_le_exp_div_two {K : ℕ} {p₀ : ℝ} (hp₀_nn : 0 ≤ p₀)
    (hp₀_le : p₀ ≤ 1 / (2 * Real.exp 1 ^ 2)) :
    (2 * Real.exp 1 * p₀) ^ ((K : ℝ) / 2) ≤ Real.exp (-(K : ℝ) / 2) := by
  have hbase_le : 2 * Real.exp 1 * p₀ ≤ Real.exp (-1) := by
    have hmul := mul_le_mul_of_nonneg_left hp₀_le (by positivity : 0 ≤ 2 * Real.exp 1)
    have hsimp : 2 * Real.exp 1 * (1 / (2 * Real.exp 1 ^ 2)) = Real.exp (-1) := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos 1).ne']
    exact hmul.trans_eq hsimp
  have hexp_eq : (Real.exp (-1)) ^ ((K : ℝ) / 2) = Real.exp (-(K : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
    congr 1; ring
  exact (Real.rpow_le_rpow (by positivity) hbase_le (by positivity)).trans_eq hexp_eq

private lemma mom_tail_eq_zero_of_sum_expect_eq_zero [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] {X : Fin K → Ω → Fin b → ℝ} {μ γ : ℝ}
    (hcoord : ∀ j : Fin K, P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} = 0) :
    P.real {ω | γ ≤ |medianOfMeans (fun j ↦ X j ω) - μ|} = 0 := by
  have hP_null : ∀ j : Fin K, P {ω | γ ≤ |sampleMean (X j ω) - μ|} = 0 := fun j ↦ by
    have hreal := hcoord j
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top P _)
  have hsub_union : {ω | γ ≤ |medianOfMeans (fun j ↦ X j ω) - μ|} ⊆
      ⋃ j : Fin K, {ω | γ ≤ |sampleMean (X j ω) - μ|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hcard := le_abs_medianOfMeans_sub_imp_card_le (fun j ↦ X j ω) μ γ hω
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
    have hpos_r : (0 : ℝ) <
        ((Finset.univ.filter fun j : Fin K ↦ γ ≤ |sampleMean (X j ω) - μ|).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hcard
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos_r)
    exact Set.mem_iUnion.mpr ⟨j, (Finset.mem_filter.mp hj).2⟩
  have hnull_mom : P {ω | γ ≤ |medianOfMeans (fun j ↦ X j ω) - μ|} = 0 :=
    measure_mono_null hsub_union (measure_iUnion_null hP_null)
  rw [measureReal_def, hnull_mom, ENNReal.toReal_zero]

private lemma exp_neg_mul_bennettRate_eq {K : ℕ} (hK : (0 : ℝ) < K) {m : ℝ} (hm : 0 < m) :
    Real.exp (-m * bennettRate (((K : ℝ) / 2) / m - 1)) =
      Real.exp (-m) * (2 * Real.exp 1 * (m / (K : ℝ))) ^ ((K : ℝ) / 2) := by
  have hbase_pos : 0 < 2 * Real.exp 1 * (m / (K : ℝ)) := by positivity
  rw [Real.rpow_def_of_pos hbase_pos, ← Real.exp_add]
  congr 1
  rw [bennettRate_def]
  have hlog_eq : Real.log (2 * Real.exp 1 * (m / (K : ℝ))) = 1 - Real.log (((K : ℝ) / 2) / m) := by
    have hprod_eq : 2 * Real.exp 1 * (m / (K : ℝ)) = Real.exp 1 * (((K : ℝ) / 2) / m)⁻¹ := by
      field_simp [hK.ne', hm.ne']
    rw [hprod_eq, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_inv]
    ring
  have h1sub : 1 + ((K : ℝ) / 2 / m - 1) = (K : ℝ) / 2 / m := by ring
  rw [h1sub, hlog_eq]
  field_simp [hm.ne', hK.ne']
  ring

/-- **Multiplicative Chernoff concentration bound for Median-of-Means**: if
`X : Fin K → Ω → Fin b → ℝ` (`K ≥ 1`) has mutually independent, a.e. measurable block means
`j ↦ ω ↦ sampleMean (X j ω)` under a probability measure `P`, and every block mean satisfies
`P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} ≤ p₀` with `p₀ < 1 / 2`, then
`P.real {ω | γ ≤ |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ (2 * Real.exp 1 * p₀) ^ ((K : ℝ) / 2)`.
Handles zero total exceedance expectation (`m = 0`, including `p₀ = 0`) cleanly without assuming
`0 < p₀`. -/
theorem measureReal_le_abs_medianOfMeans_sub_le_rpow [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] {X : Fin K → Ω → Fin b → ℝ} {μ γ p₀ : ℝ}
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (hp₀ : ∀ j, P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} ≤ p₀)
    (hp₀_lt : p₀ < 1 / 2) :
    P.real {ω | γ ≤ |medianOfMeans (fun j ↦ X j ω) - μ|} ≤
      (2 * Real.exp 1 * p₀) ^ ((K : ℝ) / 2) := by
  -- Step 1: Encode block exceedances as independent `[0, 1]`-valued indicators `Z j`.
  let g : ℝ → ℝ := fun y ↦ if γ ≤ |y - μ| then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_abs_sub_ge μ γ) measurable_const measurable_const
  let Z : Fin K → Ω → ℝ := fun j ω ↦ g (sampleMean (X j ω))
  have hZ_meas : ∀ j, AEMeasurable (Z j) P := fun j ↦ hg_meas.comp_aemeasurable (hMeas j)
  have hZ_indep : iIndepFun Z P := hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_Icc : ∀ j ∈ (Finset.univ : Finset (Fin K)), ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun j _ ↦ ae_of_all P fun ω ↦ by dsimp only [Z, g]; split_ifs <;> norm_num
  have hZ_int_eq : ∀ j : Fin K, P[Z j] = P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} :=
    fun j ↦ by
      have hset_eq : Z j = {ω | γ ≤ |sampleMean (X j ω) - μ|}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp only [Z, g, Set.indicator_apply, Set.mem_ofPred_eq]
      have hnull : NullMeasurableSet {ω | γ ≤ |sampleMean (X j ω) - μ|} P :=
        (hMeas j).nullMeasurable (measurableSet_abs_sub_ge μ γ)
      rw [hset_eq, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
  have hZ_nn : ∀ j : Fin K, 0 ≤ P[Z j] := fun j ↦ (hZ_int_eq j).symm ▸ measureReal_nonneg
  have hZ_le : ∀ j : Fin K, P[Z j] ≤ p₀ := fun j ↦ (hZ_int_eq j).symm ▸ hp₀ j
  have hp₀_nn : 0 ≤ p₀ := (hZ_nn 0).trans (hZ_le 0)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  set m : ℝ := ∑ j : Fin K, P[Z j]
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun j _ ↦ hZ_nn j
  -- Step 2: Handle the degenerate `m = 0` case directly by unioning null events.
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hcoord_zero : ∀ j : Fin K, P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} = 0 := fun j ↦ by
      rw [← hZ_int_eq j]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hZ_nn i).mp hm0.symm j (Finset.mem_univ j)
    rw [mom_tail_eq_zero_of_sum_expect_eq_zero hcoord_zero]
    exact Real.rpow_nonneg (by positivity) _
  -- Step 3: For `m > 0`, apply the Bennett-rate Chernoff bound at `(1 + δ) * m = K / 2`.
  · have hm_le : m ≤ (K : ℝ) * p₀ := by
      calc m = ∑ j : Fin K, P[Z j] := rfl
        _ ≤ ∑ _j : Fin K, p₀ := Finset.sum_le_sum fun j _ ↦ hZ_le j
        _ = (K : ℝ) * p₀ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm_lt : m < (K : ℝ) / 2 := hm_le.trans_lt (by nlinarith)
    let δ : ℝ := ((K : ℝ) / 2) / m - 1
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; rw [sub_nonneg, le_div_iff₀ hm_pos]; linarith
    have h1δ_mul : (1 + δ) * m = (K : ℝ) / 2 := by dsimp only [δ]; field_simp [hm_pos.ne']; ring
    have hsub : {ω | γ ≤ |medianOfMeans (fun j ↦ X j ω) - μ|} ⊆
        {ω | (1 + δ) * m ≤ ∑ j : Fin K, Z j ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hcard := le_abs_medianOfMeans_sub_imp_card_le (fun j ↦ X j ω) μ γ hω
      have hsumZ : ((Finset.univ.filter fun j : Fin K ↦
            γ ≤ |sampleMean (X j ω) - μ|).card : ℝ) = ∑ j : Fin K, Z j ω := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [Z, g]; split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
      linarith
    have hchernoff := hZ_indep.measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (s := Finset.univ) (fun j _ ↦ hZ_meas j) hZ_Icc hδ_nn
    -- Step 4: Rewrite `exp (-m * bennettRate δ)` and relax `e^(-m) ≤ 1` and `m / K ≤ p₀`.
    have hexp_eq := exp_neg_mul_bennettRate_eq hK_pos hm_pos
    have hexp_neg_le : Real.exp (-m) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hm_div_le : m / (K : ℝ) ≤ p₀ := by
      rw [div_le_iff₀ hK_pos]
      exact hm_le.trans_eq (mul_comm _ _)
    have hrpow_le : (2 * Real.exp 1 * (m / (K : ℝ))) ^ ((K : ℝ) / 2) ≤
        (2 * Real.exp 1 * p₀) ^ ((K : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hm_div_le (by positivity))
        (by positivity)
    calc P.real {ω | γ ≤ |medianOfMeans (fun j ↦ X j ω) - μ|}
        ≤ P.real {ω | (1 + δ) * m ≤ ∑ j : Fin K, Z j ω} :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ Real.exp (-m * bennettRate δ) := hchernoff
      _ = Real.exp (-m) * (2 * Real.exp 1 * (m / (K : ℝ))) ^ ((K : ℝ) / 2) := hexp_eq
      _ ≤ 1 * (2 * Real.exp 1 * p₀) ^ ((K : ℝ) / 2) :=
          mul_le_mul hexp_neg_le hrpow_le (by positivity) zero_le_one
      _ = (2 * Real.exp 1 * p₀) ^ ((K : ℝ) / 2) := one_mul _

/-- **Exponential multiplicative Chernoff bound for Median-of-Means**: if
`X : Fin K → Ω → Fin b → ℝ` (`K ≥ 1`) has mutually independent, a.e. measurable block means
`j ↦ ω ↦ sampleMean (X j ω)` under a probability measure `P`, and every block mean satisfies
`P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} ≤ p₀` with `p₀ ≤ 1 / (2 * Real.exp 1 ^ 2)`, then
`P.real {ω | γ ≤ |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ Real.exp (-(K : ℝ) / 2)`. -/
theorem measureReal_le_abs_medianOfMeans_sub_le_exp_div_two [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] {X : Fin K → Ω → Fin b → ℝ} {μ γ p₀ : ℝ}
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (hp₀ : ∀ j, P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} ≤ p₀)
    (hp₀_le : p₀ ≤ 1 / (2 * Real.exp 1 ^ 2)) :
    P.real {ω | γ ≤ |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ Real.exp (-(K : ℝ) / 2) := by
  have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hp₀_lt : p₀ < 1 / 2 := by
    refine hp₀_le.trans_lt ?_
    rw [one_div_lt_one_div (by positivity) (by norm_num)]
    nlinarith
  have hp₀_nn : 0 ≤ p₀ := measureReal_nonneg.trans (hp₀ 0)
  exact (measureReal_le_abs_medianOfMeans_sub_le_rpow hIndep hMeas hp₀ hp₀_lt).trans
    (two_mul_exp_one_mul_rpow_le_exp_div_two hp₀_nn hp₀_le)

/-- Strict-deviation corollary of
`PaperLib.ProbabilityTheory.measureReal_le_abs_medianOfMeans_sub_le_rpow` via monotonicity: under
the same block-mean bound `P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} ≤ p₀` with `p₀ < 1 / 2`,
`P.real {ω | γ < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ (2 * Real.exp 1 * p₀) ^ ((K : ℝ) / 2)`.
-/
theorem measureReal_lt_abs_medianOfMeans_sub_le_rpow [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] {X : Fin K → Ω → Fin b → ℝ} {μ γ p₀ : ℝ}
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (hp₀ : ∀ j, P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} ≤ p₀)
    (hp₀_lt : p₀ < 1 / 2) :
    P.real {ω | γ < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤
      (2 * Real.exp 1 * p₀) ^ ((K : ℝ) / 2) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
      (measure_ne_top P _)).trans
    (measureReal_le_abs_medianOfMeans_sub_le_rpow hIndep hMeas hp₀ hp₀_lt)

/-- Strict-deviation corollary of
`PaperLib.ProbabilityTheory.measureReal_le_abs_medianOfMeans_sub_le_exp_div_two` via monotonicity:
under the same block-mean bound `P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} ≤ p₀` with
`p₀ ≤ 1 / (2 * Real.exp 1 ^ 2)`,
`P.real {ω | γ < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ Real.exp (-(K : ℝ) / 2)`. -/
theorem measureReal_lt_abs_medianOfMeans_sub_le_exp_div_two [IsProbabilityMeasure P]
    {K b : ℕ} [NeZero K] {X : Fin K → Ω → Fin b → ℝ} {μ γ p₀ : ℝ}
    (hIndep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P)
    (hMeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P)
    (hp₀ : ∀ j, P.real {ω | γ ≤ |sampleMean (X j ω) - μ|} ≤ p₀)
    (hp₀_le : p₀ ≤ 1 / (2 * Real.exp 1 ^ 2)) :
    P.real {ω | γ < |medianOfMeans (fun j ↦ X j ω) - μ|} ≤ Real.exp (-(K : ℝ) / 2) :=
  (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
      (measure_ne_top P _)).trans
    (measureReal_le_abs_medianOfMeans_sub_le_exp_div_two hIndep hMeas hp₀ hp₀_le)

end MultiplicativeChernoffMoM

/-! ### `[Nontrivial]` non-vacuity and `p₀ = 1 / 2` boundary checks -/

section Witnesses

-- Active `[Nontrivial]` multiplicative Chernoff witness on `Fin 4 → ℕ`: equipped with the
-- product Bernoulli measure `P = Measure.pi fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, 1 / 16)` and
-- unit-size blocks `X j ω _ = (ω j : ℝ)`, the threshold `1 / 16` satisfies
-- `1 / 16 ≤ 1 / (2 * Real.exp 1 ^ 2)`, every block mean has
-- `P.real {ω | 1 / 4 ≤ |sampleMean (X j ω) - 0|} = 1 / 16`, and the Median-of-Means deviation
-- probability satisfies the strict active chain
-- `0 < P.real {ω | 1 / 4 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|} ≤
--   (2 * Real.exp 1 * (1 / 16)) ^ ((4 : ℝ) / 2) ≤ Real.exp (-(4 : ℝ) / 2)`.
example :
    ∃ p : unitInterval,
      let P : Measure (Fin 4 → ℕ) := Measure.pi fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, p)
      let X : Fin 4 → (Fin 4 → ℕ) → Fin 1 → ℝ := fun j ω _ ↦ (ω j : ℝ)
      Nontrivial (Fin 4 → ℕ) ∧
        IsProbabilityMeasure P ∧
        (p : ℝ) = 1 / 16 ∧
        (1 / 16 : ℝ) ≤ 1 / (2 * Real.exp 1 ^ 2) ∧
        iIndepFun (fun j ω ↦ sampleMean (X j ω)) P ∧
        (∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P) ∧
        (∀ j, P.real {ω | 1 / 4 ≤ |sampleMean (X j ω) - 0|} = 1 / 16) ∧
        0 < P.real {ω | 1 / 4 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|} ∧
        P.real {ω | 1 / 4 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|} ≤
          (2 * Real.exp 1 * (1 / 16 : ℝ)) ^ ((4 : ℝ) / 2) ∧
        (2 * Real.exp 1 * (1 / 16 : ℝ)) ^ ((4 : ℝ) / 2) ≤ Real.exp (-(4 : ℝ) / 2) := by
  let p : unitInterval := ⟨1 / 16, by norm_num, by norm_num⟩
  let P : Measure (Fin 4 → ℕ) := Measure.pi fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, p)
  let X : Fin 4 → (Fin 4 → ℕ) → Fin 1 → ℝ := fun j ω _ ↦ (ω j : ℝ)
  have hp_val : (p : ℝ) = 1 / 16 := rfl
  have hp_le_exp : (1 / 16 : ℝ) ≤ 1 / (2 * Real.exp 1 ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [exp_one_sq_mul_two_lt_sixteen]
  have hmean_eq : ∀ j ω, sampleMean (X j ω) = (ω j : ℝ) := fun j ω ↦ by
    simp only [X, sampleMean_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Fintype.card_fin, Nat.cast_one, div_one]
  have hindep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P := by
    have hcomp : (fun j (ω : Fin 4 → ℕ) ↦ sampleMean (X j ω)) =
        fun j ω ↦ (Nat.cast : ℕ → ℝ) (ω j) := funext fun j ↦ funext fun ω ↦ hmean_eq j ω
    rw [hcomp]
    exact (iIndepFun_eval_pi_bernoulliMeasure (Fin 4) p).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P := fun j ↦ by
    simp_rw [hmean_eq]
    exact (Measurable.of_discrete.comp (measurable_pi_apply j)).aemeasurable
  have hlaw : ∀ j : Fin 4, HasLaw (fun ω : Fin 4 → ℕ ↦ ω j) Ber((1 : ℕ), 0, p) P :=
    hasLaw_eval_pi_bernoulliMeasure p
  have hae_01 : ∀ j : Fin 4, ∀ᵐ ω ∂P, ω j = 0 ∨ ω j = 1 := fun j ↦ by
    rw [(hlaw j).ae_iff (Measurable.of_discrete : Measurable fun n : ℕ ↦ n = 0 ∨ n = 1), ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem (x := (1 : ℕ)) (y := (0 : ℕ)) p
      MeasurableSet.of_discrete (by decide) (by decide)
  have hcoord_eq : ∀ j, P.real {ω | 1 / 4 ≤ |sampleMean (X j ω) - 0|} = 1 / 16 := fun j ↦ by
    have hset : {ω : Fin 4 → ℕ | 1 / 4 ≤ |sampleMean (X j ω) - 0|} =ᵐ[P]
        {ω : Fin 4 → ℕ | ω j = 1} := by
      filter_upwards [hae_01 j] with ω hω
      simp only [hmean_eq, sub_zero]
      rcases hω with h0 | h1
      · simp only [h0, Nat.cast_zero, abs_zero]; norm_num
      · simp only [h1, Nat.cast_one, abs_one]; norm_num
    rw [measureReal_congr hset, measureReal_eq_one_of_hasLaw_bernoulliMeasure (hlaw j), hp_val]
  let ω₁ : Fin 4 → ℕ := fun _ ↦ 1
  have hP_ω₁_pos : 0 < P.real {ω₁} := by
    have hBer1 : Ber((1 : ℕ), 0, p).real {1} = 1 / 16 := by
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem (x := (1 : ℕ)) (y := (0 : ℕ)) p
        (measurableSet_singleton 1) rfl (by decide), hp_val]
    have hmeas_eq : P.real {ω₁} = ∏ j : Fin 4, Ber((1 : ℕ), 0, p).real {ω₁ j} := by
      have hpi : P {ω₁} = ∏ j : Fin 4, Ber((1 : ℕ), 0, p) {ω₁ j} := by
        dsimp only [P]; rw [Measure.pi_singleton]
      rw [measureReal_def, hpi, ENNReal.toReal_prod]
      rfl
    rw [hmeas_eq]
    simp only [ω₁, hBer1, Finset.prod_const, Finset.card_fin]
    positivity
  have hMoM_ω₁ : medianOfMeans (fun j ↦ X j ω₁) = 1 := by
    have hconst : (fun j : Fin 4 ↦ sampleMean (X j ω₁)) = fun _ ↦ 1 := by
      ext j; rw [hmean_eq]; simp only [ω₁, Nat.cast_one]
    rw [medianOfMeans_apply, hconst, centralSampleMedian_const]
  have htail_pos : 0 < P.real {ω | 1 / 4 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|} := by
    refine hP_ω₁_pos.trans_le (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
    rcases Set.mem_singleton_iff.mp hω with rfl
    simp only [Set.mem_ofPred_eq, hMoM_ω₁, sub_zero]; norm_num
  have hbound_rpow := measureReal_le_abs_medianOfMeans_sub_le_rpow hindep hmeas
    (fun j ↦ (hcoord_eq j).le) (by norm_num : (1 / 16 : ℝ) < 1 / 2)
  have hrpow_le_exp := two_mul_exp_one_mul_rpow_le_exp_div_two (K := 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 16) hp_le_exp
  refine ⟨p, inferInstance, inferInstance, hp_val, hp_le_exp, hindep, hmeas, hcoord_eq,
    htail_pos, hbound_rpow, hrpow_le_exp⟩

-- Boundary sharpness check at `p₀ = 1 / 2` on `Fin 2 → Fin 1 → ℝ`: equipping the canonical
-- block-array space `Ω = Fin 2 → Fin 1 → ℝ` with the product Bernoulli measure
-- `Ber((1 : ℝ), 0, 1 / 2)` and coordinate blocks `X j ω = ω j` produces mutually independent,
-- a.e. measurable block means with `P.real {ω | 1 / 2 ≤ |sampleMean (X j ω) - 0|} = 1 / 2` for
-- every `j`, yet `P.real {ω | 1 / 2 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|} = 3 / 4 >
-- Real.exp (-(2 : ℝ) / 2)`, showing that the sub-half hypothesis `p₀ < 1 / 2` and the exponential
-- bound `Real.exp (-(K : ℝ) / 2)` cannot hold at `p₀ = 1 / 2`.
example :
    ∃ p : unitInterval,
      let μ₀ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ Ber((1 : ℝ), 0, p)
      let P : Measure (Fin 2 → Fin 1 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ₀
      let X : Fin 2 → (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ := fun j ω ↦ ω j
      Nontrivial (Fin 2 → Fin 1 → ℝ) ∧
        IsProbabilityMeasure P ∧
        (p : ℝ) = 1 / 2 ∧
        iIndepFun (fun j ω ↦ sampleMean (X j ω)) P ∧
        (∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P) ∧
        (∀ j, P.real {ω | 1 / 2 ≤ |sampleMean (X j ω) - 0|} = 1 / 2) ∧
        P.real {ω | 1 / 2 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|} = 3 / 4 ∧
        Real.exp (-(2 : ℝ) / 2) < P.real {ω | 1 / 2 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|} := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μ₀ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ Ber((1 : ℝ), 0, p)
  let P : Measure (Fin 2 → Fin 1 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ₀
  let X : Fin 2 → (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ := fun j ω ↦ ω j
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  have hindep_blk : iIndepFun (fun (j : Fin 2) (ω : Fin 2 → Fin 1 → ℝ) ↦ ω j) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hindep : iIndepFun (fun j ω ↦ sampleMean (X j ω)) P :=
    hindep_blk.comp (fun _ ↦ sampleMean) (fun _ ↦ measurable_sampleMean_fin)
  have hmeas : ∀ j, AEMeasurable (fun ω ↦ sampleMean (X j ω)) P := fun j ↦
    (measurable_sampleMean_fin.comp (measurable_pi_apply j)).aemeasurable
  have hmean_eq : ∀ j (ω : Fin 2 → Fin 1 → ℝ), sampleMean (X j ω) = ω j 0 := fun j ω ↦ by
    simp only [X, sampleMean_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Fintype.card_fin, Nat.cast_one, div_one]
  have hlaw : ∀ j : Fin 2, HasLaw (fun ω : Fin 2 → Fin 1 → ℝ ↦ ω j 0) Ber((1 : ℝ), 0, p) P :=
    fun j ↦
      ((measurePreserving_eval (fun _ : Fin 1 ↦ Ber((1 : ℝ), 0, p)) 0).comp
        (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) j)).hasLaw
  have hm01 : MeasurableSet ({(0 : ℝ)} ∪ {(1 : ℝ)}) :=
    (measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))
  have hae_01 : ∀ j : Fin 2, ∀ᵐ ω ∂P, ω j 0 = 0 ∨ ω j 0 = 1 := fun j ↦ by
    have hmeas01 : Measurable (fun x : ℝ ↦ x = 0 ∨ x = 1) := measurableSet_setOfPred.mp hm01
    rw [(hlaw j).ae_iff hmeas01, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem (x := (1 : ℝ)) (y := (0 : ℝ)) p
      hm01.compl (fun h ↦ h (Or.inr rfl)) (fun h ↦ h (Or.inl rfl))
  have hcoord_eq : ∀ j : Fin 2, P.real {ω | 1 / 2 ≤ |sampleMean (X j ω) - 0|} = 1 / 2 :=
    fun j ↦ by
      have hset : {ω : Fin 2 → Fin 1 → ℝ | 1 / 2 ≤ |sampleMean (X j ω) - 0|} =
          {ω : Fin 2 → Fin 1 → ℝ | 1 / 2 ≤ |ω j 0 - 0|} := by
        ext ω; simp only [Set.mem_ofPred_eq, hmean_eq]
      rw [hset, (hlaw j).measureReal_eq (p := fun y : ℝ ↦ 1 / 2 ≤ |y - 0|)
        (measurableSet_abs_sub_ge 0 (1 / 2))]
      change Ber((1 : ℝ), 0, p).real {y : ℝ | 1 / 2 ≤ |y - 0|} = 1 / 2
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_abs_sub_ge 0 (1 / 2))
        (by norm_num) (by norm_num), hp_val]
  have hmom_val : P.real {ω | 1 / 2 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|} = 3 / 4 := by
    let E : Set (Fin 2 → Fin 1 → ℝ) := {ω | 1 / 2 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|}
    have hE_meas : MeasurableSet E := by
      have hm : Measurable (fun ω : Fin 2 → Fin 1 → ℝ ↦
          |medianOfMeans (fun j ↦ X j ω) - 0|) :=
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
          (measurable_medianOfMeans.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j))
      exact hm measurableSet_Ici
    have hcompl_ae : Eᶜ =ᵐ[P] ({ω : Fin 2 → Fin 1 → ℝ | ω 0 0 = 0} ∩
        {ω : Fin 2 → Fin 1 → ℝ | ω 1 0 = 0}) := by
      filter_upwards [hae_01 0, hae_01 1] with ω h0 h1
      have hvec : (fun j : Fin 2 ↦ sampleMean (X j ω)) = ![ω 0 0, ω 1 0] := by
        ext j; rw [hmean_eq]; fin_cases j <;> rfl
      have hmom_eq : medianOfMeans (fun j ↦ X j ω) = (ω 0 0 + ω 1 0) / 2 := by
        rw [medianOfMeans_apply, hvec, centralSampleMedian_fin_two]
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, hmom_eq, sub_zero]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        simp only [h0, h1] <;> norm_num
    have hindep_eval : iIndepFun (fun (j : Fin 2) (ω : Fin 2 → Fin 1 → ℝ) ↦ ω j 0) P :=
      hindep_blk.comp (fun _ v ↦ v 0) (fun _ ↦ measurable_pi_apply 0)
    have hIndepSets : iIndepSets
        (fun j ↦ {s | MeasurableSet[MeasurableSpace.comap
          (fun ω : Fin 2 → Fin 1 → ℝ ↦ ω j 0) inferInstance] s}) P :=
      hindep_eval.iIndepSets'
    have hinter_eq : P ({ω : Fin 2 → Fin 1 → ℝ | ω 0 0 = 0} ∩
        {ω : Fin 2 → Fin 1 → ℝ | ω 1 0 = 0}) =
        P {ω : Fin 2 → Fin 1 → ℝ | ω 0 0 = 0} * P {ω : Fin 2 → Fin 1 → ℝ | ω 1 0 = 0} := by
      have hbi : P (⋂ j ∈ (Finset.univ : Finset (Fin 2)), {ω : Fin 2 → Fin 1 → ℝ | ω j 0 = 0}) =
          ∏ j ∈ (Finset.univ : Finset (Fin 2)), P {ω : Fin 2 → Fin 1 → ℝ | ω j 0 = 0} :=
        hIndepSets.meas_biInter (Finset.univ : Finset (Fin 2)) fun j _ ↦
          ⟨{(0 : ℝ)}, measurableSet_singleton 0, rfl⟩
      have hinter_set :
          (⋂ j ∈ (Finset.univ : Finset (Fin 2)), {ω : Fin 2 → Fin 1 → ℝ | ω j 0 = 0}) =
            ({ω : Fin 2 → Fin 1 → ℝ | ω 0 0 = 0} ∩ {ω : Fin 2 → Fin 1 → ℝ | ω 1 0 = 0}) := by
        ext ω
        simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Fin.forall_fin_two,
          Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [← hinter_set]
      simpa only [Fin.prod_univ_two] using hbi
    have hzero_prob : ∀ j : Fin 2, P.real {ω : Fin 2 → Fin 1 → ℝ | ω j 0 = 0} = 1 / 2 :=
      fun j ↦ by
        rw [(hlaw j).measureReal_eq (p := fun y : ℝ ↦ y = 0) (measurableSet_singleton 0)]
        change Ber((1 : ℝ), 0, p).real ({0} : Set ℝ) = 1 / 2
        rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
          (by simp only [Set.mem_singleton_iff, one_ne_zero, not_false_eq_true]) rfl, hp_val]
        norm_num
    have hcompl_real : P.real Eᶜ = 1 / 4 := by
      rw [measureReal_congr hcompl_ae, measureReal_def, hinter_eq, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, hzero_prob 0, hzero_prob 1]
      norm_num
    have hprob_compl : P.real E = 1 - P.real Eᶜ := by
      have hsum := measureReal_add_measureReal_compl (μ := P) hE_meas
      rw [probReal_univ] at hsum; linarith
    rw [show P.real {ω | 1 / 2 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|} = P.real E from rfl,
      hprob_compl, hcompl_real]
    norm_num
  have hexp_lt :
      Real.exp (-(2 : ℝ) / 2) < P.real {ω | 1 / 2 ≤ |medianOfMeans (fun j ↦ X j ω) - 0|} := by
    rw [hmom_val, show (-(2 : ℝ) / 2 : ℝ) = -1 by norm_num, Real.exp_neg]
    have hgt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [inv_eq_one_div, one_div_lt_one_div (Real.exp_pos 1) (by norm_num)]; exact hgt
    linarith
  refine ⟨p, inferInstance, inferInstance, hp_val, hindep, hmeas, hcoord_eq, hmom_val, hexp_lt⟩

end Witnesses

end PaperLib.ProbabilityTheory
