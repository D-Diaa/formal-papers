/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import PaperLib.Probability.Distributions.BinomialTail.LowerTail
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Binomial.Complement
import TauCeti.Probability.Distributions.Binomial.StochasticOrder

/-!
# Shifted Binomial and Symmetric Random-Variable Lower Tail Inequalities

This module develops lower tail bounds for shifted symmetric random variables, centered fair-coin
binomial laws `Bin(n, 1 / 2)`, and finite sums of independent Rademacher variables across all
regimes of deviation, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.fairCoinProb`: the fair-coin probability parameter `1 / 2` in
  `unitInterval`.
* `PaperLib.ProbabilityTheory.centeredFairBinomial`: the centered fair-coin binomial law
  `(2J - k)` for `J ~ Bin(k, 1 / 2)` as a probability measure on `ℝ`.

## Main results

* `PaperLib.ProbabilityTheory.measureReal_abs_ge_le_two_mul_abs_add_of_isNegInvariant`,
  `PaperLib.ProbabilityTheory.half_mul_measureReal_abs_ge_le_abs_add_of_isNegInvariant`,
  `PaperLib.ProbabilityTheory.measureReal_abs_gt_le_two_mul_abs_add_of_isNegInvariant`,
  `PaperLib.ProbabilityTheory.half_mul_measureReal_abs_gt_le_abs_add_of_isNegInvariant`,
  `PaperLib.ProbabilityTheory.measureReal_abs_ge_le_two_mul_abs_add`,
  `PaperLib.ProbabilityTheory.measureReal_abs_ge_le_two_mul_abs_add_of_identDistrib_neg`:
  Kunsch--Rudolf shift-comparison inequality: for any symmetric real random variable $Y$ and any
  shift $s \in \mathbb{R}$, $P(|Y| \ge t) \le 2\,P(|Y + s| \ge t)$ for every $t \in \mathbb{R}$
  (along with $(1 / 2)$-factor, strict-threshold, and finite-measure forms).
* `PaperLib.ProbabilityTheory.instIsProbabilityMeasureCenteredFairBinomial`,
  `PaperLib.ProbabilityTheory.instIsNegInvariantCenteredFairBinomial`,
  `PaperLib.ProbabilityTheory.centeredFairBinomial_succ`,
  `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_rademacher`: probability, negation-invariance,
  convolution step `centeredFairBinomial (k + 1) = centeredFairBinomial k ∗ rademacherMeasure`,
  and exact correspondence with finite sums of independent Rademacher variables.
* `PaperLib.ProbabilityTheory.binomial_real_ge_mono`,
  `PaperLib.ProbabilityTheory.binomial_real_gt_mono`: upper-tail monotonicity of `Bin(n, p)` in
  both the trial count `n` and success probability `p`.
* `PaperLib.ProbabilityTheory.integral_id_centeredFairBinomial`,
  `PaperLib.ProbabilityTheory.integral_sq_centeredFairBinomial`,
  `PaperLib.ProbabilityTheory.integral_pow_four_centeredFairBinomial`,
  `PaperLib.ProbabilityTheory.centeredFairBinomial_real_abs_ge_paleyZygmund`,
  `PaperLib.ProbabilityTheory.measureReal_abs_add_ge_paleyZygmund_of_hasLaw`,
  `PaperLib.ProbabilityTheory.measureReal_abs_add_ge_three_div_thirtytwo_of_hasLaw`:
  exact second and fourth moments ($k$ and $3k^2 - 2k$) and Paley--Zygmund central lower tails.
* `PaperLib.ProbabilityTheory.half_le_binomial_real_fairCoinProb_ge_half`,
  `PaperLib.ProbabilityTheory.centeredFairBinomial_real_ge_zhangZhou`,
  `PaperLib.ProbabilityTheory.half_pow_le_centeredFairBinomial_real_ge`,
  `PaperLib.ProbabilityTheory.centeredFairBinomial_real_abs_ge_subgaussian_lower`,
  `PaperLib.ProbabilityTheory.measureReal_abs_add_ge_subgaussian_lower_of_hasLaw`,
  `PaperLib.ProbabilityTheory.binomial_real_ge_subgaussian_lower_of_half_le`,
  `PaperLib.ProbabilityTheory.iIndepFun.measureReal_abs_sum_rademacher_add_ge_subgaussian_lower`,
  `PaperLib.ProbabilityTheory.exists_subgaussian_lower_tail_shifted_rademacher_sum`:
  median, moderate-deviation Zhang--Zhou, saturated all-equal, and unified full-support
  subgaussian lower tails across $0 \le t \le k$.
* `PaperLib.ProbabilityTheory.binomial_real_zero_trials_ge`,
  `PaperLib.ProbabilityTheory.centeredFairBinomial_real_abs_add_nonpos`,
  `PaperLib.ProbabilityTheory.centeredFairBinomial_two_weights`,
  `PaperLib.ProbabilityTheory.centeredFairBinomial_three_weights`: boundary identities and small-$k$
  singleton mass distributions.

## References

* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][vershynin2018high] (2018), Cambridge Series in Statistical and Probabilistic Mathematics
  47, ISBN 9781108415194.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

binomial distribution, Rademacher sum, symmetric distribution, lower tail, Paley--Zygmund,
Zhang--Zhou, subgaussian
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### Kunsch–Rudolf shift-comparison inequality for symmetric distributions -/

/-- For a negation-invariant measure on `ℝ`, the upper half-line `[t, ∞)` and the reflected
lower half-line `(-∞, -t]` carry identical real mass. -/
theorem measureReal_Ici_eq_Iic_neg_of_isNegInvariant (μ : Measure ℝ) [μ.IsNegInvariant]
    (t : ℝ) : μ.real {x : ℝ | t ≤ x} = μ.real {x : ℝ | x ≤ -t} := by
  have hneg : μ.map (Neg.neg : ℝ → ℝ) = μ := Measure.map_neg_eq_self μ
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' {x : ℝ | t ≤ x} = {x : ℝ | x ≤ -t} := by
    ext x; exact le_neg
  rw [show {x : ℝ | t ≤ x} = Set.Ici t from rfl]
  nth_rw 1 [← hneg]
  rw [map_measureReal_apply measurable_neg measurableSet_Ici]
  exact congrArg μ.real hpre

/-- For a negation-invariant measure on `ℝ`, the open upper half-line `(t, ∞)` and the reflected
open lower half-line `(-∞, -t)` carry identical real mass. -/
theorem measureReal_Ioi_eq_Iio_neg_of_isNegInvariant (μ : Measure ℝ) [μ.IsNegInvariant]
    (t : ℝ) : μ.real {x : ℝ | t < x} = μ.real {x : ℝ | x < -t} := by
  have hneg : μ.map (Neg.neg : ℝ → ℝ) = μ := Measure.map_neg_eq_self μ
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' {x : ℝ | t < x} = {x : ℝ | x < -t} := by
    ext x; exact lt_neg
  rw [show {x : ℝ | t < x} = Set.Ioi t from rfl]
  nth_rw 1 [← hneg]
  rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
  exact congrArg μ.real hpre

/-- **Kunsch–Rudolf shift-comparison inequality (measure form)**: for any finite symmetric
(negation-invariant) measure `μ` on `ℝ` and any shift `s : ℝ` and threshold `t : ℝ`,
`μ.real {x | t ≤ |x|} ≤ 2 * μ.real {x | t ≤ |x + s|}`. -/
theorem measureReal_abs_ge_le_two_mul_abs_add_of_isNegInvariant
    (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.IsNegInvariant] (t s : ℝ) :
    μ.real {x : ℝ | t ≤ |x|} ≤ 2 * μ.real {x : ℝ | t ≤ |x + s|} := by
  by_cases ht : t ≤ 0
  · have huniv1 : {x : ℝ | t ≤ |x|} = Set.univ := by
      ext x; simp [ht.trans (abs_nonneg x)]
    have huniv2 : {x : ℝ | t ≤ |x + s|} = Set.univ := by
      ext x; simp [ht.trans (abs_nonneg (x + s))]
    rw [huniv1, huniv2]
    linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
  · have hunion : {x : ℝ | t ≤ |x|} = {x : ℝ | t ≤ x} ∪ {x : ℝ | x ≤ -t} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
      exact ⟨fun h ↦ h.imp id (fun h' ↦ by linarith), fun h ↦ h.imp id (fun h' ↦ by linarith)⟩
    have hsplit : μ.real {x : ℝ | t ≤ |x|} ≤
        μ.real {x : ℝ | t ≤ x} + μ.real {x : ℝ | x ≤ -t} := by
      rw [hunion]
      exact measureReal_union_le _ _
    have hsymm := measureReal_Ici_eq_Iic_neg_of_isNegInvariant μ t
    rcases le_total 0 s with hs | hs
    · have hsub : {x : ℝ | t ≤ x} ⊆ {x : ℝ | t ≤ |x + s|} := fun x hx ↦
        (le_trans hx (le_add_of_nonneg_right hs)).trans (le_abs_self _)
      have hmono := measureReal_mono hsub (measure_ne_top μ _)
      linarith
    · have hsub : {x : ℝ | x ≤ -t} ⊆ {x : ℝ | t ≤ |x + s|} := fun x hx ↦ by
        change x ≤ -t at hx
        exact (show t ≤ -(x + s) by linarith).trans (neg_le_abs _)
      have hmono := measureReal_mono hsub (measure_ne_top μ _)
      linarith

/-- Division-free `(1 / 2)` form of Kunsch–Rudolf shift comparison on a finite symmetric measure
on `ℝ`. -/
theorem half_mul_measureReal_abs_ge_le_abs_add_of_isNegInvariant
    (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.IsNegInvariant] (t s : ℝ) :
    (1 / 2 : ℝ) * μ.real {x : ℝ | t ≤ |x|} ≤ μ.real {x : ℝ | t ≤ |x + s|} := by
  linarith [measureReal_abs_ge_le_two_mul_abs_add_of_isNegInvariant μ t s]

/-- **Kunsch–Rudolf shift-comparison inequality (strict threshold, measure form)**:
`μ.real {x | t < |x|} ≤ 2 * μ.real {x | t < |x + s|}`. -/
theorem measureReal_abs_gt_le_two_mul_abs_add_of_isNegInvariant
    (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.IsNegInvariant] (t s : ℝ) :
    μ.real {x : ℝ | t < |x|} ≤ 2 * μ.real {x : ℝ | t < |x + s|} := by
  by_cases ht : t < 0
  · have huniv1 : {x : ℝ | t < |x|} = Set.univ := by
      ext x; simp [ht.trans_le (abs_nonneg x)]
    have huniv2 : {x : ℝ | t < |x + s|} = Set.univ := by
      ext x; simp [ht.trans_le (abs_nonneg (x + s))]
    rw [huniv1, huniv2]
    linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
  · have hunion : {x : ℝ | t < |x|} = {x : ℝ | t < x} ∪ {x : ℝ | x < -t} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, lt_abs]
      exact ⟨fun h ↦ h.imp id (fun h' ↦ by linarith), fun h ↦ h.imp id (fun h' ↦ by linarith)⟩
    have hsplit : μ.real {x : ℝ | t < |x|} ≤
        μ.real {x : ℝ | t < x} + μ.real {x : ℝ | x < -t} := by
      rw [hunion]
      exact measureReal_union_le _ _
    have hsymm := measureReal_Ioi_eq_Iio_neg_of_isNegInvariant μ t
    rcases le_total 0 s with hs | hs
    · have hsub : {x : ℝ | t < x} ⊆ {x : ℝ | t < |x + s|} := fun x hx ↦
        (lt_of_lt_of_le hx (le_add_of_nonneg_right hs)).trans_le (le_abs_self _)
      have hmono := measureReal_mono hsub (measure_ne_top μ _)
      linarith
    · have hsub : {x : ℝ | x < -t} ⊆ {x : ℝ | t < |x + s|} := fun x hx ↦ by
        change x < -t at hx
        exact (show t < -(x + s) by linarith).trans_le (neg_le_abs _)
      have hmono := measureReal_mono hsub (measure_ne_top μ _)
      linarith

/-- Division-free `(1 / 2)` form of strict Kunsch–Rudolf shift comparison on a finite symmetric
measure on `ℝ`. -/
theorem half_mul_measureReal_abs_gt_le_abs_add_of_isNegInvariant
    (μ : Measure ℝ) [IsFiniteMeasure μ] [μ.IsNegInvariant] (t s : ℝ) :
    (1 / 2 : ℝ) * μ.real {x : ℝ | t < |x|} ≤ μ.real {x : ℝ | t < |x + s|} := by
  linarith [measureReal_abs_gt_le_two_mul_abs_add_of_isNegInvariant μ t s]

/-- A real random variable identically distributed with `-Y` has a negation-invariant law. -/
theorem isNegInvariant_map_of_identDistrib_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hsymm : IdentDistrib Y (-Y) P P) : (P.map Y).IsNegInvariant := by
  refine ⟨?_⟩
  rw [Measure.neg_def, AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable
    hsymm.aemeasurable_fst]
  have hcomp : (Neg.neg : ℝ → ℝ) ∘ Y = -Y := by funext ω; rfl
  rw [hcomp]
  exact hsymm.map_eq.symm

/-- **Kunsch–Rudolf shift-comparison inequality (random-variable form)**: if `Y` is a.e.
measurable with negation-invariant law `P.map Y`, then
`P.real {ω | t ≤ |Y ω|} ≤ 2 * P.real {ω | t ≤ |Y ω + s|}` for all `t, s : ℝ`. -/
theorem measureReal_abs_ge_le_two_mul_abs_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hsymm : (P.map Y).IsNegInvariant)
    (t s : ℝ) : P.real {ω | t ≤ |Y ω|} ≤ 2 * P.real {ω | t ≤ |Y ω + s|} := by
  have hm1 : MeasurableSet {x : ℝ | t ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hm2 : MeasurableSet {x : ℝ | t ≤ |x + s|} :=
    measurableSet_le measurable_const
      (continuous_abs.comp (continuous_id.add continuous_const)).measurable
  have h1 : P.real {ω | t ≤ |Y ω|} = (P.map Y).real {x : ℝ | t ≤ |x|} := by
    rw [map_measureReal_apply_of_aemeasurable hY hm1]; rfl
  have h2 : P.real {ω | t ≤ |Y ω + s|} = (P.map Y).real {x : ℝ | t ≤ |x + s|} := by
    rw [map_measureReal_apply_of_aemeasurable hY hm2]; rfl
  rw [h1, h2]
  exact measureReal_abs_ge_le_two_mul_abs_add_of_isNegInvariant (P.map Y) t s

/-- **Kunsch–Rudolf shift-comparison inequality (strict random-variable form)**:
`P.real {ω | t < |Y ω|} ≤ 2 * P.real {ω | t < |Y ω + s|}`. -/
theorem measureReal_abs_gt_le_two_mul_abs_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hsymm : (P.map Y).IsNegInvariant)
    (t s : ℝ) : P.real {ω | t < |Y ω|} ≤ 2 * P.real {ω | t < |Y ω + s|} := by
  have hm1 : MeasurableSet {x : ℝ | t < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hm2 : MeasurableSet {x : ℝ | t < |x + s|} :=
    measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_id.add continuous_const)).measurable
  have h1 : P.real {ω | t < |Y ω|} = (P.map Y).real {x : ℝ | t < |x|} := by
    rw [map_measureReal_apply_of_aemeasurable hY hm1]; rfl
  have h2 : P.real {ω | t < |Y ω + s|} = (P.map Y).real {x : ℝ | t < |x + s|} := by
    rw [map_measureReal_apply_of_aemeasurable hY hm2]; rfl
  rw [h1, h2]
  exact measureReal_abs_gt_le_two_mul_abs_add_of_isNegInvariant (P.map Y) t s

/-- **Kunsch–Rudolf shift-comparison inequality** assuming `IdentDistrib Y (-Y) P P`. -/
theorem measureReal_abs_ge_le_two_mul_abs_add_of_identDistrib_neg {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hsymm : IdentDistrib Y (-Y) P P) (t s : ℝ) :
    P.real {ω | t ≤ |Y ω|} ≤ 2 * P.real {ω | t ≤ |Y ω + s|} :=
  measureReal_abs_ge_le_two_mul_abs_add hsymm.aemeasurable_fst
    (isNegInvariant_map_of_identDistrib_neg hsymm) t s

/-- **Strict Kunsch–Rudolf shift-comparison inequality** assuming `IdentDistrib Y (-Y) P P`. -/
theorem measureReal_abs_gt_le_two_mul_abs_add_of_identDistrib_neg {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ}
    (hsymm : IdentDistrib Y (-Y) P P) (t s : ℝ) :
    P.real {ω | t < |Y ω|} ≤ 2 * P.real {ω | t < |Y ω + s|} :=
  measureReal_abs_gt_le_two_mul_abs_add hsymm.aemeasurable_fst
    (isNegInvariant_map_of_identDistrib_neg hsymm) t s

/-! ### Fair-coin binomial centering, Rademacher sums, and stochastic monotonicity -/

/-- The fair-coin success probability `1 / 2` in the unit interval. -/
def fairCoinProb : unitInterval :=
  ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩

/-- The real value of `fairCoinProb` is `1 / 2`. -/
@[simp]
theorem coe_fairCoinProb : (fairCoinProb : ℝ) = 1 / 2 := by rfl

/-- Unfolding lemma for `fairCoinProb`. -/
theorem fairCoinProb_def :
    fairCoinProb = ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩ := by
  ext; exact coe_fairCoinProb

/-- Reflecting `fairCoinProb` across `1 / 2` fixes `fairCoinProb`. -/
@[simp]
theorem symm_fairCoinProb : unitInterval.symm fairCoinProb = fairCoinProb := by
  ext; simp [unitInterval.coe_symm_eq]; norm_num

/-- The centered fair-coin binomial distribution of `k` steps: the pushforward of
`Bin(k, 1 / 2)` by `j ↦ 2 * j - k`, matching the law of the sum of `k` independent Rademacher
random variables. -/
def centeredFairBinomial (k : ℕ) : Measure ℝ :=
  (binomial k fairCoinProb).map (fun j : ℕ ↦ 2 * (j : ℝ) - (k : ℝ))

/-- Unfolding lemma for `centeredFairBinomial`. -/
theorem centeredFairBinomial_def (k : ℕ) :
    centeredFairBinomial k =
      (binomial k fairCoinProb).map (fun j : ℕ ↦ 2 * (j : ℝ) - (k : ℝ)) := by rfl

instance instIsProbabilityMeasureCenteredFairBinomial (k : ℕ) :
    IsProbabilityMeasure (centeredFairBinomial k) := by
  rw [centeredFairBinomial_def]
  exact ⟨by simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]⟩

instance instIsNegInvariantCenteredFairBinomial (k : ℕ) :
    (centeredFairBinomial k).IsNegInvariant := by
  refine ⟨?_⟩
  rw [centeredFairBinomial_def, Measure.neg_def,
    Measure.map_map measurable_neg Measurable.of_discrete]
  have hae : ∀ᵐ j ∂binomial k fairCoinProb,
      ((Neg.neg : ℝ → ℝ) ∘ fun j : ℕ ↦ 2 * (j : ℝ) - (k : ℝ)) j =
        2 * ((k - j : ℕ) : ℝ) - (k : ℝ) := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial k fairCoinProb))]
      with j hj
    have hj' : j ≤ k := hj
    dsimp only [Function.comp_def]
    rw [Nat.cast_sub hj']
    ring
  rw [Measure.map_congr hae,
    show (fun j : ℕ ↦ 2 * ((k - j : ℕ) : ℝ) - (k : ℝ)) =
      (fun m : ℕ ↦ 2 * (m : ℝ) - (k : ℝ)) ∘ (fun j : ℕ ↦ k - j) from rfl,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    TauCeti.Probability.map_sub_binomial, symm_fairCoinProb]

/-- The zero-step centered fair binomial law is the Dirac mass at `0`. -/
@[simp]
theorem centeredFairBinomial_zero : centeredFairBinomial 0 = Measure.dirac 0 := by
  rw [centeredFairBinomial_def, binomial_zero,
    Measure.map_dirac' Measurable.of_discrete]
  norm_num

/-- The one-step centered fair binomial law equals the Rademacher law on `ℝ`. -/
@[simp]
theorem centeredFairBinomial_one :
    centeredFairBinomial 1 = TauCeti.Probability.rademacherMeasure := by
  rw [centeredFairBinomial_def, binomial_eq_sum_dirac, TauCeti.Probability.rademacherMeasure_eq]
  have hIic : (Finset.Iic 1 : Finset ℕ) = {0, 1} := by decide
  rw [hIic, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1),
    Measure.map_add _ _ Measurable.of_discrete,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_dirac' Measurable.of_discrete,
    Measure.map_dirac' Measurable.of_discrete]
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [show (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  have hc0 : ((1 : ℕ).choose 0 : ℝ) * (fairCoinProb : ℝ) ^ 0 *
      (1 - (fairCoinProb : ℝ)) ^ (1 - 0) = 1 / 2 := by
    rw [coe_fairCoinProb]; norm_num
  have hc1 : ((1 : ℕ).choose 1 : ℝ) * (fairCoinProb : ℝ) ^ 1 *
      (1 - (fairCoinProb : ℝ)) ^ (1 - 1) = 1 / 2 := by
    rw [coe_fairCoinProb]; norm_num
  rw [hc0, hc1, hhalf]
  simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.cast_one, mul_one]
  rw [show (2 - 1 : ℝ) = 1 by norm_num]
  rfl

/-- Adding one fair step convolves `centeredFairBinomial k` with `rademacherMeasure`. -/
theorem centeredFairBinomial_succ (k : ℕ) :
    centeredFairBinomial (k + 1) =
      (centeredFairBinomial k).conv TauCeti.Probability.rademacherMeasure := by
  have hm_nat : Measurable (fun p : ℕ × ℕ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hm_real : Measurable (fun q : ℝ × ℝ ↦ q.1 + q.2) := measurable_fst.add measurable_snd
  rw [centeredFairBinomial_def, ← TauCeti.Probability.binomial_conv_binomial k 1 fairCoinProb,
    Measure.conv, Measure.map_map Measurable.of_discrete hm_nat]
  have hfn : (fun j : ℕ ↦ 2 * (j : ℝ) - ((k + 1 : ℕ) : ℝ)) ∘
      (fun p : ℕ × ℕ ↦ p.1 + p.2) =
        (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
          Prod.map (fun j : ℕ ↦ 2 * (j : ℝ) - (k : ℝ))
            (fun j : ℕ ↦ 2 * (j : ℝ) - (1 : ℝ)) := by
    funext p
    dsimp only [Function.comp_def, Prod.map]
    push_cast
    ring
  have h1 : (binomial 1 fairCoinProb).map (fun j : ℕ ↦ 2 * (j : ℝ) - (1 : ℝ)) =
      centeredFairBinomial 1 := by
    rw [centeredFairBinomial_def]
    norm_num
  rw [hfn, ← Measure.map_map hm_real (Measurable.of_discrete.prodMap Measurable.of_discrete),
    ← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    ← centeredFairBinomial_def k, h1, centeredFairBinomial_one]
  rfl

/-- The centered fair binomial law of `k` steps is almost surely supported on `[-k, k]`. -/
theorem ae_abs_le_of_centeredFairBinomial (k : ℕ) :
    ∀ᵐ x ∂centeredFairBinomial k, |x| ≤ (k : ℝ) := by
  rw [centeredFairBinomial_def, ae_map_iff Measurable.of_discrete.aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)]
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial k fairCoinProb))] with j hj
  have hj' : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hj
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  rw [abs_le]
  constructor <;> linarith

/-- If `J` has law `Bin(k, 1 / 2)`, then `2 * J - k` has law `centeredFairBinomial k`. -/
theorem hasLaw_centeredFairBinomial_of_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Ω → ℕ} {k : ℕ} (hJ : HasLaw J (binomial k fairCoinProb) P) :
    HasLaw (fun ω ↦ 2 * (J ω : ℝ) - (k : ℝ)) (centeredFairBinomial k) P :=
  (⟨Measurable.of_discrete.aemeasurable, (centeredFairBinomial_def k).symm⟩ :
    HasLaw (fun j : ℕ ↦ 2 * (j : ℝ) - (k : ℝ)) (centeredFairBinomial k)
      (binomial k fairCoinProb)).comp hJ

/-- **Fair Rademacher sum law**: the sum of a finite family of independent Rademacher random
variables has law `centeredFairBinomial (Fintype.card ι)`. -/
theorem iIndepFun.hasLaw_sum_rademacher {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {ε : ι → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    HasLaw (fun ω ↦ ∑ i, ε i ω) (centeredFairBinomial (Fintype.card ι)) P := by
  let ind : ℝ → ℕ := fun x ↦ if 0 ≤ x then 1 else 0
  have hind_meas : Measurable ind :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  let X : ι → Ω → ℕ := fun i ω ↦ ind (ε i ω)
  have hindepX : iIndepFun X P :=
    hindep.comp (fun _ ↦ ind) (fun _ ↦ hind_meas)
  have hber_map : TauCeti.Probability.rademacherMeasure.map ind =
      bernoulliMeasure (1 : ℕ) 0 fairCoinProb := by
    rw [TauCeti.Probability.rademacherMeasure_eq, bernoulliMeasure_def,
      Measure.map_add _ _ hind_meas,
      Measure.map_smul _ hind_meas.aemeasurable,
      Measure.map_smul _ hind_meas.aemeasurable,
      Measure.map_dirac' hind_meas, Measure.map_dirac' hind_meas]
    have hneg : ind (-1) = 0 := ite_eq_right_iff.mpr fun h ↦ by norm_num at h
    have hpos : ind 1 = 1 := ite_eq_left_iff.mpr fun h ↦ by norm_num at h
    have hto1 : unitInterval.toNNReal fairCoinProb = (1 / 2 : ℝ≥0) := by
      ext; simp
    have hto2 : unitInterval.toNNReal (unitInterval.symm fairCoinProb) = (1 / 2 : ℝ≥0) := by
      rw [symm_fairCoinProb, hto1]
    rw [hneg, hpos, hto1, hto2, add_comm]
  have hX : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℕ) 0 fairCoinProb) P := fun i ↦
    (⟨hind_meas.aemeasurable, hber_map⟩ :
      HasLaw ind (bernoulliMeasure (1 : ℕ) 0 fairCoinProb)
        TauCeti.Probability.rademacherMeasure).comp (hε i)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindepX hX
  have hcent := hasLaw_centeredFairBinomial_of_hasLaw_binomial hsum
  have hae_coord : ∀ i : ι, ∀ᵐ ω ∂P, ε i ω = 2 * ((X i ω : ℕ) : ℝ) - 1 := fun i ↦ by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (hε i).map_eq] with ω hω
    rcases hω with h1 | hm1
    · simp only [X, ind, h1]
      norm_num
    · simp only [X, ind, hm1]
      norm_num
  have hae_sum : (fun ω ↦ ∑ i, ε i ω) =ᵐ[P]
      (fun ω ↦ 2 * ((∑ i, X i ω : ℕ) : ℝ) - (Fintype.card ι : ℝ)) := by
    have hae_all : ∀ᵐ ω ∂P, ∀ i : ι, ε i ω = 2 * ((X i ω : ℕ) : ℝ) - 1 :=
      ae_all_iff.mpr hae_coord
    filter_upwards [hae_all] with ω hω
    calc ∑ i, ε i ω
        = ∑ i, (2 * ((X i ω : ℕ) : ℝ) - 1) := Finset.sum_congr rfl fun i _ ↦ hω i
      _ = 2 * (∑ i, (X i ω : ℝ)) - ∑ _i : ι, (1 : ℝ) := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = 2 * ((∑ i, X i ω : ℕ) : ℝ) - (Fintype.card ι : ℝ) := by
            simp [Nat.cast_sum]
  exact hcent.congr hae_sum

/-- The law of a finite sum of independent Rademacher random variables is negation-invariant. -/
theorem iIndepFun.isNegInvariant_map_sum_rademacher {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {ε : ι → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) :
    (P.map (fun ω ↦ ∑ i, ε i ω)).IsNegInvariant := by
  rw [(iIndepFun.hasLaw_sum_rademacher hindep hε).map_eq]
  infer_instance

private lemma binomial_real_Ioi_eq_one_sub_cdf (r : ℕ) (s : unitInterval) (x : ℝ) :
    (binomial r s).real {j : ℕ | x < (j : ℝ)} = 1 - cdf Bin(ℝ, r, s) x := by
  have : IsProbabilityMeasure Bin(ℝ, r, s) :=
    ⟨by simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ]⟩
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf Bin(ℝ, r, s) x,
    map_measureReal_apply Measurable.of_discrete measurableSet_Ioi]
  rfl

/-- **Upper-tail monotonicity of the binomial law in trials and probability**: for all `n ≤ m`,
`p ≤ q` in `unitInterval`, and all real thresholds `c : ℝ`,
`Bin(n, p).real {j | c ≤ j} ≤ Bin(m, q).real {j | c ≤ j}`. -/
theorem binomial_real_ge_mono {n m : ℕ} (hnm : n ≤ m) {p q : unitInterval} (hpq : p ≤ q)
    (c : ℝ) :
    (binomial n p).real {j : ℕ | c ≤ (j : ℝ)} ≤
      (binomial m q).real {j : ℕ | c ≤ (j : ℝ)} := by
  let x₀ : ℝ := (⌈c⌉₊ : ℝ) - 1 / 2
  have hset : {j : ℕ | c ≤ (j : ℝ)} = {j : ℕ | x₀ < (j : ℝ)} := by
    ext j
    simp only [Set.mem_ofPred_eq, x₀]
    constructor
    · intro hj
      have hceilr : (⌈c⌉₊ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.ceil_le.mpr hj)
      linarith
    · intro hj
      by_cases hc : c ≤ 0
      · exact hc.trans (Nat.cast_nonneg j)
      · have hlt : ⌈c⌉₊ < j + 1 := by exact_mod_cast (by linarith : (⌈c⌉₊ : ℝ) < (j : ℝ) + 1)
        exact (Nat.le_ceil c).trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt))
  rw [hset, binomial_real_Ioi_eq_one_sub_cdf n p x₀, binomial_real_Ioi_eq_one_sub_cdf m q x₀]
  exact sub_le_sub_left (TauCeti.Probability.cdf_map_cast_binomial_le hnm hpq x₀) 1

/-- **Strict upper-tail monotonicity of the binomial law in trials and probability**: for all
`n ≤ m`, `p ≤ q` in `unitInterval`, and `c : ℝ`,
`Bin(n, p).real {j | c < j} ≤ Bin(m, q).real {j | c < j}`. -/
theorem binomial_real_gt_mono {n m : ℕ} (hnm : n ≤ m) {p q : unitInterval} (hpq : p ≤ q)
    (c : ℝ) :
    (binomial n p).real {j : ℕ | c < (j : ℝ)} ≤
      (binomial m q).real {j : ℕ | c < (j : ℝ)} := by
  rw [binomial_real_Ioi_eq_one_sub_cdf n p c, binomial_real_Ioi_eq_one_sub_cdf m q c]
  exact sub_le_sub_left (TauCeti.Probability.cdf_map_cast_binomial_le hnm hpq c) 1

/-! ### Exact moments and Paley–Zygmund central lower tail -/

/-- Every polynomial power `x ↦ x ^ m` is integrable under `centeredFairBinomial k`. -/
theorem integrable_pow_centeredFairBinomial (k m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m) (centeredFairBinomial k) := by
  refine Integrable.of_bound (measurable_id.pow_const m).aestronglyMeasurable
    ((k : ℝ) ^ m) ?_
  filter_upwards [ae_abs_le_of_centeredFairBinomial k] with x hx
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) hx m

/-- The identity is in `Lᵖ` under `centeredFairBinomial k` for all `p : ℝ≥0∞`. -/
theorem memLp_id_centeredFairBinomial (k : ℕ) (p : ℝ≥0∞) :
    MemLp (id : ℝ → ℝ) p (centeredFairBinomial k) := by
  refine MemLp.of_bound aestronglyMeasurable_id (k : ℝ) ?_
  filter_upwards [ae_abs_le_of_centeredFairBinomial k] with x hx
  simpa [Real.norm_eq_abs] using hx

private lemma integrable_add_pow_centered_prod (k m : ℕ) :
    Integrable (fun q : ℝ × ℝ ↦ (q.1 + q.2) ^ m)
      ((centeredFairBinomial k).prod TauCeti.Probability.rademacherMeasure) := by
  refine Integrable.of_bound ((measurable_fst.add measurable_snd).pow_const m).aestronglyMeasurable
    (((k : ℝ) + 1) ^ m) ?_
  have hrad : ∀ᵐ y ∂TauCeti.Probability.rademacherMeasure, |y| ≤ (1 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with y hy
    rcases hy with rfl | rfl <;> norm_num
  have hprod : ∀ᵐ q ∂((centeredFairBinomial k).prod TauCeti.Probability.rademacherMeasure),
      |q.1| ≤ (k : ℝ) ∧ |q.2| ≤ (1 : ℝ) := by
    have hm_prod : MeasurableSet {q : ℝ × ℝ | |q.1| ≤ (k : ℝ) ∧ |q.2| ≤ (1 : ℝ)} :=
      (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
    rw [Measure.ae_prod_iff_ae_ae hm_prod]
    filter_upwards [ae_abs_le_of_centeredFairBinomial k] with x hx
    filter_upwards [hrad] with y hy
    exact ⟨hx, hy⟩
  filter_upwards [hprod] with q hq
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ m
  exact (abs_add_le q.1 q.2).trans (add_le_add hq.1 hq.2)

private lemma integral_pow_centeredFairBinomial_succ (k m : ℕ) :
    ∫ z : ℝ, z ^ m ∂centeredFairBinomial (k + 1) =
      ∫ x : ℝ, ∫ y : ℝ, (x + y) ^ m ∂TauCeti.Probability.rademacherMeasure
        ∂centeredFairBinomial k := by
  rw [centeredFairBinomial_succ, Measure.conv]
  have hm1 : AEMeasurable (fun x : ℝ × ℝ ↦ x.1 + x.2)
      ((centeredFairBinomial k).prod TauCeti.Probability.rademacherMeasure) :=
    (measurable_fst.add measurable_snd).aemeasurable
  have hm2 : AEStronglyMeasurable (fun z : ℝ ↦ z ^ m)
      (Measure.map (fun x : ℝ × ℝ ↦ x.1 + x.2)
        ((centeredFairBinomial k).prod TauCeti.Probability.rademacherMeasure)) :=
    (measurable_id.pow_const m).aestronglyMeasurable
  rw [integral_map hm1 hm2]
  exact integral_prod _ (integrable_add_pow_centered_prod k m)

/-- The mean of `centeredFairBinomial k` is `0`. -/
@[simp]
theorem integral_id_centeredFairBinomial (k : ℕ) :
    ∫ x : ℝ, x ∂centeredFairBinomial k = 0 :=
  MeasureTheory.integral_eq_zero_of_odd fun _ ↦ rfl

/-- The second moment of `centeredFairBinomial k` is `k`. -/
@[simp]
theorem integral_sq_centeredFairBinomial (k : ℕ) :
    ∫ x : ℝ, x ^ 2 ∂centeredFairBinomial k = (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [integral_pow_centeredFairBinomial_succ k 2]
    have hinner : (fun x : ℝ ↦
        ∫ y : ℝ, (x + y) ^ 2 ∂TauCeti.Probability.rademacherMeasure) =
          fun x ↦ x ^ 2 + 1 := by
      funext x
      rw [TauCeti.Probability.integral_rademacherMeasure]
      simp only [smul_eq_mul]
      ring
    rw [hinner, integral_add (integrable_pow_centeredFairBinomial k 2) (integrable_const 1),
      integral_const, probReal_univ, one_smul, ih, Nat.cast_add, Nat.cast_one]

/-- The fourth moment of `centeredFairBinomial k` is `3 * k ^ 2 - 2 * k`. -/
theorem integral_pow_four_centeredFairBinomial (k : ℕ) :
    ∫ x : ℝ, x ^ 4 ∂centeredFairBinomial k = 3 * (k : ℝ) ^ 2 - 2 * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [integral_pow_centeredFairBinomial_succ k 4]
    have hinner : (fun x : ℝ ↦
        ∫ y : ℝ, (x + y) ^ 4 ∂TauCeti.Probability.rademacherMeasure) =
          fun x ↦ x ^ 4 + 6 * x ^ 2 + 1 := by
      funext x
      rw [TauCeti.Probability.integral_rademacherMeasure]
      simp only [smul_eq_mul]
      ring
    have hi4 := integrable_pow_centeredFairBinomial k 4
    have hi2 := (integrable_pow_centeredFairBinomial k 2).const_mul (6 : ℝ)
    rw [hinner,
      integral_add (f := fun x ↦ x ^ 4 + 6 * x ^ 2) (g := fun _ ↦ (1 : ℝ))
        (hi4.add hi2) (integrable_const (1 : ℝ)),
      integral_add (f := fun x ↦ x ^ 4) (g := fun x ↦ 6 * x ^ 2) hi4 hi2,
      integral_const_mul, ih, integral_sq_centeredFairBinomial,
      integral_const, probReal_univ, one_smul]
    push_cast
    ring

/-- **Paley–Zygmund central lower tail for `centeredFairBinomial k`**: for all `k ≥ 1`,
`0 ≤ θ ≤ 1`, and `0 ≤ t ≤ θ * √k`,
`(1 - θ ^ 2) ^ 2 / 3 ≤ (centeredFairBinomial k).real {x | t ≤ |x|}`. -/
theorem centeredFairBinomial_real_abs_ge_paleyZygmund {k : ℕ} (hk : 1 ≤ k) {θ t : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ θ * Real.sqrt k) :
    (1 - θ ^ 2) ^ 2 / 3 ≤ (centeredFairBinomial k).real {x : ℝ | t ≤ |x|} := by
  let Z : ℝ → ℝ := fun x ↦ x ^ 2
  have hZ_mem : MemLp Z 2 (centeredFairBinomial k) := by
    refine (memLp_two_iff_integrable_sq
      (measurable_id.pow_const 2).aestronglyMeasurable).mpr ?_
    simpa [Z, ← pow_mul] using integrable_pow_centeredFairBinomial k 4
  have hZ_nn : 0 ≤ᵐ[centeredFairBinomial k] Z := ae_of_all _ fun x ↦ sq_nonneg x
  have hZ_mean : ∫ x, Z x ∂centeredFairBinomial k = (k : ℝ) :=
    integral_sq_centeredFairBinomial k
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hZ_pos : 0 < ∫ x, Z x ∂centeredFairBinomial k := by rw [hZ_mean]; exact hkpos
  have hZ_sq : ∫ x, Z x ^ 2 ∂centeredFairBinomial k = 3 * (k : ℝ) ^ 2 - 2 * (k : ℝ) := by
    simpa [Z, ← pow_mul] using integral_pow_four_centeredFairBinomial k
  have hθ2_0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hθ2_1 : θ ^ 2 ≤ 1 := by nlinarith
  have hpz := paley_zygmund_ge hZ_mem hZ_nn hZ_pos hθ2_0 hθ2_1
  rw [hZ_mean, hZ_sq] at hpz
  have hden_pos : 0 < 3 * (k : ℝ) ^ 2 - 2 * (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith
  have hle_pz : (1 - θ ^ 2) ^ 2 / 3 ≤
      (1 - θ ^ 2) ^ 2 * (k : ℝ) ^ 2 / (3 * (k : ℝ) ^ 2 - 2 * (k : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    nlinarith [sq_nonneg (1 - θ ^ 2)]
  have hsub : {x : ℝ | θ ^ 2 * (k : ℝ) ≤ Z x} ⊆ {x : ℝ | t ≤ |x|} := by
    intro x hx
    change θ ^ 2 * (k : ℝ) ≤ x ^ 2 at hx
    have htsq : t ^ 2 ≤ x ^ 2 := by
      have h1 : t ^ 2 ≤ (θ * Real.sqrt k) ^ 2 := pow_le_pow_left₀ ht0 ht 2
      have h2 : (θ * Real.sqrt k) ^ 2 = θ ^ 2 * (k : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hkpos.le]
      linarith
    have htabs := sq_le_sq.mp htsq
    rwa [abs_of_nonneg ht0] at htabs
  have hmono := measureReal_mono hsub (measure_ne_top (centeredFairBinomial k) _)
  exact hle_pz.trans (hpz.trans hmono)

private lemma half_mul_centered_lower_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {k : ℕ} (hY : HasLaw Y (centeredFairBinomial k) P) {t c : ℝ} (s : ℝ)
    (hc : c ≤ (centeredFairBinomial k).real {x : ℝ | t ≤ |x|}) :
    (1 / 2 : ℝ) * c ≤ P.real {ω | t ≤ |Y ω + s|} := by
  have hprob : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hsymm : (P.map Y).IsNegInvariant := by rw [hY.map_eq]; infer_instance
  have hkr := measureReal_abs_ge_le_two_mul_abs_add hY.aemeasurable hsymm t s
  have hlaw : P.real {ω | t ≤ |Y ω|} = (centeredFairBinomial k).real {x : ℝ | t ≤ |x|} :=
    hY.measureReal_eq (measurableSet_le measurable_const continuous_abs.measurable)
  linarith

/-- **Shifted Paley–Zygmund lower tail**: for any random variable `Y` with law
`centeredFairBinomial k` (`1 ≤ k`), any shift `s : ℝ`, `0 ≤ θ ≤ 1`, and `0 ≤ t ≤ θ * √k`,
`(1 - θ ^ 2) ^ 2 / 6 ≤ P.real {ω | t ≤ |Y ω + s|}`. -/
theorem measureReal_abs_add_ge_paleyZygmund_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {k : ℕ} (hY : HasLaw Y (centeredFairBinomial k) P)
    (hk : 1 ≤ k) {θ t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht0 : 0 ≤ t)
    (ht : t ≤ θ * Real.sqrt k) (s : ℝ) :
    (1 - θ ^ 2) ^ 2 / 6 ≤ P.real {ω | t ≤ |Y ω + s|} := by
  have h := half_mul_centered_lower_of_hasLaw hY s
    (centeredFairBinomial_real_abs_ge_paleyZygmund hk hθ0 hθ1 ht0 ht)
  linarith

/-- Explicit constant specialization of the shifted Paley–Zygmund bound at `θ = 1 / 2`: for any
`Y` with law `centeredFairBinomial k` (`1 ≤ k`), `0 ≤ t ≤ √k / 2`, and `s : ℝ`,
`3 / 32 ≤ P.real {ω | t ≤ |Y ω + s|}`. -/
theorem measureReal_abs_add_ge_three_div_thirtytwo_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {k : ℕ} (hY : HasLaw Y (centeredFairBinomial k) P)
    (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.sqrt k / 2) (s : ℝ) :
    (3 / 32 : ℝ) ≤ P.real {ω | t ≤ |Y ω + s|} := by
  have h := measureReal_abs_add_ge_paleyZygmund_of_hasLaw hY hk
    (θ := 1 / 2) (by norm_num) (by norm_num) ht0 (by linarith) s
  norm_num at h
  exact h

/-! ### Median, Zhang–Zhou moderate tail, saturated tail, and unified subgaussian lower tail -/

/-- **Median lower bound for `Bin(k, 1 / 2)`**: for all `k : ℕ`,
`1 / 2 ≤ Bin(k, fairCoinProb).real {j | k ≤ 2 * j}`. -/
theorem half_le_binomial_real_fairCoinProb_ge_half (k : ℕ) :
    (1 / 2 : ℝ) ≤ (binomial k fairCoinProb).real {j : ℕ | (k : ℝ) ≤ 2 * (j : ℝ)} := by
  have hsymm : (binomial k fairCoinProb).real {j : ℕ | (k : ℝ) ≤ 2 * (j : ℝ)} =
      (binomial k fairCoinProb).real {j : ℕ | (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ)} := by
    conv_lhs => rw [← symm_fairCoinProb, ← TauCeti.Probability.map_sub_binomial]
    rw [map_measureReal_apply Measurable.of_discrete .of_discrete]
    rfl
  have hae : ∀ᵐ j ∂binomial k fairCoinProb,
      j ∈ {j : ℕ | (k : ℝ) ≤ 2 * (j : ℝ)} ∪
        {j : ℕ | (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ)} := by
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial k fairCoinProb))] with j hj
    have hj' : j ≤ k := hj
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rw [Nat.cast_sub hj']
    rcases le_total (k : ℝ) (2 * (j : ℝ)) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have h1 : (1 : ℝ) ≤ (binomial k fairCoinProb).real
      ({j : ℕ | (k : ℝ) ≤ 2 * (j : ℝ)} ∪
        {j : ℕ | (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ)}) := by
    have huniv : ({j : ℕ | (k : ℝ) ≤ 2 * (j : ℝ)} ∪
        {j : ℕ | (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ)}) =ᵐ[binomial k fairCoinProb]
        (Set.univ : Set ℕ) := by
      filter_upwards [hae] with j hj
      simp [hj]
    rw [measureReal_congr huniv, probReal_univ]
  have hadd := measureReal_union_le (μ := binomial k fairCoinProb)
    {j : ℕ | (k : ℝ) ≤ 2 * (j : ℝ)} {j : ℕ | (k : ℝ) ≤ 2 * ((k - j : ℕ) : ℝ)}
  linarith

/-- Exact identification of upper-tail events for `centeredFairBinomial k` with upper-tail
events of `Bin(k, 1 / 2)`. -/
theorem centeredFairBinomial_real_ge_eq_binomial (k : ℕ) (t : ℝ) :
    (centeredFairBinomial k).real {x : ℝ | t ≤ x} =
      (binomial k fairCoinProb).real {j : ℕ | (k : ℝ) + t ≤ 2 * (j : ℝ)} := by
  have hm : MeasurableSet {x : ℝ | t ≤ x} := measurableSet_Ici
  rw [centeredFairBinomial_def, map_measureReal_apply Measurable.of_discrete hm]
  have hset : (fun j : ℕ ↦ 2 * (j : ℝ) - (k : ℝ)) ⁻¹' {x : ℝ | t ≤ x} =
      {j : ℕ | (k : ℝ) + t ≤ 2 * (j : ℝ)} := by
    ext j; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  change (binomial k fairCoinProb).real
      ((fun j : ℕ ↦ 2 * (j : ℝ) - (k : ℝ)) ⁻¹' {x : ℝ | t ≤ x}) = _
  rw [hset]

/-- **Median lower bound for `centeredFairBinomial k`**: `1 / 2 ≤ P(X ≥ 0)`. -/
theorem half_le_centeredFairBinomial_real_nonneg (k : ℕ) :
    (1 / 2 : ℝ) ≤ (centeredFairBinomial k).real {x : ℝ | 0 ≤ x} := by
  rw [centeredFairBinomial_real_ge_eq_binomial]
  simpa using half_le_binomial_real_fairCoinProb_ge_half k

private lemma centeredFairBinomial_real_ge_zhangZhou_one {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ ((1 : ℕ) : ℝ) / 2) :
    Real.exp (-264) * Real.exp (-20 * t ^ 2 / ((1 : ℕ) : ℝ)) ≤
      (binomial 1 fairCoinProb).real {j : ℕ | ((1 : ℕ) : ℝ) + t ≤ 2 * (j : ℝ)} := by
  have hset : {j : ℕ | ((1 : ℕ) : ℝ) + t ≤ 2 * (j : ℝ)} = {j : ℕ | (1 : ℕ) ≤ j} := by
    ext j
    simp only [Set.mem_ofPred_eq, Nat.cast_one]
    constructor
    · intro hj
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0; norm_num at hj; linarith
    · intro hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
      linarith
  have hmed := half_le_binomial_real_fairCoinProb_ge_half 1
  have hset1 : {j : ℕ | ((1 : ℕ) : ℝ) ≤ 2 * (j : ℝ)} = {j : ℕ | (1 : ℕ) ≤ j} := by
    ext j
    simp only [Set.mem_ofPred_eq, Nat.cast_one]
    constructor
    · intro hj
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0; norm_num at hj
    · intro hj; have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj; linarith
  rw [hset1] at hmed
  have hexp1 : Real.exp (-264 : ℝ) ≤ 1 / 2 := by
    have hgt2 : (2 : ℝ) < Real.exp (1 : ℝ) := by linarith [Real.exp_one_gt_d9]
    have hm1 : Real.exp (-1 : ℝ) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hgt2
    have hmono : Real.exp (-264 : ℝ) ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hexp2 : Real.exp (-20 * t ^ 2 / ((1 : ℕ) : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff, Nat.cast_one, div_one]
    nlinarith [sq_nonneg t]
  have hmul := mul_le_mul hexp1 hexp2 (Real.exp_pos _).le (by norm_num)
  rw [hset]
  nlinarith

private lemma centeredFairBinomial_real_ge_zhangZhou_ge_two {k : ℕ} (hk2 : 2 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (k : ℝ) / 2) :
    Real.exp (-264) * Real.exp (-20 * t ^ 2 / (k : ℝ)) ≤
      (binomial k fairCoinProb).real {j : ℕ | (k : ℝ) + t ≤ 2 * (j : ℝ)} := by
  have hk : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- Step 1: apply Zhang–Zhou at `β = 2` and `ε = t / (2 * k)`.
  let ε : ℝ := t / (2 * (k : ℝ))
  have hε0 : 0 ≤ ε := div_nonneg ht0 (by positivity)
  have hεβ : ε ≤ (1 - (fairCoinProb : ℝ)) / 2 := by
    rw [coe_fairCoinProb]
    dsimp only [ε]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hεn : 1 / (k : ℝ) ≤ ε + (fairCoinProb : ℝ) := by
    rw [coe_fairCoinProb]
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
    have h1k : 1 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hkpos (by norm_num)]; linarith
    linarith
  have hp0 : 0 < (fairCoinProb : ℝ) := by rw [coe_fairCoinProb]; norm_num
  have hp1 : (fairCoinProb : ℝ) < 1 := by rw [coe_fairCoinProb]; norm_num
  have hzz := binomial_real_ge_zhangZhou_of_const k fairCoinProb (β := 2) (ε := ε)
    hk hp0 hp1 (by norm_num) hε0 hεβ hεn
  have hset : {j : ℕ | (k : ℝ) * (ε + (fairCoinProb : ℝ)) ≤ (j : ℝ)} =
      {j : ℕ | (k : ℝ) + t ≤ 2 * (j : ℝ)} := by
    ext j
    simp only [Set.mem_ofPred_eq, ε, coe_fairCoinProb]
    have halg : (k : ℝ) * (t / (2 * (k : ℝ)) + 1 / 2) = ((k : ℝ) + t) / 2 := by
      field_simp [hkpos.ne']; ring
    rw [halg, div_le_iff₀ (by norm_num)]
    constructor <;> intro h <;> linarith
  rw [hset] at hzz
  -- Step 2: upper-bound the binary KL divergence by `t ^ 2 / k ^ 2`.
  have hu_mem : ε + (fairCoinProb : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [coe_fairCoinProb]
    constructor
    · linarith
    · have hle : ε ≤ 1 / 4 := by
        dsimp only [ε]; rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  have hv_mem : (fairCoinProb : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [coe_fairCoinProb]; constructor <;> norm_num
  have hkl := InformationTheory.binaryKLDiv_le_sq_div_of_mem_Ioo hu_mem hv_mem
  have hkl_simp : (ε + (fairCoinProb : ℝ) - (fairCoinProb : ℝ)) ^ 2 /
      ((fairCoinProb : ℝ) * (1 - (fairCoinProb : ℝ))) = t ^ 2 / (k : ℝ) ^ 2 := by
    rw [coe_fairCoinProb]
    dsimp only [ε]
    field_simp [hkpos.ne']
    ring
  rw [hkl_simp] at hkl
  have hlow : zhangZhouLowerFactor 2 = Real.exp (-264) := by
    rw [zhangZhouLowerFactor_def]; norm_num
  have hrate : zhangZhouRateFactor 2 = 20 := by
    rw [zhangZhouRateFactor_def]; norm_num
  rw [hlow, hrate] at hzz
  have hexp_le : Real.exp (-20 * t ^ 2 / (k : ℝ)) ≤
      Real.exp (-20 * (k : ℝ) * InformationTheory.binaryKLDiv (ε + (fairCoinProb : ℝ))
        (fairCoinProb : ℝ)) := by
    rw [Real.exp_le_exp]
    have hmul_kl : (20 : ℝ) * (k : ℝ) *
        InformationTheory.binaryKLDiv (ε + (fairCoinProb : ℝ)) (fairCoinProb : ℝ) ≤
        20 * (k : ℝ) * (t ^ 2 / (k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hkl (by positivity)
    have halg : 20 * (k : ℝ) * (t ^ 2 / (k : ℝ) ^ 2) = 20 * t ^ 2 / (k : ℝ) := by
      field_simp [hkpos.ne']
    have hneg1 : -20 * t ^ 2 / (k : ℝ) = -(20 * t ^ 2 / (k : ℝ)) := by ring
    have hneg2 : -20 * (k : ℝ) *
        InformationTheory.binaryKLDiv (ε + (fairCoinProb : ℝ)) (fairCoinProb : ℝ) =
        -(20 * (k : ℝ) *
          InformationTheory.binaryKLDiv (ε + (fairCoinProb : ℝ)) (fairCoinProb : ℝ)) := by ring
    rw [hneg1, hneg2]
    linarith
  exact (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le).trans hzz

/-- **Moderate-deviation Zhang–Zhou lower tail for `centeredFairBinomial k`**: for all `k ≥ 1`
and `0 ≤ t ≤ k / 2`,
`exp (-264) * exp (-20 * t ^ 2 / k) ≤ (centeredFairBinomial k).real {x | t ≤ x}`. -/
theorem centeredFairBinomial_real_ge_zhangZhou {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (k : ℝ) / 2) :
    Real.exp (-264) * Real.exp (-20 * t ^ 2 / (k : ℝ)) ≤
      (centeredFairBinomial k).real {x : ℝ | t ≤ x} := by
  rw [centeredFairBinomial_real_ge_eq_binomial]
  by_cases hk1 : k = 1
  · subst hk1
    exact centeredFairBinomial_real_ge_zhangZhou_one ht0 ht
  · exact centeredFairBinomial_real_ge_zhangZhou_ge_two (by omega) ht0 ht

/-- The singleton mass of the all-success outcome `k` under `Bin(k, 1 / 2)` is `(1 / 2) ^ k`. -/
theorem binomial_real_fairCoinProb_singleton_self (k : ℕ) :
    (binomial k fairCoinProb).real {k} = (1 / 2 : ℝ) ^ k := by
  rw [binomial_real_self, coe_fairCoinProb]

/-- **Saturated all-equal lower tail for `centeredFairBinomial k`**: for every `t ≤ k`,
`(1 / 2) ^ k ≤ (centeredFairBinomial k).real {x | t ≤ x}`. -/
theorem half_pow_le_centeredFairBinomial_real_ge {k : ℕ} {t : ℝ} (ht : t ≤ (k : ℝ)) :
    (1 / 2 : ℝ) ^ k ≤ (centeredFairBinomial k).real {x : ℝ | t ≤ x} := by
  rw [centeredFairBinomial_real_ge_eq_binomial, ← binomial_real_fairCoinProb_singleton_self k]
  refine measureReal_mono (fun j hj ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_singleton_iff] at hj
  subst hj
  simp only [Set.mem_ofPred_eq]
  linarith

/-- Outside the support `[-k, k]`, the tail of `centeredFairBinomial k` vanishes identically. -/
theorem centeredFairBinomial_real_abs_ge_eq_zero_of_gt (k : ℕ) {t : ℝ} (ht : (k : ℝ) < t) :
    (centeredFairBinomial k).real {x : ℝ | t ≤ |x|} = 0 := by
  rw [measureReal_def]
  have hzero : centeredFairBinomial k {x : ℝ | t ≤ |x|} = 0 := by
    have hae : ∀ᵐ x ∂centeredFairBinomial k, ¬(t ≤ |x|) := by
      filter_upwards [ae_abs_le_of_centeredFairBinomial k] with x hx
      exact not_le.mpr (hx.trans_lt ht)
    rw [ae_iff] at hae
    simpa using hae
  simp [hzero]

/-- **Unified one-sided subgaussian lower tail across `[0, k]`**: for all `k ≥ 1` and `0 ≤ t ≤ k`,
`exp (-264) * exp (-20 * t ^ 2 / k) ≤ (centeredFairBinomial k).real {x | t ≤ x}`. -/
theorem centeredFairBinomial_real_ge_subgaussian_lower {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (k : ℝ)) :
    Real.exp (-264) * Real.exp (-20 * t ^ 2 / (k : ℝ)) ≤
      (centeredFairBinomial k).real {x : ℝ | t ≤ x} := by
  rcases le_or_gt t ((k : ℝ) / 2) with hmid | htop
  · exact centeredFairBinomial_real_ge_zhangZhou hk ht0 hmid
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlog2 : Real.log 2 ≤ 1 := by
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      exact (Real.log_le_log (by norm_num) hexp1).trans_eq (Real.log_exp 1)
    have hquad : (k : ℝ) ≤ 20 * t ^ 2 / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]
      nlinarith
    have hexp_bound : Real.exp (-20 * t ^ 2 / (k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
      have hpow : (1 / 2 : ℝ) ^ k = Real.exp (-(Real.log 2 * (k : ℝ))) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
          ← Real.exp_neg]
      rw [hpow, Real.exp_le_exp]
      have hlogk : Real.log 2 * (k : ℝ) ≤ (k : ℝ) :=
        mul_le_of_le_one_left hkpos.le hlog2
      have hneg : -20 * t ^ 2 / (k : ℝ) = -(20 * t ^ 2 / (k : ℝ)) := by ring
      rw [hneg]
      linarith
    have hpre : Real.exp (-264 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hmul : Real.exp (-264 : ℝ) * Real.exp (-20 * t ^ 2 / (k : ℝ)) ≤ (1 / 2 : ℝ) ^ k :=
      calc Real.exp (-264 : ℝ) * Real.exp (-20 * t ^ 2 / (k : ℝ))
          ≤ 1 * (1 / 2 : ℝ) ^ k :=
            mul_le_mul hpre hexp_bound (Real.exp_pos _).le (by positivity)
        _ = (1 / 2 : ℝ) ^ k := one_mul _
    exact hmul.trans (half_pow_le_centeredFairBinomial_real_ge ht)

/-- **Unified two-sided subgaussian lower tail across `[0, k]`**: for all `k ≥ 1` and `0 ≤ t ≤ k`,
`exp (-264) * exp (-20 * t ^ 2 / k) ≤ (centeredFairBinomial k).real {x | t ≤ |x|}`. -/
theorem centeredFairBinomial_real_abs_ge_subgaussian_lower {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ (k : ℝ)) :
    Real.exp (-264) * Real.exp (-20 * t ^ 2 / (k : ℝ)) ≤
      (centeredFairBinomial k).real {x : ℝ | t ≤ |x|} :=
  (centeredFairBinomial_real_ge_subgaussian_lower hk ht0 ht).trans
    (measureReal_mono (fun x (hx : t ≤ x) ↦ (le_trans hx (le_abs_self x) : t ≤ |x|))
      (measure_ne_top (centeredFairBinomial k) _))

/-- **Unified shifted subgaussian lower tail across `[0, k]`**: for any random variable `Y` with
law `centeredFairBinomial k` (`1 ≤ k`), any shift `s : ℝ`, and any `0 ≤ t ≤ k`,
`(1 / 2) * exp (-264) * exp (-20 * t ^ 2 / k) ≤ P.real {ω | t ≤ |Y ω + s|}`. -/
theorem measureReal_abs_add_ge_subgaussian_lower_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {k : ℕ} (hY : HasLaw Y (centeredFairBinomial k) P)
    (hk : 1 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (k : ℝ)) (s : ℝ) :
    (1 / 2 : ℝ) * Real.exp (-264) * Real.exp (-20 * t ^ 2 / (k : ℝ)) ≤
      P.real {ω | t ≤ |Y ω + s|} := by
  rw [mul_assoc]
  exact half_mul_centered_lower_of_hasLaw hY s
    (centeredFairBinomial_real_abs_ge_subgaussian_lower hk ht0 ht)

/-- **Shifted saturated all-equal lower tail**: for any random variable `Y` with law
`centeredFairBinomial k`, any `t ≤ k`, and any shift `s : ℝ`,
`(1 / 2) ^ (k + 1) ≤ P.real {ω | t ≤ |Y ω + s|}`. -/
theorem measureReal_abs_add_ge_half_pow_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {k : ℕ} (hY : HasLaw Y (centeredFairBinomial k) P)
    {t : ℝ} (ht : t ≤ (k : ℝ)) (s : ℝ) :
    (1 / 2 : ℝ) ^ (k + 1) ≤ P.real {ω | t ≤ |Y ω + s|} := by
  rw [pow_succ']
  exact half_mul_centered_lower_of_hasLaw hY s <|
    (half_pow_le_centeredFairBinomial_real_ge ht).trans
      (measureReal_mono (fun x (hx : t ≤ x) ↦ (le_trans hx (le_abs_self x) : t ≤ |x|))
        (measure_ne_top (centeredFairBinomial k) _))

/-- **Biased binomial subgaussian lower tail for `p ≥ 1 / 2`**: stochastic monotonicity extends the
fair-coin lower tail across `[0, k]` to every `p ≥ 1 / 2` in `unitInterval`. -/
theorem binomial_real_ge_subgaussian_lower_of_half_le {k : ℕ} (hk : 1 ≤ k)
    {p : unitInterval} (hp : fairCoinProb ≤ p) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (k : ℝ)) :
    Real.exp (-264) * Real.exp (-20 * t ^ 2 / (k : ℝ)) ≤
      (binomial k p).real {j : ℕ | (k : ℝ) + t ≤ 2 * (j : ℝ)} := by
  have hfair := centeredFairBinomial_real_ge_subgaussian_lower hk ht0 ht
  rw [centeredFairBinomial_real_ge_eq_binomial] at hfair
  have hset (q : unitInterval) : {j : ℕ | (k : ℝ) + t ≤ 2 * (j : ℝ)} =
      {j : ℕ | ((k : ℝ) + t) / 2 ≤ (j : ℝ)} := by
    ext j; simp only [Set.mem_ofPred_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith
  rw [hset fairCoinProb] at hfair
  rw [hset p]
  exact hfair.trans (binomial_real_ge_mono le_rfl hp (((k : ℝ) + t) / 2))

/-- **Shifted subgaussian lower tail for sums of independent Rademacher variables**:
for any finite family of independent Rademacher variables `(ε i)`, `1 ≤ Fintype.card ι`,
`0 ≤ t ≤ Fintype.card ι`, and any shift `s : ℝ`,
`(1 / 2) * exp (-264) * exp (-20 * t ^ 2 / Fintype.card ι) ≤ P.real {ω | t ≤ |∑ i, ε i ω + s|}`.
-/
theorem iIndepFun.measureReal_abs_sum_rademacher_add_ge_subgaussian_lower
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {ε : ι → Ω → ℝ}
    (hindep : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hcard : 1 ≤ Fintype.card ι) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ (Fintype.card ι : ℝ))
    (s : ℝ) :
    (1 / 2 : ℝ) * Real.exp (-264) * Real.exp (-20 * t ^ 2 / (Fintype.card ι : ℝ)) ≤
      P.real {ω | t ≤ |∑ i, ε i ω + s|} :=
  measureReal_abs_add_ge_subgaussian_lower_of_hasLaw
    (iIndepFun.hasLaw_sum_rademacher hindep hε) hcard ht0 ht s

/-- **Shifted Paley–Zygmund central lower tail for sums of independent Rademacher variables**:
for `1 ≤ Fintype.card ι`, `0 ≤ θ ≤ 1`, `0 ≤ t ≤ θ * √(Fintype.card ι)`, and any shift `s : ℝ`,
`(1 - θ ^ 2) ^ 2 / 6 ≤ P.real {ω | t ≤ |∑ i, ε i ω + s|}`. -/
theorem iIndepFun.measureReal_abs_sum_rademacher_add_ge_paleyZygmund
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {ε : ι → Ω → ℝ}
    (hindep : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P)
    (hcard : 1 ≤ Fintype.card ι) {θ t : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ht0 : 0 ≤ t)
    (ht : t ≤ θ * Real.sqrt (Fintype.card ι)) (s : ℝ) :
    (1 - θ ^ 2) ^ 2 / 6 ≤ P.real {ω | t ≤ |∑ i, ε i ω + s|} :=
  measureReal_abs_add_ge_paleyZygmund_of_hasLaw
    (iIndepFun.hasLaw_sum_rademacher hindep hε) hcard hθ0 hθ1 ht0 ht s

/-- **Existential uniform subgaussian lower tail for shifted Rademacher sums**:
there exist universal constants `c > 0` and `C > 0` such that for every finite nonempty index
type `ι`, independent Rademacher family `(ε i)`, shift `s : ℝ`, and threshold `0 ≤ t ≤ card ι`,
`c * exp (-C * t ^ 2 / card ι) ≤ P.real {ω | t ≤ |∑ i, ε i ω + s|}`. -/
theorem exists_subgaussian_lower_tail_shifted_rademacher_sum :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω} {ε : ι → Ω → ℝ},
        iIndepFun ε P →
        (∀ i, HasLaw (ε i) TauCeti.Probability.rademacherMeasure P) →
        1 ≤ Fintype.card ι →
        ∀ {t : ℝ}, 0 ≤ t → t ≤ (Fintype.card ι : ℝ) → ∀ (s : ℝ),
          c * Real.exp (-C * t ^ 2 / (Fintype.card ι : ℝ)) ≤
            P.real {ω | t ≤ |∑ i, ε i ω + s|} :=
  ⟨(1 / 2 : ℝ) * Real.exp (-264), 20, by positivity, by norm_num,
    fun {_ _} _ _ _ _ hindep hε hcard _ ht0 ht s ↦
      iIndepFun.measureReal_abs_sum_rademacher_add_ge_subgaussian_lower
        hindep hε hcard ht0 ht s⟩

/-! ### Boundary identities and sharpness examples -/

/-- At zero trials `n = 0`, `Bin(0, p)` gives probability `1` for thresholds `t ≤ 0` and `0` for
`0 < t`. -/
theorem binomial_real_zero_trials_ge (p : unitInterval) (t : ℝ) :
    (binomial 0 p).real {j : ℕ | t ≤ (j : ℝ)} = if t ≤ 0 then 1 else 0 := by
  rw [binomial_zero, measureReal_def, Measure.dirac_apply' _ .of_discrete]
  by_cases ht : t ≤ 0
  · simp [ht]
  · simp [ht]

/-- Any shifted random variable exceeds every nonpositive threshold in absolute value with
probability `1`. -/
theorem centeredFairBinomial_real_abs_add_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y : Ω → ℝ) {t : ℝ} (ht : t ≤ 0) (s : ℝ) :
    P.real {ω | t ≤ |Y ω + s|} = 1 := by
  have huniv : {ω : Ω | t ≤ |Y ω + s|} = Set.univ := by
    ext ω; simp [ht.trans (abs_nonneg _)]
  rw [huniv, probReal_univ]

private lemma centeredFairBinomial_real_singleton_of_eq (k j₀ : ℕ) {m : ℝ}
    (hm : 2 * (j₀ : ℝ) - (k : ℝ) = m) :
    (centeredFairBinomial k).real {m} =
      (k.choose j₀ : ℝ) * (1 / 2 : ℝ) ^ j₀ * (1 - 1 / 2 : ℝ) ^ (k - j₀) := by
  have hwt : (centeredFairBinomial k).real {m} =
      (binomial k fairCoinProb).real {j : ℕ | 2 * (j : ℝ) - (k : ℝ) = m} := by
    rw [centeredFairBinomial_def,
      map_measureReal_apply Measurable.of_discrete (measurableSet_singleton m)]
    rfl
  have hset : {j : ℕ | 2 * (j : ℝ) - (k : ℝ) = m} = {j₀} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      have hjr : (j : ℝ) = (j₀ : ℝ) := by linarith
      exact_mod_cast hjr
    · intro h
      subst h
      exact hm
  rw [hwt, hset, binomial_real_singleton, coe_fairCoinProb]

/-- Exact singleton masses of `centeredFairBinomial 2`: `{-2, 0, 2}` carry masses
`1 / 4`, `1 / 2`, `1 / 4`. -/
theorem centeredFairBinomial_two_weights :
    (centeredFairBinomial 2).real {(-2 : ℝ)} = 1 / 4 ∧
      (centeredFairBinomial 2).real {(0 : ℝ)} = 1 / 2 ∧
      (centeredFairBinomial 2).real {(2 : ℝ)} = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [centeredFairBinomial_real_singleton_of_eq 2 0 (by norm_num)]; norm_num
  · rw [centeredFairBinomial_real_singleton_of_eq 2 1 (by norm_num)]; norm_num
  · rw [centeredFairBinomial_real_singleton_of_eq 2 2 (by norm_num)]; norm_num

/-- Exact singleton masses of `centeredFairBinomial 3`: `{-3, -1, 1, 3}` carry masses
`1 / 8`, `3 / 8`, `3 / 8`, `1 / 8`. -/
theorem centeredFairBinomial_three_weights :
    (centeredFairBinomial 3).real {(-3 : ℝ)} = 1 / 8 ∧
      (centeredFairBinomial 3).real {(-1 : ℝ)} = 3 / 8 ∧
      (centeredFairBinomial 3).real {(1 : ℝ)} = 3 / 8 ∧
      (centeredFairBinomial 3).real {(3 : ℝ)} = 1 / 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [centeredFairBinomial_real_singleton_of_eq 3 0 (by norm_num)]; norm_num
  · rw [centeredFairBinomial_real_singleton_of_eq 3 1 (by norm_num)]; norm_num
  · rw [centeredFairBinomial_real_singleton_of_eq 3 2 (by norm_num)]; norm_num
  · rw [centeredFairBinomial_real_singleton_of_eq 3 3 (by norm_num)]; norm_num

-- Sharpness of the Kunsch–Rudolf factor `1 / 2` on `rademacherMeasure` at `t = 1`, `s = 1`.
example :
    TauCeti.Probability.rademacherMeasure.real {x : ℝ | 1 ≤ |x|} = 1 ∧
      TauCeti.Probability.rademacherMeasure.real {x : ℝ | 1 ≤ |x + 1|} = 1 / 2 ∧
      TauCeti.Probability.rademacherMeasure.real {x : ℝ | 1 ≤ |x|} =
        2 * TauCeti.Probability.rademacherMeasure.real {x : ℝ | 1 ≤ |x + 1|} := by
  have hae : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, x = 1 ∨ x = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have h1 : TauCeti.Probability.rademacherMeasure.real {x : ℝ | 1 ≤ |x|} = 1 := by
    have huniv : {x : ℝ | 1 ≤ |x|} =ᵐ[TauCeti.Probability.rademacherMeasure] Set.univ := by
      filter_upwards [hae] with x hx
      rcases hx with rfl | rfl <;> norm_num
    rw [measureReal_congr huniv, probReal_univ]
  have h2 : TauCeti.Probability.rademacherMeasure.real {x : ℝ | 1 ≤ |x + 1|} = 1 / 2 := by
    have heq : {x : ℝ | 1 ≤ |x + 1|} =ᵐ[TauCeti.Probability.rademacherMeasure] {1} := by
      filter_upwards [hae] with x hx
      rcases hx with rfl | rfl <;> norm_num
    rw [measureReal_congr heq, measureReal_def, TauCeti.Probability.rademacherMeasure_singleton]
    simp
  refine ⟨h1, h2, by linarith⟩

-- Sharpness for `centeredFairBinomial 2`: equality in Kunsch–Rudolf at `t = 2, s = 1` and
-- support threshold separation at `t = 3` (`s = 0` vs `s = 1`).
example :
    (centeredFairBinomial 2).real {x : ℝ | 2 ≤ |x|} = 1 / 2 ∧
      (centeredFairBinomial 2).real {x : ℝ | 2 ≤ |x + 1|} = 1 / 4 ∧
      (centeredFairBinomial 2).real {x : ℝ | 2 ≤ |x|} =
        2 * (centeredFairBinomial 2).real {x : ℝ | 2 ≤ |x + 1|} ∧
      (centeredFairBinomial 2).real {x : ℝ | 3 ≤ |x|} = 0 ∧
      (centeredFairBinomial 2).real {x : ℝ | 3 ≤ |x + 1|} = 1 / 4 := by
  obtain ⟨hm2, _, hp2⟩ := centeredFairBinomial_two_weights
  have hae : ∀ᵐ x ∂centeredFairBinomial 2, x = -2 ∨ x = 0 ∨ x = 2 := by
    have hm : MeasurableSet {x : ℝ | x = -2 ∨ x = 0 ∨ x = 2} := by
      rw [show {x : ℝ | x = -2 ∨ x = 0 ∨ x = 2} = ({-2} : Set ℝ) ∪ ({0} ∪ {2}) by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]]
      exact (measurableSet_singleton (-2 : ℝ)).union
        ((measurableSet_singleton 0).union (measurableSet_singleton 2))
    rw [centeredFairBinomial_def, ae_map_iff Measurable.of_discrete.aemeasurable hm]
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := binomial 2 fairCoinProb))]
      with j hj
    have hj' : j ≤ 2 := hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> norm_num
  have hge2 : (centeredFairBinomial 2).real {x : ℝ | 2 ≤ |x|} = 1 / 2 := by
    have heq : {x : ℝ | 2 ≤ |x|} =ᵐ[centeredFairBinomial 2] ({-2, 2} : Set ℝ) := by
      filter_upwards [hae] with x hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    rw [measureReal_congr heq, show ({-2, 2} : Set ℝ) = {-2} ∪ {2} by ext x; simp [or_comm],
      measureReal_union (by norm_num) (measurableSet_singleton 2), hm2, hp2]
    norm_num
  have hge2_s : (centeredFairBinomial 2).real {x : ℝ | 2 ≤ |x + 1|} = 1 / 4 := by
    have heq : {x : ℝ | 2 ≤ |x + 1|} =ᵐ[centeredFairBinomial 2] ({2} : Set ℝ) := by
      filter_upwards [hae] with x hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    rw [measureReal_congr heq, hp2]
  have hge3 : (centeredFairBinomial 2).real {x : ℝ | 3 ≤ |x|} = 0 :=
    centeredFairBinomial_real_abs_ge_eq_zero_of_gt 2 (by norm_num)
  have hge3_s : (centeredFairBinomial 2).real {x : ℝ | 3 ≤ |x + 1|} = 1 / 4 := by
    have heq : {x : ℝ | 3 ≤ |x + 1|} =ᵐ[centeredFairBinomial 2] ({2} : Set ℝ) := by
      filter_upwards [hae] with x hx
      rcases hx with rfl | rfl | rfl <;> norm_num
    rw [measureReal_congr heq, hp2]
  exact ⟨hge2, hge2_s, by linarith, hge3, hge3_s⟩

end PaperLib.ProbabilityTheory
