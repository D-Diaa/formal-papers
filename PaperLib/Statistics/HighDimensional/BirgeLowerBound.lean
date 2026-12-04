/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.ProductMeasure
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.HighDimensional.MinimaxRisk

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Birgé's Multi-Hypothesis Testing and Minimax Risk Lower Bounds

This module formalizes Lucien Birgé's sharp Kullback–Leibler lower bound for multiple hypothesis
testing and discrete model selection, together with its specializations to selector error,
independent identically distributed product observations, and Markov-kernel minimax risk, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a finite family of probability measures `(Q i)_{i ∈ I}` (`|I| ≥ 2`) with a distinguished
anchor `i₀ ∈ I` and pairwise disjoint measurable acceptance events `(A i)_{i ∈ I}`, Birgé's
inequality bounds the minimum success probability `a = min_{i ∈ I} Q_i(A_i)` directly through the
binary Kullback–Leibler divergence `binaryKL a ((1 - a) / (|I| - 1))` against the average anchor
divergence `(∑_{i ∈ I \ {i₀}} KL(Q_i ‖ Q_{i₀})) / (|I| - 1)`. Relaxing the binary relative entropy
via `x log x ≥ -exp (-1)` yields the universal worst-case error lower bound
`min (1 / (2 exp 1 + 1)) (1 - β / log |I|) ≤ max_{i ∈ I} Q_i(A_iᶜ)`, eliminating the additive
`log 2` numerator penalty of Fano's inequality up to the universal constant
`1 / (2 exp 1 + 1) > 1 / 7` and remaining strictly positive even for binary testing (`|I| = 2`) at
small divergence.

## Main results

* `InformationTheory.neg_exp_neg_one_le_mul_log`,
  `InformationTheory.one_div_seven_lt_one_div_two_mul_exp_one_add_one`: scalar lower bound
  `-exp (-1) ≤ x * log x` on `[0, ∞)` and rational lower bound `1 / 7 < 1 / (2 * exp 1 + 1)` on
  Birgé's universal constant.
* `InformationTheory.binaryKL_mono_left`, `InformationTheory.binaryKL_anti_right`: monotonicity of
  `binaryKL p q` in `p ≥ q` and antitonicity in `q ≤ p` across the full closed unit interval.
* `InformationTheory.birge_klDiv_lower_bound_avg`, `InformationTheory.birge_klDiv_lower_bound`:
  Birgé's multi-event binary-KL lower bound in average-KL and pigeonhole-witness forms.
* `InformationTheory.birge_max_compl_measureReal_ge_avg`,
  `InformationTheory.birge_max_compl_measureReal_ge_sup`,
  `InformationTheory.birge_max_compl_measureReal_ge`: Birgé's closed-form lower bound
  `min (1 / (2 * exp 1 + 1)) (1 - β / log |I|)` on `max_{i ∈ I} Q_i(A_iᶜ)`.
* `ProbabilityTheory.birge_selector_max_error_ge_avg`,
  `ProbabilityTheory.birge_selector_max_error_ge_sup`,
  `ProbabilityTheory.birge_selector_max_error_ge`,
  `ProbabilityTheory.birge_iid_selector_max_error_ge`: discrete selector worst-case error bounds
  on arbitrary target types and `Fin n` product observations.
* `ProbabilityTheory.birge_minimaxRisk_lower_bound`,
  `ProbabilityTheory.birge_minimaxRisk_lower_bound_of_klDiv_le`: decision-theoretic Markov-kernel
  `minimaxRisk` lower bounds on pairwise loss-separated finite subsets.
* `ProbabilityTheory.birge_minimaxRisk_const_boolZeroOneLoss_ge`,
  `ProbabilityTheory.exists_measure_bool_pos_klDiv_birge_pos`: binary non-vacuity witnesses on
  `Measure Bool` showing strict positivity at `|I| = 2` where Fano's lower bound vanishes.

## References

* L. Birgé (2005), *A New Lower Bound for Multiple Hypothesis Testing*, IEEE Transactions on
  Information Theory, `doi:10.1109/tit.2005.844101`.
* P. Massart and J. Picard (2007), *Concentration Inequalities and Model Selection*, Springer,
  Berlin, `doi:10.1007/978-3-540-48503-2`.
* A. B. Tsybakov (2008), *Introduction to Nonparametric Estimation*, Springer New York,
  `doi:10.1007/b13794`.
* S. Boucheron, G. Lugosi, and P. Massart (2013), *Concentration Inequalities: A Nonasymptotic
  Theory of Independence*, Oxford University Press, `ISBN 978-0-19-953525-5`,
  `doi:10.1093/acprof:oso/9780199535255.001.0001`.

## Tags

statistics, minimax risk, hypothesis testing, Birgé inequality, Kullback-Leibler divergence
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Scalar logarithmic bounds and monotonicity of `binaryKL` -/

section BinaryKLMonotonicity

/-- Global lower bound on `x * log x` over `[0, ∞)`: every `x ≥ 0` (including `x = 0`) satisfies
`-exp (-1) ≤ x * log x`, attained at `x = exp (-1)`. -/
theorem neg_exp_neg_one_le_mul_log {x : ℝ} (hx : 0 ≤ x) :
    -Real.exp (-1) ≤ x * Real.log x := by
  have h := Real.mul_log_sub_mul_log_ge (Real.exp_pos (-1)) hx
  rw [Real.log_exp] at h
  linarith

private lemma exp_neg_one_lt_two_mul_exp_one_div :
    Real.exp (-1) < 2 * Real.exp 1 / (2 * Real.exp 1 + 1) := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- Birgé's universal constant `1 / (2 * exp 1 + 1)` strictly exceeds `1 / 7`. -/
theorem one_div_seven_lt_one_div_two_mul_exp_one_add_one :
    (1 / 7 : ℝ) < 1 / (2 * Real.exp 1 + 1) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

private lemma mul_log_div_expand {x q : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    x * Real.log (x / q) + (1 - x) * Real.log ((1 - x) / (1 - q)) =
      x * Real.log x + (1 - x) * Real.log (1 - x) -
        x * Real.log q - (1 - x) * Real.log (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hx_part : x * Real.log (x / q) = x * Real.log x - x * Real.log q := by
    rcases hx0.eq_or_lt with rfl | hx_pos
    · simp
    · rw [Real.log_div hx_pos.ne' hq0.ne', mul_sub]
  have h1x_part :
      (1 - x) * Real.log ((1 - x) / (1 - q)) =
        (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - q) := by
    rcases hx1.eq_or_lt with rfl | hx_lt
    · simp
    · rw [Real.log_div (sub_pos.2 hx_lt).ne' h1q.ne', mul_sub]
  linarith

/-- Monotonicity of `binaryKL p q` in its first argument on `[q, 1]`: whenever `q ≤ p₁ ≤ p₂` in
`unitInterval`, `binaryKL p₁ q ≤ binaryKL p₂ q`. -/
theorem binaryKL_mono_left {p₁ p₂ q : unitInterval} (hqp₁ : q ≤ p₁) (hp₁p₂ : p₁ ≤ p₂) :
    binaryKL p₁ q ≤ binaryKL p₂ q := by
  rcases (unitInterval.nonneg q).eq_or_lt with hq0 | hq0
  · rw [show q = 0 from Subtype.ext hq0.symm, binaryKL_zero_right, binaryKL_zero_right]
    rcases eq_or_ne p₁ 0 with rfl | hp₁0
    · simp
    · have hp₂0 : p₂ ≠ 0 := fun h ↦ hp₁0 <| Subtype.ext <|
        le_antisymm (hp₁p₂.trans_eq h) (unitInterval.nonneg p₁)
      simp [hp₁0, hp₂0]
  · rcases (unitInterval.le_one q).eq_or_lt with hq1 | hq1
    · have hp₁1 : p₁ = 1 :=
        Subtype.ext <| le_antisymm (unitInterval.le_one p₁) (hq1.symm.trans_le hqp₁)
      have hp₂1 : p₂ = 1 :=
        Subtype.ext <| le_antisymm (unitInterval.le_one p₂)
          ((congrArg Subtype.val hp₁1).symm.trans_le hp₁p₂)
      rw [hp₁1, hp₂1]
    · rw [binaryKL_of_pos_of_lt_one p₁ hq0 hq1, binaryKL_of_pos_of_lt_one p₂ hq0 hq1]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases (unitInterval.le_one p₁).eq_or_lt with hp₁1 | hp₁1
      · have hp₂1 : (p₂ : ℝ) = (p₁ : ℝ) :=
          le_antisymm ((unitInterval.le_one p₂).trans_eq hp₁1.symm) hp₁p₂
        rw [hp₂1]
      · have hp₁_pos : 0 < (p₁ : ℝ) := hq0.trans_le hqp₁
        have h1p₁_pos : 0 < 1 - (p₁ : ℝ) := sub_pos.2 hp₁1
        have h1 : ((p₂ : ℝ) - p₁) * (Real.log p₁ + 1) ≤
            (p₂ : ℝ) * Real.log p₂ - (p₁ : ℝ) * Real.log p₁ :=
          Real.mul_log_sub_mul_log_ge hp₁_pos (unitInterval.nonneg p₂)
        have h2 : ((1 - (p₂ : ℝ)) - (1 - p₁)) * (Real.log (1 - p₁) + 1) ≤
            (1 - (p₂ : ℝ)) * Real.log (1 - p₂) - (1 - (p₁ : ℝ)) * Real.log (1 - p₁) :=
          Real.mul_log_sub_mul_log_ge h1p₁_pos (unitInterval.one_sub_nonneg p₂)
        have hlog1 : Real.log q ≤ Real.log p₁ := Real.log_le_log hq0 hqp₁
        have hlog2 : Real.log (1 - p₁) ≤ Real.log (1 - q) :=
          Real.log_le_log h1p₁_pos (sub_le_sub_left (α := ℝ) hqp₁ 1)
        have hdiff_nonneg : 0 ≤ (p₂ : ℝ) - p₁ := sub_nonneg.2 hp₁p₂
        have hprod : 0 ≤ ((p₂ : ℝ) - p₁) *
            ((Real.log p₁ - Real.log q) + (Real.log (1 - q) - Real.log (1 - p₁))) :=
          mul_nonneg hdiff_nonneg (by linarith)
        rw [mul_log_div_expand (unitInterval.nonneg p₁) (unitInterval.le_one p₁) hq0 hq1,
          mul_log_div_expand (unitInterval.nonneg p₂) (unitInterval.le_one p₂) hq0 hq1]
        linarith

/-- Antitonicity of `binaryKL p q` in its second argument on `[0, p]`: whenever `q₁ ≤ q₂ ≤ p` in
`unitInterval`, `binaryKL p q₂ ≤ binaryKL p q₁`. -/
theorem binaryKL_anti_right {p q₁ q₂ : unitInterval} (hq₁q₂ : q₁ ≤ q₂) (hq₂p : q₂ ≤ p) :
    binaryKL p q₂ ≤ binaryKL p q₁ := by
  rcases (unitInterval.nonneg q₁).eq_or_lt with hq₁0 | hq₁0
  · rw [show q₁ = 0 from Subtype.ext hq₁0.symm, binaryKL_zero_right]
    split_ifs with hp0
    · have hq₂0 : q₂ = 0 := Subtype.ext <|
        le_antisymm (hq₂p.trans_eq hp0) (unitInterval.nonneg q₂)
      rw [hp0, hq₂0, binaryKL_self]
    · exact le_top
  · rcases (unitInterval.le_one q₂).eq_or_lt with hq₂1 | hq₂1
    · have hp1 : p = 1 :=
        Subtype.ext <| le_antisymm (unitInterval.le_one p) (hq₂1.symm.trans_le hq₂p)
      rw [hp1, show q₂ = 1 from Subtype.ext hq₂1, binaryKL_self]
      exact zero_le
    · have hq₂0 : 0 < (q₂ : ℝ) := hq₁0.trans_le hq₁q₂
      have hq₁1 : (q₁ : ℝ) < 1 := lt_of_le_of_lt hq₁q₂ hq₂1
      rw [binaryKL_of_pos_of_lt_one p hq₂0 hq₂1, binaryKL_of_pos_of_lt_one p hq₁0 hq₁1]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1q₂ : 0 < 1 - (q₂ : ℝ) := sub_pos.2 hq₂1
      have h1q₁ : 0 < 1 - (q₁ : ℝ) := sub_pos.2 hq₁1
      have hub1 : Real.log ((q₁ : ℝ) / q₂) ≤ (q₁ : ℝ) / q₂ - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hq₁0 hq₂0)
      have hub2 : Real.log ((1 - (q₁ : ℝ)) / (1 - q₂)) ≤ (1 - (q₁ : ℝ)) / (1 - q₂) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h1q₁ h1q₂)
      have hbase : (q₂ : ℝ) * Real.log ((q₁ : ℝ) / q₂) +
          (1 - (q₂ : ℝ)) * Real.log ((1 - (q₁ : ℝ)) / (1 - q₂)) ≤ 0 := by
        have hm1 : (q₂ : ℝ) * Real.log ((q₁ : ℝ) / q₂) ≤ (q₁ : ℝ) - q₂ := by
          have := mul_le_mul_of_nonneg_left hub1 hq₂0.le
          rwa [mul_sub, mul_one, mul_div_cancel₀ _ hq₂0.ne'] at this
        have hm2 : (1 - (q₂ : ℝ)) * Real.log ((1 - (q₁ : ℝ)) / (1 - q₂)) ≤ (q₂ : ℝ) - q₁ := by
          have := mul_le_mul_of_nonneg_left hub2 h1q₂.le
          rw [mul_sub, mul_one, mul_div_cancel₀ _ h1q₂.ne'] at this
          linarith
        linarith
      have hlog_neg : Real.log ((q₁ : ℝ) / q₂) ≤ 0 :=
        Real.log_nonpos (div_pos hq₁0 hq₂0).le ((div_le_one hq₂0).2 hq₁q₂)
      have hlog_pos : 0 ≤ Real.log ((1 - (q₁ : ℝ)) / (1 - q₂)) :=
        Real.log_nonneg ((one_le_div h1q₂).2 (sub_le_sub_left (α := ℝ) hq₁q₂ 1))
      have hslope : ((p : ℝ) - q₂) *
          (Real.log ((q₁ : ℝ) / q₂) - Real.log ((1 - (q₁ : ℝ)) / (1 - q₂))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hq₂p) (by linarith)
      rw [mul_log_div_expand (unitInterval.nonneg p) (unitInterval.le_one p) hq₂0 hq₂1,
        mul_log_div_expand (unitInterval.nonneg p) (unitInterval.le_one p) hq₁0 hq₁1]
      rw [Real.log_div hq₁0.ne' hq₂0.ne', Real.log_div h1q₁.ne' h1q₂.ne'] at hbase hslope
      linarith

end BinaryKLMonotonicity

/-! ### Birgé's multi-event Kullback–Leibler inequalities -/

section BirgeMultiEvent

variable {Y ι : Type*} [MeasurableSpace Y]

private lemma erase_nonempty_of_two_le [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) : (I.erase i₀).Nonempty :=
  Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hi₀]; omega)

private lemma cast_card_erase_eq_sub_one [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) : ((I.erase i₀).card : ℝ) = (I.card : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub (by omega), Nat.cast_one]

private lemma sub_one_pos_of_two_le {I : Finset ι} (hI : 2 ≤ I.card) :
    (0 : ℝ) < (I.card : ℝ) - 1 := by
  have : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
  linarith

private lemma log_card_pos_of_two_le {I : Finset ι} (hI : 2 ≤ I.card) :
    0 < Real.log I.card := by
  have : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
  exact Real.log_pos (by linarith)

private lemma measureReal_pos_of_klDiv_ne_top_of_pos {μ ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set Y} (hs : MeasurableSet s)
    (hfin : klDiv μ ν ≠ ⊤) (hμ : 0 < μ.real s) : 0 < ν.real s := by
  refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ hfin ?_
  have hle := binaryKL_measureReal_le_klDiv μ ν hs
  have hp_ne : (⟨μ.real s, by simp⟩ : unitInterval) ≠ 0 :=
    fun hp0 ↦ hμ.ne' (congrArg Subtype.val hp0)
  rw [show (⟨ν.real s, by simp⟩ : unitInterval) = 0 from Subtype.ext h0.symm,
    binaryKL_zero_right] at hle
  simp only [hp_ne, ↓reduceIte] at hle
  exact top_unique hle

private lemma sum_erase_measureReal_le_one_sub [DecidableEq ι] {I : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∈ I) {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∑ i ∈ I.erase i₀, ν.real (A i) ≤ 1 - ν.real (A i₀) := by
  have hsum_le : ∑ i ∈ I, ν.real (A i) ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj hmeas]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [← Finset.add_sum_erase I (fun i ↦ ν.real (A i)) hi₀] at hsum_le
  linarith

private lemma erase_measureReal_pos_of_inf'_pos [DecidableEq ι] {I : Finset ι} {i₀ : ι}
    (hi₀ : i₀ ∈ I) {A : ι → Set Y} (hmeas : ∀ i ∈ I, MeasurableSet (A i))
    {Q : ι → Measure Y} (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i))
    (hkl : ∀ i ∈ I.erase i₀, klDiv (Q i) (Q i₀) ≠ ⊤)
    (ha_pos : 0 < I.inf' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i)) :
    ∀ i ∈ I.erase i₀, 0 < (Q i₀).real (A i) := fun i hi ↦ by
  have hiI : i ∈ I := Finset.mem_of_mem_erase hi
  have : IsProbabilityMeasure (Q i) := hQ i hiI
  have : IsProbabilityMeasure (Q i₀) := hQ i₀ hi₀
  exact measureReal_pos_of_klDiv_ne_top_of_pos (hmeas i hiI) (hkl i hi)
    (ha_pos.trans_le (Finset.inf'_le _ hiI))

private lemma one_sub_inf'_pos_of_klDiv_ne_top [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) {Q : ι → Measure Y}
    (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i))
    (hkl : ∀ i ∈ I.erase i₀, klDiv (Q i) (Q i₀) ≠ ⊤)
    (ha_pos : 0 < I.inf' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i)) :
    0 < 1 - I.inf' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i) := by
  have : IsProbabilityMeasure (Q i₀) := hQ i₀ hi₀
  have hE := erase_nonempty_of_two_le hI hi₀
  have hq_pos := erase_measureReal_pos_of_inf'_pos hi₀ hmeas hQ hkl ha_pos
  exact lt_of_lt_of_le (Finset.sum_pos hq_pos hE)
    ((sum_erase_measureReal_le_one_sub hi₀ hdisj hmeas (Q i₀)).trans
      (sub_le_sub_left (Finset.inf'_le (fun i ↦ (Q i).real (A i)) hi₀) 1))

/-- **Birgé's multi-event Kullback–Leibler inequality (average-divergence form)**: for a finite
family of probability measures `(Q i)_{i ∈ I}` (`2 ≤ I.card`) with anchor `i₀ ∈ I` and pairwise
disjoint measurable events `(A i)_{i ∈ I}`, let `a = min_{i ∈ I} (Q i).real (A i)` and
`r = (1 - a) / (I.card - 1)`. Whenever `1 - a < (I.card - 1) * a` and
`klDiv (Q i) (Q i₀) ≠ ⊤` for all `i ∈ I.erase i₀`, the binary relative entropy between `a` and
`r` is at most `(∑ i ∈ I.erase i₀, (klDiv (Q i) (Q i₀)).toReal) / (I.card - 1)`. -/
theorem birge_klDiv_lower_bound_avg [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) {Q : ι → Measure Y}
    (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i))
    (hkl : ∀ i ∈ I.erase i₀, klDiv (Q i) (Q i₀) ≠ ⊤)
    (ha : 1 - (I.inf' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i)) <
      ((I.card : ℝ) - 1) * (I.inf' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i))) :
    let a := I.inf' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i)
    let r := (1 - a) / ((I.card : ℝ) - 1)
    a * Real.log (a / r) + (1 - a) * Real.log ((1 - a) / (1 - r)) ≤
      (∑ i ∈ I.erase i₀, (klDiv (Q i) (Q i₀)).toReal) / ((I.card : ℝ) - 1) := by
  -- Step 1: establish positivity and strict ordering `0 < qBar ≤ r < a ≤ pBar ≤ 1`.
  intro a r
  have : IsProbabilityMeasure (Q i₀) := hQ i₀ hi₀
  have hE := erase_nonempty_of_two_le hI hi₀
  have hm_eq := cast_card_erase_eq_sub_one hI hi₀
  set m : ℝ := (I.card : ℝ) - 1
  have hm_pos := sub_one_pos_of_two_le hI
  have ha_le : ∀ i ∈ I, a ≤ (Q i).real (A i) := fun i hi ↦ Finset.inf'_le _ hi
  have ha_pos : 0 < a := by nlinarith
  have hq_pos := erase_measureReal_pos_of_inf'_pos hi₀ hmeas hQ hkl ha_pos
  have hsum_q : ∑ i ∈ I.erase i₀, (Q i₀).real (A i) ≤ 1 - a :=
    (sum_erase_measureReal_le_one_sub hi₀ hdisj hmeas (Q i₀)).trans
      (sub_le_sub_left (ha_le i₀ hi₀) 1)
  have h1a_pos := one_sub_inf'_pos_of_klDiv_ne_top hI hi₀ hdisj hmeas hQ hkl ha_pos
  have ha_lt_one : a < 1 := by linarith
  have hr_pos : 0 < r := div_pos h1a_pos hm_pos
  have hr_lt_a : r < a := (div_lt_iff₀ hm_pos).2 (by simpa [a, m, mul_comm] using ha)
  have hr_lt_one : r < 1 := hr_lt_a.trans ha_lt_one
  have h1q_pos : ∀ i ∈ I.erase i₀, 0 < 1 - (Q i₀).real (A i) := fun i hi ↦ by
    have hqi_le : (Q i₀).real (A i) ≤ ∑ j ∈ I.erase i₀, (Q i₀).real (A j) :=
      Finset.single_le_sum (fun j _ ↦ measureReal_nonneg) hi
    linarith
  set pBar : ℝ := (∑ i ∈ I.erase i₀, (Q i).real (A i)) / m
  set qBar : ℝ := (∑ i ∈ I.erase i₀, (Q i₀).real (A i)) / m
  have hp_le_one : ∀ i ∈ I, (Q i).real (A i) ≤ 1 := fun i hi ↦ by
    have : IsProbabilityMeasure (Q i) := hQ i hi
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hpBar_ge_a : a ≤ pBar := by
    rw [le_div_iff₀ hm_pos]
    calc a * m = ∑ _i ∈ I.erase i₀, a := by simp [hm_eq, mul_comm]
      _ ≤ ∑ i ∈ I.erase i₀, (Q i).real (A i) :=
          Finset.sum_le_sum fun i hi ↦ ha_le i (Finset.mem_of_mem_erase hi)
  have hpBar_le_one : pBar ≤ 1 := by
    rw [div_le_one hm_pos]
    calc ∑ i ∈ I.erase i₀, (Q i).real (A i)
        ≤ ∑ _i ∈ I.erase i₀, (1 : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ hp_le_one i (Finset.mem_of_mem_erase hi)
      _ = m := by simp [hm_eq]
  have hqBar_pos : 0 < qBar := div_pos (Finset.sum_pos hq_pos hE) hm_pos
  have hqBar_le_r : qBar ≤ r := div_le_div_of_nonneg_right hsum_q hm_pos.le
  have hqBar_lt_one : qBar < 1 := hqBar_le_r.trans_lt hr_lt_one
  -- Step 2: apply the finite log-sum inequality and binary data processing to `KL(pBar ‖ qBar)`.
  have hls1 := sum_mul_log_div_le hE
    (a := fun i ↦ (Q i).real (A i)) (b := fun i ↦ (Q i₀).real (A i))
    (fun i _ ↦ measureReal_nonneg) hq_pos
  have hls2 := sum_mul_log_div_le hE
    (a := fun i ↦ 1 - (Q i).real (A i)) (b := fun i ↦ 1 - (Q i₀).real (A i))
    (fun i hi ↦ sub_nonneg.2 (hp_le_one i (Finset.mem_of_mem_erase hi))) h1q_pos
  have hsum_pb : ∑ i ∈ I.erase i₀, (Q i).real (A i) = m * pBar := by
    dsimp [pBar]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
  have hsum_qb : ∑ i ∈ I.erase i₀, (Q i₀).real (A i) = m * qBar := by
    dsimp [qBar]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
  have h1p_sum : ∑ i ∈ I.erase i₀, (1 - (Q i).real (A i)) = m * (1 - pBar) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hm_eq]
    rw [hsum_pb, mul_one_sub]
  have h1q_sum : ∑ i ∈ I.erase i₀, (1 - (Q i₀).real (A i)) = m * (1 - qBar) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hm_eq]
    rw [hsum_qb, mul_one_sub]
  have hdiv1 : (∑ i ∈ I.erase i₀, (Q i).real (A i)) /
      (∑ i ∈ I.erase i₀, (Q i₀).real (A i)) = pBar / qBar := by
    dsimp [pBar, qBar]; exact (div_div_div_cancel_right₀ hm_pos.ne' _ _).symm
  have hdiv2 : (∑ i ∈ I.erase i₀, (1 - (Q i).real (A i))) /
      (∑ i ∈ I.erase i₀, (1 - (Q i₀).real (A i))) = (1 - pBar) / (1 - qBar) := by
    rw [h1p_sum, h1q_sum, mul_div_mul_left _ _ hm_pos.ne']
  rw [hdiv1, hsum_pb] at hls1
  rw [hdiv2, h1p_sum] at hls2
  have hterm_kl : ∀ i ∈ I.erase i₀,
      (Q i).real (A i) * Real.log ((Q i).real (A i) / (Q i₀).real (A i)) +
        (1 - (Q i).real (A i)) *
          Real.log ((1 - (Q i).real (A i)) / (1 - (Q i₀).real (A i))) ≤
        (klDiv (Q i) (Q i₀)).toReal := fun i hi ↦ by
    have hiI : i ∈ I := Finset.mem_of_mem_erase hi
    have : IsProbabilityMeasure (Q i) := hQ i hiI
    have hle := binaryKL_measureReal_le_klDiv (Q i) (Q i₀) (hmeas i hiI)
    have hqi0 : 0 < (Q i₀).real (A i) := hq_pos i hi
    have hqi1 : (Q i₀).real (A i) < 1 := by linarith [h1q_pos i hi]
    rw [binaryKL_of_pos_of_lt_one ⟨(Q i).real (A i), by simp⟩ hqi0 hqi1] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal (hkl i hi)).1 hle
  have hjensen : pBar * Real.log (pBar / qBar) +
      (1 - pBar) * Real.log ((1 - pBar) / (1 - qBar)) ≤
      (∑ i ∈ I.erase i₀, (klDiv (Q i) (Q i₀)).toReal) / m := by
    rw [le_div_iff₀ hm_pos]
    have hadd := add_le_add hls1 hls2
    rw [← Finset.sum_add_distrib] at hadd
    have hsum_le := hadd.trans (Finset.sum_le_sum hterm_kl)
    linarith
  -- Step 3: contract `binaryKL p_u q_u` to `binaryKL a_u r_u` by monotonicity.
  let a_u : unitInterval := ⟨a, ⟨ha_pos.le, ha_lt_one.le⟩⟩
  let r_u : unitInterval := ⟨r, ⟨hr_pos.le, hr_lt_one.le⟩⟩
  let p_u : unitInterval := ⟨pBar, ⟨ha_pos.le.trans hpBar_ge_a, hpBar_le_one⟩⟩
  let q_u : unitInterval := ⟨qBar, ⟨hqBar_pos.le, hqBar_lt_one.le⟩⟩
  have hmono_kl : binaryKL a_u r_u ≤ binaryKL p_u q_u :=
    (binaryKL_anti_right hqBar_le_r hr_lt_a.le).trans
      (binaryKL_mono_left (hqBar_le_r.trans hr_lt_a.le) hpBar_ge_a)
  rw [binaryKL_of_pos_of_lt_one a_u hr_pos hr_lt_one,
    binaryKL_of_pos_of_lt_one p_u (q := q_u) hqBar_pos hqBar_lt_one] at hmono_kl
  have hnn : 0 ≤ pBar * Real.log (pBar / qBar) +
      (1 - pBar) * Real.log ((1 - pBar) / (1 - qBar)) := by
    have h0 := binaryKL_of_pos_of_lt_one p_u (q := q_u) hqBar_pos hqBar_lt_one
    by_contra hneg
    push Not at hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le, binaryKL_eq_zero_iff] at h0
    have hpq : pBar = qBar := congrArg Subtype.val h0
    linarith
  exact ((ENNReal.ofReal_le_ofReal_iff hnn).1 hmono_kl).trans hjensen

/-- **Birgé's multi-event Kullback–Leibler inequality (pigeonhole witness & supremum form)**:
under the hypotheses of `birge_klDiv_lower_bound_avg`, there exists an index `i ∈ I.erase i₀`
such that `0 < (Q i₀).real (A i) ≤ (1 - a) / (I.card - 1)` and `binaryKL a r` (with
`r = (1 - a) / (I.card - 1)`) is bounded above by `(klDiv (Q i) (Q i₀)).toReal`, and hence by the
supremum over `I.erase i₀`. -/
theorem birge_klDiv_lower_bound [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) {Q : ι → Measure Y}
    (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i))
    (hkl : ∀ i ∈ I.erase i₀, klDiv (Q i) (Q i₀) ≠ ⊤)
    (ha : 1 - (I.inf' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i)) <
      ((I.card : ℝ) - 1) * (I.inf' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i))) :
    let a := I.inf' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i)
    let r := (1 - a) / ((I.card : ℝ) - 1)
    (∃ i ∈ I.erase i₀,
      0 < (Q i₀).real (A i) ∧ (Q i₀).real (A i) ≤ r ∧
        a * Real.log (a / r) + (1 - a) * Real.log ((1 - a) / (1 - r)) ≤
          (klDiv (Q i) (Q i₀)).toReal) ∧
      a * Real.log (a / r) + (1 - a) * Real.log ((1 - a) / (1 - r)) ≤
        (I.erase i₀).sup' (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hi₀]; omega))
          (fun i ↦ (klDiv (Q i) (Q i₀)).toReal) := by
  -- Step 1: deduce positivity of `a`, `1 - a`, `r`, and `0 < r < a < 1`.
  intro a r
  have : IsProbabilityMeasure (Q i₀) := hQ i₀ hi₀
  have hE := erase_nonempty_of_two_le hI hi₀
  have hm_eq := cast_card_erase_eq_sub_one hI hi₀
  have hm_pos := sub_one_pos_of_two_le hI
  have ha_le : ∀ i ∈ I, a ≤ (Q i).real (A i) := fun i hi ↦ Finset.inf'_le _ hi
  have ha_pos : 0 < a := by nlinarith
  have hq_pos := erase_measureReal_pos_of_inf'_pos hi₀ hmeas hQ hkl ha_pos
  have hsum_q : ∑ i ∈ I.erase i₀, (Q i₀).real (A i) ≤ 1 - a :=
    (sum_erase_measureReal_le_one_sub hi₀ hdisj hmeas (Q i₀)).trans
      (sub_le_sub_left (ha_le i₀ hi₀) 1)
  have h1a_pos := one_sub_inf'_pos_of_klDiv_ne_top hI hi₀ hdisj hmeas hQ hkl ha_pos
  have ha_lt_one : a < 1 := by linarith
  have hr_pos : 0 < r := div_pos h1a_pos hm_pos
  have hr_lt_a : r < a := (div_lt_iff₀ hm_pos).2 (by simpa [a, mul_comm] using ha)
  have hr_lt_one : r < 1 := hr_lt_a.trans ha_lt_one
  -- Step 2: pick an index `i ∈ I.erase i₀` with `(Q i₀).real (A i) ≤ r` by averaging.
  have hsum_r : ∑ i ∈ I.erase i₀, (Q i₀).real (A i) ≤ ∑ _i ∈ I.erase i₀, r := by
    calc ∑ i ∈ I.erase i₀, (Q i₀).real (A i)
        ≤ 1 - a := hsum_q
      _ = ((I.erase i₀).card : ℝ) * r := by
          rw [hm_eq]; dsimp [r]; exact (mul_div_cancel₀ _ hm_pos.ne').symm
      _ = ∑ _i ∈ I.erase i₀, r := by simp
  obtain ⟨i, hi, hqi_le⟩ := Finset.exists_le_of_sum_le hE hsum_r
  have hiI : i ∈ I := Finset.mem_of_mem_erase hi
  have : IsProbabilityMeasure (Q i) := hQ i hiI
  have hqi_pos : 0 < (Q i₀).real (A i) := hq_pos i hi
  -- Step 3: apply monotonicity and binary data processing at witness `i`.
  let a_u : unitInterval := ⟨a, ⟨ha_pos.le, ha_lt_one.le⟩⟩
  let r_u : unitInterval := ⟨r, ⟨hr_pos.le, hr_lt_one.le⟩⟩
  have hle_kl : binaryKL a_u r_u ≤ klDiv (Q i) (Q i₀) :=
    ((binaryKL_anti_right hqi_le hr_lt_a.le).trans
      (binaryKL_mono_left (hqi_le.trans hr_lt_a.le) (ha_le i hiI))).trans
      (binaryKL_measureReal_le_klDiv (Q i) (Q i₀) (hmeas i hiI))
  rw [binaryKL_of_pos_of_lt_one a_u hr_pos hr_lt_one] at hle_kl
  have hi_bound : a * Real.log (a / r) + (1 - a) * Real.log ((1 - a) / (1 - r)) ≤
      (klDiv (Q i) (Q i₀)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (hkl i hi)).1 hle_kl
  exact ⟨⟨i, hi, hqi_pos, hqi_le, hi_bound⟩,
    hi_bound.trans (Finset.le_sup' (fun j ↦ (klDiv (Q j) (Q i₀)).toReal) hi)⟩

/-- **Birgé's multiple hypothesis testing lower bound (average-divergence form)**: for any finite
index set `I` (`2 ≤ I.card`), anchor `i₀ ∈ I`, pairwise disjoint measurable events `(A i)_{i ∈ I}`,
and probability measures `(Q i)_{i ∈ I}` with `klDiv (Q i) (Q i₀) ≠ ⊤` (`i ∈ I.erase i₀`),
the worst-case complement probability `max_{i ∈ I} (Q i).real (A i)ᶜ` is bounded below by
`min (1 / (2 * exp 1 + 1)) (1 - d̄ / log I.card)`, where `d̄` is the average divergence over
`I.erase i₀`. -/
theorem birge_max_compl_measureReal_ge_avg [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) {Q : ι → Measure Y}
    (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i))
    (hkl : ∀ i ∈ I.erase i₀, klDiv (Q i) (Q i₀) ≠ ⊤) :
    min (1 / (2 * Real.exp 1 + 1))
        (1 - ((∑ i ∈ I.erase i₀, (klDiv (Q i) (Q i₀)).toReal) / ((I.card : ℝ) - 1)) /
          Real.log I.card) ≤
      I.sup' ⟨i₀, hi₀⟩ (fun i ↦ (Q i).real (A i)ᶜ) := by
  set δ : ℝ := I.sup' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i)ᶜ
  set dBar : ℝ := (∑ i ∈ I.erase i₀, (klDiv (Q i) (Q i₀)).toReal) / ((I.card : ℝ) - 1)
  set c₀ : ℝ := 1 / (2 * Real.exp 1 + 1)
  rcases le_or_gt c₀ δ with hδ | hδ
  · exact min_le_of_left_le hδ
  · -- Step 1: under `δ < 1 / (2 * exp 1 + 1)`, verify `1 - a < (|I| - 1) * a` and invoke Birgé-KL.
    refine min_le_of_right_le ?_
    set a : ℝ := I.inf' ⟨i₀, hi₀⟩ fun i ↦ (Q i).real (A i)
    have h1δ_le_a : 1 - δ ≤ a := by
      refine Finset.le_inf' _ _ fun i hi ↦ ?_
      have : IsProbabilityMeasure (Q i) := hQ i hi
      have hi_le : (Q i).real (A i)ᶜ ≤ δ := Finset.le_sup' (fun j ↦ (Q j).real (A j)ᶜ) hi
      rw [measureReal_compl (hmeas i hi), probReal_univ] at hi_le
      linarith
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2e1_pos : 0 < 2 * Real.exp 1 + 1 := by linarith
    have ha_gt : 2 * Real.exp 1 / (2 * Real.exp 1 + 1) < a := by
      have h1 : 1 - c₀ = 2 * Real.exp 1 / (2 * Real.exp 1 + 1) := by
        dsimp [c₀]; field_simp [h2e1_pos.ne']; ring
      linarith
    have hM2 : (2 : ℝ) ≤ I.card := by exact_mod_cast hI
    have hm_pos := sub_one_pos_of_two_le hI
    have ha_cond : 1 - a < ((I.card : ℝ) - 1) * a := by
      have h1a : 1 - a < (1 / 2 : ℝ) := (show 1 - a < c₀ by linarith).trans <|
        (div_lt_div_iff₀ h2e1_pos (by norm_num)).2 (by linarith)
      calc 1 - a < a := by linarith
        _ = 1 * a := (one_mul a).symm
        _ ≤ ((I.card : ℝ) - 1) * a := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hkl_lb := birge_klDiv_lower_bound_avg hI hi₀ hdisj hmeas hQ hkl ha_cond
    dsimp only at hkl_lb
    -- Step 2: bound `a * log (a / r)` via `a / r ≥ exp 1 * |I|` and `(1 - a) * log ≥ -exp (-1)`.
    have ha_pos : 0 < a := (div_pos (by linarith) h2e1_pos).trans ha_gt
    have h1a_pos := one_sub_inf'_pos_of_klDiv_ne_top hI hi₀ hdisj hmeas hQ hkl ha_pos
    set r : ℝ := (1 - a) / ((I.card : ℝ) - 1)
    have hr_pos : 0 < r := div_pos h1a_pos hm_pos
    have hr_lt_one : r < 1 := by
      have hr_lt_a : r < a := (div_lt_iff₀ hm_pos).2 (by simpa [mul_comm] using ha_cond)
      have ha_lt_one : a < 1 := by linarith
      exact hr_lt_a.trans ha_lt_one
    have hratio : Real.exp 1 * I.card ≤ a / r := by
      rw [le_div_iff₀ hr_pos]
      dsimp [r]
      have h2e_mul : 2 * Real.exp 1 * (1 - a) ≤ a := by
        have h1a_lt : 1 - a < 1 / (2 * Real.exp 1 + 1) := by linarith
        have := mul_lt_mul_of_pos_left h1a_lt (show 0 < 2 * Real.exp 1 by linarith)
        rw [mul_one_div] at this
        linarith
      calc Real.exp 1 * (I.card : ℝ) * ((1 - a) / ((I.card : ℝ) - 1))
          = Real.exp 1 * (1 - a) * ((I.card : ℝ) / ((I.card : ℝ) - 1)) := by ring
        _ ≤ Real.exp 1 * (1 - a) * 2 := by
            gcongr
            rw [div_le_iff₀ hm_pos]; linarith
        _ = 2 * Real.exp 1 * (1 - a) := by ring
        _ ≤ a := h2e_mul
    have hterm1 : a * (1 + Real.log I.card) ≤ a * Real.log (a / r) := by
      refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
      have hlog := Real.log_le_log (mul_pos (Real.exp_pos 1) (by linarith)) hratio
      rwa [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp] at hlog
    have hterm2 : -Real.exp (-1) ≤ (1 - a) * Real.log ((1 - a) / (1 - r)) := by
      have h1r_pos : 0 < 1 - r := sub_pos.2 hr_lt_one
      have h1a_le : 1 - a ≤ (1 - a) / (1 - r) :=
        le_div_self h1a_pos.le h1r_pos (by linarith)
      exact (neg_exp_neg_one_le_mul_log h1a_pos.le).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log h1a_pos h1a_le) h1a_pos.le)
    -- Step 3: use `exp (-1) < a` to cancel `-exp (-1)` and conclude `1 - dBar / log |I| ≤ δ`.
    have ha_gt_em1 : Real.exp (-1) < a := exp_neg_one_lt_two_mul_exp_one_div.trans ha_gt
    have hlog_pos := log_card_pos_of_two_le hI
    have hd_ge : (1 - δ) * Real.log I.card ≤ dBar := by
      have halog : a * Real.log I.card ≤ dBar := by linarith
      exact (mul_le_mul_of_nonneg_right h1δ_le_a hlog_pos.le).trans halog
    rw [sub_le_comm]
    exact (le_div_iff₀ hlog_pos).2 hd_ge

/-- **Birgé's multiple hypothesis testing lower bound (supremum-divergence form)**: under the
hypotheses of `birge_max_compl_measureReal_ge_avg`, replacing the average divergence by
`sup_{i ∈ I.erase i₀} (klDiv (Q i) (Q i₀)).toReal` preserves the lower bound. -/
theorem birge_max_compl_measureReal_ge_sup [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) {Q : ι → Measure Y}
    (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i))
    (hkl : ∀ i ∈ I.erase i₀, klDiv (Q i) (Q i₀) ≠ ⊤) :
    min (1 / (2 * Real.exp 1 + 1))
        (1 - ((I.erase i₀).sup'
          (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hi₀]; omega))
          (fun i ↦ (klDiv (Q i) (Q i₀)).toReal)) / Real.log I.card) ≤
      I.sup' ⟨i₀, hi₀⟩ (fun i ↦ (Q i).real (A i)ᶜ) := by
  have hE := erase_nonempty_of_two_le hI hi₀
  have hm_eq := cast_card_erase_eq_sub_one hI hi₀
  have hm_pos := sub_one_pos_of_two_le hI
  have hlog_pos := log_card_pos_of_two_le hI
  set S := (I.erase i₀).sup' hE (fun i ↦ (klDiv (Q i) (Q i₀)).toReal)
  have havg_le : (∑ i ∈ I.erase i₀, (klDiv (Q i) (Q i₀)).toReal) / ((I.card : ℝ) - 1) ≤ S := by
    rw [div_le_iff₀ hm_pos]
    calc ∑ i ∈ I.erase i₀, (klDiv (Q i) (Q i₀)).toReal
        ≤ ∑ _i ∈ I.erase i₀, S :=
          Finset.sum_le_sum fun i hi ↦ Finset.le_sup' (fun j ↦ (klDiv (Q j) (Q i₀)).toReal) hi
      _ = S * ((I.card : ℝ) - 1) := by simp [hm_eq, mul_comm]
  refine (min_le_min_left _ ?_).trans
    (birge_max_compl_measureReal_ge_avg hI hi₀ hdisj hmeas hQ hkl)
  gcongr

/-- **Birgé's multiple hypothesis testing lower bound**: if `klDiv (Q i) (Q i₀) ≤ ENNReal.ofReal β`
for all `i ∈ I.erase i₀` with `0 ≤ β`, then
`min (1 / (2 * exp 1 + 1)) (1 - β / log I.card) ≤ max_{i ∈ I} (Q i).real (A i)ᶜ`. -/
theorem birge_max_compl_measureReal_ge [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {A : ι → Set Y} (hdisj : (I : Set ι).PairwiseDisjoint A)
    (hmeas : ∀ i ∈ I, MeasurableSet (A i)) {Q : ι → Measure Y}
    (hQ : ∀ i ∈ I, IsProbabilityMeasure (Q i)) {β : ℝ} (hβ : 0 ≤ β)
    (hkl : ∀ i ∈ I.erase i₀, klDiv (Q i) (Q i₀) ≤ ENNReal.ofReal β) :
    min (1 / (2 * Real.exp 1 + 1)) (1 - β / Real.log I.card) ≤
      I.sup' ⟨i₀, hi₀⟩ (fun i ↦ (Q i).real (A i)ᶜ) := by
  have hkl_fin : ∀ i ∈ I.erase i₀, klDiv (Q i) (Q i₀) ≠ ⊤ :=
    fun i hi ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl i hi)
  have hE := erase_nonempty_of_two_le hI hi₀
  have hlog_pos := log_card_pos_of_two_le hI
  have hsup_le : (I.erase i₀).sup' hE (fun i ↦ (klDiv (Q i) (Q i₀)).toReal) ≤ β := by
    refine Finset.sup'_le hE _ fun i hi ↦ ?_
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl i hi)
    rwa [ENNReal.toReal_ofReal hβ] at this
  refine (min_le_min_left _ ?_).trans
    (birge_max_compl_measureReal_ge_sup hI hi₀ hdisj hmeas hQ hkl_fin)
  gcongr

end BirgeMultiEvent

end InformationTheory

namespace ProbabilityTheory

/-! ### Selector, i.i.d. product, and minimax risk specializations -/

section BirgeSelector

variable {X α ι : Type*} [MeasurableSpace X]

omit [MeasurableSpace X] in
private lemma pairwiseDisjoint_eq_target {I : Finset ι} {G : ι → α} (hG : (I : Set ι).InjOn G)
    (hatG : X → α) : (I : Set ι).PairwiseDisjoint fun i ↦ {x : X | hatG x = G i} := by
  intro i hi j hj hij
  refine Set.disjoint_left.2 fun x hxi hxj ↦ hij (hG hi hj ?_)
  exact hxi.symm.trans hxj

/-- **Birgé's selector lower bound (average-divergence form)**: for any selector `hatG : X → α`
and target family `G : ι → α` injective on `I` (`2 ≤ I.card`) with measurable level sets
`{x | hatG x = G i}`, the worst-case selection error `max_{i ∈ I} P_i(hatG ≠ G_i)` is bounded
below by `min (1 / (2 * exp 1 + 1)) (1 - d̄ / log I.card)`. Note that `α` carries no measurable
space assumption. -/
theorem birge_selector_max_error_ge_avg [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {G : ι → α} (hG : (I : Set ι).InjOn G) {hatG : X → α}
    (hmeas : ∀ i ∈ I, MeasurableSet {x : X | hatG x = G i}) {P : ι → Measure X}
    (hP : ∀ i ∈ I, IsProbabilityMeasure (P i))
    (hkl : ∀ i ∈ I.erase i₀, klDiv (P i) (P i₀) ≠ ⊤) :
    min (1 / (2 * Real.exp 1 + 1))
        (1 - ((∑ i ∈ I.erase i₀, (klDiv (P i) (P i₀)).toReal) / ((I.card : ℝ) - 1)) /
          Real.log I.card) ≤
      I.sup' ⟨i₀, hi₀⟩ (fun i ↦ (P i).real {x : X | hatG x ≠ G i}) :=
  birge_max_compl_measureReal_ge_avg hI hi₀ (pairwiseDisjoint_eq_target hG hatG) hmeas hP hkl

/-- **Birgé's selector lower bound (supremum-divergence form)**: worst-case selector error lower
bound in terms of `sup_{i ∈ I.erase i₀} (klDiv (P i) (P i₀)).toReal`. -/
theorem birge_selector_max_error_ge_sup [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {G : ι → α} (hG : (I : Set ι).InjOn G) {hatG : X → α}
    (hmeas : ∀ i ∈ I, MeasurableSet {x : X | hatG x = G i}) {P : ι → Measure X}
    (hP : ∀ i ∈ I, IsProbabilityMeasure (P i))
    (hkl : ∀ i ∈ I.erase i₀, klDiv (P i) (P i₀) ≠ ⊤) :
    min (1 / (2 * Real.exp 1 + 1))
        (1 - ((I.erase i₀).sup'
          (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hi₀]; omega))
          (fun i ↦ (klDiv (P i) (P i₀)).toReal)) / Real.log I.card) ≤
      I.sup' ⟨i₀, hi₀⟩ (fun i ↦ (P i).real {x : X | hatG x ≠ G i}) :=
  birge_max_compl_measureReal_ge_sup hI hi₀ (pairwiseDisjoint_eq_target hG hatG) hmeas hP hkl

/-- **Birgé's selector lower bound**: if `klDiv (P i) (P i₀) ≤ ENNReal.ofReal β` for all
`i ∈ I.erase i₀` with `0 ≤ β`, then every selector `hatG : X → α` with measurable level sets
`{x | hatG x = G i}` against pairwise distinct targets `(G i)_{i ∈ I}` (`2 ≤ I.card`) satisfies
`min (1 / (2 * exp 1 + 1)) (1 - β / log I.card) ≤ max_{i ∈ I} P_i(hatG ≠ G_i)`. -/
theorem birge_selector_max_error_ge [DecidableEq ι] {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {G : ι → α} (hG : (I : Set ι).InjOn G) {hatG : X → α}
    (hmeas : ∀ i ∈ I, MeasurableSet {x : X | hatG x = G i}) {P : ι → Measure X}
    (hP : ∀ i ∈ I, IsProbabilityMeasure (P i)) {β : ℝ} (hβ : 0 ≤ β)
    (hkl : ∀ i ∈ I.erase i₀, klDiv (P i) (P i₀) ≤ ENNReal.ofReal β) :
    min (1 / (2 * Real.exp 1 + 1)) (1 - β / Real.log I.card) ≤
      I.sup' ⟨i₀, hi₀⟩ (fun i ↦ (P i).real {x : X | hatG x ≠ G i}) :=
  birge_max_compl_measureReal_ge hI hi₀ (pairwiseDisjoint_eq_target hG hatG) hmeas hP hβ hkl

/-- **Birgé's selector lower bound for `n` i.i.d. observations**: if single-observation laws
`(P i)_{i ∈ I}` satisfy `klDiv (P i) (P i₀) ≤ ENNReal.ofReal β` (`0 ≤ β`) for `i ∈ I.erase i₀`,
then for any sample size `n : ℕ` and selector `hatG : (Fin n → X) → α` with measurable level sets,
`min (1 / (2 * exp 1 + 1)) (1 - (n * β) / log I.card)` bounds the worst-case product-measure
selection error from below. -/
theorem birge_iid_selector_max_error_ge [DecidableEq ι] {n : ℕ} {I : Finset ι} (hI : 2 ≤ I.card)
    {i₀ : ι} (hi₀ : i₀ ∈ I) {G : ι → α} (hG : (I : Set ι).InjOn G)
    {hatG : (Fin n → X) → α}
    (hmeas : ∀ i ∈ I, MeasurableSet {x : Fin n → X | hatG x = G i})
    {P : ι → Measure X} (hP : ∀ i ∈ I, IsProbabilityMeasure (P i)) {β : ℝ} (hβ : 0 ≤ β)
    (hkl : ∀ i ∈ I.erase i₀, klDiv (P i) (P i₀) ≤ ENNReal.ofReal β) :
    min (1 / (2 * Real.exp 1 + 1)) (1 - (n * β) / Real.log I.card) ≤
      I.sup' ⟨i₀, hi₀⟩
        (fun i ↦ (Measure.pi fun _ : Fin n ↦ P i).real {x : Fin n → X | hatG x ≠ G i}) := by
  have : IsProbabilityMeasure (P i₀) := hP i₀ hi₀
  refine birge_selector_max_error_ge hI hi₀ hG hmeas
    (fun i hi ↦ by have := hP i hi; infer_instance)
    (mul_nonneg (Nat.cast_nonneg n) hβ) fun i hi ↦ ?_
  have : IsProbabilityMeasure (P i) := hP i (Finset.mem_of_mem_erase hi)
  rw [InformationTheory.klDiv_pi_const, Fintype.card_fin,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  exact mul_le_mul_right (hkl i hi) (n : ℝ≥0∞)

end BirgeSelector

section BirgeMinimaxRisk

variable {Θ X Y : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Kernel Θ X} [IsMarkovKernel P] {ℓ : Θ → Y → ℝ≥0∞} {S : Finset Θ} {L : ℝ}

/-- **Birgé's minimax risk lower bound (average-divergence form)**: for any finite `L`-loss-
separated subset `S : Finset Θ` (`2 ≤ S.card`, `0 ≤ L`) with anchor `θ₀ ∈ S`, measurable losses
`ℓ θ` (`θ ∈ S`), and `klDiv (P θ) (P θ₀) ≠ ⊤` (`θ ∈ S.erase θ₀`), the randomized Markov-kernel
minimax risk `minimaxRisk ℓ P` is at least
`ENNReal.ofReal (L * min (1 / (2 * exp 1 + 1)) (1 - d̄ / log S.card))`, where `d̄` is the average
divergence over `S.erase θ₀`. -/
theorem birge_minimaxRisk_lower_bound [DecidableEq Θ] (hS : 2 ≤ S.card) (hL : 0 ≤ L)
    (hsep : IsPairwiseLossSeparated ℓ (ENNReal.ofReal L) (S : Set Θ))
    (hmeas : ∀ θ ∈ S, Measurable (ℓ θ)) {θ₀ : Θ} (hθ₀ : θ₀ ∈ S)
    (hkl : ∀ θ ∈ S.erase θ₀, klDiv (P θ) (P θ₀) ≠ ⊤) :
    ENNReal.ofReal
        (L * min (1 / (2 * Real.exp 1 + 1))
          (1 - ((∑ θ ∈ S.erase θ₀, (klDiv (P θ) (P θ₀)).toReal) / ((S.card : ℝ) - 1)) /
            Real.log S.card)) ≤
      minimaxRisk ℓ P := by
  refine le_minimaxRisk_iff.2 fun κ hκ ↦ ?_
  -- Step 1: push observations through `κ` and contract KL divergences by data processing.
  let Q' : Θ → Measure Y := fun θ ↦ (κ ∘ₖ P) θ
  let A : Θ → Set Y := fun θ ↦ {y : Y | ℓ θ y < ENNReal.ofReal L}
  have hA_meas : ∀ θ ∈ S, MeasurableSet (A θ) :=
    fun θ hθ ↦ measurableSet_lt (hmeas θ hθ) measurable_const
  have hkl_le : ∀ θ, klDiv (Q' θ) (Q' θ₀) ≤ klDiv (P θ) (P θ₀) :=
    fun θ ↦ klDiv_comp_right_le (P θ) (P θ₀) κ
  have hkl'_fin : ∀ θ ∈ S.erase θ₀, klDiv (Q' θ) (Q' θ₀) ≠ ⊤ :=
    fun θ hθ ↦ ne_top_of_le_ne_top (hkl θ hθ) (hkl_le θ)
  have hm_pos : (0 : ℝ) < (S.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  have hlog_pos : 0 < Real.log S.card := Real.log_pos (by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith)
  have hd_le : (∑ θ ∈ S.erase θ₀, (klDiv (Q' θ) (Q' θ₀)).toReal) / ((S.card : ℝ) - 1) ≤
      (∑ θ ∈ S.erase θ₀, (klDiv (P θ) (P θ₀)).toReal) / ((S.card : ℝ) - 1) :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun θ hθ ↦ ENNReal.toReal_mono (hkl θ hθ) (hkl_le θ))
      hm_pos.le
  -- Step 2: apply Birgé's multi-event lower bound to the disjoint sublevel events `(A θ)_{θ ∈ S}`.
  have hbirge := InformationTheory.birge_max_compl_measureReal_ge_avg
    hS hθ₀ hsep.pairwiseDisjoint_sublevel hA_meas (fun _ _ ↦ inferInstance) hkl'_fin
  obtain ⟨θ, hθ, hθ_sup⟩ :=
    Finset.exists_mem_eq_sup' ⟨θ₀, hθ₀⟩ (fun θ ↦ (Q' θ).real (A θ)ᶜ)
  have hB_le : min (1 / (2 * Real.exp 1 + 1))
      (1 - ((∑ θ ∈ S.erase θ₀, (klDiv (P θ) (P θ₀)).toReal) / ((S.card : ℝ) - 1)) /
        Real.log S.card) ≤ (Q' θ).real (A θ)ᶜ := by
    refine (min_le_min_left _ ?_).trans (hbirge.trans_eq hθ_sup)
    gcongr
  -- Step 3: convert the complement probability bound into `estimatorRisk ℓ P κ θ` via Markov.
  have heq : ENNReal.ofReal (L * (Q' θ).real (A θ)ᶜ) = ENNReal.ofReal L * (Q' θ) (A θ)ᶜ := by
    rw [ENNReal.ofReal_mul hL, ofReal_measureReal]
  have hmk : ENNReal.ofReal L * (Q' θ) (A θ)ᶜ ≤ estimatorRisk ℓ P κ θ := by
    rw [estimatorRisk_def, ← lintegral_indicator_const (hA_meas θ hθ).compl]
    exact lintegral_mono fun y ↦ by
      by_cases hy : y ∈ (A θ)ᶜ
      · rw [Set.indicator_of_mem hy]; exact not_lt.1 hy
      · rw [Set.indicator_of_notMem hy]; exact zero_le
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB_le hL)).trans
    ((heq.trans_le hmk).trans (le_iSup (estimatorRisk ℓ P κ) θ))

/-- **Birgé's minimax risk lower bound**: if `S : Finset Θ` (`2 ≤ S.card`) is `L`-loss-separated
(`0 ≤ L`) with anchor `θ₀ ∈ S`, measurable losses `ℓ θ` (`θ ∈ S`), and
`klDiv (P θ) (P θ₀) ≤ ENNReal.ofReal β` (`0 ≤ β`) for all `θ ∈ S` with `θ ≠ θ₀`, then
`ENNReal.ofReal (L * min (1 / (2 * exp 1 + 1)) (1 - β / log S.card)) ≤ minimaxRisk ℓ P`, removing
the additive `log 2` penalty of `fano_minimaxRisk_lower_bound_of_klDiv_le` up to the cap
`1 / (2 * exp 1 + 1)`. -/
theorem birge_minimaxRisk_lower_bound_of_klDiv_le (hS : 2 ≤ S.card) (hL : 0 ≤ L)
    (hsep : IsPairwiseLossSeparated ℓ (ENNReal.ofReal L) (S : Set Θ))
    (hmeas : ∀ θ ∈ S, Measurable (ℓ θ)) {θ₀ : Θ} (hθ₀ : θ₀ ∈ S) {β : ℝ} (hβ : 0 ≤ β)
    (hkl : ∀ θ ∈ S, θ ≠ θ₀ → klDiv (P θ) (P θ₀) ≤ ENNReal.ofReal β) :
    ENNReal.ofReal (L * min (1 / (2 * Real.exp 1 + 1)) (1 - β / Real.log S.card)) ≤
      minimaxRisk ℓ P := by
  classical
  have hkl_er : ∀ θ ∈ S.erase θ₀, klDiv (P θ) (P θ₀) ≤ ENNReal.ofReal β :=
    fun θ hθ ↦ hkl θ (Finset.mem_of_mem_erase hθ) (Finset.ne_of_mem_erase hθ)
  have hkl_fin : ∀ θ ∈ S.erase θ₀, klDiv (P θ) (P θ₀) ≠ ⊤ :=
    fun θ hθ ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hkl_er θ hθ)
  have hm_eq : ((S.erase θ₀).card : ℝ) = (S.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hθ₀, Nat.cast_sub (by omega), Nat.cast_one]
  have hm_pos : (0 : ℝ) < (S.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith
  have hlog_pos : 0 < Real.log S.card := Real.log_pos (by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
    linarith)
  have hd_le : (∑ θ ∈ S.erase θ₀, (klDiv (P θ) (P θ₀)).toReal) / ((S.card : ℝ) - 1) ≤ β := by
    rw [div_le_iff₀ hm_pos]
    calc ∑ θ ∈ S.erase θ₀, (klDiv (P θ) (P θ₀)).toReal
        ≤ ∑ _θ ∈ S.erase θ₀, β := Finset.sum_le_sum fun θ hθ ↦ by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkl_er θ hθ)
          rwa [ENNReal.toReal_ofReal hβ] at this
      _ = β * ((S.card : ℝ) - 1) := by simp [hm_eq, mul_comm]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_min_left _ ?_) hL)).trans
    (birge_minimaxRisk_lower_bound hS hL hsep hmeas hθ₀ hkl_fin)
  gcongr

end BirgeMinimaxRisk

/-! ### Binary witnesses on `Measure Bool` contrasting Birgé with Fano at `|I| = 2` -/

section Witnesses

/-- Binary minimax witness at `|S| = 2` and `β = 0`: for indistinguishable observations
`Kernel.const Bool (Measure.dirac false)` under `boolZeroOneLoss`, Birgé's minimax lower bound
yields `ENNReal.ofReal (1 / (2 * exp 1 + 1)) > ENNReal.ofReal (1 / 7) > 0`, whereas Fano's bound
`1 - (0 + log 2) / log 2 = 0` is trivial. -/
theorem birge_minimaxRisk_const_boolZeroOneLoss_ge :
    ENNReal.ofReal (1 / 7) < ENNReal.ofReal (1 / (2 * Real.exp 1 + 1)) ∧
      ENNReal.ofReal (1 / (2 * Real.exp 1 + 1)) ≤
        minimaxRisk boolZeroOneLoss (Kernel.const Bool (Measure.dirac false)) := by
  have he_pos : 0 < 1 / (2 * Real.exp 1 + 1) :=
    div_pos zero_lt_one (by linarith [Real.exp_pos 1])
  refine ⟨(ENNReal.ofReal_lt_ofReal_iff he_pos).2
    one_div_seven_lt_one_div_two_mul_exp_one_add_one, ?_⟩
  have hsep : IsPairwiseLossSeparated boolZeroOneLoss (ENNReal.ofReal 1)
      ((Finset.univ : Finset Bool) : Set Bool) := by
    rw [ENNReal.ofReal_one, isPairwiseLossSeparated_iff]
    intro b₀ _ b₁ _ hne y
    cases b₀ <;> cases b₁ <;> cases y <;> simp_all [boolZeroOneLoss_def]
  have hbirge := birge_minimaxRisk_lower_bound_of_klDiv_le
    (P := Kernel.const Bool (Measure.dirac false)) (ℓ := boolZeroOneLoss)
    (S := Finset.univ) (L := 1) (θ₀ := false) (β := 0)
    (by decide) zero_le_one hsep (fun _ _ _ _ ↦ trivial) (Finset.mem_univ false) le_rfl
    (fun θ _ _ ↦ by simp)
  rw [one_mul, zero_div, sub_zero, min_eq_left] at hbirge
  · exact hbirge
  · refine div_le_one_of_le₀ ?_ (by positivity)
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    linarith

/-- Non-degenerate binary selector witness on `Measure Bool` with strictly positive finite
divergence: there exist probability measures `P : Bool → Measure Bool` such that
`0 < klDiv (P true) (P false) < ⊤`, Fano's binary factor
`max (1 - ((klDiv (P true) (P false)).toReal + log 2) / log 2) 0` vanishes, yet Birgé's lower
bound `min (1 / (2 * exp 1 + 1)) (1 - (klDiv (P true) (P false)).toReal / log 2)` is strictly
positive and bounds the worst-case error of every selector `hatG : Bool → Bool`. -/
theorem exists_measure_bool_pos_klDiv_birge_pos :
    ∃ P : Bool → Measure Bool,
      (∀ b, IsProbabilityMeasure (P b)) ∧
      0 < klDiv (P true) (P false) ∧ klDiv (P true) (P false) < ⊤ ∧
      max (1 - ((klDiv (P true) (P false)).toReal + Real.log 2) / Real.log 2) 0 = 0 ∧
      0 < min (1 / (2 * Real.exp 1 + 1))
        (1 - (klDiv (P true) (P false)).toReal / Real.log 2) ∧
      ∀ hatG : Bool → Bool,
        min (1 / (2 * Real.exp 1 + 1))
          (1 - (klDiv (P true) (P false)).toReal / Real.log 2) ≤
          (Finset.univ : Finset Bool).sup' ⟨false, Finset.mem_univ _⟩
            (fun b ↦ (P b).real {x : Bool | hatG x ≠ b}) := by
  -- Step 1: witness with `Bernoulli (1 / 4)` vs `Bernoulli (1 / 2)` on `Bool`.
  let p₁ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Bool → Measure Bool := fun b ↦
    if b then bernoulliMeasure true false p₁ else bernoulliMeasure true false p₀
  refine ⟨P, fun b ↦ by cases b <;> dsimp [P] <;> infer_instance, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : p₁ ≠ p₀ := by intro h; have := congrArg Subtype.val h; norm_num [p₁, p₀] at this
    change 0 < klDiv (bernoulliMeasure true false p₁) (bernoulliMeasure true false p₀)
    rw [← binaryKL_def]
    exact pos_iff_ne_zero.2 (binaryKL_eq_zero_iff.not.2 hne)
  · change klDiv (bernoulliMeasure true false p₁) (bernoulliMeasure true false p₀) < ⊤
    rw [← binaryKL_def, lt_top_iff_ne_top]
    exact binaryKL_ne_top_of_pos_of_lt_one p₁ (by norm_num [p₀]) (by norm_num [p₀])
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hd_nonneg : 0 ≤ (klDiv (P true) (P false)).toReal := ENNReal.toReal_nonneg
    have hle : 1 - ((klDiv (P true) (P false)).toReal + Real.log 2) / Real.log 2 ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hlog2, one_mul]
      linarith
    exact max_eq_right hle
  · -- Step 2: evaluate `klDiv (P true) (P false) = log 2 - binEntropy (1 / 4) < log 2`.
    have hc_pos : 0 < 1 / (2 * Real.exp 1 + 1) :=
      div_pos zero_lt_one (by linarith [Real.exp_pos 1])
    refine lt_min hc_pos ?_
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hkl_eq : klDiv (P true) (P false) =
        ENNReal.ofReal (Real.log 2 - Real.binEntropy (1 / 4 : ℝ)) := by
      change klDiv (bernoulliMeasure true false p₁) (bernoulliMeasure true false p₀) = _
      rw [← binaryKL_def, binaryKL_of_pos_of_lt_one p₁ (by norm_num [p₀]) (by norm_num [p₀])]
      congr 1
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp only [Real.negMulLog, p₁, p₀]
      have h14 : (1 / 4 : ℝ) / (1 / 2) = (1 / 4 : ℝ) * 2 := by norm_num
      have h34 : (1 - (1 / 4 : ℝ)) / (1 - (1 / 2 : ℝ)) = (1 - (1 / 4 : ℝ)) * 2 := by norm_num
      rw [h14, h34, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hbe_pos : 0 < Real.binEntropy (1 / 4 : ℝ) :=
      Real.binEntropy_pos (by norm_num) (by norm_num)
    have hbe_le : Real.binEntropy (1 / 4 : ℝ) ≤ Real.log 2 := Real.binEntropy_le_log_two
    have htoReal : (klDiv (P true) (P false)).toReal =
        Real.log 2 - Real.binEntropy (1 / 4 : ℝ) := by
      rw [hkl_eq, ENNReal.toReal_ofReal (sub_nonneg.2 hbe_le)]
    rw [htoReal, sub_pos, div_lt_one hlog2]
    linarith
  · -- Step 3: apply `birge_selector_max_error_ge` uniformly over all `hatG : Bool → Bool`.
    intro hatG
    have hfin : klDiv (P true) (P false) ≠ ⊤ := by
      change klDiv (bernoulliMeasure true false p₁) (bernoulliMeasure true false p₀) ≠ ⊤
      rw [← binaryKL_def]
      exact binaryKL_ne_top_of_pos_of_lt_one p₁ (by norm_num [p₀]) (by norm_num [p₀])
    have h := birge_selector_max_error_ge (I := (Finset.univ : Finset Bool))
      (i₀ := false) (G := id) (hatG := hatG) (P := P)
      (β := (klDiv (P true) (P false)).toReal)
      (by decide) (Finset.mem_univ false) Function.injective_id.injOn
      (fun b _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)
      (fun b _ ↦ by cases b <;> dsimp [P] <;> infer_instance)
      ENNReal.toReal_nonneg (fun b hb ↦ by
        have hbt : b = true := by
          rcases b with _ | _
          · simp at hb
          · rfl
        rw [hbt, ENNReal.ofReal_toReal hfin])
    simpa using h

end Witnesses

end ProbabilityTheory
