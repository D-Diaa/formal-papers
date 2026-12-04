/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Relative-Entropy Event-Probability Comparison Bounds

This module establishes the Butkovsky–Kulik–Scheutzow relative-entropy event-probability lower
bound and its consequences on arbitrary measurable spaces. Starting from elementary lower bounds on
binary Shannon entropy, we derive a scalar comparison inequality for `InformationTheory.binaryKL`,
lift it to general probability measures via event data-processing contraction
`InformationTheory.binaryKL_measureReal_le_klDiv`, and deduce explicit exponential lower bounds and
uniform family infimum bounds on event probabilities under finite relative-entropy budgets.

## Main results

* `InformationTheory.neg_log_two_le_mul_log_add`: elementary binary entropy lower bound
  `-Real.log 2 ≤ (p : ℝ) * Real.log p + (1 - p) * Real.log (1 - p)` on `unitInterval`.
* `InformationTheory.neg_log_two_le_mul_log`: single-term lower bound
  `-Real.log 2 ≤ x * Real.log x` on `Set.Icc (0 : ℝ) 1`.
* `InformationTheory.div_sub_div_binaryKL_le`: scalar Butkovsky–Kulik–Scheutzow event comparison
  for `InformationTheory.binaryKL`.
* `InformationTheory.measureReal_ge_div_sub_klDiv`,
  `InformationTheory.measureReal_ge_div_sub_klDiv_nat`: general and natural-number-scaled
  relative-entropy lower bounds on `ν.real s` in terms of `μ.real s` and `klDiv μ ν`.
* `InformationTheory.measureReal_ge_div_two_mul_exp_of_klDiv_le`,
  `InformationTheory.measureReal_ge_inv_four_mul_exp_of_klDiv_le`: explicit exponential lower
  bounds on `ν.real s` under a relative-entropy budget `klDiv μ ν ≤ ENNReal.ofReal C` and event
  mass lower bound `r ≤ μ.real s` (including the `r = 1 / 2` specialization).
* `InformationTheory.le_iInf_measureReal_of_klDiv_le`: uniform infimum lower bound over a nonempty
  family of probability-measure pairs.
* `InformationTheory.exists_bernoulliMeasure_eventComparison_strict`,
  `InformationTheory.exists_dirac_klDiv_top_eventComparison_sharp`: strict-inequality and
  infinite-divergence sharpness examples on `Bool`.

## References

* O. Butkovsky, A. Kulik, and M. Scheutzow, *Generalized couplings and ergodic rates for SPDEs
  and other Markov models*, Ann. Appl. Probab. **30** (2020), no. 1, 1–39.
* I. Sason and S. Verdú, *$f$-Divergence Inequalities*, IEEE Trans. Inform. Theory **62** (2016),
  doi:10.1109/TIT.2016.2603151.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN 978-0-521-19681-9.

## Tags

Kullback-Leibler divergence, binary KL, event comparison, Butkovsky-Kulik-Scheutzow, lower bound
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Elementary binary entropy and scalar comparison bounds -/

section BinaryEntropy

private lemma mul_log_div_half {u : ℝ} (hu : 0 ≤ u) :
    u * Real.log (u / (2 : ℝ)⁻¹) = u * Real.log u + u * Real.log 2 := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  · rw [Real.log_div hu_pos.ne' (by norm_num), Real.log_inv]
    ring

/-- Elementary binary entropy lower bound: for every `p : unitInterval`,
`-Real.log 2 ≤ (p : ℝ) * Real.log p + (1 - p) * Real.log (1 - p)`. -/
theorem neg_log_two_le_mul_log_add (p : unitInterval) :
    -Real.log 2 ≤ (p : ℝ) * Real.log p + (1 - (p : ℝ)) * Real.log (1 - (p : ℝ)) := by
  let q : unitInterval := ⟨(2 : ℝ)⁻¹, by norm_num, by norm_num⟩
  have hkl : binaryKL p q = ENNReal.ofReal
      ((p : ℝ) * Real.log ((p : ℝ) / (2 : ℝ)⁻¹) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (2 : ℝ)⁻¹))) :=
    binaryKL_of_pos_of_lt_one p (q := q) (by norm_num [q]) (by norm_num [q])
  have hval : (p : ℝ) * Real.log ((p : ℝ) / (2 : ℝ)⁻¹) +
      (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (2 : ℝ)⁻¹)) =
      (p : ℝ) * Real.log p + (1 - (p : ℝ)) * Real.log (1 - (p : ℝ)) + Real.log 2 := by
    have h12 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [mul_log_div_half (unitInterval.nonneg p), h12,
      mul_log_div_half (sub_nonneg.mpr (unitInterval.le_one p))]
    ring
  have hnonneg : 0 ≤ (p : ℝ) * Real.log p + (1 - (p : ℝ)) * Real.log (1 - (p : ℝ)) +
      Real.log 2 := by
    by_contra hneg
    push Not at hneg
    have hkl0 : binaryKL p q = 0 := by
      rw [hkl, hval, ENNReal.ofReal_eq_zero]
      exact hneg.le
    have hpq : p = q := binaryKL_eq_zero_iff.mp hkl0
    have hpval : (p : ℝ) = (2 : ℝ)⁻¹ := congrArg Subtype.val hpq
    rw [hpval] at hneg
    have h12 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [h12, Real.log_inv] at hneg
    linarith
  linarith

/-- Single-term lower bound for `x * Real.log x` on `[0, 1]`: for every `x ∈ Set.Icc (0 : ℝ) 1`,
`-Real.log 2 ≤ x * Real.log x`. -/
theorem neg_log_two_le_mul_log {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    -Real.log 2 ≤ x * Real.log x := by
  have hbin := neg_log_two_le_mul_log_add ⟨x, hx⟩
  have hcomp : (1 - x) * Real.log (1 - x) ≤ 0 :=
    Real.mul_log_nonpos (sub_nonneg.mpr hx.2) (by linarith [hx.1])
  change -Real.log 2 ≤ x * Real.log x + (1 - x) * Real.log (1 - x) at hbin
  linarith

/-- **Scalar Butkovsky–Kulik–Scheutzow event comparison**: for all `p, q : unitInterval` with
`binaryKL p q ≠ ∞` and every real `N > 1`,
`(p : ℝ) / N - ((binaryKL p q).toReal + Real.log 2) / (N * Real.log N) ≤ (q : ℝ)`. -/
theorem div_sub_div_binaryKL_le {p q : unitInterval} {N : ℝ} (hN : 1 < N)
    (hfin : binaryKL p q ≠ ∞) :
    (p : ℝ) / N - ((binaryKL p q).toReal + Real.log 2) / (N * Real.log N) ≤ (q : ℝ) := by
  have hN_pos : 0 < N := zero_lt_one.trans hN
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdenom_pos : 0 < N * Real.log N := mul_pos hN_pos hlogN_pos
  by_cases hpq : (p : ℝ) ≤ N * (q : ℝ)
  · have hdiv_le : (p : ℝ) / N ≤ (q : ℝ) := (div_le_iff₀ hN_pos).mpr (by linarith)
    have hsub_nonneg : 0 ≤ ((binaryKL p q).toReal + Real.log 2) / (N * Real.log N) :=
      div_nonneg (add_nonneg ENNReal.toReal_nonneg hlog2_pos.le) hdenom_pos.le
    linarith
  · push Not at hpq
    have hq0 : 0 < (q : ℝ) := by
      by_contra hq_le
      push Not at hq_le
      have hq_eq : q = 0 := Subtype.ext (le_antisymm hq_le (unitInterval.nonneg q))
      have hp_pos : 0 < (p : ℝ) := by
        have hq0' : (q : ℝ) = 0 := congrArg Subtype.val hq_eq
        rw [hq0', mul_zero] at hpq
        exact hpq
      have hp_ne : p ≠ 0 := fun hp0 ↦ hp_pos.ne' (congrArg Subtype.val hp0)
      rw [hq_eq, binaryKL_zero_right, ite_eq_right hp_ne] at hfin
      exact hfin rfl
    have hq1 : (q : ℝ) < 1 := by
      have hp_le1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
      nlinarith
    have hkl_eq := binaryKL_of_pos_of_lt_one p hq0 hq1
    have hkl_ge : (p : ℝ) * Real.log N - Real.log 2 ≤ (binaryKL p q).toReal := by
      have hp_pos : 0 < (p : ℝ) := (mul_pos hN_pos hq0).trans hpq
      have hdiv_gt : N < (p : ℝ) / (q : ℝ) := (lt_div_iff₀ hq0).mpr hpq
      have hterm1 : (p : ℝ) * Real.log N ≤ (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hN_pos hdiv_gt.le) hp_pos.le
      have hterm2 : -Real.log 2 ≤
          (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) := by
        have h1p_mem : 1 - (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (unitInterval.le_one p), by linarith [unitInterval.nonneg p]⟩
        rcases h1p_mem.1.eq_or_lt with h1p0 | h1p_pos
        · rw [← h1p0, zero_mul]; exact neg_nonpos.mpr hlog2_pos.le
        · have h1q_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
          have h1q_le1 : 1 - (q : ℝ) ≤ 1 := by linarith [hq0]
          have hlog_ge : Real.log (1 - (p : ℝ)) ≤
              Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) := by
            rw [Real.log_div h1p_pos.ne' h1q_pos.ne']
            linarith [Real.log_nonpos h1q_pos.le h1q_le1]
          calc -Real.log 2 ≤ (1 - (p : ℝ)) * Real.log (1 - (p : ℝ)) :=
                neg_log_two_le_mul_log h1p_mem
            _ ≤ (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) :=
                mul_le_mul_of_nonneg_left hlog_ge h1p_pos.le
      have hsum_nonneg : 0 ≤ (p : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) +
          (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - (q : ℝ))) := by
        by_contra hneg
        push Not at hneg
        have hkl0 : binaryKL p q = 0 := by
          rw [hkl_eq, ENNReal.ofReal_eq_zero]
          exact hneg.le
        have hpq_eq : (p : ℝ) = (q : ℝ) := congrArg Subtype.val (binaryKL_eq_zero_iff.mp hkl0)
        nlinarith
      rw [hkl_eq, ENNReal.toReal_ofReal hsum_nonneg]
      linarith
    have hfrac_ge : (p : ℝ) / N ≤ ((binaryKL p q).toReal + Real.log 2) / (N * Real.log N) := by
      have h1 : (p : ℝ) * Real.log N ≤ (binaryKL p q).toReal + Real.log 2 := by linarith
      calc (p : ℝ) / N
          = ((p : ℝ) * Real.log N) / (N * Real.log N) := by
            rw [mul_div_mul_right _ _ hlogN_pos.ne']
        _ ≤ ((binaryKL p q).toReal + Real.log 2) / (N * Real.log N) :=
            div_le_div_of_nonneg_right h1 hdenom_pos.le
    linarith [hq0]

end BinaryEntropy

/-! ### Measure-space event-probability comparison bounds -/

section MeasureComparison

variable {α : Type*} [MeasurableSpace α]

/-- **Butkovsky–Kulik–Scheutzow relative-entropy event-comparison inequality**: for probability
measures `μ` and `ν` with `klDiv μ ν ≠ ∞`, every measurable event `s`, and every real `N > 1`,
`μ.real s / N - ((klDiv μ ν).toReal + Real.log 2) / (N * Real.log N) ≤ ν.real s`. -/
theorem measureReal_ge_div_sub_klDiv {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s)
    {N : ℝ} (hN : 1 < N) (hfin : klDiv μ ν ≠ ∞) :
    μ.real s / N - ((klDiv μ ν).toReal + Real.log 2) / (N * Real.log N) ≤ ν.real s := by
  let p : unitInterval := ⟨μ.real s, by simp⟩
  let q : unitInterval := ⟨ν.real s, by simp⟩
  have hle : binaryKL p q ≤ klDiv μ ν := binaryKL_measureReal_le_klDiv μ ν hs
  have hfin_bin : binaryKL p q ≠ ∞ := ne_top_of_le_ne_top hfin hle
  have htoReal : (binaryKL p q).toReal ≤ (klDiv μ ν).toReal := ENNReal.toReal_mono hfin hle
  have hdenom_pos : 0 < N * Real.log N := mul_pos (zero_lt_one.trans hN) (Real.log_pos hN)
  have hmono : ((binaryKL p q).toReal + Real.log 2) / (N * Real.log N) ≤
      ((klDiv μ ν).toReal + Real.log 2) / (N * Real.log N) :=
    div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
  have hbin := div_sub_div_binaryKL_le hN hfin_bin
  change μ.real s / N - ((binaryKL p q).toReal + Real.log 2) / (N * Real.log N) ≤ ν.real s at hbin
  linarith

/-- Natural-number specialization of `measureReal_ge_div_sub_klDiv` for `N : ℕ` with `2 ≤ N`. -/
theorem measureReal_ge_div_sub_klDiv_nat {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s)
    {N : ℕ} (hN : 2 ≤ N) (hfin : klDiv μ ν ≠ ∞) :
    μ.real s / (N : ℝ) - ((klDiv μ ν).toReal + Real.log 2) / ((N : ℝ) * Real.log (N : ℝ)) ≤
      ν.real s := by
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  exact measureReal_ge_div_sub_klDiv hs hN_gt hfin

/-- **Exponential relative-entropy event-probability lower bound**: if `μ, ν` are probability
measures with `klDiv μ ν ≤ ENNReal.ofReal C` (for `0 ≤ C`) and `s` is a measurable event with
`r ≤ μ.real s` (for `0 < r`), then
`r / (2 * Real.exp (2 * (C + Real.log 2) / r)) ≤ ν.real s`. -/
theorem measureReal_ge_div_two_mul_exp_of_klDiv_le {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s)
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hkl : klDiv μ ν ≤ ENNReal.ofReal C) (hμs : r ≤ μ.real s) :
    r / (2 * Real.exp (2 * (C + Real.log 2) / r)) ≤ ν.real s := by
  have hfin : klDiv μ ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hkl_real : (klDiv μ ν).toReal ≤ C := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal hC] at h
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_arg_pos : 0 < 2 * (C + Real.log 2) / r := by positivity
  set N : ℝ := Real.exp (2 * (C + Real.log 2) / r)
  have hN_gt : 1 < N := Real.one_lt_exp_iff.mpr hexp_arg_pos
  have hN_pos : 0 < N := zero_lt_one.trans hN_gt
  have hlogN : Real.log N = 2 * (C + Real.log 2) / r := Real.log_exp _
  have hbase := measureReal_ge_div_sub_klDiv hs hN_gt hfin
  have h1 : r / N ≤ μ.real s / N := div_le_div_of_nonneg_right hμs hN_pos.le
  have h2 : ((klDiv μ ν).toReal + Real.log 2) / (N * Real.log N) ≤ r / (2 * N) := by
    have hnum : (klDiv μ ν).toReal + Real.log 2 ≤ C + Real.log 2 := by linarith
    have hdenom_pos : 0 < N * Real.log N := mul_pos hN_pos (Real.log_pos hN_gt)
    have hstep1 : ((klDiv μ ν).toReal + Real.log 2) / (N * Real.log N) ≤
        (C + Real.log 2) / (N * Real.log N) :=
      div_le_div_of_nonneg_right hnum hdenom_pos.le
    have hstep2 : (C + Real.log 2) / (N * Real.log N) = r / (2 * N) := by
      rw [hlogN]
      have hClog_ne : C + Real.log 2 ≠ 0 := by linarith
      field_simp [hN_pos.ne', hr.ne', hClog_ne]
    linarith
  have h3 : r / (2 * N) = r / N - r / (2 * N) := by
    field_simp [hN_pos.ne']; ring
  linarith

/-- Specialization of `measureReal_ge_div_two_mul_exp_of_klDiv_le` to half-mass events
`1 / 2 ≤ μ.real s`: if `0 ≤ C` and `klDiv μ ν ≤ ENNReal.ofReal C`, then
`1 / (4 * Real.exp (4 * C + 4 * Real.log 2)) ≤ ν.real s`. -/
theorem measureReal_ge_inv_four_mul_exp_of_klDiv_le {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set α} (hs : MeasurableSet s)
    {C : ℝ} (hC : 0 ≤ C) (hkl : klDiv μ ν ≤ ENNReal.ofReal C) (hμs : (1 : ℝ) / 2 ≤ μ.real s) :
    1 / (4 * Real.exp (4 * C + 4 * Real.log 2)) ≤ ν.real s := by
  have h := measureReal_ge_div_two_mul_exp_of_klDiv_le hs (r := (1 : ℝ) / 2)
    (by norm_num) hC hkl hμs
  have harg : 2 * (C + Real.log 2) / ((1 : ℝ) / 2) = 4 * C + 4 * Real.log 2 := by ring
  rw [harg] at h
  have hlhs : ((1 : ℝ) / 2) / (2 * Real.exp (4 * C + 4 * Real.log 2)) =
      1 / (4 * Real.exp (4 * C + 4 * Real.log 2)) := by ring
  rwa [hlhs] at h

/-- Uniform infimum lower bound over a nonempty family `(μ i, ν i)` of probability measures:
if `∀ i, klDiv (μ i) (ν i) ≤ ENNReal.ofReal C` (with `0 ≤ C`) and `∀ i, r ≤ (μ i).real (s i)`
(with `0 < r`) on measurable events `s i`, then
`r / (2 * Real.exp (2 * (C + Real.log 2) / r)) ≤ ⨅ i, (ν i).real (s i)`. -/
theorem le_iInf_measureReal_of_klDiv_le {ι : Type*} [Nonempty ι]
    (μ ν : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (s : ι → Set α) (hs : ∀ i, MeasurableSet (s i))
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hkl : ∀ i, klDiv (μ i) (ν i) ≤ ENNReal.ofReal C)
    (hμs : ∀ i, r ≤ (μ i).real (s i)) :
    r / (2 * Real.exp (2 * (C + Real.log 2) / r)) ≤ ⨅ i, (ν i).real (s i) :=
  le_ciInf fun i ↦ measureReal_ge_div_two_mul_exp_of_klDiv_le (hs i) hr hC (hkl i) (hμs i)

end MeasureComparison

/-! ### Concrete sharpness examples on `Bool` -/

section Examples

/-- Concrete strict-inequality example on `Bool`: there exist distinct probability measures `μ, ν`
on `Bool` with `0 < klDiv μ ν`, `klDiv μ ν < ∞`, `klDiv μ ν ≤ ENNReal.ofReal (Real.log 2)`, and
`μ.real {true} = 1 / 2` for which the explicit lower bound holds strictly. -/
theorem exists_bernoulliMeasure_eventComparison_strict :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < klDiv μ ν ∧ klDiv μ ν < ∞ ∧ klDiv μ ν ≤ ENNReal.ofReal (Real.log 2) ∧
      μ.real {true} = (1 : ℝ) / 2 ∧
      1 / (4 * Real.exp (4 * Real.log 2 + 4 * Real.log 2)) < ν.real {true} := by
  let p : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨(1 : ℝ) / 4, by norm_num, by norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let ν : Measure Bool := bernoulliMeasure true false q
  refine ⟨μ, ν, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show klDiv μ ν = binaryKL p q from (binaryKL_def p q).symm,
      pos_iff_ne_zero, ne_eq, binaryKL_eq_zero_iff]
    intro h
    have hval := congrArg Subtype.val h
    norm_num [p, q] at hval
  · rw [show klDiv μ ν = binaryKL p q from (binaryKL_def p q).symm]
    exact (binaryKL_ne_top_of_pos_of_lt_one p (q := q) (by norm_num [q]) (by norm_num [q])).lt_top
  · rw [show klDiv μ ν = binaryKL p q from (binaryKL_def p q).symm,
      binaryKL_of_pos_of_lt_one p (q := q) (by norm_num [q]) (by norm_num [q])]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (p : ℝ) / (q : ℝ) = 2 := by norm_num [p, q]
    have h2 : (1 - (p : ℝ)) / (1 - (q : ℝ)) = 2 / 3 := by norm_num [p, q]
    have hlog23 : Real.log (2 / 3) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    rw [h1, h2]
    change ((1 : ℝ) / 2) * Real.log 2 + (1 - (1 : ℝ) / 2) * Real.log (2 / 3) ≤ Real.log 2
    nlinarith
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl
      (by simp)
  · have hνtrue : ν.real {true} = (1 : ℝ) / 4 :=
      bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)
    rw [hνtrue]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp_gt : (1 : ℝ) < Real.exp (4 * Real.log 2 + 4 * Real.log 2) :=
      Real.one_lt_exp_iff.mpr (by linarith)
    have hdenom_pos : 0 < 4 * Real.exp (4 * Real.log 2 + 4 * Real.log 2) := by positivity
    rw [div_lt_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 4)]
    linarith

/-- Sharpness example on `Bool` showing that the finite-divergence hypothesis cannot be omitted:
`μ = Measure.dirac true` and `ν = Measure.dirac false` satisfy `1 / 2 ≤ μ.real {true}` and
`klDiv μ ν = ∞`, while `ν.real {true} = 0 < 1 / (4 * Real.exp (4 * 0 + 4 * Real.log 2))`. -/
theorem exists_dirac_klDiv_top_eventComparison_sharp :
    ∃ μ ν : Measure Bool, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      klDiv μ ν = ∞ ∧ (1 : ℝ) / 2 ≤ μ.real {true} ∧
      ν.real {true} < 1 / (4 * Real.exp (4 * 0 + 4 * Real.log 2)) := by
  refine ⟨Measure.dirac true, Measure.dirac false, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · exact klDiv_eq_top_of_measureReal_eq_one_of_measureReal_eq_zero (measurableSet_singleton true)
      (by simp) (by simp)
  · simp only [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton true),
      Set.mem_singleton_iff, Set.indicator_of_mem]
    norm_num
  · simp only [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton true),
      Set.mem_singleton_iff, Bool.false_eq_true, Set.indicator_of_notMem,
      not_false_eq_true, ENNReal.toReal_zero]
    positivity

end Examples

end InformationTheory
