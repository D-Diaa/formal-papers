/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.UnitarySiegelWeil.RallisInner.DiscreteThetaNorm
public import PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula.ColmezFaltingsHeight

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bargmann–Fock Weighted Stirling Asymptotics and Five-Way CM-Period Sub-Order Cancellation

Building directly on `DiscreteThetaNorm` (`ArchimedeanThetaJetDatum`, `archimedeanJetFactorial`,
`discreteSeries_thetaJet_archimedean_opNorm_le`), `ChowlaSelbergPeriod`, and `ColmezFaltingsHeight`,
this module establishes non-asymptotic Robbins–Stirling expansions for multi-place weighted
Bargmann–Fock jet log-factorials across `m` rank/weight steps and proves exact five-way
cancellation of all sub-order transcendental constants — simultaneously eliminating `log (2 * π)`
and `(1 / 2) * log |dK|` across all `m` steps — unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* **Section 1 (Robbins–Stirling Bounds & Weighted Bargmann–Fock Log-Asymptotic)**:
  `stirlingLeadTerm`, `stirlingRemainder`, `robbinsStirling_log_factorial_twoSided`,
  `bargmannFockWeightedLogSum`, `bargmannFockStirlingLead`, `bargmannFockStirlingError`,
  `cumulativeStepWeight`, main theorem `bargmannFock_weightedStirling_log_asymptotic`, and
  `log_archimedeanJetFactorial_stirling_twoSided`.
* **Section 2 (Five-Way CM-Period & Sub-Order Stirling Cancellation)**:
  the five sub-order terms `stirlingTwoPiSubOrder`, `siegelWeilTwoPiFactor`,
  `dedekindRootDiscrFactor`, `cmPeriodPowerFactor`, `colmezLogDerivFactor`, their totals
  `fiveWaySubOrderSum` and `fiveWayAssembledLogSum`, step-by-step telescoping
  `fiveWaySubOrderSum_step_increment`, and main theorem
  `fiveWay_cmPeriod_subOrder_stirling_cancellation` (including direct Colmez Faltings-height
  compatibility).
* **Section 3 (Coupling to Discrete-Series Theta-Jet Operator Norms)**:
  `discreteSeries_thetaJet_stirling_cmPeriod_log_opNorm_le` and
  `discreteSeries_thetaJet_multiStep_stirling_cancel_bound`.
* **Section 4 (Closed `0`-Binder Numerical Ground Witnesses & 5-Mode Drop-One Sharpness)**:
  exact closed evaluations for `dK = -3, -4, -7, -8` and a `5`-mode drop-one sharpness suite
  establishing unbounded divergence whenever any one of the five terms or arithmetic hypotheses is
  dropped or miscalibrated.

## References

* V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform,
  Part I*, Comm. Pure Appl. Math. **14** (1961), no. 3, 187–214.
* H. Robbins, *A remark on Stirling's formula*, Amer. Math. Monthly **62** (1955), no. 1, 26–29.
* S. Chowla and A. Selberg, *On Epstein's zeta-function*, J. Reine Angew. Math. **227** (1967),
  86–110.
* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*,
  Ann. of Math. (2) **138** (1993), no. 3, 625–683.
* J.-S. Li, *Singular unitary representations of classical groups*, Invent. Math. **97** (1989),
  no. 2, 237–255; J.-S. Li, *Nonvanishing theorems for the cohomology of certain arithmetic
  quotients*, J. Reine Angew. Math. **428** (1992), 177–217.
* A. Paul, *Howe correspondence for real unitary groups*, J. Funct. Anal. **159** (1998), no. 2,
  384–431; A. Paul, *On the Howe correspondence for symplectic-orthogonal dual pairs*,
  J. Funct. Anal. **228** (2005), no. 2, 270–310.
-/

public section

open scoped BigOperators
open Finset MeasureTheory
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula

namespace PaperLib.SiegelWeil

/-! ## Section 1: Robbins–Stirling Bounds & Weighted Bargmann–Fock Log-Asymptotic -/

section WeightedBargmannStirling

/-- Pure leading + half-logarithm Stirling term `n log n - n + (1 / 2) log n`, free of the
transcendental constant `(1 / 2) log (2 * π)`. -/
@[expose]
noncomputable def stirlingLeadTerm (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (n : ℝ)

/-- Robbins–Stirling remainder `log (n!) - (n log n - n + (1 / 2) log n + (1 / 2) log (2 * π))`. -/
@[expose]
noncomputable def stirlingRemainder (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - (stirlingLeadTerm n + (1 / 2 : ℝ) * Real.log (2 * Real.pi))

/-- **Exact Non-Asymptotic Robbins–Stirling Two-Sided Bounds** (Robbins 1955) for every `n ≥ 1`:
`0 ≤ stirlingRemainder n ≤ 1 / (12 * n)`, equivalently
`n log n - n + (1 / 2) log n + (1 / 2) log (2π) ≤ log (n!) ≤ ... + 1 / (12 n)`. -/
theorem robbinsStirling_log_factorial_twoSided {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ stirlingRemainder n ∧
      stirlingRemainder n ≤ 1 / (12 * (n : ℝ)) ∧
      stirlingLeadTerm n + (1 / 2 : ℝ) * Real.log (2 * Real.pi) ≤ Real.log (n.factorial : ℝ) ∧
      Real.log (n.factorial : ℝ) ≤
        stirlingLeadTerm n + (1 / 2 : ℝ) * Real.log (2 * Real.pi) + 1 / (12 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlow := Stirling.le_log_factorial_stirling (by omega : n ≠ 0)
  have hrem_eq : stirlingRemainder n =
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) := by
    unfold stirlingRemainder stirlingLeadTerm
    rw [Stirling.log_stirlingSeq_formula, Real.log_div (by positivity) (by positivity),
      Real.log_exp, Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    ring
  have hhi_diff : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤
      1 / (12 * (n : ℝ)) := by
    refine le_of_tendsto ((tendsto_const_nhds (x := Real.log (Stirling.stirlingSeq n))).sub
      ((Real.continuousAt_log (by positivity)).tendsto.comp
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat n))))
      (Filter.Eventually.of_forall fun N ↦ ?_)
    let f (j : ℕ) : ℝ := Real.log (Stirling.stirlingSeq (n + j))
    let g (j : ℕ) : ℝ := 1 / (12 * ((n + j : ℕ) : ℝ))
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦
      show f j - f (j + 1) ≤ g j - g (j + 1) by
        dsimp only [f, g]
        rw [← Nat.add_assoc]
        grw [Stirling.log_stirlingSeq_sdiff_le]
        push_cast
        field_simp [show (n : ℝ) + j ≠ 0 by positivity,
          show (n : ℝ) + j + 1 ≠ 0 by positivity]
        ring_nf
        rfl
    rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
    dsimp only [f, g] at hsum
    simp only [add_zero] at hsum
    dsimp only [Function.comp_apply]
    rw [Nat.add_comm N n]
    linarith [show (0 : ℝ) ≤ 1 / (12 * ((n + N : ℕ) : ℝ)) by positivity]
  have hrem_nn : 0 ≤ stirlingRemainder n := by
    unfold stirlingRemainder stirlingLeadTerm
    linarith
  have hrem_le : stirlingRemainder n ≤ 1 / (12 * (n : ℝ)) := by
    rw [hrem_eq]
    exact hhi_diff
  unfold stirlingRemainder at hrem_nn hrem_le
  exact ⟨by unfold stirlingRemainder; linarith, by unfold stirlingRemainder; linarith,
    by linarith, by linarith⟩

/-- Multi-place weighted Bargmann–Fock factorial log-sum across `m` rank/weight steps for
`D : ArchimedeanThetaJetDatum f`:
`∑ i : Fin f, ∑ j ∈ Icc 1 m, log ((D.w i + D.a + j - 1)!)`. -/
@[expose]
noncomputable def bargmannFockWeightedLogSum {f : ℕ}
    (D : ArchimedeanThetaJetDatum f) (m : ℕ) : ℝ :=
  ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m, Real.log (((D.w i + D.a + j - 1).factorial : ℕ) : ℝ)

/-- Pure Stirling leading + half-logarithm main term for `bargmannFockWeightedLogSum D m`, free of
both `log (2 * π)` and `log |dK|`. -/
@[expose]
noncomputable def bargmannFockStirlingLead {f : ℕ}
    (D : ArchimedeanThetaJetDatum f) (m : ℕ) : ℝ :=
  ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m, stirlingLeadTerm (D.w i + D.a + j - 1)

/-- Explicit Robbins–Stirling upper error budget across `f` archimedean places and `m` steps:
`∑ i : Fin f, ∑ j ∈ Icc 1 m, 1 / (12 * (D.w i + D.a + j - 1))`. -/
@[expose]
noncomputable def bargmannFockStirlingError {f : ℕ}
    (D : ArchimedeanThetaJetDatum f) (m : ℕ) : ℝ :=
  ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (12 * ((D.w i + D.a + j - 1 : ℕ) : ℝ))

/-- Cumulative archimedean step weight across `f` places and `m` steps:
`W(D, m) = ∑ i : Fin f, m * ((D.w i + D.a) + m / 2)`. -/
@[expose]
noncomputable def cumulativeStepWeight {f : ℕ}
    (D : ArchimedeanThetaJetDatum f) (m : ℕ) : ℝ :=
  ∑ i : Fin f, (m : ℝ) * (((D.w i + D.a : ℕ) : ℝ) + (m : ℝ) / 2)

/-- Zero-step vanishing of `cumulativeStepWeight`. -/
@[simp]
theorem cumulativeStepWeight_zero {f : ℕ} (D : ArchimedeanThetaJetDatum f) :
    cumulativeStepWeight D 0 = 0 := by
  unfold cumulativeStepWeight
  simp

/-- Exact single-step recurrence for `cumulativeStepWeight`:
`W(D, m + 1) = W(D, m) + ∑ i : Fin f, ((D.w i + D.a + m) + 1 / 2)`. -/
theorem cumulativeStepWeight_succ {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) :
    cumulativeStepWeight D (m + 1) =
      cumulativeStepWeight D m +
        ∑ i : Fin f, (((D.w i + D.a + m : ℕ) : ℝ) + 1 / 2) := by
  unfold cumulativeStepWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

private lemma sum_Icc_shift_real (c m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, ((c + j : ℕ) : ℝ) =
      (m : ℝ) * ((c : ℝ) + (m : ℝ) / 2) + (m : ℝ) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- **Exact Shifted-Sum Decomposition of `cumulativeStepWeight`**:
`∑ i : Fin f, ∑ j ∈ Icc 1 m, (D.w i + D.a + j) = cumulativeStepWeight D m + (f * m) / 2`. -/
theorem cumulativeStepWeight_add_half_eq_sum {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) :
    ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m, ((D.w i + D.a + j : ℕ) : ℝ) =
      cumulativeStepWeight D m + ((f : ℝ) * (m : ℝ)) / 2 := by
  unfold cumulativeStepWeight
  have hterm : ∀ i : Fin f,
      ∑ j ∈ Finset.Icc 1 m, ((D.w i + D.a + j : ℕ) : ℝ) =
        (m : ℝ) * (((D.w i + D.a : ℕ) : ℝ) + (m : ℝ) / 2) + (m : ℝ) / 2 := fun i ↦
    sum_Icc_shift_real (D.w i + D.a) m
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Uniform-weight specialization of `cumulativeStepWeight`: when `D.w i = k` for all `i`,
`W(D, m) = f * m * (k + D.a + m / 2)`. -/
theorem cumulativeStepWeight_const {f : ℕ} (D : ArchimedeanThetaJetDatum f) {k : ℕ}
    (hk : ∀ i : Fin f, D.w i = k) (m : ℕ) :
    cumulativeStepWeight D m =
      (f : ℝ) * (m : ℝ) * (((k + D.a : ℕ) : ℝ) + (m : ℝ) / 2) := by
  unfold cumulativeStepWeight
  have hcongr : ∑ i : Fin f, (m : ℝ) * (((D.w i + D.a : ℕ) : ℝ) + (m : ℝ) / 2) =
      ∑ _i : Fin f, (m : ℝ) * (((k + D.a : ℕ) : ℝ) + (m : ℝ) / 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hk i]
  rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Weighted Bargmann–Fock Stirling Log-Asymptotic Theorem** (Bargmann 1961; Robbins 1955):
for every `D : ArchimedeanThetaJetDatum f` with positive shifted place weights
`∀ i, 1 ≤ D.w i + D.a` and every step count `m : ℕ`:
1. `bargmannFockWeightedLogSum D m` decomposes identically as
   `bargmannFockStirlingLead D m + ((f * m) / 2) * log (2π) + ∑ i, ∑ j, stirlingRemainder (...)`;
2. it satisfies the exact non-asymptotic two-sided Robbins–Stirling sandwich with upper error
   `bargmannFockStirlingError D m`; and
3. for any uniform lower weight floor `1 ≤ w₀ ≤ D.w i + D.a`, the error decays at least as
   `(f * m) / (12 * w₀)`. -/
theorem bargmannFock_weightedStirling_log_asymptotic {f : ℕ}
    (D : ArchimedeanThetaJetDatum f) (hw : ∀ i : Fin f, 1 ≤ D.w i + D.a) (m : ℕ) :
    bargmannFockWeightedLogSum D m =
        bargmannFockStirlingLead D m +
          ((f : ℝ) * (m : ℝ) / 2) * Real.log (2 * Real.pi) +
          ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m, stirlingRemainder (D.w i + D.a + j - 1) ∧
      bargmannFockStirlingLead D m + ((f : ℝ) * (m : ℝ) / 2) * Real.log (2 * Real.pi) ≤
        bargmannFockWeightedLogSum D m ∧
      bargmannFockWeightedLogSum D m ≤
        bargmannFockStirlingLead D m + ((f : ℝ) * (m : ℝ) / 2) * Real.log (2 * Real.pi) +
          bargmannFockStirlingError D m ∧
      (∀ w₀ : ℕ, 1 ≤ w₀ → (∀ i : Fin f, w₀ ≤ D.w i + D.a) →
        bargmannFockStirlingError D m ≤ ((f : ℝ) * (m : ℝ)) / (12 * (w₀ : ℝ))) := by
  have hconst_sum : ∑ _i : Fin f, ∑ _j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) * Real.log (2 * Real.pi) =
      ((f : ℝ) * (m : ℝ) / 2) * Real.log (2 * Real.pi) := by
    simp only [Finset.sum_const, Nat.card_Icc, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hcard]
    ring
  have hdecomp : bargmannFockWeightedLogSum D m =
      bargmannFockStirlingLead D m + ((f : ℝ) * (m : ℝ) / 2) * Real.log (2 * Real.pi) +
        ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m, stirlingRemainder (D.w i + D.a + j - 1) := by
    unfold bargmannFockWeightedLogSum bargmannFockStirlingLead
    rw [← hconst_sum]
    have hpt : ∀ i : Fin f, ∀ j ∈ Finset.Icc 1 m,
        Real.log (((D.w i + D.a + j - 1).factorial : ℕ) : ℝ) =
          (stirlingLeadTerm (D.w i + D.a + j - 1) + (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
            stirlingRemainder (D.w i + D.a + j - 1) := by
      intro i j _
      unfold stirlingRemainder
      ring
    calc ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m, Real.log (((D.w i + D.a + j - 1).factorial : ℕ) : ℝ)
        = ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m,
            ((stirlingLeadTerm (D.w i + D.a + j - 1) + (1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
              stirlingRemainder (D.w i + D.a + j - 1)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hpt i j hj
      _ = _ := by
          simp_rw [Finset.sum_add_distrib]
  have hrem_nn : 0 ≤ ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m,
      stirlingRemainder (D.w i + D.a + j - 1) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hge : 1 ≤ D.w i + D.a + j - 1 := by have := hw i; omega
    exact (robbinsStirling_log_factorial_twoSided hge).1
  have hrem_le : ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m,
        stirlingRemainder (D.w i + D.a + j - 1) ≤ bargmannFockStirlingError D m := by
    unfold bargmannFockStirlingError
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hge : 1 ≤ D.w i + D.a + j - 1 := by have := hw i; omega
    exact (robbinsStirling_log_factorial_twoSided hge).2.1
  refine ⟨hdecomp, by linarith, by linarith, ?_⟩
  intro w₀ hw₀ hfloor
  unfold bargmannFockStirlingError
  have hle_each : ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m,
        (1 : ℝ) / (12 * ((D.w i + D.a + j - 1 : ℕ) : ℝ)) ≤
      ∑ _i : Fin f, ∑ _j ∈ Finset.Icc 1 m, (1 : ℝ) / (12 * (w₀ : ℝ)) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hle_nat : w₀ ≤ D.w i + D.a + j - 1 := by have := hfloor i; omega
    have hw0_pos : (0 : ℝ) < 12 * (w₀ : ℝ) := by positivity
    have hden_le : 12 * (w₀ : ℝ) ≤ 12 * ((D.w i + D.a + j - 1 : ℕ) : ℝ) := by
      gcongr
    exact one_div_le_one_div_of_le hw0_pos hden_le
  refine hle_each.trans_eq ?_
  simp only [Finset.sum_const, Nat.card_Icc, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.add_sub_cancel m 1]
  ring

/-- **Pointwise `(1 / 2) log (2π)` Cancellation for `archimedeanJetFactorial`**:
when `∀ i, 1 ≤ D.w i`, taking `Real.log (archimedeanJetFactorial D)` cancels the Stirling
`(1 / 2) log (2π)` constants term-by-term between `(D.w i + D.a)!` and `(D.w i)!`. -/
theorem log_archimedeanJetFactorial_stirling_twoSided {f : ℕ}
    (D : ArchimedeanThetaJetDatum f) (hw : ∀ i : Fin f, 1 ≤ D.w i) :
    (∑ i : Fin f, (stirlingLeadTerm (D.w i + D.a) - stirlingLeadTerm (D.w i))) -
          (∑ i : Fin f, (1 : ℝ) / (12 * (D.w i : ℝ))) ≤
        Real.log (archimedeanJetFactorial D) ∧
      Real.log (archimedeanJetFactorial D) ≤
        (∑ i : Fin f, (stirlingLeadTerm (D.w i + D.a) - stirlingLeadTerm (D.w i))) +
          (∑ i : Fin f, (1 : ℝ) / (12 * ((D.w i + D.a : ℕ) : ℝ))) := by
  rw [log_archimedeanJetFactorial D]
  have hlo : ∑ i : Fin f, ((stirlingLeadTerm (D.w i + D.a) - stirlingLeadTerm (D.w i)) -
        (1 : ℝ) / (12 * (D.w i : ℝ))) ≤
      ∑ i : Fin f, (Real.log (((D.w i + D.a).factorial : ℕ) : ℝ) -
        Real.log (((D.w i).factorial : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := robbinsStirling_log_factorial_twoSided (Nat.le_trans (hw i) (Nat.le_add_right _ D.a))
    have h2 := robbinsStirling_log_factorial_twoSided (hw i)
    linarith [h1.2.2.1, h2.2.2.2]
  have hhi : ∑ i : Fin f, (Real.log (((D.w i + D.a).factorial : ℕ) : ℝ) -
        Real.log (((D.w i).factorial : ℕ) : ℝ)) ≤
      ∑ i : Fin f, ((stirlingLeadTerm (D.w i + D.a) - stirlingLeadTerm (D.w i)) +
        (1 : ℝ) / (12 * ((D.w i + D.a : ℕ) : ℝ))) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := robbinsStirling_log_factorial_twoSided (Nat.le_trans (hw i) (Nat.le_add_right _ D.a))
    have h2 := robbinsStirling_log_factorial_twoSided (hw i)
    linarith [h1.2.2.2, h2.2.2.1]
  rw [Finset.sum_sub_distrib] at hlo
  rw [Finset.sum_add_distrib] at hhi
  exact ⟨hlo, hhi⟩

end WeightedBargmannStirling

/-! ## Section 2: Exact Five-Way CM-Period & Sub-Order Stirling Cancellation -/

section FiveWayStirlingCancellation

/-- **(1) Stirling `(1 / 2) log (2π)` Sub-Order Contribution** accumulated across `f` archimedean
places and `m` steps: `((f * m) / 2) * log (2π)`. -/
@[expose]
noncomputable def stirlingTwoPiSubOrder (f m : ℕ) : ℝ :=
  ((f : ℝ) * (m : ℝ) / 2) * Real.log (2 * Real.pi)

/-- **(2) Archimedean Siegel–Weil `(2π)`-Normalization Factor** across `f` places and `m` steps:
`-(∑ i : Fin f, ∑ j ∈ Icc 1 m, (D.w i + D.a + j)) * log (2π)`. -/
@[expose]
noncomputable def siegelWeilTwoPiFactor {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) : ℝ :=
  -(∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m, ((D.w i + D.a + j : ℕ) : ℝ)) * Real.log (2 * Real.pi)

/-- **(3) Dedekind / Unitary-Mass Root-Discriminant Factor** across `m` steps for an imaginary
quadratic field `K = ℚ(√dK)` (`log (rootDiscr K) = (1 / 2) log |dK|`):
`W(D, m) * ((1 / 2) * log |D.dK|)`. -/
@[expose]
noncomputable def dedekindRootDiscrFactor {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) : ℝ :=
  cumulativeStepWeight D m * ((1 / 2 : ℝ) * Real.log (D.dK.natAbs : ℝ))

/-- **(4) Chowla–Selberg CM Period Power Factor** across `m` steps:
`-2 * W(D, m) * log D.omegaCS`. -/
@[expose]
noncomputable def cmPeriodPowerFactor {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) : ℝ :=
  -2 * cumulativeStepWeight D m * Real.log D.omegaCS

/-- **(5) Colmez / Lerch Quadratic Logarithmic `L`-Derivative Factor** across `m` steps:
`W(D, m) * (L'(0, χ_{dK}) / L(0, χ_{dK}))`. -/
@[expose]
noncomputable def colmezLogDerivFactor {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) : ℝ :=
  cumulativeStepWeight D m * quadLogDerivZero D.dK

/-- Sum of all five sub-order transcendental contributions across `m` steps. -/
@[expose]
noncomputable def fiveWaySubOrderSum {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) : ℝ :=
  stirlingTwoPiSubOrder f m + siegelWeilTwoPiFactor D m +
    dedekindRootDiscrFactor D m + cmPeriodPowerFactor D m + colmezLogDerivFactor D m

/-- Full assembled five-way archimedean logarithmic sum combining the exact weighted
Bargmann–Fock factorial log-sum with terms (2)–(5). -/
@[expose]
noncomputable def fiveWayAssembledLogSum {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) : ℝ :=
  bargmannFockWeightedLogSum D m + siegelWeilTwoPiFactor D m +
    dedekindRootDiscrFactor D m + cmPeriodPowerFactor D m + colmezLogDerivFactor D m

/-- Exact cancellation of the half-integer shift `(f * m) / 2` between the Stirling sub-order term
(1) and the archimedean Siegel–Weil `(2π)`-factor (2):
`stirlingTwoPiSubOrder f m + siegelWeilTwoPiFactor D m = -W(D, m) * log (2π)`. -/
theorem stirling_add_siegelWeil_twoPi_eq {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) :
    stirlingTwoPiSubOrder f m + siegelWeilTwoPiFactor D m =
      -cumulativeStepWeight D m * Real.log (2 * Real.pi) := by
  unfold stirlingTwoPiSubOrder siegelWeilTwoPiFactor
  rw [cumulativeStepWeight_add_half_eq_sum]
  ring

/-- Exact closed algebraic factorization of `fiveWaySubOrderSum D m` for ANY
`D : ArchimedeanThetaJetDatum f` (before imposing the Chowla–Selberg period relation):
`fiveWaySubOrderSum D m = W(D, m) * (-log (2π) + (1 / 2) log |dK| - 2 log Ω_CS + L'/L(0))`. -/
theorem fiveWaySubOrderSum_eq_weight_mul {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) :
    fiveWaySubOrderSum D m =
      cumulativeStepWeight D m *
        (-Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log (D.dK.natAbs : ℝ) -
          2 * Real.log D.omegaCS + quadLogDerivZero D.dK) := by
  unfold fiveWaySubOrderSum
  rw [stirling_add_siegelWeil_twoPi_eq]
  unfold dedekindRootDiscrFactor cmPeriodPowerFactor colmezLogDerivFactor
  ring

/-- Exact step-by-step telescoping increment `fiveWaySubOrderSum D (m + 1) - fiveWaySubOrderSum D m`
across a single step `m ↦ m + 1`, showing that cancellation holds independently at every step. -/
theorem fiveWaySubOrderSum_step_increment {f : ℕ} (D : ArchimedeanThetaJetDatum f) (m : ℕ) :
    fiveWaySubOrderSum D (m + 1) - fiveWaySubOrderSum D m =
      (∑ i : Fin f, (((D.w i + D.a + m : ℕ) : ℝ) + 1 / 2)) *
        (-Real.log (2 * Real.pi) + (1 / 2 : ℝ) * Real.log (D.dK.natAbs : ℝ) -
          2 * Real.log D.omegaCS + quadLogDerivZero D.dK) := by
  rw [fiveWaySubOrderSum_eq_weight_mul D (m + 1), fiveWaySubOrderSum_eq_weight_mul D m,
    cumulativeStepWeight_succ]
  ring

/-- **Five-Way CM-Period & Sub-Order Stirling Cancellation Theorem** (Bargmann 1961;
Chowla–Selberg 1967; Colmez 1993): for every `D : ArchimedeanThetaJetDatum f` with positive
shifted weights `∀ i, 1 ≤ D.w i + D.a`, imaginary quadratic fundamental discriminant `dK < 0`
(`IsImagQuadDisc D.dK`) with `0 < quadDirichletLZero D.dK`, and exact Chowla–Selberg period
`D.omegaCS = chowlaSelbergPeriod D.dK`, across ALL `m : ℕ` steps:
1. **Exact sub-order cancellation**: `fiveWaySubOrderSum D m = 0`, cancelling BOTH `log (2π)`
   and `(1 / 2) log |dK|` identically across all `m` steps;
2. **Colmez Faltings-height form**: the exact same cancellation holds when `-2 log Ω_CS` is
   written via `2 * colmezFaltingsHeight` of `ℚ(√dK)` (`ColmezFaltingsHeight`);
3. **Exact non-asymptotic sandwich**: `fiveWayAssembledLogSum D m` is sandwiched around the pure
   Stirling leading term `bargmannFockStirlingLead D m` with zero transcendental sub-order terms
   and explicit upper error `bargmannFockStirlingError D m`; and
4. **Exact Robbins remainder identity**: `fiveWayAssembledLogSum D m - bargmannFockStirlingLead D m`
   equals `∑ i, ∑ j, stirlingRemainder (D.w i + D.a + j - 1)`. -/
theorem fiveWay_cmPeriod_subOrder_stirling_cancellation {f : ℕ}
    (D : ArchimedeanThetaJetDatum f) (hw : ∀ i : Fin f, 1 ≤ D.w i + D.a)
    (hK : IsImagQuadDisc D.dK) (hL0 : 0 < quadDirichletLZero D.dK)
    (hΩ : D.omegaCS = chowlaSelbergPeriod D.dK) (m : ℕ) :
    fiveWaySubOrderSum D m = 0 ∧
      stirlingTwoPiSubOrder f m + siegelWeilTwoPiFactor D m + dedekindRootDiscrFactor D m +
          cumulativeStepWeight D m *
            (2 * colmezFaltingsHeight quadGaloisAction quadCmType
                (imagQuadSpectrum D.dK hK.1.ne_zero) +
              2 * Real.log (2 * Real.pi) + quadLogDerivZero D.dK) = 0 ∧
      bargmannFockStirlingLead D m ≤ fiveWayAssembledLogSum D m ∧
      fiveWayAssembledLogSum D m ≤
        bargmannFockStirlingLead D m + bargmannFockStirlingError D m ∧
      fiveWayAssembledLogSum D m - bargmannFockStirlingLead D m =
        ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m, stirlingRemainder (D.w i + D.a + j - 1) := by
  have hcs := log_chowlaSelbergPeriod_eq_logDeriv hK.1 hL0
  have hsub0 : fiveWaySubOrderSum D m = 0 := by
    rw [fiveWaySubOrderSum_eq_weight_mul, hΩ, hcs]
    ring
  have hcolmez_eq :
      2 * colmezFaltingsHeight quadGaloisAction quadCmType
          (imagQuadSpectrum D.dK hK.1.ne_zero) +
        2 * Real.log (2 * Real.pi) = -2 * Real.log D.omegaCS := by
    rw [colmezFaltingsHeight_imagQuad_eq_neg_log_period hK.1 hL0 quadCmType,
      Real.log_mul (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        (chowlaSelbergPeriod_pos hK.1.ne_zero).ne', hΩ]
    ring
  have hcolmez0 :
      stirlingTwoPiSubOrder f m + siegelWeilTwoPiFactor D m + dedekindRootDiscrFactor D m +
        cumulativeStepWeight D m *
          (2 * colmezFaltingsHeight quadGaloisAction quadCmType
              (imagQuadSpectrum D.dK hK.1.ne_zero) +
            2 * Real.log (2 * Real.pi) + quadLogDerivZero D.dK) = 0 := by
    have hrew :
        stirlingTwoPiSubOrder f m + siegelWeilTwoPiFactor D m + dedekindRootDiscrFactor D m +
          cumulativeStepWeight D m *
            (2 * colmezFaltingsHeight quadGaloisAction quadCmType
                (imagQuadSpectrum D.dK hK.1.ne_zero) +
              2 * Real.log (2 * Real.pi) + quadLogDerivZero D.dK) =
          fiveWaySubOrderSum D m := by
      unfold fiveWaySubOrderSum cmPeriodPowerFactor colmezLogDerivFactor
      have hmul : cumulativeStepWeight D m *
          (2 * colmezFaltingsHeight quadGaloisAction quadCmType
              (imagQuadSpectrum D.dK hK.1.ne_zero) +
            2 * Real.log (2 * Real.pi) + quadLogDerivZero D.dK) =
          -2 * cumulativeStepWeight D m * Real.log D.omegaCS +
            cumulativeStepWeight D m * quadLogDerivZero D.dK := by
        rw [mul_add, hcolmez_eq]
        ring
      rw [hmul]
      ring
    rw [hrew, hsub0]
  obtain ⟨hdecomp, hlo, hhi, _⟩ := bargmannFock_weightedStirling_log_asymptotic D hw m
  have hassem : fiveWayAssembledLogSum D m =
      bargmannFockStirlingLead D m +
        ∑ i : Fin f, ∑ j ∈ Finset.Icc 1 m, stirlingRemainder (D.w i + D.a + j - 1) := by
    have hsplit : fiveWayAssembledLogSum D m =
        (bargmannFockWeightedLogSum D m - stirlingTwoPiSubOrder f m) + fiveWaySubOrderSum D m := by
      unfold fiveWayAssembledLogSum fiveWaySubOrderSum
      ring
    rw [hsplit, hsub0, add_zero, hdecomp]
    unfold stirlingTwoPiSubOrder
    ring
  have hlo' : bargmannFockStirlingLead D m ≤ fiveWayAssembledLogSum D m := by
    have hsplit : fiveWayAssembledLogSum D m =
        (bargmannFockWeightedLogSum D m - stirlingTwoPiSubOrder f m) + fiveWaySubOrderSum D m := by
      unfold fiveWayAssembledLogSum fiveWaySubOrderSum
      ring
    rw [hsplit, hsub0, add_zero]
    unfold stirlingTwoPiSubOrder
    linarith
  have hhi' : fiveWayAssembledLogSum D m ≤
      bargmannFockStirlingLead D m + bargmannFockStirlingError D m := by
    have hsplit : fiveWayAssembledLogSum D m =
        (bargmannFockWeightedLogSum D m - stirlingTwoPiSubOrder f m) + fiveWaySubOrderSum D m := by
      unfold fiveWayAssembledLogSum fiveWaySubOrderSum
      ring
    rw [hsplit, hsub0, add_zero]
    unfold stirlingTwoPiSubOrder
    linarith
  exact ⟨hsub0, hcolmez0, hlo', hhi', by linarith⟩

end FiveWayStirlingCancellation

/-! ## Section 3: Coupling Discrete-Series Theta-Jet Operator Norms to Five-Way Cancellation -/

section DiscreteThetaStirlingCoupling

/-- **Stirling & Chowla–Selberg Logarithmic Operator-Norm Bound for Discrete-Series Theta Jets**:
combines `log_opNorm_discreteSeries_thetaJet_le` with
`log_archimedeanJetFactorial_stirling_twoSided` and `log_archimedeanCmPeriodFactor_ofImagQuad`,
simultaneously cancelling `(1 / 2) log (2π)` inside the Bargmann–Fock jet factorial and
`(1 / 2) log |dK|` inside the Chowla–Selberg CM period normalization. -/
theorem discreteSeries_thetaJet_stirling_cmPeriod_log_opNorm_le {f : ℕ} {G : Type*}
    [MeasurableSpace G] {H F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H →ₗ[ℂ] H)
    (v₀ : H) (Φ : G → F) (J : F →L[ℂ] F')
    (hS : HasDiscreteSeriesSchurOrtho D μ (fun g x ↦ π g x))
    (hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ)
    (hint : ∀ u : H, Integrable (fun g ↦ (@inner ℂ H _ v₀ (π g u)) • Φ g) μ)
    (hJ : ‖J‖ ≤ Real.sqrt (archimedeanJetFactorial D))
    (hw : ∀ i : Fin f, 1 ≤ D.w i)
    (hK : IsImagQuadDisc D.dK) (hL0 : 0 < quadDirichletLZero D.dK)
    (hΩ : D.omegaCS = chowlaSelbergPeriod D.dK)
    (hv₀ : 0 < ‖v₀‖) (hE : 0 < ∫ g, ‖Φ g‖ ^ 2 ∂μ)
    (hT : 0 < ‖archimedeanThetaJetCLM D μ π v₀ Φ J hS hΦ hint‖) :
    Real.log ‖archimedeanThetaJetCLM D μ π v₀ Φ J hS hΦ hint‖ ≤
      (1 / 2 : ℝ) * (∑ i : Fin f,
          (stirlingLeadTerm (D.w i + D.a) - stirlingLeadTerm (D.w i))) +
        (1 / 2 : ℝ) * (∑ i : Fin f, (1 : ℝ) / (12 * ((D.w i + D.a : ℕ) : ℝ))) -
        (1 / 2 : ℝ) * Real.log D.dPi + Real.log ‖v₀‖ +
        (1 / 2 : ℝ) * Real.log (∫ g, ‖Φ g‖ ^ 2 ∂μ) +
        (archimedeanJetWeightTotal D : ℝ) *
          (quadLogDerivZero D.dK - Real.log (2 * Real.pi)) := by
  have hΩ_pos : 0 < D.omegaCS := hΩ ▸ chowlaSelbergPeriod_pos hK.1.ne_zero
  have hlogT := log_opNorm_discreteSeries_thetaJet_le D μ π v₀ Φ J hS hΦ hint hJ
    hΩ_pos hK.1.ne_zero hv₀ hE hT
  have hfac_hi := (log_archimedeanJetFactorial_stirling_twoSided D hw).2
  have hcm := log_archimedeanCmPeriodFactor_ofImagQuad D hK.1 hL0 hΩ
  have hcm_raw := log_archimedeanCmPeriodFactor D hΩ_pos hK.1.ne_zero
  rw [log_archimedeanJetFactorial D] at hfac_hi
  linarith

/-- **Coupled Multi-Step Discrete-Series & Five-Way Stirling Cancellation Bound**: adds the
`m`-step five-way assembled log-sum to the discrete-series theta-jet logarithmic operator-norm
bound, demonstrating full elimination of both `log (2π)` and `(1 / 2) log |dK|` from the
`m`-step Bargmann–Fock sector alongside the formal-degree term `-(1 / 2) log D.dPi`. -/
theorem discreteSeries_thetaJet_multiStep_stirling_cancel_bound {f : ℕ} {G : Type*}
    [MeasurableSpace G] {H F F' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (D : ArchimedeanThetaJetDatum f) (μ : Measure G) (π : G → H →ₗ[ℂ] H)
    (v₀ : H) (Φ : G → F) (J : F →L[ℂ] F')
    (hS : HasDiscreteSeriesSchurOrtho D μ (fun g x ↦ π g x))
    (hΦ : Integrable (fun g ↦ ‖Φ g‖ ^ 2) μ)
    (hint : ∀ u : H, Integrable (fun g ↦ (@inner ℂ H _ v₀ (π g u)) • Φ g) μ)
    (hJ : ‖J‖ ≤ Real.sqrt (archimedeanJetFactorial D))
    (hw : ∀ i : Fin f, 1 ≤ D.w i)
    (hK : IsImagQuadDisc D.dK) (hL0 : 0 < quadDirichletLZero D.dK)
    (hΩ : D.omegaCS = chowlaSelbergPeriod D.dK)
    (hv₀ : 0 < ‖v₀‖) (hE : 0 < ∫ g, ‖Φ g‖ ^ 2 ∂μ)
    (hT : 0 < ‖archimedeanThetaJetCLM D μ π v₀ Φ J hS hΦ hint‖) (m : ℕ) :
    Real.log ‖archimedeanThetaJetCLM D μ π v₀ Φ J hS hΦ hint‖ + fiveWayAssembledLogSum D m ≤
      (1 / 2 : ℝ) * (∑ i : Fin f,
          (stirlingLeadTerm (D.w i + D.a) - stirlingLeadTerm (D.w i))) +
        (1 / 2 : ℝ) * (∑ i : Fin f, (1 : ℝ) / (12 * ((D.w i + D.a : ℕ) : ℝ))) -
        (1 / 2 : ℝ) * Real.log D.dPi + Real.log ‖v₀‖ +
        (1 / 2 : ℝ) * Real.log (∫ g, ‖Φ g‖ ^ 2 ∂μ) +
        (archimedeanJetWeightTotal D : ℝ) *
          (quadLogDerivZero D.dK - Real.log (2 * Real.pi)) +
        bargmannFockStirlingLead D m + bargmannFockStirlingError D m := by
  have h1 := discreteSeries_thetaJet_stirling_cmPeriod_log_opNorm_le D μ π v₀ Φ J hS hΦ hint hJ
    hw hK hL0 hΩ hv₀ hE hT
  have hw_shift : ∀ i : Fin f, 1 ≤ D.w i + D.a := fun i ↦ Nat.le_trans (hw i) (Nat.le_add_right _ _)
  have h2 := (fiveWay_cmPeriod_subOrder_stirling_cancellation D hw_shift hK hL0 hΩ m).2.2.2.1
  linarith

end DiscreteThetaStirlingCoupling

/-! ## Section 4: Closed `0`-Binder Numerical Ground Witnesses & 5-Mode Drop-One Sharpness -/

section GroundWitnessesAndSharpness

private theorem log_Gamma_inv_lower_local {n : ℝ} (hn : 2 < n) :
    n * Real.log n - Real.log Real.pi ≤ n * Real.log (Real.Gamma (1 / n)) := by
  have hn0 : 0 < n := by linarith
  have hden : 0 < n + 2 := by linarith
  have hg := Real.Gamma_pos_of_pos (div_pos one_pos hn0)
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 2))
    (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < 1 / n + 1))
    (show 0 ≤ 2 / (n + 2) by positivity) (show 0 ≤ n / (n + 2) by positivity)
    (by field_simp [hden.ne']; ring)
  have harg : (2 / (n + 2)) * (1 / 2) + (n / (n + 2)) * (1 / n + 1) = 1 := by
    field_simp [hn0.ne', hden.ne']; ring
  simp only [Function.comp_apply, smul_eq_mul, harg, Real.Gamma_one, Real.log_one,
    Real.Gamma_one_half_eq, Real.Gamma_add_one (div_pos one_pos hn0).ne'] at hconv
  rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (div_pos one_pos hn0).ne' hg.ne',
    Real.log_div one_ne_zero hn0.ne', Real.log_one, zero_sub] at hconv
  have hm := mul_le_mul_of_nonneg_left hconv hden.le
  rw [mul_zero] at hm
  have hsimp : (n + 2) * (2 / (n + 2) * (Real.log Real.pi / 2) +
      n / (n + 2) * (-Real.log n + Real.log (Real.Gamma (1 / n)))) =
      Real.log Real.pi - n * Real.log n + n * Real.log (Real.Gamma (1 / n)) := by
    field_simp [hden.ne']; ring
  linarith

/-- Strict positivity of `quadLogDerivZero (-4)` (`L'(0, χ_{-4}) / L(0, χ_{-4}) > 0` for `ℚ(i)`),
proved unconditionally from Bohr–Mollerup log-convexity of `Γ` and `π < 3.15`. -/
theorem quadLogDerivZero_neg_four_pos : 0 < quadLogDerivZero (-4) := by
  have hg := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlogG := log_Gamma_inv_lower_local (by norm_num : (2 : ℝ) < 4)
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hreal := realization_neg_four
  have hlogΩ : Real.log (chowlaSelbergPeriod (-4)) =
      2 * Real.log (Real.Gamma (1 / 4)) - (3 / 2 : ℝ) * Real.log (2 * Real.pi) := by
    rw [hreal.2.2.2.2.2.1, Real.log_div (pow_pos hg 2).ne' (Real.rpow_pos_of_pos h2pi _).ne',
      Real.log_pow, Real.log_rpow h2pi]
    norm_num
  have hL : quadLogDerivZero (-4) =
      4 * Real.log (Real.Gamma (1 / 4)) - 3 * Real.log 2 - 2 * Real.log Real.pi := by
    rw [hreal.2.2.2.2.2.2, hlogΩ, h4, Real.log_mul two_ne_zero hpi.ne']
    ring
  have hpi_lt : Real.pi ^ 3 < 32 := by
    have hlt : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
    nlinarith [sq_nonneg Real.pi]
  have hlog_lt : 3 * Real.log Real.pi < 5 * Real.log 2 := by
    have h := Real.log_lt_log (pow_pos hpi 3) hpi_lt
    rw [Real.log_pow, show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at h
    norm_num at h
    exact h
  linarith

/-- **Closed `0`-Binder Numerical Ground Witnesses (`ℚ(√-3)` and `ℚ(i)`)**:
1. Over `ℚ(√-3)` (`dK = -3`), `f = 1`, `w = ![2]`, `a = 1`, `m = 3`: verifies exact
   `cumulativeStepWeight = 27 / 2`, `bargmannFockWeightedLogSum = log 17280`,
   `bargmannFockStirlingError = 47 / 720`, exact cancellation `fiveWaySubOrderSum = 0`,
   closed Gamma evaluation of `omegaCS`, and the tight `[0, 47 / 720]` sandwich;
2. Over `ℚ(i)` (`dK = -4`), `f = 2`, non-uniform `w = ![1, 3]`, `a = 2`, `m = 2`: verifies exact
   `cumulativeStepWeight = 20`, `bargmannFockWeightedLogSum = log 12441600`,
   `bargmannFockStirlingError = 19 / 240`, exact cancellation `fiveWaySubOrderSum = 0`,
   direct Colmez Faltings-height cancellation, and the tight `[0, 19 / 240]` sandwich. -/
theorem ground_fiveWay_cancellation_neg_three_and_neg_four :
    let D3 : ArchimedeanThetaJetDatum 1 :=
      ArchimedeanThetaJetDatum.ofImagQuad 1 1 (fun _ ↦ 2) (-3)
    let D4 : ArchimedeanThetaJetDatum 2 :=
      ArchimedeanThetaJetDatum.ofImagQuad (1 / 4 : ℝ) 2 ![1, 3] (-4)
    cumulativeStepWeight D3 3 = 27 / 2 ∧
      bargmannFockWeightedLogSum D3 3 = Real.log 17280 ∧
      bargmannFockStirlingError D3 3 = 47 / 720 ∧
      D3.omegaCS = Real.sqrt 3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi ^ 2) ∧
      fiveWaySubOrderSum D3 3 = 0 ∧
      bargmannFockStirlingLead D3 3 ≤ fiveWayAssembledLogSum D3 3 ∧
      fiveWayAssembledLogSum D3 3 ≤ bargmannFockStirlingLead D3 3 + 47 / 720 ∧
      cumulativeStepWeight D4 2 = 20 ∧
      bargmannFockWeightedLogSum D4 2 = Real.log 12441600 ∧
      bargmannFockStirlingError D4 2 = 19 / 240 ∧
      D4.omegaCS = Real.Gamma (1 / 4) ^ 2 / (2 * Real.pi) ^ (3 / 2 : ℝ) ∧
      fiveWaySubOrderSum D4 2 = 0 ∧
      bargmannFockStirlingLead D4 2 ≤ fiveWayAssembledLogSum D4 2 ∧
      fiveWayAssembledLogSum D4 2 ≤ bargmannFockStirlingLead D4 2 + 19 / 240 := by
  intro D3 D4
  have hr3 := realization_neg_three
  have hr4 := realization_neg_four
  have hL3 : 0 < quadDirichletLZero (-3) := by rw [hr3.2.2.2.1]; norm_num
  have hL4 : 0 < quadDirichletLZero (-4) := by rw [hr4.2.2.2.1]; norm_num
  have hD3w : ∀ i : Fin 1, D3.w i = 2 := fun _ ↦ by
    simp only [D3, ArchimedeanThetaJetDatum.ofImagQuad_w]
  have hD3a : D3.a = 1 := ArchimedeanThetaJetDatum.ofImagQuad_a _ _ _ _
  have hD4w : D4.w = ![1, 3] := ArchimedeanThetaJetDatum.ofImagQuad_w _ _ _ _
  have hD4a : D4.a = 2 := ArchimedeanThetaJetDatum.ofImagQuad_a _ _ _ _
  have hc3 := fiveWay_cmPeriod_subOrder_stirling_cancellation D3
    (fun i ↦ by rw [hD3w i, hD3a]; omega)
    hr3.1 hL3 rfl 3
  have hc4 := fiveWay_cmPeriod_subOrder_stirling_cancellation D4
    (fun i ↦ by rw [hD4w, hD4a]; fin_cases i <;> simp)
    hr4.1 hL4 rfl 2
  have hW3 : cumulativeStepWeight D3 3 = 27 / 2 := by
    unfold cumulativeStepWeight
    simp only [Fin.sum_univ_one, hD3w, hD3a]
    norm_num
  have hlog3 : bargmannFockWeightedLogSum D3 3 = Real.log 17280 := by
    unfold bargmannFockWeightedLogSum
    rw [Fin.sum_univ_one]
    have hI : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
    rw [hI]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, hD3w, hD3a]
    norm_num [Nat.factorial]
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have herr3 : bargmannFockStirlingError D3 3 = 47 / 720 := by
    unfold bargmannFockStirlingError
    rw [Fin.sum_univ_one]
    have hI : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
    rw [hI]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, hD3w, hD3a]
    norm_num
  have hW4 : cumulativeStepWeight D4 2 = 20 := by
    unfold cumulativeStepWeight
    rw [Fin.sum_univ_two, hD4w, hD4a]
    norm_num
  have hlog4 : bargmannFockWeightedLogSum D4 2 = Real.log 12441600 := by
    unfold bargmannFockWeightedLogSum
    rw [Fin.sum_univ_two, hD4w, hD4a]
    have hI : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [hI]
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Nat.factorial]
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have herr4 : bargmannFockStirlingError D4 2 = 19 / 240 := by
    unfold bargmannFockStirlingError
    rw [Fin.sum_univ_two, hD4w, hD4a]
    have hI : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [hI]
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hW3, hlog3, herr3, hr3.2.2.2.2.2.1, hc3.1, hc3.2.2.1, ?_,
    hW4, hlog4, herr4, hr4.2.2.2.2.2.1, hc4.1, hc4.2.2.1, ?_⟩
  · linarith [hc3.2.2.2.1]
  · linarith [hc4.2.2.2.1]

/-- **Closed `0`-Binder Numerical Ground Witnesses (`ℚ(√-7)` and `ℚ(√-2)`)**: exact five-way
sub-order cancellation and closed Robbins–Stirling upper error bounds for `dK = -7` and `dK = -8`.
-/
theorem ground_fiveWay_cancellation_neg_seven_and_neg_eight :
    let D7 : ArchimedeanThetaJetDatum 1 :=
      ArchimedeanThetaJetDatum.ofImagQuad 1 0 (fun _ ↦ 4) (-7)
    let D8 : ArchimedeanThetaJetDatum 1 :=
      ArchimedeanThetaJetDatum.ofImagQuad 1 1 (fun _ ↦ 3) (-8)
    cumulativeStepWeight D7 2 = 10 ∧
      bargmannFockStirlingError D7 2 = 3 / 80 ∧
      fiveWaySubOrderSum D7 2 = 0 ∧
      bargmannFockStirlingLead D7 2 ≤ fiveWayAssembledLogSum D7 2 ∧
      fiveWayAssembledLogSum D7 2 ≤ bargmannFockStirlingLead D7 2 + 3 / 80 ∧
      cumulativeStepWeight D8 2 = 10 ∧
      bargmannFockStirlingError D8 2 = 3 / 80 ∧
      fiveWaySubOrderSum D8 2 = 0 ∧
      bargmannFockStirlingLead D8 2 ≤ fiveWayAssembledLogSum D8 2 ∧
      fiveWayAssembledLogSum D8 2 ≤ bargmannFockStirlingLead D8 2 + 3 / 80 := by
  intro D7 D8
  have hr7 := realization_neg_seven
  have hr8 := realization_neg_eight
  have hL7 : 0 < quadDirichletLZero (-7) := by rw [hr7.2.2.2.1]; norm_num
  have hL8 : 0 < quadDirichletLZero (-8) := by rw [hr8.2.2.2.1]; norm_num
  have hD7w : ∀ i : Fin 1, D7.w i = 4 := fun _ ↦ by
    simp only [D7, ArchimedeanThetaJetDatum.ofImagQuad_w]
  have hD7a : D7.a = 0 := ArchimedeanThetaJetDatum.ofImagQuad_a _ _ _ _
  have hD8w : ∀ i : Fin 1, D8.w i = 3 := fun _ ↦ by
    simp only [D8, ArchimedeanThetaJetDatum.ofImagQuad_w]
  have hD8a : D8.a = 1 := ArchimedeanThetaJetDatum.ofImagQuad_a _ _ _ _
  have hc7 := fiveWay_cmPeriod_subOrder_stirling_cancellation D7
    (fun i ↦ by rw [hD7w i, hD7a]; omega)
    hr7.1 hL7 rfl 2
  have hc8 := fiveWay_cmPeriod_subOrder_stirling_cancellation D8
    (fun i ↦ by rw [hD8w i, hD8a]; omega)
    hr8.1 hL8 rfl 2
  have hW7 : cumulativeStepWeight D7 2 = 10 := by
    unfold cumulativeStepWeight
    simp only [Fin.sum_univ_one, hD7w, hD7a]
    norm_num
  have hW8 : cumulativeStepWeight D8 2 = 10 := by
    unfold cumulativeStepWeight
    simp only [Fin.sum_univ_one, hD8w, hD8a]
    norm_num
  have herr7 : bargmannFockStirlingError D7 2 = 3 / 80 := by
    unfold bargmannFockStirlingError
    rw [Fin.sum_univ_one]
    have hI : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [hI]
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true, hD7w, hD7a]
    norm_num
  have herr8 : bargmannFockStirlingError D8 2 = 3 / 80 := by
    unfold bargmannFockStirlingError
    rw [Fin.sum_univ_one]
    have hI : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [hI]
    simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, not_false_eq_true, hD8w, hD8a]
    norm_num
  exact ⟨hW7, herr7, hc7.1, hc7.2.2.1, by linarith [hc7.2.2.2.1],
    hW8, herr8, hc8.1, hc8.2.2.1, by linarith [hc8.2.2.2.1]⟩

private lemma exists_nat_mul_gt {α : ℝ} (hα : 0 < α) (B : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ B < (m : ℝ) * α := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (B / α) 1)
  refine ⟨k, ?_, ?_⟩
  · have h1 : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    exact_mod_cast h1.le
  · have h2 : B / α < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    exact (div_lt_iff₀ hα).mp h2

/-- **Closed `0`-Binder 5-Mode Drop-One Sharpness Suite**: on the non-degenerate
imaginary-quadratic ground datum `D4` over `ℚ(i)` (`dK = -4`, `L(0, χ_{-4}) = 1 / 2 > 0`,
zero division-by-zero), proves BOTH the exact closed-form residual identity for every `m : ℕ`
AND unbounded divergence (`∀ B : ℝ, ∃ m ≥ 1, B < |residual|`) under dropping or perturbing ANY
ONE of the five sub-order terms:
1. **Drop `T₁` (`stirlingTwoPiSubOrder`)**: residual equals `-(m / 2) * log (2π)`, diverging
   linearly in `m`;
2. **Drop `T₂` (`siegelWeilTwoPiFactor`)**: residual equals `(W(D4, m) + m / 2) * log (2π)`,
   diverging quadratically in `m`;
3. **Drop `T₃` (`dedekindRootDiscrFactor`)**: residual equals `-W(D4, m) * log 2`, diverging
   quadratically in `m`;
4. **Perturb `T₄` (`Ω' = c * Ω_{-4}`, `0 < c`, `c ≠ 1`)**: residual equals `-2 * W(D4, m) * log c`,
   diverging quadratically in `m`;
5. **Drop or mistune `T₅` (`colmezLogDerivFactor`)**:
   dropping `T₅` leaves `-W(D4, m) * quadLogDerivZero (-4) < 0`, and replacing `L(0, χ_{-4}) = 1/2`
   by any nonzero mistuned `L₀ > 0`, `L₀ ≠ quadDirichletLZero (-4)` leaves
   `W(D4, m) * (L(0, χ_{-4}) / L₀ - 1) * quadLogDerivZero (-4) ≠ 0`, both diverging quadratically
   in `m`. -/
theorem fiveWay_cancellation_dropOne_sharpness :
    let D4 : ArchimedeanThetaJetDatum 1 :=
      ArchimedeanThetaJetDatum.ofImagQuad 1 1 (fun _ ↦ 2) (-4)
    ((∀ m : ℕ,
        siegelWeilTwoPiFactor D4 m + dedekindRootDiscrFactor D4 m +
          cmPeriodPowerFactor D4 m + colmezLogDerivFactor D4 m =
        -((m : ℝ) / 2) * Real.log (2 * Real.pi)) ∧
      (∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧
        B < |siegelWeilTwoPiFactor D4 m + dedekindRootDiscrFactor D4 m +
              cmPeriodPowerFactor D4 m + colmezLogDerivFactor D4 m|)) ∧
    ((∀ m : ℕ,
        stirlingTwoPiSubOrder 1 m + dedekindRootDiscrFactor D4 m +
          cmPeriodPowerFactor D4 m + colmezLogDerivFactor D4 m =
        (cumulativeStepWeight D4 m + (m : ℝ) / 2) * Real.log (2 * Real.pi)) ∧
      (∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧
        B < |stirlingTwoPiSubOrder 1 m + dedekindRootDiscrFactor D4 m +
              cmPeriodPowerFactor D4 m + colmezLogDerivFactor D4 m|)) ∧
    ((∀ m : ℕ,
        stirlingTwoPiSubOrder 1 m + siegelWeilTwoPiFactor D4 m +
          cmPeriodPowerFactor D4 m + colmezLogDerivFactor D4 m =
        -cumulativeStepWeight D4 m * Real.log 2) ∧
      (∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧
        B < |stirlingTwoPiSubOrder 1 m + siegelWeilTwoPiFactor D4 m +
              cmPeriodPowerFactor D4 m + colmezLogDerivFactor D4 m|)) ∧
    (∀ c : ℝ, 0 < c → c ≠ 1 →
      (∀ m : ℕ,
        fiveWaySubOrderSum { D4 with omegaCS := c * D4.omegaCS } m =
          -2 * cumulativeStepWeight D4 m * Real.log c) ∧
      (∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧
        B < |fiveWaySubOrderSum { D4 with omegaCS := c * D4.omegaCS } m|)) ∧
    (((∀ m : ℕ,
        stirlingTwoPiSubOrder 1 m + siegelWeilTwoPiFactor D4 m +
          dedekindRootDiscrFactor D4 m + cmPeriodPowerFactor D4 m =
        -cumulativeStepWeight D4 m * quadLogDerivZero (-4)) ∧
      (∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧
        B < |stirlingTwoPiSubOrder 1 m + siegelWeilTwoPiFactor D4 m +
              dedekindRootDiscrFactor D4 m + cmPeriodPowerFactor D4 m|)) ∧
      (∀ L₀ : ℝ, 0 < L₀ → L₀ ≠ quadDirichletLZero (-4) →
        (∀ m : ℕ,
          stirlingTwoPiSubOrder 1 m + siegelWeilTwoPiFactor D4 m +
            dedekindRootDiscrFactor D4 m + cmPeriodPowerFactor D4 m +
            cumulativeStepWeight D4 m * (quadDirichletLDerivZero (-4) / L₀) =
          cumulativeStepWeight D4 m * (quadDirichletLZero (-4) / L₀ - 1) *
            quadLogDerivZero (-4)) ∧
        (∀ B : ℝ, ∃ m : ℕ, 1 ≤ m ∧
          B < |stirlingTwoPiSubOrder 1 m + siegelWeilTwoPiFactor D4 m +
                dedekindRootDiscrFactor D4 m + cmPeriodPowerFactor D4 m +
                cumulativeStepWeight D4 m * (quadDirichletLDerivZero (-4) / L₀)|))) := by
  intro D4
  have hr4 := realization_neg_four
  have hL4 : 0 < quadDirichletLZero (-4) := by rw [hr4.2.2.2.1]; norm_num
  have hD4w : ∀ i : Fin 1, D4.w i = 2 := fun _ ↦ by
    simp only [D4, ArchimedeanThetaJetDatum.ofImagQuad_w]
  have hD4a : D4.a = 1 := ArchimedeanThetaJetDatum.ofImagQuad_a _ _ _ _
  have hcancel4 : ∀ m : ℕ, fiveWaySubOrderSum D4 m = 0 := fun m ↦
    (fiveWay_cmPeriod_subOrder_stirling_cancellation D4
      (fun i ↦ by rw [hD4w i, hD4a]; omega)
      hr4.1 hL4 rfl m).1
  have hW4_ge : ∀ m : ℕ, (m : ℝ) ≤ cumulativeStepWeight D4 m := by
    intro m
    unfold cumulativeStepWeight
    simp only [Fin.sum_univ_one, hD4w, hD4a]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hW4_nn : ∀ m : ℕ, 0 ≤ cumulativeStepWeight D4 m := fun m ↦
    le_trans (Nat.cast_nonneg m) (hW4_ge m)
  have h2pi_pos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hposL : 0 < quadLogDerivZero (-4) := quadLogDerivZero_neg_four_pos
  have hres1 : ∀ m : ℕ,
      siegelWeilTwoPiFactor D4 m + dedekindRootDiscrFactor D4 m +
        cmPeriodPowerFactor D4 m + colmezLogDerivFactor D4 m =
      -((m : ℝ) / 2) * Real.log (2 * Real.pi) := by
    intro m
    have h0 := hcancel4 m
    unfold fiveWaySubOrderSum stirlingTwoPiSubOrder at h0
    push_cast at h0
    linarith
  have hres2 : ∀ m : ℕ,
      stirlingTwoPiSubOrder 1 m + dedekindRootDiscrFactor D4 m +
        cmPeriodPowerFactor D4 m + colmezLogDerivFactor D4 m =
      (cumulativeStepWeight D4 m + (m : ℝ) / 2) * Real.log (2 * Real.pi) := by
    intro m
    have h0 := hcancel4 m
    unfold fiveWaySubOrderSum at h0
    have hsw : siegelWeilTwoPiFactor D4 m =
        -(cumulativeStepWeight D4 m + (m : ℝ) / 2) * Real.log (2 * Real.pi) := by
      unfold siegelWeilTwoPiFactor
      rw [cumulativeStepWeight_add_half_eq_sum]
      push_cast
      ring
    linarith
  have hres3 : ∀ m : ℕ,
      stirlingTwoPiSubOrder 1 m + siegelWeilTwoPiFactor D4 m +
        cmPeriodPowerFactor D4 m + colmezLogDerivFactor D4 m =
      -cumulativeStepWeight D4 m * Real.log 2 := by
    intro m
    have h0 := hcancel4 m
    unfold fiveWaySubOrderSum dedekindRootDiscrFactor at h0
    have h4 : (1 / 2 : ℝ) * Real.log ((D4.dK.natAbs : ℕ) : ℝ) = Real.log 2 := by
      have hd : ((D4.dK.natAbs : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by
        have h : D4.dK.natAbs = 4 := by decide
        rw [h]
        norm_num
      rw [hd, Real.log_pow]
      push_cast
      ring
    rw [h4] at h0
    linarith
  have hres5a : ∀ m : ℕ,
      stirlingTwoPiSubOrder 1 m + siegelWeilTwoPiFactor D4 m +
        dedekindRootDiscrFactor D4 m + cmPeriodPowerFactor D4 m =
      -cumulativeStepWeight D4 m * quadLogDerivZero (-4) := by
    intro m
    have h0 := hcancel4 m
    unfold fiveWaySubOrderSum colmezLogDerivFactor at h0
    have hd : D4.dK = -4 := rfl
    rw [hd] at h0
    linarith
  refine ⟨⟨hres1, ?_⟩, ⟨hres2, ?_⟩, ⟨hres3, ?_⟩, ?_, ⟨⟨hres5a, ?_⟩, ?_⟩⟩
  · intro B
    obtain ⟨m, hm1, hB⟩ := exists_nat_mul_gt (half_pos h2pi_pos) B
    refine ⟨m, hm1, ?_⟩
    rw [hres1 m, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    linarith [show (m : ℝ) / 2 * Real.log (2 * Real.pi) =
      (m : ℝ) * (Real.log (2 * Real.pi) / 2) by ring]
  · intro B
    obtain ⟨m, hm1, hB⟩ := exists_nat_mul_gt h2pi_pos B
    refine ⟨m, hm1, ?_⟩
    rw [hres2 m, abs_of_nonneg (mul_nonneg (by linarith [hW4_nn m, Nat.cast_nonneg (α := ℝ) m])
      h2pi_pos.le)]
    have hge : (m : ℝ) ≤ cumulativeStepWeight D4 m + (m : ℝ) / 2 := by
      linarith [hW4_ge m, Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hge h2pi_pos.le
    linarith
  · intro B
    obtain ⟨m, hm1, hB⟩ := exists_nat_mul_gt hlog2_pos B
    refine ⟨m, hm1, ?_⟩
    rw [hres3 m, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (hW4_nn m) hlog2_pos.le)]
    have hmul := mul_le_mul_of_nonneg_right (hW4_ge m) hlog2_pos.le
    linarith
  · intro c hc hc1
    have hΩ_pos : 0 < D4.omegaCS := chowlaSelbergPeriod_pos (by decide)
    have hres4 : ∀ m : ℕ,
        fiveWaySubOrderSum { D4 with omegaCS := c * D4.omegaCS } m =
          -2 * cumulativeStepWeight D4 m * Real.log c := by
      intro m
      have h0 := hcancel4 m
      rw [fiveWaySubOrderSum_eq_weight_mul] at h0 ⊢
      have hW_eq : cumulativeStepWeight { D4 with omegaCS := c * D4.omegaCS } m =
          cumulativeStepWeight D4 m := rfl
      have hd_eq : ({ D4 with omegaCS := c * D4.omegaCS }).dK = D4.dK := rfl
      rw [hW_eq, hd_eq, Real.log_mul hc.ne' hΩ_pos.ne']
      linarith
    refine ⟨hres4, fun B ↦ ?_⟩
    have hlogc_ne : Real.log c ≠ 0 := by
      intro h0
      exact hc1 ((Real.log_eq_zero.mp h0).resolve_left hc.ne' |>.resolve_right (by linarith))
    have hα_pos : 0 < 2 * |Real.log c| := mul_pos two_pos (abs_pos.mpr hlogc_ne)
    obtain ⟨m, hm1, hB⟩ := exists_nat_mul_gt hα_pos B
    refine ⟨m, hm1, ?_⟩
    rw [hres4 m, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (hW4_nn m)]
    have hmul : (m : ℝ) * (2 * |Real.log c|) ≤
        2 * cumulativeStepWeight D4 m * |Real.log c| := by
      nlinarith [hW4_ge m, abs_nonneg (Real.log c)]
    linarith
  · intro B
    obtain ⟨m, hm1, hB⟩ := exists_nat_mul_gt hposL B
    refine ⟨m, hm1, ?_⟩
    rw [hres5a m, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (hW4_nn m) hposL.le)]
    have hmul := mul_le_mul_of_nonneg_right (hW4_ge m) hposL.le
    linarith
  · intro L₀ hL₀ hL₀_ne
    have hld_eq : quadDirichletLDerivZero (-4) =
        quadDirichletLZero (-4) * quadLogDerivZero (-4) := by
      have hdef : quadLogDerivZero (-4) =
          quadDirichletLDerivZero (-4) / quadDirichletLZero (-4) := rfl
      rw [hdef, mul_div_cancel₀ _ hL4.ne']
    have hres5b : ∀ m : ℕ,
        stirlingTwoPiSubOrder 1 m + siegelWeilTwoPiFactor D4 m +
          dedekindRootDiscrFactor D4 m + cmPeriodPowerFactor D4 m +
          cumulativeStepWeight D4 m * (quadDirichletLDerivZero (-4) / L₀) =
        cumulativeStepWeight D4 m * (quadDirichletLZero (-4) / L₀ - 1) *
          quadLogDerivZero (-4) := by
      intro m
      rw [hres5a m, hld_eq]
      ring
    refine ⟨hres5b, fun B ↦ ?_⟩
    have hfac_ne : quadDirichletLZero (-4) / L₀ - 1 ≠ 0 := by
      intro h0
      have hdiv : quadDirichletLZero (-4) / L₀ = 1 := sub_eq_zero.mp h0
      exact hL₀_ne ((div_eq_one_iff_eq hL₀.ne').mp hdiv).symm
    have hα_pos : 0 < |quadDirichletLZero (-4) / L₀ - 1| * quadLogDerivZero (-4) :=
      mul_pos (abs_pos.mpr hfac_ne) hposL
    obtain ⟨m, hm1, hB⟩ := exists_nat_mul_gt hα_pos B
    refine ⟨m, hm1, ?_⟩
    rw [hres5b m, abs_mul, abs_mul, abs_of_nonneg (hW4_nn m), abs_of_pos hposL]
    have hmul : (m : ℝ) * (|quadDirichletLZero (-4) / L₀ - 1| * quadLogDerivZero (-4)) ≤
        cumulativeStepWeight D4 m * |quadDirichletLZero (-4) / L₀ - 1| *
          quadLogDerivZero (-4) := by
      have := mul_le_mul_of_nonneg_right (hW4_ge m) hα_pos.le
      linarith
    linarith

end GroundWitnessesAndSharpness

end PaperLib.SiegelWeil

end
