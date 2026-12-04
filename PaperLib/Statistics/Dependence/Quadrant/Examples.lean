/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Dependence.Quadrant.Basic

import PaperLib.Statistics.Dependence.Quadrant.Hoeffding

/-!
# Quadrant Dependence Counterexamples, Nontrivial Witnesses, and Hierarchy Strictness

This module provides finite-space witnesses and counterexamples for the positive and negative
quadrant dependence hierarchy, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Three-point uncorrelated dependent counterexample**: the symmetric–squared pair
   `(symFinThree, sqFinThree)` on `(Fin 3, uniformFinThreeMeasure)` has zero covariance and zero
   Pearson correlation yet fails both positive quadrant dependence (`PQD`) and negative quadrant
   dependence (`NQD`), hence is not independent.
2. **Rademacher non-vacuity and non-tautology witnesses**: comonotonic and countermonotonic
   Rademacher pairs `(rademacherBool, rademacherBool)` and `(rademacherBool, -rademacherBool)` on
   `(Bool, fairBoolMeasure)` witness non-vacuity and non-tautology of `PQD` and `NQD` at both the
   measure and random-variable levels.
3. **Comonotonicity and hierarchy strictness**: comonotonicity (`Monovary`) implies positive
   association and hence `PQD`, while independent Rademacher coordinates on `Bool × Bool` and the
   three-point counterexample separate the outer implications of the hierarchy:
   comonotonicity ⟹ positive association and `PQD` ⟹ nonnegative covariance.

## Main definitions

* `PaperLib.Statistics.Dependence.uniformFinThreeMeasure`: uniform probability measure on `Fin 3`.
* `PaperLib.Statistics.Dependence.symFinThree`: symmetric centered observable mapping
  `0 ↦ -1`, `1 ↦ 0`, `2 ↦ 1`.
* `PaperLib.Statistics.Dependence.sqFinThree`: squared observable `i ↦ symFinThree i ^ 2`.

## Main results

* `PaperLib.Statistics.Dependence.integral_uniformFinThreeMeasure`,
  `PaperLib.Statistics.Dependence.memLp_symFinThree`,
  `PaperLib.Statistics.Dependence.memLp_sqFinThree`,
  `PaperLib.Statistics.Dependence.integral_symFinThree`,
  `PaperLib.Statistics.Dependence.integral_sqFinThree`: integration and `L²` integrability on the
  uniform three-point space.
* `PaperLib.Statistics.Dependence.covariance_symFinThree_sqFinThree`,
  `PaperLib.Statistics.Dependence.pearsonCorr_symFinThree_sqFinThree`,
  `PaperLib.Statistics.Dependence.not_isPosQuadrantDepFun_symFinThree_sqFinThree`,
  `PaperLib.Statistics.Dependence.not_isNegQuadrantDepFun_symFinThree_sqFinThree`,
  `PaperLib.Statistics.Dependence.not_indepFun_symFinThree_sqFinThree`: uncorrelated dependent
  three-point counterexample.
* `PaperLib.Statistics.Dependence.isPosQuadrantDepFun_rademacherBool_self`,
  `PaperLib.Statistics.Dependence.not_isNegQuadrantDepFun_rademacherBool_self`,
  `PaperLib.Statistics.Dependence.isNegQuadrantDepFun_rademacherBool_neg`,
  `PaperLib.Statistics.Dependence.not_isPosQuadrantDepFun_rademacherBool_neg`,
  `PaperLib.Statistics.Dependence.exists_isPosQuadrantDep`,
  `PaperLib.Statistics.Dependence.exists_isNegQuadrantDep`,
  `PaperLib.Statistics.Dependence.exists_not_isPosQuadrantDep`,
  `PaperLib.Statistics.Dependence.exists_not_isNegQuadrantDep`,
  `PaperLib.Statistics.Dependence.exists_isPosQuadrantDepFun`,
  `PaperLib.Statistics.Dependence.exists_not_isPosQuadrantDepFun`,
  `PaperLib.Statistics.Dependence.exists_isNegQuadrantDepFun`,
  `PaperLib.Statistics.Dependence.exists_not_isNegQuadrantDepFun`: Rademacher polarity and
  measure- and variable-level non-vacuity witnesses.
* `PaperLib.Statistics.Dependence.Monovary.isAssociated_prodMk`,
  `PaperLib.Statistics.Dependence.Monovary.isPosQuadrantDepFun`,
  `PaperLib.Statistics.Dependence.isAssociated_rademacherBool_prod`,
  `PaperLib.Statistics.Dependence.not_monovary_rademacherBool_prod`,
  `PaperLib.Statistics.Dependence.exists_isAssociated_not_monovary`,
  `PaperLib.Statistics.Dependence.exists_covariance_nonneg_not_isPosQuadrantDepFun`:
  comonotonicity-to-association implication and strictness separations.

## References

* E. L. Lehmann, *Some concepts of dependence*, Ann. Math. Statist. **37** (1966), no. 5,
  1137–1153.
* J. D. Esary, F. Proschan, and D. W. Walkup, *Association of random variables, with applications*,
  Ann. Math. Statist. **38** (1967), no. 5, 1466–1474.
* R. B. Nelsen, *An Introduction to Copulas*, 2nd ed., Springer Series in Statistics, Springer,
  New York, 2006.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, Chapters 3–4, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* [L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*][wasserman2004]
  (2004), Springer Texts in Statistics, Chapter 3, doi:10.1007/978-0-387-21736-9,
  ISBN 0-387-40272-1, Zbl 1053.62005.

## Tags

quadrant dependence, positive association, comonotonicity, Rademacher, counterexample
-/

public section

open MeasureTheory Set
open _root_.ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace PaperLib.Statistics.Dependence

noncomputable section

/-! ### Counterexamples, Nontrivial Witnesses, and Hierarchy Strictness -/

section WitnessesAndHierarchy

/-- The uniform probability measure
`(3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)` on `Fin 3`. -/
def uniformFinThreeMeasure : Measure (Fin 3) :=
  (3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

/-- Definitional unfolding of `PaperLib.Statistics.Dependence.uniformFinThreeMeasure`. -/
theorem uniformFinThreeMeasure_def :
    uniformFinThreeMeasure =
      (3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2) := (rfl)

/-- `uniformFinThreeMeasure` is a probability measure on `Fin 3`. -/
instance instIsProbabilityMeasureUniformFinThreeMeasure :
    IsProbabilityMeasure uniformFinThreeMeasure where
  measure_univ := by
    rw [uniformFinThreeMeasure_def, smul_apply, add_apply, add_apply,
      Measure.dirac_apply_of_mem trivial, Measure.dirac_apply_of_mem trivial,
      Measure.dirac_apply_of_mem trivial, smul_eq_mul]
    have h3 : (1 : ℝ≥0∞) + 1 + 1 = 3 := by norm_num
    rw [h3]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Every singleton `{i}` in `Fin 3` has measure `3⁻¹` under `uniformFinThreeMeasure`. -/
@[simp, grind =]
theorem uniformFinThreeMeasure_singleton (i : Fin 3) :
    uniformFinThreeMeasure {i} = 3⁻¹ := by
  fin_cases i <;> simp [uniformFinThreeMeasure_def]

/-- Integration against `uniformFinThreeMeasure` averages a function over `0`, `1`, and `2`. -/
@[simp, grind =]
theorem integral_uniformFinThreeMeasure (f : Fin 3 → ℝ) :
    ∫ i, f i ∂uniformFinThreeMeasure = (f 0 + f 1 + f 2) / 3 := by
  rw [uniformFinThreeMeasure_def, integral_smul_measure,
    integral_add_measure
      (Integrable.add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)))
      (integrable_dirac (by simp)),
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul]
  ring

private lemma uniformFinThreeMeasure_real_eq (s : Set (Fin 3)) :
    uniformFinThreeMeasure.real s =
      (s.indicator (1 : Fin 3 → ℝ) 0 + s.indicator (1 : Fin 3 → ℝ) 1 +
        s.indicator (1 : Fin 3 → ℝ) 2) / 3 := by
  rw [← integral_indicator_one .of_discrete, integral_uniformFinThreeMeasure]

/-- Symmetric centered observable on `Fin 3` mapping `0 ↦ -1`, `1 ↦ 0`, and `2 ↦ 1`. -/
def symFinThree : Fin 3 → ℝ
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- Explicit formula `symFinThree i = i.val - 1` on `Fin 3`. -/
theorem symFinThree_def (i : Fin 3) : symFinThree i = (i.val : ℝ) - 1 := by
  fin_cases i <;> norm_num [symFinThree]

/-- Value of `symFinThree` at `0`. -/
@[simp, grind =] theorem symFinThree_zero : symFinThree 0 = -1 := (rfl)

/-- Value of `symFinThree` at `1`. -/
@[simp, grind =] theorem symFinThree_one : symFinThree 1 = 0 := (rfl)

/-- Value of `symFinThree` at `2`. -/
@[simp, grind =] theorem symFinThree_two : symFinThree 2 = 1 := (rfl)

/-- Squared observable `i ↦ (symFinThree i) ^ 2` on `Fin 3`, mapping `0 ↦ 1`, `1 ↦ 0`, `2 ↦ 1`. -/
def sqFinThree (i : Fin 3) : ℝ := symFinThree i ^ 2

/-- Definitional unfolding of `PaperLib.Statistics.Dependence.sqFinThree`. -/
theorem sqFinThree_def (i : Fin 3) : sqFinThree i = symFinThree i ^ 2 := (rfl)

/-- Value of `sqFinThree` at `0`. -/
@[simp, grind =] theorem sqFinThree_zero : sqFinThree 0 = 1 := by norm_num [sqFinThree]

/-- Value of `sqFinThree` at `1`. -/
@[simp, grind =] theorem sqFinThree_one : sqFinThree 1 = 0 := by norm_num [sqFinThree]

/-- Value of `sqFinThree` at `2`. -/
@[simp, grind =] theorem sqFinThree_two : sqFinThree 2 = 1 := by norm_num [sqFinThree]

/-- `symFinThree` belongs to `L²(uniformFinThreeMeasure)`. -/
theorem memLp_symFinThree : MemLp symFinThree 2 uniformFinThreeMeasure := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun i ↦ ?_)
  fin_cases i <;> simp

/-- `sqFinThree` belongs to `L²(uniformFinThreeMeasure)`. -/
theorem memLp_sqFinThree : MemLp sqFinThree 2 uniformFinThreeMeasure := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun i ↦ ?_)
  fin_cases i <;> simp

/-- `symFinThree` is centered under `uniformFinThreeMeasure`. -/
theorem integral_symFinThree : ∫ i, symFinThree i ∂uniformFinThreeMeasure = 0 := by
  simp

/-- `sqFinThree` has expectation `2 / 3` under `uniformFinThreeMeasure`. -/
theorem integral_sqFinThree : ∫ i, sqFinThree i ∂uniformFinThreeMeasure = 2 / 3 := by
  simp only [integral_uniformFinThreeMeasure, Fin.isValue, sqFinThree_zero, sqFinThree_one,
    sqFinThree_two, add_zero]
  norm_num

/-- On `(Fin 3, uniformFinThreeMeasure)`, `symFinThree` and `sqFinThree` are uncorrelated. -/
theorem covariance_symFinThree_sqFinThree :
    cov[symFinThree, sqFinThree; uniformFinThreeMeasure] = 0 := by
  rw [covariance_eq_sub memLp_symFinThree memLp_sqFinThree]
  change (∫ i, symFinThree i * sqFinThree i ∂uniformFinThreeMeasure) -
      (∫ i, symFinThree i ∂uniformFinThreeMeasure) *
        (∫ i, sqFinThree i ∂uniformFinThreeMeasure) = 0
  rw [integral_symFinThree, zero_mul, sub_zero]
  simp

/-- On `(Fin 3, uniformFinThreeMeasure)`, `symFinThree` and `sqFinThree` have zero Pearson
correlation. -/
theorem pearsonCorr_symFinThree_sqFinThree :
    pearsonCorr symFinThree sqFinThree uniformFinThreeMeasure = 0 := by
  rw [pearsonCorr_def, covariance_symFinThree_sqFinThree, zero_div]

/-- `(symFinThree, sqFinThree)` fails positive quadrant dependence at `(-1, 0)`, where
`ℙ(X ≤ -1) ℙ(Y ≤ 0) = 1/9 > 0 = ℙ(X ≤ -1, Y ≤ 0)`. -/
theorem not_isPosQuadrantDepFun_symFinThree_sqFinThree :
    ¬ IsPosQuadrantDepFun symFinThree sqFinThree uniformFinThreeMeasure := by
  intro h
  have hval := (isPosQuadrantDepFun_iff.mp h) (-1) 0
  simp only [uniformFinThreeMeasure_real_eq] at hval
  norm_num at hval

/-- `(symFinThree, sqFinThree)` fails negative quadrant dependence at `(0, 0)`, where
`ℙ(X ≤ 0, Y ≤ 0) = 1/3 > 2/9 = ℙ(X ≤ 0) ℙ(Y ≤ 0)`. -/
theorem not_isNegQuadrantDepFun_symFinThree_sqFinThree :
    ¬ IsNegQuadrantDepFun symFinThree sqFinThree uniformFinThreeMeasure := by
  intro h
  have hval := (isNegQuadrantDepFun_iff.mp h) 0 0
  simp only [uniformFinThreeMeasure_real_eq] at hval
  norm_num at hval

/-- Despite having zero covariance and Pearson correlation, `symFinThree` and `sqFinThree` are not
independent under `uniformFinThreeMeasure`. -/
theorem not_indepFun_symFinThree_sqFinThree :
    ¬ (symFinThree ⟂ᵢ[uniformFinThreeMeasure] sqFinThree) :=
  fun h ↦ not_isPosQuadrantDepFun_symFinThree_sqFinThree h.isPosQuadrantDepFun

private lemma aemeasurable_rademacherBool :
    AEMeasurable rademacherBool fairBoolMeasure :=
  Measurable.of_discrete.aemeasurable

/-- Comonotonic Rademacher pair `(rademacherBool, rademacherBool)` is positively quadrant dependent
on `(Bool, fairBoolMeasure)`. -/
theorem isPosQuadrantDepFun_rademacherBool_self :
    IsPosQuadrantDepFun rademacherBool rademacherBool fairBoolMeasure :=
  isAssociated_rademacherBool_self.isPosQuadrantDepFun
    aemeasurable_rademacherBool aemeasurable_rademacherBool

/-- Comonotonic Rademacher pair `(rademacherBool, rademacherBool)` is not negatively quadrant
dependent on `(Bool, fairBoolMeasure)`. -/
theorem not_isNegQuadrantDepFun_rademacherBool_self :
    ¬ IsNegQuadrantDepFun rademacherBool rademacherBool fairBoolMeasure := by
  intro h
  have hcov := h.covariance_nonpos memLp_rademacherBool memLp_rademacherBool
  rw [covariance_self aemeasurable_rademacherBool, variance_rademacherBool] at hcov
  linarith

/-- Countermonotonic Rademacher pair `(rademacherBool, -rademacherBool)` is negatively quadrant
dependent on `(Bool, fairBoolMeasure)`. -/
theorem isNegQuadrantDepFun_rademacherBool_neg :
    IsNegQuadrantDepFun rademacherBool (-rademacherBool) fairBoolMeasure := by
  rw [isNegQuadrantDepFun_iff]
  intro x y
  rcases le_or_gt 1 x with hx1 | hx1
  · have huniv : {b : Bool | rademacherBool b ≤ x} = Set.univ :=
      eq_univ_iff_forall.mpr fun b ↦ by
        cases b <;> simp only [mem_ofPred_eq, rademacherBool_false, rademacherBool_true] <;>
          linarith
    rw [huniv, probReal_univ, one_mul]
    exact measureReal_mono fun _ h ↦ h.2
  · rcases le_or_gt 1 y with hy1 | hy1
    · have huniv : {b : Bool | (-rademacherBool) b ≤ y} = Set.univ :=
        eq_univ_iff_forall.mpr fun b ↦ by
          cases b <;>
            simp only [mem_ofPred_eq, Pi.neg_apply, rademacherBool_false, rademacherBool_true,
              neg_neg] <;>
            linarith
      rw [huniv, probReal_univ, mul_one]
      exact measureReal_mono fun _ h ↦ h.1
    · have hempty : {b : Bool | rademacherBool b ≤ x ∧ (-rademacherBool) b ≤ y} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
          cases b <;>
            simp only [mem_ofPred_eq, Pi.neg_apply, rademacherBool_false, rademacherBool_true,
              neg_neg] at hb <;>
            linarith
      rw [hempty, measureReal_empty]
      exact mul_nonneg measureReal_nonneg measureReal_nonneg

/-- Countermonotonic Rademacher pair `(rademacherBool, -rademacherBool)` is not positively quadrant
dependent on `(Bool, fairBoolMeasure)`. -/
theorem not_isPosQuadrantDepFun_rademacherBool_neg :
    ¬ IsPosQuadrantDepFun rademacherBool (-rademacherBool) fairBoolMeasure := by
  intro h
  have hcov := h.covariance_nonneg memLp_rademacherBool memLp_rademacherBool.neg
  rw [covariance_neg_right, covariance_self aemeasurable_rademacherBool,
    variance_rademacherBool] at hcov
  linarith

/-- Non-vacuity witness for `ProbabilityTheory.IsPosQuadrantDep`: there exists a bivariate
probability measure that is strictly positively quadrant dependent (not independent). -/
theorem exists_isPosQuadrantDep :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ IsPosQuadrantDep π ∧ ¬ IsNegQuadrantDep π :=
  ⟨fairBoolMeasure.map fun b ↦ (rademacherBool b, rademacherBool b), inferInstance,
    (isPosQuadrantDepFun_iff_map aemeasurable_rademacherBool
      aemeasurable_rademacherBool).mp isPosQuadrantDepFun_rademacherBool_self,
    fun hneg ↦ not_isNegQuadrantDepFun_rademacherBool_self
      ((isNegQuadrantDepFun_iff_map aemeasurable_rademacherBool
        aemeasurable_rademacherBool).mpr hneg)⟩

/-- Non-vacuity witness for `ProbabilityTheory.IsNegQuadrantDep`: there exists a bivariate
probability measure that is strictly negatively quadrant dependent (not independent). -/
theorem exists_isNegQuadrantDep :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ IsNegQuadrantDep π ∧ ¬ IsPosQuadrantDep π :=
  ⟨fairBoolMeasure.map fun b ↦ (rademacherBool b, (-rademacherBool) b), inferInstance,
    (isNegQuadrantDepFun_iff_map aemeasurable_rademacherBool
      aemeasurable_rademacherBool.neg).mp isNegQuadrantDepFun_rademacherBool_neg,
    fun hpos ↦ not_isPosQuadrantDepFun_rademacherBool_neg
      ((isPosQuadrantDepFun_iff_map aemeasurable_rademacherBool
        aemeasurable_rademacherBool.neg).mpr hpos)⟩

/-- Non-tautology witness for `ProbabilityTheory.IsPosQuadrantDep`: there exists a bivariate
probability measure failing positive quadrant dependence. -/
theorem exists_not_isPosQuadrantDep :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ ¬ IsPosQuadrantDep π := by
  obtain ⟨π, hprob, _, hnot⟩ := exists_isNegQuadrantDep
  exact ⟨π, hprob, hnot⟩

/-- Non-tautology witness for `ProbabilityTheory.IsNegQuadrantDep`: there exists a bivariate
probability measure failing negative quadrant dependence. -/
theorem exists_not_isNegQuadrantDep :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧ ¬ IsNegQuadrantDep π := by
  obtain ⟨π, hprob, _, hnot⟩ := exists_isPosQuadrantDep
  exact ⟨π, hprob, hnot⟩

/-- Non-vacuity witness for `ProbabilityTheory.IsPosQuadrantDepFun` on `(Bool, fairBoolMeasure)`. -/
theorem exists_isPosQuadrantDepFun :
    ∃ X Y : Bool → ℝ, IsPosQuadrantDepFun X Y fairBoolMeasure ∧
      ¬ IsNegQuadrantDepFun X Y fairBoolMeasure :=
  ⟨rademacherBool, rademacherBool, isPosQuadrantDepFun_rademacherBool_self,
    not_isNegQuadrantDepFun_rademacherBool_self⟩

/-- Non-tautology witness for `ProbabilityTheory.IsPosQuadrantDepFun` on
`(Bool, fairBoolMeasure)`. -/
theorem exists_not_isPosQuadrantDepFun :
    ∃ X Y : Bool → ℝ, ¬ IsPosQuadrantDepFun X Y fairBoolMeasure :=
  ⟨rademacherBool, -rademacherBool, not_isPosQuadrantDepFun_rademacherBool_neg⟩

/-- Non-vacuity witness for `ProbabilityTheory.IsNegQuadrantDepFun` on `(Bool, fairBoolMeasure)`. -/
theorem exists_isNegQuadrantDepFun :
    ∃ X Y : Bool → ℝ, IsNegQuadrantDepFun X Y fairBoolMeasure ∧
      ¬ IsPosQuadrantDepFun X Y fairBoolMeasure :=
  ⟨rademacherBool, -rademacherBool, isNegQuadrantDepFun_rademacherBool_neg,
    not_isPosQuadrantDepFun_rademacherBool_neg⟩

/-- Non-tautology witness for `ProbabilityTheory.IsNegQuadrantDepFun` on
`(Bool, fairBoolMeasure)`. -/
theorem exists_not_isNegQuadrantDepFun :
    ∃ X Y : Bool → ℝ, ¬ IsNegQuadrantDepFun X Y fairBoolMeasure :=
  ⟨rademacherBool, rademacherBool, not_isNegQuadrantDepFun_rademacherBool_self⟩

/-- **Comonotonicity implies positive association**: any pair `(X, Y)` of functions into linearly
ordered measurable spaces satisfying `Monovary X Y` is positively associated on `α × β` under any
probability measure `μ`. -/
theorem Monovary.isAssociated_prodMk {Ω α β : Type*} [MeasurableSpace Ω] [LinearOrder α]
    [MeasurableSpace α] [LinearOrder β] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hXY : Monovary X Y) :
    IsAssociated (fun ω ↦ (X ω, Y ω)) μ := by
  rw [isAssociated_iff]
  intro f g hf hg _ _ hfZ hgZ
  refine covariance_nonneg_of_monovary (fun ω₁ ω₂ hlt ↦ ?_) hfZ hgZ
  rcases lt_trichotomy (Y ω₁) (Y ω₂) with hy | hy | hy
  · exact hf ⟨hXY hy, hy.le⟩
  · rcases le_total (X ω₁) (X ω₂) with hx | hx
    · exact hf ⟨hx, hy.le⟩
    · exact absurd (hg ⟨hx, hy.ge⟩) hlt.not_ge
  · exact absurd (hg ⟨hXY hy, hy.le⟩) hlt.not_ge

/-- Any comonotonic (`Monovary`) `AEMeasurable` pair of real random variables on a probability
space is positively quadrant dependent. -/
theorem Monovary.isPosQuadrantDepFun {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hXY : Monovary X Y)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) : IsPosQuadrantDepFun X Y μ :=
  (Monovary.isAssociated_prodMk hXY).isPosQuadrantDepFun hX hY

/-- Two independent Rademacher variables `(rademacherBool ∘ Prod.fst, rademacherBool ∘ Prod.snd)`
on `(Bool × Bool, fairBoolMeasure.prod fairBoolMeasure)` are positively associated. -/
theorem isAssociated_rademacherBool_prod :
    IsAssociated (fun p : Bool × Bool ↦ (rademacherBool p.1, rademacherBool p.2))
      (fairBoolMeasure.prod fairBoolMeasure) := by
  have hmono : Monotone rademacherBool := by
    intro b₁ b₂ hb
    cases b₁ <;> cases b₂ <;> first | exact absurd hb (by decide) | simp
  exact (isAssociated_id_prod (isAssociated_of_linearOrder (id : Bool → Bool))).comp_monotone
    (φ := Prod.map rademacherBool rademacherBool)
    (hmono.prodMap hmono) Measurable.of_discrete

/-- Two independent Rademacher variables `(rademacherBool ∘ Prod.fst, rademacherBool ∘ Prod.snd)`
on `Bool × Bool` fail comonotonicity (`Monovary`) on `(true, false)` and `(false, true)`. -/
theorem not_monovary_rademacherBool_prod :
    ¬ Monovary (rademacherBool ∘ (Prod.fst : Bool × Bool → Bool))
      (rademacherBool ∘ (Prod.snd : Bool × Bool → Bool)) := by
  intro h
  have hlt : (rademacherBool ∘ Prod.snd) (true, false) <
      (rademacherBool ∘ Prod.snd) (false, true) := by simp
  have hle := h hlt
  simp only [Function.comp_apply, rademacherBool_true, rademacherBool_false] at hle
  norm_num at hle

/-- **Strictness of comonotonicity ⟹ positive association**: on the nontrivial space
`(Bool × Bool, fairBoolMeasure.prod fairBoolMeasure)`, there exists a square-integrable pair that
is positively associated yet not comonotonic. -/
theorem exists_isAssociated_not_monovary :
    ∃ X Y : Bool × Bool → ℝ,
      MemLp X 2 (fairBoolMeasure.prod fairBoolMeasure) ∧
      MemLp Y 2 (fairBoolMeasure.prod fairBoolMeasure) ∧
      IsAssociated (fun p ↦ (X p, Y p)) (fairBoolMeasure.prod fairBoolMeasure) ∧
      ¬ Monovary X Y :=
  ⟨rademacherBool ∘ Prod.fst, rademacherBool ∘ Prod.snd,
    memLp_rademacherBool.comp_fst fairBoolMeasure,
    memLp_rademacherBool.comp_snd fairBoolMeasure,
    isAssociated_rademacherBool_prod, not_monovary_rademacherBool_prod⟩

/-- **Strictness of PQD ⟹ nonnegative covariance**: on `(Fin 3, uniformFinThreeMeasure)`, there
exists a square-integrable pair with `0 ≤ cov[X, Y; μ]` that fails `IsPosQuadrantDepFun`. -/
theorem exists_covariance_nonneg_not_isPosQuadrantDepFun :
    ∃ X Y : Fin 3 → ℝ,
      MemLp X 2 uniformFinThreeMeasure ∧
      MemLp Y 2 uniformFinThreeMeasure ∧
      0 ≤ cov[X, Y; uniformFinThreeMeasure] ∧
      ¬ IsPosQuadrantDepFun X Y uniformFinThreeMeasure :=
  ⟨symFinThree, sqFinThree, memLp_symFinThree, memLp_sqFinThree,
    by rw [covariance_symFinThree_sqFinThree], not_isPosQuadrantDepFun_symFinThree_sqFinThree⟩

end WitnessesAndHierarchy

end

end PaperLib.Statistics.Dependence

end
