/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.OptimalDesign.MeasureKieferWolfowitz
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Kiefer–Wolfowitz $D$-Optimality, Atwood Efficiency Bounds, and Fedorov–Wynn Ascent

This module develops a unified probability-measure interface for $D$- and $G$-optimal
experimental designs under `PaperLib.Statistics.ExperimentalDesign`, built directly on the
canonical Fisher information matrix `ProbabilityTheory.designInfoMatrix`, optimality predicates
`ProbabilityTheory.IsDOptimalMeasure` and `ProbabilityTheory.IsGOptimalMeasure`, convex
combinations `MeasureTheory.ProbabilityMeasure.convexComb`, and matrix log-determinant calculus
from `PaperLib.Analysis.Matrix.LogDet`, all verified under standard Lean axioms.

## Main definitions

* `fisherDesignMatrix`: Bochner-integral Fisher information matrix of a probability measure.
* `predictionVariance`, `maxPredictionVariance`: standardized and worst-case prediction variance.
* `IsDOptimalDesign`, `IsGOptimalDesign`: $D$- and $G$-optimal approximate design predicates,
  bridged 1:1 to `ProbabilityTheory.IsDOptimalMeasure` and `ProbabilityTheory.IsGOptimalMeasure`.

## Main results

* `strictConcaveOn_logDet_posDef`, `logDet_fisherDesignMatrix_mix_gt`,
  `IsDOptimalDesign.fisherDesignMatrix_eq`: strict concavity of `log det` and uniqueness of the
  optimal Fisher information matrix.
* `hasDerivAt_logDet_fisherDesignMatrix_mix`, `hasDerivAt_logDet_fisherDesignMatrix_dirac`,
  `fderiv_logDet_fisherDesignMatrix_sub`: directional and Fréchet derivatives of `log det`.
* `kieferWolfowitz_dOptimal_iff_gOptimal`, `kieferWolfowitz_tfae`,
  `isDOptimalDesign_support_predictionVariance_eq_card`, `exists_isDOptimalDesign_of_compact`:
  four-way Kiefer–Wolfowitz equivalence, support saturation, and compact existence.
* `logDet_le_card_mul_log_trace_div_card`, `logDet_sub_le_maxPredictionVariance_sub_card`,
  `logDet_sub_le_card_mul_log_maxPredictionVariance_div_card`,
  `card_div_maxPredictionVariance_le_dEfficiency`: Atwood and Kiefer–Wolfowitz $D$-efficiency
  bounds.
* `det_one_sub_smul_add_smul_elemInfoMatrix`, `fedorovWynn_step_det_gt`,
  `fedorovWynn_step_mix_det_gt`: Fedorov–Wynn rank-one ascent formula and strict improvement.
* `predictionVariance_mulVec`, `maxPredictionVariance_mulVec`, `isDOptimalDesign_mulVec_iff`,
  `isGOptimalDesign_mulVec_iff`: $\mathrm{GL}(p, \mathbb{R})$-equivariance under invertible linear
  reparameterizations.

## References

* J. Kiefer and J. Wolfowitz, *The Equivalence of Two Extremum Problems*,
  Canadian Journal of Mathematics 12 (1960), 363–366, doi:10.4153/cjm-1960-030-4.
* C. L. Atwood, *Sequences Converging to $D$-Optimal Designs of Experiments*,
  Ann. Statist. 1 (1973), no. 2, 342–352, doi:10.1214/aos/1176342371.
* H. P. Wynn, *The Sequential Generation of $D$-Optimum Experimental Designs*,
  Ann. Math. Statist. 41 (1970), no. 5, 1655–1664, doi:10.1214/aoms/1177696809.
* F. Pukelsheim, *Optimal Design of Experiments*,
  SIAM, Philadelphia, 2006 (orig. 1993), doi:10.1137/1.9780898719109.

## Tags

experimental design, Kiefer-Wolfowitz, D-optimality, G-optimality, Atwood bound, Fedorov-Wynn
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped BigOperators Matrix ENNReal

namespace PaperLib.Statistics.ExperimentalDesign

/-! ### 1. Fisher Design Matrix and Convex-Mixture API -/

section FisherDesignMatrix

open scoped Matrix.Norms.L2Operator

variable {X ι : Type*}

/-- The Fisher information matrix `∫ x, f x (f x)ᵀ ∂(ξ : Measure X)` of a Borel probability
measure `ξ : ProbabilityMeasure X` for regression map `f : X → ι → ℝ`. -/
def fisherDesignMatrix [MeasurableSpace X] [Fintype ι] (f : X → ι → ℝ)
    (ξ : ProbabilityMeasure X) : Matrix ι ι ℝ := by
  classical exact ProbabilityTheory.designInfoMatrix f ξ

/-- Definitional bridge from `fisherDesignMatrix` to `ProbabilityTheory.designInfoMatrix`. -/
theorem fisherDesignMatrix_def [MeasurableSpace X] [Fintype ι] [DecidableEq ι] (f : X → ι → ℝ)
    (ξ : ProbabilityMeasure X) :
    fisherDesignMatrix f ξ = ProbabilityTheory.designInfoMatrix f ξ := by
  dsimp [fisherDesignMatrix]; congr!

/-- Bochner-integral representation of `fisherDesignMatrix`. -/
theorem fisherDesignMatrix_eq_integral [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    fisherDesignMatrix f ξ = ∫ x, ProbabilityTheory.elemInfoMatrix (f x) ∂(ξ : Measure X) := by
  rw [fisherDesignMatrix_def, ProbabilityTheory.designInfoMatrix_def]

/-- Entrywise Bochner-integral formula for `fisherDesignMatrix` under integrability. -/
theorem fisherDesignMatrix_apply [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {f : X → ι → ℝ} {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X))
    (i j : ι) : fisherDesignMatrix f ξ i j = ∫ x, f x i * f x j ∂(ξ : Measure X) := by
  rw [fisherDesignMatrix_def]; exact ProbabilityTheory.designInfoMatrix_apply hint i j

/-- Every `fisherDesignMatrix f ξ` is real symmetric (`IsHermitian`). -/
theorem fisherDesignMatrix_isHermitian [MeasurableSpace X] [Fintype ι] (f : X → ι → ℝ)
    (ξ : ProbabilityMeasure X) : (fisherDesignMatrix f ξ).IsHermitian := by
  classical rw [fisherDesignMatrix_def]; exact ProbabilityTheory.designInfoMatrix_isHermitian f ξ

/-- Under integrability of `elemInfoMatrix ∘ f`, `fisherDesignMatrix f ξ` is positive
semidefinite. -/
theorem fisherDesignMatrix_posSemidef [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {f : X → ι → ℝ} {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X)) :
    (fisherDesignMatrix f ξ).PosSemidef := by
  rw [fisherDesignMatrix_def]; exact ProbabilityTheory.designInfoMatrix_posSemidef hint

/-- On `[MeasurableSingletonClass X]`, `fisherDesignMatrix` of a `DiscreteDesign` agrees with
`ProbabilityTheory.infoMatrix`. -/
@[simp]
theorem fisherDesignMatrix_toMeasure [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype ι] (f : X → ι → ℝ) (ξ : ProbabilityTheory.DiscreteDesign X) :
    fisherDesignMatrix f ξ.toMeasure.toProbabilityMeasure = ProbabilityTheory.infoMatrix f ξ := by
  classical rw [fisherDesignMatrix_def]; exact ProbabilityTheory.designInfoMatrix_toMeasure f ξ

/-- For measurable `f`, `fisherDesignMatrix` of a `DiscreteDesign` agrees with
`ProbabilityTheory.infoMatrix` without `[MeasurableSingletonClass X]`. -/
theorem fisherDesignMatrix_toMeasure_of_measurable [MeasurableSpace X] [Fintype ι]
    {f : X → ι → ℝ} (hf : Measurable f) (ξ : ProbabilityTheory.DiscreteDesign X) :
    fisherDesignMatrix f ξ.toMeasure.toProbabilityMeasure = ProbabilityTheory.infoMatrix f ξ := by
  classical
  rw [fisherDesignMatrix_def]; exact ProbabilityTheory.designInfoMatrix_toMeasure_of_measurable hf ξ

/-- On `[MeasurableSingletonClass X]`, `fisherDesignMatrix` at a Dirac measure equals
`ProbabilityTheory.elemInfoMatrix (f x)`. -/
@[simp]
theorem fisherDesignMatrix_dirac [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype ι] (f : X → ι → ℝ) (x : X) :
    fisherDesignMatrix f (Measure.dirac x).toProbabilityMeasure =
      ProbabilityTheory.elemInfoMatrix (f x) := by
  classical rw [fisherDesignMatrix_eq_integral, Measure.coe_toProbabilityMeasure,
    integral_dirac _ _]

/-- For measurable `f`, `fisherDesignMatrix` at a Dirac measure equals
`ProbabilityTheory.elemInfoMatrix (f x)` without `[MeasurableSingletonClass X]`. -/
theorem fisherDesignMatrix_dirac_of_measurable [MeasurableSpace X] [Fintype ι]
    {f : X → ι → ℝ} (hf : Measurable f) (x : X) :
    fisherDesignMatrix f (Measure.dirac x).toProbabilityMeasure =
      ProbabilityTheory.elemInfoMatrix (f x) := by
  classical
  have hsm : StronglyMeasurable (fun y ↦ ProbabilityTheory.elemInfoMatrix (f y)) :=
    (Matrix.measurable_iff.mpr fun i j ↦
      ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply j).comp hf)).stronglyMeasurable
  rw [fisherDesignMatrix_eq_integral, Measure.coe_toProbabilityMeasure]
  exact integral_dirac' _ _ hsm

/-- Integrability is preserved under `ProbabilityMeasure.convexComb`. -/
theorem integrable_convexComb [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E]
    {g : X → E} {ξ₁ ξ₂ : ProbabilityMeasure X}
    (h₁ : Integrable g (ξ₁ : Measure X)) (h₂ : Integrable g (ξ₂ : Measure X))
    {a b : ℝ≥0∞} (hab : a + b = 1) :
    Integrable g (ProbabilityMeasure.convexComb hab ξ₁ ξ₂ : Measure X) := by
  have ha : a ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb : b ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  rw [ProbabilityMeasure.toMeasure_convexComb]
  exact (h₁.smul_measure ha).add_measure (h₂.smul_measure hb)

/-- Linearity of `fisherDesignMatrix` under `ProbabilityMeasure.convexComb`. -/
theorem fisherDesignMatrix_convexComb [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {f : X → ι → ℝ} {ξ₁ ξ₂ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ₂ : Measure X))
    {a b : ℝ≥0∞} (hab : a + b = 1) :
    fisherDesignMatrix f (ProbabilityMeasure.convexComb hab ξ₁ ξ₂) =
      a.toReal • fisherDesignMatrix f ξ₁ + b.toReal • fisherDesignMatrix f ξ₂ := by
  have ha : a ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb : b ≠ ⊤ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  rw [fisherDesignMatrix_eq_integral, ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (h₁.smul_measure ha) (h₂.smul_measure hb),
    integral_smul_measure, integral_smul_measure,
    fisherDesignMatrix_eq_integral, fisherDesignMatrix_eq_integral]

/-- Convex-mixture linearity of `fisherDesignMatrix` on `ProbabilityMeasure X` for real weight
`t ∈ [0, 1]`. -/
theorem fisherDesignMatrix_mix [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {f : X → ι → ℝ} {ξ₁ ξ₂ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ₂ : Measure X))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]) :
    fisherDesignMatrix f (ProbabilityMeasure.convexComb ht ξ₁ ξ₂) =
      (1 - t) • fisherDesignMatrix f ξ₁ + t • fisherDesignMatrix f ξ₂ := by
  rw [fisherDesignMatrix_convexComb h₁ h₂ ht,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0]

/-- Trace identity `Matrix.trace (A * fisherDesignMatrix f ξ) = ∫ x, f x ⬝ᵥ (A *ᵥ f x) ∂ξ`. -/
theorem trace_mul_fisherDesignMatrix [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {f : X → ι → ℝ} {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X)) :
    Matrix.trace (A * fisherDesignMatrix f ξ) =
      ∫ x, f x ⬝ᵥ (A *ᵥ f x) ∂(ξ : Measure X) := by
  rw [fisherDesignMatrix_def]; exact ProbabilityTheory.trace_mul_designInfoMatrix A hint

end FisherDesignMatrix

/-! ### 2. Standardized Prediction Variance and Optimal Design Predicates -/

section PredictionVarianceAndOptimality

open scoped Matrix.Norms.L2Operator

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def traceMulCLM (A : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨⟨⟨fun B ↦ Matrix.trace (A * B), fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add]⟩,
    fun _ _ ↦ by simp [Matrix.trace_smul]⟩,
    by change Continuous fun B : Matrix ι ι ℝ ↦ ∑ i, ∑ j, A i j * B j i; fun_prop⟩

/-- Standardized prediction variance `d(x, ξ) = f(x)ᵀ M(ξ)⁻¹ f(x)` of a design `ξ` at point
`x : X`. -/
def predictionVariance [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X)
    (x : X) : ℝ :=
  f x ⬝ᵥ ((fisherDesignMatrix f ξ)⁻¹ *ᵥ f x)

/-- Unapplied definitional equation for `predictionVariance`. -/
theorem predictionVariance_def [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    predictionVariance f ξ = fun x ↦ f x ⬝ᵥ ((fisherDesignMatrix f ξ)⁻¹ *ᵥ f x) := by rfl

/-- Pointwise evaluation of `predictionVariance`. -/
@[simp, grind =]
theorem predictionVariance_apply [MeasurableSpace X] (f : X → ι → ℝ)
    (ξ : ProbabilityMeasure X) (x : X) :
    predictionVariance f ξ x = f x ⬝ᵥ ((fisherDesignMatrix f ξ)⁻¹ *ᵥ f x) := by rfl

/-- Nonnegativity of `predictionVariance` when `fisherDesignMatrix f ξ` is positive definite. -/
theorem predictionVariance_nonneg [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X} (hpos : (fisherDesignMatrix f ξ).PosDef) (x : X) :
    0 ≤ predictionVariance f ξ x := by
  rw [predictionVariance_apply]
  simpa [star_trivial] using
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos.inv.posSemidef).2 (f x)

/-- Continuity of `predictionVariance f ξ` for continuous regression maps `f`. -/
theorem predictionVariance_continuous [TopologicalSpace X] [MeasurableSpace X] {f : X → ι → ℝ}
    (hf : Continuous f) (ξ : ProbabilityMeasure X) : Continuous (predictionVariance f ξ) := by
  simp only [predictionVariance_def, dotProduct, Matrix.mulVec]
  fun_prop

/-- Boundedness above of `predictionVariance f ξ` on compact spaces for continuous `f`. -/
theorem predictionVariance_bddAbove_of_compact [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] {f : X → ι → ℝ} (hf : Continuous f) (ξ : ProbabilityMeasure X) :
    BddAbove (Set.range (predictionVariance f ξ)) := by
  simpa only [Set.image_univ] using
    (isCompact_univ.image (predictionVariance_continuous hf ξ)).bddAbove

/-- Integrability of `predictionVariance f ξ` with respect to any design `η` having integrable
elementary information matrix. -/
theorem integrable_predictionVariance [MeasurableSpace X] {f : X → ι → ℝ}
    (ξ : ProbabilityMeasure X) {η : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (η : Measure X)) :
    Integrable (predictionVariance f ξ) (η : Measure X) :=
  ((traceMulCLM (fisherDesignMatrix f ξ)⁻¹).integrable_comp hint).congr
    (Filter.Eventually.of_forall fun x ↦
      ProbabilityTheory.trace_mul_elemInfoMatrix (fisherDesignMatrix f ξ)⁻¹ (f x))

/-- Integrated Kiefer–Wolfowitz trace identity:
`∫ x, predictionVariance f ξ x ∂(ξ : Measure X) = Fintype.card ι` when
`fisherDesignMatrix f ξ` is positive definite. -/
theorem integral_predictionVariance_eq_card [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X))
    (hpos : (fisherDesignMatrix f ξ).PosDef) :
    ∫ x, predictionVariance f ξ x ∂(ξ : Measure X) = Fintype.card ι := by
  simp only [predictionVariance_apply, fisherDesignMatrix_def]
  rw [fisherDesignMatrix_def] at hpos
  exact ProbabilityTheory.sum_quadForm_inv_designInfoMatrix_eq_card hint hpos

/-- Worst-case standardized prediction variance `sup_{x ∈ X} d(x, ξ)`. -/
def maxPredictionVariance [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) : ℝ :=
  ⨆ x : X, predictionVariance f ξ x

/-- Definitional unfolding of `maxPredictionVariance`. -/
theorem maxPredictionVariance_def [MeasurableSpace X] (f : X → ι → ℝ)
    (ξ : ProbabilityMeasure X) :
    maxPredictionVariance f ξ = ⨆ x : X, predictionVariance f ξ x := by rfl

/-- Pointwise bound `predictionVariance f ξ x ≤ maxPredictionVariance f ξ` when bounded above. -/
theorem predictionVariance_le_maxPredictionVariance [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X} (hbdd : BddAbove (Set.range (predictionVariance f ξ))) (x : X) :
    predictionVariance f ξ x ≤ maxPredictionVariance f ξ :=
  le_ciSup hbdd x

/-- Universal lower bound `Fintype.card ι ≤ maxPredictionVariance f ξ` for any design with
positive-definite information matrix and bounded prediction variance. -/
theorem card_le_maxPredictionVariance [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X))
    (hpos : (fisherDesignMatrix f ξ).PosDef)
    (hbdd : BddAbove (Set.range (predictionVariance f ξ))) :
    (Fintype.card ι : ℝ) ≤ maxPredictionVariance f ξ := by
  have hint_d := integrable_predictionVariance ξ hint
  have hle : ∫ x, predictionVariance f ξ x ∂(ξ : Measure X) ≤
      ∫ _ : X, maxPredictionVariance f ξ ∂(ξ : Measure X) :=
    integral_mono hint_d (integrable_const _) (predictionVariance_le_maxPredictionVariance hbdd)
  rw [integral_predictionVariance_eq_card hint hpos, integral_const, smul_eq_mul,
    measureReal_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one, one_mul] at hle
  exact hle

/-- A Borel probability measure `ξ` is $D$-optimal for `f : X → ι → ℝ` (bridged 1:1 to
`ProbabilityTheory.IsDOptimalMeasure`). -/
def IsDOptimalDesign [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) : Prop :=
  ProbabilityTheory.IsDOptimalMeasure f ξ

/-- Definitional unfolding of `IsDOptimalDesign` to `ProbabilityTheory.IsDOptimalMeasure`. -/
theorem isDOptimalDesign_def [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    IsDOptimalDesign f ξ = ProbabilityTheory.IsDOptimalMeasure f ξ := by rfl

/-- Exact equivalence between `IsDOptimalDesign` and `ProbabilityTheory.IsDOptimalMeasure`. -/
theorem isDOptimalDesign_iff_isDOptimalMeasure [MeasurableSpace X] (f : X → ι → ℝ)
    (ξ : ProbabilityMeasure X) :
    IsDOptimalDesign f ξ ↔ ProbabilityTheory.IsDOptimalMeasure f ξ := by rfl

/-- Intrinsic characterization of `IsDOptimalDesign` in terms of `fisherDesignMatrix`. -/
@[grind =]
theorem isDOptimalDesign_iff [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    IsDOptimalDesign f ξ ↔
      Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X) ∧
        (fisherDesignMatrix f ξ).PosDef ∧
        ∀ η : ProbabilityMeasure X,
          Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (η : Measure X) →
          (fisherDesignMatrix f η).det ≤ (fisherDesignMatrix f ξ).det := by
  simp only [isDOptimalDesign_iff_isDOptimalMeasure, ProbabilityTheory.isDOptimalMeasure_iff,
    fisherDesignMatrix_def]

/-- A Borel probability measure `ξ` is $G$-optimal for `f : X → ι → ℝ` (bridged 1:1 to
`ProbabilityTheory.IsGOptimalMeasure`). -/
def IsGOptimalDesign [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) : Prop :=
  ProbabilityTheory.IsGOptimalMeasure f ξ

/-- Definitional unfolding of `IsGOptimalDesign` to `ProbabilityTheory.IsGOptimalMeasure`. -/
theorem isGOptimalDesign_def [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    IsGOptimalDesign f ξ = ProbabilityTheory.IsGOptimalMeasure f ξ := by rfl

/-- Exact equivalence between `IsGOptimalDesign` and `ProbabilityTheory.IsGOptimalMeasure`. -/
theorem isGOptimalDesign_iff_isGOptimalMeasure [MeasurableSpace X] (f : X → ι → ℝ)
    (ξ : ProbabilityMeasure X) :
    IsGOptimalDesign f ξ ↔ ProbabilityTheory.IsGOptimalMeasure f ξ := by rfl

/-- Intrinsic characterization of `IsGOptimalDesign` in terms of `fisherDesignMatrix`,
`predictionVariance`, and `maxPredictionVariance`. -/
@[grind =]
theorem isGOptimalDesign_iff [MeasurableSpace X] (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    IsGOptimalDesign f ξ ↔
      Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X) ∧
        (fisherDesignMatrix f ξ).PosDef ∧
        BddAbove (Set.range (predictionVariance f ξ)) ∧
        ∀ η : ProbabilityMeasure X,
          Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (η : Measure X) →
          (fisherDesignMatrix f η).PosDef →
          BddAbove (Set.range (predictionVariance f η)) →
          maxPredictionVariance f ξ ≤ maxPredictionVariance f η := by
  simp only [isGOptimalDesign_iff_isGOptimalMeasure, ProbabilityTheory.isGOptimalMeasure_iff,
    fisherDesignMatrix_def, predictionVariance_def, maxPredictionVariance_def]

end PredictionVarianceAndOptimality

/-! ### 3. Strict Concavity of `log det` and Uniqueness of the Optimal Information Matrix -/

section StrictConcavityAndUniqueness

open scoped Matrix.Norms.L2Operator

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Strict concavity of `log det`** on the convex cone of positive-definite approximate design
Fisher information matrices `{M | M.PosDef ∧ ∃ ξ, Integrable ... ∧ fisherDesignMatrix f ξ = M}`. -/
theorem strictConcaveOn_logDet_posDef [MeasurableSpace X] (f : X → ι → ℝ) :
    StrictConcaveOn ℝ
      {M : Matrix ι ι ℝ | M.PosDef ∧ ∃ ξ : ProbabilityMeasure X,
        Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X) ∧
          fisherDesignMatrix f ξ = M}
      (fun M ↦ Real.log M.det) := by
  refine ⟨?_, fun A hA B hB hne a b ha hb hab ↦
    Matrix.strictConcaveOn_log_det_posDef.2 hA.1 hB.1 hne ha hb hab⟩
  rintro A ⟨hA_pd, ξ₁, hξ₁_int, rfl⟩ B ⟨hB_pd, ξ₂, hξ₂_int, rfl⟩ a b ha hb hab
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show b = 1 by linarith] using hB_pd
    · exact (hA_pd.smul ha_pos).add_posSemidef ((fisherDesignMatrix_posSemidef hξ₂_int).smul hb)
  · have hsum1 : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
    refine ⟨ProbabilityMeasure.convexComb hsum1 ξ₁ ξ₂,
      integrable_convexComb hξ₁_int hξ₂_int hsum1, ?_⟩
    rw [fisherDesignMatrix_convexComb hξ₁_int hξ₂_int hsum1, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb]

/-- Concavity of `log det` along mixtures of designs with positive-definite Fisher matrices. -/
theorem logDet_fisherDesignMatrix_mix_ge [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ₁ ξ₂ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ₂ : Measure X))
    (hpos₁ : (fisherDesignMatrix f ξ₁).PosDef) (hpos₂ : (fisherDesignMatrix f ξ₂).PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]) :
    (1 - t) * Real.log (fisherDesignMatrix f ξ₁).det +
        t * Real.log (fisherDesignMatrix f ξ₂).det ≤
      Real.log (fisherDesignMatrix f (ProbabilityMeasure.convexComb ht ξ₁ ξ₂)).det := by
  rw [fisherDesignMatrix_mix h₁ h₂ ht0 ht1 ht]
  exact Matrix.log_det_convex_combination_ge hpos₁ hpos₂ (sub_nonneg.mpr ht1) ht0
    (sub_add_cancel 1 t)

/-- **Strict concavity of `log det`** along non-degenerate mixtures `0 < t < 1` of designs with
distinct positive-definite Fisher information matrices `fisherDesignMatrix f ξ₁ ≠
fisherDesignMatrix f ξ₂`. -/
theorem logDet_fisherDesignMatrix_mix_gt [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ₁ ξ₂ : ProbabilityMeasure X}
    (h₁ : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ₁ : Measure X))
    (h₂ : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ₂ : Measure X))
    (hpos₁ : (fisherDesignMatrix f ξ₁).PosDef) (hpos₂ : (fisherDesignMatrix f ξ₂).PosDef)
    (hne : fisherDesignMatrix f ξ₁ ≠ fisherDesignMatrix f ξ₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ht : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1.le) ht0.le,
        sub_add_cancel, ENNReal.ofReal_one]) :
    (1 - t) * Real.log (fisherDesignMatrix f ξ₁).det +
        t * Real.log (fisherDesignMatrix f ξ₂).det <
      Real.log (fisherDesignMatrix f (ProbabilityMeasure.convexComb ht ξ₁ ξ₂)).det := by
  rw [fisherDesignMatrix_mix h₁ h₂ ht0.le ht1.le ht]
  exact Matrix.log_det_convex_combination_gt hpos₁ hpos₂ hne (sub_pos.mpr ht1) ht0
    (sub_add_cancel 1 t)

/-- **Uniqueness of the $D$-optimal Fisher information matrix**: any two $D$-optimal designs induce
the exact same Fisher information matrix. -/
theorem IsDOptimalDesign.fisherDesignMatrix_eq [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ₁ ξ₂ : ProbabilityMeasure X} (h₁ : IsDOptimalDesign f ξ₁) (h₂ : IsDOptimalDesign f ξ₂) :
    fisherDesignMatrix f ξ₁ = fisherDesignMatrix f ξ₂ := by
  rw [fisherDesignMatrix_def, fisherDesignMatrix_def]
  exact ProbabilityTheory.IsDOptimalMeasure.designInfoMatrix_eq
    ((isDOptimalDesign_iff_isDOptimalMeasure f ξ₁).mp h₁)
    ((isDOptimalDesign_iff_isDOptimalMeasure f ξ₂).mp h₂)

end StrictConcavityAndUniqueness

/-! ### 4. Directional and Fréchet Derivatives of `log det` Along Design Mixtures -/

section DirectionalCalculus

open scoped Matrix.Norms.L2Operator

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Directional derivative of `t ↦ Real.log ((1 - t) • M(ξ) + t • M(η)).det` at `t = 0`. -/
theorem hasDerivAt_logDet_fisherDesignMatrix_mix [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X} (hpos : (fisherDesignMatrix f ξ).PosDef)
    {η : ProbabilityMeasure X}
    (hη_int : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (η : Measure X)) :
    HasDerivAt
      (fun t : ℝ ↦ Real.log ((1 - t) • fisherDesignMatrix f ξ + t • fisherDesignMatrix f η).det)
      (∫ x, predictionVariance f ξ x ∂(η : Measure X) - Fintype.card ι) 0 := by
  have htr : ((fisherDesignMatrix f ξ)⁻¹ *
        (fisherDesignMatrix f η - fisherDesignMatrix f ξ)).trace =
      ∫ x, predictionVariance f ξ x ∂(η : Measure X) - Fintype.card ι := by
    rw [Matrix.trace_inv_mul_sub_self hpos.det_pos.ne', trace_mul_fisherDesignMatrix _ hη_int]
    rfl
  exact htr ▸ Matrix.hasDerivAt_log_det_segment hpos (fisherDesignMatrix f η)

/-- Directional derivative of `t ↦ Real.log ((1 - t) • M(ξ) + t • elemInfoMatrix (f x)).det`
at `t = 0`. -/
theorem hasDerivAt_logDet_fisherDesignMatrix_dirac [MeasurableSpace X] (f : X → ι → ℝ)
    {ξ : ProbabilityMeasure X} (hpos : (fisherDesignMatrix f ξ).PosDef) (x : X) :
    HasDerivAt
      (fun t : ℝ ↦ Real.log ((1 - t) • fisherDesignMatrix f ξ +
        t • ProbabilityTheory.elemInfoMatrix (f x)).det)
      (predictionVariance f ξ x - Fintype.card ι) 0 := by
  have htr : ((fisherDesignMatrix f ξ)⁻¹ *
        (ProbabilityTheory.elemInfoMatrix (f x) - fisherDesignMatrix f ξ)).trace =
      predictionVariance f ξ x - Fintype.card ι := by
    rw [Matrix.trace_inv_mul_sub_self hpos.det_pos.ne',
      ProbabilityTheory.trace_mul_elemInfoMatrix]
    rfl
  exact htr ▸ Matrix.hasDerivAt_log_det_segment hpos (ProbabilityTheory.elemInfoMatrix (f x))

/-- Explicit evaluation of the Fréchet derivative of `M ↦ Real.log M.det` at
`fisherDesignMatrix f ξ` in the rank-one perturbation direction `elemInfoMatrix (f x) -
fisherDesignMatrix f ξ`. -/
theorem fderiv_logDet_fisherDesignMatrix_sub [MeasurableSpace X] (f : X → ι → ℝ)
    {ξ : ProbabilityMeasure X} (hpos : (fisherDesignMatrix f ξ).PosDef) (x : X) :
    fderiv ℝ (fun M : Matrix ι ι ℝ ↦ Real.log M.det) (fisherDesignMatrix f ξ)
        (ProbabilityTheory.elemInfoMatrix (f x) - fisherDesignMatrix f ξ) =
      predictionVariance f ξ x - Fintype.card ι := by
  have hf := Matrix.fderiv_log_det_apply_of_posDef hpos
    (ProbabilityTheory.elemInfoMatrix (f x) - fisherDesignMatrix f ξ)
  rw [hf, Matrix.trace_inv_mul_sub_self hpos.det_pos.ne',
    ProbabilityTheory.trace_mul_elemInfoMatrix]
  rfl

/-- Explicit evaluation of the Fréchet derivative of `M ↦ Real.log M.det` at
`fisherDesignMatrix f ξ` in the mixture perturbation direction `fisherDesignMatrix f η -
fisherDesignMatrix f ξ`. -/
theorem fderiv_logDet_fisherDesignMatrix_mix_sub [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X} (hpos : (fisherDesignMatrix f ξ).PosDef)
    {η : ProbabilityMeasure X}
    (hη_int : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (η : Measure X)) :
    fderiv ℝ (fun M : Matrix ι ι ℝ ↦ Real.log M.det) (fisherDesignMatrix f ξ)
        (fisherDesignMatrix f η - fisherDesignMatrix f ξ) =
      ∫ x, predictionVariance f ξ x ∂(η : Measure X) - Fintype.card ι := by
  have hf := Matrix.fderiv_log_det_apply_of_posDef hpos
    (fisherDesignMatrix f η - fisherDesignMatrix f ξ)
  rw [hf, Matrix.trace_inv_mul_sub_self hpos.det_pos.ne', trace_mul_fisherDesignMatrix _ hη_int]
  rfl

end DirectionalCalculus

/-! ### 5. Kiefer–Wolfowitz Equivalence, 4-Way TFAE, Support Saturation, and Existence -/

section KieferWolfowitzEquivalence

open scoped Matrix.Norms.L2Operator

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sufficient half of Kiefer–Wolfowitz: if `predictionVariance f ξ x ≤ Fintype.card ι` for all
`x : X` and `fisherDesignMatrix f ξ` is positive definite, then `ξ` is $D$-optimal. -/
theorem isDOptimalDesign_of_predictionVariance_le_card [MeasurableSpace X] (f : X → ι → ℝ)
    {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X))
    (hpos : (fisherDesignMatrix f ξ).PosDef)
    (hbound : ∀ x : X, predictionVariance f ξ x ≤ Fintype.card ι) :
    IsDOptimalDesign f ξ :=
  ProbabilityTheory.isDOptimalMeasure_of_quadForm_le_card f hint
    (fisherDesignMatrix_def f ξ ▸ hpos) fun x ↦ fisherDesignMatrix_def f ξ ▸ hbound x

/-- Pointwise Kiefer–Wolfowitz equivalence on `[MeasurableSingletonClass X]`. -/
theorem isDOptimalDesign_iff_predictionVariance_le_card [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : X → ι → ℝ) {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X))
    (hpos : (fisherDesignMatrix f ξ).PosDef) :
    IsDOptimalDesign f ξ ↔ ∀ x : X, predictionVariance f ξ x ≤ Fintype.card ι := by
  simpa only [isDOptimalDesign_iff_isDOptimalMeasure, predictionVariance_apply,
    fisherDesignMatrix_def] using
    ProbabilityTheory.isDOptimalMeasure_iff_quadForm_le_card f hint
      (fisherDesignMatrix_def f ξ ▸ hpos)

/-- Pointwise Kiefer–Wolfowitz equivalence for measurable regression maps. -/
theorem isDOptimalDesign_iff_predictionVariance_le_card_of_measurable [MeasurableSpace X]
    {f : X → ι → ℝ} (hf : Measurable f) {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X))
    (hpos : (fisherDesignMatrix f ξ).PosDef) :
    IsDOptimalDesign f ξ ↔ ∀ x : X, predictionVariance f ξ x ≤ Fintype.card ι := by
  simpa only [isDOptimalDesign_iff_isDOptimalMeasure, predictionVariance_apply,
    fisherDesignMatrix_def] using
    ProbabilityTheory.isDOptimalMeasure_iff_quadForm_le_card_of_measurable hf hint
      (fisherDesignMatrix_def f ξ ▸ hpos)

/-- **Kiefer–Wolfowitz Equivalence Theorem ($D$-optimality $\iff$ $G$-optimality)** on nonempty
compact measurable spaces with continuous regression map `f`. -/
theorem kieferWolfowitz_dOptimal_iff_gOptimal [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X → ι → ℝ) (hf : Continuous f)
    (ξ : ProbabilityMeasure X) :
    IsDOptimalDesign f ξ ↔ IsGOptimalDesign f ξ :=
  ProbabilityTheory.isDOptimalMeasure_iff_isGOptimalMeasure f hf ξ

/-- **Four-way Kiefer–Wolfowitz TFAE**: for a design `ξ` with positive-definite Fisher
information matrix `fisherDesignMatrix f ξ` on a nonempty compact space with continuous `f`,
$D$-optimality, $G$-optimality, minimax variance `maxPredictionVariance f ξ = Fintype.card ι`,
and the pointwise variance bound `∀ x, predictionVariance f ξ x ≤ Fintype.card ι` are all
equivalent. -/
theorem kieferWolfowitz_tfae [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X → ι → ℝ) (hf : Continuous f)
    {ξ : ProbabilityMeasure X} (hpos : (fisherDesignMatrix f ξ).PosDef) :
    [ IsDOptimalDesign f ξ,
      IsGOptimalDesign f ξ,
      maxPredictionVariance f ξ = Fintype.card ι,
      ∀ x : X, predictionVariance f ξ x ≤ Fintype.card ι ].TFAE := by
  have hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X) :=
    ProbabilityTheory.integrable_elemInfoMatrix_of_continuous hf ξ
  have hbdd : BddAbove (Set.range (predictionVariance f ξ)) :=
    predictionVariance_bddAbove_of_compact hf ξ
  have hf_meas : Measurable f :=
    measurable_pi_iff.mpr fun i ↦ ((continuous_apply i).comp hf).measurable
  have h14 : IsDOptimalDesign f ξ ↔ ∀ x : X, predictionVariance f ξ x ≤ Fintype.card ι :=
    isDOptimalDesign_iff_predictionVariance_le_card_of_measurable hf_meas hint hpos
  have h12 : IsDOptimalDesign f ξ ↔ IsGOptimalDesign f ξ :=
    kieferWolfowitz_dOptimal_iff_gOptimal f hf ξ
  have h34 : maxPredictionVariance f ξ = Fintype.card ι ↔
      ∀ x : X, predictionVariance f ξ x ≤ Fintype.card ι := by
    refine ⟨fun heq x ↦ heq ▸ predictionVariance_le_maxPredictionVariance hbdd x, fun hle ↦ ?_⟩
    exact le_antisymm (ciSup_le hle) (card_le_maxPredictionVariance hint hpos hbdd)
  refine List.tfae_of_forall (b := ∀ x : X, predictionVariance f ξ x ≤ Fintype.card ι) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact h14
  · exact h12.symm.trans h14
  · exact h34
  · exact Iff.rfl

/-- Almost-everywhere support saturation: `predictionVariance f ξ x = Fintype.card ι` holds
`ξ`-almost everywhere whenever `ξ` is $D$-optimal. -/
theorem isDOptimalDesign_ae_support_predictionVariance_eq_card [MeasurableSpace X]
    {f : X → ι → ℝ} {ξ : ProbabilityMeasure X} (hopt : IsDOptimalDesign f ξ) :
    ∀ᵐ x ∂(ξ : Measure X), predictionVariance f ξ x = Fintype.card ι := by
  simpa only [predictionVariance_apply, fisherDesignMatrix_def] using
    ProbabilityTheory.isDOptimalMeasure_ae_support_quadForm_eq_card
      ((isDOptimalDesign_iff_isDOptimalMeasure f ξ).mp hopt)

/-- Topological support saturation: for continuous `f` and $D$-optimal `ξ`, every point in
`support (ξ : Measure X)` attains `predictionVariance f ξ x = Fintype.card ι`. -/
theorem isDOptimalDesign_support_predictionVariance_eq_card [TopologicalSpace X]
    [MeasurableSpace X] {f : X → ι → ℝ} (hf : Continuous f) {ξ : ProbabilityMeasure X}
    (hopt : IsDOptimalDesign f ξ) :
    ∀ x ∈ (ξ : Measure X).support, predictionVariance f ξ x = Fintype.card ι := by
  simpa only [predictionVariance_apply, fisherDesignMatrix_def] using
    ProbabilityTheory.isDOptimalMeasure_support_quadForm_eq_card hf
      ((isDOptimalDesign_iff_isDOptimalMeasure f ξ).mp hopt)

/-- Existence of a finitely supported $D$-optimal design on compact spanning regression sets. -/
theorem exists_discrete_isDOptimalDesign_of_compact [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [OpensMeasurableSpace X] (f : X → ι → ℝ) (hf : Continuous f)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    ∃ ξ : ProbabilityTheory.DiscreteDesign X,
      IsDOptimalDesign f ξ.toMeasure.toProbabilityMeasure :=
  ProbabilityTheory.exists_isDOptimalMeasure_of_compact f hf hspan

/-- Existence of a $D$-optimal probability measure on compact spanning regression sets. -/
theorem exists_isDOptimalDesign_of_compact [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X → ι → ℝ) (hf : Continuous f)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    ∃ ξ : ProbabilityMeasure X, IsDOptimalDesign f ξ := by
  obtain ⟨ξ, hξ⟩ := exists_discrete_isDOptimalDesign_of_compact f hf hspan
  exact ⟨ξ.toMeasure.toProbabilityMeasure, hξ⟩

/-- Fréchet-derivative characterization of $D$-optimality: a measurable design `ξ` with
positive-definite Fisher matrix is $D$-optimal iff the directional Fréchet derivative of
`M ↦ Real.log M.det` along `elemInfoMatrix (f x) - fisherDesignMatrix f ξ` is nonpositive at
every `x : X`. -/
theorem isDOptimalDesign_iff_fderiv_nonpos_of_measurable [MeasurableSpace X] {f : X → ι → ℝ}
    (hf : Measurable f) {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X))
    (hpos : (fisherDesignMatrix f ξ).PosDef) :
    IsDOptimalDesign f ξ ↔
      ∀ x : X, fderiv ℝ (fun M : Matrix ι ι ℝ ↦ Real.log M.det) (fisherDesignMatrix f ξ)
        (ProbabilityTheory.elemInfoMatrix (f x) - fisherDesignMatrix f ξ) ≤ 0 := by
  rw [isDOptimalDesign_iff_predictionVariance_le_card_of_measurable hf hint hpos]
  refine forall_congr' fun x ↦ ?_
  rw [fderiv_logDet_fisherDesignMatrix_sub f hpos x, sub_nonpos]

end KieferWolfowitzEquivalence

/-! ### 6. Kiefer–Wolfowitz / Atwood $D$-Efficiency Bounds -/

section AtwoodDEfficiencyBounds

open scoped Matrix.Norms.L2Operator

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Jensen / AM–GM determinant–trace inequality in log form**: for any positive-definite
matrix `A : Matrix ι ι ℝ`, `Real.log A.det ≤ Fintype.card ι * Real.log (A.trace / Fintype.card ι)`.
-/
theorem logDet_le_card_mul_log_trace_div_card {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ (Fintype.card ι : ℝ) * Real.log (A.trace / Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [Matrix.det_isEmpty]
  · have hlog := Real.log_le_log hA.det_pos hA.posSemidef.det_le_trace_div_card_pow
    rwa [Real.log_pow] at hlog

/-- **Additive Kiefer–Wolfowitz log-det suboptimality bound**:
`Real.log (fisherDesignMatrix f η).det - Real.log (fisherDesignMatrix f ξ).det ≤
maxPredictionVariance f ξ - Fintype.card ι` for any pair of designs with positive-definite
information matrices when `predictionVariance f ξ` is bounded above. -/
theorem logDet_sub_le_maxPredictionVariance_sub_card [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ η : ProbabilityMeasure X} (hξ_pos : (fisherDesignMatrix f ξ).PosDef)
    (hη_int : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (η : Measure X))
    (hη_pos : (fisherDesignMatrix f η).PosDef)
    (hbdd : BddAbove (Set.range (predictionVariance f ξ))) :
    Real.log (fisherDesignMatrix f η).det - Real.log (fisherDesignMatrix f ξ).det ≤
      maxPredictionVariance f ξ - Fintype.card ι := by
  set M := fisherDesignMatrix f ξ; set N := fisherDesignMatrix f η
  have hlog := Matrix.log_det_le_add_trace_mul_sub hξ_pos hη_pos
  have htr : (M⁻¹ * (N - M)).trace =
      ∫ x, predictionVariance f ξ x ∂(η : Measure X) - Fintype.card ι := by
    rw [Matrix.trace_inv_mul_sub_self hξ_pos.det_pos.ne',
      trace_mul_fisherDesignMatrix _ hη_int]; rfl
  have hint_mono : ∫ x, predictionVariance f ξ x ∂(η : Measure X) ≤ maxPredictionVariance f ξ := by
    have hle := integral_mono (integrable_predictionVariance ξ hη_int) (integrable_const _)
      (predictionVariance_le_maxPredictionVariance hbdd)
    simpa [integral_const, smul_eq_mul, measureReal_def] using hle
  linarith

private lemma integral_predictionVariance_pos_and_le [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ η : ProbabilityMeasure X} (hξ_pos : (fisherDesignMatrix f ξ).PosDef)
    (hη_int : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (η : Measure X))
    (hη_pos : (fisherDesignMatrix f η).PosDef) :
    ∃ A : Matrix ι ι ℝ,
      A.PosDef ∧
      Real.log (fisherDesignMatrix f η).det - Real.log (fisherDesignMatrix f ξ).det =
        Real.log A.det ∧
      A.trace = ∫ x, predictionVariance f ξ x ∂(η : Measure X) := by
  set M := fisherDesignMatrix f ξ
  set N := fisherDesignMatrix f η
  obtain ⟨C, hC⟩ := hξ_pos.exists_generalLinearGroup_mul_transpose_eq
  set D : Matrix ι ι ℝ := ((C⁻¹ : GL ι ℝ) : Matrix ι ι ℝ)
  set A : Matrix ι ι ℝ := D * N * Dᵀ
  have hCD : (C : Matrix ι ι ℝ) * D = 1 := by simp [D]
  have hDC : D * (C : Matrix ι ι ℝ) = 1 := by simp [D]
  have hD_inj : Function.Injective (fun v ↦ v ᵥ* D) := fun x y hxy ↦ by
    dsimp only at hxy
    simpa [Matrix.vecMul_vecMul, hDC] using congrArg (· ᵥ* (C : Matrix ι ι ℝ)) hxy
  have hA_pos : A.PosDef := by
    simpa [A, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hη_pos.mul_mul_conjTranspose_same (B := D) hD_inj
  have hCM : (C : Matrix ι ι ℝ) * A * (C : Matrix ι ι ℝ)ᵀ = N := by
    calc (C : Matrix ι ι ℝ) * A * (C : Matrix ι ι ℝ)ᵀ
        = ((C : Matrix ι ι ℝ) * D) * N * ((C : Matrix ι ι ℝ) * D)ᵀ := by
          simp only [A, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = N := by rw [hCD, Matrix.transpose_one, one_mul, mul_one]
  have hdetN : N.det = M.det * A.det := by rw [← hCM, ← hC]; simp only [Matrix.det_mul]; ring
  have hlog : Real.log N.det - Real.log M.det = Real.log A.det := by
    rw [hdetN, Real.log_mul hξ_pos.det_pos.ne' hA_pos.det_pos.ne']; ring
  have hMinv : M⁻¹ = Dᵀ * D := Matrix.inv_eq_right_inv <| by
    rw [← hC]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (C : Matrix ι ι ℝ)ᵀ, ← Matrix.transpose_mul, hDC,
      Matrix.transpose_one, Matrix.one_mul, hCD]
  have htr : A.trace = ∫ x, predictionVariance f ξ x ∂(η : Measure X) := by
    rw [show A.trace = (Dᵀ * (D * N)).trace from (Matrix.trace_mul_comm Dᵀ (D * N)).symm,
      ← Matrix.mul_assoc, ← hMinv]
    exact trace_mul_fisherDesignMatrix M⁻¹ hη_int
  exact ⟨A, hA_pos, hlog, htr⟩

/-- **Sharper AM–GM / Jensen log-det suboptimality bound** (Atwood / Kiefer–Wolfowitz):
`Real.log (fisherDesignMatrix f η).det - Real.log (fisherDesignMatrix f ξ).det ≤
Fintype.card ι * Real.log (maxPredictionVariance f ξ / Fintype.card ι)`. -/
theorem logDet_sub_le_card_mul_log_maxPredictionVariance_div_card [MeasurableSpace X]
    {f : X → ι → ℝ} {ξ η : ProbabilityMeasure X}
    (hξ_pos : (fisherDesignMatrix f ξ).PosDef)
    (hη_int : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (η : Measure X))
    (hη_pos : (fisherDesignMatrix f η).PosDef)
    (hbdd : BddAbove (Set.range (predictionVariance f ξ))) :
    Real.log (fisherDesignMatrix f η).det - Real.log (fisherDesignMatrix f ξ).det ≤
      (Fintype.card ι : ℝ) * Real.log (maxPredictionVariance f ξ / Fintype.card ι) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Matrix.det_isEmpty]
  · obtain ⟨A, hA_pos, hlog, htr⟩ := integral_predictionVariance_pos_and_le hξ_pos hη_int hη_pos
    have hp_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hA_bound := logDet_le_card_mul_log_trace_div_card hA_pos
    have hint_le : A.trace ≤ maxPredictionVariance f ξ := by
      rw [htr]
      have hint_d := integrable_predictionVariance ξ hη_int
      have hle := integral_mono hint_d (integrable_const _)
        (predictionVariance_le_maxPredictionVariance hbdd)
      simpa [integral_const, smul_eq_mul, measureReal_def] using hle
    have hlog_mono : Real.log (A.trace / Fintype.card ι) ≤
        Real.log (maxPredictionVariance f ξ / Fintype.card ι) :=
      Real.log_le_log (div_pos hA_pos.trace_pos hp_pos)
        (div_le_div_of_nonneg_right hint_le hp_pos.le)
    rw [hlog]
    exact hA_bound.trans (mul_le_mul_of_nonneg_left hlog_mono hp_pos.le)

/-- Comparison showing the AM–GM / Jensen bound is at least as sharp as the additive bound. -/
theorem card_mul_log_maxPredictionVariance_div_card_le_sub [MeasurableSpace X] {f : X → ι → ℝ}
    {ξ : ProbabilityMeasure X}
    (hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X))
    (hpos : (fisherDesignMatrix f ξ).PosDef)
    (hbdd : BddAbove (Set.range (predictionVariance f ξ))) :
    (Fintype.card ι : ℝ) * Real.log (maxPredictionVariance f ξ / Fintype.card ι) ≤
      maxPredictionVariance f ξ - Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Nonempty X := ξ.nonempty
    have hzero : maxPredictionVariance f ξ = 0 := by
      simp [maxPredictionVariance, predictionVariance]
    simp [hzero]
  · have hp_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hd_pos : 0 < maxPredictionVariance f ξ :=
      lt_of_lt_of_le hp_pos (card_le_maxPredictionVariance hint hpos hbdd)
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos hd_pos hp_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog_le hp_pos.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne'] at hmul

/-- **Kiefer–Wolfowitz / Atwood multiplicative $D$-efficiency lower bound**:
whenever `0 < Fintype.card ι`,
`Fintype.card ι / maxPredictionVariance f ξ ≤ ((fisherDesignMatrix f ξ).det /
(fisherDesignMatrix f η).det) ^ (1 / (Fintype.card ι : ℝ))`. -/
theorem card_div_maxPredictionVariance_le_dEfficiency [MeasurableSpace X] {f : X → ι → ℝ}
    (hcard : 0 < Fintype.card ι) {ξ η : ProbabilityMeasure X}
    (hξ_int : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X))
    (hξ_pos : (fisherDesignMatrix f ξ).PosDef)
    (hη_int : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (η : Measure X))
    (hη_pos : (fisherDesignMatrix f η).PosDef)
    (hbdd : BddAbove (Set.range (predictionVariance f ξ))) :
    (Fintype.card ι : ℝ) / maxPredictionVariance f ξ ≤
      ((fisherDesignMatrix f ξ).det / (fisherDesignMatrix f η).det) ^
        (1 / (Fintype.card ι : ℝ)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp hcard
  have hp_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard
  have hd_pos : 0 < maxPredictionVariance f ξ :=
    lt_of_lt_of_le hp_pos (card_le_maxPredictionVariance hξ_int hξ_pos hbdd)
  have hlog_bound := logDet_sub_le_card_mul_log_maxPredictionVariance_div_card
    hξ_pos hη_int hη_pos hbdd
  have hdiv_pos : 0 < (fisherDesignMatrix f ξ).det / (fisherDesignMatrix f η).det :=
    div_pos hξ_pos.det_pos hη_pos.det_pos
  have hratio_pos : 0 < (Fintype.card ι : ℝ) / maxPredictionVariance f ξ := div_pos hp_pos hd_pos
  have hlog_lhs : Real.log ((Fintype.card ι : ℝ) / maxPredictionVariance f ξ) =
      -Real.log (maxPredictionVariance f ξ / Fintype.card ι) := by
    rw [← inv_div, Real.log_inv]
  have hlog_rhs : Real.log (((fisherDesignMatrix f ξ).det / (fisherDesignMatrix f η).det) ^
        (1 / (Fintype.card ι : ℝ))) =
      -(Real.log (fisherDesignMatrix f η).det - Real.log (fisherDesignMatrix f ξ).det) /
        Fintype.card ι := by
    rw [Real.log_rpow hdiv_pos, Real.log_div hξ_pos.det_pos.ne' hη_pos.det_pos.ne']
    ring
  have hlog_le : Real.log ((Fintype.card ι : ℝ) / maxPredictionVariance f ξ) ≤
      Real.log (((fisherDesignMatrix f ξ).det / (fisherDesignMatrix f η).det) ^
        (1 / (Fintype.card ι : ℝ))) := by
    rw [hlog_lhs, hlog_rhs, le_div_iff₀ hp_pos]
    linarith
  exact (Real.log_le_log_iff hratio_pos (Real.rpow_pos_of_pos hdiv_pos _)).mp hlog_le

end AtwoodDEfficiencyBounds

/-! ### 7. Fedorov–Wynn Rank-One Ascent Formula -/

section FedorovWynnAscent

open scoped Matrix.Norms.L2Operator

variable {X ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact Fedorov–Wynn rank-one update determinant formula**: for `[Nonempty ι]` and any
design `ξ` with positive-definite `M = fisherDesignMatrix f ξ`,
`det ((1 - α) • M + α • elemInfoMatrix (f x)) = (1 - α) ^ (|ι| - 1) * (1 - α + α * d(x, ξ)) *
det M` for every `α : ℝ`. -/
theorem det_one_sub_smul_add_smul_elemInfoMatrix [MeasurableSpace X] [Nonempty ι]
    (f : X → ι → ℝ) {ξ : ProbabilityMeasure X} (hpos : (fisherDesignMatrix f ξ).PosDef)
    (x : X) (α : ℝ) :
    ((1 - α) • fisherDesignMatrix f ξ + α • ProbabilityTheory.elemInfoMatrix (f x)).det =
      (1 - α) ^ (Fintype.card ι - 1) * (1 - α + α * predictionVariance f ξ x) *
        (fisherDesignMatrix f ξ).det := by
  set M := fisherDesignMatrix f ξ
  set B := ProbabilityTheory.elemInfoMatrix (f x)
  set d := predictionVariance f ξ x
  have h_ne1 : ∀ t : ℝ, t ≠ 1 →
      ((1 - t) • M + t • B).det =
        (1 - t) ^ (Fintype.card ι - 1) * (1 - t + t * d) * M.det := fun t ht ↦ by
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
    have hfac : (1 - t) • M + t • B = (1 - t) • (M + (t / (1 - t)) • B) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ h1t]
    rw [hfac, Matrix.det_smul,
      PaperLib.ProbabilityTheory.det_add_smul_elemInfoMatrix hpos (t / (1 - t)) (f x)]
    have hp : Fintype.card ι = (Fintype.card ι - 1) + 1 :=
      (Nat.sub_add_cancel Fintype.card_pos).symm
    rw [hp, pow_succ]
    change (1 - t) ^ (Fintype.card ι - 1) * (1 - t) * (M.det * (1 + t / (1 - t) * d)) = _
    have hlin : (1 - t) * (1 + t / (1 - t) * d) = 1 - t + t * d := by
      field_simp [h1t]
    calc (1 - t) ^ (Fintype.card ι - 1) * (1 - t) * (M.det * (1 + t / (1 - t) * d))
        = (1 - t) ^ (Fintype.card ι - 1) * ((1 - t) * (1 + t / (1 - t) * d)) * M.det := by ring
      _ = (1 - t) ^ (Fintype.card ι - 1) * (1 - t + t * d) * M.det := by rw [hlin]
  by_cases hα : α = 1
  · subst hα
    let lhs : ℝ → ℝ := fun t ↦ ((1 - t) • M + t • B).det
    let rhs : ℝ → ℝ := fun t ↦ (1 - t) ^ (Fintype.card ι - 1) * (1 - t + t * d) * M.det
    have hlhs_cont : Continuous lhs :=
      continuous_id.matrix_det.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have hrhs_cont : Continuous rhs := by fun_prop
    have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) {1}ᶜ, lhs t = rhs t :=
      eventually_nhdsWithin_of_forall fun t ht ↦ h_ne1 t (Set.mem_compl_singleton_iff.mp ht)
    exact tendsto_nhds_unique
      ((hlhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      (hrhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · exact h_ne1 α hα

/-- **Fedorov–Wynn strict rank-one ascent step**: whenever `predictionVariance f ξ x > |ι|`,
taking the optimal step size `α = (d(x, ξ) - |ι|) / (|ι| * (d(x, ξ) - 1))` yields `0 < α ≤ 1`,
preserves positive definiteness, and strictly increases `det`. -/
theorem fedorovWynn_step_det_gt [MeasurableSpace X] [Nonempty ι] (f : X → ι → ℝ)
    {ξ : ProbabilityMeasure X} (hpos : (fisherDesignMatrix f ξ).PosDef) {x : X}
    (hd : (Fintype.card ι : ℝ) < predictionVariance f ξ x) :
    let d := predictionVariance f ξ x
    let p : ℝ := Fintype.card ι
    let α : ℝ := (d - p) / (p * (d - 1))
    0 < α ∧ α ≤ 1 ∧
      ((1 - α) • fisherDesignMatrix f ξ + α • ProbabilityTheory.elemInfoMatrix (f x)).PosDef ∧
      (fisherDesignMatrix f ξ).det <
        ((1 - α) • fisherDesignMatrix f ξ + α • ProbabilityTheory.elemInfoMatrix (f x)).det := by
  intro d p α
  set M := fisherDesignMatrix f ξ
  set B := ProbabilityTheory.elemInfoMatrix (f x)
  have hp_ge1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr Fintype.card_pos
  have hp_pos : 0 < p := by linarith
  have hd_gt1 : 1 < d := lt_of_le_of_lt hp_ge1 hd
  have hdm1_pos : 0 < d - 1 := sub_pos.mpr hd_gt1
  have hdp_pos : 0 < d - p := sub_pos.mpr hd
  have hden_pos : 0 < p * (d - 1) := mul_pos hp_pos hdm1_pos
  have hα_pos : 0 < α := div_pos hdp_pos hden_pos
  have h1mα_eq : 1 - α = d * (p - 1) / (p * (d - 1)) := by
    dsimp [α]; field_simp [hden_pos.ne']; ring
  have hα_le1 : α ≤ 1 := sub_nonneg.mp <| by
    rw [h1mα_eq]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hden_pos.le
  have hquad_eq : 1 - α + α * d = d / p := by
    dsimp [α]; field_simp [hp_pos.ne', hdm1_pos.ne']; ring
  have hdet_eq : ((1 - α) • M + α • B).det =
      (1 - α) ^ (Fintype.card ι - 1) * (d / p) * M.det := by
    rw [det_one_sub_smul_add_smul_elemInfoMatrix f hpos x α, hquad_eq]
  have hratio_gt1 : 1 < (1 - α) ^ (Fintype.card ι - 1) * (d / p) := by
    rcases Nat.eq_or_lt_of_le (Fintype.card_pos : 1 ≤ Fintype.card ι) with hcard1 | hcard2
    · have hp1 : p = 1 := by simp [p, ← hcard1]
      rw [← hcard1, Nat.sub_self, pow_zero, one_mul, hp1, div_one]
      exact hd_gt1
    · have hp_gt1 : 1 < p := Nat.one_lt_cast.mpr hcard2
      have hpm1_pos : 0 < p - 1 := sub_pos.mpr hp_gt1
      have h1mα_pos : 0 < 1 - α := by
        rw [h1mα_eq]; exact div_pos (mul_pos (by linarith) hpm1_pos) hden_pos
      have hdp_pos : 0 < d / p := div_pos (lt_trans zero_lt_one hd_gt1) hp_pos
      let a : ℝ := (1 - α)⁻¹
      let b : ℝ := (d / p)⁻¹
      have ha_pos : 0 < a := inv_pos.mpr h1mα_pos
      have ha_gt1 : 1 < a := by
        dsimp [a]; rw [h1mα_eq, inv_div, one_lt_div (mul_pos (by linarith) hpm1_pos)]
        nlinarith
      have hb_pos : 0 < b := inv_pos.mpr hdp_pos
      have hb_lt1 : b < 1 := by
        dsimp [b]; rw [inv_div, div_lt_one (by linarith)]; exact hd
      have hlog_a : Real.log a < a - 1 := Real.log_lt_sub_one_of_pos ha_pos ha_gt1.ne'
      have hlog_b : Real.log b < b - 1 := Real.log_lt_sub_one_of_pos hb_pos hb_lt1.ne
      have hsum_eq : (p - 1) * (a - 1) + (b - 1) = 0 := by
        dsimp [a, b]; rw [h1mα_eq, inv_div, inv_div]
        field_simp [hpm1_pos.ne', (by linarith : d ≠ 0), hp_pos.ne']; ring
      have hlog_neg : (p - 1) * Real.log a + Real.log b < 0 := by
        have h1 := mul_lt_mul_of_pos_left hlog_a hpm1_pos
        linarith
      have hlog_pos : 0 < (Fintype.card ι - 1 : ℕ) * Real.log (1 - α) + Real.log (d / p) := by
        have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = p - 1 := by
          rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        rw [hcast, show Real.log (1 - α) = -Real.log a by simp [a],
          show Real.log (d / p) = -Real.log b by simp only [b, inv_div, ← Real.log_inv]]
        linarith
      have hlog_prod : 0 < Real.log ((1 - α) ^ (Fintype.card ι - 1) * (d / p)) := by
        rwa [Real.log_mul (pow_pos h1mα_pos _).ne' hdp_pos.ne', Real.log_pow]
      exact (Real.log_pos_iff
        (mul_pos (pow_pos h1mα_pos (Fintype.card ι - 1)) hdp_pos).le).mp hlog_prod
  have hdet_gt : M.det < ((1 - α) • M + α • B).det := by
    rw [hdet_eq]
    exact lt_mul_of_one_lt_left hpos.det_pos hratio_gt1
  have hstep_psd : ((1 - α) • M + α • B).PosSemidef :=
    (hpos.posSemidef.smul (sub_nonneg.mpr hα_le1)).add
      ((ProbabilityTheory.elemInfoMatrix_posSemidef (f x)).smul hα_pos.le)
  have hstep_pos : ((1 - α) • M + α • B).PosDef :=
    hstep_psd.posDef_iff_det_ne_zero.mpr (lt_trans hpos.det_pos hdet_gt).ne'
  exact ⟨hα_pos, hα_le1, hstep_pos, hdet_gt⟩

/-- Measure-mixture form of the Fedorov–Wynn strict rank-one ascent step for measurable
regression maps `f`. -/
theorem fedorovWynn_step_mix_det_gt [MeasurableSpace X] [Nonempty ι] {f : X → ι → ℝ}
    (hf : Measurable f) {ξ : ProbabilityMeasure X}
    (hξ_int : Integrable (fun y ↦ ProbabilityTheory.elemInfoMatrix (f y)) (ξ : Measure X))
    (hpos : (fisherDesignMatrix f ξ).PosDef) {x : X}
    (hd : (Fintype.card ι : ℝ) < predictionVariance f ξ x) :
    let d := predictionVariance f ξ x
    let p : ℝ := Fintype.card ι
    let α : ℝ := (d - p) / (p * (d - 1))
    ∃ (ht : ENNReal.ofReal (1 - α) + ENNReal.ofReal α = 1),
      0 < α ∧ α ≤ 1 ∧
      let ξ' := ProbabilityMeasure.convexComb ht ξ (Measure.dirac x).toProbabilityMeasure
      (fisherDesignMatrix f ξ').PosDef ∧
      (fisherDesignMatrix f ξ).det < (fisherDesignMatrix f ξ').det := by
  obtain ⟨hα0, hα1, hstep_pos, hstep_det⟩ := fedorovWynn_step_det_gt f hpos hd
  have hsum : ENNReal.ofReal (1 - (predictionVariance f ξ x - Fintype.card ι) /
      (Fintype.card ι * (predictionVariance f ξ x - 1))) +
      ENNReal.ofReal ((predictionVariance f ξ x - Fintype.card ι) /
      (Fintype.card ι * (predictionVariance f ξ x - 1))) = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0.le, sub_add_cancel, ENNReal.ofReal_one]
  refine ⟨hsum, hα0, hα1, ?_⟩
  have hsm : StronglyMeasurable (fun y ↦ ProbabilityTheory.elemInfoMatrix (f y)) :=
    (Matrix.measurable_iff.mpr fun i j ↦
      ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply j).comp hf)).stronglyMeasurable
  have hdir_int : Integrable (fun y ↦ ProbabilityTheory.elemInfoMatrix (f y))
      ((Measure.dirac x).toProbabilityMeasure : Measure X) := by
    rw [Measure.coe_toProbabilityMeasure]
    exact integrable_dirac' hsm (by simp)
  have hmix : fisherDesignMatrix f
      (ProbabilityMeasure.convexComb hsum ξ (Measure.dirac x).toProbabilityMeasure) =
      (1 - ((predictionVariance f ξ x - Fintype.card ι) /
          (Fintype.card ι * (predictionVariance f ξ x - 1)))) • fisherDesignMatrix f ξ +
        ((predictionVariance f ξ x - Fintype.card ι) /
          (Fintype.card ι * (predictionVariance f ξ x - 1))) •
          ProbabilityTheory.elemInfoMatrix (f x) := by
    rw [fisherDesignMatrix_mix hξ_int hdir_int hα0.le hα1 hsum,
      fisherDesignMatrix_dirac_of_measurable hf x]
  simpa only [hmix] using ⟨hstep_pos, hstep_det⟩

end FedorovWynnAscent

/-! ### 8. $\mathrm{GL}(p, \mathbb{R})$-Equivariance of Prediction Variance and Optimality -/

section GLEquivariance

open scoped Matrix.Norms.L2Operator

variable {X ι : Type*}

/-- Elementary outer product transforms by congruence under left matrix multiplication:
`elemInfoMatrix (A *ᵥ v) = A * elemInfoMatrix v * Aᵀ`. -/
theorem elemInfoMatrix_mulVec [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    ProbabilityTheory.elemInfoMatrix (A *ᵥ v) = A * ProbabilityTheory.elemInfoMatrix v * Aᵀ := by
  ext i j
  simp only [ProbabilityTheory.elemInfoMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private noncomputable def congCLM [Fintype ι] (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  ⟨⟨⟨fun M ↦ A * M * Aᵀ, fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul]⟩,
    fun r M ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul]; rfl⟩,
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const⟩

/-- Integrability of `elemInfoMatrix ∘ f` is invariant under invertible linear
reparameterizations `f ↦ (fun x ↦ A *ᵥ f x)`. -/
theorem integrable_elemInfoMatrix_mulVec_iff [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (f : X → ι → ℝ) (μ : Measure X) :
    Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (A *ᵥ f x)) μ ↔
      Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) μ := by
  have hAdet : IsUnit A.det := hA.map Matrix.detMonoidHom
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hinv : (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) =
        fun x ↦ congCLM A⁻¹ (ProbabilityTheory.elemInfoMatrix (A *ᵥ f x)) := funext fun x ↦ by
      simp only [congCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        ← elemInfoMatrix_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet,
        Matrix.one_mulVec]
    exact hinv ▸ (congCLM A⁻¹).integrable_comp h
  · have hfwd : (fun x ↦ ProbabilityTheory.elemInfoMatrix (A *ᵥ f x)) =
        fun x ↦ congCLM A (ProbabilityTheory.elemInfoMatrix (f x)) := funext fun x ↦ by
      simp only [congCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        ← elemInfoMatrix_mulVec]
    exact hfwd ▸ (congCLM A).integrable_comp h

/-- Equivariance of `fisherDesignMatrix` under invertible linear reparameterizations:
`fisherDesignMatrix (fun x ↦ A *ᵥ f x) ξ = A * fisherDesignMatrix f ξ * Aᵀ`. -/
theorem fisherDesignMatrix_mulVec [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    fisherDesignMatrix (fun x ↦ A *ᵥ f x) ξ = A * fisherDesignMatrix f ξ * Aᵀ := by
  by_cases hint : Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (ξ : Measure X)
  · rw [fisherDesignMatrix_eq_integral, fisherDesignMatrix_eq_integral]
    have hcomp := (congCLM A).integral_comp_comm hint
    simp only [congCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      ← elemInfoMatrix_mulVec] at hcomp
    exact hcomp
  · have hint' : ¬ Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (A *ᵥ f x))
        (ξ : Measure X) := by rwa [integrable_elemInfoMatrix_mulVec_iff hA]
    rw [fisherDesignMatrix_eq_integral, fisherDesignMatrix_eq_integral,
      integral_undef hint, integral_undef hint', Matrix.mul_zero, Matrix.zero_mul]

private lemma vecMul_injective_of_isUnit_det [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAdet : IsUnit A.det) : Function.Injective (fun v : ι → ℝ ↦ v ᵥ* A) :=
  fun u v huv ↦ by
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hAdet] using
      congrArg (· ᵥ* A⁻¹) (huv : u ᵥ* A = v ᵥ* A)

private lemma vecMul_inv_injective_of_isUnit_det [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAdet : IsUnit A.det) : Function.Injective (fun v : ι → ℝ ↦ v ᵥ* A⁻¹) :=
  fun u v huv ↦ by
    simpa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul A hAdet] using
      congrArg (· ᵥ* A) (huv : u ᵥ* A⁻¹ = v ᵥ* A⁻¹)

/-- Positive definiteness of `fisherDesignMatrix` is invariant under invertible linear
reparameterizations. -/
theorem fisherDesignMatrix_mulVec_posDef_iff [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    (fisherDesignMatrix (fun x ↦ A *ᵥ f x) ξ).PosDef ↔ (fisherDesignMatrix f ξ).PosDef := by
  have hAdet : IsUnit A.det := hA.map Matrix.detMonoidHom
  rw [fisherDesignMatrix_mulVec hA]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hback : A⁻¹ * (A * fisherDesignMatrix f ξ * Aᵀ) * (A⁻¹)ᵀ = fisherDesignMatrix f ξ := by
      calc A⁻¹ * (A * fisherDesignMatrix f ξ * Aᵀ) * (A⁻¹)ᵀ
          = (A⁻¹ * A) * fisherDesignMatrix f ξ * (A⁻¹ * A)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = fisherDesignMatrix f ξ := by
            rw [Matrix.nonsing_inv_mul A hAdet, Matrix.transpose_one, one_mul, mul_one]
    rw [← hback]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h.mul_mul_conjTranspose_same (B := A⁻¹) (vecMul_inv_injective_of_isUnit_det hAdet)
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h.mul_mul_conjTranspose_same (B := A) (vecMul_injective_of_isUnit_det hAdet)

/-- **$\mathrm{GL}(p, \mathbb{R})$-invariance of `predictionVariance`**: for every invertible
matrix `A` and every design `ξ`, `predictionVariance (fun x ↦ A *ᵥ f x) ξ x =
predictionVariance f ξ x`. -/
theorem predictionVariance_mulVec [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) (x : X) :
    predictionVariance (fun y ↦ A *ᵥ f y) ξ x = predictionVariance f ξ x := by
  rw [predictionVariance_apply, predictionVariance_apply, fisherDesignMatrix_mulVec hA]
  set M := fisherDesignMatrix f ξ
  have hAdet : IsUnit A.det := hA.map Matrix.detMonoidHom
  by_cases hM : IsUnit M.det
  · have hinv : (A * M * Aᵀ)⁻¹ = (A⁻¹)ᵀ * M⁻¹ * A⁻¹ := Matrix.inv_eq_right_inv <| by
      calc (A * M * Aᵀ) * ((A⁻¹)ᵀ * M⁻¹ * A⁻¹)
          = A * M * (Aᵀ * (A⁻¹)ᵀ) * (M⁻¹ * A⁻¹) := by simp only [Matrix.mul_assoc]
        _ = A * M * (A⁻¹ * A)ᵀ * (M⁻¹ * A⁻¹) := by rw [← Matrix.transpose_mul]
        _ = A * (M * M⁻¹) * A⁻¹ := by
          rw [Matrix.nonsing_inv_mul A hAdet, Matrix.transpose_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one, Matrix.mul_nonsing_inv A hAdet]
    rw [hinv]
    calc (A *ᵥ f x) ⬝ᵥ (((A⁻¹)ᵀ * M⁻¹ * A⁻¹) *ᵥ (A *ᵥ f x))
        = (A *ᵥ f x) ⬝ᵥ ((A⁻¹)ᵀ *ᵥ (M⁻¹ *ᵥ (A⁻¹ *ᵥ (A *ᵥ f x)))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = ((A *ᵥ f x) ᵥ* (A⁻¹)ᵀ) ⬝ᵥ (M⁻¹ *ᵥ (A⁻¹ *ᵥ (A *ᵥ f x))) := by
          rw [Matrix.dotProduct_mulVec]
      _ = f x ⬝ᵥ (M⁻¹ *ᵥ f x) := by
          rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
            Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec]
  · have hdet0 : (A * M * Aᵀ).det = 0 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      rw [isUnit_iff_ne_zero, not_not] at hM; simp [hM]
    have hnot : ¬ IsUnit (A * M * Aᵀ).det := by rw [hdet0]; simp
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ hnot]; simp

/-- **$\mathrm{GL}(p, \mathbb{R})$-invariance of `maxPredictionVariance`**. -/
theorem maxPredictionVariance_mulVec [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    maxPredictionVariance (fun y ↦ A *ᵥ f y) ξ = maxPredictionVariance f ξ := by
  simp only [maxPredictionVariance_def, predictionVariance_mulVec hA]

/-- **$\mathrm{GL}(p, \mathbb{R})$-equivariance of $D$-optimality**. -/
theorem isDOptimalDesign_mulVec_iff [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    IsDOptimalDesign (fun y ↦ A *ᵥ f y) ξ ↔ IsDOptimalDesign f ξ := by
  simp only [isDOptimalDesign_iff, integrable_elemInfoMatrix_mulVec_iff hA,
    fisherDesignMatrix_mulVec_posDef_iff hA]
  have hAdet_sq_pos : 0 < A.det ^ 2 := sq_pos_of_ne_zero (hA.map Matrix.detMonoidHom).ne_zero
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun η ↦
    imp_congr_right fun _ ↦ ?_
  simp only [fisherDesignMatrix_mulVec hA, Matrix.det_mul, Matrix.det_transpose]
  rw [show A.det * (fisherDesignMatrix f η).det * A.det =
      (fisherDesignMatrix f η).det * A.det ^ 2 by ring,
    show A.det * (fisherDesignMatrix f ξ).det * A.det =
      (fisherDesignMatrix f ξ).det * A.det ^ 2 by ring,
    mul_le_mul_iff_left₀ hAdet_sq_pos]

/-- **$\mathrm{GL}(p, \mathbb{R})$-equivariance of $G$-optimality**. -/
theorem isGOptimalDesign_mulVec_iff [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (f : X → ι → ℝ) (ξ : ProbabilityMeasure X) :
    IsGOptimalDesign (fun y ↦ A *ᵥ f y) ξ ↔ IsGOptimalDesign f ξ := by
  simp only [isGOptimalDesign_iff, integrable_elemInfoMatrix_mulVec_iff hA,
    fisherDesignMatrix_mulVec_posDef_iff hA, maxPredictionVariance_mulVec hA]
  have heq_fn : predictionVariance (fun y ↦ A *ᵥ f y) ξ = predictionVariance f ξ :=
    funext (predictionVariance_mulVec hA f ξ)
  have heq_fn_all : ∀ η : ProbabilityMeasure X,
      predictionVariance (fun y ↦ A *ᵥ f y) η = predictionVariance f η :=
    fun η ↦ funext (predictionVariance_mulVec hA f η)
  simp only [heq_fn, heq_fn_all]

end GLEquivariance

/-! ### 9. Concrete Linear-Regression Non-Vacuity Witnesses on `[-1, 1]` -/

section LinearRegressionWitnesses

open scoped Matrix.Norms.L2Operator

private def linRegF (x : Set.Icc (-1 : ℝ) 1) (i : Fin 2) : ℝ := if i = 0 then 1 else x.1

private lemma linRegF_continuous : Continuous linRegF :=
  continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_subtype_val]

private def linRegNegOne : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩

private def linRegZero : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩

private def linRegOne : Set.Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩

private noncomputable def linRegTwoPt : ProbabilityTheory.DiscreteDesign (Set.Icc (-1 : ℝ) 1) :=
  ProbabilityTheory.DiscreteDesign.mix
    (ProbabilityTheory.DiscreteDesign.dirac linRegNegOne)
    (ProbabilityTheory.DiscreteDesign.dirac linRegOne)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private noncomputable def linRegThreePt : ProbabilityTheory.DiscreteDesign (Set.Icc (-1 : ℝ) 1) :=
  ProbabilityTheory.DiscreteDesign.empiricalFin (by norm_num : 0 < 3)
    ![linRegNegOne, linRegZero, linRegOne]

private lemma linRegTwoPt_matrix :
    fisherDesignMatrix linRegF linRegTwoPt.toMeasure.toProbabilityMeasure = 1 := by
  rw [fisherDesignMatrix_toMeasure]
  dsimp only [linRegTwoPt]
  rw [ProbabilityTheory.infoMatrix_mix, ProbabilityTheory.infoMatrix_dirac,
    ProbabilityTheory.infoMatrix_dirac]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linRegF, linRegNegOne, linRegOne, ProbabilityTheory.elemInfoMatrix_apply] <;> norm_num

private lemma linRegThreePt_matrix :
    fisherDesignMatrix linRegF linRegThreePt.toMeasure.toProbabilityMeasure =
      Matrix.diagonal ![1, (2 / 3 : ℝ)] := by
  rw [fisherDesignMatrix_toMeasure]
  dsimp only [linRegThreePt]
  rw [ProbabilityTheory.infoMatrix_empiricalFin]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linRegF, linRegNegOne, linRegZero, linRegOne, Fin.sum_univ_three,
      ProbabilityTheory.elemInfoMatrix_apply] <;> norm_num

private lemma linRegThreePt_inv :
    (fisherDesignMatrix linRegF linRegThreePt.toMeasure.toProbabilityMeasure)⁻¹ =
      Matrix.diagonal ![1, (3 / 2 : ℝ)] :=
  Matrix.inv_eq_right_inv <| by
    rw [linRegThreePt_matrix]; ext i j; fin_cases i <;> fin_cases j <;> simp

-- Concrete linear-regression witness on `Set.Icc (-1 : ℝ) 1`: for `f(x) = (1, x)`, the
-- 2-point design `½ δ_{-1} + ½ δ_1` has `M = I_2`, `maxPredictionVariance = 2`, and is strictly
-- D-optimal and G-optimal, whereas the 3-point uniform design `⅓(δ_{-1} + δ_0 + δ_1)` has
-- positive-definite Fisher matrix with `det = 2/3`, `maxPredictionVariance = 5/2 > 2`, and is
-- neither D-optimal nor G-optimal.
private theorem exists_kieferWolfowitz_linReg_witnesses :
    ∃ (f : Set.Icc (-1 : ℝ) 1 → Fin 2 → ℝ)
      (ξ_opt ξ_sub : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)),
      Continuous f ∧ (∀ x : Set.Icc (-1 : ℝ) 1, f x 0 = 1 ∧ f x 1 = x.1) ∧
      fisherDesignMatrix f ξ_opt = 1 ∧ (fisherDesignMatrix f ξ_opt).PosDef ∧
      IsDOptimalDesign f ξ_opt ∧ IsGOptimalDesign f ξ_opt ∧
      maxPredictionVariance f ξ_opt = 2 ∧
      (∀ η : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1),
        Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (f x)) (η : Measure _) →
        fisherDesignMatrix f η ≠ fisherDesignMatrix f ξ_opt →
        (fisherDesignMatrix f η).det < (fisherDesignMatrix f ξ_opt).det) ∧
      (fisherDesignMatrix f ξ_sub).PosDef ∧ (fisherDesignMatrix f ξ_sub).det = 2 / 3 ∧
      maxPredictionVariance f ξ_sub = 5 / 2 ∧
      ¬ IsDOptimalDesign f ξ_sub ∧ ¬ IsGOptimalDesign f ξ_sub := by
  let _ : CompactSpace (Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨linRegZero⟩
  let ξ_opt := linRegTwoPt.toMeasure.toProbabilityMeasure
  let ξ_sub := linRegThreePt.toMeasure.toProbabilityMeasure
  have hopt_pos : (fisherDesignMatrix linRegF ξ_opt).PosDef := by
    rw [linRegTwoPt_matrix]; exact Matrix.PosDef.one
  have hopt_var : ∀ x : Set.Icc (-1 : ℝ) 1, predictionVariance linRegF ξ_opt x = 1 + x.1 ^ 2 := by
    intro x; rw [predictionVariance_apply, linRegTwoPt_matrix, inv_one, Matrix.one_mulVec]
    simp [dotProduct, Fin.sum_univ_two, linRegF]; ring
  have hopt_le : ∀ x : Set.Icc (-1 : ℝ) 1,
      predictionVariance linRegF ξ_opt x ≤ Fintype.card (Fin 2) := fun x ↦ by
    rw [hopt_var x, Fintype.card_fin]; norm_num; nlinarith [x.2.1, x.2.2]
  have hopt_int :=
    ProbabilityTheory.integrable_elemInfoMatrix_of_continuous linRegF_continuous ξ_opt
  have hopt_D : IsDOptimalDesign linRegF ξ_opt :=
    isDOptimalDesign_of_predictionVariance_le_card linRegF hopt_int hopt_pos hopt_le
  have hopt_G : IsGOptimalDesign linRegF ξ_opt :=
    (kieferWolfowitz_dOptimal_iff_gOptimal linRegF linRegF_continuous ξ_opt).mp hopt_D
  have hopt_max : maxPredictionVariance linRegF ξ_opt = 2 := by
    refine le_antisymm (ciSup_le fun x ↦ by simpa using hopt_le x) ?_
    have h1 : predictionVariance linRegF ξ_opt linRegOne = 2 := by
      rw [hopt_var linRegOne]; simp [linRegOne]; norm_num
    exact h1 ▸ predictionVariance_le_maxPredictionVariance
      (predictionVariance_bddAbove_of_compact linRegF_continuous ξ_opt) linRegOne
  have hopt_strict : ∀ η : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1),
      Integrable (fun x ↦ ProbabilityTheory.elemInfoMatrix (linRegF x)) (η : Measure _) →
      fisherDesignMatrix linRegF η ≠ fisherDesignMatrix linRegF ξ_opt →
      (fisherDesignMatrix linRegF η).det < (fisherDesignMatrix linRegF ξ_opt).det := by
    intro η hη_int hne
    have hle := (isDOptimalDesign_iff linRegF ξ_opt).mp hopt_D |>.2.2 η hη_int
    refine lt_of_le_of_ne hle fun hdet_eq ↦ hne ?_
    have hη_pos : (fisherDesignMatrix linRegF η).PosDef :=
      (fisherDesignMatrix_posSemidef hη_int).posDef_iff_det_ne_zero.mpr
        (hdet_eq ▸ hopt_pos.det_pos.ne')
    have hη_D : IsDOptimalDesign linRegF η := (isDOptimalDesign_iff linRegF η).mpr
      ⟨hη_int, hη_pos, fun ζ hζ_int ↦
        hdet_eq ▸ (isDOptimalDesign_iff linRegF ξ_opt).mp hopt_D |>.2.2 ζ hζ_int⟩
    exact hη_D.fisherDesignMatrix_eq hopt_D
  have hsub_pos : (fisherDesignMatrix linRegF ξ_sub).PosDef := by
    rw [linRegThreePt_matrix, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hsub_det : (fisherDesignMatrix linRegF ξ_sub).det = 2 / 3 := by
    rw [linRegThreePt_matrix, Matrix.det_diagonal]; norm_num
  have hsub_var : ∀ x : Set.Icc (-1 : ℝ) 1,
      predictionVariance linRegF ξ_sub x = 1 + (3 / 2 : ℝ) * x.1 ^ 2 := by
    intro x; rw [predictionVariance_apply, linRegThreePt_inv]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal_apply, ite_true,
      Fin.isValue, linRegF]; norm_num; ring
  have hsub_max : maxPredictionVariance linRegF ξ_sub = 5 / 2 := by
    refine le_antisymm (ciSup_le fun x ↦ by rw [hsub_var x]; nlinarith [x.2.1, x.2.2]) ?_
    have h1 : predictionVariance linRegF ξ_sub linRegOne = 5 / 2 := by
      rw [hsub_var linRegOne]; simp [linRegOne]; norm_num
    exact h1 ▸ predictionVariance_le_maxPredictionVariance
      (predictionVariance_bddAbove_of_compact linRegF_continuous ξ_sub) linRegOne
  have hsub_not_D : ¬ IsDOptimalDesign linRegF ξ_sub := fun hD ↦ by
    have hmax := ((kieferWolfowitz_tfae linRegF linRegF_continuous hsub_pos).out 1 3).mp hD
    rw [hsub_max, Fintype.card_fin] at hmax; norm_num at hmax
  have hsub_not_G : ¬ IsGOptimalDesign linRegF ξ_sub :=
    fun hG ↦ hsub_not_D ((kieferWolfowitz_dOptimal_iff_gOptimal linRegF
      linRegF_continuous ξ_sub).mpr hG)
  exact ⟨linRegF, ξ_opt, ξ_sub, linRegF_continuous, fun _ ↦ ⟨by simp [linRegF], by simp [linRegF]⟩,
    linRegTwoPt_matrix, hopt_pos, hopt_D, hopt_G, hopt_max, hopt_strict,
    hsub_pos, hsub_det, hsub_max, hsub_not_D, hsub_not_G⟩

end LinearRegressionWitnesses

end PaperLib.Statistics.ExperimentalDesign

end
