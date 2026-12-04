/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.ConvMaximal.Basic
public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction

import PaperLib.Analysis.HarmonicAnalysis.ConvMaximal.LayerCake
import PaperLib.Analysis.MetricMeasure.MaximalFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Hardy–Littlewood Maximal Operators, Vitali Covering, and Lebesgue Differentiation

This module develops centered and uncentered Hardy–Littlewood maximal operators on pseudometric
measure spaces, globally doubling metric measure spaces, and finite-dimensional real normed spaces
equipped with additive Haar measure (including `EuclideanSpace ℝ (Fin d)`), all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Analysis.HarmonicAnalysis.centeredHLMaximal`,
  `PaperLib.Analysis.HarmonicAnalysis.uncenteredHLMaximal`: centered and uncentered
  Hardy–Littlewood maximal operators.
* `PaperLib.Analysis.HarmonicAnalysis.hlStrongLpConst`: explicit Marcinkiewicz strong `(p, p)`
  constant `2 * (3 ^ d * p / (p - 1)) ^ (1 / p)`.
* `PaperLib.Analysis.HarmonicAnalysis.IsOpenLebesguePoint`: open-ball Lebesgue differentiation
  point predicate.

## Main results

* `PaperLib.Analysis.HarmonicAnalysis.exists_disjoint_subcover_three_mul`: finite Vitali
  `3`-covering lemma for open balls in any pseudometric space.
* `PaperLib.Analysis.HarmonicAnalysis.hlMaximal_weak_one_one`,
  `PaperLib.Analysis.HarmonicAnalysis.uncenteredHLMaximal_weak_one_one`,
  `PaperLib.Analysis.HarmonicAnalysis.hlMaximal_weak_one_one_euclidean`: weak-type `(1, 1)`
  inequalities with constant `3 ^ d`, together with globally doubling metric measure variants.
* `PaperLib.Analysis.HarmonicAnalysis.hlMaximal_strong_lp`,
  `PaperLib.Analysis.HarmonicAnalysis.uncenteredHLMaximal_strong_lp`,
  `PaperLib.Analysis.HarmonicAnalysis.hlMaximal_strong_lp_euclidean`: Marcinkiewicz strong `(p, p)`
  inequalities for `1 < p ≤ ∞` and `MemLp` preservation.
* `PaperLib.Analysis.HarmonicAnalysis.ae_lebesguePoint_of_locallyIntegrable`,
  `PaperLib.Analysis.HarmonicAnalysis.ae_tendsto_average_ball_of_locallyIntegrable`: open-ball
  Lebesgue differentiation theorem for locally integrable functions on Haar spaces.
* `PaperLib.Analysis.HarmonicAnalysis.lintegral_convDilate_le_mul_centeredHLMaximal`,
  `PaperLib.Analysis.HarmonicAnalysis.norm_convolution_convDilate_le`,
  `PaperLib.Analysis.HarmonicAnalysis.enorm_convolution_majorant_le`,
  `PaperLib.Analysis.HarmonicAnalysis.norm_convolution_majorant_le`: domination of radially
  decreasing integrable convolutions by `centeredHLMaximal`.

## References

* G. H. Hardy and J. E. Littlewood, *A maximal theorem with function-theoretic applications*
  (1930), Acta Math. 54, 81–116, doi:10.1007/bf02547518.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions* (1970), Princeton
  University Press, Chapters I–II, doi:10.1515/9781400883882.
* C. Fefferman and E. M. Stein, *Some maximal inequalities* (1971), Amer. J. Math. 93(1), 107–115,
  doi:10.2307/2373450.
* J. Heinonen, *Lectures on Analysis on Metric Spaces* (2001), Universitext, Springer,
  doi:10.1007/978-1-4613-0131-8.
* L. Grafakos, *Classical Fourier Analysis* (2014), 3rd ed., GTM 249, Springer,
  doi:10.1007/978-1-4939-1194-3.

## Tags

Hardy-Littlewood maximal function, Vitali covering lemma, Lebesgue differentiation, radial majorant
-/

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Metric Set PaperLib.MeasureTheory

namespace PaperLib.Analysis.HarmonicAnalysis

public section

/-! ### Section 1: Centered Hardy–Littlewood maximal operator -/

/-- The centered Hardy–Littlewood maximal operator on a pseudometric measure space. -/
noncomputable def centeredHLMaximal {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] (μ : Measure X) (f : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ r > (0 : ℝ), (μ (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ

private lemma inv_measure_mul_setLIntegral_eq_setLAverage {X F : Type*} [MeasurableSpace X]
    [ENorm F] (μ : Measure X) (s : Set X) (f : X → F) :
    (μ s)⁻¹ * ∫⁻ y in s, ‖f y‖ₑ ∂μ = ⨍⁻ y in s, ‖f y‖ₑ ∂μ := by
  rw [laverage_eq, Measure.restrict_apply_univ, div_eq_mul_inv, mul_comm]

/-- Definitional unfolding of `centeredHLMaximal` at a point. -/
theorem centeredHLMaximal_def {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]
    (μ : Measure X) (f : X → F) (x : X) :
    centeredHLMaximal μ f x =
      ⨆ r > (0 : ℝ), (μ (Metric.ball x r))⁻¹ * ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ := by rfl

/-- Pointwise agreement between `centeredHLMaximal` and `TauCeti.maximalFunction`. -/
theorem centeredHLMaximal_eq_tauCeti_maximalFunction {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [ENorm F] (μ : Measure X) (f : X → F) (x : X) :
    centeredHLMaximal μ f x = TauCeti.maximalFunction μ f x := by
  rw [centeredHLMaximal_def, TauCeti.maximalFunction_def]
  exact iSup_congr fun r ↦ iSup_congr fun _ ↦
    inv_measure_mul_setLIntegral_eq_setLAverage μ (Metric.ball x r) f

/-- Every positive-radius ball average is bounded above by `centeredHLMaximal`. -/
theorem setLAverage_le_centeredHLMaximal {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] (μ : Measure X) (f : X → F) (x : X) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ ≤ centeredHLMaximal μ f x := by
  rw [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact TauCeti.setLAverage_le_maximalFunction μ f x hr

/-- Upper bound criterion for `centeredHLMaximal` via ball averages. -/
theorem centeredHLMaximal_le {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]
    {μ : Measure X} {f : X → F} {x : X} {a : ℝ≥0∞}
    (h : ∀ r > (0 : ℝ), ⨍⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ ≤ a) :
    centeredHLMaximal μ f x ≤ a := by
  rw [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact TauCeti.maximalFunction_le h

/-- Strict lower-bound characterization of `centeredHLMaximal`. -/
theorem lt_centeredHLMaximal_iff {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] {μ : Measure X} {f : X → F} {x : X} {t : ℝ≥0∞} :
    t < centeredHLMaximal μ f x ↔ ∃ r > (0 : ℝ), t < ⨍⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ := by
  rw [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact TauCeti.lt_maximalFunction_iff

/-- The centered maximal function of the zero function vanishes identically. -/
theorem centeredHLMaximal_zero {X G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [TopologicalSpace G] [ESeminormedAddMonoid G] (μ : Measure X) (x : X) :
    centeredHLMaximal μ (0 : X → G) x = 0 := by
  rw [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact TauCeti.maximalFunction_zero μ x

/-- The centered maximal function of a constant equals its extended norm under an open-positive
locally finite measure. -/
theorem centeredHLMaximal_const {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]
    (μ : Measure X) [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ] (c : F) (x : X) :
    centeredHLMaximal μ (fun _ ↦ c) x = ‖c‖ₑ := by
  rw [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact TauCeti.maximalFunction_const μ c x

/-- Positive homogeneity of `centeredHLMaximal` under scalar multiplication. -/
theorem centeredHLMaximal_const_smul {X F 𝕜 : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] [NNNorm 𝕜] [SMul 𝕜 F] [ENormSMulClass 𝕜 F]
    (μ : Measure X) (c : 𝕜) (f : X → F) (x : X) :
    centeredHLMaximal μ (c • f) x = ‖c‖ₑ * centeredHLMaximal μ f x := by
  simp only [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact TauCeti.maximalFunction_const_smul μ c f x

/-- Almost-everywhere monotonicity of `centeredHLMaximal`. -/
theorem centeredHLMaximal_mono_ae {X F G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] [ENorm G] {μ : Measure X} {f : X → F} {g : X → G} {x : X}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    centeredHLMaximal μ f x ≤ centeredHLMaximal μ g x := by
  simp only [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact TauCeti.maximalFunction_mono_ae h

/-- Almost-everywhere invariance of `centeredHLMaximal`. -/
theorem centeredHLMaximal_congr_ae {X F G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] [ENorm G] {μ : Measure X} {f : X → F} {g : X → G} {x : X}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    centeredHLMaximal μ f x = centeredHLMaximal μ g x := by
  simp only [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact TauCeti.maximalFunction_congr_ae h

/-- Subadditivity of `centeredHLMaximal`. -/
theorem centeredHLMaximal_add_le {X G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [TopologicalSpace G] [ESeminormedAddMonoid G] {μ : Measure X} {f g : X → G}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : X) :
    centeredHLMaximal μ (f + g) x ≤ centeredHLMaximal μ f x + centeredHLMaximal μ g x := by
  simp only [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact TauCeti.maximalFunction_add_le hf x

/-- Pointwise $L^\infty$ bound for `centeredHLMaximal`. -/
theorem centeredHLMaximal_le_eLpNormEssSup {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] (μ : Measure X) (f : X → F) (x : X) :
    centeredHLMaximal μ f x ≤ eLpNormEssSup f μ := by
  rw [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact TauCeti.maximalFunction_le_eLpNormEssSup μ f x

/-- Lower semicontinuity of `centeredHLMaximal` for additive Haar measure on a finite-dimensional
real normed space. -/
theorem lowerSemicontinuous_centeredHLMaximal {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) :
    LowerSemicontinuous (centeredHLMaximal μ f) := by
  rw [show centeredHLMaximal μ f = TauCeti.maximalFunction μ f from
    funext (centeredHLMaximal_eq_tauCeti_maximalFunction μ f)]
  exact TauCeti.lowerSemicontinuous_maximalFunction μ f

/-- Borel measurability of `centeredHLMaximal` for additive Haar measure on a finite-dimensional
real normed space. -/
theorem measurable_centeredHLMaximal {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) :
    Measurable (centeredHLMaximal μ f) := by
  rw [show centeredHLMaximal μ f = TauCeti.maximalFunction μ f from
    funext (centeredHLMaximal_eq_tauCeti_maximalFunction μ f)]
  exact TauCeti.measurable_maximalFunction μ f

/-- Measurability of `centeredHLMaximal` on a separable opens-measurable globally doubling space. -/
theorem measurable_centeredHLMaximal_of_isDoubling {X F : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]
    {C : ℝ≥0} {μ : Measure X} (hμ : IsDoublingMeasureWith C μ) {f : X → F}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) :
    Measurable (centeredHLMaximal μ f) := by
  rw [show centeredHLMaximal μ f = TauCeti.maximalFunction μ f from
    funext (centeredHLMaximal_eq_tauCeti_maximalFunction μ f)]
  exact hμ.measurable_maximalFunction hf

/-! ### Section 2: Uncentered Hardy–Littlewood maximal operator and comparability -/

/-- The uncentered Hardy–Littlewood maximal operator on a pseudometric measure space. -/
noncomputable def uncenteredHLMaximal {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] (μ : Measure X) (f : X → F) (x : X) : ℝ≥0∞ :=
  ⨆ (y : X) (r : ℝ) (_ : x ∈ Metric.ball y r),
    (μ (Metric.ball y r))⁻¹ * ∫⁻ z in Metric.ball y r, ‖f z‖ₑ ∂μ

/-- Definitional unfolding of `uncenteredHLMaximal` at a point. -/
theorem uncenteredHLMaximal_def {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]
    (μ : Measure X) (f : X → F) (x : X) :
    uncenteredHLMaximal μ f x =
      ⨆ (y : X) (r : ℝ) (_ : x ∈ Metric.ball y r),
        (μ (Metric.ball y r))⁻¹ * ∫⁻ z in Metric.ball y r, ‖f z‖ₑ ∂μ := by rfl

/-- Pointwise agreement between `uncenteredHLMaximal` and `TauCeti.uncenteredMaximalFunction`. -/
theorem uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction {X F : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] (μ : Measure X) (f : X → F) (x : X) :
    uncenteredHLMaximal μ f x = TauCeti.uncenteredMaximalFunction μ f x := by
  rw [uncenteredHLMaximal_def, TauCeti.uncenteredMaximalFunction_def]
  exact iSup_congr fun y ↦ iSup_congr fun r ↦ iSup_congr fun _ ↦
    inv_measure_mul_setLIntegral_eq_setLAverage μ (Metric.ball y r) f

/-- Every ball average over a ball containing `x` is bounded by `uncenteredHLMaximal μ f x`. -/
theorem setLAverage_le_uncenteredHLMaximal {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] (μ : Measure X) (f : X → F) {x y : X} {r : ℝ} (hx : x ∈ Metric.ball y r) :
    ⨍⁻ z in Metric.ball y r, ‖f z‖ₑ ∂μ ≤ uncenteredHLMaximal μ f x := by
  rw [uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact TauCeti.setLAverage_le_uncenteredMaximalFunction μ f hx

/-- Upper bound criterion for `uncenteredHLMaximal`. -/
theorem uncenteredHLMaximal_le {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F]
    {μ : Measure X} {f : X → F} {x : X} {a : ℝ≥0∞}
    (h : ∀ y r, x ∈ Metric.ball y r → ⨍⁻ z in Metric.ball y r, ‖f z‖ₑ ∂μ ≤ a) :
    uncenteredHLMaximal μ f x ≤ a := by
  rw [uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact TauCeti.uncenteredMaximalFunction_le h

/-- Strict lower-bound characterization of `uncenteredHLMaximal`. -/
theorem lt_uncenteredHLMaximal_iff {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] {μ : Measure X} {f : X → F} {x : X} {t : ℝ≥0∞} :
    t < uncenteredHLMaximal μ f x ↔
      ∃ y r, x ∈ Metric.ball y r ∧ t < ⨍⁻ z in Metric.ball y r, ‖f z‖ₑ ∂μ := by
  rw [uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact TauCeti.lt_uncenteredMaximalFunction_iff

/-- Almost-everywhere monotonicity of `uncenteredHLMaximal`. -/
theorem uncenteredHLMaximal_mono_ae {X F G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] [ENorm G] {μ : Measure X} {f : X → F} {g : X → G} {x : X}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ ≤ ‖g y‖ₑ) :
    uncenteredHLMaximal μ f x ≤ uncenteredHLMaximal μ g x := by
  simp only [uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact TauCeti.uncenteredMaximalFunction_mono_ae h

/-- Almost-everywhere invariance of `uncenteredHLMaximal`. -/
theorem uncenteredHLMaximal_congr_ae {X F G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [ENorm F] [ENorm G] {μ : Measure X} {f : X → F} {g : X → G} {x : X}
    (h : ∀ᵐ y ∂μ, ‖f y‖ₑ = ‖g y‖ₑ) :
    uncenteredHLMaximal μ f x = uncenteredHLMaximal μ g x := by
  simp only [uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact TauCeti.uncenteredMaximalFunction_congr_ae h

/-- Subadditivity of `uncenteredHLMaximal`. -/
theorem uncenteredHLMaximal_add_le {X G : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [TopologicalSpace G] [ESeminormedAddMonoid G] {μ : Measure X} {f g : X → G}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) (x : X) :
    uncenteredHLMaximal μ (f + g) x ≤ uncenteredHLMaximal μ f x + uncenteredHLMaximal μ g x := by
  simp only [uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact TauCeti.uncenteredMaximalFunction_add_le hf x

/-- Pointwise $L^\infty$ bound for `uncenteredHLMaximal`. -/
theorem uncenteredHLMaximal_le_eLpNormEssSup {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [ENorm F] (μ : Measure X) (f : X → F) (x : X) :
    uncenteredHLMaximal μ f x ≤ eLpNormEssSup f μ := by
  rw [uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact TauCeti.uncenteredMaximalFunction_le_eLpNormEssSup μ f x

/-- Lower semicontinuity of `uncenteredHLMaximal` on every pseudometric measure space. -/
theorem lowerSemicontinuous_uncenteredHLMaximal {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [ENorm F] (μ : Measure X) (f : X → F) :
    LowerSemicontinuous (uncenteredHLMaximal μ f) := by
  rw [show uncenteredHLMaximal μ f = TauCeti.uncenteredMaximalFunction μ f from
    funext (uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction μ f)]
  exact TauCeti.lowerSemicontinuous_uncenteredMaximalFunction μ f

/-- Measurability of `uncenteredHLMaximal` on every opens-measurable pseudometric space. -/
theorem measurable_uncenteredHLMaximal {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [ENorm F] (μ : Measure X) (f : X → F) :
    Measurable (uncenteredHLMaximal μ f) := by
  rw [show uncenteredHLMaximal μ f = TauCeti.uncenteredMaximalFunction μ f from
    funext (uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction μ f)]
  exact TauCeti.measurable_uncenteredMaximalFunction μ f

/-- Pointwise domination of the centered maximal function by the uncentered maximal function. -/
theorem centeredHLMaximal_le_uncenteredHLMaximal {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [ENorm F] (μ : Measure X) (f : X → F) (x : X) :
    centeredHLMaximal μ f x ≤ uncenteredHLMaximal μ f x := by
  rw [centeredHLMaximal_eq_tauCeti_maximalFunction,
    uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact TauCeti.maximalFunction_le_uncenteredMaximalFunction μ f x

/-- Pointwise $C^3$-comparability between uncentered and centered maximal functions under a
globally $C$-doubling measure. -/
theorem uncenteredHLMaximal_le_doubling_mul_centeredHLMaximal {X F : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [ENorm F] {C : ℝ≥0} {μ : Measure X} (hμ : IsDoublingMeasureWith C μ)
    (f : X → F) (x : X) :
    uncenteredHLMaximal μ f x ≤ (C : ℝ≥0∞) ^ 3 * centeredHLMaximal μ f x := by
  rw [centeredHLMaximal_eq_tauCeti_maximalFunction,
    uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact hμ.uncenteredMaximalFunction_le f x

/-- Pointwise $2^d$-comparability between uncentered and centered maximal functions for additive
Haar measure on a finite-dimensional real normed space. -/
theorem uncenteredHLMaximal_le_two_pow_mul_centeredHLMaximal {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) (x : E) :
    uncenteredHLMaximal μ f x ≤ 2 ^ Module.finrank ℝ E * centeredHLMaximal μ f x := by
  rw [centeredHLMaximal_eq_tauCeti_maximalFunction,
    uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction μ f x

/-- Pointwise $2^d$-comparability on `EuclideanSpace ℝ (Fin d)` equipped with Lebesgue volume. -/
theorem uncenteredHLMaximal_le_two_pow_mul_centeredHLMaximal_euclidean {d : ℕ} {F : Type*}
    [ENorm F] (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    uncenteredHLMaximal volume f x ≤ 2 ^ d * centeredHLMaximal volume f x := by
  simpa [finrank_euclideanSpace_fin] using
    uncenteredHLMaximal_le_two_pow_mul_centeredHLMaximal volume f x

/-! ### Section 3: Finite Vitali 3-covering and sharp $3^d$ weak-type $(1, 1)$ inequality -/

/-- **Finite Vitali $3$-covering lemma** for open balls in an arbitrary pseudometric space:
every finite family of positive-radius open balls admits a pairwise disjoint subfamily whose
$3$-fold concentric dilates cover the union of the original family. -/
theorem exists_disjoint_subcover_three_mul {ι X : Type*} [PseudoMetricSpace X]
    (s : Finset ι) (c : ι → X) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 < r i) :
    ∃ t ⊆ s,
      (t : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (c i) (r i)) ∧
      ⋃ i ∈ s, Metric.ball (c i) (r i) ⊆ ⋃ j ∈ t, Metric.ball (c j) (3 * r j) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    · obtain ⟨i₀, hi₀s, hmax⟩ := Finset.exists_max_image s r hs
      set s' : Finset ι :=
        s.filter (fun i ↦ Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c i₀) (r i₀)))
      have hs'_sub : s' ⊆ s := Finset.filter_subset _ s
      have hi₀_not : i₀ ∉ s' := fun hi₀' ↦
        Set.disjoint_left.mp (Finset.mem_filter.mp hi₀').2
          (Metric.mem_ball_self (hr i₀ hi₀s)) (Metric.mem_ball_self (hr i₀ hi₀s))
      have hcard : s'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hs'_sub, fun h ↦ hi₀_not (h ▸ hi₀s)⟩)
      obtain ⟨t', ht'_sub, ht'_disj, ht'_cov⟩ :=
        ih s'.card hcard s' (fun i hi ↦ hr i (hs'_sub hi)) rfl
      refine ⟨insert i₀ t', Finset.insert_subset hi₀s (ht'_sub.trans hs'_sub), ?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact ((Finset.mem_filter.mp (ht'_sub hb)).2).symm
        · exact (Finset.mem_filter.mp (ht'_sub ha)).2
        · exact ht'_disj ha hb hab
      · intro x hx
        simp only [Set.mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨i, his, hxi⟩ := hx
        by_cases hdisj : Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c i₀) (r i₀))
        · have hx' : x ∈ ⋃ k ∈ s', Metric.ball (c k) (r k) :=
            Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨his, hdisj⟩, hxi⟩
          obtain ⟨j, hjt', hxj⟩ := Set.mem_iUnion₂.mp (ht'_cov hx')
          exact ⟨j, Finset.mem_insert_of_mem hjt', hxj⟩
        · obtain ⟨z, hzi, hzi₀⟩ := Set.not_disjoint_iff.mp hdisj
          refine ⟨i₀, Finset.mem_insert_self i₀ t', ?_⟩
          rw [Metric.mem_ball] at hxi hzi hzi₀ ⊢
          have hri : r i ≤ r i₀ := hmax i his
          calc dist x (c i₀)
              ≤ dist x (c i) + dist (c i) (c i₀) := dist_triangle _ _ _
            _ ≤ dist x (c i) + (dist (c i) z + dist z (c i₀)) := by
                gcongr; exact dist_triangle _ _ _
            _ = dist x (c i) + dist z (c i) + dist z (c i₀) := by
                rw [dist_comm (c i) z, add_assoc]
            _ < r i + r i + r i₀ := add_lt_add (add_lt_add hxi hzi) hzi₀
            _ ≤ 3 * r i₀ := by linarith

private lemma addHaar_ball_three_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball x (3 * r)) = (3 : ℝ≥0∞) ^ Module.finrank ℝ E * μ (Metric.ball x r) := by
  have h3r : 0 < 3 * r := by positivity
  rw [μ.addHaar_ball_of_pos x h3r, μ.addHaar_ball_of_pos x hr, mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, mul_assoc]

/-- **Sharp weak-type $(1, 1)$ inequality for `uncenteredHLMaximal`** with constant
$3^{\dim_{\mathbb{R}} E}$ for additive Haar measure on a finite-dimensional real normed space. -/
theorem uncenteredHLMaximal_weak_one_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) (t : ℝ≥0∞) :
    t * μ {x | t < uncenteredHLMaximal μ f x} ≤
      3 ^ Module.finrank ℝ E * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne t ⊤ with rfl | _
  · simp
  set U : Set E := {x | t < uncenteredHLMaximal μ f x}
  have hU_open : IsOpen U := (lowerSemicontinuous_uncenteredHLMaximal μ f).isOpen_preimage t
  rw [hU_open.measure_eq_iSup_isCompact, ENNReal.mul_iSup]
  refine iSup_le fun K ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hKU ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hK ↦ ?_
  have hball : ∀ x : E, x ∈ K →
      ∃ y : E, ∃ r : ℝ, x ∈ Metric.ball y r ∧
        t * μ (Metric.ball y r) ≤ ∫⁻ z in Metric.ball y r, ‖f z‖ₑ ∂μ := by
    intro x hx
    obtain ⟨y, r, hxy, hlt⟩ := lt_uncenteredHLMaximal_iff.mp (hKU hx)
    have hr : 0 < r := by
      by_contra hle; push Not at hle
      simp [Metric.ball_eq_empty.mpr hle] at hxy
    have hμ_pos : μ (Metric.ball y r) ≠ 0 :=
      (Metric.isOpen_ball.measure_pos μ ⟨y, mem_ball_self hr⟩).ne'
    have hμ_top : μ (Metric.ball y r) ≠ ⊤ := measure_ball_lt_top.ne
    refine ⟨y, r, hxy, ?_⟩
    rw [← inv_measure_mul_setLIntegral_eq_setLAverage] at hlt
    have hmul := mul_le_mul_left hlt.le (μ (Metric.ball y r))
    rwa [mul_comm ((μ (Metric.ball y r))⁻¹), mul_assoc,
      ENNReal.inv_mul_cancel hμ_pos hμ_top, mul_one] at hmul
  choose y r hxy havg using hball
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover
    (fun x : K ↦ Metric.ball (y x.1 x.2) (r x.1 x.2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxy x hx⟩)
  have hr_pos : ∀ i ∈ s, 0 < r i.1 i.2 := by
    intro i _; by_contra hle; push Not at hle
    have hmem := hxy i.1 i.2
    simp [Metric.ball_eq_empty.mpr hle] at hmem
  obtain ⟨J, hJs, hJ_disj, hJ_cov⟩ :=
    exists_disjoint_subcover_three_mul s (fun i ↦ y i.1 i.2) (fun i ↦ r i.1 i.2) hr_pos
  calc t * μ K
      ≤ t * μ (⋃ j ∈ J, Metric.ball (y j.1 j.2) (3 * r j.1 j.2)) :=
        mul_le_mul_right (measure_mono (hs_cov.trans hJ_cov)) t
    _ ≤ t * ∑ j ∈ J, μ (Metric.ball (y j.1 j.2) (3 * r j.1 j.2)) :=
        mul_le_mul_right (measure_biUnion_finset_le J _) t
    _ = 3 ^ Module.finrank ℝ E *
          ∑ j ∈ J, (t * μ (Metric.ball (y j.1 j.2) (r j.1 j.2))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [addHaar_ball_three_mul μ (y j.1 j.2) (hr_pos j (hJs hj))]
        ring
    _ ≤ 3 ^ Module.finrank ℝ E *
          ∑ j ∈ J, ∫⁻ z in Metric.ball (y j.1 j.2) (r j.1 j.2), ‖f z‖ₑ ∂μ :=
        mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ havg j.1 j.2) _
    _ = 3 ^ Module.finrank ℝ E *
          ∫⁻ z in ⋃ j ∈ J, Metric.ball (y j.1 j.2) (r j.1 j.2), ‖f z‖ₑ ∂μ := by
        rw [lintegral_biUnion_finset hJ_disj (fun _ _ ↦ measurableSet_ball)]
    _ ≤ 3 ^ Module.finrank ℝ E * ∫⁻ z, ‖f z‖ₑ ∂μ :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- **Sharp weak-type $(1, 1)$ inequality for `centeredHLMaximal`** with constant
$3^{\dim_{\mathbb{R}} E}$ for additive Haar measure on a finite-dimensional real normed space. -/
theorem hlMaximal_weak_one_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) (t : ℝ≥0∞) :
    t * μ {x | t < centeredHLMaximal μ f x} ≤
      3 ^ Module.finrank ℝ E * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  calc t * μ {x | t < centeredHLMaximal μ f x}
      ≤ t * μ {x | t < uncenteredHLMaximal μ f x} :=
        mul_le_mul_right (measure_mono fun x hx ↦
          lt_of_lt_of_le hx (centeredHLMaximal_le_uncenteredHLMaximal μ f x)) t
    _ ≤ 3 ^ Module.finrank ℝ E * ∫⁻ y, ‖f y‖ₑ ∂μ :=
        uncenteredHLMaximal_weak_one_one μ f t

/-- Quotient form of the sharp weak-type $(1, 1)$ inequality for `centeredHLMaximal`. -/
theorem measure_lt_centeredHLMaximal_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) {t : ℝ≥0∞} (ht : t ≠ 0) :
    μ {x | t < centeredHLMaximal μ f x} ≤
      3 ^ Module.finrank ℝ E * (∫⁻ y, ‖f y‖ₑ ∂μ) / t := by
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl ht_top), mul_comm]
  exact hlMaximal_weak_one_one μ f t

/-- Quotient form of the sharp weak-type $(1, 1)$ inequality for `uncenteredHLMaximal`. -/
theorem measure_lt_uncenteredHLMaximal_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) {t : ℝ≥0∞} (ht : t ≠ 0) :
    μ {x | t < uncenteredHLMaximal μ f x} ≤
      3 ^ Module.finrank ℝ E * (∫⁻ y, ‖f y‖ₑ ∂μ) / t := by
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · simp
  rw [ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl ht_top), mul_comm]
  exact uncenteredHLMaximal_weak_one_one μ f t

/-- Sharp $3^d$ weak-type $(1, 1)$ inequality for `centeredHLMaximal` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem hlMaximal_weak_one_one_euclidean {d : ℕ} {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (t : ℝ≥0∞) :
    t * volume {x | t < centeredHLMaximal volume f x} ≤
      3 ^ d * ∫⁻ y, ‖f y‖ₑ ∂volume := by
  simpa [finrank_euclideanSpace_fin] using hlMaximal_weak_one_one volume f t

/-- Sharp $3^d$ weak-type $(1, 1)$ inequality for `uncenteredHLMaximal` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem uncenteredHLMaximal_weak_one_one_euclidean {d : ℕ} {F : Type*} [ENorm F]
    (f : EuclideanSpace ℝ (Fin d) → F) (t : ℝ≥0∞) :
    t * volume {x | t < uncenteredHLMaximal volume f x} ≤
      3 ^ d * ∫⁻ y, ‖f y‖ₑ ∂volume := by
  simpa [finrank_euclideanSpace_fin] using uncenteredHLMaximal_weak_one_one volume f t

/-- Weak-type $(1, 1)$ inequality for `centeredHLMaximal` on a globally $C$-doubling space. -/
theorem hlMaximal_weak_one_one_of_isDoubling {X F : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]
    {C : ℝ≥0} {μ : Measure X} (hμ : IsDoublingMeasureWith C μ) (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < centeredHLMaximal μ f x} ≤ (C : ℝ≥0∞) ^ 3 * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  simp only [centeredHLMaximal_eq_tauCeti_maximalFunction]
  exact hμ.mul_measure_lt_maximalFunction_le f t

/-- Weak-type $(1, 1)$ inequality for `uncenteredHLMaximal` on a globally $C$-doubling space. -/
theorem uncenteredHLMaximal_weak_one_one_of_isDoubling {X F : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]
    {C : ℝ≥0} {μ : Measure X} (hμ : IsDoublingMeasureWith C μ) (f : X → F) (t : ℝ≥0∞) :
    t * μ {x | t < uncenteredHLMaximal μ f x} ≤ (C : ℝ≥0∞) ^ 6 * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  simp only [uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
  exact hμ.mul_measure_lt_uncenteredMaximalFunction_le f t

/-- Almost-everywhere finiteness of `centeredHLMaximal` for integrable functions. -/
theorem ae_centeredHLMaximal_lt_top {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F} (hf : ∫⁻ y, ‖f y‖ₑ ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, centeredHLMaximal μ f x < ∞ := by
  rw [show centeredHLMaximal μ f = TauCeti.maximalFunction μ f from
    funext (centeredHLMaximal_eq_tauCeti_maximalFunction μ f)]
  exact TauCeti.ae_maximalFunction_lt_top μ f hf

/-! ### Section 4: Marcinkiewicz strong-type $(p, p)$ inequality -/

/-- Explicit Marcinkiewicz strong-type $(p, p)$ constant associated with weak-type $(1, 1)$
constant `A`: `1` at `p = ∞`, `(2 ^ p * p / (p - 1) * A) ^ (1 / p)` for `1 < p < ∞`, and `∞`
for `p ≤ 1`. -/
noncomputable def hlStrongLpConst (A : ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  if p = ⊤ then 1
  else if 1 < p then
    (ENNReal.ofReal (2 ^ p.toReal * p.toReal / (p.toReal - 1)) * A) ^ (1 / p.toReal)
  else ⊤

/-- Definitional formula for `hlStrongLpConst`. -/
theorem hlStrongLpConst_def (A p : ℝ≥0∞) :
    hlStrongLpConst A p =
      if p = ⊤ then 1
      else if 1 < p then
        (ENNReal.ofReal (2 ^ p.toReal * p.toReal / (p.toReal - 1)) * A) ^ (1 / p.toReal)
      else ⊤ := by
  rfl

/-- At `p = ∞`, `hlStrongLpConst A ⊤ = 1`. -/
@[simp]
theorem hlStrongLpConst_top (A : ℝ≥0∞) : hlStrongLpConst A ⊤ = 1 := by
  simp [hlStrongLpConst_def]

/-- Explicit formula for `hlStrongLpConst` when `1 < p` and `p ≠ ⊤`. -/
theorem hlStrongLpConst_of_ne_top (A : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    hlStrongLpConst A p =
      (ENNReal.ofReal (2 ^ p.toReal * p.toReal / (p.toReal - 1)) * A) ^ (1 / p.toReal) := by
  simp [hlStrongLpConst_def, hp, hp_top]

/-- Finiteness of `hlStrongLpConst A p` whenever `A ≠ ⊤` and `1 < p`. -/
theorem hlStrongLpConst_ne_top {A p : ℝ≥0∞} (hA : A ≠ ⊤) (hp : 1 < p) :
    hlStrongLpConst A p ≠ ⊤ := by
  by_cases hp_top : p = ⊤
  · simp [hp_top]
  · rw [hlStrongLpConst_of_ne_top A hp hp_top]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA)

private lemma ofReal_marcinkiewicz_factor {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal (p * (2⁻¹ : ℝ) ^ (1 - p) / (p - 1)) * ENNReal.ofReal (2⁻¹ : ℝ)⁻¹ =
      ENNReal.ofReal (2 ^ p * p / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [← ENNReal.ofReal_mul
    (div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)) hp1.le)]
  congr 1
  have hpow : (2⁻¹ : ℝ) ^ (1 - p) * (2⁻¹ : ℝ)⁻¹ = (2 : ℝ) ^ p := by
    rw [inv_inv, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
    calc (2 : ℝ) ^ (p - 1) * 2
        = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 : ℝ) := by simp
      _ = (2 : ℝ) ^ ((p - 1) + 1) := (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ p := by ring_nf
  calc p * (2⁻¹ : ℝ) ^ (1 - p) / (p - 1) * (2⁻¹ : ℝ)⁻¹
      = ((2⁻¹ : ℝ) ^ (1 - p) * (2⁻¹ : ℝ)⁻¹) * p / (p - 1) := by ring
    _ = 2 ^ p * p / (p - 1) := by rw [hpow]

private lemma lintegral_rpow_uncenteredHLMaximal_ennreal_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {g : E → ℝ≥0∞} (hg : AEMeasurable g μ)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, uncenteredHLMaximal μ g x ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * 3 ^ Module.finrank ℝ E * ∫⁻ x, g x ^ p ∂μ := by
  have h := TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (T := fun u : E → ℝ≥0∞ ↦ uncenteredHLMaximal μ u)
    (A := (3 : ℝ≥0∞) ^ Module.finrank ℝ E) (b := 1) (c := 2⁻¹) (d := 2⁻¹)
    hg (measurable_uncenteredHLMaximal μ g).aemeasurable hp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun u v hu _ ↦ Filter.Eventually.of_forall fun y ↦
      uncenteredHLMaximal_add_le (by simpa only [eNorm_eq_self] using hu) y)
    (fun u _ s ↦ by
      simpa only [eNorm_eq_self] using uncenteredHLMaximal_weak_one_one μ u s)
    (fun u _ ↦ Filter.Eventually.of_forall fun y ↦ by
      simpa only [ENNReal.ofReal_one, one_mul] using uncenteredHLMaximal_le_eLpNormEssSup μ u y)
  simpa only [eNorm_eq_self, ← mul_assoc, ofReal_marcinkiewicz_factor hp] using h

/-- Integral strong-type $(p, p)$ bound for `uncenteredHLMaximal` with sharp geometric factor
$3^{\dim_{\mathbb{R}} E}$. -/
theorem lintegral_rpow_uncenteredHLMaximal_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, uncenteredHLMaximal μ f x ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * 3 ^ Module.finrank ℝ E *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have heq : uncenteredHLMaximal μ (fun x ↦ ‖f x‖ₑ) = uncenteredHLMaximal μ f := by
    funext x
    simp only [uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction]
    exact congrFun (TauCeti.uncenteredMaximalFunction_enorm μ f) x
  simpa only [heq] using lintegral_rpow_uncenteredHLMaximal_ennreal_le μ hf hp

/-- Integral strong-type $(p, p)$ bound for `centeredHLMaximal` with sharp geometric factor
$3^{\dim_{\mathbb{R}} E}$. -/
theorem lintegral_rpow_centeredHLMaximal_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, centeredHLMaximal μ f x ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * 3 ^ Module.finrank ℝ E *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  calc ∫⁻ x, centeredHLMaximal μ f x ^ p ∂μ
      ≤ ∫⁻ x, uncenteredHLMaximal μ f x ^ p ∂μ :=
        lintegral_mono fun x ↦
          ENNReal.rpow_le_rpow (centeredHLMaximal_le_uncenteredHLMaximal μ f x) (by positivity)
    _ ≤ ENNReal.ofReal (2 ^ p * p / (p - 1)) * 3 ^ Module.finrank ℝ E *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
        lintegral_rpow_uncenteredHLMaximal_le μ hf hp

/-- **Marcinkiewicz strong-type $(p, p)$ inequality for `uncenteredHLMaximal`** for all
$1 < p \le \infty$ on a finite-dimensional real normed space with additive Haar measure. -/
theorem uncenteredHLMaximal_strong_lp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {p : ℝ≥0∞} (hp : 1 < p) :
    eLpNorm (uncenteredHLMaximal μ f) p μ ≤
      hlStrongLpConst (3 ^ Module.finrank ℝ E) p * eLpNorm f p μ := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [hlStrongLpConst_top, one_mul,
      show uncenteredHLMaximal μ f = TauCeti.uncenteredMaximalFunction μ f from
        funext (uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction μ f)]
    exact TauCeti.eLpNorm_uncenteredMaximalFunction_top_le μ f
  · rw [hlStrongLpConst_of_ne_top _ hp hp_top]
    have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hpr : 1 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
    have hfle : (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ eLpNorm f p μ := by
      by_cases hfm : AEStronglyMeasurable f μ
      · exact (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hfm).ge
      · simp [eLpNorm_of_not_aestronglyMeasurable hfm]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top
      (measurable_uncenteredHLMaximal μ f).aestronglyMeasurable]
    calc (∫⁻ x, ‖uncenteredHLMaximal μ f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)
        ≤ (ENNReal.ofReal (2 ^ p.toReal * p.toReal / (p.toReal - 1)) *
            3 ^ Module.finrank ℝ E * ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          simpa only [eNorm_eq_self] using lintegral_rpow_uncenteredHLMaximal_le μ hf hpr
      _ = (ENNReal.ofReal (2 ^ p.toReal * p.toReal / (p.toReal - 1)) *
            3 ^ Module.finrank ℝ E) ^ (1 / p.toReal) *
            (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ ≤ _ := by gcongr

/-- **Marcinkiewicz strong-type $(p, p)$ inequality for `centeredHLMaximal`** for all
$1 < p \le \infty$ on a finite-dimensional real normed space with additive Haar measure. -/
theorem hlMaximal_strong_lp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ENorm F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → F}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {p : ℝ≥0∞} (hp : 1 < p) :
    eLpNorm (centeredHLMaximal μ f) p μ ≤
      hlStrongLpConst (3 ^ Module.finrank ℝ E) p * eLpNorm f p μ := by
  calc eLpNorm (centeredHLMaximal μ f) p μ
      ≤ eLpNorm (uncenteredHLMaximal μ f) p μ :=
        eLpNorm_mono_eNorm (measurable_centeredHLMaximal μ f).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self] using centeredHLMaximal_le_uncenteredHLMaximal μ f x
    _ ≤ hlStrongLpConst (3 ^ Module.finrank ℝ E) p * eLpNorm f p μ :=
        uncenteredHLMaximal_strong_lp μ hf hp

/-- Marcinkiewicz strong-type $(p, p)$ inequality for `centeredHLMaximal` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem hlMaximal_strong_lp_euclidean {d : ℕ} {F : Type*} [TopologicalSpace F] [ENorm F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume)
    {p : ℝ≥0∞} (hp : 1 < p) :
    eLpNorm (centeredHLMaximal volume f) p volume ≤
      hlStrongLpConst (3 ^ d) p * eLpNorm f p volume := by
  simpa [finrank_euclideanSpace_fin] using hlMaximal_strong_lp volume hf hp

/-- Marcinkiewicz strong-type $(p, p)$ inequality for `uncenteredHLMaximal` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem uncenteredHLMaximal_strong_lp_euclidean {d : ℕ} {F : Type*} [TopologicalSpace F] [ENorm F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) volume)
    {p : ℝ≥0∞} (hp : 1 < p) :
    eLpNorm (uncenteredHLMaximal volume f) p volume ≤
      hlStrongLpConst (3 ^ d) p * eLpNorm f p volume := by
  simpa [finrank_euclideanSpace_fin] using uncenteredHLMaximal_strong_lp volume hf hp

/-- Strong-type $(p, p)$ inequality for `centeredHLMaximal` on a globally $C$-doubling space. -/
theorem hlMaximal_strong_lp_of_isDoubling {X F : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace F] [ENorm F] {C : ℝ≥0} {μ : Measure X} (hμ : IsDoublingMeasureWith C μ)
    {f : X → F} (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) μ) {p : ℝ≥0∞} (hp : 1 < p) :
    eLpNorm (centeredHLMaximal μ f) p μ ≤ hlStrongLpConst ((C : ℝ≥0∞) ^ 3) p * eLpNorm f p μ := by
  rw [show centeredHLMaximal μ f = TauCeti.maximalFunction μ f from
    funext (centeredHLMaximal_eq_tauCeti_maximalFunction μ f)]
  have h := hμ.eLpNorm_maximalFunction_le_of_one_lt hf hp
  by_cases hp_top : p = ⊤
  · simpa [hp_top, hlStrongLpConst_top] using h
  · simpa [hp_top, hlStrongLpConst_of_ne_top _ hp hp_top,
      mul_comm p.toReal (2 ^ p.toReal)] using h

/-- Strong-type $(p, p)$ inequality for `uncenteredHLMaximal` on a globally $C$-doubling space. -/
theorem uncenteredHLMaximal_strong_lp_of_isDoubling {X G : Type*} [PseudoMetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace G] [ContinuousENorm G] {C : ℝ≥0} {μ : Measure X}
    (hμ : IsDoublingMeasureWith C μ) (f : X → G) {p : ℝ≥0∞} (hp : 1 < p) :
    eLpNorm (uncenteredHLMaximal μ f) p μ ≤
      hlStrongLpConst ((C : ℝ≥0∞) ^ 6) p * eLpNorm f p μ := by
  rw [show uncenteredHLMaximal μ f = TauCeti.uncenteredMaximalFunction μ f from
    funext (uncenteredHLMaximal_eq_tauCeti_uncenteredMaximalFunction μ f)]
  have h := hμ.eLpNorm_uncenteredMaximalFunction_le_of_one_lt f hp
  by_cases hp_top : p = ⊤
  · simpa [hp_top, hlStrongLpConst_top] using h
  · simpa [hp_top, hlStrongLpConst_of_ne_top _ hp hp_top,
      mul_comm p.toReal (2 ^ p.toReal)] using h

/-- Preservation of `MemLp` under `centeredHLMaximal` for `1 < p ≤ ∞` on Haar spaces. -/
theorem MemLp.centeredHLMaximal {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F]
    [ContinuousENorm F] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hp : 1 < p) :
    MemLp (centeredHLMaximal μ f) p μ :=
  memLp_iff.mpr <| (hlMaximal_strong_lp μ hf.aestronglyMeasurable.eNorm hp).trans_lt
    (ENNReal.mul_lt_top (hlStrongLpConst_ne_top (by simp) hp).lt_top hf.eLpNorm_lt_top)

/-- Preservation of `MemLp` under `uncenteredHLMaximal` for `1 < p ≤ ∞` on Haar spaces. -/
theorem MemLp.uncenteredHLMaximal {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F]
    [ContinuousENorm F] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hp : 1 < p) :
    MemLp (uncenteredHLMaximal μ f) p μ :=
  memLp_iff.mpr <| (uncenteredHLMaximal_strong_lp μ hf.aestronglyMeasurable.eNorm hp).trans_lt
    (ENNReal.mul_lt_top (hlStrongLpConst_ne_top (by simp) hp).lt_top hf.eLpNorm_lt_top)

/-! ### Section 5: Open-ball Lebesgue points and Lebesgue differentiation -/

/-- A point `x` is an open-ball Lebesgue point of `f` with respect to `μ` if the mean oscillation
`⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ` tends to `0` as `r → 0⁺`. -/
def IsOpenLebesguePoint {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) (f : X → F) (x : X) : Prop :=
  Tendsto (fun r ↦ ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `IsOpenLebesguePoint`. -/
theorem isOpenLebesguePoint_def {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) (f : X → F) (x : X) :
    IsOpenLebesguePoint μ f x ↔
      Tendsto (fun r ↦ ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- Characterization of `IsOpenLebesguePoint` for simplification and grinding. -/
@[simp, grind =]
theorem isOpenLebesguePoint_iff {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) (f : X → F) (x : X) :
    IsOpenLebesguePoint μ f x ↔
      Tendsto (fun r ↦ ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := Iff.rfl

/-- **Open-ball Lebesgue differentiation theorem (Lebesgue points)**: every locally integrable
function on a finite-dimensional real normed space with additive Haar measure has almost every
point as an open-ball Lebesgue point. -/
theorem ae_lebesguePoint_of_locallyIntegrable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F}
    (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, IsOpenLebesguePoint μ f x := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub μ hf] with x hx
  rw [isOpenLebesguePoint_iff]
  refine hx.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Measure.restrict_congr_set (μ.addHaar_closedBall_ae_eq_ball_of_ne_zero x r (ne_of_gt hr))]

/-- Open-ball Lebesgue points on `EuclideanSpace ℝ (Fin d)`. -/
theorem ae_lebesguePoint_of_locallyIntegrable_euclidean {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, IsOpenLebesguePoint volume f x :=
  ae_lebesguePoint_of_locallyIntegrable hf

/-- At an open-ball Lebesgue point of a locally integrable function into a Banach space, the
open-ball Bochner averages converge to `f x`. -/
theorem IsOpenLebesguePoint.tendsto_average_ball {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure E}
    [μ.IsAddHaarMeasure] {f : E → F} (hf : LocallyIntegrable f μ) {x : E}
    (hx : IsOpenLebesguePoint μ f x) :
    Tendsto (fun r ↦ ⨍ y in Metric.ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hx
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hμ_pos : μ (Metric.ball x r) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos μ ⟨x, Metric.mem_ball_self hr⟩).ne'
  have hμ_top : μ (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hμ_real_nn : 0 ≤ (μ.real (Metric.ball x r))⁻¹ :=
    inv_nonneg.mpr (ENNReal.toReal_pos hμ_pos hμ_top).le
  have h_int : IntegrableOn f (Metric.ball x r) μ :=
    (hf.integrableOn_isCompact (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall
  have h_const : IntegrableOn (fun _ : E ↦ f x) (Metric.ball x r) μ :=
    integrableOn_const hμ_top
  calc ‖(⨍ y in Metric.ball x r, f y ∂μ) - f x‖
      = ‖(⨍ y in Metric.ball x r, f y ∂μ) - (⨍ _ in Metric.ball x r, f x ∂μ)‖ := by
        rw [setAverage_const hμ_pos hμ_top]
    _ = (μ.real (Metric.ball x r))⁻¹ * ‖∫ y in Metric.ball x r, (f y - f x) ∂μ‖ := by
        rw [setAverage_eq, setAverage_eq, ← smul_sub, ← integral_sub h_int h_const,
          norm_smul, Real.norm_of_nonneg hμ_real_nn]
    _ ≤ (μ.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, ‖f y - f x‖ ∂μ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hμ_real_nn
    _ = ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ := by rw [setAverage_eq, smul_eq_mul]

/-- **Open-ball Bochner Lebesgue differentiation theorem**: for every locally integrable function
into a real Banach space, the open-ball averages `⨍ y in Metric.ball x r, f y ∂μ` converge to
`f x` as `r → 0⁺` for almost every `x`. -/
theorem ae_tendsto_average_ball_of_locallyIntegrable {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {μ : Measure E}
    [μ.IsAddHaarMeasure] {f : E → F} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r ↦ ⨍ y in Metric.ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [ae_lebesguePoint_of_locallyIntegrable hf] with x hx
  exact hx.tendsto_average_ball hf

/-- Open-ball Bochner Lebesgue differentiation on `EuclideanSpace ℝ (Fin d)`. -/
theorem ae_tendsto_average_ball_of_locallyIntegrable_euclidean {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun r ↦ ⨍ y in Metric.ball x r, f y ∂volume) (𝓝[>] 0) (𝓝 (f x)) :=
  ae_tendsto_average_ball_of_locallyIntegrable hf

/-! ### Section 6: Radially decreasing integrable convolution domination -/

private lemma lintegral_convDilate_unit_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {φ : E → ℝ} (hφ_nn : ∀ y, 0 ≤ φ y)
    (hφ_rd : IsRadiallyDecreasing φ) (hφ_int : Integrable φ μ) (hφ_one : ∫ y, φ y ∂μ = 1)
    {ε : ℝ} (hε : 0 < ε) (f : E → F) (x : E) :
    ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ ε (x - y)) ∂μ ≤ centeredHLMaximal μ f x := by
  set w : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (convDilate φ ε (x - y))
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp
      ((hφ_rd.convDilate hε).measurable.comp (measurable_const.sub measurable_id))
  rw [MeasureTheory.lintegral_def]
  refine iSup₂_le fun s hs ↦ ?_
  set v : E → ℝ≥0∞ := fun y ↦ if w y = 0 then 0 else s y / w y
  have hv_meas : Measurable v :=
    Measurable.ite (hw_meas (measurableSet_singleton 0)) measurable_const
      (s.measurable.div hw_meas)
  have hv_le : ∀ y, v y ≤ ‖f y‖ₑ := by
    intro y; dsimp only [v]; split_ifs with hw0
    · exact bot_le
    · exact ENNReal.div_le_of_le_mul (hs y)
  have hs_le : ∀ y, s y ≤ v y * w y := by
    intro y; dsimp only [v]; split_ifs with hw0
    · have h0 : s y ≤ ‖f y‖ₑ * w y := hs y
      rw [hw0, mul_zero] at h0
      exact h0.trans bot_le
    · rw [ENNReal.div_mul_cancel hw0 ENNReal.ofReal_ne_top]
  have hstep : ∀ n : ℕ, ∫⁻ y, min (v y) (n : ℝ≥0∞) * w y ∂μ ≤ centeredHLMaximal μ f x := by
    intro n
    set g : E → ℝ := fun y ↦ (min (v y) (n : ℝ≥0∞)).toReal
    have hg_enorm : ∀ y, ‖g y‖ₑ = min (v y) (n : ℝ≥0∞) := fun y ↦ by
      have hne : min (v y) (n : ℝ≥0∞) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]
    calc ∫⁻ y, min (v y) (n : ℝ≥0∞) * w y ∂μ
        = ∫⁻ y, ‖g y‖ₑ * ENNReal.ofReal (convDilate φ ε (x - y)) ∂μ :=
          lintegral_congr fun y ↦ by rw [hg_enorm y]
      _ ≤ eConvMaximal μ φ g x := lintegral_mul_convDilate_le_eConvMaximal hε
      _ ≤ TauCeti.maximalFunction μ g x :=
          eConvMaximal_le_maximalFunction hφ_nn hφ_rd hφ_int hφ_one g x
      _ ≤ TauCeti.maximalFunction μ f x :=
          TauCeti.maximalFunction_mono_ae (Filter.Eventually.of_forall fun y ↦ by
            rw [hg_enorm y]; exact (min_le_left _ _).trans (hv_le y))
      _ = centeredHLMaximal μ f x := (centeredHLMaximal_eq_tauCeti_maximalFunction μ f x).symm
  have hmono : Monotone fun (n : ℕ) (y : E) ↦ min (v y) (n : ℝ≥0∞) * w y :=
    fun _ _ hmn y ↦ mul_le_mul_left (min_le_min_left _ (Nat.cast_le.mpr hmn)) _
  have hmeas_n : ∀ n : ℕ, Measurable fun y : E ↦ min (v y) (n : ℝ≥0∞) * w y :=
    fun n ↦ (hv_meas.min measurable_const).mul hw_meas
  have hsup : ∀ y, (⨆ n : ℕ, min (v y) (n : ℝ≥0∞) * w y) = v y * w y := by
    intro y; rw [← ENNReal.iSup_mul]; congr 1
    refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
    by_cases hv_top : v y = ⊤
    · rw [hv_top]
      exact le_of_eq_of_le ENNReal.iSup_natCast.symm (iSup_mono fun _ ↦ by simp)
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hv_top
      exact le_iSup_of_le n (by rw [min_eq_left hn.le])
  calc s.lintegral μ
      = ∫⁻ y, s y ∂μ := (s.lintegral_eq_lintegral μ).symm
    _ ≤ ∫⁻ y, v y * w y ∂μ := lintegral_mono hs_le
    _ = ∫⁻ y, ⨆ n : ℕ, min (v y) (n : ℝ≥0∞) * w y ∂μ :=
        lintegral_congr fun y ↦ (hsup y).symm
    _ = ⨆ n : ℕ, ∫⁻ y, min (v y) (n : ℝ≥0∞) * w y ∂μ := lintegral_iSup hmeas_n hmono
    _ ≤ centeredHLMaximal μ f x := iSup_le hstep

/-- **Radially decreasing convolution domination (Lebesgue integral form)**: for any nonnegative
radially decreasing integrable kernel `ψ`, any dilation scale `ε > 0`, any extended-norm-valued
function `f`, and any point `x`, the dilated convolution is dominated by
`(∫⁻ y, ENNReal.ofReal (ψ y) ∂μ) * centeredHLMaximal μ f x`. -/
theorem lintegral_convDilate_le_mul_centeredHLMaximal {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [ENorm F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {ψ : E → ℝ} (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hψ_rd : IsRadiallyDecreasing ψ) (hψ_int : Integrable ψ μ) {ε : ℝ} (hε : 0 < ε)
    (f : E → F) (x : E) :
    ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate ψ ε (x - y)) ∂μ ≤
      (∫⁻ y, ENNReal.ofReal (ψ y) ∂μ) * centeredHLMaximal μ f x := by
  have hint_nn : 0 ≤ ∫ y, ψ y ∂μ := integral_nonneg hψ_nn
  rcases eq_or_lt_of_le hint_nn with hzero | hpos
  · have hlin_zero : ∫⁻ y, ENNReal.ofReal (ψ y) ∂μ = 0 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hψ_int (Filter.Eventually.of_forall hψ_nn), ← hzero]
      simp
    have hdil_zero : ∫⁻ y, ENNReal.ofReal (convDilate ψ ε (x - y)) ∂μ = 0 := by
      have hsym : ∀ y, convDilate ψ ε (x - y) = convDilate ψ ε (y - x) := fun y ↦
        (hψ_rd.convDilate hε).isRadial (norm_sub_rev x y)
      simp_rw [hsym]
      rw [lintegral_sub_right_eq_self (μ := μ) (fun z ↦ ENNReal.ofReal (convDilate ψ ε z)) x,
        lintegral_ofReal_convDilate μ ψ hε, hlin_zero]
    have hae : (fun y ↦ ENNReal.ofReal (convDilate ψ ε (x - y))) =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
        ((hψ_rd.convDilate hε).measurable.comp (measurable_const.sub measurable_id)))).mp hdil_zero
    have hprod : (fun y ↦ ‖f y‖ₑ * ENNReal.ofReal (convDilate ψ ε (x - y))) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae] with y hy
      rw [Pi.zero_apply] at hy
      rw [hy, mul_zero]
    rw [lintegral_congr_ae hprod, lintegral_zero]
    exact bot_le
  · set c : ℝ := ∫ y, ψ y ∂μ
    set φ : E → ℝ := fun y ↦ c⁻¹ * ψ y
    have hφ_nn : ∀ y, 0 ≤ φ y := fun y ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hψ_nn y)
    have hφ_rd : IsRadiallyDecreasing φ := by
      rw [isRadiallyDecreasing_def] at hψ_rd ⊢
      exact fun _ _ huv ↦ mul_le_mul_of_nonneg_left (hψ_rd huv) (inv_nonneg.mpr hpos.le)
    have hφ_int : Integrable φ μ := hψ_int.const_mul c⁻¹
    have hφ_one : ∫ y, φ y ∂μ = 1 := by
      change ∫ y, c⁻¹ * ψ y ∂μ = 1
      rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']
    have hscale : ∀ z, ENNReal.ofReal (convDilate ψ ε z) =
        ENNReal.ofReal c * ENNReal.ofReal (convDilate φ ε z) := fun z ↦ by
      rw [← ENNReal.ofReal_mul hpos.le]
      congr 1
      rw [convDilate_apply, convDilate_apply]
      change (ε ^ Module.finrank ℝ E)⁻¹ * ψ (ε⁻¹ • z) =
        c * ((ε ^ Module.finrank ℝ E)⁻¹ * (c⁻¹ * ψ (ε⁻¹ • z)))
      have hc0 : c ≠ 0 := hpos.ne'
      field_simp
    rw [← ofReal_integral_eq_lintegral_ofReal hψ_int (Filter.Eventually.of_forall hψ_nn)]
    calc ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate ψ ε (x - y)) ∂μ
        = ∫⁻ y, ENNReal.ofReal c * (‖f y‖ₑ * ENNReal.ofReal (convDilate φ ε (x - y))) ∂μ :=
          lintegral_congr fun y ↦ by rw [hscale (x - y), mul_left_comm]
      _ = ENNReal.ofReal c * ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate φ ε (x - y)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c * centeredHLMaximal μ f x :=
          mul_le_mul_right (lintegral_convDilate_unit_le hφ_nn hφ_rd hφ_int hφ_one hε f x) _

/-- **Bochner convolution domination (extended-norm form)** for a nonnegative radially decreasing
integrable kernel. -/
theorem norm_convolution_convDilate_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {ψ : E → ℝ} (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hψ_rd : IsRadiallyDecreasing ψ) (hψ_int : Integrable ψ μ) {ε : ℝ} (hε : 0 < ε)
    (f : E → F) (x : E) :
    ‖∫ y, convDilate ψ ε (x - y) • f y ∂μ‖ₑ ≤
      (∫⁻ y, ‖ψ y‖ₑ ∂μ) * centeredHLMaximal μ f x := by
  rw [lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (hψ_nn y)]
  calc ‖∫ y, convDilate ψ ε (x - y) • f y ∂μ‖ₑ
      ≤ ∫⁻ y, ‖convDilate ψ ε (x - y) • f y‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate ψ ε (x - y)) ∂μ :=
        lintegral_congr fun y ↦ by
          rw [eNorm_smul, Real.eNorm_eq_ofReal (convDilate_nonneg hψ_nn hε _), mul_comm]
    _ ≤ (∫⁻ y, ENNReal.ofReal (ψ y) ∂μ) * centeredHLMaximal μ f x :=
        lintegral_convDilate_le_mul_centeredHLMaximal hψ_nn hψ_rd hψ_int hε f x

/-- **Bochner convolution domination (real-valued norm form)** when `centeredHLMaximal μ f x` is
finite. -/
theorem norm_convolution_convDilate_le_real {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {ψ : E → ℝ} (hψ_nn : ∀ y, 0 ≤ ψ y)
    (hψ_rd : IsRadiallyDecreasing ψ) (hψ_int : Integrable ψ μ) {ε : ℝ} (hε : 0 < ε)
    {f : E → F} {x : E} (hfin : centeredHLMaximal μ f x ≠ ⊤) :
    ‖∫ y, convDilate ψ ε (x - y) • f y ∂μ‖ ≤
      (∫ y, ‖ψ y‖ ∂μ) * (centeredHLMaximal μ f x).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hψ_int.2.ne hfin)
    (norm_convolution_convDilate_le hψ_nn hψ_rd hψ_int hε f x)
  rw [toReal_eNorm, ENNReal.toReal_mul, ← ofReal_integral_norm_eq_lintegral_eNorm hψ_int,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at h
  exact h

/-- **Radial-majorant convolution domination (extended-norm form)**: if `‖K y‖ ≤ ψ y` pointwise
for a nonnegative radially decreasing integrable majorant `ψ`, then convolution with
`convDilate K ε` is dominated by `(∫⁻ y, ‖ψ y‖ₑ ∂μ) * centeredHLMaximal μ f x`. -/
theorem enorm_convolution_majorant_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {K ψ : E → ℝ}
    (hK : ∀ y, ‖K y‖ ≤ ψ y) (hψ_rd : IsRadiallyDecreasing ψ) (hψ_int : Integrable ψ μ)
    {ε : ℝ} (hε : 0 < ε) (f : E → F) (x : E) :
    ‖∫ y, convDilate K ε (x - y) • f y ∂μ‖ₑ ≤
      (∫⁻ y, ‖ψ y‖ₑ ∂μ) * centeredHLMaximal μ f x := by
  have hψ_nn : ∀ y, 0 ≤ ψ y := fun y ↦ (norm_nonneg _).trans (hK y)
  rw [lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (hψ_nn y)]
  calc ‖∫ y, convDilate K ε (x - y) • f y ∂μ‖ₑ
      ≤ ∫⁻ y, ‖convDilate K ε (x - y) • f y‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y, ‖f y‖ₑ * ENNReal.ofReal (convDilate ψ ε (x - y)) ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        rw [eNorm_smul, mul_comm, Real.eNorm_eq_ofReal_abs]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
        rw [convDilate_apply, convDilate_apply, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _))]
        exact mul_le_mul_of_nonneg_left (hK _) (inv_nonneg.mpr (pow_nonneg hε.le _))
    _ ≤ (∫⁻ y, ENNReal.ofReal (ψ y) ∂μ) * centeredHLMaximal μ f x :=
        lintegral_convDilate_le_mul_centeredHLMaximal hψ_nn hψ_rd hψ_int hε f x

/-- **Radial-majorant convolution domination (real-valued norm form)** when
`centeredHLMaximal μ f x` is finite. -/
theorem norm_convolution_majorant_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {K ψ : E → ℝ}
    (hK : ∀ y, ‖K y‖ ≤ ψ y) (hψ_rd : IsRadiallyDecreasing ψ) (hψ_int : Integrable ψ μ)
    {ε : ℝ} (hε : 0 < ε) {f : E → F} {x : E} (hfin : centeredHLMaximal μ f x ≠ ⊤) :
    ‖∫ y, convDilate K ε (x - y) • f y ∂μ‖ ≤
      (∫ y, ‖ψ y‖ ∂μ) * (centeredHLMaximal μ f x).toReal := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hψ_int.2.ne hfin)
    (enorm_convolution_majorant_le hK hψ_rd hψ_int hε f x)
  rw [toReal_eNorm, ENNReal.toReal_mul, ← ofReal_integral_norm_eq_lintegral_eNorm hψ_int,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)] at h
  exact h

/-! ### Section 7: Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: on `ℝ`, the centered maximal function of the constant `1` equals `1`. -/
theorem centeredHLMaximal_const_one_real (x : ℝ) :
    centeredHLMaximal volume (fun _ : ℝ ↦ (1 : ℝ)) x = 1 := by
  simpa using centeredHLMaximal_const (volume : Measure ℝ) (1 : ℝ) x

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)`: the centered maximal function of `1`
equals `1`. -/
theorem centeredHLMaximal_const_one_euclidean (x : EuclideanSpace ℝ (Fin 1)) :
    centeredHLMaximal volume (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) x = 1 := by
  simpa using centeredHLMaximal_const (volume : Measure (EuclideanSpace ℝ (Fin 1))) (1 : ℝ) x

/-- Every continuity point of an a.e. strongly measurable function is an open-ball Lebesgue point
on a finite-dimensional real normed space with additive Haar measure. -/
theorem isOpenLebesguePoint_continuousAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F} (hf_meas : AEStronglyMeasurable f μ)
    {x : E} (hfx : ContinuousAt f x) :
    IsOpenLebesguePoint μ f x := by
  rw [isOpenLebesguePoint_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hfx (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr hr_pos
  have hr_lt : r < δ := by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr
  have hμ_pos : μ (Metric.ball x r) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos μ ⟨x, Metric.mem_ball_self hr_pos⟩).ne'
  have hμ_top : μ (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hμ_real_pos : 0 < μ.real (Metric.ball x r) := ENNReal.toReal_pos hμ_pos hμ_top
  have hbdd : ∀ y ∈ Metric.ball x r, ‖f y - f x‖ ≤ ε / 2 := fun y hy ↦ by
    rw [← dist_eq_norm]; exact (hball (lt_trans hy hr_lt)).le
  have h_avg_nn : 0 ≤ ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ := by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.mpr hμ_real_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)
  have h_int : IntegrableOn (fun y ↦ ‖f y - f x‖) (Metric.ball x r) μ := by
    refine IntegrableOn.of_bound hμ_top.lt_top
      ((hf_meas.sub aestronglyMeasurable_const).norm.mono_measure Measure.restrict_le_self)
      (ε / 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbdd y hy
  have h_avg_le : ⨍ y in Metric.ball x r, ‖f y - f x‖ ∂μ ≤ ε / 2 := by
    rw [setAverage_eq, smul_eq_mul]
    have hle : ∫ y in Metric.ball x r, ‖f y - f x‖ ∂μ ≤ (ε / 2) * μ.real (Metric.ball x r) :=
      calc ∫ y in Metric.ball x r, ‖f y - f x‖ ∂μ
          ≤ ∫ _ in Metric.ball x r, (ε / 2) ∂μ :=
            setIntegral_mono_on h_int (integrableOn_const hμ_top) measurableSet_ball hbdd
        _ = (ε / 2) * μ.real (Metric.ball x r) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc (μ.real (Metric.ball x r))⁻¹ * ∫ y in Metric.ball x r, ‖f y - f x‖ ∂μ
        ≤ (μ.real (Metric.ball x r))⁻¹ * ((ε / 2) * μ.real (Metric.ball x r)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hμ_real_pos.le)
      _ = ε / 2 := by field_simp [hμ_real_pos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_avg_nn]
  linarith

/-- Non-Lebesgue point witness: the indicator of `[0, ∞)` on `ℝ` fails to have `0` as an
open-ball Lebesgue point, with every open-ball oscillation average equal to `1 / 2`. -/
theorem not_isOpenLebesguePoint_indicator_Ici_zero :
    ¬ IsOpenLebesguePoint volume ((Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))) 0 := by
  set f : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
  have havg : ∀ r > (0 : ℝ), ⨍ y in Metric.ball (0 : ℝ) r, ‖f y - f 0‖ ∂volume = 2⁻¹ := by
    intro r hr
    have hball : Metric.ball (0 : ℝ) r = Set.Ioo (-r) r := by ext y; simp [abs_lt]
    have hvol : volume.real (Metric.ball (0 : ℝ) r) = 2 * r := by
      rw [hball, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    have hind : ∀ y ∈ Set.Ioo (-r) r,
        ‖f y - f 0‖ = (Set.Ioo (-r) (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) y := by
      intro y hy
      by_cases hy0 : (0 : ℝ) ≤ y
      · simp [f, Set.indicator_of_mem (show y ∈ Set.Ici (0 : ℝ) from hy0),
          Set.indicator_of_notMem (show y ∉ Set.Ioo (-r) (0 : ℝ) from fun h ↦ not_lt.mpr hy0 h.2)]
      · simp [f, Set.indicator_of_notMem (show y ∉ Set.Ici (0 : ℝ) from hy0),
          Set.indicator_of_mem (show y ∈ Set.Ioo (-r) (0 : ℝ) from ⟨hy.1, lt_of_not_ge hy0⟩)]
    have hint : ∫ y in Metric.ball (0 : ℝ) r, ‖f y - f 0‖ ∂volume = r := by
      rw [hball, setIntegral_congr_fun measurableSet_Ioo hind,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hr.le),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [setAverage_eq, smul_eq_mul, hvol, hint]
    field_simp [hr.ne']
  intro hleb
  rw [isOpenLebesguePoint_iff] at hleb
  have hconst : Tendsto (fun r ↦ ⨍ y in Metric.ball (0 : ℝ) r, ‖f y - f 0‖ ∂volume)
      (𝓝[>] 0) (𝓝 (2⁻¹ : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (havg r hr).symm
  have heq : (0 : ℝ) = 2⁻¹ := tendsto_nhds_unique hleb hconst
  norm_num at heq

private lemma lintegral_enorm_indicator_ball_real (s : Set ℝ) :
    ∫⁻ y in s, ‖((Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) y‖ₑ ∂volume =
      volume (Metric.ball (0 : ℝ) 1 ∩ s) := by
  have h1 : ∀ y : ℝ, ‖((Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) y‖ₑ =
      (Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
    by_cases hy : y ∈ Metric.ball (0 : ℝ) 1
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  simp_rw [h1]
  rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
    lintegral_const, one_mul, Measure.restrict_apply_univ]

private lemma real_ball_eq_Ioo (c r : ℝ) : Metric.ball c r = Set.Ioo (c - r) (c + r) := by
  ext y
  simp only [Metric.mem_ball, Real.dist_eq, abs_lt, Set.mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Exact evaluation witness: at the boundary point `1` of `ball (0 : ℝ) 1`, the centered maximal
function of `1_{(-1, 1)}` equals `2⁻¹`. -/
theorem centeredHLMaximal_indicator_ball_one_at_one :
    centeredHLMaximal volume ((Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 1 = 2⁻¹ := by
  set g : ℝ → ℝ := (Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hle : centeredHLMaximal volume g 1 ≤ 2⁻¹ := by
    refine centeredHLMaximal_le fun r hr ↦ ?_
    rw [← inv_measure_mul_setLIntegral_eq_setLAverage, lintegral_enorm_indicator_ball_real]
    have hvol : volume (Metric.ball (1 : ℝ) r) = ENNReal.ofReal (2 * r) := by
      rw [real_ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
    have hsub : Metric.ball (0 : ℝ) 1 ∩ Metric.ball (1 : ℝ) r ⊆ Set.Ioo (1 - r) 1 := by
      intro y ⟨hy0, hy1⟩
      rw [real_ball_eq_Ioo] at hy0 hy1
      exact ⟨hy1.1, by linarith [hy0.2]⟩
    calc (volume (Metric.ball (1 : ℝ) r))⁻¹ * volume (Metric.ball (0 : ℝ) 1 ∩ Metric.ball (1 : ℝ) r)
        ≤ (ENNReal.ofReal (2 * r))⁻¹ * volume (Set.Ioo (1 - r) 1) := by
          rw [hvol]; exact mul_le_mul_right (measure_mono hsub) _
      _ = (ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal r := by
          rw [Real.volume_Ioo]; congr 2; ring
      _ = 2⁻¹ := by
          rw [ENNReal.ofReal_mul (by norm_num),
            ENNReal.mul_inv (Or.inl (by simp)) (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
            mul_one, ENNReal.ofReal_ofNat]
  have hge : (2⁻¹ : ℝ≥0∞) ≤ centeredHLMaximal volume g 1 := by
    refine le_trans ?_ (setLAverage_le_centeredHLMaximal volume g 1 (r := 1) one_pos)
    rw [← inv_measure_mul_setLIntegral_eq_setLAverage, lintegral_enorm_indicator_ball_real]
    have hvol : volume (Metric.ball (1 : ℝ) 1) = 2 := by
      rw [real_ball_eq_Ioo, Real.volume_Ioo]; norm_num
    have hinter : Metric.ball (0 : ℝ) 1 ∩ Metric.ball (1 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext y; simp only [real_ball_eq_Ioo, Set.mem_inter_iff, Set.mem_Ioo]
      constructor
      · intro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; exact ⟨by linarith, by linarith⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [hvol, hinter, Real.volume_Ioo]
    norm_num
  exact le_antisymm hle hge

/-- Exact evaluation witness: at the boundary point `1` of `ball (0 : ℝ) 1`, the uncentered
maximal function of `1_{(-1, 1)}` equals `1`, showing that the factor $2^1 = 2$ in
`uncenteredHLMaximal_le_two_pow_mul_centeredHLMaximal` is sharp. -/
theorem uncenteredHLMaximal_indicator_ball_one_at_one :
    uncenteredHLMaximal volume ((Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 1 = 1 := by
  set g : ℝ → ℝ := (Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  have hle : uncenteredHLMaximal volume g 1 ≤ 1 := by
    refine le_trans (uncenteredHLMaximal_le_eLpNormEssSup volume g 1) ?_
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Metric.ball (0 : ℝ) 1
    · simp [g, Set.indicator_of_mem hy]
    · simp [g, Set.indicator_of_notMem hy]
  have hge : (1 : ℝ≥0∞) ≤ uncenteredHLMaximal volume g 1 := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set δ : ℝ := min (1 / 2) (ε : ℝ)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (NNReal.coe_pos.mpr hε)
    have hδ_lt : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hmem : (1 : ℝ) ∈ Metric.ball δ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith
    have havg := setLAverage_le_uncenteredHLMaximal volume g hmem
    rw [← inv_measure_mul_setLIntegral_eq_setLAverage, lintegral_enorm_indicator_ball_real] at havg
    have hvol : volume (Metric.ball δ 1) = 2 := by
      rw [real_ball_eq_Ioo, Real.volume_Ioo, show δ + 1 - (δ - 1) = 2 by ring, ENNReal.ofReal_ofNat]
    have hinter : Metric.ball (0 : ℝ) 1 ∩ Metric.ball δ 1 = Set.Ioo (δ - 1) 1 := by
      ext y; simp only [real_ball_eq_Ioo, Set.mem_inter_iff, Set.mem_Ioo]
      constructor
      · intro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩; exact ⟨h3, by linarith⟩
      · intro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨h1, by linarith⟩⟩
    rw [hvol, hinter, Real.volume_Ioo] at havg
    have hstep : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - (δ - 1)) + (ε : ℝ≥0∞) := by
      have hδ_le : δ ≤ (ε : ℝ) := min_le_right _ _
      have h1 : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - (δ - 1)) = ENNReal.ofReal (1 - δ / 2) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      rw [h1, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (by linarith) (NNReal.coe_nonneg ε), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact le_trans hstep (add_le_add_left havg _)
  exact le_antisymm hle hge

/-- Strict separation witness: at `1`, `centeredHLMaximal < uncenteredHLMaximal` for the
indicator of `ball (0 : ℝ) 1`. -/
theorem centeredHLMaximal_lt_uncenteredHLMaximal_at_one :
    centeredHLMaximal volume ((Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 1 <
      uncenteredHLMaximal volume ((Metric.ball (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 1 := by
  rw [centeredHLMaximal_indicator_ball_one_at_one, uncenteredHLMaximal_indicator_ball_one_at_one]
  exact ENNReal.inv_lt_one.mpr (by norm_num)

end

end PaperLib.Analysis.HarmonicAnalysis
