/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.Probability.Distributions.BetaDensity
public import PaperLib.Probability.Distributions.FourParamBeta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.Arcsine.Basic
public import TauCeti.Probability.Distributions.Arcsine.PDF
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Arcsine.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Continuity
import TauCeti.Probability.Distributions.Beta.Quantile
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Beta.Uniform

/-!
# Beta–Arcsine Special Cases, CDF Bridges, Reflection Symmetry, and Continuity

This module develops interoperability bridges connecting Mathlib's `ProbabilityTheory.betaMeasure`,
Tau Ceti's `TauCeti.Probability.arcsineMeasure`, `TauCeti.Probability.uniformMeasure`,
`TauCeti.regularizedIncompleteBeta`, and PaperLib's four-parameter beta family
`ProbabilityTheory.fourParamBetaMeasure` and `ProbabilityTheory.fourParamBetaPDFReal`.

## Main results

### Section 1: `Beta(1/2, 1/2) = Arcsine` measure, density, Radon–Nikodym, and Pearson ODE bridges
* `ProbabilityTheory.BetaArcsineInterop.betaHalfHalf_eq_arcsine_measure`:
  identifies `betaMeasure (1 / 2) (1 / 2)` with `TauCeti.Probability.arcsineMeasure`, along with
  density, positivity, and support characterizations (`betaPDFReal_half_half_of_mem_Ioo`,
  `betaPDFReal_half_half_pos_iff`, `support_betaHalfHalf`).
* `ProbabilityTheory.BetaArcsineInterop.betaDensity_matches_tauCetiBeta_rnDeriv`:
  identifies `(betaMeasure p q).rnDeriv volume` with `fourParamBetaPDF p q 0 1` almost everywhere.
* `ProbabilityTheory.BetaArcsineInterop.arcsinePDFReal_satisfiesPearsonEquation` and
  `ProbabilityTheory.BetaArcsineInterop.eqOn_Ioo_arcsinePDFReal_of_satisfiesPearsonEquation`:
  characterizes the arcsine density as the unique unit-mass Pearson ODE solution on `(0, 1)`.

### Section 2: Exact arcsine CDF, regularized incomplete beta, quantile, and trigonometric law
* `ProbabilityTheory.BetaArcsineInterop.betaHalfHalf_cdf_eq_two_div_pi_arcsin_sqrt` and
  `ProbabilityTheory.BetaArcsineInterop.regularizedIncompleteBeta_half_half`:
  closed-form evaluation `2 / π * arcsin (√x)` for both the CDF and `I_x(1/2, 1/2)`.
* `ProbabilityTheory.BetaArcsineInterop.quantile_arcsineMeasure` and
  `ProbabilityTheory.BetaArcsineInterop.inverseRegularizedIncompleteBeta_half_half`:
  closed-form quantile `sin (π * u / 2) ^ 2` on `(0, 1)`.
* `ProbabilityTheory.BetaArcsineInterop.map_sin_sq_half_pi_uniformMeasure_eq_arcsineMeasure` and
  `ProbabilityTheory.BetaArcsineInterop.map_cos_sq_half_pi_uniformMeasure_eq_arcsineMeasure`:
  trigonometric pushforwards of `Uniform(0, 1)` to the arcsine law.

### Section 3: Reflection symmetry `1 - X ~ Beta(β, α)` and four-parameter reflection
* `ProbabilityTheory.BetaArcsineInterop.beta_reflection_symmetry_one_sub`:
  pushforward of `betaMeasure α β` under `x ↦ 1 - x` equals `betaMeasure β α`.
* `ProbabilityTheory.BetaArcsineInterop.cdf_betaMeasure_reflection_symm` and
  `ProbabilityTheory.BetaArcsineInterop.fourParamBetaMeasure_reflection_symm`:
  CDF complementation and reflection `y ↦ a + b - y` of four-parameter beta laws.

### Section 4: `Beta(1, 1) = Uniform(0, 1)`, weak continuity, and concrete witnesses
* `ProbabilityTheory.BetaArcsineInterop.betaOneOne_eq_uniformMeasure_zero_one` and
  `ProbabilityTheory.BetaArcsineInterop.fourParamBetaMeasure_one_one_eq_uniformMeasure`:
  uniform specializations on `(0, 1)` and `(a, b)`.
* `ProbabilityTheory.BetaArcsineInterop.tendsto_betaMeasure_to_arcsineMeasure`,
  `ProbabilityTheory.BetaArcsineInterop.tendsto_betaMeasure_to_uniformMeasure`, and
  `ProbabilityTheory.BetaArcsineInterop.tendsto_cdf_betaMeasure_to_arcsineMeasure`:
  weak and pointwise CDF convergence along parameter limits.
* Concrete evaluations and separation witnesses (`betaPDFReal_half_half_at_half`,
  `arcsineMeasure_ne_uniformMeasure_zero_one`, `not_satisfiesPearsonEquation_const_one_arcsine`).

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.BetaArcsineInterop

private lemma half_pos : (0 : ℝ) < 1 / 2 := by norm_num

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  have h1 : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by norm_num
  rw [h1, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

/-! ### Section 1: `Beta(1/2, 1/2) = Arcsine` measure, density, Radon–Nikodym, and Pearson ODE -/

/-- The `Beta(1/2, 1/2)` law coincides with Tau Ceti's standard arcsine law. -/
theorem betaHalfHalf_eq_arcsine_measure :
    betaMeasure (1 / 2) (1 / 2) = TauCeti.Probability.arcsineMeasure :=
  TauCeti.Probability.arcsineMeasure_eq_betaMeasure.symm

/-- The four-parameter beta law with shapes `(1/2, 1/2)` on `[0, 1]` equals the arcsine law. -/
theorem fourParamBetaMeasure_half_half_zero_one :
    fourParamBetaMeasure (1 / 2) (1 / 2) 0 1 = TauCeti.Probability.arcsineMeasure := by
  rw [fourParamBetaMeasure_zero_one, betaHalfHalf_eq_arcsine_measure]

/-- Pointwise identity between the real `Beta(1/2, 1/2)` density and `arcsinePDFReal`. -/
theorem betaPDFReal_half_half_eq_arcsinePDFReal (x : ℝ) :
    betaPDFReal (1 / 2) (1 / 2) x = TauCeti.Probability.arcsinePDFReal x :=
  (TauCeti.Probability.arcsinePDFReal_eq_betaPDFReal x).symm

/-- Pointwise identity between the `ℝ≥0∞`-valued `Beta(1/2, 1/2)` density and `arcsinePDF`. -/
theorem betaPDF_half_half_eq_arcsinePDF (x : ℝ) :
    betaPDF (1 / 2) (1 / 2) x = TauCeti.Probability.arcsinePDF x := by
  rw [TauCeti.Probability.arcsinePDF_eq_ofReal, ← betaPDFReal_half_half_eq_arcsinePDFReal]
  rfl

/-- The four-parameter beta real density at `(1/2, 1/2, 0, 1)` equals `arcsinePDFReal`. -/
theorem fourParamBetaPDFReal_half_half_zero_one_eq_arcsinePDFReal (x : ℝ) :
    fourParamBetaPDFReal (1 / 2) (1 / 2) 0 1 x = TauCeti.Probability.arcsinePDFReal x := by
  rw [fourParamBetaPDFReal_zero_one, betaPDFReal_half_half_eq_arcsinePDFReal]

/-- The four-parameter beta `ℝ≥0∞` density at `(1/2, 1/2, 0, 1)` equals `arcsinePDF`. -/
theorem fourParamBetaPDF_half_half_zero_one_eq_arcsinePDF (x : ℝ) :
    fourParamBetaPDF (1 / 2) (1 / 2) 0 1 x = TauCeti.Probability.arcsinePDF x := by
  rw [fourParamBetaPDF_zero_one, betaPDF_half_half_eq_arcsinePDF]

/-- Explicit closed form of `betaPDFReal (1 / 2) (1 / 2)` on `(0, 1)`. -/
theorem betaPDFReal_half_half_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal (1 / 2) (1 / 2) x = 1 / (Real.pi * √(x * (1 - x))) := by
  rw [betaPDFReal_half_half_eq_arcsinePDFReal, TauCeti.Probability.arcsinePDFReal_of_mem hx]

/-- Strict positivity characterization of `betaPDFReal (1 / 2) (1 / 2)`. -/
theorem betaPDFReal_half_half_pos_iff (x : ℝ) :
    0 < betaPDFReal (1 / 2) (1 / 2) x ↔ x ∈ Ioo (0 : ℝ) 1 := by
  rw [betaPDFReal_half_half_eq_arcsinePDFReal, TauCeti.Probability.arcsinePDFReal_pos_iff]

/-- The `Beta(1/2, 1/2)` measure equals `volume.withDensity arcsinePDF`. -/
theorem betaHalfHalf_eq_withDensity_arcsinePDF :
    betaMeasure (1 / 2) (1 / 2) = volume.withDensity TauCeti.Probability.arcsinePDF := by
  rw [betaHalfHalf_eq_arcsine_measure, TauCeti.Probability.arcsineMeasure_eq_withDensity]

/-- The Radon–Nikodym derivative of `betaMeasure p q` with respect to Lebesgue measure
matches `fourParamBetaPDF p q 0 1` almost everywhere. -/
theorem betaDensity_matches_tauCetiBeta_rnDeriv (p q : ℝ) :
    (betaMeasure p q).rnDeriv volume =ᵐ[volume] fourParamBetaPDF p q 0 1 := by
  rw [← fourParamBetaMeasure_zero_one p q]
  exact rnDeriv_fourParamBetaMeasure p q zero_lt_one

/-- The Radon–Nikodym derivative of `betaMeasure p q` with respect to Lebesgue measure
matches `betaPDF p q` almost everywhere. -/
theorem betaMeasure_rnDeriv_eq_betaPDF (p q : ℝ) :
    (betaMeasure p q).rnDeriv volume =ᵐ[volume] betaPDF p q := by
  filter_upwards [betaDensity_matches_tauCetiBeta_rnDeriv p q] with x hx
  simpa only [fourParamBetaPDF_zero_one] using hx

/-- The Radon–Nikodym derivative of `betaMeasure (1 / 2) (1 / 2)` matches `arcsinePDF`
almost everywhere. -/
theorem betaHalfHalf_rnDeriv_eq_arcsinePDF :
    (betaMeasure (1 / 2) (1 / 2)).rnDeriv volume =ᵐ[volume] TauCeti.Probability.arcsinePDF := by
  rw [betaHalfHalf_eq_arcsine_measure]
  exact TauCeti.Probability.rnDeriv_arcsineMeasure

/-- Any real random variable with law `betaMeasure p q` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_betaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {p q : ℝ} (hX : HasLaw X (betaMeasure p q) P) : HasPDF X P := by
  rw [← fourParamBetaMeasure_zero_one p q] at hX
  exact hasPDF_of_hasLaw_fourParamBetaMeasure zero_lt_one hX

/-- The Lebesgue density of a `Beta(p, q)` random variable agrees almost everywhere with
`fourParamBetaPDF p q 0 1`. -/
theorem pdf_eq_fourParamBetaPDF_zero_one_of_hasLaw_betaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p q : ℝ} (hX : HasLaw X (betaMeasure p q) P) :
    pdf X P =ᵐ[volume] fourParamBetaPDF p q 0 1 := by
  rw [← fourParamBetaMeasure_zero_one p q] at hX
  exact pdf_eq_fourParamBetaPDF_of_hasLaw_fourParamBetaMeasure zero_lt_one hX

/-- The Lebesgue density of a `Beta(p, q)` random variable agrees almost everywhere with
`betaPDF p q`. -/
theorem pdf_eq_betaPDF_of_hasLaw_betaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p q : ℝ} (hX : HasLaw X (betaMeasure p q) P) :
    pdf X P =ᵐ[volume] betaPDF p q := by
  filter_upwards [pdf_eq_fourParamBetaPDF_zero_one_of_hasLaw_betaMeasure hX] with x hx
  simpa only [fourParamBetaPDF_zero_one] using hx

/-- The arcsine density satisfies the Pearson differential equation
`(x (1 - x) w(x))' = (1/2 - x) w(x)` on `(0, 1)`. -/
theorem arcsinePDFReal_satisfiesPearsonEquation :
    Polynomial.SatisfiesPearsonEquation (Ioo (0 : ℝ) 1) TauCeti.Probability.arcsinePDFReal
      (fun x ↦ x * (1 - x)) (fun x ↦ 1 / 2 - x) := by
  have h := satisfiesPearsonEquation_fourParamBetaPDFReal (1 / 2) (1 / 2) 0 1
  have hfn : fourParamBetaPDFReal (1 / 2) (1 / 2) 0 1 = TauCeti.Probability.arcsinePDFReal :=
    funext fourParamBetaPDFReal_half_half_zero_one_eq_arcsinePDFReal
  have hσ : (fun x : ℝ ↦ (x - 0) * (1 - x)) = fun x ↦ x * (1 - x) := by
    funext x; ring
  have hτ : (fun x : ℝ ↦ (1 / 2 * 1 + 1 / 2 * 0) - (1 / 2 + 1 / 2) * x) =
      fun x : ℝ ↦ 1 / 2 - x := by
    funext x; ring
  rwa [hfn, hσ, hτ] at h

/-- Uniqueness of the arcsine density as the unit-mass solution on `(0, 1)` of its Pearson ODE. -/
theorem eqOn_Ioo_arcsinePDFReal_of_satisfiesPearsonEquation {g : ℝ → ℝ}
    (hode : Polynomial.SatisfiesPearsonEquation (Ioo (0 : ℝ) 1) g
      (fun x ↦ x * (1 - x)) (fun x ↦ 1 / 2 - x))
    (hmass : ∫ x in Ioo (0 : ℝ) 1, g x = 1) :
    ∀ x ∈ Ioo (0 : ℝ) 1, g x = TauCeti.Probability.arcsinePDFReal x := by
  have hσ : (fun x : ℝ ↦ x * (1 - x)) = fun x ↦ (x - 0) * (1 - x) := by
    funext x; ring
  have hτ : (fun x : ℝ ↦ 1 / 2 - x) =
      fun x : ℝ ↦ (1 / 2 * 1 + 1 / 2 * 0) - (1 / 2 + 1 / 2) * x := by
    funext x; ring
  rw [hσ, hτ] at hode
  intro x hx
  have huniq := eqOn_Ioo_smul_fourParamBetaPDFReal_of_satisfiesPearsonEquation
    half_pos half_pos zero_lt_one hode hmass x hx
  simpa only [one_mul, fourParamBetaPDFReal_half_half_zero_one_eq_arcsinePDFReal] using huniq

/-- Support, almost-everywhere support, mean, and variance bridges for `Beta(1/2, 1/2)`. -/
theorem support_betaHalfHalf : (betaMeasure (1 / 2) (1 / 2)).support = Icc (0 : ℝ) 1 := by
  rw [betaHalfHalf_eq_arcsine_measure, TauCeti.Probability.support_arcsineMeasure]

/-- `Beta(1/2, 1/2)` is concentrated almost surely on `(0, 1)`. -/
theorem ae_mem_Ioo_betaHalfHalf : ∀ᵐ x ∂betaMeasure (1 / 2) (1 / 2), x ∈ Ioo (0 : ℝ) 1 := by
  rw [betaHalfHalf_eq_arcsine_measure]
  exact TauCeti.Probability.ae_mem_Ioo_arcsineMeasure

/-- The mean of `Beta(1/2, 1/2)` is `1 / 2`. -/
theorem integral_id_betaHalfHalf : ∫ x, x ∂betaMeasure (1 / 2) (1 / 2) = 1 / 2 := by
  rw [betaHalfHalf_eq_arcsine_measure]
  exact TauCeti.Probability.integral_id_arcsineMeasure

/-- The variance of `Beta(1/2, 1/2)` is `1 / 8`. -/
theorem variance_id_betaHalfHalf : variance id (betaMeasure (1 / 2) (1 / 2)) = 1 / 8 := by
  rw [betaHalfHalf_eq_arcsine_measure]
  exact TauCeti.Probability.variance_id_arcsineMeasure

/-! ### Section 2: Exact arcsine CDF, regularized incomplete beta, quantile, and `sin²(π U / 2)` -/

/-- Exact closed form of the `Beta(1/2, 1/2)` cumulative distribution function on all of `ℝ`. -/
theorem betaHalfHalf_cdf_eq_two_div_pi_arcsin_sqrt (x : ℝ) :
    cdf (betaMeasure (1 / 2) (1 / 2)) x = 2 / Real.pi * Real.arcsin (√x) := by
  rw [betaHalfHalf_eq_arcsine_measure]
  exact TauCeti.Probability.cdf_arcsineMeasure_eq x

/-- Exact closed form of the regularized incomplete beta function `I_x(1/2, 1/2)`. -/
theorem regularizedIncompleteBeta_half_half (x : ℝ) :
    TauCeti.regularizedIncompleteBeta (1 / 2) (1 / 2) x = 2 / Real.pi * Real.arcsin (√x) := by
  rw [← TauCeti.Probability.cdf_betaMeasure_eq half_pos half_pos x]
  exact betaHalfHalf_cdf_eq_two_div_pi_arcsin_sqrt x

/-- Exact closed form of the four-parameter arcsine CDF on `[a, b]` for `a < b`. -/
theorem cdf_fourParamBetaMeasure_half_half {a b : ℝ} (hab : a < b) (x : ℝ) :
    cdf (fourParamBetaMeasure (1 / 2) (1 / 2) a b) x =
      2 / Real.pi * Real.arcsin (√((x - a) / (b - a))) := by
  rw [cdf_fourParamBetaMeasure_eq half_pos half_pos hab x, regularizedIncompleteBeta_half_half]

/-- Derivative of the `Beta(1/2, 1/2)` CDF on `(0, 1)`. -/
theorem hasDerivAt_cdf_betaHalfHalf {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (cdf (betaMeasure (1 / 2) (1 / 2))) (betaPDFReal (1 / 2) (1 / 2) x) x := by
  rw [betaHalfHalf_eq_arcsine_measure, betaPDFReal_half_half_eq_arcsinePDFReal]
  exact TauCeti.Probability.hasDerivAt_cdf_arcsineMeasure hx

/-- Lower-tail real probability `(betaMeasure (1/2) (1/2)).real (Iic x)`. -/
theorem measureReal_Iic_betaHalfHalf (x : ℝ) :
    (betaMeasure (1 / 2) (1 / 2)).real (Iic x) = 2 / Real.pi * Real.arcsin (√x) := by
  rw [TauCeti.Probability.measureReal_Iic_betaMeasure half_pos half_pos x,
    regularizedIncompleteBeta_half_half]

/-- Interval probability `arcsineMeasure.real (Ioc y x)` for `y ≤ x`. -/
theorem measureReal_Ioc_arcsineMeasure {y x : ℝ} (hyx : y ≤ x) :
    TauCeti.Probability.arcsineMeasure.real (Ioc y x) =
      2 / Real.pi * (Real.arcsin (√x) - Real.arcsin (√y)) := by
  rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
    TauCeti.Probability.measureReal_Ioc_betaMeasure half_pos half_pos hyx,
    regularizedIncompleteBeta_half_half, regularizedIncompleteBeta_half_half]
  ring

/-- Upper-tail probability `arcsineMeasure.real (Ioi x)`. -/
theorem measureReal_Ioi_arcsineMeasure (x : ℝ) :
    TauCeti.Probability.arcsineMeasure.real (Ioi x) = 1 - 2 / Real.pi * Real.arcsin (√x) := by
  rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
    TauCeti.Probability.measureReal_Ioi_betaMeasure half_pos half_pos x,
    regularizedIncompleteBeta_half_half]

/-- Exact CDF probability for any random variable with arcsine law. -/
theorem measureReal_le_of_hasLaw_arcsineMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X TauCeti.Probability.arcsineMeasure P) (x : ℝ) :
    P.real {ω | X ω ≤ x} = 2 / Real.pi * Real.arcsin (√x) := by
  rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure] at hX
  rw [TauCeti.Probability.measureReal_le_of_hasLaw_betaMeasure half_pos half_pos hX x,
    regularizedIncompleteBeta_half_half]

/-- Continuity of the arcsine cumulative distribution function on `ℝ`. -/
theorem continuous_cdf_arcsineMeasure : Continuous (cdf TauCeti.Probability.arcsineMeasure) := by
  rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
  exact TauCeti.Probability.continuous_cdf_betaMeasure half_pos half_pos

/-- Strict monotonicity of the arcsine CDF on `[0, 1]`. -/
theorem strictMonoOn_cdf_arcsineMeasure :
    StrictMonoOn (cdf TauCeti.Probability.arcsineMeasure) (Icc (0 : ℝ) 1) := by
  have hfun : cdf TauCeti.Probability.arcsineMeasure =
      TauCeti.regularizedIncompleteBeta (1 / 2) (1 / 2) := by
    funext x
    rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
      TauCeti.Probability.cdf_betaMeasure_eq half_pos half_pos x]
  rw [hfun]
  exact TauCeti.strictMonoOn_regularizedIncompleteBeta half_pos half_pos

/-- Exact evaluation `cdf arcsineMeasure (1 / 2) = 1 / 2`. -/
theorem cdf_arcsineMeasure_half : cdf TauCeti.Probability.arcsineMeasure (1 / 2) = 1 / 2 := by
  rw [TauCeti.Probability.cdf_arcsineMeasure_eq]
  have hsq : √(1 / 2 : ℝ) = Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.sqrt_div zero_le_one, Real.sqrt_one]
    have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h2.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- Exact evaluation `cdf arcsineMeasure (1 / 4) = 1 / 3`. -/
theorem cdf_arcsineMeasure_quarter : cdf TauCeti.Probability.arcsineMeasure (1 / 4) = 1 / 3 := by
  rw [TauCeti.Probability.cdf_arcsineMeasure_eq]
  have hsq : √(1 / 4 : ℝ) = Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsq, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- Exact evaluation `cdf arcsineMeasure (3 / 4) = 2 / 3`. -/
theorem cdf_arcsineMeasure_three_quarters :
    cdf TauCeti.Probability.arcsineMeasure (3 / 4) = 2 / 3 := by
  rw [TauCeti.Probability.cdf_arcsineMeasure_eq]
  have hsq : √(3 / 4 : ℝ) = Real.sin (Real.pi / 3) := by
    rw [Real.sin_pi_div_three, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hsq, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  field_simp [Real.pi_ne_zero]

private lemma cdf_arcsineMeasure_sin_sq {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf TauCeti.Probability.arcsineMeasure (Real.sin (Real.pi * u / 2) ^ 2) = u := by
  rw [TauCeti.Probability.cdf_arcsineMeasure_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlo : 0 < Real.pi * u / 2 := by nlinarith [hu.1]
  have hhi : Real.pi * u / 2 < Real.pi / 2 := by nlinarith [hu.2]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * u / 2) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hlo (by linarith))
  rw [Real.sqrt_sq hsin_nonneg,
    Real.arcsin_sin (by linarith) (le_of_lt hhi)]
  field_simp [Real.pi_ne_zero]

private lemma cdf_arcsineMeasure_preimage_Ioo_subset_Icc :
    cdf TauCeti.Probability.arcsineMeasure ⁻¹' Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have h0 : cdf TauCeti.Probability.arcsineMeasure x = 0 :=
      TauCeti.Probability.cdf_arcsineMeasure_of_nonpos (le_of_lt hlt)
    linarith [hx.1]
  · by_contra hgt
    push Not at hgt
    have h1 : cdf TauCeti.Probability.arcsineMeasure x = 1 :=
      TauCeti.Probability.cdf_arcsineMeasure_of_one_le (le_of_lt hgt)
    linarith [hx.2]

/-- Exact closed form `sin (π * u / 2) ^ 2` for the quantile function of the arcsine law
on `(0, 1)`. -/
theorem quantile_arcsineMeasure {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Probability.arcsineMeasure.quantile u = Real.sin (Real.pi * u / 2) ^ 2 := by
  have hmono : StrictMonoOn (cdf TauCeti.Probability.arcsineMeasure)
      (cdf TauCeti.Probability.arcsineMeasure ⁻¹' Ioo (0 : ℝ) 1) :=
    strictMonoOn_cdf_arcsineMeasure.mono cdf_arcsineMeasure_preimage_Ioo_subset_Icc
  exact Measure.quantile_eq_of_cdf_eq TauCeti.Probability.arcsineMeasure hmono
    (cdf_arcsineMeasure_sin_sq hu) hu

/-- Exact closed form of the inverse regularized incomplete beta function at `(1/2, 1/2)`. -/
theorem inverseRegularizedIncompleteBeta_half_half {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    TauCeti.inverseRegularizedIncompleteBeta (1 / 2) (1 / 2) u =
      Real.sin (Real.pi * u / 2) ^ 2 := by
  rw [← TauCeti.Probability.quantile_betaMeasure half_pos half_pos hu,
    betaHalfHalf_eq_arcsine_measure]
  exact quantile_arcsineMeasure hu

/-- Exact quantile of the four-parameter arcsine law on `[a, b]` for `a < b`. -/
theorem quantile_fourParamBetaMeasure_half_half {a b u : ℝ} (hab : a < b)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    (fourParamBetaMeasure (1 / 2) (1 / 2) a b).quantile u =
      a + (b - a) * Real.sin (Real.pi * u / 2) ^ 2 := by
  rw [quantile_fourParamBetaMeasure half_pos half_pos hab hu,
    inverseRegularizedIncompleteBeta_half_half hu]

/-- Pushforward of `Uniform(0, 1)` under `u ↦ sin (π * u / 2) ^ 2` equals the arcsine law. -/
theorem map_sin_sq_half_pi_uniformMeasure_eq_arcsineMeasure :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ Real.sin (Real.pi * u / 2) ^ 2) =
      TauCeti.Probability.arcsineMeasure := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  have hcongr : (fun u : ℝ ↦ Real.sin (Real.pi * u / 2) ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      TauCeti.Probability.arcsineMeasure.quantile := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact (quantile_arcsineMeasure hu).symm
  rw [Measure.map_congr hcongr]
  exact Measure.map_quantile_volume_Ioo TauCeti.Probability.arcsineMeasure

/-- Pushforward of `Beta(1, 1)` under `u ↦ sin (π * u / 2) ^ 2` equals `Beta(1/2, 1/2)`. -/
theorem map_sin_sq_half_pi_betaOneOne_eq_betaHalfHalf :
    (betaMeasure 1 1).map (fun u ↦ Real.sin (Real.pi * u / 2) ^ 2) =
      betaMeasure (1 / 2) (1 / 2) := by
  rw [TauCeti.Probability.betaMeasure_one_one, betaHalfHalf_eq_arcsine_measure]
  exact map_sin_sq_half_pi_uniformMeasure_eq_arcsineMeasure

/-- If `U ~ Uniform(0, 1)`, then `sin (π * U / 2) ^ 2` has the arcsine law. -/
theorem hasLaw_sin_sq_half_pi_of_hasLaw_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.sin (Real.pi * U ω / 2) ^ 2) TauCeti.Probability.arcsineMeasure P := by
  have hmeas : Measurable (fun u : ℝ ↦ Real.sin (Real.pi * u / 2) ^ 2) := by fun_prop
  have hmap : HasLaw (fun u : ℝ ↦ Real.sin (Real.pi * u / 2) ^ 2)
      TauCeti.Probability.arcsineMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    ⟨hmeas.aemeasurable, map_sin_sq_half_pi_uniformMeasure_eq_arcsineMeasure⟩
  exact hmap.comp hU

/-- Pushforward of `Uniform(0, 1)` under `u ↦ cos (π * u / 2) ^ 2` equals the arcsine law. -/
theorem map_cos_sq_half_pi_uniformMeasure_eq_arcsineMeasure :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u ↦ Real.cos (Real.pi * u / 2) ^ 2) =
      TauCeti.Probability.arcsineMeasure := by
  have hcomp : (fun u : ℝ ↦ Real.cos (Real.pi * u / 2) ^ 2) =
      (fun x : ℝ ↦ 1 - x) ∘ (fun u : ℝ ↦ Real.sin (Real.pi * u / 2) ^ 2) := by
    funext u
    simp only [Function.comp_apply, Real.cos_sq']
  have hmeas1 : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  have hmeas2 : Measurable (fun u : ℝ ↦ Real.sin (Real.pi * u / 2) ^ 2) := by fun_prop
  rw [hcomp, ← Measure.map_map hmeas1 hmeas2, map_sin_sq_half_pi_uniformMeasure_eq_arcsineMeasure,
    TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
  exact TauCeti.Probability.betaMeasure_map_one_sub (1 / 2) (1 / 2)

/-- If `U ~ Uniform(0, 1)`, then `cos (π * U / 2) ^ 2` has the arcsine law. -/
theorem hasLaw_cos_sq_half_pi_of_hasLaw_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ Real.cos (Real.pi * U ω / 2) ^ 2) TauCeti.Probability.arcsineMeasure P := by
  have hmeas : Measurable (fun u : ℝ ↦ Real.cos (Real.pi * u / 2) ^ 2) := by fun_prop
  have hmap : HasLaw (fun u : ℝ ↦ Real.cos (Real.pi * u / 2) ^ 2)
      TauCeti.Probability.arcsineMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    ⟨hmeas.aemeasurable, map_cos_sq_half_pi_uniformMeasure_eq_arcsineMeasure⟩
  exact hmap.comp hU

/-! ### Section 3: Reflection symmetry `1 - X ~ Beta(β, α)` and four-parameter reflection -/

/-- Reflection symmetry of the beta law: pushing `Beta(α, β)` forward under `x ↦ 1 - x`
yields `Beta(β, α)`. -/
theorem beta_reflection_symmetry_one_sub (α β : ℝ) :
    (betaMeasure α β).map (fun x ↦ 1 - x) = betaMeasure β α :=
  TauCeti.Probability.betaMeasure_map_one_sub α β

/-- If `X ~ Beta(α, β)`, then `1 - X ~ Beta(β, α)`. -/
theorem hasLaw_one_sub_of_hasLaw_betaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {α β : ℝ} (hX : HasLaw X (betaMeasure α β) P) :
    HasLaw (fun ω ↦ 1 - X ω) (betaMeasure β α) P :=
  hX.one_sub_betaMeasure

/-- Complementarity identity for beta CDFs under shape swap and reflection `x ↦ 1 - x`. -/
theorem cdf_betaMeasure_reflection_symm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    cdf (betaMeasure α β) x + cdf (betaMeasure β α) (1 - x) = 1 := by
  rw [TauCeti.Probability.cdf_betaMeasure_eq hα hβ x,
    TauCeti.Probability.cdf_betaMeasure_eq hβ hα (1 - x),
    TauCeti.regularizedIncompleteBeta_symm hα hβ x]
  ring

/-- The arcsine law is invariant under reflection `x ↦ 1 - x`. -/
theorem arcsineMeasure_map_one_sub :
    TauCeti.Probability.arcsineMeasure.map (fun x ↦ 1 - x) =
      TauCeti.Probability.arcsineMeasure := by
  rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
  exact beta_reflection_symmetry_one_sub (1 / 2) (1 / 2)

/-- Reflection complementarity of the arcsine CDF: `F(1 - x) = 1 - F(x)`. -/
theorem cdf_arcsineMeasure_one_sub (x : ℝ) :
    cdf TauCeti.Probability.arcsineMeasure (1 - x) =
      1 - cdf TauCeti.Probability.arcsineMeasure x := by
  rw [TauCeti.Probability.arcsineMeasure_eq_betaMeasure]
  linarith [cdf_betaMeasure_reflection_symm half_pos half_pos x]

/-- Every symmetric beta law `Beta(α, α)` is invariant under reflection `x ↦ 1 - x`. -/
theorem betaMeasure_symm_map_one_sub (α : ℝ) :
    (betaMeasure α α).map (fun x ↦ 1 - x) = betaMeasure α α :=
  beta_reflection_symmetry_one_sub α α

/-- Every symmetric beta law `Beta(α, α)` with `0 < α` has median `1 / 2`. -/
theorem cdf_betaMeasure_symm_half {α : ℝ} (hα : 0 < α) :
    cdf (betaMeasure α α) (1 / 2) = 1 / 2 := by
  have h := cdf_betaMeasure_reflection_symm hα hα (1 / 2)
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub] at h
  linarith

/-- Reflection of the four-parameter beta law on `[a, b]` under `y ↦ a + b - y` swaps the
shape parameters `p` and `q`. -/
theorem fourParamBetaMeasure_reflection_symm (p q a b : ℝ) :
    (fourParamBetaMeasure p q a b).map (fun y ↦ a + b - y) =
      fourParamBetaMeasure q p a b := by
  rw [fourParamBetaMeasure_def, fourParamBetaMeasure_def]
  have hmeas_refl : Measurable (fun y : ℝ ↦ a + b - y) := by fun_prop
  have hmeas_aff : Measurable (fun x : ℝ ↦ a + (b - a) * x) := by fun_prop
  have hmeas_sub : Measurable (fun x : ℝ ↦ 1 - x) := by fun_prop
  rw [Measure.map_map hmeas_refl hmeas_aff]
  have hcomp : (fun y : ℝ ↦ a + b - y) ∘ (fun x : ℝ ↦ a + (b - a) * x) =
      (fun x : ℝ ↦ a + (b - a) * x) ∘ (fun x : ℝ ↦ 1 - x) := by
    funext x
    simp only [Function.comp_apply]
    ring
  rw [hcomp, ← Measure.map_map hmeas_aff hmeas_sub, beta_reflection_symmetry_one_sub]

/-- Symmetric four-parameter beta laws `fourParamBetaMeasure p p a b` are invariant under
midpoint reflection `y ↦ a + b - y`. -/
theorem fourParamBetaMeasure_symm_reflection (p a b : ℝ) :
    (fourParamBetaMeasure p p a b).map (fun y ↦ a + b - y) =
      fourParamBetaMeasure p p a b :=
  fourParamBetaMeasure_reflection_symm p p a b

/-- Complementarity of four-parameter beta CDFs under midpoint reflection `x ↦ a + b - x`. -/
theorem cdf_fourParamBetaMeasure_reflection_symm {p q a b : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hab : a < b) (x : ℝ) :
    cdf (fourParamBetaMeasure p q a b) x +
      cdf (fourParamBetaMeasure q p a b) (a + b - x) = 1 := by
  rw [cdf_fourParamBetaMeasure_eq hp hq hab x,
    cdf_fourParamBetaMeasure_eq hq hp hab (a + b - x)]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have harg : (a + b - x - a) / (b - a) = 1 - (x - a) / (b - a) := by
    field_simp [hba]
    ring
  rw [harg, TauCeti.regularizedIncompleteBeta_symm hp hq ((x - a) / (b - a))]
  ring

/-- Midpoint reflection identity for the four-parameter beta real density. -/
theorem fourParamBetaPDFReal_reflection_symm {p q a b : ℝ} (hab : a < b) (y : ℝ) :
    fourParamBetaPDFReal p q a b (a + b - y) = fourParamBetaPDFReal q p a b y := by
  rw [fourParamBetaPDFReal_eq_inv_span_mul_betaPDFReal hab,
    fourParamBetaPDFReal_eq_inv_span_mul_betaPDFReal hab]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have harg : (a + b - y - a) / (b - a) = 1 - (y - a) / (b - a) := by
    field_simp [hba]
    ring
  rw [harg, TauCeti.Probability.betaPDFReal_one_sub]

/-! ### Section 4: `Beta(1, 1) = Uniform(0, 1)`, weak continuity, and concrete witnesses -/

/-- `Beta(1, 1)` coincides with the uniform probability measure on `(0, 1)`. -/
theorem betaOneOne_eq_uniformMeasure_zero_one :
    betaMeasure 1 1 = TauCeti.Probability.uniformMeasure 0 1 :=
  TauCeti.Probability.betaMeasure_one_one

/-- For `a < b`, the four-parameter `Beta(1, 1)` law on `[a, b]` equals `Uniform(a, b)`. -/
theorem fourParamBetaMeasure_one_one_eq_uniformMeasure {a b : ℝ} (hab : a < b) :
    fourParamBetaMeasure 1 1 a b = TauCeti.Probability.uniformMeasure a b := by
  rw [fourParamBetaMeasure_def, betaOneOne_eq_uniformMeasure_zero_one]
  exact TauCeti.Probability.map_uniformMeasure_affine hab

/-- The real densities of `Beta(1, 1)` and `Uniform(0, 1)` agree Lebesgue-almost everywhere. -/
theorem betaPDFReal_one_one_eq_ae_uniformPDFReal :
    betaPDFReal 1 1 =ᵐ[volume] TauCeti.Probability.uniformPDFReal 0 1 := by
  have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp only [ne_eq, Decidable.not_not, ofPred_eq_eq_singleton, Real.volume_singleton]
  filter_upwards [hne] with x hx1
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hmem : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, le_of_lt hx.2⟩
    rw [TauCeti.Probability.uniformPDFReal_of_mem hmem, ← fourParamBetaPDFReal_zero_one,
      fourParamBetaPDFReal_of_mem_Ioo hx, fourParamBetaKernel_one_one]
    have hbeta : beta 1 1 = 1 := by
      simp [beta, Real.Gamma_one, show (1 : ℝ) + 1 = 2 by norm_num]
    rw [hbeta]
    norm_num
  · have hnot : x ∉ Ioc (0 : ℝ) 1 := by
      intro hmem
      exact hx ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
    rw [TauCeti.Probability.uniformPDFReal_of_notMem hnot, ← fourParamBetaPDFReal_zero_one]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
    rcases hx with hx0 | h1x
    · exact fourParamBetaPDFReal_eq_zero_of_le_left hx0
    · exact fourParamBetaPDFReal_eq_zero_of_right_le h1x

/-- The CDF of `Beta(1, 1)` equals the CDF of `Uniform(0, 1)` everywhere on `ℝ`. -/
theorem cdf_betaOneOne_eq_cdf_uniformMeasure (x : ℝ) :
    cdf (betaMeasure 1 1) x = cdf (TauCeti.Probability.uniformMeasure 0 1) x := by
  rw [betaOneOne_eq_uniformMeasure_zero_one]

/-- Exact piecewise-linear formula for `regularizedIncompleteBeta 1 1`. -/
theorem regularizedIncompleteBeta_one_one (x : ℝ) :
    TauCeti.regularizedIncompleteBeta 1 1 x =
      if x ≤ 0 then 0 else if 1 ≤ x then 1 else x := by
  rw [← TauCeti.Probability.cdf_betaMeasure_eq zero_lt_one zero_lt_one x,
    cdf_betaOneOne_eq_cdf_uniformMeasure,
    TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
  simp only [sub_zero, div_one]

/-- Weak convergence of `Beta(α_i, β_i)` to the arcsine law in `ProbabilityMeasure ℝ`
as `(α_i, β_i) → (1/2, 1/2)`. -/
theorem tendsto_betaMeasure_to_arcsineMeasure {ι : Type*} {l : Filter ι} {α β : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hα_lim : Tendsto α l (𝓝 (1 / 2))) (hβ_lim : Tendsto β l (𝓝 (1 / 2))) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun i ↦ (⟨betaMeasure (α i) (β i),
        isProbabilityMeasureBeta (hα i) (hβ i)⟩ : ProbabilityMeasure ℝ))
      l
      (𝓝 (⟨TauCeti.Probability.arcsineMeasure,
        TauCeti.Probability.isProbabilityMeasure_arcsineMeasure⟩ : ProbabilityMeasure ℝ)) := by
  let p : ι → Ioi (0 : ℝ) × Ioi (0 : ℝ) := fun i ↦ (⟨α i, hα i⟩, ⟨β i, hβ i⟩)
  let p₀ : Ioi (0 : ℝ) × Ioi (0 : ℝ) := (⟨1 / 2, half_pos⟩, ⟨1 / 2, half_pos⟩)
  have hp : Tendsto p l (𝓝 p₀) :=
    (tendsto_subtype_rng.mpr hα_lim).prodMk_nhds (tendsto_subtype_rng.mpr hβ_lim)
  have hlim := TauCeti.Probability.continuous_betaMeasure.continuousAt.tendsto.comp hp
  have heq : (⟨betaMeasure (1 / 2) (1 / 2),
      isProbabilityMeasureBeta half_pos half_pos⟩ : ProbabilityMeasure ℝ) =
      ⟨TauCeti.Probability.arcsineMeasure,
        TauCeti.Probability.isProbabilityMeasure_arcsineMeasure⟩ :=
    Subtype.ext betaHalfHalf_eq_arcsine_measure
  rw [← heq]
  exact hlim

/-- Weak convergence of `Beta(α_i, β_i)` to `Uniform(0, 1)` in `ProbabilityMeasure ℝ`
as `(α_i, β_i) → (1, 1)`. -/
theorem tendsto_betaMeasure_to_uniformMeasure {ι : Type*} {l : Filter ι} {α β : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hα_lim : Tendsto α l (𝓝 1)) (hβ_lim : Tendsto β l (𝓝 1)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun i ↦ (⟨betaMeasure (α i) (β i),
        isProbabilityMeasureBeta (hα i) (hβ i)⟩ : ProbabilityMeasure ℝ))
      l
      (𝓝 (⟨TauCeti.Probability.uniformMeasure 0 1,
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one⟩ :
          ProbabilityMeasure ℝ)) := by
  let p : ι → Ioi (0 : ℝ) × Ioi (0 : ℝ) := fun i ↦ (⟨α i, hα i⟩, ⟨β i, hβ i⟩)
  let p₀ : Ioi (0 : ℝ) × Ioi (0 : ℝ) := (⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩)
  have hp : Tendsto p l (𝓝 p₀) :=
    (tendsto_subtype_rng.mpr hα_lim).prodMk_nhds (tendsto_subtype_rng.mpr hβ_lim)
  have hlim := TauCeti.Probability.continuous_betaMeasure.continuousAt.tendsto.comp hp
  have heq : (⟨betaMeasure 1 1,
      isProbabilityMeasureBeta zero_lt_one zero_lt_one⟩ : ProbabilityMeasure ℝ) =
      ⟨TauCeti.Probability.uniformMeasure 0 1,
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one⟩ :=
    Subtype.ext betaOneOne_eq_uniformMeasure_zero_one
  rw [← heq]
  exact hlim

/-- Pointwise convergence of beta CDFs to `2 / π * arcsin (√x)` as `(α_i, β_i) → (1/2, 1/2)`. -/
theorem tendsto_cdf_betaMeasure_to_arcsineMeasure {ι : Type*} {l : Filter ι} {α β : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hα_lim : Tendsto α l (𝓝 (1 / 2))) (hβ_lim : Tendsto β l (𝓝 (1 / 2))) (x : ℝ) :
    Tendsto (fun i ↦ cdf (betaMeasure (α i) (β i)) x) l
      (𝓝 (2 / Real.pi * Real.arcsin (√x))) := by
  have hweak := tendsto_betaMeasure_to_arcsineMeasure hα hβ hα_lim hβ_lim
  have hc : ContinuousAt
      (cdf ((⟨TauCeti.Probability.arcsineMeasure,
        TauCeti.Probability.isProbabilityMeasure_arcsineMeasure⟩ : ProbabilityMeasure ℝ) :
          Measure ℝ)) x :=
    continuous_cdf_arcsineMeasure.continuousAt
  have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweak hc
  simpa only [ProbabilityMeasure.coe_mk, TauCeti.Probability.cdf_arcsineMeasure_eq] using hcdf

/-- Pointwise convergence of beta CDFs to the `Uniform(0, 1)` CDF as `(α_i, β_i) → (1, 1)`. -/
theorem tendsto_cdf_betaMeasure_to_uniformMeasure {ι : Type*} {l : Filter ι} {α β : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hα_lim : Tendsto α l (𝓝 1)) (hβ_lim : Tendsto β l (𝓝 1)) (x : ℝ) :
    Tendsto (fun i ↦ cdf (betaMeasure (α i) (β i)) x) l
      (𝓝 (cdf (TauCeti.Probability.uniformMeasure 0 1) x)) := by
  have hweak := tendsto_betaMeasure_to_uniformMeasure hα hβ hα_lim hβ_lim
  have hcont : Continuous (cdf (TauCeti.Probability.uniformMeasure 0 1)) := by
    rw [← betaOneOne_eq_uniformMeasure_zero_one]
    exact TauCeti.Probability.continuous_cdf_betaMeasure zero_lt_one zero_lt_one
  have hc : ContinuousAt
      (cdf ((⟨TauCeti.Probability.uniformMeasure 0 1,
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one⟩ : ProbabilityMeasure ℝ) :
          Measure ℝ)) x :=
    hcont.continuousAt
  have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hweak hc
  simpa only [ProbabilityMeasure.coe_mk] using hcdf

/-- Concrete midpoint evaluation `arcsinePDFReal (1 / 2) = 2 / π`. -/
theorem arcsinePDFReal_half : TauCeti.Probability.arcsinePDFReal (1 / 2) = 2 / Real.pi := by
  rw [TauCeti.Probability.arcsinePDFReal_of_mem (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)]
  have hsq : √((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  field_simp [Real.pi_ne_zero]

/-- Concrete midpoint evaluation `betaPDFReal (1 / 2) (1 / 2) (1 / 2) = 2 / π`. -/
theorem betaPDFReal_half_half_at_half :
    betaPDFReal (1 / 2) (1 / 2) (1 / 2) = 2 / Real.pi := by
  rw [betaPDFReal_half_half_eq_arcsinePDFReal, arcsinePDFReal_half]

/-- Concrete quantile evaluations of the arcsine law at `1/2`, `1/3`, and `2/3`. -/
theorem quantile_arcsineMeasure_half :
    TauCeti.Probability.arcsineMeasure.quantile (1 / 2) = 1 / 2 := by
  rw [quantile_arcsineMeasure (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1),
    show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four,
    div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Concrete quantile evaluation `arcsineMeasure.quantile (1 / 3) = 1 / 4`. -/
theorem quantile_arcsineMeasure_one_third :
    TauCeti.Probability.arcsineMeasure.quantile (1 / 3) = 1 / 4 := by
  rw [quantile_arcsineMeasure (by norm_num : (1 / 3 : ℝ) ∈ Ioo 0 1),
    show Real.pi * (1 / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  norm_num

/-- Concrete quantile evaluation `arcsineMeasure.quantile (2 / 3) = 3 / 4`. -/
theorem quantile_arcsineMeasure_two_thirds :
    TauCeti.Probability.arcsineMeasure.quantile (2 / 3) = 3 / 4 := by
  rw [quantile_arcsineMeasure (by norm_num : (2 / 3 : ℝ) ∈ Ioo 0 1),
    show Real.pi * (2 / 3) / 2 = Real.pi / 3 by ring, Real.sin_pi_div_three,
    div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Separation witness: the arcsine law is distinct from `Uniform(0, 1)`. -/
theorem arcsineMeasure_ne_uniformMeasure_zero_one :
    TauCeti.Probability.arcsineMeasure ≠ TauCeti.Probability.uniformMeasure 0 1 := by
  intro h
  have hcdf := congrArg (fun μ ↦ cdf μ (1 / 4)) h
  rw [cdf_arcsineMeasure_quarter, TauCeti.Probability.cdf_uniformMeasure zero_lt_one (1 / 4)]
    at hcdf
  norm_num at hcdf

/-- Separation witness: `Beta(1/2, 1/2)` is distinct from `Beta(1, 1)`. -/
theorem betaMeasure_half_half_ne_one_one :
    betaMeasure (1 / 2) (1 / 2) ≠ betaMeasure 1 1 := by
  rw [betaHalfHalf_eq_arcsine_measure, betaOneOne_eq_uniformMeasure_zero_one]
  exact arcsineMeasure_ne_uniformMeasure_zero_one

/-- Negative sharpness witness: the constant function `1` does not satisfy the arcsine
Pearson differential equation on `(0, 1)`. -/
theorem not_satisfiesPearsonEquation_const_one_arcsine :
    ¬ Polynomial.SatisfiesPearsonEquation (Ioo (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
      (fun x ↦ x * (1 - x)) (fun x ↦ 1 / 2 - x) := by
  intro h
  rw [Polynomial.satisfiesPearsonEquation_iff] at h
  have h1 := h (1 / 4) (by norm_num : (1 / 4 : ℝ) ∈ Ioo 0 1)
  have h2 : HasDerivAt (fun y : ℝ ↦ y * (1 - y) * 1) (1 - 2 * (1 / 4 : ℝ)) (1 / 4) := by
    have hpoly : HasDerivAt (fun y : ℝ ↦ y * (1 - y))
        (1 * (1 - (1 / 4 : ℝ)) + (1 / 4) * (0 - 1)) (1 / 4) :=
      (hasDerivAt_id (1 / 4 : ℝ)).mul
        ((hasDerivAt_const (1 / 4 : ℝ) (1 : ℝ)).sub (hasDerivAt_id _))
    have hmul : HasDerivAt (fun y : ℝ ↦ y * (1 - y) * 1)
        (1 * (1 - (1 / 4 : ℝ)) + (1 / 4) * (0 - 1)) (1 / 4) := by
      simpa only [mul_one] using hpoly
    convert hmul using 1
    ring
  have heq := h1.unique h2
  norm_num at heq

end ProbabilityTheory.BetaArcsineInterop
