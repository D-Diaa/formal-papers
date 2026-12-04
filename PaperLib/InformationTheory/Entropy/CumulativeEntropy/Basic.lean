module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.Distributions.Exponential
public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.NumberTheory.ZetaValues
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Cumulative Residual Entropy, Cumulative Entropy, and Weighted Variants

Extended-real and real-valued cumulative residual entropy (CRE), cumulative entropy (CE),
weighted cumulative residual entropy (WCRE), and weighted cumulative entropy (WCE) for measures on
`ℝ`, together with their foundational properties: nonnegativity, zero and Dirac vanishing,
half-line reduction for laws carried by `[0, ∞)`, affine scaling, reflection symmetry,
second-moment integrability and finiteness, and closed-form exponential and uniform evaluations.

## Main declarations

- `PaperLib.InformationTheory.eCumulativeResidualEntropy`,
  `PaperLib.InformationTheory.cumulativeResidualEntropy`:
  extended-real and real cumulative residual entropy of `μ : Measure ℝ`.
- `PaperLib.InformationTheory.eCumulativeEntropy`,
  `PaperLib.InformationTheory.cumulativeEntropy`:
  extended-real and real cumulative entropy of `μ : Measure ℝ`.
- `PaperLib.InformationTheory.eWeightedCumulativeResidualEntropy`,
  `PaperLib.InformationTheory.weightedCumulativeResidualEntropy`:
  extended-real and real weighted cumulative residual entropy on `(0, ∞)`.
- `PaperLib.InformationTheory.eWeightedCumulativeEntropy`,
  `PaperLib.InformationTheory.weightedCumulativeEntropy`:
  extended-real and real weighted cumulative entropy on `(0, ∞)`.
- `PaperLib.InformationTheory.negMulLog_survivalFun_nonneg`,
  `PaperLib.InformationTheory.negMulLog_cdf_nonneg`:
  pointwise nonnegativity of the CRE and CE integrands.
- `PaperLib.InformationTheory.cdf_eq_zero_of_lt_zero`,
  `PaperLib.InformationTheory.survivalFun_eq_one_of_lt_zero`,
  `PaperLib.InformationTheory.cumulativeResidualEntropy_eq_setIntegral_Ioi`,
  `PaperLib.InformationTheory.cumulativeEntropy_eq_setIntegral_Ioi`:
  half-line reductions on `[0, ∞)`.
- `PaperLib.InformationTheory.cdf_map_affine`,
  `PaperLib.InformationTheory.survivalFun_map_affine`,
  `PaperLib.InformationTheory.cumulativeResidualEntropy_map_affine`,
  `PaperLib.InformationTheory.cumulativeEntropy_map_affine`,
  `PaperLib.InformationTheory.weightedCumulativeResidualEntropy_map_const_mul`,
  `PaperLib.InformationTheory.weightedCumulativeEntropy_map_const_mul`:
  affine and scale equivariance.
- `PaperLib.InformationTheory.cumulativeResidualEntropy_eq_cumulativeEntropy_of_symmetric`:
  symmetry of CRE and CE for symmetric probability laws on `ℝ`.
- `PaperLib.InformationTheory.integrable_negMulLog_survivalFun_of_memLp_two`,
  `PaperLib.InformationTheory.integrable_negMulLog_cdf_of_memLp_two`,
  `PaperLib.InformationTheory.integrableOn_Ioi_mul_negMulLog_cdf_of_memLp_two`:
  second-moment finiteness.
- `PaperLib.InformationTheory.cumulativeResidualEntropy_expMeasure`,
  `PaperLib.InformationTheory.cumulativeEntropy_expMeasure`,
  `PaperLib.InformationTheory.cumulativeResidualEntropy_uniformMeasure`,
  `PaperLib.InformationTheory.cumulativeEntropy_uniformMeasure`,
  `PaperLib.InformationTheory.weightedCumulativeResidualEntropy_uniformMeasure_zero_one`,
  `PaperLib.InformationTheory.weightedCumulativeEntropy_uniformMeasure_zero_one`:
  closed-form laws.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Functionals, measurability, and extended-real bridges -/

section Functionals

/-- Extended-real cumulative residual entropy
`∫⁻ x, ENNReal.ofReal (-survivalFun μ x * Real.log (survivalFun μ x))`. -/
@[expose]
noncomputable def eCumulativeResidualEntropy (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (-survivalFun μ x * Real.log (survivalFun μ x))

/-- Definitional expansion of `eCumulativeResidualEntropy`. -/
theorem eCumulativeResidualEntropy_def (μ : Measure ℝ) :
    eCumulativeResidualEntropy μ =
      ∫⁻ x, ENNReal.ofReal (-survivalFun μ x * Real.log (survivalFun μ x)) := rfl

/-- Expression of `eCumulativeResidualEntropy` via `Real.negMulLog`. -/
theorem eCumulativeResidualEntropy_eq_lintegral_negMulLog (μ : Measure ℝ) :
    eCumulativeResidualEntropy μ =
      ∫⁻ x, ENNReal.ofReal (Real.negMulLog (survivalFun μ x)) := rfl

/-- Real-valued cumulative residual entropy
`∫ x, -survivalFun μ x * Real.log (survivalFun μ x)`. -/
@[expose]
noncomputable def cumulativeResidualEntropy (μ : Measure ℝ) : ℝ :=
  ∫ x, -survivalFun μ x * Real.log (survivalFun μ x)

/-- Definitional expansion of `cumulativeResidualEntropy`. -/
theorem cumulativeResidualEntropy_def (μ : Measure ℝ) :
    cumulativeResidualEntropy μ =
      ∫ x, -survivalFun μ x * Real.log (survivalFun μ x) := rfl

/-- Expression of `cumulativeResidualEntropy` via `Real.negMulLog`. -/
theorem cumulativeResidualEntropy_eq_integral_negMulLog (μ : Measure ℝ) :
    cumulativeResidualEntropy μ = ∫ x, Real.negMulLog (survivalFun μ x) := rfl

/-- Extended-real cumulative entropy
`∫⁻ x, ENNReal.ofReal (-cdf μ x * Real.log (cdf μ x))`. -/
@[expose]
noncomputable def eCumulativeEntropy (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (-cdf μ x * Real.log (cdf μ x))

/-- Definitional expansion of `eCumulativeEntropy`. -/
theorem eCumulativeEntropy_def (μ : Measure ℝ) :
    eCumulativeEntropy μ = ∫⁻ x, ENNReal.ofReal (-cdf μ x * Real.log (cdf μ x)) := rfl

/-- Expression of `eCumulativeEntropy` via `Real.negMulLog`. -/
theorem eCumulativeEntropy_eq_lintegral_negMulLog (μ : Measure ℝ) :
    eCumulativeEntropy μ = ∫⁻ x, ENNReal.ofReal (Real.negMulLog (cdf μ x)) := rfl

/-- Real-valued cumulative entropy `∫ x, -cdf μ x * Real.log (cdf μ x)`. -/
@[expose]
noncomputable def cumulativeEntropy (μ : Measure ℝ) : ℝ :=
  ∫ x, -cdf μ x * Real.log (cdf μ x)

/-- Definitional expansion of `cumulativeEntropy`. -/
theorem cumulativeEntropy_def (μ : Measure ℝ) :
    cumulativeEntropy μ = ∫ x, -cdf μ x * Real.log (cdf μ x) := rfl

/-- Expression of `cumulativeEntropy` via `Real.negMulLog`. -/
theorem cumulativeEntropy_eq_integral_negMulLog (μ : Measure ℝ) :
    cumulativeEntropy μ = ∫ x, Real.negMulLog (cdf μ x) := rfl

/-- Extended-real weighted cumulative residual entropy on `(0, ∞)`. -/
@[expose]
noncomputable def eWeightedCumulativeResidualEntropy (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * (-survivalFun μ x * Real.log (survivalFun μ x)))

/-- Definitional expansion of `eWeightedCumulativeResidualEntropy`. -/
theorem eWeightedCumulativeResidualEntropy_def (μ : Measure ℝ) :
    eWeightedCumulativeResidualEntropy μ =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * (-survivalFun μ x * Real.log (survivalFun μ x))) :=
  rfl

/-- Expression of `eWeightedCumulativeResidualEntropy` via `Real.negMulLog`. -/
theorem eWeightedCumulativeResidualEntropy_eq_lintegral_negMulLog (μ : Measure ℝ) :
    eWeightedCumulativeResidualEntropy μ =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * Real.negMulLog (survivalFun μ x)) := rfl

/-- Real-valued weighted cumulative residual entropy on `(0, ∞)`. -/
@[expose]
noncomputable def weightedCumulativeResidualEntropy (μ : Measure ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, x * (-survivalFun μ x * Real.log (survivalFun μ x))

/-- Definitional expansion of `weightedCumulativeResidualEntropy`. -/
theorem weightedCumulativeResidualEntropy_def (μ : Measure ℝ) :
    weightedCumulativeResidualEntropy μ =
      ∫ x in Set.Ioi 0, x * (-survivalFun μ x * Real.log (survivalFun μ x)) := rfl

/-- Expression of `weightedCumulativeResidualEntropy` via `Real.negMulLog`. -/
theorem weightedCumulativeResidualEntropy_eq_integral_negMulLog (μ : Measure ℝ) :
    weightedCumulativeResidualEntropy μ =
      ∫ x in Set.Ioi 0, x * Real.negMulLog (survivalFun μ x) := rfl

/-- Extended-real weighted cumulative entropy on `(0, ∞)`. -/
@[expose]
noncomputable def eWeightedCumulativeEntropy (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * (-cdf μ x * Real.log (cdf μ x)))

/-- Definitional expansion of `eWeightedCumulativeEntropy`. -/
theorem eWeightedCumulativeEntropy_def (μ : Measure ℝ) :
    eWeightedCumulativeEntropy μ =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * (-cdf μ x * Real.log (cdf μ x))) := rfl

/-- Expression of `eWeightedCumulativeEntropy` via `Real.negMulLog`. -/
theorem eWeightedCumulativeEntropy_eq_lintegral_negMulLog (μ : Measure ℝ) :
    eWeightedCumulativeEntropy μ =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * Real.negMulLog (cdf μ x)) := rfl

/-- Real-valued weighted cumulative entropy on `(0, ∞)`. -/
@[expose]
noncomputable def weightedCumulativeEntropy (μ : Measure ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, x * (-cdf μ x * Real.log (cdf μ x))

/-- Definitional expansion of `weightedCumulativeEntropy`. -/
theorem weightedCumulativeEntropy_def (μ : Measure ℝ) :
    weightedCumulativeEntropy μ =
      ∫ x in Set.Ioi 0, x * (-cdf μ x * Real.log (cdf μ x)) := rfl

/-- Expression of `weightedCumulativeEntropy` via `Real.negMulLog`. -/
theorem weightedCumulativeEntropy_eq_integral_negMulLog (μ : Measure ℝ) :
    weightedCumulativeEntropy μ = ∫ x in Set.Ioi 0, x * Real.negMulLog (cdf μ x) := rfl

/-- Borel measurability of `x ↦ -survivalFun μ x * Real.log (survivalFun μ x)`. -/
@[fun_prop]
theorem measurable_negMulLog_survivalFun (μ : Measure ℝ) :
    Measurable fun x ↦ -survivalFun μ x * Real.log (survivalFun μ x) :=
  Real.continuous_negMulLog.measurable.comp (measurable_survivalFun μ)

private lemma measurable_negMulLog_cdf (μ : Measure ℝ) :
    Measurable fun x ↦ -cdf μ x * Real.log (cdf μ x) :=
  Real.continuous_negMulLog.measurable.comp (monotone_cdf μ).measurable

/-- Pointwise nonnegativity of the cumulative residual entropy integrand. -/
theorem negMulLog_survivalFun_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ -survivalFun μ x * Real.log (survivalFun μ x) :=
  Real.negMulLog_nonneg (survivalFun_nonneg μ x) (survivalFun_le_one μ x)

/-- Pointwise nonnegativity of the cumulative entropy integrand. -/
theorem negMulLog_cdf_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ -cdf μ x * Real.log (cdf μ x) :=
  Real.negMulLog_nonneg (cdf_nonneg μ x) (cdf_le_one μ x)

/-- Cumulative residual entropy is nonnegative for every measure on `ℝ`. -/
theorem cumulativeResidualEntropy_nonneg (μ : Measure ℝ) :
    0 ≤ cumulativeResidualEntropy μ :=
  integral_nonneg (negMulLog_survivalFun_nonneg μ)

/-- Cumulative entropy is nonnegative for every measure on `ℝ`. -/
theorem cumulativeEntropy_nonneg (μ : Measure ℝ) : 0 ≤ cumulativeEntropy μ :=
  integral_nonneg (negMulLog_cdf_nonneg μ)

/-- Weighted cumulative residual entropy is nonnegative for every measure on `ℝ`. -/
theorem weightedCumulativeResidualEntropy_nonneg (μ : Measure ℝ) :
    0 ≤ weightedCumulativeResidualEntropy μ :=
  setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    mul_nonneg hx.le (negMulLog_survivalFun_nonneg μ x)

/-- Weighted cumulative entropy is nonnegative for every measure on `ℝ`. -/
theorem weightedCumulativeEntropy_nonneg (μ : Measure ℝ) :
    0 ≤ weightedCumulativeEntropy μ :=
  setIntegral_nonneg measurableSet_Ioi fun x hx ↦ mul_nonneg hx.le (negMulLog_cdf_nonneg μ x)

private lemma integrableOn_Ioi_mul_iff {u : ℝ → ℝ} (hm : Measurable u)
    (hnn : ∀ x, 0 ≤ u x) :
    IntegrableOn (fun x ↦ x * u x) (Set.Ioi 0) ↔
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * u x) ≠ ⊤ := by
  have hnn' : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun x ↦ x * u x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hx.le (hnn x)
  exact (lintegral_ofReal_ne_top_iff_integrable (measurable_id.mul hm).aestronglyMeasurable
    hnn').symm

private lemma setIntegral_Ioi_mul_eq_toReal {u : ℝ → ℝ} (hm : Measurable u)
    (hnn : ∀ x, 0 ≤ u x) :
    ∫ x in Set.Ioi 0, x * u x = (∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * u x)).toReal := by
  refine integral_eq_lintegral_of_nonneg_ae ?_ (measurable_id.mul hm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg hx.le (hnn x)

/-- Integrability of the CRE integrand equals finiteness of `eCumulativeResidualEntropy`. -/
theorem integrable_negMulLog_survivalFun_iff (μ : Measure ℝ) :
    Integrable (fun x ↦ -survivalFun μ x * Real.log (survivalFun μ x)) volume ↔
      eCumulativeResidualEntropy μ ≠ ⊤ := by
  rw [eCumulativeResidualEntropy_def, lintegral_ofReal_ne_top_iff_integrable
    (measurable_negMulLog_survivalFun μ).aestronglyMeasurable
    (ae_of_all _ (negMulLog_survivalFun_nonneg μ))]

/-- Integrability of the CE integrand equals finiteness of `eCumulativeEntropy`. -/
theorem integrable_negMulLog_cdf_iff (μ : Measure ℝ) :
    Integrable (fun x ↦ -cdf μ x * Real.log (cdf μ x)) volume ↔ eCumulativeEntropy μ ≠ ⊤ := by
  rw [eCumulativeEntropy_def, lintegral_ofReal_ne_top_iff_integrable
    (measurable_negMulLog_cdf μ).aestronglyMeasurable (ae_of_all _ (negMulLog_cdf_nonneg μ))]

/-- Integrability of the WCRE integrand on `(0, ∞)` equals finiteness of
`eWeightedCumulativeResidualEntropy`. -/
theorem integrableOn_Ioi_mul_negMulLog_survivalFun_iff (μ : Measure ℝ) :
    IntegrableOn (fun x ↦ x * (-survivalFun μ x * Real.log (survivalFun μ x))) (Set.Ioi 0) ↔
      eWeightedCumulativeResidualEntropy μ ≠ ⊤ :=
  integrableOn_Ioi_mul_iff (measurable_negMulLog_survivalFun μ) (negMulLog_survivalFun_nonneg μ)

/-- Integrability of the WCE integrand on `(0, ∞)` equals finiteness of
`eWeightedCumulativeEntropy`. -/
theorem integrableOn_Ioi_mul_negMulLog_cdf_iff (μ : Measure ℝ) :
    IntegrableOn (fun x ↦ x * (-cdf μ x * Real.log (cdf μ x))) (Set.Ioi 0) ↔
      eWeightedCumulativeEntropy μ ≠ ⊤ :=
  integrableOn_Ioi_mul_iff (measurable_negMulLog_cdf μ) (negMulLog_cdf_nonneg μ)

/-- Real CRE equals `(eCumulativeResidualEntropy μ).toReal`. -/
theorem cumulativeResidualEntropy_eq_toReal_eCumulativeResidualEntropy (μ : Measure ℝ) :
    cumulativeResidualEntropy μ = (eCumulativeResidualEntropy μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (negMulLog_survivalFun_nonneg μ))
    (measurable_negMulLog_survivalFun μ).aestronglyMeasurable

/-- Real CE equals `(eCumulativeEntropy μ).toReal`. -/
theorem cumulativeEntropy_eq_toReal_eCumulativeEntropy (μ : Measure ℝ) :
    cumulativeEntropy μ = (eCumulativeEntropy μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (negMulLog_cdf_nonneg μ))
    (measurable_negMulLog_cdf μ).aestronglyMeasurable

/-- Real WCRE equals `(eWeightedCumulativeResidualEntropy μ).toReal`. -/
theorem weightedCumulativeResidualEntropy_eq_toReal_eWeightedCumulativeResidualEntropy
    (μ : Measure ℝ) :
    weightedCumulativeResidualEntropy μ = (eWeightedCumulativeResidualEntropy μ).toReal :=
  setIntegral_Ioi_mul_eq_toReal (measurable_negMulLog_survivalFun μ)
    (negMulLog_survivalFun_nonneg μ)

/-- Real WCE equals `(eWeightedCumulativeEntropy μ).toReal`. -/
theorem weightedCumulativeEntropy_eq_toReal_eWeightedCumulativeEntropy (μ : Measure ℝ) :
    weightedCumulativeEntropy μ = (eWeightedCumulativeEntropy μ).toReal :=
  setIntegral_Ioi_mul_eq_toReal (measurable_negMulLog_cdf μ) (negMulLog_cdf_nonneg μ)

/-- Conversion from finite real CRE back to extended-real CRE. -/
theorem ofReal_cumulativeResidualEntropy {μ : Measure ℝ}
    (hfin : eCumulativeResidualEntropy μ ≠ ⊤) :
    ENNReal.ofReal (cumulativeResidualEntropy μ) = eCumulativeResidualEntropy μ := by
  rw [cumulativeResidualEntropy_eq_toReal_eCumulativeResidualEntropy, ENNReal.ofReal_toReal hfin]

/-- Conversion from finite real CE back to extended-real CE. -/
theorem ofReal_cumulativeEntropy {μ : Measure ℝ} (hfin : eCumulativeEntropy μ ≠ ⊤) :
    ENNReal.ofReal (cumulativeEntropy μ) = eCumulativeEntropy μ := by
  rw [cumulativeEntropy_eq_toReal_eCumulativeEntropy, ENNReal.ofReal_toReal hfin]

/-- Conversion from finite real WCRE back to extended-real WCRE. -/
theorem ofReal_weightedCumulativeResidualEntropy {μ : Measure ℝ}
    (hfin : eWeightedCumulativeResidualEntropy μ ≠ ⊤) :
    ENNReal.ofReal (weightedCumulativeResidualEntropy μ) =
      eWeightedCumulativeResidualEntropy μ := by
  rw [weightedCumulativeResidualEntropy_eq_toReal_eWeightedCumulativeResidualEntropy,
    ENNReal.ofReal_toReal hfin]

/-- Conversion from finite real WCE back to extended-real WCE. -/
theorem ofReal_weightedCumulativeEntropy {μ : Measure ℝ}
    (hfin : eWeightedCumulativeEntropy μ ≠ ⊤) :
    ENNReal.ofReal (weightedCumulativeEntropy μ) = eWeightedCumulativeEntropy μ := by
  rw [weightedCumulativeEntropy_eq_toReal_eWeightedCumulativeEntropy, ENNReal.ofReal_toReal hfin]

end Functionals

/-! ### Zero measure, Dirac masses, and half-line reduction -/

section VanishingAndHalfLine

private lemma negMulLog_ite_zero_one (p : Prop) [Decidable p] (a b : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    Real.negMulLog (if p then a else b) = 0 := by
  split_ifs
  · rcases ha with rfl | rfl <;> simp
  · rcases hb with rfl | rfl <;> simp

/-- Extended-real CRE of the zero measure vanishes. -/
@[simp, grind =]
theorem eCumulativeResidualEntropy_zero : eCumulativeResidualEntropy (0 : Measure ℝ) = 0 := by
  rw [eCumulativeResidualEntropy_eq_lintegral_negMulLog]
  simp [survivalFun_zero, negMulLog_ite_zero_one]

/-- Real CRE of the zero measure vanishes. -/
@[simp, grind =]
theorem cumulativeResidualEntropy_zero : cumulativeResidualEntropy (0 : Measure ℝ) = 0 := by
  simp [cumulativeResidualEntropy_eq_toReal_eCumulativeResidualEntropy]

/-- Extended-real CE of the zero measure vanishes. -/
@[simp, grind =]
theorem eCumulativeEntropy_zero : eCumulativeEntropy (0 : Measure ℝ) = 0 := by
  rw [eCumulativeEntropy_eq_lintegral_negMulLog]; simp [cdf_zero, negMulLog_ite_zero_one]

/-- Real CE of the zero measure vanishes. -/
@[simp, grind =]
theorem cumulativeEntropy_zero : cumulativeEntropy (0 : Measure ℝ) = 0 := by
  simp [cumulativeEntropy_eq_toReal_eCumulativeEntropy]

/-- Extended-real WCRE of the zero measure vanishes. -/
@[simp, grind =]
theorem eWeightedCumulativeResidualEntropy_zero :
    eWeightedCumulativeResidualEntropy (0 : Measure ℝ) = 0 := by
  rw [eWeightedCumulativeResidualEntropy_eq_lintegral_negMulLog]
  simp [survivalFun_zero, negMulLog_ite_zero_one]

/-- Real WCRE of the zero measure vanishes. -/
@[simp, grind =]
theorem weightedCumulativeResidualEntropy_zero :
    weightedCumulativeResidualEntropy (0 : Measure ℝ) = 0 := by
  simp [weightedCumulativeResidualEntropy_eq_toReal_eWeightedCumulativeResidualEntropy]

/-- Extended-real WCE of the zero measure vanishes. -/
@[simp, grind =]
theorem eWeightedCumulativeEntropy_zero : eWeightedCumulativeEntropy (0 : Measure ℝ) = 0 := by
  rw [eWeightedCumulativeEntropy_eq_lintegral_negMulLog]; simp [cdf_zero, negMulLog_ite_zero_one]

/-- Real WCE of the zero measure vanishes. -/
@[simp, grind =]
theorem weightedCumulativeEntropy_zero : weightedCumulativeEntropy (0 : Measure ℝ) = 0 := by
  simp [weightedCumulativeEntropy_eq_toReal_eWeightedCumulativeEntropy]

/-- Extended-real CRE of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem eCumulativeResidualEntropy_dirac (a : ℝ) :
    eCumulativeResidualEntropy (Measure.dirac a) = 0 := by
  rw [eCumulativeResidualEntropy_eq_lintegral_negMulLog]
  simp [survivalFun_dirac, negMulLog_ite_zero_one]

/-- Real CRE of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem cumulativeResidualEntropy_dirac (a : ℝ) :
    cumulativeResidualEntropy (Measure.dirac a) = 0 := by
  simp [cumulativeResidualEntropy_eq_toReal_eCumulativeResidualEntropy]

/-- Extended-real CE of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem eCumulativeEntropy_dirac (a : ℝ) : eCumulativeEntropy (Measure.dirac a) = 0 := by
  rw [eCumulativeEntropy_eq_lintegral_negMulLog]
  simp [TauCeti.Probability.cdf_dirac, negMulLog_ite_zero_one]

/-- Real CE of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem cumulativeEntropy_dirac (a : ℝ) : cumulativeEntropy (Measure.dirac a) = 0 := by
  simp [cumulativeEntropy_eq_toReal_eCumulativeEntropy]

/-- Extended-real WCRE of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem eWeightedCumulativeResidualEntropy_dirac (a : ℝ) :
    eWeightedCumulativeResidualEntropy (Measure.dirac a) = 0 := by
  rw [eWeightedCumulativeResidualEntropy_eq_lintegral_negMulLog]
  simp [survivalFun_dirac, negMulLog_ite_zero_one]

/-- Real WCRE of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem weightedCumulativeResidualEntropy_dirac (a : ℝ) :
    weightedCumulativeResidualEntropy (Measure.dirac a) = 0 := by
  simp [weightedCumulativeResidualEntropy_eq_toReal_eWeightedCumulativeResidualEntropy]

/-- Extended-real WCE of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem eWeightedCumulativeEntropy_dirac (a : ℝ) :
    eWeightedCumulativeEntropy (Measure.dirac a) = 0 := by
  rw [eWeightedCumulativeEntropy_eq_lintegral_negMulLog]
  simp [TauCeti.Probability.cdf_dirac, negMulLog_ite_zero_one]

/-- Real WCE of a Dirac point mass vanishes. -/
@[simp, grind =]
theorem weightedCumulativeEntropy_dirac (a : ℝ) :
    weightedCumulativeEntropy (Measure.dirac a) = 0 := by
  simp [weightedCumulativeEntropy_eq_toReal_eWeightedCumulativeEntropy]

/-- For a probability law carried by `[0, ∞)`, `cdf μ x = 0` for all `x < 0`. -/
theorem cdf_eq_zero_of_lt_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {x : ℝ} (hx : x < 0) : cdf μ x = 0 :=
  Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero μ h0 hx

/-- For a probability law carried by `[0, ∞)`, `survivalFun μ x = 1` for all `x < 0`. -/
theorem survivalFun_eq_one_of_lt_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {x : ℝ} (hx : x < 0) : survivalFun μ x = 1 := by
  rw [survivalFun_def, cdf_eq_zero_of_lt_zero h0 hx, sub_zero]

private lemma ae_ne_volume (c : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ c := by simp [ae_iff]

private lemma lintegral_eq_setLIntegral_Ioi_of_lt_zero {f : ℝ → ℝ≥0∞}
    (hf : ∀ x < 0, f x = 0) : ∫⁻ x, f x = ∫⁻ x in Set.Ioi 0, f x := by
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_volume 0] with x hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Set.indicator_of_notMem hlt.not_gt, hf x hlt]
  · exact absurd rfl hx
  · rw [Set.indicator_of_mem hgt]

private lemma integral_eq_setIntegral_Ioi_of_lt_zero {f : ℝ → ℝ}
    (hf : ∀ x < 0, f x = 0) : ∫ x, f x = ∫ x in Set.Ioi 0, f x := by
  rw [← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_volume 0] with x hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Set.indicator_of_notMem hlt.not_gt, hf x hlt]
  · exact absurd rfl hx
  · rw [Set.indicator_of_mem hgt]

/-- Half-line reduction of extended-real CRE over `(0, ∞)` for laws carried by `[0, ∞)`. -/
theorem eCumulativeResidualEntropy_eq_setLIntegral_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    eCumulativeResidualEntropy μ =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (-survivalFun μ x * Real.log (survivalFun μ x)) :=
  lintegral_eq_setLIntegral_Ioi_of_lt_zero fun x hx ↦ by simp [survivalFun_eq_one_of_lt_zero h0 hx]

/-- Half-line reduction of extended-real CRE over `[0, ∞)` for laws carried by `[0, ∞)`. -/
theorem eCumulativeResidualEntropy_eq_setLIntegral_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    eCumulativeResidualEntropy μ =
      ∫⁻ x in Set.Ici 0, ENNReal.ofReal (-survivalFun μ x * Real.log (survivalFun μ x)) :=
  (eCumulativeResidualEntropy_eq_setLIntegral_Ioi h0).trans (setLIntegral_congr Ioi_ae_eq_Ici)

/-- Half-line reduction of real CRE over `(0, ∞)` for laws carried by `[0, ∞)`. -/
theorem cumulativeResidualEntropy_eq_setIntegral_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    cumulativeResidualEntropy μ =
      ∫ x in Set.Ioi 0, -survivalFun μ x * Real.log (survivalFun μ x) :=
  integral_eq_setIntegral_Ioi_of_lt_zero fun x hx ↦ by simp [survivalFun_eq_one_of_lt_zero h0 hx]

/-- Half-line reduction of real CRE over `[0, ∞)` for laws carried by `[0, ∞)`. -/
theorem cumulativeResidualEntropy_eq_setIntegral_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    cumulativeResidualEntropy μ =
      ∫ x in Set.Ici 0, -survivalFun μ x * Real.log (survivalFun μ x) :=
  (cumulativeResidualEntropy_eq_setIntegral_Ioi h0).trans (setIntegral_congr_set Ioi_ae_eq_Ici)

/-- Half-line reduction of extended-real CE over `(0, ∞)` for laws carried by `[0, ∞)`. -/
theorem eCumulativeEntropy_eq_setLIntegral_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    eCumulativeEntropy μ = ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (-cdf μ x * Real.log (cdf μ x)) :=
  lintegral_eq_setLIntegral_Ioi_of_lt_zero fun x hx ↦ by simp [cdf_eq_zero_of_lt_zero h0 hx]

/-- Half-line reduction of extended-real CE over `[0, ∞)` for laws carried by `[0, ∞)`. -/
theorem eCumulativeEntropy_eq_setLIntegral_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    eCumulativeEntropy μ = ∫⁻ x in Set.Ici 0, ENNReal.ofReal (-cdf μ x * Real.log (cdf μ x)) :=
  (eCumulativeEntropy_eq_setLIntegral_Ioi h0).trans (setLIntegral_congr Ioi_ae_eq_Ici)

/-- Half-line reduction of real CE over `(0, ∞)` for laws carried by `[0, ∞)`. -/
theorem cumulativeEntropy_eq_setIntegral_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    cumulativeEntropy μ = ∫ x in Set.Ioi 0, -cdf μ x * Real.log (cdf μ x) :=
  integral_eq_setIntegral_Ioi_of_lt_zero fun x hx ↦ by simp [cdf_eq_zero_of_lt_zero h0 hx]

/-- Half-line reduction of real CE over `[0, ∞)` for laws carried by `[0, ∞)`. -/
theorem cumulativeEntropy_eq_setIntegral_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) :
    cumulativeEntropy μ = ∫ x in Set.Ici 0, -cdf μ x * Real.log (cdf μ x) :=
  (cumulativeEntropy_eq_setIntegral_Ioi h0).trans (setIntegral_congr_set Ioi_ae_eq_Ici)

end VanishingAndHalfLine

/-! ### Affine scaling and reflection symmetry -/

section AffineAndSymmetry

/-- CDF of a positive-slope affine pushforward `x ↦ a * x + b`. -/
theorem cdf_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a)
    (b y : ℝ) : cdf (μ.map fun x ↦ a * x + b) y = cdf μ ((y - b) / a) := by
  simpa only [add_comm] using TauCeti.Probability.cdf_map_affine_of_pos (μ := μ) (a := b) ha y

/-- Survival function of a positive-slope affine pushforward `x ↦ a * x + b`. -/
theorem survivalFun_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a)
    (b y : ℝ) : survivalFun (μ.map fun x ↦ a * x + b) y = survivalFun μ ((y - b) / a) := by
  rw [survivalFun_def, survivalFun_def, cdf_map_affine μ ha b y]

private lemma lintegral_comp_sub_div_of_pos (g : ℝ → ℝ≥0∞) (hg : Measurable g)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫⁻ y, g ((y - b) / a) = ENNReal.ofReal a * ∫⁻ x, g x := by
  have hφ : Measurable fun y : ℝ ↦ (y - b) / a := by fun_prop
  have hcomp : (fun y : ℝ ↦ (y - b) / a) = fun y ↦ a⁻¹ * y + (-b / a) := by ext y; ring
  have hmap : volume.map (fun y : ℝ ↦ (y - b) / a) = ENNReal.ofReal a • volume := by
    rw [hcomp, TauCeti.map_volume_mul_add (inv_ne_zero ha.ne') (-b / a), inv_inv, abs_of_pos ha]
  rw [← lintegral_map hg hφ, hmap, lintegral_smul_measure, smul_eq_mul]

/-- Positive-slope affine scaling of extended-real CRE: `eCRE (T_{a,b#} μ) = a * eCRE μ`. -/
theorem eCumulativeResidualEntropy_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    eCumulativeResidualEntropy (μ.map fun x ↦ a * x + b) =
      ENNReal.ofReal a * eCumulativeResidualEntropy μ := by
  simp_rw [eCumulativeResidualEntropy_def, survivalFun_map_affine μ ha b]
  exact lintegral_comp_sub_div_of_pos
    (fun x ↦ ENNReal.ofReal (-survivalFun μ x * Real.log (survivalFun μ x)))
    (ENNReal.measurable_ofReal.comp (measurable_negMulLog_survivalFun μ)) ha b

/-- Positive-slope affine scaling of real CRE: `CRE (T_{a,b#} μ) = a * CRE μ`. -/
theorem cumulativeResidualEntropy_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cumulativeResidualEntropy (μ.map fun x ↦ a * x + b) = a * cumulativeResidualEntropy μ := by
  rw [cumulativeResidualEntropy_eq_toReal_eCumulativeResidualEntropy,
    eCumulativeResidualEntropy_map_affine μ ha b, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    ← cumulativeResidualEntropy_eq_toReal_eCumulativeResidualEntropy]

/-- Positive-slope affine scaling of extended-real CE: `eCE (T_{a,b#} μ) = a * eCE μ`. -/
theorem eCumulativeEntropy_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    eCumulativeEntropy (μ.map fun x ↦ a * x + b) = ENNReal.ofReal a * eCumulativeEntropy μ := by
  simp_rw [eCumulativeEntropy_def, cdf_map_affine μ ha b]
  exact lintegral_comp_sub_div_of_pos
    (fun x ↦ ENNReal.ofReal (-cdf μ x * Real.log (cdf μ x)))
    (ENNReal.measurable_ofReal.comp (measurable_negMulLog_cdf μ)) ha b

/-- Positive-slope affine scaling of real CE: `CE (T_{a,b#} μ) = a * CE μ`. -/
theorem cumulativeEntropy_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cumulativeEntropy (μ.map fun x ↦ a * x + b) = a * cumulativeEntropy μ := by
  rw [cumulativeEntropy_eq_toReal_eCumulativeEntropy, eCumulativeEntropy_map_affine μ ha b,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le,
    ← cumulativeEntropy_eq_toReal_eCumulativeEntropy]

/-- Translation invariance of extended-real CRE. -/
theorem eCumulativeResidualEntropy_map_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : ℝ) :
    eCumulativeResidualEntropy (μ.map fun x ↦ x + b) = eCumulativeResidualEntropy μ := by
  simpa using eCumulativeResidualEntropy_map_affine μ one_pos b

/-- Translation invariance of real CRE. -/
theorem cumulativeResidualEntropy_map_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (b : ℝ) :
    cumulativeResidualEntropy (μ.map fun x ↦ x + b) = cumulativeResidualEntropy μ := by
  simpa using cumulativeResidualEntropy_map_affine μ one_pos b

/-- Translation invariance of extended-real CE. -/
theorem eCumulativeEntropy_map_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    eCumulativeEntropy (μ.map fun x ↦ x + b) = eCumulativeEntropy μ := by
  simpa using eCumulativeEntropy_map_affine μ one_pos b

/-- Translation invariance of real CE. -/
theorem cumulativeEntropy_map_add_const (μ : Measure ℝ) [IsProbabilityMeasure μ] (b : ℝ) :
    cumulativeEntropy (μ.map fun x ↦ x + b) = cumulativeEntropy μ := by
  simpa using cumulativeEntropy_map_affine μ one_pos b

/-- Positive scale homogeneity of extended-real CRE. -/
theorem eCumulativeResidualEntropy_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    eCumulativeResidualEntropy (μ.map fun x ↦ a * x) =
      ENNReal.ofReal a * eCumulativeResidualEntropy μ := by
  simpa using eCumulativeResidualEntropy_map_affine μ ha 0

/-- Positive scale homogeneity of real CRE. -/
theorem cumulativeResidualEntropy_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    cumulativeResidualEntropy (μ.map fun x ↦ a * x) = a * cumulativeResidualEntropy μ := by
  simpa using cumulativeResidualEntropy_map_affine μ ha 0

/-- Positive scale homogeneity of extended-real CE. -/
theorem eCumulativeEntropy_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    eCumulativeEntropy (μ.map fun x ↦ a * x) = ENNReal.ofReal a * eCumulativeEntropy μ := by
  simpa using eCumulativeEntropy_map_affine μ ha 0

/-- Positive scale homogeneity of real CE. -/
theorem cumulativeEntropy_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) :
    cumulativeEntropy (μ.map fun x ↦ a * x) = a * cumulativeEntropy μ := by
  simpa using cumulativeEntropy_map_affine μ ha 0

private lemma setLIntegral_Ioi_mul_map_affine (u u' : ℝ → ℝ) (hm : Measurable u)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hb0 : b = 0 ∨ ∀ x < 0, u x = 0)
    (hmap : ∀ y, u' y = u ((y - b) / a)) :
    ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (y * u' y) =
      ENNReal.ofReal (a ^ 2) * (∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * u x)) +
        ENNReal.ofReal (a * b) * (∫⁻ x in Set.Ioi 0, ENNReal.ofReal (u x)) := by
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (u x)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp hm
  have hgm : Measurable fun x : ℝ ↦ ENNReal.ofReal x * g x := ENNReal.measurable_ofReal.mul hg
  have h1m : Measurable fun x : ℝ ↦ ENNReal.ofReal a * (ENNReal.ofReal x * g x) :=
    measurable_const.mul hgm
  let F : ℝ → ℝ≥0∞ := (Set.Ioi 0).indicator fun x ↦ ENNReal.ofReal (a * x + b) * g x
  have hFm : Measurable F :=
    ((ENNReal.measurable_ofReal.comp ((measurable_const_mul a).add_const b)).mul
      hg).indicator measurableSet_Ioi
  have hae : (Set.Ioi 0).indicator (fun y ↦ ENNReal.ofReal y * g ((y - b) / a)) =ᵐ[volume]
      fun y ↦ F ((y - b) / a) := by
    filter_upwards [ae_ne_volume b] with y hyne
    rcases lt_trichotomy y b with hlt | rfl | hgt
    · have hya : ¬ (0 < (y - b) / a) :=
        not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) ha.le)
      have hF0 : F ((y - b) / a) = 0 := Set.indicator_of_notMem hya _
      rw [hF0]
      by_cases hy0 : 0 < y
      · have hne0 : b ≠ 0 := by linarith
        have hu0 : ∀ x < 0, u x = 0 := hb0.resolve_left hne0
        rw [Set.indicator_of_mem hy0,
          show g ((y - b) / a) = 0 by simp [g, hu0 _ (div_neg_of_neg_of_pos (sub_neg.mpr hlt) ha)],
          mul_zero]
      · rw [Set.indicator_of_notMem hy0]
    · exact absurd rfl hyne
    · have hy0 : 0 < y := hb.trans_lt hgt
      have hya : 0 < (y - b) / a := div_pos (sub_pos.mpr hgt) ha
      dsimp only [F]
      rw [Set.indicator_of_mem hy0, Set.indicator_of_mem hya,
        mul_div_cancel₀ _ ha.ne', sub_add_cancel]
  have heq1 : ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (y * u' y) =
      ∫⁻ y in Set.Ioi 0, ENNReal.ofReal y * g ((y - b) / a) :=
    setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ by
      rw [hmap y, ENNReal.ofReal_mul hy.le]
  have heq2 : ∫⁻ x in Set.Ioi 0, ENNReal.ofReal x * g x =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (x * u x) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ (ENNReal.ofReal_mul hx.le).symm
  have hsplit : ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (a * x + b) * g x =
      ∫⁻ x in Set.Ioi 0,
        (ENNReal.ofReal a * (ENNReal.ofReal x * g x) + ENNReal.ofReal b * g x) :=
    setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [ENNReal.ofReal_add (mul_nonneg ha.le hx.le) hb, ENNReal.ofReal_mul ha.le, add_mul,
        mul_assoc]
  rw [heq1, ← lintegral_indicator measurableSet_Ioi, lintegral_congr_ae hae,
    lintegral_comp_sub_div_of_pos F hFm ha b]
  dsimp only [F]
  rw [lintegral_indicator measurableSet_Ioi, hsplit,
    lintegral_add_left h1m (fun x ↦ ENNReal.ofReal b * g x),
    lintegral_const_mul (ENNReal.ofReal a) hgm, lintegral_const_mul (ENNReal.ofReal b) hg,
    mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul ha.le,
    ← sq, heq2]

/-- Positive scale homogeneity of extended-real WCRE (`a ^ 2` factor). -/
theorem eWeightedCumulativeResidualEntropy_map_const_mul (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) :
    eWeightedCumulativeResidualEntropy (μ.map fun x ↦ a * x) =
      ENNReal.ofReal (a ^ 2) * eWeightedCumulativeResidualEntropy μ := by
  have h := setLIntegral_Ioi_mul_map_affine
    (fun x ↦ -survivalFun μ x * Real.log (survivalFun μ x))
    (fun y ↦ -survivalFun (μ.map fun x ↦ a * x) y * Real.log (survivalFun (μ.map fun x ↦ a * x) y))
    (measurable_negMulLog_survivalFun μ) ha le_rfl (Or.inl rfl) fun y ↦ by
      have hS : survivalFun (μ.map fun x ↦ a * x) y = survivalFun μ ((y - 0) / a) := by
        simpa using survivalFun_map_affine μ ha 0 y
      rw [hS]
  rw [eWeightedCumulativeResidualEntropy_def, eWeightedCumulativeResidualEntropy_def]
  simpa only [mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero] using h

/-- Positive scale homogeneity of real WCRE (`a ^ 2` factor). -/
theorem weightedCumulativeResidualEntropy_map_const_mul (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) :
    weightedCumulativeResidualEntropy (μ.map fun x ↦ a * x) =
      a ^ 2 * weightedCumulativeResidualEntropy μ := by
  rw [weightedCumulativeResidualEntropy_eq_toReal_eWeightedCumulativeResidualEntropy,
    eWeightedCumulativeResidualEntropy_map_const_mul μ ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg a),
    ← weightedCumulativeResidualEntropy_eq_toReal_eWeightedCumulativeResidualEntropy]

/-- Positive scale homogeneity of extended-real WCE (`a ^ 2` factor). -/
theorem eWeightedCumulativeEntropy_map_const_mul (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) :
    eWeightedCumulativeEntropy (μ.map fun x ↦ a * x) =
      ENNReal.ofReal (a ^ 2) * eWeightedCumulativeEntropy μ := by
  have h := setLIntegral_Ioi_mul_map_affine
    (fun x ↦ -cdf μ x * Real.log (cdf μ x))
    (fun y ↦ -cdf (μ.map fun x ↦ a * x) y * Real.log (cdf (μ.map fun x ↦ a * x) y))
    (measurable_negMulLog_cdf μ) ha le_rfl (Or.inl rfl) fun y ↦ by
      have hF : cdf (μ.map fun x ↦ a * x) y = cdf μ ((y - 0) / a) := by
        simpa using cdf_map_affine μ ha 0 y
      rw [hF]
  rw [eWeightedCumulativeEntropy_def, eWeightedCumulativeEntropy_def]
  simpa only [mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero] using h

/-- Positive scale homogeneity of real WCE (`a ^ 2` factor). -/
theorem weightedCumulativeEntropy_map_const_mul (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) :
    weightedCumulativeEntropy (μ.map fun x ↦ a * x) =
      a ^ 2 * weightedCumulativeEntropy μ := by
  rw [weightedCumulativeEntropy_eq_toReal_eWeightedCumulativeEntropy,
    eWeightedCumulativeEntropy_map_const_mul μ ha, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg a),
    ← weightedCumulativeEntropy_eq_toReal_eWeightedCumulativeEntropy]

/-- Affine scaling of extended-real WCRE for `[0, ∞)`-supported laws shifted by `b ≥ 0`. -/
theorem eWeightedCumulativeResidualEntropy_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    eWeightedCumulativeResidualEntropy (μ.map fun x ↦ a * x + b) =
      ENNReal.ofReal (a ^ 2) * eWeightedCumulativeResidualEntropy μ +
        ENNReal.ofReal (a * b) * eCumulativeResidualEntropy μ := by
  rw [eWeightedCumulativeResidualEntropy_def, eWeightedCumulativeResidualEntropy_def,
    eCumulativeResidualEntropy_eq_setLIntegral_Ioi h0]
  exact setLIntegral_Ioi_mul_map_affine
    (fun x ↦ -survivalFun μ x * Real.log (survivalFun μ x))
    (fun y ↦ -survivalFun (μ.map fun x ↦ a * x + b) y *
      Real.log (survivalFun (μ.map fun x ↦ a * x + b) y))
    (measurable_negMulLog_survivalFun μ) ha hb
    (Or.inr fun x hx ↦ by simp [survivalFun_eq_one_of_lt_zero h0 hx])
    (fun y ↦ by rw [survivalFun_map_affine μ ha b y])

private lemma toReal_add_ofReal_sq_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    (ENNReal.ofReal (a ^ 2) * x + ENNReal.ofReal (a * b) * y).toReal =
      a ^ 2 * x.toReal + a * b * y.toReal := by
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg a),
    ENNReal.toReal_ofReal (mul_nonneg ha hb)]

/-- Affine scaling of real WCRE for `[0, ∞)`-supported laws shifted by `b ≥ 0`. -/
theorem weightedCumulativeResidualEntropy_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hw : eWeightedCumulativeResidualEntropy μ ≠ ⊤) (hc : eCumulativeResidualEntropy μ ≠ ⊤) :
    weightedCumulativeResidualEntropy (μ.map fun x ↦ a * x + b) =
      a ^ 2 * weightedCumulativeResidualEntropy μ + a * b * cumulativeResidualEntropy μ := by
  rw [weightedCumulativeResidualEntropy_eq_toReal_eWeightedCumulativeResidualEntropy,
    eWeightedCumulativeResidualEntropy_map_affine μ h0 ha hb,
    toReal_add_ofReal_sq_mul ha.le hb hw hc,
    ← weightedCumulativeResidualEntropy_eq_toReal_eWeightedCumulativeResidualEntropy,
    ← cumulativeResidualEntropy_eq_toReal_eCumulativeResidualEntropy]

/-- Affine scaling of extended-real WCE for `[0, ∞)`-supported laws shifted by `b ≥ 0`. -/
theorem eWeightedCumulativeEntropy_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    eWeightedCumulativeEntropy (μ.map fun x ↦ a * x + b) =
      ENNReal.ofReal (a ^ 2) * eWeightedCumulativeEntropy μ +
        ENNReal.ofReal (a * b) * eCumulativeEntropy μ := by
  rw [eWeightedCumulativeEntropy_def, eWeightedCumulativeEntropy_def,
    eCumulativeEntropy_eq_setLIntegral_Ioi h0]
  exact setLIntegral_Ioi_mul_map_affine
    (fun x ↦ -cdf μ x * Real.log (cdf μ x))
    (fun y ↦ -cdf (μ.map fun x ↦ a * x + b) y * Real.log (cdf (μ.map fun x ↦ a * x + b) y))
    (measurable_negMulLog_cdf μ) ha hb
    (Or.inr fun x hx ↦ by simp [cdf_eq_zero_of_lt_zero h0 hx])
    (fun y ↦ by rw [cdf_map_affine μ ha b y])

/-- Affine scaling of real WCE for `[0, ∞)`-supported laws shifted by `b ≥ 0`. -/
theorem weightedCumulativeEntropy_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hw : eWeightedCumulativeEntropy μ ≠ ⊤) (hc : eCumulativeEntropy μ ≠ ⊤) :
    weightedCumulativeEntropy (μ.map fun x ↦ a * x + b) =
      a ^ 2 * weightedCumulativeEntropy μ + a * b * cumulativeEntropy μ := by
  rw [weightedCumulativeEntropy_eq_toReal_eWeightedCumulativeEntropy,
    eWeightedCumulativeEntropy_map_affine μ h0 ha hb, toReal_add_ofReal_sq_mul ha.le hb hw hc,
    ← weightedCumulativeEntropy_eq_toReal_eWeightedCumulativeEntropy,
    ← cumulativeEntropy_eq_toReal_eCumulativeEntropy]

/-- Almost-everywhere symmetry relation `cdf μ (2 * m - x) = survivalFun μ x` for a probability
law symmetric about `m`. -/
theorem cdf_sub_eq_survivalFun_ae_of_symmetric {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℝ}
    (hsym : (μ.map fun x ↦ x - m).IsNegInvariant) :
    ∀ᵐ x ∂volume, cdf μ (2 * m - x) = survivalFun μ x := by
  set ν := μ.map fun x ↦ x - m
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hcdf_shift (z : ℝ) : cdf ν z = cdf μ (z + m) := by
    have hpre : (fun x : ℝ ↦ x - m) ⁻¹' Set.Iic z = Set.Iic (z + m) := by ext x; simp
    rw [Measure.cdf_map μ _ (by fun_prop), hpre, cdf_eq_real]
  have hcont : ∀ᵐ x ∂volume, ContinuousAt (cdf ν) (m - x) := by
    have hcount : {x : ℝ | ¬ ContinuousAt (cdf ν) (m - x)}.Countable :=
      (monotone_cdf ν).countable_not_continuousAt.preimage (Equiv.subLeft m).injective
    exact ae_iff.mpr (hcount.measure_zero volume)
  filter_upwards [hcont] with x hx
  have hsing : ν {m - x} = 0 := (Measure.continuousAt_cdf_iff ν (m - x)).mp hx
  have hneg : cdf ν (-(x - m)) = ν.real (Set.Iio (-(x - m))) := by
    rw [cdf_eq_real, neg_sub, measureReal_congr (Iio_ae_eq_Iic' hsing).symm]
  have hsym_eq : ν.real (Set.Iio (-(x - m))) = survivalFun ν (x - m) := by
    rw [Measure.measureReal_Iio_neg ν (x - m), survivalFun_def]
  rw [← sub_add_cancel (2 * m - x) m, ← hcdf_shift, show 2 * m - x - m = -(x - m) by ring,
    hneg, hsym_eq, survivalFun_def, survivalFun_def, hcdf_shift, sub_add_cancel]

/-- Extended-real CRE and CE coincide for any probability law symmetric about `m`. -/
theorem eCumulativeResidualEntropy_eq_eCumulativeEntropy_of_symmetric {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {m : ℝ} (hsym : (μ.map fun x ↦ x - m).IsNegInvariant) :
    eCumulativeResidualEntropy μ = eCumulativeEntropy μ := by
  rw [eCumulativeEntropy_def,
    ← lintegral_sub_left_eq_self
      (fun y ↦ ENNReal.ofReal (-cdf μ y * Real.log (cdf μ y))) (2 * m),
    eCumulativeResidualEntropy_def]
  refine lintegral_congr_ae ?_
  filter_upwards [cdf_sub_eq_survivalFun_ae_of_symmetric hsym] with x hx
  rw [hx]

/-- Real CRE and CE coincide for any probability law symmetric about `m`. -/
theorem cumulativeResidualEntropy_eq_cumulativeEntropy_of_symmetric {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {m : ℝ} (hsym : (μ.map fun x ↦ x - m).IsNegInvariant) :
    cumulativeResidualEntropy μ = cumulativeEntropy μ := by
  rw [cumulativeResidualEntropy_eq_toReal_eCumulativeResidualEntropy,
    eCumulativeResidualEntropy_eq_eCumulativeEntropy_of_symmetric hsym,
    ← cumulativeEntropy_eq_toReal_eCumulativeEntropy]

/-- Extended-real CRE and CE coincide for negation-invariant probability laws (`m = 0`). -/
theorem eCumulativeResidualEntropy_eq_eCumulativeEntropy_of_isNegInvariant (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] :
    eCumulativeResidualEntropy μ = eCumulativeEntropy μ :=
  eCumulativeResidualEntropy_eq_eCumulativeEntropy_of_symmetric (m := 0) (by simpa)

/-- Real CRE and CE coincide for negation-invariant probability laws (`m = 0`). -/
theorem cumulativeResidualEntropy_eq_cumulativeEntropy_of_isNegInvariant (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [μ.IsNegInvariant] :
    cumulativeResidualEntropy μ = cumulativeEntropy μ :=
  cumulativeResidualEntropy_eq_cumulativeEntropy_of_symmetric (m := 0) (by simpa)

end AffineAndSymmetry

/-! ### Second-moment integrability and finiteness -/

section SecondMoment

/-- Uniform bound `-t * Real.log t ≤ Real.exp (-1)` for all `t ≥ 0`. -/
theorem negMulLog_le_exp_neg_one {t : ℝ} (ht : 0 ≤ t) : -t * Real.log t ≤ Real.exp (-1) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simpa using (Real.exp_pos (-1)).le
  · have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hpos)
    rw [Real.log_div (Real.exp_pos (-1)).ne' hpos.ne', Real.log_exp] at hlog
    have hmul : -Real.log t ≤ Real.exp (-1) / t := by linarith
    calc -t * Real.log t = t * (-Real.log t) := by ring
      _ ≤ t * (Real.exp (-1) / t) := mul_le_mul_of_nonneg_left hmul ht
      _ = Real.exp (-1) := mul_div_cancel₀ _ hpos.ne'

/-- Power-decay envelope `-u * Real.log u ≤ 3 * Real.exp (-1) * u ^ (2 / 3 : ℝ)` for `u ≥ 0`. -/
theorem negMulLog_le_three_div_exp_mul_rpow {u : ℝ} (hu : 0 ≤ u) :
    -u * Real.log u ≤ 3 * Real.exp (-1) * u ^ (2 / 3 : ℝ) := by
  rcases hu.eq_or_lt with rfl | hpos
  · simp
  · have h13 : 0 ≤ u ^ (1 / 3 : ℝ) := Real.rpow_nonneg hu _
    have hbound := negMulLog_le_exp_neg_one h13
    rw [Real.log_rpow hpos] at hbound
    have hsplit : u ^ (2 / 3 : ℝ) * u ^ (1 / 3 : ℝ) = u := by
      rw [← Real.rpow_add hpos]; norm_num
    have hmul_eq : -u * Real.log u =
        3 * u ^ (2 / 3 : ℝ) * (-(u ^ (1 / 3 : ℝ)) * (1 / 3 * Real.log u)) := by
      nth_rw 1 [← hsplit]; ring
    calc -u * Real.log u
        = 3 * u ^ (2 / 3 : ℝ) * (-(u ^ (1 / 3 : ℝ)) * (1 / 3 * Real.log u)) := hmul_eq
      _ ≤ 3 * u ^ (2 / 3 : ℝ) * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 3 * Real.exp (-1) * u ^ (2 / 3 : ℝ) := by ring

private lemma measureReal_le_integral_sq_div {μ : Measure ℝ} (h2 : MemLp id 2 μ) {s : Set ℝ}
    {x : ℝ} (hx : x ≠ 0) (hs : ∀ y ∈ s, x ^ 2 ≤ y ^ 2) :
    μ.real s ≤ (∫ y, y ^ 2 ∂μ) / x ^ 2 := by
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) μ := h2.integrable_sq
  have hmeas : Measurable fun y : ℝ ↦ ENNReal.ofReal (y ^ 2) := by fun_prop
  have hsub : s ⊆ {y : ℝ | ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal (y ^ 2)} := fun y hy ↦
    ENNReal.ofReal_le_ofReal (hs y hy)
  have hmk : ENNReal.ofReal (x ^ 2) * μ s ≤ ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral hmeas (ENNReal.ofReal (x ^ 2)))
  have htop : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hsq.aestronglyMeasurable
      (ae_of_all _ fun y ↦ sq_nonneg y)).mpr hsq
  have hreal : x ^ 2 * μ.real s ≤ ∫ y, y ^ 2 ∂μ := by
    have hle := ENNReal.toReal_mono htop hmk
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg x), ← measureReal_def,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ sq_nonneg y)
        hsq.aestronglyMeasurable] at hle
  exact (le_div_iff₀' (sq_pos_of_ne_zero hx)).mpr hreal

/-- Markov's upper-tail inequality for `MemLp id 2 μ`: `survivalFun μ x ≤ (∫ y, y ^ 2 ∂μ) / x ^ 2`
for `0 < x`. -/
theorem survivalFun_le_integral_sq_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) {x : ℝ} (hx : 0 < x) :
    survivalFun μ x ≤ (∫ y, y ^ 2 ∂μ) / x ^ 2 := by
  rw [survivalFun_eq_measureReal_Ioi]
  exact measureReal_le_integral_sq_div h2 hx.ne' fun y (hy : x < y) ↦
    sq_le_sq' (by linarith) hy.le

/-- Markov's lower-tail inequality for `MemLp id 2 μ`: `cdf μ x ≤ (∫ y, y ^ 2 ∂μ) / x ^ 2`
for `x < 0`. -/
theorem cdf_le_integral_sq_div {μ : Measure ℝ} [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ)
    {x : ℝ} (hx : x < 0) : cdf μ x ≤ (∫ y, y ^ 2 ∂μ) / x ^ 2 := by
  rw [cdf_eq_real]
  exact measureReal_le_integral_sq_div h2 hx.ne fun y (hy : y ≤ x) ↦ by
    rw [sq_le_sq, abs_of_neg hx, abs_of_neg (hy.trans_lt hx)]; linarith

private lemma integrableOn_rpow_Iio_neg_one {a : ℝ} (ha : a < -1) :
    IntegrableOn (fun x : ℝ ↦ (-x) ^ a) (Set.Iio (-1)) := by
  have h : IntegrableOn (fun x : ℝ ↦ x ^ a) (Set.Ioi (-(-1 : ℝ))) := by
    simpa using integrableOn_Ioi_rpow_of_lt ha zero_lt_one
  exact h.comp_neg_Iio

private lemma integrable_of_bound_Iio_Icc_Ioi {f : ℝ → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfc : ∀ x, f x ≤ Real.exp (-1))
    {C₁ C₂ a₁ a₂ : ℝ} (ha₁ : a₁ < -1) (ha₂ : a₂ < -1)
    (hIoi : ∀ x : ℝ, 1 < x → f x ≤ C₁ * x ^ a₁)
    (hIio : ∀ x : ℝ, x < -1 → f x ≤ C₂ * (-x) ^ a₂) :
    Integrable f volume := by
  have hint_Icc : IntegrableOn f (Set.Icc (-1) 1) := by
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
      (C := Real.exp (-1))).mono' hfm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hf0 x)]
    exact hfc x
  have hint_Ioi : IntegrableOn f (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt ha₁ zero_lt_one).const_mul C₁).mono'
      hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (hf0 x)]
    exact hIoi x hx
  have hint_Iio : IntegrableOn f (Set.Iio (-1)) := by
    refine ((integrableOn_rpow_Iio_neg_one ha₂).const_mul C₂).mono'
      hfm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    rw [Real.norm_of_nonneg (hf0 x)]
    exact hIio x hx
  have huniv : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge x (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt x 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← huniv]
  exact (hint_Iio.union hint_Icc).union hint_Ioi

private lemma negMulLog_le_tail_rpow {u M t : ℝ} (hu : 0 ≤ u) (hM : 0 ≤ M) (ht : 0 < t)
    (hle : u ≤ M / t ^ 2) :
    -u * Real.log u ≤ 3 * Real.exp (-1) * M ^ (2 / 3 : ℝ) * t ^ (-(4 / 3 : ℝ)) := by
  have h2' : u ^ (2 / 3 : ℝ) ≤ (M / t ^ 2) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hu hle (by norm_num)
  have h3 : (M / t ^ 2) ^ (2 / 3 : ℝ) = M ^ (2 / 3 : ℝ) * t ^ (-(4 / 3 : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hM (inv_nonneg.mpr (sq_nonneg t)),
      show (t ^ 2)⁻¹ = t ^ (-2 : ℝ) by rw [Real.rpow_neg ht.le]; norm_num,
      ← Real.rpow_mul ht.le]
    norm_num
  calc -u * Real.log u
      ≤ 3 * Real.exp (-1) * u ^ (2 / 3 : ℝ) := negMulLog_le_three_div_exp_mul_rpow hu
    _ ≤ 3 * Real.exp (-1) * (M / t ^ 2) ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
    _ = 3 * Real.exp (-1) * M ^ (2 / 3 : ℝ) * t ^ (-(4 / 3 : ℝ)) := by rw [h3]; ring

/-- Finite second moment implies Lebesgue integrability of the CRE integrand on `ℝ`. -/
theorem integrable_negMulLog_survivalFun_of_memLp_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) :
    Integrable (fun x ↦ -survivalFun μ x * Real.log (survivalFun μ x)) volume := by
  set M := ∫ y : ℝ, y ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg fun y ↦ sq_nonneg y
  refine integrable_of_bound_Iio_Icc_Ioi (measurable_negMulLog_survivalFun μ)
    (negMulLog_survivalFun_nonneg μ)
    (fun x ↦ negMulLog_le_exp_neg_one (survivalFun_nonneg μ x))
    (C₁ := 3 * Real.exp (-1) * M ^ (2 / 3 : ℝ)) (C₂ := M)
    (a₁ := -(4 / 3 : ℝ)) (a₂ := -(2 : ℝ)) (by norm_num) (by norm_num) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · exact negMulLog_le_tail_rpow (survivalFun_nonneg μ x) hM (zero_lt_one.trans hx)
      (survivalFun_le_integral_sq_div h2 (zero_lt_one.trans hx))
  · have h1 : -survivalFun μ x * Real.log (survivalFun μ x) ≤ cdf μ x := by
      simpa only [Real.negMulLog_def, survivalFun_def, sub_sub_cancel] using
        Real.negMulLog_le_one_sub_self (survivalFun_nonneg μ x)
    have hnegx : 0 < -x := by linarith
    have h3 : M / x ^ 2 = M * (-x) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hnegx.le, div_eq_mul_inv]; norm_num
    exact (h1.trans (cdf_le_integral_sq_div h2 (hx.trans (by norm_num)))).trans_eq h3

/-- Finite second moment implies finiteness of extended-real CRE. -/
theorem eCumulativeResidualEntropy_ne_top_of_memLp_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) : eCumulativeResidualEntropy μ ≠ ⊤ :=
  (integrable_negMulLog_survivalFun_iff μ).mp (integrable_negMulLog_survivalFun_of_memLp_two h2)

/-- Finite second moment implies Lebesgue integrability of the CE integrand on `ℝ`. -/
theorem integrable_negMulLog_cdf_of_memLp_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) :
    Integrable (fun x ↦ -cdf μ x * Real.log (cdf μ x)) volume := by
  set M := ∫ y : ℝ, y ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg fun y ↦ sq_nonneg y
  refine integrable_of_bound_Iio_Icc_Ioi (measurable_negMulLog_cdf μ)
    (negMulLog_cdf_nonneg μ)
    (fun x ↦ negMulLog_le_exp_neg_one (cdf_nonneg μ x))
    (C₁ := M) (C₂ := 3 * Real.exp (-1) * M ^ (2 / 3 : ℝ))
    (a₁ := -(2 : ℝ)) (a₂ := -(4 / 3 : ℝ)) (by norm_num) (by norm_num) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · have hx0 : 0 < x := zero_lt_one.trans hx
    have h1 : -cdf μ x * Real.log (cdf μ x) ≤ survivalFun μ x := by
      simpa only [Real.negMulLog_def, ← survivalFun_def] using
        Real.negMulLog_le_one_sub_self (cdf_nonneg μ x)
    have h3 : M / x ^ 2 = M * x ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hx0.le, div_eq_mul_inv]; norm_num
    exact (h1.trans (survivalFun_le_integral_sq_div h2 hx0)).trans_eq h3
  · have hle : cdf μ x ≤ M / (-x) ^ 2 := by
      simpa [neg_sq] using cdf_le_integral_sq_div h2 (hx.trans (by norm_num))
    exact negMulLog_le_tail_rpow (cdf_nonneg μ x) hM (by linarith) hle

/-- Finite second moment implies finiteness of extended-real CE. -/
theorem eCumulativeEntropy_ne_top_of_memLp_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) : eCumulativeEntropy μ ≠ ⊤ :=
  (integrable_negMulLog_cdf_iff μ).mp (integrable_negMulLog_cdf_of_memLp_two h2)

/-- Finite second moment implies integrability of the WCE integrand on `(0, ∞)`. -/
theorem integrableOn_Ioi_mul_negMulLog_cdf_of_memLp_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) :
    IntegrableOn (fun x ↦ x * (-cdf μ x * Real.log (cdf μ x))) (Set.Ioi 0) := by
  have hsq : Integrable (fun y : ℝ ↦ |y| ^ (2 : ℝ)) μ := by
    simpa [Real.rpow_two] using h2.integrable_sq
  have htail : IntegrableOn (fun t : ℝ ↦ μ.real {y | t < |y|} * t ^ ((2 : ℝ) - 1)) (Set.Ioi 0) :=
    (TauCeti.integrable_rpow_iff_integrableOn_weighted_tail
      continuous_abs.measurable.aemeasurable (ae_of_all _ fun y ↦ abs_nonneg y) two_pos).mp hsq
  refine htail.mono' (measurable_id.mul (measurable_negMulLog_cdf μ)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have h1 : -cdf μ x * Real.log (cdf μ x) ≤ survivalFun μ x := by
    simpa only [Real.negMulLog_def, ← survivalFun_def] using
      Real.negMulLog_le_one_sub_self (cdf_nonneg μ x)
  have h2' : survivalFun μ x ≤ μ.real {y : ℝ | x < |y|} := by
    rw [survivalFun_eq_measureReal_Ioi]
    exact measureReal_mono fun y (hy : x < y) ↦ hy.trans_le (le_abs_self y)
  have hnn : 0 ≤ x * (-cdf μ x * Real.log (cdf μ x)) :=
    mul_nonneg hx.le (negMulLog_cdf_nonneg μ x)
  rw [Real.norm_of_nonneg hnn]
  calc x * (-cdf μ x * Real.log (cdf μ x))
      ≤ x * μ.real {y : ℝ | x < |y|} := mul_le_mul_of_nonneg_left (h1.trans h2') hx.le
    _ = μ.real {y : ℝ | x < |y|} * x ^ ((2 : ℝ) - 1) := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]

/-- Finite second moment implies finiteness of extended-real WCE. -/
theorem eWeightedCumulativeEntropy_ne_top_of_memLp_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) : eWeightedCumulativeEntropy μ ≠ ⊤ :=
  (integrableOn_Ioi_mul_negMulLog_cdf_iff μ).mp
    (integrableOn_Ioi_mul_negMulLog_cdf_of_memLp_two h2)

end SecondMoment

/-! ### Closed-form exponential and uniform examples -/

section Examples

private lemma expMeasure_Iio_zero_aux (r : ℝ) : expMeasure r (Set.Iio 0) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx hlt ↦ hx.not_gt hlt)

/-- Closed-form real CRE of `expMeasure r`: `r⁻¹` for `0 < r`. -/
theorem cumulativeResidualEntropy_expMeasure {r : ℝ} (hr : 0 < r) :
    cumulativeResidualEntropy (expMeasure r) = r⁻¹ := by
  have h1 : cumulativeResidualEntropy (expMeasure 1) = 1 := by
    let _ := isProbabilityMeasure_expMeasure one_pos
    rw [cumulativeResidualEntropy_eq_setIntegral_Ioi (expMeasure_Iio_zero_aux 1)]
    have hcongr : ∫ x in Set.Ioi 0,
        -survivalFun (expMeasure 1) x * Real.log (survivalFun (expMeasure 1) x) =
        ∫ x in Set.Ioi 0, (1 * Real.exp (-(1 * x))) • id x :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [survivalFun_expMeasure_of_nonneg one_pos hx.le, Real.log_exp]; simp
    rw [hcongr, ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos id]
    simpa only [id_eq, inv_one] using TauCeti.Probability.integral_id_expMeasure one_pos
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hmap : (expMeasure 1).map (r⁻¹ * ·) = expMeasure r := by
    rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hr), div_inv_eq_mul, one_mul]
  rw [← hmap, cumulativeResidualEntropy_map_const_mul (expMeasure 1) (inv_pos.mpr hr), h1, mul_one]

/-- Closed-form extended-real CRE of `expMeasure r`: `ENNReal.ofReal r⁻¹` for `0 < r`. -/
theorem eCumulativeResidualEntropy_expMeasure {r : ℝ} (hr : 0 < r) :
    eCumulativeResidualEntropy (expMeasure r) = ENNReal.ofReal r⁻¹ := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_cumulativeResidualEntropy
    (eCumulativeResidualEntropy_ne_top_of_memLp_two (TauCeti.Probability.memLp_id_expMeasure hr)),
    cumulativeResidualEntropy_expMeasure hr]

private lemma lintegral_Ioi_one_sub_exp_mul_exp_pow (n : ℕ) :
    ∫⁻ x in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((1 - Real.exp (-x)) * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1))) =
        ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2 - 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hterm_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      (1 - Real.exp (-x)) * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1)) =
        (Real.exp (-((n : ℝ) + 1) * x) - Real.exp (-((n : ℝ) + 2) * x)) / ((n : ℝ) + 1) := by
    intro x _
    have hp1 : Real.exp (-x) ^ (n + 1) = Real.exp (-((n : ℝ) + 1) * x) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hp2 : Real.exp (-x) * Real.exp (-x) ^ (n + 1) = Real.exp (-((n : ℝ) + 2) * x) := by
      rw [hp1, ← Real.exp_add]; congr 1; ring
    rw [sub_mul, one_mul, mul_div_assoc', hp2, hp1, sub_div]
  have hnn : ∀ x ∈ Set.Ioi (0 : ℝ),
      0 ≤ (1 - Real.exp (-x)) * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1)) := fun x hx ↦
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))) (by positivity)
  have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-((n : ℝ) + 1) * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-((n : ℝ) + 2) * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint_lhs : IntegrableOn
      (fun x : ℝ ↦ (1 - Real.exp (-x)) * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1)))
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hint1.sub hint2).div_const _)
      (fun x hx ↦ (hterm_eq x hx).symm) measurableSet_Ioi
  have hI1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 1) * x) = 1 / ((n : ℝ) + 1) := by
    rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg]
  have hI2 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-((n : ℝ) + 2) * x) = 1 / ((n : ℝ) + 2) := by
    rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, neg_div, div_neg, neg_neg]
  have hval : ∫ x in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-x)) * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1)) =
      1 / ((n : ℝ) + 1) ^ 2 - 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hterm_eq, integral_div,
      integral_sub hint1 hint2, hI1, hI2]
    field_simp [hn1.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)), hval]

private lemma hasSum_expMeasure_ce_series :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 - 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      (Real.pi ^ 2 / 6 - 1) := by
  have hzeta : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2)).mpr
      (by simpa using hasSum_zeta_two)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have htele : HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
    have htele' : HasSum (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr
        (one_div_le_one_div_of_le (by positivity) (by linarith)))]
      have hsum (N : ℕ) :
          ∑ i ∈ Finset.range N, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) =
            1 - 1 / ((N : ℝ) + 1) := by
        convert Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) N using 1
        · simp only [one_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
        · norm_num
      simp_rw [hsum]
      have ht : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / ((N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using ht
    refine htele'.congr_fun fun n ↦ ?_
    field_simp
    ring
  exact hzeta.sub htele

/-- Closed-form extended-real CE of `expMeasure r`:
`ENNReal.ofReal ((Real.pi ^ 2 / 6 - 1) / r)` for `0 < r`. -/
theorem eCumulativeEntropy_expMeasure {r : ℝ} (hr : 0 < r) :
    eCumulativeEntropy (expMeasure r) = ENNReal.ofReal ((Real.pi ^ 2 / 6 - 1) / r) := by
  have h1 : eCumulativeEntropy (expMeasure 1) = ENNReal.ofReal (Real.pi ^ 2 / 6 - 1) := by
    let _ := isProbabilityMeasure_expMeasure one_pos
    rw [eCumulativeEntropy_eq_setLIntegral_Ioi (expMeasure_Iio_zero_aux 1)]
    have hcongr : ∫⁻ x in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (-cdf (expMeasure 1) x * Real.log (cdf (expMeasure 1) x)) =
        ∫⁻ x in Set.Ioi (0 : ℝ), ∑' n : ℕ,
          ENNReal.ofReal ((1 - Real.exp (-x)) * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      rw [cdf_expMeasure_eq one_pos x, ite_eq_left hx.le, one_mul]
      have hu : |Real.exp (-x)| < 1 := by
        rw [abs_of_pos (Real.exp_pos (-x)), Real.exp_lt_one_iff]; linarith
      have hsum : HasSum
          (fun n : ℕ ↦ (1 - Real.exp (-x)) * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1)))
          (-(1 - Real.exp (-x)) * Real.log (1 - Real.exp (-x))) := by
        convert (Real.hasSum_pow_div_log_of_abs_lt_one hu).mul_left (1 - Real.exp (-x)) using 1
        ring
      have hnn : ∀ n : ℕ,
          0 ≤ (1 - Real.exp (-x)) * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1)) := fun n ↦
        mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))) (by positivity)
      rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable]
    have hl : ∫⁻ x in Set.Ioi (0 : ℝ), ∑' n : ℕ,
        ENNReal.ofReal ((1 - Real.exp (-x)) * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1))) =
        ∑' n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - Real.exp (-x)) * (Real.exp (-x) ^ (n + 1) / ((n : ℝ) + 1))) :=
      lintegral_tsum fun n ↦ (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
    rw [hcongr, hl]
    simp_rw [lintegral_Ioi_one_sub_exp_mul_exp_pow]
    have hnn : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) ^ 2 - 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
      intro n; rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hasSum_expMeasure_ce_series.summable,
      hasSum_expMeasure_ce_series.tsum_eq]
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hmap : (expMeasure 1).map (r⁻¹ * ·) = expMeasure r := by
    rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hr), div_inv_eq_mul, one_mul]
  rw [← hmap, eCumulativeEntropy_map_const_mul (expMeasure 1) (inv_pos.mpr hr), h1,
    ← ENNReal.ofReal_mul (inv_pos.mpr hr).le, inv_mul_eq_div]

/-- Closed-form real CE of `expMeasure r`: `(Real.pi ^ 2 / 6 - 1) / r` for `0 < r`. -/
theorem cumulativeEntropy_expMeasure {r : ℝ} (hr : 0 < r) :
    cumulativeEntropy (expMeasure r) = (Real.pi ^ 2 / 6 - 1) / r := by
  have hpi : 0 ≤ Real.pi ^ 2 / 6 - 1 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three; nlinarith
  rw [cumulativeEntropy_eq_toReal_eCumulativeEntropy, eCumulativeEntropy_expMeasure hr,
    ENNReal.toReal_ofReal (div_nonneg hpi hr.le)]

private lemma integral_pow_succ_mul_log_zero_one (n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (n + 1) * Real.log x = -1 / ((n : ℝ) + 2) ^ 2 := by
  set F : ℝ → ℝ :=
    fun x ↦ x ^ (n + 1) * (x * Real.log x) / ((n : ℝ) + 2) - x ^ (n + 2) / ((n : ℝ) + 2) ^ 2
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hcont : Continuous F := by fun_prop
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (n + 1) * Real.log x) volume 0 1 := by
    have hcont' : Continuous fun x : ℝ ↦ x ^ n * (x * Real.log x) := by fun_prop
    exact (hcont'.intervalIntegrable 0 1).congr fun x _ ↦ by rw [pow_succ']; ring
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x ^ (n + 1) * Real.log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hF_eq : ∀ᶠ y in 𝓝 x,
        F y = y ^ (n + 2) * Real.log y / ((n : ℝ) + 2) - y ^ (n + 2) / ((n : ℝ) + 2) ^ 2 :=
      Eventually.of_forall fun y ↦ by dsimp [F]; rw [pow_succ' _ (n + 1)]; ring
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ (n + 2) * Real.log y / ((n : ℝ) + 2))
        ((n + 2 : ℕ) * x ^ (n + 1) * Real.log x / ((n : ℝ) + 2) +
          x ^ (n + 2) * x⁻¹ / ((n : ℝ) + 2)) x :=
      (((hasDerivAt_pow (n + 2) x).mul (Real.hasDerivAt_log hx0)).div_const _).congr_deriv
        (by simp [add_div])
    have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ (n + 2) / ((n : ℝ) + 2) ^ 2)
        ((n + 2 : ℕ) * x ^ (n + 1) / ((n : ℝ) + 2) ^ 2) x :=
      (hasDerivAt_pow (n + 2) x).div_const _
    refine (hd1.sub hd2).congr_of_eventuallyEq hF_eq |>.congr_deriv ?_
    have hpow : x ^ (n + 2) * x⁻¹ = x ^ (n + 1) := by rw [pow_succ, mul_inv_cancel_right₀ hx0]
    rw [hpow]
    push_cast
    field_simp [hn2.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint
    (fa := F 0) (fb := F 1)
    ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((hcont.tendsto 1).mono_left nhdsWithin_le_nhds)]
  simp [F, neg_div]

private lemma cdf_uniformMeasure_zero_one_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (TauCeti.Probability.uniformMeasure 0 1) x = x := by
  rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one x,
    ite_eq_right hx.1.not_ge, ite_eq_right hx.2.not_ge]
  norm_num

private lemma cdf_uniformMeasure_zero_one_of_Ioi {x : ℝ} (hx : 1 < x) :
    cdf (TauCeti.Probability.uniformMeasure 0 1) x = 1 := by
  rw [TauCeti.Probability.cdf_uniformMeasure zero_lt_one x,
    ite_eq_right (not_le.mpr (zero_lt_one.trans hx)), ite_eq_left hx.le]

private lemma integrableOn_and_setIntegral_Ioi_uniform_zero_one {g h : ℝ → ℝ}
    (hcont : ContinuousOn h (Set.Icc 0 1)) (h01 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g x = h x)
    (h1 : ∀ x ∈ Set.Ioi (1 : ℝ), g x = 0) :
    IntegrableOn g (Set.Ioi 0) ∧ ∫ x in Set.Ioi (0 : ℝ), g x = ∫ x in (0 : ℝ)..1, h x := by
  have hae : g =ᵐ[volume.restrict (Set.Ioi 0)] (Set.Ioo (0 : ℝ) 1).indicator h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (ae_ne_volume 1)] with
      x (hx0 : 0 < x) (hxne : x ≠ 1)
    rcases lt_or_gt_of_ne hxne with hx1 | hx1
    · have hxmem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      rw [Set.indicator_of_mem hxmem, h01 x hxmem]
    · have hnot : x ∉ Set.Ioo (0 : ℝ) 1 := fun hm ↦ hx1.not_ge hm.2.le
      rw [Set.indicator_of_notMem hnot, h1 x hx1]
  have hint_ind : IntegrableOn ((Set.Ioo (0 : ℝ) 1).indicator h) (Set.Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    change IntegrableOn h (Set.Ioo 0 1) (volume.restrict (Set.Ioi 0))
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨hint_ind.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Ioo_subset_Ioi_self, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma uniformMeasure_zero_one_Iio_zero :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Iio 0) = 0 := by
  rw [TauCeti.Probability.uniformMeasure_Iio zero_lt_one zero_le_one]; simp

private lemma memLp_two_uniformMeasure {a b : ℝ} (hab : a < b) :
    MemLp id 2 (TauCeti.Probability.uniformMeasure a b) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  refine MemLp.of_bound measurable_id.aestronglyMeasurable (max |a| |b|) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, hx.1],
    by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩

private lemma cumulativeEntropy_uniformMeasure_zero_one :
    cumulativeEntropy (TauCeti.Probability.uniformMeasure 0 1) = 1 / 4 := by
  rw [cumulativeEntropy_eq_setIntegral_Ioi uniformMeasure_zero_one_Iio_zero]
  have hint_eq := integrableOn_and_setIntegral_Ioi_uniform_zero_one
    (g := fun x ↦ -cdf (TauCeti.Probability.uniformMeasure 0 1) x *
      Real.log (cdf (TauCeti.Probability.uniformMeasure 0 1) x))
    (h := Real.negMulLog)
    (Real.continuous_negMulLog.continuousOn)
    (fun x hx ↦ by
      rw [cdf_uniformMeasure_zero_one_of_Ioo hx]; simp only [Real.negMulLog_def])
    (fun x hx ↦ by rw [cdf_uniformMeasure_zero_one_of_Ioi hx]; simp)
  rw [hint_eq.2]
  have hpow : (fun x : ℝ ↦ Real.negMulLog x) = fun x ↦ -(x ^ (0 + 1) * Real.log x) := by
    ext x; simp [Real.negMulLog_def]
  rw [hpow, intervalIntegral.integral_neg, integral_pow_succ_mul_log_zero_one 0]
  norm_num

/-- Closed-form real CRE of `uniformMeasure a b`: `(b - a) / 4` for `a < b`. -/
theorem cumulativeResidualEntropy_uniformMeasure {a b : ℝ} (hab : a < b) :
    cumulativeResidualEntropy (TauCeti.Probability.uniformMeasure a b) = (b - a) / 4 := by
  have hsym :
      ((TauCeti.Probability.uniformMeasure 0 1).map fun x ↦ x - (1 / 2 : ℝ)).IsNegInvariant :=
    ⟨by
      have _ : IsProbabilityMeasure
          ((TauCeti.Probability.uniformMeasure 0 1).map fun x ↦ x - (1 / 2 : ℝ)) :=
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
      have _ : IsProbabilityMeasure
          (((TauCeti.Probability.uniformMeasure 0 1).map fun x ↦ x - (1 / 2 : ℝ)).neg) :=
        (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
      apply Measure.eq_of_cdf
      ext x
      have hfun : (fun y : ℝ ↦ y - (1 / 2 : ℝ)) = fun y ↦ -(1 / 2 : ℝ) + 1 * y := by ext y; ring
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic x = Set.Ici (-x) := by ext y; simp
      rw [Measure.neg_def, Measure.cdf_map _ _ measurable_neg.aemeasurable, hpre, hfun,
        TauCeti.Probability.cdf_map_affine_of_pos (μ := TauCeti.Probability.uniformMeasure 0 1)
          (a := -(1 / 2 : ℝ)) one_pos x,
        sub_neg_eq_add, div_one]
      have heq_Ici : Set.Ici (-x) = Set.Ioi (-x) ∪ {-x} := by ext y; simp [le_iff_lt_or_eq, or_comm]
      have hsing :
          ((TauCeti.Probability.uniformMeasure 0 1).map fun y ↦ -(1 / 2 : ℝ) + 1 * y) {-x} = 0 := by
        rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
        have : (fun y : ℝ ↦ -(1 / 2 : ℝ) + 1 * y) ⁻¹' {-x} = {1 / 2 - x} := by
          ext y
          simp only [one_div, one_mul, preimage_add_left_singleton, neg_neg, mem_singleton_iff]
          constructor <;> intro h <;> linarith
        rw [this, TauCeti.Probability.uniformMeasure_apply,
          measure_mono_null Set.inter_subset_left volume_singleton, mul_zero]
      rw [measureReal_def, heq_Ici, measure_union (by simp) (measurableSet_singleton _), hsing,
        add_zero, ← measureReal_def, ← compl_Iic,
        probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
        TauCeti.Probability.cdf_map_affine_of_pos (μ := TauCeti.Probability.uniformMeasure 0 1)
          (a := -(1 / 2 : ℝ)) one_pos (-x),
        sub_neg_eq_add, div_one, TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one]
      split_ifs <;> linarith⟩
  have h01 : cumulativeResidualEntropy (TauCeti.Probability.uniformMeasure 0 1) = 1 / 4 := by
    rw [cumulativeResidualEntropy_eq_cumulativeEntropy_of_symmetric hsym,
      cumulativeEntropy_uniformMeasure_zero_one]
  rw [← TauCeti.Probability.map_uniformMeasure_affine hab,
    show (fun x : ℝ ↦ a + (b - a) * x) = fun x ↦ (b - a) * x + a by ext x; ring,
    cumulativeResidualEntropy_map_affine (TauCeti.Probability.uniformMeasure 0 1)
      (sub_pos.mpr hab) a,
    h01]
  ring

/-- Closed-form extended-real CRE of `uniformMeasure a b`: `ENNReal.ofReal ((b - a) / 4)`. -/
theorem eCumulativeResidualEntropy_uniformMeasure {a b : ℝ} (hab : a < b) :
    eCumulativeResidualEntropy (TauCeti.Probability.uniformMeasure a b) =
      ENNReal.ofReal ((b - a) / 4) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [← ofReal_cumulativeResidualEntropy
      (eCumulativeResidualEntropy_ne_top_of_memLp_two (memLp_two_uniformMeasure hab)),
    cumulativeResidualEntropy_uniformMeasure hab]

/-- Closed-form real CE of `uniformMeasure a b`: `(b - a) / 4` for `a < b`. -/
theorem cumulativeEntropy_uniformMeasure {a b : ℝ} (hab : a < b) :
    cumulativeEntropy (TauCeti.Probability.uniformMeasure a b) = (b - a) / 4 := by
  rw [← TauCeti.Probability.map_uniformMeasure_affine hab,
    show (fun x : ℝ ↦ a + (b - a) * x) = fun x ↦ (b - a) * x + a by ext x; ring,
    cumulativeEntropy_map_affine (TauCeti.Probability.uniformMeasure 0 1) (sub_pos.mpr hab) a,
    cumulativeEntropy_uniformMeasure_zero_one]
  ring

/-- Closed-form extended-real CE of `uniformMeasure a b`: `ENNReal.ofReal ((b - a) / 4)`. -/
theorem eCumulativeEntropy_uniformMeasure {a b : ℝ} (hab : a < b) :
    eCumulativeEntropy (TauCeti.Probability.uniformMeasure a b) =
      ENNReal.ofReal ((b - a) / 4) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
  rw [← ofReal_cumulativeEntropy
      (eCumulativeEntropy_ne_top_of_memLp_two (memLp_two_uniformMeasure hab)),
    cumulativeEntropy_uniformMeasure hab]

private lemma integrableOn_and_val_wcre_uniform_zero_one :
    IntegrableOn
      (fun x ↦ x * (-survivalFun (TauCeti.Probability.uniformMeasure 0 1) x *
        Real.log (survivalFun (TauCeti.Probability.uniformMeasure 0 1) x))) (Set.Ioi 0) ∧
      weightedCumulativeResidualEntropy (TauCeti.Probability.uniformMeasure 0 1) = 5 / 36 := by
  have h := integrableOn_and_setIntegral_Ioi_uniform_zero_one
    (g := fun x ↦ x * (-survivalFun (TauCeti.Probability.uniformMeasure 0 1) x *
      Real.log (survivalFun (TauCeti.Probability.uniformMeasure 0 1) x)))
    (h := fun x ↦ x * Real.negMulLog (1 - x))
    (continuous_id.continuousOn.mul
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).continuousOn)
    (fun x hx ↦ by
      rw [survivalFun_def, cdf_uniformMeasure_zero_one_of_Ioo hx]
      simp only [Real.negMulLog_def])
    (fun x hx ↦ by
      rw [survivalFun_def, cdf_uniformMeasure_zero_one_of_Ioi hx]; simp)
  refine ⟨h.1, ?_⟩
  rw [weightedCumulativeResidualEntropy_def, h.2]
  have hcomp : ∫ x in (0 : ℝ)..1, x * Real.negMulLog (1 - x) =
      ∫ u in (0 : ℝ)..1, (1 - u) * Real.negMulLog u := by
    have hs := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (1 - u) * Real.negMulLog u) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hs
    exact hs
  rw [hcomp]
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ -(u ^ (0 + 1) * Real.log u)) volume 0 1 :=
    (Real.continuous_negMulLog.intervalIntegrable 0 1).congr fun u _ ↦ by
      simp [Real.negMulLog_def, neg_mul]
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ -(u ^ (1 + 1) * Real.log u)) volume 0 1 := by
    have hcont2 : Continuous fun u : ℝ ↦ -(u * (u * Real.log u)) := by fun_prop
    exact (hcont2.intervalIntegrable 0 1).congr fun u _ ↦ by ring
  have hsplit : ∫ u in (0 : ℝ)..1, (1 - u) * Real.negMulLog u =
      (∫ u in (0 : ℝ)..1, -(u ^ (0 + 1) * Real.log u)) -
        ∫ u in (0 : ℝ)..1, -(u ^ (1 + 1) * Real.log u) := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [Real.negMulLog_def]
    ring
  rw [hsplit, intervalIntegral.integral_neg, intervalIntegral.integral_neg,
    integral_pow_succ_mul_log_zero_one 0, integral_pow_succ_mul_log_zero_one 1]
  norm_num

/-- Closed-form real WCRE of `uniformMeasure 0 1`: `5 / 36`. -/
theorem weightedCumulativeResidualEntropy_uniformMeasure_zero_one :
    weightedCumulativeResidualEntropy (TauCeti.Probability.uniformMeasure 0 1) = 5 / 36 :=
  integrableOn_and_val_wcre_uniform_zero_one.2

/-- Closed-form extended-real WCRE of `uniformMeasure 0 1`: `ENNReal.ofReal (5 / 36)`. -/
theorem eWeightedCumulativeResidualEntropy_uniformMeasure_zero_one :
    eWeightedCumulativeResidualEntropy (TauCeti.Probability.uniformMeasure 0 1) =
      ENNReal.ofReal (5 / 36) := by
  rw [← ofReal_weightedCumulativeResidualEntropy
      ((integrableOn_Ioi_mul_negMulLog_survivalFun_iff _).mp
        integrableOn_and_val_wcre_uniform_zero_one.1),
    weightedCumulativeResidualEntropy_uniformMeasure_zero_one]

/-- Closed-form real WCE of `uniformMeasure 0 1`: `1 / 9`. -/
theorem weightedCumulativeEntropy_uniformMeasure_zero_one :
    weightedCumulativeEntropy (TauCeti.Probability.uniformMeasure 0 1) = 1 / 9 := by
  rw [weightedCumulativeEntropy_def]
  have hint_eq := integrableOn_and_setIntegral_Ioi_uniform_zero_one
    (g := fun x ↦ x * (-cdf (TauCeti.Probability.uniformMeasure 0 1) x *
      Real.log (cdf (TauCeti.Probability.uniformMeasure 0 1) x)))
    (h := fun x ↦ x * Real.negMulLog x)
    (continuous_id.continuousOn.mul Real.continuous_negMulLog.continuousOn)
    (fun x hx ↦ by
      rw [cdf_uniformMeasure_zero_one_of_Ioo hx]; simp only [Real.negMulLog_def])
    (fun x hx ↦ by rw [cdf_uniformMeasure_zero_one_of_Ioi hx]; simp)
  rw [hint_eq.2]
  have hpow : (fun x : ℝ ↦ x * Real.negMulLog x) = fun x ↦ -(x ^ (1 + 1) * Real.log x) := by
    ext x; simp only [Real.negMulLog_def]; ring
  rw [hpow, intervalIntegral.integral_neg, integral_pow_succ_mul_log_zero_one 1]
  norm_num

/-- Closed-form extended-real WCE of `uniformMeasure 0 1`: `ENNReal.ofReal (1 / 9)`. -/
theorem eWeightedCumulativeEntropy_uniformMeasure_zero_one :
    eWeightedCumulativeEntropy (TauCeti.Probability.uniformMeasure 0 1) =
      ENNReal.ofReal (1 / 9) := by
  rw [← ofReal_weightedCumulativeEntropy
      (eWeightedCumulativeEntropy_ne_top_of_memLp_two (memLp_two_uniformMeasure zero_lt_one)),
    weightedCumulativeEntropy_uniformMeasure_zero_one]

end Examples

end PaperLib.InformationTheory
