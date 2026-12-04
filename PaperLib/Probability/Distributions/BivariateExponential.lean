module

public import Mathlib.Probability.Distributions.Exponential
public import PaperLib.Probability.Distributions.ComplexWishart.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.PDF
import PaperLib.Probability.Distributions.MonotonePushforward

/-!
# Kibble–Middleton Bivariate Exponential Distributions

This module develops the Kibble–Middleton bivariate exponential distribution on `ℝ × ℝ` arising as
the joint law of squared moduli `(‖Z 0‖ ^ 2, ‖Z 1‖ ^ 2)` of a centered bivariate proper complex
Gaussian vector `Z ∼ 𝒞𝒩(0, C)`:

1. **Density and measure**: `ProbabilityTheory.bivariateExpPDFReal`,
   `ProbabilityTheory.bivariateExpPDF`, and `ProbabilityTheory.bivariateExpMeasure` parametrized by
   marginal scales `v₀, v₁ > 0` and correlation magnitude `|ρ| < 1`, with zero-correlation
   product reduction `(expMeasure v₀⁻¹).prod (expMeasure v₁⁻¹)`.
2. **Proper complex Gaussian bridge**: `map_norm_sq_properComplexGaussianMeasure_finTwo` and
   `map_norm_sq_properComplexGaussianMeasure_corrCovMatrix2` identifying the pushforward of
   `TauCeti.Probability.properComplexGaussianMeasure 0 C` under `z ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)`
   with `bivariateExpMeasure`, yielding normalization, `IsProbabilityMeasure`, and `HasPDF`.
3. **Order-comparison tail probability**: `ProbabilityTheory.bivariateExpComparisonProb`, sharp
   comparison and perturbation bounds, exact evaluation of
   `(properComplexGaussianMeasure 0 C).real {z | ‖z 1‖ ^ 2 < ‖z 0‖ ^ 2}` via Cholesky and unitary
   diagonalization, and Tonelli identification of the double integral over `{0 < v < u}`.
4. **Active witnesses**: concrete non-vacuity and separation witnesses at `(2, 3, 1 / 2)` and
   `(1, 1, 1 / 2)` vs `(1, 1, 0)`.

## Main declarations

* `bivariateExpPDFReal`, `bivariateExpPDF`, `bivariateExpMeasure`,
  `bivariateExpMeasure_neg_corr`, `bivariateExpMeasure_zero_corr`.
* `circleIntegral_exp_cos_sub`, `map_norm_sq_properComplexGaussianMeasure_finTwo`,
  `map_norm_sq_properComplexGaussianMeasure_corrCovMatrix2`, `HasLaw.norm_sq_bivariateExpMeasure`.
* `isProbabilityMeasure_bivariateExpMeasure`, `isProbabilityMeasure_bivariateExpMeasure_iff`,
  `map_fst_bivariateExpMeasure`, `map_snd_bivariateExpMeasure`,
  `lintegral_bivariateExpPDF_eq_one`, `integral_bivariateExpPDFReal_eq_one`,
  `hasPDF_bivariateExpMeasure`.
* `bivariateExpComparisonProb`, `bivariateExpComparisonProb_zero_corr`,
  `bivariateExpComparisonProb_eq_var`, `bivariateExpComparisonProb_pos`,
  `bivariateExpComparisonProb_lt_one`, `strictAntiOn_bivariateExpComparisonProb`,
  `bivariateExpComparisonProb_lt_inv_one_add_div`, `abs_bivariateExpComparisonProb_sub_inv_le`,
  `measureReal_norm_sq_gt_properComplexGaussianMeasure`,
  `setIntegral_bivariateExpPDFReal_gt_eq_comparisonProb`.
* `exists_bivariateExpMeasure_witness`, `bivariateExpMeasure_correlated_ne_prod`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ComplexOrder Matrix

namespace ProbabilityTheory

/-! ### 1. Kibble–Middleton Bivariate Exponential Density and Measure -/

section BivariateExpPDF

variable {v₀ v₁ ρ : ℝ} {x : ℝ × ℝ}

/-- Real-valued Lebesgue density of the Kibble–Middleton bivariate exponential distribution with
marginal means `v₀, v₁ > 0` and complex-envelope correlation magnitude `|ρ| < 1`. It vanishes
outside the positive quadrant `(0, ∞) × (0, ∞)` and outside `0 < v₀ ∧ 0 < v₁ ∧ |ρ| < 1`. -/
def bivariateExpPDFReal (v₀ v₁ ρ : ℝ) (x : ℝ × ℝ) : ℝ :=
  if 0 < v₀ ∧ 0 < v₁ ∧ |ρ| < 1 ∧ 0 < x.1 ∧ 0 < x.2 then
    Real.exp (-((x.1 / v₀ + x.2 / v₁) / (1 - ρ ^ 2))) / ((1 - ρ ^ 2) * v₀ * v₁) *
      Real.besselI 0
        (2 * |ρ| * Real.sqrt (x.1 * x.2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁)))
  else 0

/-- Defining equation for `bivariateExpPDFReal`. -/
theorem bivariateExpPDFReal_def (v₀ v₁ ρ : ℝ) (x : ℝ × ℝ) :
    bivariateExpPDFReal v₀ v₁ ρ x =
      if 0 < v₀ ∧ 0 < v₁ ∧ |ρ| < 1 ∧ 0 < x.1 ∧ 0 < x.2 then
        Real.exp (-((x.1 / v₀ + x.2 / v₁) / (1 - ρ ^ 2))) / ((1 - ρ ^ 2) * v₀ * v₁) *
          Real.besselI 0
            (2 * |ρ| * Real.sqrt (x.1 * x.2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁)))
      else 0 := rfl

/-- Evaluation of `bivariateExpPDFReal` on `(0, ∞) × (0, ∞)` for valid parameters. -/
theorem bivariateExpPDFReal_of_pos (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1)
    (hx₁ : 0 < x.1) (hx₂ : 0 < x.2) :
    bivariateExpPDFReal v₀ v₁ ρ x =
      Real.exp (-((x.1 / v₀ + x.2 / v₁) / (1 - ρ ^ 2))) / ((1 - ρ ^ 2) * v₀ * v₁) *
        Real.besselI 0
          (2 * |ρ| * Real.sqrt (x.1 * x.2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁))) :=
  ite_eq_left ⟨hv₀, hv₁, hρ, hx₁, hx₂⟩

/-- `bivariateExpPDFReal` vanishes when the first coordinate is nonpositive. -/
@[simp, grind =]
theorem bivariateExpPDFReal_of_nonpos_left (hx₁ : x.1 ≤ 0) : bivariateExpPDFReal v₀ v₁ ρ x = 0 :=
  ite_eq_right fun h ↦ not_lt.mpr hx₁ h.2.2.2.1

/-- `bivariateExpPDFReal` vanishes when the second coordinate is nonpositive. -/
@[simp, grind =]
theorem bivariateExpPDFReal_of_nonpos_right (hx₂ : x.2 ≤ 0) : bivariateExpPDFReal v₀ v₁ ρ x = 0 :=
  ite_eq_right fun h ↦ not_lt.mpr hx₂ h.2.2.2.2

/-- `bivariateExpPDFReal` vanishes when the first scale parameter is nonpositive. -/
@[simp, grind =]
theorem bivariateExpPDFReal_of_var_nonpos_left (hv₀ : v₀ ≤ 0) : bivariateExpPDFReal v₀ v₁ ρ x = 0 :=
  ite_eq_right fun h ↦ not_lt.mpr hv₀ h.1

/-- `bivariateExpPDFReal` vanishes when the second scale parameter is nonpositive. -/
@[simp, grind =]
theorem bivariateExpPDFReal_of_var_nonpos_right (hv₁ : v₁ ≤ 0) :
    bivariateExpPDFReal v₀ v₁ ρ x = 0 :=
  ite_eq_right fun h ↦ not_lt.mpr hv₁ h.2.1

/-- `bivariateExpPDFReal` vanishes when `|ρ| ≥ 1`. -/
@[simp, grind =]
theorem bivariateExpPDFReal_of_one_le_abs_corr (hρ : 1 ≤ |ρ|) : bivariateExpPDFReal v₀ v₁ ρ x = 0 :=
  ite_eq_right fun h ↦ not_lt.mpr hρ h.2.2.1

/-- Symmetry under negating the correlation parameter `ρ`. -/
@[simp, grind =]
theorem bivariateExpPDFReal_neg_corr (v₀ v₁ ρ : ℝ) (x : ℝ × ℝ) :
    bivariateExpPDFReal v₀ v₁ (-ρ) x = bivariateExpPDFReal v₀ v₁ ρ x := by
  simp only [bivariateExpPDFReal_def, abs_neg, neg_sq]

/-- Rewriting `ρ` by `|ρ|` leaves `bivariateExpPDFReal` unchanged. -/
theorem bivariateExpPDFReal_abs_corr (v₀ v₁ ρ : ℝ) (x : ℝ × ℝ) :
    bivariateExpPDFReal v₀ v₁ |ρ| x = bivariateExpPDFReal v₀ v₁ ρ x := by
  simp only [bivariateExpPDFReal_def, abs_abs, sq_abs]

private lemma one_sub_sq_pos_of_abs_lt_one {r : ℝ} (hr : |r| < 1) : 0 < 1 - r ^ 2 := by
  have hsq : r ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg r]
  linarith

private lemma exponentialPDFReal_eq_of_pos {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    exponentialPDFReal r t = r * Real.exp (-(r * t)) := by
  have h1 : exponentialPDFReal r t = (ENNReal.ofReal (exponentialPDFReal r t)).toReal :=
    (ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr t)).symm
  have h2 : ENNReal.ofReal (exponentialPDFReal r t) = exponentialPDF r t := rfl
  rw [exponentialPDF_eq, ite_eq_left ht.le] at h2
  rw [h1, h2, ENNReal.toReal_ofReal (by positivity)]

/-- At zero correlation `ρ = 0`, `bivariateExpPDFReal` reduces to the product of independent
exponential densities on `(0, ∞) × (0, ∞)`. -/
theorem bivariateExpPDFReal_zero_corr (hv₀ : 0 < v₀) (hv₁ : 0 < v₁)
    (hx₁ : 0 < x.1) (hx₂ : 0 < x.2) :
    bivariateExpPDFReal v₀ v₁ 0 x =
      exponentialPDFReal v₀⁻¹ x.1 * exponentialPDFReal v₁⁻¹ x.2 := by
  rw [bivariateExpPDFReal_of_pos hv₀ hv₁ (by norm_num) hx₁ hx₂,
    exponentialPDFReal_eq_of_pos (inv_pos.mpr hv₀) hx₁,
    exponentialPDFReal_eq_of_pos (inv_pos.mpr hv₁) hx₂]
  simp only [abs_zero, mul_zero, zero_mul, zero_div, Real.besselI_zero, ite_true, mul_one,
    sq, sub_zero, one_mul, div_one]
  rw [show v₀⁻¹ * Real.exp (-(v₀⁻¹ * x.1)) * (v₁⁻¹ * Real.exp (-(v₁⁻¹ * x.2))) =
      (v₀⁻¹ * v₁⁻¹) * (Real.exp (-(v₀⁻¹ * x.1)) * Real.exp (-(v₁⁻¹ * x.2))) by ring,
    ← Real.exp_add, show -(v₀⁻¹ * x.1) + -(v₁⁻¹ * x.2) = -(x.1 / v₀ + x.2 / v₁) by ring]
  field_simp [hv₀.ne', hv₁.ne']

/-- The real-valued bivariate exponential density is nonnegative everywhere. -/
theorem bivariateExpPDFReal_nonneg (v₀ v₁ ρ : ℝ) (x : ℝ × ℝ) :
    0 ≤ bivariateExpPDFReal v₀ v₁ ρ x := by
  by_cases h : 0 < v₀ ∧ 0 < v₁ ∧ |ρ| < 1 ∧ 0 < x.1 ∧ 0 < x.2
  · rw [bivariateExpPDFReal_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2]
    have h1 := one_sub_sq_pos_of_abs_lt_one h.2.2.1
    have hb : 0 ≤ Real.besselI 0
        (2 * |ρ| * Real.sqrt (x.1 * x.2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁))) :=
      zero_le_one.trans (Real.one_le_besselI_zero_left _)
    have hv0 := h.1
    have hv1 := h.2.1
    positivity
  · rw [bivariateExpPDFReal_def, ite_eq_right h]

/-- For valid parameters and positive sample coordinates, `bivariateExpPDFReal` is strictly
positive. -/
theorem bivariateExpPDFReal_pos (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1)
    (hx₁ : 0 < x.1) (hx₂ : 0 < x.2) :
    0 < bivariateExpPDFReal v₀ v₁ ρ x := by
  rw [bivariateExpPDFReal_of_pos hv₀ hv₁ hρ hx₁ hx₂]
  have h1 := one_sub_sq_pos_of_abs_lt_one hρ
  have hb : 0 < Real.besselI 0
      (2 * |ρ| * Real.sqrt (x.1 * x.2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁))) :=
    Real.besselI_zero_left_pos _
  positivity

/-- The real-valued bivariate exponential density is Borel measurable in `x`. -/
@[fun_prop]
theorem measurable_bivariateExpPDFReal (v₀ v₁ ρ : ℝ) :
    Measurable (bivariateExpPDFReal v₀ v₁ ρ) := by
  by_cases hp : 0 < v₀ ∧ 0 < v₁ ∧ |ρ| < 1
  · have hmeas_bessel : Measurable fun p : ℝ × ℝ ↦ Real.besselI 0
        (2 * |ρ| * Real.sqrt (p.1 * p.2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁))) :=
      Real.measurable_besselI.comp (measurable_const.prodMk (by fun_prop))
    have hmeas_expr : Measurable fun p : ℝ × ℝ ↦
        Real.exp (-((p.1 / v₀ + p.2 / v₁) / (1 - ρ ^ 2))) / ((1 - ρ ^ 2) * v₀ * v₁) *
          Real.besselI 0
            (2 * |ρ| * Real.sqrt (p.1 * p.2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁))) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        Real.exp (-((p.1 / v₀ + p.2 / v₁) / (1 - ρ ^ 2))) /
          ((1 - ρ ^ 2) * v₀ * v₁)).mul hmeas_bessel
    have heq : bivariateExpPDFReal v₀ v₁ ρ = (Ioi 0 ×ˢ Ioi 0).indicator (fun p : ℝ × ℝ ↦
        Real.exp (-((p.1 / v₀ + p.2 / v₁) / (1 - ρ ^ 2))) / ((1 - ρ ^ 2) * v₀ * v₁) *
          Real.besselI 0
            (2 * |ρ| * Real.sqrt (p.1 * p.2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁)))) := by
      ext p
      by_cases hx : 0 < p.1 ∧ 0 < p.2
      · rw [indicator_of_mem (mem_prod.mpr ⟨mem_Ioi.mpr hx.1, mem_Ioi.mpr hx.2⟩),
          bivariateExpPDFReal_of_pos hp.1 hp.2.1 hp.2.2 hx.1 hx.2]
      · rw [indicator_of_notMem (by simpa [mem_prod, mem_Ioi] using hx),
          bivariateExpPDFReal_def, ite_eq_right fun h ↦ hx ⟨h.2.2.2.1, h.2.2.2.2⟩]
    rw [heq]
    exact hmeas_expr.indicator (measurableSet_Ioi.prod measurableSet_Ioi)
  · have hz : bivariateExpPDFReal v₀ v₁ ρ = 0 := funext fun _ ↦
      ite_eq_right fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩
    rw [hz]
    exact measurable_zero

/-- The real-valued bivariate exponential density is continuous on `(0, ∞) × (0, ∞)`. -/
theorem continuousOn_bivariateExpPDFReal (v₀ v₁ ρ : ℝ) :
    ContinuousOn (bivariateExpPDFReal v₀ v₁ ρ) (Ioi 0 ×ˢ Ioi 0) := by
  by_cases hp : 0 < v₀ ∧ 0 < v₁ ∧ |ρ| < 1
  · have hcont_bessel : Continuous fun p : ℝ × ℝ ↦ Real.besselI 0
        (2 * |ρ| * Real.sqrt (p.1 * p.2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁))) := by
      have h0 : Continuous fun p : ℝ × ℝ ↦ Real.besselI ((0 : ℕ) : ℝ)
          (2 * |ρ| * Real.sqrt (p.1 * p.2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁))) :=
        (Real.continuous_besselI_natCast 0).comp (by fun_prop)
      simpa only [Nat.cast_zero] using h0
    have hcont_pre : Continuous fun p : ℝ × ℝ ↦
        Real.exp (-((p.1 / v₀ + p.2 / v₁) / (1 - ρ ^ 2))) / ((1 - ρ ^ 2) * v₀ * v₁) := by
      fun_prop
    exact (hcont_pre.mul hcont_bessel).continuousOn.congr fun p hp_mem ↦
      bivariateExpPDFReal_of_pos hp.1 hp.2.1 hp.2.2
        (mem_Ioi.mp hp_mem.1) (mem_Ioi.mp hp_mem.2)
  · exact (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _).congr fun p _ ↦
      ite_eq_right fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩

/-- Extended nonnegative Lebesgue density of the Kibble–Middleton bivariate exponential
distribution. -/
def bivariateExpPDF (v₀ v₁ ρ : ℝ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (bivariateExpPDFReal v₀ v₁ ρ x)

/-- The extended bivariate exponential density is `ENNReal.ofReal` of `bivariateExpPDFReal`. -/
theorem bivariateExpPDF_eq_ofReal (v₀ v₁ ρ : ℝ) (x : ℝ × ℝ) :
    bivariateExpPDF v₀ v₁ ρ x = ENNReal.ofReal (bivariateExpPDFReal v₀ v₁ ρ x) := rfl

/-- Converting `bivariateExpPDF` back to `ℝ` recovers `bivariateExpPDFReal`. -/
@[simp, grind =]
theorem toReal_bivariateExpPDF (v₀ v₁ ρ : ℝ) (x : ℝ × ℝ) :
    (bivariateExpPDF v₀ v₁ ρ x).toReal = bivariateExpPDFReal v₀ v₁ ρ x :=
  ENNReal.toReal_ofReal (bivariateExpPDFReal_nonneg v₀ v₁ ρ x)

/-- `bivariateExpPDF` vanishes when the first coordinate is nonpositive. -/
@[simp, grind =]
theorem bivariateExpPDF_of_nonpos_left (hx₁ : x.1 ≤ 0) : bivariateExpPDF v₀ v₁ ρ x = 0 := by
  rw [bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_of_nonpos_left hx₁, ENNReal.ofReal_zero]

/-- `bivariateExpPDF` vanishes when the second coordinate is nonpositive. -/
@[simp, grind =]
theorem bivariateExpPDF_of_nonpos_right (hx₂ : x.2 ≤ 0) : bivariateExpPDF v₀ v₁ ρ x = 0 := by
  rw [bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_of_nonpos_right hx₂, ENNReal.ofReal_zero]

/-- `bivariateExpPDF` vanishes when the first scale parameter is nonpositive. -/
@[simp, grind =]
theorem bivariateExpPDF_of_var_nonpos_left (hv₀ : v₀ ≤ 0) : bivariateExpPDF v₀ v₁ ρ x = 0 := by
  rw [bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_of_var_nonpos_left hv₀, ENNReal.ofReal_zero]

/-- `bivariateExpPDF` vanishes when the second scale parameter is nonpositive. -/
@[simp, grind =]
theorem bivariateExpPDF_of_var_nonpos_right (hv₁ : v₁ ≤ 0) : bivariateExpPDF v₀ v₁ ρ x = 0 := by
  rw [bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_of_var_nonpos_right hv₁, ENNReal.ofReal_zero]

/-- `bivariateExpPDF` vanishes when `|ρ| ≥ 1`. -/
@[simp, grind =]
theorem bivariateExpPDF_of_one_le_abs_corr (hρ : 1 ≤ |ρ|) : bivariateExpPDF v₀ v₁ ρ x = 0 := by
  rw [bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_of_one_le_abs_corr hρ, ENNReal.ofReal_zero]

/-- Symmetry of `bivariateExpPDF` under negating `ρ`. -/
@[simp, grind =]
theorem bivariateExpPDF_neg_corr (v₀ v₁ ρ : ℝ) (x : ℝ × ℝ) :
    bivariateExpPDF v₀ v₁ (-ρ) x = bivariateExpPDF v₀ v₁ ρ x := by
  rw [bivariateExpPDF_eq_ofReal, bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_neg_corr]

/-- The extended bivariate exponential density is Borel measurable in `x`. -/
@[fun_prop]
theorem measurable_bivariateExpPDF (v₀ v₁ ρ : ℝ) : Measurable (bivariateExpPDF v₀ v₁ ρ) :=
  (measurable_bivariateExpPDFReal v₀ v₁ ρ).ennreal_ofReal

/-- Kibble–Middleton bivariate exponential measure on `ℝ × ℝ` with marginal means `v₀, v₁ > 0`
and correlation parameter `|ρ| < 1`, defined as Lebesgue measure weighted by `bivariateExpPDF`. -/
def bivariateExpMeasure (v₀ v₁ ρ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (bivariateExpPDF v₀ v₁ ρ)

/-- Defining equation for `bivariateExpMeasure`. -/
theorem bivariateExpMeasure_def (v₀ v₁ ρ : ℝ) :
    bivariateExpMeasure v₀ v₁ ρ = volume.withDensity (bivariateExpPDF v₀ v₁ ρ) := rfl

/-- Rewriting `ρ` by `|ρ|` leaves `bivariateExpMeasure` unchanged. -/
theorem bivariateExpMeasure_abs_corr (v₀ v₁ ρ : ℝ) :
    bivariateExpMeasure v₀ v₁ |ρ| = bivariateExpMeasure v₀ v₁ ρ := by
  rw [bivariateExpMeasure_def, bivariateExpMeasure_def]
  congr 1; ext x
  rw [bivariateExpPDF_eq_ofReal, bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_abs_corr]

/-- Symmetry of `bivariateExpMeasure` under negating `ρ`. -/
@[simp, grind =]
theorem bivariateExpMeasure_neg_corr (v₀ v₁ ρ : ℝ) :
    bivariateExpMeasure v₀ v₁ (-ρ) = bivariateExpMeasure v₀ v₁ ρ := by
  rw [← bivariateExpMeasure_abs_corr, ← bivariateExpMeasure_abs_corr v₀ v₁ ρ, abs_neg]

/-- At zero correlation `ρ = 0`, `bivariateExpMeasure` equals the product of independent
exponential measures `(expMeasure v₀⁻¹).prod (expMeasure v₁⁻¹)`. -/
theorem bivariateExpMeasure_zero_corr (v₀ v₁ : ℝ) :
    bivariateExpMeasure v₀ v₁ 0 = (expMeasure v₀⁻¹).prod (expMeasure v₁⁻¹) := by
  by_cases hv : 0 < v₀ ∧ 0 < v₁
  · have hm₀ : Measurable (exponentialPDF v₀⁻¹) :=
      (measurable_exponentialPDFReal v₀⁻¹).ennreal_ofReal
    have hm₁ : Measurable (exponentialPDF v₁⁻¹) :=
      (measurable_exponentialPDFReal v₁⁻¹).ennreal_ofReal
    rw [bivariateExpMeasure_def, TauCeti.Probability.expMeasure_eq_withDensity,
      TauCeti.Probability.expMeasure_eq_withDensity, MeasureTheory.prod_withDensity hm₀ hm₁,
      ← Measure.volume_eq_prod]
    refine withDensity_congr_ae ?_
    have hae₁ : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
      rw [Measure.volume_eq_prod, ae_iff]
      rw [show {p : ℝ × ℝ | ¬ p.1 ≠ 0} = ({0} : Set ℝ) ×ˢ univ by ext p; simp, Measure.prod_prod]
      simp
    have hae₂ : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by
      rw [Measure.volume_eq_prod, ae_iff]
      rw [show {p : ℝ × ℝ | ¬ p.2 ≠ 0} = univ ×ˢ ({0} : Set ℝ) by ext p; simp, Measure.prod_prod]
      simp
    filter_upwards [hae₁, hae₂] with p hp₁ hp₂
    rcases lt_or_gt_of_ne hp₁ with h1 | h1
    · rw [bivariateExpPDF_of_nonpos_left h1.le, exponentialPDF_of_neg h1, zero_mul]
    · rcases lt_or_gt_of_ne hp₂ with h2 | h2
      · rw [bivariateExpPDF_of_nonpos_right h2.le, exponentialPDF_of_neg h2, mul_zero]
      · rw [bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_zero_corr hv.1 hv.2 h1 h2]
        have he₁ : ENNReal.ofReal (exponentialPDFReal v₀⁻¹ p.1) = exponentialPDF v₀⁻¹ p.1 := rfl
        have he₂ : ENNReal.ofReal (exponentialPDFReal v₁⁻¹ p.2) = exponentialPDF v₁⁻¹ p.2 := rfl
        rw [ENNReal.ofReal_mul (exponentialPDFReal_nonneg (inv_pos.mpr hv.1) p.1), he₁, he₂]
  · have hzero : bivariateExpPDF v₀ v₁ 0 = 0 := by
      ext p
      rcases not_and_or.mp hv with hv₀ | hv₁
      · exact bivariateExpPDF_of_var_nonpos_left (not_lt.mp hv₀)
      · exact bivariateExpPDF_of_var_nonpos_right (not_lt.mp hv₁)
    rw [bivariateExpMeasure_def, hzero, withDensity_zero]
    rcases not_and_or.mp hv with hv₀ | hv₁
    · rw [expMeasure_of_nonpos (inv_nonpos.mpr (not_lt.mp hv₀)), Measure.zero_prod]
    · rw [expMeasure_of_nonpos (inv_nonpos.mpr (not_lt.mp hv₁)), Measure.prod_zero]

end BivariateExpPDF

/-! ### 2. Proper Complex Gaussian Bridge -/

section GaussianBridge

private lemma corrCovMatrix2_corr_ratio {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (ρc : ℂ) :
    ‖corrCovMatrix2 v₀ v₁ ρc 0 1‖ / Real.sqrt (v₀ * v₁) = ‖ρc‖ := by
  have hsv : 0 < Real.sqrt (v₀ * v₁) := Real.sqrt_pos.mpr (mul_pos hv₀ hv₁)
  simp only [corrCovMatrix2_apply_zero_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hsv]
  field_simp [hsv.ne']

private lemma continuous_complex_polarCoord_symm : Continuous Complex.polarCoord.symm := by
  rw [show Complex.polarCoord.symm =
    fun p : ℝ × ℝ ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) from
    funext Complex.polarCoord_symm_apply]
  fun_prop

/-- Circle integral identity for the zeroth-order modified Bessel function `Real.besselI 0`. -/
theorem circleIntegral_exp_cos_sub (κ φ : ℝ) :
    ∫ θ in -π..π, Real.exp (κ * Real.cos (θ - φ)) = 2 * π * Real.besselI 0 κ := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (κ * Real.cos u)
  have hg_per : Function.Periodic g (2 * π) := fun u ↦ by simp [g, Real.cos_add_two_pi]
  have hcomp : ∫ θ in -π..π, g (θ - φ) = ∫ u in (-π - φ)..(π - φ), g u :=
    intervalIntegral.integral_comp_sub_right g φ
  have hper : ∫ u in (-π - φ)..(-π - φ + 2 * π), g u = ∫ u in (-π)..(-π + 2 * π), g u :=
    hg_per.intervalIntegral_add_eq (-π - φ) (-π)
  rw [show -π - φ + 2 * π = π - φ by ring, show -π + 2 * π = π by ring] at hper
  have hb : ∫ u in (-π)..π, g u = 2 * π * Real.besselI 0 κ := by
    simpa [g] using Real.integral_exp_mul_cos_mul_cos κ 0
  exact hcomp.trans (hper.trans hb)

private lemma setLIntegral_prod_Ioi_Ioo (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in polarCoord.target, f p =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, f (r, θ) := by
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hf.aemeasurable]

private lemma setLIntegral_prod_Ioi_Ioi (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), f p =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), f (u, v) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hf.aemeasurable]

private lemma re_dotProduct_inv_hermitianFin2 {v₀ v₁ : ℝ} (c : ℂ) (z : Fin 2 → ℂ) :
    (star z ⬝ᵥ (hermitianFin2 ((v₀, v₁), c))⁻¹ *ᵥ z).re =
      (v₀ * v₁ - ‖c‖ ^ 2)⁻¹ *
        (v₁ * ‖z 0‖ ^ 2 + v₀ * ‖z 1‖ ^ 2 - 2 * (star (z 0) * c * z 1).re) := by
  rw [inv_hermitianFin2, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    hermitianFin2_apply_zero_zero, hermitianFin2_apply_zero_one,
    hermitianFin2_apply_one_zero, hermitianFin2_apply_one_one, star_neg]
  have hns : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hns (z 0), hns (z 1)]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma polar_re_star_mul_mul (r₀ θ₀ r₁ θ₁ : ℝ) (c : ℂ) :
    (star (Complex.polarCoord.symm (r₀, θ₀)) * c *
        Complex.polarCoord.symm (r₁, θ₁)).re =
      ‖c‖ * r₀ * r₁ * Real.cos (θ₁ - (θ₀ - Complex.arg c)) := by
  have hc : c = (‖c‖ : ℂ) *
      ((Real.cos (Complex.arg c) : ℂ) + (Real.sin (Complex.arg c) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    exact (Complex.norm_mul_cos_add_sin_mul_I c).symm
  conv_lhs => rw [hc]
  simp only [Complex.polarCoord_symm_apply, RCLike.star_def, map_mul, Complex.conj_ofReal,
    map_add, Complex.conj_I, mul_neg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.cos_sub, Real.sin_sub]
  ring

private lemma lintegral_sq_Ioi {f : ℝ → ℝ≥0∞} :
    ∫⁻ u in Ioi (0 : ℝ), f u = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * f (r ^ 2) := by
  have him : (fun r : ℝ ↦ r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨r, hr, hru⟩ ↦ hru ▸ sq_pos_of_pos hr,
      fun hu ↦ ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * r) (Ioi 0) r :=
    fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt (s := Ioi 0)
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioi 0) := fun a ha b hb hab ↦ by
    nlinarith [mem_Ioi.mp ha, mem_Ioi.mp hb]
  conv_lhs => rw [← him]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [abs_of_pos (mul_pos two_pos (mem_Ioi.mp hr))]

private lemma map_norm_sq_properComplexGaussianMeasure_hermitianFin2 {v₀ v₁ : ℝ} {c : ℂ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hc : ‖c‖ ^ 2 < v₀ * v₁) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 (hermitianFin2 ((v₀, v₁), c))).map
        (fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)) =
      bivariateExpMeasure v₀ v₁ (‖c‖ / Real.sqrt (v₀ * v₁)) := by
  let C := hermitianFin2 ((v₀, v₁), c)
  have hC : C.PosDef := (posDef_hermitianFin2_iff _).mpr ⟨hv₀, hv₁, hc⟩
  let ρ : ℝ := ‖c‖ / Real.sqrt (v₀ * v₁)
  have hsv_pos : 0 < Real.sqrt (v₀ * v₁) := Real.sqrt_pos.mpr (mul_pos hv₀ hv₁)
  have hρ_nn : 0 ≤ ρ := div_nonneg (norm_nonneg c) hsv_pos.le
  have h1ρ : 1 - ρ ^ 2 = (v₀ * v₁ - ‖c‖ ^ 2) / (v₀ * v₁) := by
    simp only [ρ, div_pow, Real.sq_sqrt (mul_pos hv₀ hv₁).le]
    field_simp [(mul_pos hv₀ hv₁).ne']
  have h1ρ_pos : 0 < 1 - ρ ^ 2 := by rw [h1ρ]; exact div_pos (by linarith) (mul_pos hv₀ hv₁)
  have hρ_lt : |ρ| < 1 := by
    rw [abs_of_nonneg hρ_nn, div_lt_one hsv_pos]
    nlinarith [Real.sq_sqrt (mul_pos hv₀ hv₁).le, norm_nonneg c]
  have hdetC : C.det.re = (1 - ρ ^ 2) * v₀ * v₁ := by
    rw [re_det_hermitianFin2, h1ρ]
    field_simp [(mul_pos hv₀ hv₁).ne']
  let g : (Fin 2 → ℂ) → ℝ × ℝ := fun z ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)
  have hg : Measurable g := by fun_prop
  let e : (Fin 2 → ℂ) ≃ᵐ ℂ × ℂ := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℂ)
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℂ)).symm
  ext A hA
  rw [Measure.map_apply hg hA,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hC,
    withDensity_apply _ (hg hA), ← lintegral_indicator (hg hA),
    ← hmp.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod]
  let F : ℂ × ℂ → ℝ≥0∞ := fun q ↦
    (g ⁻¹' A).indicator (TauCeti.Probability.properComplexGaussianPDF 0 C) (e.symm q)
  have hF_meas : Measurable F :=
    ((TauCeti.Probability.measurable_properComplexGaussianPDF 0 C).indicator
      (hg hA)).comp e.symm.measurable
  change ∫⁻ q : ℂ × ℂ, F q ∂(volume.prod volume) = bivariateExpMeasure v₀ v₁ ρ A
  rw [lintegral_prod _ hF_meas.aemeasurable]
  have hpolar₀ : ∀ z₀ : ℂ, ∫⁻ z₁ : ℂ, F (z₀, z₁) =
      ∫⁻ p₁ in polarCoord.target, ENNReal.ofReal p₁.1 * F (z₀, Complex.polarCoord.symm p₁) :=
    fun z₀ ↦ by
      simpa only [smul_eq_mul] using
        (Complex.lintegral_comp_polarCoord_symm (fun z₁ ↦ F (z₀, z₁))).symm
  simp_rw [hpolar₀]
  rw [← Complex.lintegral_comp_polarCoord_symm (fun z₀ ↦
    ∫⁻ p₁ in polarCoord.target, ENNReal.ofReal p₁.1 * F (z₀, Complex.polarCoord.symm p₁))]
  simp_rw [smul_eq_mul]
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal q.1.1 * (ENNReal.ofReal q.2.1 *
      F (Complex.polarCoord.symm q.1, Complex.polarCoord.symm q.2))
  have hpc : Measurable Complex.polarCoord.symm := continuous_complex_polarCoord_symm.measurable
  have hG_meas : Measurable G :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).mul
        (hF_meas.comp ((hpc.comp measurable_fst).prodMk (hpc.comp measurable_snd))))
  have houter_meas : Measurable fun p₀ : ℝ × ℝ ↦
      ENNReal.ofReal p₀.1 * ∫⁻ p₁ in polarCoord.target,
        ENNReal.ofReal p₁.1 * F (Complex.polarCoord.symm p₀, Complex.polarCoord.symm p₁) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (Measurable.lintegral_prod_right'
        ((ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).mul
          (hF_meas.comp ((hpc.comp measurable_fst).prodMk (hpc.comp measurable_snd)))))
  rw [setLIntegral_prod_Ioi_Ioo _ houter_meas]
  have hsplit_inner : ∀ r₀ θ₀ : ℝ,
      ENNReal.ofReal r₀ * (∫⁻ p₁ in polarCoord.target,
          ENNReal.ofReal p₁.1 * F (Complex.polarCoord.symm (r₀, θ₀), Complex.polarCoord.symm p₁)) =
        ∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ θ₁ in Ioo (-π) π, G ((r₀, θ₀), (r₁, θ₁)) := by
    intro r₀ θ₀
    have hm_inner : Measurable fun p₁ : ℝ × ℝ ↦
        ENNReal.ofReal p₁.1 * F (Complex.polarCoord.symm (r₀, θ₀), Complex.polarCoord.symm p₁) :=
      (measurable_fst.ennreal_ofReal).mul (hF_meas.comp (measurable_const.prodMk hpc))
    rw [← lintegral_const_mul _ hm_inner]
    change ∫⁻ p₁ in polarCoord.target, G ((r₀, θ₀), p₁) = _
    exact setLIntegral_prod_Ioi_Ioo (fun p₁ ↦ G ((r₀, θ₀), p₁))
      (hG_meas.comp (measurable_const.prodMk measurable_id))
  simp_rw [hsplit_inner]
  have heval_θ₁ : ∀ r₀ ∈ Ioi (0 : ℝ), ∀ θ₀ : ℝ, ∀ r₁ ∈ Ioi (0 : ℝ),
      (∫⁻ θ₁ in Ioo (-π) π, G ((r₀, θ₀), (r₁, θ₁))) =
        A.indicator 1 (r₀ ^ 2, r₁ ^ 2) *
          ENNReal.ofReal (r₀ * r₁ * (π ^ 2 * C.det.re)⁻¹ *
            Real.exp (-((r₀ ^ 2 / v₀ + r₁ ^ 2 / v₁) / (1 - ρ ^ 2))) *
            (2 * π * Real.besselI 0
              (2 * |ρ| * Real.sqrt (r₀ ^ 2 * r₁ ^ 2) /
                ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁))))) := by
    intro r₀ hr₀ θ₀ r₁ hr₁
    have hr₀_pos : 0 < r₀ := mem_Ioi.mp hr₀
    have hr₁_pos : 0 < r₁ := mem_Ioi.mp hr₁
    let pref : ℝ := r₀ * r₁ * (π ^ 2 * C.det.re)⁻¹ *
      Real.exp (-((r₀ ^ 2 / v₀ + r₁ ^ 2 / v₁) / (1 - ρ ^ 2)))
    let κ : ℝ := 2 * |ρ| * Real.sqrt (r₀ ^ 2 * r₁ ^ 2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁))
    have hpref_nn : 0 ≤ pref := by
      have hdet_pos : 0 < C.det.re := by rw [hdetC]; positivity
      positivity
    have hκ_eq : κ = 2 * ‖c‖ * r₀ * r₁ / (v₀ * v₁ - ‖c‖ ^ 2) := by
      dsimp only [κ]
      rw [abs_of_nonneg hρ_nn, Real.sqrt_mul (sq_nonneg r₀), Real.sqrt_sq hr₀_pos.le,
        Real.sqrt_sq hr₁_pos.le, h1ρ]
      simp only [ρ]
      field_simp [hsv_pos.ne', (mul_pos hv₀ hv₁).ne', (sub_pos.mpr hc).ne']
      rw [Real.sq_sqrt (mul_pos hv₀ hv₁).le]
      ring
    have hrew : ∀ θ₁ : ℝ, G ((r₀, θ₀), (r₁, θ₁)) =
        (A.indicator 1 (r₀ ^ 2, r₁ ^ 2) * ENNReal.ofReal pref) *
          ENNReal.ofReal (Real.exp (κ * Real.cos (θ₁ - (θ₀ - Complex.arg c)))) := by
      intro θ₁
      let z₀ := Complex.polarCoord.symm (r₀, θ₀)
      let z₁ := Complex.polarCoord.symm (r₁, θ₁)
      have hz₀_sq : ‖z₀‖ ^ 2 = r₀ ^ 2 := by simp only [z₀, Complex.norm_polarCoord_symm, sq_abs]
      have hz₁_sq : ‖z₁‖ ^ 2 = r₁ ^ 2 := by simp only [z₁, Complex.norm_polarCoord_symm, sq_abs]
      have hg_eq : g (e.symm (z₀, z₁)) = (r₀ ^ 2, r₁ ^ 2) := by
        simp [g, e, hz₀_sq, hz₁_sq]
      have hpdf : TauCeti.Probability.properComplexGaussianPDF 0 C (e.symm (z₀, z₁)) =
          ENNReal.ofReal ((π ^ 2 * C.det.re)⁻¹ *
            Real.exp (-((r₀ ^ 2 / v₀ + r₁ ^ 2 / v₁) / (1 - ρ ^ 2))) *
            Real.exp (κ * Real.cos (θ₁ - (θ₀ - Complex.arg c)))) := by
        rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
        dsimp only
        rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 _ hC]
        congr 1
        simp only [Fintype.card_fin, sub_zero, div_eq_mul_inv, mul_comm _ (π ^ 2 * C.det.re)⁻¹]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        rw [re_dotProduct_inv_hermitianFin2 c]
        have hz0 : (e.symm (z₀, z₁)) 0 = z₀ := rfl
        have hz1 : (e.symm (z₀, z₁)) 1 = z₁ := rfl
        rw [hz0, hz1, hz₀_sq, hz₁_sq, polar_re_star_mul_mul r₀ θ₀ r₁ θ₁ c, hκ_eq, h1ρ]
        field_simp [hv₀.ne', hv₁.ne', (sub_pos.mpr hc).ne']
        ring
      by_cases hmem : (r₀ ^ 2, r₁ ^ 2) ∈ A
      · have hmem' : e.symm (z₀, z₁) ∈ g ⁻¹' A := by rw [mem_preimage, hg_eq]; exact hmem
        simp only [G, F]
        rw [indicator_of_mem hmem', indicator_of_mem hmem, Pi.one_apply, one_mul, hpdf,
          ← mul_assoc, ← ENNReal.ofReal_mul hr₀_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hpref_nn]
        congr 1; simp only [pref]; ring
      · have hmem' : e.symm (z₀, z₁) ∉ g ⁻¹' A := by rw [mem_preimage, hg_eq]; exact hmem
        simp only [G, F]
        rw [indicator_of_notMem hmem', indicator_of_notMem hmem]
        simp
    simp_rw [hrew]
    have hm_exp : Measurable fun θ₁ : ℝ ↦
        ENNReal.ofReal (Real.exp (κ * Real.cos (θ₁ - (θ₀ - Complex.arg c)))) :=
      (by fun_prop : Measurable fun θ₁ : ℝ ↦
        Real.exp (κ * Real.cos (θ₁ - (θ₀ - Complex.arg c)))).ennreal_ofReal
    rw [lintegral_const_mul _ hm_exp]
    have hcirc : ∫⁻ θ₁ in Ioo (-π) π,
          ENNReal.ofReal (Real.exp (κ * Real.cos (θ₁ - (θ₀ - Complex.arg c)))) =
        ENNReal.ofReal (2 * π * Real.besselI 0 κ) := by
      have hc_cont : Continuous
          fun θ₁ : ℝ ↦ Real.exp (κ * Real.cos (θ₁ - (θ₀ - Complex.arg c))) := by fun_prop
      have hint_exp : IntegrableOn
          (fun θ₁ : ℝ ↦ Real.exp (κ * Real.cos (θ₁ - (θ₀ - Complex.arg c)))) (Ioc (-π) π) :=
        hc_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint_exp
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
        circleIntegral_exp_cos_sub κ (θ₀ - Complex.arg c)]
    rw [hcirc, mul_assoc, ← ENNReal.ofReal_mul hpref_nn]
  have houter_eval : ∀ r₀ ∈ Ioi (0 : ℝ),
      (∫⁻ θ₀ in Ioo (-π) π, ∫⁻ r₁ in Ioi (0 : ℝ),
          ∫⁻ θ₁ in Ioo (-π) π, G ((r₀, θ₀), (r₁, θ₁))) =
        ∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal (2 * r₀) * (ENNReal.ofReal (2 * r₁) *
          (A.indicator 1 (r₀ ^ 2, r₁ ^ 2) * bivariateExpPDF v₀ v₁ ρ (r₀ ^ 2, r₁ ^ 2))) := by
    intro r₀ hr₀
    have hr₀_pos : 0 < r₀ := mem_Ioi.mp hr₀
    let H : ℝ → ℝ≥0∞ := fun r₁ ↦ A.indicator 1 (r₀ ^ 2, r₁ ^ 2) *
      ENNReal.ofReal (r₀ * r₁ * (π ^ 2 * C.det.re)⁻¹ *
        Real.exp (-((r₀ ^ 2 / v₀ + r₁ ^ 2 / v₁) / (1 - ρ ^ 2))) *
        (2 * π * Real.besselI 0
          (2 * |ρ| * Real.sqrt (r₀ ^ 2 * r₁ ^ 2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁)))))
    have hinner_eq : ∀ θ₀ : ℝ,
        (∫⁻ r₁ in Ioi (0 : ℝ), ∫⁻ θ₁ in Ioo (-π) π, G ((r₀, θ₀), (r₁, θ₁))) =
          ∫⁻ r₁ in Ioi (0 : ℝ), H r₁ := fun θ₀ ↦
      setLIntegral_congr_fun measurableSet_Ioi fun r₁ hr₁ ↦ heval_θ₁ r₀ hr₀ θ₀ r₁ hr₁
    simp_rw [hinner_eq]
    rw [setLIntegral_const, Real.volume_Ioo, show π - -π = 2 * π by ring,
      mul_comm _ (ENNReal.ofReal (2 * π))]
    have hH_meas : Measurable H := by
      have hm_ind : Measurable fun r₁ : ℝ ↦ A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r₀ ^ 2, r₁ ^ 2) :=
        (measurable_one.indicator hA).comp (measurable_const.prodMk (by fun_prop))
      have hm_bessel : Measurable fun r₁ : ℝ ↦ Real.besselI 0
          (2 * |ρ| * Real.sqrt (r₀ ^ 2 * r₁ ^ 2) / ((1 - ρ ^ 2) * Real.sqrt (v₀ * v₁))) :=
        Real.measurable_besselI.comp (measurable_const.prodMk (by fun_prop))
      exact hm_ind.mul (ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun r₁ : ℝ ↦
        r₀ * r₁ * (π ^ 2 * C.det.re)⁻¹ *
          Real.exp (-((r₀ ^ 2 / v₀ + r₁ ^ 2 / v₁) / (1 - ρ ^ 2)))).mul
        (measurable_const.mul hm_bessel)))
    rw [← lintegral_const_mul _ hH_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r₁ hr₁ ↦ ?_
    have hr₁_pos : 0 < r₁ := mem_Ioi.mp hr₁
    dsimp only [H]
    rw [mul_left_comm (ENNReal.ofReal (2 * π)) (A.indicator 1 (r₀ ^ 2, r₁ ^ 2)),
      mul_left_comm (ENNReal.ofReal (2 * r₁)) (A.indicator 1 (r₀ ^ 2, r₁ ^ 2)),
      mul_left_comm (ENNReal.ofReal (2 * r₀)) (A.indicator 1 (r₀ ^ 2, r₁ ^ 2))]
    congr 1
    rw [bivariateExpPDF_eq_ofReal,
      bivariateExpPDFReal_of_pos hv₀ hv₁ hρ_lt (sq_pos_of_pos hr₀_pos) (sq_pos_of_pos hr₁_pos),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * π),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r₁),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r₀)]
    congr 1
    rw [hdetC]
    field_simp [Real.pi_ne_zero, h1ρ_pos.ne', hv₀.ne', hv₁.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi houter_eval]
  have hr₁_elim : ∀ r₀ ∈ Ioi (0 : ℝ),
      (∫⁻ r₁ in Ioi (0 : ℝ), ENNReal.ofReal (2 * r₀) * (ENNReal.ofReal (2 * r₁) *
          (A.indicator 1 (r₀ ^ 2, r₁ ^ 2) * bivariateExpPDF v₀ v₁ ρ (r₀ ^ 2, r₁ ^ 2)))) =
        ENNReal.ofReal (2 * r₀) * (∫⁻ u₁ in Ioi (0 : ℝ),
          A.indicator 1 (r₀ ^ 2, u₁) * bivariateExpPDF v₀ v₁ ρ (r₀ ^ 2, u₁)) := by
    intro r₀ _
    have hm_r₁ : Measurable fun r₁ : ℝ ↦ ENNReal.ofReal (2 * r₁) *
        (A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r₀ ^ 2, r₁ ^ 2) *
          bivariateExpPDF v₀ v₁ ρ (r₀ ^ 2, r₁ ^ 2)) :=
      ((by fun_prop : Measurable fun r₁ : ℝ ↦ 2 * r₁).ennreal_ofReal).mul
        (((measurable_one.indicator hA).mul (measurable_bivariateExpPDF v₀ v₁ ρ)).comp
          (measurable_const.prodMk (by fun_prop)))
    rw [lintegral_const_mul _ hm_r₁,
      ← lintegral_sq_Ioi (f := fun u₁ ↦
        A.indicator 1 (r₀ ^ 2, u₁) * bivariateExpPDF v₀ v₁ ρ (r₀ ^ 2, u₁))]
  have hm_prod : Measurable fun x : ℝ × ℝ ↦
      A.indicator (1 : ℝ × ℝ → ℝ≥0∞) x * bivariateExpPDF v₀ v₁ ρ x :=
    (measurable_one.indicator hA).mul (measurable_bivariateExpPDF v₀ v₁ ρ)
  have hind_eq : (fun x : ℝ × ℝ ↦ A.indicator (1 : ℝ × ℝ → ℝ≥0∞) x * bivariateExpPDF v₀ v₁ ρ x) =
      A.indicator (bivariateExpPDF v₀ v₁ ρ) := by
    ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [setLIntegral_congr_fun measurableSet_Ioi hr₁_elim,
    ← lintegral_sq_Ioi (f := fun u₀ ↦ ∫⁻ u₁ in Ioi (0 : ℝ),
      A.indicator 1 (u₀, u₁) * bivariateExpPDF v₀ v₁ ρ (u₀, u₁)),
    ← setLIntegral_prod_Ioi_Ioi (fun x : ℝ × ℝ ↦
      A.indicator (1 : ℝ × ℝ → ℝ≥0∞) x * bivariateExpPDF v₀ v₁ ρ x) hm_prod,
    hind_eq, bivariateExpMeasure_def, withDensity_apply _ hA, ← lintegral_indicator hA]
  refine setLIntegral_eq_of_support_subset fun x hx ↦ ?_
  by_contra hnot
  apply hx
  rw [mem_prod, mem_Ioi, mem_Ioi, not_and_or] at hnot
  rcases hnot with hx₁ | hx₂
  · simp [bivariateExpPDF_of_nonpos_left (not_lt.mp hx₁)]
  · simp [bivariateExpPDF_of_nonpos_right (not_lt.mp hx₂)]

/-- **Kibble–Middleton Gaussian bridge**: for any `2 × 2` positive-definite complex covariance
matrix `C`, the squared moduli `(‖Z 0‖ ^ 2, ‖Z 1‖ ^ 2)` of `Z ∼ 𝒞𝒩(0, C)` follow the
Kibble–Middleton bivariate exponential law with marginal scales `(C 0 0).re`, `(C 1 1).re` and
correlation magnitude `‖C 0 1‖ / √((C 0 0).re * (C 1 1).re)`. -/
theorem map_norm_sq_properComplexGaussianMeasure_finTwo {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C.PosDef) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 C).map
        (fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)) =
      bivariateExpMeasure (C 0 0).re (C 1 1).re
        (‖C 0 1‖ / Real.sqrt ((C 0 0).re * (C 1 1).re)) := by
  have hCeq := eq_hermitianFin2_of_isHermitian hC.isHermitian
  have hpd : IsComplexPosDef2 (((C 0 0).re, (C 1 1).re), C 0 1) :=
    (posDef_hermitianFin2_iff _).mp (hCeq ▸ hC)
  conv_lhs => rw [hCeq]
  exact map_norm_sq_properComplexGaussianMeasure_hermitianFin2 hpd.1 hpd.2.1 hpd.2.2

/-- Specialization of `map_norm_sq_properComplexGaussianMeasure_finTwo` to the
correlation-parametrized covariance matrix `corrCovMatrix2 v₀ v₁ ρc`. -/
theorem map_norm_sq_properComplexGaussianMeasure_corrCovMatrix2 {v₀ v₁ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) {ρc : ℂ} (hρ : ‖ρc‖ < 1) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
        (corrCovMatrix2 v₀ v₁ ρc)).map (fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)) =
      bivariateExpMeasure v₀ v₁ ‖ρc‖ := by
  have hC : (corrCovMatrix2 v₀ v₁ ρc).PosDef :=
    (posDef_corrCovMatrix2_iff v₀ v₁ ρc).mpr ⟨hv₀, hv₁, hρ⟩
  have h := map_norm_sq_properComplexGaussianMeasure_finTwo hC
  simp only [corrCovMatrix2_apply_zero_zero, corrCovMatrix2_apply_one_one,
    Complex.ofReal_re] at h
  rwa [corrCovMatrix2_corr_ratio hv₀ hv₁ ρc] at h

/-- Any random vector `Z ∼ 𝒞𝒩(0, C)` with `C.PosDef` has squared moduli `(‖Z ω 0‖ ^ 2, ‖Z ω 1‖ ^ 2)`
distributed according to `bivariateExpMeasure`. -/
theorem HasLaw.norm_sq_bivariateExpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Fin 2 → ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.PosDef)
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 C) P) :
    HasLaw (fun ω ↦ (‖Z ω 0‖ ^ 2, ‖Z ω 1‖ ^ 2))
      (bivariateExpMeasure (C 0 0).re (C 1 1).re
        (‖C 0 1‖ / Real.sqrt ((C 0 0).re * (C 1 1).re))) P :=
  (HasLaw.mk (by fun_prop : Measurable fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)).aemeasurable
    (map_norm_sq_properComplexGaussianMeasure_finTwo hC)).comp hZ

/-- For `0 < v₀`, `0 < v₁`, and `|ρ| < 1`, `bivariateExpMeasure v₀ v₁ ρ` is a Borel probability
measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_bivariateExpMeasure {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) :
    IsProbabilityMeasure (bivariateExpMeasure v₀ v₁ ρ) := by
  have hnorm : ‖(ρ : ℂ)‖ = |ρ| := by simp
  have hmap := map_norm_sq_properComplexGaussianMeasure_corrCovMatrix2 hv₀ hv₁ (hnorm ▸ hρ)
  rw [hnorm, bivariateExpMeasure_abs_corr] at hmap
  rw [← hmap]
  exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)).aemeasurable).mpr
    inferInstance

/-- `bivariateExpMeasure v₀ v₁ ρ` is a Borel probability measure if and only if `0 < v₀`,
`0 < v₁`, and `|ρ| < 1`. -/
theorem isProbabilityMeasure_bivariateExpMeasure_iff {v₀ v₁ ρ : ℝ} :
    IsProbabilityMeasure (bivariateExpMeasure v₀ v₁ ρ) ↔ 0 < v₀ ∧ 0 < v₁ ∧ |ρ| < 1 := by
  refine ⟨fun hp ↦ ?_, fun ⟨hv₀, hv₁, hρ⟩ ↦ isProbabilityMeasure_bivariateExpMeasure hv₀ hv₁ hρ⟩
  by_contra h
  have hz : bivariateExpPDF v₀ v₁ ρ = 0 := by
    ext x
    rw [bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_def,
      ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1⟩, ENNReal.ofReal_zero]; rfl
  have hu : (0 : Measure (ℝ × ℝ)) Set.univ = 1 := by
    simpa [bivariateExpMeasure_def, hz] using @measure_univ _ _ _ hp
  simp at hu

private lemma map_coord_norm_sq_corrCovMatrix2 {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (i : Fin 2) (hfi : ∀ z : Fin 2 → ℂ, f (‖z 0‖ ^ 2, ‖z 1‖ ^ 2) = ‖z i‖ ^ 2) :
    (bivariateExpMeasure v₀ v₁ ρ).map f = expMeasure ((corrCovMatrix2 v₀ v₁ (ρ : ℂ) i i).re)⁻¹ := by
  have hnorm : ‖(ρ : ℂ)‖ = |ρ| := by simp
  have hmap := map_norm_sq_properComplexGaussianMeasure_corrCovMatrix2 hv₀ hv₁ (hnorm ▸ hρ)
  rw [hnorm, bivariateExpMeasure_abs_corr] at hmap
  have hC : (corrCovMatrix2 v₀ v₁ (ρ : ℂ)).PosDef :=
    (posDef_corrCovMatrix2_iff v₀ v₁ (ρ : ℂ)).mpr ⟨hv₀, hv₁, hnorm ▸ hρ⟩
  have hpos : 0 < (corrCovMatrix2 v₀ v₁ (ρ : ℂ) i i).re := by
    fin_cases i
    · simpa [corrCovMatrix2_apply_zero_zero, Complex.ofReal_re] using hv₀
    · simpa [corrCovMatrix2_apply_one_one, Complex.ofReal_re] using hv₁
  rw [← hmap, Measure.map_map hf (by fun_prop)]
  have hi := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin 2 → ℂ) hC.posSemidef i
  simp only [Pi.zero_apply, sub_zero] at hi
  rw [show f ∘ (fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)) = fun z ↦ ‖z i‖ ^ 2 from funext hfi,
    hi, TauCeti.Probability.expMeasure_map_const_mul hpos, one_div]

/-- The first marginal of `bivariateExpMeasure v₀ v₁ ρ` is `expMeasure v₀⁻¹`. -/
theorem map_fst_bivariateExpMeasure {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) :
    (bivariateExpMeasure v₀ v₁ ρ).map Prod.fst = expMeasure v₀⁻¹ := by
  simpa [corrCovMatrix2_apply_zero_zero, Complex.ofReal_re] using
    map_coord_norm_sq_corrCovMatrix2 hv₀ hv₁ hρ Prod.fst measurable_fst 0 (fun _ ↦ rfl)

/-- The second marginal of `bivariateExpMeasure v₀ v₁ ρ` is `expMeasure v₁⁻¹`. -/
theorem map_snd_bivariateExpMeasure {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) :
    (bivariateExpMeasure v₀ v₁ ρ).map Prod.snd = expMeasure v₁⁻¹ := by
  simpa [corrCovMatrix2_apply_one_one, Complex.ofReal_re] using
    map_coord_norm_sq_corrCovMatrix2 hv₀ hv₁ hρ Prod.snd measurable_snd 1 (fun _ ↦ rfl)

/-- Total `lintegral` of `bivariateExpPDF v₀ v₁ ρ` equals `1` on the valid parameter domain. -/
theorem lintegral_bivariateExpPDF_eq_one {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) :
    ∫⁻ x : ℝ × ℝ, bivariateExpPDF v₀ v₁ ρ x = 1 := by
  have hprob := isProbabilityMeasure_bivariateExpMeasure hv₀ hv₁ hρ
  have h : bivariateExpMeasure v₀ v₁ ρ Set.univ = 1 := @measure_univ _ _ _ hprob
  rwa [bivariateExpMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- Total Bochner integral of `bivariateExpPDFReal v₀ v₁ ρ` equals `1` on the valid parameter
domain. -/
theorem integral_bivariateExpPDFReal_eq_one {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) :
    ∫ x : ℝ × ℝ, bivariateExpPDFReal v₀ v₁ ρ x = 1 := by
  simp_rw [← toReal_bivariateExpPDF]
  rw [integral_toReal (measurable_bivariateExpPDF v₀ v₁ ρ).aemeasurable
      (ae_of_all _ fun x ↦ by rw [bivariateExpPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top),
    lintegral_bivariateExpPDF_eq_one hv₀ hv₁ hρ, ENNReal.toReal_one]

/-- The real-valued bivariate exponential density is Lebesgue integrable for all parameters. -/
theorem integrable_bivariateExpPDFReal (v₀ v₁ ρ : ℝ) :
    Integrable (bivariateExpPDFReal v₀ v₁ ρ) := by
  by_cases h : 0 < v₀ ∧ 0 < v₁ ∧ |ρ| < 1
  · exact Integrable.of_integral_ne_zero
      (by rw [integral_bivariateExpPDFReal_eq_one h.1 h.2.1 h.2.2]; exact one_ne_zero)
  · have hz : bivariateExpPDFReal v₀ v₁ ρ = 0 := funext fun _ ↦
      ite_eq_right fun hp ↦ h ⟨hp.1, hp.2.1, hp.2.2.1⟩
    rw [hz]; exact integrable_zero _ _ _

/-- The identity map on `(ℝ × ℝ, bivariateExpMeasure v₀ v₁ ρ)` admits a Lebesgue PDF. -/
theorem hasPDF_bivariateExpMeasure (v₀ v₁ ρ : ℝ) :
    HasPDF (id : ℝ × ℝ → ℝ × ℝ) (bivariateExpMeasure v₀ v₁ ρ) volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_bivariateExpPDF v₀ v₁ ρ).aemeasurable
    (by rw [← bivariateExpMeasure_def]; exact HasLaw.id)

end GaussianBridge

/-! ### 3. Order-Comparison Tail Probability -/

section ComparisonProb

/-- Closed-form comparison probability `ℙ(X₀ > X₁)` for Kibble–Middleton bivariate exponential
variables `(X₀, X₁) ∼ bivariateExpMeasure v₀ v₁ ρ`:
`2⁻¹ * (1 - (v₁ - v₀) / √((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2))`. -/
def bivariateExpComparisonProb (v₀ v₁ ρ : ℝ) : ℝ :=
  2⁻¹ * (1 - (v₁ - v₀) / Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2))

/-- Defining equation for `bivariateExpComparisonProb`. -/
theorem bivariateExpComparisonProb_def (v₀ v₁ ρ : ℝ) :
    bivariateExpComparisonProb v₀ v₁ ρ =
      2⁻¹ * (1 - (v₁ - v₀) / Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2)) := rfl

/-- Rewriting `ρ` by `|ρ|` leaves `bivariateExpComparisonProb` unchanged. -/
theorem bivariateExpComparisonProb_abs_corr (v₀ v₁ ρ : ℝ) :
    bivariateExpComparisonProb v₀ v₁ |ρ| = bivariateExpComparisonProb v₀ v₁ ρ := by
  simp only [bivariateExpComparisonProb_def, sq_abs]

/-- At zero correlation `ρ = 0`, `bivariateExpComparisonProb` reduces to `(1 + v₁ / v₀)⁻¹` for
positive scales `v₀, v₁ > 0`. -/
@[simp, grind =]
theorem bivariateExpComparisonProb_zero_corr {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) :
    bivariateExpComparisonProb v₀ v₁ 0 = (1 + v₁ / v₀)⁻¹ := by
  rw [bivariateExpComparisonProb_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    Real.sqrt_sq (add_pos hv₀ hv₁).le]
  field_simp [hv₀.ne', (add_pos hv₀ hv₁).ne']; ring

/-- For equal marginal variances `v₀ = v₁ = v`, `bivariateExpComparisonProb v v ρ = 1 / 2`. -/
@[simp, grind =]
theorem bivariateExpComparisonProb_eq_var (v ρ : ℝ) :
    bivariateExpComparisonProb v v ρ = 1 / 2 := by
  rw [bivariateExpComparisonProb_def]; simp [one_div]

private lemma comparison_radicand_identity (v₀ v₁ ρ : ℝ) :
    (v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2 = (v₁ - v₀) ^ 2 + 4 * v₀ * v₁ * (1 - ρ ^ 2) := by
  ring

private lemma abs_sub_lt_sqrt_comparison_radicand {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) :
    |v₁ - v₀| < Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hlt : |v₁ - v₀| ^ 2 < (v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2 := by
    rw [comparison_radicand_identity, sq_abs]
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (mul_pos hv₀ hv₁)) h1ρ]
  exact Real.lt_sqrt_of_sq_lt hlt

/-- Strict positivity of `bivariateExpComparisonProb v₀ v₁ ρ` on the valid domain. -/
theorem bivariateExpComparisonProb_pos {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) :
    0 < bivariateExpComparisonProb v₀ v₁ ρ := by
  have hlt := abs_sub_lt_sqrt_comparison_radicand hv₀ hv₁ hρ
  have hsqrt_pos : 0 < Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2) :=
    (abs_nonneg _).trans_lt hlt
  have hdiv : (v₁ - v₀) / Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2) < 1 :=
    (div_lt_one hsqrt_pos).mpr ((le_abs_self _).trans_lt hlt)
  rw [bivariateExpComparisonProb_def]; linarith

/-- `bivariateExpComparisonProb v₀ v₁ ρ < 1` on the valid domain. -/
theorem bivariateExpComparisonProb_lt_one {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) :
    bivariateExpComparisonProb v₀ v₁ ρ < 1 := by
  have hlt := abs_sub_lt_sqrt_comparison_radicand hv₀ hv₁ hρ
  have hsqrt_pos : 0 < Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2) :=
    (abs_nonneg _).trans_lt hlt
  have hneg : -1 < (v₁ - v₀) / Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2) := by
    rw [lt_div_iff₀ hsqrt_pos]; linarith [neg_abs_le (v₁ - v₀)]
  rw [bivariateExpComparisonProb_def]; linarith

/-- For `0 < v₀ < v₁`, `r ↦ bivariateExpComparisonProb v₀ v₁ r` is strictly decreasing on
`[0, 1)`. -/
theorem strictAntiOn_bivariateExpComparisonProb {v₀ v₁ : ℝ} (hv₀ : 0 < v₀) (hv01 : v₀ < v₁) :
    StrictAntiOn (bivariateExpComparisonProb v₀ v₁) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hr12
  have hv₁ : 0 < v₁ := hv₀.trans hv01
  have hr2_sq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [hr₁.1, hr₂.1]
  have hrad2_pos : 0 < (v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * r₂ ^ 2 := by
    rw [comparison_radicand_identity]
    have h1r2 := one_sub_sq_pos_of_abs_lt_one (abs_lt.mpr ⟨by linarith [hr₂.1], hr₂.2⟩)
    positivity
  have hrad_lt : (v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * r₂ ^ 2 < (v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * r₁ ^ 2 := by
    nlinarith [mul_pos hv₀ hv₁]
  have hsqrt_pos : 0 < Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * r₂ ^ 2) :=
    Real.sqrt_pos.mpr hrad2_pos
  have hsqrt_lt : Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * r₂ ^ 2) <
      Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * r₁ ^ 2) :=
    Real.sqrt_lt_sqrt hrad2_pos.le hrad_lt
  have hfrac := div_lt_div_of_pos_left (sub_pos.mpr hv01) hsqrt_pos hsqrt_lt
  rw [bivariateExpComparisonProb_def, bivariateExpComparisonProb_def]; linarith

/-- When `0 < v₀ < v₁` and `0 < |ρ| < 1`, correlation strictly reduces the comparison probability
below its independent baseline `(1 + v₁ / v₀)⁻¹`. -/
theorem bivariateExpComparisonProb_lt_inv_one_add_div {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv01 : v₀ < v₁) (hρ_pos : 0 < |ρ|) (hρ_lt : |ρ| < 1) :
    bivariateExpComparisonProb v₀ v₁ ρ < (1 + v₁ / v₀)⁻¹ := by
  rw [← bivariateExpComparisonProb_abs_corr,
    ← bivariateExpComparisonProb_zero_corr hv₀ (hv₀.trans hv01)]
  exact strictAntiOn_bivariateExpComparisonProb hv₀ hv01
    ⟨le_rfl, zero_lt_one⟩ ⟨abs_nonneg ρ, hρ_lt⟩ hρ_pos

/-- Perturbation bound relative to the independent baseline `(1 + v₁ / v₀)⁻¹`. -/
theorem abs_bivariateExpComparisonProb_sub_inv_le {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) :
    |bivariateExpComparisonProb v₀ v₁ ρ - (1 + v₁ / v₀)⁻¹| ≤
      ρ ^ 2 / (2 * Real.sqrt (1 - ρ ^ 2)) := by
  let S : ℝ := v₀ + v₁
  let r : ℝ := Real.sqrt (S ^ 2 - 4 * v₀ * v₁ * ρ ^ 2)
  have hS_pos : 0 < S := add_pos hv₀ hv₁
  have hr_gt_abs : |v₁ - v₀| < r := abs_sub_lt_sqrt_comparison_radicand hv₀ hv₁ hρ
  have hr_pos : 0 < r := (abs_nonneg _).trans_lt hr_gt_abs
  have hrs_pos : 0 < r + S := add_pos hr_pos hS_pos
  have hr_sq : r ^ 2 = S ^ 2 - 4 * v₀ * v₁ * ρ ^ 2 := by
    refine Real.sq_sqrt ?_; rw [comparison_radicand_identity]
    have := one_sub_sq_pos_of_abs_lt_one hρ; positivity
  have hdiff : bivariateExpComparisonProb v₀ v₁ ρ - (1 + v₁ / v₀)⁻¹ =
      -(2 * (v₁ - v₀) * v₀ * v₁ * ρ ^ 2) / (S * r * (r + S)) := by
    have hbase : (1 + v₁ / v₀)⁻¹ = 2⁻¹ * (1 - (v₁ - v₀) / S) := by
      simp only [S]; field_simp [hv₀.ne', hS_pos.ne']; ring
    have hrat : r - S = (-4 * v₀ * v₁ * ρ ^ 2) / (r + S) := by
      rw [eq_div_iff hrs_pos.ne']; linarith [hr_sq]
    rw [bivariateExpComparisonProb_def, hbase]
    change 2⁻¹ * (1 - (v₁ - v₀) / r) - 2⁻¹ * (1 - (v₁ - v₀) / S) = _
    calc 2⁻¹ * (1 - (v₁ - v₀) / r) - 2⁻¹ * (1 - (v₁ - v₀) / S)
        = (v₁ - v₀) / 2 * (r - S) / (S * r) := by field_simp [hS_pos.ne', hr_pos.ne']; ring
      _ = (v₁ - v₀) / 2 * ((-4 * v₀ * v₁ * ρ ^ 2) / (r + S)) / (S * r) := by rw [hrat]
      _ = -(2 * (v₁ - v₀) * v₀ * v₁ * ρ ^ 2) / (S * r * (r + S)) := by
          field_simp [hS_pos.ne', hr_pos.ne', hrs_pos.ne']; ring
  have habs_diff : |bivariateExpComparisonProb v₀ v₁ ρ - (1 + v₁ / v₀)⁻¹| =
      (2 * |v₁ - v₀| * v₀ * v₁ * ρ ^ 2) / (S * r * (r + S)) := by
    rw [hdiff, abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos hS_pos hr_pos) hrs_pos)]
    congr 1; simp only [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hv₀,
      abs_of_pos hv₁, abs_sq]
  have hhalf : (2 * |v₁ - v₀| * v₀ * v₁ * ρ ^ 2) / (S * r * (r + S)) ≤ ρ ^ 2 / 2 := by
    rw [div_le_div_iff₀ (mul_pos (mul_pos hS_pos hr_pos) hrs_pos) two_pos]
    have hamgm : 4 * v₀ * v₁ ≤ S ^ 2 := by simp only [S]; nlinarith [sq_nonneg (v₀ - v₁)]
    have h1a : 2 * |v₁ - v₀| * v₀ * v₁ ≤ 2 * r * v₀ * v₁ := by
      have hmul : |v₁ - v₀| ≤ r := hr_gt_abs.le; nlinarith [mul_pos hv₀ hv₁]
    have h1 : 2 * |v₁ - v₀| * v₀ * v₁ ≤ r * (S ^ 2 / 2) := by nlinarith [hr_pos]
    have h2 : r * S ^ 2 ≤ S * r * (r + S) := by nlinarith [mul_pos hr_pos hS_pos]
    nlinarith [sq_nonneg ρ]
  have h1ρ_pos : 0 < 1 - ρ ^ 2 := one_sub_sq_pos_of_abs_lt_one hρ
  have hsqrt_le : Real.sqrt (1 - ρ ^ 2) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [sq_nonneg ρ]⟩
  have hstep : ρ ^ 2 / 2 ≤ ρ ^ 2 / (2 * Real.sqrt (1 - ρ ^ 2)) := by
    rw [div_le_div_iff₀ two_pos (mul_pos two_pos (Real.sqrt_pos.mpr h1ρ_pos))]
    nlinarith [sq_nonneg ρ]
  exact habs_diff ▸ hhalf.trans hstep

private lemma exists_orth_diag_fin_two {a b c lam : ℝ}
    (hsq : (a - b) ^ 2 + 4 * c ^ 2 = (2 * lam) ^ 2) :
    ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧
      (a - b) / 2 * (u ^ 2 - v ^ 2) + 2 * c * u * v = lam ∧
      c * (u ^ 2 - v ^ 2) - 2 * ((a - b) / 2) * u * v = 0 := by
  set d : ℝ := (a - b) / 2
  have hdc : d ^ 2 + c ^ 2 = lam ^ 2 := by
    have h2 : (2 * d) ^ 2 + 4 * c ^ 2 = (2 * lam) ^ 2 := by
      rw [show 2 * d = a - b by simp only [d]; ring]; exact hsq
    linarith
  by_cases hlam : lam = 0
  · subst hlam
    refine ⟨1, 0, by norm_num, by simp [d, show d = 0 by nlinarith, show c = 0 by nlinarith],
      by simp [d, show d = 0 by nlinarith, show c = 0 by nlinarith]⟩
  · have hunit : (d / lam) ^ 2 + (c / lam) ^ 2 = 1 := by field_simp [hlam]; exact hdc
    by_cases hneg : d / lam = -1
    · have hc0 : c = 0 := by
        have : (c / lam) ^ 2 = 0 := by linarith [hunit, show (d / lam) ^ 2 = 1 by rw [hneg]; ring]
        exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp this)).resolve_right hlam
      have hdlam : d = -lam := by rw [div_eq_iff hlam] at hneg; linarith
      refine ⟨0, 1, by norm_num, ?_, ?_⟩ <;> simp [d, hc0, hdlam]
    · have hdle : (d / lam) ^ 2 ≤ 1 := by linarith [sq_nonneg (c / lam), hunit]
      have hgt : -1 < d / lam := lt_of_not_ge fun h ↦ hneg (by nlinarith)
      have hpos : 0 < (1 + d / lam) / 2 := by linarith
      let u : ℝ := Real.sqrt ((1 + d / lam) / 2)
      let v : ℝ := (c / lam) / (2 * u)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hpos
      have husq : u ^ 2 = (1 + d / lam) / 2 := Real.sq_sqrt hpos.le
      have hvsq : v ^ 2 = (1 - d / lam) / 2 := by
        have hc2 : (c / lam) ^ 2 = (1 - d / lam) * (1 + d / lam) := by linarith [hunit]
        have h1p : 1 + d / lam ≠ 0 := by linarith
        have hld : lam + d ≠ 0 := by intro h; apply h1p; field_simp [hlam]; linarith
        calc v ^ 2 = (c / lam) ^ 2 / (4 * u ^ 2) := by simp only [v]; ring
          _ = ((1 - d / lam) * (1 + d / lam)) / (4 * ((1 + d / lam) / 2)) := by rw [hc2, husq]
          _ = (1 - d / lam) / 2 := by field_simp [hlam, hld]; ring
      have huv_sum : u ^ 2 + v ^ 2 = 1 := by linarith [husq, hvsq]
      have huv_diff : u ^ 2 - v ^ 2 = d / lam := by linarith [husq, hvsq]
      have h2uv : 2 * u * v = c / lam := by simp only [v]; field_simp [hu_pos.ne']
      refine ⟨u, v, huv_sum, ?_, ?_⟩
      · rw [huv_diff, show 2 * c * u * v = c * (2 * u * v) by ring, h2uv]
        field_simp [hlam]; exact hdc
      · rw [huv_diff, show 2 * d * u * v = d * (2 * u * v) by ring, h2uv]; ring

private lemma exists_unit_phase (z : ℂ) :
    ∃ ω : ℂ, star ω * ω = 1 ∧ ω * star ω = 1 ∧ star ω * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp, by simp [hz]⟩
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hcc : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hcc' : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    refine ⟨z / (‖z‖ : ℂ), ?_, ?_, ?_⟩
    · rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← RCLike.star_def,
        hcc, Complex.ofReal_pow, sq, div_self (mul_ne_zero hn hn)]
    · rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← RCLike.star_def,
        hcc', Complex.ofReal_pow, sq, div_self (mul_ne_zero hn hn)]
    · rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, ← RCLike.star_def,
        hcc, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hn]

private lemma phase_diag_finTwo (a b : ℝ) (m : ℂ) :
    ∃ D : Matrix (Fin 2) (Fin 2) ℂ, D * Dᴴ = 1 ∧
      Dᴴ * hermitianFin2 ((a, b), m) * D = !![(a : ℂ), (‖m‖ : ℂ); (‖m‖ : ℂ), (b : ℂ)] := by
  obtain ⟨ω, hω₁, hω₂, hω_m⟩ := exists_unit_phase m
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![ω, 1]
  refine ⟨D, ?_, ?_⟩
  · have h00 : ω * (starRingEnd ℂ) ω = 1 := by rw [← RCLike.star_def, hω₂]
    ext i j; fin_cases i <;> fin_cases j
    · simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using h00
    · simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  · have h00 : (starRingEnd ℂ) ω * (a : ℂ) * ω = (a : ℂ) := by
      rw [mul_right_comm, ← RCLike.star_def, hω₁, one_mul]
    have h01 : (starRingEnd ℂ) ω * m = (‖m‖ : ℂ) := by rw [← RCLike.star_def, hω_m]
    have h10 : (starRingEnd ℂ) m * ω = (‖m‖ : ℂ) := by
      have := congrArg (starRingEnd ℂ) hω_m
      rw [RCLike.star_def, map_mul, starRingEnd_self_apply, Complex.conj_ofReal, mul_comm] at this
      exact this
    ext i j; fin_cases i <;> fin_cases j
    · simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using h00
    · simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using h01
    · simpa [D, Matrix.mul_apply, Fin.sum_univ_two] using h10
    · simp [D, Matrix.mul_apply, Fin.sum_univ_two]

private lemma orth_diag_finTwo (a b c₀ r : ℝ) (hsq : (a - b) ^ 2 + 4 * c₀ ^ 2 = r ^ 2) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ, R * Rᴴ = 1 ∧
      Rᴴ * !![(a : ℂ), (c₀ : ℂ); (c₀ : ℂ), (b : ℂ)] * R =
        Matrix.diagonal ![(((a + b + r) / 2 : ℝ) : ℂ), (((a + b - r) / 2 : ℝ) : ℂ)] := by
  obtain ⟨u, v, huv, hd, hc⟩ :=
    exists_orth_diag_fin_two (show (a - b) ^ 2 + 4 * c₀ ^ 2 = (2 * (r / 2)) ^ 2 by rw [hsq]; ring)
  let R : Matrix (Fin 2) (Fin 2) ℂ := !![(u : ℂ), (-v : ℂ); (v : ℂ), (u : ℂ)]
  have h11_r : (u : ℂ) * u + (-v : ℂ) * (-v) = 1 := by norm_cast; linear_combination huv
  have h22_r : (v : ℂ) * v + (u : ℂ) * u = 1 := by norm_cast; linear_combination huv
  have h00 : ((u : ℂ) * a + v * c₀) * u + (u * c₀ + v * b) * v = ((a : ℂ) + b + r) / 2 := by
    have := congrArg Complex.ofReal (by linear_combination (a + b) / 2 * huv + hd :
      (u * a + v * c₀) * u + (u * c₀ + v * b) * v = (a + b + r) / 2)
    push_cast at this; exact this
  have h01 : ((u : ℂ) * a + v * c₀) * (-v) + (u * c₀ + v * b) * u = 0 := by
    have := congrArg Complex.ofReal (by linear_combination hc :
      (u * a + v * c₀) * (-v) + (u * c₀ + v * b) * u = 0)
    push_cast at this; exact this
  have h10 : (-(v : ℂ) * a + u * c₀) * u + (-(v : ℂ) * c₀ + u * b) * v = 0 := by
    have := congrArg Complex.ofReal (by linear_combination hc :
      (-v * a + u * c₀) * u + (-v * c₀ + u * b) * v = 0)
    push_cast at this; exact this
  have h11 : (-(v : ℂ) * a + u * c₀) * (-v) + (-(v : ℂ) * c₀ + u * b) * u =
      ((a : ℂ) + b - r) / 2 := by
    have := congrArg Complex.ofReal (by linear_combination (a + b) / 2 * huv - hd :
      (-v * a + u * c₀) * (-v) + (-v * c₀ + u * b) * u = (a + b - r) / 2)
    push_cast at this; exact this
  refine ⟨R, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j
    · simpa [R, Matrix.mul_apply, Fin.sum_univ_two] using h11_r
    · simpa [R, Matrix.mul_apply, Fin.sum_univ_two] using
        (by ring : (u : ℂ) * v + (-v : ℂ) * u = 0)
    · simpa [R, Matrix.mul_apply, Fin.sum_univ_two] using
        (by ring : (v : ℂ) * u + (u : ℂ) * (-v) = 0)
    · simpa [R, Matrix.mul_apply, Fin.sum_univ_two] using h22_r
  · ext i j; fin_cases i <;> fin_cases j
    · simpa [R, Matrix.mul_apply, Fin.sum_univ_two] using h00
    · simpa [R, Matrix.mul_apply, Fin.sum_univ_two] using h01
    · simpa [R, Matrix.mul_apply, Fin.sum_univ_two] using h10
    · simpa [R, Matrix.mul_apply, Fin.sum_univ_two] using h11

private lemma cholesky_unitary_finTwo (v₀ v₁ : ℝ) (c : ℂ) (hv₀ : 0 < v₀)
    (hc : ‖c‖ ^ 2 < v₀ * v₁) :
    let r : ℝ := Real.sqrt ((v₀ + v₁) ^ 2 - 4 * ‖c‖ ^ 2)
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A * Aᴴ = hermitianFin2 ((v₀, v₁), c) ∧
      Aᴴ * Matrix.diagonal ![(1 : ℂ), -1] * A =
        Matrix.diagonal ![(((r + (v₀ - v₁)) / 2 : ℝ) : ℂ), -(((r - (v₀ - v₁)) / 2 : ℝ) : ℂ)] := by
  intro r
  let s₀ : ℝ := Real.sqrt v₀
  let s₁ : ℝ := Real.sqrt (v₁ - ‖c‖ ^ 2 / v₀)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hv₀
  have hv₁s_pos : 0 < v₁ - ‖c‖ ^ 2 / v₀ := by rw [sub_pos, div_lt_iff₀ hv₀]; linarith
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hv₁s_pos
  have hs₀_sq : s₀ ^ 2 = v₀ := Real.sq_sqrt hv₀.le
  have hs₁_sq : s₁ ^ 2 = v₁ - ‖c‖ ^ 2 / v₀ := Real.sq_sqrt hv₁s_pos.le
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![(s₀ : ℂ), 0; star c / (s₀ : ℂ), (s₁ : ℂ)]
  have hcc : (starRingEnd ℂ) c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hs₀_mul : (s₀ : ℂ) * (s₀ : ℂ) = (v₀ : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; nlinarith [hs₀_sq]
  have hs₁_mul : (s₁ : ℂ) * (s₁ : ℂ) = ((v₁ - ‖c‖ ^ 2 / v₀ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; nlinarith [hs₁_sq]
  have hLL01 : (s₀ : ℂ) * (starRingEnd ℂ) (star c / s₀) = c := by
    rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs₀_pos.ne')]
  have hLL10 : (star c / s₀) * s₀ = star c :=
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs₀_pos.ne')
  have hLL11 : (star c / s₀) * (starRingEnd ℂ) (star c / s₀) + (s₁ : ℂ) * s₁ = v₁ := by
    rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply,
      div_mul_div_comm, hcc, hs₀_mul, hs₁_mul]
    push_cast; ring
  have hLL : L * Lᴴ = hermitianFin2 ((v₀, v₁), c) := by
    ext i j; fin_cases i <;> fin_cases j
    · simpa [L, Matrix.mul_apply, Fin.sum_univ_two] using hs₀_mul
    · simpa [L, Matrix.mul_apply, Fin.sum_univ_two] using hLL01
    · simpa [L, Matrix.mul_apply, Fin.sum_univ_two] using hLL10
    · simpa [L, Matrix.mul_apply, Fin.sum_univ_two] using hLL11
  let a : ℝ := v₀ - ‖c‖ ^ 2 / v₀
  let b : ℝ := ‖c‖ ^ 2 / v₀ - v₁
  let m₁₂ : ℂ := -((c * (s₁ : ℂ)) / (s₀ : ℂ))
  have hM00 : (s₀ : ℂ) * s₀ + (starRingEnd ℂ) (star c / s₀) * -(star c / s₀) = a := by
    rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply,
      mul_neg, div_mul_div_comm, mul_comm c _, hcc, hs₀_mul]
    simp only [a]; push_cast; ring
  have hM01 : (starRingEnd ℂ) (star c / s₀) * -(s₁ : ℂ) = m₁₂ := by
    rw [RCLike.star_def, map_div₀, Complex.conj_ofReal, starRingEnd_self_apply]
    simp only [m₁₂]; ring
  have hM10 : -((s₁ : ℂ) * (star c / s₀)) = star m₁₂ := by
    simp only [m₁₂, RCLike.star_def, map_neg, map_div₀, map_mul, Complex.conj_ofReal]; ring
  have hM11 : -((s₁ : ℂ) * s₁) = b := by
    rw [hs₁_mul]; simp only [b]; push_cast; ring
  have hM : Lᴴ * Matrix.diagonal ![(1 : ℂ), -1] * L = hermitianFin2 ((a, b), m₁₂) := by
    ext i j; fin_cases i <;> fin_cases j
    · simpa [L, Matrix.mul_apply, Fin.sum_univ_two] using hM00
    · simpa [L, Matrix.mul_apply, Fin.sum_univ_two] using hM01
    · simpa [L, Matrix.mul_apply, Fin.sum_univ_two] using hM10
    · simpa [L, Matrix.mul_apply, Fin.sum_univ_two] using hM11
  have hm₁₂_sq : ‖m₁₂‖ ^ 2 = ‖c‖ ^ 2 * (v₁ - ‖c‖ ^ 2 / v₀) / v₀ := by
    simp only [m₁₂, norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs₁_pos, abs_of_pos hs₀_pos, mul_pow, div_pow, hs₁_sq, hs₀_sq]
  have hdisc : (a - b) ^ 2 + 4 * ‖m₁₂‖ ^ 2 = r ^ 2 := by
    have hr_sq : r ^ 2 = (v₀ + v₁) ^ 2 - 4 * ‖c‖ ^ 2 := Real.sq_sqrt (by
      have : (v₀ + v₁) ^ 2 - 4 * ‖c‖ ^ 2 = (v₁ - v₀) ^ 2 + 4 * (v₀ * v₁ - ‖c‖ ^ 2) := by ring
      linarith [sq_nonneg (v₁ - v₀)])
    rw [hr_sq, hm₁₂_sq]; simp only [a, b]; field_simp [hv₀.ne']; ring
  obtain ⟨D, hDD, hDM⟩ := phase_diag_finTwo a b m₁₂
  obtain ⟨R, hRR, hRM⟩ := orth_diag_finTwo a b ‖m₁₂‖ r hdisc
  refine ⟨L * (D * R), ?_, ?_⟩
  · have hUU : (D * R) * (D * R)ᴴ = 1 := by
      calc (D * R) * (D * R)ᴴ = D * (R * Rᴴ) * Dᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hRR, Matrix.mul_one, hDD]
    calc (L * (D * R)) * (L * (D * R))ᴴ = L * ((D * R) * (D * R)ᴴ) * Lᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = hermitianFin2 ((v₀, v₁), c) := by rw [hUU, Matrix.mul_one, hLL]
  · have hab : a + b = v₀ - v₁ := by simp only [a, b]; ring
    calc (L * (D * R))ᴴ * Matrix.diagonal ![(1 : ℂ), -1] * (L * (D * R))
        = Rᴴ * (Dᴴ * (Lᴴ * Matrix.diagonal ![(1 : ℂ), -1] * L) * D) * R := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Rᴴ * !![(a : ℂ), (‖m₁₂‖ : ℂ); (‖m₁₂‖ : ℂ), (b : ℂ)] * R := by rw [hM, hDM]
      _ = Matrix.diagonal ![(((a + b + r) / 2 : ℝ) : ℂ), (((a + b - r) / 2 : ℝ) : ℂ)] := hRM
      _ = Matrix.diagonal ![(((r + (v₀ - v₁)) / 2 : ℝ) : ℂ), -(((r - (v₀ - v₁)) / 2 : ℝ) : ℂ)] := by
            rw [hab]; congr 1; ext i; fin_cases i <;> simp <;> ring

private lemma prod_expMeasure_one_measureReal_gt {lam₁ lam₂ : ℝ} (h1 : 0 < lam₁) (h2 : 0 < lam₂) :
    ((expMeasure 1).prod (expMeasure 1)).real {p : ℝ × ℝ | lam₂ * p.2 < lam₁ * p.1} =
      lam₁ / (lam₁ + lam₂) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | lam₂ * p.2 < lam₁ * p.1}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst)
  have hprod : ((expMeasure (1 : ℝ)).prod (expMeasure 1)) S =
      ∫⁻ p₂ : ℝ, (expMeasure (1 : ℝ)) ((fun p₁ : ℝ ↦ (p₁, p₂)) ⁻¹' S) ∂(expMeasure 1) :=
    Measure.prod_apply_symm hS
  have hae : (fun p₂ : ℝ ↦ (expMeasure (1 : ℝ)) ((fun p₁ : ℝ ↦ (p₁, p₂)) ⁻¹' S)) =ᵐ[expMeasure 1]
      fun p₂ : ℝ ↦ ENNReal.ofReal (Real.exp (-(lam₂ / lam₁ * p₂))) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with p₂ hp₂
    have hpre : (fun p₁ : ℝ ↦ (p₁, p₂)) ⁻¹' S = Ioi ((lam₂ / lam₁) * p₂) := by
      ext p₁; simp only [S, mem_preimage, mem_ofPred_eq, mem_Ioi]
      rw [div_mul_eq_mul_div, div_lt_iff₀ h1]; ring_nf
    have hnn : 0 ≤ (lam₂ / lam₁) * p₂ := mul_nonneg (div_pos h2 h1).le hp₂.le
    rw [hpre, TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left hnn, one_mul]
  have hint : Integrable (fun p₂ : ℝ ↦ Real.exp (-(lam₂ / lam₁ * p₂))) (expMeasure 1) := by
    have h := (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos
      (t := -(lam₂ / lam₁))).mpr (by linarith [div_pos h2 h1])
    exact h.congr (ae_of_all _ fun p₂ ↦ by dsimp only; ring_nf)
  have hmgf : ∫ p₂ : ℝ, Real.exp (-(lam₂ / lam₁ * p₂)) ∂(expMeasure 1) =
      lam₁ / (lam₁ + lam₂) := by
    have h := TauCeti.Probability.mgf_id_expMeasure one_pos (t := -(lam₂ / lam₁))
      (by linarith [div_pos h2 h1])
    rw [mgf] at h
    have heq : ∫ p₂ : ℝ, Real.exp (-(lam₂ / lam₁ * p₂)) ∂(expMeasure 1) =
        ∫ p₂ : ℝ, Real.exp (-(lam₂ / lam₁) * id p₂) ∂(expMeasure 1) := by
      congr 1; funext p₂; simp only [id_eq]; ring_nf
    rw [heq, h]; field_simp [h1.ne', (add_pos h1 h2).ne']; ring
  rw [measureReal_def, hprod, lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    hmgf, ENNReal.toReal_ofReal (div_pos h1 (add_pos h1 h2)).le]

private lemma measureReal_norm_sq_gt_hermitianFin2 {v₀ v₁ : ℝ} {c : ℂ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hc : ‖c‖ ^ 2 < v₀ * v₁) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 (hermitianFin2 ((v₀, v₁), c))).real
        {z : Fin 2 → ℂ | ‖z 1‖ ^ 2 < ‖z 0‖ ^ 2} =
      bivariateExpComparisonProb v₀ v₁ (‖c‖ / Real.sqrt (v₀ * v₁)) := by
  let ρ : ℝ := ‖c‖ / Real.sqrt (v₀ * v₁)
  have hsv_pos : 0 < Real.sqrt (v₀ * v₁) := Real.sqrt_pos.mpr (mul_pos hv₀ hv₁)
  have hρ_nn : 0 ≤ ρ := div_nonneg (norm_nonneg c) hsv_pos.le
  have hρ_lt : |ρ| < 1 := by
    rw [abs_of_nonneg hρ_nn, div_lt_one hsv_pos]
    nlinarith [Real.sq_sqrt (mul_pos hv₀ hv₁).le, norm_nonneg c]
  have hρ_sq : 4 * v₀ * v₁ * ρ ^ 2 = 4 * ‖c‖ ^ 2 := by
    simp only [ρ, div_pow]; rw [Real.sq_sqrt (mul_pos hv₀ hv₁).le]
    field_simp [(mul_pos hv₀ hv₁).ne']
  let r : ℝ := Real.sqrt ((v₀ + v₁) ^ 2 - 4 * ‖c‖ ^ 2)
  have hr_eq : r = Real.sqrt ((v₀ + v₁) ^ 2 - 4 * v₀ * v₁ * ρ ^ 2) := by rw [hρ_sq]
  have hr_gt : |v₁ - v₀| < r := hr_eq ▸ abs_sub_lt_sqrt_comparison_radicand hv₀ hv₁ hρ_lt
  have hr_pos : 0 < r := (abs_nonneg _).trans_lt hr_gt
  let lam₁ : ℝ := (r + (v₀ - v₁)) / 2
  let lam₂ : ℝ := (r - (v₀ - v₁)) / 2
  have hlam₁_pos : 0 < lam₁ := by dsimp only [lam₁]; linarith [le_abs_self (v₁ - v₀), hr_gt]
  have hlam₂_pos : 0 < lam₂ := by dsimp only [lam₂]; linarith [neg_abs_le (v₁ - v₀), hr_gt]
  obtain ⟨A, hAA, hAJA⟩ := cholesky_unitary_finTwo v₀ v₁ c hv₀ hc
  have hgauss := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
    Matrix.PosSemidef.one A 0
  simp only [Matrix.mul_one, hAA, Matrix.mulVec_zero, add_zero] at hgauss
  have hquad (w : Fin 2 → ℂ) :
      ‖(A *ᵥ w) 0‖ ^ 2 - ‖(A *ᵥ w) 1‖ ^ 2 = lam₁ * ‖w 0‖ ^ 2 - lam₂ * ‖w 1‖ ^ 2 := by
    have hsqc : ∀ z : ℂ, (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), -1]
    have hns (z : Fin 2 → ℂ) :
        ((‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ (J *ᵥ z) := by
      simp [J, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, hsqc, sub_eq_add_neg]
    have hmid : star (A *ᵥ w) ⬝ᵥ (J *ᵥ (A *ᵥ w)) =
        star w ⬝ᵥ ((Matrix.diagonal ![(lam₁ : ℂ), -(lam₂ : ℂ)]) *ᵥ w) := by
      dsimp only [J]
      rw [← hAJA, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
    have hdiag : star w ⬝ᵥ ((Matrix.diagonal ![(lam₁ : ℂ), -(lam₂ : ℂ)]) *ᵥ w) =
        ((lam₁ * ‖w 0‖ ^ 2 - lam₂ * ‖w 1‖ ^ 2 : ℝ) : ℂ) := by
      have h0 :
          (starRingEnd ℂ) (w 0) * ((lam₁ : ℂ) * w 0) = (lam₁ : ℂ) * ((‖w 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, hsqc]
      have h1 :
          (starRingEnd ℂ) (w 1) * ((lam₂ : ℂ) * w 1) = (lam₂ : ℂ) * ((‖w 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, hsqc]
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, h0, h1, sub_eq_add_neg]
    exact congrArg Complex.re ((hns (A *ᵥ w)).trans (hmid.trans hdiag))
  have hS_meas : MeasurableSet {z : Fin 2 → ℂ | ‖z 1‖ ^ 2 < ‖z 0‖ ^ 2} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  have hpre : (fun w : Fin 2 → ℂ ↦ A *ᵥ w) ⁻¹' {z : Fin 2 → ℂ | ‖z 1‖ ^ 2 < ‖z 0‖ ^ 2} =
      {w : Fin 2 → ℂ | lam₂ * ‖w 1‖ ^ 2 < lam₁ * ‖w 0‖ ^ 2} := by
    ext w; simp only [mem_preimage, mem_ofPred_eq]; constructor <;> intro h <;> linarith [hquad w]
  have hA_meas : Measurable (fun w : Fin 2 → ℂ ↦ A *ᵥ w) :=
    (Matrix.mulVecLin A).continuous_of_finiteDimensional.measurable
  rw [← hgauss, map_measureReal_apply hA_meas hS_meas, hpre]
  have hpi : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1).map
      (fun w : Fin 2 → ℂ ↦ (‖w 0‖ ^ 2, ‖w 1‖ ^ 2)) =
      (expMeasure 1).prod (expMeasure 1) := by
    rw [properComplexGaussianMeasure_zero_one_eq_pi (Fin 2),
      ← (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ stdComplexGaussianMeasure)).symm.map_eq,
      Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (fun w : Fin 2 → ℂ ↦ (‖w 0‖ ^ 2, ‖w 1‖ ^ 2)) ∘
        (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℂ)).symm =
        Prod.map (fun z : ℂ ↦ ‖z‖ ^ 2) (fun z : ℂ ↦ ‖z‖ ^ 2) := by ext ⟨z₀, z₁⟩ <;> simp
    rw [hcomp, ← Measure.map_prod_map stdComplexGaussianMeasure stdComplexGaussianMeasure
        (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2)
        (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2),
      map_norm_sq_stdComplexGaussianMeasure]
  have hS2 : MeasurableSet {p : ℝ × ℝ | lam₂ * p.2 < lam₁ * p.1} :=
    measurableSet_lt (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst)
  have hmap2 : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1).real
      {w : Fin 2 → ℂ | lam₂ * ‖w 1‖ ^ 2 < lam₁ * ‖w 0‖ ^ 2} =
      ((expMeasure 1).prod (expMeasure 1)).real {p : ℝ × ℝ | lam₂ * p.2 < lam₁ * p.1} := by
    rw [← hpi, map_measureReal_apply (by fun_prop) hS2]; rfl
  rw [hmap2, prod_expMeasure_one_measureReal_gt hlam₁_pos hlam₂_pos, bivariateExpComparisonProb_def,
    ← hr_eq]
  change ((r + (v₀ - v₁)) / 2) / ((r + (v₀ - v₁)) / 2 + (r - (v₀ - v₁)) / 2) =
    2⁻¹ * (1 - (v₁ - v₀) / r)
  rw [show (r + (v₀ - v₁)) / 2 + (r - (v₀ - v₁)) / 2 = r by ring]
  field_simp [hr_pos.ne']; ring

/-- **Order-comparison probability for bivariate proper complex Gaussians**: for any `2 × 2`
positive-definite complex covariance matrix `C`, `ℙ(‖Z 1‖ ^ 2 < ‖Z 0‖ ^ 2)` equals
`bivariateExpComparisonProb (C 0 0).re (C 1 1).re (‖C 0 1‖ / √((C 0 0).re * (C 1 1).re))`. -/
theorem measureReal_norm_sq_gt_properComplexGaussianMeasure {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hC : C.PosDef) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 C).real
        {z : Fin 2 → ℂ | ‖z 1‖ ^ 2 < ‖z 0‖ ^ 2} =
      bivariateExpComparisonProb (C 0 0).re (C 1 1).re
        (‖C 0 1‖ / Real.sqrt ((C 0 0).re * (C 1 1).re)) := by
  have hCeq := eq_hermitianFin2_of_isHermitian hC.isHermitian
  have hpd : IsComplexPosDef2 (((C 0 0).re, (C 1 1).re), C 0 1) :=
    (posDef_hermitianFin2_iff _).mp (hCeq ▸ hC)
  conv_lhs => rw [hCeq]
  exact measureReal_norm_sq_gt_hermitianFin2 hpd.1 hpd.2.1 hpd.2.2

/-- Double integral of `bivariateExpPDFReal` over `{0 < v < u}` equals
`bivariateExpComparisonProb v₀ v₁ ρ`. -/
theorem setIntegral_bivariateExpPDFReal_gt_eq_comparisonProb {v₀ v₁ ρ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hρ : |ρ| < 1) :
    ∫ v in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi v, bivariateExpPDFReal v₀ v₁ ρ (u, v) =
      bivariateExpComparisonProb v₀ v₁ ρ := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  have hnorm : ‖(ρ : ℂ)‖ = |ρ| := by simp
  have hmap := map_norm_sq_properComplexGaussianMeasure_corrCovMatrix2 hv₀ hv₁ (hnorm ▸ hρ)
  rw [hnorm, bivariateExpMeasure_abs_corr] at hmap
  have hprob : (bivariateExpMeasure v₀ v₁ ρ).real S = bivariateExpComparisonProb v₀ v₁ ρ := by
    have hg : Measurable (fun z : Fin 2 → ℂ ↦ (‖z 0‖ ^ 2, ‖z 1‖ ^ 2)) := by fun_prop
    rw [← hmap, map_measureReal_apply hg hS]
    have hC := (posDef_corrCovMatrix2_iff v₀ v₁ (ρ : ℂ)).mpr ⟨hv₀, hv₁, hnorm ▸ hρ⟩
    have hm := measureReal_norm_sq_gt_properComplexGaussianMeasure hC
    simp only [corrCovMatrix2_apply_zero_zero, corrCovMatrix2_apply_one_one,
      Complex.ofReal_re] at hm
    rw [corrCovMatrix2_corr_ratio hv₀ hv₁ (ρ : ℂ), hnorm,
      bivariateExpComparisonProb_abs_corr] at hm
    exact hm
  have hint : Integrable (S.indicator (bivariateExpPDFReal v₀ v₁ ρ)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact (integrable_bivariateExpPDFReal v₀ v₁ ρ).indicator hS
  have hmeas_real : (bivariateExpMeasure v₀ v₁ ρ).real S =
      ∫ p : ℝ × ℝ, S.indicator (bivariateExpPDFReal v₀ v₁ ρ) p := by
    rw [bivariateExpMeasure_def]
    change (volume.withDensity (fun x ↦ ENNReal.ofReal (bivariateExpPDFReal v₀ v₁ ρ x))).real S = _
    rw [TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ fun x ↦ bivariateExpPDFReal_nonneg v₀ v₁ ρ x) hS
        (integrable_bivariateExpPDFReal v₀ v₁ ρ).aemeasurable.restrict,
      ← integral_indicator hS]
  rw [← hprob, hmeas_real, Measure.volume_eq_prod, integral_prod_symm _ hint]
  have hcompl : ∀ v ∉ Ioi (0 : ℝ),
      (∫ u : ℝ, S.indicator (bivariateExpPDFReal v₀ v₁ ρ) (u, v)) = 0 := by
    intro v hv
    have hv_le : v ≤ 0 := not_lt.mp (by simpa using hv)
    have hz : (fun u : ℝ ↦ S.indicator (bivariateExpPDFReal v₀ v₁ ρ) (u, v)) = 0 := by
      ext u; rw [indicator_apply]; split_ifs
      · exact bivariateExpPDFReal_of_nonpos_right hv_le
      · rfl
    simp [hz]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
  rw [← integral_indicator measurableSet_Ioi]; congr 1

end ComparisonProb

/-! ### 4. Active Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Active benchmark witness at `(v₀, v₁, ρ) = (2, 3, 1 / 2)`:
`bivariateExpMeasure 2 3 (1 / 2)` is a probability measure with unit PDF integral, and the
corresponding correlated complex Gaussian comparison probability equals
`2⁻¹ * (1 - 1 / √19) < (1 + 3 / 2)⁻¹`. -/
theorem exists_bivariateExpMeasure_witness :
    IsProbabilityMeasure (bivariateExpMeasure 2 3 (1 / 2)) ∧
      (∫ x : ℝ × ℝ, bivariateExpPDFReal 2 3 (1 / 2) x = 1) ∧
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
          (corrCovMatrix2 2 3 (1 / 2 : ℂ))).real
          {z : Fin 2 → ℂ | ‖z 1‖ ^ 2 < ‖z 0‖ ^ 2} = 2⁻¹ * (1 - 1 / Real.sqrt 19) ∧
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
          (corrCovMatrix2 2 3 (1 / 2 : ℂ))).real
          {z : Fin 2 → ℂ | ‖z 1‖ ^ 2 < ‖z 0‖ ^ 2} < (1 + (3 : ℝ) / 2)⁻¹ := by
  have hv₀ : (0 : ℝ) < 2 := by norm_num
  have hC : (corrCovMatrix2 2 3 (1 / 2 : ℂ)).PosDef :=
    (posDef_corrCovMatrix2_iff 2 3 (1 / 2 : ℂ)).mpr ⟨hv₀, by norm_num, by norm_num⟩
  have hm := measureReal_norm_sq_gt_properComplexGaussianMeasure hC
  simp only [corrCovMatrix2_apply_zero_zero, corrCovMatrix2_apply_one_one, Complex.ofReal_re] at hm
  rw [corrCovMatrix2_corr_ratio hv₀ (by norm_num) (1 / 2 : ℂ),
    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at hm
  have hval : bivariateExpComparisonProb 2 3 (1 / 2) = 2⁻¹ * (1 - 1 / Real.sqrt 19) := by
    rw [bivariateExpComparisonProb_def]; norm_num
  have heq : (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 2 → ℂ)
      (corrCovMatrix2 2 3 (1 / 2 : ℂ))).real {z : Fin 2 → ℂ | ‖z 1‖ ^ 2 < ‖z 0‖ ^ 2} =
      2⁻¹ * (1 - 1 / Real.sqrt 19) := hm.trans hval
  refine ⟨isProbabilityMeasure_bivariateExpMeasure hv₀ (by norm_num) (by norm_num),
    integral_bivariateExpPDFReal_eq_one hv₀ (by norm_num) (by norm_num), heq, ?_⟩
  rw [heq, ← hval]
  exact bivariateExpComparisonProb_lt_inv_one_add_div hv₀ (by norm_num) (by norm_num) (by norm_num)

/-- Separation witness: the correlated bivariate exponential law `bivariateExpMeasure 1 1 (1 / 2)`
differs from the independent product `bivariateExpMeasure 1 1 0`. -/
theorem bivariateExpMeasure_correlated_ne_prod :
    bivariateExpMeasure 1 1 (1 / 2) ≠ bivariateExpMeasure 1 1 0 := by
  intro heq
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 16) ×ˢ Ioo (0 : ℝ) (1 / 16)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hvol_pos : 0 < volume S := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]; norm_num
  have hvol_lt_top : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hle_zero : bivariateExpMeasure 1 1 0 S ≤ ENNReal.ofReal 1 * volume S := by
    rw [bivariateExpMeasure_def, withDensity_apply _ hS]
    calc ∫⁻ x in S, bivariateExpPDF 1 1 0 x
        ≤ ∫⁻ _ in S, ENNReal.ofReal 1 := by
          refine setLIntegral_mono' hS fun x hx ↦ ?_
          rw [bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_of_pos one_pos one_pos (by norm_num)
            hx.1.1 hx.2.1]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [abs_zero, mul_zero, zero_mul, zero_div, Real.besselI_zero, ite_true,
            mul_one, sq, sub_zero, one_mul, div_one]
          exact Real.exp_le_one_iff.mpr (by linarith [hx.1.1, hx.2.1])
      _ = ENNReal.ofReal 1 * volume S := setLIntegral_const S (ENNReal.ofReal 1)
  have hge_half : ENNReal.ofReal (10 / 9) * volume S ≤ bivariateExpMeasure 1 1 (1 / 2) S := by
    rw [bivariateExpMeasure_def, withDensity_apply _ hS, ← setLIntegral_const]
    refine setLIntegral_mono' hS fun x hx ↦ ?_
    rw [bivariateExpPDF_eq_ofReal, bivariateExpPDFReal_of_pos one_pos one_pos (by norm_num)
      hx.1.1 hx.2.1]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : (5 : ℝ) / 6 ≤
        Real.exp (-((x.1 / 1 + x.2 / 1) / (1 - (1 / 2 : ℝ) ^ 2))) := by
      have harg : -((1 : ℝ) / 6) ≤ -((x.1 / 1 + x.2 / 1) / (1 - (1 / 2 : ℝ) ^ 2)) := by
        rw [show -((x.1 / 1 + x.2 / 1) / (1 - (1 / 2 : ℝ) ^ 2)) = -(4 / 3 * (x.1 + x.2)) by
          norm_num; ring]
        linarith [hx.1.2, hx.2.2]
      calc (5 : ℝ) / 6 = -((1 : ℝ) / 6) + 1 := by norm_num
        _ ≤ Real.exp (-((1 : ℝ) / 6)) := Real.add_one_le_exp _
        _ ≤ Real.exp (-((x.1 / 1 + x.2 / 1) / (1 - (1 / 2 : ℝ) ^ 2))) := Real.exp_le_exp.mpr harg
    have hbessel : (1 : ℝ) ≤ Real.besselI 0 (2 * |(1 / 2 : ℝ)| * Real.sqrt (x.1 * x.2) /
        ((1 - (1 / 2 : ℝ) ^ 2) * Real.sqrt (1 * 1))) := Real.one_le_besselI_zero_left _
    have hpre : (10 : ℝ) / 9 ≤ Real.exp (-((x.1 / 1 + x.2 / 1) / (1 - (1 / 2 : ℝ) ^ 2))) /
        ((1 - (1 / 2 : ℝ) ^ 2) * 1 * 1) := by
      rw [show (1 - (1 / 2 : ℝ) ^ 2) * 1 * 1 = 3 / 4 by norm_num]; linarith
    nlinarith [Real.exp_pos (-((x.1 / 1 + x.2 / 1) / (1 - (1 / 2 : ℝ) ^ 2)))]
  have hlt : ENNReal.ofReal 1 * volume S < ENNReal.ofReal (10 / 9) * volume S := by
    rw [mul_comm _ (volume S), mul_comm (ENNReal.ofReal (10 / 9)) (volume S)]
    exact ENNReal.mul_lt_mul_right hvol_pos.ne' hvol_lt_top.ne
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  exact hlt.not_ge ((hge_half.trans (congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ S) heq).le).trans
    hle_zero)

end Witnesses

end ProbabilityTheory
