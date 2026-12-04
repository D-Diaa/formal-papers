/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.Arcsine.PDF

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf

/-!
# Lamperti's Generalized Arcsine Distribution

This module develops Lamperti's two-parameter generalized arcsine probability distribution on
`(0, 1)` with exponent `α ∈ (0, 1)` and asymmetry parameter `b > 0` (Lamperti, *Trans. Amer.
Math. Soc.* 88, 1958, 380–387; Thaler & Zweimüller, *Probab. Theory Relat. Fields* 135, 2006,
15–52). Outside the valid parameter region `0 < α < 1` and `0 < b`, the density vanishes and the
associated Borel measure on `ℝ` is the zero measure, yielding a total two-parameter family of
atomless finite measures under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.generalizedArcsinePDFReal`, `ProbabilityTheory.generalizedArcsinePDF`,
  `ProbabilityTheory.generalizedArcsineMeasure`: real density, `ℝ≥0∞` density, and Borel measure
  of the generalized arcsine law, together with `generalizedArcsinePDFReal_def`,
  `generalizedArcsinePDFReal_of_mem`, `generalizedArcsinePDFReal_of_notMem`,
  `generalizedArcsinePDFReal_nonneg`, `generalizedArcsinePDFReal_pos_iff`,
  `measurable_generalizedArcsinePDFReal`, `continuousOn_generalizedArcsinePDFReal`,
  `generalizedArcsinePDF_def`, `generalizedArcsinePDF_apply`, `measurable_generalizedArcsinePDF`,
  `toReal_generalizedArcsinePDF`, `generalizedArcsineMeasure_def`,
  `integrable_generalizedArcsineMeasure_iff`, and `integral_generalizedArcsineMeasure_eq`.
* `ProbabilityTheory.integrable_generalizedArcsinePDFReal`,
  `ProbabilityTheory.integral_generalizedArcsinePDFReal_eq_one`,
  `ProbabilityTheory.lintegral_generalizedArcsinePDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_generalizedArcsineMeasure_iff`,
  `ProbabilityTheory.cdf_generalizedArcsineMeasure_of_mem_Ioo`,
  `ProbabilityTheory.cdf_generalizedArcsineMeasure_of_nonpos`,
  `ProbabilityTheory.cdf_generalizedArcsineMeasure_of_one_le`, and
  `ProbabilityTheory.continuous_cdf_generalizedArcsineMeasure`: normalization and closed-form
  cumulative distribution function via the elementary arctangent antiderivative on `(0, 1)`.
* `ProbabilityTheory.generalizedArcsinePDFReal_half`,
  `ProbabilityTheory.cdf_generalizedArcsineMeasure_half`,
  `ProbabilityTheory.generalizedArcsinePDFReal_half_one`,
  `ProbabilityTheory.generalizedArcsineMeasure_half_one`,
  `ProbabilityTheory.generalizedArcsinePDFReal_one_sub`,
  `ProbabilityTheory.map_one_sub_generalizedArcsineMeasure`,
  `ProbabilityTheory.generalizedArcsineMeasure_half_inj`,
  `ProbabilityTheory.generalizedArcsineMeasure_of_alpha_nonpos`, and
  `ProbabilityTheory.not_isProbabilityMeasure_generalizedArcsineMeasure_zero`: Cauchy–arcsine
  specialization at `α = 1 / 2`, recovery of `TauCeti.Probability.arcsineMeasure` at
  `(α, b) = (1 / 2, 1)`, reflection duality `x ↦ 1 - x` inverting `b`, parameter injectivity,
  and invalid-parameter sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {α b x : ℝ}

/-! ### Density and measure -/

/-- The real-valued density of Lamperti's generalized arcsine distribution with exponent `α` and
asymmetry parameter `b`.

For `0 < α < 1`, `0 < b`, and `x ∈ (0, 1)`, it equals
`(b * sin (π * α) / π) * (x ^ (α - 1) * (1 - x) ^ (α - 1))` divided by
`b ^ 2 * x ^ (2 * α) + 2 * b * x ^ α * (1 - x) ^ α * cos (π * α) + (1 - x) ^ (2 * α)`, and it
vanishes otherwise. -/
def generalizedArcsinePDFReal (α b x : ℝ) : ℝ :=
  if 0 < α ∧ α < 1 ∧ 0 < b ∧ x ∈ Set.Ioo 0 1 then
    (b * Real.sin (Real.pi * α) / Real.pi) * (x ^ (α - 1) * (1 - x) ^ (α - 1)) /
      (b ^ 2 * x ^ (2 * α) + 2 * b * x ^ α * (1 - x) ^ α * Real.cos (Real.pi * α) +
        (1 - x) ^ (2 * α))
  else 0

/-- The `ℝ≥0∞`-valued density of Lamperti's generalized arcsine distribution. -/
def generalizedArcsinePDF (α b x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (generalizedArcsinePDFReal α b x)

/-- Lamperti's generalized arcsine measure on `ℝ` with exponent `α` and asymmetry parameter `b`.

Outside `0 < α < 1` and `0 < b` this equals the zero measure. -/
def generalizedArcsineMeasure (α b : ℝ) : Measure ℝ :=
  volume.withDensity (generalizedArcsinePDF α b)

/-- Piecewise unfolding formula for `generalizedArcsinePDFReal`. -/
theorem generalizedArcsinePDFReal_def (α b x : ℝ) :
    generalizedArcsinePDFReal α b x =
      if 0 < α ∧ α < 1 ∧ 0 < b ∧ x ∈ Set.Ioo 0 1 then
        (b * Real.sin (Real.pi * α) / Real.pi) * (x ^ (α - 1) * (1 - x) ^ (α - 1)) /
          (b ^ 2 * x ^ (2 * α) + 2 * b * x ^ α * (1 - x) ^ α * Real.cos (Real.pi * α) +
            (1 - x) ^ (2 * α))
      else 0 := by rfl

@[simp]
theorem generalizedArcsinePDFReal_of_mem (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    (hx : x ∈ Set.Ioo 0 1) :
    generalizedArcsinePDFReal α b x =
      (b * Real.sin (Real.pi * α) / Real.pi) * (x ^ (α - 1) * (1 - x) ^ (α - 1)) /
        (b ^ 2 * x ^ (2 * α) + 2 * b * x ^ α * (1 - x) ^ α * Real.cos (Real.pi * α) +
          (1 - x) ^ (2 * α)) := by
  simp [generalizedArcsinePDFReal, hα0, hα1, hb, hx]

@[simp]
theorem generalizedArcsinePDFReal_of_notMem (hx : x ∉ Set.Ioo 0 1) :
    generalizedArcsinePDFReal α b x = 0 := by
  simp [generalizedArcsinePDFReal, hx]

/-- Unapplied definition of `generalizedArcsinePDF` as `ENNReal.ofReal` composed with
`generalizedArcsinePDFReal`. -/
theorem generalizedArcsinePDF_def (α b : ℝ) :
    generalizedArcsinePDF α b = fun x ↦ ENNReal.ofReal (generalizedArcsinePDFReal α b x) := by
  rfl

@[simp]
theorem generalizedArcsinePDF_apply (α b x : ℝ) :
    generalizedArcsinePDF α b x = ENNReal.ofReal (generalizedArcsinePDFReal α b x) := by rfl

/-- Unfolding formula expressing `generalizedArcsineMeasure α b` as Lebesgue measure weighted by
`generalizedArcsinePDF α b`. -/
theorem generalizedArcsineMeasure_def (α b : ℝ) :
    generalizedArcsineMeasure α b = volume.withDensity (generalizedArcsinePDF α b) := by rfl

private def genArcsineDenom (α b x : ℝ) : ℝ :=
  b ^ 2 * x ^ (2 * α) + 2 * b * x ^ α * (1 - x) ^ α * Real.cos (Real.pi * α) +
    (1 - x) ^ (2 * α)

private lemma rpow_two_mul_eq_sq {y : ℝ} (hy : 0 ≤ y) (α : ℝ) :
    y ^ (2 * α) = (y ^ α) ^ 2 := by
  rw [mul_comm 2 α, Real.rpow_mul hy, Real.rpow_two]

private lemma sin_pi_mul_pos (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.sin (Real.pi * α) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
    (by simpa using mul_lt_mul_of_pos_left hα1 Real.pi_pos)

private lemma genArcsineDenom_eq_sum_sq (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (α b : ℝ) :
    genArcsineDenom α b x =
      (b * x ^ α + (1 - x) ^ α * Real.cos (Real.pi * α)) ^ 2 +
        ((1 - x) ^ α * Real.sin (Real.pi * α)) ^ 2 := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  simp only [genArcsineDenom, rpow_two_mul_eq_sq hx0 α, rpow_two_mul_eq_sq h1x α]
  linear_combination ((1 - x) ^ α) ^ 2 * (Real.cos_sq_add_sin_sq (Real.pi * α)).symm

private lemma genArcsineDenom_pos (hα0 : 0 < α) (hα1 : α < 1) (hx : x ∈ Set.Ioo 0 1) (b : ℝ) :
    0 < genArcsineDenom α b x := by
  rw [genArcsineDenom_eq_sum_sq hx.1.le hx.2.le]
  have hsin : 0 < (1 - x) ^ α * Real.sin (Real.pi * α) :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) α) (sin_pi_mul_pos hα0 hα1)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsin)

/-- The real generalized arcsine density is nonnegative everywhere. -/
theorem generalizedArcsinePDFReal_nonneg (α b x : ℝ) :
    0 ≤ generalizedArcsinePDFReal α b x := by
  rw [generalizedArcsinePDFReal_def]
  split_ifs with h
  · rcases h with ⟨hα0, hα1, hb, hx⟩
    have hnum : 0 < (b * Real.sin (Real.pi * α) / Real.pi) *
        (x ^ (α - 1) * (1 - x) ^ (α - 1)) :=
      mul_pos (div_pos (mul_pos hb (sin_pi_mul_pos hα0 hα1)) Real.pi_pos)
        (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _))
    exact (div_pos hnum (genArcsineDenom_pos hα0 hα1 hx b)).le
  · exact le_rfl

/-- The real generalized arcsine density is strictly positive iff `0 < α < 1`, `0 < b`, and
`x ∈ (0, 1)`. -/
@[simp]
theorem generalizedArcsinePDFReal_pos_iff :
    0 < generalizedArcsinePDFReal α b x ↔ 0 < α ∧ α < 1 ∧ 0 < b ∧ x ∈ Set.Ioo 0 1 := by
  rw [generalizedArcsinePDFReal_def]
  split_ifs with h
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    rcases h with ⟨hα0, hα1, hb, hx⟩
    have hnum : 0 < (b * Real.sin (Real.pi * α) / Real.pi) *
        (x ^ (α - 1) * (1 - x) ^ (α - 1)) :=
      mul_pos (div_pos (mul_pos hb (sin_pi_mul_pos hα0 hα1)) Real.pi_pos)
        (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _))
    exact div_pos hnum (genArcsineDenom_pos hα0 hα1 hx b)
  · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun h' ↦ absurd h' h⟩

/-- Converting `generalizedArcsinePDF` back to `ℝ` recovers `generalizedArcsinePDFReal`. -/
theorem toReal_generalizedArcsinePDF (α b x : ℝ) :
    (generalizedArcsinePDF α b x).toReal = generalizedArcsinePDFReal α b x :=
  ENNReal.toReal_ofReal (generalizedArcsinePDFReal_nonneg α b x)

/-- The real generalized arcsine density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_generalizedArcsinePDFReal (α b : ℝ) :
    Measurable (generalizedArcsinePDFReal α b) := by
  unfold generalizedArcsinePDFReal
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  by_cases hp : 0 < α ∧ α < 1 ∧ 0 < b
  · have hset : {x : ℝ | 0 < α ∧ α < 1 ∧ 0 < b ∧ x ∈ Set.Ioo 0 1} = Set.Ioo 0 1 := by
      ext x; exact ⟨fun h ↦ h.2.2.2, fun hx ↦ ⟨hp.1, hp.2.1, hp.2.2, hx⟩⟩
    rw [hset]
    exact measurableSet_Ioo
  · have hset : {x : ℝ | 0 < α ∧ α < 1 ∧ 0 < b ∧ x ∈ Set.Ioo 0 1} = ∅ := by
      ext x; exact ⟨fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1⟩ hp, False.elim⟩
    rw [hset]
    exact MeasurableSet.empty

/-- The `ℝ≥0∞`-valued generalized arcsine density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_generalizedArcsinePDF (α b : ℝ) :
    Measurable (generalizedArcsinePDF α b) :=
  (measurable_generalizedArcsinePDFReal α b).ennreal_ofReal

/-- On `(0, 1)`, `generalizedArcsinePDFReal α b` is continuous for all parameters `α, b : ℝ`. -/
theorem continuousOn_generalizedArcsinePDFReal (α b : ℝ) :
    ContinuousOn (generalizedArcsinePDFReal α b) (Set.Ioo 0 1) := by
  by_cases hp : 0 < α ∧ α < 1 ∧ 0 < b
  · rcases hp with ⟨hα0, hα1, hb⟩
    refine ContinuousOn.congr ?_ (fun x hx ↦ generalizedArcsinePDFReal_of_mem hα0 hα1 hb hx)
    have hrpow : ∀ p : ℝ, ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Ioo 0 1) :=
      fun _ ↦ ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl hx.1.ne'
    have hrpow1 : ∀ p : ℝ, ContinuousOn (fun x : ℝ ↦ (1 - x) ^ p) (Set.Ioo 0 1) :=
      fun _ ↦ ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun _ hx ↦ Or.inl (sub_pos.mpr hx.2).ne'
    have hnum : ContinuousOn (fun x : ℝ ↦ (b * Real.sin (Real.pi * α) / Real.pi) *
        (x ^ (α - 1) * (1 - x) ^ (α - 1))) (Set.Ioo 0 1) :=
      continuousOn_const.mul ((hrpow (α - 1)).mul (hrpow1 (α - 1)))
    have hden : ContinuousOn (genArcsineDenom α b) (Set.Ioo 0 1) :=
      ((continuousOn_const.mul (hrpow (2 * α))).add
        (((continuousOn_const.mul (hrpow α)).mul (hrpow1 α)).mul continuousOn_const)).add
        (hrpow1 (2 * α))
    exact hnum.div hden fun x hx ↦ (genArcsineDenom_pos hα0 hα1 hx b).ne'
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ ?_
    rw [generalizedArcsinePDFReal_def,
      ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1⟩ hp]

/-- Outside the valid parameter region `0 < α < 1` and `0 < b`, `generalizedArcsineMeasure α b`
is the zero measure. -/
@[simp]
theorem generalizedArcsineMeasure_of_not_valid (h : ¬ (0 < α ∧ α < 1 ∧ 0 < b)) :
    generalizedArcsineMeasure α b = 0 := by
  have hpdf : generalizedArcsinePDF α b = 0 := by
    funext y
    rw [generalizedArcsinePDF_apply, generalizedArcsinePDFReal_def,
      ite_eq_right_iff.mpr fun hy ↦ absurd ⟨hy.1, hy.2.1, hy.2.2.1⟩ h,
      ENNReal.ofReal_zero]
    rfl
  rw [generalizedArcsineMeasure_def, hpdf, withDensity_zero]

/-- When `α ≤ 0`, `generalizedArcsineMeasure α b` is the zero measure. -/
theorem generalizedArcsineMeasure_of_alpha_nonpos (hα : α ≤ 0) (b : ℝ) :
    generalizedArcsineMeasure α b = 0 :=
  generalizedArcsineMeasure_of_not_valid fun h ↦ (not_lt_of_ge hα) h.1

/-- Every generalized arcsine measure is atomless (`NullSingletonClass`). -/
instance instNullSingletonClassGeneralizedArcsineMeasure (α b : ℝ) :
    NullSingletonClass (generalizedArcsineMeasure α b) := by
  rw [generalizedArcsineMeasure_def]
  infer_instance

/-- Every generalized arcsine measure is concentrated on `(0, 1)`. -/
theorem ae_mem_Ioo_generalizedArcsineMeasure (α b : ℝ) :
    ∀ᵐ x ∂generalizedArcsineMeasure α b, x ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change generalizedArcsineMeasure α b (Set.Ioo 0 1)ᶜ = 0
  rw [generalizedArcsineMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with y hy
  simp [generalizedArcsinePDFReal_of_notMem hy]

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function is integrable against `generalizedArcsineMeasure α b` iff its product with
`generalizedArcsinePDFReal α b` is Lebesgue integrable. -/
theorem integrable_generalizedArcsineMeasure_iff (α b : ℝ) {g : ℝ → E} :
    Integrable g (generalizedArcsineMeasure α b) ↔
      Integrable (fun y ↦ generalizedArcsinePDFReal α b y • g y) := by
  rw [generalizedArcsineMeasure_def, generalizedArcsinePDF_def]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_generalizedArcsinePDFReal α b).aemeasurable
    (ae_of_all _ (generalizedArcsinePDFReal_nonneg α b))

/-- Integration against `generalizedArcsineMeasure α b` reduces to Lebesgue integration weighted
by `generalizedArcsinePDFReal α b`. -/
theorem integral_generalizedArcsineMeasure_eq (α b : ℝ) (g : ℝ → E) :
    ∫ y, g y ∂generalizedArcsineMeasure α b =
      ∫ y, generalizedArcsinePDFReal α b y • g y := by
  rw [generalizedArcsineMeasure_def, generalizedArcsinePDF_def]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_generalizedArcsinePDFReal α b).aemeasurable
    (ae_of_all _ (generalizedArcsinePDFReal_nonneg α b)) g

end Transfer

/-! ### Elementary antiderivative, normalization, and CDF -/

private def genArcsineAuxCDF (α b x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x < 1 then
    (Real.pi * α)⁻¹ *
      (Real.arctan
        ((b * (x / (1 - x)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α)) -
        (Real.pi / 2 - Real.pi * α))
  else 1

private lemma arctan_cos_div_sin_pi_mul (hα0 : 0 < α) (hα1 : α < 1) :
    Real.arctan (Real.cos (Real.pi * α) / Real.sin (Real.pi * α)) =
      Real.pi / 2 - Real.pi * α := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : -(Real.pi / 2) < Real.pi / 2 - Real.pi * α := by
    have : Real.pi * α < Real.pi := by simpa using mul_lt_mul_of_pos_left hα1 hpi
    linarith
  have h2 : Real.pi / 2 - Real.pi * α < Real.pi / 2 := by
    have : 0 < Real.pi * α := mul_pos hpi hα0
    linarith
  have hs : Real.cos (Real.pi * α) = Real.sin (Real.pi / 2 - Real.pi * α) :=
    (Real.sin_pi_div_two_sub _).symm
  have hc : Real.sin (Real.pi * α) = Real.cos (Real.pi / 2 - Real.pi * α) :=
    (Real.cos_pi_div_two_sub _).symm
  rw [hs, hc, ← Real.tan_eq_sin_div_cos, Real.arctan_tan h1 h2]

private lemma rpow_sub_one_mul_sq_mul {y : ℝ} (hy : 0 < y) (α : ℝ) :
    y ^ (α - 1) * y ^ 2 * y ^ (α - 1) = (y ^ α) ^ 2 := by
  rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy, ← Real.rpow_add hy,
    ← Real.rpow_natCast (y ^ α) 2, ← Real.rpow_mul hy.le]
  congr 1
  push_cast
  ring

private lemma hasDerivAt_genArcsineAuxCDF (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (genArcsineAuxCDF α b) (generalizedArcsinePDFReal α b x) x := by
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hs : 0 < Real.sin (Real.pi * α) := sin_pi_mul_pos hα0 hα1
  have hpiα : Real.pi * α ≠ 0 := (mul_pos Real.pi_pos hα0).ne'
  have hr_pos : 0 < x / (1 - x) := div_pos hx0 h1x
  have hr : HasDerivAt (fun y : ℝ ↦ y / (1 - y)) (1 / (1 - x) ^ 2) x := by
    refine ((hasDerivAt_id x).div ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
      h1x.ne').congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    ring
  have hu : HasDerivAt (fun y : ℝ ↦ b * (y / (1 - y)) ^ α)
      (b * (α * (x / (1 - x)) ^ (α - 1) * (1 / (1 - x) ^ 2))) x :=
    ((hr.rpow_const (p := α) (Or.inl hr_pos.ne')).const_mul b).congr_deriv (by ring)
  have hv : HasDerivAt
      (fun y : ℝ ↦ (b * (y / (1 - y)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α))
      (b * (α * (x / (1 - x)) ^ (α - 1) * (1 / (1 - x) ^ 2)) / Real.sin (Real.pi * α)) x :=
    (hu.add_const (Real.cos (Real.pi * α))).div_const (Real.sin (Real.pi * α))
  have harctan := ((Real.hasDerivAt_arctan' _).comp x hv).sub_const
    (Real.pi / 2 - Real.pi * α) |>.const_mul (Real.pi * α)⁻¹
  have hraw : HasDerivAt
      (fun y : ℝ ↦ (Real.pi * α)⁻¹ *
        (Real.arctan
          ((b * (y / (1 - y)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α)) -
          (Real.pi / 2 - Real.pi * α)))
      (generalizedArcsinePDFReal α b x) x := by
    refine harctan.congr_deriv ?_
    rw [generalizedArcsinePDFReal_of_mem hα0 hα1 hb hx]
    have h1x_α : (1 - x) ^ α ≠ 0 := (Real.rpow_pos_of_pos h1x α).ne'
    have h1x_α1 : (1 - x) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos h1x (α - 1)).ne'
    have hs_ne : Real.sin (Real.pi * α) ≠ 0 := hs.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hα_ne : α ≠ 0 := hα0.ne'
    have h1x_ne : 1 - x ≠ 0 := h1x.ne'
    have hden_ne : genArcsineDenom α b x ≠ 0 := (genArcsineDenom_pos hα0 hα1 hx b).ne'
    have hden_def : b ^ 2 * x ^ (2 * α) +
        2 * b * x ^ α * (1 - x) ^ α * Real.cos (Real.pi * α) + (1 - x) ^ (2 * α) =
        genArcsineDenom α b x := rfl
    have hv_sq : 1 +
        ((b * (x / (1 - x)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α)) ^ 2 =
        genArcsineDenom α b x / (Real.sin (Real.pi * α) ^ 2 * ((1 - x) ^ α) ^ 2) := by
      rw [Real.div_rpow hx0.le h1x.le α, genArcsineDenom_eq_sum_sq hx0.le hx.2.le α b]
      field_simp
      ring
    have hu_eq : (x / (1 - x)) ^ (α - 1) * (1 / (1 - x) ^ 2) =
        x ^ (α - 1) * (1 - x) ^ (α - 1) / ((1 - x) ^ α) ^ 2 := by
      rw [Real.div_rpow hx0.le h1x.le (α - 1), ← rpow_sub_one_mul_sq_mul h1x α]
      field_simp
    rw [hden_def, hv_sq, mul_assoc α, hu_eq]
    field_simp
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  simp [genArcsineAuxCDF, not_le.mpr hy.1, hy.2]

private lemma tendsto_genArcsineAuxCDF_nhdsGT_zero (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (genArcsineAuxCDF α b) (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun x : ℝ ↦ x / (1 - x)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun x : ℝ ↦ x / (1 - x)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun x : ℝ ↦ b * (x / (1 - x)) ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hp := ((Real.continuous_rpow_const hα0.le).tendsto 0).comp hr
    rw [Real.zero_rpow hα0.ne'] at hp
    simpa using hp.const_mul b
  have hv : Tendsto
      (fun x : ℝ ↦
        (b * (x / (1 - x)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α))
      (𝓝[>] 0) (𝓝 (Real.cos (Real.pi * α) / Real.sin (Real.pi * α))) := by
    simpa using (hu.add_const (Real.cos (Real.pi * α))).div_const (Real.sin (Real.pi * α))
  have harc : Tendsto
      (fun x : ℝ ↦ (Real.pi * α)⁻¹ *
        (Real.arctan
          ((b * (x / (1 - x)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α)) -
          (Real.pi / 2 - Real.pi * α)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((Real.continuous_arctan.tendsto _).comp hv).sub_const
      (Real.pi / 2 - Real.pi * α) |>.const_mul (Real.pi * α)⁻¹
    rwa [arctan_cos_div_sin_pi_mul hα0 hα1, sub_self, mul_zero] at h1
  refine harc.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  simp [genArcsineAuxCDF, not_le.mpr hx.1, hx.2]

private lemma tendsto_genArcsineAuxCDF_nhdsLT_one (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    Tendsto (genArcsineAuxCDF α b) (𝓝[<] 1) (𝓝 1) := by
  have hs : 0 < Real.sin (Real.pi * α) := sin_pi_mul_pos hα0 hα1
  have hsub_cont : Continuous (fun x : ℝ ↦ 1 - x) := continuous_const.sub continuous_id
  have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (hsub_cont.tendsto 1).mono_left nhdsWithin_le_nhds,
       by filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1); exact sub_pos.mpr hx⟩
  have hinv : Tendsto (fun x : ℝ ↦ (1 - x)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) :=
    continuous_id.tendsto 1 |>.mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun x : ℝ ↦ x / (1 - x)) (𝓝[<] 1) atTop := by
    simpa only [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop zero_lt_one hid hinv
  have hu : Tendsto (fun x : ℝ ↦ b * (x / (1 - x)) ^ α) (𝓝[<] 1) atTop :=
    Filter.Tendsto.const_mul_atTop hb ((tendsto_rpow_atTop hα0).comp hr)
  have hv : Tendsto
      (fun x : ℝ ↦
        (b * (x / (1 - x)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α))
      (𝓝[<] 1) atTop :=
    (hu.atTop_add tendsto_const_nhds).atTop_div_const hs
  have harctan : Tendsto
      (fun x : ℝ ↦ Real.arctan
        ((b * (x / (1 - x)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α)))
      (𝓝[<] 1) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hv
  have hlim : Tendsto
      (fun x : ℝ ↦ (Real.pi * α)⁻¹ *
        (Real.arctan
          ((b * (x / (1 - x)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α)) -
          (Real.pi / 2 - Real.pi * α)))
      (𝓝[<] 1) (𝓝 1) := by
    have h1 := (harctan.sub_const (Real.pi / 2 - Real.pi * α)).const_mul (Real.pi * α)⁻¹
    have hval : (Real.pi * α)⁻¹ * (Real.pi / 2 - (Real.pi / 2 - Real.pi * α)) = 1 := by
      rw [sub_sub_cancel, inv_mul_cancel₀ (mul_pos Real.pi_pos hα0).ne']
    rwa [hval] at h1
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  simp [genArcsineAuxCDF, not_le.mpr hx.1, hx.2]

private lemma continuousOn_genArcsineAuxCDF (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    ContinuousOn (genArcsineAuxCDF α b) (Set.Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx0
  · have h0 : genArcsineAuxCDF α b 0 = 0 := by simp [genArcsineAuxCDF]
    have hIci : ContinuousWithinAt (genArcsineAuxCDF α b) (Set.Ici 0) 0 := by
      have hset : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
        ext t; simp [le_iff_eq_or_lt, eq_comm]
      rw [ContinuousWithinAt, h0, hset, nhdsWithin_insert, tendsto_sup]
      exact ⟨by simpa [h0] using tendsto_pure_nhds (genArcsineAuxCDF α b) 0,
        tendsto_genArcsineAuxCDF_nhdsGT_zero hα0 hα1⟩
    exact hIci.mono Icc_subset_Ici_self
  · rcases hx.2.eq_or_lt with rfl | hx1
    · have h1 : genArcsineAuxCDF α b 1 = 1 := by simp [genArcsineAuxCDF]
      have hIic : ContinuousWithinAt (genArcsineAuxCDF α b) (Set.Iic 1) 1 := by
        have hset : Set.Iic (1 : ℝ) = insert 1 (Set.Iio 1) := by
          ext t; simp [le_iff_lt_or_eq]
        rw [ContinuousWithinAt, h1, hset, nhdsWithin_insert, tendsto_sup]
        exact ⟨by simpa [h1] using tendsto_pure_nhds (genArcsineAuxCDF α b) 1,
          tendsto_genArcsineAuxCDF_nhdsLT_one hα0 hα1 hb⟩
      exact hIic.mono Icc_subset_Iic_self
    · exact (hasDerivAt_genArcsineAuxCDF hα0 hα1 hb ⟨hx0, hx1⟩).continuousAt.continuousWithinAt

private lemma integral_Ioc_generalizedArcsinePDFReal (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ x in Set.Ioc 0 a, generalizedArcsinePDFReal α b x = genArcsineAuxCDF α b a := by
  rw [← intervalIntegral.integral_of_le ha0,
    TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg ha0
      ((continuousOn_genArcsineAuxCDF hα0 hα1 hb).mono
        (Icc_subset_Icc_right ha1))
      (fun x hx ↦ hasDerivAt_genArcsineAuxCDF hα0 hα1 hb ⟨hx.1, hx.2.trans_le ha1⟩)
      (fun x _ ↦ generalizedArcsinePDFReal_nonneg α b x)]
  simp [genArcsineAuxCDF]

/-- The real generalized arcsine density is Lebesgue integrable on `ℝ` for all `α, b : ℝ`. -/
theorem integrable_generalizedArcsinePDFReal (α b : ℝ) :
    Integrable (generalizedArcsinePDFReal α b) := by
  by_cases hp : 0 < α ∧ α < 1 ∧ 0 < b
  · rcases hp with ⟨hα0, hα1, hb⟩
    have hIoc : IntegrableOn (generalizedArcsinePDFReal α b) (Set.Ioc 0 1) :=
      _root_.intervalIntegral.integrableOn_deriv_of_nonneg
        (continuousOn_genArcsineAuxCDF hα0 hα1 hb)
        (fun x hx ↦ hasDerivAt_genArcsineAuxCDF hα0 hα1 hb hx)
        (fun x _ ↦ generalizedArcsinePDFReal_nonneg α b x)
    refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).mp hIoc
    by_contra hy'
    exact hy (generalizedArcsinePDFReal_of_notMem fun hm ↦ hy' (Ioo_subset_Ioc_self hm))
  · have hzero : generalizedArcsinePDFReal α b = fun _ ↦ 0 := by
      funext y
      rw [generalizedArcsinePDFReal_def,
        ite_eq_right_iff.mpr fun hy ↦ absurd ⟨hy.1, hy.2.1, hy.2.2.1⟩ hp]
    rw [hzero]
    exact integrable_zero ℝ ℝ volume

/-- For `0 < α < 1` and `0 < b`, `generalizedArcsinePDFReal α b` integrates to `1` over `ℝ`. -/
theorem integral_generalizedArcsinePDFReal_eq_one (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    ∫ x, generalizedArcsinePDFReal α b x = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 1)
      (fun x hx ↦ generalizedArcsinePDFReal_of_notMem
        (fun hm ↦ hx (Ioo_subset_Ioc_self hm))),
    integral_Ioc_generalizedArcsinePDFReal hα0 hα1 hb zero_le_one le_rfl]
  simp [genArcsineAuxCDF]

/-- For `0 < α < 1` and `0 < b`, `generalizedArcsinePDF α b` has Lebesgue `lintegral` equal to
`1`. -/
theorem lintegral_generalizedArcsinePDF_eq_one (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    ∫⁻ x, generalizedArcsinePDF α b x = 1 := by
  simp_rw [generalizedArcsinePDF_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_generalizedArcsinePDFReal α b)
      (ae_of_all _ (generalizedArcsinePDFReal_nonneg α b)),
    integral_generalizedArcsinePDFReal_eq_one hα0 hα1 hb, ENNReal.ofReal_one]

/-- For `0 < α < 1` and `0 < b`, `generalizedArcsineMeasure α b` is a probability measure. -/
theorem isProbabilityMeasure_generalizedArcsineMeasure (hα0 : 0 < α) (hα1 : α < 1)
    (hb : 0 < b) : IsProbabilityMeasure (generalizedArcsineMeasure α b) := by
  constructor
  rw [generalizedArcsineMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_generalizedArcsinePDF_eq_one hα0 hα1 hb]

/-- `generalizedArcsineMeasure α b` is a probability measure iff `0 < α < 1` and `0 < b`. -/
@[simp]
theorem isProbabilityMeasure_generalizedArcsineMeasure_iff :
    IsProbabilityMeasure (generalizedArcsineMeasure α b) ↔ 0 < α ∧ α < 1 ∧ 0 < b := by
  constructor
  · intro hp
    by_contra h
    rw [generalizedArcsineMeasure_of_not_valid h] at hp
    have hone : (0 : Measure ℝ) Set.univ = 1 :=
      @IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hp
    exact zero_ne_one hone
  · rintro ⟨hα0, hα1, hb⟩
    exact isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb

/-- At `α = 0`, `generalizedArcsineMeasure 0 b` is not a probability measure. -/
theorem not_isProbabilityMeasure_generalizedArcsineMeasure_zero (b : ℝ) :
    ¬ IsProbabilityMeasure (generalizedArcsineMeasure 0 b) := by
  rw [isProbabilityMeasure_generalizedArcsineMeasure_iff]
  norm_num

/-- Every generalized arcsine measure is finite, including the zero measure outside the valid
parameter region. -/
instance instIsFiniteMeasureGeneralizedArcsineMeasure (α b : ℝ) :
    IsFiniteMeasure (generalizedArcsineMeasure α b) := by
  by_cases h : 0 < α ∧ α < 1 ∧ 0 < b
  · let _ : IsProbabilityMeasure (generalizedArcsineMeasure α b) :=
      isProbabilityMeasure_generalizedArcsineMeasure h.1 h.2.1 h.2.2
    infer_instance
  · rw [generalizedArcsineMeasure_of_not_valid h]
    infer_instance

private lemma measureReal_generalizedArcsineMeasure {S : Set ℝ} (hS : MeasurableSet S) :
    (generalizedArcsineMeasure α b).real S = ∫ y in S, generalizedArcsinePDFReal α b y := by
  rw [generalizedArcsineMeasure_def, generalizedArcsinePDF_def]
  exact TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (generalizedArcsinePDFReal_nonneg α b)) hS
    (integrable_generalizedArcsinePDFReal α b).aemeasurable.restrict

/-- Closed-form CDF of `generalizedArcsineMeasure α b` on `(0, 1)` for `0 < α < 1` and `0 < b`. -/
theorem cdf_generalizedArcsineMeasure_of_mem_Ioo (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    cdf (generalizedArcsineMeasure α b) a =
      (Real.pi * α)⁻¹ *
        (Real.arctan
          ((b * (a / (1 - a)) ^ α + Real.cos (Real.pi * α)) / Real.sin (Real.pi * α)) -
          (Real.pi / 2 - Real.pi * α)) := by
  let _ : IsProbabilityMeasure (generalizedArcsineMeasure α b) :=
    isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb
  rw [cdf_eq_real, measureReal_generalizedArcsineMeasure measurableSet_Iic,
    (Iic_union_Ioc_eq_Iic ha.1.le).symm,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (integrable_generalizedArcsinePDFReal α b).integrableOn
      (integrable_generalizedArcsinePDFReal α b).integrableOn]
  have hzero : ∫ y in Set.Iic (0 : ℝ), generalizedArcsinePDFReal α b y = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
      generalizedArcsinePDFReal_of_notMem fun hm ↦ (not_lt_of_ge hy) hm.1)
  rw [hzero, zero_add, integral_Ioc_generalizedArcsinePDFReal hα0 hα1 hb ha.1.le ha.2.le]
  simp [genArcsineAuxCDF, not_le.mpr ha.1, ha.2]

/-- For `0 < α < 1`, `0 < b`, and `a ≤ 0`, the CDF of `generalizedArcsineMeasure α b` vanishes. -/
theorem cdf_generalizedArcsineMeasure_of_nonpos (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    {a : ℝ} (ha : a ≤ 0) :
    cdf (generalizedArcsineMeasure α b) a = 0 := by
  let _ : IsProbabilityMeasure (generalizedArcsineMeasure α b) :=
    isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb
  rw [cdf_eq_real, measureReal_generalizedArcsineMeasure measurableSet_Iic]
  exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
    generalizedArcsinePDFReal_of_notMem fun hm ↦ (not_lt_of_ge (hy.trans ha)) hm.1)

/-- For `0 < α < 1`, `0 < b`, and `1 ≤ a`, the CDF of `generalizedArcsineMeasure α b` equals
`1`. -/
theorem cdf_generalizedArcsineMeasure_of_one_le (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b)
    {a : ℝ} (ha : 1 ≤ a) :
    cdf (generalizedArcsineMeasure α b) a = 1 := by
  let _ : IsProbabilityMeasure (generalizedArcsineMeasure α b) :=
    isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb
  rw [cdf_eq_real, measureReal_generalizedArcsineMeasure measurableSet_Iic,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦
      generalizedArcsinePDFReal_of_notMem fun hm ↦ hy (hm.2.le.trans ha)),
    integral_generalizedArcsinePDFReal_eq_one hα0 hα1 hb]

/-- For `0 < α < 1` and `0 < b`, the CDF of `generalizedArcsineMeasure α b` is continuous on
`ℝ`. -/
theorem continuous_cdf_generalizedArcsineMeasure (hα0 : 0 < α) (hα1 : α < 1) (hb : 0 < b) :
    Continuous (cdf (generalizedArcsineMeasure α b)) := by
  let _ : IsProbabilityMeasure (generalizedArcsineMeasure α b) :=
    isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb
  exact Measure.continuous_cdf_of_noAtoms (generalizedArcsineMeasure α b)

/-! ### Specializations, reflection duality, and parameter injectivity -/

/-- At `α = 1 / 2` and `0 < b`, the generalized arcsine density on `(0, 1)` simplifies to the
asymmetric square-root Cauchy–arcsine kernel. -/
theorem generalizedArcsinePDFReal_half {b x : ℝ} (hb : 0 < b) (hx : x ∈ Set.Ioo 0 1) :
    generalizedArcsinePDFReal (1 / 2) b x =
      (Real.pi * √(x * (1 - x)))⁻¹ * (b / (b ^ 2 * x + (1 - x))) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  rw [generalizedArcsinePDFReal_of_mem (by norm_num) (by norm_num) hb hx]
  have hpi2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  have h2half : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have hmhalf : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hpi2, Real.sin_pi_div_two, Real.cos_pi_div_two, h2half, Real.rpow_one, Real.rpow_one,
    hmhalf, Real.rpow_neg hx.1.le, Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul hx.1.le]
  ring

/-- At `α = 1 / 2` and `0 < b`, the CDF of `generalizedArcsineMeasure (1 / 2) b` on `(0, 1)`
equals `(2 / π) * arctan (b * √(a / (1 - a)))`. -/
theorem cdf_generalizedArcsineMeasure_half {b a : ℝ} (hb : 0 < b) (ha : a ∈ Set.Ioo 0 1) :
    cdf (generalizedArcsineMeasure (1 / 2) b) a =
      2 / Real.pi * Real.arctan (b * √(a / (1 - a))) := by
  rw [cdf_generalizedArcsineMeasure_of_mem_Ioo (by norm_num) (by norm_num) hb ha]
  have hpi2 : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
  rw [hpi2, Real.sin_pi_div_two, Real.cos_pi_div_two, sub_self, sub_zero, add_zero, div_one,
    ← Real.sqrt_eq_rpow]
  ring

/-- At `α = 1 / 2` and `b = 1`, `generalizedArcsinePDFReal` coincides pointwise with
`TauCeti.Probability.arcsinePDFReal`. -/
theorem generalizedArcsinePDFReal_half_one :
    generalizedArcsinePDFReal (1 / 2) 1 = TauCeti.Probability.arcsinePDFReal := by
  funext x
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rw [generalizedArcsinePDFReal_half zero_lt_one hx,
      TauCeti.Probability.arcsinePDFReal_of_mem hx]
    have h1 : (1 : ℝ) ^ 2 * x + (1 - x) = 1 := by ring
    rw [h1, div_one, mul_one, one_div]
  · rw [generalizedArcsinePDFReal_of_notMem hx,
      TauCeti.Probability.arcsinePDFReal_of_notMem hx]

/-- At `α = 1 / 2` and `b = 1`, `generalizedArcsineMeasure` coincides with the standard symmetric
arcsine law `TauCeti.Probability.arcsineMeasure`. -/
theorem generalizedArcsineMeasure_half_one :
    generalizedArcsineMeasure (1 / 2) 1 = TauCeti.Probability.arcsineMeasure := by
  rw [generalizedArcsineMeasure_def, TauCeti.Probability.arcsineMeasure_eq_withDensity]
  congr 1
  funext x
  rw [generalizedArcsinePDF_apply, TauCeti.Probability.arcsinePDF_eq_ofReal,
    generalizedArcsinePDFReal_half_one]

/-- Reflection symmetry of the generalized arcsine density: reflecting `x ↦ 1 - x` inverts the
asymmetry parameter `b ↦ b⁻¹`. -/
theorem generalizedArcsinePDFReal_one_sub (α b x : ℝ) :
    generalizedArcsinePDFReal α b (1 - x) = generalizedArcsinePDFReal α b⁻¹ x := by
  have hmem : 1 - x ∈ Set.Ioo (0 : ℝ) 1 ↔ x ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [Set.mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith
  by_cases hp : 0 < α ∧ α < 1 ∧ 0 < b ∧ x ∈ Set.Ioo 0 1
  · rcases hp with ⟨hα0, hα1, hb, hx⟩
    have hx' : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := hmem.mpr hx
    rw [generalizedArcsinePDFReal_of_mem hα0 hα1 hb hx',
      generalizedArcsinePDFReal_of_mem hα0 hα1 (inv_pos.mpr hb) hx, sub_sub_cancel]
    have hb_ne : b ≠ 0 := hb.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hd1 : genArcsineDenom α b (1 - x) ≠ 0 := (genArcsineDenom_pos hα0 hα1 hx' b).ne'
    have hd2 : genArcsineDenom α b⁻¹ x ≠ 0 :=
      (genArcsineDenom_pos hα0 hα1 hx b⁻¹).ne'
    simp only [genArcsineDenom, sub_sub_cancel] at hd1 hd2
    field_simp
    ring
  · have hp1 : ¬ (0 < α ∧ α < 1 ∧ 0 < b ∧ 1 - x ∈ Set.Ioo 0 1) :=
      fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1, hmem.mp h.2.2.2⟩
    have hp2 : ¬ (0 < α ∧ α < 1 ∧ 0 < b⁻¹ ∧ x ∈ Set.Ioo 0 1) :=
      fun h ↦ hp ⟨h.1, h.2.1, inv_pos.mp h.2.2.1, h.2.2.2⟩
    rw [generalizedArcsinePDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp1,
      generalizedArcsinePDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp2]

/-- Reflection duality of `generalizedArcsineMeasure`: pushing forward by `x ↦ 1 - x` replaces
`b` by `b⁻¹`. -/
theorem map_one_sub_generalizedArcsineMeasure (α b : ℝ) :
    (generalizedArcsineMeasure α b).map (fun x ↦ 1 - x) =
      generalizedArcsineMeasure α b⁻¹ := by
  have hf : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
  have hpdf : generalizedArcsinePDF α b =
      generalizedArcsinePDF α b⁻¹ ∘ fun x ↦ 1 - x := by
    funext x
    simp only [Function.comp_apply, generalizedArcsinePDF_apply,
      ← generalizedArcsinePDFReal_one_sub, sub_sub_cancel]
  rw [generalizedArcsineMeasure_def, hpdf,
    Measure.map_withDensity_comp hf (measurable_generalizedArcsinePDF α b⁻¹),
    ((volume : Measure ℝ).measurePreserving_sub_left 1).map_eq,
    ← generalizedArcsineMeasure_def]

/-- Parameter injectivity at `α = 1 / 2` for positive asymmetry parameters: two measures
`generalizedArcsineMeasure (1 / 2) b₁` and `generalizedArcsineMeasure (1 / 2) b₂` agree iff
`b₁ = b₂`. -/
theorem generalizedArcsineMeasure_half_inj {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    generalizedArcsineMeasure (1 / 2) b₁ = generalizedArcsineMeasure (1 / 2) b₂ ↔ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have hcdf : cdf (generalizedArcsineMeasure (1 / 2) b₁) (1 / 2) =
      cdf (generalizedArcsineMeasure (1 / 2) b₂) (1 / 2) := by rw [h]
  rw [cdf_generalizedArcsineMeasure_half hb₁ hmem,
    cdf_generalizedArcsineMeasure_half hb₂ hmem] at hcdf
  have hratio : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
  rw [hratio, Real.sqrt_one, mul_one, mul_one] at hcdf
  have h2pi : (2 : ℝ) / Real.pi ≠ 0 := div_ne_zero two_ne_zero Real.pi_pos.ne'
  exact Real.arctan_inj.mp (mul_left_cancel₀ h2pi hcdf)

end ProbabilityTheory
