/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Probability.Distributions.Nakagami.Basic

import PaperLib.Probability.Distributions.GeneralizedInverseGaussian
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# The Generalized-$K$ Distribution and Nakagami Product Law

This module develops the three-parameter generalized-$K$ ($K_G$ or Gamma–Gamma amplitude)
probability distribution `ProbabilityTheory.generalizedKMeasure m₁ m₂ lam` on `ℝ` with shape
parameters `m₁ > 0`, `m₂ > 0` and inverse-scale parameter `lam > 0`, normalized by Macdonald's
modified Bessel function of the second kind `Real.besselK` (Jakeman and Pusey 1976; Shankar 2004).
Via the Macdonald multiplicative convolution identity (Gradshteyn and Ryzhik, Formula 3.478.4) and
the Basset–Macdonald generalized inverse Gaussian kernel, we prove that the scaled product
`κ * X₁ * X₂` of independent `TauCeti.Probability.nakagamiMeasure` random variables has law
`generalizedKMeasure m₁ m₂ √(m₁ * m₂ / (κ ^ 2 * Ω₁ * Ω₂))`, and deduce normalization, scaling,
sharp real-power moment integrability (Gradshteyn and Ryzhik, Formula 6.561.16), closed-form raw
moments, and strict variance positivity.

## Main declarations

* `ProbabilityTheory.generalizedKPDFReal`, `ProbabilityTheory.generalizedKPDF`,
  `ProbabilityTheory.generalizedKMeasure`: densities and Borel law on `ℝ`, with shape-swap
  symmetry `generalizedKPDFReal_swap` and `generalizedKMeasure_swap`.
* `ProbabilityTheory.integrableOn_mul_nakagamiPDFReal_Ioi`,
  `ProbabilityTheory.integral_mul_nakagamiPDFReal_Ioi`,
  `ProbabilityTheory.map_mul_prod_nakagamiMeasure`,
  `ProbabilityTheory.hasLaw_mul_nakagamiMeasure`: Macdonald convolution and Nakagami product law.
* `ProbabilityTheory.isProbabilityMeasure_generalizedKMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_generalizedKMeasure_iff`,
  `ProbabilityTheory.hasPDF_of_hasLaw_generalizedKMeasure`,
  `ProbabilityTheory.pdf_eq_generalizedKPDF_of_hasLaw_generalizedKMeasure`,
  `ProbabilityTheory.generalizedKMeasure_map_const_mul`: normalization, PDF interface, and scaling.
* `ProbabilityTheory.integrable_rpow_generalizedKMeasure`,
  `ProbabilityTheory.integrable_rpow_generalizedKMeasure_iff`,
  `ProbabilityTheory.integral_rpow_generalizedKMeasure`,
  `ProbabilityTheory.integral_pow_generalizedKMeasure`,
  `ProbabilityTheory.integral_pow_mul_generalizedKPDFReal_Ioi`,
  `ProbabilityTheory.integral_id_generalizedKMeasure`,
  `ProbabilityTheory.integral_sq_generalizedKMeasure`,
  `ProbabilityTheory.variance_id_generalizedKMeasure`,
  `ProbabilityTheory.sq_integral_id_lt_integral_sq_generalizedKMeasure`,
  `ProbabilityTheory.variance_id_generalizedKMeasure_pos`: raw moments and strict variance
  positivity.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace ProbabilityTheory

/-! ### Density, symmetry, measurability, and measure interface -/

/-- Real-valued generalized-$K$ ($K_G$ / Gamma–Gamma amplitude) probability density with shape
parameters `m₁`, `m₂` and inverse-scale parameter `lam`, vanishing outside
`0 < m₁ ∧ 0 < m₂ ∧ 0 < lam ∧ 0 < z`. -/
def generalizedKPDFReal (m₁ m₂ lam z : ℝ) : ℝ :=
  if 0 < m₁ ∧ 0 < m₂ ∧ 0 < lam ∧ 0 < z then
    4 * lam ^ (m₁ + m₂) / (Real.Gamma m₁ * Real.Gamma m₂) * z ^ (m₁ + m₂ - 1) *
      Real.besselK (m₂ - m₁) (2 * lam * z)
  else 0

/-- Extended nonnegative (`ℝ≥0∞`-valued) generalized-$K$ probability density. -/
def generalizedKPDF (m₁ m₂ lam z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (generalizedKPDFReal m₁ m₂ lam z)

/-- Generalized-$K$ Borel measure on `ℝ` with Lebesgue density `generalizedKPDF m₁ m₂ lam`,
totalized to the zero measure when `¬ (0 < m₁ ∧ 0 < m₂ ∧ 0 < lam)`. -/
def generalizedKMeasure (m₁ m₂ lam : ℝ) : Measure ℝ :=
  volume.withDensity (generalizedKPDF m₁ m₂ lam)

/-- Unfolding formula for `generalizedKPDFReal`. -/
theorem generalizedKPDFReal_def (m₁ m₂ lam z : ℝ) :
    generalizedKPDFReal m₁ m₂ lam z =
      if 0 < m₁ ∧ 0 < m₂ ∧ 0 < lam ∧ 0 < z then
        4 * lam ^ (m₁ + m₂) / (Real.Gamma m₁ * Real.Gamma m₂) * z ^ (m₁ + m₂ - 1) *
          Real.besselK (m₂ - m₁) (2 * lam * z)
      else 0 := by rfl

/-- Unfolding formula expressing `generalizedKPDF` via `ENNReal.ofReal`. -/
theorem generalizedKPDF_def (m₁ m₂ lam z : ℝ) :
    generalizedKPDF m₁ m₂ lam z = ENNReal.ofReal (generalizedKPDFReal m₁ m₂ lam z) := by rfl

/-- Unfolding formula expressing `generalizedKMeasure` via `Measure.withDensity`. -/
theorem generalizedKMeasure_def (m₁ m₂ lam : ℝ) :
    generalizedKMeasure m₁ m₂ lam = volume.withDensity (generalizedKPDF m₁ m₂ lam) := by rfl

/-- Explicit Bessel-$K$ formula for `generalizedKPDFReal` at positive parameters and point. -/
@[simp, grind =]
theorem generalizedKPDFReal_of_pos {m₁ m₂ lam z : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) (hz : 0 < z) :
    generalizedKPDFReal m₁ m₂ lam z =
      4 * lam ^ (m₁ + m₂) / (Real.Gamma m₁ * Real.Gamma m₂) * z ^ (m₁ + m₂ - 1) *
        Real.besselK (m₂ - m₁) (2 * lam * z) := by
  simp [generalizedKPDFReal, hm₁, hm₂, hlam, hz]

/-- `generalizedKPDFReal` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem generalizedKPDFReal_of_nonpos {m₁ m₂ lam z : ℝ} (hz : z ≤ 0) :
    generalizedKPDFReal m₁ m₂ lam z = 0 := by simp [generalizedKPDFReal, not_lt.mpr hz]

/-- `generalizedKPDFReal` vanishes when any parameter is nonpositive. -/
@[simp]
theorem generalizedKPDFReal_of_not_pos {m₁ m₂ lam : ℝ}
    (h : ¬ (0 < m₁ ∧ 0 < m₂ ∧ 0 < lam)) (z : ℝ) : generalizedKPDFReal m₁ m₂ lam z = 0 :=
  ite_eq_right_iff.mpr fun hz ↦ False.elim (h ⟨hz.1, hz.2.1, hz.2.2.1⟩)

/-- Explicit Bessel-$K$ formula for `generalizedKPDF` at positive parameters and point. -/
@[simp]
theorem generalizedKPDF_of_pos {m₁ m₂ lam z : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) (hz : 0 < z) :
    generalizedKPDF m₁ m₂ lam z = ENNReal.ofReal
      (4 * lam ^ (m₁ + m₂) / (Real.Gamma m₁ * Real.Gamma m₂) * z ^ (m₁ + m₂ - 1) *
        Real.besselK (m₂ - m₁) (2 * lam * z)) := by
  rw [generalizedKPDF_def, generalizedKPDFReal_of_pos hm₁ hm₂ hlam hz]

/-- `generalizedKPDF` vanishes on `(-∞, 0]`. -/
@[simp, grind =]
theorem generalizedKPDF_of_nonpos {m₁ m₂ lam z : ℝ} (hz : z ≤ 0) :
    generalizedKPDF m₁ m₂ lam z = 0 := by
  rw [generalizedKPDF_def, generalizedKPDFReal_of_nonpos hz, ENNReal.ofReal_zero]

/-- `generalizedKPDF` vanishes when any parameter is nonpositive. -/
@[simp]
theorem generalizedKPDF_of_not_pos {m₁ m₂ lam : ℝ}
    (h : ¬ (0 < m₁ ∧ 0 < m₂ ∧ 0 < lam)) (z : ℝ) : generalizedKPDF m₁ m₂ lam z = 0 := by
  rw [generalizedKPDF_def, generalizedKPDFReal_of_not_pos h z, ENNReal.ofReal_zero]

/-- The real generalized-$K$ density is strictly positive on `(0, ∞)` for positive parameters. -/
theorem generalizedKPDFReal_pos {m₁ m₂ lam z : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) (hz : 0 < z) :
    0 < generalizedKPDFReal m₁ m₂ lam z := by
  rw [generalizedKPDFReal_of_pos hm₁ hm₂ hlam hz]
  have hG₁ := Real.Gamma_pos_of_pos hm₁
  have hG₂ := Real.Gamma_pos_of_pos hm₂
  have hK := Real.besselK_pos (m₂ - m₁) (by positivity : 0 < 2 * lam * z)
  positivity

/-- The real generalized-$K$ density is everywhere nonnegative. -/
theorem generalizedKPDFReal_nonneg (m₁ m₂ lam z : ℝ) : 0 ≤ generalizedKPDFReal m₁ m₂ lam z := by
  by_cases h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < lam ∧ 0 < z
  · exact (generalizedKPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2).le
  · simp [generalizedKPDFReal, h]

/-- At positive parameters, `generalizedKPDFReal m₁ m₂ lam z > 0` holds iff `0 < z`. -/
theorem generalizedKPDFReal_pos_iff {m₁ m₂ lam z : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) :
    0 < generalizedKPDFReal m₁ m₂ lam z ↔ 0 < z :=
  ⟨fun h ↦ not_le.mp fun hz ↦ (generalizedKPDFReal_of_nonpos hz ▸ h).false,
    generalizedKPDFReal_pos hm₁ hm₂ hlam⟩

/-- **Shape-swap symmetry**: `generalizedKPDFReal` is symmetric in `m₁` and `m₂` everywhere. -/
theorem generalizedKPDFReal_swap (m₁ m₂ lam z : ℝ) :
    generalizedKPDFReal m₂ m₁ lam z = generalizedKPDFReal m₁ m₂ lam z := by
  by_cases h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < lam ∧ 0 < z
  · obtain ⟨hm₁, hm₂, hlam, hz⟩ := h
    rw [generalizedKPDFReal_of_pos hm₂ hm₁ hlam hz, generalizedKPDFReal_of_pos hm₁ hm₂ hlam hz,
      add_comm m₂ m₁, mul_comm (Real.Gamma m₂) (Real.Gamma m₁),
      show m₁ - m₂ = -(m₂ - m₁) by ring, Real.besselK_neg_left]
  · have h' : ¬ (0 < m₂ ∧ 0 < m₁ ∧ 0 < lam ∧ 0 < z) :=
      fun ⟨hm₂, hm₁, hlam, hz⟩ ↦ h ⟨hm₁, hm₂, hlam, hz⟩
    simp [generalizedKPDFReal, h, h']

/-- Shape-swap symmetry for the `ℝ≥0∞`-valued density `generalizedKPDF`. -/
theorem generalizedKPDF_swap (m₁ m₂ lam z : ℝ) :
    generalizedKPDF m₂ m₁ lam z = generalizedKPDF m₁ m₂ lam z := by
  rw [generalizedKPDF_def, generalizedKPDF_def, generalizedKPDFReal_swap]

/-- Shape-swap symmetry for `generalizedKMeasure`. -/
theorem generalizedKMeasure_swap (m₁ m₂ lam : ℝ) :
    generalizedKMeasure m₂ m₁ lam = generalizedKMeasure m₁ m₂ lam := by
  rw [generalizedKMeasure_def, generalizedKMeasure_def, funext (generalizedKPDF_swap m₁ m₂ lam)]

/-- Converting `generalizedKPDF` back to `ℝ` recovers `generalizedKPDFReal`. -/
@[simp]
theorem toReal_generalizedKPDF (m₁ m₂ lam z : ℝ) :
    (generalizedKPDF m₁ m₂ lam z).toReal = generalizedKPDFReal m₁ m₂ lam z :=
  ENNReal.toReal_ofReal (generalizedKPDFReal_nonneg m₁ m₂ lam z)

private lemma measurable_uncurry_besselK : Measurable fun p : ℝ × ℝ ↦ Real.besselK p.1 p.2 := by
  simp_rw [Real.besselK_def]
  exact (show Continuous fun q : (ℝ × ℝ) × ℝ ↦
      Real.exp (-q.1.2 * Real.cosh q.2) * Real.cosh (q.1.1 * q.2) by fun_prop)
    |>.stronglyMeasurable.integral_prod_right.measurable

/-- Joint Borel measurability of `generalizedKPDFReal` in `(m₁, m₂, lam, z)`. -/
@[fun_prop]
theorem measurable_uncurry_generalizedKPDFReal :
    Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦ generalizedKPDFReal p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  simp_rw [generalizedKPDFReal_def]
  have hz : Measurable fun _ : (ℝ × ℝ × ℝ) × ℝ ↦ (0 : ℝ) := measurable_const
  refine Measurable.ite
    ((measurableSet_lt hz measurable_fst.fst).inter
      ((measurableSet_lt hz measurable_fst.snd.fst).inter
        ((measurableSet_lt hz measurable_fst.snd.snd).inter (measurableSet_lt hz measurable_snd))))
    ((show Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦
        4 * p.1.2.2 ^ (p.1.1 + p.1.2.1) / (Real.Gamma p.1.1 * Real.Gamma p.1.2.1) *
          p.2 ^ (p.1.1 + p.1.2.1 - 1) by fun_prop).mul
      (measurable_uncurry_besselK.comp
        (show Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦
          (p.1.2.1 - p.1.1, 2 * p.1.2.2 * p.2) by fun_prop)))
    measurable_const

/-- Borel measurability of `generalizedKPDFReal m₁ m₂ lam`. -/
@[fun_prop]
theorem measurable_generalizedKPDFReal (m₁ m₂ lam : ℝ) :
    Measurable (generalizedKPDFReal m₁ m₂ lam) :=
  measurable_uncurry_generalizedKPDFReal.comp (measurable_prodMk_left (x := (m₁, m₂, lam)))

/-- Joint Borel measurability of `generalizedKPDF` in `(m₁, m₂, lam, z)`. -/
@[fun_prop]
theorem measurable_uncurry_generalizedKPDF :
    Measurable fun p : (ℝ × ℝ × ℝ) × ℝ ↦ generalizedKPDF p.1.1 p.1.2.1 p.1.2.2 p.2 :=
  measurable_uncurry_generalizedKPDFReal.ennreal_ofReal

/-- Borel measurability of `generalizedKPDF m₁ m₂ lam`. -/
@[fun_prop]
theorem measurable_generalizedKPDF (m₁ m₂ lam : ℝ) : Measurable (generalizedKPDF m₁ m₂ lam) :=
  (measurable_generalizedKPDFReal m₁ m₂ lam).ennreal_ofReal

/-- Joint Giry measurability of `generalizedKMeasure` in `(m₁, m₂, lam)`. -/
@[fun_prop]
theorem measurable_generalizedKMeasure :
    Measurable fun p : ℝ × ℝ × ℝ ↦ generalizedKMeasure p.1 p.2.1 p.2.2 :=
  measurable_withDensity (μ := volume) measurable_uncurry_generalizedKPDF

/-- Outside `0 < m₁ ∧ 0 < m₂ ∧ 0 < lam`, `generalizedKMeasure` is the zero measure. -/
@[simp]
theorem generalizedKMeasure_of_not_pos {m₁ m₂ lam : ℝ} (h : ¬ (0 < m₁ ∧ 0 < m₂ ∧ 0 < lam)) :
    generalizedKMeasure m₁ m₂ lam = 0 := by
  rw [generalizedKMeasure_def,
    show generalizedKPDF m₁ m₂ lam = 0 from funext (generalizedKPDF_of_not_pos h),
    withDensity_zero]

/-- Every generalized-$K$ measure assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem generalizedKMeasure_Iic_zero (m₁ m₂ lam : ℝ) :
    generalizedKMeasure m₁ m₂ lam (Iic 0) = 0 := by
  rw [generalizedKMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun _ hz ↦ generalizedKPDF_of_nonpos hz,
    lintegral_zero]

/-- Samples from `generalizedKMeasure m₁ m₂ lam` are almost surely strictly positive. -/
theorem ae_pos_generalizedKMeasure (m₁ m₂ lam : ℝ) :
    ∀ᵐ z ∂generalizedKMeasure m₁ m₂ lam, 0 < z := by
  rw [ae_iff]; simpa only [not_lt, ← Iic_def] using generalizedKMeasure_Iic_zero m₁ m₂ lam

/-- Every generalized-$K$ measure has null singletons (is atomless). -/
instance instNullSingletonClassGeneralizedKMeasure (m₁ m₂ lam : ℝ) :
    NullSingletonClass (generalizedKMeasure m₁ m₂ lam) := by
  rw [generalizedKMeasure_def]; infer_instance

/-- The Radon–Nikodym derivative of `generalizedKMeasure m₁ m₂ lam` against Lebesgue measure. -/
theorem rnDeriv_generalizedKMeasure (m₁ m₂ lam : ℝ) :
    (generalizedKMeasure m₁ m₂ lam).rnDeriv volume =ᵐ[volume] generalizedKPDF m₁ m₂ lam :=
  Measure.rnDeriv_withDensity volume (measurable_generalizedKPDF m₁ m₂ lam)

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability against `generalizedKMeasure` reduces to density-weighted integrability. -/
theorem integrable_generalizedKMeasure_iff (m₁ m₂ lam : ℝ) {g : ℝ → E} :
    Integrable g (generalizedKMeasure m₁ m₂ lam) ↔
      Integrable fun z ↦ generalizedKPDFReal m₁ m₂ lam z • g z := by
  rw [generalizedKMeasure_def, funext (generalizedKPDF_def m₁ m₂ lam)]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_generalizedKPDFReal m₁ m₂ lam).aemeasurable
    (ae_of_all _ (generalizedKPDFReal_nonneg m₁ m₂ lam))

/-- Integration against `generalizedKMeasure` equals density-weighted Lebesgue integration. -/
theorem integral_generalizedKMeasure_eq (m₁ m₂ lam : ℝ) (g : ℝ → E) :
    ∫ z, g z ∂generalizedKMeasure m₁ m₂ lam =
      ∫ z, generalizedKPDFReal m₁ m₂ lam z • g z := by
  rw [generalizedKMeasure_def, funext (generalizedKPDF_def m₁ m₂ lam)]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_generalizedKPDFReal m₁ m₂ lam).aemeasurable
    (ae_of_all _ (generalizedKPDFReal_nonneg m₁ m₂ lam)) g

end Transfer

/-! ### Macdonald convolution identity and Nakagami product law -/

private lemma mul_nakagamiPDFReal_eq_gigKernel {κ m₁ Ω₁ m₂ Ω₂ z x : ℝ}
    (hκ : 0 < κ) (hm₁ : 0 < m₁) (hΩ₁ : 0 < Ω₁) (hm₂ : 0 < m₂) (hΩ₂ : 0 < Ω₂)
    (hz : 0 < z) (hx : 0 < x) :
    x⁻¹ * TauCeti.Probability.nakagamiPDFReal m₁ Ω₁ (z / (κ * x)) *
        TauCeti.Probability.nakagamiPDFReal m₂ Ω₂ x =
      (2 * κ * (m₁ / (κ ^ 2 * Ω₁)) ^ m₁ * (m₂ / Ω₂) ^ m₂ /
          (Real.Gamma m₁ * Real.Gamma m₂) * z ^ (2 * m₁ - 1)) *
        (|2 * x| • gigKernel (m₂ - m₁) (2 * (m₂ / Ω₂))
          (2 * (m₁ / (κ ^ 2 * Ω₁)) * z ^ 2) (x ^ 2)) := by
  have hzx : 0 < z / (κ * x) := div_pos hz (mul_pos hκ hx)
  set α₁ := m₁ / (κ ^ 2 * Ω₁); set α₂ := m₂ / Ω₂
  have hα₁ : 0 < α₁ := div_pos hm₁ (mul_pos (sq_pos_of_pos hκ) hΩ₁)
  have hm₁Ω₁ : m₁ / Ω₁ = κ ^ 2 * α₁ := by dsimp only [α₁]; field_simp [hκ.ne', hΩ₁.ne']
  have hκpow : (m₁ / Ω₁) ^ m₁ * (z / (κ * x)) ^ (2 * m₁ - 1) =
      κ * α₁ ^ m₁ * z ^ (2 * m₁ - 1) * x ^ (1 - 2 * m₁) := by
    rw [hm₁Ω₁, Real.mul_rpow (sq_pos_of_pos hκ).le hα₁.le, ← Real.rpow_natCast κ 2,
      ← Real.rpow_mul hκ.le, Real.div_rpow hz.le (mul_pos hκ hx).le, Real.mul_rpow hκ.le hx.le,
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg hκ.le, ← Real.rpow_neg hx.le]
    have hκ1 : κ ^ ((2 : ℕ) * m₁) * κ ^ (-(2 * m₁ - 1)) = κ := by
      rw [← Real.rpow_add hκ, show ((2 : ℕ) : ℝ) * m₁ + -(2 * m₁ - 1) = 1 by push_cast; ring,
        Real.rpow_one]
    rw [show -(2 * m₁ - 1) = 1 - 2 * m₁ by ring] at hκ1 ⊢
    linear_combination α₁ ^ m₁ * z ^ (2 * m₁ - 1) * x ^ (1 - 2 * m₁) * hκ1
  have hxpow : x⁻¹ * x ^ (1 - 2 * m₁) * x ^ (2 * m₂ - 1) = x * (x ^ 2) ^ (m₂ - m₁ - 1) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx, ← Real.rpow_add hx,
      ← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    nth_rw 2 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; congr 1; push_cast; ring
  have hexp' : Real.exp (-(m₁ / Ω₁ * (z / (κ * x)) ^ 2)) * Real.exp (-(m₂ / Ω₂ * x ^ 2)) =
      Real.exp (-(2 * α₂ * x ^ 2 + 2 * α₁ * z ^ 2 / x ^ 2) / 2) := by
    rw [← Real.exp_add, hm₁Ω₁]; congr 1; dsimp only [α₂]; field_simp [hκ.ne', hx.ne']; ring
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm₁ hΩ₁ hzx,
    TauCeti.Probability.nakagamiPDFReal_of_pos hm₂ hΩ₂ hx,
    gigKernel_of_pos _ _ _ (sq_pos_of_pos hx), smul_eq_mul, abs_of_pos (mul_pos two_pos hx)]
  calc
    x⁻¹ * (2 * (m₁ / Ω₁) ^ m₁ / Real.Gamma m₁ * (z / (κ * x)) ^ (2 * m₁ - 1) *
        Real.exp (-(m₁ / Ω₁ * (z / (κ * x)) ^ 2))) *
      (2 * (m₂ / Ω₂) ^ m₂ / Real.Gamma m₂ * x ^ (2 * m₂ - 1) *
        Real.exp (-(m₂ / Ω₂ * x ^ 2)))
      = 4 * α₂ ^ m₂ / (Real.Gamma m₁ * Real.Gamma m₂) *
          ((m₁ / Ω₁) ^ m₁ * (z / (κ * x)) ^ (2 * m₁ - 1)) * (x⁻¹ * x ^ (2 * m₂ - 1)) *
          (Real.exp (-(m₁ / Ω₁ * (z / (κ * x)) ^ 2)) * Real.exp (-(m₂ / Ω₂ * x ^ 2))) := by
        dsimp only [α₂]; ring
    _ = 4 * κ * α₁ ^ m₁ * α₂ ^ m₂ / (Real.Gamma m₁ * Real.Gamma m₂) * z ^ (2 * m₁ - 1) *
          (x⁻¹ * x ^ (1 - 2 * m₁) * x ^ (2 * m₂ - 1)) *
          Real.exp (-(2 * α₂ * x ^ 2 + 2 * α₁ * z ^ 2 / x ^ 2) / 2) := by rw [hκpow, hexp']; ring
    _ = (2 * κ * α₁ ^ m₁ * α₂ ^ m₂ / (Real.Gamma m₁ * Real.Gamma m₂) * z ^ (2 * m₁ - 1)) *
          (2 * x * ((x ^ 2) ^ (m₂ - m₁ - 1) *
            Real.exp (-(2 * α₂ * x ^ 2 + 2 * α₁ * z ^ 2 / x ^ 2) / 2))) := by rw [hxpow]; ring

private lemma image_sq_Ioi : (fun x : ℝ ↦ x ^ 2) '' Ioi 0 = Ioi 0 := by
  ext u; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ sq_pos_of_pos hx,
    fun hu ↦ ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩

/-- Integrability of the Macdonald scale-product convolution integrand on `(0, ∞)`. -/
theorem integrableOn_mul_nakagamiPDFReal_Ioi {κ m₁ Ω₁ m₂ Ω₂ z : ℝ}
    (hκ : 0 < κ) (hm₁ : 0 < m₁) (hΩ₁ : 0 < Ω₁) (hm₂ : 0 < m₂) (hΩ₂ : 0 < Ω₂) (hz : 0 < z) :
    IntegrableOn (fun x : ℝ ↦
      x⁻¹ * TauCeti.Probability.nakagamiPDFReal m₁ Ω₁ (z / (κ * x)) *
        TauCeti.Probability.nakagamiPDFReal m₂ Ω₂ x) (Ioi 0) := by
  set α₁ := m₁ / (κ ^ 2 * Ω₁); set α₂ := m₂ / Ω₂
  have ha : 0 < 2 * α₂ := mul_pos two_pos (div_pos hm₂ hΩ₂)
  have hb : 0 < 2 * α₁ * z ^ 2 :=
    mul_pos (mul_pos two_pos (div_pos hm₁ (mul_pos (sq_pos_of_pos hκ) hΩ₁))) (sq_pos_of_pos hz)
  have hinj : InjOn (fun x : ℝ ↦ x ^ 2) (Ioi 0) :=
    (pow_left_strictMonoOn₀ two_ne_zero).injOn.mono fun _ hx ↦ le_of_lt hx
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Ioi 0) x :=
    fun x _ ↦ (by simpa using hasDerivAt_pow 2 x : HasDerivAt _ _ x).hasDerivWithinAt
  have hgig : IntegrableOn (gigKernel (m₂ - m₁) (2 * α₂) (2 * α₁ * z ^ 2))
      ((fun x : ℝ ↦ x ^ 2) '' Ioi 0) :=
    image_sq_Ioi.symm ▸ integrableOn_gigKernel_Ioi (m₂ - m₁) ha hb
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj] at hgig
  exact IntegrableOn.congr_fun
    (hgig.const_mul (2 * κ * α₁ ^ m₁ * α₂ ^ m₂ /
      (Real.Gamma m₁ * Real.Gamma m₂) * z ^ (2 * m₁ - 1)))
    (fun x hx ↦ (mul_nakagamiPDFReal_eq_gigKernel hκ hm₁ hΩ₁ hm₂ hΩ₂ hz hx).symm)
    measurableSet_Ioi

/-- **Macdonald scale-product convolution identity**: for positive parameters and `0 < z`, the
multiplicative convolution of two Nakagami densities evaluates to `generalizedKPDFReal` with
`lam = √(m₁ * m₂ / (κ ^ 2 * Ω₁ * Ω₂))`. -/
theorem integral_mul_nakagamiPDFReal_Ioi {κ m₁ Ω₁ m₂ Ω₂ z : ℝ}
    (hκ : 0 < κ) (hm₁ : 0 < m₁) (hΩ₁ : 0 < Ω₁) (hm₂ : 0 < m₂) (hΩ₂ : 0 < Ω₂) (hz : 0 < z) :
    κ⁻¹ * ∫ x in Ioi (0 : ℝ),
        x⁻¹ * TauCeti.Probability.nakagamiPDFReal m₁ Ω₁ (z / (κ * x)) *
          TauCeti.Probability.nakagamiPDFReal m₂ Ω₂ x =
      generalizedKPDFReal m₁ m₂ (Real.sqrt (m₁ * m₂ / (κ ^ 2 * Ω₁ * Ω₂))) z := by
  set α₁ := m₁ / (κ ^ 2 * Ω₁); set α₂ := m₂ / Ω₂
  set lam := Real.sqrt (m₁ * m₂ / (κ ^ 2 * Ω₁ * Ω₂))
  have hα₁ : 0 < α₁ := div_pos hm₁ (mul_pos (sq_pos_of_pos hκ) hΩ₁)
  have hα₂ : 0 < α₂ := div_pos hm₂ hΩ₂
  have hlam_eq : lam = Real.sqrt (α₁ * α₂) := by dsimp only [lam, α₁, α₂]; congr 1; ring
  have hlam : 0 < lam := hlam_eq ▸ Real.sqrt_pos.mpr (mul_pos hα₁ hα₂)
  have hinj : InjOn (fun x : ℝ ↦ x ^ 2) (Ioi 0) :=
    (pow_left_strictMonoOn₀ two_ne_zero).injOn.mono fun _ hx ↦ le_of_lt hx
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ t ^ 2) (2 * x) (Ioi 0) x :=
    fun x _ ↦ (by simpa using hasDerivAt_pow 2 x : HasDerivAt _ _ x).hasDerivWithinAt
  have hint_sq : ∫ x in Ioi (0 : ℝ),
      |2 * x| • gigKernel (m₂ - m₁) (2 * α₂) (2 * α₁ * z ^ 2) (x ^ 2) =
      gigNormConst (m₂ - m₁) (2 * α₂) (2 * α₁ * z ^ 2) := by
    rw [← integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj, image_sq_Ioi,
      integral_gigKernel_Ioi (m₂ - m₁) (mul_pos two_pos hα₂)
        (mul_pos (mul_pos two_pos hα₁) (sq_pos_of_pos hz))]
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun x hx ↦ mul_nakagamiPDFReal_eq_gigKernel hκ hm₁ hΩ₁ hm₂ hΩ₂ hz hx),
    integral_const_mul, hint_sq, gigNormConst_def, generalizedKPDFReal_of_pos hm₁ hm₂ hlam hz]
  have hab_sqrt : Real.sqrt (2 * α₂ * (2 * α₁ * z ^ 2)) = 2 * lam * z := by
    rw [hlam_eq, show 2 * α₂ * (2 * α₁ * z ^ 2) = (α₁ * α₂) * (2 * z) ^ 2 by ring,
      Real.sqrt_mul (mul_pos hα₁ hα₂).le, Real.sqrt_sq (by positivity : 0 ≤ 2 * z)]; ring
  have hba_pow : (2 * α₁ * z ^ 2 / (2 * α₂)) ^ ((m₂ - m₁) / 2) =
      α₁ ^ ((m₂ - m₁) / 2) * α₂ ^ (-(m₂ - m₁) / 2) * z ^ (m₂ - m₁) := by
    rw [show 2 * α₁ * z ^ 2 / (2 * α₂) = (α₁ / α₂) * z ^ 2 by field_simp,
      Real.mul_rpow (div_pos hα₁ hα₂).le (sq_nonneg z), Real.div_rpow hα₁.le hα₂.le,
      div_eq_mul_inv, ← Real.rpow_neg hα₂.le, ← Real.rpow_natCast z 2, ← Real.rpow_mul hz.le,
      show -(m₂ - m₁) / 2 = -((m₂ - m₁) / 2) by ring,
      show ((2 : ℕ) : ℝ) * ((m₂ - m₁) / 2) = m₂ - m₁ by push_cast; ring]
  have hα_lam : α₁ ^ m₁ * α₁ ^ ((m₂ - m₁) / 2) * (α₂ ^ m₂ * α₂ ^ (-(m₂ - m₁) / 2)) =
      lam ^ (m₁ + m₂) := by
    rw [← Real.rpow_add hα₁, ← Real.rpow_add hα₂,
      show m₁ + (m₂ - m₁) / 2 = (m₁ + m₂) / 2 by ring,
      show m₂ + -(m₂ - m₁) / 2 = (m₁ + m₂) / 2 by ring,
      ← Real.mul_rpow hα₁.le hα₂.le, hlam_eq, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (mul_pos hα₁ hα₂).le, show (1 / 2 : ℝ) * (m₁ + m₂) = (m₁ + m₂) / 2 by ring]
  have hz_pow : z ^ (2 * m₁ - 1) * z ^ (m₂ - m₁) = z ^ (m₁ + m₂ - 1) := by
    rw [← Real.rpow_add hz]; congr 1; ring
  rw [hab_sqrt, hba_pow]
  calc
    κ⁻¹ * (2 * κ * α₁ ^ m₁ * α₂ ^ m₂ / (Real.Gamma m₁ * Real.Gamma m₂) * z ^ (2 * m₁ - 1) *
        (2 * (α₁ ^ ((m₂ - m₁) / 2) * α₂ ^ (-(m₂ - m₁) / 2) * z ^ (m₂ - m₁)) *
          Real.besselK (m₂ - m₁) (2 * lam * z)))
      = 4 * (κ⁻¹ * κ) *
          (α₁ ^ m₁ * α₁ ^ ((m₂ - m₁) / 2) * (α₂ ^ m₂ * α₂ ^ (-(m₂ - m₁) / 2))) /
          (Real.Gamma m₁ * Real.Gamma m₂) * (z ^ (2 * m₁ - 1) * z ^ (m₂ - m₁)) *
          Real.besselK (m₂ - m₁) (2 * lam * z) := by ring
    _ = 4 * lam ^ (m₁ + m₂) / (Real.Gamma m₁ * Real.Gamma m₂) * z ^ (m₁ + m₂ - 1) *
          Real.besselK (m₂ - m₁) (2 * lam * z) := by
        rw [inv_mul_cancel₀ hκ.ne', mul_one, hα_lam, hz_pow]

private lemma map_const_mul_withDensity {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    (volume.withDensity g).map (fun y : ℝ ↦ c * y) =
      volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal c⁻¹ * g (z / c)) := by
  have himg : (fun y : ℝ ↦ c * y) '' univ = univ := by
    ext z; exact ⟨fun _ ↦ mem_univ z, fun _ ↦ ⟨z / c, mem_univ _, mul_div_cancel₀ z hc.ne'⟩⟩
  have hderiv : ∀ y ∈ (univ : Set ℝ), HasDerivWithinAt (fun t : ℝ ↦ c * t) c univ y :=
    fun y _ ↦ (((hasDerivAt_id y).const_mul c).congr_deriv (mul_one c)).hasDerivWithinAt
  have hweight : g = fun y : ℝ ↦
      ENNReal.ofReal |c| * (ENNReal.ofReal c⁻¹ * g ((c * y) / c)) := by
    ext y; rw [abs_of_pos hc, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul, mul_div_cancel_left₀ y hc.ne']
  conv_lhs => rw [← Measure.restrict_univ (μ := volume), hweight]
  rw [TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun z ↦ ENNReal.ofReal c⁻¹ * g (z / c)) MeasurableSet.univ hderiv
    (mul_right_injective₀ hc.ne').injOn, himg, Measure.restrict_univ]

/-- **Measure-level Nakagami product law**: pushing the product of two valid Nakagami measures
forward along `(y, x) ↦ κ * y * x` (`0 < κ`) gives `generalizedKMeasure` with parameter
`√(m₁ * m₂ / (κ ^ 2 * Ω₁ * Ω₂))`. -/
theorem map_mul_prod_nakagamiMeasure {κ m₁ Ω₁ m₂ Ω₂ : ℝ}
    (hκ : 0 < κ) (hm₁ : 0 < m₁) (hΩ₁ : 0 < Ω₁) (hm₂ : 0 < m₂) (hΩ₂ : 0 < Ω₂) :
    ((TauCeti.Probability.nakagamiMeasure m₁ Ω₁).prod
        (TauCeti.Probability.nakagamiMeasure m₂ Ω₂)).map (fun p : ℝ × ℝ ↦ κ * p.1 * p.2) =
      generalizedKMeasure m₁ m₂ (Real.sqrt (m₁ * m₂ / (κ ^ 2 * Ω₁ * Ω₂))) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₁ hΩ₁
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₂ hΩ₂
  set μ₁ := TauCeti.Probability.nakagamiMeasure m₁ Ω₁
  set μ₂ := TauCeti.Probability.nakagamiMeasure m₂ Ω₂
  ext s hs
  have hmeas_mul : Measurable (fun p : ℝ × ℝ ↦ κ * p.1 * p.2) := by fun_prop
  rw [Measure.map_apply hmeas_mul hs, Measure.prod_apply_symm (hmeas_mul hs),
    generalizedKMeasure_def, withDensity_apply _ hs]
  have hμ₂_eq : μ₂ = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (TauCeti.Probability.nakagamiPDF m₂ Ω₂) := by
    rw [← restrict_withDensity measurableSet_Ioi,
      ← TauCeti.Probability.nakagamiMeasure_eq_withDensity,
      Measure.restrict_eq_self_of_ae_mem (TauCeti.Probability.ae_pos_nakagamiMeasure m₂ Ω₂)]
  rw [hμ₂_eq, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (TauCeti.Probability.measurable_nakagamiPDF m₂ Ω₂)
    (ae_of_all _ fun x ↦ by
      rw [TauCeti.Probability.nakagamiPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)]
  have hslice : ∀ x ∈ Ioi (0 : ℝ),
      (TauCeti.Probability.nakagamiPDF m₂ Ω₂ *
          fun x ↦ μ₁ ((fun y ↦ (y, x)) ⁻¹' ((fun p : ℝ × ℝ ↦ κ * p.1 * p.2) ⁻¹' s))) x =
        ∫⁻ z in s, ENNReal.ofReal
          (κ⁻¹ * (x⁻¹ * TauCeti.Probability.nakagamiPDFReal m₁ Ω₁ (z / (κ * x)) *
            TauCeti.Probability.nakagamiPDFReal m₂ Ω₂ x)) := by
    intro x (hx : 0 < x)
    have hκx : 0 < κ * x := mul_pos hκ hx
    have hpre : (fun y : ℝ ↦ (y, x)) ⁻¹' ((fun p : ℝ × ℝ ↦ κ * p.1 * p.2) ⁻¹' s) =
        (fun y : ℝ ↦ (κ * x) * y) ⁻¹' s := by
      ext y; simp only [mem_preimage]; rw [show κ * y * x = (κ * x) * y by ring]
    simp only [Pi.mul_apply, hpre]
    rw [← Measure.map_apply (by fun_prop) hs,
      show μ₁ = volume.withDensity (TauCeti.Probability.nakagamiPDF m₁ Ω₁) from
        TauCeti.Probability.nakagamiMeasure_eq_withDensity m₁ Ω₁,
      map_const_mul_withDensity hκx, withDensity_apply _ hs,
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun hs fun z _ ↦ ?_
    rw [TauCeti.Probability.nakagamiPDF_eq_ofReal, TauCeti.Probability.nakagamiPDF_eq_ofReal,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hκx.le),
      ← ENNReal.ofReal_mul (TauCeti.Probability.nakagamiPDFReal_nonneg m₂ Ω₂ x)]
    congr 1; rw [mul_inv]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hslice, lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_congr_fun hs fun z _ ↦ ?_
  rcases le_or_gt z 0 with hz | hz
  · rw [generalizedKPDF_of_nonpos hz]
    refine setLIntegral_eq_zero measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [TauCeti.Probability.nakagamiPDFReal_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg hz (mul_pos hκ hx).le)]
    simp
  · have hint := (integrableOn_mul_nakagamiPDFReal_Ioi hκ hm₁ hΩ₁ hm₂ hΩ₂ hz).const_mul κ⁻¹
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x : ℝ ↦
        κ⁻¹ * (x⁻¹ * TauCeti.Probability.nakagamiPDFReal m₁ Ω₁ (z / (κ * x)) *
          TauCeti.Probability.nakagamiPDFReal m₂ Ω₂ x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact mul_nonneg (inv_nonneg.mpr hκ.le) (mul_nonneg
        (mul_nonneg (inv_nonneg.mpr hx.le) (TauCeti.Probability.nakagamiPDFReal_nonneg m₁ Ω₁ _))
        (TauCeti.Probability.nakagamiPDFReal_nonneg m₂ Ω₂ x))
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
      integral_mul_nakagamiPDFReal_Ioi hκ hm₁ hΩ₁ hm₂ hΩ₂ hz, ← generalizedKPDF_def]

/-- Unscaled (`κ = 1`) pushforward of the product of two Nakagami measures under multiplication. -/
theorem map_mul_prod_nakagamiMeasure_one {m₁ Ω₁ m₂ Ω₂ : ℝ}
    (hm₁ : 0 < m₁) (hΩ₁ : 0 < Ω₁) (hm₂ : 0 < m₂) (hΩ₂ : 0 < Ω₂) :
    ((TauCeti.Probability.nakagamiMeasure m₁ Ω₁).prod
        (TauCeti.Probability.nakagamiMeasure m₂ Ω₂)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      generalizedKMeasure m₁ m₂ (Real.sqrt (m₁ * m₂ / (Ω₁ * Ω₂))) := by
  simpa only [one_mul, one_pow] using map_mul_prod_nakagamiMeasure one_pos hm₁ hΩ₁ hm₂ hΩ₂

/-- **Nakagami product law for independent random variables**: if `X₁` and `X₂` are `P`-independent
with laws `nakagamiMeasure m₁ Ω₁` and `nakagamiMeasure m₂ Ω₂` at positive parameters, then
`ω ↦ κ * X₁ ω * X₂ ω` (`0 < κ`) has law
`generalizedKMeasure m₁ m₂ √(m₁ * m₂ / (κ ^ 2 * Ω₁ * Ω₂))` under `P`. -/
theorem hasLaw_mul_nakagamiMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} {κ m₁ Ω₁ m₂ Ω₂ : ℝ}
    (hκ : 0 < κ) (hm₁ : 0 < m₁) (hΩ₁ : 0 < Ω₁) (hm₂ : 0 < m₂) (hΩ₂ : 0 < Ω₂)
    (hindep : IndepFun X₁ X₂ P)
    (h₁ : HasLaw X₁ (TauCeti.Probability.nakagamiMeasure m₁ Ω₁) P)
    (h₂ : HasLaw X₂ (TauCeti.Probability.nakagamiMeasure m₂ Ω₂) P) :
    HasLaw (fun ω ↦ κ * X₁ ω * X₂ ω)
      (generalizedKMeasure m₁ m₂ (Real.sqrt (m₁ * m₂ / (κ ^ 2 * Ω₁ * Ω₂)))) P := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₁ hΩ₁
  let _ : IsProbabilityMeasure P := h₁.isProbabilityMeasure
  have hmul : HasLaw (fun p : ℝ × ℝ ↦ κ * p.1 * p.2)
      (generalizedKMeasure m₁ m₂ (Real.sqrt (m₁ * m₂ / (κ ^ 2 * Ω₁ * Ω₂))))
      ((TauCeti.Probability.nakagamiMeasure m₁ Ω₁).prod
        (TauCeti.Probability.nakagamiMeasure m₂ Ω₂)) := by
    rw [← map_mul_prod_nakagamiMeasure hκ hm₁ hΩ₁ hm₂ hΩ₂]
    exact hasLaw_map (by fun_prop)
  exact hmul.fun_comp (hindep.hasLaw_prod h₁ h₂)

private lemma map_mul_canonical_nakagamiMeasure {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) :
    ((TauCeti.Probability.nakagamiMeasure m₁ m₁).prod
        (TauCeti.Probability.nakagamiMeasure m₂ (m₂ / lam ^ 2))).map
      (fun p : ℝ × ℝ ↦ p.1 * p.2) = generalizedKMeasure m₁ m₂ lam := by
  rw [map_mul_prod_nakagamiMeasure_one hm₁ hm₁ hm₂ (div_pos hm₂ (sq_pos_of_pos hlam)),
    show m₁ * m₂ / (m₁ * (m₂ / lam ^ 2)) = lam ^ 2 by field_simp [hm₁.ne', hm₂.ne', hlam.ne'],
    Real.sqrt_sq hlam.le]

/-- For `0 < m₁`, `0 < m₂`, and `0 < lam`, `generalizedKMeasure m₁ m₂ lam` is a probability
measure. -/
theorem isProbabilityMeasure_generalizedKMeasure {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) :
    IsProbabilityMeasure (generalizedKMeasure m₁ m₂ lam) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₁ hm₁
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₂
    (div_pos hm₂ (sq_pos_of_pos hlam))
  rw [← map_mul_canonical_nakagamiMeasure hm₁ hm₂ hlam]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `generalizedKMeasure m₁ m₂ lam` is a probability measure iff `0 < m₁ ∧ 0 < m₂ ∧ 0 < lam`. -/
@[simp]
theorem isProbabilityMeasure_generalizedKMeasure_iff {m₁ m₂ lam : ℝ} :
    IsProbabilityMeasure (generalizedKMeasure m₁ m₂ lam) ↔ 0 < m₁ ∧ 0 < m₂ ∧ 0 < lam := by
  refine ⟨fun hp ↦ ?_, fun ⟨hm₁, hm₂, hlam⟩ ↦
    isProbabilityMeasure_generalizedKMeasure hm₁ hm₂ hlam⟩
  by_contra h; rw [generalizedKMeasure_of_not_pos h] at hp; exact not_isProbabilityMeasure_zero hp

/-- Every generalized-$K$ measure is finite, including the invalid zero branch. -/
instance instIsFiniteMeasureGeneralizedKMeasure (m₁ m₂ lam : ℝ) :
    IsFiniteMeasure (generalizedKMeasure m₁ m₂ lam) := by
  by_cases h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < lam
  · let _ := isProbabilityMeasure_generalizedKMeasure h.1 h.2.1 h.2.2; infer_instance
  · rw [generalizedKMeasure_of_not_pos h]; infer_instance

/-- At positive parameters, the extended generalized-$K$ density integrates to `1`. -/
@[simp]
theorem lintegral_generalizedKPDF_eq_one {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) :
    ∫⁻ z, generalizedKPDF m₁ m₂ lam z = 1 := by
  let _ := isProbabilityMeasure_generalizedKMeasure hm₁ hm₂ hlam
  simpa [generalizedKMeasure_def, withDensity_apply] using
    (measure_univ (μ := generalizedKMeasure m₁ m₂ lam))

/-- The real generalized-$K$ density is Lebesgue integrable on `ℝ` for all parameters. -/
theorem integrable_generalizedKPDFReal (m₁ m₂ lam : ℝ) :
    Integrable (generalizedKPDFReal m₁ m₂ lam) :=
  TauCeti.Probability.integrable_of_eq_withDensity (generalizedKMeasure_def m₁ m₂ lam)
    (measurable_generalizedKPDFReal m₁ m₂ lam).aemeasurable
    (ae_of_all _ (generalizedKPDFReal_nonneg m₁ m₂ lam))

/-- At positive parameters, the real generalized-$K$ density integrates to `1` over `ℝ`. -/
theorem integral_generalizedKPDFReal_eq_one {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) :
    ∫ z, generalizedKPDFReal m₁ m₂ lam z = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (generalizedKPDFReal_nonneg m₁ m₂ lam))
      (measurable_generalizedKPDFReal m₁ m₂ lam).aestronglyMeasurable,
    ← funext (generalizedKPDF_def m₁ m₂ lam),
    lintegral_generalizedKPDF_eq_one hm₁ hm₂ hlam, ENNReal.toReal_one]

/-- Positive scaling of `generalizedKMeasure` divides `lam` by `c` (`0 < c`). -/
theorem generalizedKMeasure_map_const_mul {m₁ m₂ lam c : ℝ} (hc : 0 < c) :
    (generalizedKMeasure m₁ m₂ lam).map (fun z : ℝ ↦ c * z) =
      generalizedKMeasure m₁ m₂ (lam / c) := by
  by_cases h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < lam
  · obtain ⟨hm₁, hm₂, hlam⟩ := h
    rw [← map_mul_canonical_nakagamiMeasure hm₁ hm₂ hlam,
      Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def]
    simp_rw [← mul_assoc]
    rw [map_mul_prod_nakagamiMeasure hc hm₁ hm₁ hm₂ (div_pos hm₂ (sq_pos_of_pos hlam)),
      show m₁ * m₂ / (c ^ 2 * m₁ * (m₂ / lam ^ 2)) = (lam / c) ^ 2 by
        field_simp [hm₁.ne', hm₂.ne', hlam.ne', hc.ne'],
      Real.sqrt_sq (div_pos hlam hc).le]
  · have h' : ¬ (0 < m₁ ∧ 0 < m₂ ∧ 0 < lam / c) := fun ⟨hm₁, hm₂, hlc⟩ ↦
      h ⟨hm₁, hm₂, by simpa [div_mul_cancel₀ lam hc.ne'] using mul_pos hlc hc⟩
    rw [generalizedKMeasure_of_not_pos h, generalizedKMeasure_of_not_pos h', Measure.map_zero]

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {m₁ m₂ lam : ℝ}

/-- Any random variable with law `generalizedKMeasure m₁ m₂ lam` admits a Lebesgue density. -/
theorem hasPDF_of_hasLaw_generalizedKMeasure
    (hX : HasLaw X (generalizedKMeasure m₁ m₂ lam) P) : HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_generalizedKPDF m₁ m₂ lam).aemeasurable hX

/-- The Lebesgue density of a `generalizedKMeasure` variable equals `generalizedKPDF` a.e. -/
theorem pdf_eq_generalizedKPDF_of_hasLaw_generalizedKMeasure
    (hX : HasLaw X (generalizedKMeasure m₁ m₂ lam) P) :
    pdf X P volume =ᵐ[volume] generalizedKPDF m₁ m₂ lam :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_generalizedKPDF m₁ m₂ lam).aemeasurable hX

end RandomVariables

/-! ### Exact raw moments and strict variance positivity -/

private lemma ae_pos_prod_nakagamiMeasure {m₁ Ω₁ m₂ Ω₂ : ℝ} (hm₂ : 0 < m₂) (hΩ₂ : 0 < Ω₂) :
    ∀ᵐ p ∂(TauCeti.Probability.nakagamiMeasure m₁ Ω₁).prod
      (TauCeti.Probability.nakagamiMeasure m₂ Ω₂), 0 < p.1 ∧ 0 < p.2 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₂ hΩ₂
  exact (Measure.ae_prod_iff_ae_ae
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))).mpr
    ((TauCeti.Probability.ae_pos_nakagamiMeasure m₁ Ω₁).mono fun _ hx ↦
      (TauCeti.Probability.ae_pos_nakagamiMeasure m₂ Ω₂).mono fun _ hy ↦ ⟨hx, hy⟩)

private lemma lintegral_enorm_rpow_nakagamiMeasure_ne_zero {m Ω : ℝ}
    (hm : 0 < m) (hΩ : 0 < Ω) (q : ℝ) :
    ∫⁻ x, ‖x ^ q‖ₑ ∂TauCeti.Probability.nakagamiMeasure m Ω ≠ 0 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
  rw [ne_eq, lintegral_eq_zero_iff (by fun_prop)]
  intro hae
  have hfalse : ∀ᵐ _ ∂TauCeti.Probability.nakagamiMeasure m Ω, False := by
    filter_upwards [hae, TauCeti.Probability.ae_pos_nakagamiMeasure m Ω] with x hx0 hx
    exact (Real.rpow_pos_of_pos hx q).ne' (eNorm_eq_zero.mp hx0)
  have h0 : TauCeti.Probability.nakagamiMeasure m Ω univ = 0 := by simpa using ae_iff.mp hfalse
  have hu := measure_univ (μ := TauCeti.Probability.nakagamiMeasure m Ω)
  rw [h0] at hu
  exact zero_ne_one hu

/-- **Real-power integrability**: for positive parameters and `-2 * min m₁ m₂ < q`, `z ↦ z ^ q` is
integrable with respect to `generalizedKMeasure m₁ m₂ lam`. -/
theorem integrable_rpow_generalizedKMeasure {m₁ m₂ lam q : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) (hq : -2 * min m₁ m₂ < q) :
    Integrable (fun z : ℝ ↦ z ^ q) (generalizedKMeasure m₁ m₂ lam) := by
  have hq₁ : -2 * m₁ < q := lt_of_le_of_lt (by linarith [min_le_left m₁ m₂]) hq
  have hq₂ : -2 * m₂ < q := lt_of_le_of_lt (by linarith [min_le_right m₁ m₂]) hq
  have hΩ₂ : 0 < m₂ / lam ^ 2 := div_pos hm₂ (sq_pos_of_pos hlam)
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₁ hm₁
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₂ hΩ₂
  rw [← map_mul_canonical_nakagamiMeasure hm₁ hm₂ hlam,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  refine (((TauCeti.Probability.integrable_rpow_nakagamiMeasure_iff hm₁ hm₁ q).mpr hq₁).mul_prod
    ((TauCeti.Probability.integrable_rpow_nakagamiMeasure_iff hm₂ hΩ₂ q).mpr hq₂)).congr ?_
  filter_upwards [ae_pos_prod_nakagamiMeasure hm₂ hΩ₂] with p ⟨hp₁, hp₂⟩
  exact (Real.mul_rpow hp₁.le hp₂.le).symm

/-- **Sharp real-power integrability domain**: for `0 < m₁`, `0 < m₂`, and `0 < lam`, `z ↦ z ^ q`
is integrable under `generalizedKMeasure m₁ m₂ lam` if and only if `-2 * min m₁ m₂ < q`. -/
@[simp]
theorem integrable_rpow_generalizedKMeasure_iff {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) (q : ℝ) :
    Integrable (fun z : ℝ ↦ z ^ q) (generalizedKMeasure m₁ m₂ lam) ↔ -2 * min m₁ m₂ < q := by
  refine ⟨fun hint ↦ ?_, integrable_rpow_generalizedKMeasure hm₁ hm₂ hlam⟩
  have hΩ₂ : 0 < m₂ / lam ^ 2 := div_pos hm₂ (sq_pos_of_pos hlam)
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₁ hm₁
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₂ hΩ₂
  let μ₁ := TauCeti.Probability.nakagamiMeasure m₁ m₁
  let μ₂ := TauCeti.Probability.nakagamiMeasure m₂ (m₂ / lam ^ 2)
  rw [← map_mul_canonical_nakagamiMeasure hm₁ hm₂ hlam,
    integrable_map_measure (by fun_prop) (by fun_prop)] at hint
  have hint_mul : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ q * p.2 ^ q) (μ₁.prod μ₂) := by
    refine hint.congr ?_
    filter_upwards [ae_pos_prod_nakagamiMeasure hm₂ hΩ₂] with p ⟨hp₁, hp₂⟩
    exact Real.mul_rpow hp₁.le hp₂.le
  have hfin : (∫⁻ x, ‖x ^ q‖ₑ ∂μ₁) * (∫⁻ y, ‖y ^ q‖ₑ ∂μ₂) < ⊤ := by
    rw [← lintegral_prod_mul (by fun_prop) (by fun_prop)]
    refine lt_of_eq_of_lt (lintegral_congr_ae (ae_of_all _ fun _ ↦ ?_)) hint_mul.hasFiniteIntegral
    simp only [eNorm_mul]
  have h₁ : Integrable (fun x : ℝ ↦ x ^ q) μ₁ :=
    ⟨by fun_prop, ENNReal.lt_top_of_mul_ne_top_left hfin.ne
      (lintegral_enorm_rpow_nakagamiMeasure_ne_zero hm₂ hΩ₂ q)⟩
  have h₂ : Integrable (fun y : ℝ ↦ y ^ q) μ₂ :=
    ⟨by fun_prop, ENNReal.lt_top_of_mul_ne_top_right hfin.ne
      (lintegral_enorm_rpow_nakagamiMeasure_ne_zero hm₁ hm₁ q)⟩
  have hq₁ := (TauCeti.Probability.integrable_rpow_nakagamiMeasure_iff hm₁ hm₁ q).mp h₁
  have hq₂ := (TauCeti.Probability.integrable_rpow_nakagamiMeasure_iff hm₂ hΩ₂ q).mp h₂
  rcases min_cases m₁ m₂ with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith

/-- **Exact real-power moments**: for `0 < m₁`, `0 < m₂`, `0 < lam`, and `-2 * min m₁ m₂ < q`,
`∫ z, z ^ q ∂generalizedKMeasure m₁ m₂ lam =
lam ^ (-q) * (Γ(m₁ + q / 2) * Γ(m₂ + q / 2)) / (Γ(m₁) * Γ(m₂))`. -/
theorem integral_rpow_generalizedKMeasure {m₁ m₂ lam q : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) (hq : -2 * min m₁ m₂ < q) :
    ∫ z : ℝ, z ^ q ∂generalizedKMeasure m₁ m₂ lam =
      lam ^ (-q) * (Real.Gamma (m₁ + q / 2) * Real.Gamma (m₂ + q / 2)) /
        (Real.Gamma m₁ * Real.Gamma m₂) := by
  have hq₁ : -2 * m₁ < q := lt_of_le_of_lt (by linarith [min_le_left m₁ m₂]) hq
  have hq₂ : -2 * m₂ < q := lt_of_le_of_lt (by linarith [min_le_right m₁ m₂]) hq
  have hΩ₂ : 0 < m₂ / lam ^ 2 := div_pos hm₂ (sq_pos_of_pos hlam)
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₁ hm₁
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm₂ hΩ₂
  rw [← map_mul_canonical_nakagamiMeasure hm₁ hm₂ hlam, integral_map (by fun_prop) (by fun_prop)]
  have hae : (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ q) =ᵐ[(TauCeti.Probability.nakagamiMeasure m₁ m₁).prod
      (TauCeti.Probability.nakagamiMeasure m₂ (m₂ / lam ^ 2))]
      fun p : ℝ × ℝ ↦ p.1 ^ q * p.2 ^ q := by
    filter_upwards [ae_pos_prod_nakagamiMeasure hm₂ hΩ₂] with p ⟨hp₁, hp₂⟩
    exact Real.mul_rpow hp₁.le hp₂.le
  rw [integral_congr_ae hae, integral_prod_mul (fun x : ℝ ↦ x ^ q) (fun y : ℝ ↦ y ^ q),
    TauCeti.Probability.integral_rpow_nakagamiMeasure hm₁ hm₁ hq₁,
    TauCeti.Probability.integral_rpow_nakagamiMeasure hm₂ hΩ₂ hq₂,
    div_self hm₁.ne', Real.one_rpow, one_mul,
    show m₂ / lam ^ 2 / m₂ = (lam ^ 2)⁻¹ by field_simp [hm₂.ne'],
    Real.inv_rpow (sq_nonneg lam), ← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le,
    ← Real.rpow_neg hlam.le, show -(((2 : ℕ) : ℝ) * (q / 2)) = -q by push_cast; ring]
  ring

/-- Lebesgue density-integral form of the real-power moments on `(0, ∞)`. -/
theorem integral_rpow_mul_generalizedKPDFReal_Ioi {m₁ m₂ lam q : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) (hq : -2 * min m₁ m₂ < q) :
    ∫ z in Ioi (0 : ℝ), z ^ q * generalizedKPDFReal m₁ m₂ lam z =
      lam ^ (-q) * (Real.Gamma (m₁ + q / 2) * Real.Gamma (m₂ + q / 2)) /
        (Real.Gamma m₁ * Real.Gamma m₂) := by
  rw [← integral_rpow_generalizedKMeasure hm₁ hm₂ hlam hq, integral_generalizedKMeasure_eq]
  conv_rhs =>
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      fun z hz ↦ by simp [generalizedKPDFReal_of_nonpos (not_lt.mp hz)]]
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
    simpa only [smul_eq_mul] using mul_comm (z ^ q) (generalizedKPDFReal m₁ m₂ lam z)

/-- Every natural power `z ↦ z ^ k` is integrable under `generalizedKMeasure` for all parameters. -/
theorem integrable_pow_generalizedKMeasure (m₁ m₂ lam : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) (generalizedKMeasure m₁ m₂ lam) := by
  by_cases h : 0 < m₁ ∧ 0 < m₂ ∧ 0 < lam
  · obtain ⟨hm₁, hm₂, hlam⟩ := h
    have hmin : 0 < min m₁ m₂ := lt_min hm₁ hm₂
    simpa only [Real.rpow_natCast] using integrable_rpow_generalizedKMeasure hm₁ hm₂ hlam
      (q := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  · rw [generalizedKMeasure_of_not_pos h]; exact integrable_zero_measure

/-- **Exact natural-power moments** of `generalizedKMeasure m₁ m₂ lam`. -/
theorem integral_pow_generalizedKMeasure {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) (k : ℕ) :
    ∫ z : ℝ, z ^ k ∂generalizedKMeasure m₁ m₂ lam =
      lam ^ (-(k : ℝ)) * (Real.Gamma (m₁ + (k : ℝ) / 2) * Real.Gamma (m₂ + (k : ℝ) / 2)) /
        (Real.Gamma m₁ * Real.Gamma m₂) := by
  have hmin : 0 < min m₁ m₂ := lt_min hm₁ hm₂
  simpa only [Real.rpow_natCast] using integral_rpow_generalizedKMeasure hm₁ hm₂ hlam
    (q := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Lebesgue density-integral form of the natural-power moments on `(0, ∞)`. -/
theorem integral_pow_mul_generalizedKPDFReal_Ioi {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) (k : ℕ) :
    ∫ z in Ioi (0 : ℝ), z ^ k * generalizedKPDFReal m₁ m₂ lam z =
      lam ^ (-(k : ℝ)) * (Real.Gamma (m₁ + (k : ℝ) / 2) * Real.Gamma (m₂ + (k : ℝ) / 2)) /
        (Real.Gamma m₁ * Real.Gamma m₂) := by
  have hmin : 0 < min m₁ m₂ := lt_min hm₁ hm₂
  simpa only [Real.rpow_natCast] using integral_rpow_mul_generalizedKPDFReal_Ioi hm₁ hm₂ hlam
    (q := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Mean of a valid generalized-$K$ law. -/
@[simp]
theorem integral_id_generalizedKMeasure {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) :
    ∫ z : ℝ, z ∂generalizedKMeasure m₁ m₂ lam =
      lam⁻¹ * (Real.Gamma (m₁ + 1 / 2) * Real.Gamma (m₂ + 1 / 2)) /
        (Real.Gamma m₁ * Real.Gamma m₂) := by
  simpa only [pow_one, Nat.cast_one, Real.rpow_neg_one] using
    integral_pow_generalizedKMeasure hm₁ hm₂ hlam 1

/-- Second moment of a valid generalized-$K$ law: `m₁ * m₂ / lam ^ 2`. -/
@[simp]
theorem integral_sq_generalizedKMeasure {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) :
    ∫ z : ℝ, z ^ 2 ∂generalizedKMeasure m₁ m₂ lam = m₁ * m₂ / lam ^ 2 := by
  have h := integral_pow_generalizedKMeasure hm₁ hm₂ hlam 2
  rw [Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one hm₁.ne',
    Real.Gamma_add_one hm₂.ne', show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg hlam.le, Real.rpow_natCast] at h
  rw [h]
  field_simp [(Real.Gamma_pos_of_pos hm₁).ne', (Real.Gamma_pos_of_pos hm₂).ne', hlam.ne']

/-- Closed-form variance of the identity variable under a valid generalized-$K$ law. -/
theorem variance_id_generalizedKMeasure {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) :
    variance id (generalizedKMeasure m₁ m₂ lam) =
      (m₁ * m₂ -
          (Real.Gamma (m₁ + 1 / 2) * Real.Gamma (m₂ + 1 / 2) /
            (Real.Gamma m₁ * Real.Gamma m₂)) ^ 2) / lam ^ 2 := by
  let _ := isProbabilityMeasure_generalizedKMeasure hm₁ hm₂ hlam
  have hLp : MemLp id 2 (generalizedKMeasure m₁ m₂ lam) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (integrable_pow_generalizedKMeasure m₁ m₂ lam 2)
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply, id_eq, integral_sq_generalizedKMeasure hm₁ hm₂ hlam,
    integral_id_generalizedKMeasure hm₁ hm₂ hlam]
  field_simp [hlam.ne']

/-- **Strict variance positivity**: for `0 < m₁`, `0 < m₂`, and `0 < lam`, the variance of `id`
under `generalizedKMeasure m₁ m₂ lam` is strictly positive. -/
theorem variance_id_generalizedKMeasure_pos {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) :
    0 < variance id (generalizedKMeasure m₁ m₂ lam) := by
  set μ := generalizedKMeasure m₁ m₂ lam
  let _ := isProbabilityMeasure_generalizedKMeasure hm₁ hm₂ hlam
  have hLp : MemLp id 2 μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (integrable_pow_generalizedKMeasure m₁ m₂ lam 2)
  refine lt_of_le_of_ne (variance_nonneg id μ) fun hzero ↦ ?_
  have hae := ae_eq_integral_of_variance_eq_zero hLp hzero.symm
  set c := ∫ z : ℝ, z ∂μ
  have hcompl : μ {z : ℝ | z ≠ c} = 0 := by simpa only [ae_iff, id_eq, not_not] using hae
  have hsing : μ {c} = 0 := measure_singleton c
  have huniv : μ univ = 0 := by
    rw [show (univ : Set ℝ) = {c} ∪ {z : ℝ | z ≠ c} by ext z; simp [em]]
    exact measure_union_null hsing hcompl
  have hu := measure_univ (μ := μ)
  rw [huniv] at hu
  exact zero_ne_one hu

/-- Strict Cauchy–Schwarz gap between the squared mean and the second moment of a valid
generalized-$K$ law. -/
theorem sq_integral_id_lt_integral_sq_generalizedKMeasure {m₁ m₂ lam : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hlam : 0 < lam) :
    (∫ z : ℝ, z ∂generalizedKMeasure m₁ m₂ lam) ^ 2 <
      ∫ z : ℝ, z ^ 2 ∂generalizedKMeasure m₁ m₂ lam := by
  let _ := isProbabilityMeasure_generalizedKMeasure hm₁ hm₂ hlam
  have hLp : MemLp id 2 (generalizedKMeasure m₁ m₂ lam) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (integrable_pow_generalizedKMeasure m₁ m₂ lam 2)
  have hpos := variance_id_generalizedKMeasure_pos hm₁ hm₂ hlam
  rw [variance_eq_sub hLp] at hpos
  simpa only [Pi.pow_apply, id_eq, sub_pos] using hpos

end ProbabilityTheory
