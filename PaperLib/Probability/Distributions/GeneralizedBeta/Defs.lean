module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral
public import TauCeti.Probability.Distributions.BetaPrime.Basic

/-!
# Generalized Beta Distributions and Hypergeometric-Type Laplace Transforms

This module defines the generalized Beta probability distributions of the first and second kinds
on `ℝ` (`ProbabilityTheory.generalizedBetaIMeasure`, `ProbabilityTheory.generalizedBetaIIMeasure`,
and the `γ = 0` boundary law `ProbabilityTheory.generalizedBetaIIZeroMeasure`), proves their density
normalizations via `PaperLib.Complex.ordinaryHypergeometricCut` and
`TauCeti.Probability.betaPrimeMeasure`, and develops the real and complex hypergeometric-type
Laplace transforms (`ProbabilityTheory.hypergeomLaplace`,
`ProbabilityTheory.complexHypergeomLaplace`, and `ProbabilityTheory.hypergeomLaplaceInf`) together
with their integrability, positivity, and contiguous difference identities.

## Main declarations

* **Generalized first-kind Beta ($\mathrm{GB}_I(p, q, r; \delta)$)**:
  `ProbabilityTheory.generalizedBetaIPDFReal`, `ProbabilityTheory.generalizedBetaIPDF`,
  `ProbabilityTheory.generalizedBetaIMeasure`,
  `ProbabilityTheory.lintegral_generalizedBetaIPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_generalizedBetaIMeasure`,
  `ProbabilityTheory.ae_mem_Ioo_generalizedBetaIMeasure`,
  `ProbabilityTheory.hasPDF_of_hasLaw_generalizedBetaIMeasure`,
  `ProbabilityTheory.pdf_eq_of_hasLaw_generalizedBetaIMeasure`.
* **Generalized second-kind Beta ($\mathrm{GB}_{II}(\nu, p, q; \gamma)$ and $\gamma = 0$)**:
  `ProbabilityTheory.generalizedBetaIIPDFReal`, `ProbabilityTheory.generalizedBetaIIPDF`,
  `ProbabilityTheory.generalizedBetaIIMeasure`,
  `ProbabilityTheory.lintegral_generalizedBetaIIPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_generalizedBetaIIMeasure`,
  `ProbabilityTheory.ae_mem_Ioi_generalizedBetaIIMeasure`,
  `ProbabilityTheory.hasPDF_of_hasLaw_generalizedBetaIIMeasure`,
  `ProbabilityTheory.pdf_eq_of_hasLaw_generalizedBetaIIMeasure`,
  `ProbabilityTheory.generalizedBetaIIZeroPDFReal`, `ProbabilityTheory.generalizedBetaIIZeroPDF`,
  `ProbabilityTheory.generalizedBetaIIZeroMeasure`,
  `ProbabilityTheory.generalizedBetaIIZeroMeasure_eq_betaPrimeMeasure`.
* **Hypergeometric-type Laplace transforms**:
  `ProbabilityTheory.hypergeomLaplace`, `ProbabilityTheory.complexHypergeomLaplace`,
  `ProbabilityTheory.hypergeomLaplaceInf`,
  `ProbabilityTheory.hypergeomLaplace_eq_gamma_rpow_integral`,
  `ProbabilityTheory.complexHypergeomLaplace_ofReal`,
  `ProbabilityTheory.integrable_hypergeomLaplace_integrand`,
  `ProbabilityTheory.integrable_complexHypergeomLaplace_integrand`,
  `ProbabilityTheory.integrable_hypergeomLaplaceInf_integrand`,
  `ProbabilityTheory.hypergeomLaplace_pos`, `ProbabilityTheory.hypergeomLaplace_zero`,
  `ProbabilityTheory.hypergeomLaplaceInf_pos`, `ProbabilityTheory.hypergeomLaplaceInf_zero`,
  `ProbabilityTheory.hypergeomLaplace_eq_add_div`,
  `ProbabilityTheory.hypergeomLaplace_eq_add_right`,
  `ProbabilityTheory.complexHypergeomLaplace_eq_add_div`,
  `ProbabilityTheory.complexHypergeomLaplace_eq_add_right`,
  `ProbabilityTheory.hypergeomLaplaceInf_eq_add_right`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Generalized First-Kind Beta Distribution (`GB_I`) -/

section GeneralizedBetaI

private lemma pos_one_add_sub_one_mul {δ x : ℝ} (hδ : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < 1 + (δ - 1) * x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hdx : 0 < δ * x := mul_pos hδ hx0
  linarith [h1x]

private lemma generalizedBetaINorm_pos {p q : ℝ} (r : ℝ) {δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    0 < beta p q *
      (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
        ((1 - δ : ℝ) : ℂ)).re :=
  mul_pos (beta_pos hp hq)
    (Complex.re_ordinaryHypergeometricCut_pos (-r) hp (lt_add_of_pos_right p hq)
      (sub_lt_self 1 hδ))

/-- Real-valued probability density function of $\mathrm{GB}_I(p, q, r; \delta)$ on `(0, 1)`,
totalized to `0` outside valid parameters or `(0, 1)`. -/
def generalizedBetaIPDFReal (p q r δ x : ℝ) : ℝ :=
  if 0 < p ∧ 0 < q ∧ 0 < δ ∧ 0 < x ∧ x < 1 then
    x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 + (δ - 1) * x) ^ r /
      (beta p q *
        (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
          ((1 - δ : ℝ) : ℂ)).re)
  else 0

/-- `ℝ≥0∞`-valued probability density function of $\mathrm{GB}_I(p, q, r; \delta)$. -/
def generalizedBetaIPDF (p q r δ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (generalizedBetaIPDFReal p q r δ x)

/-- Generalized first-kind Beta measure $\mathrm{GB}_I(p, q, r; \delta)$ on `ℝ`, totalized to `0`
unless `0 < p`, `0 < q`, and `0 < δ`. -/
def generalizedBetaIMeasure (p q r δ : ℝ) : Measure ℝ :=
  if 0 < p ∧ 0 < q ∧ 0 < δ then volume.withDensity (generalizedBetaIPDF p q r δ) else 0

/-- Definitional characterization of `generalizedBetaIPDFReal`. -/
theorem generalizedBetaIPDFReal_def (p q r δ x : ℝ) :
    generalizedBetaIPDFReal p q r δ x =
      if 0 < p ∧ 0 < q ∧ 0 < δ ∧ 0 < x ∧ x < 1 then
        x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 + (δ - 1) * x) ^ r /
          (beta p q *
            (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
              ((1 - δ : ℝ) : ℂ)).re)
      else 0 := rfl

/-- Definitional characterization of `generalizedBetaIPDF`. -/
theorem generalizedBetaIPDF_def (p q r δ x : ℝ) :
    generalizedBetaIPDF p q r δ x = ENNReal.ofReal (generalizedBetaIPDFReal p q r δ x) := rfl

/-- Definitional characterization of `generalizedBetaIMeasure`. -/
theorem generalizedBetaIMeasure_def (p q r δ : ℝ) :
    generalizedBetaIMeasure p q r δ =
      if 0 < p ∧ 0 < q ∧ 0 < δ then volume.withDensity (generalizedBetaIPDF p q r δ) else 0 := rfl

/-- Evaluation of `generalizedBetaIPDFReal` inside the positive parameter cone and `(0, 1)`. -/
@[simp, grind =]
theorem generalizedBetaIPDFReal_of_pos {p q : ℝ} (r : ℝ) {δ x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) :
    generalizedBetaIPDFReal p q r δ x =
      x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 + (δ - 1) * x) ^ r /
        (beta p q *
          (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
            ((1 - δ : ℝ) : ℂ)).re) :=
  ite_eq_left ⟨hp, hq, hδ, hx0, hx1⟩

/-- Outside the positive parameter cone, `generalizedBetaIPDFReal` vanishes. -/
@[simp]
theorem generalizedBetaIPDFReal_of_not_pos {p q : ℝ} (r : ℝ) {δ : ℝ}
    (h : ¬ (0 < p ∧ 0 < q ∧ 0 < δ)) (x : ℝ) : generalizedBetaIPDFReal p q r δ x = 0 :=
  ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1⟩

/-- On `(-∞, 0]`, `generalizedBetaIPDFReal` vanishes. -/
@[simp]
theorem generalizedBetaIPDFReal_of_nonpos (p q r δ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    generalizedBetaIPDFReal p q r δ x = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr hx) h.2.2.2.1

/-- On `[1, ∞)`, `generalizedBetaIPDFReal` vanishes. -/
@[simp]
theorem generalizedBetaIPDFReal_of_one_le (p q r δ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    generalizedBetaIPDFReal p q r δ x = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr hx) h.2.2.2.2

/-- Nonnegativity of `generalizedBetaIPDFReal`. -/
theorem generalizedBetaIPDFReal_nonneg (p q r δ x : ℝ) :
    0 ≤ generalizedBetaIPDFReal p q r δ x := by
  rw [generalizedBetaIPDFReal_def]
  split_ifs with h
  · exact div_nonneg
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg h.2.2.2.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr h.2.2.2.2.le) _))
        (Real.rpow_nonneg (pos_one_add_sub_one_mul h.2.2.1 h.2.2.2.1 h.2.2.2.2).le _))
      (generalizedBetaINorm_pos r h.1 h.2.1 h.2.2.1).le
  · exact le_rfl

/-- Strict positivity of `generalizedBetaIPDFReal` on `(0, 1)` for valid parameters. -/
theorem generalizedBetaIPDFReal_pos {p q : ℝ} (r : ℝ) {δ x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < generalizedBetaIPDFReal p q r δ x := by
  rw [generalizedBetaIPDFReal_of_pos r hp hq hδ hx0 hx1]
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx1) _))
      (Real.rpow_pos_of_pos (pos_one_add_sub_one_mul hδ hx0 hx1) _))
    (generalizedBetaINorm_pos r hp hq hδ)

/-- Evaluation of `generalizedBetaIPDF` inside the positive parameter cone and `(0, 1)`. -/
@[simp]
theorem generalizedBetaIPDF_of_pos {p q : ℝ} (r : ℝ) {δ x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) :
    generalizedBetaIPDF p q r δ x = ENNReal.ofReal
      (x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 + (δ - 1) * x) ^ r /
        (beta p q *
          (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
            ((1 - δ : ℝ) : ℂ)).re)) := by
  rw [generalizedBetaIPDF_def, generalizedBetaIPDFReal_of_pos r hp hq hδ hx0 hx1]

/-- Outside the positive parameter cone, `generalizedBetaIPDF` vanishes. -/
@[simp]
theorem generalizedBetaIPDF_of_not_pos {p q : ℝ} (r : ℝ) {δ : ℝ}
    (h : ¬ (0 < p ∧ 0 < q ∧ 0 < δ)) (x : ℝ) : generalizedBetaIPDF p q r δ x = 0 := by
  rw [generalizedBetaIPDF_def, generalizedBetaIPDFReal_of_not_pos r h x, ENNReal.ofReal_zero]

/-- On `(-∞, 0]`, `generalizedBetaIPDF` vanishes. -/
@[simp]
theorem generalizedBetaIPDF_of_nonpos (p q r δ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    generalizedBetaIPDF p q r δ x = 0 := by
  rw [generalizedBetaIPDF_def, generalizedBetaIPDFReal_of_nonpos p q r δ hx, ENNReal.ofReal_zero]

/-- On `[1, ∞)`, `generalizedBetaIPDF` vanishes. -/
@[simp]
theorem generalizedBetaIPDF_of_one_le (p q r δ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    generalizedBetaIPDF p q r δ x = 0 := by
  rw [generalizedBetaIPDF_def, generalizedBetaIPDFReal_of_one_le p q r δ hx, ENNReal.ofReal_zero]

/-- Converting `generalizedBetaIPDF` back to `ℝ` via `.toReal` recovers `generalizedBetaIPDFReal`.
-/
@[simp]
theorem toReal_generalizedBetaIPDF (p q r δ x : ℝ) :
    (generalizedBetaIPDF p q r δ x).toReal = generalizedBetaIPDFReal p q r δ x :=
  ENNReal.toReal_ofReal (generalizedBetaIPDFReal_nonneg p q r δ x)

/-- Inside the positive parameter cone, `generalizedBetaIMeasure` equals Lebesgue measure with
density `generalizedBetaIPDF`. -/
theorem generalizedBetaIMeasure_of_pos {p q : ℝ} (r : ℝ) {δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    generalizedBetaIMeasure p q r δ = volume.withDensity (generalizedBetaIPDF p q r δ) :=
  ite_eq_left ⟨hp, hq, hδ⟩

/-- Outside the positive parameter cone, `generalizedBetaIMeasure` is the zero measure. -/
@[simp]
theorem generalizedBetaIMeasure_of_not_pos {p q : ℝ} (r : ℝ) {δ : ℝ}
    (h : ¬ (0 < p ∧ 0 < q ∧ 0 < δ)) : generalizedBetaIMeasure p q r δ = 0 :=
  ite_eq_right h

/-- `generalizedBetaIMeasure p q r δ` equals `volume.withDensity (generalizedBetaIPDF p q r δ)` for
all parameters. -/
theorem generalizedBetaIMeasure_eq_withDensity (p q r δ : ℝ) :
    generalizedBetaIMeasure p q r δ = volume.withDensity (generalizedBetaIPDF p q r δ) := by
  by_cases h : 0 < p ∧ 0 < q ∧ 0 < δ
  · exact generalizedBetaIMeasure_of_pos r h.1 h.2.1 h.2.2
  · rw [generalizedBetaIMeasure_of_not_pos r h,
      show generalizedBetaIPDF p q r δ = 0 from funext (generalizedBetaIPDF_of_not_pos r h),
      withDensity_zero]

/-- Measurability of `generalizedBetaIPDFReal`. -/
@[fun_prop]
theorem measurable_generalizedBetaIPDFReal (p q r δ : ℝ) :
    Measurable (generalizedBetaIPDFReal p q r δ) := by
  unfold generalizedBetaIPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Measurability of `generalizedBetaIPDF`. -/
@[fun_prop]
theorem measurable_generalizedBetaIPDF (p q r δ : ℝ) :
    Measurable (generalizedBetaIPDF p q r δ) :=
  (measurable_generalizedBetaIPDFReal p q r δ).ennreal_ofReal

private lemma generalizedBetaIPDFReal_eq_indicator {p q : ℝ} (r : ℝ) {δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    generalizedBetaIPDFReal p q r δ =
      (Ioo (0 : ℝ) 1).indicator fun x ↦
        (x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 - (1 - δ) * x) ^ (-(-r))) /
          (beta p q *
            (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
              ((1 - δ : ℝ) : ℂ)).re) := by
  ext x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, generalizedBetaIPDFReal_of_pos r hp hq hδ hx.1 hx.2,
      show 1 - (1 - δ) * x = 1 + (δ - 1) * x by ring, neg_neg]
  · rw [indicator_of_notMem hx]
    rcases not_and_or.mp hx with hx0 | hx1
    · exact generalizedBetaIPDFReal_of_nonpos p q r δ (not_lt.mp hx0)
    · exact generalizedBetaIPDFReal_of_one_le p q r δ (not_lt.mp hx1)

/-- Lebesgue integrability of `generalizedBetaIPDFReal p q r δ` on `ℝ` for all parameters. -/
theorem integrable_generalizedBetaIPDFReal (p q r δ : ℝ) :
    Integrable (generalizedBetaIPDFReal p q r δ) := by
  by_cases h : 0 < p ∧ 0 < q ∧ 0 < δ
  · rw [generalizedBetaIPDFReal_eq_indicator r h.1 h.2.1 h.2.2,
      integrable_indicator_iff measurableSet_Ioo]
    have hint := Real.integrableOn_eulerIntegrand (a := -r) h.1
      (lt_add_of_pos_right p h.2.1) (sub_lt_self 1 h.2.2)
    rw [add_sub_cancel_left] at hint
    exact hint.div_const _
  · rw [funext (generalizedBetaIPDFReal_of_not_pos r h)]
    exact integrable_zero _ _ _

/-- The real density of $\mathrm{GB}_I(p, q, r; \delta)$ integrates to `1` for valid parameters. -/
theorem integral_generalizedBetaIPDFReal_eq_one {p q : ℝ} (r : ℝ) {δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    ∫ x, generalizedBetaIPDFReal p q r δ x = 1 := by
  have hB : beta p q ≠ 0 := (beta_pos hp hq).ne'
  have hN : beta p q *
      (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
        ((1 - δ : ℝ) : ℂ)).re ≠ 0 :=
    (generalizedBetaINorm_pos r hp hq hδ).ne'
  have heul :
      (∫ x in Ioo (0 : ℝ) 1, x ^ (p - 1) * (1 - x) ^ (q - 1) * (1 - (1 - δ) * x) ^ (-(-r))) =
        beta p q *
          (PaperLib.Complex.ordinaryHypergeometricCut ((-r : ℝ) : ℂ) (p : ℂ) ((p + q : ℝ) : ℂ)
            ((1 - δ : ℝ) : ℂ)).re := by
    have hdef := Complex.re_ordinaryHypergeometricCut_ofReal (-r) hp (lt_add_of_pos_right p hq)
      (sub_lt_self 1 hδ)
    rw [add_sub_cancel_left] at hdef
    rw [hdef, ← mul_assoc, mul_inv_cancel₀ hB, one_mul]
  rw [generalizedBetaIPDFReal_eq_indicator r hp hq hδ, integral_indicator measurableSet_Ioo,
    integral_div, heul, div_self hN]

/-- The `ℝ≥0∞`-valued density of $\mathrm{GB}_I(p, q, r; \delta)$ integrates to `1`. -/
@[simp]
theorem lintegral_generalizedBetaIPDF_eq_one {p q : ℝ} (r : ℝ) {δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    ∫⁻ x, generalizedBetaIPDF p q r δ x = 1 := by
  simp_rw [generalizedBetaIPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_generalizedBetaIPDFReal p q r δ)
    (ae_of_all _ (generalizedBetaIPDFReal_nonneg p q r δ)),
    integral_generalizedBetaIPDFReal_eq_one r hp hq hδ, ENNReal.ofReal_one]

/-- Every generalized first-kind Beta measure is finite. -/
instance (p q r δ : ℝ) : IsFiniteMeasure (generalizedBetaIMeasure p q r δ) := by
  rw [generalizedBetaIMeasure_eq_withDensity,
    show generalizedBetaIPDF p q r δ = fun x ↦ ENNReal.ofReal (generalizedBetaIPDFReal p q r δ x)
      from rfl]
  exact isFiniteMeasure_withDensity_ofReal
    (integrable_generalizedBetaIPDFReal p q r δ).hasFiniteIntegral

/-- For `0 < p`, `0 < q`, and `0 < δ`, `generalizedBetaIMeasure p q r δ` is a probability measure.
-/
theorem isProbabilityMeasure_generalizedBetaIMeasure {p q : ℝ} (r : ℝ) {δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    IsProbabilityMeasure (generalizedBetaIMeasure p q r δ) :=
  ⟨by rw [generalizedBetaIMeasure_of_pos r hp hq hδ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_generalizedBetaIPDF_eq_one r hp hq hδ]⟩

/-- `generalizedBetaIMeasure p q r δ` is a probability measure iff `0 < p`, `0 < q`, and `0 < δ`.
-/
@[simp, grind =]
theorem isProbabilityMeasure_generalizedBetaIMeasure_iff (p q r δ : ℝ) :
    IsProbabilityMeasure (generalizedBetaIMeasure p q r δ) ↔ 0 < p ∧ 0 < q ∧ 0 < δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_generalizedBetaIMeasure r h.1 h.2.1 h.2.2⟩
  by_contra hnot
  rw [generalizedBetaIMeasure_of_not_pos r hnot] at h
  exact not_isProbabilityMeasure_zero h

/-- A generalized first-kind Beta measure is carried almost everywhere by `(0, 1)`. -/
theorem ae_mem_Ioo_generalizedBetaIMeasure (p q r δ : ℝ) :
    ∀ᵐ x ∂generalizedBetaIMeasure p q r δ, x ∈ Ioo 0 1 := by
  rw [generalizedBetaIMeasure_eq_withDensity,
    ae_withDensity_iff (measurable_generalizedBetaIPDF p q r δ)]
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with x _ _ hpdf
  constructor
  · by_contra hx; exact hpdf (generalizedBetaIPDF_of_nonpos p q r δ (not_lt.mp hx))
  · by_contra hx; exact hpdf (generalizedBetaIPDF_of_one_le p q r δ (not_lt.mp hx))

/-- The Radon–Nikodym derivative of `generalizedBetaIMeasure p q r δ` with respect to Lebesgue
measure is `generalizedBetaIPDF p q r δ`. -/
theorem rnDeriv_generalizedBetaIMeasure (p q r δ : ℝ) :
    (generalizedBetaIMeasure p q r δ).rnDeriv volume =ᵐ[volume] generalizedBetaIPDF p q r δ := by
  rw [generalizedBetaIMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume (measurable_generalizedBetaIPDF p q r δ)

/-- At `δ = 1` with `0 < p` and `0 < q`, $\mathrm{GB}_I(p, q, r; 1)$ reduces to `betaMeasure p q`.
-/
@[simp]
theorem generalizedBetaIMeasure_one_eq_betaMeasure {p q : ℝ} (r : ℝ) (hp : 0 < p) (hq : 0 < q) :
    generalizedBetaIMeasure p q r 1 = betaMeasure p q := by
  rw [generalizedBetaIMeasure_of_pos r hp hq zero_lt_one, betaMeasure]
  congr 1; ext x; rw [generalizedBetaIPDF_def, betaPDF]
  by_cases hx : 0 < x ∧ x < 1
  · have hnc : ∀ k : ℕ, p + q ≠ -(k : ℝ) := fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [generalizedBetaIPDFReal_of_pos r hp hq zero_lt_one hx.1 hx.2, betaPDFReal, ite_eq_left hx]
    simp only [sub_self, zero_mul, add_zero, Real.one_rpow, mul_one,
      Complex.re_ordinaryHypergeometricCut_zero (-r) p hnc]
    ring_nf
  · rcases not_and_or.mp hx with hx0 | hx1
    · rw [generalizedBetaIPDFReal_of_nonpos p q r 1 (not_lt.mp hx0), betaPDFReal, ite_eq_right hx]
    · rw [generalizedBetaIPDFReal_of_one_le p q r 1 (not_lt.mp hx1), betaPDFReal, ite_eq_right hx]

/-- At `r = 0` with `0 < p`, `0 < q`, and `0 < δ`, $\mathrm{GB}_I(p, q, 0; \delta)$ reduces to
`betaMeasure p q`. -/
@[simp]
theorem generalizedBetaIMeasure_zero_exp_eq_betaMeasure {p q δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hδ : 0 < δ) :
    generalizedBetaIMeasure p q 0 δ = betaMeasure p q := by
  rw [generalizedBetaIMeasure_of_pos 0 hp hq hδ, betaMeasure]
  congr 1; ext x; rw [generalizedBetaIPDF_def, betaPDF]
  by_cases hx : 0 < x ∧ x < 1
  · have hnc : ∀ k : ℕ, p + q ≠ -(k : ℝ) := fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [generalizedBetaIPDFReal_of_pos 0 hp hq hδ hx.1 hx.2, betaPDFReal, ite_eq_left hx,
      neg_zero, Complex.ofReal_zero,
      Complex.re_ordinaryHypergeometricCut_zero_left hnc (sub_lt_self 1 hδ), Real.rpow_zero]
    ring_nf
  · rcases not_and_or.mp hx with hx0 | hx1
    · rw [generalizedBetaIPDFReal_of_nonpos p q 0 δ (not_lt.mp hx0), betaPDFReal, ite_eq_right hx]
    · rw [generalizedBetaIPDFReal_of_one_le p q 0 δ (not_lt.mp hx1), betaPDFReal, ite_eq_right hx]

section RandomVariablesI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {p q r δ : ℝ}

/-- A random variable distributed as `generalizedBetaIMeasure p q r δ` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_generalizedBetaIMeasure
    (hX : HasLaw X (generalizedBetaIMeasure p q r δ) P) : HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_generalizedBetaIPDF p q r δ).aemeasurable
    (by rwa [generalizedBetaIMeasure_eq_withDensity] at hX)

/-- The Lebesgue density of a `generalizedBetaIMeasure p q r δ`-distributed random variable is
`generalizedBetaIPDF p q r δ`. -/
theorem pdf_eq_of_hasLaw_generalizedBetaIMeasure
    (hX : HasLaw X (generalizedBetaIMeasure p q r δ) P) :
    pdf X P volume =ᵐ[volume] generalizedBetaIPDF p q r δ :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_generalizedBetaIPDF p q r δ).aemeasurable
    (by rwa [generalizedBetaIMeasure_eq_withDensity] at hX)

end RandomVariablesI

section TransferI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability against `generalizedBetaIMeasure p q r δ` reduces to
`generalizedBetaIPDFReal`-weighted Lebesgue integrability. -/
theorem integrable_generalizedBetaIMeasure_iff (p q r δ : ℝ) {g : ℝ → E} :
    Integrable g (generalizedBetaIMeasure p q r δ) ↔
      Integrable fun x ↦ generalizedBetaIPDFReal p q r δ x • g x := by
  rw [generalizedBetaIMeasure_eq_withDensity,
    show generalizedBetaIPDF p q r δ = fun x ↦ ENNReal.ofReal (generalizedBetaIPDFReal p q r δ x)
      from rfl]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_generalizedBetaIPDFReal p q r δ).aemeasurable
    (ae_of_all _ (generalizedBetaIPDFReal_nonneg p q r δ))

/-- Integration against `generalizedBetaIMeasure p q r δ` equals
`generalizedBetaIPDFReal`-weighted Lebesgue integration. -/
theorem integral_generalizedBetaIMeasure_eq (p q r δ : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂generalizedBetaIMeasure p q r δ =
      ∫ x, generalizedBetaIPDFReal p q r δ x • g x := by
  rw [generalizedBetaIMeasure_eq_withDensity,
    show generalizedBetaIPDF p q r δ = fun x ↦ ENNReal.ofReal (generalizedBetaIPDFReal p q r δ x)
      from rfl]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_generalizedBetaIPDFReal p q r δ).aemeasurable
    (ae_of_all _ (generalizedBetaIPDFReal_nonneg p q r δ)) g

end TransferI

end GeneralizedBetaI

/-! ### 2. Generalized Second-Kind Beta Distribution (`GB_II` and `γ = 0`) -/

section GeneralizedBetaII

private lemma generalizedBetaIINorm_pos {ν p q γ : ℝ}
    (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) :
    0 < beta (q + ν) (p - ν) *
      (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
        ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re :=
  mul_pos (beta_pos (by linarith) (sub_pos.mpr hνp))
    (Complex.re_ordinaryHypergeometricCut_pos (p + ν) (by linarith) (by linarith)
      (sub_lt_self 1 hγ))

/-- Real-valued probability density function of $\mathrm{GB}_{II}(\nu, p, q; \gamma)$ on `(0, ∞)`,
totalized to `0` outside valid parameters or `(0, ∞)`. -/
def generalizedBetaIIPDFReal (ν p q γ x : ℝ) : ℝ :=
  if 0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ ∧ 0 < x then
    x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν)) /
      (beta (q + ν) (p - ν) *
        (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
          ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re)
  else 0

/-- `ℝ≥0∞`-valued probability density function of $\mathrm{GB}_{II}(\nu, p, q; \gamma)$. -/
def generalizedBetaIIPDF (ν p q γ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (generalizedBetaIIPDFReal ν p q γ x)

/-- Generalized second-kind Beta measure $\mathrm{GB}_{II}(\nu, p, q; \gamma)$ on `ℝ`,
totalized to `0` unless `0 < p`, `0 < q`, `-q < ν`, `ν < p`, and `0 < γ`. -/
def generalizedBetaIIMeasure (ν p q γ : ℝ) : Measure ℝ :=
  if 0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ then
    volume.withDensity (generalizedBetaIIPDF ν p q γ)
  else 0

/-- Definitional characterization of `generalizedBetaIIPDFReal`. -/
theorem generalizedBetaIIPDFReal_def (ν p q γ x : ℝ) :
    generalizedBetaIIPDFReal ν p q γ x =
      if 0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ ∧ 0 < x then
        x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν)) /
          (beta (q + ν) (p - ν) *
            (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
              ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re)
      else 0 := rfl

/-- Definitional characterization of `generalizedBetaIIPDF`. -/
theorem generalizedBetaIIPDF_def (ν p q γ x : ℝ) :
    generalizedBetaIIPDF ν p q γ x = ENNReal.ofReal (generalizedBetaIIPDFReal ν p q γ x) := rfl

/-- Definitional characterization of `generalizedBetaIIMeasure`. -/
theorem generalizedBetaIIMeasure_def (ν p q γ : ℝ) :
    generalizedBetaIIMeasure ν p q γ =
      if 0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ then
        volume.withDensity (generalizedBetaIIPDF ν p q γ)
      else 0 := rfl

/-- Evaluation of `generalizedBetaIIPDFReal` inside the valid parameter cone and `(0, ∞)`. -/
@[simp, grind =]
theorem generalizedBetaIIPDFReal_of_pos {ν p q γ x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) (hx : 0 < x) :
    generalizedBetaIIPDFReal ν p q γ x =
      x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν)) /
        (beta (q + ν) (p - ν) *
          (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
            ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re) :=
  ite_eq_left ⟨hp, hq, hqν, hνp, hγ, hx⟩

/-- Outside the valid parameter cone, `generalizedBetaIIPDFReal` vanishes. -/
@[simp]
theorem generalizedBetaIIPDFReal_of_not_pos {ν p q γ : ℝ}
    (h : ¬ (0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ)) (x : ℝ) :
    generalizedBetaIIPDFReal ν p q γ x = 0 :=
  ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩

/-- On `(-∞, 0]`, `generalizedBetaIIPDFReal` vanishes. -/
@[simp]
theorem generalizedBetaIIPDFReal_of_nonpos (ν p q γ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    generalizedBetaIIPDFReal ν p q γ x = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr hx) h.2.2.2.2.2

/-- Nonnegativity of `generalizedBetaIIPDFReal`. -/
theorem generalizedBetaIIPDFReal_nonneg (ν p q γ x : ℝ) :
    0 ≤ generalizedBetaIIPDFReal ν p q γ x := by
  rw [generalizedBetaIIPDFReal_def]
  split_ifs with h
  · obtain ⟨_, _, hqν, hνp, hγ, hx⟩ := h
    exact div_nonneg
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _)
        (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (by linarith) _))
      (generalizedBetaIINorm_pos hqν hνp hγ).le
  · exact le_rfl

/-- Strict positivity of `generalizedBetaIIPDFReal` on `(0, ∞)` for valid parameters. -/
theorem generalizedBetaIIPDFReal_pos {ν p q γ x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) (hx : 0 < x) :
    0 < generalizedBetaIIPDFReal ν p q γ x := by
  rw [generalizedBetaIIPDFReal_of_pos hp hq hqν hνp hγ hx]
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hx _)
      (Real.rpow_pos_of_pos (by positivity) _)) (Real.rpow_pos_of_pos (by linarith) _))
    (generalizedBetaIINorm_pos hqν hνp hγ)

/-- Evaluation of `generalizedBetaIIPDF` inside the valid parameter cone and `(0, ∞)`. -/
@[simp]
theorem generalizedBetaIIPDF_of_pos {ν p q γ x : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) (hx : 0 < x) :
    generalizedBetaIIPDF ν p q γ x = ENNReal.ofReal
      (x ^ (q + ν - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν)) /
        (beta (q + ν) (p - ν) *
          (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
            ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re)) := by
  rw [generalizedBetaIIPDF_def, generalizedBetaIIPDFReal_of_pos hp hq hqν hνp hγ hx]

/-- Outside the valid parameter cone, `generalizedBetaIIPDF` vanishes. -/
@[simp]
theorem generalizedBetaIIPDF_of_not_pos {ν p q γ : ℝ}
    (h : ¬ (0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ)) (x : ℝ) :
    generalizedBetaIIPDF ν p q γ x = 0 := by
  rw [generalizedBetaIIPDF_def, generalizedBetaIIPDFReal_of_not_pos h x, ENNReal.ofReal_zero]

/-- On `(-∞, 0]`, `generalizedBetaIIPDF` vanishes. -/
@[simp]
theorem generalizedBetaIIPDF_of_nonpos (ν p q γ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    generalizedBetaIIPDF ν p q γ x = 0 := by
  rw [generalizedBetaIIPDF_def, generalizedBetaIIPDFReal_of_nonpos ν p q γ hx, ENNReal.ofReal_zero]

/-- Converting `generalizedBetaIIPDF` back to `ℝ` via `.toReal` recovers `generalizedBetaIIPDFReal`.
-/
@[simp]
theorem toReal_generalizedBetaIIPDF (ν p q γ x : ℝ) :
    (generalizedBetaIIPDF ν p q γ x).toReal = generalizedBetaIIPDFReal ν p q γ x :=
  ENNReal.toReal_ofReal (generalizedBetaIIPDFReal_nonneg ν p q γ x)

/-- Inside the valid parameter cone, `generalizedBetaIIMeasure` equals Lebesgue measure with
density `generalizedBetaIIPDF`. -/
theorem generalizedBetaIIMeasure_of_pos {ν p q γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) :
    generalizedBetaIIMeasure ν p q γ = volume.withDensity (generalizedBetaIIPDF ν p q γ) :=
  ite_eq_left ⟨hp, hq, hqν, hνp, hγ⟩

/-- Outside the valid parameter cone, `generalizedBetaIIMeasure` is the zero measure. -/
@[simp]
theorem generalizedBetaIIMeasure_of_not_pos {ν p q γ : ℝ}
    (h : ¬ (0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ)) :
    generalizedBetaIIMeasure ν p q γ = 0 :=
  ite_eq_right h

/-- `generalizedBetaIIMeasure ν p q γ` equals `volume.withDensity (generalizedBetaIIPDF ν p q γ)`
for all parameters. -/
theorem generalizedBetaIIMeasure_eq_withDensity (ν p q γ : ℝ) :
    generalizedBetaIIMeasure ν p q γ = volume.withDensity (generalizedBetaIIPDF ν p q γ) := by
  by_cases h : 0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ
  · exact generalizedBetaIIMeasure_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  · rw [generalizedBetaIIMeasure_of_not_pos h,
      show generalizedBetaIIPDF ν p q γ = 0 from funext (generalizedBetaIIPDF_of_not_pos h),
      withDensity_zero]

/-- Measurability of `generalizedBetaIIPDFReal`. -/
@[fun_prop]
theorem measurable_generalizedBetaIIPDFReal (ν p q γ : ℝ) :
    Measurable (generalizedBetaIIPDFReal ν p q γ) := by
  unfold generalizedBetaIIPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Measurability of `generalizedBetaIIPDF`. -/
@[fun_prop]
theorem measurable_generalizedBetaIIPDF (ν p q γ : ℝ) :
    Measurable (generalizedBetaIIPDF ν p q γ) :=
  (measurable_generalizedBetaIIPDFReal ν p q γ).ennreal_ofReal

private lemma generalizedBetaIIPDFReal_eq_indicator {ν p q γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) :
    generalizedBetaIIPDFReal ν p q γ =
      (Ioi (0 : ℝ)).indicator fun x ↦
        (x ^ ((q + ν) - 1) * (1 + γ * x) ^ (-(p + ν)) * (1 + x) ^ ((p + ν) - (p + q))) /
          (beta (q + ν) (p - ν) *
            (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
              ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re) := by
  ext x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, generalizedBetaIIPDFReal_of_pos hp hq hqν hνp hγ hx,
      show (p + ν) - (p + q) = -(q - ν) by ring]
  · rw [indicator_of_notMem hx]
    exact generalizedBetaIIPDFReal_of_nonpos ν p q γ (not_lt.mp hx)

/-- Lebesgue integrability of `generalizedBetaIIPDFReal ν p q γ` on `ℝ` for all parameters. -/
theorem integrable_generalizedBetaIIPDFReal (ν p q γ : ℝ) :
    Integrable (generalizedBetaIIPDFReal ν p q γ) := by
  by_cases h : 0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ
  · obtain ⟨hp, hq, hqν, hνp, hγ⟩ := h
    rw [generalizedBetaIIPDFReal_eq_indicator hp hq hqν hνp hγ,
      integrable_indicator_iff measurableSet_Ioi]
    exact (Real.integrableOn_Ioi_rpow_mul_one_add_mul_rpow (a := p + ν) (b := q + ν)
      (c := p + q) hγ (by linarith) (by linarith)).div_const _
  · rw [funext (generalizedBetaIIPDFReal_of_not_pos h)]
    exact integrable_zero _ _ _

/-- The real density of $\mathrm{GB}_{II}(\nu, p, q; \gamma)$ integrates to `1` for valid
parameters. -/
theorem integral_generalizedBetaIIPDFReal_eq_one {ν p q γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) :
    ∫ x, generalizedBetaIIPDFReal ν p q γ x = 1 := by
  have hN : beta (q + ν) (p - ν) *
      (PaperLib.Complex.ordinaryHypergeometricCut ((p + ν : ℝ) : ℂ) ((q + ν : ℝ) : ℂ)
        ((p + q : ℝ) : ℂ) ((1 - γ : ℝ) : ℂ)).re ≠ 0 :=
    (generalizedBetaIINorm_pos hqν hνp hγ).ne'
  have hint := Real.integral_Ioi_rpow_mul_one_add_mul_rpow (a := p + ν) (b := q + ν) (c := p + q)
    hγ (by linarith : 0 < q + ν) (by linarith : q + ν < p + q)
  rw [show p + q - (q + ν) = p - ν by ring] at hint
  rw [generalizedBetaIIPDFReal_eq_indicator hp hq hqν hνp hγ, integral_indicator measurableSet_Ioi,
    integral_div, hint, div_self hN]

/-- The `ℝ≥0∞`-valued density of $\mathrm{GB}_{II}(\nu, p, q; \gamma)$ integrates to `1`. -/
@[simp]
theorem lintegral_generalizedBetaIIPDF_eq_one {ν p q γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) :
    ∫⁻ x, generalizedBetaIIPDF ν p q γ x = 1 := by
  simp_rw [generalizedBetaIIPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_generalizedBetaIIPDFReal ν p q γ)
    (ae_of_all _ (generalizedBetaIIPDFReal_nonneg ν p q γ)),
    integral_generalizedBetaIIPDFReal_eq_one hp hq hqν hνp hγ, ENNReal.ofReal_one]

/-- Every generalized second-kind Beta measure is finite. -/
instance (ν p q γ : ℝ) : IsFiniteMeasure (generalizedBetaIIMeasure ν p q γ) := by
  rw [generalizedBetaIIMeasure_eq_withDensity,
    show generalizedBetaIIPDF ν p q γ = fun x ↦ ENNReal.ofReal (generalizedBetaIIPDFReal ν p q γ x)
      from rfl]
  exact isFiniteMeasure_withDensity_ofReal
    (integrable_generalizedBetaIIPDFReal ν p q γ).hasFiniteIntegral

/-- For valid parameters, `generalizedBetaIIMeasure ν p q γ` is a probability measure. -/
theorem isProbabilityMeasure_generalizedBetaIIMeasure {ν p q γ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) (hγ : 0 < γ) :
    IsProbabilityMeasure (generalizedBetaIIMeasure ν p q γ) :=
  ⟨by rw [generalizedBetaIIMeasure_of_pos hp hq hqν hνp hγ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_generalizedBetaIIPDF_eq_one hp hq hqν hνp hγ]⟩

/-- `generalizedBetaIIMeasure ν p q γ` is a probability measure iff
`0 < p`, `0 < q`, `-q < ν`, `ν < p`, and `0 < γ`. -/
@[simp, grind =]
theorem isProbabilityMeasure_generalizedBetaIIMeasure_iff (ν p q γ : ℝ) :
    IsProbabilityMeasure (generalizedBetaIIMeasure ν p q γ) ↔
      0 < p ∧ 0 < q ∧ -q < ν ∧ ν < p ∧ 0 < γ := by
  refine ⟨fun h ↦ ?_,
    fun h ↦ isProbabilityMeasure_generalizedBetaIIMeasure h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  by_contra hnot
  rw [generalizedBetaIIMeasure_of_not_pos hnot] at h
  exact not_isProbabilityMeasure_zero h

/-- A generalized second-kind Beta measure is carried almost everywhere by `(0, ∞)`. -/
theorem ae_mem_Ioi_generalizedBetaIIMeasure (ν p q γ : ℝ) :
    ∀ᵐ x ∂generalizedBetaIIMeasure ν p q γ, x ∈ Ioi 0 := by
  rw [generalizedBetaIIMeasure_eq_withDensity,
    ae_withDensity_iff (measurable_generalizedBetaIIPDF ν p q γ)]
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x _ hpdf
  by_contra hx; exact hpdf (generalizedBetaIIPDF_of_nonpos ν p q γ (not_lt.mp hx))

/-- The Radon–Nikodym derivative of `generalizedBetaIIMeasure ν p q γ` with respect to Lebesgue
measure is `generalizedBetaIIPDF ν p q γ`. -/
theorem rnDeriv_generalizedBetaIIMeasure (ν p q γ : ℝ) :
    (generalizedBetaIIMeasure ν p q γ).rnDeriv volume =ᵐ[volume] generalizedBetaIIPDF ν p q γ := by
  rw [generalizedBetaIIMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume (measurable_generalizedBetaIIPDF ν p q γ)

/-- At `γ = 1`, $\mathrm{GB}_{II}(\nu, p, q; 1)$ equals
`TauCeti.Probability.betaPrimeMeasure (q + ν) (p - ν)`. -/
@[simp]
theorem generalizedBetaIIMeasure_one_eq_betaPrimeMeasure {ν p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hqν : -q < ν) (hνp : ν < p) :
    generalizedBetaIIMeasure ν p q 1 = TauCeti.Probability.betaPrimeMeasure (q + ν) (p - ν) := by
  rw [generalizedBetaIIMeasure_of_pos hp hq hqν hνp zero_lt_one,
    TauCeti.Probability.betaPrimeMeasure_eq_withDensity]
  congr 1; ext x
  rw [generalizedBetaIIPDF_def, TauCeti.Probability.betaPrimePDF_eq_ofReal]
  by_cases hx : 0 < x
  · have h1x : 0 < 1 + x := by linarith
    have hpow : (1 + x) ^ (-(p + ν)) * (1 + x) ^ (-(q - ν)) =
        (1 + x) ^ (-(q + ν) - (p - ν)) := by
      rw [← Real.rpow_add h1x]; congr 1; ring
    have hnc : ∀ k : ℕ, p + q ≠ -(k : ℝ) := fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [generalizedBetaIIPDFReal_of_pos hp hq hqν hνp zero_lt_one hx,
      TauCeti.Probability.betaPrimePDFReal_of_pos (by linarith) (sub_pos.mpr hνp) hx,
      sub_self, Complex.re_ordinaryHypergeometricCut_zero (p + ν) (q + ν) hnc,
      mul_one, one_mul, mul_assoc, hpow]
  · rw [generalizedBetaIIPDFReal_of_nonpos ν p q 1 (not_lt.mp hx),
      TauCeti.Probability.betaPrimePDFReal_of_nonpos (not_lt.mp hx)]

section RandomVariablesII

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {ν p q γ : ℝ}

/-- A random variable distributed as `generalizedBetaIIMeasure ν p q γ` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_generalizedBetaIIMeasure
    (hX : HasLaw X (generalizedBetaIIMeasure ν p q γ) P) : HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_generalizedBetaIIPDF ν p q γ).aemeasurable
    (by rwa [generalizedBetaIIMeasure_eq_withDensity] at hX)

/-- The Lebesgue density of a `generalizedBetaIIMeasure ν p q γ`-distributed random variable is
`generalizedBetaIIPDF ν p q γ`. -/
theorem pdf_eq_of_hasLaw_generalizedBetaIIMeasure
    (hX : HasLaw X (generalizedBetaIIMeasure ν p q γ) P) :
    pdf X P volume =ᵐ[volume] generalizedBetaIIPDF ν p q γ :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_generalizedBetaIIPDF ν p q γ).aemeasurable
    (by rwa [generalizedBetaIIMeasure_eq_withDensity] at hX)

end RandomVariablesII

section TransferII

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrability against `generalizedBetaIIMeasure ν p q γ` reduces to
`generalizedBetaIIPDFReal`-weighted Lebesgue integrability. -/
theorem integrable_generalizedBetaIIMeasure_iff (ν p q γ : ℝ) {g : ℝ → E} :
    Integrable g (generalizedBetaIIMeasure ν p q γ) ↔
      Integrable fun x ↦ generalizedBetaIIPDFReal ν p q γ x • g x := by
  rw [generalizedBetaIIMeasure_eq_withDensity,
    show generalizedBetaIIPDF ν p q γ = fun x ↦ ENNReal.ofReal (generalizedBetaIIPDFReal ν p q γ x)
      from rfl]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_generalizedBetaIIPDFReal ν p q γ).aemeasurable
    (ae_of_all _ (generalizedBetaIIPDFReal_nonneg ν p q γ))

/-- Integration against `generalizedBetaIIMeasure ν p q γ` equals
`generalizedBetaIIPDFReal`-weighted Lebesgue integration. -/
theorem integral_generalizedBetaIIMeasure_eq (ν p q γ : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂generalizedBetaIIMeasure ν p q γ =
      ∫ x, generalizedBetaIIPDFReal ν p q γ x • g x := by
  rw [generalizedBetaIIMeasure_eq_withDensity,
    show generalizedBetaIIPDF ν p q γ = fun x ↦ ENNReal.ofReal (generalizedBetaIIPDFReal ν p q γ x)
      from rfl]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_generalizedBetaIIPDFReal ν p q γ).aemeasurable
    (ae_of_all _ (generalizedBetaIIPDFReal_nonneg ν p q γ)) g

end TransferII

/-! ### 2b. Boundary Case `γ = 0` of `GB_II` (`generalizedBetaIIZeroMeasure`) -/

/-- Real-valued probability density function of the `γ = 0` boundary generalized second-kind Beta
distribution on `(0, ∞)` for `-q < ν < 0` and `0 < p`, totalized to `0` elsewhere. -/
def generalizedBetaIIZeroPDFReal (ν p q x : ℝ) : ℝ :=
  if -q < ν ∧ ν < 0 ∧ 0 < p ∧ 0 < x then
    x ^ (q + ν - 1) * (1 + x) ^ (-(q - ν)) / beta (q + ν) (-2 * ν)
  else 0

/-- `ℝ≥0∞`-valued probability density function of the `γ = 0` boundary generalized second-kind Beta
distribution. -/
def generalizedBetaIIZeroPDF (ν p q x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (generalizedBetaIIZeroPDFReal ν p q x)

/-- Boundary (`γ = 0`) generalized second-kind Beta measure on `ℝ`, totalized to `0` unless
`-q < ν`, `ν < 0`, and `0 < p`. -/
def generalizedBetaIIZeroMeasure (ν p q : ℝ) : Measure ℝ :=
  if -q < ν ∧ ν < 0 ∧ 0 < p then volume.withDensity (generalizedBetaIIZeroPDF ν p q) else 0

/-- Definitional characterization of `generalizedBetaIIZeroPDFReal`. -/
theorem generalizedBetaIIZeroPDFReal_def (ν p q x : ℝ) :
    generalizedBetaIIZeroPDFReal ν p q x =
      if -q < ν ∧ ν < 0 ∧ 0 < p ∧ 0 < x then
        x ^ (q + ν - 1) * (1 + x) ^ (-(q - ν)) / beta (q + ν) (-2 * ν)
      else 0 := rfl

/-- Definitional characterization of `generalizedBetaIIZeroPDF`. -/
theorem generalizedBetaIIZeroPDF_def (ν p q x : ℝ) :
    generalizedBetaIIZeroPDF ν p q x = ENNReal.ofReal (generalizedBetaIIZeroPDFReal ν p q x) := rfl

/-- Definitional characterization of `generalizedBetaIIZeroMeasure`. -/
theorem generalizedBetaIIZeroMeasure_def (ν p q : ℝ) :
    generalizedBetaIIZeroMeasure ν p q =
      if -q < ν ∧ ν < 0 ∧ 0 < p then
        volume.withDensity (generalizedBetaIIZeroPDF ν p q)
      else 0 := rfl

/-- Evaluation of `generalizedBetaIIZeroPDFReal` inside the valid boundary cone and `(0, ∞)`. -/
@[simp, grind =]
theorem generalizedBetaIIZeroPDFReal_of_pos {ν p q x : ℝ}
    (hqν : -q < ν) (hν : ν < 0) (hp : 0 < p) (hx : 0 < x) :
    generalizedBetaIIZeroPDFReal ν p q x =
      x ^ (q + ν - 1) * (1 + x) ^ (-(q - ν)) / beta (q + ν) (-2 * ν) :=
  ite_eq_left ⟨hqν, hν, hp, hx⟩

/-- Outside the valid boundary parameter cone, `generalizedBetaIIZeroPDFReal` vanishes. -/
@[simp]
theorem generalizedBetaIIZeroPDFReal_of_not_pos {ν p q : ℝ}
    (h : ¬ (-q < ν ∧ ν < 0 ∧ 0 < p)) (x : ℝ) : generalizedBetaIIZeroPDFReal ν p q x = 0 :=
  ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1⟩

/-- On `(-∞, 0]`, `generalizedBetaIIZeroPDFReal` vanishes. -/
@[simp]
theorem generalizedBetaIIZeroPDFReal_of_nonpos (ν p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    generalizedBetaIIZeroPDFReal ν p q x = 0 :=
  ite_eq_right fun h ↦ (not_lt.mpr hx) h.2.2.2

/-- Nonnegativity of `generalizedBetaIIZeroPDFReal`. -/
theorem generalizedBetaIIZeroPDFReal_nonneg (ν p q x : ℝ) :
    0 ≤ generalizedBetaIIZeroPDFReal ν p q x := by
  rw [generalizedBetaIIZeroPDFReal_def]
  split_ifs with h
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg h.2.2.2.le _)
      (Real.rpow_nonneg (by linarith [h.2.2.2]) _))
      (beta_pos (by linarith [h.1]) (by linarith [h.2.1])).le
  · exact le_rfl

/-- Strict positivity of `generalizedBetaIIZeroPDFReal` on `(0, ∞)` for valid parameters. -/
theorem generalizedBetaIIZeroPDFReal_pos {ν p q x : ℝ}
    (hqν : -q < ν) (hν : ν < 0) (hp : 0 < p) (hx : 0 < x) :
    0 < generalizedBetaIIZeroPDFReal ν p q x := by
  rw [generalizedBetaIIZeroPDFReal_of_pos hqν hν hp hx]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos (by linarith) _))
    (beta_pos (by linarith) (by linarith))

/-- Evaluation of `generalizedBetaIIZeroPDF` inside the valid boundary cone and `(0, ∞)`. -/
@[simp]
theorem generalizedBetaIIZeroPDF_of_pos {ν p q x : ℝ}
    (hqν : -q < ν) (hν : ν < 0) (hp : 0 < p) (hx : 0 < x) :
    generalizedBetaIIZeroPDF ν p q x =
      ENNReal.ofReal (x ^ (q + ν - 1) * (1 + x) ^ (-(q - ν)) / beta (q + ν) (-2 * ν)) := by
  rw [generalizedBetaIIZeroPDF_def, generalizedBetaIIZeroPDFReal_of_pos hqν hν hp hx]

/-- Outside the valid boundary parameter cone, `generalizedBetaIIZeroPDF` vanishes. -/
@[simp]
theorem generalizedBetaIIZeroPDF_of_not_pos {ν p q : ℝ}
    (h : ¬ (-q < ν ∧ ν < 0 ∧ 0 < p)) (x : ℝ) : generalizedBetaIIZeroPDF ν p q x = 0 := by
  rw [generalizedBetaIIZeroPDF_def, generalizedBetaIIZeroPDFReal_of_not_pos h x,
    ENNReal.ofReal_zero]

/-- On `(-∞, 0]`, `generalizedBetaIIZeroPDF` vanishes. -/
@[simp]
theorem generalizedBetaIIZeroPDF_of_nonpos (ν p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    generalizedBetaIIZeroPDF ν p q x = 0 := by
  rw [generalizedBetaIIZeroPDF_def, generalizedBetaIIZeroPDFReal_of_nonpos ν p q hx,
    ENNReal.ofReal_zero]

/-- Converting `generalizedBetaIIZeroPDF` back to `ℝ` via `.toReal` recovers
`generalizedBetaIIZeroPDFReal`. -/
@[simp]
theorem toReal_generalizedBetaIIZeroPDF (ν p q x : ℝ) :
    (generalizedBetaIIZeroPDF ν p q x).toReal = generalizedBetaIIZeroPDFReal ν p q x :=
  ENNReal.toReal_ofReal (generalizedBetaIIZeroPDFReal_nonneg ν p q x)

/-- Inside the valid boundary cone, `generalizedBetaIIZeroMeasure` equals Lebesgue measure with
density `generalizedBetaIIZeroPDF`. -/
theorem generalizedBetaIIZeroMeasure_of_pos {ν p q : ℝ}
    (hqν : -q < ν) (hν : ν < 0) (hp : 0 < p) :
    generalizedBetaIIZeroMeasure ν p q = volume.withDensity (generalizedBetaIIZeroPDF ν p q) :=
  ite_eq_left ⟨hqν, hν, hp⟩

/-- Outside the valid boundary parameter cone, `generalizedBetaIIZeroMeasure` is zero. -/
@[simp]
theorem generalizedBetaIIZeroMeasure_of_not_pos {ν p q : ℝ}
    (h : ¬ (-q < ν ∧ ν < 0 ∧ 0 < p)) : generalizedBetaIIZeroMeasure ν p q = 0 :=
  ite_eq_right h

/-- `generalizedBetaIIZeroMeasure ν p q` equals
`volume.withDensity (generalizedBetaIIZeroPDF ν p q)` for all parameters. -/
theorem generalizedBetaIIZeroMeasure_eq_withDensity (ν p q : ℝ) :
    generalizedBetaIIZeroMeasure ν p q = volume.withDensity (generalizedBetaIIZeroPDF ν p q) := by
  by_cases h : -q < ν ∧ ν < 0 ∧ 0 < p
  · exact generalizedBetaIIZeroMeasure_of_pos h.1 h.2.1 h.2.2
  · rw [generalizedBetaIIZeroMeasure_of_not_pos h,
      show generalizedBetaIIZeroPDF ν p q = 0 from funext (generalizedBetaIIZeroPDF_of_not_pos h),
      withDensity_zero]

/-- Measurability of `generalizedBetaIIZeroPDFReal`. -/
@[fun_prop]
theorem measurable_generalizedBetaIIZeroPDFReal (ν p q : ℝ) :
    Measurable (generalizedBetaIIZeroPDFReal ν p q) := by
  unfold generalizedBetaIIZeroPDFReal
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- Measurability of `generalizedBetaIIZeroPDF`. -/
@[fun_prop]
theorem measurable_generalizedBetaIIZeroPDF (ν p q : ℝ) :
    Measurable (generalizedBetaIIZeroPDF ν p q) :=
  (measurable_generalizedBetaIIZeroPDFReal ν p q).ennreal_ofReal

/-- Under valid parameters `-q < ν < 0` and `0 < p`, the `γ = 0` boundary generalized Beta
density coincides pointwise with `TauCeti.Probability.betaPrimePDFReal (q + ν) (-2 * ν)`. -/
theorem generalizedBetaIIZeroPDFReal_eq_betaPrimePDFReal {ν p q : ℝ}
    (hqν : -q < ν) (hν : ν < 0) (hp : 0 < p) (x : ℝ) :
    generalizedBetaIIZeroPDFReal ν p q x =
      TauCeti.Probability.betaPrimePDFReal (q + ν) (-2 * ν) x := by
  by_cases hx : 0 < x
  · rw [generalizedBetaIIZeroPDFReal_of_pos hqν hν hp hx,
      TauCeti.Probability.betaPrimePDFReal_of_pos (by linarith) (by linarith) hx,
      show -(q + ν) - (-2 * ν) = -(q - ν) by ring]
  · rw [generalizedBetaIIZeroPDFReal_of_nonpos ν p q (not_lt.mp hx),
      TauCeti.Probability.betaPrimePDFReal_of_nonpos (not_lt.mp hx)]

/-- Under valid parameters `-q < ν < 0` and `0 < p`, `generalizedBetaIIZeroMeasure ν p q` is
exactly `TauCeti.Probability.betaPrimeMeasure (q + ν) (-2 * ν)`. -/
@[simp]
theorem generalizedBetaIIZeroMeasure_eq_betaPrimeMeasure {ν p q : ℝ}
    (hqν : -q < ν) (hν : ν < 0) (hp : 0 < p) :
    generalizedBetaIIZeroMeasure ν p q =
      TauCeti.Probability.betaPrimeMeasure (q + ν) (-2 * ν) := by
  rw [generalizedBetaIIZeroMeasure_of_pos hqν hν hp,
    TauCeti.Probability.betaPrimeMeasure_eq_withDensity]
  congr 1; ext x
  rw [generalizedBetaIIZeroPDF_def, TauCeti.Probability.betaPrimePDF_eq_ofReal,
    generalizedBetaIIZeroPDFReal_eq_betaPrimePDFReal hqν hν hp x]

/-- The `ℝ≥0∞`-valued density of `generalizedBetaIIZeroMeasure` integrates to `1` when `-q < ν < 0`
and `0 < p`. -/
@[simp]
theorem lintegral_generalizedBetaIIZeroPDF_eq_one {ν p q : ℝ}
    (hqν : -q < ν) (hν : ν < 0) (hp : 0 < p) :
    ∫⁻ x, generalizedBetaIIZeroPDF ν p q x = 1 := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.betaPrimeMeasure (q + ν) (-2 * ν)) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure (by linarith) (by linarith)
  have hu := hprob.measure_univ
  rw [← generalizedBetaIIZeroMeasure_eq_betaPrimeMeasure hqν hν hp,
    generalizedBetaIIZeroMeasure_of_pos hqν hν hp,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  exact hu

/-- Every boundary generalized second-kind Beta measure is finite. -/
instance (ν p q : ℝ) : IsFiniteMeasure (generalizedBetaIIZeroMeasure ν p q) := by
  by_cases h : -q < ν ∧ ν < 0 ∧ 0 < p
  · rw [generalizedBetaIIZeroMeasure_eq_betaPrimeMeasure h.1 h.2.1 h.2.2]
    let _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure
      (a := q + ν) (b := -2 * ν) (by linarith [h.1]) (by linarith [h.2.1])
    infer_instance
  · rw [generalizedBetaIIZeroMeasure_of_not_pos h]
    infer_instance

/-- For `-q < ν < 0` and `0 < p`, `generalizedBetaIIZeroMeasure ν p q` is a probability measure. -/
theorem isProbabilityMeasure_generalizedBetaIIZeroMeasure {ν p q : ℝ}
    (hqν : -q < ν) (hν : ν < 0) (hp : 0 < p) :
    IsProbabilityMeasure (generalizedBetaIIZeroMeasure ν p q) := by
  rw [generalizedBetaIIZeroMeasure_eq_betaPrimeMeasure hqν hν hp]
  exact TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure (by linarith) (by linarith)

/-- `generalizedBetaIIZeroMeasure ν p q` is a probability measure iff `-q < ν`, `ν < 0`, and
`0 < p`. -/
@[simp, grind =]
theorem isProbabilityMeasure_generalizedBetaIIZeroMeasure_iff (ν p q : ℝ) :
    IsProbabilityMeasure (generalizedBetaIIZeroMeasure ν p q) ↔ -q < ν ∧ ν < 0 ∧ 0 < p := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_generalizedBetaIIZeroMeasure h.1 h.2.1 h.2.2⟩
  by_contra hnot
  rw [generalizedBetaIIZeroMeasure_of_not_pos hnot] at h
  exact not_isProbabilityMeasure_zero h

/-- A boundary generalized second-kind Beta measure is carried almost everywhere by `(0, ∞)`. -/
theorem ae_mem_Ioi_generalizedBetaIIZeroMeasure (ν p q : ℝ) :
    ∀ᵐ x ∂generalizedBetaIIZeroMeasure ν p q, x ∈ Ioi 0 := by
  rw [generalizedBetaIIZeroMeasure_eq_withDensity,
    ae_withDensity_iff (measurable_generalizedBetaIIZeroPDF ν p q)]
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x _ hpdf
  by_contra hx; exact hpdf (generalizedBetaIIZeroPDF_of_nonpos ν p q (not_lt.mp hx))

/-- The Radon–Nikodym derivative of `generalizedBetaIIZeroMeasure ν p q` with respect to Lebesgue
measure is `generalizedBetaIIZeroPDF ν p q`. -/
theorem rnDeriv_generalizedBetaIIZeroMeasure (ν p q : ℝ) :
    (generalizedBetaIIZeroMeasure ν p q).rnDeriv volume =ᵐ[volume]
      generalizedBetaIIZeroPDF ν p q := by
  rw [generalizedBetaIIZeroMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume (measurable_generalizedBetaIIZeroPDF ν p q)

section RandomVariablesIIZero

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {ν p q : ℝ}

/-- A random variable distributed as `generalizedBetaIIZeroMeasure ν p q` has a Lebesgue density.
-/
theorem hasPDF_of_hasLaw_generalizedBetaIIZeroMeasure
    (hX : HasLaw X (generalizedBetaIIZeroMeasure ν p q) P) : HasPDF X P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_generalizedBetaIIZeroPDF ν p q).aemeasurable
    (by rwa [generalizedBetaIIZeroMeasure_eq_withDensity] at hX)

/-- The Lebesgue density of a `generalizedBetaIIZeroMeasure ν p q`-distributed random variable is
`generalizedBetaIIZeroPDF ν p q`. -/
theorem pdf_eq_of_hasLaw_generalizedBetaIIZeroMeasure
    (hX : HasLaw X (generalizedBetaIIZeroMeasure ν p q) P) :
    pdf X P volume =ᵐ[volume] generalizedBetaIIZeroPDF ν p q :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_generalizedBetaIIZeroPDF ν p q).aemeasurable
    (by rwa [generalizedBetaIIZeroMeasure_eq_withDensity] at hX)

end RandomVariablesIIZero

end GeneralizedBetaII

/-! ### 3. Hypergeometric-Type Laplace Transforms -/

section HypergeomLaplace

/-- Real hypergeometric-type Laplace transform of a measure `μ` on `ℝ` with parameter `γ` and
exponents `(s, θ, σ)`:
`∫ w, (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ ∂μ`. -/
def hypergeomLaplace (μ : Measure ℝ) (γ s θ σ : ℝ) : ℝ :=
  ∫ w, (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ ∂μ

/-- Complex hypergeometric-type Laplace transform of a measure `μ` on `ℝ` with real parameter `γ`
and complex exponents `(s, θ, σ)`. -/
def complexHypergeomLaplace (μ : Measure ℝ) (γ : ℝ) (s θ σ : ℂ) : ℂ :=
  ∫ w, ((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
    ((1 / (1 + w) : ℝ) : ℂ) ^ σ ∂μ

/-- Limiting (`γ = ∞`) hypergeometric-type Laplace transform of a measure `μ` on `ℝ`:
`∫ w, (w / (1 + w)) ^ s * (1 / (1 + w)) ^ σ ∂μ`. -/
def hypergeomLaplaceInf (μ : Measure ℝ) (s σ : ℝ) : ℝ :=
  ∫ w, (w / (1 + w)) ^ s * (1 / (1 + w)) ^ σ ∂μ

/-- Definitional characterization of `hypergeomLaplace`. -/
theorem hypergeomLaplace_def (μ : Measure ℝ) (γ s θ σ : ℝ) :
    hypergeomLaplace μ γ s θ σ =
      ∫ w, (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ ∂μ := rfl

/-- Definitional characterization of `complexHypergeomLaplace`. -/
theorem complexHypergeomLaplace_def (μ : Measure ℝ) (γ : ℝ) (s θ σ : ℂ) :
    complexHypergeomLaplace μ γ s θ σ =
      ∫ w, ((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
        ((1 / (1 + w) : ℝ) : ℂ) ^ σ ∂μ := rfl

/-- Definitional characterization of `hypergeomLaplaceInf`. -/
theorem hypergeomLaplaceInf_def (μ : Measure ℝ) (s σ : ℝ) :
    hypergeomLaplaceInf μ s σ = ∫ w, (w / (1 + w)) ^ s * (1 / (1 + w)) ^ σ ∂μ := rfl

private lemma unit_ratio_pos_lt_one {w : ℝ} (hw : 0 < w) :
    0 < w / (1 + w) ∧ w / (1 + w) < 1 ∧ 0 < 1 / (1 + w) ∧ 1 / (1 + w) < 1 := by
  have h1w : 0 < 1 + w := by linarith
  exact ⟨div_pos hw h1w, (div_lt_one h1w).mpr (by linarith),
    div_pos one_pos h1w, (div_lt_one h1w).mpr (by linarith)⟩

private lemma ratio_bounds_of_pos {γ w : ℝ} (hγ : 0 < γ) (hw : 0 < w) :
    0 < γ * w / (1 + γ * w) ∧ min γ 1 ≤ γ * (1 + w) / (1 + γ * w) ∧
      γ * (1 + w) / (1 + γ * w) ≤ max γ 1 := by
  have hγw : 0 < γ * w := mul_pos hγ hw
  have h1γw : 0 < 1 + γ * w := by linarith
  refine ⟨div_pos hγw h1γw, ?_, ?_⟩
  · rw [le_div_iff₀ h1γw]
    have hm1 : min γ 1 ≤ γ := min_le_left γ 1
    have hm2 : min γ 1 ≤ 1 := min_le_right γ 1
    nlinarith
  · rw [div_le_iff₀ h1γw]
    have hM1 : γ ≤ max γ 1 := le_max_left γ 1
    have hM2 : 1 ≤ max γ 1 := le_max_right γ 1
    nlinarith

private lemma norm_hypergeomLaplace_integrand_le {γ w : ℝ} (hγ : 0 < γ) (hw : 0 < w)
    {s θ σ : ℝ} (hst : 0 ≤ s + θ) (hσ : 0 ≤ σ) :
    ‖(w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ‖ ≤
      max ((min γ 1) ^ θ) ((max γ 1) ^ θ) := by
  obtain ⟨ha0, ha1, hb0, hb1⟩ := unit_ratio_pos_lt_one hw
  obtain ⟨hgw0, hc_min, hc_max⟩ := ratio_bounds_of_pos hγ hw
  have hc0 : 0 < γ * (1 + w) / (1 + γ * w) := lt_of_lt_of_le (lt_min hγ zero_lt_one) hc_min
  have hfac : γ * w / (1 + γ * w) = (w / (1 + w)) * (γ * (1 + w) / (1 + γ * w)) := by
    field_simp [(show 1 + w ≠ 0 by linarith)]
  have hnonneg :
      0 ≤ (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg ha0.le _) (Real.rpow_nonneg hgw0.le _))
      (Real.rpow_nonneg hb0.le _)
  rw [Real.norm_of_nonneg hnonneg, hfac, Real.mul_rpow ha0.le hc0.le,
    show (w / (1 + w)) ^ s * ((w / (1 + w)) ^ θ * (γ * (1 + w) / (1 + γ * w)) ^ θ) *
        (1 / (1 + w)) ^ σ =
      (w / (1 + w)) ^ (s + θ) * (γ * (1 + w) / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ by
        rw [← mul_assoc ((w / (1 + w)) ^ s), ← Real.rpow_add ha0]]
  have h1 : (w / (1 + w)) ^ (s + θ) ≤ 1 := Real.rpow_le_one ha0.le ha1.le hst
  have h2 : (1 / (1 + w)) ^ σ ≤ 1 := Real.rpow_le_one hb0.le hb1.le hσ
  have h3 : (γ * (1 + w) / (1 + γ * w)) ^ θ ≤ max ((min γ 1) ^ θ) ((max γ 1) ^ θ) := by
    rcases le_or_gt 0 θ with hθ | hθ
    · exact (Real.rpow_le_rpow hc0.le hc_max hθ).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (lt_min hγ zero_lt_one) hc_min hθ.le).trans
        (le_max_left _ _)
  have _hc_pow_nn : 0 ≤ (γ * (1 + w) / (1 + γ * w)) ^ θ := Real.rpow_nonneg hc0.le _
  have _ha_pow_nn : 0 ≤ (w / (1 + w)) ^ (s + θ) := Real.rpow_nonneg ha0.le _
  have _hb_pow_nn : 0 ≤ (1 / (1 + w)) ^ σ := Real.rpow_nonneg hb0.le _
  calc
    (w / (1 + w)) ^ (s + θ) * (γ * (1 + w) / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ
      ≤ 1 * max ((min γ 1) ^ θ) ((max γ 1) ^ θ) * 1 := by gcongr
    _ = max ((min γ 1) ^ θ) ((max γ 1) ^ θ) := by ring

/-- Factoring out `γ ^ θ` rewrites `hypergeomLaplace μ γ s θ σ` in power-kernel form whenever
`0 < γ` and `μ` is concentrated on `(0, ∞)`. -/
theorem hypergeomLaplace_eq_gamma_rpow_integral {μ : Measure ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hμ : ∀ᵐ w ∂μ, 0 < w) (s θ σ : ℝ) :
    hypergeomLaplace μ γ s θ σ =
      γ ^ θ * ∫ w, w ^ (s + θ) * (1 + w) ^ (-(s + σ)) * (1 + γ * w) ^ (-θ) ∂μ := by
  rw [hypergeomLaplace_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with w hw
  have h1w : 0 < 1 + w := by linarith
  have hγw : 0 < γ * w := mul_pos hγ hw
  have h1γw : 0 < 1 + γ * w := by linarith
  rw [Real.div_rpow hw.le h1w.le, Real.div_rpow hγw.le h1γw.le, Real.div_rpow zero_le_one h1w.le,
    Real.mul_rpow hγ.le hw.le, Real.one_rpow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    ← Real.rpow_neg h1γw.le]
  simp_rw [← Real.rpow_neg h1w.le]
  calc
    w ^ s * (1 + w) ^ (-s) * (γ ^ θ * w ^ θ * (1 + γ * w) ^ (-θ)) * (1 * (1 + w) ^ (-σ))
      = γ ^ θ * ((w ^ s * w ^ θ) * ((1 + w) ^ (-s) * (1 + w) ^ (-σ)) * (1 + γ * w) ^ (-θ)) := by
        ring
    _ = γ ^ θ * (w ^ (s + θ) * (1 + w) ^ (-(s + σ)) * (1 + γ * w) ^ (-θ)) := by
        rw [← Real.rpow_add hw, ← Real.rpow_add h1w, show -s + -σ = -(s + σ) by ring]

/-- Compatibility of `complexHypergeomLaplace` with real exponents when `0 < γ` and `μ` is
concentrated on `(0, ∞)`. -/
theorem complexHypergeomLaplace_ofReal {μ : Measure ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hμ : ∀ᵐ w ∂μ, 0 < w) (s θ σ : ℝ) :
    complexHypergeomLaplace μ γ (s : ℂ) (θ : ℂ) (σ : ℂ) =
      (hypergeomLaplace μ γ s θ σ : ℂ) := by
  rw [complexHypergeomLaplace_def, hypergeomLaplace_def]
  trans ∫ w, (((w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ : ℝ) : ℂ) ∂μ
  · refine integral_congr_ae ?_
    filter_upwards [hμ] with w hw
    obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one hw
    obtain ⟨hgw0, _, _⟩ := ratio_bounds_of_pos hγ hw
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow ha0.le,
      Complex.ofReal_cpow hgw0.le, Complex.ofReal_cpow hb0.le]
  · exact _root_.integral_ofReal

/-- Integrability of the `hypergeomLaplace` integrand against a finite (in particular probability)
measure on `(0, ∞)` when `0 < γ`, `0 ≤ s + θ`, and `0 ≤ σ`. -/
theorem integrable_hypergeomLaplace_integrand {μ : Measure ℝ} [IsFiniteMeasure μ] {γ s θ σ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) (hst : 0 ≤ s + θ) (hσ : 0 ≤ σ) :
    Integrable
      (fun w : ℝ ↦ (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ) μ := by
  refine (integrable_const (max ((min γ 1) ^ θ) ((max γ 1) ^ θ))).mono' ?_ ?_
  · exact (by fun_prop : Measurable fun w : ℝ ↦
      (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ).aestronglyMeasurable
  · filter_upwards [hμ] with w hw
    exact norm_hypergeomLaplace_integrand_le hγ hw hst hσ

/-- Integrability of the `complexHypergeomLaplace` integrand against a finite (in particular
probability) measure on `(0, ∞)` when `0 < γ`, `0 ≤ s.re + θ.re`, and `0 ≤ σ.re`. -/
theorem integrable_complexHypergeomLaplace_integrand {μ : Measure ℝ} [IsFiniteMeasure μ]
    {γ : ℝ} {s θ σ : ℂ} (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ)
    (hst : 0 ≤ s.re + θ.re) (hσ : 0 ≤ σ.re) :
    Integrable
      (fun w : ℝ ↦
        ((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
          ((1 / (1 + w) : ℝ) : ℂ) ^ σ) μ := by
  refine (integrable_const (max ((min γ 1) ^ θ.re) ((max γ 1) ^ θ.re))).mono' ?_ ?_
  · exact (by fun_prop : Measurable fun w : ℝ ↦
      ((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
        ((1 / (1 + w) : ℝ) : ℂ) ^ σ).aestronglyMeasurable
  · filter_upwards [hμ] with w hw
    obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one hw
    obtain ⟨hgw0, _, _⟩ := ratio_bounds_of_pos hγ hw
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha0,
      Complex.norm_cpow_eq_rpow_re_of_pos hgw0, Complex.norm_cpow_eq_rpow_re_of_pos hb0]
    have hle := norm_hypergeomLaplace_integrand_le hγ hw hst hσ
    rwa [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha0.le _)
      (Real.rpow_nonneg hgw0.le _)) (Real.rpow_nonneg hb0.le _))] at hle

/-- Integrability of the `hypergeomLaplaceInf` integrand against a finite (in particular
probability) measure on `(0, ∞)` when `0 ≤ s` and `0 ≤ σ`. -/
theorem integrable_hypergeomLaplaceInf_integrand {μ : Measure ℝ} [IsFiniteMeasure μ] {s σ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hs : 0 ≤ s) (hσ : 0 ≤ σ) :
    Integrable (fun w : ℝ ↦ (w / (1 + w)) ^ s * (1 / (1 + w)) ^ σ) μ := by
  simpa only [one_mul, Real.rpow_zero, mul_one] using
    integrable_hypergeomLaplace_integrand (γ := 1) (s := s) (θ := 0) (σ := σ)
      hμ zero_lt_one (by simpa using hs) hσ

/-- Nonnegativity of `hypergeomLaplace μ γ s θ σ` for `0 ≤ γ` and `μ` supported on `(0, ∞)`. -/
theorem hypergeomLaplace_nonneg {μ : Measure ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hμ : ∀ᵐ w ∂μ, 0 < w)
    (s θ σ : ℝ) : 0 ≤ hypergeomLaplace μ γ s θ σ := by
  rw [hypergeomLaplace_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hμ] with w hw
  have h1w : 0 ≤ 1 + w := by linarith
  have h1γw : 0 ≤ 1 + γ * w := by positivity
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hw.le h1w) _)
    (Real.rpow_nonneg (div_nonneg (mul_nonneg hγ hw.le) h1γw) _))
    (Real.rpow_nonneg (div_nonneg zero_le_one h1w) _)

/-- Strict positivity of `hypergeomLaplace μ γ s θ σ` for a probability measure on `(0, ∞)` with
`0 < γ`, `0 ≤ s + θ`, and `0 ≤ σ`. -/
theorem hypergeomLaplace_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {γ s θ σ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) (hst : 0 ≤ s + θ) (hσ : 0 ≤ σ) :
    0 < hypergeomLaplace μ γ s θ σ := by
  let f : ℝ → ℝ := fun w ↦ (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ
  have hf_int : Integrable f μ := integrable_hypergeomLaplace_integrand hμ hγ hst hσ
  have hf_pos : ∀ᵐ w ∂μ, 0 < f w := by
    filter_upwards [hμ] with w hw
    obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one hw
    obtain ⟨hgw0, _, _⟩ := ratio_bounds_of_pos hγ hw
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos ha0 _) (Real.rpow_pos_of_pos hgw0 _))
      (Real.rpow_pos_of_pos hb0 _)
  rw [hypergeomLaplace_def]
  change 0 < ∫ w, f w ∂μ
  rw [integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf_int]
  have hcompl : μ (Function.support f)ᶜ = 0 := by
    refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.mp hf_pos)
    simp only [Set.mem_compl_iff, Function.mem_support, not_not] at hw
    simp [hw]
  have h1 : (1 : ℝ≥0∞) ≤ μ (Function.support f) := by
    have hle := Measure.one_sub_measure_compl_le μ (Function.support f)
    rwa [hcompl, tsub_zero] at hle
  exact zero_lt_one.trans_le h1

/-- Normalization at zero exponents: `hypergeomLaplace μ γ 0 0 0 = 1` for any probability measure.
-/
@[simp, grind =]
theorem hypergeomLaplace_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) :
    hypergeomLaplace μ γ 0 0 0 = 1 := by
  simp [hypergeomLaplace_def]

/-- Evaluating `hypergeomLaplace` on the zero measure gives `0`. -/
@[simp]
theorem hypergeomLaplace_zero_measure (γ s θ σ : ℝ) : hypergeomLaplace 0 γ s θ σ = 0 := by
  simp [hypergeomLaplace_def]

/-- Setting the middle exponent `θ = 0` reduces `hypergeomLaplace` to `hypergeomLaplaceInf`. -/
theorem hypergeomLaplace_zero_mid (μ : Measure ℝ) (γ s σ : ℝ) :
    hypergeomLaplace μ γ s 0 σ = hypergeomLaplaceInf μ s σ := by
  simp [hypergeomLaplace_def, hypergeomLaplaceInf_def]

/-- At `γ = 1` for a measure concentrated on `(0, ∞)`, `hypergeomLaplace μ 1 s θ σ` reduces to
`hypergeomLaplaceInf μ (s + θ) σ`. -/
theorem hypergeomLaplace_one_eq_inf {μ : Measure ℝ} (hμ : ∀ᵐ w ∂μ, 0 < w) (s θ σ : ℝ) :
    hypergeomLaplace μ 1 s θ σ = hypergeomLaplaceInf μ (s + θ) σ := by
  rw [hypergeomLaplace_def, hypergeomLaplaceInf_def]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with w hw
  rw [one_mul, ← Real.rpow_add (unit_ratio_pos_lt_one hw).1]

/-- Normalization at zero exponents: `complexHypergeomLaplace μ γ 0 0 0 = 1` for any probability
measure. -/
@[simp, grind =]
theorem complexHypergeomLaplace_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) :
    complexHypergeomLaplace μ γ 0 0 0 = 1 := by
  simp [complexHypergeomLaplace_def]

/-- Evaluating `complexHypergeomLaplace` on the zero measure gives `0`. -/
@[simp]
theorem complexHypergeomLaplace_zero_measure (γ : ℝ) (s θ σ : ℂ) :
    complexHypergeomLaplace 0 γ s θ σ = 0 := by
  simp [complexHypergeomLaplace_def]

/-- Nonnegativity of `hypergeomLaplaceInf μ s σ` for `μ` supported on `(0, ∞)`. -/
theorem hypergeomLaplaceInf_nonneg {μ : Measure ℝ} (hμ : ∀ᵐ w ∂μ, 0 < w) (s σ : ℝ) :
    0 ≤ hypergeomLaplaceInf μ s σ := by
  rw [← hypergeomLaplace_zero_mid μ 1 s σ]
  exact hypergeomLaplace_nonneg zero_le_one hμ s 0 σ

/-- Strict positivity of `hypergeomLaplaceInf μ s σ` for a probability measure on `(0, ∞)` with
`0 ≤ s` and `0 ≤ σ`. -/
theorem hypergeomLaplaceInf_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {s σ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hs : 0 ≤ s) (hσ : 0 ≤ σ) : 0 < hypergeomLaplaceInf μ s σ := by
  rw [← hypergeomLaplace_zero_mid μ 1 s σ]
  exact hypergeomLaplace_pos hμ zero_lt_one (by simpa using hs) hσ

/-- Normalization at zero exponents: `hypergeomLaplaceInf μ 0 0 = 1` for any probability measure.
-/
@[simp, grind =]
theorem hypergeomLaplaceInf_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    hypergeomLaplaceInf μ 0 0 = 1 := by
  simp [hypergeomLaplaceInf_def]

/-- Evaluating `hypergeomLaplaceInf` on the zero measure gives `0`. -/
@[simp]
theorem hypergeomLaplaceInf_zero_measure (s σ : ℝ) : hypergeomLaplaceInf 0 s σ = 0 := by
  simp [hypergeomLaplaceInf_def]

private lemma hypergeomLaplace_integrand_eq_add_div {γ w : ℝ} (hγ : 0 < γ) (hw : 0 < w)
    (s θ σ : ℝ) :
    (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ =
      (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ (θ + 1) * (1 / (1 + w)) ^ σ +
        γ⁻¹ * ((w / (1 + w)) ^ (s - 1) * (γ * w / (1 + γ * w)) ^ (θ + 1) *
          (1 / (1 + w)) ^ (σ + 1)) := by
  obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one hw
  obtain ⟨hgw0, _, _⟩ := ratio_bounds_of_pos hγ hw
  have hid :
      γ * w / (1 + γ * w) + γ⁻¹ * (w / (1 + w))⁻¹ * (γ * w / (1 + γ * w)) * (1 / (1 + w)) =
        1 := by
    field_simp [hγ.ne', hw.ne', (show 1 + w ≠ 0 by linarith), (show 1 + γ * w ≠ 0 by positivity)]
    ring
  rw [Real.rpow_add_one hgw0.ne', Real.rpow_add_one hb0.ne',
    show s - 1 = s + (-1 : ℝ) by ring, Real.rpow_add ha0, Real.rpow_neg_one]
  linear_combination
    -((w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ) * hid

private lemma hypergeomLaplace_integrand_eq_add_right {γ w : ℝ} (hw : 0 < w) (s θ σ : ℝ) :
    (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ =
      (w / (1 + w)) ^ (s + 1) * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ +
        (w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ (σ + 1) := by
  obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one hw
  have hid : w / (1 + w) + 1 / (1 + w) = 1 := by field_simp [(show 1 + w ≠ 0 by linarith)]; ring
  rw [Real.rpow_add_one ha0.ne', Real.rpow_add_one hb0.ne']
  linear_combination
    -((w / (1 + w)) ^ s * (γ * w / (1 + γ * w)) ^ θ * (1 / (1 + w)) ^ σ) * hid

private lemma complexHypergeomLaplace_integrand_eq_add_div {γ w : ℝ} (hγ : 0 < γ) (hw : 0 < w)
    (s θ σ : ℂ) :
    ((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
        ((1 / (1 + w) : ℝ) : ℂ) ^ σ =
      ((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ (θ + 1) *
          ((1 / (1 + w) : ℝ) : ℂ) ^ σ +
        (γ : ℂ)⁻¹ * (((w / (1 + w) : ℝ) : ℂ) ^ (s - 1) *
          ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ (θ + 1) * ((1 / (1 + w) : ℝ) : ℂ) ^ (σ + 1)) := by
  obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one hw
  obtain ⟨hgw0, _, _⟩ := ratio_bounds_of_pos hγ hw
  have haC : ((w / (1 + w) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hgwC : ((γ * w / (1 + γ * w) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgw0.ne'
  have hbC : ((1 / (1 + w) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  have hidR :
      γ * w / (1 + γ * w) + γ⁻¹ * (w / (1 + w))⁻¹ * (γ * w / (1 + γ * w)) * (1 / (1 + w)) =
        1 := by
    field_simp [hγ.ne', hw.ne', (show 1 + w ≠ 0 by linarith), (show 1 + γ * w ≠ 0 by positivity)]
    ring
  have hid :
      ((γ * w / (1 + γ * w) : ℝ) : ℂ) + (γ : ℂ)⁻¹ * ((w / (1 + w) : ℝ) : ℂ)⁻¹ *
          ((γ * w / (1 + γ * w) : ℝ) : ℂ) * ((1 / (1 + w) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hidR
  rw [Complex.cpow_add _ _ hgwC, Complex.cpow_one, Complex.cpow_add _ _ hbC, Complex.cpow_one,
    show s - 1 = s + (-1 : ℂ) by ring, Complex.cpow_add _ _ haC, Complex.cpow_neg_one]
  linear_combination
    -(((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
      ((1 / (1 + w) : ℝ) : ℂ) ^ σ) * hid

private lemma complexHypergeomLaplace_integrand_eq_add_right {γ w : ℝ} (hw : 0 < w)
    (s θ σ : ℂ) :
    ((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
        ((1 / (1 + w) : ℝ) : ℂ) ^ σ =
      ((w / (1 + w) : ℝ) : ℂ) ^ (s + 1) * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
          ((1 / (1 + w) : ℝ) : ℂ) ^ σ +
        ((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
          ((1 / (1 + w) : ℝ) : ℂ) ^ (σ + 1) := by
  obtain ⟨ha0, _, hb0, _⟩ := unit_ratio_pos_lt_one hw
  have haC : ((w / (1 + w) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hbC : ((1 / (1 + w) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0.ne'
  have hidR : w / (1 + w) + 1 / (1 + w) = 1 := by field_simp [(show 1 + w ≠ 0 by linarith)]; ring
  have hid : ((w / (1 + w) : ℝ) : ℂ) + ((1 / (1 + w) : ℝ) : ℂ) = 1 := by exact_mod_cast hidR
  rw [Complex.cpow_add _ _ haC, Complex.cpow_one, Complex.cpow_add _ _ hbC, Complex.cpow_one]
  linear_combination
    -(((w / (1 + w) : ℝ) : ℂ) ^ s * ((γ * w / (1 + γ * w) : ℝ) : ℂ) ^ θ *
      ((1 / (1 + w) : ℝ) : ℂ) ^ σ) * hid

/-- First hypergeometric Laplace difference identity:
`L(s, θ, σ) = L(s, θ + 1, σ) + γ⁻¹ * L(s - 1, θ + 1, σ + 1)`. -/
theorem hypergeomLaplace_eq_add_div {μ : Measure ℝ} [IsFiniteMeasure μ] {γ s θ σ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) (hst : 0 ≤ s + θ) (hσ : 0 ≤ σ) :
    hypergeomLaplace μ γ s θ σ =
      hypergeomLaplace μ γ s (θ + 1) σ + γ⁻¹ * hypergeomLaplace μ γ (s - 1) (θ + 1) (σ + 1) := by
  have hi1 := integrable_hypergeomLaplace_integrand hμ hγ
    (s := s) (θ := θ + 1) (σ := σ) (by linarith) hσ
  have hi2 := (integrable_hypergeomLaplace_integrand hμ hγ
    (s := s - 1) (θ := θ + 1) (σ := σ + 1) (by linarith) (by linarith)).const_mul γ⁻¹
  rw [hypergeomLaplace_def, hypergeomLaplace_def, hypergeomLaplace_def,
    ← integral_const_mul, ← integral_add hi1 hi2]
  exact integral_congr_ae (hμ.mono fun w hw ↦ hypergeomLaplace_integrand_eq_add_div hγ hw s θ σ)

/-- Second hypergeometric Laplace difference identity:
`L(s, θ, σ) = L(s + 1, θ, σ) + L(s, θ, σ + 1)`. -/
theorem hypergeomLaplace_eq_add_right {μ : Measure ℝ} [IsFiniteMeasure μ] {γ s θ σ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) (hst : 0 ≤ s + θ) (hσ : 0 ≤ σ) :
    hypergeomLaplace μ γ s θ σ =
      hypergeomLaplace μ γ (s + 1) θ σ + hypergeomLaplace μ γ s θ (σ + 1) := by
  have hi1 := integrable_hypergeomLaplace_integrand hμ hγ
    (s := s + 1) (θ := θ) (σ := σ) (by linarith) hσ
  have hi2 := integrable_hypergeomLaplace_integrand hμ hγ
    (s := s) (θ := θ) (σ := σ + 1) hst (by linarith)
  rw [hypergeomLaplace_def, hypergeomLaplace_def, hypergeomLaplace_def, ← integral_add hi1 hi2]
  exact integral_congr_ae (hμ.mono fun w hw ↦ hypergeomLaplace_integrand_eq_add_right hw s θ σ)

/-- First complex hypergeometric Laplace difference identity:
`L(s, θ, σ) = L(s, θ + 1, σ) + (γ : ℂ)⁻¹ * L(s - 1, θ + 1, σ + 1)`. -/
theorem complexHypergeomLaplace_eq_add_div {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ}
    {s θ σ : ℂ} (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) (hst : 0 ≤ s.re + θ.re) (hσ : 0 ≤ σ.re) :
    complexHypergeomLaplace μ γ s θ σ =
      complexHypergeomLaplace μ γ s (θ + 1) σ +
        (γ : ℂ)⁻¹ * complexHypergeomLaplace μ γ (s - 1) (θ + 1) (σ + 1) := by
  have hi1 := integrable_complexHypergeomLaplace_integrand hμ hγ
    (s := s) (θ := θ + 1) (σ := σ) (by simp only [Complex.add_re, Complex.one_re]; linarith) hσ
  have hi2 := (integrable_complexHypergeomLaplace_integrand hμ hγ
    (s := s - 1) (θ := θ + 1) (σ := σ + 1)
    (by simp only [Complex.sub_re, Complex.add_re, Complex.one_re]; linarith)
    (by simp only [Complex.add_re, Complex.one_re]; linarith)).const_mul (γ : ℂ)⁻¹
  rw [complexHypergeomLaplace_def, complexHypergeomLaplace_def, complexHypergeomLaplace_def,
    ← integral_const_mul, ← integral_add hi1 hi2]
  exact integral_congr_ae
    (hμ.mono fun w hw ↦ complexHypergeomLaplace_integrand_eq_add_div hγ hw s θ σ)

/-- Second complex hypergeometric Laplace difference identity:
`L(s, θ, σ) = L(s + 1, θ, σ) + L(s, θ, σ + 1)`. -/
theorem complexHypergeomLaplace_eq_add_right {μ : Measure ℝ} [IsFiniteMeasure μ] {γ : ℝ}
    {s θ σ : ℂ} (hμ : ∀ᵐ w ∂μ, 0 < w) (hγ : 0 < γ) (hst : 0 ≤ s.re + θ.re) (hσ : 0 ≤ σ.re) :
    complexHypergeomLaplace μ γ s θ σ =
      complexHypergeomLaplace μ γ (s + 1) θ σ + complexHypergeomLaplace μ γ s θ (σ + 1) := by
  have hi1 := integrable_complexHypergeomLaplace_integrand hμ hγ
    (s := s + 1) (θ := θ) (σ := σ) (by simp only [Complex.add_re, Complex.one_re]; linarith) hσ
  have hi2 := integrable_complexHypergeomLaplace_integrand hμ hγ
    (s := s) (θ := θ) (σ := σ + 1) hst (by simp only [Complex.add_re, Complex.one_re]; linarith)
  rw [complexHypergeomLaplace_def, complexHypergeomLaplace_def, complexHypergeomLaplace_def,
    ← integral_add hi1 hi2]
  exact integral_congr_ae
    (hμ.mono fun w hw ↦ complexHypergeomLaplace_integrand_eq_add_right hw s θ σ)

/-- Limiting (`γ = ∞`) hypergeometric Laplace difference identity:
`L^∞(s, σ) = L^∞(s + 1, σ) + L^∞(s, σ + 1)`. -/
theorem hypergeomLaplaceInf_eq_add_right {μ : Measure ℝ} [IsFiniteMeasure μ] {s σ : ℝ}
    (hμ : ∀ᵐ w ∂μ, 0 < w) (hs : 0 ≤ s) (hσ : 0 ≤ σ) :
    hypergeomLaplaceInf μ s σ =
      hypergeomLaplaceInf μ (s + 1) σ + hypergeomLaplaceInf μ s (σ + 1) := by
  rw [← hypergeomLaplace_zero_mid μ 1 s σ, ← hypergeomLaplace_zero_mid μ 1 (s + 1) σ,
    ← hypergeomLaplace_zero_mid μ 1 s (σ + 1)]
  exact hypergeomLaplace_eq_add_right hμ zero_lt_one (by simpa using hs) hσ

end HypergeomLaplace

end ProbabilityTheory

end
