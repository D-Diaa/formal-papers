module

public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.Truncation
public import TauCeti.Probability.Distributions.Weibull.Hazard

/-!
# Truncated Weibull Distributions, Boundary Hazard Calculus, and Scale-Ratio Lipschitz Bounds

Upper-truncated Weibull probability laws on `(0, τ₀]` constructed via conditioning
`ProbabilityTheory.cond (TauCeti.Probability.weibullMeasure σ κ) (Set.Ioc 0 τ₀)`, together with
`survivalWithTop` on `WithTop ℝ`, explicit smooth and truncated densities, closed-form CDF and
survival formulas, one-sided boundary differentiation at `τ₀`, and scale-ratio Lipschitz estimates
versus unrestricted counterexamples.

## Main declarations

- `ProbabilityTheory.survivalWithTop`: extension of a survival function to `WithTop ℝ` (`⊤ ↦ 0`).
- `ProbabilityTheory.truncatedWeibullCorePDF`, `ProbabilityTheory.truncatedWeibullPDFReal`,
  `ProbabilityTheory.truncatedWeibullPDF`: smooth core density on `(0, ∞)`, indicator-truncated
  real density on `(0, τ₀]`, and `ℝ≥0∞`-valued density.
- `ProbabilityTheory.truncatedWeibullMeasure`, `ProbabilityTheory.truncatedWeibullSurvival`:
  conditioned Weibull law on `(0, τ₀]` and its closed-form survival function.
- `ProbabilityTheory.truncatedWeibullMeasure_eq_withDensity`,
  `ProbabilityTheory.integral_Ioc_truncatedWeibullPDFReal_eq_one`,
  `ProbabilityTheory.survivalFun_truncatedWeibullMeasure_eq`: density presentation, unit-mass
  normalization on `(0, τ₀]`, and closed-form survival via `MeasureTheory.Measure.cdf_cond_Ioc`.
- `ProbabilityTheory.hasDerivWithinAt_truncatedWeibullPDFReal_Ioc`,
  `ProbabilityTheory.derivWithin_truncatedWeibullPDFReal_Ioc_right`,
  `ProbabilityTheory.deriv_truncatedWeibullPDFReal_right_eq_zero`,
  `ProbabilityTheory.truncatedWeibullCorePDF_boundary_nonpos`: one-sided differentiation on
  `(0, τ₀]`, totalized-value guard at the jump `τ₀`, and `τ₀ ^ 2 * f₀'(τ₀) + τ₀ * f₀(τ₀) ≤ 0`.
- `ProbabilityTheory.truncatedWeibullCorePDF_scale_ratio`,
  `ProbabilityTheory.exists_truncatedWeibullCorePDF_scale_ratio_lipschitz`,
  `ProbabilityTheory.not_exists_truncatedWeibull_scale_ratio_lipschitz_unrestricted_scale`,
  `ProbabilityTheory.not_exists_truncatedWeibullCorePDF_scale_ratio_lipschitz_unrestricted_time`:
  exact scale-ratio identity, compact Lipschitz bound, and unrestricted counterexamples.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Extended-real survival helper on `WithTop ℝ` -/

section SurvivalWithTop

/-- Extension of a survival function `S : ℝ → ℝ` to `WithTop ℝ` (`(t : ℝ) ↦ S t`, `⊤ ↦ 0`). -/
def survivalWithTop (S : ℝ → ℝ) : WithTop ℝ → ℝ := WithTop.recTopCoe 0 S

/-- Definitional expansion of `survivalWithTop`. -/
theorem survivalWithTop_def (S : ℝ → ℝ) : survivalWithTop S = WithTop.recTopCoe 0 S := by rfl

/-- Evaluation of `survivalWithTop` at a finite real time `(t : ℝ)`. -/
@[simp, grind =]
theorem survivalWithTop_coe (S : ℝ → ℝ) (t : ℝ) : survivalWithTop S (t : ℝ) = S t := by rfl

/-- Evaluation of `survivalWithTop` at `⊤`. -/
@[simp, grind =]
theorem survivalWithTop_top (S : ℝ → ℝ) : survivalWithTop S ⊤ = 0 := by rfl

/-- Nonnegativity of `survivalWithTop S` when `S` is everywhere nonnegative. -/
theorem survivalWithTop_nonneg {S : ℝ → ℝ} (hS : ∀ t : ℝ, 0 ≤ S t) (x : WithTop ℝ) :
    0 ≤ survivalWithTop S x := by cases x <;> simp [hS]

/-- Unit upper bound for `survivalWithTop S` when `S` is bounded above by `1`. -/
theorem survivalWithTop_le_one {S : ℝ → ℝ} (hS : ∀ t : ℝ, S t ≤ 1) (x : WithTop ℝ) :
    survivalWithTop S x ≤ 1 := by cases x <;> simp [hS]

/-- Antitonicity of `survivalWithTop S` on `WithTop ℝ` from antitonicity and nonnegativity of `S`.
-/
theorem antitone_survivalWithTop {S : ℝ → ℝ} (hanti : Antitone S) (hnn : ∀ t : ℝ, 0 ≤ S t) :
    Antitone (survivalWithTop S) := by
  intro x y hxy
  cases x with
  | top => rw [top_le_iff.mp hxy]
  | coe a => cases y with
    | top => simp [hnn a]
    | coe b => exact hanti (WithTop.coe_le_coe.mp hxy)

/-- Interval survival differences on `WithTop ℝ` are nonnegative whenever `x ≤ y`. -/
theorem survivalWithTop_survivalFun_sub_nonneg (μ : Measure ℝ) {x y : WithTop ℝ} (hxy : x ≤ y) :
    0 ≤ survivalWithTop (survivalFun μ) x - survivalWithTop (survivalFun μ) y :=
  sub_nonneg.mpr (antitone_survivalWithTop (antitone_survivalFun μ) (survivalFun_nonneg μ) hxy)

end SurvivalWithTop

/-! ### Truncated Weibull densities, measure, CDF, and survival -/

section TruncatedWeibullDefs

/-- Smooth core density of the truncated Weibull distribution with shape `σ`, scale `κ`, and
upper truncation bound `τ₀`: `weibullPDFReal σ κ t / (1 - Real.exp (-(τ₀ / κ) ^ σ))`. -/
noncomputable def truncatedWeibullCorePDF (σ κ τ₀ t : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal σ κ t / (1 - Real.exp (-(τ₀ / κ) ^ σ))

/-- Definitional expansion of `truncatedWeibullCorePDF`. -/
theorem truncatedWeibullCorePDF_def (σ κ τ₀ t : ℝ) :
    truncatedWeibullCorePDF σ κ τ₀ t =
      TauCeti.Probability.weibullPDFReal σ κ t / (1 - Real.exp (-(τ₀ / κ) ^ σ)) := by rfl

/-- Smooth core Weibull density formula at positive shape, scale, and sample point. -/
@[simp]
theorem truncatedWeibullCorePDF_of_pos {σ κ τ₀ t : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (ht : 0 < t) :
    truncatedWeibullCorePDF σ κ τ₀ t =
      ((σ / κ) * (t / κ) ^ (σ - 1) * Real.exp (-(t / κ) ^ σ)) /
        (1 - Real.exp (-(τ₀ / κ) ^ σ)) := by
  rw [truncatedWeibullCorePDF_def, TauCeti.Probability.weibullPDFReal_of_pos hσ hκ ht]

/-- Smooth core Weibull density vanishes on `(-∞, 0]`. -/
@[simp]
theorem truncatedWeibullCorePDF_of_nonpos {t : ℝ} (ht : t ≤ 0) (σ κ τ₀ : ℝ) :
    truncatedWeibullCorePDF σ κ τ₀ t = 0 := by simp [truncatedWeibullCorePDF_def, ht]

/-- Real-valued density of the upper-truncated Weibull law on `(0, τ₀]`. -/
noncomputable def truncatedWeibullPDFReal (σ κ τ₀ t : ℝ) : ℝ :=
  (Set.Ioc 0 τ₀).indicator (truncatedWeibullCorePDF σ κ τ₀) t

/-- Definitional expansion of `truncatedWeibullPDFReal`. -/
theorem truncatedWeibullPDFReal_def (σ κ τ₀ t : ℝ) :
    truncatedWeibullPDFReal σ κ τ₀ t =
      (Set.Ioc 0 τ₀).indicator (truncatedWeibullCorePDF σ κ τ₀) t := by rfl

/-- On `(0, τ₀]`, `truncatedWeibullPDFReal` agrees with `truncatedWeibullCorePDF`. -/
@[simp]
theorem truncatedWeibullPDFReal_of_mem {σ κ τ₀ t : ℝ} (ht : t ∈ Set.Ioc 0 τ₀) :
    truncatedWeibullPDFReal σ κ τ₀ t = truncatedWeibullCorePDF σ κ τ₀ t := by
  rw [truncatedWeibullPDFReal_def, Set.indicator_of_mem ht]

/-- Outside `(0, τ₀]`, `truncatedWeibullPDFReal` vanishes. -/
@[simp]
theorem truncatedWeibullPDFReal_of_notMem {σ κ τ₀ t : ℝ} (ht : t ∉ Set.Ioc 0 τ₀) :
    truncatedWeibullPDFReal σ κ τ₀ t = 0 := by
  rw [truncatedWeibullPDFReal_def, Set.indicator_of_notMem ht]

/-- Extended nonnegative density of the upper-truncated Weibull law on `(0, τ₀]`. -/
noncomputable def truncatedWeibullPDF (σ κ τ₀ t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (truncatedWeibullPDFReal σ κ τ₀ t)

/-- Definitional expansion of `truncatedWeibullPDF`. -/
theorem truncatedWeibullPDF_eq_ofReal (σ κ τ₀ t : ℝ) :
    truncatedWeibullPDF σ κ τ₀ t = ENNReal.ofReal (truncatedWeibullPDFReal σ κ τ₀ t) := by rfl

/-- Upper-truncated Weibull law on `(0, τ₀]`, defined by conditioning
`TauCeti.Probability.weibullMeasure σ κ` on `Set.Ioc 0 τ₀`. -/
noncomputable def truncatedWeibullMeasure (σ κ τ₀ : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (TauCeti.Probability.weibullMeasure σ κ) (Set.Ioc 0 τ₀)

/-- Definitional expansion of `truncatedWeibullMeasure`. -/
theorem truncatedWeibullMeasure_def (σ κ τ₀ : ℝ) :
    truncatedWeibullMeasure σ κ τ₀ =
      ProbabilityTheory.cond (TauCeti.Probability.weibullMeasure σ κ) (Set.Ioc 0 τ₀) := by rfl

/-- Closed-form survival function of the upper-truncated Weibull law on `(0, τ₀]`. -/
noncomputable def truncatedWeibullSurvival (σ κ τ₀ t : ℝ) : ℝ :=
  if t ≤ 0 then 1
  else if t < τ₀ then
    (Real.exp (-(t / κ) ^ σ) - Real.exp (-(τ₀ / κ) ^ σ)) / (1 - Real.exp (-(τ₀ / κ) ^ σ))
  else 0

/-- Definitional expansion of `truncatedWeibullSurvival`. -/
theorem truncatedWeibullSurvival_def (σ κ τ₀ t : ℝ) :
    truncatedWeibullSurvival σ κ τ₀ t =
      if t ≤ 0 then 1
      else if t < τ₀ then
        (Real.exp (-(t / κ) ^ σ) - Real.exp (-(τ₀ / κ) ^ σ)) / (1 - Real.exp (-(τ₀ / κ) ^ σ))
      else 0 := by rfl

/-- Below or at zero, `truncatedWeibullSurvival` equals `1`. -/
@[simp]
theorem truncatedWeibullSurvival_of_nonpos {t : ℝ} (ht : t ≤ 0) (σ κ τ₀ : ℝ) :
    truncatedWeibullSurvival σ κ τ₀ t = 1 := by rw [truncatedWeibullSurvival_def, ite_eq_left ht]

/-- At or above `τ₀` (when `0 < t`), `truncatedWeibullSurvival` is `0`. -/
@[simp]
theorem truncatedWeibullSurvival_of_ge {σ κ τ₀ t : ℝ} (ht0 : 0 < t) (ht : τ₀ ≤ t) :
    truncatedWeibullSurvival σ κ τ₀ t = 0 := by
  rw [truncatedWeibullSurvival_def, ite_eq_right ht0.not_ge, ite_eq_right ht.not_gt]

/-- In `(0, τ₀)`, `truncatedWeibullSurvival` takes its normalized exponential difference form. -/
theorem truncatedWeibullSurvival_of_mem_Ioo {σ κ τ₀ t : ℝ} (ht0 : 0 < t) (ht : t < τ₀) :
    truncatedWeibullSurvival σ κ τ₀ t =
      (Real.exp (-(t / κ) ^ σ) - Real.exp (-(τ₀ / κ) ^ σ)) /
        (1 - Real.exp (-(τ₀ / κ) ^ σ)) := by
  rw [truncatedWeibullSurvival_def, ite_eq_right ht0.not_ge, ite_eq_left ht]

end TruncatedWeibullDefs

section TruncatedWeibullMeasureProps

private lemma one_sub_exp_trunc_pos {σ κ τ₀ : ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ₀) :
    0 < 1 - Real.exp (-(τ₀ / κ) ^ σ) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (Real.rpow_pos_of_pos (div_pos hτ₀ hκ) σ)))

/-- Nonnegativity of `truncatedWeibullCorePDF` for valid parameters `0 < κ`, `0 < τ₀`. -/
theorem truncatedWeibullCorePDF_nonneg {σ κ τ₀ t : ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ₀) :
    0 ≤ truncatedWeibullCorePDF σ κ τ₀ t :=
  div_nonneg (TauCeti.Probability.weibullPDFReal_nonneg σ κ t) (one_sub_exp_trunc_pos hκ hτ₀).le

/-- Strict positivity of `truncatedWeibullCorePDF` on `(0, ∞)` for valid parameters. -/
theorem truncatedWeibullCorePDF_pos_iff {σ κ τ₀ t : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) : 0 < truncatedWeibullCorePDF σ κ τ₀ t ↔ 0 < t := by
  rw [truncatedWeibullCorePDF_def, div_pos_iff_of_pos_right (one_sub_exp_trunc_pos hκ hτ₀),
    TauCeti.Probability.weibullPDFReal_pos_iff hσ hκ]

/-- Nonnegativity of `truncatedWeibullPDFReal` for valid parameters `0 < κ`, `0 < τ₀`. -/
theorem truncatedWeibullPDFReal_nonneg {σ κ τ₀ t : ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ₀) :
    0 ≤ truncatedWeibullPDFReal σ κ τ₀ t := by
  rw [truncatedWeibullPDFReal_def]
  exact Set.indicator_nonneg (fun _ _ ↦ truncatedWeibullCorePDF_nonneg hκ hτ₀) t

/-- Strict positivity of `truncatedWeibullPDFReal` on `(0, τ₀]` for valid parameters. -/
theorem truncatedWeibullPDFReal_pos_iff {σ κ τ₀ t : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) : 0 < truncatedWeibullPDFReal σ κ τ₀ t ↔ t ∈ Set.Ioc 0 τ₀ := by
  by_cases ht : t ∈ Set.Ioc 0 τ₀
  · simp [ht, ht.1, truncatedWeibullCorePDF_pos_iff hσ hκ hτ₀]
  · simp [ht]

/-- Converting `truncatedWeibullPDF` to `ℝ` recovers `truncatedWeibullPDFReal`. -/
@[simp]
theorem toReal_truncatedWeibullPDF {σ κ τ₀ t : ℝ} (hκ : 0 < κ) (hτ₀ : 0 < τ₀) :
    (truncatedWeibullPDF σ κ τ₀ t).toReal = truncatedWeibullPDFReal σ κ τ₀ t :=
  ENNReal.toReal_ofReal (truncatedWeibullPDFReal_nonneg hκ hτ₀)

/-- Measurability of `truncatedWeibullCorePDF` in the time variable. -/
@[fun_prop]
theorem measurable_truncatedWeibullCorePDF (σ κ τ₀ : ℝ) :
    Measurable (truncatedWeibullCorePDF σ κ τ₀) :=
  (TauCeti.Probability.measurable_weibullPDFReal σ κ).div_const _

/-- Measurability of `truncatedWeibullPDFReal` in the time variable. -/
@[fun_prop]
theorem measurable_truncatedWeibullPDFReal (σ κ τ₀ : ℝ) :
    Measurable (truncatedWeibullPDFReal σ κ τ₀) :=
  (measurable_truncatedWeibullCorePDF σ κ τ₀).indicator measurableSet_Ioc

/-- Measurability of `truncatedWeibullPDF` in the time variable. -/
@[fun_prop]
theorem measurable_truncatedWeibullPDF (σ κ τ₀ : ℝ) : Measurable (truncatedWeibullPDF σ κ τ₀) :=
  (measurable_truncatedWeibullPDFReal σ κ τ₀).ennreal_ofReal

/-- Integrability of `truncatedWeibullPDFReal` against Lebesgue measure on `ℝ`. -/
theorem integrable_truncatedWeibullPDFReal (σ κ τ₀ : ℝ) :
    Integrable (truncatedWeibullPDFReal σ κ τ₀) := by
  rw [show truncatedWeibullPDFReal σ κ τ₀ =
      (Set.Ioc 0 τ₀).indicator (truncatedWeibullCorePDF σ κ τ₀) from rfl]
  exact ((TauCeti.Probability.integrable_weibullPDFReal σ κ).div_const _).indicator
    measurableSet_Ioc

/-- Real mass of `(0, τ₀]` under `TauCeti.Probability.weibullMeasure σ κ`. -/
theorem weibullMeasure_real_Ioc {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hτ₀ : 0 < τ₀) :
    (TauCeti.Probability.weibullMeasure σ κ).real (Set.Ioc 0 τ₀) =
      1 - Real.exp (-(τ₀ / κ) ^ σ) := by
  have hp := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hσ hκ
  rw [Measure.measureReal_Ioc_eq_cdf_sub _ hτ₀.le,
    TauCeti.Probability.cdf_weibullMeasure_eq hσ hκ 0, ite_eq_left le_rfl,
    TauCeti.Probability.cdf_weibullMeasure_eq hσ hκ τ₀, ite_eq_right hτ₀.not_ge, sub_zero]

/-- For valid parameters `0 < σ`, `0 < κ`, `0 < τ₀`, `(0, τ₀]` has nonzero Weibull measure. -/
theorem weibullMeasure_Ioc_ne_zero {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hτ₀ : 0 < τ₀) :
    TauCeti.Probability.weibullMeasure σ κ (Set.Ioc 0 τ₀) ≠ 0 := by
  rw [← measureReal_ne_zero_iff, weibullMeasure_real_Ioc hσ hκ hτ₀]
  exact (one_sub_exp_trunc_pos hκ hτ₀).ne'

/-- Conditioning the Weibull law on `(0, τ₀]` produces a probability measure for `0 < σ, κ, τ₀`.
-/
theorem isProbabilityMeasure_truncatedWeibullMeasure {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) : IsProbabilityMeasure (truncatedWeibullMeasure σ κ τ₀) := by
  rw [truncatedWeibullMeasure_def]
  exact cond_isProbabilityMeasure (weibullMeasure_Ioc_ne_zero hσ hκ hτ₀)

/-- Outside `0 < σ ∧ 0 < κ ∧ 0 < τ₀`, `truncatedWeibullMeasure` is the zero measure. -/
theorem truncatedWeibullMeasure_eq_zero_of_not_pos {σ κ τ₀ : ℝ}
    (h : ¬ (0 < σ ∧ 0 < κ ∧ 0 < τ₀)) : truncatedWeibullMeasure σ κ τ₀ = 0 := by
  rw [truncatedWeibullMeasure_def]
  by_cases hsk : 0 < σ ∧ 0 < κ
  · rw [Set.Ioc_eq_empty (not_lt.mpr (not_lt.mp fun hτ₀ ↦ h ⟨hsk.1, hsk.2, hτ₀⟩)), cond_empty]
  · simp [TauCeti.Probability.weibullMeasure_of_not_pos hsk, ProbabilityTheory.cond]

/-- Exact characterization of when `truncatedWeibullMeasure σ κ τ₀` is a probability measure. -/
@[simp]
theorem isProbabilityMeasure_truncatedWeibullMeasure_iff {σ κ τ₀ : ℝ} :
    IsProbabilityMeasure (truncatedWeibullMeasure σ κ τ₀) ↔ 0 < σ ∧ 0 < κ ∧ 0 < τ₀ := by
  refine ⟨fun hp ↦ ?_, fun ⟨hσ, hκ, hτ₀⟩ ↦ isProbabilityMeasure_truncatedWeibullMeasure hσ hκ hτ₀⟩
  by_contra h
  rw [truncatedWeibullMeasure_eq_zero_of_not_pos h] at hp
  exact IsProbabilityMeasure.ne_zero (0 : Measure ℝ) rfl

/-- `truncatedWeibullMeasure` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem truncatedWeibullMeasure_Iic_zero (σ κ τ₀ : ℝ) :
    truncatedWeibullMeasure σ κ τ₀ (Set.Iic 0) = 0 := by
  rw [truncatedWeibullMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc,
    show Set.Ioc 0 τ₀ ∩ Set.Iic 0 = ∅ by ext x; simp, measure_empty, mul_zero]

/-- `truncatedWeibullMeasure` assigns zero mass to `(τ₀, ∞)`. -/
@[simp]
theorem truncatedWeibullMeasure_Ioi (σ κ τ₀ : ℝ) :
    truncatedWeibullMeasure σ κ τ₀ (Set.Ioi τ₀) = 0 := by
  rw [truncatedWeibullMeasure_def, ProbabilityTheory.cond_apply measurableSet_Ioc,
    show Set.Ioc 0 τ₀ ∩ Set.Ioi τ₀ = ∅ by ext x; simp, measure_empty, mul_zero]

/-- **Density representation of the truncated Weibull law.** For `0 < σ, κ, τ₀`,
`truncatedWeibullMeasure σ κ τ₀` equals Lebesgue measure weighted by `truncatedWeibullPDF σ κ τ₀`.
-/
theorem truncatedWeibullMeasure_eq_withDensity {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) :
    truncatedWeibullMeasure σ κ τ₀ = volume.withDensity (truncatedWeibullPDF σ κ τ₀) := by
  have hc := one_sub_exp_trunc_pos (σ := σ) hκ hτ₀
  have hpdf : truncatedWeibullPDF σ κ τ₀ = (Set.Ioc 0 τ₀).indicator
      (ENNReal.ofReal (1 - Real.exp (-(τ₀ / κ) ^ σ))⁻¹ • TauCeti.Probability.weibullPDF σ κ) := by
    ext t
    by_cases ht : t ∈ Set.Ioc 0 τ₀
    · rw [truncatedWeibullPDF_eq_ofReal, truncatedWeibullPDFReal_of_mem ht,
        truncatedWeibullCorePDF_def, Set.indicator_of_mem ht, Pi.smul_apply, smul_eq_mul,
        TauCeti.Probability.weibullPDF_eq_ofReal, div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    · simp [truncatedWeibullPDF_eq_ofReal, ht]
  have hinv : ENNReal.ofReal (1 - Real.exp (-(τ₀ / κ) ^ σ))⁻¹ =
      (TauCeti.Probability.weibullMeasure σ κ (Set.Ioc 0 τ₀))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hc, ← weibullMeasure_real_Ioc hσ hκ hτ₀, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hpdf, withDensity_indicator measurableSet_Ioc,
    withDensity_smul _ (TauCeti.Probability.measurable_weibullPDF σ κ), hinv,
    ← restrict_withDensity measurableSet_Ioc, ← TauCeti.Probability.weibullMeasure_def,
    truncatedWeibullMeasure_def, ProbabilityTheory.cond]

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer** for `truncatedWeibullMeasure`. -/
theorem integrable_truncatedWeibullMeasure_iff {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) {g : ℝ → E} :
    Integrable g (truncatedWeibullMeasure σ κ τ₀) ↔
      Integrable (fun t ↦ truncatedWeibullPDFReal σ κ τ₀ t • g t) := by
  rw [truncatedWeibullMeasure_eq_withDensity hσ hκ hτ₀,
    funext (truncatedWeibullPDF_eq_ofReal σ κ τ₀)]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_truncatedWeibullPDFReal σ κ τ₀).aemeasurable
    (ae_of_all _ fun _ ↦ truncatedWeibullPDFReal_nonneg hκ hτ₀)

/-- **Integral transfer** for `truncatedWeibullMeasure`. -/
theorem integral_truncatedWeibullMeasure_eq {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) (g : ℝ → E) :
    ∫ t, g t ∂truncatedWeibullMeasure σ κ τ₀ = ∫ t, truncatedWeibullPDFReal σ κ τ₀ t • g t := by
  rw [truncatedWeibullMeasure_eq_withDensity hσ hκ hτ₀,
    funext (truncatedWeibullPDF_eq_ofReal σ κ τ₀)]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_truncatedWeibullPDFReal σ κ τ₀).aemeasurable
    (ae_of_all _ fun _ ↦ truncatedWeibullPDFReal_nonneg hκ hτ₀) g

end Transfer

/-- A random variable distributed as `truncatedWeibullMeasure` has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_truncatedWeibullMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hτ₀ : 0 < τ₀)
    (hX : HasLaw X (truncatedWeibullMeasure σ κ τ₀) P) : HasPDF X P volume := by
  rw [truncatedWeibullMeasure_eq_withDensity hσ hκ hτ₀] at hX
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_truncatedWeibullPDF σ κ τ₀).aemeasurable hX

/-- The Lebesgue density of a `truncatedWeibullMeasure` random variable is `truncatedWeibullPDF`.
-/
theorem pdf_eq_truncatedWeibullPDF_of_hasLaw_truncatedWeibullMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) (hX : HasLaw X (truncatedWeibullMeasure σ κ τ₀) P) :
    pdf X P volume =ᵐ[volume] truncatedWeibullPDF σ κ τ₀ := by
  rw [truncatedWeibullMeasure_eq_withDensity hσ hκ hτ₀] at hX
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_truncatedWeibullPDF σ κ τ₀).aemeasurable hX

/-- Unit-mass normalization of `truncatedWeibullPDFReal` on `(0, τ₀]`. -/
theorem integral_Ioc_truncatedWeibullPDFReal_eq_one {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) : ∫ t in Set.Ioc 0 τ₀, truncatedWeibullPDFReal σ κ τ₀ t = 1 := by
  have hp := isProbabilityMeasure_truncatedWeibullMeasure hσ hκ hτ₀
  have h1 := integral_truncatedWeibullMeasure_eq hσ hκ hτ₀ (fun _ ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun t ht ↦ truncatedWeibullPDFReal_of_notMem ht, ← h1]

/-- Unit-mass normalization of `truncatedWeibullPDFReal` over `ℝ`. -/
theorem integral_truncatedWeibullPDFReal_eq_one {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) : ∫ t, truncatedWeibullPDFReal σ κ τ₀ t = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht ↦ truncatedWeibullPDFReal_of_notMem ht),
    integral_Ioc_truncatedWeibullPDFReal_eq_one hσ hκ hτ₀]

/-- Unit-mass normalization of the smooth core density `truncatedWeibullCorePDF` on `[0, τ₀]`. -/
theorem integral_interval_truncatedWeibullCorePDF_eq_one {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) : ∫ t in (0 : ℝ)..τ₀, truncatedWeibullCorePDF σ κ τ₀ t = 1 := by
  rw [intervalIntegral.integral_of_le hτ₀.le,
    setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (truncatedWeibullPDFReal_of_mem ht).symm,
    integral_Ioc_truncatedWeibullPDFReal_eq_one hσ hκ hτ₀]

/-- Closed-form CDF of `truncatedWeibullMeasure` via `MeasureTheory.Measure.cdf_cond_Ioc`. -/
theorem cdf_truncatedWeibullMeasure_eq {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hτ₀ : 0 < τ₀)
    (t : ℝ) : cdf (truncatedWeibullMeasure σ κ τ₀) t = 1 - truncatedWeibullSurvival σ κ τ₀ t := by
  have hp := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hσ hκ
  have hpos := one_sub_exp_trunc_pos (σ := σ) hκ hτ₀
  have hcdf0 : cdf (TauCeti.Probability.weibullMeasure σ κ) 0 = 0 := by
    rw [TauCeti.Probability.cdf_weibullMeasure_eq hσ hκ 0, ite_eq_left le_rfl]
  have hcdfτ : cdf (TauCeti.Probability.weibullMeasure σ κ) τ₀ = 1 - Real.exp (-(τ₀ / κ) ^ σ) := by
    rw [TauCeti.Probability.cdf_weibullMeasure_eq hσ hκ τ₀, ite_eq_right hτ₀.not_ge]
  have hLR : cdf (TauCeti.Probability.weibullMeasure σ κ) 0 <
      cdf (TauCeti.Probability.weibullMeasure σ κ) τ₀ := by rwa [hcdf0, hcdfτ]
  rw [truncatedWeibullMeasure_def, Measure.cdf_cond_Ioc _ hLR, hcdf0, hcdfτ, sub_zero, sub_zero]
  by_cases ht0 : t ≤ 0
  · rw [TauCeti.Probability.cdf_weibullMeasure_eq hσ hκ t, ite_eq_left ht0, max_self,
      min_eq_right hpos.le, zero_div, truncatedWeibullSurvival_of_nonpos ht0, sub_self]
  · have ht0' : 0 < t := lt_of_not_ge ht0
    have hnn : 0 ≤ 1 - Real.exp (-(t / κ) ^ σ) := sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (div_nonneg ht0'.le hκ.le) σ)))
    rw [TauCeti.Probability.cdf_weibullMeasure_eq hσ hκ t, ite_eq_right ht0, max_eq_right hnn]
    by_cases htτ : t < τ₀
    · have hle : 1 - Real.exp (-(t / κ) ^ σ) ≤ 1 - Real.exp (-(τ₀ / κ) ^ σ) := sub_le_sub_left
        (Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (div_nonneg ht0'.le hκ.le)
          (div_le_div_of_nonneg_right htτ.le hκ.le) hσ.le))) 1
      rw [min_eq_right hle, truncatedWeibullSurvival_of_mem_Ioo ht0' htτ]
      field_simp [hpos.ne']; ring
    · have hge : τ₀ ≤ t := not_lt.mp htτ
      have hle : 1 - Real.exp (-(τ₀ / κ) ^ σ) ≤ 1 - Real.exp (-(t / κ) ^ σ) := sub_le_sub_left
        (Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (div_nonneg hτ₀.le hκ.le)
          (div_le_div_of_nonneg_right hge hκ.le) hσ.le))) 1
      rw [min_eq_left hle, div_self hpos.ne', truncatedWeibullSurvival_of_ge ht0' hge, sub_zero]

/-- Closed-form survival function of `truncatedWeibullMeasure` on `ℝ`. -/
theorem survivalFun_truncatedWeibullMeasure_eq {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) (t : ℝ) :
    survivalFun (truncatedWeibullMeasure σ κ τ₀) t = truncatedWeibullSurvival σ κ τ₀ t := by
  rw [survivalFun_def, cdf_truncatedWeibullMeasure_eq hσ hκ hτ₀ t, sub_sub_cancel]

/-- Exact positivity criterion for `survivalFun (truncatedWeibullMeasure σ κ τ₀) t`. -/
theorem survivalFun_truncatedWeibullMeasure_pos_iff {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) (t : ℝ) : 0 < survivalFun (truncatedWeibullMeasure σ κ τ₀) t ↔ t < τ₀ := by
  rw [survivalFun_truncatedWeibullMeasure_eq hσ hκ hτ₀ t]
  by_cases ht0 : t ≤ 0
  · simp [ht0, ht0.trans_lt hτ₀]
  · have ht0' : 0 < t := lt_of_not_ge ht0
    by_cases htτ : t < τ₀
    · rw [truncatedWeibullSurvival_of_mem_Ioo ht0' htτ]
      have hpow : (t / κ) ^ σ < (τ₀ / κ) ^ σ :=
        Real.rpow_lt_rpow (div_nonneg ht0'.le hκ.le) (div_lt_div_of_pos_right htτ hκ) hσ
      exact iff_of_true (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hpow)))
        (one_sub_exp_trunc_pos hκ hτ₀)) htτ
    · simp [ht0', not_lt.mp htτ]

/-- Connection to `TauCeti.Probability.weibullPDFReal_div_one_sub_cdf`: ratio of
`truncatedWeibullCorePDF` to untruncated Weibull survival is the Weibull hazard divided by
`1 - exp (-(τ₀ / κ) ^ σ)`. -/
theorem truncatedWeibullCorePDF_div_survivalFun_weibull {σ κ τ₀ t : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (ht : 0 < t) :
    truncatedWeibullCorePDF σ κ τ₀ t / survivalFun (TauCeti.Probability.weibullMeasure σ κ) t =
      ((σ / κ) * (t / κ) ^ (σ - 1)) / (1 - Real.exp (-(τ₀ / κ) ^ σ)) := by
  rw [truncatedWeibullCorePDF_def, survivalFun_def, div_right_comm,
    TauCeti.Probability.weibullPDFReal_div_one_sub_cdf hσ hκ ht]

/-- Integrated Weibull hazard identity on `[0, t]` via `integral_weibullPDFReal_div_one_sub_cdf`.
-/
theorem integral_weibull_hazard_ratio {σ κ t : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..t,
        TauCeti.Probability.weibullPDFReal σ κ u /
          survivalFun (TauCeti.Probability.weibullMeasure σ κ) u = (t / κ) ^ σ := by
  simp_rw [survivalFun_def]
  exact TauCeti.Probability.integral_weibullPDFReal_div_one_sub_cdf hσ hκ ht

end TruncatedWeibullMeasureProps

/-! ### Boundary differentiation, jump guard, and Weibull boundary curvature -/

section BoundaryDerivativeAndRemark2

/-- Smooth derivative of `truncatedWeibullCorePDF σ κ τ₀` on `(0, ∞)`. -/
theorem hasDerivAt_truncatedWeibullCorePDF {σ κ τ₀ t : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) (ht : 0 < t) :
    HasDerivAt (truncatedWeibullCorePDF σ κ τ₀)
      (truncatedWeibullCorePDF σ κ τ₀ t * ((σ - 1 - σ * (t / κ) ^ σ) / t)) t := by
  have hc : 0 < 1 - Real.exp (-(τ₀ / κ) ^ σ) := one_sub_exp_trunc_pos hκ hτ₀
  have htk : t / κ ≠ 0 := (div_pos ht hκ).ne'
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / κ) (1 / κ) t := by
    simpa using (hasDerivAt_id t).div_const κ
  have h1 := ((hdiv.rpow_const (p := σ - 1) (Or.inl htk)).const_mul (σ / κ)).mul
    ((hdiv.rpow_const (p := σ) (Or.inl htk)).neg.exp)
  have heq : truncatedWeibullCorePDF σ κ τ₀ =ᶠ[𝓝 t] fun x : ℝ ↦
      ((σ / κ) * (x / κ) ^ (σ - 1) * Real.exp (-(x / κ) ^ σ)) /
        (1 - Real.exp (-(τ₀ / κ) ^ σ)) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact truncatedWeibullCorePDF_of_pos hσ hκ hx
  refine ((h1.div_const (1 - Real.exp (-(τ₀ / κ) ^ σ))).congr_of_eventuallyEq heq).congr_deriv ?_
  have hp1 : (t / κ) ^ (σ - 1 - 1) = (t / κ) ^ (σ - 1) / (t / κ) := Real.rpow_sub_one htk (σ - 1)
  have hp2 : t * (t / κ) ^ (σ - 1) = κ * (t / κ) ^ σ := by
    have hr : (t / κ) ^ (σ - 1) * (t / κ) = (t / κ) ^ σ := by
      rw [← Real.rpow_add_one htk (σ - 1), sub_add_cancel]
    calc t * (t / κ) ^ (σ - 1) = κ * ((t / κ) ^ (σ - 1) * (t / κ)) := by field_simp [hκ.ne']
      _ = κ * (t / κ) ^ σ := by rw [hr]
  rw [truncatedWeibullCorePDF_of_pos hσ hκ ht, hp1]
  field_simp [hκ.ne', ht.ne', hc.ne']
  rw [show σ * t * (t / κ) ^ (σ - 1) = σ * (t * (t / κ) ^ (σ - 1)) by ring, hp2]
  simp only [Pi.neg_apply]
  ring

/-- One-sided derivative of `truncatedWeibullPDFReal σ κ τ₀` within `Set.Ioc 0 τ₀` at any
`t ∈ Set.Ioc 0 τ₀`, including the upper jump endpoint `t = τ₀`. -/
theorem hasDerivWithinAt_truncatedWeibullPDFReal_Ioc {σ κ τ₀ t : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) (ht : t ∈ Set.Ioc 0 τ₀) :
    HasDerivWithinAt (truncatedWeibullPDFReal σ κ τ₀)
      (truncatedWeibullCorePDF σ κ τ₀ t * ((σ - 1 - σ * (t / κ) ^ σ) / t))
      (Set.Ioc 0 τ₀) t :=
  (hasDerivAt_truncatedWeibullCorePDF hσ hκ hτ₀ ht.1).hasDerivWithinAt.congr
    (fun _ hx ↦ truncatedWeibullPDFReal_of_mem hx) (truncatedWeibullPDFReal_of_mem ht)

/-- Exact value of `derivWithin` of `truncatedWeibullPDFReal` on `Set.Ioc 0 τ₀` at `t = τ₀`. -/
theorem derivWithin_truncatedWeibullPDFReal_Ioc_right {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) :
    derivWithin (truncatedWeibullPDFReal σ κ τ₀) (Set.Ioc 0 τ₀) τ₀ =
      truncatedWeibullCorePDF σ κ τ₀ τ₀ * ((σ - 1 - σ * (τ₀ / κ) ^ σ) / τ₀) :=
  (hasDerivWithinAt_truncatedWeibullPDFReal_Ioc hσ hκ hτ₀ ⟨hτ₀, le_rfl⟩).derivWithin
    (uniqueDiffOn_Ioc 0 τ₀ τ₀ ⟨hτ₀, le_rfl⟩)

/-- **Endpoint discontinuity guard.** Because `truncatedWeibullPDFReal` drops to `0` on
`(τ₀, ∞)`, it is discontinuous at `t = τ₀`. -/
theorem not_continuousAt_truncatedWeibullPDFReal_right {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) : ¬ ContinuousAt (truncatedWeibullPDFReal σ κ τ₀) τ₀ := by
  intro hcont
  have hlim : Tendsto (truncatedWeibullPDFReal σ κ τ₀) (𝓝[>] τ₀) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : τ₀ < x)
    exact (truncatedWeibullPDFReal_of_notMem (fun hmem ↦ hx.not_ge hmem.2)).symm
  have hval := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hpos := (truncatedWeibullPDFReal_pos_iff hσ hκ hτ₀).mpr ⟨hτ₀, le_rfl⟩
  linarith

/-- **Totalized-value guard at `t = τ₀`.** Because `truncatedWeibullPDFReal` is discontinuous at
`τ₀`, its unguarded `deriv` evaluates to `0` (`deriv_zero_of_not_differentiableAt`); callers
must use `derivWithin ... (Set.Ioc 0 τ₀) τ₀` or `deriv (truncatedWeibullCorePDF σ κ τ₀) τ₀`. -/
theorem deriv_truncatedWeibullPDFReal_right_eq_zero {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) : deriv (truncatedWeibullPDFReal σ κ τ₀) τ₀ = 0 :=
  deriv_zero_of_not_differentiableAt fun hd ↦
    not_continuousAt_truncatedWeibullPDFReal_right hσ hκ hτ₀ hd.continuousAt

/-- Exact algebraic form of `τ₀ ^ 2 * f₀'(τ₀) + τ₀ * f₀(τ₀)` for `truncatedWeibullCorePDF`. -/
theorem truncatedWeibullCorePDF_boundary_eq {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) :
    τ₀ ^ 2 * deriv (truncatedWeibullCorePDF σ κ τ₀) τ₀ + τ₀ * truncatedWeibullCorePDF σ κ τ₀ τ₀ =
      σ * τ₀ * truncatedWeibullCorePDF σ κ τ₀ τ₀ * (1 - (τ₀ / κ) ^ σ) := by
  rw [(hasDerivAt_truncatedWeibullCorePDF hσ hκ hτ₀ hτ₀).deriv]; field_simp [hτ₀.ne']; ring

/-- Boundary curvature inequality for `truncatedWeibullCorePDF`: `≤ 0` when `κ ≤ τ₀`. -/
theorem truncatedWeibullCorePDF_boundary_nonpos {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) (hle : κ ≤ τ₀) :
    τ₀ ^ 2 * deriv (truncatedWeibullCorePDF σ κ τ₀) τ₀ +
      τ₀ * truncatedWeibullCorePDF σ κ τ₀ τ₀ ≤ 0 := by
  rw [truncatedWeibullCorePDF_boundary_eq hσ hκ hτ₀]
  have h1 : 1 ≤ (τ₀ / κ) ^ σ := Real.one_le_rpow ((one_le_div hκ).mpr hle) hσ.le
  have hcore := truncatedWeibullCorePDF_nonneg (σ := σ) hκ hτ₀ (t := τ₀)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h1)

/-- Strict boundary curvature inequality for `truncatedWeibullCorePDF`: `< 0` when `κ < τ₀`. -/
theorem truncatedWeibullCorePDF_boundary_neg {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hlt : κ < τ₀) :
    τ₀ ^ 2 * deriv (truncatedWeibullCorePDF σ κ τ₀) τ₀ +
      τ₀ * truncatedWeibullCorePDF σ κ τ₀ τ₀ < 0 := by
  have hτ₀ : 0 < τ₀ := hκ.trans hlt
  rw [truncatedWeibullCorePDF_boundary_eq hσ hκ hτ₀]
  have h1 : 1 < (τ₀ / κ) ^ σ := Real.one_lt_rpow ((one_lt_div hκ).mpr hlt) hσ
  have hcore := (truncatedWeibullCorePDF_pos_iff hσ hκ hτ₀).mpr hτ₀
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h1)

/-- Sharpness witness: when `τ₀ < κ`, the boundary expression is strictly positive. -/
theorem truncatedWeibullCorePDF_boundary_pos {σ κ τ₀ : ℝ} (hσ : 0 < σ) (hτ₀ : 0 < τ₀)
    (hlt : τ₀ < κ) :
    0 < τ₀ ^ 2 * deriv (truncatedWeibullCorePDF σ κ τ₀) τ₀ +
      τ₀ * truncatedWeibullCorePDF σ κ τ₀ τ₀ := by
  have hκ : 0 < κ := hτ₀.trans hlt
  rw [truncatedWeibullCorePDF_boundary_eq hσ hκ hτ₀]
  have h1 : (τ₀ / κ) ^ σ < 1 :=
    Real.rpow_lt_one (div_nonneg hτ₀.le hκ.le) ((div_lt_one hκ).mpr hlt) hσ
  have hcore := (truncatedWeibullCorePDF_pos_iff hσ hκ hτ₀).mpr hτ₀
  exact mul_pos (by positivity) (sub_pos.mpr h1)

/-- One-sided `derivWithin` formulation of the boundary curvature inequality when `κ ≤ τ₀`. -/
theorem derivWithin_truncatedWeibullPDFReal_boundary_nonpos {σ κ τ₀ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (hτ₀ : 0 < τ₀) (hle : κ ≤ τ₀) :
    τ₀ ^ 2 * derivWithin (truncatedWeibullPDFReal σ κ τ₀) (Set.Ioc 0 τ₀) τ₀ +
      τ₀ * truncatedWeibullPDFReal σ κ τ₀ τ₀ ≤ 0 := by
  rw [derivWithin_truncatedWeibullPDFReal_Ioc_right hσ hκ hτ₀,
    truncatedWeibullPDFReal_of_mem ⟨hτ₀, le_rfl⟩,
    ← (hasDerivAt_truncatedWeibullCorePDF hσ hκ hτ₀ hτ₀).deriv]
  exact truncatedWeibullCorePDF_boundary_nonpos hσ hκ hτ₀ hle

/-- Strict one-sided `derivWithin` formulation of the boundary curvature inequality when `κ < τ₀`.
-/
theorem derivWithin_truncatedWeibullPDFReal_boundary_neg {σ κ τ₀ : ℝ} (hσ : 0 < σ)
    (hκ : 0 < κ) (hlt : κ < τ₀) :
    τ₀ ^ 2 * derivWithin (truncatedWeibullPDFReal σ κ τ₀) (Set.Ioc 0 τ₀) τ₀ +
      τ₀ * truncatedWeibullPDFReal σ κ τ₀ τ₀ < 0 := by
  have hτ₀ : 0 < τ₀ := hκ.trans hlt
  rw [derivWithin_truncatedWeibullPDFReal_Ioc_right hσ hκ hτ₀,
    truncatedWeibullPDFReal_of_mem ⟨hτ₀, le_rfl⟩,
    ← (hasDerivAt_truncatedWeibullCorePDF hσ hκ hτ₀ hτ₀).deriv]
  exact truncatedWeibullCorePDF_boundary_neg hσ hκ hlt

end BoundaryDerivativeAndRemark2

/-! ### Scale-ratio identity, compact Lipschitz bound, and unrestricted counterexamples -/

section ScaleRatioAndErrata

/-- Exact scale-ratio identity for `truncatedWeibullCorePDF` at positive `t` and `θ`. -/
theorem truncatedWeibullCorePDF_scale_ratio {σ κ τ₀ t θ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) (ht : 0 < t) (hθ : 0 < θ) :
    truncatedWeibullCorePDF σ κ τ₀ (θ * t) / truncatedWeibullCorePDF σ κ τ₀ t =
      θ ^ (σ - 1) * Real.exp ((t / κ) ^ σ * (1 - θ ^ σ)) := by
  have hc := one_sub_exp_trunc_pos (σ := σ) hκ hτ₀
  rw [truncatedWeibullCorePDF_of_pos hσ hκ (mul_pos hθ ht),
    truncatedWeibullCorePDF_of_pos hσ hκ ht,
    show (θ * t / κ) ^ (σ - 1) = θ ^ (σ - 1) * (t / κ) ^ (σ - 1) by
      rw [mul_div_assoc, Real.mul_rpow hθ.le (div_nonneg ht.le hκ.le)],
    show (θ * t / κ) ^ σ = θ ^ σ * (t / κ) ^ σ by
      rw [mul_div_assoc, Real.mul_rpow hθ.le (div_nonneg ht.le hκ.le)]]
  have hpos1 : (σ / κ) * (t / κ) ^ (σ - 1) ≠ 0 := by positivity
  calc
    (σ / κ * (θ ^ (σ - 1) * (t / κ) ^ (σ - 1)) * Real.exp (-(θ ^ σ * (t / κ) ^ σ))) /
          (1 - Real.exp (-(τ₀ / κ) ^ σ)) /
        (σ / κ * (t / κ) ^ (σ - 1) * Real.exp (-(t / κ) ^ σ) / (1 - Real.exp (-(τ₀ / κ) ^ σ)))
        = θ ^ (σ - 1) * (Real.exp (-(θ ^ σ * (t / κ) ^ σ)) / Real.exp (-(t / κ) ^ σ)) := by
      field_simp [hc.ne', hpos1]
    _ = θ ^ (σ - 1) * Real.exp ((t / κ) ^ σ * (1 - θ ^ σ)) := by
      rw [← Real.exp_sub]; congr 2; ring

/-- Exact scale-ratio identity for `truncatedWeibullPDFReal` when `t` and `θ * t` lie in `(0, τ₀]`.
-/
theorem truncatedWeibullPDFReal_scale_ratio {σ κ τ₀ t θ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ)
    (hτ₀ : 0 < τ₀) (ht : t ∈ Set.Ioc 0 τ₀) (hθ : 0 < θ) (hθt : θ * t ≤ τ₀) :
    truncatedWeibullPDFReal σ κ τ₀ (θ * t) / truncatedWeibullPDFReal σ κ τ₀ t =
      θ ^ (σ - 1) * Real.exp ((t / κ) ^ σ * (1 - θ ^ σ)) := by
  rw [truncatedWeibullPDFReal_of_mem ⟨mul_pos hθ ht.1, hθt⟩, truncatedWeibullPDFReal_of_mem ht]
  exact truncatedWeibullCorePDF_scale_ratio hσ hκ hτ₀ ht.1 hθ

private lemma hasDerivAt_scaleRatioFn {σ c ξ : ℝ} (hξ : 0 < ξ) :
    HasDerivAt (fun s : ℝ ↦ s ^ (σ - 1) * Real.exp (c * (1 - s ^ σ)))
      (ξ ^ (σ - 2) * Real.exp (c * (1 - ξ ^ σ)) * (σ - 1 - c * σ * ξ ^ σ)) ξ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (σ - 1)) ((σ - 1) * ξ ^ (σ - 1 - 1)) ξ := by
    simpa using (hasDerivAt_id ξ).rpow_const (p := σ - 1) (Or.inl hξ.ne')
  have h2 := (((hasDerivAt_id ξ).rpow_const (p := σ) (Or.inl hξ.ne')).const_sub 1).const_mul c
  refine (h1.mul h2.exp).congr_deriv ?_
  have hp1 : ξ ^ (σ - 1 - 1) = ξ ^ (σ - 2) := by ring_nf
  have hp2 : ξ ^ (σ - 1) * ξ ^ (σ - 1) = ξ ^ (σ - 2) * ξ ^ σ := by
    rw [← Real.rpow_add hξ, ← Real.rpow_add hξ]; congr 1; ring
  rw [hp1]; dsimp only [id]
  calc (σ - 1) * ξ ^ (σ - 2) * Real.exp (c * (1 - ξ ^ σ)) +
        ξ ^ (σ - 1) * (Real.exp (c * (1 - ξ ^ σ)) * (c * -(1 * σ * ξ ^ (σ - 1))))
        = ξ ^ (σ - 2) * Real.exp (c * (1 - ξ ^ σ)) * (σ - 1) -
            (ξ ^ (σ - 1) * ξ ^ (σ - 1)) * Real.exp (c * (1 - ξ ^ σ)) * (c * σ) := by ring
    _ = ξ ^ (σ - 2) * Real.exp (c * (1 - ξ ^ σ)) * (σ - 1 - c * σ * ξ ^ σ) := by rw [hp2]; ring

/-- Uniform scale-ratio Lipschitz bound for `truncatedWeibullCorePDF` on `t ∈ (0, τ₀]` and any
compact positive scale interval `θ ∈ [θ_min, θ_max]` (`0 < θ_min`). -/
theorem exists_truncatedWeibullCorePDF_scale_ratio_lipschitz {σ κ τ₀ θ_min θ_max : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hτ₀ : 0 < τ₀) (hθ_min : 0 < θ_min) :
    ∃ C₀ > 0, ∀ t ∈ Set.Ioc 0 τ₀, ∀ θ ∈ Set.Icc θ_min θ_max,
      |truncatedWeibullCorePDF σ κ τ₀ (θ * t) / truncatedWeibullCorePDF σ κ τ₀ t - 1| ≤
        C₀ * |1 - θ| := by
  let a : ℝ := min θ_min 1
  let b : ℝ := max θ_max 1
  have ha : 0 < a := lt_min hθ_min one_pos
  let c₀ : ℝ := (τ₀ / κ) ^ σ
  have hc₀ : 0 ≤ c₀ := Real.rpow_nonneg (div_nonneg hτ₀.le hκ.le) σ
  let M : ℝ :=
    max (a ^ (σ - 2)) (b ^ (σ - 2)) * Real.exp c₀ * (|σ - 1| + c₀ * σ * max (b ^ σ) 1)
  have hM : 0 ≤ M := by positivity
  refine ⟨M + 1, by positivity, fun t ht θ hθ ↦ ?_⟩
  rw [truncatedWeibullCorePDF_scale_ratio hσ hκ hτ₀ ht.1 (hθ_min.trans_le hθ.1)]
  let c : ℝ := (t / κ) ^ σ
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg (div_nonneg ht.1.le hκ.le) σ
  have hc_le : c ≤ c₀ :=
    Real.rpow_le_rpow (div_nonneg ht.1.le hκ.le) (div_le_div_of_nonneg_right ht.2 hκ.le) hσ.le
  let Φ : ℝ → ℝ := fun s ↦ s ^ (σ - 1) * Real.exp (c * (1 - s ^ σ))
  have hΦ1 : Φ 1 = 1 := by simp [Φ]
  have hmem_θ : θ ∈ Set.Icc a b :=
    ⟨(min_le_left θ_min 1).trans hθ.1, hθ.2.trans (le_max_left θ_max 1)⟩
  have hmem_1 : (1 : ℝ) ∈ Set.Icc a b := ⟨min_le_right θ_min 1, le_max_right θ_max 1⟩
  have hbound : ∀ ξ ∈ Set.Icc a b,
      ‖ξ ^ (σ - 2) * Real.exp (c * (1 - ξ ^ σ)) * (σ - 1 - c * σ * ξ ^ σ)‖ ≤ M := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := ha.trans_le hξ.1
    have hpow2 : ξ ^ (σ - 2) ≤ max (a ^ (σ - 2)) (b ^ (σ - 2)) := by
      rcases le_total 0 (σ - 2) with h2 | h2
      · exact (Real.rpow_le_rpow hξ_pos.le hξ.2 h2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos ha hξ.1 h2).trans (le_max_left _ _)
    have hexp_le : Real.exp (c * (1 - ξ ^ σ)) ≤ Real.exp c₀ := Real.exp_le_exp.mpr
      ((mul_le_of_le_one_right hc_nonneg (sub_le_self 1 (Real.rpow_nonneg hξ_pos.le σ))).trans
        hc_le)
    have hξσ : ξ ^ σ ≤ max (b ^ σ) 1 :=
      (Real.rpow_le_rpow hξ_pos.le hξ.2 hσ.le).trans (le_max_left _ _)
    have hlin : |σ - 1 - c * σ * ξ ^ σ| ≤ |σ - 1| + c₀ * σ * max (b ^ σ) 1 := by
      calc |σ - 1 - c * σ * ξ ^ σ| ≤ |σ - 1| + |c * σ * ξ ^ σ| := abs_sub _ _
        _ = |σ - 1| + c * σ * ξ ^ σ := by rw [abs_of_nonneg (by positivity : 0 ≤ c * σ * ξ ^ σ)]
        _ ≤ |σ - 1| + c₀ * σ * max (b ^ σ) 1 := by gcongr
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hξ_pos.le _),
      abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (mul_le_mul hpow2 hexp_le (Real.exp_pos _).le (by positivity))
      hlin (abs_nonneg _) (by positivity)
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Φ) (f' := fun ξ ↦ ξ ^ (σ - 2) * Real.exp (c * (1 - ξ ^ σ)) * (σ - 1 - c * σ * ξ ^ σ))
    (fun ξ (hξ : ξ ∈ Set.Icc a b) ↦ (hasDerivAt_scaleRatioFn (ha.trans_le hξ.1)).hasDerivWithinAt)
    hbound hmem_1 hmem_θ
  rw [hΦ1, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm θ 1] at hmv
  exact hmv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _))

/-- Uniform scale-ratio Lipschitz bound for `truncatedWeibullPDFReal` on `t ∈ (0, τ₀]` and
`θ ∈ [θ_min, θ_max]` (`0 < θ_min`) whenever `θ * t ≤ τ₀`. -/
theorem exists_truncatedWeibullPDFReal_scale_ratio_lipschitz {σ κ τ₀ θ_min θ_max : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hτ₀ : 0 < τ₀) (hθ_min : 0 < θ_min) :
    ∃ C₀ > 0, ∀ t ∈ Set.Ioc 0 τ₀, ∀ θ ∈ Set.Icc θ_min θ_max, θ * t ≤ τ₀ →
      |truncatedWeibullPDFReal σ κ τ₀ (θ * t) / truncatedWeibullPDFReal σ κ τ₀ t - 1| ≤
        C₀ * |1 - θ| := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_truncatedWeibullCorePDF_scale_ratio_lipschitz hσ hκ hτ₀ hθ_min (θ_max := θ_max)
  refine ⟨C₀, hC₀, fun t ht θ hθ hθt ↦ ?_⟩
  rw [truncatedWeibullPDFReal_of_mem ⟨mul_pos (hθ_min.trans_le hθ.1) ht.1, hθt⟩,
    truncatedWeibullPDFReal_of_mem ht]
  exact hbound t ht θ hθ

private lemma exp_neg_one_gt_third : (1 / 3 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

private lemma sigma3_counterexample_contradiction (C₀ : ℝ)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ θ : ℝ, 0 < θ → θ * t ≤ 1 →
      |truncatedWeibullCorePDF 3 1 1 (θ * t) / truncatedWeibullCorePDF 3 1 1 t - 1| ≤
        C₀ * |1 - θ|) : False := by
  let M : ℝ := max C₀ 0
  let θ : ℝ := 3 * M + 6
  have hM : 0 ≤ M := le_max_right C₀ 0
  have hCM : C₀ ≤ M := le_max_left C₀ 0
  have hθ : 1 < θ := by linarith
  have hθ_pos : 0 < θ := zero_lt_one.trans hθ
  let t : ℝ := θ⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hθ_pos
  have hspec := h t ⟨ht_pos, inv_le_one_of_one_le₀ hθ.le⟩ θ hθ_pos (mul_inv_cancel₀ hθ_pos.ne').le
  rw [truncatedWeibullCorePDF_scale_ratio (by norm_num) one_pos one_pos ht_pos hθ_pos,
    show (3 : ℝ) - 1 = 2 by norm_num] at hspec
  have hexp : (1 / 3 : ℝ) < Real.exp ((t / 1) ^ (3 : ℝ) * (1 - θ ^ (3 : ℝ))) := by
    refine exp_neg_one_gt_third.trans_le (Real.exp_le_exp.mpr ?_)
    have hpow : (t / 1) ^ (3 : ℝ) = θ ^ (-3 : ℝ) := by
      simp only [div_one, t]; rw [Real.inv_rpow hθ_pos.le, Real.rpow_neg hθ_pos.le]
    have hprod : θ ^ (-3 : ℝ) * (1 - θ ^ (3 : ℝ)) = θ ^ (-3 : ℝ) - 1 := by
      rw [mul_sub, mul_one, ← Real.rpow_add hθ_pos]; norm_num
    rw [hpow, hprod]; linarith [Real.rpow_pos_of_pos hθ_pos (-3)]
  have hθsq : θ ^ (2 : ℝ) = θ ^ (2 : ℕ) := by norm_cast
  have hratio : θ ^ (2 : ℕ) / 3 <
      θ ^ (2 : ℝ) * Real.exp ((t / 1) ^ (3 : ℝ) * (1 - θ ^ (3 : ℝ))) := by
    rw [← hθsq]; linarith [mul_lt_mul_of_pos_left hexp (Real.rpow_pos_of_pos hθ_pos 2)]
  have hrhs : C₀ * |1 - θ| ≤ M * θ := by
    rw [abs_of_neg (sub_neg.mpr hθ), neg_sub]
    exact (mul_le_mul_of_nonneg_right hCM (sub_pos.mpr hθ).le).trans
      (mul_le_mul_of_nonneg_left (by linarith) hM)
  have hgap : M * θ < θ ^ (2 : ℕ) / 3 - 1 := by dsimp only [θ]; nlinarith [hM]
  have h1 : 1 < θ ^ (2 : ℝ) * Real.exp ((t / 1) ^ (3 : ℝ) * (1 - θ ^ (3 : ℝ))) :=
    (by dsimp only [θ]; nlinarith [hM] : (1 : ℝ) < θ ^ (2 : ℕ) / 3).trans hratio
  rw [abs_of_pos (sub_pos.mpr h1)] at hspec
  linarith

/-- **Condition 0 counterexample (unrestricted `θ > 0` on `t ∈ (0, 1]`).** For `σ = 3, κ = 1,
τ₀ = 1`, no constant `C₀` satisfies `|f(θ * t) / f(t) - 1| ≤ C₀ * |1 - θ|` uniformly over
`t ∈ (0, 1]` and `θ > 0`, even restricting to `θ * t ∈ (0, 1]`. -/
theorem not_exists_truncatedWeibull_scale_ratio_lipschitz_unrestricted_scale :
    ¬ ∃ C₀ : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ θ : ℝ, 0 < θ →
      |truncatedWeibullPDFReal 3 1 1 (θ * t) / truncatedWeibullPDFReal 3 1 1 t - 1| ≤
        C₀ * |1 - θ| := by
  rintro ⟨C₀, hC₀⟩
  refine sigma3_counterexample_contradiction C₀ fun t ht θ hθ hθt ↦ ?_
  simpa only [truncatedWeibullPDFReal_of_mem ⟨mul_pos hθ ht.1, hθt⟩,
    truncatedWeibullPDFReal_of_mem ht] using hC₀ t ht θ hθ

/-- Unrestricted-scale counterexample (`σ = 3, κ = 1, τ₀ = 1`) for `truncatedWeibullCorePDF`. -/
theorem not_exists_truncatedWeibullCorePDF_scale_ratio_lipschitz_unrestricted_scale :
    ¬ ∃ C₀ : ℝ, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ θ : ℝ, 0 < θ →
      |truncatedWeibullCorePDF 3 1 1 (θ * t) / truncatedWeibullCorePDF 3 1 1 t - 1| ≤
        C₀ * |1 - θ| := by
  rintro ⟨C₀, hC₀⟩
  exact sigma3_counterexample_contradiction C₀ fun t ht θ hθ _ ↦ hC₀ t ht θ hθ

/-- **Condition 0 counterexample (unrestricted `t > 0`, `θ > 0`).** For `σ = 2, κ = 1, τ₀ = 1`,
taking `θ = 1 / 2` and `t → ∞` drives `f(θ * t) / f(t) = (1 / 2) * exp ((3 / 4) * t ^ 2) → ∞`
while `|1 - θ| = 1 / 2` remains bounded. -/
theorem not_exists_truncatedWeibullCorePDF_scale_ratio_lipschitz_unrestricted_time :
    ¬ ∃ C₀ : ℝ, ∀ t : ℝ, 0 < t → ∀ θ : ℝ, 0 < θ →
      |truncatedWeibullCorePDF 2 1 1 (θ * t) / truncatedWeibullCorePDF 2 1 1 t - 1| ≤
        C₀ * |1 - θ| := by
  rintro ⟨C₀, hC₀⟩
  let M : ℝ := max C₀ 0
  let t : ℝ := M + 2
  have hM : 0 ≤ M := le_max_right C₀ 0
  have hCM : C₀ ≤ M := le_max_left C₀ 0
  have ht_pos : 0 < t := by linarith
  have hspec := hC₀ t ht_pos (1 / 2) (by norm_num)
  rw [truncatedWeibullCorePDF_scale_ratio (by norm_num) one_pos one_pos ht_pos (by norm_num),
    show (1 / 2 : ℝ) ^ ((2 : ℝ) - 1) = 1 / 2 by norm_num] at hspec
  have hexp_ge : 1 + (3 / 4 : ℝ) * t ^ 2 ≤
      Real.exp ((t / 1) ^ (2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (2 : ℝ))) := by
    rw [show (t / 1) ^ (2 : ℝ) = t ^ 2 by simp only [div_one]; norm_cast,
      show (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 by norm_num]
    calc 1 + (3 / 4 : ℝ) * t ^ 2 = t ^ 2 * (1 - 1 / 4) + 1 := by ring
      _ ≤ Real.exp (t ^ 2 * (1 - 1 / 4)) := Real.add_one_le_exp _
  have hgt : M / 2 < (3 / 8 : ℝ) * t ^ 2 - 1 / 2 := by dsimp only [t]; nlinarith [hM]
  have h1 : 0 < (1 / 2 : ℝ) * Real.exp ((t / 1) ^ (2 : ℝ) * (1 - (1 / 2 : ℝ) ^ (2 : ℝ))) - 1 := by
    have : 0 ≤ M / 2 := by positivity
    linarith
  rw [abs_of_pos h1] at hspec
  have hrhs : C₀ * |(1 : ℝ) - 1 / 2| ≤ M / 2 := by
    rw [show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num]; linarith
  linarith

end ScaleRatioAndErrata

end ProbabilityTheory
