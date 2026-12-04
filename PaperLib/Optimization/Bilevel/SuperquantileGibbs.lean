module

public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Superquantile Risk Functionals and Temperature-Parametrized Gibbs Measures

This module develops the Rockafellar–Uryasev variational superquantile (conditional value-at-risk)
functional parametrized by the upper-tail level $\delta \in (0, 1)$, its samplewise excess-loss
subgradient structure, and its composition with temperature-parametrized Gibbs measures
\[
  \frac{\mathrm{d}\pi_{\lambda, g}}{\mathrm{d}\nu}(x)
  = \frac{\exp(-\lambda^{-1} g(x))}{\int \exp(-\lambda^{-1} g(y))\,\mathrm{d}\nu(y)}.
\]

## Main definitions

- `Optimization.Bilevel.superquantileObj`: the Rockafellar–Uryasev objective
  $\beta \mapsto \beta + \delta^{-1} \int \max(h(x) - \beta, 0)\,\mathrm{d}\mu(x)$.
- `Optimization.Bilevel.superquantile`: the upper-tail superquantile
  $\inf_{\beta \in \mathbb{R}} (\beta + \delta^{-1} \int \max(h(x) - \beta, 0)\,\mathrm{d}\mu(x))$.
- `Optimization.Bilevel.sampleSuperquantileObj` and
  `Optimization.Bilevel.sampleSuperquantileSubgrad`: samplewise excess-loss functional and its
  canonical subgradient in $\beta$.
- `Optimization.Bilevel.tempGibbsMeasure`: temperature-parametrized Gibbs measure
  $\pi_{\lambda, g}$ with Radon–Nikodym density proportional to $\exp(-\lambda^{-1} g)$
  (built on `MeasureTheory.gibbsMeasure`).
- `Optimization.Bilevel.superquantileGibbsObj` and `Optimization.Bilevel.superquantileGibbs`:
  superquantile objective and superquantile value under the temperature-parametrized Gibbs measure.

## Main results

- `Optimization.Bilevel.superquantileObj_eq_rockafellarUryasevObj` and
  `Optimization.Bilevel.superquantile_eq_rvExpectedShortfall`: exact equivalence with
  `ProbabilityTheory.rockafellarUryasevObj` and `ProbabilityTheory.rvExpectedShortfall` at
  confidence level $1 - \delta$.
- `Optimization.Bilevel.convexOn_superquantileObj` and
  `Optimization.Bilevel.abs_superquantileObj_sub_le`: global convexity and
  $(1 + \delta^{-1})$-Lipschitz regularity in the auxiliary threshold $\beta$.
- `Optimization.Bilevel.sampleSuperquantileObj_ge_add_subgrad` and
  `Optimization.Bilevel.abs_sampleSuperquantileSubgrad_le`: subgradient inequality and uniform
  subgradient bound for the samplewise excess-loss functional.
- `Optimization.Bilevel.exists_twoPoint_superquantileGibbs`: explicit non-degenerate witness on
  `Bool` evaluating the superquantile-Gibbs functional in closed form.
-/

open MeasureTheory

namespace Optimization.Bilevel

public section

/-! ### Superquantile variational objective -/

/-- The Rockafellar–Uryasev variational objective for the upper-tail `δ`-superquantile of `h`
under `μ`, given by `β ↦ β + δ⁻¹ * ∫ x, max (h x - β) 0 ∂μ`. -/
noncomputable def superquantileObj {X : Type*} [MeasurableSpace X] (μ : Measure X) (δ : ℝ)
    (h : X → ℝ) (β : ℝ) : ℝ :=
  β + δ⁻¹ * ∫ x, max (h x - β) 0 ∂μ

/-- Definitional unfolding of `superquantileObj`. -/
theorem superquantileObj_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (δ : ℝ)
    (h : X → ℝ) :
    superquantileObj μ δ h = fun β ↦ β + δ⁻¹ * ∫ x, max (h x - β) 0 ∂μ := by
  rfl

/-- Pointwise evaluation of `superquantileObj`. -/
@[simp]
theorem superquantileObj_apply {X : Type*} [MeasurableSpace X] (μ : Measure X) (δ : ℝ)
    (h : X → ℝ) (β : ℝ) :
    superquantileObj μ δ h β = β + δ⁻¹ * ∫ x, max (h x - β) 0 ∂μ := by
  rfl

private lemma integrable_max_sub_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {h : X → ℝ} (hh : Integrable h μ) (β : ℝ) :
    Integrable (fun x ↦ max (h x - β) 0) μ :=
  (hh.sub (integrable_const β)).sup (integrable_const 0)

private lemma isProbabilityMeasure_map_of_aemeasurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ} (hh : AEMeasurable h μ) :
    IsProbabilityMeasure (μ.map h) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hh MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- The superquantile objective coincides with `ProbabilityTheory.rockafellarUryasevObj` of the
pushforward distribution `μ.map h` at confidence level `1 - δ`. -/
theorem superquantileObj_eq_rockafellarUryasevObj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {δ : ℝ} {h : X → ℝ} (hh : Integrable h μ) (β : ℝ) :
    superquantileObj μ δ h β = ProbabilityTheory.rockafellarUryasevObj (μ.map h) (1 - δ) β := by
  rw [superquantileObj_apply, ProbabilityTheory.rockafellarUryasevObj_apply, sub_sub_cancel]
  congr 2
  have hcont : Continuous (fun y : ℝ ↦ max (y - β) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  exact (integral_map hh.aemeasurable hcont.aestronglyMeasurable).symm

/-- For every `δ > 0` and integrable `h` on a finite measure space, `superquantileObj μ δ h` is
convex on `ℝ`. -/
theorem convexOn_superquantileObj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {δ : ℝ} (hδ : 0 < δ) {h : X → ℝ} (hh : Integrable h μ) :
    ConvexOn ℝ Set.univ (superquantileObj μ δ h) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, superquantileObj_apply]
  have hint₁ : Integrable (fun x ↦ max (h x - β₁) 0) μ := integrable_max_sub_zero hh β₁
  have hint₂ : Integrable (fun x ↦ max (h x - β₂) 0) μ := integrable_max_sub_zero hh β₂
  have hint_comb : Integrable (fun x ↦ max (h x - (a * β₁ + b * β₂)) 0) μ :=
    integrable_max_sub_zero hh (a * β₁ + b * β₂)
  have hpt : ∀ x,
      max (h x - (a * β₁ + b * β₂)) 0 ≤ a * max (h x - β₁) 0 + b * max (h x - β₂) 0 := by
    intro x
    apply max_le
    · have hlin : h x - (a * β₁ + b * β₂) = a * (h x - β₁) + b * (h x - β₂) := by
        have hx : h x = (a + b) * h x := by rw [hab, one_mul]
        linarith
      rw [hlin]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  have hint_le :
      ∫ x, max (h x - (a * β₁ + b * β₂)) 0 ∂μ ≤
        a * ∫ x, max (h x - β₁) 0 ∂μ + b * ∫ x, max (h x - β₂) 0 ∂μ := by
    calc
      ∫ x, max (h x - (a * β₁ + b * β₂)) 0 ∂μ
          ≤ ∫ x, (a * max (h x - β₁) 0 + b * max (h x - β₂) 0) ∂μ :=
            integral_mono hint_comb ((hint₁.const_mul a).add (hint₂.const_mul b)) hpt
      _ = (∫ x, a * max (h x - β₁) 0 ∂μ) + ∫ x, b * max (h x - β₂) 0 ∂μ :=
            integral_add (hint₁.const_mul a) (hint₂.const_mul b)
      _ = a * ∫ x, max (h x - β₁) 0 ∂μ + b * ∫ x, max (h x - β₂) 0 ∂μ := by
            rw [integral_const_mul, integral_const_mul]
  have hδinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr (le_of_lt hδ)
  have hmul := mul_le_mul_of_nonneg_left hint_le hδinv
  linarith

/-- On a probability space, `superquantileObj μ δ h` is `(1 + δ⁻¹)`-Lipschitz in the threshold
variable `β`. -/
theorem abs_superquantileObj_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) {h : X → ℝ} (hh : Integrable h μ)
    (β₁ β₂ : ℝ) :
    |superquantileObj μ δ h β₁ - superquantileObj μ δ h β₂| ≤ (1 + δ⁻¹) * |β₁ - β₂| := by
  rw [superquantileObj_apply, superquantileObj_apply]
  have hint₁ : Integrable (fun x ↦ max (h x - β₁) 0) μ := integrable_max_sub_zero hh β₁
  have hint₂ : Integrable (fun x ↦ max (h x - β₂) 0) μ := integrable_max_sub_zero hh β₂
  have hdiff :
      (β₁ + δ⁻¹ * ∫ x, max (h x - β₁) 0 ∂μ) - (β₂ + δ⁻¹ * ∫ x, max (h x - β₂) 0 ∂μ) =
        (β₁ - β₂) + δ⁻¹ * ∫ x, (max (h x - β₁) 0 - max (h x - β₂) 0) ∂μ := by
    rw [integral_sub hint₁ hint₂]
    ring
  rw [hdiff]
  have hpt : ∀ x, |max (h x - β₁) 0 - max (h x - β₂) 0| ≤ |β₁ - β₂| := by
    intro x
    rw [abs_sub_le_iff]
    constructor
    · have h1 : h x - β₁ ≤ max (h x - β₂) 0 + |β₁ - β₂| := by
        have hle := le_max_left (h x - β₂) 0
        have habs : β₂ - β₁ ≤ |β₁ - β₂| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith
      have h2 : (0 : ℝ) ≤ max (h x - β₂) 0 + |β₁ - β₂| :=
        add_nonneg (le_max_right _ _) (abs_nonneg _)
      have hmax : max (h x - β₁) 0 ≤ max (h x - β₂) 0 + |β₁ - β₂| := max_le h1 h2
      linarith
    · have h1 : h x - β₂ ≤ max (h x - β₁) 0 + |β₁ - β₂| := by
        have hle := le_max_left (h x - β₁) 0
        have habs : β₁ - β₂ ≤ |β₁ - β₂| := le_abs_self _
        linarith
      have h2 : (0 : ℝ) ≤ max (h x - β₁) 0 + |β₁ - β₂| :=
        add_nonneg (le_max_right _ _) (abs_nonneg _)
      have hmax : max (h x - β₂) 0 ≤ max (h x - β₁) 0 + |β₁ - β₂| := max_le h1 h2
      linarith
  have hint_abs : |∫ x, (max (h x - β₁) 0 - max (h x - β₂) 0) ∂μ| ≤ |β₁ - β₂| := by
    calc
      |∫ x, (max (h x - β₁) 0 - max (h x - β₂) 0) ∂μ|
          ≤ ∫ x, |max (h x - β₁) 0 - max (h x - β₂) 0| ∂μ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, |β₁ - β₂| ∂μ :=
            integral_mono (hint₁.sub hint₂).abs (integrable_const _) hpt
      _ = |β₁ - β₂| := by
            rw [integral_const, probReal_univ, one_smul]
  have hδinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr (le_of_lt hδ)
  calc
    |(β₁ - β₂) + δ⁻¹ * ∫ x, (max (h x - β₁) 0 - max (h x - β₂) 0) ∂μ|
        ≤ |β₁ - β₂| + |δ⁻¹ * ∫ x, (max (h x - β₁) 0 - max (h x - β₂) 0) ∂μ| :=
          abs_add_le _ _
    _ = |β₁ - β₂| + δ⁻¹ * |∫ x, (max (h x - β₁) 0 - max (h x - β₂) 0) ∂μ| := by
          rw [abs_mul, abs_of_nonneg hδinv]
    _ ≤ |β₁ - β₂| + δ⁻¹ * |β₁ - β₂| := by
          linarith [mul_le_mul_of_nonneg_left hint_abs hδinv]
    _ = (1 + δ⁻¹) * |β₁ - β₂| := by ring

/-! ### Superquantile functional and equivalence with expected shortfall -/

/-- The upper-tail `δ`-superquantile (conditional value-at-risk) of `h` under `μ`, defined via
the Rockafellar–Uryasev variational formula. -/
noncomputable def superquantile {X : Type*} [MeasurableSpace X] (μ : Measure X) (δ : ℝ)
    (h : X → ℝ) : ℝ :=
  sInf (Set.range (superquantileObj μ δ h))

/-- Definitional unfolding of `superquantile`. -/
theorem superquantile_def {X : Type*} [MeasurableSpace X] (μ : Measure X) (δ : ℝ) (h : X → ℝ) :
    superquantile μ δ h = sInf (Set.range (superquantileObj μ δ h)) := by
  rfl

private lemma isLeast_range_superquantileObj_aux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {h : X → ℝ}
    (hh : Integrable h μ) :
    IsLeast (Set.range (superquantileObj μ δ h))
      (ProbabilityTheory.rvExpectedShortfall μ (1 - δ) h) := by
  have : IsProbabilityMeasure (μ.map h) := isProbabilityMeasure_map_of_aemeasurable hh.aemeasurable
  have hid : Integrable id (μ.map h) := by
    rw [integrable_map_measure aestronglyMeasurable_id hh.aemeasurable]
    exact hh
  have h1δ : (1 - δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hfun : superquantileObj μ δ h = ProbabilityTheory.rockafellarUryasevObj (μ.map h) (1 - δ) :=
    funext fun β ↦ superquantileObj_eq_rockafellarUryasevObj hh β
  rw [hfun, ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.isLeast_range_rockafellarUryasevObj hid h1δ

/-- For `δ ∈ (0, 1)` and integrable `h` on a probability space, `superquantile μ δ h` equals
`ProbabilityTheory.rvExpectedShortfall μ (1 - δ) h`. -/
theorem superquantile_eq_rvExpectedShortfall {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {h : X → ℝ}
    (hh : Integrable h μ) :
    superquantile μ δ h = ProbabilityTheory.rvExpectedShortfall μ (1 - δ) h := by
  rw [superquantile_def]
  exact (isLeast_range_superquantileObj_aux hδ hh).csInf_eq

/-- The Rockafellar–Uryasev infimum defining `superquantile μ δ h` is attained, making
`superquantile μ δ h` the least element of `Set.range (superquantileObj μ δ h)`. -/
theorem isLeast_range_superquantileObj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {h : X → ℝ}
    (hh : Integrable h μ) :
    IsLeast (Set.range (superquantileObj μ δ h)) (superquantile μ δ h) := by
  rw [superquantile_eq_rvExpectedShortfall hδ hh]
  exact isLeast_range_superquantileObj_aux hδ hh

/-- The Rockafellar–Uryasev objective attains `superquantile μ δ h` at the `(1 - δ)`-quantile
`ProbabilityTheory.rvValueAtRisk μ (1 - δ) h`. -/
theorem superquantileObj_rvValueAtRisk {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {h : X → ℝ}
    (hh : Integrable h μ) :
    superquantileObj μ δ h (ProbabilityTheory.rvValueAtRisk μ (1 - δ) h) =
      superquantile μ δ h := by
  have : IsProbabilityMeasure (μ.map h) := isProbabilityMeasure_map_of_aemeasurable hh.aemeasurable
  have hid : Integrable id (μ.map h) := by
    rw [integrable_map_measure aestronglyMeasurable_id hh.aemeasurable]
    exact hh
  have h1δ : (1 - δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  rw [superquantileObj_eq_rockafellarUryasevObj hh, ProbabilityTheory.rvValueAtRisk_apply,
    superquantile_eq_rvExpectedShortfall hδ hh, ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.rockafellarUryasevObj_valueAtRisk hid h1δ

/-- Every threshold `β` gives a variational upper bound on the superquantile. -/
theorem superquantile_le_superquantileObj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {h : X → ℝ}
    (hh : Integrable h μ) (β : ℝ) :
    superquantile μ δ h ≤ superquantileObj μ δ h β :=
  (isLeast_range_superquantileObj hδ hh).2 ⟨β, rfl⟩

/-- The `(1 - δ)`-value-at-risk never exceeds the upper-tail `δ`-superquantile. -/
theorem rvValueAtRisk_le_superquantile {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {h : X → ℝ}
    (hh : Integrable h μ) :
    ProbabilityTheory.rvValueAtRisk μ (1 - δ) h ≤ superquantile μ δ h := by
  have : IsProbabilityMeasure (μ.map h) := isProbabilityMeasure_map_of_aemeasurable hh.aemeasurable
  have hid : Integrable id (μ.map h) := by
    rw [integrable_map_measure aestronglyMeasurable_id hh.aemeasurable]
    exact hh
  have h1δ : (1 - δ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  rw [superquantile_eq_rvExpectedShortfall hδ hh, ProbabilityTheory.rvValueAtRisk_apply,
    ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.valueAtRisk_le_expectedShortfall hid h1δ

/-- The expectation never exceeds the upper-tail `δ`-superquantile. -/
theorem integral_le_superquantile {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {h : X → ℝ}
    (hh : Integrable h μ) :
    ∫ x, h x ∂μ ≤ superquantile μ δ h := by
  have : IsProbabilityMeasure (μ.map h) := isProbabilityMeasure_map_of_aemeasurable hh.aemeasurable
  have hid : Integrable id (μ.map h) := by
    rw [integrable_map_measure aestronglyMeasurable_id hh.aemeasurable]
    exact hh
  have h1δ : (1 - δ : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hmap : ∫ x, h x ∂μ = ∫ y, y ∂(μ.map h) :=
    (integral_map hh.aemeasurable aestronglyMeasurable_id).symm
  rw [hmap, superquantile_eq_rvExpectedShortfall hδ hh, ProbabilityTheory.rvExpectedShortfall_apply]
  exact ProbabilityTheory.integral_le_expectedShortfall hid h1δ

/-- An almost-everywhere upper bound `h ≤ M` transfers to the superquantile. -/
theorem superquantile_le_of_ae_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {h : X → ℝ}
    (hh : Integrable h μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, h x ≤ M) :
    superquantile μ δ h ≤ M := by
  have hle := superquantile_le_superquantileObj hδ hh M
  have hzero : (fun x ↦ max (h x - M) 0) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [hM] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)
  rw [superquantileObj_apply, integral_congr_ae hzero, integral_zero, mul_zero, add_zero] at hle
  exact hle

/-- The superquantile of a constant function equals that constant. -/
theorem superquantile_const {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ) :
    superquantile μ δ (fun _ ↦ c) = c := by
  apply le_antisymm
  · exact superquantile_le_of_ae_le hδ (integrable_const c)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  · have h := integral_le_superquantile hδ (integrable_const (μ := μ) c)
    rw [integral_const, probReal_univ, one_smul] at h
    exact h

/-! ### Samplewise excess-loss functional and subgradient -/

/-- The samplewise Rockafellar–Uryasev excess-loss functional
`β ↦ β + δ⁻¹ * max (v - β) 0` for a single loss value `v`. -/
noncomputable def sampleSuperquantileObj (δ v β : ℝ) : ℝ :=
  β + δ⁻¹ * max (v - β) 0

/-- Definitional unfolding of `sampleSuperquantileObj`. -/
theorem sampleSuperquantileObj_def (δ v : ℝ) :
    sampleSuperquantileObj δ v = fun β ↦ β + δ⁻¹ * max (v - β) 0 := by
  rfl

/-- Pointwise evaluation of `sampleSuperquantileObj`. -/
@[simp]
theorem sampleSuperquantileObj_apply (δ v β : ℝ) :
    sampleSuperquantileObj δ v β = β + δ⁻¹ * max (v - β) 0 := by
  rfl

/-- A canonical subgradient of `β ↦ sampleSuperquantileObj δ v β` at `β`, equal to `1 - δ⁻¹`
when `β < v` and `1` when `v ≤ β`. -/
noncomputable def sampleSuperquantileSubgrad (δ v β : ℝ) : ℝ :=
  if β < v then 1 - δ⁻¹ else 1

/-- Definitional unfolding of `sampleSuperquantileSubgrad`. -/
theorem sampleSuperquantileSubgrad_def (δ v : ℝ) :
    sampleSuperquantileSubgrad δ v = fun β ↦ if β < v then 1 - δ⁻¹ else 1 := by
  rfl

/-- Pointwise evaluation of `sampleSuperquantileSubgrad`. -/
@[simp]
theorem sampleSuperquantileSubgrad_apply (δ v β : ℝ) :
    sampleSuperquantileSubgrad δ v β = if β < v then 1 - δ⁻¹ else 1 := by
  rfl

/-- Subgradient inequality for the samplewise excess-loss functional when `0 < δ`. -/
theorem sampleSuperquantileObj_ge_add_subgrad {δ v β β' : ℝ} (hδ : 0 < δ) :
    sampleSuperquantileObj δ v β + sampleSuperquantileSubgrad δ v β * (β' - β) ≤
      sampleSuperquantileObj δ v β' := by
  simp only [sampleSuperquantileObj_apply, sampleSuperquantileSubgrad_apply]
  have hδinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr (le_of_lt hδ)
  split_ifs with hlt
  · have hmax : max (v - β) 0 = v - β := max_eq_left (by linarith)
    rw [hmax]
    have hle : δ⁻¹ * (v - β') ≤ δ⁻¹ * max (v - β') 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hδinv
    linarith
  · have hmax : max (v - β) 0 = 0 := max_eq_right (by linarith)
    rw [hmax]
    have hnn : 0 ≤ δ⁻¹ * max (v - β') 0 := mul_nonneg hδinv (le_max_right _ _)
    linarith

/-- Uniform bound on the samplewise superquantile subgradient when `0 < δ`. -/
theorem abs_sampleSuperquantileSubgrad_le {δ v β : ℝ} (hδ : 0 < δ) :
    |sampleSuperquantileSubgrad δ v β| ≤ 1 + δ⁻¹ := by
  rw [sampleSuperquantileSubgrad_apply]
  have hδinv : 0 ≤ δ⁻¹ := inv_nonneg.mpr (le_of_lt hδ)
  split_ifs
  · calc
      |1 - δ⁻¹| ≤ |1| + |δ⁻¹| := abs_sub 1 δ⁻¹
      _ = 1 + δ⁻¹ := by rw [abs_one, abs_of_nonneg hδinv]
  · rw [abs_one]
    linarith

/-- Integrating the samplewise excess-loss functional over a probability measure recovers
`superquantileObj`. -/
theorem integral_sampleSuperquantileObj {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {δ : ℝ} {h : X → ℝ} (hh : Integrable h μ) (β : ℝ) :
    ∫ x, sampleSuperquantileObj δ (h x) β ∂μ = superquantileObj μ δ h β := by
  have hint : Integrable (fun x ↦ max (h x - β) 0) μ := integrable_max_sub_zero hh β
  simp only [sampleSuperquantileObj_apply, superquantileObj_apply]
  rw [integral_add (integrable_const β) (hint.const_mul δ⁻¹), integral_const, probReal_univ,
    one_smul, integral_const_mul]

/-! ### Temperature-parametrized Gibbs measure and superquantile-Gibbs functional -/

/-- The temperature-parametrized Gibbs measure with temperature `lam`, reference measure `ν`,
and energy function `g`, defined as `MeasureTheory.gibbsMeasure ν lam⁻¹ g`. -/
noncomputable def tempGibbsMeasure {X : Type*} [MeasurableSpace X] (ν : Measure X) (lam : ℝ)
    (g : X → ℝ) : Measure X :=
  MeasureTheory.gibbsMeasure ν lam⁻¹ g

/-- Definitional unfolding of `tempGibbsMeasure`. -/
theorem tempGibbsMeasure_def {X : Type*} [MeasurableSpace X] (ν : Measure X) (lam : ℝ)
    (g : X → ℝ) :
    tempGibbsMeasure ν lam g = MeasureTheory.gibbsMeasure ν lam⁻¹ g := by
  rfl

/-- The temperature-parametrized Gibbs measure is a probability measure whenever `ν ≠ 0` and the
Gibbs weight `exp (-(lam⁻¹ * g))` is integrable. -/
theorem isProbabilityMeasure_tempGibbsMeasure {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [NeZero ν] {lam : ℝ} {g : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * g x))) ν) :
    IsProbabilityMeasure (tempGibbsMeasure ν lam g) := by
  rw [tempGibbsMeasure_def]
  exact MeasureTheory.isProbabilityMeasure_gibbsMeasure hZ

/-- Shifting the energy function by a constant leaves the temperature-parametrized Gibbs measure
invariant. -/
theorem tempGibbsMeasure_add_const {X : Type*} [MeasurableSpace X] (ν : Measure X) (lam : ℝ)
    (g : X → ℝ) (c : ℝ) :
    tempGibbsMeasure ν lam (fun x ↦ g x + c) = tempGibbsMeasure ν lam g := by
  rw [tempGibbsMeasure_def, tempGibbsMeasure_def]
  exact MeasureTheory.gibbsMeasure_add_const ν lam⁻¹ g c

/-- Bochner integration with respect to the temperature-parametrized Gibbs measure. -/
theorem integral_tempGibbsMeasure {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ν : Measure X) (lam : ℝ) (g : X → ℝ) (f : X → E) :
    ∫ x, f x ∂tempGibbsMeasure ν lam g =
      ∫ x, (Real.exp (-(lam⁻¹ * g x)) / MeasureTheory.gibbsPartition ν lam⁻¹ g) • f x ∂ν := by
  rw [tempGibbsMeasure_def]
  exact MeasureTheory.integral_gibbsMeasure ν lam⁻¹ g f

/-- The temperature-parametrized Gibbs measure is always absolutely continuous with respect to
the reference measure `ν`. -/
theorem tempGibbsMeasure_absolutelyContinuous {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (lam : ℝ) (g : X → ℝ) :
    tempGibbsMeasure ν lam g ≪ ν := by
  rw [tempGibbsMeasure_def]
  exact MeasureTheory.gibbsMeasure_absolutelyContinuous ν lam⁻¹ g

/-- The reference measure `ν` is absolutely continuous with respect to `tempGibbsMeasure ν lam g`
whenever the Gibbs weight is integrable. -/
theorem absolutelyContinuous_tempGibbsMeasure {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {lam : ℝ} {g : X → ℝ} (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * g x))) ν) :
    ν ≪ tempGibbsMeasure ν lam g := by
  rw [tempGibbsMeasure_def]
  exact MeasureTheory.absolutelyContinuous_gibbsMeasure hZ

/-- The Rockafellar–Uryasev superquantile objective of `f` evaluated under the
temperature-parametrized Gibbs measure `tempGibbsMeasure ν lam g`. -/
noncomputable def superquantileGibbsObj {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (lam δ : ℝ) (f g : X → ℝ) (β : ℝ) : ℝ :=
  superquantileObj (tempGibbsMeasure ν lam g) δ f β

/-- Definitional unfolding of `superquantileGibbsObj`. -/
theorem superquantileGibbsObj_def {X : Type*} [MeasurableSpace X] (ν : Measure X) (lam δ : ℝ)
    (f g : X → ℝ) :
    superquantileGibbsObj ν lam δ f g = superquantileObj (tempGibbsMeasure ν lam g) δ f := by
  rfl

/-- Pointwise evaluation of `superquantileGibbsObj`. -/
@[simp]
theorem superquantileGibbsObj_apply {X : Type*} [MeasurableSpace X] (ν : Measure X) (lam δ : ℝ)
    (f g : X → ℝ) (β : ℝ) :
    superquantileGibbsObj ν lam δ f g β = superquantileObj (tempGibbsMeasure ν lam g) δ f β := by
  rfl

/-- The superquantile-Gibbs variational objective is convex in `β` for `δ > 0`. -/
theorem convexOn_superquantileGibbsObj {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {lam δ : ℝ} (hδ : 0 < δ) {f g : X → ℝ} (hf : Integrable f (tempGibbsMeasure ν lam g)) :
    ConvexOn ℝ Set.univ (superquantileGibbsObj ν lam δ f g) := by
  have : IsFiniteMeasure (tempGibbsMeasure ν lam g) := by
    rw [tempGibbsMeasure_def]
    infer_instance
  rw [superquantileGibbsObj_def]
  exact convexOn_superquantileObj hδ hf

/-- The superquantile-Gibbs functional: the upper-tail `δ`-superquantile of `f` under the
temperature-parametrized Gibbs measure `tempGibbsMeasure ν lam g`. -/
noncomputable def superquantileGibbs {X : Type*} [MeasurableSpace X] (ν : Measure X) (lam δ : ℝ)
    (f g : X → ℝ) : ℝ :=
  superquantile (tempGibbsMeasure ν lam g) δ f

/-- Definitional unfolding of `superquantileGibbs`. -/
theorem superquantileGibbs_def {X : Type*} [MeasurableSpace X] (ν : Measure X) (lam δ : ℝ)
    (f g : X → ℝ) :
    superquantileGibbs ν lam δ f g = superquantile (tempGibbsMeasure ν lam g) δ f := by
  rfl

/-- Equivalence of `superquantileGibbs` with `ProbabilityTheory.rvExpectedShortfall` under the
temperature-parametrized Gibbs measure. -/
theorem superquantileGibbs_eq_rvExpectedShortfall {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [NeZero ν] {lam δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {f g : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * g x))) ν)
    (hf : Integrable f (tempGibbsMeasure ν lam g)) :
    superquantileGibbs ν lam δ f g =
      ProbabilityTheory.rvExpectedShortfall (tempGibbsMeasure ν lam g) (1 - δ) f := by
  have : IsProbabilityMeasure (tempGibbsMeasure ν lam g) :=
    isProbabilityMeasure_tempGibbsMeasure hZ
  rw [superquantileGibbs_def]
  exact superquantile_eq_rvExpectedShortfall hδ hf

/-- Every threshold `β` gives a variational upper bound on `superquantileGibbs`. -/
theorem superquantileGibbs_le_superquantileGibbsObj {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [NeZero ν] {lam δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {f g : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * g x))) ν)
    (hf : Integrable f (tempGibbsMeasure ν lam g)) (β : ℝ) :
    superquantileGibbs ν lam δ f g ≤ superquantileGibbsObj ν lam δ f g β := by
  have : IsProbabilityMeasure (tempGibbsMeasure ν lam g) :=
    isProbabilityMeasure_tempGibbsMeasure hZ
  rw [superquantileGibbs_def, superquantileGibbsObj_apply]
  exact superquantile_le_superquantileObj hδ hf β

/-- The Gibbs expectation of `f` never exceeds `superquantileGibbs`. -/
theorem integral_le_superquantileGibbs {X : Type*} [MeasurableSpace X] {ν : Measure X} [NeZero ν]
    {lam δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {f g : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * g x))) ν)
    (hf : Integrable f (tempGibbsMeasure ν lam g)) :
    ∫ x, f x ∂tempGibbsMeasure ν lam g ≤ superquantileGibbs ν lam δ f g := by
  have : IsProbabilityMeasure (tempGibbsMeasure ν lam g) :=
    isProbabilityMeasure_tempGibbsMeasure hZ
  rw [superquantileGibbs_def]
  exact integral_le_superquantile hδ hf

/-- Shifting the lower-level energy `g` by a constant leaves `superquantileGibbs` unchanged. -/
theorem superquantileGibbs_add_const_lower {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (lam δ : ℝ) (f g : X → ℝ) (c : ℝ) :
    superquantileGibbs ν lam δ f (fun x ↦ g x + c) = superquantileGibbs ν lam δ f g := by
  rw [superquantileGibbs_def, superquantileGibbs_def, tempGibbsMeasure_add_const]

/-- An almost-everywhere upper bound `f ≤ M` under the reference measure `ν` transfers to
`superquantileGibbs ν lam δ f g`. -/
theorem superquantileGibbs_le_of_ae_le {X : Type*} [MeasurableSpace X] {ν : Measure X} [NeZero ν]
    {lam δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {f g : X → ℝ}
    (hZ : Integrable (fun x ↦ Real.exp (-(lam⁻¹ * g x))) ν)
    (hf : Integrable f (tempGibbsMeasure ν lam g)) {M : ℝ} (hM : ∀ᵐ x ∂ν, f x ≤ M) :
    superquantileGibbs ν lam δ f g ≤ M := by
  have : IsProbabilityMeasure (tempGibbsMeasure ν lam g) :=
    isProbabilityMeasure_tempGibbsMeasure hZ
  rw [superquantileGibbs_def]
  exact superquantile_le_of_ae_le hδ hf
    ((tempGibbsMeasure_absolutelyContinuous ν lam g).ae_le hM)

/-! ### Non-degenerate two-point witness -/

/-- Explicit non-degenerate witness on the two-point space `Bool` under the uniform probability
measure, where the temperature-parametrized Gibbs measure has weights
`(1 + exp (-1))⁻¹` and `exp (-1) / (1 + exp (-1))`, and the `(1 / 2)`-superquantile-Gibbs value
strictly exceeds the Gibbs expectation while staying strictly below the maximum value `1`. -/
theorem exists_twoPoint_superquantileGibbs :
    let ν : Measure Bool := (2 : ENNReal)⁻¹ • (Measure.dirac false + Measure.dirac true)
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    IsProbabilityMeasure ν ∧
      superquantileGibbs ν 1 (1 / 2) f g = 2 * Real.exp (-1) / (1 + Real.exp (-1)) ∧
      ∫ b, f b ∂tempGibbsMeasure ν 1 g < superquantileGibbs ν 1 (1 / 2) f g ∧
      superquantileGibbs ν 1 (1 / 2) f g < 1 := by
  intro ν f g
  have hν_prob : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, smul_eq_mul]
    rw [← two_mul, mul_one, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hint_eval : ∀ φ : Bool → ℝ, ∫ b, φ b ∂ν = (φ false + φ true) / 2 := by
    intro φ
    have h1 : Integrable φ (Measure.dirac false) := Integrable.of_finite
    have h2 : Integrable φ (Measure.dirac true) := Integrable.of_finite
    simp only [ν, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      integral_add_measure h1 h2, integral_dirac, smul_eq_mul]
    ring
  have hZ_eq : MeasureTheory.gibbsPartition ν (1 : ℝ)⁻¹ g = (1 + Real.exp (-1)) / 2 := by
    rw [MeasureTheory.gibbsPartition_def, hint_eval]
    simp [g]
  have hZ_pos : 0 < 1 + Real.exp (-1) := by positivity
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hgibbs_eval : ∀ φ : Bool → ℝ,
      ∫ b, φ b ∂tempGibbsMeasure ν 1 g =
        (φ false + Real.exp (-1) * φ true) / (1 + Real.exp (-1)) := by
    intro φ
    rw [integral_tempGibbsMeasure, hint_eval, hZ_eq]
    simp only [g, Bool.false_eq_true, ↓reduceIte, inv_one, mul_zero, neg_zero,
      Real.exp_zero, mul_one, smul_eq_mul]
    field_simp [ne_of_gt hZ_pos]
  have hf_int : ∫ b, f b ∂tempGibbsMeasure ν 1 g = Real.exp (-1) / (1 + Real.exp (-1)) := by
    rw [hgibbs_eval]
    simp [f]
  have hobj_eval : ∀ β : ℝ,
      superquantileGibbsObj ν 1 (1 / 2) f g β =
        β + 2 * ((max (-β) 0 + Real.exp (-1) * max (1 - β) 0) / (1 + Real.exp (-1))) := by
    intro β
    rw [superquantileGibbsObj_apply, superquantileObj_apply, hgibbs_eval]
    simp only [f, Bool.false_eq_true, ↓reduceIte, zero_sub, one_div, inv_inv]
  have hleast : IsLeast (Set.range (superquantileGibbsObj ν 1 (1 / 2) f g))
      (2 * Real.exp (-1) / (1 + Real.exp (-1))) := by
    refine ⟨⟨0, ?_⟩, ?_⟩
    · rw [hobj_eval]
      norm_num
      ring
    · rintro _ ⟨β, rfl⟩
      rw [hobj_eval]
      by_cases h0 : β ≤ 0
      · have hm1 : max (-β) 0 = -β := max_eq_left (by linarith)
        have hm2 : max (1 - β) 0 = 1 - β := max_eq_left (by linarith)
        rw [hm1, hm2]
        have hdiff :
            β + 2 * ((-β + Real.exp (-1) * (1 - β)) / (1 + Real.exp (-1))) -
              2 * Real.exp (-1) / (1 + Real.exp (-1)) = -β := by
          field_simp [ne_of_gt hZ_pos]
          ring
        linarith
      · push Not at h0
        have hm1 : max (-β) 0 = 0 := max_eq_right (by linarith)
        rw [hm1, zero_add]
        by_cases h1 : β ≤ 1
        · have hm2 : max (1 - β) 0 = 1 - β := max_eq_left (by linarith)
          rw [hm2]
          have hdiff :
              β + 2 * (Real.exp (-1) * (1 - β) / (1 + Real.exp (-1))) -
                2 * Real.exp (-1) / (1 + Real.exp (-1)) =
              β * (1 - Real.exp (-1)) / (1 + Real.exp (-1)) := by
            field_simp [ne_of_gt hZ_pos]
            ring
          have hnn : 0 ≤ β * (1 - Real.exp (-1)) / (1 + Real.exp (-1)) :=
            div_nonneg (mul_nonneg (le_of_lt h0) (by linarith)) (le_of_lt hZ_pos)
          linarith
        · push Not at h1
          have hm2 : max (1 - β) 0 = 0 := max_eq_right (by linarith)
          rw [hm2, mul_zero, zero_div, mul_zero, add_zero]
          have hlt1 : 2 * Real.exp (-1) / (1 + Real.exp (-1)) < 1 := by
            rw [div_lt_one hZ_pos]
            linarith
          linarith
  have hsq_eq : superquantileGibbs ν 1 (1 / 2) f g = 2 * Real.exp (-1) / (1 + Real.exp (-1)) := by
    rw [superquantileGibbs_def, superquantile_def]
    exact hleast.csInf_eq
  refine ⟨hν_prob, hsq_eq, ?_, ?_⟩
  · rw [hf_int, hsq_eq]
    have hpos : 0 < Real.exp (-1) / (1 + Real.exp (-1)) := div_pos hexp_pos hZ_pos
    linarith [show 2 * Real.exp (-1) / (1 + Real.exp (-1)) =
      2 * (Real.exp (-1) / (1 + Real.exp (-1))) by ring]
  · rw [hsq_eq, div_lt_one hZ_pos]
    linarith

end

end Optimization.Bilevel
