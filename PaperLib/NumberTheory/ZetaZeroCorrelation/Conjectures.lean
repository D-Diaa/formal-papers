/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting

/-!
# Pair-Correlation, Simple-Multiplicity, and Essential-Simplicity Conjectures

This module formalizes the canonical standard Lean axioms `Prop` predicates for Montgomery's
pair-correlation
conjecture, the Simple Multiplicity Conjecture, and the split and combined forms of the Essential
Simplicity Hypothesis for the nontrivial zeros of the Riemann zeta function without assuming the
Riemann Hypothesis, following the `RiemannHypothesis` pattern (`PaperLib/CONJECTURES.md`).

Every theorem in this module is proved unconditionally under standard Lean axioms: using the
unconditional
Riemann–von Mangoldt asymptotic `N(T) ~ T L(T)` from
`PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting`, we prove the unconditional equivalence
between split and combined essential simplicity, the conditional deduction of short-range repulsion
from Montgomery's pair-correlation conjecture, and the conditional deduction of the Simple
Multiplicity Conjecture, vanishing off-critical-line density, and asymptotic 100% density of simple
critical-line zeros from `EssentialSimplicityES1`.

## Main declarations

* `RiemannZeta.PairCorrelation.pairCorrelationKernel`,
  `RiemannZeta.PairCorrelation.pairCorrelationKernel_neg`,
  `RiemannZeta.PairCorrelation.pairCorrelationKernel_nonneg`,
  `RiemannZeta.PairCorrelation.pairCorrelationKernel_le_one`,
  `RiemannZeta.PairCorrelation.intervalIntegrable_pairCorrelationKernel`: Montgomery's GUE
  pair-correlation density kernel `1 - (sin(π α) / (π α))^2`, its evenness, `[0, 1]` bounds, and
  interval integrability.
* `RiemannZeta.PairCorrelation.PairCorrelationConjecture`,
  `RiemannZeta.PairCorrelation.pairCorrelationConjecture_def`,
  `RiemannZeta.PairCorrelation.pairCorrelationConjecture_iff_pairCorrelationKernel`: Montgomery's
  pair-correlation conjecture (`PCC`) and its unfolding characterizations.
* `RiemannZeta.PairCorrelation.SimpleMultiplicityConjecture`,
  `RiemannZeta.PairCorrelation.simpleMultiplicityConjecture_def`,
  `RiemannZeta.PairCorrelation.simpleMultiplicityConjecture_iff_isEquivalent`: the Simple
  Multiplicity Conjecture (`SMC`) `N^*(T) = T L(T) + o(T L(T))` and its asymptotic-equivalence form.
* `RiemannZeta.PairCorrelation.EssentialSimplicityES1`,
  `RiemannZeta.PairCorrelation.essentialSimplicityES1_def`,
  `RiemannZeta.PairCorrelation.essentialSimplicityES1_iff_isEquivalent`,
  `RiemannZeta.PairCorrelation.EssentialSimplicityES2`,
  `RiemannZeta.PairCorrelation.essentialSimplicityES2_def`,
  `RiemannZeta.PairCorrelation.EssentialSimplicityHypothesis`,
  `RiemannZeta.PairCorrelation.essentialSimplicityHypothesis_def`,
  `RiemannZeta.PairCorrelation.EssentialSimplicityCombined`,
  `RiemannZeta.PairCorrelation.essentialSimplicityCombined_def`: split (`ES1`, `ES2`, `ESH`) and
  combined (`ES`) essential-simplicity hypotheses.
* `RiemannZeta.PairCorrelation.essentialSimplicity_iff_combined`: unconditional equivalence between
  `EssentialSimplicityHypothesis` and `EssentialSimplicityCombined`.
* `RiemannZeta.PairCorrelation.repulsion_of_pairCorrelationConjecture`,
  `RiemannZeta.PairCorrelation.essentialSimplicityHypothesis_of_pairCorrelation_and_es1`:
  short-range repulsion (`ES2`) from `PairCorrelationConjecture`, and
  `EssentialSimplicityHypothesis` from `PairCorrelationConjecture` with `EssentialSimplicityES1`.
* `RiemannZeta.PairCorrelation.simpleMultiplicityConjecture_of_essentialSimplicityES1`,
  `RiemannZeta.PairCorrelation.tendsto_offLineStar_div_of_essentialSimplicityES1`,
  `RiemannZeta.PairCorrelation.tendsto_simpleCritical_div_of_essentialSimplicityES1`,
  `RiemannZeta.PairCorrelation.tendsto_simple_div_of_essentialSimplicityES1`,
  `RiemannZeta.PairCorrelation.tendsto_critical_div_of_essentialSimplicityES1`: conditional
  multiplicity and critical-line consequences of `EssentialSimplicityES1`.
-/

public section

open Filter Topology Asymptotics

namespace RiemannZeta.PairCorrelation

/-! ## Pair-Correlation Density Kernel and Conjecture Definitions -/

/-- Montgomery's GUE pair-correlation density kernel `1 - (sin(π α) / (π α))^2` (whose single-point
division-by-zero value at `α = 0` has Lebesgue measure zero inside interval integrals). -/
noncomputable def pairCorrelationKernel (α : ℝ) : ℝ :=
  1 - (Real.sin (Real.pi * α) / (Real.pi * α)) ^ 2

/-- Definitional unfolding of `pairCorrelationKernel`. -/
theorem pairCorrelationKernel_def (α : ℝ) :
    pairCorrelationKernel α = 1 - (Real.sin (Real.pi * α) / (Real.pi * α)) ^ 2 := by
  rfl

/-- Montgomery's pair-correlation kernel is an even function. -/
@[simp, grind =]
theorem pairCorrelationKernel_neg (α : ℝ) :
    pairCorrelationKernel (-α) = pairCorrelationKernel α := by
  rw [pairCorrelationKernel_def, pairCorrelationKernel_def, mul_neg, Real.sin_neg, neg_div_neg_eq]

private lemma abs_sin_div_le_one (x : ℝ) : |Real.sin x / x| ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [abs_div, div_le_one (abs_pos.mpr hx)]
    exact Real.abs_sin_le_abs

/-- `pairCorrelationKernel α` is nonnegative for every `α : ℝ`. -/
theorem pairCorrelationKernel_nonneg (α : ℝ) : 0 ≤ pairCorrelationKernel α := by
  rw [pairCorrelationKernel_def]
  have hsq_le : (Real.sin (Real.pi * α) / (Real.pi * α)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_sin_div_le_one (Real.pi * α),
      abs_nonneg (Real.sin (Real.pi * α) / (Real.pi * α))]
  linarith

/-- `pairCorrelationKernel α ≤ 1` for every `α : ℝ`. -/
theorem pairCorrelationKernel_le_one (α : ℝ) : pairCorrelationKernel α ≤ 1 := by
  rw [pairCorrelationKernel_def]
  linarith [sq_nonneg (Real.sin (Real.pi * α) / (Real.pi * α))]

/-- `pairCorrelationKernel` is interval-integrable on every compact interval. -/
theorem intervalIntegrable_pairCorrelationKernel (a b : ℝ) :
    IntervalIntegrable pairCorrelationKernel MeasureTheory.volume a b := by
  have hmeas : Measurable pairCorrelationKernel := by
    have hlin : Measurable (fun α : ℝ ↦ Real.pi * α) := measurable_const.mul measurable_id
    exact measurable_const.sub (((Real.measurable_sin.comp hlin).div hlin).pow_const 2)
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun α ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (pairCorrelationKernel_nonneg α)]
  exact pairCorrelationKernel_le_one α

/-- Montgomery's pair-correlation conjecture (`PCC`): uniformly for `λ ∈ [λ₀, λ₁]` with `0 < λ₀`,
the pair-correlation counting function `N(T, λ)` is asymptotic to
`T L(T) ∫_0^λ (1 - (sin(π α) / (π α))^2) dα` with error `o(T L(T))` as `T → ∞`. -/
def PairCorrelationConjecture : Prop :=
  ∀ lam₀ lam₁ : ℝ, 0 < lam₀ → lam₀ ≤ lam₁ → ∀ ε > 0, ∀ᶠ T in Filter.atTop,
    ∀ lam ∈ Set.Icc lam₀ lam₁,
      |pairCount T lam - T * logScale T *
        ∫ α in (0 : ℝ)..lam, (1 - (Real.sin (Real.pi * α) / (Real.pi * α)) ^ 2)| ≤
        ε * |T * logScale T|

/-- Definitional unfolding of `PairCorrelationConjecture`. -/
theorem pairCorrelationConjecture_def :
    PairCorrelationConjecture ↔
      ∀ lam₀ lam₁ : ℝ, 0 < lam₀ → lam₀ ≤ lam₁ → ∀ ε > 0, ∀ᶠ T in Filter.atTop,
        ∀ lam ∈ Set.Icc lam₀ lam₁,
          |pairCount T lam - T * logScale T *
            ∫ α in (0 : ℝ)..lam, (1 - (Real.sin (Real.pi * α) / (Real.pi * α)) ^ 2)| ≤
            ε * |T * logScale T| :=
  Iff.rfl

/-- Characterization of `PairCorrelationConjecture` in terms of `pairCorrelationKernel`. -/
theorem pairCorrelationConjecture_iff_pairCorrelationKernel :
    PairCorrelationConjecture ↔
      ∀ lam₀ lam₁ : ℝ, 0 < lam₀ → lam₀ ≤ lam₁ → ∀ ε > 0, ∀ᶠ T in Filter.atTop,
        ∀ lam ∈ Set.Icc lam₀ lam₁,
          |pairCount T lam - T * logScale T * ∫ α in (0 : ℝ)..lam, pairCorrelationKernel α| ≤
            ε * |T * logScale T| :=
  Iff.rfl

/-- The Simple Multiplicity Conjecture (`SMC`): `N^*(T) = T L(T) + o(T L(T))` as `T → ∞`. -/
def SimpleMultiplicityConjecture : Prop :=
  (fun T ↦ zeroCountStar T - T * logScale T) =o[Filter.atTop] fun T ↦ T * logScale T

/-- Definitional unfolding of `SimpleMultiplicityConjecture`. -/
theorem simpleMultiplicityConjecture_def :
    SimpleMultiplicityConjecture ↔
      (fun T ↦ zeroCountStar T - T * logScale T) =o[Filter.atTop] fun T ↦ T * logScale T :=
  Iff.rfl

/-- `SimpleMultiplicityConjecture` is equivalent to `N^*(T) ~ T L(T)` as `T → ∞`. -/
theorem simpleMultiplicityConjecture_iff_isEquivalent :
    SimpleMultiplicityConjecture ↔ zeroCountStar ~[Filter.atTop] fun T ↦ T * logScale T :=
  Iff.rfl

/-- First component of Essential Simplicity (`ES1`): `N^⊛(T) = T L(T) + o(T L(T))` as `T → ∞`. -/
def EssentialSimplicityES1 : Prop :=
  (fun T ↦ zeroCountSameHeight T - T * logScale T) =o[Filter.atTop] fun T ↦ T * logScale T

/-- Definitional unfolding of `EssentialSimplicityES1`. -/
theorem essentialSimplicityES1_def :
    EssentialSimplicityES1 ↔
      (fun T ↦ zeroCountSameHeight T - T * logScale T) =o[Filter.atTop] fun T ↦ T * logScale T :=
  Iff.rfl

/-- `EssentialSimplicityES1` is equivalent to `N^⊛(T) ~ T L(T)` as `T → ∞`. -/
theorem essentialSimplicityES1_iff_isEquivalent :
    EssentialSimplicityES1 ↔ zeroCountSameHeight ~[Filter.atTop] fun T ↦ T * logScale T :=
  Iff.rfl

/-- Second component of Essential Simplicity (`ES2`): for every function `λ₀(T) → 0` as `T → ∞`,
`N(T, λ₀(T)) = o(T L(T))`. -/
def EssentialSimplicityES2 : Prop :=
  ∀ lam₀ : ℝ → ℝ, Filter.Tendsto lam₀ Filter.atTop (nhds 0) →
    (fun T ↦ pairCount T (lam₀ T)) =o[Filter.atTop] fun T ↦ T * logScale T

/-- Definitional unfolding of `EssentialSimplicityES2`. -/
theorem essentialSimplicityES2_def :
    EssentialSimplicityES2 ↔
      ∀ lam₀ : ℝ → ℝ, Filter.Tendsto lam₀ Filter.atTop (nhds 0) →
        (fun T ↦ pairCount T (lam₀ T)) =o[Filter.atTop] fun T ↦ T * logScale T :=
  Iff.rfl

/-- The Essential Simplicity Hypothesis (`ESH`), combining `ES1` and `ES2`. -/
def EssentialSimplicityHypothesis : Prop :=
  EssentialSimplicityES1 ∧ EssentialSimplicityES2

/-- Definitional unfolding of `EssentialSimplicityHypothesis`. -/
theorem essentialSimplicityHypothesis_def :
    EssentialSimplicityHypothesis ↔ EssentialSimplicityES1 ∧ EssentialSimplicityES2 :=
  Iff.rfl

/-- Combined form of Essential Simplicity (`ES`): for every `λ₀(T) → 0` as `T → ∞`,
`N^⊛(T) + 2 N(T, λ₀(T)) = T L(T) + o(T L(T))`. -/
def EssentialSimplicityCombined : Prop :=
  ∀ lam₀ : ℝ → ℝ, Filter.Tendsto lam₀ Filter.atTop (nhds 0) →
    (fun T ↦ zeroCountSameHeight T + 2 * pairCount T (lam₀ T) - T * logScale T)
      =o[Filter.atTop] fun T ↦ T * logScale T

/-- Definitional unfolding of `EssentialSimplicityCombined`. -/
theorem essentialSimplicityCombined_def :
    EssentialSimplicityCombined ↔
      ∀ lam₀ : ℝ → ℝ, Filter.Tendsto lam₀ Filter.atTop (nhds 0) →
        (fun T ↦ zeroCountSameHeight T + 2 * pairCount T (lam₀ T) - T * logScale T)
          =o[Filter.atTop] fun T ↦ T * logScale T :=
  Iff.rfl

/-! ## Unconditional Equivalence and Conditional Consequences -/

/-- The split Essential Simplicity Hypothesis (`ES1 ∧ ES2`) is unconditionally equivalent to the
combined form `N^⊛(T) + 2 N(T, λ₀(T)) = T L(T) + o(T L(T))` for every `λ₀(T) → 0`. -/
theorem essentialSimplicity_iff_combined :
    EssentialSimplicityHypothesis ↔ EssentialSimplicityCombined := by
  constructor
  · rintro ⟨hES1, hES2⟩ lam₀ hlam₀
    have hsum :
        (fun T ↦ (zeroCountSameHeight T - T * logScale T) + 2 * pairCount T (lam₀ T))
          =o[atTop] fun T ↦ T * logScale T :=
      (essentialSimplicityES1_def.mp hES1).add
        ((essentialSimplicityES2_def.mp hES2 lam₀ hlam₀).const_mul_left 2)
    exact hsum.congr' (Eventually.of_forall fun T ↦ by ring) EventuallyEq.rfl
  · intro hES
    have hlow : (fun T ↦ zeroCount T - T * logScale T) =o[atTop] fun T ↦ T * logScale T :=
      zeroCount_isEquivalent_mul_logScale
    have hup : (fun T ↦ zeroCountSameHeight T + 2 * pairCount T T⁻¹ - T * logScale T)
        =o[atTop] fun T ↦ T * logScale T :=
      essentialSimplicityCombined_def.mp hES (fun T ↦ T⁻¹) tendsto_inv_atTop_zero
    have hES1 : EssentialSimplicityES1 := by
      rw [essentialSimplicityES1_def, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Asymptotics.isLittleO_iff.mp hlow hc,
        Asymptotics.isLittleO_iff.mp hup hc] with T hT_low hT_up
      rw [Real.norm_eq_abs] at hT_low hT_up ⊢
      have h1 : zeroCount T - T * logScale T ≤ zeroCountSameHeight T - T * logScale T := by
        linarith [zeroCount_le_sameHeight T]
      have h2 : zeroCountSameHeight T - T * logScale T ≤
          zeroCountSameHeight T + 2 * pairCount T T⁻¹ - T * logScale T := by
        linarith [pairCount_nonneg T T⁻¹]
      rw [abs_le] at hT_low hT_up ⊢
      constructor <;> linarith
    refine essentialSimplicityHypothesis_def.mpr ⟨hES1, essentialSimplicityES2_def.mpr ?_⟩
    intro lam₀ hlam₀
    have hdiff := ((essentialSimplicityCombined_def.mp hES lam₀ hlam₀).sub
      (essentialSimplicityES1_def.mp hES1)).const_mul_left (1 / 2 : ℝ)
    exact hdiff.congr' (Eventually.of_forall fun T ↦ by ring) EventuallyEq.rfl

/-- Montgomery's pair-correlation conjecture implies the short-range repulsion property `ES2`:
for any `λ₀(T) → 0`, `N(T, λ₀(T)) = o(T L(T))` as `T → ∞`. -/
theorem repulsion_of_pairCorrelationConjecture (hPCC : PairCorrelationConjecture) :
    EssentialSimplicityES2 := by
  rw [essentialSimplicityES2_def]
  intro lam₀ hlam₀
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set δ : ℝ := c / 2
  have hδ_pos : 0 < δ := half_pos hc
  have hint_le : ∫ α in (0 : ℝ)..δ, pairCorrelationKernel α ≤ δ := by
    have hmono := intervalIntegral.integral_mono_on hδ_pos.le
      (intervalIntegrable_pairCorrelationKernel 0 δ) (intervalIntegrable_const (c := (1 : ℝ)))
      fun α _ ↦ pairCorrelationKernel_le_one α
    simpa [intervalIntegral.integral_const] using hmono
  have hpcc := (pairCorrelationConjecture_iff_pairCorrelationKernel.mp hPCC) δ δ hδ_pos le_rfl
    δ hδ_pos
  have hlam_small : ∀ᶠ T in atTop, lam₀ T < δ := hlam₀.eventually (Iio_mem_nhds hδ_pos)
  have hTL_pos : ∀ᶠ T in atTop, 0 < T * logScale T :=
    tendsto_mul_logScale_atTop.eventually_gt_atTop 0
  filter_upwards [hpcc, hlam_small, hTL_pos] with T hT_pcc hT_lam hT_TL
  have hT_δ := hT_pcc δ ⟨le_rfl, le_rfl⟩
  rw [abs_of_pos hT_TL, abs_le] at hT_δ
  have hmul : T * logScale T * ∫ α in (0 : ℝ)..δ, pairCorrelationKernel α ≤
      δ * (T * logScale T) := by
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left hint_le hT_TL.le
  have hpc_δ : pairCount T δ ≤ c * (T * logScale T) := by
    have h2δ : 2 * δ * (T * logScale T) = c * (T * logScale T) := by simp only [δ]; ring
    linarith [hT_δ.2, hmul, h2δ]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pairCount_nonneg T (lam₀ T)),
    abs_of_pos hT_TL]
  exact (pairCount_mono_right hT_lam.le).trans hpc_δ

/-- Montgomery's pair-correlation conjecture together with `EssentialSimplicityES1` implies the full
`EssentialSimplicityHypothesis`. -/
theorem essentialSimplicityHypothesis_of_pairCorrelation_and_es1
    (hPCC : PairCorrelationConjecture) (hES1 : EssentialSimplicityES1) :
    EssentialSimplicityHypothesis :=
  essentialSimplicityHypothesis_def.mpr ⟨hES1, repulsion_of_pairCorrelationConjecture hPCC⟩

/-- The first Essential Simplicity condition `ES1` implies the Simple Multiplicity Conjecture
`N^*(T) = T L(T) + o(T L(T))`. -/
theorem simpleMultiplicityConjecture_of_essentialSimplicityES1
    (hES1 : EssentialSimplicityES1) : SimpleMultiplicityConjecture := by
  rw [simpleMultiplicityConjecture_def, Asymptotics.isLittleO_iff]
  have hlow : (fun T ↦ zeroCount T - T * logScale T) =o[atTop] fun T ↦ T * logScale T :=
    zeroCount_isEquivalent_mul_logScale
  have hup := essentialSimplicityES1_def.mp hES1
  intro c hc
  filter_upwards [Asymptotics.isLittleO_iff.mp hlow hc,
    Asymptotics.isLittleO_iff.mp hup hc] with T hT_low hT_up
  rw [Real.norm_eq_abs] at hT_low hT_up ⊢
  have h1 : zeroCount T - T * logScale T ≤ zeroCountStar T - T * logScale T := by
    linarith [zeroCount_le_zeroCountStar T]
  have h2 : zeroCountStar T - T * logScale T ≤ zeroCountSameHeight T - T * logScale T := by
    linarith [zeroCountStar_le_sameHeight T]
  rw [abs_le] at hT_low hT_up ⊢
  constructor <;> linarith

/-- Under `EssentialSimplicityES1`, the off-critical-line multiplicity-squared zero count satisfies
`N^*_{β ≠ 1/2}(T) / (T L(T)) → 0` as `T → ∞`. -/
theorem tendsto_offLineStar_div_of_essentialSimplicityES1 (hES1 : EssentialSimplicityES1) :
    Filter.Tendsto (fun T ↦ zeroCountOffLineStar T / (T * logScale T)) Filter.atTop (nhds 0) := by
  have hdiff : (fun T ↦ zeroCountSameHeight T - zeroCount T) =o[atTop] fun T ↦ T * logScale T := by
    have hlow : (fun T ↦ zeroCount T - T * logScale T) =o[atTop] fun T ↦ T * logScale T :=
      zeroCount_isEquivalent_mul_logScale
    have hsub := (essentialSimplicityES1_def.mp hES1).sub hlow
    exact hsub.congr' (Eventually.of_forall fun T ↦ by ring) EventuallyEq.rfl
  have hTL_pos : ∀ᶠ T in atTop, 0 < T * logScale T :=
    tendsto_mul_logScale_atTop.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff.tendsto_div_nhds_zero
    ?_ ?_
  · filter_upwards [hTL_pos] with T hT
    exact div_nonneg (zeroCountOffLineStar_nonneg T) hT.le
  · filter_upwards [hTL_pos] with T hT
    have hle : zeroCountOffLineStar T ≤ zeroCountSameHeight T - zeroCount T := by
      linarith [zeroCount_le_zeroCountStar T, zeroCountStar_add_offLineStar_le_sameHeight T]
    exact div_le_div_of_nonneg_right hle hT.le

/-- Under `EssentialSimplicityES1`, asymptotically 100% of the nontrivial zeros of `riemannZeta` are
both simple and on the critical line: `N_{s,0}(T) / N(T) → 1`. -/
theorem tendsto_simpleCritical_div_of_essentialSimplicityES1 (hES1 : EssentialSimplicityES1) :
    Filter.Tendsto (fun T ↦ zeroCountSimpleCritical T / zeroCount T) Filter.atTop (nhds 1) :=
  tendsto_simpleCritical_div_of_sameHeight_equiv (essentialSimplicityES1_iff_isEquivalent.mp hES1)

/-- Under `EssentialSimplicityES1`, asymptotically 100% of the nontrivial zeros of `riemannZeta` are
simple: `N_s(T) / N(T) → 1`. -/
theorem tendsto_simple_div_of_essentialSimplicityES1 (hES1 : EssentialSimplicityES1) :
    Filter.Tendsto (fun T ↦ zeroCountSimple T / zeroCount T) Filter.atTop (nhds 1) :=
  tendsto_simple_div_of_sameHeight_equiv (essentialSimplicityES1_iff_isEquivalent.mp hES1)

/-- Under `EssentialSimplicityES1`, asymptotically 100% of the nontrivial zeros of `riemannZeta` lie
on the critical line: `N_0(T) / N(T) → 1`. -/
theorem tendsto_critical_div_of_essentialSimplicityES1 (hES1 : EssentialSimplicityES1) :
    Filter.Tendsto (fun T ↦ zeroCountCritical T / zeroCount T) Filter.atTop (nhds 1) :=
  tendsto_critical_div_of_sameHeight_equiv (essentialSimplicityES1_iff_isEquivalent.mp hES1)

end RiemannZeta.PairCorrelation
