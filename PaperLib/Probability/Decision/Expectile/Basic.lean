/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Probability.HasLaw

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Univariate Expectiles, Contraction Operators, and Order Properties

This module develops univariate expectiles on genuine probability spaces `(Ω, P)` and Borel
measures on `ℝ` for integrable real random variables `X : Ω → ℝ` and asymmetry levels `α ∈ (0, 1)`.
An `α`-expectile `x` solves the asymmetric first-order balance equation
`α * ∫ ω, (X ω - x)⁺ ∂P = (1 - α) * ∫ ω, (X ω - x)⁻ ∂P`, equivalently vanishing of the
expectile score `expectileScore P α X x`. Reformulating this equation via the one-sided fixed-point
operator `expectileOneSidedOp P α X` yields a contraction on `ℝ` with rate
`expectileOneSidedRate α = |2 * α - 1| / max α (1 - α) < 1`, furnishing existence, uniqueness,
and geometric iterate convergence via Banach's fixed-point theorem, without requiring second moments
or atomlessness.

## Main declarations

* `PaperLib.ProbabilityTheory.expectileScore`, `PaperLib.ProbabilityTheory.IsExpectile`: expectile
  score function and first-order balance predicate.
* `PaperLib.ProbabilityTheory.expectileOneSidedOp`,
  `PaperLib.ProbabilityTheory.expectileOneSidedRate`,
  `PaperLib.ProbabilityTheory.contractingWith_expectileOneSidedOp`: one-sided fixed-point operator,
  sharp contraction rate, and Banach contraction theorem on `ℝ`.
* `PaperLib.ProbabilityTheory.expectile`, `PaperLib.ProbabilityTheory.measureExpectile`: canonical
  expectile functional via `ContractingWith.fixedPoint` on probability spaces for `P`-integrable
  random variables and `α ∈ Set.Ioo 0 1`, and law-level expectile on `Measure ℝ`, with law
  invariance (`expectile_eq_measureExpectile_map`, `expectile_eq_of_hasLaw`, `expectile_congr_ae`).
* `PaperLib.ProbabilityTheory.expectileScore_sub_ge_of_le`,
  `PaperLib.ProbabilityTheory.strictAnti_expectileScore`,
  `PaperLib.ProbabilityTheory.lipschitzWith_expectileScore`,
  `PaperLib.ProbabilityTheory.continuous_expectileScore`: score monotonicity gap, strict
  antitonicity, Lipschitz continuity, and sign characterizations.
* `PaperLib.ProbabilityTheory.expectile_half`, `PaperLib.ProbabilityTheory.expectile_const`,
  `PaperLib.ProbabilityTheory.expectile_add_const`,
  `PaperLib.ProbabilityTheory.expectile_const_smul_of_nonneg`,
  `PaperLib.ProbabilityTheory.expectile_neg`, `PaperLib.ProbabilityTheory.expectile_mono_ae`,
  `PaperLib.ProbabilityTheory.expectile_mono_alpha`, `PaperLib.ProbabilityTheory.expectile_add_le`,
  `PaperLib.ProbabilityTheory.le_expectile_add`: mean recovery, equivariance, reflection duality,
  monotonicity, and subadditivity / superadditivity regimes.
* `PaperLib.ProbabilityTheory.expectile_uniformOn_fin2_quarter`,
  `PaperLib.ProbabilityTheory.expectile_uniformOn_fin2_three_quarters`,
  `PaperLib.ProbabilityTheory.expectile_strict_ordering_uniformOn_fin2`,
  `PaperLib.ProbabilityTheory.expectile_add_lt_uniformOn_fin2`: explicit Bernoulli(1/2) witnesses
  on `Fin 2`.

## References

* W. K. Newey and J. L. Powell, *Asymmetric Least Squares Estimation and Testing*, Econometrica
  **55** (1987), no. 4, 819–847, doi:10.2307/1911031.
* M. C. Jones, *Expectiles and M-quantiles are quantiles*, Statistics & Probability Letters **20**
  (1994), no. 2, 149–153, doi:10.1016/0167-7152(94)90031-0.
* F. Bellini, B. Klar, and A. Müller, *Expectiles, Omega Ratios and Stochastic Ordering*,
  Methodology and Computing in Applied Probability **20** (2018), 855–873,
  doi:10.1007/s11009-016-9527-2.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  doi:10.1007/978-3-030-61871-1.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, Springer,
  1996, doi:10.1007/978-1-4757-2545-2.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Core definitions: score, expectile predicate, and one-sided operator -/

section CoreDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Expectile score `α * ∫ ω, (X ω - x)⁺ ∂P - (1 - α) * ∫ ω, (X ω - x)⁻ ∂P` at level `α` and
candidate point `x`. Its zero locus characterizes `α`-expectiles. -/
noncomputable def expectileScore (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  α * ∫ ω, (X ω - x)⁺ ∂P - (1 - α) * ∫ ω, (X ω - x)⁻ ∂P

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.expectileScore`. -/
theorem expectileScore_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    expectileScore P α X =
      fun x ↦ α * ∫ ω, (X ω - x)⁺ ∂P - (1 - α) * ∫ ω, (X ω - x)⁻ ∂P := by rfl

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.expectileScore`. -/
@[simp, grind =]
theorem expectileScore_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) (x : ℝ) :
    expectileScore P α X x =
      α * ∫ ω, (X ω - x)⁺ ∂P - (1 - α) * ∫ ω, (X ω - x)⁻ ∂P := by rfl

/-- First-order balance predicate stating that `x` is an `α`-expectile of `X` under `P`. -/
def IsExpectile (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) (x : ℝ) : Prop :=
  α * ∫ ω, (X ω - x)⁺ ∂P = (1 - α) * ∫ ω, (X ω - x)⁻ ∂P

/-- Definitional equality for `PaperLib.ProbabilityTheory.IsExpectile`. -/
theorem isExpectile_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) (x : ℝ) :
    IsExpectile P α X x =
      (α * ∫ ω, (X ω - x)⁺ ∂P = (1 - α) * ∫ ω, (X ω - x)⁻ ∂P) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.IsExpectile` as balanced weighted excess
integrals. -/
@[simp, grind =]
theorem isExpectile_iff {P : Measure Ω} {α : ℝ} {X : Ω → ℝ} {x : ℝ} :
    IsExpectile P α X x ↔ α * ∫ ω, (X ω - x)⁺ ∂P = (1 - α) * ∫ ω, (X ω - x)⁻ ∂P := by rfl

/-- An `α`-expectile is equivalently a zero of `PaperLib.ProbabilityTheory.expectileScore`. -/
theorem isExpectile_iff_expectileScore_eq_zero {P : Measure Ω} {α : ℝ} {X : Ω → ℝ} {x : ℝ} :
    IsExpectile P α X x ↔ expectileScore P α X x = 0 := by
  rw [isExpectile_iff, expectileScore_apply, sub_eq_zero]

/-- One-sided fixed-point operator whose unique fixed point is the `α`-expectile of `X` under `P`
when `P` is a probability measure, `X` is `P`-integrable, and `α ∈ Set.Ioo 0 1`. -/
noncomputable def expectileOneSidedOp (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  if α < 1 / 2 then
    (∫ ω, X ω ∂P) + (2 * α - 1) / (1 - α) * ∫ ω, (X ω - x)⁺ ∂P
  else
    (∫ ω, X ω ∂P) + (2 * α - 1) / α * ∫ ω, (X ω - x)⁻ ∂P

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.expectileOneSidedOp`. -/
theorem expectileOneSidedOp_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    expectileOneSidedOp P α X = fun x ↦
      if α < 1 / 2 then
        (∫ ω, X ω ∂P) + (2 * α - 1) / (1 - α) * ∫ ω, (X ω - x)⁺ ∂P
      else
        (∫ ω, X ω ∂P) + (2 * α - 1) / α * ∫ ω, (X ω - x)⁻ ∂P := by rfl

/-- Explicit formula for `expectileOneSidedOp` when `α < 1 / 2`. -/
theorem expectileOneSidedOp_of_lt_half (P : Measure Ω) {α : ℝ} (hα : α < 1 / 2)
    (X : Ω → ℝ) (x : ℝ) :
    expectileOneSidedOp P α X x =
      (∫ ω, X ω ∂P) + (2 * α - 1) / (1 - α) * ∫ ω, (X ω - x)⁺ ∂P := by
  rw [expectileOneSidedOp]
  split_ifs with hlt <;> [rfl; exact False.elim (hlt hα)]

/-- Explicit formula for `expectileOneSidedOp` when `1 / 2 ≤ α`. -/
theorem expectileOneSidedOp_of_half_le (P : Measure Ω) {α : ℝ} (hα : 1 / 2 ≤ α)
    (X : Ω → ℝ) (x : ℝ) :
    expectileOneSidedOp P α X x =
      (∫ ω, X ω ∂P) + (2 * α - 1) / α * ∫ ω, (X ω - x)⁻ ∂P := by
  rw [expectileOneSidedOp]
  split_ifs with hlt <;> [exact False.elim (hlt.not_ge hα); rfl]

/-- At the symmetric level `α = 1 / 2`, `expectileOneSidedOp` is constant equal to the mean. -/
theorem expectileOneSidedOp_half (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) :
    expectileOneSidedOp P (1 / 2) X x = ∫ ω, X ω ∂P := by
  rw [expectileOneSidedOp_of_half_le P le_rfl]
  norm_num

/-- Contraction factor `|2 * α - 1| / max α (1 - α)` of
`PaperLib.ProbabilityTheory.expectileOneSidedOp` on `ℝ`. -/
noncomputable def expectileOneSidedRate (α : ℝ) : NNReal :=
  ⟨|2 * α - 1| / max α (1 - α),
    div_nonneg (abs_nonneg _) (by linarith [le_max_left α (1 - α), le_max_right α (1 - α)])⟩

/-- Real-valued unfolding of `PaperLib.ProbabilityTheory.expectileOneSidedRate`. -/
theorem expectileOneSidedRate_def (α : ℝ) :
    (expectileOneSidedRate α : ℝ) = |2 * α - 1| / max α (1 - α) := by rfl

/-- At `α = 1 / 2`, the contraction rate `expectileOneSidedRate (1 / 2)` vanishes. -/
theorem expectileOneSidedRate_half : expectileOneSidedRate (1 / 2) = 0 := by
  ext; norm_num [expectileOneSidedRate_def]

/-- When `α < 1 / 2`, `expectileOneSidedRate α` equals `(1 - 2 * α) / (1 - α)`. -/
theorem expectileOneSidedRate_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    (expectileOneSidedRate α : ℝ) = (1 - 2 * α) / (1 - α) := by
  rw [expectileOneSidedRate_def, max_eq_right (by linarith), abs_of_neg (by linarith)]
  ring

/-- When `1 / 2 ≤ α`, `expectileOneSidedRate α` equals `(2 * α - 1) / α`. -/
theorem expectileOneSidedRate_of_half_le {α : ℝ} (hα : 1 / 2 ≤ α) :
    (expectileOneSidedRate α : ℝ) = (2 * α - 1) / α := by
  rw [expectileOneSidedRate_def, max_eq_left (by linarith), abs_of_nonneg (by linarith)]

/-- For every interior level `α ∈ Set.Ioo 0 1`, the one-sided contraction rate is strictly less
than `1`. -/
theorem expectileOneSidedRate_lt_one {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    expectileOneSidedRate α < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  rcases lt_or_ge α (1 / 2) with hlt | hle
  · rw [expectileOneSidedRate_of_lt_half hlt, div_lt_one (sub_pos.mpr hα.2)]
    linarith [hα.1]
  · rw [expectileOneSidedRate_of_half_le hle, div_lt_one hα.1]
    linarith [hα.2]

end CoreDefs

/-! ### 2. Integrability helpers, score decompositions, and Banach contraction -/

section Contraction

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_posPart_sub {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (x : ℝ) : Integrable (fun ω ↦ (X ω - x)⁺) P := by
  have hsub : Integrable (fun ω ↦ X ω - x) P := by
    simpa only [Pi.sub_def] using hX.sub (integrable_const x)
  simpa only [posPart_def] using hsub.pos_part

private lemma integrable_negPart_sub {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (x : ℝ) : Integrable (fun ω ↦ (X ω - x)⁻) P := by
  have hsub : Integrable (fun ω ↦ X ω - x) P := by
    simpa only [Pi.sub_def] using hX.sub (integrable_const x)
  simpa only [negPart_def] using hsub.neg_part

private lemma integral_posPart_sub_integral_negPart {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (x : ℝ) :
    (∫ ω, (X ω - x)⁺ ∂P) - ∫ ω, (X ω - x)⁻ ∂P = (∫ ω, X ω ∂P) - x := by
  rw [← integral_sub (integrable_posPart_sub hX x) (integrable_negPart_sub hX x)]
  have hsub : (fun ω ↦ (X ω - x)⁺ - (X ω - x)⁻) = fun ω ↦ X ω - x := by
    ext ω; exact posPart_sub_negPart (X ω - x)
  rw [hsub, integral_sub hX (integrable_const x), integral_const, probReal_univ, one_smul]

/-- Express `expectileScore` in terms of the positive-part integral `(X ω - x)⁺`. -/
theorem expectileScore_eq_posPart {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (α x : ℝ) :
    expectileScore P α X x =
      (1 - α) * ((∫ ω, X ω ∂P) - x) + (2 * α - 1) * ∫ ω, (X ω - x)⁺ ∂P := by
  have hdiff := integral_posPart_sub_integral_negPart hX x
  rw [expectileScore_apply, ← hdiff]; ring

/-- Express `expectileScore` in terms of the negative-part integral `(X ω - x)⁻`. -/
theorem expectileScore_eq_negPart {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (α x : ℝ) :
    expectileScore P α X x =
      α * ((∫ ω, X ω ∂P) - x) + (2 * α - 1) * ∫ ω, (X ω - x)⁻ ∂P := by
  have hdiff := integral_posPart_sub_integral_negPart hX x
  rw [expectileScore_apply, ← hdiff]; ring

private lemma abs_integral_posPart_sub_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (x y : ℝ) :
    |(∫ ω, (X ω - x)⁺ ∂P) - ∫ ω, (X ω - y)⁺ ∂P| ≤ |x - y| := by
  rw [← integral_sub (integrable_posPart_sub hX x) (integrable_posPart_sub hX y)]
  refine abs_integral_le_integral_abs.trans ?_
  have hpt : (fun ω ↦ |(X ω - x)⁺ - (X ω - y)⁺|) ≤ fun _ ↦ |x - y| := fun ω ↦ by
    dsimp only
    rw [posPart_def, posPart_def]
    refine (abs_sup_sub_sup_le_abs (X ω - x) (X ω - y) 0).trans_eq ?_
    rw [show (X ω - x) - (X ω - y) = -(x - y) by ring, abs_neg]
  exact (integral_mono ((integrable_posPart_sub hX x).sub (integrable_posPart_sub hX y)).abs
    (integrable_const _) hpt).trans_eq (by rw [integral_const, probReal_univ, one_smul])

private lemma abs_integral_negPart_sub_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (x y : ℝ) :
    |(∫ ω, (X ω - x)⁻ ∂P) - ∫ ω, (X ω - y)⁻ ∂P| ≤ |x - y| := by
  rw [← integral_sub (integrable_negPart_sub hX x) (integrable_negPart_sub hX y)]
  refine abs_integral_le_integral_abs.trans ?_
  have hpt : (fun ω ↦ |(X ω - x)⁻ - (X ω - y)⁻|) ≤ fun _ ↦ |x - y| := fun ω ↦ by
    dsimp only
    rw [negPart_def, negPart_def]
    refine (abs_sup_sub_sup_le_abs (-(X ω - x)) (-(X ω - y)) 0).trans_eq ?_
    rw [show -(X ω - x) - -(X ω - y) = x - y by ring]
  exact (integral_mono ((integrable_negPart_sub hX x).sub (integrable_negPart_sub hX y)).abs
    (integrable_const _) hpt).trans_eq (by rw [integral_const, probReal_univ, one_smul])

/-- **Banach contraction for `expectileOneSidedOp`**: when `P` is a probability measure, `X` is
`P`-integrable, and `α ∈ Set.Ioo 0 1`, `expectileOneSidedOp P α X` is contracting with rate
`expectileOneSidedRate α < 1`. -/
theorem contractingWith_expectileOneSidedOp {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) :
    ContractingWith (expectileOneSidedRate α) (expectileOneSidedOp P α X) := by
  refine ⟨expectileOneSidedRate_lt_one hα, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rcases lt_or_ge α (1 / 2) with hlt | hle
  · rw [expectileOneSidedOp_of_lt_half P hlt, expectileOneSidedOp_of_lt_half P hlt,
      expectileOneSidedRate_of_lt_half hlt, Real.dist_eq, Real.dist_eq]
    have hdiff : ((∫ ω, X ω ∂P) + (2 * α - 1) / (1 - α) * ∫ ω, (X ω - x)⁺ ∂P) -
        ((∫ ω, X ω ∂P) + (2 * α - 1) / (1 - α) * ∫ ω, (X ω - y)⁺ ∂P) =
        (2 * α - 1) / (1 - α) * ((∫ ω, (X ω - x)⁺ ∂P) - ∫ ω, (X ω - y)⁺ ∂P) := by ring
    have hcoeff : |(2 * α - 1) / (1 - α)| = (1 - 2 * α) / (1 - α) := by
      rw [abs_div, abs_of_neg (by linarith), abs_of_pos (sub_pos.mpr hα.2)]; ring
    rw [hdiff, abs_mul, hcoeff]
    exact mul_le_mul_of_nonneg_left (abs_integral_posPart_sub_le hX x y)
      (div_nonneg (by linarith) (sub_pos.mpr hα.2).le)
  · rw [expectileOneSidedOp_of_half_le P hle, expectileOneSidedOp_of_half_le P hle,
      expectileOneSidedRate_of_half_le hle, Real.dist_eq, Real.dist_eq]
    have hdiff : ((∫ ω, X ω ∂P) + (2 * α - 1) / α * ∫ ω, (X ω - x)⁻ ∂P) -
        ((∫ ω, X ω ∂P) + (2 * α - 1) / α * ∫ ω, (X ω - y)⁻ ∂P) =
        (2 * α - 1) / α * ((∫ ω, (X ω - x)⁻ ∂P) - ∫ ω, (X ω - y)⁻ ∂P) := by ring
    have hcoeff : |(2 * α - 1) / α| = (2 * α - 1) / α :=
      abs_of_nonneg (div_nonneg (by linarith) hα.1.le)
    rw [hdiff, abs_mul, hcoeff]
    exact mul_le_mul_of_nonneg_left (abs_integral_negPart_sub_le hX x y)
      (div_nonneg (by linarith) hα.1.le)

private lemma linear_fixedPt_iff {c m k i x : ℝ} (hc : c ≠ 0) :
    c * (m - x) + k * i = 0 ↔ m + k / c * i = x := by
  have hid : c * (m + k / c * i - x) = c * (m - x) + k * i := by field_simp [hc]; ring
  constructor <;> intro h
  · exact eq_of_sub_eq_zero ((mul_eq_zero.mp (hid.trans h)).resolve_left hc)
  · rw [← hid, sub_eq_zero.mpr h, mul_zero]

/-- Fixed points of `expectileOneSidedOp P α X` coincide with `α`-expectiles of `X` under `P`
when `P` is a probability measure, `X` is `P`-integrable, and `α ∈ Set.Ioo 0 1`. -/
theorem isExpectile_iff_isFixedPt_expectileOneSidedOp {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (x : ℝ) :
    IsExpectile P α X x ↔ Function.IsFixedPt (expectileOneSidedOp P α X) x := by
  rw [isExpectile_iff_expectileScore_eq_zero, Function.IsFixedPt]
  rcases lt_or_ge α (1 / 2) with hlt | hle
  · rw [expectileScore_eq_posPart hX, expectileOneSidedOp_of_lt_half P hlt]
    exact linear_fixedPt_iff (sub_pos.mpr hα.2).ne'
  · rw [expectileScore_eq_negPart hX, expectileOneSidedOp_of_half_le P hle]
    exact linear_fixedPt_iff hα.1.ne'

end Contraction

/-! ### 3. Canonical expectile, existence/uniqueness, iteration, and law invariance -/

section ExpectileAPI

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Canonical univariate `α`-expectile of `X` under `P`, defined as the unique Banach fixed point
of `expectileOneSidedOp P α X` when `P` is a probability measure, `X` is `P`-integrable, and
`α ∈ Set.Ioo 0 1`, and returning `0` outside that regime. -/
noncomputable def expectile (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ := by
  classical
  exact if h : IsProbabilityMeasure P ∧ Integrable X P ∧ α ∈ Set.Ioo 0 1 then
    (@contractingWith_expectileOneSidedOp _ _ P h.1 α X h.2.1 h.2.2).fixedPoint
      (expectileOneSidedOp P α X)
  else 0

/-- Fixed-point unfolding of `PaperLib.ProbabilityTheory.expectile` in the well-posed regime. -/
theorem expectile_def {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X : Ω → ℝ}
    (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) :
    expectile P α X =
      (contractingWith_expectileOneSidedOp hX hα).fixedPoint (expectileOneSidedOp P α X) := by
  classical rw [expectile]; split_ifs with h <;> [rfl; exact False.elim (h ⟨‹_›, hX, hα⟩)]

/-- The canonical expectile is a fixed point of `expectileOneSidedOp P α X`. -/
theorem isFixedPt_expectileOneSidedOp_expectile {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) :
    Function.IsFixedPt (expectileOneSidedOp P α X) (expectile P α X) := by
  rw [expectile_def hX hα]
  exact (contractingWith_expectileOneSidedOp hX hα).fixedPoint_isFixedPt

/-- The canonical expectile satisfies the `IsExpectile` balance equation. -/
theorem isExpectile_expectile {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X : Ω → ℝ}
    (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) :
    IsExpectile P α X (expectile P α X) :=
  (isExpectile_iff_isFixedPt_expectileOneSidedOp hX hα _).mpr
    (isFixedPt_expectileOneSidedOp_expectile hX hα)

/-- Any solution `x` to `IsExpectile P α X x` equals `expectile P α X`. -/
theorem expectile_eq_of_isExpectile {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) {x : ℝ}
    (hx : IsExpectile P α X x) : expectile P α X = x := by
  rw [expectile_def hX hα]
  exact ((contractingWith_expectileOneSidedOp hX hα).fixedPoint_unique
    ((isExpectile_iff_isFixedPt_expectileOneSidedOp hX hα x).mp hx)).symm

/-- Characterization of `IsExpectile P α X x` as equality `x = expectile P α X`. -/
theorem isExpectile_iff_eq_expectile {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (x : ℝ) :
    IsExpectile P α X x ↔ x = expectile P α X :=
  ⟨fun hx ↦ (expectile_eq_of_isExpectile hX hα hx).symm,
    fun hx ↦ hx ▸ isExpectile_expectile hX hα⟩

/-- Existence and uniqueness of the `α`-expectile for an integrable random variable on a
probability space when `α ∈ Set.Ioo 0 1`. -/
theorem existsUnique_isExpectile {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X : Ω → ℝ}
    (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) : ∃! x : ℝ, IsExpectile P α X x :=
  ⟨expectile P α X, isExpectile_expectile hX hα,
    fun _ hx ↦ (expectile_eq_of_isExpectile hX hα hx).symm⟩

/-- Convergence of iterates of `expectileOneSidedOp P α X` from any starting point `x₀ : ℝ` to
`expectile P α X`. -/
theorem tendsto_iterate_expectileOneSidedOp {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (x₀ : ℝ) :
    Filter.Tendsto (fun n ↦ (expectileOneSidedOp P α X)^[n] x₀) Filter.atTop
      (nhds (expectile P α X)) := by
  rw [expectile_def hX hα]
  exact (contractingWith_expectileOneSidedOp hX hα).tendsto_iterate_fixedPoint x₀

/-- A priori geometric convergence rate for iterates of `expectileOneSidedOp P α X`. -/
theorem dist_iterate_expectileOneSidedOp_le {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (x₀ : ℝ) (n : ℕ) :
    dist ((expectileOneSidedOp P α X)^[n] x₀) (expectile P α X) ≤
      dist x₀ (expectileOneSidedOp P α X x₀) * (expectileOneSidedRate α : ℝ) ^ n /
        (1 - expectileOneSidedRate α) := by
  rw [expectile_def hX hα]
  exact (contractingWith_expectileOneSidedOp hX hα).apriori_dist_iterate_fixedPoint_le x₀ n

/-- A priori bound on the distance from any `x₀ : ℝ` to `expectile P α X`. -/
theorem dist_expectile_le {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X : Ω → ℝ}
    (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (x₀ : ℝ) :
    dist x₀ (expectile P α X) ≤
      dist x₀ (expectileOneSidedOp P α X x₀) / (1 - expectileOneSidedRate α) := by
  rw [expectile_def hX hα]
  exact (contractingWith_expectileOneSidedOp hX hα).dist_fixedPoint_le x₀

/-- Measure-level `α`-expectile of a measure `μ` on `ℝ`. -/
noncomputable def measureExpectile (μ : Measure ℝ) (α : ℝ) : ℝ := expectile μ α id

/-- Definitional equality for `PaperLib.ProbabilityTheory.measureExpectile`. -/
theorem measureExpectile_def (μ : Measure ℝ) (α : ℝ) :
    measureExpectile μ α = expectile μ α id := by rfl

private lemma expectileScore_map {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P)
    (α x : ℝ) : expectileScore (P.map X) α id x = expectileScore P α X x := by
  rw [expectileScore_apply, expectileScore_apply,
    integral_map hX (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map hX (Continuous.aestronglyMeasurable (by fun_prop))]
  simp

/-- Law-level reduction: for a `P`-integrable random variable `X` on a probability space and
`α ∈ Set.Ioo 0 1`, `expectile P α X` equals `measureExpectile (P.map X) α`. -/
theorem expectile_eq_measureExpectile_map {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) :
    expectile P α X = measureExpectile (P.map X) α := by
  rw [measureExpectile_def]
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hXm : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hscore : IsExpectile (P.map X) α id (expectile P α X) := by
    rw [isExpectile_iff_expectileScore_eq_zero, expectileScore_map hX.aemeasurable,
      ← isExpectile_iff_expectileScore_eq_zero]
    exact isExpectile_expectile hX hα
  exact (expectile_eq_of_isExpectile hXm hα hscore).symm

/-- An integrable random variable with law `μ` under a probability measure `P` has expectile equal
to `measureExpectile μ α` for every `α ∈ Set.Ioo 0 1`. -/
theorem expectile_eq_of_hasLaw {μ : Measure ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hlaw : HasLaw X μ P) (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    expectile P α X = measureExpectile μ α := by
  rw [expectile_eq_measureExpectile_map hX hα, hlaw.map_eq]

/-- Identically distributed integrable random variables on probability spaces have equal expectiles
for every `α ∈ Set.Ioo 0 1`. -/
theorem IdentDistrib.expectile_eq {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (h : IdentDistrib X Y P Q) (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    expectile P α X = expectile Q α Y := by
  have hY : Integrable Y Q :=
    (integrable_map_measure aestronglyMeasurable_id h.aemeasurable_snd).mp
      (h.map_eq ▸ (integrable_map_measure aestronglyMeasurable_id h.aemeasurable_fst).mpr hX)
  rw [expectile_eq_measureExpectile_map hX hα, expectile_eq_measureExpectile_map hY hα, h.map_eq]

/-- On a probability space, `expectile` of a `P`-integrable random variable is invariant under
`P`-almost-everywhere equality for every `α ∈ Set.Ioo 0 1`. -/
theorem expectile_congr_ae {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X Y : Ω → ℝ}
    (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (hXY : X =ᵐ[P] Y) :
    expectile P α X = expectile P α Y := by
  rw [expectile_eq_measureExpectile_map hX hα,
    expectile_eq_measureExpectile_map (hX.congr hXY) hα, Measure.map_congr hXY]

end ExpectileAPI

/-! ### 4. Score calculus, regularity, and sign characterizations -/

section ScoreCalculus

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma expectileScore_sub_eq_decomp {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (α : ℝ) {u v : ℝ} (huv : u ≤ v) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = v - u ∧
      expectileScore P α X u - expectileScore P α X v = α * a + (1 - α) * b := by
  let A : Ω → ℝ := fun ω ↦ (X ω - u)⁺ - (X ω - v)⁺
  let B : Ω → ℝ := fun ω ↦ (X ω - v)⁻ - (X ω - u)⁻
  have hA_int : Integrable A P := (integrable_posPart_sub hX u).sub (integrable_posPart_sub hX v)
  have hB_int : Integrable B P := (integrable_negPart_sub hX v).sub (integrable_negPart_sub hX u)
  have hAB : (fun ω ↦ A ω + B ω) = fun _ ↦ v - u := by
    ext ω
    have hu := posPart_sub_negPart (X ω - u)
    have hv := posPart_sub_negPart (X ω - v)
    dsimp [A, B]; linarith
  refine ⟨∫ ω, A ω ∂P, ∫ ω, B ω ∂P,
    integral_nonneg fun ω ↦ sub_nonneg.mpr (posPart_mono (sub_le_sub_left huv (X ω))),
    integral_nonneg fun ω ↦ sub_nonneg.mpr (negPart_anti (sub_le_sub_left huv (X ω))), ?_, ?_⟩
  · rw [← integral_add hA_int hB_int, hAB, integral_const, probReal_univ, one_smul]
  · rw [expectileScore_apply, expectileScore_apply,
      integral_sub (integrable_posPart_sub hX u) (integrable_posPart_sub hX v),
      integral_sub (integrable_negPart_sub hX v) (integrable_negPart_sub hX u)]
    ring

/-- Quantitative monotonicity gap for `expectileScore`: for `x ≤ y`,
`min α (1 - α) * (y - x) ≤ expectileScore P α X x - expectileScore P α X y`. -/
theorem expectileScore_sub_ge_of_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (α : ℝ) {x y : ℝ} (hxy : x ≤ y) :
    min α (1 - α) * (y - x) ≤ expectileScore P α X x - expectileScore P α X y := by
  obtain ⟨a, b, ha, hb, hab, hS⟩ := expectileScore_sub_eq_decomp hX α hxy
  rw [hS, ← hab, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) ha)
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hb)

/-- For `α ∈ Set.Icc 0 1`, `expectileScore P α X` is antitone. -/
theorem antitone_expectileScore {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    Antitone (expectileScore P α X) := by
  intro x y hxy
  have hgap := expectileScore_sub_ge_of_le hX α hxy
  have hmin : 0 ≤ min α (1 - α) := le_min hα.1 (sub_nonneg.mpr hα.2)
  linarith [mul_nonneg hmin (sub_nonneg.mpr hxy)]

/-- For `α ∈ Set.Ioo 0 1`, `expectileScore P α X` is strictly antitone. -/
theorem strictAnti_expectileScore {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictAnti (expectileScore P α X) := by
  intro x y hxy
  have hgap := expectileScore_sub_ge_of_le hX α hxy.le
  have hmin : 0 < min α (1 - α) := lt_min hα.1 (sub_pos.mpr hα.2)
  linarith [mul_pos hmin (sub_pos.mpr hxy)]

/-- `expectileScore P α X` is Lipschitz continuous with constant `max |α| |1 - α|`. -/
theorem lipschitzWith_expectileScore {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (α : ℝ) :
    LipschitzWith ⟨max |α| |1 - α|, by positivity⟩ (expectileScore P α X) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hle : ∀ u v : ℝ, u ≤ v →
      |expectileScore P α X u - expectileScore P α X v| ≤ max |α| |1 - α| * (v - u) := by
    intro u v huv
    obtain ⟨a, b, ha, hb, hab, hS⟩ := expectileScore_sub_eq_decomp hX α huv
    rw [hS]
    calc |α * a + (1 - α) * b|
        ≤ |α * a| + |(1 - α) * b| := abs_add_le _ _
      _ = |α| * a + |1 - α| * b := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ max |α| |1 - α| * a + max |α| |1 - α| * b :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hb)
      _ = max |α| |1 - α| * (v - u) := by rw [← mul_add, hab]
  rw [Real.dist_eq, Real.dist_eq]
  change |expectileScore P α X x - expectileScore P α X y| ≤ max |α| |1 - α| * |x - y|
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hle x y hxy
  · rw [abs_sub_comm (expectileScore P α X x), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle y x hyx

/-- For `α ∈ Set.Icc 0 1`, `expectileScore P α X` is `1`-Lipschitz. -/
theorem lipschitzWith_one_expectileScore {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    LipschitzWith 1 (expectileScore P α X) := by
  refine (lipschitzWith_expectileScore hX α).weaken (NNReal.coe_le_coe.mp ?_)
  change max |α| |1 - α| ≤ 1
  exact max_le (abs_le.mpr ⟨by linarith [hα.1], hα.2⟩)
    (abs_le.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩)

/-- `expectileScore P α X` is continuous on `ℝ`. -/
theorem continuous_expectileScore {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (α : ℝ) : Continuous (expectileScore P α X) :=
  (lipschitzWith_expectileScore hX α).continuous

/-- On a probability space, for a `P`-integrable random variable `X`, `expectileScore P α X x` is
nondecreasing in the asymmetry level `α`. -/
theorem expectileScore_le_of_le {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α β : ℝ} (hαβ : α ≤ β) (x : ℝ) :
    expectileScore P α X x ≤ expectileScore P β X x := by
  have hsum : (∫ ω, (X ω - x)⁺ ∂P) + ∫ ω, (X ω - x)⁻ ∂P = ∫ ω, |X ω - x| ∂P := by
    rw [← integral_add (integrable_posPart_sub hX x) (integrable_negPart_sub hX x)]
    congr 1; ext ω; exact posPart_add_negPart (X ω - x)
  have habs_nn : 0 ≤ ∫ ω, |X ω - x| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  have hdiff : expectileScore P β X x - expectileScore P α X x =
      (β - α) * ∫ ω, |X ω - x| ∂P := by
    rw [expectileScore_apply, expectileScore_apply, ← hsum]
    ring
  linarith [mul_nonneg (sub_nonneg.mpr hαβ) habs_nn]

private lemma expectileScore_expectile {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) :
    expectileScore P α X (expectile P α X) = 0 :=
  isExpectile_iff_expectileScore_eq_zero.mp (isExpectile_expectile hX hα)

/-- `x ≤ expectile P α X` iff `0 ≤ expectileScore P α X x`. -/
theorem le_expectile_iff_nonneg_expectileScore {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (x : ℝ) :
    x ≤ expectile P α X ↔ 0 ≤ expectileScore P α X x := by
  simpa only [expectileScore_expectile hX hα] using
    ((strictAnti_expectileScore hX hα).le_iff_ge (a := expectile P α X) (b := x)).symm

/-- `expectile P α X ≤ x` iff `expectileScore P α X x ≤ 0`. -/
theorem expectile_le_iff_nonpos_expectileScore {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (x : ℝ) :
    expectile P α X ≤ x ↔ expectileScore P α X x ≤ 0 := by
  simpa only [expectileScore_expectile hX hα] using
    ((strictAnti_expectileScore hX hα).le_iff_ge (a := x) (b := expectile P α X)).symm

/-- `x < expectile P α X` iff `0 < expectileScore P α X x`. -/
theorem lt_expectile_iff_pos_expectileScore {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (x : ℝ) :
    x < expectile P α X ↔ 0 < expectileScore P α X x := by
  simpa only [expectileScore_expectile hX hα] using
    ((strictAnti_expectileScore hX hα).lt_iff_gt (a := expectile P α X) (b := x)).symm

/-- `expectile P α X < x` iff `expectileScore P α X x < 0`. -/
theorem expectile_lt_iff_neg_expectileScore {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (x : ℝ) :
    expectile P α X < x ↔ expectileScore P α X x < 0 := by
  simpa only [expectileScore_expectile hX hα] using
    ((strictAnti_expectileScore hX hα).lt_iff_gt (a := x) (b := expectile P α X)).symm

end ScoreCalculus

/-! ### 5. Symmetry, equivariance, monotonicity, and additivity regimes -/

section OrderCoherence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At `α = 1 / 2`, the expectile recovers the expectation `∫ ω, X ω ∂P`. -/
theorem expectile_half {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) : expectile P (1 / 2) X = ∫ ω, X ω ∂P := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hfix : Function.IsFixedPt (expectileOneSidedOp P (1 / 2) X) (∫ ω, X ω ∂P) := by
    rw [Function.IsFixedPt, expectileOneSidedOp_half]
  exact expectile_eq_of_isExpectile hX hhalf
    ((isExpectile_iff_isFixedPt_expectileOneSidedOp hX hhalf _).mpr hfix)

/-- Constant preservation: the `α`-expectile of a constant `c` equals `c`. -/
theorem expectile_const (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (c : ℝ) : expectile P α (fun _ ↦ c) = c := by
  refine expectile_eq_of_isExpectile (integrable_const c) hα ?_
  simp [isExpectile_iff]

/-- The `α`-expectile of `0` vanishes on a probability space. -/
theorem expectile_zero (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) : expectile P α 0 = 0 :=
  expectile_const P hα 0

/-- Cash-translation equivariance: `expectile P α (fun ω ↦ X ω + c) = expectile P α X + c`. -/
theorem expectile_add_const {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X : Ω → ℝ}
    (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) (c : ℝ) :
    expectile P α (fun ω ↦ X ω + c) = expectile P α X + c := by
  have hXc : Integrable (fun ω ↦ X ω + c) P := by
    simpa only [Pi.add_def] using hX.add (integrable_const c)
  refine expectile_eq_of_isExpectile hXc hα ?_
  have hsub : ∀ ω, (X ω + c) - (expectile P α X + c) = X ω - expectile P α X := fun _ ↦ by ring
  simpa only [isExpectile_iff, hsub] using isExpectile_expectile hX hα

/-- Positive homogeneity: `expectile P α (c • X) = c * expectile P α X` for `0 ≤ c`. -/
theorem expectile_const_smul_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {X : Ω → ℝ} (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) {c : ℝ} (hc : 0 ≤ c) :
    expectile P α (c • X) = c * expectile P α X := by
  refine expectile_eq_of_isExpectile (hX.smul c) hα ?_
  have hpos : (fun ω ↦ ((c • X) ω - c * expectile P α X)⁺) =
      fun ω ↦ c * (X ω - expectile P α X)⁺ := by
    ext ω
    rw [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    rcases le_total (X ω - expectile P α X) 0 with hu | hu
    · rw [posPart_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hc hu), posPart_eq_zero.mpr hu,
        mul_zero]
    · rw [posPart_eq_self.mpr (mul_nonneg hc hu), posPart_eq_self.mpr hu]
  have hneg : (fun ω ↦ ((c • X) ω - c * expectile P α X)⁻) =
      fun ω ↦ c * (X ω - expectile P α X)⁻ := by
    ext ω
    rw [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    rcases le_total (X ω - expectile P α X) 0 with hu | hu
    · rw [negPart_eq_neg.mpr (mul_nonpos_of_nonneg_of_nonpos hc hu), negPart_eq_neg.mpr hu]
      ring
    · rw [negPart_eq_zero.mpr (mul_nonneg hc hu), negPart_eq_zero.mpr hu, mul_zero]
  rw [isExpectile_iff, hpos, hneg, integral_const_mul, integral_const_mul,
    mul_left_comm α c, mul_left_comm (1 - α) c, isExpectile_iff.mp (isExpectile_expectile hX hα)]

/-- Sign-reflection duality: `expectile P α (-X) = -expectile P (1 - α) X`. -/
theorem expectile_neg {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X : Ω → ℝ}
    (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) :
    expectile P α (-X) = -expectile P (1 - α) X := by
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  refine expectile_eq_of_isExpectile hX.neg hα ?_
  have hpos : (fun ω ↦ ((-X) ω - -expectile P (1 - α) X)⁺) =
      fun ω ↦ (X ω - expectile P (1 - α) X)⁻ := by
    ext ω
    rw [Pi.neg_apply, show -X ω - -expectile P (1 - α) X = -(X ω - expectile P (1 - α) X) by ring,
      posPart_neg]
  have hneg : (fun ω ↦ ((-X) ω - -expectile P (1 - α) X)⁻) =
      fun ω ↦ (X ω - expectile P (1 - α) X)⁺ := by
    ext ω
    rw [Pi.neg_apply, show -X ω - -expectile P (1 - α) X = -(X ω - expectile P (1 - α) X) by ring,
      negPart_neg]
  rw [isExpectile_iff, hpos, hneg]
  have he := isExpectile_iff.mp (isExpectile_expectile hX h1α)
  rw [sub_sub_cancel] at he
  exact he.symm

/-- Almost-everywhere monotonicity of `expectile`. -/
theorem expectile_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (hα : α ∈ Set.Ioo 0 1) (hXY : X ≤ᵐ[P] Y) :
    expectile P α X ≤ expectile P α Y := by
  rw [expectile_le_iff_nonpos_expectileScore hX hα]
  set eY := expectile P α Y
  have hpos_le : ∫ ω, (X ω - eY)⁺ ∂P ≤ ∫ ω, (Y ω - eY)⁺ ∂P :=
    integral_mono_ae (integrable_posPart_sub hX eY) (integrable_posPart_sub hY eY)
      (hXY.mono fun ω hω ↦ posPart_mono (sub_le_sub_right hω eY))
  have hneg_le : ∫ ω, (Y ω - eY)⁻ ∂P ≤ ∫ ω, (X ω - eY)⁻ ∂P :=
    integral_mono_ae (integrable_negPart_sub hY eY) (integrable_negPart_sub hX eY)
      (hXY.mono fun ω hω ↦ negPart_anti (sub_le_sub_right hω eY))
  have hS : expectileScore P α X eY ≤ expectileScore P α Y eY := by
    rw [expectileScore_apply, expectileScore_apply]
    exact sub_le_sub (mul_le_mul_of_nonneg_left hpos_le hα.1.le)
      (mul_le_mul_of_nonneg_left hneg_le (sub_pos.mpr hα.2).le)
  exact hS.trans_eq (isExpectile_iff_expectileScore_eq_zero.mp (isExpectile_expectile hY hα))

/-- Monotonicity in the asymmetry level `α`: `α ≤ β → expectile P α X ≤ expectile P β X`. -/
theorem expectile_mono_alpha {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α β : ℝ} (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hαβ : α ≤ β) : expectile P α X ≤ expectile P β X := by
  rw [expectile_le_iff_nonpos_expectileScore hX hα]
  exact (expectileScore_le_of_le hX hαβ _).trans_eq
    (isExpectile_iff_expectileScore_eq_zero.mp (isExpectile_expectile hX hβ))

/-- For `α ≤ 1 / 2`, the expectile is bounded above by the mean `∫ ω, X ω ∂P`. -/
theorem expectile_le_integral {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hα_le : α ≤ 1 / 2) :
    expectile P α X ≤ ∫ ω, X ω ∂P :=
  (expectile_mono_alpha hX hα (by norm_num) hα_le).trans_eq (expectile_half hX)

/-- For `1 / 2 ≤ α`, the expectile bounds the mean `∫ ω, X ω ∂P` from above. -/
theorem integral_le_expectile {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hα_ge : 1 / 2 ≤ α) :
    ∫ ω, X ω ∂P ≤ expectile P α X :=
  (expectile_half hX).symm.trans_le (expectile_mono_alpha hX (by norm_num) hα hα_ge)

/-- Subadditivity of `expectile` for `1 / 2 ≤ α`. -/
theorem expectile_add_le {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (hα : α ∈ Set.Ioo 0 1) (hα_ge : 1 / 2 ≤ α) :
    expectile P α (X + Y) ≤ expectile P α X + expectile P α Y := by
  set eX := expectile P α X
  set eY := expectile P α Y
  rw [expectile_le_iff_nonpos_expectileScore (hX.add hY) hα, expectileScore_eq_posPart (hX.add hY)]
  have hpt : ∀ ω, ((X + Y) ω - (eX + eY))⁺ ≤ (X ω - eX)⁺ + (Y ω - eY)⁺ := fun ω ↦ by
    rw [Pi.add_apply, show X ω + Y ω - (eX + eY) = (X ω - eX) + (Y ω - eY) by ring, posPart_def]
    exact sup_le (add_le_add (le_posPart (X ω - eX)) (le_posPart (Y ω - eY)))
      (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
  have hint : ∫ ω, ((X + Y) ω - (eX + eY))⁺ ∂P ≤
      (∫ ω, (X ω - eX)⁺ ∂P) + ∫ ω, (Y ω - eY)⁺ ∂P := by
    rw [← integral_add (integrable_posPart_sub hX eX) (integrable_posPart_sub hY eY)]
    exact integral_mono (integrable_posPart_sub (hX.add hY) (eX + eY))
      ((integrable_posPart_sub hX eX).add (integrable_posPart_sub hY eY)) hpt
  have hmean : (∫ ω, (X + Y) ω ∂P) - (eX + eY) =
      ((∫ ω, X ω ∂P) - eX) + ((∫ ω, Y ω ∂P) - eY) := by
    rw [show (∫ ω, (X + Y) ω ∂P) = ∫ ω, X ω ∂P + ∫ ω, Y ω ∂P from integral_add hX hY]; ring
  have hsX : (1 - α) * ((∫ ω, X ω ∂P) - eX) + (2 * α - 1) * ∫ ω, (X ω - eX)⁺ ∂P = 0 := by
    rw [← expectileScore_eq_posPart hX]
    exact isExpectile_iff_expectileScore_eq_zero.mp (isExpectile_expectile hX hα)
  have hsY : (1 - α) * ((∫ ω, Y ω ∂P) - eY) + (2 * α - 1) * ∫ ω, (Y ω - eY)⁺ ∂P = 0 := by
    rw [← expectileScore_eq_posPart hY]
    exact isExpectile_iff_expectileScore_eq_zero.mp (isExpectile_expectile hY hα)
  rw [hmean]
  nlinarith [mul_le_mul_of_nonneg_left hint (by linarith : 0 ≤ 2 * α - 1)]

/-- Superadditivity of `expectile` for `α ≤ 1 / 2`. -/
theorem le_expectile_add {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X Y : Ω → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P) (hα : α ∈ Set.Ioo 0 1) (hα_le : α ≤ 1 / 2) :
    expectile P α X + expectile P α Y ≤ expectile P α (X + Y) := by
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hsub := expectile_add_le hX.neg hY.neg h1α (by linarith)
  rw [← neg_add, expectile_neg (hX.add hY) h1α, expectile_neg hX h1α, expectile_neg hY h1α,
    sub_sub_cancel] at hsub
  linarith

/-- Almost-sure lower bound: `(∀ᵐ ω ∂P, a ≤ X ω) → a ≤ expectile P α X`. -/
theorem le_expectile_of_ae_le {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X : Ω → ℝ}
    (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) {a : ℝ} (ha : ∀ᵐ ω ∂P, a ≤ X ω) :
    a ≤ expectile P α X :=
  (expectile_const P hα a).symm.trans_le (expectile_mono_ae (integrable_const a) hX hα ha)

/-- Almost-sure upper bound: `(∀ᵐ ω ∂P, X ω ≤ b) → expectile P α X ≤ b`. -/
theorem expectile_le_of_ae_le {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X : Ω → ℝ}
    (hX : Integrable X P) (hα : α ∈ Set.Ioo 0 1) {b : ℝ} (hb : ∀ᵐ ω ∂P, X ω ≤ b) :
    expectile P α X ≤ b :=
  (expectile_mono_ae hX (integrable_const b) hα hb).trans_eq (expectile_const P hα b)

end OrderCoherence

/-! ### 6. Concrete Bernoulli(1/2) witnesses on `Fin 2` -/

section Witnesses

private lemma isProbabilityMeasure_uniformOn_fin2 :
    IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 2))) :=
  isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

private lemma integrable_uniformOn_fin2 (f : Fin 2 → ℝ) :
    Integrable f (uniformOn (Set.univ : Set (Fin 2))) := by
  simpa only [Finset.coe_univ] using Finset.integrable_uniformOn_finset Finset.univ f

private lemma integral_uniformOn_fin2 (f : Fin 2 → ℝ) :
    ∫ ω, f ω ∂uniformOn (Set.univ : Set (Fin 2)) = (f 0 + f 1) / 2 := by
  rw [TauCeti.Probability.integral_uniformOn_univ]
  simp [Fin.sum_univ_two, smul_eq_mul]
  ring

/-- Closed-form expectile on symmetric Bernoulli `![0, 1]` under `uniformOn Set.univ`: for every
`α ∈ Set.Ioo 0 1`, `expectile (uniformOn Set.univ) α ![0, 1] = α`. -/
theorem expectile_uniformOn_fin2_zero_one {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    expectile (uniformOn (Set.univ : Set (Fin 2))) α ![0, 1] = α := by
  let _ := isProbabilityMeasure_uniformOn_fin2
  refine expectile_eq_of_isExpectile (integrable_uniformOn_fin2 _) hα ?_
  rw [isExpectile_iff, integral_uniformOn_fin2, integral_uniformOn_fin2]
  have h0 : (0 - α)⁺ = 0 := posPart_eq_zero.mpr (by linarith [hα.1])
  have h1 : (1 - α)⁺ = 1 - α := posPart_eq_self.mpr (by linarith [hα.2])
  have h2 : (0 - α)⁻ = α := by rw [zero_sub, negPart_neg, posPart_eq_self.mpr hα.1.le]
  have h3 : (1 - α)⁻ = 0 := negPart_eq_zero.mpr (by linarith [hα.2])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, h2, h3]
  ring

/-- Closed-form expectile on symmetric Bernoulli `![1, 0]` under `uniformOn Set.univ`: for every
`α ∈ Set.Ioo 0 1`, `expectile (uniformOn Set.univ) α ![1, 0] = α`. -/
theorem expectile_uniformOn_fin2_one_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    expectile (uniformOn (Set.univ : Set (Fin 2))) α ![1, 0] = α := by
  let _ := isProbabilityMeasure_uniformOn_fin2
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have heq : (![1, 0] : Fin 2 → ℝ) = fun ω ↦ (-![0, 1]) ω + 1 := by
    ext i; fin_cases i <;> simp
  rw [heq, expectile_add_const (integrable_uniformOn_fin2 _).neg hα 1,
    expectile_neg (integrable_uniformOn_fin2 _) hα, expectile_uniformOn_fin2_zero_one h1α]
  ring

/-- Explicit computation at `α = 1 / 4` on `uniformOn Set.univ` with `X := ![0, 1]`. -/
theorem expectile_uniformOn_fin2_quarter :
    expectile (uniformOn (Set.univ : Set (Fin 2))) (1 / 4) ![0, 1] = 1 / 4 :=
  expectile_uniformOn_fin2_zero_one (by norm_num)

/-- Explicit computation at `α = 3 / 4` on `uniformOn Set.univ` with `X := ![0, 1]`. -/
theorem expectile_uniformOn_fin2_three_quarters :
    expectile (uniformOn (Set.univ : Set (Fin 2))) (3 / 4) ![0, 1] = 3 / 4 :=
  expectile_uniformOn_fin2_zero_one (by norm_num)

/-- Strict ordering witness on `Fin 2`: the `1 / 4`-expectile is strictly below the mean, which
is strictly below the `3 / 4`-expectile. -/
theorem expectile_strict_ordering_uniformOn_fin2 :
    let P := uniformOn (Set.univ : Set (Fin 2))
    expectile P (1 / 4) ![0, 1] < ∫ ω, ![0, 1] ω ∂P ∧
      ∫ ω, ![0, 1] ω ∂P < expectile P (3 / 4) ![0, 1] := by
  dsimp only
  rw [expectile_uniformOn_fin2_quarter, expectile_uniformOn_fin2_three_quarters,
    integral_uniformOn_fin2]
  norm_num

/-- Strict subadditivity (non-linearity) witness on `Fin 2` at `α = 3 / 4` with `X := ![0, 1]`
and `Y := ![1, 0]`. -/
theorem expectile_add_lt_uniformOn_fin2 :
    let P := uniformOn (Set.univ : Set (Fin 2))
    expectile P (3 / 4) (![0, 1] + ![1, 0]) <
      expectile P (3 / 4) ![0, 1] + expectile P (3 / 4) ![1, 0] := by
  let _ := isProbabilityMeasure_uniformOn_fin2
  dsimp only
  have hsum : (![0, 1] + ![1, 0] : Fin 2 → ℝ) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp
  rw [hsum, expectile_const _ (by norm_num), expectile_uniformOn_fin2_three_quarters,
    expectile_uniformOn_fin2_one_zero (by norm_num)]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory
