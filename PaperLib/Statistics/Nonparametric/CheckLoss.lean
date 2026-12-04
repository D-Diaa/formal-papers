/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Statistics.CoinBetting.MixtureMartingale

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Check Loss, Knight's Identity, and Quantile Excess Risk

Univariate check (pinball) loss `ProbabilityTheory.checkLoss`, Knight's subgradient decomposition
with remainder `ProbabilityTheory.knightRemainder`, convex ray increment lower bounds on real
vector spaces, and centered quantile excess risk `ProbabilityTheory.quantileExcessRisk` with CDF
integral representation and local/global quadratic curvature bounds under Lebesgue density bounds.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ProbabilityTheory.checkLoss`: pinball loss `ρ_τ(u) = u * (τ - 1_{u < 0})`.
* `ProbabilityTheory.knightRemainder`: Knight's nonnegative piecewise-linear remainder `R(u, δ)`.
* `ProbabilityTheory.quantileExcessRisk`: centered quantile excess risk
  `∫ u, (checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)) ∂μ`.

## Main results

* `ProbabilityTheory.checkLoss_eq_max`, `ProbabilityTheory.checkLoss_eq_linear_add_abs`,
  `ProbabilityTheory.convexOn_checkLoss`, `ProbabilityTheory.abs_checkLoss_sub_le`,
  `ProbabilityTheory.abs_checkLoss_sub_le_abs`: closed-form representations, continuity,
  measurability, convexity, and sharp Lipschitz regularity of `ProbabilityTheory.checkLoss`.
* `ProbabilityTheory.checkLoss_sub_eq_knight`, `ProbabilityTheory.knightRemainder_eq_checkLoss`,
  `ProbabilityTheory.knightRemainder_eq_intervalIntegral`,
  `ProbabilityTheory.integral_knightRemainder_volume`: Knight's subgradient identity, oriented
  interval-integral formula, Lebesgue integral `δ ^ 2 / 2`, and convexity in `δ`.
* `ProbabilityTheory.div_mul_le_of_convexOn`, `ProbabilityTheory.div_mul_le_sub_of_convexOn`:
  convex ray ratio and increment lower bounds on real vector spaces.
* `ProbabilityTheory.quantileExcessRisk_eq_knight`,
  `ProbabilityTheory.quantileExcessRisk_eq_integral_cdf`,
  `ProbabilityTheory.quantileExcessRisk_nonneg_of_Iio_le_of_le_Iic`,
  `ProbabilityTheory.quantileExcessRisk_ge_quadratic_of_restrict_le`,
  `ProbabilityTheory.quantileExcessRisk_ge_min_of_restrict_le`,
  `ProbabilityTheory.quantileExcessRisk_le_quadratic_of_restrict_le`,
  `ProbabilityTheory.quantileExcessRisk_ge_quadratic_of_withDensity`,
  `ProbabilityTheory.quantileExcessRisk_ge_min_of_withDensity`,
  `ProbabilityTheory.quantileExcessRisk_le_quadratic_of_withDensity`: moment-free integrability,
  expectation Knight and CDF integral formulas, and local/global quadratic curvature bounds.
* `ProbabilityTheory.quantileExcessRisk_uniformIccMeasure_one_half`,
  `ProbabilityTheory.quantileExcessRisk_dirac_zero_one_half`,
  `ProbabilityTheory.exists_dirac_zero_quantileExcessRisk_gt_quadratic`: exact quadratic curvature
  witness on `ProbabilityTheory.uniformIccMeasure (-1) 1` and atomic `Measure.dirac 0`
  counterexample.

## References

* R. Koenker and G. Bassett, *Regression Quantiles*, Econometrica **46** (1978), no. 1, 33–50,
  doi:10.2307/1913643.
* K. Knight, *Limiting distributions for $L_1$ regression estimators under general conditions*,
  Ann. Statist. **26** (1998), no. 2, 755–770, doi:10.1214/aos/1028144858.
* R. Koenker, *Quantile Regression*, Econometric Society Monographs **38**, Cambridge University
  Press, 2005, doi:10.1017/cbo9780511754098.

## Tags

check loss, pinball loss, Knight identity, quantile excess risk, nonparametric statistics
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Check Loss, Piecewise-Linear Convexity, and Sharp Lipschitz Bounds -/

section CheckLoss

/-- The univariate check (pinball) loss `ρ_τ(u) = u * (τ - 1_{u < 0})`. -/
@[expose] noncomputable def checkLoss (τ u : ℝ) : ℝ :=
  u * (τ - if u < 0 then 1 else 0)

/-- Function-level unfolding lemma for `ProbabilityTheory.checkLoss`. -/
lemma checkLoss_def (τ : ℝ) :
    checkLoss τ = fun u ↦ u * (τ - if u < 0 then 1 else 0) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.checkLoss`. -/
@[grind =]
lemma checkLoss_apply (τ u : ℝ) : checkLoss τ u = u * (τ - if u < 0 then 1 else 0) := rfl

/-- On `[0, ∞)`, `ProbabilityTheory.checkLoss τ u` equals `τ * u`. -/
lemma checkLoss_of_nonneg {τ u : ℝ} (hu : 0 ≤ u) : checkLoss τ u = τ * u := by
  rw [checkLoss_apply, ite_eq_right (not_lt.mpr hu)]
  ring

/-- On `(-∞, 0)`, `ProbabilityTheory.checkLoss τ u` equals `(τ - 1) * u`. -/
lemma checkLoss_of_neg {τ u : ℝ} (hu : u < 0) : checkLoss τ u = (τ - 1) * u := by
  rw [checkLoss_apply, ite_eq_left hu]
  ring

/-- On `(-∞, 0]`, `ProbabilityTheory.checkLoss τ u` equals `(τ - 1) * u`. -/
lemma checkLoss_of_nonpos {τ u : ℝ} (hu : u ≤ 0) : checkLoss τ u = (τ - 1) * u := by
  rcases hu.eq_or_lt with rfl | hlt
  · simp [checkLoss_apply]
  · exact checkLoss_of_neg hlt

/-- At zero residual, `ProbabilityTheory.checkLoss τ 0` vanishes for every `τ : ℝ`. -/
@[simp, grind =]
lemma checkLoss_zero_right (τ : ℝ) : checkLoss τ 0 = 0 := by
  simp [checkLoss_apply]

/-- Closed-form maximum representation `ρ_τ(u) = max (τ * u) ((τ - 1) * u)`. -/
theorem checkLoss_eq_max (τ u : ℝ) : checkLoss τ u = max (τ * u) ((τ - 1) * u) := by
  rcases le_or_gt 0 u with hu | hu
  · rw [checkLoss_of_nonneg hu, max_eq_left]
    nlinarith
  · rw [checkLoss_of_neg hu, max_eq_right]
    nlinarith

/-- Decomposition `ρ_τ(u) = (τ - 1 / 2) * u + |u| / 2` valid for all `τ, u : ℝ`. -/
theorem checkLoss_eq_linear_add_abs (τ u : ℝ) :
    checkLoss τ u = (τ - 1 / 2) * u + |u| / 2 := by
  rcases le_or_gt 0 u with hu | hu
  · rw [checkLoss_of_nonneg hu, abs_of_nonneg hu]
    ring
  · rw [checkLoss_of_neg hu, abs_of_neg hu]
    ring

/-- At `τ = 0`, `ProbabilityTheory.checkLoss 0 u = max 0 (-u)`. -/
lemma checkLoss_zero_left (u : ℝ) : checkLoss 0 u = max 0 (-u) := by
  simpa using checkLoss_eq_max 0 u

/-- At `τ = 1`, `ProbabilityTheory.checkLoss 1 u = max u 0`. -/
lemma checkLoss_one_left (u : ℝ) : checkLoss 1 u = max u 0 := by
  simpa using checkLoss_eq_max 1 u

/-- At `τ = 1 / 2`, `ProbabilityTheory.checkLoss (1 / 2) u = |u| / 2`. -/
lemma checkLoss_one_half_left (u : ℝ) : checkLoss (1 / 2) u = |u| / 2 := by
  rw [checkLoss_eq_linear_add_abs]
  ring

/-- Reflection symmetry `checkLoss (1 - τ) (-u) = checkLoss τ u`. -/
theorem checkLoss_symm (τ u : ℝ) : checkLoss (1 - τ) (-u) = checkLoss τ u := by
  rw [checkLoss_eq_max, checkLoss_eq_max, show (1 - τ) * -u = (τ - 1) * u by ring,
    show (1 - τ - 1) * -u = τ * u by ring, max_comm]

/-- Positive homogeneity of `ProbabilityTheory.checkLoss` for `0 ≤ c`. -/
theorem checkLoss_mul_of_nonneg (τ : ℝ) {c : ℝ} (hc : 0 ≤ c) (u : ℝ) :
    checkLoss τ (c * u) = c * checkLoss τ u := by
  rw [checkLoss_eq_max, checkLoss_eq_max, show τ * (c * u) = c * (τ * u) by ring,
    show (τ - 1) * (c * u) = c * ((τ - 1) * u) by ring, mul_max_of_nonneg _ _ hc]

/-- Nonnegativity `0 ≤ checkLoss τ u` for `τ ∈ [0, 1]`. -/
theorem checkLoss_nonneg {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (u : ℝ) : 0 ≤ checkLoss τ u := by
  rcases le_or_gt 0 u with hu | hu
  · rw [checkLoss_of_nonneg hu]
    exact mul_nonneg hτ.1 hu
  · rw [checkLoss_of_neg hu]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hτ.2) hu.le

/-- Joint continuity of `(τ, u) ↦ ProbabilityTheory.checkLoss τ u` on `ℝ × ℝ`. -/
@[fun_prop]
theorem continuous_uncurry_checkLoss : Continuous (Function.uncurry checkLoss) := by
  have heq : Function.uncurry checkLoss = fun p : ℝ × ℝ ↦ max (p.1 * p.2) ((p.1 - 1) * p.2) := by
    ext ⟨τ, u⟩
    exact checkLoss_eq_max τ u
  rw [heq]
  exact (continuous_fst.mul continuous_snd).max
    ((continuous_fst.sub continuous_const).mul continuous_snd)

/-- Continuity of `u ↦ ProbabilityTheory.checkLoss τ u` on `ℝ` for every `τ : ℝ`. -/
@[fun_prop]
theorem continuous_checkLoss (τ : ℝ) : Continuous (checkLoss τ) :=
  continuous_uncurry_checkLoss.comp (continuous_const.prodMk continuous_id)

/-- Joint Borel measurability of `(τ, u) ↦ ProbabilityTheory.checkLoss τ u` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_checkLoss : Measurable (Function.uncurry checkLoss) :=
  continuous_uncurry_checkLoss.measurable

/-- Borel measurability of `u ↦ ProbabilityTheory.checkLoss τ u` on `ℝ` for every `τ : ℝ`. -/
@[fun_prop]
theorem measurable_checkLoss (τ : ℝ) : Measurable (checkLoss τ) :=
  (continuous_checkLoss τ).measurable

/-- Convexity of `u ↦ ProbabilityTheory.checkLoss τ u` on `ℝ` for every `τ : ℝ`. -/
theorem convexOn_checkLoss (τ : ℝ) : ConvexOn ℝ Set.univ (checkLoss τ) := by
  rw [funext (checkLoss_eq_max τ)]
  exact ((LinearMap.mulLeft ℝ τ).convexOn convex_univ).sup
    ((LinearMap.mulLeft ℝ (τ - 1)).convexOn convex_univ)

/-- Sharp global Lipschitz bound `|checkLoss τ u - checkLoss τ v| ≤ max τ (1 - τ) * |u - v|`. -/
theorem abs_checkLoss_sub_le (τ u v : ℝ) :
    |checkLoss τ u - checkLoss τ v| ≤ max τ (1 - τ) * |u - v| := by
  have hmax : ∀ x y : ℝ, checkLoss τ x - checkLoss τ y ≤ max τ (1 - τ) * |x - y| := fun x y ↦ by
    rw [checkLoss_eq_max, checkLoss_eq_max, sub_le_iff_le_add]
    refine max_le ?_ ?_
    · have hτ : τ * (x - y) ≤ max τ (1 - τ) * |x - y| :=
        (le_abs_self _).trans ((abs_mul τ (x - y)).trans_le (mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [le_max_right τ (1 - τ)], le_max_left _ _⟩) (abs_nonneg _)))
      linarith [le_max_left (τ * y) ((τ - 1) * y)]
    · have hτ1 : (τ - 1) * (x - y) ≤ max τ (1 - τ) * |x - y| :=
        (le_abs_self _).trans ((abs_mul (τ - 1) (x - y)).trans_le (mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [le_max_right τ (1 - τ)],
            by linarith [le_max_left τ (1 - τ)]⟩) (abs_nonneg _)))
      linarith [le_max_right (τ * y) ((τ - 1) * y)]
  exact abs_sub_le_iff.mpr ⟨hmax u v, by simpa [abs_sub_comm] using hmax v u⟩

/-- Uniform `1`-Lipschitz bound for `ProbabilityTheory.checkLoss` when `τ ∈ [0, 1]`. -/
theorem abs_checkLoss_sub_le_abs {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (u v : ℝ) :
    |checkLoss τ u - checkLoss τ v| ≤ |u - v| :=
  (abs_checkLoss_sub_le τ u v).trans
    (by simpa using mul_le_mul_of_nonneg_right (max_le hτ.2 (by linarith [hτ.1])) (abs_nonneg _))

end CheckLoss

/-! ### Knight's Subgradient Identity and Integral Remainder -/

section KnightIdentity

/-- Knight's nonnegative piecewise-linear remainder `R(u, δ)`. -/
@[expose] noncomputable def knightRemainder (u δ : ℝ) : ℝ :=
  if 0 ≤ δ then (if 0 ≤ u ∧ u < δ then δ - u else 0)
  else (if δ ≤ u ∧ u < 0 then u - δ else 0)

/-- Unfolding lemma for `ProbabilityTheory.knightRemainder`. -/
lemma knightRemainder_def (u δ : ℝ) :
    knightRemainder u δ =
      if 0 ≤ δ then (if 0 ≤ u ∧ u < δ then δ - u else 0)
      else (if δ ≤ u ∧ u < 0 then u - δ else 0) := rfl

/-- At shift `δ = 0`, `ProbabilityTheory.knightRemainder u 0` vanishes identically. -/
@[simp, grind =]
lemma knightRemainder_zero_right (u : ℝ) : knightRemainder u 0 = 0 := by
  rw [knightRemainder_def, ite_eq_left le_rfl, ite_eq_right (fun h ↦ not_lt_of_ge h.1 h.2)]

/-- At `u = 0`, `ProbabilityTheory.knightRemainder 0 δ` equals `max δ 0`. -/
@[simp, grind =]
lemma knightRemainder_zero_left (δ : ℝ) : knightRemainder 0 δ = max δ 0 := by
  rw [knightRemainder_def]
  rcases lt_trichotomy δ 0 with hδ | rfl | hδ
  · rw [ite_eq_right (not_le.mpr hδ), ite_eq_right (fun h ↦ lt_irrefl 0 h.2), max_eq_right hδ.le]
  · simp
  · rw [ite_eq_left hδ.le, ite_eq_left ⟨le_rfl, hδ⟩, sub_zero, max_eq_left hδ.le]

/-- **Knight's Identity**: `checkLoss τ (u - δ) - checkLoss τ u = -δ * (τ - 1_{u < 0}) + R(u, δ)`.
-/
theorem checkLoss_sub_eq_knight (τ u δ : ℝ) :
    checkLoss τ (u - δ) - checkLoss τ u =
      -δ * (τ - if u < 0 then 1 else 0) + knightRemainder u δ := by
  rw [knightRemainder_def]
  by_cases hδ : 0 ≤ δ
  · rw [ite_eq_left hδ]
    by_cases hu : u < 0
    · rw [ite_eq_left hu, ite_eq_right (fun h ↦ not_le_of_gt hu h.1),
        checkLoss_of_neg (by linarith), checkLoss_of_neg hu]
      ring
    · have hu' : 0 ≤ u := not_lt.mp hu
      rw [ite_eq_right hu, checkLoss_of_nonneg hu']
      by_cases huδ : u < δ
      · rw [ite_eq_left ⟨hu', huδ⟩, checkLoss_of_neg (sub_lt_zero.mpr huδ)]
        ring
      · rw [ite_eq_right (fun h ↦ huδ h.2), checkLoss_of_nonneg (sub_nonneg.mpr (not_lt.mp huδ))]
        ring
  · rw [ite_eq_right hδ]
    by_cases hu : u < 0
    · rw [ite_eq_left hu, checkLoss_of_neg hu]
      by_cases hδu : δ ≤ u
      · rw [ite_eq_left ⟨hδu, hu⟩, checkLoss_of_nonneg (sub_nonneg.mpr hδu)]
        ring
      · rw [ite_eq_right (fun h ↦ hδu h.1), checkLoss_of_neg (sub_lt_zero.mpr (not_le.mp hδu))]
        ring
    · have hu' : 0 ≤ u := not_lt.mp hu
      rw [ite_eq_right hu, ite_eq_right (fun h ↦ hu h.2),
        checkLoss_of_nonneg (by linarith [not_le.mp hδ]), checkLoss_of_nonneg hu']
      ring

/-- Reduction of `knightRemainder` to `checkLoss` at level `1_{u < 0}`. -/
theorem knightRemainder_eq_checkLoss (u δ : ℝ) :
    knightRemainder u δ = checkLoss (if u < 0 then 1 else 0) (u - δ) := by
  have h := checkLoss_sub_eq_knight (if u < 0 then 1 else 0) u δ
  have h0 : checkLoss (if u < 0 then 1 else 0) u = 0 := by
    rw [checkLoss_apply, sub_self, mul_zero]
  linarith

/-- Nonnegativity of `ProbabilityTheory.knightRemainder` for all `u, δ : ℝ`. -/
theorem knightRemainder_nonneg (u δ : ℝ) : 0 ≤ knightRemainder u δ := by
  rw [knightRemainder_eq_checkLoss]
  exact checkLoss_nonneg (by split_ifs <;> simp) (u - δ)

/-- Pointwise `1`-Lipschitz increment bound for `ProbabilityTheory.knightRemainder`. -/
theorem abs_knightRemainder_sub_le (u δ₁ δ₂ : ℝ) :
    |knightRemainder u δ₁ - knightRemainder u δ₂| ≤ |δ₁ - δ₂| := by
  rw [knightRemainder_eq_checkLoss, knightRemainder_eq_checkLoss]
  have hτ : (if u < 0 then (1 : ℝ) else 0) ∈ Set.Icc 0 1 := by split_ifs <;> simp
  have h := abs_checkLoss_sub_le_abs hτ (u - δ₁) (u - δ₂)
  rwa [show (u - δ₁) - (u - δ₂) = -(δ₁ - δ₂) by ring, abs_neg] at h

/-- Upper bound `knightRemainder u δ ≤ |δ|` valid for all `u, δ : ℝ`. -/
theorem knightRemainder_le_abs (u δ : ℝ) : knightRemainder u δ ≤ |δ| := by
  simpa [abs_of_nonneg (knightRemainder_nonneg u δ)] using abs_knightRemainder_sub_le u δ 0

/-- Continuity of `δ ↦ ProbabilityTheory.knightRemainder u δ` for every fixed `u : ℝ`. -/
@[fun_prop]
theorem continuous_knightRemainder (u : ℝ) : Continuous (knightRemainder u) := by
  rw [funext (knightRemainder_eq_checkLoss u)]
  exact (continuous_checkLoss _).comp (continuous_const.sub continuous_id)

/-- Joint Borel measurability of `(u, δ) ↦ ProbabilityTheory.knightRemainder u δ` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_knightRemainder : Measurable (Function.uncurry knightRemainder) := by
  have heq : Function.uncurry knightRemainder =
      fun p : ℝ × ℝ ↦ checkLoss (if p.1 < 0 then 1 else 0) (p.1 - p.2) := by
    ext ⟨u, δ⟩
    exact knightRemainder_eq_checkLoss u δ
  rw [heq]
  have h1 : Measurable (fun p : ℝ × ℝ ↦ if p.1 < 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const)
      measurable_const measurable_const
  exact measurable_uncurry_checkLoss.comp (h1.prodMk (measurable_fst.sub measurable_snd))

/-- Borel measurability of `δ ↦ ProbabilityTheory.knightRemainder u δ` for every fixed `u : ℝ`. -/
@[fun_prop]
theorem measurable_knightRemainder (u : ℝ) : Measurable (knightRemainder u) :=
  (continuous_knightRemainder u).measurable

/-- Borel measurability of `u ↦ ProbabilityTheory.knightRemainder u δ` for every fixed `δ : ℝ`. -/
@[fun_prop]
theorem measurable_knightRemainder_left (δ : ℝ) : Measurable (fun u ↦ knightRemainder u δ) :=
  measurable_uncurry_knightRemainder.comp (measurable_id.prodMk measurable_const)

/-- Convexity of `δ ↦ ProbabilityTheory.knightRemainder u δ` on `ℝ` for every fixed `u : ℝ`. -/
theorem convexOn_knightRemainder (u : ℝ) : ConvexOn ℝ Set.univ (knightRemainder u) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [knightRemainder_eq_checkLoss, knightRemainder_eq_checkLoss, knightRemainder_eq_checkLoss]
  have hb' : b = 1 - a := eq_sub_of_add_eq' hab
  rw [show u - (a • x + b • y) = a • (u - x) + b • (u - y) by simp only [smul_eq_mul, hb']; ring]
  exact (convexOn_checkLoss (if u < 0 then 1 else 0)).2 trivial trivial ha hb hab

private lemma intervalIntegrable_knightIntegrand (u a b : ℝ) :
    IntervalIntegrable
      (fun s : ℝ ↦ (if u ≤ s then (1 : ℝ) else 0) - (if u < 0 then 1 else 0)) volume a b := by
  have hmeas : Measurable
      (fun s : ℝ ↦ (if u ≤ s then (1 : ℝ) else 0) - (if u < 0 then 1 else 0)) :=
    (Measurable.ite measurableSet_Ici measurable_const measurable_const).sub measurable_const
  refine ⟨?_, ?_⟩ <;>
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs]; split_ifs <;> norm_num)

/-- Oriented interval-integral formula `knightRemainder u δ = ∫ s in 0..δ, (1_{u ≤ s} - 1_{u < 0})`.
-/
theorem knightRemainder_eq_intervalIntegral (u δ : ℝ) :
    knightRemainder u δ =
      ∫ s in (0 : ℝ)..δ, ((if u ≤ s then (1 : ℝ) else 0) - (if u < 0 then 1 else 0)) := by
  let g : ℝ → ℝ := fun s ↦ (if u ≤ s then (1 : ℝ) else 0) - (if u < 0 then 1 else 0)
  have hzero : ∀ {a b : ℝ}, a ≤ b → (∀ s ∈ Set.Ioo a b, g s = 0) → ∫ s in a..b, g s = 0 :=
    fun hab hz ↦ by
      rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (0 : ℝ)) hz, integral_zero]
  change knightRemainder u δ = ∫ s in (0 : ℝ)..δ, g s
  rw [knightRemainder_def]
  by_cases hδ : 0 ≤ δ
  · rw [ite_eq_left hδ]
    by_cases hu : u < 0
    · rw [ite_eq_right (fun h ↦ not_le_of_gt hu h.1),
        hzero hδ fun s hs ↦ by simp [g, hu, (hu.trans hs.1).le]]
    · have hu' : 0 ≤ u := not_lt.mp hu
      by_cases huδ : u < δ
      · rw [ite_eq_left ⟨hu', huδ⟩, ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_knightIntegrand u 0 u) (intervalIntegrable_knightIntegrand u u δ),
          hzero hu' fun s hs ↦ by simp [g, hu, not_le.mpr hs.2], zero_add,
          intervalIntegral.integral_of_le huδ.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (1 : ℝ))
            (fun s hs ↦ by simp [hu, hs.1.le]),
          setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr huδ.le),
          smul_eq_mul, mul_one]
      · rw [ite_eq_right (fun h ↦ huδ h.2),
          hzero hδ fun s hs ↦ by simp [g, hu, not_le.mpr (hs.2.trans_le (not_lt.mp huδ))]]
  · have hδ' : δ < 0 := not_le.mp hδ
    rw [ite_eq_right hδ, intervalIntegral.integral_symm δ 0]
    by_cases hu : u < 0
    · by_cases hδu : δ ≤ u
      · rw [ite_eq_left ⟨hδu, hu⟩, ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_knightIntegrand u δ u) (intervalIntegrable_knightIntegrand u u 0),
          hzero hu.le fun s hs ↦ by simp [g, hu, hs.1.le], add_zero,
          intervalIntegral.integral_of_le hδu, integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (-1 : ℝ))
            (fun s hs ↦ by simp [hu, not_le.mpr hs.2]),
          setIntegral_const, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hδu),
          smul_eq_mul]
        ring
      · rw [ite_eq_right (fun h ↦ hδu h.1),
          hzero hδ'.le fun s hs ↦ by simp [g, hu, ((not_le.mp hδu).trans hs.1).le], neg_zero]
    · rw [ite_eq_right (fun h ↦ hu h.2),
        hzero hδ'.le fun s hs ↦ by simp [g, hu, not_le.mpr (hs.2.trans_le (not_lt.mp hu))],
        neg_zero]

/-- Exact Lebesgue integral `∫ u, knightRemainder u δ ∂volume = δ ^ 2 / 2`. -/
theorem integral_knightRemainder_volume (δ : ℝ) :
    ∫ u, knightRemainder u δ ∂volume = δ ^ 2 / 2 := by
  by_cases hδ : 0 ≤ δ
  · have heq : (fun u ↦ knightRemainder u δ) = (Set.Ico 0 δ).indicator (fun u ↦ δ - u) := by
      ext u
      simp [knightRemainder_def, hδ, Set.indicator_apply, Set.mem_Ico]
    rw [heq, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  · have hδ' : δ < 0 := not_le.mp hδ
    have heq : (fun u ↦ knightRemainder u δ) = (Set.Ico δ 0).indicator (fun u ↦ u - δ) := by
      ext u
      simp [knightRemainder_def, hδ, Set.indicator_apply, Set.mem_Ico]
    rw [heq, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ'.le,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring

private lemma knightRemainder_sub_eq_zero_of_notMem_Ioo {q r δ u : ℝ} (hr : 0 < r)
    (hδ : |δ| ≤ r) (hu : u ∉ Set.Ioo (q - r) (q + r)) :
    knightRemainder (u - q) δ = 0 := by
  have hbounds := abs_le.mp hδ
  rw [knightRemainder_def]
  by_cases hδ0 : 0 ≤ δ
  · rw [ite_eq_left hδ0, ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hu ⟨by linarith, by linarith⟩
  · rw [ite_eq_right hδ0]
    split_ifs with h
    · rcases h.1.eq_or_lt with heq | hlt
      · linarith
      · exact False.elim (hu ⟨by linarith, by linarith⟩)
    · rfl

end KnightIdentity

/-! ### Convex Ray Increment Lower Bounds -/

section ConvexRayIncrement

/-- **Convex Ray Ratio Lower Bound**: on any real vector space `E`, if `g : E → ℝ` is convex on
`Set.univ` with `g 0 = 0`, then `(t / r) * g (r • v) ≤ g (t • v)` for `v : E` and `0 < r ≤ t`. -/
theorem div_mul_le_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (v : E) {r t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) : (t / r) * g (r • v) ≤ g (t • v) := by
  have ht : 0 < t := hr.trans_le hrt
  have hcomb : (r / t) • (t • v) + (1 - r / t) • (0 : E) = r • v := by
    rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ r ht.ne']
  have hconv := hg.2 (x := t • v) trivial (y := 0) trivial (div_nonneg hr.le ht.le)
    (sub_nonneg.mpr ((div_le_one ht).mpr hrt)) (by ring)
  rw [hcomb, hg0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconv
  calc
    (t / r) * g (r • v) ≤ (t / r) * ((r / t) * g (t • v)) :=
      mul_le_mul_of_nonneg_left hconv (div_nonneg ht.le hr.le)
    _ = g (t • v) := by field_simp [hr.ne', ht.ne']

/-- **Convex Ray Increment Lower Bound**: on any real vector space `E`, if `g : E → ℝ` is convex on
`Set.univ` with `g 0 = 0`, then `((t - s) / r) * g (r • v) ≤ g (t • v) - g (s • v)` for `v : E` and
`0 < r ≤ s ≤ t`. -/
theorem div_mul_le_sub_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg0 : g 0 = 0) (v : E) {r s t : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hst : s ≤ t) :
    ((t - s) / r) * g (r • v) ≤ g (t • v) - g (s • v) := by
  have hs : 0 ≤ s := hr.le.trans hrs
  have hrt : r ≤ t := hrs.trans hst
  have ht : 0 < t := hr.trans_le hrt
  have hcomb : (s / t) • (t • v) + (1 - s / t) • (0 : E) = s • v := by
    rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ s ht.ne']
  have hconv := hg.2 (x := t • v) trivial (y := 0) trivial (div_nonneg hs ht.le)
    (sub_nonneg.mpr ((div_le_one ht).mpr hst)) (by ring)
  rw [hcomb, hg0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconv
  have h1 : ((t - s) / t) * g (t • v) ≤ g (t • v) - g (s • v) := by
    have heq : g (t • v) - (s / t) * g (t • v) = ((t - s) / t) * g (t • v) := by
      field_simp [ht.ne']
    linarith
  have h2 := mul_le_mul_of_nonneg_left (div_mul_le_of_convexOn hg hg0 v hr hrt)
    (div_nonneg (sub_nonneg.mpr hst) ht.le)
  have h3 : ((t - s) / t) * ((t / r) * g (r • v)) = ((t - s) / r) * g (r • v) := by
    field_simp [hr.ne', ht.ne']
  linarith

end ConvexRayIncrement

/-! ### Quantile Excess Risk and Quadratic Density Curvature Bounds -/

section QuantileExcessRisk

private lemma measurable_checkLoss_sub_shift (τ q δ : ℝ) :
    Measurable (fun u ↦ checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)) :=
  ((measurable_checkLoss τ).comp (measurable_id.sub measurable_const)).sub
    ((measurable_checkLoss τ).comp (measurable_id.sub measurable_const))

private lemma abs_checkLoss_sub_shift_le (τ u q δ : ℝ) :
    |checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)| ≤ max τ (1 - τ) * |δ| := by
  have h := abs_checkLoss_sub_le τ (u - (q + δ)) (u - q)
  rwa [show (u - (q + δ)) - (u - q) = -δ by ring, abs_neg] at h

private lemma abs_checkLoss_sub_shift_le_abs {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) (u q δ : ℝ) :
    |checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)| ≤ |δ| := by
  have h := abs_checkLoss_sub_le_abs hτ (u - (q + δ)) (u - q)
  rwa [show (u - (q + δ)) - (u - q) = -δ by ring, abs_neg] at h

/-- Moment-free `μ`-integrability of check-loss increments under any finite Borel measure `μ`. -/
theorem integrable_checkLoss_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (τ q δ : ℝ) :
    Integrable (fun u ↦ checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)) μ := by
  refine Integrable.of_bound (measurable_checkLoss_sub_shift τ q δ).aestronglyMeasurable
    (max τ (1 - τ) * |δ|) (ae_of_all _ fun u ↦ ?_)
  change ‖checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)‖ ≤ max τ (1 - τ) * |δ|
  rw [Real.norm_eq_abs]
  exact abs_checkLoss_sub_shift_le τ u q δ

/-- Moment-free `μ`-integrability of squared check-loss increments under any finite measure `μ`. -/
theorem integrable_checkLoss_sub_sq (μ : Measure ℝ) [IsFiniteMeasure μ] (τ q δ : ℝ) :
    Integrable (fun u ↦ (checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)) ^ 2) μ := by
  refine Integrable.of_bound
    ((measurable_checkLoss_sub_shift τ q δ).pow_const 2).aestronglyMeasurable
    ((max τ (1 - τ) * |δ|) ^ 2) (ae_of_all _ fun u ↦ ?_)
  change ‖(checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)) ^ 2‖ ≤ (max τ (1 - τ) * |δ|) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr ((abs_checkLoss_sub_shift_le τ u q δ).trans (le_abs_self _))

/-- Centered quantile excess risk `∫ u, (checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)) ∂μ`. -/
@[expose] noncomputable def quantileExcessRisk (μ : Measure ℝ) (τ q δ : ℝ) : ℝ :=
  ∫ u, (checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)) ∂μ

/-- Unfolding lemma for `ProbabilityTheory.quantileExcessRisk`. -/
lemma quantileExcessRisk_def (μ : Measure ℝ) (τ q δ : ℝ) :
    quantileExcessRisk μ τ q δ =
      ∫ u, (checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)) ∂μ := rfl

/-- At zero shift `δ = 0`, `ProbabilityTheory.quantileExcessRisk μ τ q 0` vanishes. -/
@[simp, grind =]
lemma quantileExcessRisk_zero (μ : Measure ℝ) (τ q : ℝ) :
    quantileExcessRisk μ τ q 0 = 0 := by
  simp [quantileExcessRisk_def]

/-- Under a Borel probability measure `μ` and `τ ∈ [0, 1]`, `|quantileExcessRisk μ τ q δ| ≤ |δ|`. -/
theorem abs_quantileExcessRisk_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (q δ : ℝ) : |quantileExcessRisk μ τ q δ| ≤ |δ| := by
  rw [quantileExcessRisk_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const |δ|) (ae_of_all _ fun u ↦ ?_)).trans
    (by simp))
  change ‖checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)‖ ≤ |δ|
  rw [Real.norm_eq_abs]
  exact abs_checkLoss_sub_shift_le_abs hτ u q δ

/-- Second-moment (Bernstein variance-proxy) bound under `μ` and `τ ∈ [0, 1]`. -/
theorem integral_checkLoss_sub_sq_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (q δ : ℝ) :
    ∫ u, (checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)) ^ 2 ∂μ ≤ δ ^ 2 := by
  refine (integral_mono (integrable_checkLoss_sub_sq μ τ q δ) (integrable_const (δ ^ 2))
    fun u ↦ sq_le_sq.mpr ?_).trans (by simp)
  exact abs_checkLoss_sub_shift_le_abs hτ u q δ

/-- Convexity of `δ ↦ ProbabilityTheory.quantileExcessRisk μ τ q δ` on `ℝ`. -/
theorem convexOn_quantileExcessRisk (μ : Measure ℝ) [IsFiniteMeasure μ] (τ q : ℝ) :
    ConvexOn ℝ Set.univ (quantileExcessRisk μ τ q) := by
  refine ⟨convex_univ, fun δ₁ _ δ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [quantileExcessRisk_def, smul_eq_mul]
  have hint1 := (integrable_checkLoss_sub μ τ q δ₁).const_mul a
  have hint2 := (integrable_checkLoss_sub μ τ q δ₂).const_mul b
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint1 hint2]
  refine integral_mono (integrable_checkLoss_sub μ τ q (a * δ₁ + b * δ₂)) (hint1.add hint2)
    fun u ↦ ?_
  have hb' : b = 1 - a := eq_sub_of_add_eq' hab
  have hconv := (convexOn_checkLoss τ).2 (x := u - (q + δ₁)) trivial (y := u - (q + δ₂)) trivial
    ha hb hab
  simp only [smul_eq_mul] at hconv
  dsimp only
  rw [show u - (q + (a * δ₁ + b * δ₂)) = a * (u - (q + δ₁)) + b * (u - (q + δ₂)) by
    rw [hb']; ring]
  rw [hb'] at hconv ⊢
  linarith

/-- Integrability of `u ↦ knightRemainder (u - q) δ` under any finite Borel measure `μ` on `ℝ`. -/
theorem integrable_knightRemainder_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (q δ : ℝ) :
    Integrable (fun u ↦ knightRemainder (u - q) δ) μ := by
  have hmeas : Measurable (fun u ↦ knightRemainder (u - q) δ) :=
    (measurable_knightRemainder_left δ).comp (measurable_id.sub measurable_const)
  refine Integrable.of_bound hmeas.aestronglyMeasurable |δ| (ae_of_all _ fun u ↦ ?_)
  change ‖knightRemainder (u - q) δ‖ ≤ |δ|
  rw [Real.norm_eq_abs, abs_of_nonneg (knightRemainder_nonneg _ _)]
  exact knightRemainder_le_abs (u - q) δ

/-- Expectation form of Knight's identity under any finite Borel measure `μ` on `ℝ`. -/
theorem quantileExcessRisk_eq_knight_of_isFiniteMeasure (μ : Measure ℝ) [IsFiniteMeasure μ]
    (τ q δ : ℝ) : quantileExcessRisk μ τ q δ =
      -δ * (τ * μ.real Set.univ - μ.real (Set.Iio q)) + ∫ u, knightRemainder (u - q) δ ∂μ := by
  rw [quantileExcessRisk_def]
  have hpt : (fun u ↦ checkLoss τ (u - (q + δ)) - checkLoss τ (u - q)) =
      fun u ↦ -δ * (τ - (Set.Iio q).indicator (fun _ ↦ (1 : ℝ)) u) +
        knightRemainder (u - q) δ := by
    ext u
    rw [show u - (q + δ) = u - q - δ by ring, checkLoss_sub_eq_knight]
    by_cases hu : u < q
    · rw [ite_eq_left (sub_lt_zero.mpr hu), Set.indicator_of_mem (Set.mem_Iio.mpr hu)]
    · rw [ite_eq_right (not_lt.mpr (sub_nonneg.mpr (not_lt.mp hu))),
        Set.indicator_of_notMem (show u ∉ Set.Iio q from hu)]
  have hind : Integrable ((Set.Iio q).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iio
  have hlin : Integrable (fun u ↦ -δ * (τ - (Set.Iio q).indicator (fun _ ↦ (1 : ℝ)) u)) μ :=
    ((integrable_const τ).sub hind).const_mul (-δ)
  rw [hpt, integral_add hlin (integrable_knightRemainder_sub μ q δ), integral_const_mul,
    integral_sub (integrable_const τ) hind, integral_const, smul_eq_mul, mul_comm (μ.real Set.univ),
    integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one]

/-- Expectation form of Knight's identity under any Borel probability measure `μ` on `ℝ`. -/
theorem quantileExcessRisk_eq_knight (μ : Measure ℝ) [IsProbabilityMeasure μ] (τ q δ : ℝ) :
    quantileExcessRisk μ τ q δ =
      -δ * (τ - μ.real (Set.Iio q)) + ∫ u, knightRemainder (u - q) δ ∂μ := by
  simpa using quantileExcessRisk_eq_knight_of_isFiniteMeasure μ τ q δ

/-- Fubini interval-integral formula for the integrated Knight remainder. -/
theorem integral_knightRemainder_eq_intervalIntegral (μ : Measure ℝ) [IsFiniteMeasure μ]
    (q δ : ℝ) : ∫ u, knightRemainder (u - q) δ ∂μ =
      ∫ s in (0 : ℝ)..δ, (μ.real (Set.Iic (q + s)) - μ.real (Set.Iio q)) := by
  let F : ℝ → ℝ → ℝ := fun s u ↦
    (Set.Iic (q + s)).indicator (fun _ ↦ (1 : ℝ)) u -
      (Set.Iio q).indicator (fun _ ↦ (1 : ℝ)) u
  -- Step 1: establish product measurability and boundedness of `F` on `uIoc 0 δ × ℝ`.
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ if p.2 ≤ q + p.1 then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_snd (measurable_const.add measurable_fst))
        measurable_const measurable_const
    have h1' : (fun p : ℝ × ℝ ↦ (Set.Iic (q + p.1)).indicator (fun _ ↦ (1 : ℝ)) p.2) =
        fun p : ℝ × ℝ ↦ if p.2 ≤ q + p.1 then (1 : ℝ) else 0 := by
      ext ⟨s, u⟩
      by_cases h : u ≤ q + s <;> simp [h]
    refine (h1' ▸ h1).sub ?_
    exact ((measurable_const : Measurable (fun _ : ℝ ↦ (1 : ℝ))).indicator measurableSet_Iio).comp
      measurable_snd
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) δ)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) δ)).prod μ) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (ae_of_all _ fun ⟨s, u⟩ ↦ ?_)
    change ‖F s u‖ ≤ 1
    rw [Real.norm_eq_abs]
    dsimp [F]
    by_cases h1 : u ≤ q + s <;> by_cases h2 : u < q <;> simp [h1, h2]
  -- Step 2: rewrite `knightRemainder (u - q) δ` as `∫ s in 0..δ, F s u` and swap integrals.
  have hpt : ∀ u, knightRemainder (u - q) δ = ∫ s in (0 : ℝ)..δ, F s u := fun u ↦ by
    rw [knightRemainder_eq_intervalIntegral]
    congr 1 with s
    dsimp [F]
    have h1 : (if u - q ≤ s then (1 : ℝ) else 0) =
        (Set.Iic (q + s)).indicator (fun _ ↦ (1 : ℝ)) u := by
      by_cases h : u ≤ q + s
      · rw [ite_eq_left (by linarith), Set.indicator_of_mem (Set.mem_Iic.mpr h)]
      · rw [ite_eq_right (fun h' ↦ h (by linarith)),
          Set.indicator_of_notMem (show u ∉ Set.Iic _ from h)]
    have h2 : (if u - q < 0 then (1 : ℝ) else 0) =
        (Set.Iio q).indicator (fun _ ↦ (1 : ℝ)) u := by
      by_cases h : u < q
      · rw [ite_eq_left (sub_lt_zero.mpr h), Set.indicator_of_mem (Set.mem_Iio.mpr h)]
      · rw [ite_eq_right (not_lt.mpr (sub_nonneg.mpr (not_lt.mp h))),
          Set.indicator_of_notMem (show u ∉ Set.Iio q from h)]
    rw [h1, h2]
  simp_rw [hpt]
  rw [← intervalIntegral_integral_swap hF_int]
  congr 1 with s
  dsimp [F]
  rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio),
    integral_indicator measurableSet_Iic, integral_indicator measurableSet_Iio,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- CDF integral formula `quantileExcessRisk μ τ q δ = ∫ s in 0..δ, (μ.real (Set.Iic (q + s)) - τ)`
for any Borel probability measure `μ` on `ℝ`. -/
theorem quantileExcessRisk_eq_integral_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (τ q δ : ℝ) : quantileExcessRisk μ τ q δ =
      ∫ s in (0 : ℝ)..δ, (μ.real (Set.Iic (q + s)) - τ) := by
  rw [quantileExcessRisk_eq_knight, integral_knightRemainder_eq_intervalIntegral]
  have hconst : -δ * (τ - μ.real (Set.Iio q)) =
      ∫ _s in (0 : ℝ)..δ, (μ.real (Set.Iio q) - τ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ μ.real (Set.Iic (q + s)) - μ.real (Set.Iio q))
      volume 0 δ :=
    (Monotone.intervalIntegrable fun _ _ hab ↦
      measureReal_mono (Set.Iic_subset_Iic.mpr (by linarith))).sub intervalIntegrable_const
  rw [hconst, ← intervalIntegral.integral_add intervalIntegrable_const hint]
  congr 1 with s
  ring

/-- When `μ.real (Set.Iio q) = τ`, `quantileExcessRisk μ τ q δ = ∫ u, knightRemainder (u - q) δ ∂μ`.
-/
theorem quantileExcessRisk_eq_integral_knightRemainder {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ q : ℝ} (hq : μ.real (Set.Iio q) = τ) (δ : ℝ) :
    quantileExcessRisk μ τ q δ = ∫ u, knightRemainder (u - q) δ ∂μ := by
  rw [quantileExcessRisk_eq_knight, hq, sub_self, mul_zero, zero_add]

/-- When `μ.real (Set.Iio q) = τ`, `0 ≤ quantileExcessRisk μ τ q δ` for every `δ : ℝ`. -/
theorem quantileExcessRisk_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ] {τ q : ℝ}
    (hq : μ.real (Set.Iio q) = τ) (δ : ℝ) : 0 ≤ quantileExcessRisk μ τ q δ := by
  rw [quantileExcessRisk_eq_integral_knightRemainder hq]
  exact integral_nonneg fun u ↦ knightRemainder_nonneg (u - q) δ

/-- Subgradient optimality criterion: if `μ.real (Set.Iio q) ≤ τ ≤ μ.real (Set.Iic q)`, then
`0 ≤ quantileExcessRisk μ τ q δ`. -/
theorem quantileExcessRisk_nonneg_of_Iio_le_of_le_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ q : ℝ} (hlo : μ.real (Set.Iio q) ≤ τ) (hhi : τ ≤ μ.real (Set.Iic q)) (δ : ℝ) :
    0 ≤ quantileExcessRisk μ τ q δ := by
  rw [quantileExcessRisk_eq_integral_cdf]
  by_cases hδ : 0 ≤ δ
  · rw [intervalIntegral.integral_of_le hδ]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    linarith [measureReal_mono (μ := μ) (Set.Iic_subset_Iic.mpr (by linarith [hs.1] : q ≤ q + s))]
  · have hδ' : δ < 0 := not_le.mp hδ
    rw [intervalIntegral.integral_symm δ 0, intervalIntegral.integral_of_le hδ'.le, neg_nonneg,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonpos measurableSet_Ioo fun s hs ↦ ?_
    have hmono : μ.real (Set.Iic (q + s)) ≤ μ.real (Set.Iio q) :=
      measureReal_mono fun u hu ↦ lt_of_le_of_lt (Set.mem_Iic.mp hu) (by linarith [hs.2])
    linarith

private lemma setIntegral_knightRemainder_sub_volume {q r δ : ℝ} (hr : 0 < r) (hδ : |δ| ≤ r) :
    ∫ u in Set.Ioo (q - r) (q + r), knightRemainder (u - q) δ ∂volume = δ ^ 2 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun v ↦ knightRemainder v δ) q,
    show q - r - q = 0 - r by ring, show q + r - q = 0 + r by ring,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
      simpa using knightRemainder_sub_eq_zero_of_notMem_Ioo (q := 0) hr hδ hv]
  exact integral_knightRemainder_volume δ

/-- **Local Quadratic Lower Curvature Bound**: under `c₀ • volume|_(q-r,q+r) ≤ μ|_(q-r,q+r)` and
`μ.real (Set.Iio q) = τ`, `(c₀ / 2) * δ ^ 2 ≤ quantileExcessRisk μ τ q δ` for `|δ| ≤ r`. -/
theorem quantileExcessRisk_ge_quadratic_of_restrict_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ q c₀ r δ : ℝ} (hq : μ.real (Set.Iio q) = τ) (hc₀ : 0 ≤ c₀) (hr : 0 < r)
    (hdom : ENNReal.ofReal c₀ • Measure.restrict volume (Set.Ioo (q - r) (q + r)) ≤
      Measure.restrict μ (Set.Ioo (q - r) (q + r)))
    (hδ : |δ| ≤ r) : (c₀ / 2) * δ ^ 2 ≤ quantileExcessRisk μ τ q δ := by
  rw [quantileExcessRisk_eq_integral_knightRemainder hq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
      knightRemainder_sub_eq_zero_of_notMem_Ioo hr hδ hu]
  have hmono := integral_mono_measure hdom
    (ae_of_all _ fun u ↦ knightRemainder_nonneg (u - q) δ)
    (integrable_knightRemainder_sub μ q δ).integrableOn
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc₀, smul_eq_mul,
    setIntegral_knightRemainder_sub_volume hr hδ] at hmono
  linarith

/-- **Global Quadratic-Linear Lower Curvature Bound**: for **every** `δ : ℝ`,
`(c₀ / 2) * min (δ ^ 2) (r * |δ|) ≤ quantileExcessRisk μ τ q δ`. -/
theorem quantileExcessRisk_ge_min_of_restrict_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ q c₀ r : ℝ} (hq : μ.real (Set.Iio q) = τ) (hc₀ : 0 ≤ c₀) (hr : 0 < r)
    (hdom : ENNReal.ofReal c₀ • Measure.restrict volume (Set.Ioo (q - r) (q + r)) ≤
      Measure.restrict μ (Set.Ioo (q - r) (q + r)))
    (δ : ℝ) : (c₀ / 2) * min (δ ^ 2) (r * |δ|) ≤ quantileExcessRisk μ τ q δ := by
  rcases le_or_gt |δ| r with hδ | hδ
  · rw [min_eq_left (by nlinarith [sq_abs δ, abs_nonneg δ])]
    exact quantileExcessRisk_ge_quadratic_of_restrict_le hq hc₀ hr hdom hδ
  · let v : ℝ := if 0 ≤ δ then 1 else -1
    have hv_abs : |v| = 1 := by dsimp [v]; split_ifs <;> norm_num
    have hv_sq : v ^ 2 = 1 := by dsimp [v]; split_ifs <;> norm_num
    have hv_smul : |δ| • v = δ := by
      dsimp [v]
      rcases le_or_gt 0 δ with h0 | h0
      · simp [h0, abs_of_nonneg h0]
      · simp [not_le.mpr h0, abs_of_neg h0]
    have hrv_abs : |r • v| ≤ r := by rw [smul_eq_mul, abs_mul, hv_abs, mul_one, abs_of_pos hr]
    have hloc := quantileExcessRisk_ge_quadratic_of_restrict_le hq hc₀ hr hdom hrv_abs
    rw [show (r • v) ^ 2 = r ^ 2 by rw [smul_eq_mul, mul_pow, hv_sq, mul_one]] at hloc
    have hray := div_mul_le_of_convexOn (convexOn_quantileExcessRisk μ τ q)
      (quantileExcessRisk_zero μ τ q) v hr hδ.le
    rw [hv_smul] at hray
    rw [min_eq_right (by nlinarith [sq_abs δ, abs_nonneg δ])]
    have hmul := mul_le_mul_of_nonneg_left hloc (div_nonneg (abs_nonneg δ) hr.le)
    have hsimp : (|δ| / r) * ((c₀ / 2) * r ^ 2) = (c₀ / 2) * (r * |δ|) := by field_simp [hr.ne']
    linarith

/-- **Local Quadratic Upper Curvature Bound**: under `μ|_(q-r,q+r) ≤ C₀ • volume|_(q-r,q+r)` and
`μ.real (Set.Iio q) = τ`, `quantileExcessRisk μ τ q δ ≤ (C₀ / 2) * δ ^ 2` for `|δ| ≤ r`. -/
theorem quantileExcessRisk_le_quadratic_of_restrict_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {τ q C₀ r δ : ℝ} (hq : μ.real (Set.Iio q) = τ) (hC₀ : 0 ≤ C₀) (hr : 0 < r)
    (hdom : Measure.restrict μ (Set.Ioo (q - r) (q + r)) ≤
      ENNReal.ofReal C₀ • Measure.restrict volume (Set.Ioo (q - r) (q + r)))
    (hδ : |δ| ≤ r) : quantileExcessRisk μ τ q δ ≤ (C₀ / 2) * δ ^ 2 := by
  let s := Set.Ioo (q - r) (q + r)
  have hs_fin : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (ENNReal.ofReal C₀ • volume.restrict s) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs_fin.1⟩
  rw [quantileExcessRisk_eq_integral_knightRemainder hq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
      knightRemainder_sub_eq_zero_of_notMem_Ioo hr hδ hu]
  have hmono := integral_mono_measure hdom
    (ae_of_all _ fun u ↦ knightRemainder_nonneg (u - q) δ)
    (integrable_knightRemainder_sub (ENNReal.ofReal C₀ • volume.restrict s) q δ)
  rw [integral_smul_measure, ENNReal.toReal_ofReal hC₀, smul_eq_mul,
    setIntegral_knightRemainder_sub_volume hr hδ] at hmono
  linarith

private lemma restrict_volume_le_withDensity_of_forall_le {p : ℝ → ℝ} {c₀ : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hp : ∀ u ∈ s, c₀ ≤ p u) :
    ENNReal.ofReal c₀ • Measure.restrict volume s ≤
      Measure.restrict (volume.withDensity fun u ↦ ENNReal.ofReal (p u)) s := by
  rw [Measure.le_iff]
  intro t ht
  rw [smul_apply, Measure.restrict_apply ht, Measure.restrict_apply ht,
    withDensity_apply _ (ht.inter hs), smul_eq_mul, ← setLIntegral_const]
  exact setLIntegral_mono' (ht.inter hs) fun u hu ↦ ENNReal.ofReal_le_ofReal (hp u hu.2)

private lemma restrict_withDensity_le_volume_of_forall_le {p : ℝ → ℝ} {C₀ : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hp : ∀ u ∈ s, p u ≤ C₀) :
    Measure.restrict (volume.withDensity fun u ↦ ENNReal.ofReal (p u)) s ≤
      ENNReal.ofReal C₀ • Measure.restrict volume s := by
  rw [Measure.le_iff]
  intro t ht
  rw [Measure.restrict_apply ht, withDensity_apply _ (ht.inter hs), smul_apply,
    Measure.restrict_apply ht, smul_eq_mul, ← setLIntegral_const]
  exact setLIntegral_mono' (ht.inter hs) fun u hu ↦ ENNReal.ofReal_le_ofReal (hp u hu.2)

/-- Density wrapper for `quantileExcessRisk_ge_quadratic_of_restrict_le`. -/
theorem quantileExcessRisk_ge_quadratic_of_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ → ℝ} (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (p u))
    {τ q c₀ r δ : ℝ} (hq : μ.real (Set.Iio q) = τ) (hc₀ : 0 ≤ c₀) (hr : 0 < r)
    (hp : ∀ u ∈ Set.Ioo (q - r) (q + r), c₀ ≤ p u) (hδ : |δ| ≤ r) :
    (c₀ / 2) * δ ^ 2 ≤ quantileExcessRisk μ τ q δ := by
  refine quantileExcessRisk_ge_quadratic_of_restrict_le hq hc₀ hr ?_ hδ
  rw [hμ]
  exact restrict_volume_le_withDensity_of_forall_le measurableSet_Ioo hp

/-- Density wrapper for `quantileExcessRisk_ge_min_of_restrict_le`. -/
theorem quantileExcessRisk_ge_min_of_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ → ℝ} (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (p u))
    {τ q c₀ r : ℝ} (hq : μ.real (Set.Iio q) = τ) (hc₀ : 0 ≤ c₀) (hr : 0 < r)
    (hp : ∀ u ∈ Set.Ioo (q - r) (q + r), c₀ ≤ p u) (δ : ℝ) :
    (c₀ / 2) * min (δ ^ 2) (r * |δ|) ≤ quantileExcessRisk μ τ q δ := by
  refine quantileExcessRisk_ge_min_of_restrict_le hq hc₀ hr ?_ δ
  rw [hμ]
  exact restrict_volume_le_withDensity_of_forall_le measurableSet_Ioo hp

/-- Density wrapper for `quantileExcessRisk_le_quadratic_of_restrict_le`. -/
theorem quantileExcessRisk_le_quadratic_of_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ → ℝ} (hμ : μ = volume.withDensity fun u ↦ ENNReal.ofReal (p u))
    {τ q C₀ r δ : ℝ} (hq : μ.real (Set.Iio q) = τ) (hC₀ : 0 ≤ C₀) (hr : 0 < r)
    (hp : ∀ u ∈ Set.Ioo (q - r) (q + r), p u ≤ C₀) (hδ : |δ| ≤ r) :
    quantileExcessRisk μ τ q δ ≤ (C₀ / 2) * δ ^ 2 := by
  refine quantileExcessRisk_le_quadratic_of_restrict_le hq hC₀ hr ?_ hδ
  rw [hμ]
  exact restrict_withDensity_le_volume_of_forall_le measurableSet_Ioo hp

end QuantileExcessRisk

/-! ### Concrete `[Nontrivial]` Witnesses on `ℝ` -/

section Witnesses

/-- Under `ProbabilityTheory.uniformIccMeasure (-1) 1`, `(-∞, 0)` has probability `1 / 2`. -/
theorem uniformIccMeasure_neg_one_one_real_Iio_zero :
    (uniformIccMeasure (-1) 1).real (Set.Iio 0) = 1 / 2 := by
  have hinter : Set.Iio (0 : ℝ) ∩ Set.Icc (-1 : ℝ) 1 = Set.Ico (-1 : ℝ) 0 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
  rw [Measure.real, uniformIccMeasure_of_lt (by norm_num : (-1 : ℝ) < 1), smul_apply,
    Measure.restrict_apply measurableSet_Iio, hinter, Real.volume_Ico, smul_eq_mul,
    show (1 : ℝ) - -1 = 2 by norm_num, show (0 : ℝ) - -1 = 1 by norm_num, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_one, mul_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- Exact quadratic curvature witness on `ℝ`: under `ProbabilityTheory.uniformIccMeasure (-1) 1` at
`q = 0, τ = 1 / 2`, `quantileExcessRisk (uniformIccMeasure (-1) 1) (1 / 2) 0 δ = δ ^ 2 / 4` on
`[-1, 1]`. -/
theorem quantileExcessRisk_uniformIccMeasure_one_half {δ : ℝ} (hδ : |δ| ≤ 1) :
    quantileExcessRisk (uniformIccMeasure (-1) 1) (1 / 2) 0 δ = δ ^ 2 / 4 := by
  have hrest : Measure.restrict (uniformIccMeasure (-1) 1) (Set.Ioo (0 - 1) (0 + 1)) =
      ENNReal.ofReal (1 / 2) • Measure.restrict volume (Set.Ioo (0 - 1) (0 + 1)) := by
    have hsub : Set.Ioo ((0 : ℝ) - 1) (0 + 1) ⊆ Set.Icc (-1 : ℝ) 1 := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [uniformIccMeasure_of_lt (by norm_num : (-1 : ℝ) < 1), Measure.restrict_smul,
      Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub,
      show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat, one_div]
  have hlo := quantileExcessRisk_ge_quadratic_of_restrict_le
    uniformIccMeasure_neg_one_one_real_Iio_zero (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_one
    hrest.symm.le hδ
  have hhi := quantileExcessRisk_le_quadratic_of_restrict_le
    uniformIccMeasure_neg_one_one_real_Iio_zero (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_one
    hrest.le hδ
  linarith

/-- Atomic negative witness on `ℝ`: `Measure.dirac 0` fails `μ.real (Set.Iio 0) = 1 / 2`. -/
theorem dirac_zero_measureReal_Iio_ne_one_half :
    (Measure.dirac (0 : ℝ)).real (Set.Iio 0) ≠ 1 / 2 := by
  rw [Measure.real, Measure.dirac_apply' 0 measurableSet_Iio,
    Set.indicator_of_notMem (by simp), ENNReal.toReal_zero]
  norm_num

/-- Under `Measure.dirac 0` at `q = 0, τ = 1 / 2`, the centered quantile excess risk equals
`|δ| / 2` (linear rather than quadratic near `0`). -/
theorem quantileExcessRisk_dirac_zero_one_half (δ : ℝ) :
    quantileExcessRisk (Measure.dirac (0 : ℝ)) (1 / 2) 0 δ = |δ| / 2 := by
  rw [quantileExcessRisk_def, integral_dirac, zero_add, sub_zero, checkLoss_zero_right, sub_zero,
    zero_sub, checkLoss_one_half_left, abs_neg]

/-- Sharpness witness for the local Lebesgue density upper bound: under `Measure.dirac 0`, no
`C₀ > 0` and `r > 0` satisfy `quantileExcessRisk (Measure.dirac 0) (1 / 2) 0 δ ≤ (C₀ / 2) * δ ^ 2`
for all `|δ| ≤ r`. -/
theorem exists_dirac_zero_quantileExcessRisk_gt_quadratic {C₀ r : ℝ} (hC₀ : 0 < C₀) (hr : 0 < r) :
    ∃ δ : ℝ, |δ| ≤ r ∧
      (C₀ / 2) * δ ^ 2 < quantileExcessRisk (Measure.dirac (0 : ℝ)) (1 / 2) 0 δ := by
  let δ : ℝ := min r (1 / (2 * C₀))
  have hδ_pos : 0 < δ := lt_min hr (div_pos one_pos (by positivity))
  have hδ_le_r : |δ| ≤ r := (abs_of_pos hδ_pos).trans_le (min_le_left _ _)
  have hδ_lt : C₀ * δ < 1 := by
    have hmul := mul_le_mul_of_nonneg_left (min_le_right r (1 / (2 * C₀))) hC₀.le
    have hhalf : C₀ * (1 / (2 * C₀)) = 1 / 2 := by field_simp [hC₀.ne']
    linarith
  refine ⟨δ, hδ_le_r, ?_⟩
  rw [quantileExcessRisk_dirac_zero_one_half, abs_of_pos hδ_pos]
  nlinarith

end Witnesses

end ProbabilityTheory
