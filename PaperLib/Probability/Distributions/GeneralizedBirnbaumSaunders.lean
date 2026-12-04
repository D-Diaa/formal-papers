module

public import PaperLib.Probability.Cdf.Basic
public import TauCeti.Probability.Distributions.Stable.Cdf

import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Stable.Quantile

/-!
# Generalized Stable Birnbaum–Saunders Transformations and Laws

This module develops the analytic and measure-theoretic foundations of the generalized
Birnbaum–Saunders distribution driven by centered symmetric `α`-stable laws in Nolan's `S₀`
parameterization (`TauCeti.Probability.stableMeasure α 0 σ 0`):

1. **Generalized Birnbaum–Saunders transformation (`bsTransform`)**: the nonlinear fatigue-time map
   `ξ_α(x) = x ^ (1 - 1 / α) - x ^ (-1 / α)` on `(0, ∞)` (guarded to `0` on `(-∞, 0]`), its
   factorization `(x - 1) * x ^ (-1 / α)`, sign characterization around `x = 1`, classical
   square-root specialization `√x - 1 / √x` and reciprocal antisymmetry at `α = 2`, continuity and
   Fréchet/scalar derivative on `(0, ∞)`, strict monotonicity on `(0, ∞)` for `1 ≤ α`, boundary
   limits `-∞` at `0⁺` (`0 < α`), `+∞` at `+∞` (`1 < α`), and `1` at `+∞` (`α = 1`), and the
   fatigue-damage reparameterization identity relating `(t * μ - s₀) / t ^ (1 / α)` to
   `(μ ^ (-1 / α) * s₀ ^ (-(1 - 1 / α)))⁻¹ * bsTransform α (t / (s₀ / μ))`.
2. **Generalized Birnbaum–Saunders cumulative distribution (`generalBSCDF`)**: the positive-axis
   composition `cdf (stableMeasure α 0 σ 0) (a⁻¹ * bsTransform α (t / b))` (guarded to `0` on
   `(-∞, 0]`), symmetry and median `1 / 2` of centered symmetric stable laws, scale-median
   evaluation `generalBSCDF α σ a b b = 1 / 2`, positive scale invariance, global continuity and
   pointwise derivative on `(0, ∞)` (`0 < α ≤ 2`), strict monotonicity on `(0, ∞)` (`1 ≤ α ≤ 2`),
   the `ProbabilityTheory.IsCdf` instance for `1 < α ≤ 2` (`0 < σ`, `0 < a`, `0 < b`), and failure
   of `IsCdf` at the Cauchy boundary `α = 1`.
3. **Lebesgue–Stieltjes Borel law (`generalBSMeasure`)**: the probability measure on `ℝ` induced via
   `IsCdf.toStieltjesFunction.measure` for `1 < α ≤ 2`, `0 < σ`, `0 < a`, `0 < b` (guarded to `0`
   otherwise), cumulative distribution recovery, support concentration `generalBSMeasure_Iic_zero`,
   atomlessness, and exact median quantile `b`.
4. **Classical Gaussian reduction and concrete benchmarks**: exact specialization at `α = 2` and
   Nolan scale `σ = σX / √2` to `cdf (gaussianReal 0 1) ((σX * a)⁻¹ * bsTransform 2 (t / b))`,
   reciprocal symmetry `generalBSCDF 2 σ a b (b ^ 2 / t) = 1 - generalBSCDF 2 σ a b t`, and
   non-Gaussian benchmark evaluations at `α = 3 / 2`.

## Main declarations

* `PaperLib.ProbabilityTheory.bsTransform`,
  `PaperLib.ProbabilityTheory.strictMonoOn_bsTransform`,
  `PaperLib.ProbabilityTheory.continuousOn_bsTransform`,
  `PaperLib.ProbabilityTheory.tendsto_bsTransform_nhdsGT_zero`,
  `PaperLib.ProbabilityTheory.tendsto_bsTransform_atTop`,
  `PaperLib.ProbabilityTheory.bsTransform_reparam_eq`:
  generalized Birnbaum–Saunders transformation, monotonicity, limits, and fatigue
  reparameterization.
* `PaperLib.ProbabilityTheory.generalBSCDF`,
  `PaperLib.ProbabilityTheory.generalBSCDF_at_scale`,
  `PaperLib.ProbabilityTheory.continuous_generalBSCDF`,
  `PaperLib.ProbabilityTheory.isCdf_generalBSCDF`,
  `PaperLib.ProbabilityTheory.hasDerivAt_generalBSCDF`,
  `PaperLib.ProbabilityTheory.not_isCdf_generalBSCDF_one`:
  generalized Birnbaum–Saunders CDF, continuity, CDF axioms, derivative, and boundary sharpness.
* `PaperLib.ProbabilityTheory.generalBSMeasure`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_generalBSMeasure`,
  `PaperLib.ProbabilityTheory.cdf_generalBSMeasure_eq`,
  `PaperLib.ProbabilityTheory.generalBSMeasure_Iic_zero`,
  `PaperLib.ProbabilityTheory.quantile_generalBSMeasure_half`:
  Lebesgue–Stieltjes probability measure, CDF recovery, nonpositive vanishing, and median quantile.
* `PaperLib.ProbabilityTheory.generalBSCDF_two_eq_classical`,
  `PaperLib.ProbabilityTheory.generalBSCDF_two_div_sq`,
  `PaperLib.ProbabilityTheory.generalBSCDF_three_halves_one`,
  `PaperLib.ProbabilityTheory.generalBSCDF_three_halves_zero`:
  classical `α = 2` Gaussian reduction, reciprocal symmetry, and concrete `α = 3 / 2` benchmarks.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Generalized Birnbaum–Saunders transformation -/

section Transform

/-- Generalized Birnbaum–Saunders transformation
`ξ_α(x) = x ^ (1 - 1 / α) - x ^ (-1 / α)` on `(0, ∞)`, guarded to `0` on `(-∞, 0]`. -/
def bsTransform (α x : ℝ) : ℝ :=
  if 0 < x then x ^ (1 - 1 / α) - x ^ (-1 / α) else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.bsTransform` at exponent `α`. -/
theorem bsTransform_def (α : ℝ) :
    bsTransform α = fun x ↦ if 0 < x then x ^ (1 - 1 / α) - x ^ (-1 / α) else 0 :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.bsTransform` at `(α, x)`. -/
@[simp, grind =]
theorem bsTransform_apply (α x : ℝ) :
    bsTransform α x = if 0 < x then x ^ (1 - 1 / α) - x ^ (-1 / α) else 0 :=
  (rfl)

/-- On `(0, ∞)`, `bsTransform α x` equals `x ^ (1 - 1 / α) - x ^ (-1 / α)`. -/
theorem bsTransform_of_pos {α x : ℝ} (hx : 0 < x) :
    bsTransform α x = x ^ (1 - 1 / α) - x ^ (-1 / α) :=
  ite_eq_left hx

/-- On `(-∞, 0]`, `bsTransform α x` vanishes. -/
theorem bsTransform_of_nonpos {α x : ℝ} (hx : x ≤ 0) :
    bsTransform α x = 0 :=
  ite_eq_right (not_lt.mpr hx)

/-- Multiplicative factorization `bsTransform α x = (x - 1) * x ^ (-1 / α)` for `0 < x`. -/
theorem bsTransform_eq_sub_one_mul {α x : ℝ} (hx : 0 < x) :
    bsTransform α x = (x - 1) * x ^ (-1 / α) := by
  rw [bsTransform_of_pos hx, sub_mul, one_mul,
    show x * x ^ (-1 / α) = x ^ (1 : ℝ) * x ^ (-1 / α) by rw [Real.rpow_one],
    ← Real.rpow_add hx, show (1 : ℝ) + -1 / α = 1 - 1 / α by ring]

/-- At `x = 1`, `bsTransform α 1` vanishes for every `α : ℝ`. -/
theorem bsTransform_one (α : ℝ) : bsTransform α 1 = 0 := by
  simp [bsTransform_apply]

/-- On `(0, 1)`, `bsTransform α x` is strictly negative for every `α : ℝ`. -/
theorem bsTransform_lt_zero {α x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    bsTransform α x < 0 := by
  rw [bsTransform_eq_sub_one_mul hx0]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hx1) (Real.rpow_pos_of_pos hx0 _)

/-- On `(1, ∞)`, `bsTransform α x` is strictly positive for every `α : ℝ`. -/
theorem bsTransform_pos {α x : ℝ} (hx1 : 1 < x) :
    0 < bsTransform α x := by
  have hx0 : 0 < x := zero_lt_one.trans hx1
  rw [bsTransform_eq_sub_one_mul hx0]
  exact mul_pos (sub_pos.mpr hx1) (Real.rpow_pos_of_pos hx0 _)

/-- On `(0, ∞)`, `bsTransform α x` vanishes if and only if `x = 1`. -/
theorem bsTransform_eq_zero_iff_of_pos {α x : ℝ} (hx : 0 < x) :
    bsTransform α x = 0 ↔ x = 1 := by
  rw [bsTransform_eq_sub_one_mul hx, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (Real.rpow_pos_of_pos hx _).ne'

/-- At `α = 2` and `0 < x`, `bsTransform 2 x` reduces to the classical Birnbaum–Saunders
transformation `√x - 1 / √x`. -/
theorem bsTransform_two_eq {x : ℝ} (hx : 0 < x) :
    bsTransform 2 x = √x - 1 / √x := by
  rw [bsTransform_of_pos hx, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (-1 : ℝ) / 2 = -(1 / 2) by norm_num, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]

/-- Reciprocal antisymmetry of the classical transformation: for `0 < x`,
`bsTransform 2 x⁻¹ = -bsTransform 2 x`. -/
theorem bsTransform_two_inv {x : ℝ} (hx : 0 < x) :
    bsTransform 2 x⁻¹ = -bsTransform 2 x := by
  rw [bsTransform_two_eq (inv_pos.mpr hx), bsTransform_two_eq hx, Real.sqrt_inv, one_div, inv_inv,
    one_div]
  ring

/-- For every `α : ℝ`, `bsTransform α` is continuous on `Ioi 0`. -/
theorem continuousOn_bsTransform (α : ℝ) : ContinuousOn (bsTransform α) (Ioi 0) := by
  refine ContinuousOn.congr ?_ fun x hx ↦ bsTransform_of_pos hx
  intro x (hx : 0 < x)
  exact ((continuousAt_id.rpow_const (Or.inl hx.ne')).sub
    (continuousAt_id.rpow_const (Or.inl hx.ne'))).continuousWithinAt

/-- Pointwise derivative of `bsTransform α` at every `x > 0`. -/
theorem hasDerivAt_bsTransform (α : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (bsTransform α) ((1 - 1 / α) * x ^ (-1 / α) + 1 / α * x ^ (-1 / α - 1)) x := by
  have heq : bsTransform α =ᶠ[𝓝 x] fun y ↦ y ^ (1 - 1 / α) - y ^ (-1 / α) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact bsTransform_of_pos hy
  have hd₁ : HasDerivAt (fun y : ℝ ↦ y ^ (1 - 1 / α)) ((1 - 1 / α) * x ^ (-1 / α)) x := by
    refine (Real.hasDerivAt_rpow_const (p := 1 - 1 / α) (Or.inl hx.ne')).congr_deriv ?_
    rw [show 1 - 1 / α - 1 = -1 / α by ring]
  have hd₂ : HasDerivAt (fun y : ℝ ↦ y ^ (-1 / α)) ((-1 / α) * x ^ (-1 / α - 1)) x :=
    Real.hasDerivAt_rpow_const (p := -1 / α) (Or.inl hx.ne')
  refine (hd₁.sub hd₂).congr_of_eventuallyEq heq |>.congr_deriv ?_
  ring

/-- For `1 ≤ α`, `bsTransform α` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_bsTransform {α : ℝ} (hα : 1 ≤ α) :
    StrictMonoOn (bsTransform α) (Ioi 0) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hinv_pos : 0 < 1 / α := one_div_pos.mpr hα0
  have hexp_nonneg : 0 ≤ 1 - 1 / α := sub_nonneg.mpr (div_le_one_of_le₀ hα hα0.le)
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  rw [bsTransform_of_pos hx, bsTransform_of_pos hy]
  have h1 : x ^ (1 - 1 / α) ≤ y ^ (1 - 1 / α) := Real.rpow_le_rpow hx.le hxy.le hexp_nonneg
  have h2 : y ^ (-1 / α) < x ^ (-1 / α) := by
    rw [neg_div, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_lt_rpow hx.le hxy hinv_pos)
  linarith

/-- For `0 < α`, `bsTransform α x → -∞` as `x → 0⁺`. -/
theorem tendsto_bsTransform_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (bsTransform α) (𝓝[>] 0) atBot := by
  have hneg : -1 / α < 0 := by
    rw [neg_div]
    exact neg_neg_of_pos (one_div_pos.mpr hα)
  have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero] using
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - x).tendsto 0).mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (-1 / α)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero hneg
  have hprod : Tendsto (fun x : ℝ ↦ -((1 - x) * x ^ (-1 / α))) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.pos_mul_atTop zero_lt_one hsub hpow)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [bsTransform_eq_sub_one_mul hx]
  ring

/-- For `1 < α`, `bsTransform α x → +∞` as `x → +∞`. -/
theorem tendsto_bsTransform_atTop {α : ℝ} (hα : 1 < α) :
    Tendsto (bsTransform α) atTop atTop := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hexp : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 - 1 / α)) atTop atTop := tendsto_rpow_atTop hexp
  have h2 : Tendsto (fun x : ℝ ↦ -(x ^ (-1 / α))) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_rpow_neg_atTop (one_div_pos.mpr hα0)).neg
  refine (Tendsto.atTop_add h1 h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [bsTransform_of_pos hx]
  ring

/-- Boundary sharpness at `α = 1`: `bsTransform 1 x = 1 - x⁻¹` tends to `1` (not `+∞`) at `+∞`. -/
theorem tendsto_bsTransform_one_atTop :
    Tendsto (bsTransform 1) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [bsTransform_of_pos hx, div_one, sub_self, Real.rpow_zero,
    show (-1 : ℝ) / 1 = -1 by norm_num, Real.rpow_neg_one]

/-- Fatigue-damage reparameterization identity: for `0 < t`, `0 < μ`, `0 < s₀`, and `α ≠ 0`,
`(t * μ - s₀) / t ^ (1 / α)` equals
`(μ ^ (-1 / α) * s₀ ^ (-(1 - 1 / α)))⁻¹ * bsTransform α (t / (s₀ / μ))`. -/
theorem bsTransform_reparam_eq {α t μ s₀ : ℝ} (ht : 0 < t) (hμ : 0 < μ) (hs₀ : 0 < s₀)
    (hα : α ≠ 0) :
    (t * μ - s₀) / t ^ (1 / α) =
      (μ ^ (-1 / α) * s₀ ^ (-(1 - 1 / α)))⁻¹ * bsTransform α (t / (s₀ / μ)) := by
  have hbs : 0 < t / (s₀ / μ) := div_pos ht (div_pos hs₀ hμ)
  rw [bsTransform_eq_sub_one_mul hbs]
  have hdiv : t / (s₀ / μ) = t * μ / s₀ := div_div_eq_mul_div t s₀ μ
  have hsub : t * μ / s₀ - 1 = (t * μ - s₀) / s₀ := by
    rw [sub_div, div_self hs₀.ne']
  have hpow : (t * μ / s₀) ^ (-1 / α) =
      t ^ (-1 / α) * μ ^ (-1 / α) / s₀ ^ (-1 / α) := by
    rw [Real.div_rpow (mul_pos ht hμ).le hs₀.le, Real.mul_rpow ht.le hμ.le]
  have hs₀_exp : s₀ ^ (1 - 1 / α) / s₀ ^ (-1 / α) = s₀ := by
    rw [← Real.rpow_sub hs₀, one_sub_div hα, neg_div, sub_neg_eq_add, ← add_div,
      sub_add_cancel, div_self hα, Real.rpow_one]
  have ht_inv : t ^ (-1 / α) = (t ^ (1 / α))⁻¹ := by
    rw [neg_div, Real.rpow_neg ht.le]
  have hμ_ne : μ ^ (-1 / α) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  have hs_inv : (s₀ ^ (-(1 - 1 / α)))⁻¹ = s₀ ^ (1 - 1 / α) := by
    rw [Real.rpow_neg hs₀.le, inv_inv]
  rw [hdiv, hsub, hpow, mul_inv, hs_inv, ht_inv]
  calc
    (t * μ - s₀) / t ^ (1 / α)
        = (t * μ - s₀) / s₀ * (s₀ ^ (1 - 1 / α) / s₀ ^ (-1 / α)) * (t ^ (1 / α))⁻¹ := by
          rw [hs₀_exp, div_mul_cancel₀ _ hs₀.ne', div_eq_mul_inv]
    _ = ((μ ^ (-1 / α))⁻¹ * s₀ ^ (1 - 1 / α)) *
          ((t * μ - s₀) / s₀ * ((t ^ (1 / α))⁻¹ * μ ^ (-1 / α) / s₀ ^ (-1 / α))) := by
          field_simp [hs₀.ne', hμ_ne, (Real.rpow_pos_of_pos hs₀ (-1 / α)).ne']

end Transform

/-! ### Centered symmetric stable symmetry and generalized Birnbaum–Saunders CDF -/

section GeneralBSCDF

/-- Reflection symmetry of the CDF of a positive-scale centered symmetric `α`-stable law:
`cdf (stableMeasure α 0 σ 0) (-x) = 1 - cdf (stableMeasure α 0 σ 0) x`. -/
theorem cdf_stableMeasure_zero_skew_neg {α : ℝ} {σ : ℝ≥0} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (x : ℝ) :
    cdf (TauCeti.Probability.stableMeasure α 0 σ 0) (-x) =
      1 - cdf (TauCeti.Probability.stableMeasure α 0 σ 0) x := by
  let μ := TauCeti.Probability.stableMeasure α 0 σ 0
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα2⟩ (by norm_num) σ 0
  have hneg : μ.neg = μ := by
    rw [Measure.neg_def]
    simp [μ]
  have hsing : μ {-(-x)} = 0 := TauCeti.Probability.stableMeasure_singleton hσ (-(-x))
  have h := Measure.cdf_neg_of_measure_singleton_eq_zero (μ := μ) (x := -x) hsing
  simpa [μ, hneg, neg_neg] using h

/-- The CDF of a positive-scale centered symmetric `α`-stable law equals `1 / 2` at `0`. -/
theorem cdf_stableMeasure_zero_skew_zero {α : ℝ} {σ : ℝ≥0} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) :
    cdf (TauCeti.Probability.stableMeasure α 0 σ 0) 0 = 1 / 2 := by
  have h := cdf_stableMeasure_zero_skew_neg hα0 hα2 hσ 0
  rw [neg_zero] at h
  linarith

/-- Cumulative distribution function of the four-parameter generalized Birnbaum–Saunders
distribution driven by Nolan's centered symmetric `α`-stable law `stableMeasure α 0 σ 0`:
`cdf (stableMeasure α 0 σ 0) (a⁻¹ * bsTransform α (t / b))` for `0 < t`, and `0` for `t ≤ 0`. -/
def generalBSCDF (α : ℝ) (σ : ℝ≥0) (a b t : ℝ) : ℝ :=
  if 0 < t then cdf (TauCeti.Probability.stableMeasure α 0 σ 0) (a⁻¹ * bsTransform α (t / b))
  else 0

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.generalBSCDF` at `(α, σ, a, b)`. -/
theorem generalBSCDF_def (α : ℝ) (σ : ℝ≥0) (a b : ℝ) :
    generalBSCDF α σ a b = fun t ↦
      if 0 < t then cdf (TauCeti.Probability.stableMeasure α 0 σ 0) (a⁻¹ * bsTransform α (t / b))
      else 0 :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.generalBSCDF` at `(α, σ, a, b, t)`. -/
@[grind =]
theorem generalBSCDF_apply (α : ℝ) (σ : ℝ≥0) (a b t : ℝ) :
    generalBSCDF α σ a b t =
      if 0 < t then cdf (TauCeti.Probability.stableMeasure α 0 σ 0) (a⁻¹ * bsTransform α (t / b))
      else 0 :=
  (rfl)

/-- On `(-∞, 0]`, `generalBSCDF α σ a b t` vanishes. -/
@[simp, grind =]
theorem generalBSCDF_of_nonpos {α : ℝ} {σ : ℝ≥0} {a b t : ℝ} (ht : t ≤ 0) :
    generalBSCDF α σ a b t = 0 :=
  ite_eq_right (not_lt.mpr ht)

/-- On `(0, ∞)`, `generalBSCDF α σ a b t` equals
`cdf (stableMeasure α 0 σ 0) (a⁻¹ * bsTransform α (t / b))`. -/
theorem generalBSCDF_of_pos {α : ℝ} {σ : ℝ≥0} {a b t : ℝ} (ht : 0 < t) :
    generalBSCDF α σ a b t =
      cdf (TauCeti.Probability.stableMeasure α 0 σ 0) (a⁻¹ * bsTransform α (t / b)) :=
  ite_eq_left ht

/-- At the scale point `t = b` (`0 < b`), `generalBSCDF α σ a b b = 1 / 2` for `0 < α ≤ 2` and
`0 < σ`. -/
theorem generalBSCDF_at_scale {α : ℝ} {σ : ℝ≥0} {a b : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (hb : 0 < b) :
    generalBSCDF α σ a b b = 1 / 2 := by
  rw [generalBSCDF_of_pos hb, div_self hb.ne', bsTransform_one, mul_zero]
  exact cdf_stableMeasure_zero_skew_zero hα0 hα2 hσ

/-- Positive scale invariance: for `0 < c`, `generalBSCDF α σ a (c * b) (c * t)` equals
`generalBSCDF α σ a b t`. -/
theorem generalBSCDF_mul_scale (α : ℝ) (σ : ℝ≥0) (a b t : ℝ) {c : ℝ} (hc : 0 < c) :
    generalBSCDF α σ a (c * b) (c * t) = generalBSCDF α σ a b t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [generalBSCDF_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le ht),
      generalBSCDF_of_nonpos ht]
  · rw [generalBSCDF_of_pos (mul_pos hc ht), generalBSCDF_of_pos ht, mul_div_mul_left t b hc.ne']

/-- For `0 < α ≤ 2`, `0 < σ`, `0 < a`, and `0 < b`, `generalBSCDF α σ a b` is continuous on `ℝ`. -/
theorem continuous_generalBSCDF {α : ℝ} {σ : ℝ≥0} {a b : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    Continuous (generalBSCDF α σ a b) := by
  let μ := TauCeti.Probability.stableMeasure α 0 σ 0
  have hcdf_cont : Continuous (cdf μ) :=
    TauCeti.Probability.continuous_cdf_stableMeasure ⟨hα0, hα2⟩ (by norm_num) hσ
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (generalBSCDF_of_nonpos hs.le).symm
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr ?_
        (generalBSCDF_of_nonpos le_rfl)
      intro s (hs : s < 0)
      exact generalBSCDF_of_nonpos hs.le
    · rw [ContinuousWithinAt, generalBSCDF_of_nonpos le_rfl]
      have hdiv : Tendsto (fun s : ℝ ↦ s / b) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa only [zero_div] using
            ((by fun_prop : Continuous fun s : ℝ ↦ s / b).tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          exact div_pos hs hb
      have hbs : Tendsto (fun s : ℝ ↦ a⁻¹ * bsTransform α (s / b)) (𝓝[>] 0) atBot :=
        Tendsto.const_mul_atBot (inv_pos.mpr ha)
          ((tendsto_bsTransform_nhdsGT_zero hα0).comp hdiv)
      refine ((tendsto_cdf_atBot μ).comp hbs).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      exact (generalBSCDF_of_pos hs).symm
  · have hbs_at : ContinuousAt (bsTransform α) (t / b) :=
      (continuousOn_bsTransform α (t / b) (div_pos ht hb)).continuousAt
        (Ioi_mem_nhds (div_pos ht hb))
    have hbs_cont : ContinuousAt (fun s : ℝ ↦ bsTransform α (s / b)) t :=
      ContinuousAt.comp (f := fun s ↦ s / b) hbs_at (by fun_prop)
    have hcomp : ContinuousAt (fun s : ℝ ↦ cdf μ (a⁻¹ * bsTransform α (s / b))) t :=
      hcdf_cont.continuousAt.comp (continuousAt_const.mul hbs_cont)
    refine hcomp.congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (generalBSCDF_of_pos hs).symm

/-- For `1 ≤ α ≤ 2`, `0 < σ`, `0 < a`, and `0 < b`, `generalBSCDF α σ a b` is strictly increasing
on `(0, ∞)`. -/
theorem strictMonoOn_generalBSCDF {α : ℝ} {σ : ℝ≥0} {a b : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (generalBSCDF α σ a b) (Ioi 0) := by
  have hcdf_mono : StrictMono (cdf (TauCeti.Probability.stableMeasure α 0 σ 0)) :=
    TauCeti.Probability.strictMono_cdf_stableMeasure_of_abs_lt_one
      ⟨zero_lt_one.trans_le hα1, hα2⟩ (by norm_num) hσ 0
  intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) h12
  rw [generalBSCDF_of_pos ht₁, generalBSCDF_of_pos ht₂]
  apply hcdf_mono
  exact mul_lt_mul_of_pos_left
    (strictMonoOn_bsTransform hα1 (div_pos ht₁ hb) (div_pos ht₂ hb)
      ((div_lt_div_iff_of_pos_right hb).mpr h12))
    (inv_pos.mpr ha)

/-- On `(0, ∞)`, `generalBSCDF α σ a b t` is strictly positive for `0 < α ≤ 2` and `0 < σ`. -/
theorem generalBSCDF_pos {α : ℝ} {σ : ℝ≥0} {a b t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (ht : 0 < t) :
    0 < generalBSCDF α σ a b t := by
  let μ := TauCeti.Probability.stableMeasure α 0 σ 0
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα2⟩ (by norm_num) σ 0
  have hstrict : StrictMono (cdf μ) :=
    TauCeti.Probability.strictMono_cdf_stableMeasure_of_abs_lt_one ⟨hα0, hα2⟩ (by norm_num) hσ 0
  rw [generalBSCDF_of_pos ht]
  exact (isCdf_cdf μ).pos_of_strictMono hstrict _

/-- On `ℝ`, `generalBSCDF α σ a b t` is strictly less than `1` for `0 < α ≤ 2` and `0 < σ`. -/
theorem generalBSCDF_lt_one {α : ℝ} {σ : ℝ≥0} (a b : ℝ) {t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) :
    generalBSCDF α σ a b t < 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [generalBSCDF_of_nonpos ht]
    exact zero_lt_one
  · let μ := TauCeti.Probability.stableMeasure α 0 σ 0
    let _ : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨hα0, hα2⟩ (by norm_num) σ 0
    have hstrict : StrictMono (cdf μ) :=
      TauCeti.Probability.strictMono_cdf_stableMeasure_of_abs_lt_one ⟨hα0, hα2⟩ (by norm_num) hσ 0
    rw [generalBSCDF_of_pos ht]
    exact (isCdf_cdf μ).lt_one_of_strictMono hstrict _

/-- Pointwise derivative of `generalBSCDF α σ a b` on `(0, ∞)` in terms of
`TauCeti.Probability.stablePDFReal`. -/
theorem hasDerivAt_generalBSCDF {α : ℝ} {σ : ℝ≥0} {a b t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (hb : 0 < b) (ht : 0 < t) :
    HasDerivAt (generalBSCDF α σ a b)
      (TauCeti.Probability.stablePDFReal α 0 σ 0 (a⁻¹ * bsTransform α (t / b)) *
        (a⁻¹ * (((1 - 1 / α) * (t / b) ^ (-1 / α) +
          1 / α * (t / b) ^ (-1 / α - 1)) * b⁻¹))) t := by
  have heq : generalBSCDF α σ a b =ᶠ[𝓝 t]
      fun s ↦ cdf (TauCeti.Probability.stableMeasure α 0 σ 0) (a⁻¹ * bsTransform α (s / b)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact generalBSCDF_of_pos hs
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / b) b⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id t).div_const b
  have hbs : HasDerivAt (fun s ↦ bsTransform α (s / b))
      (((1 - 1 / α) * (t / b) ^ (-1 / α) + 1 / α * (t / b) ^ (-1 / α - 1)) * b⁻¹) t := by
    simpa [Function.comp_def] using (hasDerivAt_bsTransform α (div_pos ht hb)).comp t hdiv
  have hmul : HasDerivAt (fun s : ℝ ↦ a⁻¹ * bsTransform α (s / b))
      (a⁻¹ * (((1 - 1 / α) * (t / b) ^ (-1 / α) + 1 / α * (t / b) ^ (-1 / α - 1)) * b⁻¹)) t :=
    hbs.const_mul a⁻¹
  have hcdf : HasDerivAt
      (fun s ↦ cdf (TauCeti.Probability.stableMeasure α 0 σ 0) (a⁻¹ * bsTransform α (s / b)))
      (TauCeti.Probability.stablePDFReal α 0 σ 0 (a⁻¹ * bsTransform α (t / b)) *
        (a⁻¹ * (((1 - 1 / α) * (t / b) ^ (-1 / α) +
          1 / α * (t / b) ^ (-1 / α - 1)) * b⁻¹))) t := by
    simpa [Function.comp_def] using
      (TauCeti.Probability.hasDerivAt_cdf_stableMeasure ⟨hα0, hα2⟩ (by norm_num) hσ _).comp t hmul
  exact hcdf.congr_of_eventuallyEq heq

/-- For `1 < α ≤ 2`, `0 < σ`, `0 < a`, and `0 < b`, `generalBSCDF α σ a b` satisfies
`ProbabilityTheory.IsCdf`. -/
theorem isCdf_generalBSCDF {α : ℝ} {σ : ℝ≥0} {a b : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    IsCdf (generalBSCDF α σ a b) := by
  let μ := TauCeti.Probability.stableMeasure α 0 σ 0
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hcont : Continuous (generalBSCDF α σ a b) :=
    continuous_generalBSCDF hα0 hα2 hσ ha hb
  have hstrict : StrictMonoOn (generalBSCDF α σ a b) (Ioi 0) :=
    strictMonoOn_generalBSCDF hα1.le hα2 hσ ha hb
  refine ⟨?_, fun x ↦ hcont.continuousWithinAt, ?_, ?_⟩
  · intro t₁ t₂ h12
    rcases le_or_gt t₁ 0 with ht₁ | ht₁
    · rw [generalBSCDF_of_nonpos ht₁]
      rcases le_or_gt t₂ 0 with ht₂ | ht₂
      · rw [generalBSCDF_of_nonpos ht₂]
      · rw [generalBSCDF_of_pos ht₂]
        exact cdf_nonneg _ _
    · exact hstrict.monotoneOn ht₁ (ht₁.trans_le h12) h12
  · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    exact (generalBSCDF_of_nonpos ht).symm
  · have hdiv : Tendsto (fun t : ℝ ↦ t / b) atTop atTop :=
      Tendsto.atTop_div_const hb tendsto_id
    have hbs : Tendsto (fun t : ℝ ↦ a⁻¹ * bsTransform α (t / b)) atTop atTop :=
      Tendsto.const_mul_atTop (inv_pos.mpr ha) ((tendsto_bsTransform_atTop hα1).comp hdiv)
    refine ((tendsto_cdf_atTop μ).comp hbs).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (generalBSCDF_of_pos ht).symm

/-- Sharpness of `1 < α` in `isCdf_generalBSCDF`: at the Cauchy boundary `α = 1`,
`generalBSCDF 1 1 1 1` tends to `cdf (stableMeasure 1 0 1 0) 1 < 1` at `+∞` and hence does not
satisfy `IsCdf`. -/
theorem not_isCdf_generalBSCDF_one : ¬ IsCdf (generalBSCDF 1 1 1 1) := by
  intro h
  let μ := TauCeti.Probability.stableMeasure 1 0 1 0
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure ⟨one_pos, one_le_two⟩ (by norm_num) 1 0
  have hcont : Continuous (cdf μ) :=
    TauCeti.Probability.continuous_cdf_stableMeasure ⟨one_pos, one_le_two⟩ (by norm_num) one_pos
  have hstrict : StrictMono (cdf μ) :=
    TauCeti.Probability.strictMono_cdf_stableMeasure_of_abs_lt_one
      ⟨one_pos, one_le_two⟩ (by norm_num) one_pos 0
  have hlim : Tendsto (generalBSCDF 1 1 1 1) atTop (𝓝 (cdf μ 1)) := by
    have hcomp : Tendsto (fun t : ℝ ↦ cdf μ (bsTransform 1 t)) atTop (𝓝 (cdf μ 1)) :=
      (hcont.tendsto 1).comp tendsto_bsTransform_one_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [μ, generalBSCDF_of_pos ht]
  have heq : cdf μ 1 = 1 := tendsto_nhds_unique hlim h.tendsto_atTop
  exact ((isCdf_cdf μ).lt_one_of_strictMono hstrict 1).ne heq

end GeneralBSCDF

/-! ### Lebesgue–Stieltjes Borel probability measure -/

section GeneralBSMeasure

/-- Borel measure on `ℝ` of the four-parameter generalized Birnbaum–Saunders distribution, defined
via the Lebesgue–Stieltjes measure of `generalBSCDF α σ a b` for `1 < α ≤ 2`, `0 < σ`, `0 < a`,
`0 < b`, and guarded to the zero measure outside this valid parameter domain. -/
def generalBSMeasure (α : ℝ) (σ : ℝ≥0) (a b : ℝ) : Measure ℝ :=
  if h : 1 < α ∧ α ≤ 2 ∧ 0 < σ ∧ 0 < a ∧ 0 < b then
    (isCdf_generalBSCDF h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).toStieltjesFunction.measure
  else 0

/-- Structural unfolding of `PaperLib.ProbabilityTheory.generalBSMeasure`. -/
theorem generalBSMeasure_def (α : ℝ) (σ : ℝ≥0) (a b : ℝ) :
    generalBSMeasure α σ a b =
      if h : 1 < α ∧ α ≤ 2 ∧ 0 < σ ∧ 0 < a ∧ 0 < b then
        (isCdf_generalBSCDF h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).toStieltjesFunction.measure
      else 0 :=
  (rfl)

/-- On the valid parameter domain, `generalBSMeasure α σ a b` is the Lebesgue–Stieltjes measure
associated with `isCdf_generalBSCDF`. -/
theorem generalBSMeasure_of_valid {α : ℝ} {σ : ℝ≥0} {a b : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    generalBSMeasure α σ a b =
      (isCdf_generalBSCDF hα1 hα2 hσ ha hb).toStieltjesFunction.measure := by
  rw [generalBSMeasure_def, dite_eq_left ⟨hα1, hα2, hσ, ha, hb⟩]

/-- Outside the valid parameter domain, `generalBSMeasure α σ a b` is the zero measure. -/
theorem generalBSMeasure_of_not_valid {α : ℝ} {σ : ℝ≥0} {a b : ℝ}
    (h : ¬(1 < α ∧ α ≤ 2 ∧ 0 < σ ∧ 0 < a ∧ 0 < b)) :
    generalBSMeasure α σ a b = 0 := by
  rw [generalBSMeasure_def, dite_eq_right h]

/-- For `1 < α ≤ 2`, `0 < σ`, `0 < a`, and `0 < b`, `generalBSMeasure α σ a b` is a Borel
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_generalBSMeasure {α : ℝ} {σ : ℝ≥0} {a b : ℝ} (hα1 : 1 < α)
    (hα2 : α ≤ 2) (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (generalBSMeasure α σ a b) := by
  rw [generalBSMeasure_of_valid hα1 hα2 hσ ha hb]
  exact (isCdf_generalBSCDF hα1 hα2 hσ ha hb).isProbabilityMeasure_measure

/-- For all parameter values `(α, σ, a, b)`, `generalBSMeasure α σ a b` is a finite measure. -/
instance instIsFiniteMeasureGeneralBSMeasure (α : ℝ) (σ : ℝ≥0) (a b : ℝ) :
    IsFiniteMeasure (generalBSMeasure α σ a b) := by
  by_cases h : 1 < α ∧ α ≤ 2 ∧ 0 < σ ∧ 0 < a ∧ 0 < b
  · let _ : IsProbabilityMeasure (generalBSMeasure α σ a b) :=
      isProbabilityMeasure_generalBSMeasure h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    infer_instance
  · rw [generalBSMeasure_of_not_valid h]
    infer_instance

/-- On the valid parameter domain, `ProbabilityTheory.cdf (generalBSMeasure α σ a b)` recovers
`generalBSCDF α σ a b` pointwise. -/
theorem cdf_generalBSMeasure_eq {α : ℝ} {σ : ℝ≥0} {a b : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    cdf (generalBSMeasure α σ a b) t = generalBSCDF α σ a b t := by
  rw [generalBSMeasure_of_valid hα1 hα2 hσ ha hb]
  exact congrFun (isCdf_generalBSCDF hα1 hα2 hσ ha hb).cdf_measure t

/-- Function-level equality between `cdf (generalBSMeasure α σ a b)` and `generalBSCDF α σ a b`. -/
theorem coe_cdf_generalBSMeasure {α : ℝ} {σ : ℝ≥0} {a b : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    (cdf (generalBSMeasure α σ a b) : ℝ → ℝ) = generalBSCDF α σ a b :=
  funext (cdf_generalBSMeasure_eq hα1 hα2 hσ ha hb)

/-- Every closed ray `(-∞, t]` with `t ≤ 0` has zero mass under `generalBSMeasure α σ a b`. -/
theorem generalBSMeasure_Iic_of_nonpos (α : ℝ) (σ : ℝ≥0) (a b : ℝ) {t : ℝ} (ht : t ≤ 0) :
    generalBSMeasure α σ a b (Iic t) = 0 := by
  by_cases h : 1 < α ∧ α ≤ 2 ∧ 0 < σ ∧ 0 < a ∧ 0 < b
  · have hF := isCdf_generalBSCDF h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    have hbot : Tendsto hF.toStieltjesFunction atBot (𝓝 0) := by
      rw [hF.coe_toStieltjesFunction]
      exact hF.tendsto_atBot
    rw [generalBSMeasure_of_valid h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2,
      StieltjesFunction.measure_Iic hF.toStieltjesFunction hbot t,
      hF.coe_toStieltjesFunction, generalBSCDF_of_nonpos ht, sub_zero, ENNReal.ofReal_zero]
  · rw [generalBSMeasure_of_not_valid h]
    simp

/-- `generalBSMeasure α σ a b` assigns zero mass to the nonpositive half-line `(-∞, 0]`. -/
@[simp]
theorem generalBSMeasure_Iic_zero (α : ℝ) (σ : ℝ≥0) (a b : ℝ) :
    generalBSMeasure α σ a b (Iic 0) = 0 :=
  generalBSMeasure_Iic_of_nonpos α σ a b le_rfl

/-- `generalBSMeasure α σ a b` has no atoms for any parameters `(α, σ, a, b)`. -/
instance instNullSingletonClassGeneralBSMeasure (α : ℝ) (σ : ℝ≥0) (a b : ℝ) :
    NullSingletonClass (generalBSMeasure α σ a b) := by
  refine ⟨fun x ↦ ?_⟩
  by_cases h : 1 < α ∧ α ≤ 2 ∧ 0 < σ ∧ 0 < a ∧ 0 < b
  · let _ : IsProbabilityMeasure (generalBSMeasure α σ a b) :=
      isProbabilityMeasure_generalBSMeasure h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
    rw [← Measure.continuousAt_cdf_iff (generalBSMeasure α σ a b) x,
      coe_cdf_generalBSMeasure h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2]
    exact (continuous_generalBSCDF (zero_lt_one.trans h.1) h.2.1 h.2.2.1 h.2.2.2.1
      h.2.2.2.2).continuousAt
  · rw [generalBSMeasure_of_not_valid h]
    simp

/-- For `1 < α ≤ 2`, `0 < σ`, `0 < a`, and `0 < b`, the lower generalized inverse of
`generalBSCDF α σ a b` at `1 / 2` equals the scale parameter `b`. -/
theorem genInvCdf_generalBSCDF_half {α : ℝ} {σ : ℝ≥0} {a b : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    genInvCdf (generalBSCDF α σ a b) (1 / 2) = b := by
  have hF := isCdf_generalBSCDF hα1 hα2 hσ ha hb
  have hmed : generalBSCDF α σ a b b = 1 / 2 :=
    generalBSCDF_at_scale (zero_lt_one.trans hα1) hα2 hσ hb
  have hstrict : StrictMonoOn (generalBSCDF α σ a b) (Ioi 0) :=
    strictMonoOn_generalBSCDF hα1.le hα2 hσ ha hb
  refine le_antisymm (hF.genInvCdf_le_of_le (by norm_num) hmed.symm.le) ?_
  by_contra! hlt
  have hval : 1 / 2 ≤ generalBSCDF α σ a b (genInvCdf (generalBSCDF α σ a b) (1 / 2)) :=
    hF.le_apply_genInvCdf (by norm_num)
  set q := genInvCdf (generalBSCDF α σ a b) (1 / 2)
  rcases le_or_gt q 0 with hq | hq
  · rw [generalBSCDF_of_nonpos hq] at hval
    linarith
  · have hlt_val : generalBSCDF α σ a b q < generalBSCDF α σ a b b := hstrict hq hb hlt
    rw [hmed] at hlt_val
    linarith

/-- For `1 < α ≤ 2`, `0 < σ`, `0 < a`, and `0 < b`, the median (`1 / 2`-quantile) of
`generalBSMeasure α σ a b` equals `b`. -/
theorem quantile_generalBSMeasure_half {α : ℝ} {σ : ℝ≥0} {a b : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) :
    (generalBSMeasure α σ a b).quantile (1 / 2) = b := by
  rw [generalBSMeasure_of_valid hα1 hα2 hσ ha hb,
    (isCdf_generalBSCDF hα1 hα2 hσ ha hb).quantile_measure,
    genInvCdf_generalBSCDF_half hα1 hα2 hσ ha hb]

end GeneralBSMeasure

/-! ### Classical Gaussian specialization, reciprocal duality, and benchmarks -/

section ClassicalAndBenchmarks

/-- Classical Gaussian reduction at `α = 2`: for `0 < σX`, `0 < a`, `0 < b`, and `0 < t`,
evaluating `generalBSCDF` at Nolan scale `⟨σX / √2, _⟩` recovers the classical Birnbaum–Saunders
CDF `cdf (gaussianReal 0 1) ((σX * a)⁻¹ * bsTransform 2 (t / b))`. -/
theorem generalBSCDF_two_eq_classical {σX a b t : ℝ} (hσX : 0 < σX) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) :
    generalBSCDF 2 ⟨σX / √2, div_nonneg hσX.le (Real.sqrt_nonneg 2)⟩ a b t =
      cdf (gaussianReal 0 1) ((σX * a)⁻¹ * bsTransform 2 (t / b)) := by
  set s : ℝ≥0 := ⟨σX / √2, div_nonneg hσX.le (Real.sqrt_nonneg 2)⟩
  have hv_coe : ((2 * s ^ 2 : ℝ≥0) : ℝ) = σX ^ 2 := by
    change 2 * (σX / √2) ^ 2 = σX ^ 2
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  have hv_ne : (2 * s ^ 2 : ℝ≥0) ≠ 0 :=
    NNReal.coe_ne_zero.mp (hv_coe.trans_ne (pow_ne_zero 2 hσX.ne'))
  rw [generalBSCDF_of_pos ht, TauCeti.Probability.stableMeasure_two (by norm_num) s 0,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne, hv_coe, sub_zero,
    Real.sqrt_sq hσX.le, bsTransform_of_pos (div_pos ht hb)]
  congr 1
  field_simp [hσX.ne', ha.ne']

/-- Explicit square-root form of `generalBSCDF_two_eq_classical` for `0 < σX`, `0 < a`, `0 < b`,
and `0 < t`. -/
theorem generalBSCDF_two_eq_classical_sqrt {σX a b t : ℝ} (hσX : 0 < σX) (ha : 0 < a)
    (hb : 0 < b) (ht : 0 < t) :
    generalBSCDF 2 ⟨σX / √2, div_nonneg hσX.le (Real.sqrt_nonneg 2)⟩ a b t =
      cdf (gaussianReal 0 1) ((σX * a)⁻¹ * (√(t / b) - 1 / √(t / b))) := by
  rw [generalBSCDF_two_eq_classical hσX ha hb ht, bsTransform_two_eq (div_pos ht hb)]

/-- Reciprocal symmetry of the `α = 2` Birnbaum–Saunders CDF: for `0 < σ`, `0 < b`, and `0 < t`,
`generalBSCDF 2 σ a b (b ^ 2 / t) = 1 - generalBSCDF 2 σ a b t`. -/
theorem generalBSCDF_two_div_sq {σ : ℝ≥0} (a : ℝ) {b t : ℝ} (hσ : 0 < σ) (hb : 0 < b)
    (ht : 0 < t) :
    generalBSCDF 2 σ a b (b ^ 2 / t) = 1 - generalBSCDF 2 σ a b t := by
  have hbt : 0 < b ^ 2 / t := div_pos (sq_pos_of_pos hb) ht
  have hratio : b ^ 2 / t / b = (t / b)⁻¹ := by
    field_simp [hb.ne', ht.ne']
  rw [generalBSCDF_of_pos hbt, generalBSCDF_of_pos ht, hratio,
    bsTransform_two_inv (div_pos ht hb), mul_neg,
    cdf_stableMeasure_zero_skew_neg zero_lt_two le_rfl hσ]

/-- Concrete non-Gaussian benchmark evaluation: at `α = 3 / 2` and unit parameters,
`generalBSCDF (3 / 2) 1 1 1 1 = 1 / 2`. -/
theorem generalBSCDF_three_halves_one :
    generalBSCDF (3 / 2) 1 1 1 1 = 1 / 2 :=
  generalBSCDF_at_scale (by norm_num) (by norm_num) one_pos one_pos

/-- Concrete boundary benchmark evaluation: at `α = 3 / 2`, unit parameters, and `t = 0`,
`generalBSCDF (3 / 2) 1 1 1 0 = 0`. -/
theorem generalBSCDF_three_halves_zero :
    generalBSCDF (3 / 2) 1 1 1 0 = 0 :=
  generalBSCDF_of_nonpos le_rfl

/-- Concrete non-vacuity witness for `isCdf_generalBSCDF` at the non-Gaussian index `α = 3 / 2`. -/
theorem isCdf_generalBSCDF_three_halves :
    IsCdf (generalBSCDF (3 / 2) 1 1 1) :=
  isCdf_generalBSCDF (by norm_num) (by norm_num) one_pos one_pos one_pos

/-- Concrete non-vacuity witness for `isProbabilityMeasure_generalBSMeasure` at `α = 3 / 2`. -/
theorem isProbabilityMeasure_generalBSMeasure_three_halves :
    IsProbabilityMeasure (generalBSMeasure (3 / 2) 1 1 1) :=
  isProbabilityMeasure_generalBSMeasure (by norm_num) (by norm_num) one_pos one_pos one_pos

end ClassicalAndBenchmarks

end PaperLib.ProbabilityTheory
