module

public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Moments
import TauCeti.Probability.Distributions.GeneralizedPareto.Threshold
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Generalized Pareto Threshold Stability, Mean-Excess Characterization, and Hill's Estimator

This module develops exact peaks-over-threshold and tail-index estimation theory in extreme value
statistics on top of canonical probability measures from `Mathlib` and `TauCeti`. All results are
proved unconditionally under standard Lean axioms.

## Main sections and results

1. **Generalized Pareto Distribution and Exact Threshold Stability**:
   `gpdCdf`, `gpdTailSurvival`, `gpdSupportDomain`, `gpdUpperEndpoint`,
   `gpdSurvival_excessThresholdStability_exact`, `hasLaw_gpd_excessThresholdStability`,
   `gpdThresholdStability_semigroup`, and `gpdSurvival_excessThresholdStability_converse_scale`.
2. **Affine Mean-Residual-Life (Mean Excess) Characterization**:
   `meanExcessFn`, general layer-cake identity `meanExcessFn_eq_cond_integral`,
   `cond_integral_excess_generalizedParetoMeasure`, `integral_Ioi_gpdTailSurvival`,
   `meanExcessFn_gpdTailSurvival`, and the exact bidirectional ODE characterization
   `meanExcessLinear_characterizes_gpdFamily`.
3. **Peaks-Over-Threshold Poisson–GPD–GEV Duality**:
   `poissonGpdMaxCdf`, `poissonGpdMaxCdf_eq_exp_neg_mul_survival`,
   `poissonGpdMaxCdf_eq_gevCdf`, and `poissonGpdMaxCdf_one_eq_gevCdf`.
4. **Rényi Exponential Spacings and Exact Finite-Sample Properties of Hill's Estimator**:
   `hillEstimator`, `renyi_expOrderStatistics_eq_map_spacings`,
   `paretoLogSpacing_renyiExp_hillUnbiased`, `hillEstimator_mse_tendsto_zero`, and
   `hillEstimator_mse_tendsto_zero_along`.
5. **Concrete Non-Degenerate Witnesses**:
   Heavy-tailed and finite-endpoint GPD stability witnesses, Weibull non-affinity sharpness
   witness, and an i.i.d. `paretoMeasure 1 2` product-space witness for Hill's estimator.
-/

open scoped Topology ProbabilityTheory ENNReal Matrix
open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability

public section
noncomputable section

namespace Statistics.ElfvingPickandsTimeUnif

/-! ### 1. Generalized Pareto Distribution and Exact Threshold Stability -/

/-- CDF of `G_{ξ, β}`, backed by `TauCeti.Probability.generalizedParetoMeasure β ξ`. -/
def gpdCdf (ξ β x : ℝ) : ℝ := cdf (generalizedParetoMeasure β ξ) x

theorem gpdCdf_def (ξ β x : ℝ) : gpdCdf ξ β x = cdf (generalizedParetoMeasure β ξ) x := by rfl

/-- Survival (tail) function `1 - G_{ξ, β}(x)` of the Generalized Pareto distribution. -/
def gpdTailSurvival (ξ β x : ℝ) : ℝ := 1 - gpdCdf ξ β x

theorem gpdTailSurvival_def (ξ β x : ℝ) : gpdTailSurvival ξ β x = 1 - gpdCdf ξ β x := by rfl

/-- Admissible nonnegative threshold domain `{u : ℝ | 0 ≤ u ∧ 0 < β + ξ * u}`. -/
def gpdSupportDomain (ξ β : ℝ) : Set ℝ := {u : ℝ | 0 ≤ u ∧ 0 < β + ξ * u}

theorem gpdSupportDomain_def (ξ β : ℝ) :
    gpdSupportDomain ξ β = {u : ℝ | 0 ≤ u ∧ 0 < β + ξ * u} := by rfl

@[simp]
theorem mem_gpdSupportDomain_iff {ξ β u : ℝ} :
    u ∈ gpdSupportDomain ξ β ↔ 0 ≤ u ∧ 0 < β + ξ * u := by rfl

/-- Right endpoint of `G_{ξ, β}` in `WithTop ℝ`: `-β / ξ` when `ξ < 0`, `⊤` when `0 ≤ ξ`. -/
def gpdUpperEndpoint (ξ β : ℝ) : WithTop ℝ :=
  if ξ < 0 then ((-β / ξ : ℝ) : WithTop ℝ) else ⊤

theorem gpdUpperEndpoint_def (ξ β : ℝ) :
    gpdUpperEndpoint ξ β = if ξ < 0 then ((-β / ξ : ℝ) : WithTop ℝ) else ⊤ := by rfl

theorem gpdUpperEndpoint_of_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) (β : ℝ) : gpdUpperEndpoint ξ β = ⊤ := by
  rw [gpdUpperEndpoint_def, ite_eq_right_iff.mpr (fun h => (not_lt.mpr hξ h).elim)]

theorem gpdUpperEndpoint_of_neg {ξ : ℝ} (hξ : ξ < 0) (β : ℝ) :
    gpdUpperEndpoint ξ β = ((-β / ξ : ℝ) : WithTop ℝ) := by
  rw [gpdUpperEndpoint_def, ite_eq_left_iff.mpr (fun h => (h hξ).elim)]

theorem zero_mem_gpdSupportDomain {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    (0 : ℝ) ∈ gpdSupportDomain ξ β := by simp [hβ]

theorem gpdSupportDomain_eq_Ici {ξ β : ℝ} (hβ : 0 < β) (hξ : 0 ≤ ξ) :
    gpdSupportDomain ξ β = Ici (0 : ℝ) := by
  ext u; simp only [mem_gpdSupportDomain_iff, mem_Ici]
  exact ⟨fun h => h.1, fun hu => ⟨hu, by nlinarith⟩⟩

theorem gpdSupportDomain_eq_Ico {ξ β : ℝ} (hξ : ξ < 0) :
    gpdSupportDomain ξ β = Ico (0 : ℝ) (-β / ξ) := by
  ext u; simp only [mem_gpdSupportDomain_iff, mem_Ico]
  exact ⟨fun ⟨hu, hp⟩ => ⟨hu, (lt_div_iff_of_neg hξ).mpr (by linarith)⟩,
    fun ⟨hu, hl⟩ => ⟨hu, by have := (lt_div_iff_of_neg hξ).mp hl; linarith⟩⟩

theorem mem_gpdSupportDomain_iff_lt_upperEndpoint {ξ β u : ℝ} (hβ : 0 < β) :
    u ∈ gpdSupportDomain ξ β ↔ 0 ≤ u ∧ (u : WithTop ℝ) < gpdUpperEndpoint ξ β := by
  by_cases hξ : ξ < 0
  · rw [gpdSupportDomain_eq_Ico hξ, gpdUpperEndpoint_of_neg hξ, mem_Ico, WithTop.coe_lt_coe]
  · rw [gpdSupportDomain_eq_Ici hβ (not_lt.mp hξ), gpdUpperEndpoint_of_nonneg (not_lt.mp hξ),
      mem_Ici]
    exact ⟨fun hu => ⟨hu, WithTop.coe_lt_top u⟩, fun h => h.1⟩

theorem convex_gpdSupportDomain (ξ β : ℝ) : Convex ℝ (gpdSupportDomain ξ β) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_gpdSupportDomain_iff] at hx hy ⊢; rw [smul_eq_mul, smul_eq_mul]
  refine ⟨by nlinarith [hx.1, hy.1], ?_⟩
  rw [show β + ξ * (a * x + b * y) = a * (β + ξ * x) + b * (β + ξ * y) by
    calc β + ξ * (a * x + b * y) = (a + b) * β + ξ * (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (β + ξ * x) + b * (β + ξ * y) := by ring]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy.2
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx.2) (mul_nonneg hb hy.2.le)

theorem gpdTailSurvival_eq {β : ℝ} (hβ : 0 < β) (ξ x : ℝ) :
    gpdTailSurvival ξ β x =
      if x ≤ 0 then 1 else if ξ = 0 then Real.exp (-x / β)
      else if 0 < 1 + ξ * x / β then (1 + ξ * x / β) ^ (-1 / ξ) else 0 := by
  rw [gpdTailSurvival_def, gpdCdf_def, cdf_generalizedParetoMeasure_eq hβ ξ x]; split_ifs <;> ring

theorem gpdTailSurvival_zero_shape {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) :
    gpdTailSurvival 0 β x = Real.exp (-x / β) := by
  rw [gpdTailSurvival_eq hβ]; rcases hx.eq_or_lt with rfl | hpos <;> simp [not_le.mpr, *]

theorem gpdTailSurvival_of_ne_zero {ξ β x : ℝ} (hβ : 0 < β) (hξ : ξ ≠ 0) (hx : 0 ≤ x)
    (hw : 0 < 1 + ξ * x / β) : gpdTailSurvival ξ β x = (1 + ξ * x / β) ^ (-1 / ξ) := by
  rw [gpdTailSurvival_eq hβ]; rcases hx.eq_or_lt with rfl | hpos <;> simp [not_le.mpr, *]

theorem gpdTailSurvival_eq_zero_of_neg_shape {ξ β x : ℝ} (hβ : 0 < β) (hξ : ξ < 0)
    (hx : -β / ξ ≤ x) : gpdTailSurvival ξ β x = 0 := by
  rw [gpdTailSurvival_def, gpdCdf_def,
    cdf_generalizedParetoMeasure_eq_one_of_neg_div_le hβ hξ hx, sub_self]

theorem gpdTailSurvival_nonneg (ξ β x : ℝ) : 0 ≤ gpdTailSurvival ξ β x :=
  sub_nonneg.mpr (cdf_le_one _ _)

theorem gpdTailSurvival_pos_iff {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 0 ≤ x) (ξ : ℝ) :
    0 < gpdTailSurvival ξ β x ↔ 0 < β + ξ * x := by
  rw [gpdTailSurvival_def, gpdCdf_def, sub_pos]; exact cdf_generalizedParetoMeasure_lt_one_iff hβ hx

theorem continuous_gpdTailSurvival {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    Continuous (gpdTailSurvival ξ β) :=
  continuous_const.sub (continuous_cdf_generalizedParetoMeasure hβ ξ)

/-- Exact scale equivariance: `gpdTailSurvival ξ (c * β) (c * x) = gpdTailSurvival ξ β x`. -/
theorem gpdTailSurvival_scale {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) (ξ x : ℝ) :
    gpdTailSurvival ξ (c * β) (c * x) = gpdTailSurvival ξ β x := by
  rw [gpdTailSurvival_eq (mul_pos hc hβ), gpdTailSurvival_eq hβ]
  have hle : c * x ≤ 0 ↔ x ≤ 0 :=
    ⟨fun h => by nlinarith, fun h => mul_nonpos_of_nonneg_of_nonpos hc.le h⟩
  simp only [hle, show -(c * x) / (c * β) = -x / β by field_simp [hc.ne', hβ.ne'],
    show ξ * (c * x) / (c * β) = ξ * x / β by field_simp [hc.ne', hβ.ne']]

/-- **Exact GPD Threshold Stability** (survival-function and conditional-excess measure forms):
for `β > 0`, `u ≥ 0`, `β + ξ * u > 0`, and `y ≥ 0`:
1. `(1 - G_{ξ, β}(u + y)) / (1 - G_{ξ, β}(u)) = 1 - G_{ξ, β + ξ u}(y)`.
2. `(cond (generalizedParetoMeasure β ξ) (Ioi u)).map (· - u) =
     generalizedParetoMeasure (β + ξ * u) ξ`. -/
theorem gpdSurvival_excessThresholdStability_exact {ξ β u y : ℝ}
    (hβ : 0 < β) (hu : 0 ≤ u) (hβu : 0 < β + ξ * u) (hy : 0 ≤ y) :
    (1 - cdf (generalizedParetoMeasure β ξ) (u + y)) /
        (1 - cdf (generalizedParetoMeasure β ξ) u) =
      1 - cdf (generalizedParetoMeasure (β + ξ * u) ξ) y ∧
    (ProbabilityTheory.cond (generalizedParetoMeasure β ξ) (Ioi u)).map (fun x => x - u) =
      generalizedParetoMeasure (β + ξ * u) ξ := by
  refine ⟨?_, map_sub_cond_generalizedParetoMeasure hβ hu hβu⟩
  change gpdTailSurvival ξ β (u + y) / gpdTailSurvival ξ β u =
    gpdTailSurvival ξ (β + ξ * u) y
  have huy : 0 ≤ u + y := add_nonneg hu hy
  by_cases hξ : ξ = 0
  · subst hξ
    rw [show β + 0 * u = β by ring, gpdTailSurvival_zero_shape hβ huy,
      gpdTailSurvival_zero_shape hβ hu, gpdTailSurvival_zero_shape hβ hy, ← Real.exp_sub]
    congr 1; ring
  · have hw_u : 0 < 1 + ξ * u / β := by
      rw [show 1 + ξ * u / β = (β + ξ * u) / β by field_simp [hβ.ne']]
      exact div_pos hβu hβ
    have hfac : 1 + ξ * (u + y) / β = (1 + ξ * u / β) * (1 + ξ * y / (β + ξ * u)) := by
      field_simp [hβ.ne', hβu.ne']; ring
    by_cases hw_y : 0 < 1 + ξ * y / (β + ξ * u)
    · rw [gpdTailSurvival_of_ne_zero hβ hξ huy (hfac ▸ mul_pos hw_u hw_y),
        gpdTailSurvival_of_ne_zero hβ hξ hu hw_u,
        gpdTailSurvival_of_ne_zero hβu hξ hy hw_y,
        hfac, Real.mul_rpow hw_u.le hw_y.le,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hw_u _).ne']
    · have hξneg : ξ < 0 := by
        by_contra hge; push Not at hge
        exact hw_y (by linarith [div_nonneg (mul_nonneg hge hy) hβu.le])
      push Not at hw_y
      have h_uy_ge : -β / ξ ≤ u + y := by
        rw [div_le_iff_of_neg hξneg]
        have h1 : β * (1 + ξ * (u + y) / β) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hβ.le (hfac ▸ mul_nonpos_of_nonneg_of_nonpos hw_u.le hw_y)
        linarith [show β * (1 + ξ * (u + y) / β) = β + ξ * (u + y) by field_simp [hβ.ne']]
      have h_y_ge : -(β + ξ * u) / ξ ≤ y := by
        rw [div_le_iff_of_neg hξneg]
        have h1 : (β + ξ * u) * (1 + ξ * y / (β + ξ * u)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hβu.le hw_y
        linarith [show (β + ξ * u) * (1 + ξ * y / (β + ξ * u)) = β + ξ * u + ξ * y by
          field_simp [hβu.ne']]
      rw [gpdTailSurvival_eq_zero_of_neg_shape hβ hξneg h_uy_ge,
        gpdTailSurvival_eq_zero_of_neg_shape hβu hξneg h_y_ge, zero_div]

/-- Random-variable (`HasLaw`) form of exact GPD threshold stability. -/
theorem hasLaw_gpd_excessThresholdStability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {ξ β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hβu : 0 < β + ξ * u)
    (hX : HasLaw X (generalizedParetoMeasure β ξ) P) :
    HasLaw (fun ω => X ω - u) (generalizedParetoMeasure (β + ξ * u) ξ)
      (ProbabilityTheory.cond P {ω | u < X ω}) :=
  hasLaw_sub_cond_generalizedParetoMeasure hβ hu hβu hX

/-- Semigroup composition of GPD threshold shifts. -/
theorem gpdThresholdStability_semigroup {ξ β u₁ u₂ : ℝ}
    (hβ : 0 < β) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hβu₁ : 0 < β + ξ * u₁) (hβu₁₂ : 0 < β + ξ * (u₁ + u₂)) :
    (ProbabilityTheory.cond
        ((ProbabilityTheory.cond (generalizedParetoMeasure β ξ) (Ioi u₁)).map (fun x => x - u₁))
        (Ioi u₂)).map (fun x => x - u₂) =
      generalizedParetoMeasure (β + ξ * (u₁ + u₂)) ξ := by
  have hshift : β + ξ * u₁ + ξ * u₂ = β + ξ * (u₁ + u₂) := by ring
  rw [map_sub_cond_generalizedParetoMeasure hβ hu₁ hβu₁,
    map_sub_cond_generalizedParetoMeasure hβu₁ hu₂ (hshift ▸ hβu₁₂), hshift]

private theorem one_add_mul_div_pos_of_le {ξ s m : ℝ} (hξ : ξ ≠ 0) (hs : 0 < s) (hm : 0 < m)
    (hms : m ≤ s) : 0 < 1 + ξ * (m / (2 * |ξ|)) / s := by
  have hy : 0 < m / (2 * |ξ|) := div_pos hm (mul_pos two_pos (abs_pos.mpr hξ))
  have hle : |ξ * (m / (2 * |ξ|)) / s| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hy, abs_of_pos hs]
    calc |ξ| * (m / (2 * |ξ|)) / s = m / (2 * s) := by field_simp [abs_ne_zero.mpr hξ, hs.ne']
      _ ≤ s / (2 * s) := div_le_div_of_nonneg_right hms (by positivity)
      _ = 1 / 2 := by field_simp [hs.ne']
  linarith [(abs_le.mp hle).1]

/-- Scale-uniqueness converse for GPD threshold stability. -/
theorem gpdSurvival_excessThresholdStability_converse_scale {ξ β₁ β₂ u : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hu : 0 ≤ u) (hβu : 0 < β₁ + ξ * u)
    (heq : ∀ y ≥ 0, (1 - cdf (generalizedParetoMeasure β₁ ξ) (u + y)) /
        (1 - cdf (generalizedParetoMeasure β₁ ξ) u) = 1 - cdf (generalizedParetoMeasure β₂ ξ) y) :
    β₂ = β₁ + ξ * u := by
  have hstab : ∀ y ≥ 0, gpdTailSurvival ξ (β₁ + ξ * u) y = gpdTailSurvival ξ β₂ y := fun y hy => by
    simpa only [gpdTailSurvival_def, gpdCdf_def] using
      (gpdSurvival_excessThresholdStability_exact hβ₁ hu hβu hy).1.symm.trans (heq y hy)
  by_cases hξ : ξ = 0
  · subst hξ; have h1 := hstab 1 zero_le_one
    rw [gpdTailSurvival_zero_shape (by linarith) zero_le_one,
      gpdTailSurvival_zero_shape hβ₂ zero_le_one] at h1
    have harg := Real.exp_injective h1; rw [show β₁ + 0 * u = β₁ by ring] at harg ⊢
    exact (inv_inj.mp (by linarith [harg, show -1 / β₁ = -β₁⁻¹ by ring,
      show -1 / β₂ = -β₂⁻¹ by ring])).symm
  · set s₁ := β₁ + ξ * u; set m := min s₁ β₂
    have hm : 0 < m := lt_min hβu hβ₂
    set y : ℝ := m / (2 * |ξ|)
    have hy_pos : 0 < y := div_pos hm (mul_pos two_pos (abs_pos.mpr hξ))
    have h1_pos := one_add_mul_div_pos_of_le hξ hβu hm (min_le_left _ _)
    have h2_pos := one_add_mul_div_pos_of_le hξ hβ₂ hm (min_le_right _ _)
    have hy_eq := hstab y hy_pos.le
    rw [gpdTailSurvival_of_ne_zero hβu hξ hy_pos.le h1_pos,
      gpdTailSurvival_of_ne_zero hβ₂ hξ hy_pos.le h2_pos] at hy_eq
    have hpow := congrArg (fun t : ℝ => t ^ (-ξ)) hy_eq
    rw [← Real.rpow_mul h1_pos.le, ← Real.rpow_mul h2_pos.le,
      show (-1 / ξ) * (-ξ) = 1 by field_simp [hξ], Real.rpow_one, Real.rpow_one] at hpow
    have hstep := congrArg (fun t : ℝ => t / (ξ * y)) (show ξ * y / s₁ = ξ * y / β₂ by linarith)
    field_simp [mul_ne_zero hξ hy_pos.ne', hβu.ne', hβ₂.ne'] at hstep
    exact (inv_inj.mp (by field_simp [hβu.ne', hβ₂.ne']; linarith)).symm

/-! ### 2. Affine Mean-Residual-Life (Mean Excess) Characterization -/

/-- The mean excess (mean residual life) function `e(u) = (∫ t in Ioi u, S t) / S u`. -/
def meanExcessFn (S : ℝ → ℝ) (u : ℝ) : ℝ := (∫ t in Ioi u, S t) / S u

theorem meanExcessFn_def (S : ℝ → ℝ) (u : ℝ) :
    meanExcessFn S u = (∫ t in Ioi u, S t) / S u := by rfl

private theorem lintegral_Ioi_one_sub_cdf_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (u : ℝ) :
    ∫⁻ t in Ioi u, ENNReal.ofReal (1 - cdf μ t) =
      ∫⁻ x, ENNReal.ofReal (max (x - u) 0) ∂μ := by
  have hmeas_ind : Measurable (fun p : ℝ × ℝ =>
      if u < p.1 ∧ p.1 < p.2 then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)) measurable_const measurable_const
  have hsurv_enn : ∀ t : ℝ, ENNReal.ofReal (1 - cdf μ t) = μ (Ioi t) := fun t => by
    have hsub : μ (Ioi t) = 1 - μ (Iic t) := by
      rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top μ _), measure_univ]
    rw [cdf_eq_real, Measure.real, ← ENNReal.toReal_one,
      ← ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.ofReal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top), ← hsub]
  calc
    ∫⁻ t in Ioi u, ENNReal.ofReal (1 - cdf μ t) = ∫⁻ t in Ioi u, μ (Ioi t) := by
      simp_rw [hsurv_enn]
    _ = ∫⁻ t, ∫⁻ x, (if u < t ∧ t < x then (1 : ℝ≥0∞) else 0) ∂μ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr (fun t => ?_)
      by_cases ht : t ∈ Ioi u
      · rw [indicator_of_mem ht]
        simp only [mem_Ioi] at ht
        have hset : (fun x => if u < t ∧ t < x then (1 : ℝ≥0∞) else 0) = (Ioi t).indicator 1 :=
          funext fun x => by by_cases hx : t < x <;> simp [ht, hx]
        rw [hset, lintegral_indicator_one measurableSet_Ioi]
      · rw [indicator_of_notMem ht]; simp only [mem_Ioi] at ht; simp [ht]
    _ = ∫⁻ x, ∫⁻ t, (if u < t ∧ t < x then (1 : ℝ≥0∞) else 0) ∂volume ∂μ :=
      lintegral_lintegral_swap hmeas_ind.aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal (max (x - u) 0) ∂μ := by
      refine lintegral_congr (fun x => ?_)
      have hset : (fun t => if u < t ∧ t < x then (1 : ℝ≥0∞) else 0) = (Ioo u x).indicator 1 :=
        funext fun t => by by_cases h : u < t ∧ t < x <;> simp [h]
      rw [hset, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
      by_cases hx : u ≤ x
      · rw [max_eq_left (sub_nonneg.mpr hx)]
      · push Not at hx
        rw [max_eq_right (sub_nonpos.mpr hx.le), ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hx.le),
          ENNReal.ofReal_zero]

/-- General layer-cake identity linking `meanExcessFn` of `1 - cdf μ` to the conditional excess
expectation `∫ x, (x - u) ∂(cond μ (Ioi u))` for any integrable probability measure `μ` on `ℝ`. -/
theorem meanExcessFn_eq_cond_integral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {u : ℝ} (_hu : cdf μ u < 1) :
    meanExcessFn (fun t => 1 - cdf μ t) u =
      ∫ x, (x - u) ∂(ProbabilityTheory.cond μ (Ioi u)) := by
  have hmax_int : Integrable (fun x : ℝ => max (x - u) 0) μ :=
    (hint.sub (integrable_const u)).sup (integrable_const 0)
  have h1 : ∫ t in Ioi u, (1 - cdf μ t) = ∫ x, max (x - u) 0 ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun t => sub_nonneg.mpr (cdf_le_one μ t))
        (measurable_const.sub (cdf μ).mono.measurable).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x : ℝ => le_max_right (x - u) (0 : ℝ))
        hmax_int.aestronglyMeasurable,
      lintegral_Ioi_one_sub_cdf_eq]
  have h2 : ∫ x, max (x - u) 0 ∂μ = ∫ x in Ioi u, (x - u) ∂μ := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; funext x
    by_cases hx : x ∈ Ioi u
    · rw [indicator_of_mem hx]; exact max_eq_left (sub_nonneg.mpr (le_of_lt hx))
    · rw [indicator_of_notMem hx]; simp only [mem_Ioi, not_lt] at hx
      exact max_eq_right (sub_nonpos.mpr hx)
  have hmass : μ.real (Ioi u) = 1 - cdf μ u := by
    rw [Measure.real, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top μ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, ← Measure.real, ← cdf_eq_real]
  have hcond : ∫ x, (x - u) ∂(ProbabilityTheory.cond μ (Ioi u)) =
      (μ.real (Ioi u))⁻¹ * ∫ x in Ioi u, (x - u) ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      Measure.real]
  rw [meanExcessFn_def, h1, h2, hcond, hmass, div_eq_inv_mul]

/-- Exact conditional excess expectation of `GPD(β, ξ)`: `(β + ξ * u) / (1 - ξ)`. -/
theorem cond_integral_excess_generalizedParetoMeasure {ξ β u : ℝ}
    (hβ : 0 < β) (hξ : ξ < 1) (hu : 0 ≤ u) (hβu : 0 < β + ξ * u) :
    ∫ x, (x - u) ∂(ProbabilityTheory.cond (generalizedParetoMeasure β ξ) (Ioi u)) =
      (β + ξ * u) / (1 - ξ) := by
  have hmeas : AEMeasurable (fun x : ℝ => x - u)
      (ProbabilityTheory.cond (generalizedParetoMeasure β ξ) (Ioi u)) :=
    (measurable_id.sub measurable_const).aemeasurable
  have hchg := integral_map hmeas (aestronglyMeasurable_id (μ :=
    (ProbabilityTheory.cond (generalizedParetoMeasure β ξ) (Ioi u)).map (fun x => x - u)))
  rw [map_sub_cond_generalizedParetoMeasure hβ hu hβu] at hchg
  simpa only [id_eq] using hchg.symm.trans (integral_id_generalizedParetoMeasure hβu hξ)

/-- Integrability of the Generalized Pareto survival function on `Ioi u` for `β > 0`, `ξ < 1`. -/
theorem integrableOn_Ioi_gpdTailSurvival {ξ β : ℝ} (hβ : 0 < β) (hξ : ξ < 1) (u : ℝ) :
    IntegrableOn (gpdTailSurvival ξ β) (Ioi u) volume := by
  have : IsProbabilityMeasure (generalizedParetoMeasure β ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hβ ξ
  have hint : Integrable id (generalizedParetoMeasure β ξ) :=
    (integrable_id_generalizedParetoMeasure_iff hβ).mpr hξ
  have hmax : Integrable (fun x : ℝ => max (x - u) 0) (generalizedParetoMeasure β ξ) :=
    (hint.sub (integrable_const u)).sup (integrable_const 0)
  have hfin : ∫⁻ t in Ioi u, ENNReal.ofReal (gpdTailSurvival ξ β t) < ⊤ := by
    have hlt : ∫⁻ x, ENNReal.ofReal (max (x - u) 0) ∂(generalizedParetoMeasure β ξ) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hmax.2
      rw [← ofReal_norm, Real.norm_of_nonneg (le_max_right _ _)]
    simpa only [gpdTailSurvival_def, gpdCdf_def, lintegral_Ioi_one_sub_cdf_eq] using hlt
  refine ⟨(continuous_gpdTailSurvival hβ ξ).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (gpdTailSurvival_nonneg ξ β _)] using hfin

/-- Exact tail integral of the Generalized Pareto survival function. -/
theorem integral_Ioi_gpdTailSurvival {ξ β u : ℝ}
    (hβ : 0 < β) (hξ : ξ < 1) (hu : 0 ≤ u) (hβu : 0 < β + ξ * u) :
    ∫ t in Ioi u, (1 - cdf (generalizedParetoMeasure β ξ) t) =
      ((β + ξ * u) / (1 - ξ)) * (1 - cdf (generalizedParetoMeasure β ξ) u) := by
  have : IsProbabilityMeasure (generalizedParetoMeasure β ξ) :=
    isProbabilityMeasure_generalizedParetoMeasure hβ ξ
  have hint : Integrable id (generalizedParetoMeasure β ξ) :=
    (integrable_id_generalizedParetoMeasure_iff hβ).mpr hξ
  have hlt : cdf (generalizedParetoMeasure β ξ) u < 1 :=
    (cdf_generalizedParetoMeasure_lt_one_iff hβ hu).mpr hβu
  have hme := meanExcessFn_eq_cond_integral hint hlt
  rw [meanExcessFn_def, cond_integral_excess_generalizedParetoMeasure hβ hξ hu hβu] at hme
  exact (div_eq_iff (sub_pos.mpr hlt).ne').mp hme

/-- Exact affine mean excess formula for the Generalized Pareto family. -/
theorem meanExcessFn_gpdTailSurvival {ξ β u : ℝ}
    (hβ : 0 < β) (hξ : ξ < 1) (hu : u ∈ gpdSupportDomain ξ β) :
    meanExcessFn (fun t => 1 - cdf (generalizedParetoMeasure β ξ) t) u =
      (β + ξ * u) / (1 - ξ) := by
  have hSpos : 0 < 1 - cdf (generalizedParetoMeasure β ξ) u := by
    simpa only [gpdTailSurvival_def, gpdCdf_def] using (gpdTailSurvival_pos_iff hβ hu.1 ξ).mpr hu.2
  rw [meanExcessFn_def, integral_Ioi_gpdTailSurvival hβ hξ hu.1 hu.2,
    mul_div_cancel_right₀ _ hSpos.ne']

private theorem eq_at_zero_of_hasDerivAt_zero {W : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hW : ∀ v ∈ Icc (0 : ℝ) u, HasDerivAt W 0 v) : W u = W 0 := by
  rcases hu.eq_or_lt with rfl | hpos
  · rfl
  · by_contra hne
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hpos
      (fun v hv => (hW v hv).continuousAt.continuousWithinAt)
      (fun v hv => hW v (Ioo_subset_Icc_self hv))
    exact div_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hpos.ne') hslope.symm

/-- Uniqueness (forward) direction of the mean-excess characterization. -/
theorem eq_gpdTailSurvival_of_meanExcessLinear {ξ β : ℝ} {S : ℝ → ℝ}
    (hβ : 0 < β) (hξ : ξ < 1)
    (hcont : Continuous S) (hint : IntegrableOn S (Ioi (0 : ℝ)) volume)
    (hS0 : S 0 = 1) (hSpos : ∀ u ∈ gpdSupportDomain ξ β, 0 < S u)
    (hlin : ∀ u ∈ gpdSupportDomain ξ β, meanExcessFn S u = (β + ξ * u) / (1 - ξ)) :
    ∀ u ∈ gpdSupportDomain ξ β, S u = 1 - cdf (generalizedParetoMeasure β ξ) u := by
  let I0 : ℝ := ∫ t in Ioi (0 : ℝ), S t
  let J : ℝ → ℝ := fun v => I0 - ∫ t in (0 : ℝ)..v, S t
  have hJ_eq : ∀ v ≥ (0 : ℝ), ∫ t in Ioi v, S t = J v := fun v hv => by
    have hadd : I0 = (∫ t in Ioc (0 : ℝ) v, S t) + ∫ t in Ioi v, S t := by
      change ∫ t in Ioi (0 : ℝ), S t = _
      rw [(Ioc_union_Ioi_eq_Ioi hv).symm, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hcont.integrableOn_Ioc (hint.mono_set (Ioi_subset_Ioi hv))]
    have hi : ∫ t in (0 : ℝ)..v, S t = ∫ t in Ioc (0 : ℝ) v, S t :=
      intervalIntegral.integral_of_le hv
    dsimp only [J]; linarith
  have hJ0 : J 0 = β / (1 - ξ) := by
    have h0 := hlin 0 (zero_mem_gpdSupportDomain hβ ξ)
    rw [meanExcessFn_def, hS0, div_one, mul_zero, add_zero] at h0
    simpa only [J, intervalIntegral.integral_same, sub_zero, I0] using h0
  have hJ_deriv : ∀ v : ℝ, HasDerivAt J (-S v) v := fun v =>
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 v)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt).const_sub I0
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ.ne'
  have hS_from_J : ∀ u ∈ gpdSupportDomain ξ β, S u = ((1 - ξ) / (β + ξ * u)) * J u := fun u hu => by
    have hme := hlin u hu
    rw [meanExcessFn_def, hJ_eq u hu.1] at hme
    have hmul : J u = ((β + ξ * u) / (1 - ξ)) * S u := (div_eq_iff (hSpos u hu).ne').mp hme
    field_simp [h1ξ, hu.2.ne'] at hmul ⊢; linarith
  intro u hu
  have hseg : Icc (0 : ℝ) u ⊆ gpdSupportDomain ξ β :=
    (convex_gpdSupportDomain ξ β).ordConnected.out (zero_mem_gpdSupportDomain hβ ξ) hu
  by_cases hξ0 : ξ = 0
  · subst hξ0
    let W : ℝ → ℝ := fun v => Real.exp (v / β) * J v
    have hWu : W u = W 0 := eq_at_zero_of_hasDerivAt_zero hu.1 (fun v hv => by
      have h1 : HasDerivAt (fun x : ℝ => x / β) (1 / β) v := by
        simpa only [one_div] using (hasDerivAt_id' v).div_const β
      have hprod : HasDerivAt W (Real.exp (v / β) * (1 / β) * J v + Real.exp (v / β) * -S v) v :=
        ((Real.hasDerivAt_exp _).comp v h1).mul (hJ_deriv v)
      rwa [show Real.exp (v / β) * (1 / β) * J v + Real.exp (v / β) * -S v = 0 by
        rw [hS_from_J v (hseg hv)]; simp only [sub_zero, zero_mul, add_zero]; ring] at hprod)
    have hJu : J u = β * Real.exp (-u / β) := by
      dsimp only [W] at hWu
      rw [zero_div, Real.exp_zero, one_mul, hJ0, sub_zero, div_one] at hWu
      rw [show J u = β * (Real.exp (u / β))⁻¹ by
        field_simp [(Real.exp_pos _).ne'] at hWu ⊢; linarith, ← Real.exp_neg, neg_div]
    have htail : 1 - cdf (generalizedParetoMeasure β 0) u = Real.exp (-u / β) := by
      simpa only [gpdTailSurvival_def, gpdCdf_def] using gpdTailSurvival_zero_shape hβ hu.1
    rw [hS_from_J u hu, hJu, htail]; field_simp [hβ.ne']; ring
  · let p : ℝ := (1 - ξ) / ξ
    let W : ℝ → ℝ := fun v => (1 + ξ * v / β) ^ p * J v
    have hWu : W u = W 0 := eq_at_zero_of_hasDerivAt_zero hu.1 (fun v hv => by
      have hvD : v ∈ gpdSupportDomain ξ β := hseg hv
      have h1v : 1 + ξ * v / β = (β + ξ * v) / β := by field_simp [hβ.ne']
      have hpos : 0 < 1 + ξ * v / β := h1v ▸ div_pos hvD.2 hβ
      have hinner : HasDerivAt (fun x : ℝ => 1 + ξ * x / β) (ξ / β) v := by
        have h1 : HasDerivAt (fun x : ℝ => (ξ / β) * x) (ξ / β) v := by
          simpa only [mul_one] using (hasDerivAt_id' v).const_mul (ξ / β)
        refine (h1.const_add 1).congr_of_eventuallyEq (Eventually.of_forall fun x => by ring)
      convert (hinner.rpow_const (Or.inl hpos.ne')).mul (hJ_deriv v) using 1
      rw [Real.rpow_sub hpos, Real.rpow_one, hS_from_J v hvD, h1v]
      dsimp only [p]; field_simp [hβ.ne', hξ0, hvD.2.ne']; ring)
    have hpos_u : 0 < 1 + ξ * u / β := by
      rw [show 1 + ξ * u / β = (β + ξ * u) / β by field_simp [hβ.ne']]
      exact div_pos hu.2 hβ
    have hJu : J u = (β / (1 - ξ)) * (1 + ξ * u / β) ^ (-p) := by
      dsimp only [W] at hWu
      rw [mul_zero, zero_div, add_zero, Real.one_rpow, one_mul, hJ0] at hWu
      have hpow_ne : (1 + ξ * u / β) ^ p ≠ 0 := (Real.rpow_pos_of_pos hpos_u p).ne'
      rw [Real.rpow_neg hpos_u.le p]
      calc J u = ((1 + ξ * u / β) ^ p * J u) * ((1 + ξ * u / β) ^ p)⁻¹ := by
            rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]
        _ = (β / (1 - ξ)) * ((1 + ξ * u / β) ^ p)⁻¹ := by rw [hWu]
    have htail : 1 - cdf (generalizedParetoMeasure β ξ) u = (1 + ξ * u / β) ^ (-1 / ξ) := by
      simpa only [gpdTailSurvival_def, gpdCdf_def] using
        gpdTailSurvival_of_ne_zero hβ hξ0 hu.1 hpos_u
    rw [hS_from_J u hu, hJu, htail,
      show β + ξ * u = β * (1 + ξ * u / β) by field_simp [hβ.ne']]
    calc (1 - ξ) / (β * (1 + ξ * u / β)) * (β / (1 - ξ) * (1 + ξ * u / β) ^ (-p))
        = (1 + ξ * u / β) ^ (-p) / (1 + ξ * u / β) := by field_simp [hβ.ne', h1ξ, hpos_u.ne']
      _ = (1 + ξ * u / β) ^ (-p - 1) := (Real.rpow_sub_one hpos_u.ne' (-p)).symm
      _ = (1 + ξ * u / β) ^ (-1 / ξ) := by congr 1; dsimp only [p]; field_simp [hξ0]; ring

/-- **Exact Affine Mean-Excess Characterization of the Generalized Pareto Family**:
a continuous, `Ioi 0`-integrable survival function `S` with `S 0 = 1`, positive on
`D = gpdSupportDomain ξ β`, and vanishing beyond `-β / ξ` when `ξ < 0`, has affine mean excess
`(β + ξ * u) / (1 - ξ)` on `D` if and only if `S` coincides with
`1 - cdf (generalizedParetoMeasure β ξ)` on `D`. -/
theorem meanExcessLinear_characterizes_gpdFamily {ξ β : ℝ} {S : ℝ → ℝ}
    (hβ : 0 < β) (hξ : ξ < 1)
    (hcont : Continuous S) (hint : IntegrableOn S (Ioi (0 : ℝ)) volume)
    (hS0 : S 0 = 1) (hSpos : ∀ u ∈ gpdSupportDomain ξ β, 0 < S u)
    (hzero : ξ < 0 → ∀ u, -β / ξ ≤ u → S u = 0) :
    (∀ u ∈ gpdSupportDomain ξ β, meanExcessFn S u = (β + ξ * u) / (1 - ξ)) ↔
      (∀ u ∈ gpdSupportDomain ξ β, S u = 1 - cdf (generalizedParetoMeasure β ξ) u) := by
  constructor
  · exact eq_gpdTailSurvival_of_meanExcessLinear hβ hξ hcont hint hS0 hSpos
  · intro heq u hu
    have hcongr : ∀ t ∈ Ioi u, S t = 1 - cdf (generalizedParetoMeasure β ξ) t := fun t ht => by
      have ht0 : 0 ≤ t := hu.1.trans (le_of_lt ht)
      by_cases hξneg : ξ < 0
      · by_cases hlt : t < -β / ξ
        · exact heq t ((gpdSupportDomain_eq_Ico hξneg).symm ▸ ⟨ht0, hlt⟩)
        · push Not at hlt
          rw [hzero hξneg t hlt, cdf_generalizedParetoMeasure_eq_one_of_neg_div_le hβ hξneg hlt,
            sub_self]
      · exact heq t ((gpdSupportDomain_eq_Ici hβ (not_lt.mp hξneg)).symm ▸ ht0)
    rw [meanExcessFn_def, setIntegral_congr_fun measurableSet_Ioi hcongr, heq u hu]
    exact meanExcessFn_gpdTailSurvival hβ hξ hu

/-! ### 3. Peaks-Over-Threshold Poisson–GPD–GEV Duality -/

/-- Compound Poisson maximum CDF for a Poisson(`lam`) count of i.i.d. `G_{ξ, β}` exceedances. -/
def poissonGpdMaxCdf (lam β ξ x : ℝ) : ℝ :=
  ∑' k : ℕ, (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) *
    (cdf (generalizedParetoMeasure β ξ) x) ^ k

theorem poissonGpdMaxCdf_def (lam β ξ x : ℝ) :
    poissonGpdMaxCdf lam β ξ x = ∑' k : ℕ, (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) *
      (cdf (generalizedParetoMeasure β ξ) x) ^ k := by rfl

/-- Exact exponential form of the compound Poisson–GPD maximum CDF. -/
theorem poissonGpdMaxCdf_eq_exp_neg_mul_survival (lam β ξ x : ℝ) :
    poissonGpdMaxCdf lam β ξ x = Real.exp (-lam * (1 - cdf (generalizedParetoMeasure β ξ) x)) := by
  have hterm : ∀ k : ℕ, (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) *
      (cdf (generalizedParetoMeasure β ξ) x) ^ k =
      Real.exp (-lam) * ((lam * cdf (generalizedParetoMeasure β ξ) x) ^ k / (k.factorial : ℝ)) :=
    fun k => by rw [mul_pow]; ring
  rw [poissonGpdMaxCdf_def]; simp_rw [hterm]; rw [tsum_mul_left]
  have hexp : (∑' k : ℕ, (lam * cdf (generalizedParetoMeasure β ξ) x) ^ k / (k.factorial : ℝ)) =
      Real.exp (lam * cdf (generalizedParetoMeasure β ξ) x) := by
    have h := congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ))
      (lam * cdf (generalizedParetoMeasure β ξ) x)
    rw [← Real.exp_eq_exp_ℝ] at h; exact h.symm
  rw [hexp, ← Real.exp_add]; congr 1; ring

theorem poissonGpdMaxCdf_nonneg (lam β ξ x : ℝ) : 0 ≤ poissonGpdMaxCdf lam β ξ x := by
  rw [poissonGpdMaxCdf_eq_exp_neg_mul_survival]; exact (Real.exp_pos _).le

theorem poissonGpdMaxCdf_le_one {lam : ℝ} (hlam : 0 ≤ lam) (β ξ x : ℝ) :
    poissonGpdMaxCdf lam β ξ x ≤ 1 := by
  rw [poissonGpdMaxCdf_eq_exp_neg_mul_survival]
  exact Real.exp_le_one_iff.mpr (by nlinarith [cdf_le_one (generalizedParetoMeasure β ξ) x])

theorem monotone_poissonGpdMaxCdf {lam : ℝ} (hlam : 0 ≤ lam) (β ξ : ℝ) :
    Monotone (poissonGpdMaxCdf lam β ξ) := fun _ _ hxy => by
  rw [poissonGpdMaxCdf_eq_exp_neg_mul_survival, poissonGpdMaxCdf_eq_exp_neg_mul_survival]
  exact Real.exp_le_exp.mpr (by nlinarith [(cdf (generalizedParetoMeasure β ξ)).mono hxy])

/-- **Exact Peaks-Over-Threshold Poisson–GPD–GEV Duality**:
for `lam > 0`, `β > 0`, `ξ : ℝ`, and `x ≥ 0`, `poissonGpdMaxCdf lam β ξ x` equals
`cdf (generalizedExtremeValueMeasure μ σ ξ) x` with `σ = β * lam ^ ξ` and
`μ = if ξ = 0 then β * Real.log lam else β * (lam ^ ξ - 1) / ξ`. -/
theorem poissonGpdMaxCdf_eq_gevCdf {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 < β) (ξ : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    let σ := β * lam ^ ξ
    let μ := if ξ = 0 then β * Real.log lam else β * (lam ^ ξ - 1) / ξ
    poissonGpdMaxCdf lam β ξ x = cdf (generalizedExtremeValueMeasure μ σ ξ) x := by
  intro σ μ
  have hσ : 0 < σ := mul_pos hβ (Real.rpow_pos_of_pos hlam ξ)
  rw [poissonGpdMaxCdf_eq_exp_neg_mul_survival]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [show σ = β by simp [σ], show μ = β * Real.log lam by simp [μ],
      cdf_generalizedExtremeValueMeasure_zero hβ,
      show 1 - cdf (generalizedParetoMeasure β 0) x = Real.exp (-x / β) by
        simpa only [gpdTailSurvival_def, gpdCdf_def] using gpdTailSurvival_zero_shape hβ hx]
    congr 1; rw [show -((x - β * Real.log lam) / β) = -x / β + Real.log lam by
      field_simp [hβ.ne']; ring, Real.exp_add, Real.exp_log hlam]; ring
  · rw [show μ = β * (lam ^ ξ - 1) / ξ by simp [μ, hξ],
      cdf_generalizedExtremeValueMeasure_eq hσ hξ]
    have harg : 1 + ξ * ((x - β * (lam ^ ξ - 1) / ξ) / σ) = (1 + ξ * x / β) * lam ^ (-ξ) := by
      dsimp only [σ]; rw [Real.rpow_neg hlam.le]
      field_simp [hβ.ne', hξ, (Real.rpow_pos_of_pos hlam ξ).ne']; ring
    have hlam_neg_pos : 0 < lam ^ (-ξ) := Real.rpow_pos_of_pos hlam (-ξ)
    have hpos_iff : 0 < 1 + ξ * ((x - β * (lam ^ ξ - 1) / ξ) / σ) ↔ 0 < 1 + ξ * x / β := by
      rw [harg]; exact mul_pos_iff_of_pos_right hlam_neg_pos
    by_cases hw : 0 < 1 + ξ * x / β
    · rw [ite_eq_left_iff.mpr (fun h => (h (hpos_iff.mpr hw)).elim), harg,
        show 1 - cdf (generalizedParetoMeasure β ξ) x = (1 + ξ * x / β) ^ (-1 / ξ) by
          simpa only [gpdTailSurvival_def, gpdCdf_def] using gpdTailSurvival_of_ne_zero hβ hξ hx hw]
      congr 1; rw [Real.mul_rpow hw.le hlam_neg_pos.le, ← Real.rpow_mul hlam.le,
        show (-ξ) * (-1 / ξ) = 1 by field_simp [hξ], Real.rpow_one]; ring
    · rw [ite_eq_right_iff.mpr (fun h => (hw (hpos_iff.mp h)).elim)]
      have hξneg : ξ < 0 := by
        by_contra hge; push Not at hge
        exact hw (by linarith [div_nonneg (mul_nonneg hge hx) hβ.le])
      rw [ite_eq_right_iff.mpr (fun h => (not_lt.mpr hξneg.le h).elim)]
      have hx_ge : -β / ξ ≤ x := by
        push Not at hw; rw [div_le_iff_of_neg hξneg]
        have h1 : β * (1 + ξ * x / β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le hw
        linarith [show β * (1 + ξ * x / β) = β + ξ * x by field_simp [hβ.ne']]
      rw [show 1 - cdf (generalizedParetoMeasure β ξ) x = 0 by
        simpa only [gpdTailSurvival_def, gpdCdf_def] using
          gpdTailSurvival_eq_zero_of_neg_shape hβ hξneg hx_ge, mul_zero, Real.exp_zero]

/-- Unit-rate (`lam = 1`) specialization of Poisson–GPD–GEV duality. -/
theorem poissonGpdMaxCdf_one_eq_gevCdf {β : ℝ} (hβ : 0 < β) (ξ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-(1 - cdf (generalizedParetoMeasure β ξ) x)) =
      cdf (generalizedExtremeValueMeasure 0 β ξ) x := by
  have h := poissonGpdMaxCdf_eq_gevCdf one_pos hβ ξ hx; dsimp only at h
  rw [poissonGpdMaxCdf_eq_exp_neg_mul_survival] at h
  simpa only [neg_mul, one_mul, Real.one_rpow, mul_one, Real.log_one, mul_zero, sub_self,
    zero_div, ite_self] using h

/-! ### 4. Rényi Exponential Spacings and Hill's Tail-Index Estimator -/

/-- Hill's tail-index estimator on the top `k` order statistics out of `n` observations,
backed by `TauCeti.orderStatistic`. -/
def hillEstimator {Ω : Type*} (X : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  if h : k < n then
    (k : ℝ)⁻¹ * ∑ i : Fin k,
      (Real.log (TauCeti.orderStatistic ⟨n - k + i.val, by omega⟩ (fun j : Fin n => X j.val ω)) -
        Real.log (TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ (fun j : Fin n => X j.val ω)))
  else 0

theorem hillEstimator_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n k : ℕ) :
    hillEstimator X n k = fun ω => if h : k < n then
      (k : ℝ)⁻¹ * ∑ i : Fin k,
        (Real.log (TauCeti.orderStatistic ⟨n - k + i.val, by omega⟩ (fun j : Fin n => X j.val ω)) -
          Real.log (TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ (fun j : Fin n => X j.val ω)))
    else 0 := by rfl

theorem hillEstimator_of_lt {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ} (hkn : k < n) (ω : Ω) :
    hillEstimator X n k ω = (k : ℝ)⁻¹ * ∑ i : Fin k,
      (Real.log (TauCeti.orderStatistic ⟨n - k + i.val, by omega⟩ (fun j : Fin n => X j.val ω)) -
        Real.log (TauCeti.orderStatistic ⟨n - k - 1, by omega⟩ (fun j : Fin n => X j.val ω))) := by
  simp only [hillEstimator_def, hkn, ↓reduceDIte]

theorem measurable_hillEstimator {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (n k : ℕ) : Measurable (hillEstimator X n k) := by
  rw [hillEstimator_def]
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceDIte]
    have hvec : Measurable (fun ω (j : Fin n) => X j.val ω) :=
      Measurable.of_eval (fun j : Fin n => hX j.val)
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      (Real.measurable_log.comp ((TauCeti.measurable_orderStatistic _).comp hvec)).sub
        (Real.measurable_log.comp ((TauCeti.measurable_orderStatistic _).comp hvec)))
  · simp only [hkn, ↓reduceDIte]; exact measurable_const

/-- The Pareto CDF `cdf (paretoMeasure x₀ α)` is continuous on `ℝ` for `x₀ > 0`, `α > 0`. -/
theorem continuous_cdf_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    Continuous (cdf (paretoMeasure x₀ α)) := by
  rw [show cdf (paretoMeasure x₀ α) = fun x : ℝ => 1 - (x₀ / max x x₀) ^ α from funext fun x => by
    rw [cdf_paretoMeasure_eq hx₀ hα x]
    by_cases hx : x < x₀
    · simp [hx, max_eq_right hx.le, div_self hx₀.ne']
    · simp [hx, max_eq_left (not_lt.mp hx)]]
  exact continuous_const.sub ((continuous_const.div (continuous_id.max continuous_const)
    (fun x => (lt_of_lt_of_le hx₀ (le_max_right x x₀)).ne')).rpow_const (fun _ => Or.inr hα.le))

/-- Pushing forward `paretoMeasure x₀ α` by `x ↦ Real.log (x / x₀)` yields `expMeasure α`. -/
theorem map_log_div_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    (paretoMeasure x₀ α).map (fun x => Real.log (x / x₀)) = expMeasure α := by
  have : IsProbabilityMeasure (paretoMeasure x₀ α) := isProbabilityMeasure_paretoMeasure hx₀ hα
  have : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have hmeas : Measurable (fun x : ℝ => Real.log (x / x₀)) :=
    Real.measurable_log.comp (measurable_id.div_const x₀)
  have : IsProbabilityMeasure ((paretoMeasure x₀ α).map (fun x => Real.log (x / x₀))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ ?_; ext t
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply hmeas measurableSet_Iic]
  have hpre : (paretoMeasure x₀ α) ((fun x : ℝ => Real.log (x / x₀)) ⁻¹' Iic t) =
      (paretoMeasure x₀ α) (Iic (x₀ * Real.exp t)) := by
    refine measure_congr ?_
    filter_upwards [ae_paretoMeasure_mem_Ici x₀ α] with x hx
    simp only [mem_preimage, mem_Iic]
    rw [Real.log_le_iff_le_exp (div_pos (hx₀.trans_le hx) hx₀), div_le_iff₀ hx₀, mul_comm]
  rw [hpre]
  have h1 : ((paretoMeasure x₀ α) (Iic (x₀ * Real.exp t))).toReal =
      cdf (paretoMeasure x₀ α) (x₀ * Real.exp t) := by rw [cdf_eq_real, Measure.real]
  have h2 : ((expMeasure α) (Iic t)).toReal = 1 - (expMeasure α).real (Ioi t) := by
    rw [Measure.real, ← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    ring
  rw [h1, h2, cdf_paretoMeasure_eq hx₀ hα, measureReal_Ioi_expMeasure hα]
  by_cases ht : 0 ≤ t
  · have hle : ¬ x₀ * Real.exp t < x₀ := not_lt.mpr
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_exp ht) hx₀.le)
    simp only [ht, hle, ↓reduceIte]; congr 1
    rw [show x₀ / (x₀ * Real.exp t) = Real.exp (-t) by
      rw [Real.exp_neg]; field_simp [hx₀.ne', (Real.exp_pos t).ne'], ← Real.exp_mul]
    congr 1; ring
  · have hlt : x₀ * Real.exp t < x₀ := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (not_le.mp ht)) hx₀
    simp [ht, hlt]

private theorem expMeasure_eq_gammaMeasure_one {r : ℝ} :
    expMeasure r = gammaMeasure 1 r := by
  rw [expMeasure_eq_withDensity]
  change volume.withDensity (exponentialPDF r) = volume.withDensity (gammaPDF 1 r)
  refine congrArg (volume.withDensity) (funext fun x => ?_)
  rw [exponentialPDF_eq, gammaPDF_eq]
  by_cases hx : 0 ≤ x
  · simp [hx, Real.Gamma_one]
  · simp [hx]

private theorem map_sum_pi_expMeasure_eq_gammaMeasure {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    (Measure.pi fun _ : Fin k => expMeasure r).map (fun z => ∑ j : Fin k, z j) =
      gammaMeasure (k : ℝ) r := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero =>
      have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
      have huniq : (fun z : Fin 1 → ℝ => ∑ j : Fin 1, z j) = fun z => z 0 := funext fun z => by simp
      rw [huniq, (measurePreserving_eval (fun _ : Fin 1 => expMeasure r) 0).map_eq,
        Nat.cast_one, expMeasure_eq_gammaMeasure_one]
    | succ m' =>
      have hm_pos : 0 < m' + 1 := Nat.succ_pos m'
      have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 2) => ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 2) => expMeasure r) 0
      have hsum_comp :
          (fun z : Fin (m' + 2) → ℝ => ∑ j : Fin (m' + 2), z j) =
            (fun p : ℝ × ℝ => p.1 + p.2) ∘
              (Prod.map id (fun w : Fin (m' + 1) → ℝ => ∑ j : Fin (m' + 1), w j)) ∘ e :=
        funext fun z => by
          change ∑ j : Fin (m' + 2), z j = z 0 + ∑ i : Fin (m' + 1), z (Fin.succ i)
          exact Fin.sum_univ_succ z
      have hmeas_sum : Measurable (fun w : Fin (m' + 1) → ℝ => ∑ j : Fin (m' + 1), w j) :=
        Finset.measurable_sum Finset.univ (fun j _ => measurable_pi_apply j)
      rw [hsum_comp,
        ← Measure.map_map measurable_add ((measurable_id.prodMap hmeas_sum).comp e.measurable),
        ← Measure.map_map (measurable_id.prodMap hmeas_sum) e.measurable,
        hmp.map_eq, ← Measure.map_prod_map _ _ measurable_id hmeas_sum, Measure.map_id,
        ih hm_pos, expMeasure_eq_gammaMeasure_one]
      change (gammaMeasure 1 r) ∗ (gammaMeasure ((m' + 1 : ℕ) : ℝ) r) = _
      rw [gammaMeasure_conv_gammaMeasure one_pos (Nat.cast_pos.mpr hm_pos) hr]
      congr 1; push_cast; ring

private theorem pi_withDensity_eq_withDensity_pi_fin {n : ℕ}
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (hprob : ∀ i, IsProbabilityMeasure (volume.withDensity (f i))) :
    Measure.pi (fun i : Fin n => volume.withDensity (f i)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun x => ∏ i : Fin n, f i (x i)) := by
  have : ∀ i, IsProbabilityMeasure (volume.withDensity (f i)) := hprob
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∫⁻ x in Set.univ.pi s, ∏ i : Fin n, f i (x i) =
      ∫⁻ x : Fin n → ℝ, ∏ i : Fin n, (s i).indicator (f i) (x i) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    refine lintegral_congr (fun x => ?_)
    by_cases hx : x ∈ Set.univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (hx i trivial) (f i)).symm)
    · rw [indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ (f i₀))).symm
  rw [hind]
  have hprod : ∀ (m : ℕ) (g : Fin m → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin m → ℝ, ∏ i : Fin m, g i (x i) ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)) =
        ∏ i : Fin m, ∫⁻ t : ℝ, g i t := by
    intro m; induction m with
    | zero => intro g _; simp
    | succ m ih =>
      intro g hg
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
      have hmeas_prod : Measurable (fun p : ℝ × (Fin m → ℝ) =>
          g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i)) :=
        (hg 0 |>.comp measurable_fst).mul
          (Finset.measurable_prod Finset.univ fun i _ => (hg i.succ).comp
            ((measurable_pi_apply i).comp measurable_snd))
      have hchg : ∫⁻ x : Fin (m + 1) → ℝ, ∏ i : Fin (m + 1), g i (x i)
            ∂(Measure.pi fun _ : Fin (m + 1) => (volume : Measure ℝ)) =
          ∫⁻ p : ℝ × (Fin m → ℝ), g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i)
            ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin m => (volume : Measure ℝ))) := by
        rw [← hmp.map_eq, lintegral_map hmeas_prod e.measurable]
        exact lintegral_congr (fun x => by
          change ∏ i : Fin (m + 1), g i (x i) = g 0 (x 0) * ∏ i : Fin m, g i.succ (x i.succ)
          exact Fin.prod_univ_succ (fun i => g i (x i)))
      rw [hchg, lintegral_prod _ hmeas_prod.aemeasurable]
      have hinner : ∀ a : ℝ,
          ∫⁻ w : Fin m → ℝ, g 0 a * ∏ i : Fin m, g i.succ (w i)
              ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)) =
            g 0 a * ∏ i : Fin m, ∫⁻ t : ℝ, g i.succ t := fun a => by
        rw [lintegral_const_mul _ (Finset.measurable_prod Finset.univ fun i _ =>
            (hg i.succ).comp (measurable_pi_apply i)),
          ih (fun i => g i.succ) (fun i => hg i.succ)]
      simp_rw [hinner]
      rw [lintegral_mul_const _ (hg 0), Fin.prod_univ_succ]
  have hvol : (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) :=
    rfl
  rw [hvol, hprod n (fun i => (s i).indicator (f i)) (fun i => (hf i).indicator (hs i))]
  exact Finset.prod_congr rfl (fun i _ => by rw [withDensity_apply _ (hs i),
    lintegral_indicator (hs i)])

private def renyiMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j m => if m.val ≤ j.val then ((n - m.val : ℕ) : ℝ)⁻¹ else 0

private def renyiInv (n : ℕ) (y : Fin n → ℝ) (m : Fin n) : ℝ :=
  ((n - m.val : ℕ) : ℝ) * (y m - if h : 0 < m.val then y ⟨m.val - 1, by omega⟩ else 0)

private theorem renyiMatrix_mulVec_apply (n : ℕ) (s : Fin n → ℝ) (j : Fin n) :
    (renyiMatrix n).mulVec s j =
      ∑ m : Fin n with m.val ≤ j.val, s m / ((n - m.val : ℕ) : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, renyiMatrix, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun m _ => by split_ifs <;> ring)

private theorem renyiMatrix_mulVec_inv (n : ℕ) (y : Fin n → ℝ) :
    (renyiMatrix n).mulVec (renyiInv n y) = y := by
  funext j; rw [renyiMatrix_mulVec_apply]
  have hterm : ∀ m : Fin n, renyiInv n y m / ((n - m.val : ℕ) : ℝ) =
      y m - if h : 0 < m.val then y ⟨m.val - 1, by omega⟩ else 0 := fun m =>
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (by omega : 0 < n - m.val) : (0 : ℝ) < _).ne'
  have hsum : ∀ (r : ℕ) (hr : r < n),
      ∑ m : Fin n with m.val ≤ r,
        (y m - if h : 0 < m.val then y ⟨m.val - 1, by omega⟩ else 0) = y ⟨r, hr⟩ := by
    intro r; induction r with
    | zero =>
      intro hr
      rw [show (Finset.univ.filter fun m : Fin n => m.val ≤ 0) = {⟨0, hr⟩} by
        ext m; simp [Fin.ext_iff], Finset.sum_singleton]; simp
    | succ r ih =>
      intro hr
      have hfilt : (Finset.univ.filter fun m : Fin n => m.val ≤ r + 1) =
          insert ⟨r + 1, hr⟩ (Finset.univ.filter fun m : Fin n => m.val ≤ r) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), ih (by omega)]; simp
  calc ∑ m : Fin n with m.val ≤ j.val, renyiInv n y m / ((n - m.val : ℕ) : ℝ)
      = ∑ m : Fin n with m.val ≤ j.val,
          (y m - if h : 0 < m.val then y ⟨m.val - 1, by omega⟩ else 0) :=
        Finset.sum_congr rfl (fun m _ => hterm m)
    _ = y j := hsum j.val j.isLt

private theorem renyiInv_mulVec_fwd (n : ℕ) (s : Fin n → ℝ) :
    renyiInv n ((renyiMatrix n).mulVec s) = s := by
  funext m; dsimp only [renyiInv]; rw [renyiMatrix_mulVec_apply]
  have hpos : (0 : ℝ) < ((n - m.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hm : 0 < m.val
  · simp only [hm, ↓reduceDIte, renyiMatrix_mulVec_apply]
    have hfilt : (Finset.univ.filter fun t : Fin n => t.val ≤ m.val) =
        insert m (Finset.univ.filter fun t : Fin n => t.val ≤ m.val - 1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : m ∉ Finset.univ.filter (fun t : Fin n => t.val ≤ m.val - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, Finset.sum_insert hnot, add_sub_cancel_right]; field_simp [hpos.ne']
  · simp only [hm, ↓reduceDIte, sub_zero]
    rw [show (Finset.univ.filter fun t : Fin n => t.val ≤ m.val) = {m} by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]; omega, Finset.sum_singleton]
    field_simp [hpos.ne']

private def renyiSpacingEquiv (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := Matrix.toLin' (renyiMatrix n)
      invFun := renyiInv n
      left_inv := renyiInv_mulVec_fwd n
      right_inv := renyiMatrix_mulVec_inv n }

private theorem det_renyiSpacingEquiv (n : ℕ) :
    LinearMap.det ((renyiSpacingEquiv n : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = (n.factorial : ℝ)⁻¹ := by
  change LinearMap.det (Matrix.toLin' (renyiMatrix n)) = _
  rw [LinearMap.det_toLin', ← Matrix.det_transpose]
  have htri : (renyiMatrix n)ᵀ.BlockTriangular (id : Fin n → Fin n) := fun i j hij => by
    simp only [Matrix.transpose_apply, renyiMatrix, id_eq] at hij ⊢
    exact ite_eq_right_iff.mpr (fun h => (not_le.mpr hij h).elim)
  rw [htri.det_eq_prod_diag Function.injective_id]
  have hdiag : ∀ i : Fin n, (renyiMatrix n)ᵀ i i = ((n - i.val : ℕ) : ℝ)⁻¹ :=
    fun i => by simp [Matrix.transpose_apply, renyiMatrix]
  simp_rw [hdiag]
  rw [Finset.prod_inv_distrib]
  congr 1; norm_cast
  clear htri hdiag
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih,
      Nat.factorial_succ]

private theorem card_fin_filter_ge (n a : ℕ) :
    (Finset.univ.filter fun j : Fin n => a ≤ j.val).card = n - a := by
  have heq : (Finset.univ.filter fun j : Fin n => a ≤ j.val).image Fin.val = Finset.Ico a n := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, hjx⟩ => hjx ▸ ⟨hj, j.isLt⟩, fun ⟨h1, h2⟩ => ⟨⟨x, h2⟩, h1, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]

private theorem sum_renyiSpacingEquiv (n : ℕ) (s : Fin n → ℝ) :
    ∑ j : Fin n, renyiSpacingEquiv n s j = ∑ m : Fin n, s m := by
  change ∑ j : Fin n, (renyiMatrix n).mulVec s j = _
  simp_rw [renyiMatrix_mulVec_apply, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_filter_ge,
    mul_div_cancel₀ _ (Nat.cast_pos.mpr (by omega : 0 < n - m.val) : (0 : ℝ) < _).ne']

private theorem renyiSpacingEquiv_symm_pos_iff (n : ℕ) (y : Fin n → ℝ) :
    (∀ m : Fin n, 0 < (renyiSpacingEquiv n).symm y m) ↔
      (StrictMono y ∧ ∀ j : Fin n, 0 < y j) := by
  change (∀ m : Fin n, 0 < renyiInv n y m) ↔ _
  constructor
  · intro hpos
    have hstep : ∀ (i : ℕ) (hi : i + 1 < n), y ⟨i, by omega⟩ < y ⟨i + 1, hi⟩ := fun i hi => by
      have h := hpos ⟨i + 1, hi⟩
      simp only [renyiInv, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at h
      linarith [pos_of_mul_pos_right h (Nat.cast_pos.mpr (by omega : 0 < n - (i + 1))).le]
    have hmono : StrictMono y := fun a b hab => by
      have hlt : ∀ d : ℕ, ∀ (ha : a.val + d + 1 < n), y a < y ⟨a.val + d + 1, ha⟩ := by
        intro d; induction d with
        | zero => exact fun ha => hstep a.val ha
        | succ d ih => exact fun ha => (ih (by omega)).trans (hstep (a.val + d + 1) ha)
      have hidx : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin n) = b :=
        Fin.ext (by dsimp only; omega)
      simpa only [hidx] using hlt (b.val - a.val - 1) (by omega)
    refine ⟨hmono, fun j => ?_⟩
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ j))
    have h0 : 0 < y ⟨0, hn⟩ := by
      have h := hpos ⟨0, hn⟩
      simp only [renyiInv, lt_irrefl, ↓reduceDIte, sub_zero, Nat.sub_zero] at h
      exact pos_of_mul_pos_right h (Nat.cast_pos.mpr hn).le
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hj : j = ⟨0, hn⟩ := Fin.ext hj0; rwa [hj]
    · exact h0.trans (hmono (show (⟨0, hn⟩ : Fin n) < j from hjpos))
  · rintro ⟨hmono, hpos⟩ m
    dsimp only [renyiInv]; apply mul_pos (Nat.cast_pos.mpr (by omega))
    by_cases hm : 0 < m.val
    · simp only [hm, ↓reduceDIte]
      exact sub_pos.mpr (hmono (show (⟨m.val - 1, by omega⟩ : Fin n) < m from
        by change m.val - 1 < m.val; omega))
    · simp only [hm, ↓reduceDIte, sub_zero]; exact hpos m

private theorem renyi_hill_sum_eq_tail_sum {n k : ℕ} (hkn : k < n) (s : Fin n → ℝ) :
    ∑ i : Fin k,
        (renyiSpacingEquiv n s ⟨n - k + i.val, by omega⟩ -
          renyiSpacingEquiv n s ⟨n - k - 1, by omega⟩) =
      ∑ i : Fin k, s ⟨n - k + i.val, by omega⟩ := by
  have hdiff : ∀ i : Fin k,
      renyiSpacingEquiv n s ⟨n - k + i.val, by omega⟩ -
          renyiSpacingEquiv n s ⟨n - k - 1, by omega⟩ =
        ∑ m : Fin n with n - k ≤ m.val ∧ m.val ≤ n - k + i.val,
          s m / ((n - m.val : ℕ) : ℝ) := fun i => by
    change (renyiMatrix n).mulVec s ⟨n - k + i.val, by omega⟩ -
        (renyiMatrix n).mulVec s ⟨n - k - 1, by omega⟩ = _
    rw [renyiMatrix_mulVec_apply, renyiMatrix_mulVec_apply]
    have hsplit : (Finset.univ.filter fun m : Fin n => m.val ≤ n - k + i.val) =
        (Finset.univ.filter fun m : Fin n => m.val ≤ n - k - 1) ∪
          (Finset.univ.filter fun m : Fin n => n - k ≤ m.val ∧ m.val ≤ n - k + i.val) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.univ.filter fun m : Fin n => m.val ≤ n - k - 1)
        (Finset.univ.filter fun m : Fin n => n - k ≤ m.val ∧ m.val ≤ n - k + i.val) := by
      rw [Finset.disjoint_filter]; intro m _ h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  simp_rw [hdiff, Finset.sum_filter]; rw [Finset.sum_comm]
  have hinner : ∀ m : Fin n,
      (∑ i : Fin k, if n - k ≤ m.val ∧ m.val ≤ n - k + i.val then
          s m / ((n - m.val : ℕ) : ℝ) else 0) =
        if n - k ≤ m.val then s m else 0 := fun m => by
    by_cases hm : n - k ≤ m.val
    · rw [ite_eq_left_iff.mpr (fun h => (h hm).elim)]
      have hsimp : ∀ i : Fin k,
          (if n - k ≤ m.val ∧ m.val ≤ n - k + i.val then s m / ((n - m.val : ℕ) : ℝ) else 0) =
            if m.val - (n - k) ≤ i.val then s m / ((n - m.val : ℕ) : ℝ) else 0 :=
        fun i => by split_ifs <;> first | rfl | omega
      simp_rw [hsimp]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_fin_filter_ge, show k - (m.val - (n - k)) = n - m.val by omega,
        mul_div_cancel₀ _ (Nat.cast_pos.mpr (by omega : 0 < n - m.val) : (0 : ℝ) < _).ne']
    · simp [hm]
  simp_rw [hinner, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (m : Fin n) hm => ⟨m.val - (n - k), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun m₁ hm₁ m₂ hm₂ heq => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      have := congrArg Fin.val heq; dsimp only at this; exact Fin.ext (by omega))
    (fun i _ => ⟨⟨n - k + i.val, by omega⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
      Fin.ext (by dsimp only; omega)⟩)
    (fun m hm => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      congr 1; exact Fin.ext (by dsimp only; omega))

private theorem measurableSet_strictMono_fin (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
  rw [show {y : Fin n → ℝ | StrictMono y} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {y : Fin n → ℝ | y i < y j} by
    ext y; simp [StrictMono]]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- **Rényi's Exact Exponential Spacing Representation**:
for `α > 0` and `n : ℕ`, the joint law of `(E_{(0)}, ..., E_{(n-1)})` of `n` i.i.d. `expMeasure α`
variables equals the pushforward of `n` i.i.d. `expMeasure α` spacings under
`E_{(j)} = ∑_{m ≤ j} S_m / (n - m)`. -/
theorem renyi_expOrderStatistics_eq_map_spacings (n : ℕ) {α : ℝ} (hα : 0 < α) :
    (Measure.pi fun _ : Fin n => expMeasure α).map (fun x i => TauCeti.orderStatistic i x) =
      (Measure.pi fun _ : Fin n => expMeasure α).map
        (fun s j => ∑ m : Fin n with m.val ≤ j.val, s m / ((n - m.val : ℕ) : ℝ)) := by
  rw [show (fun s : Fin n → ℝ => fun j : Fin n =>
      ∑ m : Fin n with m.val ≤ j.val, s m / ((n - m.val : ℕ) : ℝ)) = renyiSpacingEquiv n from
    funext fun s => funext fun j => (renyiMatrix_mulVec_apply n s j).symm]
  have : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (if 0 < t then α * Real.exp (-(α * t)) else 0)
  have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ioi
    (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg))
    measurable_const)
  have hexp_f : expMeasure α = volume.withDensity f := by
    rw [expMeasure_eq_withDensity]; refine withDensity_congr_ae ?_
    have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
    filter_upwards [hzero] with t ht
    have hne : t ≠ 0 := by simpa using ht
    rw [exponentialPDF_eq]; dsimp only [f]
    simp [show (0 ≤ t) ↔ (0 < t) from ⟨fun h => lt_of_le_of_ne h hne.symm, le_of_lt⟩]
  have hpi_dens : (Measure.pi fun _ : Fin n => expMeasure α) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun s => ∏ m : Fin n, f (s m)) := by
    simpa only [hexp_f] using pi_withDensity_eq_withDensity_pi_fin (fun _ : Fin n => f)
      (fun _ => hf_meas) (fun _ => by rwa [← hexp_f])
  have hprod_formula : ∀ s : Fin n → ℝ, (∏ m : Fin n, f (s m)) =
      if ∀ m : Fin n, 0 < s m then
        ENNReal.ofReal (α ^ n * Real.exp (-(α * ∑ m : Fin n, s m))) else 0 := fun s => by
    by_cases hpos : ∀ m : Fin n, 0 < s m
    · rw [ite_eq_left_iff.mpr (fun h => (h hpos).elim)]
      have hterm : ∀ m : Fin n, f (s m) = ENNReal.ofReal (α * Real.exp (-(α * s m))) :=
        fun m => by dsimp only [f]; simp [hpos m]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun m _ => mul_nonneg hα.le (Real.exp_pos _).le)]
      congr 1; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    · rw [ite_eq_right_iff.mpr (fun h => (hpos h).elim)]
      push Not at hpos; obtain ⟨m₀, hm₀⟩ := hpos
      refine Finset.prod_eq_zero (Finset.mem_univ m₀) ?_; dsimp only [f]; simp [not_lt.mpr hm₀]
  rw [map_orderStatistics_pi, hpi_dens]
  have hmap_aff := Measure.map_affine_withDensity (volume : Measure (Fin n → ℝ))
    (renyiSpacingEquiv n) 0 (fun s => ∏ m : Fin n, f (s m))
  simp only [zero_add, sub_zero] at hmap_aff; rw [hmap_aff]
  have hdet_inv : ENNReal.ofReal |(LinearMap.det ((renyiSpacingEquiv n :
      (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))⁻¹| =
        (n.factorial : ℝ≥0∞) := by
    rw [det_renyiSpacingEquiv, inv_inv, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hdet_inv, restrict_withDensity (measurableSet_strictMono_fin n),
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞, ← withDensity_smul_measure,
    show (n.factorial : ℝ≥0∞) • ((volume : Measure (Fin n → ℝ)).restrict {y | StrictMono y}) =
      (volume : Measure (Fin n → ℝ)).withDensity
        ({y | StrictMono y}.indicator fun _ => (n.factorial : ℝ≥0∞)) by
      rw [withDensity_indicator (measurableSet_strictMono_fin n), withDensity_const],
    ← withDensity_mul]
  · congr 1; funext y
    change ({y | StrictMono y}.indicator (fun _ => (n.factorial : ℝ≥0∞)) y) *
        (∏ m : Fin n, f (y m)) = _
    rw [hprod_formula ((renyiSpacingEquiv n).symm y), hprod_formula y,
      show ∑ m : Fin n, (renyiSpacingEquiv n).symm y m = ∑ j : Fin n, y j by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using
          (sum_renyiSpacingEquiv n ((renyiSpacingEquiv n).symm y)).symm]
    have hiff := renyiSpacingEquiv_symm_pos_iff n y
    by_cases hmono : StrictMono y
    · rw [indicator_of_mem hmono]
      by_cases hpos : ∀ j : Fin n, 0 < y j
      · have hpos' := hiff.mpr ⟨hmono, hpos⟩
        rw [ite_eq_left_iff.mpr (fun h => (h hpos).elim),
          ite_eq_left_iff.mpr (fun h => (h hpos').elim)]
      · have hpos' : ¬ ∀ m : Fin n, 0 < (renyiSpacingEquiv n).symm y m :=
        fun h => hpos (hiff.mp h).2
        rw [ite_eq_right_iff.mpr (fun h => (hpos h).elim),
          ite_eq_right_iff.mpr (fun h => (hpos' h).elim), mul_zero]
    · rw [indicator_of_notMem hmono, zero_mul]
      have hpos' : ¬ ∀ m : Fin n, 0 < (renyiSpacingEquiv n).symm y m := fun h => hmono (hiff.mp h).1
      rw [ite_eq_right_iff.mpr (fun h => (hpos' h).elim), mul_zero]
  · exact measurable_const.indicator (measurableSet_strictMono_fin n)
  · exact Finset.measurable_prod Finset.univ (fun m _ => hf_meas.comp (measurable_pi_apply m))

/-- **Exact Rényi Exponential / Gamma Law, Unbiasedness, Variance, and MSE of Hill's Estimator**:
for i.i.d. `paretoMeasure x₀ α` observations (`x₀ > 0`, `α > 0`) and `0 < k < n`:
1. `hillEstimator X n k` has exact Gamma law `gammaMeasure (k : ℝ) ((k : ℝ) * α)`.
2. `hillEstimator X n k` is exactly unbiased for `α⁻¹`.
3. `hillEstimator X n k` has exact variance and mean squared error `α⁻¹ ^ 2 / (k : ℝ)`. -/
theorem paretoLogSpacing_renyiExp_hillUnbiased
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {x₀ α : ℝ} {n k : ℕ}
    (hx₀ : 0 < x₀) (hα : 0 < α) (hk0 : 0 < k) (hkn : k < n)
    (hindep : iIndepFun X P) (hmeas : ∀ j, Measurable (X j))
    (hlaw : ∀ j, HasLaw (X j) (paretoMeasure x₀ α) P) :
    HasLaw (hillEstimator X n k) (gammaMeasure (k : ℝ) ((k : ℝ) * α)) P ∧
    (∫ ω, hillEstimator X n k ω ∂P = α⁻¹) ∧
    Var[hillEstimator X n k; P] = α⁻¹ ^ 2 / (k : ℝ) ∧
    (∫ ω, (hillEstimator X n k ω - α⁻¹) ^ 2 ∂P = α⁻¹ ^ 2 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hka_pos : 0 < (k : ℝ) * α := mul_pos hk_pos hα
  have : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  let logDiv : ℝ → ℝ := fun x => Real.log (x / x₀)
  have hlogDiv_meas : Measurable logDiv := Real.measurable_log.comp (measurable_id.div_const x₀)
  let E : Fin n → Ω → ℝ := fun j ω => logDiv (X j.val ω)
  have hE_meas : ∀ j : Fin n, Measurable (E j) := fun j => hlogDiv_meas.comp (hmeas j.val)
  have hE_law : ∀ j : Fin n, HasLaw (E j) (expMeasure α) P := fun j => by
    have h1 := (hasLaw_map hlogDiv_meas.aemeasurable).comp (hlaw j.val)
    rwa [map_log_div_paretoMeasure hx₀ hα] at h1
  have hE_indep : iIndepFun E P :=
    (hindep.precomp Fin.val_injective).comp (fun _ => logDiv) (fun _ => hlogDiv_meas)
  have hE_vec_law : HasLaw (fun ω (j : Fin n) => E j ω)
      (Measure.pi fun _ : Fin n => expMeasure α) P := by
    refine ⟨(Measurable.of_eval hE_meas).aemeasurable, ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j => (hE_meas j).aemeasurable)).mp hE_indep]
    congr 1; funext j; exact (hE_law j).map_eq
  let T : (Fin n → ℝ) → ℝ := fun y =>
    (k : ℝ)⁻¹ * ∑ i : Fin k, (y ⟨n - k + i.val, by omega⟩ - y ⟨n - k - 1, by omega⟩)
  have hT_meas : Measurable T := measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hord_meas : Measurable (fun x : Fin n → ℝ => fun i : Fin n => TauCeti.orderStatistic i x) :=
    Measurable.of_eval (fun i : Fin n => TauCeti.measurable_orderStatistic i)
  have hae_hill : hillEstimator X n k =ᵐ[P]
      fun ω => T (fun i : Fin n => TauCeti.orderStatistic i (fun j : Fin n => E j ω)) := by
    have hae_each : ∀ j : Fin n, ∀ᵐ ω ∂P, x₀ ≤ X j.val ω := fun j => by
      have hp : ∀ᵐ x : ℝ ∂(paretoMeasure x₀ α), x₀ ≤ x := ae_paretoMeasure_mem_Ici x₀ α
      rw [← (hlaw j.val).map_eq] at hp; exact ae_of_ae_map (hlaw j.val).aemeasurable hp
    filter_upwards [ae_all_iff.mpr hae_each] with ω hω
    rw [hillEstimator_of_lt X hkn ω]
    have hmono : MonotoneOn logDiv (Ici x₀) := fun a ha b hb hab =>
      Real.log_le_log (div_pos (hx₀.trans_le ha) hx₀) (div_le_div_of_nonneg_right hab hx₀.le)
    have hcomm : ∀ i : Fin n, TauCeti.orderStatistic i (fun j : Fin n => E j ω) =
        logDiv (TauCeti.orderStatistic i (fun j : Fin n => X j.val ω)) :=
      fun i => TauCeti.orderStatistic_comp_of_monotoneOn logDiv hmono hω i
    have hord_pos : ∀ i : Fin n, 0 < TauCeti.orderStatistic i (fun j : Fin n => X j.val ω) :=
      fun i => by rw [TauCeti.orderStatistic_def]; exact hx₀.trans_le (hω _)
    dsimp only [T]; congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hcomm, hcomm]; dsimp only [logDiv]
    rw [Real.log_div (hord_pos _).ne' hx₀.ne', Real.log_div (hord_pos _).ne' hx₀.ne']; ring
  have hlaw_T :
      HasLaw (fun ω => T (fun i : Fin n => TauCeti.orderStatistic i (fun j : Fin n => E j ω)))
        (gammaMeasure (k : ℝ) ((k : ℝ) * α)) P := by
    have h1 := (hasLaw_map (hT_meas.comp hord_meas).aemeasurable).comp hE_vec_law
    have hmap_eq : (Measure.pi fun _ : Fin n => expMeasure α).map
        (T ∘ fun x i => TauCeti.orderStatistic i x) = gammaMeasure (k : ℝ) ((k : ℝ) * α) := by
      have hrenyi := renyi_expOrderStatistics_eq_map_spacings n hα
      rw [show (fun s : Fin n → ℝ => fun j : Fin n =>
          ∑ m : Fin n with m.val ≤ j.val, s m / ((n - m.val : ℕ) : ℝ)) = renyiSpacingEquiv n from
        funext fun s => funext fun j => (renyiMatrix_mulVec_apply n s j).symm] at hrenyi
      rw [← Measure.map_map hT_meas hord_meas, hrenyi,
        Measure.map_map hT_meas (renyiSpacingEquiv n).continuous.measurable]
      let emb : Fin k ↪ Fin n := ⟨fun i => ⟨n - k + i.val, by omega⟩, fun i j hij => by
        have := congrArg Fin.val hij; dsimp only at this; exact Fin.ext (by omega)⟩
      have hcomp : T ∘ (renyiSpacingEquiv n) =
          ((k : ℝ)⁻¹ * ·) ∘ (fun z : Fin k → ℝ => ∑ i : Fin k, z i) ∘
            (fun s : Fin n → ℝ => fun i : Fin k => s (emb i)) := funext fun s => by
        simp only [Function.comp_apply, T, emb]
        exact congrArg ((k : ℝ)⁻¹ * ·) (renyi_hill_sum_eq_tail_sum hkn s)
      have hmp_emb :=
        TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n => expMeasure α) emb
      have hmeas_emb : Measurable (fun s : Fin n → ℝ => fun i : Fin k => s (emb i)) :=
        Measurable.of_eval (fun i : Fin k => measurable_pi_apply (emb i))
      have hmeas_sum : Measurable (fun z : Fin k → ℝ => ∑ i : Fin k, z i) :=
        Finset.measurable_sum Finset.univ (fun i _ => measurable_pi_apply i)
      rw [hcomp, ← Measure.map_map (measurable_const_mul (k : ℝ)⁻¹) (hmeas_sum.comp hmeas_emb),
        ← Measure.map_map hmeas_sum hmeas_emb, hmp_emb.map_eq,
        map_sum_pi_expMeasure_eq_gammaMeasure hk0 hα,
        gammaMeasure_map_const_mul (inv_pos.mpr hk_pos), div_inv_eq_mul, mul_comm]
    rwa [hmap_eq] at h1
  have hlaw_hill : HasLaw (hillEstimator X n k) (gammaMeasure (k : ℝ) ((k : ℝ) * α)) P :=
    hlaw_T.congr hae_hill
  have hmean : ∫ ω, hillEstimator X n k ω ∂P = α⁻¹ := by
    rw [hlaw_hill.integral_eq, integral_id_gammaMeasure hk_pos hka_pos]
    field_simp [hk_pos.ne', hα.ne']
  have hvar : Var[hillEstimator X n k; P] = α⁻¹ ^ 2 / (k : ℝ) := by
    rw [hlaw_hill.variance_eq, variance_id_gammaMeasure hk_pos hka_pos]
    field_simp [hk_pos.ne', hα.ne']
  have hmse : ∫ ω, (hillEstimator X n k ω - α⁻¹) ^ 2 ∂P = α⁻¹ ^ 2 / (k : ℝ) := by
    calc ∫ ω, (hillEstimator X n k ω - α⁻¹) ^ 2 ∂P
        = ∫ ω, (hillEstimator X n k ω - ∫ ω', hillEstimator X n k ω' ∂P) ^ 2 ∂P := by rw [hmean]
      _ = Var[hillEstimator X n k; P] :=
        (variance_eq_integral (measurable_hillEstimator hmeas n k).aemeasurable).symm
      _ = α⁻¹ ^ 2 / (k : ℝ) := hvar
  exact ⟨hlaw_hill, hmean, hvar, hmse⟩

/-- Exact rate of MSE convergence for Hill's estimator: `α⁻¹ ^ 2 / (k : ℝ) → 0` as `k → ∞`. -/
theorem hillEstimator_mse_tendsto_zero {α : ℝ} (_hα : 0 < α) :
    Tendsto (fun k : ℕ => α⁻¹ ^ 2 / (k : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (α⁻¹ ^ 2)

/-- Asymptotic MSE consistency of Hill's estimator along any sequence `k_m → ∞` with
`0 < k_m < n_m`. -/
theorem hillEstimator_mse_tendsto_zero_along
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {x₀ α : ℝ} {n k : ℕ → ℕ}
    (hx₀ : 0 < x₀) (hα : 0 < α) (hindep : iIndepFun X P) (hmeas : ∀ j, Measurable (X j))
    (hlaw : ∀ j, HasLaw (X j) (paretoMeasure x₀ α) P)
    (hk0 : ∀ m, 0 < k m) (hkn : ∀ m, k m < n m) (hktend : Tendsto k atTop atTop) :
    Tendsto (fun m => ∫ ω, (hillEstimator X (n m) (k m) ω - α⁻¹) ^ 2 ∂P) atTop (𝓝 0) := by
  rw [show (fun m => ∫ ω, (hillEstimator X (n m) (k m) ω - α⁻¹) ^ 2 ∂P) =
      fun m => α⁻¹ ^ 2 / (k m : ℝ) from funext fun m =>
    (paretoLogSpacing_renyiExp_hillUnbiased hx₀ hα (hk0 m) (hkn m) hindep hmeas hlaw).2.2.2]
  exact (hillEstimator_mse_tendsto_zero hα).comp hktend

/-! ### 5. Concrete Non-Degenerate Witnesses -/

/-- Concrete heavy-tailed GPD witness at `ξ = 1/2`, `β = 1`, `u = 2`. -/
theorem witness_gpd_thresholdStability_heavyTail :
    (ProbabilityTheory.cond (generalizedParetoMeasure 1 (1 / 2)) (Ioi (2 : ℝ))).map
        (fun x => x - 2) = generalizedParetoMeasure 2 (1 / 2) ∧
    meanExcessFn (fun t => 1 - cdf (generalizedParetoMeasure 1 (1 / 2)) t) 2 = 4 := by
  have hβu : (0 : ℝ) < 1 + (1 / 2 : ℝ) * 2 := by norm_num
  have h1 := (gpdSurvival_excessThresholdStability_exact (ξ := 1 / 2) (β := 1) (u := 2) (y := 0)
    one_pos (by norm_num) hβu le_rfl).2
  have h2 := meanExcessFn_gpdTailSurvival (ξ := 1 / 2) (β := 1) (u := 2)
    one_pos (by norm_num) ⟨by norm_num, hβu⟩
  norm_num at h1 h2; exact ⟨h1, h2⟩

/-- Concrete finite-endpoint GPD witness at `ξ = -1/2`, `β = 2`, endpoint `4`, `u = 2`. -/
theorem witness_gpd_thresholdStability_finiteEndpoint :
    gpdUpperEndpoint (-1 / 2) 2 = ((4 : ℝ) : WithTop ℝ) ∧
    gpdTailSurvival (-1 / 2) 2 4 = 0 ∧
    (ProbabilityTheory.cond (generalizedParetoMeasure 2 (-1 / 2)) (Ioi (2 : ℝ))).map
        (fun x => x - 2) = generalizedParetoMeasure 1 (-1 / 2) ∧
    meanExcessFn (fun t => 1 - cdf (generalizedParetoMeasure 2 (-1 / 2)) t) 2 = 2 / 3 := by
  have hβu : (0 : ℝ) < 2 + (-1 / 2 : ℝ) * 2 := by norm_num
  have hmeas := (gpdSurvival_excessThresholdStability_exact (ξ := -1 / 2) (β := 2) (u := 2)
    (y := 0) (by norm_num) (by norm_num) hβu le_rfl).2
  have hme := meanExcessFn_gpdTailSurvival (ξ := -1 / 2) (β := 2) (u := 2)
    (by norm_num) (by norm_num) ⟨by norm_num, hβu⟩
  refine ⟨by rw [gpdUpperEndpoint_of_neg (by norm_num)]; norm_num,
    gpdTailSurvival_eq_zero_of_neg_shape (by norm_num) (by norm_num) (by norm_num),
    by convert hmeas using 2; norm_num,
    by linarith [show (2 + (-1 / 2 : ℝ) * 2) / (1 - (-1 / 2 : ℝ)) = 2 / 3 by norm_num]⟩

/-- Concrete negative sharpness witness: the Weibull survival function `exp (-x ^ 2)` does not
have affine mean excess `(β + ξ * u) / (1 - ξ)` for any `β > 0`, `ξ < 1`. -/
theorem witness_weibull_not_linear_meanExcess {ξ β : ℝ} (hβ : 0 < β) (hξ : ξ < 1) :
    ¬ (∀ u ∈ gpdSupportDomain ξ β,
        meanExcessFn (fun t : ℝ => Real.exp (-t ^ 2)) u = (β + ξ * u) / (1 - ξ)) := by
  intro hlin
  have hcont : Continuous (fun t : ℝ => Real.exp (-t ^ 2)) := by fun_prop
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Ioi (0 : ℝ)) volume :=
    (show (fun t : ℝ => Real.exp (-t ^ 2)) = (fun t : ℝ => Real.exp (-1 * t ^ 2)) from
      funext fun t => by ring_nf) ▸ (integrable_exp_neg_mul_sq one_pos).integrableOn
  have heq := eq_gpdTailSurvival_of_meanExcessLinear hβ hξ hcont hint (by norm_num)
    (fun u _ => Real.exp_pos _) hlin
  by_cases hξ0 : ξ = 0
  · subst hξ0
    have h1 := heq 1 ⟨by norm_num, by linarith⟩; have h2 := heq 2 ⟨by norm_num, by linarith⟩
    rw [show 1 - cdf (generalizedParetoMeasure β 0) 1 = Real.exp (-1 / β) by
      simpa only [gpdTailSurvival_def, gpdCdf_def] using gpdTailSurvival_zero_shape hβ zero_le_one]
      at h1
    rw [show 1 - cdf (generalizedParetoMeasure β 0) 2 = Real.exp (-2 / β) by
      simpa only [gpdTailSurvival_def, gpdCdf_def] using
        gpdTailSurvival_zero_shape hβ (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have ha1 := Real.exp_injective h1; have ha2 := Real.exp_injective h2
    have hβ1 : β = 1 := by field_simp [hβ.ne'] at ha1; linarith
    subst hβ1; norm_num at ha2
  · rcases lt_or_gt_of_ne hξ0 with hξneg | hξpos
    · set b : ℝ := -β / ξ
      have hb_pos : 0 < b := div_pos_of_neg_of_neg (neg_lt_zero.mpr hβ) hξneg
      have hfilt : ∀ᶠ u in 𝓝[<] b,
          Real.exp (-u ^ 2) = 1 - cdf (generalizedParetoMeasure β ξ) u := by
        filter_upwards [Ioo_mem_nhdsLT hb_pos] with u hu
        exact heq u ((gpdSupportDomain_eq_Ico hξneg).symm ▸ ⟨hu.1.le, hu.2⟩)
      have ht1 : Tendsto (fun u : ℝ => Real.exp (-u ^ 2)) (𝓝[<] b) (𝓝 (Real.exp (-b ^ 2))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hcg : Continuous (fun u : ℝ => 1 - cdf (generalizedParetoMeasure β ξ) u) :=
        continuous_const.sub (continuous_cdf_generalizedParetoMeasure hβ ξ)
      have ht2 : Tendsto (fun u : ℝ => 1 - cdf (generalizedParetoMeasure β ξ) u) (𝓝[<] b)
          (𝓝 (1 - cdf (generalizedParetoMeasure β ξ) b)) :=
        hcg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim := tendsto_nhds_unique (ht1.congr' hfilt) ht2
      have hzero : 1 - cdf (generalizedParetoMeasure β ξ) b = 0 := by
        simpa only [gpdTailSurvival_def, gpdCdf_def] using
          gpdTailSurvival_eq_zero_of_neg_shape hβ hξneg le_rfl
      exact (Real.exp_pos (-b ^ 2)).ne' (hzero ▸ hlim)
    · set u : ℝ := 1 / β + 1
      have hu_pos : 0 < u := by positivity
      have hw : 0 < 1 + ξ * u / β := by linarith [div_nonneg (mul_nonneg hξpos.le hu_pos.le) hβ.le]
      have hu_eq := heq u ⟨hu_pos.le, by nlinarith⟩
      rw [show 1 - cdf (generalizedParetoMeasure β ξ) u = (1 + ξ * u / β) ^ (-1 / ξ) by
        simpa only [gpdTailSurvival_def, gpdCdf_def] using
          gpdTailSurvival_of_ne_zero hβ hξ0 hu_pos.le hw] at hu_eq
      have hlog := congrArg Real.log hu_eq; rw [Real.log_exp, Real.log_rpow hw] at hlog
      have hmul : ξ * u ^ 2 = Real.log (1 + ξ * u / β) := by field_simp [hξ0] at hlog ⊢; linarith
      have hineq : ξ * u ^ 2 ≤ ξ * u / β := hmul ▸ by linarith [Real.log_le_sub_one_of_pos hw]
      have hdiv : u ≤ 1 / β := le_of_mul_le_mul_left (by
        calc (ξ * u) * u = ξ * u ^ 2 := by ring
          _ ≤ ξ * u / β := hineq
          _ = (ξ * u) * (1 / β) := by ring) (mul_pos hξpos hu_pos)
      dsimp only [u] at hdiv; linarith

/-- Concrete i.i.d. `paretoMeasure 1 2` product-space witness for Hill's estimator at
`n = 3, k = 2`: exact `gammaMeasure 2 4` law, mean `1 / 2`, variance and MSE `1 / 8`. -/
theorem witness_hillEstimator_pareto_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧ (∀ j, Measurable (X j)) ∧ (∀ j, HasLaw (X j) (paretoMeasure 1 2) P) ∧
      HasLaw (hillEstimator X 3 2) (gammaMeasure 2 4) P ∧
      (∫ ω, hillEstimator X 3 2 ω ∂P = 1 / 2) ∧ Var[hillEstimator X 3 2; P] = 1 / 8 ∧
      (∫ ω, (hillEstimator X 3 2 ω - 1 / 2) ^ 2 ∂P = 1 / 8) := by
  have : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure one_pos two_pos
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => paretoMeasure 1 2)
  have hP : IsProbabilityMeasure P := inferInstance
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω => ω j
  have hmeas : ∀ j, Measurable (X j) := fun j => measurable_pi_apply j
  have hindep : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ => paretoMeasure 1 2)
    (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)
  have hlaw : ∀ j, HasLaw (X j) (paretoMeasure 1 2) P := fun j =>
    ⟨(hmeas j).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ => paretoMeasure 1 2) j⟩
  have hmain := paretoLogSpacing_renyiExp_hillUnbiased (x₀ := 1) (α := 2) (n := 3) (k := 2)
    one_pos two_pos two_pos (by norm_num) hindep hmeas hlaw
  norm_num at hmain
  exact ⟨ℕ → ℝ, inferInstance, P, hP, X, hindep, hmeas, hlaw,
    hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩

end Statistics.ElfvingPickandsTimeUnif
