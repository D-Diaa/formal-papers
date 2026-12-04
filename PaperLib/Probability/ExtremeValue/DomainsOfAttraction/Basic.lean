module

public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic

import PaperLib.Probability.ExtremeValue.ThresholdExcess
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf

/-!
# Canonical Extreme-Value Laws and Threshold-Excess Cocycle Bridges

Standard Gumbel (`stdGumbelMeasure`), canonical Fréchet (`frechetMeasure`), and canonical reversed
Weibull (`reversedWeibullMeasure`) extreme-value laws on `ℝ`, together with their probability,
non-degeneracy, max-stability, cumulative distribution, continuity, and right-endpoint interfaces,
plus shared uniform threshold-excess cocycle and quantile tail-bridge lemmas supporting Gnedenko's
Fréchet and reversed Weibull domain-of-attraction characterizations.

## Main declarations

* `ProbabilityTheory.stdGumbelMeasure`, `ProbabilityTheory.frechetMeasure`,
  `ProbabilityTheory.reversedWeibullMeasure`: canonical Gumbel, Fréchet, and reversed Weibull laws.
* `ProbabilityTheory.cdf_stdGumbelMeasure`, `ProbabilityTheory.cdf_frechetMeasure`,
  `ProbabilityTheory.cdf_reversedWeibullMeasure`,
  `ProbabilityTheory.rightEndpoint_stdGumbelMeasure`,
  `ProbabilityTheory.rightEndpoint_frechetMeasure`,
  `ProbabilityTheory.rightEndpoint_reversedWeibullMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_stdGumbelMeasure_iff`: core CDF, endpoint, and
  domain-of-attraction API for the three canonical extreme-value families.
* `ProbabilityTheory.tendsto_quantile_one_sub_inv_rightEndpoint`,
  `ProbabilityTheory.one_sub_cdf_generalizedParetoMeasure_eq_rpow`,
  `ProbabilityTheory.exists_scale_tendsto_survivalFun_of_inMaxDomainOfAttraction`,
  `ProbabilityTheory.tendsto_add_mul_rightEndpointLeftFilter`,
  `ProbabilityTheory.tendsto_survivalFun_div_of_tendsto_div_scale`,
  `ProbabilityTheory.tendsto_scale_div_of_survivalFun_unif`,
  `ProbabilityTheory.tendsto_mul_survivalFun_of_quantile_bounds`: shared threshold-excess scale
  cocycle and upper-quantile survival bridge lemmas.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability

namespace ProbabilityTheory

/-! ### 1. Canonical Gumbel, Fréchet, and Reversed Weibull Extreme-Value Laws -/

/-- Standard Gumbel measure `Λ = GEV(0, 1, 0)` on `ℝ`, with CDF `x ↦ exp (-exp (-x))`. -/
noncomputable def stdGumbelMeasure : Measure ℝ := generalizedExtremeValueMeasure 0 1 0

/-- Definitional unfolding of `stdGumbelMeasure` as `generalizedExtremeValueMeasure 0 1 0`. -/
theorem stdGumbelMeasure_def : stdGumbelMeasure = generalizedExtremeValueMeasure 0 1 0 := (rfl)

/-- Identification of `stdGumbelMeasure` with `gumbelMeasure 0 1`. -/
@[grind =] theorem stdGumbelMeasure_eq_gumbelMeasure : stdGumbelMeasure = gumbelMeasure 0 1 :=
  generalizedExtremeValueMeasure_zero 0 1

/-- `stdGumbelMeasure` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureStdGumbelMeasure : IsProbabilityMeasure stdGumbelMeasure :=
  isProbabilityMeasure_generalizedExtremeValueMeasure zero_lt_one 0 0

/-- `stdGumbelMeasure` is a non-degenerate probability law on `ℝ`. -/
instance instIsNonDegenerateLawStdGumbelMeasure : IsNonDegenerateLaw stdGumbelMeasure :=
  isNonDegenerateLaw_generalizedExtremeValueMeasure zero_lt_one 0 0

/-- `stdGumbelMeasure` is a max-stable probability law on `ℝ`. -/
instance instIsMaxStableStdGumbelMeasure : IsMaxStable stdGumbelMeasure :=
  isMaxStable_generalizedExtremeValueMeasure zero_lt_one 0 0

/-- Closed-form cumulative distribution function `cdf stdGumbelMeasure x = exp (-exp (-x))`. -/
@[simp, grind =] theorem cdf_stdGumbelMeasure (x : ℝ) :
    cdf stdGumbelMeasure x = exp (-exp (-x)) := by
  rw [stdGumbelMeasure_def, cdf_generalizedExtremeValueMeasure_zero zero_lt_one]; simp

/-- Continuity of `cdf stdGumbelMeasure` on `ℝ`. -/
theorem continuous_cdf_stdGumbelMeasure : Continuous (cdf stdGumbelMeasure) :=
  continuous_cdf_generalizedExtremeValueMeasure zero_lt_one 0 0

/-- The right endpoint of `stdGumbelMeasure` is `+∞` (`⊤ : EReal`). -/
theorem rightEndpoint_stdGumbelMeasure : rightEndpoint stdGumbelMeasure = ⊤ :=
  (rightEndpoint_eq_top_iff _).mpr fun x ↦ by
    rw [cdf_stdGumbelMeasure, exp_lt_one_iff]; exact neg_neg_of_pos (exp_pos _)

/-- For `0 < s` and `m : ℝ`, `InMaxDomainOfAttraction μ stdGumbelMeasure` is equivalent to
`InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s 0)`. -/
theorem inMaxDomainOfAttraction_stdGumbelMeasure_iff (μ : Measure ℝ) {s : ℝ} (hs : 0 < s)
    (m : ℝ) : InMaxDomainOfAttraction μ stdGumbelMeasure ↔
      InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s 0) :=
  stdGumbelMeasure_def ▸ (inMaxDomainOfAttraction_generalizedExtremeValueMeasure_iff μ hs m 0).symm

/-- Canonical Fréchet measure `Φ_α = GEV(1, α⁻¹, α⁻¹)` on `ℝ` (`0 < α`), set to `0` for `α ≤ 0`. -/
noncomputable def frechetMeasure (α : ℝ) : Measure ℝ :=
  if 0 < α then generalizedExtremeValueMeasure 1 α⁻¹ α⁻¹ else 0

/-- Definitional unfolding of `frechetMeasure`. -/
theorem frechetMeasure_def (α : ℝ) :
    frechetMeasure α = if 0 < α then generalizedExtremeValueMeasure 1 α⁻¹ α⁻¹ else 0 := (rfl)

/-- For `0 < α`, `frechetMeasure α = generalizedExtremeValueMeasure 1 α⁻¹ α⁻¹`. -/
@[simp, grind =] theorem frechetMeasure_of_pos {α : ℝ} (hα : 0 < α) :
    frechetMeasure α = generalizedExtremeValueMeasure 1 α⁻¹ α⁻¹ := by
  rw [frechetMeasure_def, ite_eq_left hα]

/-- For `α ≤ 0`, `frechetMeasure α` equals the zero measure. -/
@[simp, grind =] theorem frechetMeasure_of_nonpos {α : ℝ} (hα : α ≤ 0) : frechetMeasure α = 0 := by
  rw [frechetMeasure_def, ite_eq_right (not_lt.mpr hα)]

/-- For `0 < α`, `frechetMeasure α` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_frechetMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (frechetMeasure α) :=
  frechetMeasure_of_pos hα ▸ isProbabilityMeasure_generalizedExtremeValueMeasure (inv_pos.mpr hα) ..

/-- For `0 < α`, `frechetMeasure α` is non-degenerate. -/
theorem isNonDegenerateLaw_frechetMeasure {α : ℝ} (hα : 0 < α) :
    IsNonDegenerateLaw (frechetMeasure α) :=
  frechetMeasure_of_pos hα ▸ isNonDegenerateLaw_generalizedExtremeValueMeasure (inv_pos.mpr hα) ..

/-- For `0 < α`, `frechetMeasure α` is max-stable. -/
theorem isMaxStable_frechetMeasure {α : ℝ} (hα : 0 < α) : IsMaxStable (frechetMeasure α) :=
  frechetMeasure_of_pos hα ▸ isMaxStable_generalizedExtremeValueMeasure (inv_pos.mpr hα) ..

/-- CDF of `frechetMeasure α` (`0 < α`): `exp (-(x ^ (-α)))` on `(0, ∞)` and `0` on `(-∞, 0]`. -/
theorem cdf_frechetMeasure {α : ℝ} (hα : 0 < α) (x : ℝ) :
    cdf (frechetMeasure α) x = if 0 < x then exp (-(x ^ (-α))) else 0 := by
  have hαi : 0 < α⁻¹ := inv_pos.mpr hα
  rw [frechetMeasure_of_pos hα, cdf_generalizedExtremeValueMeasure_eq hαi hαi.ne' 1 x,
    show 1 + α⁻¹ * ((x - 1) / α⁻¹) = x by field_simp [hαi.ne']; ring,
    show -1 / α⁻¹ = -α by field_simp [hα.ne'], ite_eq_left hαi]

/-- Continuity of `cdf (frechetMeasure α)` on `ℝ` for `0 < α`. -/
theorem continuous_cdf_frechetMeasure {α : ℝ} (hα : 0 < α) : Continuous (cdf (frechetMeasure α)) :=
  frechetMeasure_of_pos hα ▸ continuous_cdf_generalizedExtremeValueMeasure (inv_pos.mpr hα) 1 α⁻¹

/-- For `0 < α`, `rightEndpoint (frechetMeasure α) = ⊤`. -/
theorem rightEndpoint_frechetMeasure {α : ℝ} (hα : 0 < α) :
    rightEndpoint (frechetMeasure α) = ⊤ := (rightEndpoint_eq_top_iff _).mpr fun x ↦ by
  rw [cdf_frechetMeasure hα]; split_ifs with hx
  · exact exp_lt_one_iff.mpr (neg_neg_of_pos (rpow_pos_of_pos hx _))
  · exact zero_lt_one

/-- Canonical reversed Weibull measure `Ψ_α = GEV(-1, α⁻¹, -α⁻¹)` (`0 < α`), `0` for `α ≤ 0`. -/
noncomputable def reversedWeibullMeasure (α : ℝ) : Measure ℝ :=
  if 0 < α then generalizedExtremeValueMeasure (-1) α⁻¹ (-α⁻¹) else 0

/-- Definitional unfolding of `reversedWeibullMeasure`. -/
theorem reversedWeibullMeasure_def (α : ℝ) : reversedWeibullMeasure α =
    if 0 < α then generalizedExtremeValueMeasure (-1) α⁻¹ (-α⁻¹) else 0 := (rfl)

/-- For `0 < α`, `reversedWeibullMeasure α = generalizedExtremeValueMeasure (-1) α⁻¹ (-α⁻¹)`. -/
@[simp, grind =] theorem reversedWeibullMeasure_of_pos {α : ℝ} (hα : 0 < α) :
    reversedWeibullMeasure α = generalizedExtremeValueMeasure (-1) α⁻¹ (-α⁻¹) := by
  rw [reversedWeibullMeasure_def, ite_eq_left hα]

/-- For `α ≤ 0`, `reversedWeibullMeasure α` equals the zero measure. -/
@[simp, grind =] theorem reversedWeibullMeasure_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    reversedWeibullMeasure α = 0 := by rw [reversedWeibullMeasure_def, ite_eq_right (not_lt.mpr hα)]

/-- For `0 < α`, `reversedWeibullMeasure α` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_reversedWeibullMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (reversedWeibullMeasure α) := reversedWeibullMeasure_of_pos hα ▸
  isProbabilityMeasure_generalizedExtremeValueMeasure (inv_pos.mpr hα) (-1) (-α⁻¹)

/-- For `0 < α`, `reversedWeibullMeasure α` is non-degenerate. -/
theorem isNonDegenerateLaw_reversedWeibullMeasure {α : ℝ} (hα : 0 < α) :
    IsNonDegenerateLaw (reversedWeibullMeasure α) := reversedWeibullMeasure_of_pos hα ▸
  isNonDegenerateLaw_generalizedExtremeValueMeasure (inv_pos.mpr hα) (-1) (-α⁻¹)

/-- For `0 < α`, `reversedWeibullMeasure α` is max-stable. -/
theorem isMaxStable_reversedWeibullMeasure {α : ℝ} (hα : 0 < α) :
    IsMaxStable (reversedWeibullMeasure α) := reversedWeibullMeasure_of_pos hα ▸
  isMaxStable_generalizedExtremeValueMeasure (inv_pos.mpr hα) (-1) (-α⁻¹)

/-- CDF of `reversedWeibullMeasure α` (`0 < α`): `exp (-((-x) ^ α))` on `(-∞, 0)` and `1` on
`[0, ∞)`. -/
theorem cdf_reversedWeibullMeasure {α : ℝ} (hα : 0 < α) (x : ℝ) :
    cdf (reversedWeibullMeasure α) x = if x < 0 then exp (-((-x) ^ α)) else 1 := by
  have hαi : 0 < α⁻¹ := inv_pos.mpr hα
  rw [reversedWeibullMeasure_of_pos hα,
    cdf_generalizedExtremeValueMeasure_eq hαi (neg_ne_zero.mpr hαi.ne') (-1) x,
    show 1 + -α⁻¹ * ((x - -1) / α⁻¹) = -x by field_simp [hαi.ne']; ring,
    show -1 / -α⁻¹ = α by field_simp [hα.ne'], ite_eq_right (by linarith : ¬0 < -α⁻¹)]
  by_cases hx : x < 0 <;> simp [hx]

/-- Continuity of `cdf (reversedWeibullMeasure α)` on `ℝ` for `0 < α`. -/
theorem continuous_cdf_reversedWeibullMeasure {α : ℝ} (hα : 0 < α) :
    Continuous (cdf (reversedWeibullMeasure α)) :=
  reversedWeibullMeasure_of_pos hα ▸
    continuous_cdf_generalizedExtremeValueMeasure (inv_pos.mpr hα) (-1) (-α⁻¹)

/-- For `0 < α`, `rightEndpoint (reversedWeibullMeasure α) = (0 : EReal)`. -/
theorem rightEndpoint_reversedWeibullMeasure {α : ℝ} (hα : 0 < α) :
    rightEndpoint (reversedWeibullMeasure α) = (0 : EReal) :=
  rightEndpoint_eq_coe_of_cdf (by rw [cdf_reversedWeibullMeasure hα, ite_eq_right (lt_irrefl 0)])
    fun x hx ↦ by rw [cdf_reversedWeibullMeasure hα, ite_eq_left hx, exp_lt_one_iff]
                  exact neg_neg_of_pos (rpow_pos_of_pos (neg_pos.mpr hx) α)

/-! ### 2. Shared Uniform Threshold-Excess Cocycle and Quantile Bridges -/

/-- For any Borel probability measure `μ` on `ℝ`, the upper quantiles
`(μ.quantile (1 - (n : ℝ)⁻¹) : EReal)` converge to `rightEndpoint μ` as `n → ∞`. -/
theorem tendsto_quantile_one_sub_inv_rightEndpoint (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ (μ.quantile (1 - (n : ℝ)⁻¹) : EReal)) atTop (𝓝 (rightEndpoint μ)) := by
  refine (tendsto_quantile_nhdsLT_one_rightEndpoint μ).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  · exact (eventually_gt_atTop 0).mono fun n hn ↦
      mem_Iio.mpr (by linarith [inv_pos.mpr (Nat.cast_pos.mpr hn : (0 : ℝ) < n)])

/-- For `ξ ≠ 0`, `0 ≤ z`, and `0 < 1 + ξ * z`, the unit-scale generalized Pareto survival value
`1 - cdf (generalizedParetoMeasure 1 ξ) z` equals `(1 + ξ * z) ^ (-1 / ξ)`. -/
theorem one_sub_cdf_generalizedParetoMeasure_eq_rpow {ξ z : ℝ} (hξ : ξ ≠ 0) (hz : 0 ≤ z)
    (hwz : 0 < 1 + ξ * z) :
    1 - cdf (generalizedParetoMeasure 1 ξ) z = (1 + ξ * z) ^ (-1 / ξ) := by
  rw [cdf_generalizedParetoMeasure_of_shape_ne_zero zero_lt_one hξ hz (by simpa using hwz)]
  simp [neg_div]

/-- From `InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ)`, extracts a globally
positive scale function `σ : ℝ → ℝ` along which the rescaled survival ratios
`survivalFun μ (u + σ u * y) / survivalFun μ u` converge both pointwise and uniformly on `[0, ∞)`
to `1 - cdf (generalizedParetoMeasure 1 ξ) y` along `rightEndpointLeftFilter μ`. -/
theorem exists_scale_tendsto_survivalFun_of_inMaxDomainOfAttraction {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {ξ : ℝ}
    (hdoa : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure 0 1 ξ)) :
    ∃ σ : ℝ → ℝ, (∀ u : ℝ, 0 < σ u) ∧
      (∀ y ≥ 0, Tendsto (fun u ↦ survivalFun μ (u + σ u * y) / survivalFun μ u)
        (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y))) ∧
      ∀ ε > 0, ∀ᶠ u in rightEndpointLeftFilter μ, ∀ y ≥ 0,
        |survivalFun μ (u + σ u * y) / survivalFun μ u -
          (1 - cdf (generalizedParetoMeasure 1 ξ) y)| < ε := by
  obtain ⟨σ₀, hσ₀, hunif⟩ :=
    (inMaxDomainOfAttraction_iff_tendsto_sSup_cdf_thresholdExcessMeasure μ ξ).mp hdoa
  let σ : ℝ → ℝ := fun u ↦ if 0 < σ₀ u then σ₀ u else 1
  have hσ_pos (u : ℝ) : 0 < σ u := by dsimp [σ]; split_ifs <;> linarith
  have hunif_s : ∀ ε > 0, ∀ᶠ u in rightEndpointLeftFilter μ, ∀ y ≥ 0,
      |survivalFun μ (u + σ u * y) / survivalFun μ u -
        (1 - cdf (generalizedParetoMeasure 1 ξ) y)| < ε := fun ε hε ↦ by
    filter_upwards [eventually_cdf_lt_one_rightEndpointLeftFilter μ, hσ₀,
      hunif.eventually (Iio_mem_nhds hε)] with u hu hpos hsup y hy
    have hsf := survivalFun_thresholdExcessMeasure hu (mul_nonneg (hσ_pos u).le hy)
    rw [survivalFun_def] at hsf; rw [show σ u = σ₀ u from ite_eq_left hpos] at hsf ⊢
    rw [show survivalFun μ (u + σ₀ u * y) / survivalFun μ u -
        (1 - cdf (generalizedParetoMeasure 1 ξ) y) =
      -(cdf (thresholdExcessMeasure μ u) (σ₀ u * y) - cdf (generalizedParetoMeasure 1 ξ) y) by
      linarith, abs_neg]
    exact (le_csSup (bddAbove_range_abs_cdf_thresholdExcessMeasure_sub μ _ u (σ₀ u))
      ⟨y, rfl⟩).trans_lt hsup
  exact ⟨σ, hσ_pos, fun y hy ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
    (hunif_s ε hε).mono fun u hu ↦ by rw [Real.dist_eq]; exact hu y hy, hunif_s⟩

/-- Under pointwise generalized Pareto survival convergence with nonzero shape `ξ`, shifting
`u ↦ u + σ u * t` for any `t ≥ 0` with `0 < 1 + ξ * t` preserves `rightEndpointLeftFilter μ`. -/
theorem tendsto_add_mul_rightEndpointLeftFilter {μ : Measure ℝ} {ξ : ℝ} (hξ : ξ ≠ 0)
    {σ : ℝ → ℝ} (hσ : ∀ u : ℝ, 0 < σ u)
    (hpt : ∀ y ≥ 0, Tendsto (fun u ↦ survivalFun μ (u + σ u * y) / survivalFun μ u)
      (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y)))
    {t : ℝ} (ht : 0 ≤ t) (hwt : 0 < 1 + ξ * t) :
    Tendsto (fun u ↦ u + σ u * t) (rightEndpointLeftFilter μ) (rightEndpointLeftFilter μ) := by
  have hpos_lim : 0 < 1 - cdf (generalizedParetoMeasure 1 ξ) t :=
    one_sub_cdf_generalizedParetoMeasure_eq_rpow hξ ht hwt ▸ rpow_pos_of_pos hwt _
  have hev_step_cdf : ∀ᶠ u in rightEndpointLeftFilter μ, cdf μ (u + σ u * t) < 1 := by
    filter_upwards [eventually_cdf_lt_one_rightEndpointLeftFilter μ,
      (hpt t ht).eventually (Ioi_mem_nhds hpos_lim)] with u hu hrat
    have hSu := survivalFun_pos_iff_cdf_lt_one.mpr hu
    have hStep : 0 < survivalFun μ (u + σ u * t) := by
      have := mul_pos hrat hSu; rwa [div_mul_cancel₀ _ hSu.ne'] at this
    exact survivalFun_pos_iff_cdf_lt_one.mp hStep
  refine tendsto_rightEndpointLeftFilter_of_tendsto_lt ?_ hev_step_cdf
  rcases eq_or_ne (rightEndpoint μ) ⊤ with htop | hntop
  · rw [htop, rightEndpointLeftFilter_of_eq_top htop]; exact EReal.tendsto_coe_nhds_top_iff.mpr
      (tendsto_atTop_mono (fun u ↦ le_add_of_nonneg_right (mul_nonneg (hσ u).le ht)) tendsto_id)
  · lift rightEndpoint μ to ℝ using ⟨hntop, (bot_lt_rightEndpoint μ).ne'⟩ with x₀ hx₀
    rw [rightEndpointLeftFilter_of_eq_coe hx₀.symm] at hev_step_cdf ⊢
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto x₀)) tendsto_const_nhds
        (Eventually.of_forall fun u ↦ le_add_of_nonneg_right (mul_nonneg (hσ u).le ht))
        (hev_step_cdf.mono fun u hu ↦
          (EReal.coe_lt_coe_iff.mp (hx₀ ▸ (coe_lt_rightEndpoint_iff μ).mpr hu)).le))

/-- Under uniform generalized Pareto survival convergence with scale `σ`, any perturbation `g`
satisfying `g u / σ u → y` (`0 < y`) yields
`survivalFun μ (u + g u) / survivalFun μ u → 1 - cdf (generalizedParetoMeasure 1 ξ) y`. -/
theorem tendsto_survivalFun_div_of_tendsto_div_scale {μ : Measure ℝ} {ξ : ℝ} {σ : ℝ → ℝ}
    (hσ : ∀ u : ℝ, 0 < σ u)
    (hunif : ∀ ε > 0, ∀ᶠ u in rightEndpointLeftFilter μ, ∀ y ≥ 0,
      |survivalFun μ (u + σ u * y) / survivalFun μ u -
        (1 - cdf (generalizedParetoMeasure 1 ξ) y)| < ε)
    {g : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hg : Tendsto (fun u ↦ g u / σ u) (rightEndpointLeftFilter μ) (𝓝 y)) :
    Tendsto (fun u ↦ survivalFun μ (u + g u) / survivalFun μ u)
      (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y)) := by
  have hcont : Continuous (fun z : ℝ ↦ 1 - cdf (generalizedParetoMeasure 1 ξ) z) :=
    continuous_const.sub (continuous_cdf_generalizedParetoMeasure zero_lt_one ξ)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hunif (ε / 2) (half_pos hε), hg.eventually (Ioi_mem_nhds hy),
    Metric.tendsto_nhds.mp ((hcont.tendsto y).comp hg) (ε / 2) (half_pos hε)] with u hu hpos hclose
  have h1 := hu (g u / σ u) hpos.le; rw [mul_div_cancel₀ _ (hσ u).ne'] at h1
  dsimp only [Function.comp_apply] at hclose; rw [Real.dist_eq] at hclose ⊢
  exact (abs_sub_le _ (1 - cdf (generalizedParetoMeasure 1 ξ) (g u / σ u)) _).trans_lt
    (by linarith [h1, hclose])

/-- Scale cocycle identity for uniform generalized Pareto threshold-excess convergence with nonzero
shape `ξ`: for any `t ≥ 0` with `0 < 1 + ξ * t`,
`σ (u + σ u * t) / σ u → 1 + ξ * t` along `rightEndpointLeftFilter μ`. -/
theorem tendsto_scale_div_of_survivalFun_unif {μ : Measure ℝ} {ξ : ℝ} (hξ : ξ ≠ 0)
    {σ : ℝ → ℝ} (hσ : ∀ u : ℝ, 0 < σ u)
    (hpt : ∀ y ≥ 0, Tendsto (fun u ↦ survivalFun μ (u + σ u * y) / survivalFun μ u)
      (rightEndpointLeftFilter μ) (𝓝 (1 - cdf (generalizedParetoMeasure 1 ξ) y)))
    (hunif : ∀ ε > 0, ∀ᶠ u in rightEndpointLeftFilter μ, ∀ y ≥ 0,
      |survivalFun μ (u + σ u * y) / survivalFun μ u -
        (1 - cdf (generalizedParetoMeasure 1 ξ) y)| < ε) {t : ℝ} (ht : 0 ≤ t)
    (hwt : 0 < 1 + ξ * t) :
    Tendsto (fun u ↦ σ (u + σ u * t) / σ u) (rightEndpointLeftFilter μ) (𝓝 (1 + ξ * t)) := by
  let L := rightEndpointLeftFilter μ
  have hstep := tendsto_add_mul_rightEndpointLeftFilter hξ hσ hpt ht hwt
  let s : ℝ := if ξ < 0 then -1 / (2 * ξ) else 1
  have hs_pos : 0 < s := by
    dsimp [s]; split_ifs with h
    · exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
    · exact zero_lt_one
  have hws : 0 < 1 + ξ * s := by
    dsimp [s]; split_ifs with h
    · have : ξ * (-1 / (2 * ξ)) = -1 / 2 := by field_simp [h.ne]
      linarith
    · nlinarith [not_lt.mp h]
  let z_star : ℝ := t + (1 + ξ * t) * s
  have hw_full : 0 < 1 + ξ * z_star :=
    (show 1 + ξ * z_star = (1 + ξ * t) * (1 + ξ * s) by dsimp [z_star]; ring) ▸ mul_pos hwt hws
  let zn : ℝ → ℝ := fun u ↦ t + (σ (u + σ u * t) / σ u) * s
  have hzn_nn (u : ℝ) : 0 ≤ zn u := add_nonneg ht (mul_nonneg (div_pos (hσ _) (hσ _)).le hs_pos.le)
  have hemp : Tendsto (fun u ↦ survivalFun μ (u + σ u * zn u) / survivalFun μ u) L
      (𝓝 ((1 + ξ * z_star) ^ (-1 / ξ))) := by
    have hp := ((hpt s hs_pos.le).comp hstep).mul (hpt t ht)
    rw [one_sub_cdf_generalizedParetoMeasure_eq_rpow hξ hs_pos.le hws,
      one_sub_cdf_generalizedParetoMeasure_eq_rpow hξ ht hwt,
      ← Real.mul_rpow hws.le hwt.le,
      show (1 + ξ * s) * (1 + ξ * t) = 1 + ξ * z_star by dsimp [z_star]; ring] at hp
    refine hp.congr' ((hstep.eventually (eventually_cdf_lt_one_rightEndpointLeftFilter μ)).mono
      fun u hlt1 ↦ ?_)
    dsimp only [Function.comp_apply, zn]
    rw [show u + σ u * (t + σ (u + σ u * t) / σ u * s) =
      u + σ u * t + σ (u + σ u * t) * s by field_simp [(hσ u).ne']; ring]
    field_simp [(survivalFun_pos_iff_cdf_lt_one.mpr hlt1).ne']
  have hgpd : Tendsto (fun u ↦ 1 - cdf (generalizedParetoMeasure 1 ξ) (zn u)) L
      (𝓝 ((1 + ξ * z_star) ^ (-1 / ξ))) := by
    have hd : Tendsto (fun u ↦ (1 - cdf (generalizedParetoMeasure 1 ξ) (zn u)) -
        survivalFun μ (u + σ u * zn u) / survivalFun μ u) L (𝓝 0) :=
      Metric.tendsto_nhds.mpr fun ε hε ↦ (hunif ε hε).mono fun u hu ↦ by
        rw [Real.dist_eq, sub_zero, abs_sub_comm]; exact hu (zn u) (hzn_nn u)
    simpa using hd.add hemp
  have hdom : ∀ᶠ u in L, 0 < 1 + ξ * zn u := by
    filter_upwards [hgpd.eventually (Ioi_mem_nhds (rpow_pos_of_pos hw_full _))] with u hgt
    simpa using (cdf_generalizedParetoMeasure_lt_one_iff zero_lt_one (hzn_nn u)).mp (by linarith)
  have hlin : Tendsto (fun u ↦ 1 + ξ * zn u) L (𝓝 (1 + ξ * z_star)) := by
    have hpow := (Real.continuousAt_rpow_const _ (-ξ)
      (Or.inl (rpow_pos_of_pos hw_full _).ne')).tendsto.comp hgpd
    rw [← Real.rpow_mul hw_full.le, show (-1 / ξ) * -ξ = 1 by field_simp [hξ],
      Real.rpow_one] at hpow
    refine hpow.congr' (hdom.mono fun u hd ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [one_sub_cdf_generalizedParetoMeasure_eq_rpow hξ (hzn_nn u) hd, ← Real.rpow_mul hd.le,
      show (-1 / ξ) * -ξ = 1 by field_simp [hξ], Real.rpow_one]
  have hzn_lim : Tendsto zn L (𝓝 z_star) := by simpa [hξ] using (hlin.sub_const 1).div_const ξ
  have hrat := (hzn_lim.sub_const t).div_const s
  rw [show (z_star - t) / s = 1 + ξ * t by dsimp [z_star]; field_simp [hs_pos.ne']; ring] at hrat
  exact hrat.congr fun u ↦ by dsimp only [zn]; field_simp [hs_pos.ne']; ring

/-- Quantile tail-balance criterion: if `w n = μ.quantile (1 - (n : ℝ)⁻¹)` eventually with
`0 < survivalFun μ (w n)` and left-approximating sequences `g n < μ.quantile (1 - (n : ℝ)⁻¹)` keep
`survivalFun μ (g n) / survivalFun μ (w n)` arbitrarily close to `1`, then
`(n : ℝ) * survivalFun μ (w n) → 1`. -/
theorem tendsto_mul_survivalFun_of_quantile_bounds {μ : Measure ℝ} {w : ℕ → ℝ}
    (hw_pos : ∀ᶠ n in atTop, 0 < survivalFun μ (w n))
    (hw_eq : ∀ᶠ n : ℕ in atTop, w n = μ.quantile (1 - (n : ℝ)⁻¹))
    (hstep : ∀ c : ℝ, 0 < c → c < 1 → ∃ g : ℕ → ℝ,
      (∀ᶠ n in atTop, g n < μ.quantile (1 - (n : ℝ)⁻¹)) ∧
      ∀ᶠ n in atTop, survivalFun μ (g n) / survivalFun μ (w n) < c⁻¹) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (w n)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
  · rcases le_or_gt c 0 with hc0 | hc_pos
    · filter_upwards [eventually_gt_atTop 0, hw_pos] with n hn0 hpos
      exact hc0.trans_lt (mul_pos (Nat.cast_pos.mpr hn0) hpos)
    · obtain ⟨g, hg_lt, hg_rat⟩ := hstep c hc_pos hc
      filter_upwards [eventually_ge_atTop (2 : ℕ), hw_pos, hg_lt, hg_rat] with n hn2 hpos hltq hrat
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hp_mem : 1 - (n : ℝ)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < n)],
         by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < n)]⟩
      have hS_gt : (n : ℝ)⁻¹ < survivalFun μ (g n) := by
        rw [survivalFun_def]; linarith [(Measure.lt_quantile_iff μ hp_mem.1 hp_mem.2).mp hltq]
      have heq : (n : ℝ)⁻¹ / survivalFun μ (w n) = ((n : ℝ) * survivalFun μ (w n))⁻¹ := by
        rw [div_eq_mul_inv, mul_inv]
      exact (inv_lt_inv₀ (mul_pos (by linarith) hpos) hc_pos).mp
        ((heq ▸ (div_lt_div_iff_of_pos_right hpos).mpr hS_gt).trans hrat)
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hw_eq] with n hn2 hweq
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hS_le : survivalFun μ (w n) ≤ (n : ℝ)⁻¹ := by
      rw [hweq, survivalFun_def]
      linarith [Measure.le_cdf_quantile μ
        (by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < n)] : 1 - (n : ℝ)⁻¹ < 1)]
    exact ((mul_le_mul_of_nonneg_left hS_le (by linarith)).trans_eq
      (mul_inv_cancel₀ (by linarith))).trans_lt hd

end ProbabilityTheory
