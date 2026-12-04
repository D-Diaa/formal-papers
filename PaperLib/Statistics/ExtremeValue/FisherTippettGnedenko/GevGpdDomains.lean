module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.CDF
public import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Basic
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.Gumbel.Basic

/-!
# Generalized Extreme Value and Pareto Distributions, Max-Stability, and Max-Domains of Attraction

This module develops the unified analytic theory linking the standard Generalized Extreme Value
(GEV) cumulative distribution function `gevCdf` and the Pickands–Balkema–de Haan Generalized
Pareto (GPD) survival function `gpdSurvival`, built directly on TauCeti's canonical probability
measures `TauCeti.Probability.generalizedExtremeValueMeasure` and
`TauCeti.Probability.generalizedParetoMeasure`.

## Main Definitions

* `Statistics.DecisionDesignEvt.gevCdf`: standard GEV cumulative distribution function $G_\gamma(x)$
  with location $0$, scale $1$, and shape $\gamma \in \mathbb{R}$.
* `Statistics.DecisionDesignEvt.gpdSurvival`: GPD survival function
  $\bar{H}_{\gamma,\sigma}(y) = 1 - H_{\gamma,\sigma}(y)$.
* `Statistics.DecisionDesignEvt.gevScale`, `Statistics.DecisionDesignEvt.gevLoc`,
  `Statistics.DecisionDesignEvt.gevScaleReal`, `Statistics.DecisionDesignEvt.gevLocReal`:
  discrete and continuous affine max-stability normalizations for $G_\gamma$.
* `Statistics.DecisionDesignEvt.excessSurvival`: conditional threshold-excess survival function
  $\bar{F}_u(y) = (1 - F(u + y)) / (1 - F(u))$.
* `Statistics.DecisionDesignEvt.InMaxDomainOfAttraction`: membership $F \in D(G_\gamma)$ in the
  max-domain of attraction of $G_\gamma$.
* `Statistics.DecisionDesignEvt.IsTailEquivalent`: asymptotic tail equivalence along a filter.

## Main Results

* Closed-form evaluations, bounds, monotonicity, global continuity, boundary limits, and
  continuity in the shape parameter $\gamma \to 0$ for both `gevCdf` and `gpdSurvival`.
* `Statistics.DecisionDesignEvt.gevCdf_eq_exp_neg_gpdSurvival`: exact link
  $G_\gamma(y) = \exp(-\bar{H}_{\gamma,1}(y))$ for $y \ge 0$.
* `Statistics.DecisionDesignEvt.gevCdf_rpow_maxStable` and
  `Statistics.DecisionDesignEvt.gevCdf_maxStable`: continuous and discrete exact max-stability.
* `Statistics.DecisionDesignEvt.gpdSurvival_thresholdStable`: exact threshold-excess stability.
* `Statistics.DecisionDesignEvt.tendsto_pow_exp_neg_iff_mul_one_sub` and
  `Statistics.DecisionDesignEvt.tendsto_pow_zero_iff_mul_one_sub_atTop`: Poisson-exponential
  tail-limit equivalences.
* `Statistics.DecisionDesignEvt.gev_maxStability_gpd_threshold_equiv`: exact equivalence between
  GEV max-attraction on $[0, \infty)$ and GPD peaks-over-threshold convergence.
* `Statistics.DecisionDesignEvt.inMaxDomainOfAttraction_iff_of_tailEquivalent`: tail-equivalence
  invariance of $D(G_\gamma)$.
* Concrete non-vacuity and sharpness witnesses covering Gumbel ($\gamma = 0$), Fréchet
  ($\gamma > 0$), reverse Weibull ($\gamma < 0$), and degenerate distributions.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped Topology

namespace Statistics.DecisionDesignEvt

/-! ### Private analytic helpers -/

private lemma tendsto_log_one_add_mul_div_zero (c : ℝ) :
    Tendsto (fun γ : ℝ => Real.log (1 + γ * c) / γ) (𝓝[≠] 0) (𝓝 c) := by
  have hderiv : HasDerivAt (fun γ : ℝ => Real.log (1 + γ * c)) c 0 := by
    have hlin : HasDerivAt (fun γ : ℝ => 1 + γ * c) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
    simpa [div_one] using hlin.log (by norm_num : (1 : ℝ) + 0 * c ≠ 0)
  refine hderiv.tendsto_slope_zero.congr' (Eventually.of_forall fun γ => ?_)
  simp [smul_eq_mul, div_eq_inv_mul]

private lemma tendsto_one_add_mul_rpow_neg_inv_zero (c : ℝ) :
    Tendsto (fun γ : ℝ => (1 + γ * c) ^ (-1 / γ)) (𝓝[≠] 0) (𝓝 (Real.exp (-c))) := by
  have hpos : ∀ᶠ γ : ℝ in 𝓝[≠] 0, 0 < 1 + γ * c := by
    have hcont : ContinuousAt (fun γ : ℝ => 1 + γ * c) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hcont.eventually (Ioi_mem_nhds (by norm_num)))
  have hexp : Tendsto (fun γ : ℝ => Real.exp (-(Real.log (1 + γ * c) / γ)))
      (𝓝[≠] 0) (𝓝 (Real.exp (-c))) :=
    (Real.continuous_exp.tendsto (-c)).comp (tendsto_log_one_add_mul_div_zero c).neg
  refine hexp.congr' ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with γ hγpos hγne
  rw [Real.rpow_def_of_pos hγpos]
  congr 1
  field_simp [hγne]

private lemma tendsto_nhds_of_tendsto_nhdsWithin_ne {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto f (𝓝[≠] a) (𝓝 (f a))) : Tendsto f (𝓝 a) (𝓝 (f a)) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at h
  obtain ⟨δ, hδ, hδ'⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  by_cases hxa : x = a
  · subst hxa; simpa using hε
  · exact hδ' hxa hx

private lemma continuousAt_of_tendsto_Iio_Ioi {f : ℝ → ℝ} {a : ℝ}
    (hleft : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hright : Tendsto f (𝓝[>] a) (𝓝 (f a))) :
    ContinuousAt f a := by
  rw [ContinuousAt, Metric.tendsto_nhds_nhds]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at hleft hright
  obtain ⟨δ₁, hδ₁, h₁⟩ := hleft ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hright ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => ?_⟩
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · exact h₁ hlt (lt_of_lt_of_le hx (min_le_left _ _))
  · simpa using hε
  · exact h₂ hgt (lt_of_lt_of_le hx (min_le_right _ _))

private lemma log_le_neg_one_sub {p : ℝ} (hp : 0 < p) : Real.log p ≤ -(1 - p) := by
  linarith [Real.log_le_sub_one_of_pos hp]

private lemma neg_one_sub_div_le_log {p : ℝ} (hp : 0 < p) : -(1 - p) / p ≤ Real.log p := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have h1 : p⁻¹ - 1 = (1 - p) / p := by field_simp [hp.ne']
  rw [h1] at h
  rw [neg_div]
  linarith

/-! ### Section 1: Unified Generalized Extreme Value CDF `gevCdf` -/

/-- The standard Generalized Extreme Value (GEV) cumulative distribution function with location
`0`, scale `1`, and shape parameter `γ`. -/
noncomputable def gevCdf (γ x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (TauCeti.Probability.generalizedExtremeValueMeasure 0 1 γ) x

/-- Definitional unfolding lemma for `gevCdf`. -/
theorem gevCdf_def (γ x : ℝ) :
    gevCdf γ x =
      ProbabilityTheory.cdf (TauCeti.Probability.generalizedExtremeValueMeasure 0 1 γ) x := by
  rfl

/-- At shape `γ = 0`, `gevCdf` reduces to the standard Gumbel CDF `exp (-exp (-x))`. -/
@[simp]
theorem gevCdf_zero (x : ℝ) : gevCdf 0 x = Real.exp (-Real.exp (-x)) := by
  simpa [gevCdf] using
    TauCeti.Probability.cdf_generalizedExtremeValueMeasure_zero zero_lt_one 0 x

/-- Closed-form expression for `gevCdf` when `γ ≠ 0` (Fréchet for `γ > 0`, reverse Weibull for
`γ < 0`). -/
theorem gevCdf_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    gevCdf γ x =
      if 0 < 1 + γ * x then Real.exp (-((1 + γ * x) ^ (-1 / γ)))
      else if 0 < γ then 0 else 1 := by
  simpa [gevCdf] using
    TauCeti.Probability.cdf_generalizedExtremeValueMeasure_eq zero_lt_one hγ 0 x

/-- On the open support `1 + γ * x > 0` with `γ ≠ 0`, `gevCdf γ x = exp (-(1 + γ * x)^(-1/γ))`. -/
theorem gevCdf_of_pos_support {γ x : ℝ} (hγ : γ ≠ 0) (hx : 0 < 1 + γ * x) :
    gevCdf γ x = Real.exp (-((1 + γ * x) ^ (-1 / γ))) := by
  rw [gevCdf_of_ne_zero hγ]
  simp [hx]

/-- For `γ > 0` and `1 + γ * x ≤ 0`, `gevCdf γ x = 0`. -/
theorem gevCdf_eq_zero_of_pos_shape {γ x : ℝ} (hγ : 0 < γ) (hx : 1 + γ * x ≤ 0) :
    gevCdf γ x = 0 := by
  rw [gevCdf_of_ne_zero hγ.ne']
  simp [not_lt.mpr hx, hγ]

/-- For `γ < 0` and `1 + γ * x ≤ 0`, `gevCdf γ x = 1`. -/
theorem gevCdf_eq_one_of_neg_shape {γ x : ℝ} (hγ : γ < 0) (hx : 1 + γ * x ≤ 0) :
    gevCdf γ x = 1 := by
  rw [gevCdf_of_ne_zero hγ.ne]
  simp [not_lt.mpr hx, not_lt.mpr hγ.le]

/-- For every shape parameter `γ`, `gevCdf γ 0 = exp (-1)`. -/
@[simp]
theorem gevCdf_at_zero (γ : ℝ) : gevCdf γ 0 = Real.exp (-1) := by
  by_cases hγ : γ = 0
  · subst hγ; simp
  · rw [gevCdf_of_pos_support hγ (by norm_num)]; simp

/-- `gevCdf` is non-negative everywhere. -/
theorem gevCdf_nonneg (γ x : ℝ) : 0 ≤ gevCdf γ x :=
  ProbabilityTheory.cdf_nonneg _ x

/-- `gevCdf` is bounded above by `1` everywhere. -/
theorem gevCdf_le_one (γ x : ℝ) : gevCdf γ x ≤ 1 :=
  ProbabilityTheory.cdf_le_one _ x

/-- `gevCdf γ x > 0` holds if and only if `0 < γ` implies `0 < 1 + γ * x`. -/
theorem gevCdf_pos_iff (γ x : ℝ) : 0 < gevCdf γ x ↔ (0 < γ → 0 < 1 + γ * x) := by
  by_cases hγ : γ = 0
  · subst hγ; simp [Real.exp_pos]
  · rw [gevCdf_of_ne_zero hγ]
    split_ifs with hx hγpos
    · exact ⟨fun _ _ => hx, fun _ => Real.exp_pos _⟩
    · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd (h hγpos) hx⟩
    · exact ⟨fun _ h => absurd h hγpos, fun _ => zero_lt_one⟩

/-- `gevCdf γ x < 1` holds if and only if `γ < 0` implies `0 < 1 + γ * x`. -/
theorem gevCdf_lt_one_iff (γ x : ℝ) : gevCdf γ x < 1 ↔ (γ < 0 → 0 < 1 + γ * x) := by
  by_cases hγ : γ = 0
  · subst hγ; simp [Real.exp_lt_one_iff, Real.exp_pos]
  · rw [gevCdf_of_ne_zero hγ]
    split_ifs with hx hγpos
    · have hpow : 0 < (1 + γ * x) ^ (-1 / γ) := Real.rpow_pos_of_pos hx _
      exact ⟨fun _ _ => hx, fun _ => Real.exp_lt_one_iff.mpr (by linarith)⟩
    · exact ⟨fun _ h => by linarith, fun _ => zero_lt_one⟩
    · have hγneg : γ < 0 := lt_of_le_of_ne (not_lt.mp hγpos) hγ
      exact ⟨fun h => absurd h (lt_irrefl 1), fun h => absurd (h hγneg) hx⟩

/-- `gevCdf γ x ∈ (0, 1)` if and only if `0 < 1 + γ * x`. -/
theorem gevCdf_mem_Ioo_iff (γ x : ℝ) : gevCdf γ x ∈ Ioo 0 1 ↔ 0 < 1 + γ * x := by
  simp only [mem_Ioo, gevCdf_pos_iff, gevCdf_lt_one_iff]
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · exact ⟨fun h => h.2 hγ, fun hx => ⟨fun h => by linarith, fun _ => hx⟩⟩
  · simp
  · exact ⟨fun h => h.1 hγ, fun hx => ⟨fun _ => hx, fun h => by linarith⟩⟩

/-- `gevCdf γ` is monotone increasing on `ℝ`. -/
theorem monotone_gevCdf (γ : ℝ) : Monotone (gevCdf γ) :=
  ProbabilityTheory.monotone_cdf _

/-- `gevCdf γ` is strictly increasing on its open support `{x | 0 < 1 + γ * x}`. -/
theorem strictMonoOn_gevCdf (γ : ℝ) : StrictMonoOn (gevCdf γ) {x | 0 < 1 + γ * x} := by
  intro x hx y hy hxy
  have h := TauCeti.Probability.strictMonoOn_cdf_generalizedExtremeValueMeasure zero_lt_one 0 γ
  have hx' : x ∈ {z | 0 ≤ 1 + γ * ((z - 0) / 1)} := by simpa using le_of_lt hx
  have hy' : y ∈ {z | 0 ≤ 1 + γ * ((z - 0) / 1)} := by simpa using le_of_lt hy
  exact h hx' hy' hxy

private lemma continuousAt_gevCdf_pos_support {γ x₀ : ℝ} (hγ : γ ≠ 0) (hx : 0 < 1 + γ * x₀) :
    ContinuousAt (gevCdf γ) x₀ := by
  have h1 : ContinuousAt (fun x : ℝ => 1 + γ * x) x₀ := by fun_prop
  have h2 : ContinuousAt (fun x : ℝ => (1 + γ * x) ^ (-1 / γ)) x₀ :=
    h1.rpow continuousAt_const (Or.inl hx.ne')
  have hcont : ContinuousAt (fun x : ℝ => Real.exp (-((1 + γ * x) ^ (-1 / γ)))) x₀ :=
    Real.continuous_exp.continuousAt.comp h2.neg
  refine hcont.congr ?_
  filter_upwards [h1.eventually (Ioi_mem_nhds hx)] with x hpos
  exact (gevCdf_of_pos_support hγ hpos).symm

private lemma continuous_gevCdf_of_pos {γ : ℝ} (hγ : 0 < γ) : Continuous (gevCdf γ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy (1 + γ * x₀) 0 with hx | hx | hx
  · have hcont : ContinuousAt (fun x : ℝ => 1 + γ * x) x₀ := by fun_prop
    rw [ContinuousAt, gevCdf_eq_zero_of_pos_shape hγ hx.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcont.eventually (Iio_mem_nhds hx)] with x hlt
    exact (gevCdf_eq_zero_of_pos_shape hγ hlt.le).symm
  · refine continuousAt_of_tendsto_Iio_Ioi ?_ ?_
    · rw [gevCdf_eq_zero_of_pos_shape hγ hx.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hlt : x < x₀)
      exact (gevCdf_eq_zero_of_pos_shape hγ (by nlinarith)).symm
    · rw [gevCdf_eq_zero_of_pos_shape hγ hx.le]
      have hlin : Tendsto (fun x : ℝ => 1 + γ * x) (𝓝[>] x₀) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hcont : ContinuousAt (fun x : ℝ => 1 + γ * x) x₀ := by fun_prop
          simpa [hx] using hcont.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x (hgt : x₀ < x)
          change (0 : ℝ) < 1 + γ * x; nlinarith
      have hrpow : Tendsto (fun y : ℝ => y ^ (-1 / γ)) (𝓝[>] 0) atTop := by
        have h := (tendsto_rpow_atTop (div_pos one_pos hγ)).comp tendsto_inv_nhdsGT_zero
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        simp only [Function.comp_apply, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_div]
      have hexp : Tendsto (fun x : ℝ => Real.exp (-((1 + γ * x) ^ (-1 / γ))))
          (𝓝[>] x₀) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hrpow.comp hlin))
      refine hexp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hgt : x₀ < x)
      exact (gevCdf_of_pos_support hγ.ne' (by nlinarith)).symm
  · exact continuousAt_gevCdf_pos_support hγ.ne' hx

private lemma continuous_gevCdf_of_neg {γ : ℝ} (hγ : γ < 0) : Continuous (gevCdf γ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy (1 + γ * x₀) 0 with hx | hx | hx
  · have hcont : ContinuousAt (fun x : ℝ => 1 + γ * x) x₀ := by fun_prop
    rw [ContinuousAt, gevCdf_eq_one_of_neg_shape hγ hx.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcont.eventually (Iio_mem_nhds hx)] with x hlt
    exact (gevCdf_eq_one_of_neg_shape hγ hlt.le).symm
  · refine continuousAt_of_tendsto_Iio_Ioi ?_ ?_
    · rw [gevCdf_eq_one_of_neg_shape hγ hx.le]
      have hlin : Tendsto (fun x : ℝ => 1 + γ * x) (𝓝[<] x₀) (𝓝 0) := by
        have hcont : ContinuousAt (fun x : ℝ => 1 + γ * x) x₀ := by fun_prop
        simpa [hx] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hpos_exp : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
      have hrpow : Tendsto (fun x : ℝ => (1 + γ * x) ^ (-1 / γ)) (𝓝[<] x₀) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const hpos_exp.le).tendsto 0
        rw [Real.zero_rpow hpos_exp.ne'] at hc
        exact hc.comp hlin
      have hneg : Tendsto (fun x : ℝ => -((1 + γ * x) ^ (-1 / γ))) (𝓝[<] x₀) (𝓝 0) := by
        simpa using hrpow.neg
      have hexp : Tendsto (fun x : ℝ => Real.exp (-((1 + γ * x) ^ (-1 / γ))))
          (𝓝[<] x₀) (𝓝 1) := by
        have h := (Real.continuous_exp.tendsto 0).comp hneg
        rwa [Real.exp_zero] at h
      refine hexp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hlt : x < x₀)
      exact (gevCdf_of_pos_support hγ.ne (by nlinarith)).symm
    · rw [gevCdf_eq_one_of_neg_shape hγ hx.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hgt : x₀ < x)
      exact (gevCdf_eq_one_of_neg_shape hγ (by nlinarith)).symm
  · exact continuousAt_gevCdf_pos_support hγ.ne hx

/-- For every shape parameter `γ`, `gevCdf γ` is globally continuous on `ℝ`. -/
theorem continuous_gevCdf (γ : ℝ) : Continuous (gevCdf γ) := by
  rcases lt_trichotomy γ 0 with hγ | rfl | hγ
  · exact continuous_gevCdf_of_neg hγ
  · have heq : gevCdf 0 = fun x => Real.exp (-Real.exp (-x)) := funext gevCdf_zero
    rw [heq]; fun_prop
  · exact continuous_gevCdf_of_pos hγ

/-- Lower tail limit of `gevCdf`: `G_γ(x) → 0` as `x → -∞`. -/
theorem tendsto_gevCdf_atBot (γ : ℝ) : Tendsto (gevCdf γ) atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot _

/-- Upper tail limit of `gevCdf`: `G_γ(x) → 1` as `x → +∞`. -/
theorem tendsto_gevCdf_atTop (γ : ℝ) : Tendsto (gevCdf γ) atTop (𝓝 1) :=
  ProbabilityTheory.tendsto_cdf_atTop _

/-- Continuity of the GEV CDF in the shape parameter as `γ → 0` (convergence to Gumbel). -/
theorem tendsto_gevCdf_shape_zero (x : ℝ) :
    Tendsto (fun γ : ℝ => gevCdf γ x) (𝓝 0) (𝓝 (gevCdf 0 x)) := by
  refine tendsto_nhds_of_tendsto_nhdsWithin_ne ?_
  have hpos : ∀ᶠ γ : ℝ in 𝓝[≠] 0, 0 < 1 + γ * x := by
    have hcont : ContinuousAt (fun γ : ℝ => 1 + γ * x) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hcont.eventually (Ioi_mem_nhds (by norm_num)))
  have hmain : Tendsto (fun γ : ℝ => Real.exp (-((1 + γ * x) ^ (-1 / γ))))
      (𝓝[≠] 0) (𝓝 (Real.exp (-Real.exp (-x)))) :=
    (Real.continuous_exp.tendsto (-Real.exp (-x))).comp
      (tendsto_one_add_mul_rpow_neg_inv_zero x).neg
  rw [gevCdf_zero]
  refine hmain.congr' ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with γ hγpos hγne
  exact (gevCdf_of_pos_support hγne hγpos).symm

/-! ### Section 2: Pickands–Balkema–de Haan Generalized Pareto Survival Function `gpdSurvival` -/

/-- The Generalized Pareto survival function `1 - H_{γ,σ}(y)` with shape `γ` and scale `σ`. -/
noncomputable def gpdSurvival (γ σ y : ℝ) : ℝ :=
  1 - ProbabilityTheory.cdf (TauCeti.Probability.generalizedParetoMeasure σ γ) y

/-- Definitional unfolding lemma for `gpdSurvival`. -/
theorem gpdSurvival_def (γ σ y : ℝ) :
    gpdSurvival γ σ y =
      1 - ProbabilityTheory.cdf (TauCeti.Probability.generalizedParetoMeasure σ γ) y := by
  rfl

/-- Unified closed-form expression for `gpdSurvival` when `0 < σ`. -/
theorem gpdSurvival_eq {σ : ℝ} (hσ : 0 < σ) (γ y : ℝ) :
    gpdSurvival γ σ y =
      if y ≤ 0 then 1
      else if γ = 0 then Real.exp (-y / σ)
      else if 0 < 1 + γ * y / σ then (1 + γ * y / σ) ^ (-1 / γ)
      else 0 := by
  rw [gpdSurvival, TauCeti.Probability.cdf_generalizedParetoMeasure_eq hσ γ y]
  split_ifs <;> ring

/-- For `y ≤ 0` and `0 < σ`, `gpdSurvival γ σ y = 1`. -/
theorem gpdSurvival_of_nonpos {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) {y : ℝ} (hy : y ≤ 0) :
    gpdSurvival γ σ y = 1 := by
  rw [gpdSurvival, TauCeti.Probability.cdf_generalizedParetoMeasure_of_nonpos hσ γ hy, sub_zero]

/-- For `0 < σ`, `gpdSurvival γ σ 0 = 1`. -/
theorem gpdSurvival_at_zero {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) : gpdSurvival γ σ 0 = 1 :=
  gpdSurvival_of_nonpos hσ γ le_rfl

/-- At shape `γ = 0`, `gpdSurvival 0 σ y = exp (-y / σ)` for `0 ≤ y` and `0 < σ`. -/
theorem gpdSurvival_zero_shape {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    gpdSurvival 0 σ y = Real.exp (-y / σ) := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp [gpdSurvival_at_zero hσ]
  · rw [gpdSurvival_eq hσ]; simp [not_le.mpr hpos]

/-- For `0 < σ`, `γ ≠ 0`, `0 ≤ y`, and `0 < 1 + γ * y / σ`,
`gpdSurvival γ σ y = (1 + γ * y / σ)^(-1/γ)`. -/
theorem gpdSurvival_of_ne_zero {γ σ y : ℝ} (hσ : 0 < σ) (hγ : γ ≠ 0) (hy : 0 ≤ y)
    (hw : 0 < 1 + γ * y / σ) :
    gpdSurvival γ σ y = (1 + γ * y / σ) ^ (-1 / γ) := by
  rw [gpdSurvival, TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hσ hγ hy hw]
  ring

/-- For `0 < σ`, `γ < 0`, and `-σ / γ ≤ y`, `gpdSurvival γ σ y = 0`. -/
theorem gpdSurvival_eq_zero_of_neg {γ σ y : ℝ} (hσ : 0 < σ) (hγ : γ < 0) (hy : -σ / γ ≤ y) :
    gpdSurvival γ σ y = 0 := by
  rw [gpdSurvival, TauCeti.Probability.cdf_generalizedParetoMeasure_eq_one_of_neg_div_le hσ hγ hy,
    sub_self]

/-- `gpdSurvival` is non-negative everywhere. -/
theorem gpdSurvival_nonneg (γ σ y : ℝ) : 0 ≤ gpdSurvival γ σ y :=
  sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ y)

/-- `gpdSurvival` is bounded above by `1` everywhere. -/
theorem gpdSurvival_le_one (γ σ y : ℝ) : gpdSurvival γ σ y ≤ 1 :=
  sub_le_self 1 (ProbabilityTheory.cdf_nonneg _ y)

/-- For `0 < σ` and `0 ≤ y`, `0 < gpdSurvival γ σ y ↔ 0 < σ + γ * y`. -/
theorem gpdSurvival_pos_iff {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) (γ : ℝ) :
    0 < gpdSurvival γ σ y ↔ 0 < σ + γ * y := by
  rw [gpdSurvival, sub_pos]
  exact TauCeti.Probability.cdf_generalizedParetoMeasure_lt_one_iff hσ hy

/-- `gpdSurvival γ σ` is antitone (non-increasing) in `y`. -/
theorem antitone_gpdSurvival (γ σ : ℝ) : Antitone (gpdSurvival γ σ) :=
  fun _ _ h => sub_le_sub_left (ProbabilityTheory.monotone_cdf _ h) 1

/-- For `0 < σ`, `gpdSurvival γ σ` is continuous in `y`. -/
theorem continuous_gpdSurvival {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) : Continuous (gpdSurvival γ σ) :=
  continuous_const.sub (TauCeti.Probability.continuous_cdf_generalizedParetoMeasure hσ γ)

/-- Continuity of the GPD survival function in the shape parameter as `γ → 0`
(convergence to the exponential survival function). -/
theorem tendsto_gpdSurvival_shape_zero {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    Tendsto (fun γ : ℝ => gpdSurvival γ σ y) (𝓝 0) (𝓝 (gpdSurvival 0 σ y)) := by
  by_cases hy : y ≤ 0
  · rw [gpdSurvival_of_nonpos hσ 0 hy]
    have heq : (fun γ : ℝ => gpdSurvival γ σ y) = fun _ => 1 :=
      funext fun γ => gpdSurvival_of_nonpos hσ γ hy
    rw [heq]
    exact tendsto_const_nhds
  · have hypos : 0 < y := not_le.mp hy
    refine tendsto_nhds_of_tendsto_nhdsWithin_ne ?_
    have hpos : ∀ᶠ γ : ℝ in 𝓝[≠] 0, 0 < 1 + γ * (y / σ) := by
      have hcont : ContinuousAt (fun γ : ℝ => 1 + γ * (y / σ)) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hcont.eventually (Ioi_mem_nhds (by norm_num)))
    have hmain := tendsto_one_add_mul_rpow_neg_inv_zero (y / σ)
    rw [gpdSurvival_zero_shape hσ hypos.le, neg_div]
    refine hmain.congr' ?_
    filter_upwards [hpos, self_mem_nhdsWithin] with γ hγpos hγne
    have hγpos' : 0 < 1 + γ * y / σ := by simpa [mul_div_assoc] using hγpos
    rw [gpdSurvival_of_ne_zero hσ hγne hypos.le hγpos', mul_div_assoc]

/-- Exact link between the standard GEV CDF and unit-scale GPD survival function on `[0, ∞)`:
`G_γ(y) = exp (-H̄_{γ,1}(y))` for all `γ ∈ ℝ` and `y ≥ 0`. -/
theorem gevCdf_eq_exp_neg_gpdSurvival (γ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    gevCdf γ y = Real.exp (-gpdSurvival γ 1 y) := by
  by_cases hγ : γ = 0
  · subst hγ
    rw [gevCdf_zero, gpdSurvival_zero_shape zero_lt_one hy, div_one]
  · by_cases hw : 0 < 1 + γ * y
    · rw [gevCdf_of_pos_support hγ hw,
        gpdSurvival_of_ne_zero zero_lt_one hγ hy (by simpa using hw), div_one]
    · have hwle : 1 + γ * y ≤ 0 := not_lt.mp hw
      have hγneg : γ < 0 := by
        rcases lt_or_gt_of_ne hγ with h | h
        · exact h
        · nlinarith
      have hy_ge : -1 / γ ≤ y := by rw [div_le_iff_of_neg hγneg]; linarith
      rw [gevCdf_eq_one_of_neg_shape hγneg hwle,
        gpdSurvival_eq_zero_of_neg zero_lt_one hγneg hy_ge, neg_zero, Real.exp_zero]

/-! ### Section 3: Exact Max-Stability of GEV -/

/-- Discrete max-stability scale normalization `a_n = n^γ` for the standard GEV distribution. -/
noncomputable def gevScale (γ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ γ

/-- Discrete max-stability location normalization `b_n` for the standard GEV distribution:
`log n` for `γ = 0`, and `(n^γ - 1) / γ` for `γ ≠ 0`. -/
noncomputable def gevLoc (γ : ℝ) (n : ℕ) : ℝ :=
  if γ = 0 then Real.log n else ((n : ℝ) ^ γ - 1) / γ

/-- Continuous max-stability scale normalization `a(t) = t^γ` for `t > 0`. -/
noncomputable def gevScaleReal (γ t : ℝ) : ℝ :=
  t ^ γ

/-- Continuous max-stability location normalization `b(t)` for `t > 0`:
`log t` for `γ = 0`, and `(t^γ - 1) / γ` for `γ ≠ 0`. -/
noncomputable def gevLocReal (γ t : ℝ) : ℝ :=
  if γ = 0 then Real.log t else (t ^ γ - 1) / γ

/-- Definitional unfolding lemma for `gevScale`. -/
theorem gevScale_def (γ : ℝ) (n : ℕ) : gevScale γ n = (n : ℝ) ^ γ := by rfl

/-- Definitional unfolding lemma for `gevLoc`. -/
theorem gevLoc_def (γ : ℝ) (n : ℕ) :
    gevLoc γ n = if γ = 0 then Real.log n else ((n : ℝ) ^ γ - 1) / γ := by rfl

/-- Definitional unfolding lemma for `gevScaleReal`. -/
theorem gevScaleReal_def (γ t : ℝ) : gevScaleReal γ t = t ^ γ := by rfl

/-- Definitional unfolding lemma for `gevLocReal`. -/
theorem gevLocReal_def (γ t : ℝ) :
    gevLocReal γ t = if γ = 0 then Real.log t else (t ^ γ - 1) / γ := by rfl

/-- `gevScale γ n` agrees with `gevScaleReal γ (n : ℝ)`. -/
theorem gevScale_eq_gevScaleReal (γ : ℝ) (n : ℕ) : gevScale γ n = gevScaleReal γ (n : ℝ) := by rfl

/-- `gevLoc γ n` agrees with `gevLocReal γ (n : ℝ)`. -/
theorem gevLoc_eq_gevLocReal (γ : ℝ) (n : ℕ) : gevLoc γ n = gevLocReal γ (n : ℝ) := by rfl

/-- `gevScaleReal γ t` is strictly positive for `0 < t`. -/
theorem gevScaleReal_pos (γ : ℝ) {t : ℝ} (ht : 0 < t) : 0 < gevScaleReal γ t :=
  Real.rpow_pos_of_pos ht γ

/-- `gevScale γ n` is strictly positive for `0 < n`. -/
theorem gevScale_pos (γ : ℝ) {n : ℕ} (hn : 0 < n) : 0 < gevScale γ n :=
  gevScaleReal_pos γ (Nat.cast_pos.mpr hn)

/-- At `γ = 0`, `gevScaleReal 0 t = 1`. -/
@[simp]
theorem gevScaleReal_zero (t : ℝ) : gevScaleReal 0 t = 1 :=
  Real.rpow_zero t

/-- At `γ = 0`, `gevLocReal 0 t = Real.log t`. -/
@[simp]
theorem gevLocReal_zero (t : ℝ) : gevLocReal 0 t = Real.log t := by
  simp [gevLocReal_def]

/-- For `γ ≠ 0`, `gevLocReal γ t = (t^γ - 1) / γ`. -/
theorem gevLocReal_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    gevLocReal γ t = (t ^ γ - 1) / γ := by
  simp [gevLocReal_def, hγ]

private lemma one_add_mul_gevAffine (γ t x : ℝ) :
    1 + γ * (gevScaleReal γ t * x + gevLocReal γ t) = t ^ γ * (1 + γ * x) := by
  by_cases hγ : γ = 0
  · subst hγ; simp
  · rw [gevScaleReal_def, gevLocReal_of_ne_zero hγ]
    field_simp [hγ]
    ring

private lemma one_add_mul_gevAffine_pos_iff (γ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < 1 + γ * (gevScaleReal γ t * x + gevLocReal γ t) ↔ 0 < 1 + γ * x := by
  rw [one_add_mul_gevAffine]
  exact mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos ht γ)

/-- Continuous exact max-stability of the standard GEV distribution:
`(G_γ(a(t) x + b(t)))^t = G_γ(x)` for all `t > 0` and `x ∈ ℝ`. -/
theorem gevCdf_rpow_maxStable (γ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (gevCdf γ (gevScaleReal γ t * x + gevLocReal γ t)) ^ t = gevCdf γ x := by
  by_cases hγ : γ = 0
  · subst hγ
    rw [gevScaleReal_zero, gevLocReal_zero, one_mul, gevCdf_zero, gevCdf_zero, ← Real.exp_mul]
    congr 1
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log t), Real.exp_log ht]
    field_simp [ht.ne']
  · have haff := one_add_mul_gevAffine γ t x
    by_cases hx : 0 < 1 + γ * x
    · have hx' : 0 < 1 + γ * (gevScaleReal γ t * x + gevLocReal γ t) :=
        (one_add_mul_gevAffine_pos_iff γ ht x).mpr hx
      rw [gevCdf_of_pos_support hγ hx', gevCdf_of_pos_support hγ hx, haff, ← Real.exp_mul]
      congr 1
      have htp : 0 < t ^ γ := Real.rpow_pos_of_pos ht γ
      rw [Real.mul_rpow htp.le hx.le, ← Real.rpow_mul ht.le]
      have hexp : γ * (-1 / γ) = -1 := by field_simp [hγ]
      rw [hexp, Real.rpow_neg_one]
      field_simp [ht.ne']
    · have hxle : 1 + γ * x ≤ 0 := not_lt.mp hx
      have hx'le : 1 + γ * (gevScaleReal γ t * x + gevLocReal γ t) ≤ 0 :=
        not_lt.mp (mt (one_add_mul_gevAffine_pos_iff γ ht x).mp hx)
      rcases lt_or_gt_of_ne hγ with hγneg | hγpos
      · rw [gevCdf_eq_one_of_neg_shape hγneg hx'le, gevCdf_eq_one_of_neg_shape hγneg hxle,
          Real.one_rpow]
      · rw [gevCdf_eq_zero_of_pos_shape hγpos hx'le, gevCdf_eq_zero_of_pos_shape hγpos hxle,
          Real.zero_rpow ht.ne']

/-- Discrete exact max-stability of the standard GEV distribution:
`(G_γ(a_n x + b_n))^n = G_γ(x)` for all `n > 0` and `x ∈ ℝ`. -/
theorem gevCdf_maxStable (γ : ℝ) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (gevCdf γ (gevScale γ n * x + gevLoc γ n)) ^ n = gevCdf γ x := by
  have h := gevCdf_rpow_maxStable γ (Nat.cast_pos.mpr hn) x
  simpa [gevScale_eq_gevScaleReal, gevLoc_eq_gevLocReal, Real.rpow_natCast] using h

/-! ### Section 4: Exact Threshold-Excess Stability of GPD -/

/-- The conditional threshold-excess survival function `P(X - u > y | X > u)` for a CDF `F`. -/
noncomputable def excessSurvival (F : ℝ → ℝ) (u y : ℝ) : ℝ :=
  (1 - F (u + y)) / (1 - F u)

/-- Definitional unfolding lemma for `excessSurvival`. -/
theorem excessSurvival_def (F : ℝ → ℝ) (u y : ℝ) :
    excessSurvival F u y = (1 - F (u + y)) / (1 - F u) := by
  rfl

/-- Exact threshold-excess stability of the Generalized Pareto survival function:
conditioning a `GPD(γ, σ)` distribution on exceeding `u ≥ 0` (with `σ + γ u > 0`) yields a
`GPD(γ, σ + γ u)` distribution. -/
theorem gpdSurvival_thresholdStable {γ σ u y : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hσu : 0 < σ + γ * u) (hy : 0 ≤ y) :
    gpdSurvival γ σ (u + y) / gpdSurvival γ σ u = gpdSurvival γ (σ + γ * u) y := by
  by_cases hγ : γ = 0
  · subst hγ
    have hσu_eq : σ + 0 * u = σ := by ring
    rw [hσu_eq, gpdSurvival_zero_shape hσ (add_nonneg hu hy), gpdSurvival_zero_shape hσ hu,
      gpdSurvival_zero_shape hσ hy, ← Real.exp_sub]
    congr 1; field_simp [hσ.ne']; ring
  · have hwu : 0 < 1 + γ * u / σ := by
      have : 1 + γ * u / σ = (σ + γ * u) / σ := by field_simp [hσ.ne']
      rw [this]; exact div_pos hσu hσ
    have hfact : 1 + γ * (u + y) / σ = (1 + γ * u / σ) * (1 + γ * y / (σ + γ * u)) := by
      field_simp [hσ.ne', hσu.ne']; ring
    by_cases hwy : 0 < 1 + γ * y / (σ + γ * u)
    · have hwuy : 0 < 1 + γ * (u + y) / σ := by rw [hfact]; exact mul_pos hwu hwy
      rw [gpdSurvival_of_ne_zero hσ hγ (add_nonneg hu hy) hwuy,
        gpdSurvival_of_ne_zero hσ hγ hu hwu,
        gpdSurvival_of_ne_zero hσu hγ hy hwy, hfact, Real.mul_rpow hwu.le hwy.le]
      have hpos : (1 + γ * u / σ) ^ (-1 / γ) ≠ 0 := (Real.rpow_pos_of_pos hwu _).ne'
      field_simp [hpos]
    · have hwyle : 1 + γ * y / (σ + γ * u) ≤ 0 := not_lt.mp hwy
      have hγneg : γ < 0 := by
        rcases lt_or_gt_of_ne hγ with h | h
        · exact h
        · have : 0 ≤ γ * y / (σ + γ * u) := div_nonneg (mul_nonneg h.le hy) hσu.le
          linarith
      have hsum : σ + γ * u + γ * y ≤ 0 := by
        have h1 := mul_le_mul_of_nonneg_right hwyle hσu.le
        have h2 : (1 + γ * y / (σ + γ * u)) * (σ + γ * u) = σ + γ * u + γ * y := by
          field_simp [hσu.ne']
        linarith
      have hy_ge : -(σ + γ * u) / γ ≤ y := by rw [div_le_iff_of_neg hγneg]; linarith
      have huy_ge : -σ / γ ≤ u + y := by rw [div_le_iff_of_neg hγneg]; linarith
      rw [gpdSurvival_eq_zero_of_neg hσ hγneg huy_ge,
        gpdSurvival_eq_zero_of_neg hσu hγneg hy_ge, zero_div]

/-- Exact threshold-excess stability expressed via `excessSurvival` on TauCeti's canonical
Generalized Pareto distribution. -/
theorem excessSurvival_generalizedParetoMeasure {γ σ u y : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hσu : 0 < σ + γ * u) (hy : 0 ≤ y) :
    excessSurvival (ProbabilityTheory.cdf (TauCeti.Probability.generalizedParetoMeasure σ γ)) u y =
      gpdSurvival γ (σ + γ * u) y :=
  gpdSurvival_thresholdStable hσ hu hσu hy

/-! ### Section 5: Max-Domain of Attraction, POT Equivalence, and Tail-Equivalence -/

/-- A function `F : ℝ → ℝ` belongs to the max-domain of attraction `D(G_γ)` if there exist
normalizing sequences `a_n > 0` and `b_n ∈ ℝ` such that `F(a_n x + b_n)^n → G_γ(x)` for every
`x ∈ ℝ`. -/
def InMaxDomainOfAttraction (F : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧
    ∀ x : ℝ, Tendsto (fun n : ℕ => (F (a n * x + b n)) ^ n) atTop (𝓝 (gevCdf γ x))

/-- Poisson-exponential tail-limit bridge: for a sequence `p_n ∈ [0, 1]` and `lam ∈ ℝ`,
`p_n^n → exp (-lam)` if and only if `n (1 - p_n) → lam`. -/
theorem tendsto_pow_exp_neg_iff_mul_one_sub {p : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1) {lam : ℝ} :
    Tendsto (fun n : ℕ => (p n) ^ n) atTop (𝓝 (Real.exp (-lam))) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - p n)) atTop (𝓝 lam) := by
  constructor
  · intro hpow
    have hpow_pos : ∀ᶠ n : ℕ in atTop, 0 < (p n) ^ n :=
      hpow.eventually (Ioi_mem_nhds (Real.exp_pos (-lam)))
    have hp_pos : ∀ᶠ n : ℕ in atTop, 0 < p n := by
      filter_upwards [hp, hpow_pos, eventually_ge_atTop 1] with n hpn hpowp hn1
      rcases eq_or_lt_of_le hpn.1 with h0 | hpos
      · rw [← h0, zero_pow (Nat.one_le_iff_ne_zero.mp hn1)] at hpowp
        exact absurd hpowp (lt_irrefl 0)
      · exact hpos
    have hnlog : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (p n)) atTop (𝓝 (-lam)) := by
      have hlogpow : Tendsto (fun n : ℕ => Real.log ((p n) ^ n)) atTop
          (𝓝 (Real.log (Real.exp (-lam)))) :=
        (Real.continuousAt_log (Real.exp_pos (-lam)).ne').tendsto.comp hpow
      rw [Real.log_exp] at hlogpow
      exact hlogpow.congr' (Eventually.of_forall fun n => Real.log_pow (p n) n)
    have hlog0 : Tendsto (fun n : ℕ => Real.log (p n)) atTop (𝓝 0) := by
      refine (hnlog.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
      field_simp [hne]
    have hp1 : Tendsto p atTop (𝓝 1) := by
      have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log (p n))) atTop (𝓝 1) := by
        have h := (Real.continuous_exp.tendsto 0).comp hlog0
        rwa [Real.exp_zero] at h
      exact hexp.congr' (hp_pos.mono fun _ hpos => Real.exp_log hpos)
    have hlo : Tendsto (fun n : ℕ => -((n : ℝ) * Real.log (p n)) * p n) atTop (𝓝 lam) := by
      simpa using hnlog.neg.mul hp1
    have hhi : Tendsto (fun n : ℕ => -((n : ℝ) * Real.log (p n))) atTop (𝓝 lam) := by
      simpa using hnlog.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hp_pos] with n hpos
      have h1 := mul_le_mul_of_nonneg_right (neg_one_sub_div_le_log hpos) hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left (show -(Real.log (p n) * p n) ≤ 1 - p n by linarith)
        (Nat.cast_nonneg n)
      linarith
    · filter_upwards [hp_pos] with n hpos
      have h1 := mul_le_mul_of_nonneg_left (show 1 - p n ≤ -Real.log (p n) by
        linarith [log_le_neg_one_sub hpos]) (Nat.cast_nonneg n)
      linarith
  · intro hmul
    have hsub0 : Tendsto (fun n : ℕ => 1 - p n) atTop (𝓝 0) := by
      refine (hmul.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
      field_simp [hne]
    have hp1 : Tendsto p atTop (𝓝 1) := by
      have h : Tendsto (fun n : ℕ => (1 : ℝ) - (1 - p n)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hsub0
      simpa using h
    have hp_pos : ∀ᶠ n : ℕ in atTop, 0 < p n := hp1.eventually (Ioi_mem_nhds zero_lt_one)
    have hlo : Tendsto (fun n : ℕ => -((n : ℝ) * (1 - p n)) / p n) atTop (𝓝 (-lam)) := by
      have h := hmul.neg.div hp1 one_ne_zero
      rw [div_one] at h
      exact h
    have hnlog : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (p n)) atTop (𝓝 (-lam)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hmul.neg ?_ ?_
      · filter_upwards [hp_pos] with n hpos
        have h1 := mul_le_mul_of_nonneg_left (neg_one_sub_div_le_log hpos) (Nat.cast_nonneg n)
        have h2 : (n : ℝ) * (-(1 - p n) / p n) = -((n : ℝ) * (1 - p n)) / p n := by ring
        linarith
      · filter_upwards [hp_pos] with n hpos
        have h1 := mul_le_mul_of_nonneg_left (log_le_neg_one_sub hpos) (Nat.cast_nonneg n)
        linarith
    have hexp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (p n)))
        atTop (𝓝 (Real.exp (-lam))) :=
      (Real.continuous_exp.tendsto (-lam)).comp hnlog
    refine hexp.congr' ?_
    filter_upwards [hp_pos] with n hpos
    rw [← Real.log_pow, Real.exp_log (pow_pos hpos n)]

/-- Boundary (`λ = +∞`) Poisson-exponential tail-limit bridge: for a sequence `p_n ∈ [0, 1]`,
`p_n^n → 0` if and only if `n (1 - p_n) → +∞`. -/
theorem tendsto_pow_zero_iff_mul_one_sub_atTop {p : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (p n) ^ n) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - p n)) atTop atTop := by
  constructor
  · intro hpow
    rw [tendsto_atTop]
    intro M
    set M' : ℝ := max M 1
    have hpow_lt : ∀ᶠ n : ℕ in atTop, (p n) ^ n < Real.exp (-(2 * M')) :=
      hpow.eventually (Iio_mem_nhds (Real.exp_pos _))
    have hnat_ge : ∀ᶠ n : ℕ in atTop, 2 * M' ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * M')
    filter_upwards [hp, hpow_lt, hnat_ge] with n hpn hlt hn_ge
    by_cases hhalf : p n ≤ 1 / 2
    · exact le_trans (le_max_left M 1) (by nlinarith)
    · have hgt : 1 / 2 < p n := not_le.mp hhalf
      have hppos : 0 < p n := by linarith
      have hlog_lt : (n : ℝ) * Real.log (p n) < -(2 * M') := by
        rw [← Real.log_pow]
        have := Real.log_lt_log (pow_pos hppos n) hlt
        rwa [Real.log_exp] at this
      have h2 : -(1 - p n) ≤ Real.log (p n) * p n := by
        have := mul_le_mul_of_nonneg_right (neg_one_sub_div_le_log hppos) hppos.le
        rwa [div_mul_cancel₀ _ hppos.ne'] at this
      have h3 : -((n : ℝ) * Real.log (p n)) * p n ≤ (n : ℝ) * (1 - p n) := by
        have := mul_le_mul_of_nonneg_left (show -(Real.log (p n) * p n) ≤ 1 - p n by linarith)
          (Nat.cast_nonneg n)
        linarith
      have hM'pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      have h5 : M' < -((n : ℝ) * Real.log (p n)) * p n := by nlinarith
      exact le_trans (le_max_left M 1) (le_trans h5.le h3)
  · intro hmul
    have hexp : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * (1 - p n)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (hp.mono fun n hpn => pow_nonneg hpn.1 n) ?_
    filter_upwards [hp] with n hpn
    have h1 : p n ≤ Real.exp (-(1 - p n)) := by
      have heq : -(1 - p n) = p n - 1 := by ring
      rw [heq]; linarith [Real.add_one_le_exp (p n - 1)]
    calc
      (p n) ^ n ≤ (Real.exp (-(1 - p n))) ^ n := pow_le_pow_left₀ hpn.1 h1 n
      _ = Real.exp ((n : ℝ) * (-(1 - p n))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((n : ℝ) * (1 - p n))) := by ring_nf

/-- Equivalence between GEV max-attraction on `[0, ∞)` and Pickands–Balkema–de Haan
peaks-over-threshold GPD convergence for any `[0, 1]`-valued function `F`. -/
theorem gev_maxStability_gpd_threshold_equiv {F : ℝ → ℝ} (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    {a b : ℕ → ℝ} {γ : ℝ} :
    (∀ x ≥ 0, Tendsto (fun n : ℕ => (F (a n * x + b n)) ^ n) atTop (𝓝 (gevCdf γ x))) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (b n))) atTop (𝓝 1) ∧
        ∀ y ≥ 0,
          Tendsto (fun n : ℕ => (1 - F (b n + a n * y)) / (1 - F (b n)))
            atTop (𝓝 (gpdSurvival γ 1 y)) := by
  constructor
  · intro hgev
    have hb0 : Tendsto (fun n : ℕ => (F (b n)) ^ n) atTop (𝓝 (Real.exp (-1))) := by
      simpa using hgev 0 le_rfl
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (b n))) atTop (𝓝 1) :=
      (tendsto_pow_exp_neg_iff_mul_one_sub (Eventually.of_forall fun n => hF (b n))).mp hb0
    refine ⟨h1, fun y hy => ?_⟩
    have hy_pow : Tendsto (fun n : ℕ => (F (b n + a n * y)) ^ n) atTop
        (𝓝 (Real.exp (-gpdSurvival γ 1 y))) := by
      have h := hgev y hy
      rw [gevCdf_eq_exp_neg_gpdSurvival γ hy] at h
      exact h.congr fun n => by rw [add_comm]
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (b n + a n * y)))
        atTop (𝓝 (gpdSurvival γ 1 y)) :=
      (tendsto_pow_exp_neg_iff_mul_one_sub
        (Eventually.of_forall fun n => hF (b n + a n * y))).mp hy_pow
    have hdiv := h2.div h1 one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
    exact mul_div_mul_left _ _ hne
  · rintro ⟨h1, hpot⟩ x hx
    have hsub_ne : ∀ᶠ n : ℕ in atTop, 1 - F (b n) ≠ 0 := by
      filter_upwards [h1.eventually (Ioi_mem_nhds zero_lt_one)] with n hn h0
      rw [h0, mul_zero] at hn; exact lt_irrefl 0 hn
    have hmul : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (a n * x + b n)))
        atTop (𝓝 (gpdSurvival γ 1 x)) := by
      have hprod := (hpot x hx).mul h1
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [hsub_ne] with n hne
      rw [add_comm (b n) (a n * x)]
      field_simp [hne]
    rw [gevCdf_eq_exp_neg_gpdSurvival γ hx]
    exact (tendsto_pow_exp_neg_iff_mul_one_sub
      (Eventually.of_forall fun n => hF (a n * x + b n))).mpr hmul

private lemma gevCdf_shift_scale (γ c : ℝ) (hc : 0 < 1 + γ * c) {y : ℝ} (hy : 0 ≤ y) :
    gevCdf γ (c + (1 + γ * c) * y) =
      Real.exp (-((if γ = 0 then Real.exp (-c) else (1 + γ * c) ^ (-1 / γ)) *
        gpdSurvival γ 1 y)) := by
  by_cases hγ : γ = 0
  · subst hγ
    simp only [zero_mul, add_zero, one_mul, ↓reduceIte, gevCdf_zero,
      gpdSurvival_zero_shape zero_lt_one hy, div_one]
    rw [← Real.exp_add]; congr 2; ring
  · simp only [hγ, ↓reduceIte]
    have hfac : 1 + γ * (c + (1 + γ * c) * y) = (1 + γ * c) * (1 + γ * y) := by ring
    by_cases hwy : 0 < 1 + γ * y
    · have hwxy : 0 < 1 + γ * (c + (1 + γ * c) * y) := by rw [hfac]; exact mul_pos hc hwy
      rw [gevCdf_of_pos_support hγ hwxy,
        gpdSurvival_of_ne_zero zero_lt_one hγ hy (by simpa using hwy), div_one,
        hfac, Real.mul_rpow hc.le hwy.le]
    · have hwyle : 1 + γ * y ≤ 0 := not_lt.mp hwy
      have hγneg : γ < 0 := by
        rcases lt_or_gt_of_ne hγ with h | h
        · exact h
        · nlinarith
      have hwxyle : 1 + γ * (c + (1 + γ * c) * y) ≤ 0 := by
        rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos hc.le hwyle
      have hy_ge : -1 / γ ≤ y := by rw [div_le_iff_of_neg hγneg]; linarith
      rw [gevCdf_eq_one_of_neg_shape hγneg hwxyle,
        gpdSurvival_eq_zero_of_neg zero_lt_one hγneg hy_ge, mul_zero, neg_zero, Real.exp_zero]

/-- Shifted-threshold peaks-over-threshold convergence from full GEV max-attraction: for any
`c` in the open support `1 + γ * c > 0`, excesses above `u_n = b_n + a_n * c` scaled by
`s_n = a_n * (1 + γ * c)` converge to the unit-scale GPD survival function `gpdSurvival γ 1`. -/
theorem tendsto_excessSurvival_of_tendsto_pow {F : ℝ → ℝ} (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    {a b : ℕ → ℝ} {γ c : ℝ} (hc : 0 < 1 + γ * c)
    (hgev : ∀ x : ℝ, Tendsto (fun n : ℕ => (F (a n * x + b n)) ^ n) atTop (𝓝 (gevCdf γ x)))
    {y : ℝ} (hy : 0 ≤ y) :
    Tendsto
      (fun n : ℕ => excessSurvival F (b n + a n * c) (a n * (1 + γ * c) * y))
      atTop (𝓝 (gpdSurvival γ 1 y)) := by
  set w : ℝ := if γ = 0 then Real.exp (-c) else (1 + γ * c) ^ (-1 / γ)
  have hw_pos : 0 < w := by
    dsimp [w]; split_ifs
    · exact Real.exp_pos _
    · exact Real.rpow_pos_of_pos hc _
  have hgev_c : gevCdf γ c = Real.exp (-w) := by
    dsimp [w]; split_ifs with hγ
    · subst hγ; exact gevCdf_zero c
    · exact gevCdf_of_pos_support hγ hc
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F (b n + a n * c))) atTop (𝓝 w) := by
    have hc_pow := hgev c
    rw [hgev_c] at hc_pow
    exact (tendsto_pow_exp_neg_iff_mul_one_sub
      (Eventually.of_forall fun n => hF (b n + a n * c))).mp
      (hc_pow.congr fun n => by rw [add_comm])
  have h2 : Tendsto
      (fun n : ℕ => (n : ℝ) * (1 - F (b n + a n * c + a n * (1 + γ * c) * y)))
      atTop (𝓝 (w * gpdSurvival γ 1 y)) := by
    have hxy_pow := hgev (c + (1 + γ * c) * y)
    rw [gevCdf_shift_scale γ c hc hy] at hxy_pow
    exact (tendsto_pow_exp_neg_iff_mul_one_sub
      (Eventually.of_forall fun n => hF (b n + a n * c + a n * (1 + γ * c) * y))).mp
      (hxy_pow.congr fun n => by congr 2; ring)
  have hdiv := h2.div h1 hw_pos.ne'
  rw [mul_div_cancel_left₀ _ hw_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
  rw [excessSurvival_def]
  exact mul_div_mul_left _ _ hne

/-- Shifted-threshold peaks-over-threshold corollary from `InMaxDomainOfAttraction F γ`:
for any `c` with `0 < 1 + γ * c`, there exist thresholds `u_n` and scales `s_n > 0` such that
`excessSurvival F (u_n) (s_n * y) → gpdSurvival γ 1 y` for every `y ≥ 0`. -/
theorem exists_pot_of_inMaxDomainOfAttraction {F : ℝ → ℝ} (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    {γ c : ℝ} (hc : 0 < 1 + γ * c) (hD : InMaxDomainOfAttraction F γ) :
    ∃ u s : ℕ → ℝ, (∀ n, 0 < s n) ∧
      ∀ y ≥ 0, Tendsto (fun n : ℕ => excessSurvival F (u n) (s n * y))
        atTop (𝓝 (gpdSurvival γ 1 y)) := by
  rcases hD with ⟨a, b, ha, hgev⟩
  exact ⟨fun n => b n + a n * c, fun n => a n * (1 + γ * c),
    fun n => mul_pos (ha n) hc, fun y hy => tendsto_excessSurvival_of_tendsto_pow hF hc hgev hy⟩

/-- Two distribution functions `F₁, F₂` are tail-equivalent along a filter `l` with ratio `c > 0`
if `(1 - F₁ x) / (1 - F₂ x) → c` along `l`. -/
def IsTailEquivalent (F₁ F₂ : ℝ → ℝ) (l : Filter ℝ) (c : ℝ) : Prop :=
  0 < c ∧ Tendsto (fun x : ℝ => (1 - F₁ x) / (1 - F₂ x)) l (𝓝 c)

/-- Symmetry of asymptotic tail equivalence: ratio `c` inverts to `c⁻¹`. -/
theorem IsTailEquivalent.symm {F₁ F₂ : ℝ → ℝ} {l : Filter ℝ} {c : ℝ}
    (h : IsTailEquivalent F₁ F₂ l c) : IsTailEquivalent F₂ F₁ l c⁻¹ := by
  refine ⟨inv_pos.mpr h.1, ?_⟩
  exact (h.2.inv₀ h.1.ne').congr' (Eventually.of_forall fun _ => inv_div _ _)

private lemma tendsto_pow_gevCdf_boundary_of_support {F : ℝ → ℝ} (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    (hF_mono : Monotone F) {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) {γ : ℝ}
    (hsupp : ∀ x : ℝ, 0 < 1 + γ * x →
      Tendsto (fun n : ℕ => (F (a n * x + b n)) ^ n) atTop (𝓝 (gevCdf γ x))) :
    ∀ x : ℝ, Tendsto (fun n : ℕ => (F (a n * x + b n)) ^ n) atTop (𝓝 (gevCdf γ x)) := by
  intro x
  by_cases hx : 0 < 1 + γ * x
  · exact hsupp x hx
  · have hxle : 1 + γ * x ≤ 0 := not_lt.mp hx
    have hγne : γ ≠ 0 := by intro h0; rw [h0, zero_mul, add_zero] at hxle; linarith
    have hend_eq : 1 + γ * (-1 / γ) = 0 := by field_simp [hγne]; ring
    rcases lt_or_gt_of_ne hγne with hγneg | hγpos
    · rw [gevCdf_eq_one_of_neg_shape hγneg hxle, Metric.tendsto_atTop]
      intro ε hε
      have hcont := Metric.continuousAt_iff.mp ((continuous_gevCdf γ).continuousAt (x :=
        -1 / γ)) ε hε
      obtain ⟨δ, hδ, hδball⟩ := hcont
      have hval : gevCdf γ (-1 / γ) = 1 := gevCdf_eq_one_of_neg_shape hγneg hend_eq.le
      set x₁ : ℝ := -1 / γ - δ / 2
      have hx₁_lt : x₁ < -1 / γ := by dsimp [x₁]; linarith
      have hx₁_supp : 0 < 1 + γ * x₁ := by
        have := mul_lt_mul_of_neg_left hx₁_lt hγneg; linarith
      have hx₁_le : x₁ ≤ x := by
        have hge : -1 / γ ≤ x := by rw [div_le_iff_of_neg hγneg]; linarith
        linarith
      have hdist : dist x₁ (-1 / γ) < δ := by
        rw [Real.dist_eq, show x₁ - -1 / γ = -(δ / 2) by dsimp [x₁]; ring,
          abs_neg, abs_of_pos (half_pos hδ)]; linarith
      have hgev_close : 1 - ε < gevCdf γ x₁ := by
        have h := hδball hdist; rw [hval, Real.dist_eq, abs_lt] at h; linarith
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hsupp x₁ hx₁_supp).eventually (Ioi_mem_nhds hgev_close))
      refine ⟨N, fun n hn => ?_⟩
      have hmono : (F (a n * x₁ + b n)) ^ n ≤ (F (a n * x + b n)) ^ n :=
        pow_le_pow_left₀ (hF _).1
          (hF_mono (by linarith [mul_le_mul_of_nonneg_left hx₁_le (ha n).le])) n
      have hle1 : (F (a n * x + b n)) ^ n ≤ 1 := pow_le_one₀ (hF _).1 (hF _).2
      rw [Real.dist_eq, abs_lt]
      have hgt := hN n hn
      constructor <;> linarith
    · rw [gevCdf_eq_zero_of_pos_shape hγpos hxle, Metric.tendsto_atTop]
      intro ε hε
      have hcont := Metric.continuousAt_iff.mp ((continuous_gevCdf γ).continuousAt (x :=
        -1 / γ)) ε hε
      obtain ⟨δ, hδ, hδball⟩ := hcont
      have hval : gevCdf γ (-1 / γ) = 0 := gevCdf_eq_zero_of_pos_shape hγpos hend_eq.le
      set x₁ : ℝ := -1 / γ + δ / 2
      have hx₁_gt : -1 / γ < x₁ := by dsimp [x₁]; linarith
      have hx₁_supp : 0 < 1 + γ * x₁ := by
        have := mul_lt_mul_of_pos_left hx₁_gt hγpos; linarith
      have hx_le : x ≤ x₁ := by
        have hle : x ≤ -1 / γ := by rw [le_div_iff₀ hγpos]; linarith
        linarith
      have hdist : dist x₁ (-1 / γ) < δ := by
        rw [Real.dist_eq, show x₁ - -1 / γ = δ / 2 by dsimp [x₁]; ring,
          abs_of_pos (half_pos hδ)]; linarith
      have hgev_close : gevCdf γ x₁ < ε := by
        have h := hδball hdist; rw [hval, Real.dist_eq, sub_zero, abs_lt] at h; exact h.2
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hsupp x₁ hx₁_supp).eventually (Iio_mem_nhds hgev_close))
      refine ⟨N, fun n hn => ?_⟩
      have hmono : (F (a n * x + b n)) ^ n ≤ (F (a n * x₁ + b n)) ^ n :=
        pow_le_pow_left₀ (hF _).1
          (hF_mono (by linarith [mul_le_mul_of_nonneg_left hx_le (ha n).le])) n
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (hF _).1 n)]
      exact lt_of_le_of_lt hmono (hN n hn)

/-- General filter tail-equivalence transfer of max-domain membership: if `F₁, F₂` are
`[0, 1]`-valued with `F₁` monotone, `F₁` and `F₂` are tail-equivalent along `l` with ratio `c > 0`,
and `(a_n, b_n)` attracts `F₂` to `G_γ` while sending every support point into `l`, then
`F₁ ∈ D(G_γ)` via the explicit max-stability re-normalization
`a'_n = a_n · c^γ`, `b'_n = b_n + a_n · gevLocReal γ c`. -/
theorem inMaxDomainOfAttraction_of_tailEquivalent_filter {F₁ F₂ : ℝ → ℝ} {l : Filter ℝ} {γ c : ℝ}
    (hF₁ : ∀ x, F₁ x ∈ Icc (0 : ℝ) 1) (hF₂ : ∀ x, F₂ x ∈ Icc (0 : ℝ) 1)
    (hF₁_mono : Monotone F₁) (htail : IsTailEquivalent F₁ F₂ l c)
    {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hgev : ∀ x : ℝ, Tendsto (fun n : ℕ => (F₂ (a n * x + b n)) ^ n) atTop (𝓝 (gevCdf γ x)))
    (hl : ∀ x : ℝ, 0 < 1 + γ * x → Tendsto (fun n : ℕ => a n * x + b n) atTop l) :
    InMaxDomainOfAttraction F₁ γ := by
  set a' : ℕ → ℝ := fun n => a n * gevScaleReal γ c
  set b' : ℕ → ℝ := fun n => b n + a n * gevLocReal γ c
  have ha' : ∀ n, 0 < a' n := fun n => mul_pos (ha n) (gevScaleReal_pos γ htail.1)
  refine ⟨a', b', ha', tendsto_pow_gevCdf_boundary_of_support hF₁ hF₁_mono ha' fun x hx => ?_⟩
  set x' : ℝ := gevScaleReal γ c * x + gevLocReal γ c
  have harg : ∀ n : ℕ, a' n * x + b' n = a n * x' + b n := fun n => by dsimp [a', b', x']; ring
  have hx' : 0 < 1 + γ * x' := (one_add_mul_gevAffine_pos_iff γ htail.1 x).mpr hx
  have hgev_Ioo : gevCdf γ x' ∈ Ioo (0 : ℝ) 1 := (gevCdf_mem_Ioo_iff γ x').mpr hx'
  set L : ℝ := -Real.log (gevCdf γ x')
  have hgev_exp : gevCdf γ x' = Real.exp (-L) := by
    dsimp [L]; rw [neg_neg, Real.exp_log hgev_Ioo.1]
  have hF₂_mul : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F₂ (a n * x' + b n))) atTop (𝓝 L) := by
    have h := hgev x'; rw [hgev_exp] at h
    exact (tendsto_pow_exp_neg_iff_mul_one_sub
      (Eventually.of_forall fun n => hF₂ (a n * x' + b n))).mp h
  have hratio : Tendsto
      (fun n : ℕ => (1 - F₁ (a n * x' + b n)) / (1 - F₂ (a n * x' + b n))) atTop (𝓝 c) :=
    htail.2.comp (hl x' hx')
  have hsub2_ne : ∀ᶠ n : ℕ in atTop, 1 - F₂ (a n * x' + b n) ≠ 0 := by
    filter_upwards [hratio.eventually (Ioi_mem_nhds htail.1)] with n hn h0
    rw [h0, div_zero] at hn; exact lt_irrefl 0 hn
  have hF₁_mul : Tendsto (fun n : ℕ => (n : ℝ) * (1 - F₁ (a' n * x + b' n)))
      atTop (𝓝 (c * L)) := by
    refine (hratio.mul hF₂_mul).congr' ?_
    filter_upwards [hsub2_ne] with n hne
    rw [harg n]; field_simp [hne]
  have hF₁_pow : Tendsto (fun n : ℕ => (F₁ (a' n * x + b' n)) ^ n)
      atTop (𝓝 (Real.exp (-(c * L)))) :=
    (tendsto_pow_exp_neg_iff_mul_one_sub
      (Eventually.of_forall fun n => hF₁ (a' n * x + b' n))).mpr hF₁_mul
  have hlim_eq : Real.exp (-(c * L)) = gevCdf γ x := by
    calc
      Real.exp (-(c * L)) = Real.exp ((-L) * c) := by ring_nf
      _ = (Real.exp (-L)) ^ c := Real.exp_mul (-L) c
      _ = (gevCdf γ x') ^ c := by rw [← hgev_exp]
      _ = gevCdf γ x := gevCdf_rpow_maxStable γ htail.1 x
  rwa [hlim_eq] at hF₁_pow

private lemma lt_one_of_tailEquivalent_atTop {F₁ F₂ : ℝ → ℝ} {c : ℝ}
    (hF₂ : ∀ x, F₂ x ∈ Icc (0 : ℝ) 1) (hF₂_mono : Monotone F₂)
    (htail : IsTailEquivalent F₁ F₂ atTop c) (x : ℝ) : F₂ x < 1 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htail.2.eventually (Ioi_mem_nhds htail.1))
  set t : ℝ := max x M
  have hpos := hM t (le_max_right x M)
  have hne : 1 - F₂ t ≠ 0 := by intro h0; rw [h0, div_zero] at hpos; exact lt_irrefl 0 hpos
  have hlt : F₂ t < 1 := lt_of_le_of_ne (hF₂ t).2 (sub_ne_zero.mp hne).symm
  exact lt_of_le_of_lt (hF₂_mono (le_max_left x M)) hlt

private lemma tendsto_affine_atTop_of_tendsto_pow {F : ℝ → ℝ} (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    (hF_mono : Monotone F) (hF_lt : ∀ x, F x < 1) {a b : ℕ → ℝ} {γ x : ℝ}
    (hx : 0 < 1 + γ * x)
    (hgev : Tendsto (fun n : ℕ => (F (a n * x + b n)) ^ n) atTop (𝓝 (gevCdf γ x))) :
    Tendsto (fun n : ℕ => a n * x + b n) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have hpos : 0 < gevCdf γ x := ((gevCdf_mem_Ioo_iff γ x).mpr hx).1
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (hF M).1 (hF_lt M)).eventually
    (Iio_mem_nhds (half_pos hpos))
  have h2 := hgev.eventually (Ioi_mem_nhds (half_lt_self hpos))
  filter_upwards [h1, h2] with n hlt1 hlt2
  by_contra hnot
  have hpow_le := pow_le_pow_left₀ (hF _).1 (hF_mono (le_of_not_ge hnot)) n
  linarith

/-- Tail-equivalence characterization of `D(G_γ)` at `+∞`: two monotone `[0, 1]`-valued
distribution functions that are tail-equivalent as `x → +∞` belong to the exact same max-domains
of attraction. -/
theorem inMaxDomainOfAttraction_iff_of_tailEquivalent {F₁ F₂ : ℝ → ℝ} {γ c : ℝ}
    (hF₁ : ∀ x, F₁ x ∈ Icc (0 : ℝ) 1) (hF₂ : ∀ x, F₂ x ∈ Icc (0 : ℝ) 1)
    (hF₁_mono : Monotone F₁) (hF₂_mono : Monotone F₂)
    (htail : IsTailEquivalent F₁ F₂ atTop c) :
    InMaxDomainOfAttraction F₁ γ ↔ InMaxDomainOfAttraction F₂ γ := by
  constructor
  · rintro ⟨a, b, ha, hgev⟩
    have hF₁_lt := lt_one_of_tailEquivalent_atTop hF₁ hF₁_mono htail.symm
    exact inMaxDomainOfAttraction_of_tailEquivalent_filter hF₂ hF₁ hF₂_mono htail.symm ha hgev
      fun x hx => tendsto_affine_atTop_of_tendsto_pow hF₁ hF₁_mono hF₁_lt hx (hgev x)
  · rintro ⟨a, b, ha, hgev⟩
    have hF₂_lt := lt_one_of_tailEquivalent_atTop hF₂ hF₂_mono htail
    exact inMaxDomainOfAttraction_of_tailEquivalent_filter hF₁ hF₂ hF₁_mono htail ha hgev
      fun x hx => tendsto_affine_atTop_of_tendsto_pow hF₂ hF₂_mono hF₂_lt hx (hgev x)

/-! ### Section 6: Concrete Non-Vacuity & Sharpness Witnesses (All Three EVT Regimes) -/

/-- Every standard GEV distribution lies in its own max-domain of attraction. -/
theorem gevCdf_inMaxDomainOfAttraction (γ : ℝ) : InMaxDomainOfAttraction (gevCdf γ) γ := by
  refine ⟨fun n => gevScale γ (max n 1), fun n => gevLoc γ (max n 1),
    fun n => gevScale_pos γ (lt_of_lt_of_le zero_lt_one (le_max_right n 1)), fun x => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [max_eq_left hn, gevCdf_maxStable γ (lt_of_lt_of_le zero_lt_one hn) x]

/-- Gumbel regime witness (`γ = 0`): the standard exponential CDF belongs to `D(G_0)`. -/
theorem exp_inMaxDomainOfAttraction_gumbel :
    InMaxDomainOfAttraction (fun x : ℝ => if x < 0 then 0 else 1 - Real.exp (-x)) 0 := by
  set F : ℝ → ℝ := fun x => if x < 0 then 0 else 1 - Real.exp (-x)
  have hF : ∀ x, F x ∈ Icc (0 : ℝ) 1 := by
    intro x; dsimp [F]; split_ifs with hx
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
        sub_le_self 1 (Real.exp_pos _).le⟩
  refine ⟨fun _ => 1, fun n => Real.log (max n 1 : ℕ), fun _ => zero_lt_one, fun x => ?_⟩
  rw [gevCdf_zero]
  refine (tendsto_pow_exp_neg_iff_mul_one_sub (Eventually.of_forall fun n => hF _)).mpr ?_
  have hge : ∀ᶠ n : ℕ in atTop, -x ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (-x)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hge] with n hn1 hge_x
  have hmax : max n 1 = n := max_eq_left hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
  have harg : ¬ (1 * x + Real.log (max n 1 : ℕ) < 0) := by rw [hmax]; linarith
  dsimp [F]
  rw [ite_eq_right_iff.mpr (fun h => absurd h harg), hmax, sub_sub_cancel, one_mul, neg_add,
    Real.exp_add, Real.exp_neg (Real.log (n : ℝ)), Real.exp_log hn_pos]
  field_simp [hn_pos.ne']

/-- Fréchet regime witness (`γ > 0`): the standard Pareto CDF `1 - x^(-1/γ)` (`x ≥ 1`) belongs
to `D(G_γ)`. -/
theorem pareto_inMaxDomainOfAttraction_frechet {γ : ℝ} (hγ : 0 < γ) :
    InMaxDomainOfAttraction (fun x : ℝ => if x < 1 then 0 else 1 - x ^ (-1 / γ)) γ := by
  set F : ℝ → ℝ := fun x => if x < 1 then 0 else 1 - x ^ (-1 / γ)
  have hF : ∀ x, F x ∈ Icc (0 : ℝ) 1 := by
    intro x; dsimp [F]; split_ifs with hx
    · exact ⟨le_rfl, zero_le_one⟩
    · have hx1 : 1 ≤ x := not_lt.mp hx
      have hneg : -1 / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hγ.le
      exact ⟨sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hx1 hneg),
        sub_le_self 1 (Real.rpow_nonneg (by linarith) _)⟩
  refine ⟨fun n => γ * ((max n 1 : ℕ) : ℝ) ^ γ, fun n => ((max n 1 : ℕ) : ℝ) ^ γ,
    fun n => mul_pos hγ (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right n 1))) γ), fun x => ?_⟩
  by_cases hx : 0 < 1 + γ * x
  · rw [gevCdf_of_pos_support hγ.ne' hx]
    refine (tendsto_pow_exp_neg_iff_mul_one_sub (Eventually.of_forall fun n => hF _)).mpr ?_
    have hge : ∀ᶠ n : ℕ in atTop, (1 + γ * x)⁻¹ ≤ (n : ℝ) ^ γ :=
      ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 + γ * x)⁻¹
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hge] with n hn1 hge_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
    have harg_eq : γ * ((max n 1 : ℕ) : ℝ) ^ γ * x + ((max n 1 : ℕ) : ℝ) ^ γ =
        (n : ℝ) ^ γ * (1 + γ * x) := by rw [max_eq_left hn1]; ring
    have harg_ge1 : 1 ≤ (n : ℝ) ^ γ * (1 + γ * x) := by
      have := mul_le_mul_of_nonneg_right hge_n hx.le
      rwa [inv_mul_cancel₀ hx.ne'] at this
    dsimp [F]
    rw [harg_eq, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr harg_ge1)), sub_sub_cancel,
      Real.mul_rpow (Real.rpow_pos_of_pos hn_pos γ).le hx.le, ← Real.rpow_mul hn_pos.le]
    have hexp : γ * (-1 / γ) = -1 := by field_simp [hγ.ne']
    rw [hexp, Real.rpow_neg_one]
    field_simp [hn_pos.ne']
  · have hxle : 1 + γ * x ≤ 0 := not_lt.mp hx
    rw [gevCdf_eq_zero_of_pos_shape hγ hxle]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
    have harg_eq : γ * ((max n 1 : ℕ) : ℝ) ^ γ * x + ((max n 1 : ℕ) : ℝ) ^ γ =
        (n : ℝ) ^ γ * (1 + γ * x) := by rw [max_eq_left hn1]; ring
    have harg_le0 : (n : ℝ) ^ γ * (1 + γ * x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hn_pos γ).le hxle
    dsimp [F]
    rw [harg_eq, ite_eq_left_iff.mpr (fun h => absurd (by linarith) h),
      zero_pow (Nat.one_le_iff_ne_zero.mp hn1)]

/-- Reverse Weibull regime witness (`γ < 0`): the power-law CDF `1 - (-x)^(-1/γ)` on `[-1, 0]`
belongs to `D(G_γ)`. -/
theorem reverseWeibull_inMaxDomainOfAttraction {γ : ℝ} (hγ : γ < 0) :
    InMaxDomainOfAttraction
      (fun x : ℝ => if x < -1 then 0 else if x < 0 then 1 - (-x) ^ (-1 / γ) else 1) γ := by
  set F : ℝ → ℝ := fun x => if x < -1 then 0 else if x < 0 then 1 - (-x) ^ (-1 / γ) else 1
  have hpos_exp : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
  have hF : ∀ x, F x ∈ Icc (0 : ℝ) 1 := by
    intro x; dsimp [F]; split_ifs with hx1 hx2
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨sub_nonneg.mpr (Real.rpow_le_one (by linarith) (by linarith) hpos_exp.le),
        sub_le_self 1 (Real.rpow_nonneg (by linarith) _)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨fun n => (-γ) * ((max n 1 : ℕ) : ℝ) ^ γ, fun n => -((max n 1 : ℕ) : ℝ) ^ γ,
    fun n => mul_pos (neg_pos.mpr hγ) (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right n 1))) γ), fun x => ?_⟩
  by_cases hx : 0 < 1 + γ * x
  · rw [gevCdf_of_pos_support hγ.ne hx]
    refine (tendsto_pow_exp_neg_iff_mul_one_sub (Eventually.of_forall fun n => hF _)).mpr ?_
    have hrpow : Tendsto (fun n : ℕ => (n : ℝ) ^ γ) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(-γ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (neg_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop
      exact h.congr fun n => by rw [neg_neg]
    have hle : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ γ ≤ (1 + γ * x)⁻¹ :=
      (hrpow.eventually (Iio_mem_nhds (inv_pos.mpr hx))).mono fun _ h => h.le
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hle] with n hn1 hle_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
    have harg_eq : (-γ) * ((max n 1 : ℕ) : ℝ) ^ γ * x + -((max n 1 : ℕ) : ℝ) ^ γ =
        -((n : ℝ) ^ γ * (1 + γ * x)) := by rw [max_eq_left hn1]; ring
    have hprod_pos : 0 < (n : ℝ) ^ γ * (1 + γ * x) :=
      mul_pos (Real.rpow_pos_of_pos hn_pos γ) hx
    have hprod_le1 : (n : ℝ) ^ γ * (1 + γ * x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hle_n hx.le
      rwa [inv_mul_cancel₀ hx.ne'] at this
    dsimp [F]
    rw [harg_eq, ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_left_iff.mpr (by intro h; linarith), neg_neg, sub_sub_cancel,
      Real.mul_rpow (Real.rpow_pos_of_pos hn_pos γ).le hx.le, ← Real.rpow_mul hn_pos.le]
    have hexp : γ * (-1 / γ) = -1 := by field_simp [hγ.ne]
    rw [hexp, Real.rpow_neg_one]
    field_simp [hn_pos.ne']
  · have hxle : 1 + γ * x ≤ 0 := not_lt.mp hx
    rw [gevCdf_eq_one_of_neg_shape hγ hxle]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
    have harg_eq : (-γ) * ((max n 1 : ℕ) : ℝ) ^ γ * x + -((max n 1 : ℕ) : ℝ) ^ γ =
        -((n : ℝ) ^ γ * (1 + γ * x)) := by rw [max_eq_left hn1]; ring
    have harg_ge0 : 0 ≤ -((n : ℝ) ^ γ * (1 + γ * x)) := by
      have := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hn_pos γ).le hxle
      linarith
    dsimp [F]
    rw [harg_eq, ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_right_iff.mpr (by intro h; linarith), one_pow]

/-- Negative sharpness witness: the degenerate unit-step distribution `1_{[0, ∞)}` does not
belong to `D(G_γ)` for any shape parameter `γ ∈ ℝ`. -/
theorem not_inMaxDomainOfAttraction_indicator (γ : ℝ) :
    ¬ InMaxDomainOfAttraction (fun x : ℝ => if x < 0 then 0 else 1) γ := by
  rintro ⟨a, b, _, hgev⟩
  have h0 := hgev 0
  rw [gevCdf_at_zero] at h0
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set ε : ℝ := min (Real.exp (-1)) (1 - Real.exp (-1))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε (lt_min he_pos (by linarith))
  set n : ℕ := max N 1
  have hn_pos : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (le_max_right N 1)
  have hdist := hN n (le_max_left N 1)
  simp only [mul_zero, zero_add, Real.dist_eq] at hdist
  split_ifs at hdist with hb
  · rw [zero_pow hn_pos, zero_sub, abs_neg, abs_of_pos he_pos] at hdist
    linarith [min_le_left (Real.exp (-1)) (1 - Real.exp (-1))]
  · rw [one_pow, abs_of_pos (by linarith : 0 < 1 - Real.exp (-1))] at hdist
    linarith [min_le_right (Real.exp (-1)) (1 - Real.exp (-1))]

/-- Unconditional non-degenerate joint-hypothesis witness for `IsTailEquivalent` and
`inMaxDomainOfAttraction_iff_of_tailEquivalent`: the standard exponential CDF `F₁` and the
unit-shifted exponential CDF `F₂(x) = F₁(x - 1)` are distinct monotone `[0, 1]`-valued CDFs
that are tail-equivalent at `+∞` with ratio `exp (-1) ≠ 1`, and both belong to `D(G_0)`. -/
theorem isTailEquivalent_exp_shifted_witness :
    let F₁ : ℝ → ℝ := fun x => if x < 0 then 0 else 1 - Real.exp (-x)
    let F₂ : ℝ → ℝ := fun x => if x < 1 then 0 else 1 - Real.exp (-(x - 1))
    (∀ x, F₁ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, F₂ x ∈ Icc (0 : ℝ) 1) ∧
      Monotone F₁ ∧ Monotone F₂ ∧ F₁ ≠ F₂ ∧
      IsTailEquivalent F₁ F₂ atTop (Real.exp (-1)) ∧
      InMaxDomainOfAttraction F₁ 0 ∧ InMaxDomainOfAttraction F₂ 0 := by
  dsimp only
  let F₁ : ℝ → ℝ := fun x => if x < 0 then 0 else 1 - Real.exp (-x)
  let F₂ : ℝ → ℝ := fun x => if x < 1 then 0 else 1 - Real.exp (-(x - 1))
  have hF₁ : ∀ x, F₁ x ∈ Icc (0 : ℝ) 1 := fun x => by
    dsimp [F₁]; split_ifs with hx
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
        sub_le_self 1 (Real.exp_pos _).le⟩
  have hF₂ : ∀ x, F₂ x ∈ Icc (0 : ℝ) 1 := fun x => by
    dsimp [F₂]; split_ifs with hx
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
        sub_le_self 1 (Real.exp_pos _).le⟩
  have hmono₁ : Monotone F₁ := fun x y hxy => by
    dsimp [F₁]; split_ifs with hx hy
    · exact le_rfl
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    · linarith
    · exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  have hmono₂ : Monotone F₂ := fun x y hxy => by
    dsimp [F₂]; split_ifs with hx hy
    · exact le_rfl
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    · linarith
    · exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1
  have hne : F₁ ≠ F₂ := fun heq => by
    have hval := congrFun heq (1 / 2 : ℝ)
    dsimp [F₁, F₂] at hval
    rw [ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_left_iff.mpr (by intro h; linarith)] at hval
    have : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have htail : IsTailEquivalent F₁ F₂ atTop (Real.exp (-1)) := by
    refine ⟨Real.exp_pos (-1), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp [F₁, F₂]
    rw [ite_eq_right_iff.mpr (by intro h; linarith),
      ite_eq_right_iff.mpr (by intro h; linarith),
      sub_sub_cancel, sub_sub_cancel, ← Real.exp_sub]
    congr 1; ring
  have hdom₁ : InMaxDomainOfAttraction F₁ 0 := exp_inMaxDomainOfAttraction_gumbel
  have hdom₂ : InMaxDomainOfAttraction F₂ 0 :=
    (inMaxDomainOfAttraction_iff_of_tailEquivalent hF₁ hF₂ hmono₁ hmono₂ htail).mp hdom₁
  exact ⟨hF₁, hF₂, hmono₁, hmono₂, hne, htail, hdom₁, hdom₂⟩

end Statistics.DecisionDesignEvt
