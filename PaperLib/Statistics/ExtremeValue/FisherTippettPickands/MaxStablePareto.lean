module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CDF
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Basic
import TauCeti.Probability.Distributions.GeneralizedExtremeValue.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Moments
import TauCeti.Probability.Distributions.GeneralizedPareto.Threshold

/-!
# Max-Stable Generalized Extreme Value and Generalized Pareto Distributions

This module develops the unified Jenkinson--von Mises Generalized Extreme Value (GEV)
distribution family, exact affine max-stability across all shape parameters, explicit
max-domain-of-attraction convergence for exponential, Pareto, and uniform i.i.d. maxima,
and the Pickands--Balkema--de Haan Generalized Pareto (GPD) threshold-excess theory.

## Main Definitions

* `Dynamics.AnosovBlackwellExtreme.gevCDF`: the three-parameter Jenkinson--von Mises GEV
  cumulative distribution function $G_{\xi,\mu,\sigma}(x)$ with shape $\xi$, location $\mu$,
  and scale $\sigma$.
* `Dynamics.AnosovBlackwellExtreme.gevNormScale`,
  `Dynamics.AnosovBlackwellExtreme.gevNormLoc`,
  `Dynamics.AnosovBlackwellExtreme.gevNormScaleReal`,
  `Dynamics.AnosovBlackwellExtreme.gevNormLocReal`: discrete and continuous affine
  max-stability normalizing sequences for $G_{\xi,\mu,\sigma}$.
* `Dynamics.AnosovBlackwellExtreme.InMaxDomainOfAttraction`: membership $F \in D(G_\xi)$ in
  the max-domain of attraction of the standard GEV law $G_{\xi,0,1}$.
* `Dynamics.AnosovBlackwellExtreme.exponentialCDF`,
  `Dynamics.AnosovBlackwellExtreme.paretoCDF`,
  `Dynamics.AnosovBlackwellExtreme.uniformCDF`,
  `Dynamics.AnosovBlackwellExtreme.diracCDF`: canonical cumulative distribution functions for
  the exponential, Pareto, uniform, and degenerate point-mass families.
* `Dynamics.AnosovBlackwellExtreme.gpdCDF`,
  `Dynamics.AnosovBlackwellExtreme.gpdSurvival`,
  `Dynamics.AnosovBlackwellExtreme.gpdMeasure`,
  `Dynamics.AnosovBlackwellExtreme.gpdMeanExcess`: the Generalized Pareto cumulative
  distribution function, survival function, probability measure, and mean-excess function.

## Main Results

* Closed-form evaluations, support bounds, monotonicity, global continuity, boundary limits,
  and smooth shape continuity as $\xi \to 0$ (`gevCDF_zero`, `gevCDF_of_ne_zero`,
  `tendsto_gevCDF_shape_zero`, `tendsto_gpdSurvival_shape_zero`).
* `Dynamics.AnosovBlackwellExtreme.gevCDF_isMaxStable_allShapes` and
  `Dynamics.AnosovBlackwellExtreme.gevCDF_rpow_maxStable`: discrete and continuous exact affine
  max-stability for all shape parameters $\xi \in \mathbb{R}$ and scales $\sigma > 0$.
* `Dynamics.AnosovBlackwellExtreme.iidMax_cdf_eq_pow`: exact $n$-th power law for the maximum
  of i.i.d. real random variables.
* Explicit max-domain-of-attraction convergence for exponential ($\xi = 0$), Pareto
  ($\xi = 1/\alpha > 0$), uniform ($\xi = -1 < 0$), and GEV distributions, plus the negative
  sharpness witness `Dynamics.AnosovBlackwellExtreme.not_inMaxDomainOfAttraction_dirac`.
* `Dynamics.AnosovBlackwellExtreme.generalizedPareto_thresholdStability` and
  `Dynamics.AnosovBlackwellExtreme.generalizedPareto_condMeasure_excess`: exact
  Peaks-Over-Threshold stability at both survival-function and conditional-measure levels.
* `Dynamics.AnosovBlackwellExtreme.generalizedPareto_meanExcess_linear`,
  `Dynamics.AnosovBlackwellExtreme.generalizedPareto_meanExcess_zero_shape`, and
  `Dynamics.AnosovBlackwellExtreme.not_integrable_id_gpdMeasure_of_one_le`: affine
  mean-excess linearity for $\xi < 1$, constant mean excess for $\xi = 0$, and sharp
  integrability breakdown at $\xi \ge 1$.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Topology

namespace Dynamics.AnosovBlackwellExtreme

/-! ### Private analytic helpers -/

private lemma tendsto_log_one_add_mul_div_zero (c : ℝ) :
    Tendsto (fun ξ : ℝ => Real.log (1 + ξ * c) / ξ) (𝓝[≠] 0) (𝓝 c) := by
  have hderiv : HasDerivAt (fun ξ : ℝ => Real.log (1 + ξ * c)) c 0 := by
    have hlin : HasDerivAt (fun ξ : ℝ => 1 + ξ * c) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
    simpa [div_one] using hlin.log (by norm_num : (1 : ℝ) + 0 * c ≠ 0)
  refine hderiv.tendsto_slope_zero.congr' (Eventually.of_forall fun ξ => ?_)
  simp [smul_eq_mul, div_eq_inv_mul]

private lemma tendsto_one_add_mul_rpow_neg_inv_zero (c : ℝ) :
    Tendsto (fun ξ : ℝ => (1 + ξ * c) ^ (-1 / ξ)) (𝓝[≠] 0) (𝓝 (Real.exp (-c))) := by
  have hpos : ∀ᶠ ξ : ℝ in 𝓝[≠] 0, 0 < 1 + ξ * c := by
    have hcont : ContinuousAt (fun ξ : ℝ => 1 + ξ * c) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hcont.eventually (Ioi_mem_nhds (by norm_num)))
  have hexp : Tendsto (fun ξ : ℝ => Real.exp (-(Real.log (1 + ξ * c) / ξ)))
      (𝓝[≠] 0) (𝓝 (Real.exp (-c))) :=
    (Real.continuous_exp.tendsto (-c)).comp (tendsto_log_one_add_mul_div_zero c).neg
  refine hexp.congr' ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with ξ hξpos hξne
  rw [Real.rpow_def_of_pos hξpos]
  congr 1
  field_simp [hξne]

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

private lemma log_le_neg_one_sub {p : ℝ} (hp : 0 < p) : Real.log p ≤ -(1 - p) := by
  linarith [Real.log_le_sub_one_of_pos hp]

private lemma neg_one_sub_div_le_log {p : ℝ} (hp : 0 < p) : -(1 - p) / p ≤ Real.log p := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv, show p⁻¹ - 1 = (1 - p) / p by field_simp [hp.ne']] at h
  rw [neg_div]; linarith

private lemma tendsto_pow_exp_neg_iff_mul_one_sub {p : ℕ → ℝ}
    (hp : ∀ᶠ n in atTop, p n ∈ Icc (0 : ℝ) 1) {lam : ℝ} :
    Tendsto (fun n : ℕ => (p n) ^ n) atTop (𝓝 (Real.exp (-lam))) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - p n)) atTop (𝓝 lam) := by
  constructor
  · intro hpow
    have hpow_pos := hpow.eventually (Ioi_mem_nhds (Real.exp_pos (-lam)))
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
        have h := (Real.continuous_exp.tendsto 0).comp hlog0; rwa [Real.exp_zero] at h
      exact hexp.congr' (hp_pos.mono fun _ hpos => Real.exp_log hpos)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hnlog.neg.mul hp1)
      (by simpa using hnlog.neg) ?_ ?_
    · filter_upwards [hp_pos] with n hpos
      have h1 := mul_le_mul_of_nonneg_right (neg_one_sub_div_le_log hpos) hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left (show -(Real.log (p n) * p n) ≤ 1 - p n by linarith)
        (Nat.cast_nonneg n)
      linarith
    · filter_upwards [hp_pos] with n hpos
      have := mul_le_mul_of_nonneg_left (show 1 - p n ≤ -Real.log (p n) by
        linarith [log_le_neg_one_sub hpos]) (Nat.cast_nonneg n)
      linarith
  · intro hmul
    have hsub0 : Tendsto (fun n : ℕ => 1 - p n) atTop (𝓝 0) := by
      refine (hmul.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
      field_simp [hne]
    have hp1 : Tendsto p atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub0
    have hp_pos : ∀ᶠ n : ℕ in atTop, 0 < p n := hp1.eventually (Ioi_mem_nhds zero_lt_one)
    have hlo : Tendsto (fun n : ℕ => -((n : ℝ) * (1 - p n)) / p n) atTop (𝓝 (-lam)) := by
      have h := hmul.neg.div hp1 one_ne_zero; rw [div_one] at h; exact h
    have hnlog : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (p n)) atTop (𝓝 (-lam)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hmul.neg ?_ ?_
      · filter_upwards [hp_pos] with n hpos
        have h1 := mul_le_mul_of_nonneg_left (neg_one_sub_div_le_log hpos) (Nat.cast_nonneg n)
        have h2 : (n : ℝ) * (-(1 - p n) / p n) = -((n : ℝ) * (1 - p n)) / p n := by ring
        linarith
      · filter_upwards [hp_pos] with n hpos
        have := mul_le_mul_of_nonneg_left (log_le_neg_one_sub hpos) (Nat.cast_nonneg n)
        linarith
    have hexp : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * Real.log (p n)))
        atTop (𝓝 (Real.exp (-lam))) :=
      (Real.continuous_exp.tendsto (-lam)).comp hnlog
    refine hexp.congr' ?_
    filter_upwards [hp_pos] with n hpos
    rw [← Real.log_pow, Real.exp_log (pow_pos hpos n)]

private lemma nullSingletonClass_gevMeasure (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    NullSingletonClass (TauCeti.Probability.generalizedExtremeValueMeasure μ σ ξ) := by
  refine ⟨fun x => ?_⟩
  rw [TauCeti.Probability.generalizedExtremeValueMeasure_of_pos hσ μ ξ, Measure.map_apply
    (TauCeti.Probability.measurable_generalizedExtremeValueMap_right μ σ ξ)
    (measurableSet_singleton x)]
  set f := TauCeti.Probability.generalizedExtremeValueMap μ σ ξ
  have hinj : Set.InjOn f (Set.Ioi 0) := by
    intro e₁ he₁ e₂ he₂ hfeq
    have hlog : Real.log e₁ = Real.log e₂ := by
      by_cases hξ : ξ = 0
      · subst hξ
        simp only [f, TauCeti.Probability.generalizedExtremeValueMap_zero] at hfeq
        exact mul_left_cancel₀ hσ.ne' (by linarith)
      · simp only [f, TauCeti.Probability.generalizedExtremeValueMap_eq_rpow he₁ hξ,
          TauCeti.Probability.generalizedExtremeValueMap_eq_rpow he₂ hξ] at hfeq
        have h1 : σ * (e₁ ^ (-ξ) - 1) / ξ = σ * (e₂ ^ (-ξ) - 1) / ξ := by linarith
        have h2 : σ * (e₁ ^ (-ξ) - 1) = σ * (e₂ ^ (-ξ) - 1) := (div_left_inj₀ hξ).mp h1
        have hrpow : e₁ ^ (-ξ) = e₂ ^ (-ξ) := by linarith [mul_left_cancel₀ hσ.ne' h2]
        rw [Real.rpow_def_of_pos he₁, Real.rpow_def_of_pos he₂] at hrpow
        exact mul_right_cancel₀ (neg_ne_zero.mpr hξ) (Real.exp_injective hrpow)
    rw [← Real.exp_log he₁, ← Real.exp_log he₂, hlog]
  have hsub : (f ⁻¹' {x} ∩ Set.Ioi 0).Subsingleton := fun e₁ h₁ e₂ h₂ =>
    hinj h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)
  have hzero_inter : (expMeasure 1) (f ⁻¹' {x} ∩ Set.Ioi 0) = 0 := by
    rcases hsub.eq_empty_or_singleton with h | ⟨e₀, h⟩ <;> rw [h]
    · simp
    · exact measure_singleton e₀
  have hzero_compl : (expMeasure 1) (Set.Ioi (0 : ℝ))ᶜ = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1)
  have hle : f ⁻¹' {x} ⊆ (f ⁻¹' {x} ∩ Set.Ioi 0) ∪ (Set.Ioi (0 : ℝ))ᶜ := fun e he => by
    by_cases hpos : 0 < e <;> [exact Or.inl ⟨he, hpos⟩; exact Or.inr hpos]
  exact le_antisymm
    ((measure_mono hle).trans ((measure_union_le _ _).trans
      (by rw [hzero_inter, hzero_compl, zero_add])))
    bot_le

/-! ### Section 1: Unified Jenkinson-von Mises Generalized Extreme Value Distribution -/

/-- The unified three-parameter Jenkinson--von Mises Generalized Extreme Value (GEV) cumulative
distribution function with shape `ξ`, location `μ`, and scale `σ`. -/
noncomputable def gevCDF (ξ μ σ x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (TauCeti.Probability.generalizedExtremeValueMeasure μ σ ξ) x

/-- At shape `ξ = 0` and scale `σ > 0`, `gevCDF` reduces to the Gumbel CDF
`exp (-exp (-((x - μ) / σ)))`. -/
@[simp]
theorem gevCDF_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gevCDF 0 μ σ x = Real.exp (-Real.exp (-((x - μ) / σ))) := by
  simpa [gevCDF] using
    TauCeti.Probability.cdf_generalizedExtremeValueMeasure_zero hσ μ x

/-- Closed-form expression for `gevCDF` when `ξ ≠ 0` and `0 < σ` (Fréchet for `ξ > 0`,
reversed Weibull for `ξ < 0`). -/
theorem gevCDF_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gevCDF ξ μ σ x =
      if 0 < 1 + ξ * ((x - μ) / σ) then
        Real.exp (-((1 + ξ * ((x - μ) / σ)) ^ (-1 / ξ)))
      else if 0 < ξ then 0 else 1 := by
  simpa [gevCDF] using
    TauCeti.Probability.cdf_generalizedExtremeValueMeasure_eq hσ hξ μ x

/-- On the open support `0 < 1 + ξ * ((x - μ) / σ)` with `ξ ≠ 0` and `0 < σ`,
`gevCDF ξ μ σ x = exp (-(1 + ξ * ((x - μ) / σ))^(-1/ξ))`. -/
theorem gevCDF_of_pos_support {ξ μ : ℝ} (hξ : ξ ≠ 0) {σ : ℝ} (hσ : 0 < σ) {x : ℝ}
    (hx : 0 < 1 + ξ * ((x - μ) / σ)) :
    gevCDF ξ μ σ x = Real.exp (-((1 + ξ * ((x - μ) / σ)) ^ (-1 / ξ))) := by
  rw [gevCDF_of_ne_zero hξ μ hσ x, ite_eq_left_iff.mpr (fun h => absurd hx h)]

/-- For positive shape `ξ > 0`, scale `σ > 0`, and `1 + ξ * ((x - μ) / σ) ≤ 0`,
`gevCDF ξ μ σ x = 0`. -/
theorem gevCDF_eq_zero_of_pos_shape {ξ μ : ℝ} (hξ : 0 < ξ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ}
    (hx : 1 + ξ * ((x - μ) / σ) ≤ 0) :
    gevCDF ξ μ σ x = 0 := by
  rw [gevCDF_of_ne_zero hξ.ne' μ hσ x,
    ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hx)),
    ite_eq_left_iff.mpr (fun h => absurd hξ h)]

/-- For negative shape `ξ < 0`, scale `σ > 0`, and `1 + ξ * ((x - μ) / σ) ≤ 0`,
`gevCDF ξ μ σ x = 1`. -/
theorem gevCDF_eq_one_of_neg_shape {ξ μ : ℝ} (hξ : ξ < 0) {σ : ℝ} (hσ : 0 < σ) {x : ℝ}
    (hx : 1 + ξ * ((x - μ) / σ) ≤ 0) :
    gevCDF ξ μ σ x = 1 := by
  rw [gevCDF_of_ne_zero hξ.ne μ hσ x,
    ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hx)),
    ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hξ.le))]

/-- Location-scale standardization: for `0 < σ`, `gevCDF ξ μ σ x = gevCDF ξ 0 1 ((x - μ) / σ)`. -/
theorem gevCDF_standardized (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gevCDF ξ μ σ x = gevCDF ξ 0 1 ((x - μ) / σ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [gevCDF_zero μ hσ x, gevCDF_zero 0 zero_lt_one ((x - μ) / σ)]
    simp
  · rw [gevCDF_of_ne_zero hξ μ hσ x, gevCDF_of_ne_zero hξ 0 zero_lt_one ((x - μ) / σ)]
    simp

/-- At the location parameter `x = μ` (with `0 < σ`), `gevCDF ξ μ σ μ = exp (-1)` for every
shape parameter `ξ`. -/
@[simp]
theorem gevCDF_at_loc (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    gevCDF ξ μ σ μ = Real.exp (-1) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [gevCDF_zero μ hσ]
  · rw [gevCDF_of_pos_support hξ hσ (by simp)]; simp

/-- `gevCDF` is non-negative everywhere. -/
theorem gevCDF_nonneg (ξ μ σ x : ℝ) : 0 ≤ gevCDF ξ μ σ x :=
  ProbabilityTheory.cdf_nonneg _ x

/-- `gevCDF` is bounded above by `1` everywhere. -/
theorem gevCDF_le_one (ξ μ σ x : ℝ) : gevCDF ξ μ σ x ≤ 1 :=
  ProbabilityTheory.cdf_le_one _ x

/-- Strict positivity characterization of `gevCDF` for `0 < σ`. -/
theorem gevCDF_pos_iff (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 < gevCDF ξ μ σ x ↔ (0 < ξ → 0 < 1 + ξ * ((x - μ) / σ)) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [gevCDF_zero μ hσ, Real.exp_pos]
  · rw [gevCDF_of_ne_zero hξ μ hσ x]
    split_ifs with hx hξpos
    · exact ⟨fun _ _ => hx, fun _ => Real.exp_pos _⟩
    · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd (h hξpos) hx⟩
    · exact ⟨fun _ h => absurd h hξpos, fun _ => zero_lt_one⟩

/-- Strict upper-bound characterization of `gevCDF` for `0 < σ`. -/
theorem gevCDF_lt_one_iff (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gevCDF ξ μ σ x < 1 ↔ (ξ < 0 → 0 < 1 + ξ * ((x - μ) / σ)) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [gevCDF_zero μ hσ, Real.exp_lt_one_iff, Real.exp_pos]
  · rw [gevCDF_of_ne_zero hξ μ hσ x]
    split_ifs with hx hξpos
    · have hpow : 0 < (1 + ξ * ((x - μ) / σ)) ^ (-1 / ξ) := Real.rpow_pos_of_pos hx _
      exact ⟨fun _ _ => hx, fun _ => Real.exp_lt_one_iff.mpr (by linarith)⟩
    · exact ⟨fun _ h => by linarith, fun _ => zero_lt_one⟩
    · have hξneg : ξ < 0 := lt_of_le_of_ne (not_lt.mp hξpos) hξ
      exact ⟨fun h => absurd h (lt_irrefl 1), fun h => absurd (h hξneg) hx⟩

/-- Open-unit-interval characterization of `gevCDF` for `0 < σ`. -/
theorem gevCDF_mem_Ioo_iff (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gevCDF ξ μ σ x ∈ Set.Ioo 0 1 ↔ 0 < 1 + ξ * ((x - μ) / σ) := by
  simp only [mem_Ioo, gevCDF_pos_iff ξ μ hσ, gevCDF_lt_one_iff ξ μ hσ]
  rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
  · exact ⟨fun h => h.2 hξ, fun hx => ⟨fun h => by linarith, fun _ => hx⟩⟩
  · simp
  · exact ⟨fun h => h.1 hξ, fun hx => ⟨fun _ => hx, fun h => by linarith⟩⟩

/-- `gevCDF ξ μ σ` is monotone non-decreasing on `ℝ`. -/
theorem monotone_gevCDF (ξ μ σ : ℝ) : Monotone (gevCDF ξ μ σ) :=
  ProbabilityTheory.monotone_cdf _

/-- For `0 < σ`, `gevCDF ξ μ σ` is strictly increasing on its open support
`{x | 0 < 1 + ξ * ((x - μ) / σ)}`. -/
theorem strictMonoOn_gevCDF (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (gevCDF ξ μ σ) {x | 0 < 1 + ξ * ((x - μ) / σ)} := by
  by_cases hξ : ξ = 0
  · subst hξ
    intro x _ y _ hxy
    rw [gevCDF_zero μ hσ x, gevCDF_zero μ hσ y]
    exact Real.exp_strictMono (neg_lt_neg (Real.exp_strictMono (neg_lt_neg
      (div_lt_div_of_pos_right (sub_lt_sub_right hxy μ) hσ))))
  · exact (TauCeti.Probability.strictMonoOn_cdf_generalizedExtremeValueMeasure hσ μ ξ).mono
      fun x hx => show 0 ≤ 1 + ξ * ((x - μ) / σ) from le_of_lt hx

/-- For `0 < σ`, `gevCDF ξ μ σ` is globally continuous on `ℝ`. -/
theorem continuous_gevCDF (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) : Continuous (gevCDF ξ μ σ) := by
  have : IsProbabilityMeasure (TauCeti.Probability.generalizedExtremeValueMeasure μ σ ξ) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedExtremeValueMeasure hσ μ ξ
  have : NullSingletonClass (TauCeti.Probability.generalizedExtremeValueMeasure μ σ ξ) :=
    nullSingletonClass_gevMeasure ξ μ hσ
  exact MeasureTheory.Measure.continuous_cdf_of_noAtoms _

/-- Lower tail limit: for `0 < σ`, `gevCDF ξ μ σ x → 0` as `x → -∞`. -/
theorem tendsto_gevCDF_atBot (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (gevCDF ξ μ σ) atBot (𝓝 0) := by
  have heq : gevCDF ξ μ σ = fun x => gevCDF ξ 0 1 ((x - μ) / σ) :=
    funext fun x => gevCDF_standardized ξ μ hσ x
  rw [heq]
  have hlin : Tendsto (fun x : ℝ => (x - μ) / σ) atBot atBot := by
    rw [tendsto_atBot]
    intro M
    refine eventually_atBot.mpr ⟨M * σ + μ, fun x hx => ?_⟩
    rw [div_le_iff₀ hσ]
    linarith
  exact (ProbabilityTheory.tendsto_cdf_atBot _).comp hlin

/-- Upper tail limit: for `0 < σ`, `gevCDF ξ μ σ x → 1` as `x → +∞`. -/
theorem tendsto_gevCDF_atTop (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (gevCDF ξ μ σ) atTop (𝓝 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.generalizedExtremeValueMeasure μ σ ξ) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedExtremeValueMeasure hσ μ ξ
  exact ProbabilityTheory.tendsto_cdf_atTop _

/-- Smooth continuity of `gevCDF` in the shape parameter at `ξ = 0` for `0 < σ` (convergence
of the Jenkinson--von Mises GEV family to the Gumbel distribution). -/
theorem tendsto_gevCDF_shape_zero (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Tendsto (fun ξ : ℝ => gevCDF ξ μ σ x) (𝓝 0) (𝓝 (gevCDF 0 μ σ x)) := by
  refine tendsto_nhds_of_tendsto_nhdsWithin_ne ?_
  set z : ℝ := (x - μ) / σ
  have hpos : ∀ᶠ ξ : ℝ in 𝓝[≠] 0, 0 < 1 + ξ * z := by
    have hcont : ContinuousAt (fun ξ : ℝ => 1 + ξ * z) 0 := by fun_prop
    exact nhdsWithin_le_nhds (hcont.eventually (Ioi_mem_nhds (by norm_num)))
  have hmain : Tendsto (fun ξ : ℝ => Real.exp (-((1 + ξ * z) ^ (-1 / ξ))))
      (𝓝[≠] 0) (𝓝 (Real.exp (-Real.exp (-z)))) :=
    (Real.continuous_exp.tendsto (-Real.exp (-z))).comp
      (tendsto_one_add_mul_rpow_neg_inv_zero z).neg
  rw [gevCDF_zero μ hσ x]
  refine hmain.congr' ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with ξ hξpos hξne
  exact (gevCDF_of_pos_support hξne hσ hξpos).symm

/-! ### Section 2: Exact Affine Max-Stability for All Shapes -/

/-- Discrete max-stability scale normalization `a_n = n^ξ`. -/
noncomputable def gevNormScale (ξ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ ξ

/-- Discrete max-stability location normalization
`b_n = μ (1 - n^ξ) + σ log n` for `ξ = 0` and `μ (1 - n^ξ) + σ (n^ξ - 1) / ξ` for `ξ ≠ 0`. -/
noncomputable def gevNormLoc (ξ μ σ : ℝ) (n : ℕ) : ℝ :=
  μ * (1 - (n : ℝ) ^ ξ) + σ * (if ξ = 0 then Real.log n else ((n : ℝ) ^ ξ - 1) / ξ)

/-- Continuous max-stability scale normalization `a(t) = t^ξ` for `t > 0`. -/
noncomputable def gevNormScaleReal (ξ t : ℝ) : ℝ :=
  t ^ ξ

/-- Continuous max-stability location normalization
`b(t) = μ (1 - t^ξ) + σ log t` for `ξ = 0` and `μ (1 - t^ξ) + σ (t^ξ - 1) / ξ` for `ξ ≠ 0`. -/
noncomputable def gevNormLocReal (ξ μ σ t : ℝ) : ℝ :=
  μ * (1 - t ^ ξ) + σ * (if ξ = 0 then Real.log t else (t ^ ξ - 1) / ξ)

/-- Definitional unfolding lemma for `gevNormScale`. -/
theorem gevNormScale_def (ξ : ℝ) (n : ℕ) : gevNormScale ξ n = (n : ℝ) ^ ξ := by
  rfl

/-- Definitional unfolding lemma for `gevNormLoc`. -/
theorem gevNormLoc_def (ξ μ σ : ℝ) (n : ℕ) :
    gevNormLoc ξ μ σ n =
      μ * (1 - (n : ℝ) ^ ξ) + σ * (if ξ = 0 then Real.log n else ((n : ℝ) ^ ξ - 1) / ξ) := by
  rfl

/-- Definitional unfolding lemma for `gevNormScaleReal`. -/
theorem gevNormScaleReal_def (ξ t : ℝ) : gevNormScaleReal ξ t = t ^ ξ := by
  rfl

/-- Definitional unfolding lemma for `gevNormLocReal`. -/
theorem gevNormLocReal_def (ξ μ σ t : ℝ) :
    gevNormLocReal ξ μ σ t =
      μ * (1 - t ^ ξ) + σ * (if ξ = 0 then Real.log t else (t ^ ξ - 1) / ξ) := by
  rfl

/-- At `ξ = 0`, `gevNormScale 0 n = 1`. -/
@[simp]
theorem gevNormScale_zero (n : ℕ) : gevNormScale 0 n = 1 := by
  rw [gevNormScale_def, Real.rpow_zero]

/-- At `ξ = 0`, `gevNormLoc 0 μ σ n = σ * Real.log n`. -/
@[simp]
theorem gevNormLoc_zero (μ σ : ℝ) (n : ℕ) : gevNormLoc 0 μ σ n = σ * Real.log n := by
  simp [gevNormLoc_def]

/-- For `ξ ≠ 0`, `gevNormLoc ξ μ σ n = μ * (1 - n^ξ) + σ * ((n^ξ - 1) / ξ)`. -/
theorem gevNormLoc_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) (μ σ : ℝ) (n : ℕ) :
    gevNormLoc ξ μ σ n = μ * (1 - (n : ℝ) ^ ξ) + σ * (((n : ℝ) ^ ξ - 1) / ξ) := by
  simp [gevNormLoc_def, hξ]

/-- For `0 < n`, `gevNormScale ξ n` is strictly positive. -/
theorem gevNormScale_pos (ξ : ℝ) {n : ℕ} (hn : 0 < n) : 0 < gevNormScale ξ n := by
  rw [gevNormScale_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) ξ

/-- At `ξ = 0`, `gevNormScaleReal 0 t = 1`. -/
@[simp]
theorem gevNormScaleReal_zero (t : ℝ) : gevNormScaleReal 0 t = 1 := by
  rw [gevNormScaleReal_def, Real.rpow_zero]

/-- At `ξ = 0`, `gevNormLocReal 0 μ σ t = σ * Real.log t`. -/
@[simp]
theorem gevNormLocReal_zero (μ σ t : ℝ) : gevNormLocReal 0 μ σ t = σ * Real.log t := by
  simp [gevNormLocReal_def]

/-- For `ξ ≠ 0`, `gevNormLocReal ξ μ σ t = μ * (1 - t^ξ) + σ * ((t^ξ - 1) / ξ)`. -/
theorem gevNormLocReal_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) (μ σ t : ℝ) :
    gevNormLocReal ξ μ σ t = μ * (1 - t ^ ξ) + σ * ((t ^ ξ - 1) / ξ) := by
  simp [gevNormLocReal_def, hξ]

/-- For `0 < t`, `gevNormScaleReal ξ t` is strictly positive. -/
theorem gevNormScaleReal_pos (ξ : ℝ) {t : ℝ} (ht : 0 < t) : 0 < gevNormScaleReal ξ t := by
  rw [gevNormScaleReal_def]
  exact Real.rpow_pos_of_pos ht ξ

private lemma one_add_mul_gevNormReal (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (t x : ℝ) :
    1 + ξ * (((gevNormScaleReal ξ t * x + gevNormLocReal ξ μ σ t) - μ) / σ) =
      t ^ ξ * (1 + ξ * ((x - μ) / σ)) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [gevNormScaleReal_def, gevNormLocReal_of_ne_zero hξ]
    field_simp [hσ.ne', hξ]
    ring

/-- Continuous real-power exact max-stability of the three-parameter GEV distribution:
`(G_{ξ,μ,σ}(a(t) x + b(t)))^t = G_{ξ,μ,σ}(x)` for all `t > 0`, `σ > 0`, and `x ∈ ℝ`. -/
theorem gevCDF_rpow_maxStable (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (gevCDF ξ μ σ (gevNormScaleReal ξ t * x + gevNormLocReal ξ μ σ t)) ^ t = gevCDF ξ μ σ x := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [gevNormScaleReal_zero, gevNormLocReal_zero, one_mul,
      gevCDF_zero μ hσ, gevCDF_zero μ hσ x, ← Real.exp_mul]
    congr 1
    have hexp : -(((x + σ * Real.log t - μ) / σ)) = -((x - μ) / σ) + -Real.log t := by
      field_simp [hσ.ne']; ring
    rw [hexp, Real.exp_add, Real.exp_neg (Real.log t), Real.exp_log ht]
    field_simp [ht.ne']
  · have haff := one_add_mul_gevNormReal ξ μ hσ t x
    have hpos_iff :
        0 < 1 + ξ * (((gevNormScaleReal ξ t * x + gevNormLocReal ξ μ σ t) - μ) / σ) ↔
          0 < 1 + ξ * ((x - μ) / σ) := by
      rw [haff]; exact mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos ht ξ)
    by_cases hx : 0 < 1 + ξ * ((x - μ) / σ)
    · have hx' := hpos_iff.mpr hx
      rw [gevCDF_of_pos_support hξ hσ hx', gevCDF_of_pos_support hξ hσ hx, haff, ← Real.exp_mul]
      congr 1
      have htp : 0 < t ^ ξ := Real.rpow_pos_of_pos ht ξ
      rw [Real.mul_rpow htp.le hx.le, ← Real.rpow_mul ht.le]
      have hexp : ξ * (-1 / ξ) = -1 := by field_simp [hξ]
      rw [hexp, Real.rpow_neg_one]
      field_simp [ht.ne']
    · have hxle : 1 + ξ * ((x - μ) / σ) ≤ 0 := not_lt.mp hx
      have hx'le :
          1 + ξ * (((gevNormScaleReal ξ t * x + gevNormLocReal ξ μ σ t) - μ) / σ) ≤ 0 :=
        not_lt.mp (mt hpos_iff.mp hx)
      rcases lt_or_gt_of_ne hξ with hξneg | hξpos
      · rw [gevCDF_eq_one_of_neg_shape hξneg hσ hx'le,
          gevCDF_eq_one_of_neg_shape hξneg hσ hxle, Real.one_rpow]
      · rw [gevCDF_eq_zero_of_pos_shape hξpos hσ hx'le,
          gevCDF_eq_zero_of_pos_shape hξpos hσ hxle, Real.zero_rpow ht.ne']

/-- Explicit discrete exact max-stability of the three-parameter GEV distribution:
`(G_{ξ,μ,σ}(a_n x + b_n))^n = G_{ξ,μ,σ}(x)` for all `n > 0`, `σ > 0`, and `x ∈ ℝ`. -/
theorem gevCDF_maxStable_explicit (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (x : ℝ) :
    (gevCDF ξ μ σ (gevNormScale ξ n * x + gevNormLoc ξ μ σ n)) ^ n = gevCDF ξ μ σ x := by
  have h := gevCDF_rpow_maxStable ξ μ hσ (Nat.cast_pos.mpr hn) x
  simpa [gevNormScale_def, gevNormScaleReal_def, gevNormLoc_def, gevNormLocReal_def,
    Real.rpow_natCast] using h

/-- Exact affine max-stability of the GEV family for all shape parameters `ξ ∈ ℝ`, all
locations `μ ∈ ℝ`, all scales `σ > 0`, and all sample sizes `n > 0`. -/
theorem gevCDF_isMaxStable_allShapes (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x : ℝ, (gevCDF ξ μ σ (a * x + b)) ^ n = gevCDF ξ μ σ x :=
  ⟨gevNormScale ξ n, gevNormLoc ξ μ σ n, gevNormScale_pos ξ hn,
    gevCDF_maxStable_explicit ξ μ hσ hn⟩

/-- Continuous real-power existential max-stability of the GEV family for all `ξ, μ ∈ ℝ`,
`σ > 0`, and `t > 0`. -/
theorem gevCDF_isMaxStable_rpow (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 < t) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x : ℝ, (gevCDF ξ μ σ (a * x + b)) ^ t = gevCDF ξ μ σ x :=
  ⟨gevNormScaleReal ξ t, gevNormLocReal ξ μ σ t, gevNormScaleReal_pos ξ ht,
    gevCDF_rpow_maxStable ξ μ hσ ht⟩

/-! ### Section 3: Max-Domain of Attraction & Classical i.i.d. Maxima Convergence -/

/-- A function `F : ℝ → ℝ` belongs to the max-domain of attraction `D(G_ξ)` if there exist
sequences `a_n > 0` and `b_n ∈ ℝ` such that `F(a_n x + b_n)^n → G_{ξ,0,1}(x)` as `n → ∞`
for every `x ∈ ℝ`. -/
def InMaxDomainOfAttraction (F : ℝ → ℝ) (ξ : ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧
    ∀ x : ℝ, Tendsto (fun n : ℕ => (F (a n * x + b n)) ^ n) atTop (𝓝 (gevCDF ξ 0 1 x))

/-- Definitional characterization of `InMaxDomainOfAttraction`. -/
theorem inMaxDomainOfAttraction_def (F : ℝ → ℝ) (ξ : ℝ) :
    InMaxDomainOfAttraction F ξ ↔
      ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧
        ∀ x : ℝ, Tendsto (fun n : ℕ => (F (a n * x + b n)) ^ n) atTop (𝓝 (gevCDF ξ 0 1 x)) := by
  rfl

/-- Affine-rescaling invariance of `InMaxDomainOfAttraction`: precomposing `F` with a strictly
increasing affine transformation `x ↦ c * x + d` (`c > 0`) preserves membership in `D(G_ξ)`. -/
@[simp]
theorem inMaxDomainOfAttraction_comp_affine_iff (F : ℝ → ℝ) (ξ : ℝ) {c : ℝ} (hc : 0 < c)
    (d : ℝ) :
    InMaxDomainOfAttraction (fun x => F (c * x + d)) ξ ↔ InMaxDomainOfAttraction F ξ := by
  rw [inMaxDomainOfAttraction_def, inMaxDomainOfAttraction_def]
  constructor
  · rintro ⟨a, b, ha, hconv⟩
    refine ⟨fun n => c * a n, fun n => c * b n + d, fun n => mul_pos hc (ha n), fun x => ?_⟩
    simpa [mul_assoc, mul_add, add_assoc] using hconv x
  · rintro ⟨a, b, ha, hconv⟩
    refine ⟨fun n => a n / c, fun n => (b n - d) / c, fun n => div_pos (ha n) hc, fun x => ?_⟩
    have harg : ∀ n : ℕ, c * ((a n / c) * x + (b n - d) / c) + d = a n * x + b n := by
      intro n
      field_simp [hc.ne']
      ring
    simpa [harg] using hconv x

/-- Standardized affine-rescaling invariance of `InMaxDomainOfAttraction` under
`x ↦ (x - d) / c` (`c > 0`). -/
theorem inMaxDomainOfAttraction_comp_sub_div_iff (F : ℝ → ℝ) (ξ : ℝ) (d : ℝ)
    {c : ℝ} (hc : 0 < c) :
    InMaxDomainOfAttraction (fun x => F ((x - d) / c)) ξ ↔ InMaxDomainOfAttraction F ξ := by
  have heq : (fun x : ℝ => F ((x - d) / c)) = fun x => F (c⁻¹ * x + (-d / c)) := by
    ext x
    congr 1
    ring
  rw [heq]
  exact inMaxDomainOfAttraction_comp_affine_iff F ξ (inv_pos.mpr hc) (-d / c)

/-- Target location-scale invariance of `InMaxDomainOfAttraction`: `F ∈ D(G_ξ)` if and only if
some affine normalization attracts `F^n` to `G_{ξ,μ,σ}` for any fixed `μ ∈ ℝ` and `σ > 0`. -/
theorem inMaxDomainOfAttraction_iff_loc_scale (F : ℝ → ℝ) (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    InMaxDomainOfAttraction F ξ ↔
      ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧
        ∀ x : ℝ, Tendsto (fun n : ℕ => (F (a n * x + b n)) ^ n) atTop (𝓝 (gevCDF ξ μ σ x)) := by
  rw [inMaxDomainOfAttraction_def]
  constructor
  · rintro ⟨a, b, ha, hconv⟩
    refine ⟨fun n => a n / σ, fun n => b n - a n * (μ / σ),
      fun n => div_pos (ha n) hσ, fun x => ?_⟩
    have harg : ∀ n : ℕ, (a n / σ) * x + (b n - a n * (μ / σ)) = a n * ((x - μ) / σ) + b n := by
      intro n
      ring
    simp_rw [harg]
    rw [gevCDF_standardized ξ μ hσ x]
    exact hconv ((x - μ) / σ)
  · rintro ⟨a, b, ha, hconv⟩
    refine ⟨fun n => σ * a n, fun n => a n * μ + b n, fun n => mul_pos hσ (ha n), fun x => ?_⟩
    have harg : ∀ n : ℕ, (σ * a n) * x + (a n * μ + b n) = a n * (σ * x + μ) + b n :=
      fun _ => by ring
    simp_rw [harg]
    have htarget : gevCDF ξ μ σ (σ * x + μ) = gevCDF ξ 0 1 x := by
      rw [gevCDF_standardized ξ μ hσ, add_sub_cancel_right, mul_div_cancel_left₀ x hσ.ne']
    rw [← htarget]; exact hconv (σ * x + μ)

/-- Exact i.i.d. sample maximum CDF identity: for independent identically distributed real random
variables `X : Fin n → Ω → ℝ` under a measure `P` with common CDF `F`,
`P.real {ω | ∀ i : Fin n, X i ω ≤ t} = (F t) ^ n`. -/
theorem iidMax_cdf_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) {F : ℝ → ℝ}
    (hcdf : ∀ (i : Fin n) (t : ℝ), P.real {ω | X i ω ≤ t} = F t) (t : ℝ) :
    P.real {ω | ∀ i : Fin n, X i ω ≤ t} = (F t) ^ n := by
  have hset : {ω | ∀ i : Fin n, X i ω ≤ t} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' Set.Iic t := by ext ω; simp
  rw [hset, MeasureTheory.measureReal_def]
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (Set.Iic t) :=
    fun _ _ => measurableSet_Iic
  rw [(iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep) Finset.univ hmeas,
    ENNReal.toReal_prod]
  simp only [← MeasureTheory.measureReal_def]
  have hterm : ∀ i : Fin n, P.real (X i ⁻¹' Set.Iic t) = F t := fun i => hcdf i t
  simp [hterm]

/-- Exact i.i.d. sample maximum CDF identity in terms of `Finset.univ.sup'` for `0 < n`. -/
theorem iidMax_sup'_cdf_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) {F : ℝ → ℝ}
    (hcdf : ∀ (i : Fin n) (t : ℝ), P.real {ω | X i ω ≤ t} = F t) (t : ℝ) :
    P.real {ω | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => X i ω) ≤ t} =
      (F t) ^ n := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hset : {ω | Finset.univ.sup' hne (fun i => X i ω) ≤ t} =
      {ω | ∀ i : Fin n, X i ω ≤ t} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.sup'_le_iff hne, Finset.mem_univ, forall_true_left]
  rw [hset]; exact iidMax_cdf_eq_pow hindep hcdf t

/-- Exact finite-sample affine max-stability for `n` i.i.d. GEV(`ξ, μ, σ`) random variables. -/
theorem gevCDF_iidMax_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) {ξ μ σ : ℝ} (hσ : 0 < σ)
    (hcdf : ∀ (i : Fin n) (t : ℝ), P.real {ω | X i ω ≤ t} = gevCDF ξ μ σ t) (x : ℝ) :
    P.real {ω | Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => X i ω) ≤
        gevNormScale ξ n * x + gevNormLoc ξ μ σ n} =
      gevCDF ξ μ σ x := by
  rw [iidMax_sup'_cdf_eq_pow hn hindep hcdf, gevCDF_maxStable_explicit ξ μ hσ hn x]

/-- Cumulative distribution function of the `Exponential(lam)` distribution (`lam > 0`). -/
noncomputable def exponentialCDF (lam x : ℝ) : ℝ :=
  if x < 0 then 0 else 1 - Real.exp (-lam * x)

/-- Definitional unfolding lemma for `exponentialCDF`. -/
theorem exponentialCDF_def (lam x : ℝ) :
    exponentialCDF lam x = if x < 0 then 0 else 1 - Real.exp (-lam * x) := by rfl

/-- For `x < 0`, `exponentialCDF lam x = 0`. -/
@[simp]
theorem exponentialCDF_of_neg (lam : ℝ) {x : ℝ} (hx : x < 0) :
    exponentialCDF lam x = 0 := by simp [exponentialCDF_def, hx]

/-- For `0 ≤ x`, `exponentialCDF lam x = 1 - Real.exp (-lam * x)`. -/
@[simp]
theorem exponentialCDF_of_nonneg (lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    exponentialCDF lam x = 1 - Real.exp (-lam * x) := by simp [exponentialCDF_def, not_lt.mpr hx]

/-- `exponentialCDF lam` is non-negative when `0 ≤ lam`. -/
theorem exponentialCDF_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    0 ≤ exponentialCDF lam x := by
  by_cases hx : x < 0
  · simp [hx]
  · rw [exponentialCDF_of_nonneg lam (not_lt.mp hx), sub_nonneg, Real.exp_le_one_iff]
    nlinarith [not_lt.mp hx]

/-- `exponentialCDF lam` is bounded above by `1`. -/
theorem exponentialCDF_le_one (lam x : ℝ) : exponentialCDF lam x ≤ 1 := by
  by_cases hx : x < 0
  · simp [hx]
  · rw [exponentialCDF_of_nonneg lam (not_lt.mp hx)]; exact sub_le_self 1 (Real.exp_pos _).le

/-- `exponentialCDF lam` is monotone non-decreasing when `0 ≤ lam`. -/
theorem monotone_exponentialCDF {lam : ℝ} (hlam : 0 ≤ lam) :
    Monotone (exponentialCDF lam) := by
  intro x y hxy
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · simp [hx, hy]
  · rw [exponentialCDF_of_neg lam hx]; exact exponentialCDF_nonneg hlam y
  · linarith
  · rw [exponentialCDF_of_nonneg lam (not_lt.mp hx), exponentialCDF_of_nonneg lam (not_lt.mp hy)]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1

/-- Explicit max-domain convergence for `Exponential(lam)` (`lam > 0`) with norming constants
`a_n = 1 / lam` and `b_n = Real.log n / lam`. -/
theorem exponentialCDF_max_tendsto {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    Tendsto (fun n : ℕ => (exponentialCDF lam ((1 / lam) * x + Real.log n / lam)) ^ n)
      atTop (𝓝 (gevCDF 0 0 1 x)) := by
  rw [gevCDF_zero 0 zero_lt_one x, sub_zero, div_one]
  refine (tendsto_pow_exp_neg_iff_mul_one_sub
    (Eventually.of_forall fun n =>
      ⟨exponentialCDF_nonneg hlam.le _, exponentialCDF_le_one lam _⟩)).mpr ?_
  have hge : ∀ᶠ n : ℕ in atTop, -x ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (-x)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hge] with n hn1 hge_x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
  have harg_eq : (1 / lam) * x + Real.log (n : ℝ) / lam = (x + Real.log (n : ℝ)) / lam := by ring
  have harg_nonneg : 0 ≤ (1 / lam) * x + Real.log (n : ℝ) / lam := by
    rw [harg_eq]; exact div_nonneg (by linarith) hlam.le
  rw [exponentialCDF_of_nonneg lam harg_nonneg, sub_sub_cancel, harg_eq]
  have hexp_arg : -lam * ((x + Real.log (n : ℝ)) / lam) = -x + -Real.log (n : ℝ) := by
    field_simp [hlam.ne']; ring
  rw [hexp_arg, Real.exp_add, Real.exp_neg (Real.log (n : ℝ)), Real.exp_log hn_pos]
  field_simp [hn_pos.ne']

/-- Gumbel domain of attraction: every `Exponential(lam)` distribution (`lam > 0`) belongs
to `D(G_0)`. -/
theorem exponential_inMaxDomainOfAttraction {lam : ℝ} (hlam : 0 < lam) :
    InMaxDomainOfAttraction (exponentialCDF lam) 0 :=
  ⟨fun _ => 1 / lam, fun n => Real.log n / lam, fun _ => div_pos one_pos hlam,
    exponentialCDF_max_tendsto hlam⟩

/-- Cumulative distribution function of the `Pareto(α, x_m)` distribution (`α > 0`, `x_m > 0`). -/
noncomputable def paretoCDF (α x_m x : ℝ) : ℝ :=
  if x < x_m then 0 else 1 - (x_m / x) ^ α

/-- Definitional unfolding lemma for `paretoCDF`. -/
theorem paretoCDF_def (α x_m x : ℝ) :
    paretoCDF α x_m x = if x < x_m then 0 else 1 - (x_m / x) ^ α := by rfl

/-- For `x < x_m`, `paretoCDF α x_m x = 0`. -/
@[simp]
theorem paretoCDF_of_lt (α : ℝ) {x_m x : ℝ} (hx : x < x_m) :
    paretoCDF α x_m x = 0 := by simp [paretoCDF_def, hx]

/-- For `x_m ≤ x`, `paretoCDF α x_m x = 1 - (x_m / x) ^ α`. -/
@[simp]
theorem paretoCDF_of_le (α : ℝ) {x_m x : ℝ} (hx : x_m ≤ x) :
    paretoCDF α x_m x = 1 - (x_m / x) ^ α := by simp [paretoCDF_def, not_lt.mpr hx]

/-- `paretoCDF α x_m` is non-negative when `0 ≤ α` and `0 < x_m`. -/
theorem paretoCDF_nonneg {α x_m : ℝ} (hα : 0 ≤ α) (hxm : 0 < x_m) (x : ℝ) :
    0 ≤ paretoCDF α x_m x := by
  by_cases hx : x < x_m
  · simp [hx]
  · have hle : x_m ≤ x := not_lt.mp hx
    have hxpos : 0 < x := lt_of_lt_of_le hxm hle
    rw [paretoCDF_of_le α hle, sub_nonneg]
    exact Real.rpow_le_one (div_nonneg hxm.le hxpos.le) ((div_le_one hxpos).mpr hle) hα

/-- `paretoCDF α x_m` is bounded above by `1` when `0 < x_m`. -/
theorem paretoCDF_le_one {α x_m : ℝ} (hxm : 0 < x_m) (x : ℝ) :
    paretoCDF α x_m x ≤ 1 := by
  by_cases hx : x < x_m
  · simp [hx]
  · have hle : x_m ≤ x := not_lt.mp hx
    rw [paretoCDF_of_le α hle]
    exact sub_le_self 1 (Real.rpow_nonneg (div_nonneg hxm.le (lt_of_lt_of_le hxm hle).le) α)

/-- `paretoCDF α x_m` is monotone non-decreasing when `0 ≤ α` and `0 < x_m`. -/
theorem monotone_paretoCDF {α x_m : ℝ} (hα : 0 ≤ α) (hxm : 0 < x_m) :
    Monotone (paretoCDF α x_m) := by
  intro x y hxy
  by_cases hx : x < x_m <;> by_cases hy : y < x_m
  · simp [hx, hy]
  · rw [paretoCDF_of_lt α hx]; exact paretoCDF_nonneg hα hxm y
  · linarith
  · have hle_x : x_m ≤ x := not_lt.mp hx
    have hle_y : x_m ≤ y := not_lt.mp hy
    have hxpos : 0 < x := lt_of_lt_of_le hxm hle_x
    rw [paretoCDF_of_le α hle_x, paretoCDF_of_le α hle_y]
    exact sub_le_sub_left (Real.rpow_le_rpow (div_nonneg hxm.le (lt_of_lt_of_le hxpos hxy).le)
      (div_le_div_of_nonneg_left hxm.le hxpos hxy) hα) 1

/-- Explicit max-domain convergence for `Pareto(α, x_m)` (`α > 0`, `x_m > 0`) to the Fréchet
distribution with shape `ξ = 1 / α`. -/
theorem paretoCDF_max_tendsto {α x_m : ℝ} (hα : 0 < α) (hxm : 0 < x_m) (x : ℝ) :
    Tendsto
      (fun n : ℕ =>
        (paretoCDF α x_m
          (((x_m / α) * ((max n 1 : ℕ) : ℝ) ^ (1 / α)) * x +
            x_m * ((max n 1 : ℕ) : ℝ) ^ (1 / α))) ^ n)
      atTop (𝓝 (gevCDF (1 / α) 0 1 x)) := by
  have hξ : 0 < (1 : ℝ) / α := div_pos one_pos hα
  by_cases hx : 0 < 1 + (1 / α) * x
  · rw [gevCDF_of_pos_support hξ.ne' zero_lt_one (by simpa using hx)]
    refine (tendsto_pow_exp_neg_iff_mul_one_sub
      (Eventually.of_forall fun n =>
        ⟨paretoCDF_nonneg hα.le hxm _, paretoCDF_le_one hxm _⟩)).mpr ?_
    have hge : ∀ᶠ n : ℕ in atTop, (1 + (1 / α) * x)⁻¹ ≤ (n : ℝ) ^ (1 / α) :=
      ((tendsto_rpow_atTop hξ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
        (1 + (1 / α) * x)⁻¹
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hge] with n hn1 hge_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
    have hpow_pos : 0 < (n : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hn_pos (1 / α)
    have harg_eq :
        ((x_m / α) * ((max n 1 : ℕ) : ℝ) ^ (1 / α)) * x +
          x_m * ((max n 1 : ℕ) : ℝ) ^ (1 / α) =
          x_m * ((n : ℝ) ^ (1 / α) * (1 + (1 / α) * x)) := by rw [max_eq_left hn1]; ring
    have hprod_ge1 : 1 ≤ (n : ℝ) ^ (1 / α) * (1 + (1 / α) * x) := by
      have := mul_le_mul_of_nonneg_right hge_n hx.le; rwa [inv_mul_cancel₀ hx.ne'] at this
    have harg_ge : x_m ≤ x_m * ((n : ℝ) ^ (1 / α) * (1 + (1 / α) * x)) :=
      le_mul_of_one_le_right hxm.le hprod_ge1
    rw [harg_eq, paretoCDF_of_le α harg_ge, sub_sub_cancel]
    have hdiv_eq :
        x_m / (x_m * ((n : ℝ) ^ (1 / α) * (1 + (1 / α) * x))) =
          ((n : ℝ) ^ (1 / α) * (1 + (1 / α) * x))⁻¹ := by field_simp [hxm.ne']
    rw [hdiv_eq, Real.inv_rpow (mul_pos hpow_pos hx).le,
      Real.mul_rpow hpow_pos.le hx.le, ← Real.rpow_mul hn_pos.le]
    have hexp1 : (1 / α) * α = 1 := by field_simp [hα.ne']
    have hexp2 : (-1 : ℝ) / (1 / α) = -α := by field_simp [hα.ne']
    rw [hexp1, Real.rpow_one, sub_zero, div_one, hexp2, mul_inv, ← Real.rpow_neg hx.le]
    field_simp [hn_pos.ne']
  · have hxle : 1 + (1 / α) * x ≤ 0 := not_lt.mp hx
    rw [gevCDF_eq_zero_of_pos_shape hξ zero_lt_one (by simpa using hxle)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
    have hpow_pos : 0 < (n : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hn_pos (1 / α)
    have harg_eq :
        ((x_m / α) * ((max n 1 : ℕ) : ℝ) ^ (1 / α)) * x +
          x_m * ((max n 1 : ℕ) : ℝ) ^ (1 / α) =
          x_m * ((n : ℝ) ^ (1 / α) * (1 + (1 / α) * x)) := by rw [max_eq_left hn1]; ring
    have harg_le0 : x_m * ((n : ℝ) ^ (1 / α) * (1 + (1 / α) * x)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxm.le (mul_nonpos_of_nonneg_of_nonpos hpow_pos.le hxle)
    rw [harg_eq, paretoCDF_of_lt α (lt_of_le_of_lt harg_le0 hxm),
      zero_pow (Nat.one_le_iff_ne_zero.mp hn1)]

/-- Fréchet domain of attraction: every `Pareto(α, x_m)` distribution (`α > 0`, `x_m > 0`)
belongs to `D(G_{1/α})`. -/
theorem pareto_inMaxDomainOfAttraction {α x_m : ℝ} (hα : 0 < α) (hxm : 0 < x_m) :
    InMaxDomainOfAttraction (paretoCDF α x_m) (1 / α) := by
  refine ⟨fun n => (x_m / α) * ((max n 1 : ℕ) : ℝ) ^ (1 / α),
    fun n => x_m * ((max n 1 : ℕ) : ℝ) ^ (1 / α), fun n => ?_, paretoCDF_max_tendsto hα hxm⟩
  exact mul_pos (div_pos hxm hα)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right n 1))) _)

/-- Cumulative distribution function of the `Uniform(a, b)` distribution (`a < b`). -/
noncomputable def uniformCDF (a b x : ℝ) : ℝ :=
  if x ≤ a then 0 else if x ≤ b then (x - a) / (b - a) else 1

/-- Definitional unfolding lemma for `uniformCDF`. -/
theorem uniformCDF_def (a b x : ℝ) :
    uniformCDF a b x = if x ≤ a then 0 else if x ≤ b then (x - a) / (b - a) else 1 := by rfl

/-- For `x ≤ a`, `uniformCDF a b x = 0`. -/
@[simp]
theorem uniformCDF_of_le_left {a : ℝ} (b : ℝ) {x : ℝ} (hx : x ≤ a) :
    uniformCDF a b x = 0 := by simp [uniformCDF_def, hx]

/-- For `a < x ≤ b`, `uniformCDF a b x = (x - a) / (b - a)`. -/
theorem uniformCDF_of_mem_Ioc {a b x : ℝ} (hxa : a < x) (hxb : x ≤ b) :
    uniformCDF a b x = (x - a) / (b - a) := by simp [uniformCDF_def, not_le.mpr hxa, hxb]

/-- For `a < b` and `b ≤ x`, `uniformCDF a b x = 1`. -/
@[simp]
theorem uniformCDF_of_le_right {a b : ℝ} (hab : a < b) {x : ℝ} (hx : b ≤ x) :
    uniformCDF a b x = 1 := by
  have hxa : ¬ (x ≤ a) := not_le.mpr (lt_of_lt_of_le hab hx)
  by_cases hxb : x ≤ b
  · rcases le_antisymm hxb hx with rfl
    rw [uniformCDF_of_mem_Ioc hab le_rfl, div_self (sub_pos.mpr hab).ne']
  · simp [uniformCDF_def, hxa, hxb]

/-- `uniformCDF a b` is non-negative when `a < b`. -/
theorem uniformCDF_nonneg {a b : ℝ} (hab : a < b) (x : ℝ) :
    0 ≤ uniformCDF a b x := by
  by_cases hxa : x ≤ a
  · simp [hxa]
  · by_cases hxb : x ≤ b
    · rw [uniformCDF_of_mem_Ioc (not_le.mp hxa) hxb]
      exact div_nonneg (sub_nonneg.mpr (not_le.mp hxa).le) (sub_pos.mpr hab).le
    · rw [uniformCDF_of_le_right hab (not_le.mp hxb).le]; exact zero_le_one

/-- `uniformCDF a b` is bounded above by `1` when `a < b`. -/
theorem uniformCDF_le_one {a b : ℝ} (hab : a < b) (x : ℝ) :
    uniformCDF a b x ≤ 1 := by
  by_cases hxa : x ≤ a
  · simp [hxa]
  · by_cases hxb : x ≤ b
    · rw [uniformCDF_of_mem_Ioc (not_le.mp hxa) hxb, div_le_one (sub_pos.mpr hab)]
      exact sub_le_sub_right hxb a
    · rw [uniformCDF_of_le_right hab (not_le.mp hxb).le]

/-- `uniformCDF a b` is monotone non-decreasing when `a < b`. -/
theorem monotone_uniformCDF {a b : ℝ} (hab : a < b) : Monotone (uniformCDF a b) := by
  intro x y hxy
  by_cases hxa : x ≤ a
  · rw [uniformCDF_of_le_left b hxa]; exact uniformCDF_nonneg hab y
  · have hxgt : a < x := not_le.mp hxa
    have hygt : a < y := lt_of_lt_of_le hxgt hxy
    by_cases hyb : y ≤ b
    · rw [uniformCDF_of_mem_Ioc hxgt (le_trans hxy hyb), uniformCDF_of_mem_Ioc hygt hyb]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_pos.mpr hab).le
    · rw [uniformCDF_of_le_right hab (not_le.mp hyb).le]; exact uniformCDF_le_one hab x

/-- Explicit max-domain convergence for `Uniform(a, b)` (`a < b`) to the reversed Weibull
distribution with shape `ξ = -1`. -/
theorem uniformCDF_max_tendsto {a b : ℝ} (hab : a < b) (x : ℝ) :
    Tendsto
      (fun n : ℕ =>
        (uniformCDF a b
          (((b - a) / ((max n 1 : ℕ) : ℝ)) * x +
            (b - (b - a) / ((max n 1 : ℕ) : ℝ)))) ^ n)
      atTop (𝓝 (gevCDF (-1) 0 1 x)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hξ : (-1 : ℝ) ≠ 0 := by norm_num
  have hξneg : (-1 : ℝ) < 0 := by norm_num
  by_cases hx : 0 < 1 + (-1 : ℝ) * x
  · rw [gevCDF_of_pos_support hξ zero_lt_one (by simpa using hx)]
    refine (tendsto_pow_exp_neg_iff_mul_one_sub
      (Eventually.of_forall fun n =>
        ⟨uniformCDF_nonneg hab _, uniformCDF_le_one hab _⟩)).mpr ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 - x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
    have h1x_lt_n : 1 - x < n := lt_of_lt_of_le hN (Nat.cast_le.mpr hnN)
    have h1x_pos : 0 < 1 - x := by linarith
    have harg_eq :
        ((b - a) / ((max n 1 : ℕ) : ℝ)) * x + (b - (b - a) / ((max n 1 : ℕ) : ℝ)) =
          b - (b - a) * ((1 - x) / n) := by
      rw [max_eq_left hn1]
      ring
    have hfrac_lt1 : (1 - x) / n < 1 := (div_lt_one hn_pos).mpr h1x_lt_n
    have hfrac_pos : 0 < (1 - x) / n := div_pos h1x_pos hn_pos
    have harg_gt_a : a < b - (b - a) * ((1 - x) / n) := by nlinarith
    have harg_le_b : b - (b - a) * ((1 - x) / n) ≤ b := by nlinarith
    rw [harg_eq, uniformCDF_of_mem_Ioc harg_gt_a harg_le_b]
    have hval : 1 - (b - (b - a) * ((1 - x) / n) - a) / (b - a) = (1 - x) / n := by
      field_simp [hba.ne']
      ring
    rw [hval]
    have hexp : (-1 : ℝ) / (-1 : ℝ) = 1 := by norm_num
    rw [sub_zero, div_one, hexp, Real.rpow_one]
    field_simp [hn_pos.ne']
    ring
  · have hxle : 1 + (-1 : ℝ) * x ≤ 0 := not_lt.mp hx
    rw [gevCDF_eq_one_of_neg_shape hξneg zero_lt_one (by simpa using hxle)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn1)
    have harg_eq :
        ((b - a) / ((max n 1 : ℕ) : ℝ)) * x + (b - (b - a) / ((max n 1 : ℕ) : ℝ)) =
          b - (b - a) * ((1 - x) / n) := by
      rw [max_eq_left hn1]
      ring
    have harg_ge_b : b ≤ b - (b - a) * ((1 - x) / n) := by
      have h1x_le0 : 1 - x ≤ 0 := by linarith
      have hfrac_le0 : (1 - x) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1x_le0 hn_pos.le
      nlinarith
    rw [harg_eq, uniformCDF_of_le_right hab harg_ge_b, one_pow]

/-- Reversed Weibull domain of attraction: every `Uniform(a, b)` distribution (`a < b`)
belongs to `D(G_{-1})`. -/
theorem uniform_inMaxDomainOfAttraction {a b : ℝ} (hab : a < b) :
    InMaxDomainOfAttraction (uniformCDF a b) (-1) := by
  refine ⟨fun n => (b - a) / ((max n 1 : ℕ) : ℝ),
    fun n => b - (b - a) / ((max n 1 : ℕ) : ℝ), fun n => ?_,
    uniformCDF_max_tendsto hab⟩
  exact div_pos (sub_pos.mpr hab)
    (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right n 1)))

/-- Standard `Uniform(0, 1)` distribution belongs to `D(G_{-1})`. -/
theorem uniform01_inMaxDomainOfAttraction :
    InMaxDomainOfAttraction (uniformCDF 0 1) (-1) :=
  uniform_inMaxDomainOfAttraction zero_lt_one

/-- Self-attraction of the GEV family: for every `ξ, μ ∈ ℝ` and `0 < σ`, `gevCDF ξ μ σ`
belongs to `D(G_ξ)`. -/
theorem gevCDF_inMaxDomainOfAttraction (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    InMaxDomainOfAttraction (gevCDF ξ μ σ) ξ := by
  refine ⟨fun n => σ * gevNormScale ξ (max n 1),
    fun n => σ * gevNormLoc ξ 0 1 (max n 1) + μ, fun n => ?_, fun x => ?_⟩
  · exact mul_pos hσ (gevNormScale_pos ξ (lt_of_lt_of_le zero_lt_one (le_max_right n 1)))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have harg : (σ * gevNormScale ξ (max n 1)) * x + (σ * gevNormLoc ξ 0 1 (max n 1) + μ) =
        σ * (gevNormScale ξ n * x + gevNormLoc ξ 0 1 n) + μ := by
      rw [max_eq_left hn]
      ring
    rw [harg, gevCDF_standardized ξ μ hσ, add_sub_cancel_right,
      mul_div_cancel_left₀ _ hσ.ne',
      gevCDF_maxStable_explicit ξ 0 zero_lt_one (lt_of_lt_of_le zero_lt_one hn) x]

/-- Cumulative distribution function of the degenerate Dirac point mass at `c ∈ ℝ`. -/
noncomputable def diracCDF (c x : ℝ) : ℝ :=
  if x < c then 0 else 1

/-- Definitional unfolding lemma for `diracCDF`. -/
theorem diracCDF_def (c x : ℝ) : diracCDF c x = if x < c then 0 else 1 := by rfl

/-- Negative sharpness witness: a degenerate Dirac point-mass distribution does not belong to
the max-domain of attraction `D(G_ξ)` for any point `c ∈ ℝ` and any shape `ξ ∈ ℝ`. -/
theorem not_inMaxDomainOfAttraction_dirac (c ξ : ℝ) :
    ¬ InMaxDomainOfAttraction (diracCDF c) ξ := by
  rintro ⟨a, b, _, hgev⟩
  have h0 := hgev 0
  rw [gevCDF_at_loc ξ 0 zero_lt_one] at h0
  have he_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set ε : ℝ := min (Real.exp (-1)) (1 - Real.exp (-1))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ε (lt_min he_pos (by linarith))
  set n : ℕ := max N 1
  have hn_pos : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (le_max_right N 1)
  have hdist := hN n (le_max_left N 1)
  simp only [mul_zero, zero_add, Real.dist_eq, diracCDF_def] at hdist
  split_ifs at hdist with hb
  · rw [zero_pow hn_pos, zero_sub, abs_neg, abs_of_pos he_pos] at hdist
    linarith [min_le_left (Real.exp (-1)) (1 - Real.exp (-1))]
  · rw [one_pow, abs_of_pos (by linarith : 0 < 1 - Real.exp (-1))] at hdist
    linarith [min_le_right (Real.exp (-1)) (1 - Real.exp (-1))]

/-! ### Section 4: Generalized Pareto Distributions, Threshold Stability & Mean Excess -/

/-- Cumulative distribution function of the Pickands--Balkema--de Haan Generalized Pareto
distribution `GPD(ξ, σ)` with shape `ξ` and scale `σ`. -/
noncomputable def gpdCDF (ξ σ y : ℝ) : ℝ :=
  ProbabilityTheory.cdf (TauCeti.Probability.generalizedParetoMeasure σ ξ) y

/-- Survival function `1 - H_{ξ,σ}(y)` of the Generalized Pareto distribution `GPD(ξ, σ)`. -/
noncomputable def gpdSurvival (ξ σ y : ℝ) : ℝ := 1 - gpdCDF ξ σ y

/-- Canonical probability measure on `ℝ` for the Generalized Pareto distribution `GPD(ξ, σ)`. -/
noncomputable def gpdMeasure (ξ σ : ℝ) : Measure ℝ :=
  TauCeti.Probability.generalizedParetoMeasure σ ξ

/-- Mean-excess function `e(u) = E[X - u | X > u]` of `GPD(ξ, σ)` above threshold `u`. -/
noncomputable def gpdMeanExcess (ξ σ u : ℝ) : ℝ :=
  ∫ x, (x - u) ∂(ProbabilityTheory.cond (gpdMeasure ξ σ) (Set.Ioi u))

/-- Definitional relation `gpdSurvival ξ σ y = 1 - gpdCDF ξ σ y`. -/
theorem gpdSurvival_def (ξ σ y : ℝ) : gpdSurvival ξ σ y = 1 - gpdCDF ξ σ y := by rfl

/-- Definitional unfolding lemma for `gpdMeanExcess`. -/
theorem gpdMeanExcess_def (ξ σ u : ℝ) :
    gpdMeanExcess ξ σ u =
      ∫ x, (x - u) ∂(ProbabilityTheory.cond (gpdMeasure ξ σ) (Set.Ioi u)) := by rfl

/-- Unified closed-form expression for `gpdCDF` when `0 < σ`. -/
theorem gpdCDF_eq {σ : ℝ} (hσ : 0 < σ) (ξ y : ℝ) :
    gpdCDF ξ σ y =
      if y ≤ 0 then 0
      else if ξ = 0 then 1 - Real.exp (-y / σ)
      else if 0 < 1 + ξ * y / σ then 1 - (1 + ξ * y / σ) ^ (-1 / ξ)
      else 1 :=
  TauCeti.Probability.cdf_generalizedParetoMeasure_eq hσ ξ y

/-- For `y ≤ 0` and `0 < σ`, `gpdCDF ξ σ y = 0`. -/
@[simp]
theorem gpdCDF_of_nonpos {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) {y : ℝ} (hy : y ≤ 0) :
    gpdCDF ξ σ y = 0 :=
  TauCeti.Probability.cdf_generalizedParetoMeasure_of_nonpos hσ ξ hy

/-- For `0 < σ`, `gpdCDF ξ σ 0 = 0`. -/
theorem gpdCDF_at_zero {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) : gpdCDF ξ σ 0 = 0 :=
  gpdCDF_of_nonpos hσ ξ le_rfl

/-- At shape `ξ = 0`, `gpdCDF 0 σ y = 1 - exp (-y / σ)` for `0 ≤ y` and `0 < σ` (exponential). -/
theorem gpdCDF_zero_shape {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    gpdCDF 0 σ y = 1 - Real.exp (-y / σ) := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp [hσ]
  · rw [gpdCDF_eq hσ, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpos)),
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]

/-- For `0 < σ`, `ξ ≠ 0`, `0 ≤ y`, and `0 < 1 + ξ * y / σ`,
`gpdCDF ξ σ y = 1 - (1 + ξ * y / σ)^(-1/ξ)`. -/
theorem gpdCDF_of_ne_zero {ξ σ y : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hy : 0 ≤ y)
    (hw : 0 < 1 + ξ * y / σ) :
    gpdCDF ξ σ y = 1 - (1 + ξ * y / σ) ^ (-1 / ξ) :=
  TauCeti.Probability.cdf_generalizedParetoMeasure_of_shape_ne_zero hσ hξ hy hw

/-- For `0 < σ`, `ξ < 0`, and `-σ / ξ ≤ y`, `gpdCDF ξ σ y = 1`. -/
theorem gpdCDF_eq_one_of_neg {ξ σ y : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) (hy : -σ / ξ ≤ y) :
    gpdCDF ξ σ y = 1 :=
  TauCeti.Probability.cdf_generalizedParetoMeasure_eq_one_of_neg_div_le hσ hξ hy

/-- `gpdCDF` is non-negative everywhere. -/
theorem gpdCDF_nonneg (ξ σ y : ℝ) : 0 ≤ gpdCDF ξ σ y :=
  ProbabilityTheory.cdf_nonneg _ y

/-- `gpdCDF` is bounded above by `1` everywhere. -/
theorem gpdCDF_le_one (ξ σ y : ℝ) : gpdCDF ξ σ y ≤ 1 :=
  ProbabilityTheory.cdf_le_one _ y

/-- For `0 < σ` and `0 ≤ y`, `gpdCDF ξ σ y < 1 ↔ 0 < σ + ξ * y`. -/
theorem gpdCDF_lt_one_iff {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) (ξ : ℝ) :
    gpdCDF ξ σ y < 1 ↔ 0 < σ + ξ * y :=
  TauCeti.Probability.cdf_generalizedParetoMeasure_lt_one_iff hσ hy

/-- `gpdCDF ξ σ` is monotone non-decreasing on `ℝ`. -/
theorem monotone_gpdCDF (ξ σ : ℝ) : Monotone (gpdCDF ξ σ) :=
  ProbabilityTheory.monotone_cdf _

/-- For `0 < σ`, `gpdCDF ξ σ` is globally continuous on `ℝ`. -/
theorem continuous_gpdCDF {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) : Continuous (gpdCDF ξ σ) :=
  TauCeti.Probability.continuous_cdf_generalizedParetoMeasure hσ ξ

/-- Lower tail limit: `gpdCDF ξ σ y → 0` as `y → -∞`. -/
theorem tendsto_gpdCDF_atBot (ξ σ : ℝ) : Tendsto (gpdCDF ξ σ) atBot (𝓝 0) :=
  ProbabilityTheory.tendsto_cdf_atBot _

/-- Upper tail limit: for `0 < σ`, `gpdCDF ξ σ y → 1` as `y → +∞`. -/
theorem tendsto_gpdCDF_atTop (ξ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (gpdCDF ξ σ) atTop (𝓝 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.generalizedParetoMeasure σ ξ) :=
    TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure hσ ξ
  exact ProbabilityTheory.tendsto_cdf_atTop _

/-- Unified closed-form expression for `gpdSurvival` when `0 < σ`. -/
theorem gpdSurvival_eq {σ : ℝ} (hσ : 0 < σ) (ξ y : ℝ) :
    gpdSurvival ξ σ y =
      if y ≤ 0 then 1
      else if ξ = 0 then Real.exp (-y / σ)
      else if 0 < 1 + ξ * y / σ then (1 + ξ * y / σ) ^ (-1 / ξ)
      else 0 := by
  rw [gpdSurvival_def, gpdCDF_eq hσ]; split_ifs <;> ring

/-- For `y ≤ 0` and `0 < σ`, `gpdSurvival ξ σ y = 1`. -/
@[simp]
theorem gpdSurvival_of_nonpos {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) {y : ℝ} (hy : y ≤ 0) :
    gpdSurvival ξ σ y = 1 := by
  rw [gpdSurvival_def, gpdCDF_of_nonpos hσ ξ hy, sub_zero]

/-- For `0 < σ`, `gpdSurvival ξ σ 0 = 1`. -/
theorem gpdSurvival_at_zero {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) : gpdSurvival ξ σ 0 = 1 :=
  gpdSurvival_of_nonpos hσ ξ le_rfl

/-- At shape `ξ = 0`, `gpdSurvival 0 σ y = exp (-y / σ)` for `0 ≤ y` and `0 < σ`. -/
theorem gpdSurvival_zero_shape {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    gpdSurvival 0 σ y = Real.exp (-y / σ) := by
  rw [gpdSurvival_def, gpdCDF_zero_shape hσ hy, sub_sub_cancel]

/-- For `0 < σ`, `ξ ≠ 0`, `0 ≤ y`, and `0 < 1 + ξ * y / σ`,
`gpdSurvival ξ σ y = (1 + ξ * y / σ)^(-1/ξ)`. -/
theorem gpdSurvival_of_ne_zero {ξ σ y : ℝ} (hσ : 0 < σ) (hξ : ξ ≠ 0) (hy : 0 ≤ y)
    (hw : 0 < 1 + ξ * y / σ) :
    gpdSurvival ξ σ y = (1 + ξ * y / σ) ^ (-1 / ξ) := by
  rw [gpdSurvival_def, gpdCDF_of_ne_zero hσ hξ hy hw, sub_sub_cancel]

/-- For `0 < σ`, `ξ < 0`, and `-σ / ξ ≤ y`, `gpdSurvival ξ σ y = 0`. -/
theorem gpdSurvival_eq_zero_of_neg {ξ σ y : ℝ} (hσ : 0 < σ) (hξ : ξ < 0) (hy : -σ / ξ ≤ y) :
    gpdSurvival ξ σ y = 0 := by
  rw [gpdSurvival_def, gpdCDF_eq_one_of_neg hσ hξ hy, sub_self]

/-- `gpdSurvival` is non-negative everywhere. -/
theorem gpdSurvival_nonneg (ξ σ y : ℝ) : 0 ≤ gpdSurvival ξ σ y :=
  sub_nonneg.mpr (gpdCDF_le_one ξ σ y)

/-- `gpdSurvival` is bounded above by `1` everywhere. -/
theorem gpdSurvival_le_one (ξ σ y : ℝ) : gpdSurvival ξ σ y ≤ 1 :=
  sub_le_self 1 (gpdCDF_nonneg ξ σ y)

/-- For `0 < σ` and `0 ≤ y`, `0 < gpdSurvival ξ σ y ↔ 0 < σ + ξ * y`. -/
theorem gpdSurvival_pos_iff {σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) (ξ : ℝ) :
    0 < gpdSurvival ξ σ y ↔ 0 < σ + ξ * y := by
  rw [gpdSurvival_def, sub_pos]; exact gpdCDF_lt_one_iff hσ hy ξ

/-- `gpdSurvival ξ σ` is antitone (non-increasing) on `ℝ`. -/
theorem antitone_gpdSurvival (ξ σ : ℝ) : Antitone (gpdSurvival ξ σ) :=
  fun _ _ hxy => sub_le_sub_left (monotone_gpdCDF ξ σ hxy) 1

/-- For `0 < σ`, `gpdSurvival ξ σ` is globally continuous on `ℝ`. -/
theorem continuous_gpdSurvival {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) : Continuous (gpdSurvival ξ σ) :=
  continuous_const.sub (continuous_gpdCDF hσ ξ)

/-- Continuity of `gpdSurvival` in the shape parameter at `ξ = 0`. -/
theorem tendsto_gpdSurvival_shape_zero {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    Tendsto (fun ξ : ℝ => gpdSurvival ξ σ y) (𝓝 0) (𝓝 (gpdSurvival 0 σ y)) := by
  by_cases hy : y ≤ 0
  · rw [gpdSurvival_of_nonpos hσ 0 hy]
    have heq : (fun ξ : ℝ => gpdSurvival ξ σ y) = fun _ => 1 :=
      funext fun ξ => gpdSurvival_of_nonpos hσ ξ hy
    rw [heq]; exact tendsto_const_nhds
  · have hypos : 0 < y := not_le.mp hy
    refine tendsto_nhds_of_tendsto_nhdsWithin_ne ?_
    have hpos : ∀ᶠ ξ : ℝ in 𝓝[≠] 0, 0 < 1 + ξ * (y / σ) := by
      have hcont : ContinuousAt (fun ξ : ℝ => 1 + ξ * (y / σ)) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hcont.eventually (Ioi_mem_nhds (by norm_num)))
    have hmain := tendsto_one_add_mul_rpow_neg_inv_zero (y / σ)
    rw [gpdSurvival_zero_shape hσ hypos.le, neg_div]
    refine hmain.congr' ?_
    filter_upwards [hpos, self_mem_nhdsWithin] with ξ hξpos hξne
    have hξpos' : 0 < 1 + ξ * y / σ := by simpa [mul_div_assoc] using hξpos
    rw [gpdSurvival_of_ne_zero hσ hξne hypos.le hξpos', mul_div_assoc]

/-- Continuity of `gpdCDF` in the shape parameter at `ξ = 0`. -/
theorem tendsto_gpdCDF_shape_zero {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    Tendsto (fun ξ : ℝ => gpdCDF ξ σ y) (𝓝 0) (𝓝 (gpdCDF 0 σ y)) := by
  have heq : (fun ξ : ℝ => gpdCDF ξ σ y) = fun ξ : ℝ => 1 - gpdSurvival ξ σ y := by
    ext ξ; rw [gpdSurvival_def]; ring
  rw [heq, show gpdCDF 0 σ y = 1 - gpdSurvival 0 σ y by rw [gpdSurvival_def]; ring]
  exact tendsto_const_nhds.sub (tendsto_gpdSurvival_shape_zero hσ y)

/-- Exact exponential link between the standard GEV CDF and the unit-scale GPD survival
function on `[0, ∞)`: `G_{ξ,0,1}(y) = exp (-H̄_{ξ,1}(y))` for all `y ≥ 0`. -/
theorem gevCDF_eq_exp_neg_gpdSurvival (ξ : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    gevCDF ξ 0 1 y = Real.exp (-gpdSurvival ξ 1 y) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [gevCDF_zero 0 zero_lt_one y, gpdSurvival_zero_shape zero_lt_one hy, sub_zero, div_one,
      div_one]
  · by_cases hw : 0 < 1 + ξ * y
    · rw [gevCDF_of_pos_support hξ zero_lt_one (by simpa using hw),
        gpdSurvival_of_ne_zero zero_lt_one hξ hy (by simpa using hw), sub_zero, div_one, div_one]
    · have hwle : 1 + ξ * y ≤ 0 := not_lt.mp hw
      have hξneg : ξ < 0 := by rcases lt_or_gt_of_ne hξ with h | h <;> [exact h; nlinarith]
      have hy_ge : -1 / ξ ≤ y := by rw [div_le_iff_of_neg hξneg]; linarith
      rw [gevCDF_eq_one_of_neg_shape hξneg zero_lt_one (by simpa using hwle),
        gpdSurvival_eq_zero_of_neg zero_lt_one hξneg hy_ge, neg_zero, Real.exp_zero]

/-- Location-scale GEV--GPD link: for `0 < σ` and `μ ≤ x`,
`G_{ξ,μ,σ}(x) = exp (-H̄_{ξ,σ}(x - μ))`. -/
theorem gevCDF_eq_exp_neg_gpdSurvival_scale (ξ μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ}
    (hx : μ ≤ x) :
    gevCDF ξ μ σ x = Real.exp (-gpdSurvival ξ σ (x - μ)) := by
  have hhy : 0 ≤ (x - μ) / σ := div_nonneg (sub_nonneg.mpr hx) hσ.le
  rw [gevCDF_standardized ξ μ hσ x, gevCDF_eq_exp_neg_gpdSurvival ξ hhy]
  congr 2
  by_cases hξ : ξ = 0
  · subst hξ
    rw [gpdSurvival_zero_shape zero_lt_one hhy, gpdSurvival_zero_shape hσ (sub_nonneg.mpr hx)]
    congr 1
    ring
  · by_cases hw : 0 < 1 + ξ * ((x - μ) / σ)
    · have hw1 : 0 < 1 + ξ * ((x - μ) / σ) / 1 := by simpa using hw
      have hwσ : 0 < 1 + ξ * (x - μ) / σ := by simpa [mul_div_assoc] using hw
      rw [gpdSurvival_of_ne_zero zero_lt_one hξ hhy hw1,
        gpdSurvival_of_ne_zero hσ hξ (sub_nonneg.mpr hx) hwσ]
      simp [mul_div_assoc]
    · have hwle : 1 + ξ * ((x - μ) / σ) ≤ 0 := not_lt.mp hw
      have hξneg : ξ < 0 := by
        rcases lt_or_gt_of_ne hξ with h | h
        · exact h
        · nlinarith
      have h1 : -1 / ξ ≤ (x - μ) / σ := by rw [div_le_iff_of_neg hξneg]; linarith
      have h2 : -σ / ξ ≤ x - μ := by
        rw [div_le_iff_of_neg hξneg]
        have hmul := mul_le_mul_of_nonneg_right hwle hσ.le
        have hsimp : (1 + ξ * ((x - μ) / σ)) * σ = σ + (x - μ) * ξ := by
          field_simp [hσ.ne']
        linarith
      rw [gpdSurvival_eq_zero_of_neg zero_lt_one hξneg h1,
        gpdSurvival_eq_zero_of_neg hσ hξneg h2]

/-- For `0 < σ`, `gpdMeasure ξ σ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_gpdMeasure (ξ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IsProbabilityMeasure (gpdMeasure ξ σ) :=
  TauCeti.Probability.isProbabilityMeasure_generalizedParetoMeasure hσ ξ

/-- For `0 < σ`, measure of `(-∞, y]` under `gpdMeasure ξ σ` equals `gpdCDF ξ σ y`. -/
theorem gpdMeasure_real_Iic (ξ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    (gpdMeasure ξ σ).real (Set.Iic y) = gpdCDF ξ σ y := by
  have : IsProbabilityMeasure (gpdMeasure ξ σ) := isProbabilityMeasure_gpdMeasure ξ hσ
  exact (ProbabilityTheory.cdf_eq_real (gpdMeasure ξ σ) y).symm

/-- For `0 < σ`, measure of `(y, +∞)` under `gpdMeasure ξ σ` equals `gpdSurvival ξ σ y`. -/
theorem gpdMeasure_real_Ioi (ξ : ℝ) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    (gpdMeasure ξ σ).real (Set.Ioi y) = gpdSurvival ξ σ y := by
  have : IsProbabilityMeasure (gpdMeasure ξ σ) := isProbabilityMeasure_gpdMeasure ξ hσ
  have huniv : (gpdMeasure ξ σ).real Set.univ = 1 := by
    simp only [MeasureTheory.measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [← Set.compl_Iic, MeasureTheory.measureReal_compl measurableSet_Iic, huniv,
    gpdMeasure_real_Iic ξ hσ y, gpdSurvival_def]

/-- Scale equivariance of `gpdMeasure`: multiplying by `c > 0` scales `σ` to `c * σ`. -/
theorem gpdMeasure_map_mul (ξ σ : ℝ) {c : ℝ} (hc : 0 < c) :
    (gpdMeasure ξ σ).map (c * ·) = gpdMeasure ξ (c * σ) :=
  TauCeti.Probability.map_mul_generalizedParetoMeasure hc σ ξ

/-- Pickands--Balkema--de Haan threshold stability: for `0 < σ`, `0 ≤ u`, `0 < σ + ξ * u`, and
`0 ≤ y`, conditioning `GPD(ξ, σ)` on exceeding `u` yields `GPD(ξ, σ + ξ * u)`. -/
theorem generalizedPareto_thresholdStability {ξ σ u y : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hσu : 0 < σ + ξ * u) (hy : 0 ≤ y) :
    gpdSurvival ξ σ (u + y) / gpdSurvival ξ σ u = gpdSurvival ξ (σ + ξ * u) y := by
  by_cases hξ : ξ = 0
  · subst hξ
    have hσu_eq : σ + 0 * u = σ := by ring
    rw [hσu_eq, gpdSurvival_zero_shape hσ (add_nonneg hu hy), gpdSurvival_zero_shape hσ hu,
      gpdSurvival_zero_shape hσ hy, ← Real.exp_sub]
    congr 1; field_simp [hσ.ne']; ring
  · have hwu : 0 < 1 + ξ * u / σ := by
      rw [show 1 + ξ * u / σ = (σ + ξ * u) / σ by field_simp [hσ.ne']]; exact div_pos hσu hσ
    have hfact : 1 + ξ * (u + y) / σ = (1 + ξ * u / σ) * (1 + ξ * y / (σ + ξ * u)) := by
      field_simp [hσ.ne', hσu.ne']; ring
    by_cases hwy : 0 < 1 + ξ * y / (σ + ξ * u)
    · have hwuy : 0 < 1 + ξ * (u + y) / σ := by rw [hfact]; exact mul_pos hwu hwy
      rw [gpdSurvival_of_ne_zero hσ hξ (add_nonneg hu hy) hwuy, gpdSurvival_of_ne_zero hσ hξ hu hwu,
        gpdSurvival_of_ne_zero hσu hξ hy hwy, hfact, Real.mul_rpow hwu.le hwy.le]
      have hpos : (1 + ξ * u / σ) ^ (-1 / ξ) ≠ 0 := (Real.rpow_pos_of_pos hwu _).ne'
      field_simp [hpos]
    · have hwyle : 1 + ξ * y / (σ + ξ * u) ≤ 0 := not_lt.mp hwy
      have hξneg : ξ < 0 := by
        rcases lt_or_gt_of_ne hξ with h | h
        · exact h
        · have : 0 ≤ ξ * y / (σ + ξ * u) := div_nonneg (mul_nonneg h.le hy) hσu.le; linarith
      have hsum : σ + ξ * u + ξ * y ≤ 0 := by
        have h1 := mul_le_mul_of_nonneg_right hwyle hσu.le
        have h2 : (1 + ξ * y / (σ + ξ * u)) * (σ + ξ * u) = σ + ξ * u + ξ * y := by
          field_simp [hσu.ne']
        linarith
      rw [gpdSurvival_eq_zero_of_neg hσ hξneg (by rw [div_le_iff_of_neg hξneg]; linarith),
        gpdSurvival_eq_zero_of_neg hσu hξneg (by rw [div_le_iff_of_neg hξneg]; linarith), zero_div]

/-- Exact conditional-measure pushforward stability of the Generalized Pareto distribution:
conditioning `gpdMeasure ξ σ` on `Ioi u` and shifting by `x ↦ x - u` equals
`gpdMeasure ξ (σ + ξ * u)`. -/
theorem generalizedPareto_condMeasure_excess {ξ σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hσu : 0 < σ + ξ * u) :
    (ProbabilityTheory.cond (gpdMeasure ξ σ) (Set.Ioi u)).map (fun x => x - u) =
      gpdMeasure ξ (σ + ξ * u) :=
  TauCeti.Probability.map_sub_cond_generalizedParetoMeasure hσ hu hσu

/-- Exact integrability criterion for the identity on `gpdMeasure ξ σ` (`0 < σ`):
`Integrable id (gpdMeasure ξ σ) ↔ ξ < 1`. -/
theorem integrable_id_gpdMeasure_iff {ξ σ : ℝ} (hσ : 0 < σ) :
    Integrable id (gpdMeasure ξ σ) ↔ ξ < 1 :=
  TauCeti.Probability.integrable_id_generalizedParetoMeasure_iff hσ

/-- Mean of the Generalized Pareto distribution `GPD(ξ, σ)` for `0 < σ` and `ξ < 1`:
`E[X] = σ / (1 - ξ)`. -/
theorem generalizedPareto_mean_eq {ξ σ : ℝ} (hσ : 0 < σ) (hξ : ξ < 1) :
    ∫ x, x ∂(gpdMeasure ξ σ) = σ / (1 - ξ) :=
  TauCeti.Probability.integral_id_generalizedParetoMeasure hσ hξ

/-- Affine mean-excess linearity of the Generalized Pareto distribution:
for `0 < σ`, `ξ < 1`, `0 ≤ u`, and `0 < σ + ξ * u`,
`E[X - u | X > u] = (σ + ξ * u) / (1 - ξ)`. -/
theorem generalizedPareto_meanExcess_linear {ξ σ u : ℝ} (hσ : 0 < σ) (hξ : ξ < 1)
    (hu : 0 ≤ u) (hσu : 0 < σ + ξ * u) :
    gpdMeanExcess ξ σ u = (σ + ξ * u) / (1 - ξ) := by
  rw [gpdMeanExcess_def]
  have hmap :
      ∫ x, (x - u) ∂(ProbabilityTheory.cond (gpdMeasure ξ σ) (Set.Ioi u)) =
        ∫ y, y ∂((ProbabilityTheory.cond (gpdMeasure ξ σ) (Set.Ioi u)).map (fun x => x - u)) :=
    (MeasureTheory.integral_map (by fun_prop) aestronglyMeasurable_id).symm
  rw [hmap, generalizedPareto_condMeasure_excess hσ hu hσu]
  exact generalizedPareto_mean_eq hσu hξ

/-- Constant mean-excess property (memorylessness of the exponential distribution) at `ξ = 0`:
for `0 < σ` and `0 ≤ u`, `gpdMeanExcess 0 σ u = σ`. -/
theorem generalizedPareto_meanExcess_zero_shape {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) :
    gpdMeanExcess 0 σ u = σ := by
  have hσu : 0 < σ + 0 * u := by simpa using hσ
  simpa using generalizedPareto_meanExcess_linear hσ (by norm_num : (0 : ℝ) < 1) hu hσu

/-- Sharpness witness for the first-moment threshold `ξ < 1`: when `1 ≤ ξ` and `0 < σ`,
the identity is not integrable with respect to `gpdMeasure ξ σ`. -/
theorem not_integrable_id_gpdMeasure_of_one_le {ξ σ : ℝ} (hσ : 0 < σ) (hξ : 1 ≤ ξ) :
    ¬ Integrable id (gpdMeasure ξ σ) :=
  (integrable_id_gpdMeasure_iff hσ).not.mpr (not_lt.mpr hξ)

/-- Second raw moment of `GPD(ξ, σ)` for `0 < σ` and `2 * ξ < 1`:
`E[X^2] = 2 * σ^2 / ((1 - ξ) * (1 - 2 * ξ))`. -/
theorem generalizedPareto_secondMoment_eq {ξ σ : ℝ} (hσ : 0 < σ) (hξ : 2 * ξ < 1) :
    ∫ x, x ^ 2 ∂(gpdMeasure ξ σ) = 2 * σ ^ 2 / ((1 - ξ) * (1 - 2 * ξ)) :=
  TauCeti.Probability.integral_sq_generalizedParetoMeasure hσ hξ

end Dynamics.AnosovBlackwellExtreme
