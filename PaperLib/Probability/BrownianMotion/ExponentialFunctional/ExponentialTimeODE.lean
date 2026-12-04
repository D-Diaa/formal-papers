module

public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Exponential-Time Laplace ODE Kernel and Maximum Principle for Yor's Functional

This module develops the analytic ODE infrastructure for the exponential-time Laplace transform of
Yor's exponential functional `expBrownianFunctional μ B` of drifted Brownian motion under standard
Lean axioms:

1. An elementary interior maximum principle on `(0, ∞)` guaranteeing uniqueness of bounded solutions
   to the degenerate elliptic ODE `2 λ² D''(λ) + 2 (μ + 1) λ D'(λ) - (α + 2 λ) D(λ) = 0` vanishing
   at `0⁺` and `∞`.
2. The Bessel-type kernel `besselLaplaceKernel` and Beta–Gamma mixture family
   `betaGammaLaplaceDeriv`, together with their derivatives, inhomogeneous ODE, and boundary limits
   at `0⁺` and `∞`.
3. The exponential-time Laplace transform family `expTimeLaplaceDeriv` of `2 A_t^(μ)`, its
   all-order differentiation under the integral sign, uniform factorial bounds
   `|λ^k U_α^(k)(λ)| ≤ k!`, and boundary limits at `0⁺` and `∞`.

## Main declarations

* `PaperLib.ProbabilityTheory.expTimeODE_eq_zero`: interior maximum principle on `(0, ∞)` for the
  homogeneous exponential-time Laplace ODE.
* `PaperLib.ProbabilityTheory.besselLaplaceKernel`,
  `PaperLib.ProbabilityTheory.besselLaplaceKernel_def`,
  `PaperLib.ProbabilityTheory.betaGammaLaplaceDeriv`,
  `PaperLib.ProbabilityTheory.betaGammaLaplaceDeriv_def`:
  Bessel-type kernel and Beta–Gamma mixture Laplace transform derivatives.
* `PaperLib.ProbabilityTheory.hasDerivAt_betaGammaLaplaceDeriv`,
  `PaperLib.ProbabilityTheory.betaGammaLaplace_ode`,
  `PaperLib.ProbabilityTheory.tendsto_betaGammaLaplace_zero`,
  `PaperLib.ProbabilityTheory.tendsto_betaGammaLaplace_atTop`:
  smoothness, inhomogeneous ODE, and boundary limits of the Beta–Gamma mixture.
* `PaperLib.ProbabilityTheory.expFunctionalLaplaceDeriv`,
  `PaperLib.ProbabilityTheory.expFunctionalLaplaceDeriv_def`,
  `PaperLib.ProbabilityTheory.expTimeLaplaceDeriv`,
  `PaperLib.ProbabilityTheory.expTimeLaplaceDeriv_def`:
  fixed-time and exponential-time Laplace transform derivatives of `2 * expBrownianFunctional μ B`.
* `PaperLib.ProbabilityTheory.continuous_expFunctionalLaplaceDeriv`,
  `PaperLib.ProbabilityTheory.continuousOn_expFunctionalLaplace_prod`,
  `PaperLib.ProbabilityTheory.integrableOn_exp_mul_expFunctionalLaplaceDeriv`,
  `PaperLib.ProbabilityTheory.hasDerivAt_expTimeLaplaceDeriv`,
  `PaperLib.ProbabilityTheory.abs_pow_mul_expTimeLaplaceDeriv_le`,
  `PaperLib.ProbabilityTheory.tendsto_expTimeLaplace_zero`,
  `PaperLib.ProbabilityTheory.tendsto_expTimeLaplace_atTop`:
  continuity, integrability, derivatives, uniform bounds, and boundary limits of the
  exponential-time Laplace transform.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Nat

namespace PaperLib.ProbabilityTheory

/-! ### 1. Elementary Bounds and Interior Maximum Principle on `(0, ∞)` -/

section MaximumPrinciple

private lemma pow_mul_exp_neg_le_factorial {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    u ^ k * Real.exp (-u) ≤ (k ! : ℝ) := by
  have h1 : u ^ k / (k ! : ℝ) ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu k
  have hfact : (0 : ℝ) < (k ! : ℝ) := by positivity
  have hexp : (0 : ℝ) < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg]
  calc u ^ k * (Real.exp u)⁻¹
      = (k ! : ℝ) * ((u ^ k / (k ! : ℝ)) * (Real.exp u)⁻¹) := by field_simp
    _ ≤ (k ! : ℝ) * (Real.exp u * (Real.exp u)⁻¹) := by gcongr
    _ = (k ! : ℝ) := by field_simp

private lemma one_sub_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), by linarith [Real.add_one_le_exp (-x)]⟩

private lemma abs_exp_neg_sub_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1 + x| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (-x)])]
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
  have hg_deriv (t : ℝ) : HasDerivAt g (t + Real.exp (-t) - 1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - 1 + s) (-Real.exp (-t) + 1) t :=
      (h2.sub_const 1).add (hasDerivAt_id t)
    convert h1.sub h3 using 1; ring
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hg_deriv t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have h0 : g 0 ≤ g x := hmono (mem_Ici.mpr le_rfl) hx hx
  dsimp only [g] at h0
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, sub_self,
    add_zero] at h0
  linarith

private lemma second_deriv_nonpos_of_isLocalMax {D D₁ D₂ : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax D x₀) (hD : ∀ᶠ x in 𝓝 x₀, HasDerivAt D (D₁ x) x)
    (hD₁ : HasDerivAt D₁ (D₂ x₀) x₀) : D₂ x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hzero : D₁ x₀ = 0 := hmax.hasDerivAt_eq_zero hD.self_of_nhds
  have hslope : Tendsto (fun x ↦ (x - x₀)⁻¹ * (D₁ x - D₁ x₀)) (𝓝[≠] x₀) (𝓝 (D₂ x₀)) :=
    hD₁.tendsto_slope.congr fun x ↦ by simp [slope_def_field, div_eq_inv_mul]
  have hpos_right : ∀ᶠ x in 𝓝[>] x₀, 0 < D₁ x := by
    have h2 : ∀ᶠ x in 𝓝[>] x₀, 0 < (x - x₀)⁻¹ * (D₁ x - D₁ x₀) :=
      (hslope.eventually (lt_mem_nhds hpos)).filter_mono
        (nhdsWithin_mono x₀ (s := Ioi x₀) (t := {x₀}ᶜ) fun _ hx ↦ ne_of_gt hx)
    filter_upwards [h2, self_mem_nhdsWithin] with x hx hgt
    rw [hzero, sub_zero] at hx
    exact pos_of_mul_pos_right hx (inv_pos.mpr (sub_pos.mpr hgt)).le
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hD.and hmax)
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hpos_right
  set η : ℝ := min δ₁ ε / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt_δ₁ : η < δ₁ := by dsimp only [η]; linarith [min_le_left δ₁ ε]
  have hη_lt_ε : η < ε := by dsimp only [η]; linarith [min_le_right δ₁ ε]
  have hcont : ContinuousOn D (Icc x₀ (x₀ + η)) := fun x hx ↦
    (hδ₁ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2])).1
      |>.continuousAt.continuousWithinAt
  have hderiv_Ioo : ∀ x ∈ Ioo x₀ (x₀ + η), HasDerivAt D (D₁ x) x := fun x hx ↦
    (hδ₁ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]; linarith [hx.2])).1
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope D D₁ (by linarith : x₀ < x₀ + η) hcont hderiv_Ioo
  have hc_pos : 0 < D₁ c := hε ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc_mem.1.le)]; linarith [hc_mem.2]), hc_mem.1⟩
  have hle : D (x₀ + η) ≤ D x₀ := (hδ₁ (by
    rw [Real.dist_eq, show x₀ + η - x₀ = η by ring, abs_of_pos hη_pos]; exact hη_lt_δ₁)).2
  have hslope_le : (D (x₀ + η) - D x₀) / ((x₀ + η) - x₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  linarith

private lemma ode_max_principle_nonpos {α μ : ℝ} (hα : 0 < α) {D D₁ D₂ : ℝ → ℝ}
    (hD : ∀ x > 0, HasDerivAt D (D₁ x) x) (hD₁ : ∀ x > 0, HasDerivAt D₁ (D₂ x) x)
    (hode : ∀ x > 0, 2 * x ^ 2 * D₂ x + 2 * (μ + 1) * x * D₁ x - (α + 2 * x) * D x = 0)
    (hzero : Tendsto D (𝓝[>] 0) (𝓝 0)) (hinf : Tendsto D atTop (𝓝 0)) :
    ∀ x > 0, D x ≤ 0 := by
  intro xstar hxstar
  by_contra hpos
  push Not at hpos
  set m : ℝ := D xstar / 2
  have hm : 0 < m := half_pos hpos
  obtain ⟨c₀, hc₀_pos, hc₀⟩ : ∃ c₀ > 0, ∀ x ∈ Ioo 0 c₀, D x < m := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hzero.eventually (gt_mem_nhds hm))
    exact ⟨δ, hδ_pos, fun x hx ↦ hδ ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2), hx.1⟩⟩
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.mp (hinf.eventually (gt_mem_nhds hm))
  set c : ℝ := min (c₀ / 2) (xstar / 2)
  set d : ℝ := max (d₀ + 1) (xstar + 1)
  have hc_pos : 0 < c := lt_min (half_pos hc₀_pos) (half_pos hxstar)
  have hc_lt_x : c < xstar := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hxstar)
  have hc_lt_c₀ : c < c₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hc₀_pos)
  have hx_lt_d : xstar < d := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hd₀_le_d : d₀ ≤ d := le_trans (by linarith) (le_max_left _ _)
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨xstar, hc_lt_x.le, hx_lt_d.le⟩
    (fun x hx ↦ (hD x (lt_of_lt_of_le hc_pos hx.1)).continuousAt.continuousWithinAt)
  have hx₀_ge : D xstar ≤ D x₀ := hx₀_max ⟨hc_lt_x.le, hx_lt_d.le⟩
  have hx₀_gt_m : m < D x₀ := by dsimp only [m]; linarith
  have hx₀_Ioo : x₀ ∈ Ioo c d :=
    ⟨lt_of_le_of_ne hx₀_mem.1 (by rintro rfl; linarith [hc₀ c ⟨hc_pos, hc_lt_c₀⟩]),
     lt_of_le_of_ne hx₀_mem.2 (by rintro rfl; linarith [hd₀ d hd₀_le_d])⟩
  have hx₀_pos : 0 < x₀ := lt_trans hc_pos hx₀_Ioo.1
  have hloc : IsLocalMax D x₀ := hx₀_max.isLocalMax (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)
  have hD₁_zero : D₁ x₀ = 0 := hloc.hasDerivAt_eq_zero (hD x₀ hx₀_pos)
  have hD₂_nonpos : D₂ x₀ ≤ 0 := second_deriv_nonpos_of_isLocalMax hloc
    (Filter.Eventually.mono (Ioi_mem_nhds hx₀_pos) fun x hx ↦ hD x hx) (hD₁ x₀ hx₀_pos)
  have hode_x₀ := hode x₀ hx₀_pos
  rw [hD₁_zero, mul_zero, add_zero] at hode_x₀
  have hterm1 : 2 * x₀ ^ 2 * D₂ x₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hD₂_nonpos
  have hterm2 : 0 < (α + 2 * x₀) * D x₀ := mul_pos (by linarith) (lt_trans hm hx₀_gt_m)
  linarith

/-- **Interior maximum principle on `(0, ∞)`** for the homogeneous exponential-time Laplace ODE:
any `C²` function `D` on `(0, ∞)` satisfying
`2 x² D''(x) + 2 (μ + 1) x D'(x) - (α + 2 x) D(x) = 0` (`α > 0`) and vanishing as `x → 0⁺` and
`x → ∞` vanishes identically on `(0, ∞)`. -/
theorem expTimeODE_eq_zero {α μ : ℝ} (hα : 0 < α) {D D₁ D₂ : ℝ → ℝ}
    (hD : ∀ x > 0, HasDerivAt D (D₁ x) x) (hD₁ : ∀ x > 0, HasDerivAt D₁ (D₂ x) x)
    (hode : ∀ x > 0, 2 * x ^ 2 * D₂ x + 2 * (μ + 1) * x * D₁ x - (α + 2 * x) * D x = 0)
    (hzero : Tendsto D (𝓝[>] 0) (𝓝 0)) (hinf : Tendsto D atTop (𝓝 0)) :
    ∀ x > 0, D x = 0 := by
  have hle := ode_max_principle_nonpos (μ := μ) hα hD hD₁ hode hzero hinf
  have hge := ode_max_principle_nonpos (μ := μ) (D := fun x ↦ -D x) (D₁ := fun x ↦ -D₁ x)
    (D₂ := fun x ↦ -D₂ x) hα (fun x hx ↦ (hD x hx).neg) (fun x hx ↦ (hD₁ x hx).neg)
    (fun x hx ↦ by linarith [hode x hx]) (by simpa using hzero.neg) (by simpa using hinf.neg)
  intro x hx; linarith [hle x hx, hge x hx]

end MaximumPrinciple

/-! ### 2. Bessel-Type Kernel `K_a` and Beta-Gamma Mixture `V_α` -/

section BetaGammaMixture

private lemma rpow_mul_exp_neg_sub_div_le (p : ℝ) {c : ℝ} (hc : 0 < c) (k : ℕ)
    {g : ℝ} (hg : 0 < g) :
    g ^ p * Real.exp (-g - c / g) ≤ ((k ! : ℝ) / c ^ k) * (g ^ (p + k) * Real.exp (-g)) := by
  have h1 : (c / g) ^ k * Real.exp (-(c / g)) ≤ (k ! : ℝ) :=
    pow_mul_exp_neg_le_factorial (div_nonneg hc.le hg.le) k
  have hsplit : Real.exp (-g - c / g) = Real.exp (-g) * Real.exp (-(c / g)) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have hgpow : g ^ (p + (k : ℝ)) = g ^ p * g ^ k := by rw [Real.rpow_add hg, Real.rpow_natCast]
  have hck_pos : (0 : ℝ) < c ^ k := pow_pos hc k
  have hgk_pos : (0 : ℝ) < g ^ k := pow_pos hg k
  have hmul : Real.exp (-(c / g)) ≤ ((k ! : ℝ) / c ^ k) * g ^ k := by
    rw [div_pow] at h1
    have h2 : c ^ k * Real.exp (-(c / g)) ≤ (k ! : ℝ) * g ^ k := by
      have := mul_le_mul_of_nonneg_right h1 hgk_pos.le
      have heq : c ^ k / g ^ k * Real.exp (-(c / g)) * g ^ k = c ^ k * Real.exp (-(c / g)) := by
        field_simp
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hck_pos]; linarith
  rw [hsplit, hgpow]
  calc g ^ p * (Real.exp (-g) * Real.exp (-(c / g)))
      ≤ g ^ p * (Real.exp (-g) * (((k ! : ℝ) / c ^ k) * g ^ k)) := by gcongr
    _ = ((k ! : ℝ) / c ^ k) * (g ^ p * g ^ k * Real.exp (-g)) := by ring

private lemma measurable_rpow_mul_exp_neg_sub_div (p s : ℝ) :
    Measurable (fun g : ℝ ↦ g ^ p * Real.exp (-g - s / g)) :=
  (measurable_id.pow_const p).mul
    (Real.measurable_exp.comp (measurable_id.neg.sub (measurable_const.div measurable_id)))

private lemma integrableOn_rpow_mul_exp_neg (q : ℝ) (hq : 0 < q) :
    IntegrableOn (fun g : ℝ ↦ g ^ (q - 1) * Real.exp (-g)) (Ioi 0) volume := by
  simpa [mul_comm] using Real.GammaIntegral_convergent hq

private lemma integrableOn_rpow_mul_exp_neg_sub_div (p : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun g : ℝ ↦ g ^ p * Real.exp (-g - c / g)) (Ioi 0) volume := by
  set k : ℕ := ⌈max (-p) 0⌉₊
  have hpk : 0 < p + k + 1 := by
    have hk : -p ≤ (k : ℝ) := (le_max_left (-p) 0).trans (Nat.le_ceil _); linarith
  refine ((integrableOn_rpow_mul_exp_neg (p + k + 1) hpk).const_mul ((k ! : ℝ) / c ^ k)).mono'
    (measurable_rpow_mul_exp_neg_sub_div p c).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
  have hg_pos : 0 < g := hg
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa [add_sub_cancel_right] using rpow_mul_exp_neg_sub_div_le p hc k hg_pos

private lemma tendsto_rpow_mul_exp_neg_sub_div_zero (p : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun g : ℝ ↦ g ^ p * Real.exp (-g - c / g)) (𝓝[>] 0) (𝓝 0) := by
  set k : ℕ := ⌈max (1 - p) 0⌉₊
  have hpk : 0 < p + k := by
    have hk : 1 - p ≤ (k : ℝ) := (le_max_left (1 - p) 0).trans (Nat.le_ceil _); linarith
  refine squeeze_zero_norm' (a := fun g : ℝ ↦ ((k ! : ℝ) / c ^ k) * g ^ (p + k)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with g hg
    have hg_pos : 0 < g := hg
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc g ^ p * Real.exp (-g - c / g)
        ≤ ((k ! : ℝ) / c ^ k) * (g ^ (p + k) * Real.exp (-g)) :=
          rpow_mul_exp_neg_sub_div_le p hc k hg_pos
      _ ≤ ((k ! : ℝ) / c ^ k) * (g ^ (p + k) * 1) := by
          gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
      _ = ((k ! : ℝ) / c ^ k) * g ^ (p + k) := by ring
  · have hpow := (Real.continuousAt_rpow_const 0 (p + k) (Or.inr hpk.le)).tendsto
    rw [Real.zero_rpow hpk.ne'] at hpow
    simpa using (hpow.mono_left nhdsWithin_le_nhds).const_mul ((k ! : ℝ) / c ^ k)

private lemma tendsto_rpow_mul_exp_neg_sub_div_atTop (p : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun g : ℝ ↦ g ^ p * Real.exp (-g - c / g)) atTop (𝓝 0) := by
  set m : ℕ := ⌈max (p + 1) 1⌉₊
  have hm : p + 1 ≤ (m : ℝ) := (le_max_left (p + 1) 1).trans (Nat.le_ceil _)
  refine squeeze_zero_norm' (a := fun g : ℝ ↦ (m ! : ℝ) * g⁻¹) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul (m ! : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with g hg
  have hg_pos : 0 < g := lt_of_lt_of_le zero_lt_one hg
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsplit : Real.exp (-g - c / g) ≤ Real.exp (-g) :=
    Real.exp_le_exp.mpr (by linarith [div_nonneg hc.le hg_pos.le])
  have hgp : g ^ p ≤ g ^ ((m : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_le hg (by linarith)
  have hfact := pow_mul_exp_neg_le_factorial hg_pos.le m
  have hgm : g ^ ((m : ℝ) - 1) = (g ^ m) * g⁻¹ := by
    rw [Real.rpow_sub hg_pos, Real.rpow_natCast, Real.rpow_one, div_eq_mul_inv]
  calc g ^ p * Real.exp (-g - c / g)
      ≤ g ^ ((m : ℝ) - 1) * Real.exp (-g) := by gcongr
    _ = (g ^ m * Real.exp (-g)) * g⁻¹ := by rw [hgm]; ring
    _ ≤ (m ! : ℝ) * g⁻¹ := by gcongr

/-- The `k`-th derivative of the Bessel-type Laplace kernel
`s ↦ ∫ g in (0, ∞), g ^ (a - 1) * exp (-g - s / g)` on `(0, ∞)`. -/
def besselLaplaceKernel (k : ℕ) (a s : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * ∫ g in Ioi (0 : ℝ), g ^ (a - 1 - k) * Real.exp (-g - s / g)

/-- Definitional expansion of `besselLaplaceKernel`. -/
theorem besselLaplaceKernel_def (k : ℕ) (a s : ℝ) :
    besselLaplaceKernel k a s =
      (-1 : ℝ) ^ k * ∫ g in Ioi (0 : ℝ), g ^ (a - 1 - k) * Real.exp (-g - s / g) := by rfl

/-- Zeroth-order value of `besselLaplaceKernel`. -/
@[simp]
theorem besselLaplaceKernel_zero (a s : ℝ) :
    besselLaplaceKernel 0 a s =
      ∫ g in Ioi (0 : ℝ), g ^ (a - 1) * Real.exp (-g - s / g) := by
  simp [besselLaplaceKernel_def]

private lemma hasDerivAt_integral_rpow_exp_sub_div (p : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt (fun s : ℝ ↦ ∫ g in Ioi (0 : ℝ), g ^ p * Real.exp (-g - s / g))
      (-(∫ g in Ioi (0 : ℝ), g ^ (p - 1) * Real.exp (-g - s₀ / g))) s₀ := by
  rw [← integral_neg]
  have hmem : Ioo (s₀ / 2) (3 * s₀ / 2) ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s g ↦ g ^ p * Real.exp (-g - s / g))
    (F' := fun s g ↦ -(g ^ (p - 1) * Real.exp (-g - s / g)))
    (bound := fun g ↦ g ^ (p - 1) * Real.exp (-g - (s₀ / 2) / g)) hmem
    (Filter.Eventually.of_forall fun s ↦
      (measurable_rpow_mul_exp_neg_sub_div p s).aestronglyMeasurable)
    (integrableOn_rpow_mul_exp_neg_sub_div p hs₀)
    (measurable_rpow_mul_exp_neg_sub_div (p - 1) s₀).neg.aestronglyMeasurable ?_
    (integrableOn_rpow_mul_exp_neg_sub_div (p - 1) (half_pos hs₀)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg s hs
    have hg_pos : 0 < g := hg
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    gcongr; linarith [hs.1]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg s _
    have hg_pos : 0 < g := hg
    have hinner : HasDerivAt (fun u : ℝ ↦ -g - u / g) (-g⁻¹) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u / g) (1 / g) s := (hasDerivAt_id s).div_const g
      convert (hasDerivAt_const s (-g)).sub h1 using 1; ring
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-g - u / g))
        (Real.exp (-g - s / g) * (-g⁻¹)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-g - s / g)).comp s hinner
    convert hexp.const_mul (g ^ p) using 1
    rw [Real.rpow_sub hg_pos, Real.rpow_one]; ring

private lemma hasDerivAt_besselLaplaceKernel (k : ℕ) (a : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (besselLaplaceKernel k a) (besselLaplaceKernel (k + 1) a s) s := by
  have h := (hasDerivAt_integral_rpow_exp_sub_div (a - 1 - k) hs).const_mul ((-1 : ℝ) ^ k)
  change HasDerivAt
    (fun u ↦ (-1 : ℝ) ^ k * ∫ g in Ioi (0 : ℝ), g ^ (a - 1 - k) * Real.exp (-g - u / g))
    ((-1 : ℝ) ^ (k + 1) *
      ∫ g in Ioi (0 : ℝ), g ^ (a - 1 - ((k + 1 : ℕ) : ℝ)) * Real.exp (-g - s / g)) s
  convert h using 1
  rw [pow_succ, Nat.cast_add, Nat.cast_one, show a - 1 - ((k : ℝ) + 1) = a - 1 - k - 1 by ring]
  ring

private lemma abs_pow_mul_besselLaplaceKernel_le (k : ℕ) {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 < s) :
    |s ^ k * besselLaplaceKernel k a s| ≤ (k ! : ℝ) * Real.Gamma a := by
  have hnn : 0 ≤ ∫ g in Ioi (0 : ℝ), g ^ (a - 1 - k) * Real.exp (-g - s / g) :=
    setIntegral_nonneg measurableSet_Ioi fun g hg ↦ by have : 0 < g := hg; positivity
  rw [besselLaplaceKernel, ← mul_assoc, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one,
    one_pow, mul_one, abs_of_pos hs, abs_of_nonneg hnn, ← integral_const_mul,
    Real.Gamma_eq_integral ha, ← integral_const_mul]
  refine setIntegral_mono_on
    ((integrableOn_rpow_mul_exp_neg_sub_div (a - 1 - k) hs).const_mul (s ^ k))
    ((Real.GammaIntegral_convergent ha).const_mul (k ! : ℝ)) measurableSet_Ioi fun g hg ↦ ?_
  have hg_pos : 0 < g := hg
  have hfact := pow_mul_exp_neg_le_factorial (div_nonneg hs.le hg_pos.le) k
  have hsplit : Real.exp (-g - s / g) = Real.exp (-g) * Real.exp (-(s / g)) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have hgpow : g ^ (a - 1 - (k : ℝ)) = g ^ (a - 1) * (g ^ k)⁻¹ := by
    rw [Real.rpow_sub hg_pos, Real.rpow_natCast, div_eq_mul_inv]
  calc s ^ k * (g ^ (a - 1 - (k : ℝ)) * Real.exp (-g - s / g))
      = Real.exp (-g) * g ^ (a - 1) * ((s / g) ^ k * Real.exp (-(s / g))) := by
        rw [hsplit, hgpow, div_pow, div_eq_mul_inv]; ring
    _ ≤ Real.exp (-g) * g ^ (a - 1) * (k ! : ℝ) := by gcongr
    _ = (k ! : ℝ) * (Real.exp (-g) * g ^ (a - 1)) := by ring

private lemma besselK_ode (a : ℝ) {s : ℝ} (hs : 0 < s) :
    s * besselLaplaceKernel 2 a s - (a - 1) * besselLaplaceKernel 1 a s -
      besselLaplaceKernel 0 a s = 0 := by
  let ψ : ℝ → ℝ := fun g ↦ if g ≤ 0 then 0 else g ^ (a - 1) * Real.exp (-g - s / g)
  let ψ' : ℝ → ℝ := fun g ↦
    (a - 1) * (g ^ (a - 2) * Real.exp (-g - s / g)) -
    g ^ (a - 1) * Real.exp (-g - s / g) + s * (g ^ (a - 3) * Real.exp (-g - s / g))
  have hcont : ContinuousWithinAt ψ (Ici 0) 0 := by
    rw [ContinuousWithinAt, show ψ 0 = 0 by simp [ψ], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_rpow_mul_exp_neg_sub_div_zero (a - 1) hs) ε hε
    refine ⟨δ, hδ_pos, fun g hg hdist ↦ ?_⟩
    rcases eq_or_lt_of_le (mem_Ici.mp hg) with rfl | hg_pos
    · simpa [ψ] using hε
    · simpa [ψ, not_le.mpr hg_pos] using hδ hg_pos hdist
  have hderiv : ∀ g ∈ Ioi (0 : ℝ), HasDerivAt ψ (ψ' g) g := by
    intro g hg
    have hg_pos : 0 < g := hg
    have hev : ψ =ᶠ[𝓝 g] fun u ↦ u ^ (a - 1) * Real.exp (-u - s / u) :=
      Filter.Eventually.mono (Ioi_mem_nhds hg_pos) fun u hu ↦ by simp [ψ, not_le.mpr hu]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (a - 1)) ((a - 1) * g ^ (a - 2)) g := by
      simpa [show a - 1 - 1 = a - 2 by ring] using
        Real.hasDerivAt_rpow_const (p := a - 1) (Or.inl hg_pos.ne')
    have hdiv : HasDerivAt (fun u : ℝ ↦ s / u) (-s / g ^ 2) g := by
      convert (hasDerivAt_inv hg_pos.ne').const_mul s using 1
      · ext u; simp [div_eq_mul_inv]
      · ring
    have hinner : HasDerivAt (fun u : ℝ ↦ -u - s / u) (-1 + s / g ^ 2) g := by
      convert (hasDerivAt_neg g).sub hdiv using 1; ring
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-u - s / u))
        (Real.exp (-g - s / g) * (-1 + s / g ^ 2)) g := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-g - s / g)).comp g hinner
    convert hpow.mul hexp using 1
    dsimp only [ψ']
    have hpow3 : g ^ (a - 1) / g ^ 2 = g ^ (a - 3) := by
      rw [← Real.rpow_natCast g 2, ← Real.rpow_sub hg_pos]; congr 1; ring
    rw [← hpow3]; ring
  have hint1 := (integrableOn_rpow_mul_exp_neg_sub_div (a - 2) hs).const_mul (a - 1)
  have hint2 := integrableOn_rpow_mul_exp_neg_sub_div (a - 1) hs
  have hint3 := (integrableOn_rpow_mul_exp_neg_sub_div (a - 3) hs).const_mul s
  have hint12 : IntegrableOn (fun g : ℝ ↦ (a - 1) * (g ^ (a - 2) * Real.exp (-g - s / g)) -
      g ^ (a - 1) * Real.exp (-g - s / g)) (Ioi 0) volume := hint1.sub hint2
  have hinf : Tendsto ψ atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_sub_div_atTop (a - 1) hs).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg; simp [ψ, not_le.mpr hg])
  have hzero := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (hint12.add hint3) hinf
  rw [show ψ 0 = 0 by simp [ψ], sub_zero] at hzero
  have hsplit : ∫ g in Ioi (0 : ℝ), ψ' g =
      (a - 1) * (∫ g in Ioi (0 : ℝ), g ^ (a - 2) * Real.exp (-g - s / g)) -
      (∫ g in Ioi (0 : ℝ), g ^ (a - 1) * Real.exp (-g - s / g)) +
      s * (∫ g in Ioi (0 : ℝ), g ^ (a - 3) * Real.exp (-g - s / g)) := by
    dsimp only [ψ']
    rw [integral_add hint12 hint3, integral_sub hint1 hint2,
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hzero
  have h0 : besselLaplaceKernel 0 a s =
      ∫ g in Ioi (0 : ℝ), g ^ (a - 1) * Real.exp (-g - s / g) := by
    simp [besselLaplaceKernel]
  have h1 : besselLaplaceKernel 1 a s =
      -(∫ g in Ioi (0 : ℝ), g ^ (a - 2) * Real.exp (-g - s / g)) := by
    simp [besselLaplaceKernel, show a - 1 - 1 = a - 2 by ring]
  have h2 : besselLaplaceKernel 2 a s =
      ∫ g in Ioi (0 : ℝ), g ^ (a - 3) * Real.exp (-g - s / g) := by
    simp [besselLaplaceKernel, show a - 1 - 2 = a - 3 by ring]
  rw [h0, h1, h2]; linarith

private lemma tendsto_besselK0_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (besselLaplaceKernel 0 a) (𝓝[>] 0) (𝓝 (Real.Gamma a)) := by
  have heq : besselLaplaceKernel 0 a =
      fun s ↦ ∫ g in Ioi (0 : ℝ), g ^ (a - 1) * Real.exp (-g - s / g) := by
    ext s; simp [besselLaplaceKernel]
  rw [heq, Real.Gamma_eq_integral ha]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun g : ℝ ↦ Real.exp (-g) * g ^ (a - 1))
    (Filter.Eventually.of_forall fun s ↦
      (measurable_rpow_mul_exp_neg_sub_div (a - 1) s).aestronglyMeasurable)
    ?_ (Real.GammaIntegral_convergent ha) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hs_pos : 0 < s := hs; have hg_pos : 0 < g := hg
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm (Real.exp (-g))]
    gcongr; linarith [div_nonneg hs_pos.le hg_pos.le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with g _
    have hcont : Continuous (fun s : ℝ ↦ g ^ (a - 1) * Real.exp (-g - s / g)) := by fun_prop
    simpa [mul_comm] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_mul_besselK1_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ ↦ s * besselLaplaceKernel 1 a s) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun s : ℝ ↦ s * besselLaplaceKernel 1 a s) =
      fun s ↦ -(∫ g in Ioi (0 : ℝ), s * (g ^ (a - 2) * Real.exp (-g - s / g))) := by
    ext s; simp [besselLaplaceKernel, integral_const_mul, show a - 1 - 1 = a - 2 by ring]
  have hlim : Tendsto (fun s : ℝ ↦ ∫ g in Ioi (0 : ℝ), s * (g ^ (a - 2) * Real.exp (-g - s / g)))
      (𝓝[>] 0) (𝓝 (∫ _g in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun g : ℝ ↦ Real.exp (-g) * g ^ (a - 1))
      (Filter.Eventually.of_forall fun s ↦
        (measurable_const.mul (measurable_rpow_mul_exp_neg_sub_div (a - 2) s)).aestronglyMeasurable)
      ?_ (Real.GammaIntegral_convergent ha) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
      have hs_pos : 0 < s := hs; have hg_pos : 0 < g := hg
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : (s / g) * Real.exp (-(s / g)) ≤ 1 := by
        simpa using pow_mul_exp_neg_le_factorial (div_nonneg hs_pos.le hg_pos.le) 1
      have hsplit : Real.exp (-g - s / g) = Real.exp (-g) * Real.exp (-(s / g)) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      have hgpow : g ^ (a - 2) = g ^ (a - 1) * g⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hg_pos]; congr 1; ring
      calc s * (g ^ (a - 2) * Real.exp (-g - s / g))
          = Real.exp (-g) * g ^ (a - 1) * ((s / g) * Real.exp (-(s / g))) := by
            rw [hsplit, hgpow, div_eq_mul_inv]; ring
        _ ≤ Real.exp (-g) * g ^ (a - 1) * 1 := by gcongr
        _ = Real.exp (-g) * g ^ (a - 1) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with g _
      have hcont : Continuous (fun s : ℝ ↦ s * (g ^ (a - 2) * Real.exp (-g - s / g))) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [heq]; simpa using hlim.neg

private lemma tendsto_besselK0_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (besselLaplaceKernel 0 a) atTop (𝓝 0) := by
  have heq : besselLaplaceKernel 0 a =
      fun s ↦ ∫ g in Ioi (0 : ℝ), g ^ (a - 1) * Real.exp (-g - s / g) := by
    ext s; simp [besselLaplaceKernel]
  rw [heq]
  have hlim : Tendsto (fun s : ℝ ↦ ∫ g in Ioi (0 : ℝ), g ^ (a - 1) * Real.exp (-g - s / g))
      atTop (𝓝 (∫ _g in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun g : ℝ ↦ Real.exp (-g) * g ^ (a - 1))
      (Filter.Eventually.of_forall fun s ↦
        (measurable_rpow_mul_exp_neg_sub_div (a - 1) s).aestronglyMeasurable)
      ?_ (Real.GammaIntegral_convergent ha) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
      have hg_pos : 0 < g := hg
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm (Real.exp (-g))]
      gcongr; linarith [div_nonneg hs hg_pos.le]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
      have hg_pos : 0 < g := hg
      have hlin : Tendsto (fun s : ℝ ↦ -g - s / g) atTop atBot := by
        have h1 : Tendsto (fun s : ℝ ↦ -(s * g⁻¹)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const (inv_pos.mpr hg_pos) tendsto_id)
        simpa [sub_eq_add_neg, div_eq_mul_inv] using tendsto_const_nhds.add_atBot h1
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (g ^ (a - 1))
  simpa using hlim

private lemma integrableOn_one_sub_rpow {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (b - 1)) (Ioo 0 1) volume := by
  simpa using
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1) (b := b)).mpr ⟨zero_lt_one, hb⟩

private lemma integral_one_sub_rpow {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (b - 1) = 1 / b := by
  have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1) (b := b) zero_lt_one hb
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, ProbabilityTheory.beta_one_left hb] at h
  simpa using h

/-- The `k`-th derivative with respect to `lam` of the Beta–Gamma mixture Laplace transform
`(b / Γ(a)) * ∫ x in (0, 1), (1 - x)^(b - 1) * K_a(lam * x)`. -/
def betaGammaLaplaceDeriv (k : ℕ) (a b lam : ℝ) : ℝ :=
  (b / Real.Gamma a) *
    ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (b - 1) * (x ^ k * besselLaplaceKernel k a (lam * x))

/-- Definitional expansion of `betaGammaLaplaceDeriv`. -/
theorem betaGammaLaplaceDeriv_def (k : ℕ) (a b lam : ℝ) :
    betaGammaLaplaceDeriv k a b lam =
      (b / Real.Gamma a) *
        ∫ x in Ioo (0 : ℝ) 1,
          (1 - x) ^ (b - 1) * (x ^ k * besselLaplaceKernel k a (lam * x)) := by rfl

private lemma continuousOn_one_sub_rpow_Ioo (p : ℝ) :
    ContinuousOn (fun x : ℝ ↦ (1 - x) ^ p) (Ioo 0 1) :=
  (continuousOn_const.sub continuousOn_id).rpow_const fun _ hx ↦ Or.inl (sub_pos.mpr hx.2).ne'

private lemma continuousOn_besselLaplaceKernel (k : ℕ) (a : ℝ) :
    ContinuousOn (besselLaplaceKernel k a) (Ioi 0) :=
  fun _ hs ↦ (hasDerivAt_besselLaplaceKernel k a hs).continuousAt.continuousWithinAt

private lemma abs_pow_mul_besselLaplaceKernel_mul_le (k : ℕ) {a lam x : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) (hx : 0 < x) :
    |x ^ k * besselLaplaceKernel k a (lam * x)| ≤ (k ! : ℝ) * Real.Gamma a / lam ^ k := by
  have hK := abs_pow_mul_besselLaplaceKernel_le k ha (mul_pos hlam hx)
  have hlk : (0 : ℝ) < lam ^ k := pow_pos hlam k
  have heq : |x ^ k * besselLaplaceKernel k a (lam * x)| =
      |(lam * x) ^ k * besselLaplaceKernel k a (lam * x)| / lam ^ k := by
    rw [show (lam * x) ^ k * besselLaplaceKernel k a (lam * x) =
        lam ^ k * (x ^ k * besselLaplaceKernel k a (lam * x)) by ring,
      abs_mul (lam ^ k), abs_of_pos hlk, mul_div_cancel_left₀ _ hlk.ne']
  rw [heq]; exact div_le_div_of_nonneg_right hK hlk.le

private lemma integrableOn_betaGamma (k : ℕ) {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : 0 < lam) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (b - 1) * (x ^ k * besselLaplaceKernel k a (lam * x)))
      (Ioo 0 1) volume := by
  refine ((integrableOn_one_sub_rpow hb).const_mul ((k ! : ℝ) * Real.Gamma a / lam ^ k)).mono'
    (((continuousOn_one_sub_rpow_Ioo (b - 1)).mul ((continuousOn_id.pow k).mul
      ((continuousOn_besselLaplaceKernel k a).comp (continuousOn_const.mul continuousOn_id)
        fun _ hx ↦ mul_pos hlam hx.1))).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
    mul_comm ((k ! : ℝ) * Real.Gamma a / lam ^ k)]
  gcongr; exact abs_pow_mul_besselLaplaceKernel_mul_le k ha hlam hx.1

/-- Termwise differentiation of `betaGammaLaplaceDeriv k a b` with respect to `lam > 0`. -/
theorem hasDerivAt_betaGammaLaplaceDeriv (k : ℕ) {a b lam₀ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam₀ : 0 < lam₀) :
    HasDerivAt (betaGammaLaplaceDeriv k a b) (betaGammaLaplaceDeriv (k + 1) a b lam₀) lam₀ := by
  dsimp only [betaGammaLaplaceDeriv]
  have hmem : Ioo (lam₀ / 2) (3 * lam₀ / 2) ∈ 𝓝 lam₀ := Ioo_mem_nhds (by linarith) (by linarith)
  refine HasDerivAt.const_mul (b / Real.Gamma a)
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun lam x ↦ (1 - x) ^ (b - 1) * (x ^ k * besselLaplaceKernel k a (lam * x)))
      (F' := fun lam x ↦
        (1 - x) ^ (b - 1) * (x ^ (k + 1) * besselLaplaceKernel (k + 1) a (lam * x)))
      (bound := fun x ↦
        (((k + 1) ! : ℝ) * Real.Gamma a / (lam₀ / 2) ^ (k + 1)) * (1 - x) ^ (b - 1))
      hmem
      (Filter.Eventually.mono (Ioi_mem_nhds hlam₀) fun _ hlam ↦
        (integrableOn_betaGamma k ha hb hlam).1)
      (integrableOn_betaGamma k ha hb hlam₀) (integrableOn_betaGamma (k + 1) ha hb hlam₀).1 ?_
      ((integrableOn_one_sub_rpow hb).const_mul _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx lam hlam
    have hlam_pos : 0 < lam := lt_trans (half_pos hlam₀) hlam.1
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hbd := (abs_pow_mul_besselLaplaceKernel_mul_le (k + 1) ha hlam_pos hx.1).trans
      (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos ha).le)
        (pow_pos (half_pos hlam₀) _) (pow_le_pow_left₀ (half_pos hlam₀).le hlam.1.le _))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm _ ((1 - x) ^ (b - 1))]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx lam hlam
    have hcomp : HasDerivAt (fun u : ℝ ↦ besselLaplaceKernel k a (u * x))
        (besselLaplaceKernel (k + 1) a (lam * x) * x) lam := by
      simpa [Function.comp_def] using
        (hasDerivAt_besselLaplaceKernel k a (mul_pos (lt_trans (half_pos hlam₀) hlam.1) hx.1)).comp
          lam ((hasDerivAt_id lam).mul_const x)
    convert (hcomp.const_mul (x ^ k)).const_mul ((1 - x) ^ (b - 1)) using 1
    rw [pow_succ]; ring

private lemma integral_besselH_ibp {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : 0 < lam) :
    ∫ x in Ioo (0 : ℝ) 1,
      (b * (1 - x) ^ (b - 1) *
        (lam * x * besselLaplaceKernel 1 a (lam * x) - a * besselLaplaceKernel 0 a (lam * x)) -
        lam * (1 - x) ^ b * besselLaplaceKernel 0 a (lam * x)) = -(a * Real.Gamma a) := by
  let H : ℝ → ℝ := fun s ↦ s * besselLaplaceKernel 1 a s - a * besselLaplaceKernel 0 a s
  let Ψ : ℝ → ℝ := fun x ↦ -((1 - x) ^ b * H (lam * x))
  let Ψ' : ℝ → ℝ := fun x ↦
    b * (1 - x) ^ (b - 1) * H (lam * x) - lam * (1 - x) ^ b * besselLaplaceKernel 0 a (lam * x)
  have hH_deriv (s : ℝ) (hs : 0 < s) : HasDerivAt H (besselLaplaceKernel 0 a s) s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u * besselLaplaceKernel 1 a u)
        (1 * besselLaplaceKernel 1 a s + s * besselLaplaceKernel 2 a s) s :=
      (hasDerivAt_id' s).mul (hasDerivAt_besselLaplaceKernel 1 a hs)
    convert h1.sub ((hasDerivAt_besselLaplaceKernel 0 a hs).const_mul a) using 1
    linarith [besselK_ode a hs]
  have hΨ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Ψ (Ψ' x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    have hpow : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ b) (-(b * (1 - x) ^ (b - 1))) x := by
      have h2 := (Real.hasDerivAt_rpow_const (p := b) (Or.inl (sub_pos.mpr hx.2).ne')).comp x h1
      simpa [Function.comp_def, mul_neg, mul_one] using h2
    have hHcomp : HasDerivAt (fun u : ℝ ↦ H (lam * u))
        (besselLaplaceKernel 0 a (lam * x) * lam) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ lam * u) lam x := by
        simpa using (hasDerivAt_id x).const_mul lam
      simpa [Function.comp_def] using (hH_deriv (lam * x) (mul_pos hlam hx.1)).comp x hlin
    convert (hpow.mul hHcomp).neg using 1; dsimp only [Ψ']; ring
  have hΨ'_cont : ContinuousOn Ψ' (Ioo 0 1) := by
    refine ContinuousOn.sub ?_ ?_
    · refine (continuousOn_const.mul (continuousOn_one_sub_rpow_Ioo (b - 1))).mul ?_
      exact ((continuousOn_const.mul continuousOn_id).mul
          ((continuousOn_besselLaplaceKernel 1 a).comp
            (continuousOn_const.mul continuousOn_id)
            fun _ (hx : _ ∈ Ioo 0 1) ↦ mul_pos hlam hx.1)).sub
        (continuousOn_const.mul ((continuousOn_besselLaplaceKernel 0 a).comp
          (continuousOn_const.mul continuousOn_id) fun _ (hx : _ ∈ Ioo 0 1) ↦ mul_pos hlam hx.1))
    · exact (continuousOn_const.mul (continuousOn_one_sub_rpow_Ioo b)).mul
        ((continuousOn_besselLaplaceKernel 0 a).comp (continuousOn_const.mul continuousOn_id)
          fun _ (hx : _ ∈ Ioo 0 1) ↦ mul_pos hlam hx.1)
  have hΨ'_int : IntegrableOn Ψ' (Ioo 0 1) volume := by
    refine ((integrableOn_one_sub_rpow hb).const_mul ((b * (1 + a) + lam) * Real.Gamma a)).mono'
      (hΨ'_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hK0 : |besselLaplaceKernel 0 a (lam * x)| ≤ Real.Gamma a := by
      simpa using abs_pow_mul_besselLaplaceKernel_le 0 ha (mul_pos hlam hx.1)
    have hK1 : |lam * x * besselLaplaceKernel 1 a (lam * x)| ≤ Real.Gamma a := by
      simpa using abs_pow_mul_besselLaplaceKernel_le 1 ha (mul_pos hlam hx.1)
    have hH_le : |H (lam * x)| ≤ (1 + a) * Real.Gamma a := by
      have htri := abs_sub (lam * x * besselLaplaceKernel 1 a (lam * x))
        (a * besselLaplaceKernel 0 a (lam * x))
      rw [abs_mul a, abs_of_pos ha] at htri
      calc |lam * x * besselLaplaceKernel 1 a (lam * x) - a * besselLaplaceKernel 0 a (lam * x)|
          ≤ |lam * x * besselLaplaceKernel 1 a (lam * x)| +
              a * |besselLaplaceKernel 0 a (lam * x)| := htri
        _ ≤ Real.Gamma a + a * Real.Gamma a := by gcongr
        _ = (1 + a) * Real.Gamma a := by ring
    have hpow_le : (1 - x) ^ b ≤ (1 - x) ^ (b - 1) := by
      rw [show (1 - x) ^ b = (1 - x) ^ (b - 1) * (1 - x) by
        rw [← Real.rpow_add_one h1x.ne', sub_add_cancel]]
      exact mul_le_of_le_one_right (by positivity) (by linarith [hx.1])
    rw [Real.norm_eq_abs]; dsimp only [Ψ']
    calc |b * (1 - x) ^ (b - 1) * H (lam * x) -
            lam * (1 - x) ^ b * besselLaplaceKernel 0 a (lam * x)|
        ≤ b * (1 - x) ^ (b - 1) * |H (lam * x)| +
            lam * (1 - x) ^ b * |besselLaplaceKernel 0 a (lam * x)| := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos (by positivity : 0 < (1 - x) ^ (b - 1)),
            abs_mul, abs_mul, abs_of_pos hlam, abs_of_pos (by positivity : 0 < (1 - x) ^ b)]
      _ ≤ b * (1 - x) ^ (b - 1) * ((1 + a) * Real.Gamma a) +
            lam * (1 - x) ^ (b - 1) * Real.Gamma a := by gcongr
      _ = (b * (1 + a) + lam) * Real.Gamma a * (1 - x) ^ (b - 1) := by ring
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε_lt (n : ℕ) : ε n < 1 - ε n := by
    have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp only [ε]; linarith
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
    exact h1.congr fun n ↦ by simp [ε, one_div]
  have hSeq : Tendsto (fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1,
      (Ioc (ε n) (1 - ε n)).indicator Ψ' x) atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, Ψ' x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x ↦ ‖Ψ' x‖)
      (fun n ↦ (hΨ'_cont.aestronglyMeasurable measurableSet_Ioo).indicator measurableSet_Ioc)
      hΨ'_int.norm (fun _ ↦ Filter.Eventually.of_forall fun x ↦ norm_indicator_le_norm_self Ψ' x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε_zero.eventually (gt_mem_nhds hx.1),
      hε_zero.eventually (gt_mem_nhds (sub_pos.mpr hx.2))] with n hn1 hn2
    have hmem : x ∈ Ioc (ε n) (1 - ε n) := ⟨hn1, by linarith⟩
    exact (Set.indicator_of_mem hmem Ψ').symm
  have hSeq_eval (n : ℕ) :
      (∫ x in Ioo (0 : ℝ) 1, (Ioc (ε n) (1 - ε n)).indicator Ψ' x) = Ψ (1 - ε n) - Ψ (ε n) := by
    have hIcc_sub : Icc (ε n) (1 - ε n) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
      ⟨lt_of_lt_of_le (hε_pos n) hx.1, lt_of_le_of_lt hx.2 (by linarith [hε_pos n])⟩
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Icc_self.trans hIcc_sub),
      ← intervalIntegral.integral_of_le (hε_lt n).le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hΨ_deriv x (hIcc_sub (by rwa [uIcc_of_le (hε_lt n).le] at hx)))
      ((hΨ'_cont.mono hIcc_sub).intervalIntegrable_of_Icc (hε_lt n).le)
  have hlim_right : Tendsto (fun n : ℕ ↦ Ψ (1 - ε n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 - ε n)) ^ b) atTop (𝓝 0) := by
      have h0 := (Real.continuousAt_rpow_const 0 b (Or.inr hb.le)).tendsto
      rw [Real.zero_rpow hb.ne'] at h0
      exact (h0.comp hε_zero).congr fun n ↦ by simp
    have harg : Tendsto (fun n : ℕ ↦ lam * (1 - ε n)) atTop (𝓝 lam) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hε_zero).const_mul lam
    simpa [Ψ] using (h1.mul ((hH_deriv lam hlam).continuousAt.tendsto.comp harg)).neg
  have hlim_left : Tendsto (fun n : ℕ ↦ Ψ (ε n)) atTop (𝓝 (a * Real.Gamma a)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 - ε n) ^ b) atTop (𝓝 1) := by
      have harg : Tendsto (fun n : ℕ ↦ 1 - ε n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε_zero
      have h0 := (Real.continuousAt_rpow_const 1 b (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at h0
      exact (h0.comp harg).congr fun _ ↦ rfl
    have hlam_ε : Tendsto (fun n : ℕ ↦ lam * ε n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hε_zero.const_mul lam,
        Filter.Eventually.of_forall fun n ↦ mul_pos hlam (hε_pos n)⟩
    have h2 : Tendsto (fun n : ℕ ↦ H (lam * ε n)) atTop (𝓝 (-(a * Real.Gamma a))) := by
      simpa [H] using ((tendsto_mul_besselK1_zero ha).comp hlam_ε).sub
        (((tendsto_besselK0_zero ha).comp hlam_ε).const_mul a)
    simpa [Ψ] using (h1.mul h2).neg
  simp_rw [hSeq_eval] at hSeq
  exact tendsto_nhds_unique hSeq (by simpa using hlim_right.sub hlim_left)

/-- The Beta–Gamma mixture Laplace transform `betaGammaLaplaceDeriv 0 a b` with
`a = (γ - μ) / 2`, `b = (γ + μ) / 2`, `α = (γ² - μ²) / 2` satisfies the inhomogeneous ODE
`2 λ² V''(λ) + 2 (μ + 1) λ V'(λ) - (α + 2 λ) V(λ) = -α` on `(0, ∞)`. -/
theorem betaGammaLaplace_ode {μ γ lam : ℝ} (hγ : |μ| < γ) (hlam : 0 < lam) :
    let a := (γ - μ) / 2; let b := (γ + μ) / 2; let α := (γ ^ 2 - μ ^ 2) / 2
    2 * lam ^ 2 * betaGammaLaplaceDeriv 2 a b lam +
      2 * (μ + 1) * lam * betaGammaLaplaceDeriv 1 a b lam -
      (α + 2 * lam) * betaGammaLaplaceDeriv 0 a b lam = -α := by
  intro a b α
  have ha : 0 < a := by have := abs_lt.mp hγ; dsimp only [a]; linarith
  have hb : 0 < b := by have := abs_lt.mp hγ; dsimp only [b]; linarith
  have hμ : μ = b - a := by dsimp only [a, b]; ring
  have hα : α = 2 * a * b := by dsimp only [a, b, α]; ring
  have hGam : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have h0 := (integrableOn_betaGamma 0 ha hb hlam).const_mul (α + 2 * lam)
  have h1 := (integrableOn_betaGamma 1 ha hb hlam).const_mul (2 * (μ + 1) * lam)
  have h2 := (integrableOn_betaGamma 2 ha hb hlam).const_mul (2 * lam ^ 2)
  have h21 : IntegrableOn (fun x : ℝ ↦
      2 * lam ^ 2 * ((1 - x) ^ (b - 1) * (x ^ 2 * besselLaplaceKernel 2 a (lam * x))) +
      2 * (μ + 1) * lam * ((1 - x) ^ (b - 1) * (x ^ 1 * besselLaplaceKernel 1 a (lam * x))))
      (Ioo 0 1) volume := h2.add h1
  dsimp only [betaGammaLaplaceDeriv]
  have hcomb :
      2 * lam ^ 2 * ((b / Real.Gamma a) * ∫ x in Ioo (0 : ℝ) 1,
          (1 - x) ^ (b - 1) * (x ^ 2 * besselLaplaceKernel 2 a (lam * x))) +
        2 * (μ + 1) * lam * ((b / Real.Gamma a) * ∫ x in Ioo (0 : ℝ) 1,
          (1 - x) ^ (b - 1) * (x ^ 1 * besselLaplaceKernel 1 a (lam * x))) -
        (α + 2 * lam) * ((b / Real.Gamma a) * ∫ x in Ioo (0 : ℝ) 1,
          (1 - x) ^ (b - 1) * (x ^ 0 * besselLaplaceKernel 0 a (lam * x))) =
      (2 * b / Real.Gamma a) * ∫ x in Ioo (0 : ℝ) 1,
        (b * (1 - x) ^ (b - 1) * (lam * x * besselLaplaceKernel 1 a (lam * x) -
          a * besselLaplaceKernel 0 a (lam * x)) -
          lam * (1 - x) ^ b * besselLaplaceKernel 0 a (lam * x)) := by
    have hfactor :
        (2 * lam ^ 2 * ((b / Real.Gamma a) * ∫ x in Ioo (0 : ℝ) 1,
            (1 - x) ^ (b - 1) * (x ^ 2 * besselLaplaceKernel 2 a (lam * x))) +
          2 * (μ + 1) * lam * ((b / Real.Gamma a) * ∫ x in Ioo (0 : ℝ) 1,
            (1 - x) ^ (b - 1) * (x ^ 1 * besselLaplaceKernel 1 a (lam * x))) -
          (α + 2 * lam) * ((b / Real.Gamma a) * ∫ x in Ioo (0 : ℝ) 1,
            (1 - x) ^ (b - 1) * (x ^ 0 * besselLaplaceKernel 0 a (lam * x)))) =
        (b / Real.Gamma a) *
          (∫ x in Ioo (0 : ℝ) 1,
            ((2 * lam ^ 2 * ((1 - x) ^ (b - 1) * (x ^ 2 * besselLaplaceKernel 2 a (lam * x))) +
              2 * (μ + 1) * lam *
                ((1 - x) ^ (b - 1) * (x ^ 1 * besselLaplaceKernel 1 a (lam * x)))) -
             (α + 2 * lam) *
               ((1 - x) ^ (b - 1) * (x ^ 0 * besselLaplaceKernel 0 a (lam * x))))) := by
      rw [integral_sub h21 h0, integral_add h2 h1, integral_const_mul,
        integral_const_mul, integral_const_mul]; ring
    rw [hfactor, show 2 * b / Real.Gamma a = (b / Real.Gamma a) * 2 by ring,
      mul_assoc (b / Real.Gamma a)]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hsq_ode : (lam * x) ^ 2 * besselLaplaceKernel 2 a (lam * x) =
        (a - 1) * (lam * x) * besselLaplaceKernel 1 a (lam * x) +
          (lam * x) * besselLaplaceKernel 0 a (lam * x) := by
      have := congrArg (· * (lam * x)) (besselK_ode a (mul_pos hlam hx.1))
      simp only [zero_mul] at this; linarith
    have hpowb : (1 - x) ^ b = (1 - x) ^ (b - 1) * (1 - x) := by
      rw [← Real.rpow_add_one (sub_pos.mpr hx.2).ne', sub_add_cancel]
    rw [pow_one, pow_zero, one_mul, hpowb, hμ, hα,
      show 2 * lam ^ 2 * ((1 - x) ^ (b - 1) * (x ^ 2 * besselLaplaceKernel 2 a (lam * x))) =
        2 * (1 - x) ^ (b - 1) * ((lam * x) ^ 2 * besselLaplaceKernel 2 a (lam * x)) by ring,
      hsq_ode]
    ring
  rw [hcomb, integral_besselH_ibp ha hb hlam, hα]; field_simp

/-- Right-hand boundary limit `betaGammaLaplaceDeriv 0 a b lam → 1` as `lam → 0⁺`. -/
theorem tendsto_betaGammaLaplace_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (betaGammaLaplaceDeriv 0 a b) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun lam : ℝ ↦ ∫ x in Ioo (0 : ℝ) 1,
        (1 - x) ^ (b - 1) * (x ^ 0 * besselLaplaceKernel 0 a (lam * x)))
      (𝓝[>] 0) (𝓝 (∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (b - 1) * Real.Gamma a)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ Real.Gamma a * (1 - x) ^ (b - 1))
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hlam ↦
        (integrableOn_betaGamma 0 ha hb hlam).1)
      ?_ ((integrableOn_one_sub_rpow hb).const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hlam_pos : 0 < lam := hlam; have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      rw [pow_zero, one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
        mul_comm (Real.Gamma a)]
      gcongr; simpa using abs_pow_mul_besselLaplaceKernel_le 0 ha (mul_pos hlam_pos hx.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have harg : Tendsto (fun lam : ℝ ↦ lam * x) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
            nhdsWithin_le_nhds).mul_const x,
          Filter.Eventually.mono self_mem_nhdsWithin fun _ hlam ↦ mul_pos hlam hx.1⟩
      simpa only [pow_zero, one_mul, Function.comp_def] using
        ((tendsto_besselK0_zero ha).comp harg).const_mul ((1 - x) ^ (b - 1))
  have hval : (b / Real.Gamma a) * ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (b - 1) * Real.Gamma a = 1 := by
    rw [integral_mul_const, integral_one_sub_rpow hb]
    have hGam : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'; field_simp
  exact ((h1.const_mul (b / Real.Gamma a)).congr fun _ ↦ rfl).trans (by rw [hval])

/-- Infinity boundary limit `betaGammaLaplaceDeriv 0 a b lam → 0` as `lam → ∞`. -/
theorem tendsto_betaGammaLaplace_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (betaGammaLaplaceDeriv 0 a b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun lam : ℝ ↦ ∫ x in Ioo (0 : ℝ) 1,
        (1 - x) ^ (b - 1) * (x ^ 0 * besselLaplaceKernel 0 a (lam * x)))
      atTop (𝓝 (∫ _x in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ Real.Gamma a * (1 - x) ^ (b - 1))
      (Filter.Eventually.mono (eventually_gt_atTop (0 : ℝ))
        fun _ hlam ↦ (integrableOn_betaGamma 0 ha hb hlam).1) ?_
      ((integrableOn_one_sub_rpow hb).const_mul _) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      rw [pow_zero, one_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
        mul_comm (Real.Gamma a)]
      gcongr; simpa using abs_pow_mul_besselLaplaceKernel_le 0 ha (mul_pos hlam hx.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simpa only [pow_zero, one_mul, mul_zero, Function.comp_def, id_eq] using
        ((tendsto_besselK0_atTop ha).comp (Tendsto.atTop_mul_const hx.1 tendsto_id)).const_mul
          ((1 - x) ^ (b - 1))
  have h2 : Tendsto (betaGammaLaplaceDeriv 0 a b) atTop
      (𝓝 ((b / Real.Gamma a) * ∫ _x in Ioo (0 : ℝ) 1, (0 : ℝ))) := h1.const_mul (b / Real.Gamma a)
  simpa only [integral_zero, mul_zero] using h2

end BetaGammaMixture

/-! ### 3. Exponential-Time Laplace Transform `U_α`, Markov Shift, and ODE -/

section ExponentialTimeLaplace

private lemma integrableOn_exp_neg_mul {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(α * t))) (Ioi 0) volume := by
  simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -α) (by linarith) (0 : ℝ)

private lemma integral_exp_neg_mul {α : ℝ} (hα : 0 < α) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) = α⁻¹ := by
  simpa using Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := α) zero_lt_one hα

/-- The `k`-th derivative with respect to `lam` of the fixed-time Laplace transform
`E[exp(-2 * lam * A_t^(μ))]` of `2 * expBrownianFunctional μ B t.toNNReal`. -/
def expFunctionalLaplaceDeriv {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) (μ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t lam : ℝ) : ℝ :=
  ∫ ω, (-(2 * expBrownianFunctional μ B t.toNNReal ω)) ^ k *
    Real.exp (-(2 * lam * expBrownianFunctional μ B t.toNNReal ω)) ∂P

/-- Definitional expansion of `expFunctionalLaplaceDeriv`. -/
theorem expFunctionalLaplaceDeriv_def {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) (μ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t lam : ℝ) :
    expFunctionalLaplaceDeriv k μ B P t lam =
      ∫ ω, (-(2 * expBrownianFunctional μ B t.toNNReal ω)) ^ k *
        Real.exp (-(2 * lam * expBrownianFunctional μ B t.toNNReal ω)) ∂P := by rfl

/-- At `k = 0` and `lam = 0`, `expFunctionalLaplaceDeriv` equals `1` for any probability measure. -/
@[simp]
theorem expFunctionalLaplaceDeriv_zero_lam {Ω : Type*} [MeasurableSpace Ω] (μ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] (t : ℝ) :
    expFunctionalLaplaceDeriv 0 μ B P t 0 = 1 := by
  simp [expFunctionalLaplaceDeriv_def]

/-- The `k`-th derivative with respect to `lam` of the exponential-time Laplace transform
`α * ∫ t in (0, ∞), exp(-α * t) * E[exp(-2 * lam * A_t^(μ))]`. -/
def expTimeLaplaceDeriv {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) (μ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (α lam : ℝ) : ℝ :=
  α * ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * expFunctionalLaplaceDeriv k μ B P t lam

/-- Definitional expansion of `expTimeLaplaceDeriv`. -/
theorem expTimeLaplaceDeriv_def {Ω : Type*} [MeasurableSpace Ω] (k : ℕ) (μ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (α lam : ℝ) :
    expTimeLaplaceDeriv k μ B P α lam =
      α * ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * expFunctionalLaplaceDeriv k μ B P t lam := by
  rfl

/-- At `k = 0` and `lam = 0`, `expTimeLaplaceDeriv` equals `1` for `0 < α` and any probability
measure. -/
@[simp]
theorem expTimeLaplaceDeriv_zero_lam {Ω : Type*} [MeasurableSpace Ω] (μ : ℝ)
    (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α) :
    expTimeLaplaceDeriv 0 μ B P α 0 = 1 := by
  simp [expTimeLaplaceDeriv_def, integral_exp_neg_mul hα, mul_inv_cancel₀ hα.ne']

private lemma norm_neg_two_mul_pow_exp_le {A lam : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam) (k : ℕ) :
    ‖(-(2 * A)) ^ k * Real.exp (-(2 * lam * A))‖ ≤ (k ! : ℝ) / lam ^ k := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _), le_div_iff₀ (pow_pos hlam k)]
  calc (2 * A) ^ k * Real.exp (-(2 * lam * A)) * lam ^ k
      = (2 * lam * A) ^ k * Real.exp (-(2 * lam * A)) := by
        rw [mul_right_comm, ← mul_pow]; congr 2; ring
    _ ≤ (k ! : ℝ) := pow_mul_exp_neg_le_factorial (by positivity) k

private lemma abs_expFunctionalLaplaceDeriv_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (k : ℕ) (μ t : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    |expFunctionalLaplaceDeriv k μ B P t lam| ≤ (k ! : ℝ) / lam ^ k := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  calc |expFunctionalLaplaceDeriv k μ B P t lam|
      ≤ ∫ ω, ‖(-(2 * expBrownianFunctional μ B t.toNNReal ω)) ^ k *
          Real.exp (-(2 * lam * expBrownianFunctional μ B t.toNNReal ω))‖ ∂P := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ _ω, ((k ! : ℝ) / lam ^ k) ∂P := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
        (Filter.Eventually.of_forall fun ω ↦
          norm_neg_two_mul_pow_exp_le (expBrownianFunctional_nonneg μ B t.toNNReal ω) hlam k)
    _ = (k ! : ℝ) / lam ^ k := by simp

/-- Continuity of `t ↦ expFunctionalLaplaceDeriv k μ B P t lam` on `ℝ` for every `lam > 0`. -/
theorem continuous_expFunctionalLaplaceDeriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (k : ℕ) (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun t : ℝ ↦ expFunctionalLaplaceDeriv k μ B P t lam) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  refine MeasureTheory.continuous_of_dominated (bound := fun _ : Ω ↦ (k ! : ℝ) / lam ^ k)
    (fun t ↦ by
      have hm := hB.aemeasurable_expBrownianFunctional μ t.toNNReal
      exact (((hm.const_mul 2).neg.pow_const k).mul
        (Real.measurable_exp.comp_aemeasurable
          ((hm.const_mul (2 * lam)).neg))).aestronglyMeasurable)
    (fun t ↦ Filter.Eventually.of_forall fun ω ↦
      norm_neg_two_mul_pow_exp_le (expBrownianFunctional_nonneg μ B t.toNNReal ω) hlam k)
    (integrable_const _) ?_
  filter_upwards [hB.cont] with ω hcont
  have hcA : Continuous (fun t : ℝ ↦ expBrownianFunctional μ B t.toNNReal ω) :=
    (continuous_expBrownianFunctional hcont).comp continuous_real_toNNReal
  fun_prop

/-- Joint continuity of `(t, lam) ↦ expFunctionalLaplaceDeriv 0 μ B P t lam` on `ℝ × [0, ∞)`. -/
theorem continuousOn_expFunctionalLaplace_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ expFunctionalLaplaceDeriv 0 μ B P p.1 p.2) (univ ×ˢ Ici 0) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ : Ω ↦ (1 : ℝ))
    (fun p _ ↦ by
      have hm := hB.aemeasurable_expBrownianFunctional μ p.1.toNNReal
      simpa only [pow_zero, one_mul, Function.comp_def, Pi.neg_apply] using
        (Real.measurable_exp.comp_aemeasurable
          ((hm.const_mul (2 * p.2)).neg)).aestronglyMeasurable)
    (fun p hp ↦ Filter.Eventually.of_forall fun ω ↦ by
      simp only [pow_zero, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by
        have hA := expBrownianFunctional_nonneg μ B p.1.toNNReal ω
        have : 0 ≤ p.2 := hp.2; nlinarith))
    (integrable_const _) ?_
  filter_upwards [hB.cont] with ω hcont
  have hcA : Continuous (fun p : ℝ × ℝ ↦ expBrownianFunctional μ B p.1.toNNReal ω) :=
    ((continuous_expBrownianFunctional hcont).comp continuous_real_toNNReal).comp continuous_fst
  exact Continuous.continuousOn (by simp only [pow_zero, one_mul]; fun_prop)

private lemma hasDerivAt_expFunctionalLaplaceDeriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (k : ℕ) (μ t : ℝ) {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    HasDerivAt (expFunctionalLaplaceDeriv k μ B P t)
      (expFunctionalLaplaceDeriv (k + 1) μ B P t lam₀) lam₀ := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hm := hB.aemeasurable_expBrownianFunctional μ t.toNNReal
  have hmem : Ioo (lam₀ / 2) (3 * lam₀ / 2) ∈ 𝓝 lam₀ := Ioo_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun lam ω ↦ (-(2 * expBrownianFunctional μ B t.toNNReal ω)) ^ k *
      Real.exp (-(2 * lam * expBrownianFunctional μ B t.toNNReal ω)))
    (F' := fun lam ω ↦ (-(2 * expBrownianFunctional μ B t.toNNReal ω)) ^ (k + 1) *
      Real.exp (-(2 * lam * expBrownianFunctional μ B t.toNNReal ω)))
    (bound := fun _ ↦ (((k + 1) ! : ℝ) / (lam₀ / 2) ^ (k + 1))) hmem
    (Filter.Eventually.of_forall fun lam ↦
      (((hm.const_mul 2).neg.pow_const k).mul
        (Real.measurable_exp.comp_aemeasurable
          ((hm.const_mul (2 * lam)).neg))).aestronglyMeasurable)
    (Integrable.mono' (integrable_const ((k ! : ℝ) / lam₀ ^ k))
      (((hm.const_mul 2).neg.pow_const k).mul
        (Real.measurable_exp.comp_aemeasurable
          ((hm.const_mul (2 * lam₀)).neg))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦
        norm_neg_two_mul_pow_exp_le (expBrownianFunctional_nonneg μ B t.toNNReal ω) hlam₀ k))
    (((hm.const_mul 2).neg.pow_const (k + 1)).mul
      (Real.measurable_exp.comp_aemeasurable
        ((hm.const_mul (2 * lam₀)).neg))).aestronglyMeasurable
    ?_ (integrable_const _) ?_).2
  · refine Filter.Eventually.of_forall fun ω lam hlam ↦ ?_
    exact (norm_neg_two_mul_pow_exp_le (expBrownianFunctional_nonneg μ B t.toNNReal ω)
      (lt_trans (half_pos hlam₀) hlam.1) (k + 1)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos hlam₀) _)
        (pow_le_pow_left₀ (half_pos hlam₀).le hlam.1.le _))
  · refine Filter.Eventually.of_forall fun ω lam _ ↦ ?_
    set A := expBrownianFunctional μ B t.toNNReal ω
    have hlin : HasDerivAt (fun u : ℝ ↦ -(2 * u * A)) (-(2 * A)) lam := by
      convert (((hasDerivAt_id' lam).const_mul 2).mul_const A).neg using 1; ring
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(2 * u * A)))
        (Real.exp (-(2 * lam * A)) * (-(2 * A))) lam := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(2 * lam * A))).comp lam hlin
    convert hexp.const_mul ((-(2 * A)) ^ k) using 1; rw [pow_succ]; ring

/-- Exponential-time integrability of `t ↦ exp(-α * t) * expFunctionalLaplaceDeriv k μ B P t lam`
on `(0, ∞)` for `α > 0` and `lam > 0`. -/
theorem integrableOn_exp_mul_expFunctionalLaplaceDeriv {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (k : ℕ) (μ : ℝ) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(α * t)) * expFunctionalLaplaceDeriv k μ B P t lam)
      (Ioi 0) volume := by
  refine ((integrableOn_exp_neg_mul hα).const_mul ((k ! : ℝ) / lam ^ k)).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      (continuous_expFunctionalLaplaceDeriv hB k μ hlam)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm ((k ! : ℝ) / lam ^ k)]
  gcongr; exact abs_expFunctionalLaplaceDeriv_le hB k μ t hlam

/-- Termwise differentiation of `expTimeLaplaceDeriv k μ B P α` with respect to `lam > 0`. -/
theorem hasDerivAt_expTimeLaplaceDeriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (k : ℕ) (μ : ℝ) {α lam₀ : ℝ}
    (hα : 0 < α) (hlam₀ : 0 < lam₀) :
    HasDerivAt (expTimeLaplaceDeriv k μ B P α)
      (expTimeLaplaceDeriv (k + 1) μ B P α lam₀) lam₀ := by
  dsimp only [expTimeLaplaceDeriv]
  have hmem : Ioo (lam₀ / 2) (3 * lam₀ / 2) ∈ 𝓝 lam₀ := Ioo_mem_nhds (by linarith) (by linarith)
  refine HasDerivAt.const_mul α
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun lam t ↦ Real.exp (-(α * t)) * expFunctionalLaplaceDeriv k μ B P t lam)
      (F' := fun lam t ↦ Real.exp (-(α * t)) * expFunctionalLaplaceDeriv (k + 1) μ B P t lam)
      (bound := fun t ↦ (((k + 1) ! : ℝ) / (lam₀ / 2) ^ (k + 1)) * Real.exp (-(α * t))) hmem
      (Filter.Eventually.mono (Ioi_mem_nhds hlam₀) fun _ hlam ↦
        (integrableOn_exp_mul_expFunctionalLaplaceDeriv hB k μ hα hlam).1)
      (integrableOn_exp_mul_expFunctionalLaplaceDeriv hB k μ hα hlam₀)
      (integrableOn_exp_mul_expFunctionalLaplaceDeriv hB (k + 1) μ hα hlam₀).1 ?_
      ((integrableOn_exp_neg_mul hα).const_mul _) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ lam hlam
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm _ (Real.exp _)]
    gcongr
    exact (abs_expFunctionalLaplaceDeriv_le hB (k + 1) μ t
        (lt_trans (half_pos hlam₀) hlam.1)).trans
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos hlam₀) _)
        (pow_le_pow_left₀ (half_pos hlam₀).le hlam.1.le _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ lam hlam
    exact (hasDerivAt_expFunctionalLaplaceDeriv hB k μ t
      (lt_trans (half_pos hlam₀) hlam.1)).const_mul _

/-- Uniform factorial bound `|lam^k * expTimeLaplaceDeriv k μ B P α lam| ≤ k!` on `(0, ∞)`. -/
theorem abs_pow_mul_expTimeLaplaceDeriv_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (k : ℕ) (μ : ℝ) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    |lam ^ k * expTimeLaplaceDeriv k μ B P α lam| ≤ (k ! : ℝ) := by
  have h1 : |expTimeLaplaceDeriv k μ B P α lam| ≤ (k ! : ℝ) / lam ^ k := by
    dsimp only [expTimeLaplaceDeriv]
    rw [abs_mul, abs_of_pos hα]
    have hnorm_le :
        |∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) * expFunctionalLaplaceDeriv k μ B P t lam| ≤
          ∫ t in Ioi (0 : ℝ),
            ‖Real.exp (-(α * t)) * expFunctionalLaplaceDeriv k μ B P t lam‖ := by
      rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    have hint_le :
        ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(α * t)) * expFunctionalLaplaceDeriv k μ B P t lam‖ ≤
          ∫ t in Ioi (0 : ℝ), (((k ! : ℝ) / lam ^ k) * Real.exp (-(α * t))) := by
      refine setIntegral_mono_on
        (integrableOn_exp_mul_expFunctionalLaplaceDeriv hB k μ hα hlam).norm
        ((integrableOn_exp_neg_mul hα).const_mul _) measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm ((k ! : ℝ) / lam ^ k)]
      gcongr; exact abs_expFunctionalLaplaceDeriv_le hB k μ t hlam
    calc α * |∫ t in Ioi (0 : ℝ),
            Real.exp (-(α * t)) * expFunctionalLaplaceDeriv k μ B P t lam|
        ≤ α * ∫ t in Ioi (0 : ℝ),
            ‖Real.exp (-(α * t)) * expFunctionalLaplaceDeriv k μ B P t lam‖ :=
          mul_le_mul_of_nonneg_left hnorm_le hα.le
      _ ≤ α * ∫ t in Ioi (0 : ℝ), (((k ! : ℝ) / lam ^ k) * Real.exp (-(α * t))) :=
          mul_le_mul_of_nonneg_left hint_le hα.le
      _ = (k ! : ℝ) / lam ^ k := by
          rw [integral_const_mul, integral_exp_neg_mul hα]; field_simp
  rw [abs_mul, abs_of_pos (pow_pos hlam k)]
  calc lam ^ k * |expTimeLaplaceDeriv k μ B P α lam|
      ≤ lam ^ k * ((k ! : ℝ) / lam ^ k) := by gcongr
    _ = (k ! : ℝ) := mul_div_cancel₀ _ (pow_pos hlam k).ne'

/-- Right-hand boundary limit `expTimeLaplaceDeriv 0 μ B P α lam → 1` as `lam → 0⁺`. -/
theorem tendsto_expTimeLaplace_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (expTimeLaplaceDeriv 0 μ B P α) (𝓝[>] 0) (𝓝 1) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have h1 : Tendsto (fun lam : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        Real.exp (-(α * t)) * expFunctionalLaplaceDeriv 0 μ B P t lam)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ Real.exp (-(α * t)))
      (Filter.Eventually.mono self_mem_nhdsWithin fun _ hlam ↦
        (integrableOn_exp_mul_expFunctionalLaplaceDeriv hB 0 μ hα hlam).1) ?_
      (integrableOn_exp_neg_mul hα) ?_
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle := abs_expFunctionalLaplaceDeriv_le hB 0 μ t hlam
      simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one] at hle
      exact mul_le_of_le_one_right (Real.exp_pos _).le hle
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hcont : ContinuousWithinAt
          (fun lam : ℝ ↦ expFunctionalLaplaceDeriv 0 μ B P t lam) (Ici 0) 0 :=
        (continuousOn_expFunctionalLaplace_prod hB μ (t, 0) ⟨trivial, le_rfl⟩).comp
          (f := fun lam : ℝ ↦ (t, lam)) (continuous_const.prodMk continuous_id).continuousWithinAt
          (fun _ hx ↦ ⟨trivial, hx⟩)
      have h0 : expFunctionalLaplaceDeriv 0 μ B P t 0 = 1 := by simp [expFunctionalLaplaceDeriv]
      have htend :
          Tendsto (fun lam : ℝ ↦ expFunctionalLaplaceDeriv 0 μ B P t lam) (𝓝[>] 0) (𝓝 1) := by
        rw [← h0]; exact hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      simpa using htend.const_mul (Real.exp (-(α * t)))
  have hval : α * ∫ t in Ioi (0 : ℝ), Real.exp (-(α * t)) = 1 := by
    rw [integral_exp_neg_mul hα]; field_simp
  exact ((h1.const_mul α).congr fun _ ↦ rfl).trans (by rw [hval])

/-- Infinity boundary limit `expTimeLaplaceDeriv 0 μ B P α lam → 0` as `lam → ∞`. -/
theorem tendsto_expTimeLaplace_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (μ : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (expTimeLaplaceDeriv 0 μ B P α) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have h1 : Tendsto (fun lam : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        Real.exp (-(α * t)) * expFunctionalLaplaceDeriv 0 μ B P t lam)
      atTop (𝓝 (∫ _t in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ Real.exp (-(α * t)))
      (Filter.Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun _ hlam ↦
        (integrableOn_exp_mul_expFunctionalLaplaceDeriv hB 0 μ hα hlam).1) ?_
      (integrableOn_exp_neg_mul hα) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hle := abs_expFunctionalLaplaceDeriv_le hB 0 μ t hlam
      simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one] at hle
      exact mul_le_of_le_one_right (Real.exp_pos _).le hle
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
      have htend_t : Tendsto (fun lam : ℝ ↦ expFunctionalLaplaceDeriv 0 μ B P t lam) atTop
          (𝓝 (∫ _ω, (0 : ℝ) ∂P)) := by
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
          (Filter.Eventually.of_forall fun lam ↦ by
            have hm := hB.aemeasurable_expBrownianFunctional μ t.toNNReal
            simpa only [pow_zero, one_mul, Function.comp_def, Pi.neg_apply] using
              (Real.measurable_exp.comp_aemeasurable
                ((hm.const_mul (2 * lam)).neg)).aestronglyMeasurable)
          (Filter.Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun lam hlam ↦
            Filter.Eventually.of_forall fun ω ↦ by
              simp only [pow_zero, one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr (by
                have hA := expBrownianFunctional_nonneg μ B t.toNNReal ω; nlinarith))
          (integrable_const _) ?_
        filter_upwards [hB.ae_pos_expBrownianFunctional μ ht_pos] with ω hA
        have hlin : Tendsto (fun lam : ℝ ↦ -(2 * lam * expBrownianFunctional μ B t.toNNReal ω))
            atTop atBot := by
          have : Tendsto (fun lam : ℝ ↦ lam * (2 * expBrownianFunctional μ B t.toNNReal ω))
              atTop atTop := Tendsto.atTop_mul_const (by positivity) tendsto_id
          simpa [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using
            tendsto_neg_atTop_atBot.comp this
        simpa only [pow_zero, one_mul, Function.comp_def] using Real.tendsto_exp_atBot.comp hlin
      simpa using htend_t.const_mul (Real.exp (-(α * t)))
  have h2 : Tendsto (expTimeLaplaceDeriv 0 μ B P α) atTop
      (𝓝 (α * ∫ _t in Ioi (0 : ℝ), (0 : ℝ))) := h1.const_mul α
  simpa only [integral_zero, mul_zero] using h2

end ExponentialTimeLaplace

end PaperLib.ProbabilityTheory
