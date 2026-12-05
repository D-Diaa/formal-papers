module

public import PaperLib.Probability.Distributions.GammaMedian.Lambda
public import TauCeti.Probability.Distributions.Gamma.Quantile

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv

/-!
# Interior Gamma Quantile Derivatives and Symmetric Logarithmic Mean Monotonicity

This module establishes interior level-differentiability of `TauCeti.inverseRegularizedGamma` and
`(ProbabilityTheory.gammaMeasure β r).quantile`, proves Lyon's sharp symmetric-tail inequality via
`Real.gammaLambda`, and deduces strict monotonicity of the logarithmic mean of symmetric Gamma
quantiles on `(0, 1 / 2)`.

## Main declarations

- `ProbabilityTheory.hasDerivAt_inverseRegularizedGamma`: derivative of `inverseRegularizedGamma β`
  at interior levels `u ∈ (0, 1)`.
- `ProbabilityTheory.hasDerivAt_quantile_gammaMeasure`: derivative of `(gammaMeasure β r).quantile`
  at interior levels `u ∈ (0, 1)`.
- `ProbabilityTheory.mul_log_div_sub_gammaLambda_lt_sub_of_regularizedGamma_add_eq_one`: pointwise
  symmetric-tail inequality `β * log (x / y) - gammaLambda (log (x / y)) < x - y` whenever
  `0 < y < x` and `regularizedGamma β x + regularizedGamma β y = 1`.
- `ProbabilityTheory.mul_log_div_sub_gammaLambda_lt_quantile_gammaMeasure_sub`: symmetric Gamma
  quantile difference bound on `t ∈ (0, 1 / 2)`.
- `ProbabilityTheory.strictMonoOn_sub_div_log_div_quantile_gammaMeasure`: strict monotonicity of
  `t ↦ (Q (1 / 2 + t) - Q (1 / 2 - t)) / log (Q (1 / 2 + t) / Q (1 / 2 - t))` on `(0, 1 / 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Function Topology TauCeti TauCeti.Probability

namespace ProbabilityTheory

private lemma gammaPDFReal_one_of_pos {β x : ℝ} (hx : 0 < x) :
    gammaPDFReal β 1 x = x ^ (β - 1) * Real.exp (-x) / Real.Gamma β := by
  rw [gammaPDFReal, ite_eq_left hx.le, one_rpow, one_mul]; ring

private lemma gammaPDFReal_one_ratio {β y : ℝ} (hy : 0 < y) (d : ℝ) :
    gammaPDFReal β 1 (Real.exp d * y) =
      gammaPDFReal β 1 y * Real.exp ((β - 1) * d - (Real.exp d - 1) * y) := by
  rw [gammaPDFReal_one_of_pos (mul_pos (Real.exp_pos d) hy), gammaPDFReal_one_of_pos hy,
    Real.mul_rpow (Real.exp_pos d).le hy.le, ← Real.exp_mul]
  have hexp : Real.exp (d * (β - 1)) * Real.exp (-(Real.exp d * y)) =
      Real.exp (-y) * Real.exp ((β - 1) * d - (Real.exp d - 1) * y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp (d * (β - 1)) * y ^ (β - 1) * Real.exp (-(Real.exp d * y)) / Real.Gamma β
      = y ^ (β - 1) * (Real.exp (d * (β - 1)) * Real.exp (-(Real.exp d * y))) / Real.Gamma β := by
          ring
    _ = y ^ (β - 1) * Real.exp (-y) / Real.Gamma β *
          Real.exp ((β - 1) * d - (Real.exp d - 1) * y) := by rw [hexp]; ring

/-- Differentiability of `inverseRegularizedGamma β` at interior levels `u ∈ (0, 1)`. -/
theorem hasDerivAt_inverseRegularizedGamma {β u : ℝ} (hβ : 0 < β) (hu : u ∈ Ioo 0 1) :
    HasDerivAt (inverseRegularizedGamma β)
      (gammaPDFReal β 1 (inverseRegularizedGamma β u))⁻¹ u := by
  have hx0 : 0 < inverseRegularizedGamma β u := inverseRegularizedGamma_pos hβ hu
  have hcont : ContinuousAt (inverseRegularizedGamma β) u :=
    (continuousOn_inverseRegularizedGamma hβ).continuousAt (Ioo_mem_nhds hu.1 hu.2)
  have hP : HasDerivAt (regularizedGamma β)
      (gammaPDFReal β 1 (inverseRegularizedGamma β u)) (inverseRegularizedGamma β u) := by
    rw [gammaPDFReal_one_of_pos hx0]; exact hasDerivAt_regularizedGamma hβ hx0
  refine HasDerivAt.of_local_left_inverse hcont hP (gammaPDFReal_pos hβ one_pos hx0).ne' ?_
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
  exact regularizedGamma_inverseRegularizedGamma hβ hv

/-- Differentiability of `(gammaMeasure β r).quantile` at interior levels `u ∈ (0, 1)`. -/
theorem hasDerivAt_quantile_gammaMeasure {β r u : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hu : u ∈ Ioo 0 1) :
    HasDerivAt (gammaMeasure β r).quantile
      (gammaPDFReal β r ((gammaMeasure β r).quantile u))⁻¹ u := by
  have heq : (gammaMeasure β r).quantile = fun v ↦ inverseRegularizedGamma β v / r :=
    funext fun v ↦ quantile_gammaMeasure hβ hr
  have hx0 : 0 < inverseRegularizedGamma β u := inverseRegularizedGamma_pos hβ hu
  have h1 := (hasDerivAt_inverseRegularizedGamma hβ hu).div_const r
  rw [← heq] at h1
  refine h1.congr_deriv ?_
  rw [quantile_gammaMeasure hβ hr, gammaPDFReal_one_of_pos hx0, gammaPDFReal,
    ite_eq_left (div_pos hx0 hr).le, Real.div_rpow hx0.le hr.le, mul_div_cancel₀ _ hr.ne',
    show r ^ β = r ^ (β - 1) * r by rw [← Real.rpow_add_one hr.ne', sub_add_cancel]]
  have hrpow := (Real.rpow_pos_of_pos hr (β - 1)).ne'; have hΓ := (Real.Gamma_pos_of_pos hβ).ne'
  have hxpow := (Real.rpow_pos_of_pos hx0 (β - 1)).ne'
  field_simp [hr.ne', (Real.exp_pos (-inverseRegularizedGamma β u)).ne']

private def critQuantileY (β d : ℝ) : ℝ := (β * d - Real.gammaLambda d) / (Real.exp d - 1)

private def critQuantileX (β d : ℝ) : ℝ := Real.exp d * critQuantileY β d

private def critQuantileSum (β d : ℝ) : ℝ :=
  regularizedGamma β (critQuantileY β d) + regularizedGamma β (critQuantileX β d)

private lemma exp_sub_one_pos {d : ℝ} (hd : 0 < d) : 0 < Real.exp d - 1 := by
  linarith [Real.add_one_lt_exp hd.ne']

private lemma critQuantileY_pos {β d : ℝ} (hd : 0 < d) (hJ : Real.gammaLambda d < β * d) :
    0 < critQuantileY β d := div_pos (by linarith) (exp_sub_one_pos hd)

private lemma critQuantileY_mul (β : ℝ) {d : ℝ} (hd : 0 < d) :
    (Real.exp d - 1) * critQuantileY β d = β * d - Real.gammaLambda d :=
  mul_div_cancel₀ _ (exp_sub_one_pos hd).ne'

private lemma hasDerivAt_critQuantileY (β : ℝ) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (critQuantileY β)
      (((β - deriv Real.gammaLambda d) * (Real.exp d - 1) -
        (β * d - Real.gammaLambda d) * Real.exp d) / (Real.exp d - 1) ^ 2) d := by
  have hlam := (Real.hasDerivAt_gammaLambda hd.ne').congr_deriv (Real.deriv_gammaLambda hd.ne').symm
  exact ((((hasDerivAt_id' d).const_mul β).sub hlam).congr_deriv (by ring)).div
    ((Real.hasDerivAt_exp d).sub_const 1) (exp_sub_one_pos hd).ne'

private lemma hasDerivAt_critQuantileSum {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hy : 0 < critQuantileY β d) :
    HasDerivAt (critQuantileSum β)
      (gammaPDFReal β 1 (critQuantileY β d) *
        (Real.gammaLambda d - d * deriv Real.gammaLambda d) / (Real.exp d - 1 - d)) d := by
  have hx : 0 < critQuantileX β d := mul_pos (Real.exp_pos d) hy
  have hPy : HasDerivAt (regularizedGamma β) (gammaPDFReal β 1 (critQuantileY β d))
      (critQuantileY β d) := gammaPDFReal_one_of_pos hy ▸ hasDerivAt_regularizedGamma hβ hy
  have hPx : HasDerivAt (regularizedGamma β) (gammaPDFReal β 1 (critQuantileX β d))
      (critQuantileX β d) := gammaPDFReal_one_of_pos hx ▸ hasDerivAt_regularizedGamma hβ hx
  have hsum : HasDerivAt (critQuantileSum β) _ d :=
    (hPy.comp d (hasDerivAt_critQuantileY β hd)).add
      (hPx.comp d ((Real.hasDerivAt_exp d).mul (hasDerivAt_critQuantileY β hd)))
  refine hsum.congr_deriv ?_
  rw [show critQuantileX β d = Real.exp d * critQuantileY β d from rfl,
    gammaPDFReal_one_ratio hy, critQuantileY_mul β hd]
  have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd.ne']
  have hA := hB.trans (Real.exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd)
  have hexp_lam : Real.exp ((β - 1) * d - (β * d - Real.gammaLambda d)) =
      (Real.exp d * (d - 1) + 1) / (Real.exp d - 1 - d) * Real.exp (-d) := by
    rw [show (β - 1) * d - (β * d - Real.gammaLambda d) = Real.gammaLambda d + -d by ring,
      Real.exp_add, Real.gammaLambda_def, Real.exp_log (div_pos hA hB)]
  rw [hexp_lam]
  generalize gammaPDFReal β 1 (critQuantileY β d) = g
  generalize deriv Real.gammaLambda d = L'
  unfold critQuantileY; generalize Real.gammaLambda d = L
  have hE := (exp_sub_one_pos hd).ne'; have hB0 := hB.ne'; have hE0 := (Real.exp_pos d).ne'
  rw [Real.exp_neg]; field_simp; ring

private lemma tendsto_critQuantileSum_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (critQuantileSum β) atTop (𝓝 1) := by
  have hev := Real.tendsto_gammaLambda_div_self_atTop.eventually (gt_mem_nhds (half_pos hβ))
  have hev2 : ∀ᶠ d in atTop, 0 < d ∧ Real.gammaLambda d < β / 2 * d := by
    filter_upwards [hev, eventually_gt_atTop 0] with d h hd
    exact ⟨hd, by rw [div_lt_iff₀ hd] at h; linarith⟩
  have hy : Tendsto (critQuantileY β) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun d : ℝ ↦ 2 * β / d) atTop (𝓝 0)) ?_ ?_
    · filter_upwards [hev2] with d ⟨hd, hJ⟩
      exact (critQuantileY_pos (β := β) hd (by linarith [mul_pos hβ hd])).le
    · filter_upwards [hev2] with d ⟨hd, hJ⟩
      have hl := (Real.gammaLambda_pos hd).le; have hq := Real.quadratic_le_exp_of_nonneg hd.le
      unfold critQuantileY; rw [div_le_div_iff₀ (exp_sub_one_pos hd) hd]; nlinarith
  have hx : Tendsto (critQuantileX β) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (half_pos hβ))
    filter_upwards [hev2] with d ⟨hd, hJ⟩
    have h1 := critQuantileY_mul β hd
    have h2 := critQuantileY_pos (β := β) hd (by linarith [mul_pos hβ hd])
    change β / 2 * d ≤ Real.exp d * critQuantileY β d; linarith
  have hc : Tendsto (regularizedGamma β) (𝓝 0) (𝓝 (regularizedGamma β 0)) :=
    (continuous_regularizedGamma β).continuousAt.tendsto
  rw [regularizedGamma_eq_zero_of_nonpos_right β le_rfl] at hc
  have hadd := (hc.comp hy).add ((tendsto_regularizedGamma_atTop hβ).comp hx)
  rwa [zero_add] at hadd

private lemma critQuantileSum_lt_one {β d : ℝ} (hβ : 0 < β) (hd : 0 < d)
    (hJ : Real.gammaLambda d < β * d) : critQuantileSum β d < 1 := by
  have hup : ∀ x ∈ Ici d, 0 < x ∧ 0 < critQuantileY β x := fun x hx ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le hd hx
    refine ⟨hx0, critQuantileY_pos hx0 ?_⟩
    rcases (mem_Ici.mp hx).eq_or_lt with rfl | hlt; · exact hJ
    exact (div_lt_iff₀ hx0).mp
      ((Real.strictAntiOn_gammaLambda_div_self hd hx0 hlt).trans ((div_lt_iff₀ hd).mpr hJ))
  have hmono : StrictMonoOn (critQuantileSum β) (Ici d) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici d)
      (fun x hx ↦ (hasDerivAt_critQuantileSum hβ (hup x hx).1
        (hup x hx).2).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hx' := hup x (mem_Ici.mpr (le_of_lt hx))
    rw [(hasDerivAt_critQuantileSum hβ hx'.1 hx'.2).deriv]
    exact div_pos (mul_pos (gammaPDFReal_pos hβ one_pos hx'.2)
      (by linarith [Real.mul_deriv_gammaLambda_lt hx'.1]))
      (by linarith [Real.add_one_lt_exp hx'.1.ne'])
  have h1 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith)) (lt_add_one d)
  have h2 : critQuantileSum β (d + 1) ≤ 1 := ge_of_tendsto (tendsto_critQuantileSum_atTop hβ) <| by
    filter_upwards [eventually_ge_atTop (d + 1)] with x hx
    exact hmono.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (by linarith)) hx
  linarith

/-- Pointwise symmetric-tail inequality for `regularizedGamma`: if `0 < y < x` and
`regularizedGamma β x + regularizedGamma β y = 1`, then
`β * log (x / y) - gammaLambda (log (x / y)) < x - y`. -/
theorem mul_log_div_sub_gammaLambda_lt_sub_of_regularizedGamma_add_eq_one
    {β x y : ℝ} (hβ : 0 < β) (hy : 0 < y) (hxy : y < x)
    (hsum : regularizedGamma β x + regularizedGamma β y = 1) :
    β * Real.log (x / y) - Real.gammaLambda (Real.log (x / y)) < x - y := by
  set d := Real.log (x / y) with hd_def
  have hd : 0 < d := Real.log_pos ((one_lt_div hy).mpr hxy)
  have hx_eq : x = Real.exp d * y := by
    rw [hd_def, Real.exp_log (div_pos (hy.trans hxy) hy), div_mul_cancel₀ _ hy.ne']
  by_cases hc : β * d ≤ Real.gammaLambda d; · linarith
  push Not at hc; by_contra hneg; push Not at hneg
  have hle : y ≤ critQuantileY β d := le_of_mul_le_mul_left
    (by rw [critQuantileY_mul β hd]; nlinarith) (exp_sub_one_pos hd)
  have h1 := regularizedGamma_monotone β hle
  have h2 : regularizedGamma β x ≤ regularizedGamma β (critQuantileX β d) := by
    rw [hx_eq]
    exact regularizedGamma_monotone β (mul_le_mul_of_nonneg_left hle (Real.exp_pos d).le)
  have h3 := critQuantileSum_lt_one hβ hd hc; unfold critQuantileSum at h3; linarith

/-- Pointwise symmetric Gamma quantile difference bound: for `0 < β` and `t ∈ (0, 1 / 2)`,
with `Q := (gammaMeasure β 1).quantile`,
`β * log (Q (1 / 2 + t) / Q (1 / 2 - t)) - gammaLambda (log (Q (1 / 2 + t) / Q (1 / 2 - t))) <
  Q (1 / 2 + t) - Q (1 / 2 - t)`. -/
theorem mul_log_div_sub_gammaLambda_lt_quantile_gammaMeasure_sub
    {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Ioo 0 (1 / 2)) :
    β * Real.log ((gammaMeasure β 1).quantile (1 / 2 + t) /
        (gammaMeasure β 1).quantile (1 / 2 - t)) -
      Real.gammaLambda (Real.log ((gammaMeasure β 1).quantile (1 / 2 + t) /
        (gammaMeasure β 1).quantile (1 / 2 - t))) <
      (gammaMeasure β 1).quantile (1 / 2 + t) - (gammaMeasure β 1).quantile (1 / 2 - t) := by
  have hu_m : 1 / 2 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hu_p : 1 / 2 + t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [← inverseRegularizedGamma_eq_quantile hβ, ← inverseRegularizedGamma_eq_quantile hβ]
  refine mul_log_div_sub_gammaLambda_lt_sub_of_regularizedGamma_add_eq_one hβ
    (inverseRegularizedGamma_pos hβ hu_m)
    (strictMonoOn_inverseRegularizedGamma hβ hu_m hu_p (by linarith [ht.1])) ?_
  rw [regularizedGamma_inverseRegularizedGamma hβ hu_p,
    regularizedGamma_inverseRegularizedGamma hβ hu_m]; ring

private lemma logMean_deriv_alg {X Y fX fY : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hfX : fX ≠ 0) (hfY : fY ≠ 0) (hd : Real.log X - Real.log Y ≠ 0) :
    ((fX⁻¹ - -fY⁻¹) * (Real.log X - Real.log Y) -
        (X - Y) * (fX⁻¹ / X - -fY⁻¹ / Y)) / (Real.log X - Real.log Y) ^ 2 =
      (Real.exp (-(Real.log X - Real.log Y)) *
          (Real.exp (Real.log X - Real.log Y) * (Real.log X - Real.log Y - 1) + 1) / fX -
        (Real.exp (Real.log X - Real.log Y) - 1 - (Real.log X - Real.log Y)) / fY) /
        (Real.log X - Real.log Y) ^ 2 := by
  set d := Real.log X - Real.log Y with hd'
  have hXY : X = Real.exp d * Y := by
    rw [hd', Real.exp_sub, Real.exp_log hX, Real.exp_log hY, div_mul_cancel₀ _ hY.ne']
  clear_value d; subst hXY; have hE := (Real.exp_pos d).ne'; rw [Real.exp_neg]; field_simp; ring

/-- The logarithmic mean of symmetric Gamma quantiles
`t ↦ (Q (1 / 2 + t) - Q (1 / 2 - t)) / log (Q (1 / 2 + t) / Q (1 / 2 - t))` is strictly
increasing on `(0, 1 / 2)` for every positive shape `β` and rate `r`. -/
theorem strictMonoOn_sub_div_log_div_quantile_gammaMeasure {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    StrictMonoOn (fun t ↦
      ((gammaMeasure β r).quantile (1 / 2 + t) - (gammaMeasure β r).quantile (1 / 2 - t)) /
        Real.log ((gammaMeasure β r).quantile (1 / 2 + t) /
          (gammaMeasure β r).quantile (1 / 2 - t))) (Ioo 0 (1 / 2)) := by
  suffices h1 : StrictMonoOn (fun t ↦
      (inverseRegularizedGamma β (1 / 2 + t) - inverseRegularizedGamma β (1 / 2 - t)) /
        (Real.log (inverseRegularizedGamma β (1 / 2 + t)) -
          Real.log (inverseRegularizedGamma β (1 / 2 - t)))) (Ioo 0 (1 / 2)) by
    intro s hs t ht hst
    have hcongr : ∀ u ∈ Ioo (0 : ℝ) (1 / 2),
        ((gammaMeasure β r).quantile (1 / 2 + u) - (gammaMeasure β r).quantile (1 / 2 - u)) /
          Real.log ((gammaMeasure β r).quantile (1 / 2 + u) /
            (gammaMeasure β r).quantile (1 / 2 - u)) =
        r⁻¹ * ((inverseRegularizedGamma β (1 / 2 + u) - inverseRegularizedGamma β (1 / 2 - u)) /
          (Real.log (inverseRegularizedGamma β (1 / 2 + u)) -
            Real.log (inverseRegularizedGamma β (1 / 2 - u)))) := fun u hu ↦ by
      have hu_m : 1 / 2 - u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hu_p : 1 / 2 + u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hy0 := inverseRegularizedGamma_pos hβ hu_m
      have hx0 := inverseRegularizedGamma_pos hβ hu_p
      rw [quantile_gammaMeasure hβ hr, quantile_gammaMeasure hβ hr,
        div_div_div_cancel_right₀ hr.ne', Real.log_div hx0.ne' hy0.ne']; ring
    dsimp only; rw [hcongr s hs, hcongr t ht]
    exact mul_lt_mul_of_pos_left (h1 hs ht hst) (inv_pos.mpr hr)
  let ell : ℝ → ℝ := fun t ↦
    (inverseRegularizedGamma β (1 / 2 + t) - inverseRegularizedGamma β (1 / 2 - t)) /
       (Real.log (inverseRegularizedGamma β (1 / 2 + t)) -
        Real.log (inverseRegularizedGamma β (1 / 2 - t)))
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∃ d' > 0, HasDerivAt ell d' t := fun t ht ↦ by
    have hu_m : 1 / 2 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hu_p : 1 / 2 + t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    set X := inverseRegularizedGamma β (1 / 2 + t)
    set Y := inverseRegularizedGamma β (1 / 2 - t)
    have hY0 := inverseRegularizedGamma_pos hβ hu_m
    have hYX := strictMonoOn_inverseRegularizedGamma hβ hu_m hu_p (by linarith [ht.1])
    have hX0 := hY0.trans hYX
    have hfX := gammaPDFReal_pos hβ one_pos hX0; have hfY := gammaPDFReal_pos hβ one_pos hY0
    have hdX : HasDerivAt (fun s ↦ inverseRegularizedGamma β (1 / 2 + s))
        (gammaPDFReal β 1 X)⁻¹ t :=
      ((hasDerivAt_inverseRegularizedGamma hβ hu_p).comp t
        ((hasDerivAt_id' t).const_add (1 / 2))).congr_deriv (by ring)
    have hdY : HasDerivAt (fun s ↦ inverseRegularizedGamma β (1 / 2 - s))
        (-(gammaPDFReal β 1 Y)⁻¹) t :=
      ((hasDerivAt_inverseRegularizedGamma hβ hu_m).comp t
        ((hasDerivAt_id' t).const_sub (1 / 2))).congr_deriv (by ring)
    set d := Real.log X - Real.log Y with hd_def
    have hd_pos : 0 < d := sub_pos.mpr (Real.log_lt_log hY0 hYX)
    refine ⟨_, ?_, ((hdX.sub hdY).div ((hdX.log hX0.ne').sub (hdY.log hY0.ne')) hd_pos.ne')
      |>.congr_deriv (logMean_deriv_alg hX0 hY0 hfX.ne' hfY.ne' hd_pos.ne')⟩
    have hsum : regularizedGamma β X + regularizedGamma β Y = 1 := by
      rw [regularizedGamma_inverseRegularizedGamma hβ hu_p,
        regularizedGamma_inverseRegularizedGamma hβ hu_m]; ring
    have hstar := mul_log_div_sub_gammaLambda_lt_sub_of_regularizedGamma_add_eq_one hβ hY0 hYX hsum
    rw [Real.log_div hX0.ne' hY0.ne', ← hd_def] at hstar
    have hXY : X = Real.exp d * Y := by
      rw [hd_def, Real.exp_sub, Real.exp_log hX0, Real.exp_log hY0, div_mul_cancel₀ _ hY0.ne']
    have hratio : gammaPDFReal β 1 X = gammaPDFReal β 1 Y * Real.exp ((β - 1) * d - (X - Y)) := by
      rw [hXY, gammaPDFReal_one_ratio hY0]; congr 2; ring
    have hB : 0 < Real.exp d - 1 - d := by linarith [Real.add_one_lt_exp hd_pos.ne']
    have hA := hB.trans (Real.exp_sub_one_sub_lt_exp_mul_sub_one_add_one hd_pos)
    have h1 : Real.exp ((β - 1) * d - (X - Y)) <
        (Real.exp d * (d - 1) + 1) / (Real.exp d - 1 - d) * Real.exp (-d) := by
      have := Real.exp_lt_exp.mpr (by linarith : (β - 1) * d - (X - Y) < Real.gammaLambda d + -d)
      rwa [Real.exp_add, Real.gammaLambda_def, Real.exp_log (div_pos hA hB)] at this
    have hkey : (Real.exp d - 1 - d) * gammaPDFReal β 1 X <
        Real.exp (-d) * (Real.exp d * (d - 1) + 1) * gammaPDFReal β 1 Y := by
      rw [hratio]
      calc (Real.exp d - 1 - d) * (gammaPDFReal β 1 Y * Real.exp ((β - 1) * d - (X - Y)))
          < (Real.exp d - 1 - d) * (gammaPDFReal β 1 Y *
              ((Real.exp d * (d - 1) + 1) / (Real.exp d - 1 - d) * Real.exp (-d))) := by gcongr
        _ = Real.exp (-d) * (Real.exp d * (d - 1) + 1) * gammaPDFReal β 1 Y := by
            field_simp [hB.ne']
    change 0 < (Real.exp (-d) * (Real.exp d * (d - 1) + 1) / gammaPDFReal β 1 X -
      (Real.exp d - 1 - d) / gammaPDFReal β 1 Y) / d ^ 2
    refine div_pos ?_ (sq_pos_of_pos hd_pos)
    rw [div_sub_div _ _ hfX.ne' hfY.ne']
    exact div_pos (by linarith) (mul_pos hfX hfY)
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (1 / 2))
    (fun t ht ↦ (hderiv t ht).choose_spec.2.continuousAt.continuousWithinAt) fun t ht ↦ ?_
  rw [interior_Ioo] at ht
  obtain ⟨d', hd'_pos, hd'⟩ := hderiv t ht; rwa [hd'.deriv]

end ProbabilityTheory

end
